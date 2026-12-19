#!/usr/bin/env node
/**
 * Official Bluesky TypeScript Reference Oracle (`@atproto/*` & `@did-plc/lib`).
 *
 * Invoked by `scripts/live_tunnel_and_compliance_suite.py` (using NODE_PATH pointing to
 * the installed `@atproto/*` packages) to validate LeanPDS over live public HTTPS/WSS tunnels
 * and local artifacts against Bluesky's canonical TypeScript implementation.
 *
 * Subcommands (JSON args via stdin):
 *   - live_tunnel_e2e:
 *       Exercises `IdResolver` (`did:web` + handle over live HTTPS), `AtpAgent` full XRPC/Lexicon
 *       workflow, live `wss://.../subscribeRepos` firehose verified frame-by-frame with
 *       `@atproto/repo.verifyDiffCar`, `Service-Auth` JWT verification via `@atproto/crypto`,
 *       and cross-PDS CAR export -> `verifyRepoCar` -> `importRepo` migration.
 *   - verify_plc_log:
 *       Validates `did:plc` genesis & rotation operation logs via `@did-plc/lib.validateOperationLog`
 *       and `didForCreateOp`.
 *   - verify_car_and_proofs:
 *       Validates a CARv1 file via `@atproto/repo.verifyRepoCar` and batch of `sync.getRecord`
 *       Merkle inclusion/non-inclusion proof CARs via `@atproto/repo.verifyProofs`.
 *   - verify_firehose_diffs:
 *       Validates an ordered array of raw `#commit` CARv1 diff payloads sequentially from `null`
 *       using Bluesky's official Relay verifier `@atproto/repo.verifyDiffCar`.
 *   - differential_syntax:
 *       Evaluates lists of candidate DIDs, Handles, NSIDs, RecordKeys, and TIDs using
 *       `@atproto/syntax` so the driver can compare LeanPDS acceptance/rejection 1:1.
 */

import fs from "node:fs";
import path from "node:path";
import crypto from "node:crypto";
import { createRequire } from "node:module";
import { pathToFileURL } from "node:url";

const [subcommand] = process.argv.slice(2);
const stdinText = fs.readFileSync(0, "utf-8");
const input = stdinText.trim() ? JSON.parse(stdinText) : {};

const pkgBase = process.env.ATPROTO_ORACLE_PKG_DIR
  ? path.join(process.env.ATPROTO_ORACLE_PKG_DIR, "package.json")
  : import.meta.url;
const reqFromOracle = createRequire(pkgBase);
const loadPkg = (spec) => import(pathToFileURL(reqFromOracle.resolve(spec)).href);

const apiPkg = await loadPkg("@atproto/api");
const repoPkg = await loadPkg("@atproto/repo");
const identPkg = await loadPkg("@atproto/identity");
const synPkg = await loadPkg("@atproto/syntax");
const cryptoPkg = await loadPkg("@atproto/crypto");
const plcPkg = await loadPkg("@did-plc/lib");
const cborPkg = await loadPkg("cbor-x");
const wsPkg = await loadPkg("ws");

const { AtpAgent } = apiPkg;
const { IdResolver } = identPkg;
const WebSocket = wsPkg.default || wsPkg.WebSocket;

function assert(cond, msg) {
  if (!cond) {
    throw new Error(`Official ATProto Oracle Assertion Failed: ${msg}`);
  }
}

/**
 * Decode two concatenated DAG-CBOR objects (header + body) from a binary firehose WS frame.
 */
function decodeFirehoseFrame(buf) {
  const u8 = buf instanceof Uint8Array ? buf : new Uint8Array(buf);
  // cbor-x Decoder with sequential read
  let offset = 0;
  const dec = new cborPkg.Decoder({
    useRecords: false,
    mapsAsObjects: true,
    tagUint8Array: false,
  });
  // Use @ipld/car / cbor Manual split or cbor-x decodeMultiple:
  const items = [];
  cborPkg.decodeMultiple(u8, (item) => {
    items.push(item);
  });
  assert(items.length === 2, `Expected 2 CBOR items in firehose frame, got ${items.length}`);
  return { header: items[0], body: items[1] };
}

async function runLiveTunnelE2E(cfg) {
  const {
    pdsPubUrl, pdsPubHost, pdsPubDid, pdsPubPassword,
    pdsPeerUrl, pdsPeerHandle, pdsPeerDid, pdsPeerPassword,
  } = cfg;

  const report = {};

  // 1. Official `@atproto/identity` IdResolver over live public HTTPS (`did:web` + `.well-known/atproto-did`)
  const resolver = new IdResolver({ timeout: 15000 });
  const atpDataA = await resolver.did.resolveAtprotoData(pdsPubDid, true);
  assert(atpDataA.did === pdsPubDid, `Public PDS resolved DID mismatch: ${atpDataA.did}`);
  assert(atpDataA.pds === pdsPubUrl, `Public PDS endpoint mismatch: ${atpDataA.pds} !== ${pdsPubUrl}`);
  assert(atpDataA.handle.toLowerCase() === pdsPubHost.toLowerCase(), `Public PDS handle mismatch: ${atpDataA.handle}`);
  assert(atpDataA.signingKey.startsWith("did:key:zQ3s"), `Expected secp256k1 did:key, got ${atpDataA.signingKey}`);

  const resolvedHandleA = await resolver.handle.resolve(pdsPubHost);
  assert(resolvedHandleA === pdsPubDid, `HandleResolver over public HTTPS failed: got ${resolvedHandleA}`);
  report.identityResolution = { publicSigningKey: atpDataA.signingKey };

  // 2. Official `@atproto/api` AtpAgent full client workflow over live public HTTPS tunnel!
  const agentPub = new AtpAgent({ service: pdsPubUrl });
  const descA = await agentPub.com.atproto.server.describeServer();
  assert(descA.success && descA.data.did === `did:web:${pdsPubHost}`, "describeServer DID mismatch");

  const loginA = await agentPub.login({ identifier: pdsPubHost, password: pdsPubPassword });
  assert(loginA.success && loginA.data.did === pdsPubDid, "AtpAgent login failed on Public PDS");

  // Open a LIVE `wss://` firehose connection through Cloudflare's public TLS edge BEFORE writing!
  const wssUrlA = pdsPubUrl.replace(/^https:\/\//, "wss://") + "/xrpc/com.atproto.sync.subscribeRepos?cursor=0";
  const receivedFrames = [];
  let wsError = null;
  const ws = new WebSocket(wssUrlA);
  await new Promise((resolve, reject) => {
    const timer = setTimeout(() => reject(new Error("WSS handshake timed out")), 15000);
    ws.once("open", () => { clearTimeout(timer); resolve(); });
    ws.once("error", (err) => { clearTimeout(timer); reject(err); });
  });
  ws.on("message", (data, isBinary) => {
    try {
      assert(isBinary, "Expected binary WebSocket frame on subscribeRepos");
      receivedFrames.push(Buffer.from(data));
    } catch (e) {
      wsError = e;
    }
  });

  // Upload 128 KiB binary blob via official AtpAgent over public HTTPS
  const rawBlob = crypto.randomBytes(128 * 1024);
  const upRes = await agentPub.uploadBlob(rawBlob, { encoding: "image/png" });
  assert(upRes.success && upRes.data.blob.size === rawBlob.length, "AtpAgent.uploadBlob size mismatch");

  // High-level AtpAgent.post() with blob embed + Unicode
  const postRes = await agentPub.post({
    text: "Hello ATProto world from formally verified Lean 4 PDS over live HTTPS/WSS tunnel! 🦋🔬",
    langs: ["en"],
    embed: {
      $type: "app.bsky.embed.images",
      images: [
        {
          alt: "128KiB random test image",
          image: upRes.data.blob,
        },
      ],
    },
    createdAt: new Date().toISOString(),
  });
  assert(postRes.uri.startsWith(`at://${pdsPubDid}/app.bsky.feed.post/`), `Unexpected post URI: ${postRes.uri}`);

  // High-level like & follow
  const likeRes = await agentPub.like(postRes.uri, postRes.cid);
  assert(likeRes.uri.includes("/app.bsky.feed.like/"), "AtpAgent.like failed");
  const followRes = await agentPub.follow(pdsPeerDid);
  assert(followRes.uri.includes("/app.bsky.graph.follow/"), "AtpAgent.follow failed");

  // Large batch `applyWrites` (> 70 KiB CAR diff!) to exercise >65,535-byte 64-bit WebSocket framing over live WSS tunnel!
  const bigWrites = [];
  for (let i = 0; i < 36; i++) {
    bigWrites.push({
      $type: "com.atproto.repo.applyWrites#create",
      collection: "app.bsky.feed.post",
      rkey: `3wssbig_${String(i).padStart(3, "0")}`,
      value: {
        $type: "app.bsky.feed.post",
        text: `Large WSS frame stress post #${i}: ` + "Lean4VerifiedMST_".repeat(120),
        createdAt: new Date().toISOString(),
      },
    });
  }
  const batchRes = await agentPub.com.atproto.repo.applyWrites({
    repo: pdsPubDid,
    writes: bigWrites,
  });
  assert(batchRes.success && batchRes.data.results.length === 36, "Large applyWrites failed via AtpAgent");

  // Delete the like record via AtpAgent.deleteLike
  await agentPub.deleteLike(likeRes.uri);

  await agentPub.com.atproto.repo.describeRepo({ repo: pdsPubDid });
  const listRes = await agentPub.com.atproto.repo.listRecords({
    repo: pdsPubDid,
    collection: "app.bsky.feed.post",
    limit: 20,
  });
  assert(listRes.data.records.length === 20 && listRes.data.cursor, "AtpAgent listRecords pagination failed");

  const statusRes = await agentPub.com.atproto.server.checkAccountStatus();
  assert(statusRes.data.validDid && statusRes.data.expectedBlobs === 1 && statusRes.data.importedBlobs === 1,
    `Unexpected checkAccountStatus: ${JSON.stringify(statusRes.data)}`);

  // Verify Service-Auth JWT from Public PDS (ES256K) and Peer PDS (P-256 ES256) using official @atproto/crypto!
  const svcAuthA = await agentPub.com.atproto.server.getServiceAuth({
    aud: pdsPeerDid,
    lxm: "com.atproto.sync.listRepos",
  });
  const jwtPartsA = svcAuthA.data.token.split(".");
  assert(jwtPartsA.length === 3, "Malformed Service-Auth JWT");
  const validJwtSigA = await cryptoPkg.verifySignatureUtf8(
    atpDataA.signingKey,
    `${jwtPartsA[0]}.${jwtPartsA[1]}`,
    jwtPartsA[2],
  );
  assert(validJwtSigA, "Official @atproto/crypto rejected Public PDS ES256K Service-Auth JWT!");

  const agentPeer = new AtpAgent({ service: pdsPeerUrl });
  await agentPeer.login({ identifier: pdsPeerHandle, password: pdsPeerPassword });
  const peerCreds = await agentPeer.com.atproto.identity.getRecommendedDidCredentials();
  const peerSigningKey = peerCreds.data.verificationMethods.atproto;
  assert(peerSigningKey.startsWith("did:key:zDna"), `Expected P-256 key on Peer PDS, got ${peerSigningKey}`);
  const svcAuthB = await agentPeer.com.atproto.server.getServiceAuth({
    aud: pdsPubDid,
    lxm: "com.atproto.repo.describeRepo",
  });
  const jwtPartsB = svcAuthB.data.token.split(".");
  const validJwtSigB = await cryptoPkg.verifySignatureUtf8(
    peerSigningKey,
    `${jwtPartsB[0]}.${jwtPartsB[1]}`,
    jwtPartsB[2],
  );
  assert(validJwtSigB, "Official @atproto/crypto rejected Peer PDS P-256 ES256 Service-Auth JWT!");

  // Wait for all 8 expected firehose frames over live WSS:
  const wantFrames = 8;
  const deadline = Date.now() + 15000;
  while (receivedFrames.length < wantFrames && Date.now() < deadline) {
    await new Promise((r) => setTimeout(r, 80));
  }
  ws.close();
  if (wsError) throw wsError;
  assert(receivedFrames.length >= wantFrames, `Expected >=${wantFrames} WSS firehose frames, got ${receivedFrames.length}`);

  let maxFrameBytes = 0;
  let runningRepo = null;
  let commitFramesVerified = 0;
  for (let i = 0; i < wantFrames; i++) {
    const raw = receivedFrames[i];
    if (raw.length > maxFrameBytes) maxFrameBytes = raw.length;
    const { header, body } = decodeFirehoseFrame(raw);
    assert(header.op === 1, `Expected header.op === 1, got ${header.op}`);
    assert(body.seq === i + 1, `Non-contiguous WSS firehose seq: got ${body.seq}, want ${i + 1}`);
    if (header.t === "#commit") {
      const blocksU8 = body.blocks instanceof Uint8Array ? body.blocks : new Uint8Array(body.blocks);
      await repoPkg.verifyDiffCar(runningRepo, blocksU8, pdsPubDid, atpDataA.signingKey);
      const car = await repoPkg.readCarWithRoot(blocksU8);
      const staged = new repoPkg.MemoryBlockstore(car.blocks);
      const storage = runningRepo ? new repoPkg.SyncStorage(staged, runningRepo.storage) : staged;
      runningRepo = await repoPkg.Repo.load(storage, car.root);
      commitFramesVerified++;
    }
  }
  assert(maxFrameBytes > 65535, `Expected large WSS frame > 65535 bytes, max was ${maxFrameBytes}`);
  report.wssFirehose = { framesVerified: wantFrames, commitDiffsVerified: commitFramesVerified, maxFrameBytes };

  // 3. Export full CARv1 from Public PDS over live HTTPS, verify with official `verifyRepoCar`,
  //    verify Merkle proofs with `verifyProofs`, and migrate/import into Peer PDS (P-256)!
  const carRespA = await agentPub.com.atproto.sync.getRepo({ did: pdsPubDid });
  const carBytesA = new Uint8Array(carRespA.data);
  const verifiedA = await repoPkg.verifyRepoCar(carBytesA, pdsPubDid, atpDataA.signingKey);
  assert(verifiedA.creates.length === 38, `Expected 38 verified records in Public PDS CAR, got ${verifiedA.creates.length}`);

  const postRkey = postRes.uri.split("/").pop();
  const proofHit = await agentPub.com.atproto.sync.getRecord({
    did: pdsPubDid,
    collection: "app.bsky.feed.post",
    rkey: postRkey,
  });
  const proofHitBytes = new Uint8Array(proofHit.data);
  const { root: sampleCid } = await repoPkg.readCarWithRoot(proofHitBytes);
  const parseCid = (s) => sampleCid.constructor.parse(s);
  const hitCheck = await repoPkg.verifyProofs(
    proofHitBytes,
    [{ collection: "app.bsky.feed.post", rkey: postRkey, cid: parseCid(postRes.cid) }],
    pdsPubDid,
    atpDataA.signingKey,
  );
  assert(hitCheck.verified.length === 1 && hitCheck.unverified.length === 0, "Official verifyProofs failed on inclusion proof!");

  const proofMiss = await agentPub.com.atproto.sync.getRecord({
    did: pdsPubDid,
    collection: "app.bsky.feed.post",
    rkey: "3nonexistent_key_999",
  });
  const missCheck = await repoPkg.verifyProofs(
    new Uint8Array(proofMiss.data),
    [{ collection: "app.bsky.feed.post", rkey: "3nonexistent_key_999", cid: null }],
    pdsPubDid,
    atpDataA.signingKey,
  );
  assert(missCheck.verified.length === 1 && missCheck.unverified.length === 0, "Official verifyProofs failed on non-inclusion proof!");

  await agentPeer.com.atproto.repo.importRepo(carBytesA, { encoding: "application/vnd.ipld.car" });
  const carRespB = await agentPeer.com.atproto.sync.getRepo({ did: pdsPeerDid });
  const verifiedB = await repoPkg.verifyRepoCar(new Uint8Array(carRespB.data), pdsPeerDid, peerSigningKey);
  assert(verifiedB.creates.length === 38, `Expected 38 migrated records in Peer PDS CAR, got ${verifiedB.creates.length}`);
  report.crossPdsMigration = { recordsMigrated: verifiedB.creates.length, peerSigningKey };

  return report;
}

async function runVerifyPlcLog(cfg) {
  const { accounts } = cfg;
  const results = [];
  for (const acc of accounts) {
    const { did, plcOps, expectedHandle, expectedSigningKey } = acc;
    const computedDid = await plcPkg.didForCreateOp(plcOps[0]);
    assert(computedDid === did, `didForCreateOp mismatch: ${computedDid} !== ${did}`);
    const doc = await plcPkg.validateOperationLog(did, plcOps);
    assert(doc !== null, `validateOperationLog returned null (tombstoned) for ${did}`);
    assert(doc.alsoKnownAs.includes(`at://${expectedHandle}`), `PLC doc handle mismatch: ${JSON.stringify(doc.alsoKnownAs)}`);
    assert(doc.verificationMethods.atproto === expectedSigningKey,
      `PLC doc signingKey mismatch: ${doc.verificationMethods.atproto} !== ${expectedSigningKey}`);
    results.push({ did, opsValidated: plcOps.length });
  }
  return { validated: results };
}

async function runVerifyCarAndProofs(cfg) {
  const { did, signingKey, carBase64, carPath, expectedRecordCount, proofs } = cfg;
  const carBytes = carPath
    ? new Uint8Array(fs.readFileSync(carPath))
    : new Uint8Array(Buffer.from(carBase64, "base64"));
  const verified = await repoPkg.verifyRepoCar(carBytes, did, signingKey);
  if (typeof expectedRecordCount === "number") {
    assert(
      verified.creates.length === expectedRecordCount,
      `verifyRepoCar record count mismatch: got ${verified.creates.length}, expected ${expectedRecordCount}`,
    );
  }
  const { root: rootCidObj } = await repoPkg.readCarWithRoot(carBytes);
  const parseCid = (s) => rootCidObj.constructor.parse(s);
  let proofsChecked = 0;
  for (const p of proofs || []) {
    const pBytes = new Uint8Array(Buffer.from(p.carBase64, "base64"));
    const claim = {
      collection: p.collection,
      rkey: p.rkey,
      cid: p.cid ? parseCid(p.cid) : null,
    };
    const res = await repoPkg.verifyProofs(pBytes, [claim], did, signingKey);
    assert(
      res.verified.length === 1 && res.unverified.length === 0,
      `verifyProofs failed for ${p.collection}/${p.rkey} (expected cid=${p.cid})`,
    );
    proofsChecked++;
  }
  return { verifiedRecords: verified.creates.length, proofsChecked };
}

async function runVerifyFirehoseDiffs(cfg) {
  const { did, signingKey, diffCarsBase64 } = cfg;
  let runningRepo = null;
  let count = 0;
  for (let i = 0; i < diffCarsBase64.length; i++) {
    const diffBytes = new Uint8Array(Buffer.from(diffCarsBase64[i], "base64"));
    await repoPkg.verifyDiffCar(runningRepo, diffBytes, did, signingKey);
    const car = await repoPkg.readCarWithRoot(diffBytes);
    const staged = new repoPkg.MemoryBlockstore(car.blocks);
    const storage = runningRepo ? new repoPkg.SyncStorage(staged, runningRepo.storage) : staged;
    runningRepo = await repoPkg.Repo.load(storage, car.root);
    count++;
  }
  return { verifiedCommitDiffs: count };
}

async function runDifferentialSyntax(cfg) {
  const { handles = [], dids = [], nsids = [], rkeys = [], tids = [] } = cfg;
  const check = (fn, x) => {
    try {
      fn(x);
      return true;
    } catch {
      return false;
    }
  };
  const isValidAtprotoAccountDid = (d) => {
    if (!check(synPkg.ensureValidDid, d)) return false;
    if (d.startsWith("did:plc:")) return /^did:plc:[a-z2-7]{24}$/.test(d);
    if (d.startsWith("did:web:")) return !d.slice(8).includes(":");
    return false;
  };
  return {
    handles: Object.fromEntries(handles.map((h) => [h, check(synPkg.ensureValidHandle, h)])),
    dids: Object.fromEntries(dids.map((d) => [d, isValidAtprotoAccountDid(d)])),
    nsids: Object.fromEntries(nsids.map((n) => [n, check(synPkg.ensureValidNsid, n)])),
    rkeys: Object.fromEntries(rkeys.map((r) => [r, check(synPkg.ensureValidRecordKey, r)])),
    tids: Object.fromEntries(tids.map((t) => [t, check(synPkg.ensureValidTid, t)])),
  };
}

try {
  let out;
  if (subcommand === "live_tunnel_e2e") {
    out = await runLiveTunnelE2E(input);
  } else if (subcommand === "verify_plc_log") {
    out = await runVerifyPlcLog(input);
  } else if (subcommand === "verify_car_and_proofs") {
    out = await runVerifyCarAndProofs(input);
  } else if (subcommand === "verify_firehose_diffs") {
    out = await runVerifyFirehoseDiffs(input);
  } else if (subcommand === "differential_syntax") {
    out = await runDifferentialSyntax(input);
  } else {
    throw new Error(`Unknown subcommand: ${subcommand}`);
  }
  process.stdout.write(JSON.stringify({ ok: true, result: out }) + "\n");
} catch (err) {
  process.stderr.write((err && err.stack ? err.stack : String(err)) + "\n");
  process.exit(1);
}
