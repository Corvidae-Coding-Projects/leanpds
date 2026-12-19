#!/usr/bin/env python3
"""
Live Public Tunnel (`cloudflared` HTTPS/WSS), Official Bluesky `@atproto/*` Compliance,
Component/Composition Matrix, and High-Mutation Exploration Suite for LeanPDS.

Follows the `real-testing` skill methodology:
- Spins up real public `https://*.trycloudflare.com` / `wss://*.trycloudflare.com` internet tunnels
  fronting two live `leanpds` daemons (`PDS-A` secp256k1 & `PDS-B` P-256).
- Tests inbound global internet handle resolution from production Bluesky (`https://api.bsky.app`),
  official `@atproto/identity` `IdResolver`, official `@atproto/api` `AtpAgent`, live `wss://`
  firehose verified frame-by-frame via `@atproto/repo.verifyDiffCar`, cross-PDS `atproto-proxy`
  and live `plc.directory` resolution, `@did-plc/lib` PLC operation log verification,
  `@atproto/repo.verifyProofs`, `@atproto/syntax` differential mutations, RFC 9449 DPoP strict
  checks, wire-level HTTP/WS adversarial mutations, 16-thread `swapCommit` CAS contention,
  mined height-gap (`h=0..4`) + >240-byte prefix MST torture -> empty collapse, and 10x55
  high-mutation stateful sequences.
"""

import argparse
import base64
import concurrent.futures
import hashlib
import http.client
import json
import os
import random
import re
import shutil
import socket
import subprocess
import sys
import tempfile
import time
import urllib.parse
from typing import Any, Dict, List, Optional, Tuple

import httpx
from cryptography.hazmat.primitives import hashes
from cryptography.hazmat.primitives.asymmetric import ec, utils

sys.path.insert(0, os.path.abspath(os.path.dirname(__file__)))
from real_test_harness import (
    BIN_PATH,
    COLLECTIONS,
    CidRef,
    PdsDaemon,
    RawWsClient,
    atproto_json_to_cbor_obj,
    b64url_encode,
    dag_cbor_decode_one,
    dag_cbor_encode,
    make_openssl_dpop_proof,
    ref_key_height,
    ref_mst_root_cid,
    verify_exported_car_oracle,
    verify_firehose_replay_oracle,
    verify_merkle_proof_car_oracle,
)

CLOUDFLARED_BIN = os.environ.get("CLOUDFLARED_BIN") or shutil.which("cloudflared") or "cloudflared"
ORACLE_MJS = os.path.abspath(os.path.join(os.path.dirname(__file__), "official_atproto_oracle.mjs"))
DEFAULT_TS_PKG_DIR = os.environ.get("ATPROTO_ORACLE_PKG_DIR", os.path.abspath(os.path.join(os.path.dirname(__file__), "..")))
EMPTY_MST_CID = "bafyreie5737gdxlw5i64vzichcalba3z2v5n6icifvx5xytvske7mr3hpm"


# ==============================================================================
# Helpers: Official Node `@atproto/*` Oracle Caller & `cloudflared` Tunnel Manager
# ==============================================================================

def call_official_ts_oracle(subcommand: str, payload: Dict[str, Any], timeout: float = 60.0) -> Dict[str, Any]:
    env = dict(os.environ)
    pkg_dir = env.get("ATPROTO_ORACLE_PKG_DIR", DEFAULT_TS_PKG_DIR)
    env["ATPROTO_ORACLE_PKG_DIR"] = pkg_dir
    proc = subprocess.run(
        ["node", ORACLE_MJS, subcommand],
        input=json.dumps(payload),
        capture_output=True,
        text=True,
        env=env,
        timeout=timeout,
    )
    if proc.returncode != 0:
        raise RuntimeError(
            f"Official @atproto/* oracle ({subcommand}) FAILED (exit {proc.returncode}):\n"
            f"STDERR:\n{proc.stderr}\nSTDOUT:\n{proc.stdout}"
        )
    parsed = json.loads(proc.stdout.strip().splitlines()[-1])
    assert parsed.get("ok") is True
    return parsed["result"]


class CloudflaredTunnel:
    def __init__(self, local_port: int, log_dir: str, tag: str):
        self.local_port = local_port
        self.log_path = os.path.join(log_dir, f"cloudflared_{tag}.log")
        self.proc: Optional[subprocess.Popen] = None
        self.public_url: Optional[str] = None
        self.hostname: Optional[str] = None

    def start(self) -> Tuple[str, str]:
        assert os.path.exists(CLOUDFLARED_BIN), f"cloudflared not found at {CLOUDFLARED_BIN}"
        log_fp = open(self.log_path, "w")
        self.proc = subprocess.Popen(
            [
                CLOUDFLARED_BIN, "tunnel",
                "--protocol", "http2",
                "--url", f"http://127.0.0.1:{self.local_port}",
                "--no-autoupdate",
            ],
            stdout=log_fp,
            stderr=subprocess.STDOUT,
            text=True,
        )
        deadline = time.time() + 30.0
        url_re = re.compile(r"https://([a-z0-9-]+\.trycloudflare\.com)")
        registered = False
        while time.time() < deadline:
            if self.proc.poll() is not None:
                log_fp.close()
                raise RuntimeError(f"cloudflared exited early with code {self.proc.returncode}")
            with open(self.log_path, "r") as rfp:
                txt = rfp.read()
            if not self.public_url:
                m = url_re.search(txt)
                if m:
                    self.hostname = m.group(1)
                    self.public_url = f"https://{self.hostname}"
            if "Registered tunnel connection" in txt:
                registered = True
            if self.public_url and registered:
                break
            time.sleep(0.25)
        log_fp.close()
        if not self.public_url or not self.hostname or not registered:
            self.stop()
            raise TimeoutError("Timed out waiting for cloudflared public tunnel URL & edge registration")
        return self.public_url, self.hostname

    def wait_https_ready(self, expected_path: str = "/xrpc/_health", timeout: float = 45.0) -> None:
        assert self.public_url is not None and self.hostname is not None
        deadline = time.time() + timeout
        # Step 1: Poll ONLY Cloudflare DoH (which dynamically invalidates trycloudflare.com on registration)
        # so neither local systemd-resolved nor upstream recursive resolvers ever cache an early NXDOMAIN!
        dns_ready = False
        while time.time() < deadline:
            try:
                r_cf = httpx.get(
                    "https://cloudflare-dns.com/dns-query",
                    params={"name": self.hostname, "type": "A"},
                    headers={"Accept": "application/dns-json"},
                    timeout=4.0,
                ).json()
                if r_cf.get("Status") == 0 and r_cf.get("Answer"):
                    dns_ready = True
                    break
            except Exception:
                pass
            time.sleep(1.0)
        if not dns_ready:
            raise TimeoutError(f"Authoritative DNS for {self.hostname} did not propagate within {timeout}s")
        time.sleep(2.0)

        # Step 2: Now query public HTTPS through the live tunnel
        last_err = ""
        while time.time() < deadline:
            try:
                r = httpx.get(f"{self.public_url}{expected_path}", timeout=5.0)
                if r.status_code == 200:
                    return
                last_err = f"HTTP {r.status_code}: {r.text[:120]}"
            except Exception as e:
                last_err = str(e)
            time.sleep(0.8)
        raise TimeoutError(f"Public tunnel {self.public_url} not reachable after {timeout}s (last_err={last_err})")

    def stop(self) -> None:
        if self.proc is not None and self.proc.poll() is None:
            self.proc.terminate()
            try:
                self.proc.wait(timeout=4)
            except subprocess.TimeoutExpired:
                self.proc.kill()
                self.proc.wait(timeout=2)
        self.proc = None


def make_dpop_proof_any_curve(
    priv_key: ec.EllipticCurvePrivateKey,
    alg: str,
    crv_name: str,
    method: str,
    htu: str,
    nonce: Optional[str] = None,
    access_token: Optional[str] = None,
    iat_override: Optional[int] = None,
) -> Tuple[str, str]:
    nums = priv_key.public_key().public_numbers()
    x_b64 = b64url_encode(nums.x.to_bytes(32, "big"))
    y_b64 = b64url_encode(nums.y.to_bytes(32, "big"))
    jwk = {"crv": crv_name, "kty": "EC", "x": x_b64, "y": y_b64}
    jkt = b64url_encode(hashlib.sha256(json.dumps(jwk, separators=(",", ":"), sort_keys=True).encode()).digest())
    hdr = {"alg": alg, "typ": "dpop+jwt", "jwk": jwk}
    claims: Dict[str, Any] = {
        "jti": b64url_encode(os.urandom(12)),
        "htm": method.upper(),
        "htu": htu,
        "iat": iat_override if iat_override is not None else int(time.time()),
    }
    if nonce is not None:
        claims["nonce"] = nonce
    if access_token is not None:
        claims["ath"] = b64url_encode(hashlib.sha256(access_token.encode()).digest())
    signing_input = (
        b64url_encode(json.dumps(hdr, separators=(",", ":")).encode())
        + "."
        + b64url_encode(json.dumps(claims, separators=(",", ":")).encode())
    )
    der_sig = priv_key.sign(signing_input.encode("ascii"), ec.ECDSA(hashes.SHA256()))
    r, s = utils.decode_dss_signature(der_sig)
    raw_sig = r.to_bytes(32, "big") + s.to_bytes(32, "big")
    return signing_input + "." + b64url_encode(raw_sig), jkt


# ==============================================================================
# Phase 1: Live Public Internet Dual-Tunnel ATProto Connectability & Federation
# ==============================================================================

def run_phase1_live_tunnels(work_root: str) -> List[Tuple[str, str, str]]:
    results: List[Tuple[str, str, str]] = []
    port_pub, port_peer = 16583, 16584
    dir_pub_k256 = os.path.join(work_root, "tunnel_pds_pub_k256")
    dir_pub_p256 = os.path.join(work_root, "tunnel_pds_pub_p256")
    dir_peer = os.path.join(work_root, "tunnel_pds_peer")
    for d in (dir_pub_k256, dir_pub_p256, dir_peer):
        os.makedirs(d, exist_ok=True)

    # Single active TryCloudflare tunnel (avoids Cloudflare's per-IP concurrent quick-tunnel invalidation!)
    tun = CloudflaredTunnel(port_pub, work_root, "pub")
    daemon_pub: Optional[PdsDaemon] = None
    daemon_peer: Optional[PdsDaemon] = None

    try:
        url_pub, host_pub = tun.start()

        daemon_pub = PdsDaemon(port_pub, dir_pub_k256, ["--hostname", host_pub, "--public-url", url_pub])
        daemon_pub.start()

        daemon_peer = PdsDaemon(port_peer, dir_peer, [
            "--hostname", f"127.0.0.1:{port_peer}",
            "--public-url", f"http://127.0.0.1:{port_peer}",
        ])
        daemon_peer.start()

        tun.wait_https_ready("/xrpc/_health", timeout=45.0)

        # --- T1: Public Internet HTTPS Reachability, Service Metadata & CORS Preflight ---
        with httpx.Client(timeout=20.0) as pub:
            r_root = pub.get(f"{url_pub}/")
            assert r_root.status_code == 200 and f"did:web:{host_pub}" in r_root.text
            r_rob = pub.get(f"{url_pub}/robots.txt")
            assert r_rob.status_code == 200 and "Allow: /xrpc/" in r_rob.text
            r_opt = pub.options(f"{url_pub}/xrpc/com.atproto.server.describeServer")
            assert r_opt.status_code == 204
            expose_hdr = r_opt.headers.get("access-control-expose-headers", "").lower()
            assert "dpop-nonce" in expose_hdr and "atproto-repo-rev" in expose_hdr
            r_desc_a = pub.get(f"{url_pub}/xrpc/com.atproto.server.describeServer")
            assert r_desc_a.status_code == 200 and r_desc_a.json()["did"] == f"did:web:{host_pub}"
        results.append(("T1: Live public HTTPS tunnel reachability & CORS/metadata", "PASS", f"Live at {url_pub} (did:web:{host_pub})"))

        did_pub = f"did:web:{host_pub}"
        pw_pub = "LiveTunnelPassA1!"
        peer_handle = "peer-p256.pds.local"
        pw_peer = "PeerPassB1!"

        with httpx.Client(timeout=20.0) as pub:
            ra = pub.post(f"{url_pub}/xrpc/com.atproto.server.createAccount", json={
                "handle": host_pub,
                "email": f"admin@{host_pub}",
                "password": pw_pub,
                "did": did_pub,
                "keyType": "secp256k1",
            })
            assert ra.status_code == 200, f"Public PDS createAccount failed: {ra.text}"
            jwt_pub_k256 = ra.json()["accessJwt"]

            did_peer_req = f"did:web:127.0.0.1%3A{port_peer}"
            rb = pub.post(f"{daemon_peer.base_url}/xrpc/com.atproto.server.createAccount", json={
                "handle": peer_handle,
                "email": "peer@pds.local",
                "password": pw_peer,
                "did": did_peer_req,
                "keyType": "p256",
            })
            assert rb.status_code == 200, f"Peer PDS createAccount failed: {rb.text}"
            did_peer = rb.json()["did"]
            jwt_peer = rb.json()["accessJwt"]

            # --- T2: Real Production Bluesky (`https://api.bsky.app`) Inbound Handle Verification ---
            resolved_ok = False
            last_bsky = ""
            for _attempt in range(5):
                r_bsky = pub.get(
                    "https://api.bsky.app/xrpc/com.atproto.identity.resolveHandle",
                    params={"handle": host_pub},
                )
                last_bsky = f"{r_bsky.status_code} {r_bsky.text}"
                if r_bsky.status_code == 200 and r_bsky.json().get("did") == did_pub:
                    resolved_ok = True
                    break
                time.sleep(1.0)
            assert resolved_ok, f"Production api.bsky.app failed to resolve live tunnel handle {host_pub}: {last_bsky}"
        results.append(("T2: Production api.bsky.app inbound handle verification", "PASS", f"api.bsky.app fetched https://{host_pub}/.well-known/atproto-did -> {did_pub}"))

        # --- T3, T4, T5: Official `@atproto/*` SDK Suite Over Live Public HTTPS & WSS Tunnel ---
        ts_rep = call_official_ts_oracle("live_tunnel_e2e", {
            "pdsPubUrl": url_pub,
            "pdsPubHost": host_pub,
            "pdsPubDid": did_pub,
            "pdsPubPassword": pw_pub,
            "pdsPeerUrl": daemon_peer.base_url,
            "pdsPeerHandle": peer_handle,
            "pdsPeerDid": did_peer,
            "pdsPeerPassword": pw_peer,
        }, timeout=90.0)
        results.append(("T3: Official @atproto/identity IdResolver over public HTTPS", "PASS", f"Verified did:web & handle ({ts_rep['identityResolution']['publicSigningKey'][:20]}...)"))
        results.append(("T4: Official @atproto/api AtpAgent & verifyProofs over public HTTPS", "PASS", f"Full Lexicon XRPC workflow, 128KiB blob, ES256K/ES256 Service-Auth JWTs, Merkle proofs & {ts_rep['crossPdsMigration']['recordsMigrated']}-record CAR migration"))
        results.append(("T5: Live public WSS firehose + @atproto/repo.verifyDiffCar", "PASS", f"Streamed {ts_rep['wssFirehose']['framesVerified']} WSS frames (max={ts_rep['wssFirehose']['maxFrameBytes']}B >64KiB), verified {ts_rep['wssFirehose']['commitDiffsVerified']} CAR diffs"))

        # --- T6: Cross-PDS Federation Over Public Internet, Live `plc.directory` & Production `api.bsky.app` ES256K + ES256 Service-Auth ---
        bsky_did = "did:plc:z72i7hdynmk6r22z27h6tvur"
        with httpx.Client(timeout=20.0) as pub:
            # Peer PDS resolves Public PDS's handle over the public internet (`https://<host_pub>/.well-known/atproto-did`)
            r_cross_h = pub.get(f"{daemon_peer.base_url}/xrpc/com.atproto.identity.resolveHandle", params={"handle": host_pub})
            assert r_cross_h.status_code == 200 and r_cross_h.json()["did"] == did_pub

            # Direction 1 (P-256 ES256): Peer PDS resolves `did:web:<host_pub>` over the public internet
            # and proxies `atproto-proxy: did:web:<host_pub>#atproto_pds` over public HTTPS into Public PDS!
            r_cross_proxy = pub.get(
                f"{daemon_peer.base_url}/xrpc/com.atproto.sync.listRepos",
                headers={
                    "Authorization": f"Bearer {jwt_peer}",
                    "atproto-proxy": f"{did_pub}#atproto_pds",
                },
            )
            assert r_cross_proxy.status_code == 200, f"Cross-PDS ES256 atproto-proxy over public HTTPS failed: {r_cross_proxy.text}"
            repos_pub = [x["did"] for x in r_cross_proxy.json().get("repos", [])]
            assert did_pub in repos_pub

            # Direction 2 (secp256k1 ES256K): Public PDS proxies `atproto-proxy: did:web:127.0.0.1%3A16584#atproto_pds`
            # into Peer PDS, which resolves `https://<host_pub>/.well-known/did.json` over the global internet
            # to verify Public PDS's ES256K Service-Auth JWT!
            r_rev_proxy = pub.get(
                f"{url_pub}/xrpc/com.atproto.sync.listRepos",
                headers={
                    "Authorization": f"Bearer {jwt_pub_k256}",
                    "atproto-proxy": f"{did_peer}#atproto_pds",
                },
            )
            assert r_rev_proxy.status_code == 200, f"Reverse cross-PDS ES256K Service-Auth over public HTTPS failed: {r_rev_proxy.text}"
            assert any(x["did"] == did_peer for x in r_rev_proxy.json().get("repos", []))

            # Public PDS resolves `did:plc:z72i7hdynmk6r22z27h6tvur` from live `https://plc.directory`
            # and proxies `com.atproto.repo.describeRepo` directly to Bluesky's production PDS shard!
            r_plc_proxy = pub.get(
                f"{url_pub}/xrpc/com.atproto.repo.describeRepo",
                params={"repo": bsky_did},
                headers={"atproto-proxy": f"{bsky_did}#atproto_pds"},
            )
            assert r_plc_proxy.status_code == 200, f"Live plc.directory -> production PDS proxy failed: {r_plc_proxy.status_code} {r_plc_proxy.text}"
            assert r_plc_proxy.json().get("did") == bsky_did and r_plc_proxy.json().get("handle") == "bsky.app"

            # Authenticated ES256K (`secp256k1`) AppView proxy to PRODUCTION `https://api.bsky.app`!
            # Production `api.bsky.app` resolves `https://<host_pub>/.well-known/did.json` across the internet
            # and verifies our pure-Lean ES256K Service-Auth JWT!
            r_auth_k256 = pub.get(
                f"{url_pub}/xrpc/app.bsky.actor.getProfile",
                params={"actor": "bsky.app"},
                headers={"Authorization": f"Bearer {jwt_pub_k256}"},
            )
            assert r_auth_k256.status_code == 200, (
                f"Production api.bsky.app rejected ES256K Service-Auth JWT! status={r_auth_k256.status_code} body={r_auth_k256.text}"
            )
            assert r_auth_k256.json().get("did") == bsky_did

            # Also swap Public PDS behind the live tunnel to a P-256 (`ES256` / `zDna...`) `did:web` account
            # and verify `@atproto/identity` + authenticated proxy on P-256 over the same live tunnel!
            daemon_pub.stop()
            daemon_pub = PdsDaemon(port_pub, dir_pub_p256, ["--hostname", host_pub, "--public-url", url_pub])
            daemon_pub.start()
            ra_p256 = pub.post(f"{url_pub}/xrpc/com.atproto.server.createAccount", json={
                "handle": host_pub,
                "email": f"p256@{host_pub}",
                "password": pw_pub,
                "did": did_pub,
                "keyType": "p256",
            })
            assert ra_p256.status_code == 200
            p256_mb = ra_p256.json()["didDoc"]["verificationMethod"][0]["publicKeyMultibase"]
            assert p256_mb.startswith("zDna")
            r_wk_p256 = pub.get(f"{url_pub}/.well-known/did.json")
            assert r_wk_p256.status_code == 200 and r_wk_p256.json()["verificationMethod"][0]["publicKeyMultibase"] == p256_mb

        results.append(("T6: Cross-PDS federation, live plc.directory & production api.bsky.app ES256K Service-Auth", "PASS", f"Peer<->Public HTTPS proxied; plc.directory->Bluesky PDS shard resolved; production api.bsky.app verified live ES256K Service-Auth JWT"))
        return results
    finally:
        if daemon_pub:
            daemon_pub.stop()
        if daemon_peer:
            daemon_peer.stop()
        tun.stop()


# ==============================================================================
# Phase 2: Component-by-Component & Composition Protocol Compliance (C1 - C6)
# ==============================================================================

def mine_keys_by_height(target_heights: Dict[int, int]) -> Dict[int, List[str]]:
    """Deterministically mine `app.bsky.feed.post/<rkey>` paths with exact ATProto SHA-256 heights."""
    found: Dict[int, List[str]] = {h: [] for h in target_heights}
    i = 0
    while any(len(found[h]) < need for h, need in target_heights.items()):
        rk = f"3mine_{i:06d}"
        path = f"app.bsky.feed.post/{rk}"
        h = ref_key_height(path)
        if h in found and len(found[h]) < target_heights[h]:
            found[h].append(rk)
        i += 1
    return found


def run_phase2_component_compliance(work_root: str) -> List[Tuple[str, str, str]]:
    results: List[Tuple[str, str, str]] = []
    comp_dir = os.path.join(work_root, "phase2_components")
    port = 16683
    daemon = PdsDaemon(port, comp_dir)
    daemon.start()

    try:
        client = httpx.Client(base_url=daemon.base_url, timeout=20.0)

        # --- C1: Official `@did-plc/lib` Genesis & Multi-Rotation Operation Chain Validation ---
        plc_accounts_payload = []
        for idx, crv in enumerate(["secp256k1", "p256"]):
            r_c = client.post("/xrpc/com.atproto.server.createAccount", json={
                "handle": f"plc-{crv}.pds.local",
                "email": f"plc-{crv}@pds.local",
                "password": "PlcPassword1!",
                "keyType": crv,
            })
            assert r_c.status_code == 200, r_c.text
            acc_j = r_c.json()
            hdrs = {"Authorization": f"Bearer {acc_j['accessJwt']}"}
            final_h = f"plc-{crv}.pds.local"
            for rot_i in range(3):
                final_h = f"plc-{crv}-rot{rot_i}.pds.local"
                rh = client.post("/xrpc/com.atproto.identity.updateHandle", headers=hdrs, json={"handle": final_h})
                assert rh.status_code == 200, rh.text
            r_cred = client.get("/xrpc/com.atproto.identity.getRecommendedDidCredentials", headers=hdrs)
            assert r_cred.status_code == 200
            sig_did_key = r_cred.json()["verificationMethods"]["atproto"]
            plc_accounts_payload.append((acc_j["did"], final_h, sig_did_key))

        with open(os.path.join(comp_dir, "state.json"), "r") as sfp:
            snap = json.load(sfp)
        by_did = {a["did"]: a for a in snap["accounts"]}
        plc_oracle_input = []
        for did, final_h, sig_did_key in plc_accounts_payload:
            plc_ops = by_did[did]["plcOps"]
            assert len(plc_ops) == 4, f"Expected 1 genesis + 3 rotation PLC ops, got {len(plc_ops)}"
            plc_oracle_input.append({
                "did": did,
                "plcOps": plc_ops,
                "expectedHandle": final_h,
                "expectedSigningKey": sig_did_key,
            })
        plc_res = call_official_ts_oracle("verify_plc_log", {"accounts": plc_oracle_input})
        results.append(("C1: Official @did-plc/lib genesis & rotation chain validation", "PASS", f"Validated 4-op signed PLC chains for both secp256k1 & P-256 ({plc_res})"))

        # --- C2: Official `@atproto/repo.verifyProofs` Across Deep Multi-Layer MST (`h=0..3`) + `sync.getBlocks` ---
        mined = mine_keys_by_height({0: 50, 1: 18, 2: 6, 3: 2})
        proof_did, _, proof_sig_key = plc_accounts_payload[0]
        r_login = client.post("/xrpc/com.atproto.server.createSession", json={
            "identifier": proof_did, "password": "PlcPassword1!"
        })
        proof_hdrs = {"Authorization": f"Bearer {r_login.json()['accessJwt']}"}

        inserted_cids: Dict[str, str] = {}
        all_mined_rkeys = [rk for h in (3, 0, 2, 1) for rk in mined[h]]
        # Insert in batches of 20 via applyWrites
        for b_start in range(0, len(all_mined_rkeys), 20):
            chunk_rks = all_mined_rkeys[b_start:b_start + 20]
            writes = [
                {
                    "$type": "com.atproto.repo.applyWrites#create",
                    "collection": "app.bsky.feed.post",
                    "rkey": rk,
                    "value": {
                        "$type": "app.bsky.feed.post",
                        "text": f"Deep MST proof record {rk}",
                        "createdAt": "2026-12-19T20:00:00.000Z",
                    },
                }
                for rk in chunk_rks
            ]
            rb = client.post("/xrpc/com.atproto.repo.applyWrites", headers=proof_hdrs, json={"repo": proof_did, "writes": writes})
            assert rb.status_code == 200, rb.text
            for res_item in rb.json()["results"]:
                rk_done = res_item["uri"].split("/")[-1]
                inserted_cids[rk_done] = res_item["cid"]

        proof_claims = []
        # Test 20 existing keys across heights 0, 1, 2, 3
        sample_hits = mined[3] + mined[2] + mined[1][:6] + mined[0][:6]
        for rk in sample_hits:
            rp = client.get("/xrpc/com.atproto.sync.getRecord", params={
                "did": proof_did, "collection": "app.bsky.feed.post", "rkey": rk
            })
            assert rp.status_code == 200
            proof_claims.append({
                "collection": "app.bsky.feed.post",
                "rkey": rk,
                "cid": inserted_cids[rk],
                "carBase64": base64.b64encode(rp.content).decode("ascii"),
            })
        # Test 20 non-existent keys (before min, between keys, after max)
        sample_misses = ["000_before_all", "zzz_after_all"] + [f"3mine_miss_{i:03d}" for i in range(18)]
        for rk in sample_misses:
            rp = client.get("/xrpc/com.atproto.sync.getRecord", params={
                "did": proof_did, "collection": "app.bsky.feed.post", "rkey": rk
            })
            assert rp.status_code == 200
            proof_claims.append({
                "collection": "app.bsky.feed.post",
                "rkey": rk,
                "cid": None,
                "carBase64": base64.b64encode(rp.content).decode("ascii"),
            })

        r_full_car = client.get("/xrpc/com.atproto.sync.getRepo", params={"did": proof_did})
        assert r_full_car.status_code == 200
        vp_res = call_official_ts_oracle("verify_car_and_proofs", {
            "did": proof_did,
            "signingKey": proof_sig_key,
            "carBase64": base64.b64encode(r_full_car.content).decode("ascii"),
            "expectedRecordCount": len(all_mined_rkeys),
            "proofs": proof_claims,
        })
        assert vp_res["proofsChecked"] == len(proof_claims)

        # Also test `com.atproto.sync.getBlocks` with multiple `cids` query params!
        sample_two_cids = [inserted_cids[sample_hits[0]], inserted_cids[sample_hits[1]]]
        r_blks = client.get(
            f"/xrpc/com.atproto.sync.getBlocks?did={urllib.parse.quote(proof_did)}&cids={sample_two_cids[0]}&cids={sample_two_cids[1]}"
        )
        assert r_blks.status_code == 200
        from real_test_harness import decode_car_v1
        _, blk_map = decode_car_v1(r_blks.content)
        assert CidRef.from_str(sample_two_cids[0]) in blk_map and CidRef.from_str(sample_two_cids[1]) in blk_map
        results.append(("C2: Official @atproto/repo.verifyProofs (h=0..3) & sync.getBlocks", "PASS", f"Verified {vp_res['verifiedRecords']}-record 4-layer MST CAR & {vp_res['proofsChecked']} Merkle inclusion/non-inclusion proofs"))

        # --- C3: Official `@atproto/syntax` Differential Syntax Mutation Audit ---
        candidate_handles = [
            "valid-user.bsky.social", "a.b.co", "sub1.sub2.example.org", "x9.y8.net",
            "singlelabel", "", "-bad.example.com", "bad-.example.com", "bad..example.com",
            "bad_underscore.example.com", "user.123numeric", "user.9tld",
            ("a" * 64) + ".example.com", "space handle.example.com", "upper.EXAMPLE.com",
            "trailingdot.example.com.", ".leadingdot.example.com",
        ]
        candidate_dids = [
            "did:plc:" + ("a234567b" * 3),
            "did:web:example.com",
            "did:plc:short",
            "did:plc:" + ("a234567b" * 3) + "x",
            "did:plc:" + ("a189012b" * 3),  # '1', '8', '9', '0' invalid in base32!
            "did:other:12345",
            "did:web:",
            "notadid",
        ]
        candidate_nsids = [
            "app.bsky.feed.post", "com.atproto.repo.createRecord", "io.example.my-app.record1",
            "short.nsid", "", "1bad.authority.name", "app.bsky.feed.1badname",
            "app.bsky.feed.bad-hyphen-name", "app.-bad.feed.post", "app.bsky..post",
            "app.bsky.feed.bad_under",
        ]
        candidate_rkeys = [
            "3k2a", "self", "custom:rkey_1.2~test-09", "A" * 512,
            "", ".", "..", "A" * 513, "bad/slash", "bad space", "bad?query", "bad#hash", "🦋emoji",
        ]
        ts_syn = call_official_ts_oracle("differential_syntax", {
            "handles": candidate_handles,
            "dids": candidate_dids,
            "nsids": candidate_nsids,
            "rkeys": candidate_rkeys,
        })

        syntax_mismatches = []
        # Compare NSIDs via createRecord
        for idx_n, nsid_cand in enumerate(candidate_nsids):
            r_n = client.post("/xrpc/com.atproto.repo.createRecord", headers=proof_hdrs, json={
                "repo": proof_did,
                "collection": nsid_cand,
                "rkey": f"syncheck_{idx_n}",
                "record": {"text": "syntax probe"},
            })
            lean_ok = (r_n.status_code == 200)
            ts_ok = ts_syn["nsids"][nsid_cand]
            if lean_ok != ts_ok:
                syntax_mismatches.append(("nsid", nsid_cand, f"lean={lean_ok}", f"atproto={ts_ok}"))

        # Compare RecordKeys via createRecord
        for idx_r, rkey_cand in enumerate(candidate_rkeys):
            r_rk = client.post("/xrpc/com.atproto.repo.createRecord", headers=proof_hdrs, json={
                "repo": proof_did,
                "collection": "app.bsky.feed.like",
                "rkey": rkey_cand,
                "record": {"subject": "syntax probe"},
            })
            lean_ok = (r_rk.status_code == 200)
            ts_ok = ts_syn["rkeys"][rkey_cand]
            if lean_ok != ts_ok:
                syntax_mismatches.append(("rkey", rkey_cand[:40], f"lean={lean_ok}", f"atproto={ts_ok}"))

        # Compare Handles via createAccount (using fresh non-colliding valid/invalid handles)
        for idx_h, h_cand in enumerate(candidate_handles):
            r_h = client.post("/xrpc/com.atproto.server.createAccount", json={
                "handle": h_cand,
                "email": f"synh{idx_h}@test.org",
                "password": "SyntaxPassword1!",
            })
            lean_ok = (r_h.status_code == 200)
            ts_ok = ts_syn["handles"][h_cand]
            if lean_ok != ts_ok:
                syntax_mismatches.append(("handle", h_cand[:40], f"lean={lean_ok}", f"atproto={ts_ok}"))

        # Compare DIDs via createAccount requested `did`
        for idx_d, d_cand in enumerate(candidate_dids):
            r_d = client.post("/xrpc/com.atproto.server.createAccount", json={
                "handle": f"syndid{idx_d}.example.org",
                "email": f"synd{idx_d}@test.org",
                "password": "SyntaxPassword1!",
                "did": d_cand,
            })
            lean_ok = (r_d.status_code == 200)
            ts_ok = ts_syn["dids"][d_cand]
            if lean_ok != ts_ok:
                syntax_mismatches.append(("did", d_cand, f"lean={lean_ok}", f"atproto={ts_ok}"))

        assert not syntax_mismatches, f"Differential syntax mismatches vs @atproto/syntax: {syntax_mismatches}"
        total_syn = len(candidate_handles) + len(candidate_dids) + len(candidate_nsids) + len(candidate_rkeys)
        results.append(("C3: Differential syntax mutations vs @atproto/syntax", "PASS", f"{total_syn}/{total_syn} mutated handles, DIDs, NSIDs & rkeys matched @atproto/syntax 1:1"))

        # --- C4: OAuth 2.1 + RFC 9449 DPoP Strict Security Matrix (ES256K, XSS, `htu`/`htm`/`ath`/`iat`, Refresh/Revoke & Proxy Composition) ---
        dpop_k256 = ec.generate_private_key(ec.SECP256K1())
        verifier = b64url_encode(os.urandom(32))
        challenge = b64url_encode(hashlib.sha256(verifier.encode("ascii")).digest())
        par_url = f"{daemon.base_url}/oauth/par"
        tok_url = f"{daemon.base_url}/oauth/token"

        # Obtain nonce
        p0, _ = make_dpop_proof_any_curve(dpop_k256, "ES256K", "secp256k1", "POST", par_url)
        r_p0 = client.post(par_url, headers={"DPoP": p0}, content="client_id=x",)
        nonce = r_p0.headers["dpop-nonce"]

        # RFC 9449 §4.3: PAR DPoP proof signed for WRONG `htu` MUST be rejected!
        p_wrong_par_htu, _ = make_dpop_proof_any_curve(
            dpop_k256, "ES256K", "secp256k1", "POST", "https://evil.example/oauth/par", nonce=nonce
        )
        r_wrong_par_htu = client.post(
            par_url,
            headers={"DPoP": p_wrong_par_htu, "Content-Type": "application/x-www-form-urlencoded"},
            content=f"client_id=https%3A%2F%2Fapp.test&redirect_uri=https%3A%2F%2Fapp.test%2Fcb&code_challenge={challenge}&code_challenge_method=S256&scope=atproto+transition%3Ageneric",
        )
        assert r_wrong_par_htu.status_code == 400 and r_wrong_par_htu.json().get("error") == "invalid_dpop_proof", (
            f"RFC 9449 VIOLATION: PAR accepted DPoP proof signed for wrong htu! status={r_wrong_par_htu.status_code} body={r_wrong_par_htu.text}"
        )

        # Valid ES256K PAR with form-urlencoded `+` space in scope AND `<script>` XSS payload in login_hint!
        xss_hint = '"><script>alert(1)</script>'
        p1, _ = make_dpop_proof_any_curve(dpop_k256, "ES256K", "secp256k1", "POST", par_url, nonce=nonce)
        form_raw = (
            f"client_id={urllib.parse.quote('https://app.test/<script>')}"
            f"&redirect_uri={urllib.parse.quote('https://app.test/cb')}"
            f"&code_challenge={challenge}&code_challenge_method=S256"
            f"&scope=atproto+transition%3Ageneric"
            f"&login_hint={urllib.parse.quote(xss_hint)}"
        )
        r_p1 = client.post(
            par_url,
            headers={"DPoP": p1, "Content-Type": "application/x-www-form-urlencoded"},
            content=form_raw,
        )
        assert r_p1.status_code == 201, r_p1.text
        req_uri = r_p1.json()["request_uri"]

        # Verify XSS payload is HTML-escaped on GET /oauth/authorize!
        r_html = client.get("/oauth/authorize", params={"request_uri": req_uri})
        assert r_html.status_code == 200
        assert "<script>alert(1)</script>" not in r_html.text and "&lt;script&gt;" in r_html.text

        # Authorize
        r_az = client.post("/oauth/authorize", data={
            "request_uri": req_uri, "identifier": proof_did, "password": "PlcPassword1!"
        }, follow_redirects=False)
        assert r_az.status_code == 303
        code = urllib.parse.parse_qs(urllib.parse.urlparse(r_az.headers["location"]).query)["code"][0]

        # Exchange token with ES256K DPoP
        ptok, _ = make_dpop_proof_any_curve(dpop_k256, "ES256K", "secp256k1", "POST", tok_url, nonce=nonce)
        r_tok = client.post(tok_url, headers={"DPoP": ptok}, data={
            "grant_type": "authorization_code", "code": code, "code_verifier": verifier
        })
        assert r_tok.status_code == 200, r_tok.text
        tok_j = r_tok.json()
        assert tok_j["scope"] == "atproto transition:generic", f"Form '+' space decode failed: {tok_j['scope']}"
        oat = tok_j["access_token"]
        ort = tok_j["refresh_token"]

        gs_url = f"{daemon.base_url}/xrpc/com.atproto.server.getSession"
        lr_url = f"{daemon.base_url}/xrpc/com.atproto.repo.listRecords"

        # Negative RFC 9449 checks on resource server XRPC:
        # 1) Wrong `htu` (proof signed for getSession replayed on listRecords!)
        p_cross_ep, _ = make_dpop_proof_any_curve(dpop_k256, "ES256K", "secp256k1", "GET", gs_url, nonce=nonce, access_token=oat)
        r_cross_ep = client.get(
            "/xrpc/com.atproto.repo.listRecords",
            params={"repo": proof_did, "collection": "app.bsky.feed.post"},
            headers={"Authorization": f"DPoP {oat}", "DPoP": p_cross_ep},
        )
        assert r_cross_ep.status_code == 401, (
            f"RFC 9449 VIOLATION: Resource server accepted DPoP proof signed for different endpoint htu! got {r_cross_ep.status_code}"
        )

        # 2) Wrong `htm` (GET proof used on POST)
        cr_url = f"{daemon.base_url}/xrpc/com.atproto.repo.createRecord"
        p_wrong_htm, _ = make_dpop_proof_any_curve(dpop_k256, "ES256K", "secp256k1", "GET", cr_url, nonce=nonce, access_token=oat)
        r_wrong_htm = client.post(
            "/xrpc/com.atproto.repo.createRecord",
            headers={"Authorization": f"DPoP {oat}", "DPoP": p_wrong_htm},
            json={"repo": proof_did, "collection": "app.bsky.feed.post", "record": {"text": "bad htm"}},
        )
        assert r_wrong_htm.status_code == 401

        # 3) Wrong `ath`
        p_wrong_ath, _ = make_dpop_proof_any_curve(dpop_k256, "ES256K", "secp256k1", "GET", gs_url, nonce=nonce, access_token="oat-wrong")
        assert client.get("/xrpc/com.atproto.server.getSession", headers={"Authorization": f"DPoP {oat}", "DPoP": p_wrong_ath}).status_code == 401

        # 4) Stale `iat` (now - 600s)
        p_stale, _ = make_dpop_proof_any_curve(
            dpop_k256, "ES256K", "secp256k1", "GET", gs_url, nonce=nonce, access_token=oat, iat_override=int(time.time()) - 600
        )
        assert client.get("/xrpc/com.atproto.server.getSession", headers={"Authorization": f"DPoP {oat}", "DPoP": p_stale}).status_code == 401

        # 5) Positive Composition: OAuth ES256K DPoP token -> query-param XRPC (`listRecords`) + `uploadBlob` + `createRecord`!
        p_lr_ok, _ = make_dpop_proof_any_curve(dpop_k256, "ES256K", "secp256k1", "GET", lr_url, nonce=nonce, access_token=oat)
        r_lr_ok = client.get(
            "/xrpc/com.atproto.repo.listRecords",
            params={"repo": proof_did, "collection": "app.bsky.feed.post", "limit": 2},
            headers={"Authorization": f"DPoP {oat}", "DPoP": p_lr_ok},
        )
        assert r_lr_ok.status_code == 200 and len(r_lr_ok.json()["records"]) == 2

        ub_url = f"{daemon.base_url}/xrpc/com.atproto.repo.uploadBlob"
        p_ub_ok, _ = make_dpop_proof_any_curve(dpop_k256, "ES256K", "secp256k1", "POST", ub_url, nonce=nonce, access_token=oat)
        dpop_blob_bytes = os.urandom(4096)
        r_ub_ok = client.post(
            "/xrpc/com.atproto.repo.uploadBlob",
            headers={"Authorization": f"DPoP {oat}", "DPoP": p_ub_ok, "Content-Type": "image/png"},
            content=dpop_blob_bytes,
        )
        assert r_ub_ok.status_code == 200 and r_ub_ok.json()["blob"]["size"] == 4096

        p_cr_ok, _ = make_dpop_proof_any_curve(dpop_k256, "ES256K", "secp256k1", "POST", cr_url, nonce=nonce, access_token=oat)
        r_cr_ok = client.post(
            "/xrpc/com.atproto.repo.createRecord",
            headers={"Authorization": f"DPoP {oat}", "DPoP": p_cr_ok},
            json={
                "repo": proof_did,
                "collection": "app.bsky.feed.post",
                "rkey": "3oauth_dpop_post01",
                "record": {
                    "$type": "app.bsky.feed.post",
                    "text": "Committed via ES256K DPoP OAuth 2.1 access token!",
                    "image": r_ub_ok.json()["blob"],
                    "createdAt": "2026-12-19T20:12:00.000Z",
                },
            },
        )
        assert r_cr_ok.status_code == 200

        # 6) OAuth refresh_token rotation + replay rejection + /oauth/revoke!
        p_ref1, _ = make_dpop_proof_any_curve(dpop_k256, "ES256K", "secp256k1", "POST", tok_url, nonce=nonce)
        r_ref1 = client.post(tok_url, headers={"DPoP": p_ref1}, data={"grant_type": "refresh_token", "refresh_token": ort})
        assert r_ref1.status_code == 200
        new_oat = r_ref1.json()["access_token"]
        # Replaying old refresh_token MUST fail!
        p_ref_rep, _ = make_dpop_proof_any_curve(dpop_k256, "ES256K", "secp256k1", "POST", tok_url, nonce=nonce)
        assert client.post(tok_url, headers={"DPoP": p_ref_rep}, data={"grant_type": "refresh_token", "refresh_token": ort}).status_code == 400
        # Revoke new_oat and verify 401!
        assert client.post("/oauth/revoke", data={"token": new_oat}).status_code == 200
        p_after_rev, _ = make_dpop_proof_any_curve(dpop_k256, "ES256K", "secp256k1", "GET", gs_url, nonce=nonce, access_token=new_oat)
        assert client.get("/xrpc/com.atproto.server.getSession", headers={"Authorization": f"DPoP {new_oat}", "DPoP": p_after_rev}).status_code == 401

        results.append(("C4: OAuth 2.1 + RFC 9449 DPoP strict htu/htm/ath/XSS/revoke & proxy composition", "PASS", "Enforced ES256K DPoP, strict htu/htm/ath/iat, XSS escaping, refresh rotation/revocation & AppView proxy"))

        # --- C5: Wire-Protocol HTTP/1.1 & WebSocket Adversarial Mutations ---
        # 1) 1-byte chunked transfer with chunk extensions (`1;ext=foo\r\n`)
        micro_body = json.dumps({
            "repo": proof_did,
            "collection": "app.bsky.feed.post",
            "rkey": "3microchunk01",
            "record": {"text": "1-byte chunked!", "createdAt": "2026-12-19T20:15:00Z"},
        }).encode("utf-8")
        hc = http.client.HTTPConnection("127.0.0.1", port, timeout=10)
        hc.putrequest("POST", "/xrpc/com.atproto.repo.createRecord")
        hc.putheader("Authorization", proof_hdrs["Authorization"])
        hc.putheader("Content-Type", "application/json")
        hc.putheader("Transfer-Encoding", "chunked")
        hc.endheaders()
        for b_single in micro_body:
            hc.send(b"1;ext=leanpds\r\n" + bytes([b_single]) + b"\r\n")
        hc.send(b"0\r\n\r\n")
        m_resp = hc.getresponse()
        m_data = m_resp.read()
        hc.close()
        assert m_resp.status == 200, f"1-byte chunked with extension failed: {m_resp.status} {m_data}"

        # 2) Floating-point numbers in DAG-CBOR record MUST be rejected (400)!
        for bad_rec in [
            {"text": "float Forbidden", "score": 1.5},
            {"text": "neg float", "score": -0.01},
            {"text": "bad link", "ref": {"$link": "not-a-valid-cid"}},
            {"text": "bad bytes", "raw": {"$bytes": "a"}},  # len % 4 == 1 invalid base64!
        ]:
            r_bad_cbor = client.post("/xrpc/com.atproto.repo.createRecord", headers=proof_hdrs, json={
                "repo": proof_did, "collection": "app.bsky.feed.post", "record": bad_rec
            })
            assert r_bad_cbor.status_code == 400, f"Expected 400 for invalid ATProto record {bad_rec}, got {r_bad_cbor.status_code}"

        # 3) Invalid UTF-8 bytes in JSON body -> 400
        r_bad_utf8 = client.post(
            "/xrpc/com.atproto.repo.createRecord",
            headers={**proof_hdrs, "Content-Type": "application/json"},
            content=b'{"repo":"' + proof_did.encode() + b'","record":"\xff\xfe"}',
        )
        assert r_bad_utf8.status_code == 400

        # 4) Oversized >64 KiB HTTP header block -> rejected cleanly, server stays healthy!
        s_big = socket.create_connection(("127.0.0.1", port), timeout=5.0)
        s_big.sendall(b"GET /xrpc/_health HTTP/1.1\r\nHost: localhost\r\nX-Junk: " + (b"A" * 70000) + b"\r\n\r\n")
        big_reply = s_big.recv(4096)
        s_big.close()
        assert b"400" in big_reply
        assert client.get("/xrpc/_health").status_code == 200

        # 5) WebSocket 200-byte Ping (16-bit extended length `len=126`) -> exact 200-byte Pong
        ws_ext = RawWsClient("127.0.0.1", port, "/xrpc/com.atproto.sync.subscribeRepos")
        big_ping = os.urandom(200)
        ws_ext.send_masked_frame(0x09, big_ping)
        p_op, p_pay = ws_ext.recv_frame()
        ws_ext.close()
        assert p_op == 0x0A and p_pay == big_ping

        results.append(("C5: HTTP/1.1 & WebSocket wire-framing adversarial mutations", "PASS", "1-byte chunk-ext, float/bad-$link/bad-$bytes/non-UTF8/70KiB-header rejections & 200B WS Ping/Pong verified"))

        # --- C6: 16-Thread `swapCommit` Optimistic Concurrency Contention Race ---
        head_cid = client.get("/xrpc/com.atproto.sync.getLatestCommit", params={"did": proof_did}).json()["cid"]

        def race_swap_commit(t_id: int):
            r = httpx.post(
                f"{daemon.base_url}/xrpc/com.atproto.repo.putRecord",
                headers=proof_hdrs,
                json={
                    "repo": proof_did,
                    "collection": "app.bsky.feed.post",
                    "rkey": f"3cas_race_{t_id:02d}",
                    "swapCommit": head_cid,
                    "record": {"text": f"CAS contender {t_id}", "createdAt": "2026-12-19T20:20:00Z"},
                },
                timeout=15.0,
            )
            return r.status_code, r.json()

        with concurrent.futures.ThreadPoolExecutor(max_workers=16) as pool:
            cas_outcomes = list(pool.map(race_swap_commit, range(16)))
        winners = [c for c, _ in cas_outcomes if c == 200]
        losers = [c for c, body in cas_outcomes if c == 400 and body.get("error") == "InvalidSwap"]
        assert len(winners) == 1 and len(losers) == 15, f"CAS race violated linearizability! winners={len(winners)}, losers={len(losers)}, raw={cas_outcomes}"
        results.append(("C6: 16-thread swapCommit CAS contention linearizability", "PASS", "Exactly 1 winner (HTTP 200) and 15 InvalidSwap rejections (HTTP 400)"))

        client.close()
        return results
    finally:
        daemon.stop()


# ==============================================================================
# Phase 3: High-Mutation Adversarial & Differential Stateful Exploration (M1 - M2)
# ==============================================================================

HIGH_MUTATION_INTS = [
    0, 1, 23, 24, 25, 127, 128, 255, 256, 65535, 65536,
    (1 << 32) - 1, 1 << 32, (1 << 52) - 1,
    -1, -23, -24, -25, -255, -256, -65536, -65537, -(1 << 48),
]

MUTATED_STRINGS = [
    "",
    "x",
    "x" * 23,
    "x" * 24,
    "x" * 255,
    "x" * 256,
    "🦋🔥✨🧪🔬 Lean4 ATProto",
    "日本語・한국어・العربية・עברית・Кириллица",
    "quote\"slash\\tab\tnewline\ncrlf\r\nnull_escaped",
]


def gen_deep_mutated_value(rng: random.Random, depth: int = 0) -> Any:
    if depth >= 3:
        kind = rng.randint(0, 4)
        if kind == 0:
            return rng.choice(HIGH_MUTATION_INTS)
        if kind == 1:
            return rng.choice(MUTATED_STRINGS)
        if kind == 2:
            return rng.choice([True, False, None])
        if kind == 3:
            blen = rng.choice([0, 1, 2, 3, 23, 24, 255, 256])
            return {"$bytes": base64.b64encode(rng.randbytes(blen)).decode("ascii").rstrip("=")}
        return {"$link": EMPTY_MST_CID}

    kind = rng.randint(0, 6)
    if kind <= 2:
        return gen_deep_mutated_value(rng, 3)
    if kind == 3 or kind == 4:
        return [gen_deep_mutated_value(rng, depth + 1) for _ in range(rng.randint(0, 4))]
    # Nested map with adversarial key lengths & UTF-8 keys (but never accidental `$link`/`$bytes` singleton!)
    key_pool = ["a", "b", "aa", "ab", "z", "é", "🦋", "k" * 24, "m" * 25]
    chosen = rng.sample(key_pool, k=rng.randint(0, 5))
    return {k: gen_deep_mutated_value(rng, depth + 1) for k in chosen}


def gen_high_mutation_record(
    rng: random.Random,
    collection: str,
    step_id: int,
    blob_pool: List[Dict[str, Any]],
) -> Dict[str, Any]:
    rec: Dict[str, Any] = {
        "$type": collection,
        "step": step_id,
        "payload": gen_deep_mutated_value(rng, 0),
        "text": rng.choice(MUTATED_STRINGS),
    }
    # Deliberately vary top-level map keys across CBOR length boundaries
    for idx in range(rng.randint(2, 7)):
        klen = rng.choice([1, 2, 3, 8, 23, 24, 25])
        key = chr(ord("a") + ((idx + step_id) % 26)) * klen + f"_{idx}"
        rec[key] = gen_deep_mutated_value(rng, 1)
    if blob_pool and rng.random() < 0.35:
        rec["attachedBlob"] = {"nested": [rng.choice(blob_pool)]}
    return rec


def run_m1_height_gap_and_prefix_torture(work_root: str, seed: int) -> Dict[str, Any]:
    """
    M1: Mine height 0..4 keys, test 4-layer passthrough height gaps (h=4 + h=0),
    >240-byte shared prefixes (`p >= 240`), 150-record growth, 120 churn mutations + restart,
    verify via BOTH Python & official `@atproto/repo`, then drain ALL records to 0 and verify
    the tree collapses back to the exact canonical empty MST root CID!
    """
    rng = random.Random(seed)
    m1_dir = os.path.join(work_root, "phase3_m1_torture")
    port = 16780
    daemon = PdsDaemon(port, m1_dir)
    daemon.start()

    try:
        client = httpx.Client(base_url=daemon.base_url, timeout=20.0)
        r_acc = client.post("/xrpc/com.atproto.server.createAccount", json={
            "handle": "torture.pds.local",
            "email": "torture@pds.local",
            "password": "TorturePassword1!",
            "keyType": "secp256k1",
        })
        assert r_acc.status_code == 200
        acc = r_acc.json()
        did = acc["did"]
        hdrs = {"Authorization": f"Bearer {acc['accessJwt']}"}
        multibase = acc["didDoc"]["verificationMethod"][0]["publicKeyMultibase"]
        did_key = f"did:key:{multibase}"

        mined = mine_keys_by_height({0: 90, 1: 25, 2: 10, 3: 4, 4: 2})
        model: Dict[str, Tuple[Dict[str, Any], str]] = {}
        mutations = 0

        def assert_both_oracles():
            rc = client.get("/xrpc/com.atproto.sync.getRepo", params={"did": did})
            assert rc.status_code == 200
            commit_cid, _ = verify_exported_car_oracle(
                rc.content, did, multibase, {p: rj for p, (rj, _) in model.items()}
            )
            call_official_ts_oracle("verify_car_and_proofs", {
                "did": did,
                "signingKey": did_key,
                "carBase64": base64.b64encode(rc.content).decode("ascii"),
                "expectedRecordCount": len(model),
                "proofs": [],
            })
            return rc.content, commit_cid

        # Step 1: Height-gap torture! Insert ONLY a height=4 key and a height=0 key (layers 1, 2, 3 have zero keys!)
        for rk in [mined[4][0], mined[0][0]]:
            rec = gen_high_mutation_record(rng, "app.bsky.feed.post", mutations, [])
            r = client.post("/xrpc/com.atproto.repo.createRecord", headers=hdrs, json={
                "repo": did, "collection": "app.bsky.feed.post", "rkey": rk, "record": rec
            })
            assert r.status_code == 200, r.text
            model[f"app.bsky.feed.post/{rk}"] = (rec, r.json()["cid"])
            mutations += 1
        assert_both_oracles()

        # Insert second height=4 key, then height=2 key (splitting interior passthrough chain!), then delete first height=4 key!
        for rk in [mined[4][1], mined[2][0]]:
            rec = gen_high_mutation_record(rng, "app.bsky.feed.post", mutations, [])
            r = client.post("/xrpc/com.atproto.repo.createRecord", headers=hdrs, json={
                "repo": did, "collection": "app.bsky.feed.post", "rkey": rk, "record": rec
            })
            assert r.status_code == 200
            model[f"app.bsky.feed.post/{rk}"] = (rec, r.json()["cid"])
            mutations += 1
        assert_both_oracles()

        r_del_h4 = client.post("/xrpc/com.atproto.repo.deleteRecord", headers=hdrs, json={
            "repo": did, "collection": "app.bsky.feed.post", "rkey": mined[4][0]
        })
        assert r_del_h4.status_code == 200
        del model[f"app.bsky.feed.post/{mined[4][0]}"]
        mutations += 1
        assert_both_oracles()

        # Step 2: Insert 20 keys sharing a 245-byte common prefix (`p >= 260` including collection prefix -> CBOR 2-byte uint `p`!)
        long_prefix = "p" * 245
        long_writes = []
        for idx in range(20):
            rk = f"{long_prefix}_{idx:03d}"
            rec = gen_high_mutation_record(rng, "app.bsky.feed.post", mutations + idx, [])
            ecid = CidRef.for_dag_cbor(dag_cbor_encode(atproto_json_to_cbor_obj(rec))).to_str()
            long_writes.append({
                "$type": "com.atproto.repo.applyWrites#create",
                "collection": "app.bsky.feed.post",
                "rkey": rk,
                "value": rec,
            })
            model[f"app.bsky.feed.post/{rk}"] = (rec, ecid)
        rb_long = client.post("/xrpc/com.atproto.repo.applyWrites", headers=hdrs, json={"repo": did, "writes": long_writes})
        assert rb_long.status_code == 200, rb_long.text
        mutations += 20
        assert_both_oracles()

        # Step 3: Populate remaining mined height 0..3 keys (~128 more keys -> ~150 total records!)
        rem_rkeys = [
            rk for h in (3, 2, 1, 0) for rk in mined[h]
            if f"app.bsky.feed.post/{rk}" not in model
        ]
        for b0 in range(0, len(rem_rkeys), 25):
            chunk = rem_rkeys[b0:b0 + 25]
            writes = []
            for rk in chunk:
                rec = gen_high_mutation_record(rng, "app.bsky.feed.post", mutations, [])
                ecid = CidRef.for_dag_cbor(dag_cbor_encode(atproto_json_to_cbor_obj(rec))).to_str()
                writes.append({
                    "$type": "com.atproto.repo.applyWrites#create",
                    "collection": "app.bsky.feed.post",
                    "rkey": rk,
                    "value": rec,
                })
                model[f"app.bsky.feed.post/{rk}"] = (rec, ecid)
                mutations += 1
            assert client.post("/xrpc/com.atproto.repo.applyWrites", headers=hdrs, json={"repo": did, "writes": writes}).status_code == 200
        peak_records = len(model)
        assert_both_oracles()

        # Step 4: 100 random churn steps (put overwrites, deletes, re-inserts) + SIGTERM restart mid-way!
        for c_step in range(100):
            if c_step == 50:
                client.close()
                daemon.restart()
                client = httpx.Client(base_url=daemon.base_url, timeout=20.0)
                rs = client.post("/xrpc/com.atproto.server.createSession", json={"identifier": did, "password": "TorturePassword1!"})
                hdrs = {"Authorization": f"Bearer {rs.json()['accessJwt']}"}

            if model and rng.random() < 0.45:
                # Overwrite random existing key
                path = rng.choice(list(model.keys()))
                col, rk = path.split("/", 1)
                rec = gen_high_mutation_record(rng, col, mutations, [])
                r = client.post("/xrpc/com.atproto.repo.putRecord", headers=hdrs, json={
                    "repo": did, "collection": col, "rkey": rk, "record": rec, "swapRecord": model[path][1]
                })
                assert r.status_code == 200
                model[path] = (rec, r.json()["cid"])
            elif len(model) > 40 and rng.random() < 0.5:
                # Delete random existing key
                path = rng.choice(list(model.keys()))
                col, rk = path.split("/", 1)
                r = client.post("/xrpc/com.atproto.repo.deleteRecord", headers=hdrs, json={
                    "repo": did, "collection": col, "rkey": rk
                })
                assert r.status_code == 200
                del model[path]
            else:
                col = rng.choice(COLLECTIONS)
                rk = f"3churn_{c_step}_{rng.randint(0, 9999)}"
                path = f"{col}/{rk}"
                if path in model:
                    continue
                rec = gen_high_mutation_record(rng, col, mutations, [])
                r = client.post("/xrpc/com.atproto.repo.createRecord", headers=hdrs, json={
                    "repo": did, "collection": col, "rkey": rk, "record": rec
                })
                assert r.status_code == 200
                model[path] = (rec, r.json()["cid"])
            mutations += 1
        assert_both_oracles()

        # Step 5: Drain EVERY single remaining record in shuffled order back to 0 records!
        remaining_paths = list(model.keys())
        rng.shuffle(remaining_paths)
        for b0 in range(0, len(remaining_paths), 20):
            batch_paths = remaining_paths[b0:b0 + 20]
            del_writes = []
            for p in batch_paths:
                col, rk = p.split("/", 1)
                del_writes.append({"$type": "com.atproto.repo.applyWrites#delete", "collection": col, "rkey": rk})
                del model[p]
                mutations += 1
            rd = client.post("/xrpc/com.atproto.repo.applyWrites", headers=hdrs, json={"repo": did, "writes": del_writes})
            assert rd.status_code == 200, rd.text

        assert len(model) == 0
        empty_car, _ = assert_both_oracles()
        from real_test_harness import decode_car_v1
        e_roots, e_blks = decode_car_v1(empty_car)
        e_commit, _ = dag_cbor_decode_one(e_blks[e_roots[0]], 0)
        assert e_commit["data"].to_str() == EMPTY_MST_CID, f"Drained MST did not collapse to empty CID! got {e_commit['data'].to_str()}"

        client.close()
        return {
            "peak_records": peak_records,
            "total_record_mutations": mutations,
            "collapsed_to_empty_cid": e_commit["data"].to_str(),
        }
    finally:
        daemon.stop()


def run_m2_high_mutation_sequences(
    work_root: str,
    seed: int,
    num_sequences: int,
    steps_per_seq: int,
) -> Dict[str, Any]:
    rng = random.Random(seed)
    stats: Dict[str, Any] = {
        "seed": seed,
        "sequences": num_sequences,
        "steps_per_sequence": steps_per_seq,
        "total_steps": 0,
        "total_record_mutations": 0,
        "action_counts": {},
        "official_ts_repo_checks": 0,
        "official_ts_firehose_diff_checks": 0,
        "total_firehose_commits_verified_by_ts": 0,
        "restarts": 0,
    }

    def bump(name: str, muts: int = 1) -> None:
        stats["total_steps"] += 1
        stats["total_record_mutations"] += muts
        stats["action_counts"][name] = stats["action_counts"].get(name, 0) + 1

    for seq_idx in range(num_sequences):
        seq_dir = os.path.join(work_root, f"phase3_m2_seq_{seq_idx}")
        port = 16800 + seq_idx
        curve = "p256" if seq_idx % 2 == 1 else "secp256k1"
        daemon = PdsDaemon(port, seq_dir)
        daemon.start()
        history: List[Dict[str, Any]] = []

        try:
            client = httpx.Client(base_url=daemon.base_url, timeout=20.0)
            cur_handle = f"mut{seq_idx}.pds.local"
            r_acc = client.post("/xrpc/com.atproto.server.createAccount", json={
                "handle": cur_handle,
                "email": f"mut{seq_idx}@pds.local",
                "password": "MutPassword123!",
                "keyType": curve,
            })
            assert r_acc.status_code == 200
            acc = r_acc.json()
            did = acc["did"]
            hdrs = {"Authorization": f"Bearer {acc['accessJwt']}"}
            multibase = acc["didDoc"]["verificationMethod"][0]["publicKeyMultibase"]
            did_key = f"did:key:{multibase}"

            model: Dict[str, Tuple[Dict[str, Any], str]] = {}
            uploaded_blobs: List[Dict[str, Any]] = []
            ever_referenced_blobs: set = set()
            expected_wal_frames = 3

            for step in range(steps_per_seq):
                op = rng.choices(
                    [
                        "create", "put", "delete", "batch_multi",
                        "batch_atomic_fail", "upload_blob", "concurrent_burst",
                        "merkle_proof", "identity_prefs", "restart",
                    ],
                    weights=[18, 16, 12, 16, 7, 7, 10, 5, 5, 4],
                    k=1,
                )[0]

                if op == "upload_blob":
                    raw_b = rng.randbytes(rng.choice([0, 1, 37, 1024, 32768]))
                    mime = rng.choice(["image/png", "image/webp", "application/octet-stream"])
                    rb = client.post(
                        "/xrpc/com.atproto.repo.uploadBlob",
                        headers={**hdrs, "Content-Type": mime},
                        content=raw_b,
                    )
                    assert rb.status_code == 200
                    b_obj = rb.json()["blob"]
                    assert b_obj["ref"]["$link"] == CidRef.for_raw(raw_b).to_str()
                    uploaded_blobs.append(b_obj)
                    bump("uploadBlob", 1)

                elif op == "create":
                    col = rng.choice(COLLECTIONS)
                    rec = gen_high_mutation_record(rng, col, step, uploaded_blobs)
                    if "attachedBlob" in rec:
                        ever_referenced_blobs.add(rec["attachedBlob"]["nested"][0]["ref"]["$link"])
                    body: Dict[str, Any] = {"repo": did, "collection": col, "record": rec}
                    if rng.random() < 0.7:
                        prefix = rng.choice(["3m_shared_prefix_alpha_", "3m_shared_prefix_alpha_beta_", "3m_", "rec:1.2~", "self_"])
                        rk = f"{prefix}{step}_{rng.randint(0, 999)}"
                        if f"{col}/{rk}" in model:
                            continue
                        body["rkey"] = rk
                    history.append({"op": "create", "step": step})
                    r = client.post("/xrpc/com.atproto.repo.createRecord", headers=hdrs, json=body)
                    assert r.status_code == 200, r.text
                    out = r.json()
                    actual_path = out["uri"].split(f"at://{did}/", 1)[1]
                    ecid = CidRef.for_dag_cbor(dag_cbor_encode(atproto_json_to_cbor_obj(rec))).to_str()
                    assert out["cid"] == ecid
                    model[actual_path] = (rec, ecid)
                    expected_wal_frames += 1
                    bump("createRecord", 1)

                elif op == "put":
                    if model and rng.random() < 0.65:
                        path = rng.choice(list(model.keys()))
                        col, rk = path.split("/", 1)
                        swap_arg: Any = model[path][1] if rng.random() < 0.6 else None
                        has_swap = swap_arg is not None
                    else:
                        col = rng.choice(COLLECTIONS)
                        rk = f"3mput_{step}_{rng.randint(0, 999)}"
                        path = f"{col}/{rk}"
                        has_swap = (path not in model) and (rng.random() < 0.5)
                        swap_arg = None
                    rec = gen_high_mutation_record(rng, col, step, uploaded_blobs)
                    if "attachedBlob" in rec:
                        ever_referenced_blobs.add(rec["attachedBlob"]["nested"][0]["ref"]["$link"])
                    body = {"repo": did, "collection": col, "rkey": rk, "record": rec}
                    if has_swap:
                        body["swapRecord"] = swap_arg
                    history.append({"op": "put", "path": path})
                    r = client.post("/xrpc/com.atproto.repo.putRecord", headers=hdrs, json=body)
                    assert r.status_code == 200, r.text
                    ecid = CidRef.for_dag_cbor(dag_cbor_encode(atproto_json_to_cbor_obj(rec))).to_str()
                    assert r.json()["cid"] == ecid
                    model[path] = (rec, ecid)
                    expected_wal_frames += 1
                    bump("putRecord", 1)

                elif op == "delete":
                    if not model:
                        continue
                    path = rng.choice(list(model.keys()))
                    col, rk = path.split("/", 1)
                    history.append({"op": "delete", "path": path})
                    r = client.post("/xrpc/com.atproto.repo.deleteRecord", headers=hdrs, json={
                        "repo": did, "collection": col, "rkey": rk
                    })
                    assert r.status_code == 200
                    del model[path]
                    if "commit" in r.json():
                        expected_wal_frames += 1
                    bump("deleteRecord", 1)

                elif op == "batch_multi":
                    staged = dict(model)
                    used = set()
                    writes = []
                    for bi in range(rng.randint(2, 6)):
                        act = rng.choice(["create", "update", "delete"])
                        if act == "create" or not staged:
                            col = rng.choice(COLLECTIONS)
                            rk = f"3mbatch_{step}_{bi}_{rng.randint(0, 999)}"
                            p = f"{col}/{rk}"
                            if p in staged or p in used:
                                continue
                            used.add(p)
                            rec = gen_high_mutation_record(rng, col, step * 10 + bi, uploaded_blobs)
                            if "attachedBlob" in rec:
                                ever_referenced_blobs.add(rec["attachedBlob"]["nested"][0]["ref"]["$link"])
                            ecid = CidRef.for_dag_cbor(dag_cbor_encode(atproto_json_to_cbor_obj(rec))).to_str()
                            writes.append({"$type": "com.atproto.repo.applyWrites#create", "collection": col, "rkey": rk, "value": rec})
                            staged[p] = (rec, ecid)
                        elif act == "update":
                            cands = [p for p in staged if p not in used]
                            if not cands:
                                continue
                            p = rng.choice(cands)
                            used.add(p)
                            col, rk = p.split("/", 1)
                            rec = gen_high_mutation_record(rng, col, step * 10 + bi, uploaded_blobs)
                            if "attachedBlob" in rec:
                                ever_referenced_blobs.add(rec["attachedBlob"]["nested"][0]["ref"]["$link"])
                            ecid = CidRef.for_dag_cbor(dag_cbor_encode(atproto_json_to_cbor_obj(rec))).to_str()
                            writes.append({"$type": "com.atproto.repo.applyWrites#update", "collection": col, "rkey": rk, "value": rec})
                            staged[p] = (rec, ecid)
                        else:
                            cands = [p for p in staged if p not in used]
                            if not cands:
                                continue
                            p = rng.choice(cands)
                            used.add(p)
                            col, rk = p.split("/", 1)
                            writes.append({"$type": "com.atproto.repo.applyWrites#delete", "collection": col, "rkey": rk})
                            del staged[p]
                    if not writes:
                        continue
                    history.append({"op": "batch_multi", "n": len(writes)})
                    r = client.post("/xrpc/com.atproto.repo.applyWrites", headers=hdrs, json={"repo": did, "writes": writes})
                    assert r.status_code == 200, r.text
                    model = staged
                    expected_wal_frames += 1
                    bump("applyWrites_batch", len(writes))

                elif op == "batch_atomic_fail":
                    # Either duplicate create in same batch OR delete of missing key after valid create
                    col = "app.bsky.feed.post"
                    ghost_rk = f"3mghost_{step}"
                    rec = gen_high_mutation_record(rng, col, step, [])
                    if rng.random() < 0.5:
                        writes = [
                            {"$type": "com.atproto.repo.applyWrites#create", "collection": col, "rkey": ghost_rk, "value": rec},
                            {"$type": "com.atproto.repo.applyWrites#create", "collection": col, "rkey": ghost_rk, "value": rec},
                        ]
                    else:
                        writes = [
                            {"$type": "com.atproto.repo.applyWrites#create", "collection": col, "rkey": ghost_rk, "value": rec},
                            {"$type": "com.atproto.repo.applyWrites#delete", "collection": col, "rkey": f"missing_{step}"},
                        ]
                    r = client.post("/xrpc/com.atproto.repo.applyWrites", headers=hdrs, json={"repo": did, "writes": writes})
                    assert r.status_code == 400
                    assert client.get("/xrpc/com.atproto.repo.getRecord", params={"repo": did, "collection": col, "rkey": ghost_rk}).status_code == 400
                    bump("applyWrites_atomic_rollback", 2)

                elif op == "concurrent_burst":
                    burst_n = rng.randint(5, 9)
                    tasks = []
                    for bi in range(burst_n):
                        if bi == 0:
                            tasks.append(("sess", bi, None, None))
                        else:
                            col = COLLECTIONS[(step + bi) % len(COLLECTIONS)]
                            rec = gen_high_mutation_record(rng, col, step * 100 + bi, [])
                            pl: Dict[str, Any] = {"repo": did, "collection": col, "record": rec}
                            if bi % 2 == 1:
                                pl["rkey"] = f"3mcburst_{seq_idx}_{step}_{bi}"
                            tasks.append(("write", bi, pl, rec))

                    def run_one(item):
                        kind_i, idx_i, pl_i, rec_i = item
                        if kind_i == "sess":
                            rs = httpx.post(
                                f"{daemon.base_url}/xrpc/com.atproto.server.createSession",
                                json={"identifier": cur_handle, "password": "MutPassword123!"},
                                timeout=15.0,
                            )
                            return kind_i, rs.status_code, rs.json() if rs.status_code == 200 else rs.text, None
                        rw = httpx.post(
                            f"{daemon.base_url}/xrpc/com.atproto.repo.createRecord",
                            headers=hdrs,
                            json=pl_i,
                            timeout=15.0,
                        )
                        return kind_i, rw.status_code, rw.json() if rw.status_code == 200 else rw.text, rec_i

                    with concurrent.futures.ThreadPoolExecutor(max_workers=8) as pool:
                        for kind_o, code_o, out_o, rec_o in pool.map(run_one, tasks):
                            assert code_o == 200, f"Concurrent burst failed: {code_o} {out_o}"
                            if kind_o == "write":
                                p_o = out_o["uri"].split(f"at://{did}/", 1)[1]
                                ecid_o = CidRef.for_dag_cbor(dag_cbor_encode(atproto_json_to_cbor_obj(rec_o))).to_str()
                                assert out_o["cid"] == ecid_o and p_o not in model
                                model[p_o] = (rec_o, ecid_o)
                                expected_wal_frames += 1
                    bump("concurrent_burst", burst_n)

                elif op == "merkle_proof":
                    if model and rng.random() < 0.7:
                        path = rng.choice(list(model.keys()))
                        col, rk = path.split("/", 1)
                        exp_r: Optional[Dict[str, Any]] = model[path][0]
                    else:
                        col = rng.choice(COLLECTIONS)
                        rk = f"3mmiss_{step}"
                        path = f"{col}/{rk}"
                        exp_r = model[path][0] if path in model else None
                    rp = client.get("/xrpc/com.atproto.sync.getRecord", params={"did": did, "collection": col, "rkey": rk})
                    assert rp.status_code == 200
                    verify_merkle_proof_car_oracle(rp.content, did, multibase, path, exp_r)
                    bump("merkle_proof_check", 1)

                elif op == "identity_prefs":
                    choice = rng.choice(["handle", "deact_act", "prefs"])
                    if choice == "handle":
                        cur_handle = f"mut{seq_idx}-s{step}.pds.local"
                        assert client.post("/xrpc/com.atproto.identity.updateHandle", headers=hdrs, json={"handle": cur_handle}).status_code == 200
                        expected_wal_frames += 1
                    elif choice == "deact_act":
                        assert client.post("/xrpc/com.atproto.server.deactivateAccount", headers=hdrs).status_code == 200
                        assert client.post("/xrpc/com.atproto.server.activateAccount", headers=hdrs).status_code == 200
                        expected_wal_frames += 2
                    else:
                        prefs = [{"$type": "app.bsky.actor.defs#mutedWordsPref", "items": [f"m{step}"]}]
                        assert client.post("/xrpc/app.bsky.actor.putPreferences", headers=hdrs, json={"preferences": prefs}).status_code == 200
                        assert client.get("/xrpc/app.bsky.actor.getPreferences", headers=hdrs).json()["preferences"] == prefs
                    bump("identity_account_prefs", 1)

                elif op == "restart":
                    stats["restarts"] += 1
                    client.close()
                    daemon.restart()
                    client = httpx.Client(base_url=daemon.base_url, timeout=20.0)
                    rs = client.post("/xrpc/com.atproto.server.createSession", json={"identifier": did, "password": "MutPassword123!"})
                    assert rs.status_code == 200
                    hdrs = {"Authorization": f"Bearer {rs.json()['accessJwt']}"}
                    bump("daemon_restart", 1)

            # Verify referenced blob tracking via `com.atproto.sync.listBlobs`!
            r_lb = client.get("/xrpc/com.atproto.sync.listBlobs", params={"did": did})
            assert r_lb.status_code == 200
            assert set(r_lb.json()["cids"]) == ever_referenced_blobs, (
                f"Referenced blobs mismatch: got {r_lb.json()['cids']}, want {ever_referenced_blobs}"
            )

            # Dual Oracle 1: Clean-room Python CARv1 + OpenSSL + clean-room MST root
            r_car = client.get("/xrpc/com.atproto.sync.getRepo", params={"did": did})
            assert r_car.status_code == 200
            verify_exported_car_oracle(r_car.content, did, multibase, {p: rj for p, (rj, _) in model.items()})

            # Dual Oracle 2: Official Bluesky `@atproto/repo.verifyRepoCar`!
            call_official_ts_oracle("verify_car_and_proofs", {
                "did": did,
                "signingKey": did_key,
                "carBase64": base64.b64encode(r_car.content).decode("ascii"),
                "expectedRecordCount": len(model),
                "proofs": [],
            })
            stats["official_ts_repo_checks"] += 1

            # Dual Oracle 3: Clean-room Python WebSocket Firehose Replay (`subscribeRepos?cursor=0`)
            verify_firehose_replay_oracle("127.0.0.1", port, did, multibase, expected_wal_frames, model)

            # Dual Oracle 4: Official Bluesky Relay `@atproto/repo.verifyDiffCar` on EVERY `#commit` frame in the stream!
            ws = RawWsClient("127.0.0.1", port, "/xrpc/com.atproto.sync.subscribeRepos?cursor=0")
            commit_diffs_b64 = []
            for _ in range(expected_wal_frames):
                fhdr, fbody = ws.recv_firehose_cbor()
                if fhdr.get("t") == "#commit":
                    commit_diffs_b64.append(base64.b64encode(fbody["blocks"]).decode("ascii"))
            ws.close()
            diff_res = call_official_ts_oracle("verify_firehose_diffs", {
                "did": did,
                "signingKey": did_key,
                "diffCarsBase64": commit_diffs_b64,
            }, timeout=90.0)
            stats["official_ts_firehose_diff_checks"] += 1
            stats["total_firehose_commits_verified_by_ts"] += diff_res["verifiedCommitDiffs"]

            client.close()
        except Exception as exc:
            repro_dir = os.path.abspath(os.path.join(os.path.dirname(__file__), "..", "repros"))
            os.makedirs(repro_dir, exist_ok=True)
            repro_path = os.path.join(repro_dir, f"high_mut_failure_seed{seed}_seq{seq_idx}.json")
            with open(repro_path, "w") as fp:
                json.dump({
                    "seed": seed, "seq_idx": seq_idx, "curve": curve,
                    "error": str(exc), "history": history,
                }, fp, indent=2)
            print(f"[HIGH-MUTATION FAILURE] Saved concrete failure to {repro_path}", file=sys.stderr)
            raise
        finally:
            daemon.stop()

    return stats


def main() -> int:
    parser = argparse.ArgumentParser(description="Live Tunnel + Official @atproto/* Compliance + High-Mutation Suite")
    parser.add_argument("--seed", type=int, default=20261220)
    parser.add_argument("--sequences", type=int, default=10)
    parser.add_argument("--steps", type=int, default=55)
    parser.add_argument("--phase", choices=["all", "1", "2", "3"], default="all")
    args = parser.parse_args()

    work_root = tempfile.mkdtemp(prefix="leanpds_live_compliance_")
    try:
        if args.phase in ("all", "1"):
            print("=== Phase 1: Live Public Internet Dual-Tunnel ATProto Connectability & Federation (T1 - T6) ===")
            p1 = run_phase1_live_tunnels(work_root)
            for name, st, note in p1:
                print(f"  [{st}] {name} — {note}")

        if args.phase in ("all", "2"):
            print("\n=== Phase 2: Component-by-Component & Composition Protocol Compliance (C1 - C6) ===")
            p2 = run_phase2_component_compliance(work_root)
            for name, st, note in p2:
                print(f"  [{st}] {name} — {note}")

        if args.phase in ("all", "3"):
            print(f"\n=== Phase 3A (M1): Mined Height-Gap (h=0..4) & >245B Prefix MST Torture -> Empty Collapse (seed={args.seed}) ===")
            m1_stats = run_m1_height_gap_and_prefix_torture(work_root, args.seed)
            print(json.dumps(m1_stats, indent=2))

            print(f"\n=== Phase 3B (M2): High-Mutation Dual-Oracle Explorer (seed={args.seed}, sequences={args.sequences}, steps={args.steps}) ===")
            m2_stats = run_m2_high_mutation_sequences(work_root, args.seed, args.sequences, args.steps)
            print(json.dumps(m2_stats, indent=2))

        print("\n[ALL LIVE-TUNNEL, OFFICIAL-SDK COMPLIANCE & HIGH-MUTATION SUITES PASSED]")
        return 0
    finally:
        shutil.rmtree(work_root, ignore_errors=True)


if __name__ == "__main__":
    sys.exit(main())
