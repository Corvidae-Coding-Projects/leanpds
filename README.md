# LeanPDS — Formally Verified Bluesky / AT Protocol PDS in Lean 4

`leanpds` is a Bluesky-client-compatible, live-federation-verified **AT Protocol Personal Data Server (PDS)** written and machine-verified in **Lean 4** (`v4.37.1`) with zero external Lean package dependencies.

## Architecture & Highlights

- **Maximized Pure Lean 4 Stack**:
  - **Pure-Lean Cryptography** (`LeanPDS/Crypto/`): FIPS 180-4 SHA-256 & SHA-1, RFC 2104 HMAC-SHA256, RFC 8018 PBKDF2-HMAC-SHA256, Jacobian projective elliptic-curve arithmetic over **`secp256k1` (`ES256K`)** and **`NIST P-256` (`ES256`)**, RFC 6979 deterministic ECDSA with mandatory ATProto **Low-S normalization** and High-S malleability rejection, SEC1 compressed keys, `did:key:zQ3s...` / `did:key:zDna...` multibase, RFC 7638 JWK thumbprints, Base32/Base32-sortable/Base58btc/Base64/Base64url, HS256 & ES256/ES256K JWTs, and RFC 9449 OAuth 2.1 DPoP verification.
  - **Pure-Lean ATProto v3 & Sync 1.1 Kernel** (`LeanPDS/ATProto/`): Minimal LEB128 varints, CIDv1 (`dag-cbor` `0x71` & `raw` `0x55`), monotonic 64-bit TIDs, DID/Handle/NSID/RecordKey/AT-URI syntax validators, strict IPLD **DAG-CBOR** + ATProto JSON Lexicon bridge, **CARv1** encoder/decoder, `O(log N)` structural **Merkle Search Tree (MST)** with prefix compression and Merkle inclusion/non-inclusion proofs, signed Repo v3 commits, **ATProto Sync 1.1 inductive firehose** CAR diffs (`prevData` + old/new key-spine proofs), and `did:plc` genesis/rotation operations + `did:web` W3C DID documents.
  - **Pure-Lean Storage, HTTP/1.1 & RFC 6455 WebSocket Engine** (`LeanPDS/Storage/`, `LeanPDS/Net/Http.lean`, `LeanPDS/Server/`): Linearizable mutex-serialized atomic state snapshots (`state.json`), sharded content-addressed IPLD blockstore, media blobstore, append-only `firehose.wal` binary event log, HTTP/1.1 server & chunked-capable client parser, and RFC 6455 WebSocket framing (7-bit, 16-bit, and 64-bit extended frames).
  - **Minimal C Socket & TLS FFI** (`ffi/leanpds_net.c`): POSIX TCP server socket bindings (`listen`/`accept`/`poll`/`recv`/`send`) plus an outbound raw TCP/OpenSSL byte pipe with cross-distro CA bundle discovery for HTTPS calls to `plc.directory`, `api.bsky.app`, and `bsky.network`.

- **Machine-Checked Formal Verification (`LeanPDS/Proofs/` — Zero `sorry`, Zero Custom Axioms)**:
  - `LeanPDS/Proofs/Encoding.lean`: Production `ByteArray` minimal LEB128 varint round-trip, offset framing, prefix-freeness, and canonical minimal-encoding soundness (`Varint.decodeAt_encode_append_at`, `Varint.decodeAt_sound`); production `ByteArray` & Tag-42 CIDv1 round-trip and injectivity (`CID.fromBytes_toBytes`, `CID.fromTag42Bytes_toTag42Bytes`, `CID.toBytes_injective`); 13-character Base32-sortable TID string bijection, injectivity, validity, and strict UTF-8 lexicographic monotonicity (`decodeTidNat_encodeTidNat`, `encodeTidNat_strictMono`, `TidClock.nextTid_strictMono`); and complete ECDSA Low-S group-negation uniqueness (`EC.normalizeLowS_eq_or_neg`, `EC.normalizeLowS_unique`, `EC.atproto_curves_lowS_nonvacuous`).
  - `LeanPDS/Proofs/DagCbor.lean`: Strict total order proofs (irreflexivity, asymmetry, transitivity, trichotomy, and length-first non-vacuity) for RFC 8949 / IPLD DAG-CBOR map key ordering (`dagCborKeyLt`), `canonicalize` soundness (`IsCanonical`), idempotence, unconditional map lookup preservation across unsorted maps (`CborVal.lookup_canonicalize_map`), canonical map extensionality (`sorted_map_ext_lookup`), and arbitrary-permutation binary encoding equivalence (`DagCbor.encode_map_of_lookup_eq`).
  - `LeanPDS/Proofs/MST.lean`: Full inductive specification of ATProto v3 MSTs (`WfSub`, `WfMST`, including height-gap passthrough nodes and top-pruning, with multi-layer height-gap non-vacuity witness `WfMST.multilayer_gap_nonvacuous`), `O(log N)` BST lookup soundness & completeness (`WfMST.get_eq_some_iff`), **Fundamental Canonical Uniqueness (`WfMST.canonical_unique`)**, **Lookup & Serialization Extensionality (`WfMST.ext_get`, `WfMST.serialize_eq_of_ext_get`)**, insert/erase **Frame Laws** (`PureMST.get_insertWith_other`, `PureMST.get_erase_other`), full operational verification of `splitSub`, `joinSub`, `insertSub`, `eraseSub`, `PureMST.insertWith`, and `PureMST.erase`, **History Independence** (`PureMST.insert_comm`, `PureMST.erase_insert_cancel`, `PureMST.insertWith_overwrite`), and MST node prefix-compression bijection (`decompressEntries_compressEntries`).
  - `LeanPDS/Proofs/RepoSync.lean`: Verification of the repository commit & firehose engine (`RepoEngine.lean`)—proving `WfRepoState` invariant preservation, content-addressed blockstore closure, single-op frame laws, exact bidirectional `.ok` progress (`applySingleOpToMst_ok_iff`, `commitWriteBatch_ok_iff`), strict logical & UTF-8 TID `rev` and firehose `seq` monotonicity (`commitWriteBatch_sound`, `commitWriteBatch_revStr_strictMono`, `commitWriteBatch_trace_two`), **Two-Party PDS ↔ Relay Firehose & Serialization Agreement (`firehose_relay_root_agreement`, `relay_any_wf_root_agreement`)**, and zero-assumption multi-commit lifecycle non-vacuity (`repo_lifecycle_nonvacuous`).

- **Full Bluesky Client & Live Network Federation**:
  - **Authentication**: ATProto **OAuth 2.1 + PAR + PKCE (`S256`) + RFC 9449 DPoP (`ES256`/`ES256K`, rotating `DPoP-Nonce`, `htu`/`htm`/`ath` binding)**, legacy `createSession` / `refreshSession` / App Passwords, and incoming/outgoing **Federated Inter-Service Auth (`ES256`/`ES256K` Bearer JWTs)** verified against live `did:plc` / `did:web` `#atproto` Multikeys.
  - **AppView & Chat Service-Auth Proxying**: Honors `atproto-proxy` headers and automatically forwards `app.bsky.*` and `chat.bsky.*` requests (while serving `app.bsky.actor.getPreferences` / `putPreferences` locally).
  - **Real-Time Firehose**: RFC 6455 WebSocket `com.atproto.sync.subscribeRepos` (`#commit`, `#sync`, `#identity`, `#account`, `#info`, and `FutureCursor` error frames) verified live against Bluesky's production `indigo-relay` (`bsky.network`), `plc.directory`, `cdn.bsky.app`, and `public.api.bsky.app`.

---

## Build & Verify

Prerequisites: [Elan / Lean 4](https://lean-lang.org/) (`leanprover/lean4:v4.37.1`) and a C compiler with OpenSSL development headers (`libssl-dev` / `openssl-devel`).

```bash
# Build the leanpds server binary and typecheck all formal proofs
lake build leanpds

# Build and run the internal crypto vector, MST/CAR, OAuth DPoP, AppView proxy & firehose test suite
lake build leanpds-test && ./.lake/build/bin/leanpds-test
```

## CLI Usage & Defaults

By default, `leanpds serve` binds to `0.0.0.0:2583` (`http://localhost:2583`, `--data-dir ./data`) with `--publish-plc` and `--notify-relay` **disabled** for safe local development:

```bash
# Start local development PDS (http://localhost:2583)
./.lake/build/bin/leanpds serve

# Create a local hosted account from the CLI
./.lake/build/bin/leanpds account create alice.localhost supersecret --data-dir ./data

# Generate an invite code (when running with --invite-required)
./.lake/build/bin/leanpds invite create 5 --data-dir ./data

# Inspect hosted repositories, head commits, MST root CIDs, and WAL sequence numbers
./.lake/build/bin/leanpds inspect ./data

# Verify any exported CARv1 repository archive
./.lake/build/bin/leanpds verify-car repo.car
```

### Server Flags

| Flag | Default | Description |
| :--- | :--- | :--- |
| `--host <addr>` | `0.0.0.0` | TCP bind address |
| `--port <port>` | `2583` | TCP listen port |
| `--hostname <domain>` | `localhost` | Public PDS hostname |
| `--public-url <url>` | `http://localhost:2583` | Public base URL (`https://<hostname>` when non-local) |
| `--data-dir <dir>` | `./data` | Persistent storage directory |
| `--appview-url <url>` | `https://api.bsky.app` | Downstream Bluesky AppView URL |
| `--plc-url <url>` | `https://plc.directory` | DID PLC directory URL |
| `--relay-url <url>` | `https://bsky.network` | ATProto Relay URL for `requestCrawl` |
| `--publish-plc` | `false` | Publish signed `did:plc` operations to `--plc-url` |
| `--notify-relay` | `false` | Notify `--relay-url` via `requestCrawl` on commits |
| `--invite-required` | `false` | Require invite codes for `createAccount` |
| `--admin-password <pw>` | `admin` | HTTP Basic Auth password for admin invite endpoints |

## External Oracle Harnesses & Regression Replays

External differential, stateful, and live-federation harnesses (using Python `httpx` + OpenSSL `cryptography` and optional official `@atproto/*` Node packages) live in `scripts/` alongside standalone regression replays in `repros/`:

```bash
# Run standalone regression replays
python3 repros/repro_001_outbound_tls_ca_bundle.py
python3 repros/repro_002_concurrent_writes_persistence_race.py
python3 repros/repro_003_oauth_dpop_htu_validation.py
python3 repros/repro_004_federated_service_auth_jwt.py

# Run clean-room OpenSSL + ATProto v3 MST stateful exploration harness
python3 scripts/real_test_harness.py --seed 20261219 --sequences 8 --steps 40
```

## Production Federation Deployment

Reverse-proxy and `systemd` templates are provided in [`deploy/Caddyfile`](deploy/Caddyfile), [`deploy/nginx.conf`](deploy/nginx.conf), and [`deploy/leanpds.service`](deploy/leanpds.service):

```bash
./.lake/build/bin/leanpds serve \
  --host 127.0.0.1 \
  --port 2583 \
  --hostname pds.example.com \
  --public-url https://pds.example.com \
  --data-dir /var/lib/leanpds/data \
  --publish-plc \
  --notify-relay \
  --invite-required \
  --admin-password "$LEANPDS_ADMIN_PASSWORD"
```
