# LeanPDS — Formally Verified Production Bluesky / AT Protocol PDS in Lean 4

`leanpds` is a first-party-feature-complete, production-tuned, live-federation-verified **AT Protocol Personal Data Server (PDS)** written and machine-verified in **Lean 4** (`v4.37.1`) with zero external Lean package dependencies.

## Architecture & Production Engineering Highlights

- **Maximized Pure Lean 4 Stack**:
  - **Pure-Lean Cryptography** (`LeanPDS/Crypto/`): FIPS 180-4 SHA-256 & SHA-1, RFC 2104 HMAC-SHA256, RFC 8018 PBKDF2-HMAC-SHA256, Jacobian projective elliptic-curve arithmetic over **`secp256k1` (`ES256K`)** and **`NIST P-256` (`ES256`)**, RFC 6979 deterministic ECDSA with mandatory ATProto **Low-S normalization** and High-S malleability rejection, SEC1 compressed keys, `did:key:zQ3s...` / `did:key:zDna...` multibase, RFC 7638 JWK thumbprints, Base32/Base32-sortable/Base58btc/Base64/Base64url, HS256 & ES256/ES256K JWTs, and RFC 9449 OAuth 2.1 DPoP verification.
  - **Pure-Lean ATProto v3 & Sync 1.1 Kernel** (`LeanPDS/ATProto/`): Minimal LEB128 varints, CIDv1 (`dag-cbor` `0x71` & `raw` `0x55`), monotonic 64-bit TIDs, DID/Handle/NSID/RecordKey/AT-URI syntax validators, strict IPLD **DAG-CBOR** + ATProto JSON Lexicon bridge, **CARv1** encoder/decoder, `O(log N)` structural **Merkle Search Tree (MST)** with prefix compression and Merkle inclusion/non-inclusion proofs, signed Repo v3 commits, **ATProto Sync 1.1 inductive firehose** CAR diffs (`prevData` + old/new key-spine proofs), incremental `sync.getRepo?since=<rev>` diff export, and `did:plc` genesis/custom-rotation operations + `did:web` W3C DID documents.
  - **High-Throughput Storage, HTTP/1.1 Keep-Alive & `pread` Streaming Engine** (`LeanPDS/Storage/`, `LeanPDS/Net/`, `LeanPDS/Server/`):
    - `O(1)` `Std.HashMap` indexes for DIDs, handles, emails, sessions, and OAuth tokens, with persistent session survival across daemon restarts.
    - Per-account sharded atomic snapshots (`data/accounts/<did>.json`), `O(log N)` delta-only IPLD block flushes, and hot-block RAM trimming so single-user commits never rewrite other hosted accounts or keep cold historical blocks in memory.
    - `O(log N)` binary-searched hot firehose ring buffer backed by an indexed `firehose.wal` offset table (`pread`) for bounded RAM and zero-copy historical cursor streaming.
    - Full inbound **HTTP/1.1 persistent `keep-alive` pipelining**, `Expect: 100-continue`, `HEAD`, `ETag` / `If-None-Match` (`304 Not Modified`), zero-copy `pread` **`Range: bytes=...` (`206 Partial Content`)** media streaming, connection backpressure (`503` + `Retry-After`), and multi-tier token-bucket rate limiting (`RateLimit-*` headers, failed-login brute-force lockout, and per-account ATProto write-point budgets).
  - **High-Speed C Socket & Pooled TLS FFI** (`ffi/leanpds_net.c`): Dual-stack IPv4/IPv6 TCP listener, stack-buffered socket reads, `pread` zero-copy file slices, `SIGINT`/`SIGTERM` graceful drain handlers, cached thread-safe `SSL_CTX`, and a **24-slot outbound TLS/TCP HTTP/1.1 Keep-Alive connection pool** for low-latency proxying to `api.bsky.app`, `api.bsky.chat`, `video.bsky.app`, `plc.directory`, `cloudflare-dns.com`, and `bsky.network`.

- **First-Party `@atproto/pds` Feature Parity**:
  - **Account Lifecycle, Email/Password/2FA & Bidirectional Migration**: `createAccount` (with `recoveryKey` and incoming migration `did` + `reserveSigningKey` key adoption), `createSession` / `refreshSession` / `getSession` / `deleteSession`, **Email 2FA (`emailAuthFactor` / `authFactorToken`)**, `requestEmailConfirmation` / `confirmEmail`, `requestEmailUpdate` / `updateEmail`, `requestPasswordReset` / `resetPassword` (with automatic session revocation), `requestAccountDelete` / `deleteAccount`, `activateAccount` / `deactivateAccount` / `checkAccountStatus`, `listMissingBlobs`, and full user-controlled PLC rotation (`getRecommendedDidCredentials`, `requestPlcOperationSignature`, `signPlcOperation`, `submitPlcOperation`).
  - **OAuth 2.1 + PAR + PKCE (`S256`) + RFC 9449 DPoP + Granular `permission-set` Scopes**: Rotating `DPoP-Nonce`, `htu`/`htm`/`ath` binding, DPoP `jti` anti-replay cache, `query` & SPA `fragment` response modes, unsafe `redirect_uri` scheme blocking, HTML5 sign-in + 2FA UI, granular `repo:...`, `rpc:...`, `blob:...`, `account:...`, `identity:...` and `include:<permission-set-nsid>` (`app.bsky.authCreatePosts`, `app.bsky.authFullApp`, or any hosted/resolved `permission-set` lexicon) scope enforcement, and persistent token storage.
  - **Full `lexicon.garden` Parity, Pure-Lean Lexicon v1 Validator & MCP Server** (`LeanPDS/ATProto/Lexicon.lean`, `LeanPDS/Server/LexiconGarden.lean`):
    - Pure-Lean Lexicon v1 schema & record/params/input validator enforcing ATProto `validate: true | false | omit` across `repo.createRecord`, `putRecord`, `applyWrites`, and `space.*` writes, with automatic indexing of published `com.atproto.lexicon.schema` records.
    - `GET /xrpc/com.atproto.lexicon.resolveLexicon` (`ETag`, `If-None-Match` `304`, `If-Match` `412`, resolving local hosted schemas, `_lexicon.<authority>` DoH TXT -> remote PDS, and live `https://lexicon.garden` fallback), `POST /xrpc/com.atproto.lexicon.validate`, and `GET /xrpc/garden.lexicon.browse` (segment-aligned NSID prefix matching, `lexiconType` filtering, and cursor pagination).
    - `GET /llms.txt`, `GET /lexicon/<did>/<nsid>/llms.txt`, and `POST /mcp` (Model Context Protocol JSON-RPC 2.0 Streamable HTTP server implementing `resolve_lexicon`, `search_lexicons`, `describe_lexicon`, `validate_lexicon`, `check_compatibility`, `discover_permission_sets`, and `lexicon://browse/{prefix}`).
  - **Native ATProto Spaces Engine (`com.atproto.space.*`, `com.atproto.memberspace.*`)** (`LeanPDS/Server/Spaces.lean`): Full PDS-hosted personal, member, and managed spaces (`createSpace`, `getSpace`, `updateSpace`, `deleteSpace`, `listSpaces`, `memberspace.listMembers`/`putMembers`/`removeMembers`, multi-user space repos `createRecord`/`putRecord`/`getRecord`/`listRecords`/`deleteRecord`/`applyWrites`/`clearRecords`, `getLatestCommit`, `listRepoOps`, `listBlobs`/`getBlob`, `listWriters`/`removeWriter`, `getRepo`/`importRepo` & `exportSpaceMeta`/`importSpaceMeta` STAR archives, `getDelegationToken`, `authorizeSpaceSync` with `confirmRegistration` & real-time `notifySpaceUpdate` webhooks, and `notifyCredentialsRevoked`).
  - **DNS-over-HTTPS Custom-Domain Handles, Identity & Downstream Service Proxying**: Native `_atproto.<handle>` DNS TXT resolution via DoH + `/.well-known/atproto-did`, `identity.resolveHandle` / `resolveDid` / `resolveIdentity` / `refreshIdentity`, `server.reserveKemKey` (`#atproto_kem`), `sync.getCheckout` / `getHostStatus` / `listHosts`, `label.queryLabels`, `Atproto-Repo-Rev` consistency headers, and automatic `ES256`/`ES256K` Service-Auth proxying for `app.bsky.*`, `app.bsky.video.*`, `chat.bsky.*`, `tools.ozone.*`, and explicit `atproto-proxy` headers.
  - **Complete `com.atproto.admin.*`, Moderation & Observability**: Full Basic-Auth admin API (`getAccountInfo`, `getAccountInfos`, `searchAccounts`, `sendEmail`, `updateAccountEmail`, `updateAccountHandle`, `updateAccountPassword`, `updateAccountSigningKey`, `deleteAccount`, `getInviteCodes`, `disableInviteCodes`, `disableAccountInvites`, `enableAccountInvites`, and account/record/blob takedowns via `getSubjectStatus` / `updateSubjectStatus`), `com.atproto.moderation.createReport`, OpenMetrics/Prometheus `/metrics`, `/_health`, and a content-negotiated HTML/ASCII landing dashboard.

- **Machine-Checked Formal Verification (`LeanPDS/Proofs/` — Zero `sorry`, Zero Custom Axioms)**:
  - `LeanPDS/Proofs/Encoding.lean`: Production `ByteArray` minimal LEB128 varint round-trip, offset framing, prefix-freeness, and canonical minimal-encoding soundness (`Varint.decodeAt_encode_append_at`, `Varint.decodeAt_sound`); production `ByteArray` & Tag-42 CIDv1 round-trip and injectivity (`CID.fromBytes_toBytes`, `CID.fromTag42Bytes_toTag42Bytes`, `CID.toBytes_injective`); 13-character Base32-sortable TID string bijection, injectivity, validity, and strict UTF-8 lexicographic monotonicity (`decodeTidNat_encodeTidNat`, `encodeTidNat_strictMono`, `TidClock.nextTid_strictMono`); and complete ECDSA Low-S group-negation uniqueness (`EC.normalizeLowS_eq_or_neg`, `EC.normalizeLowS_unique`, `EC.atproto_curves_lowS_nonvacuous`).
  - `LeanPDS/Proofs/DagCbor.lean`: Strict total order proofs (irreflexivity, asymmetry, transitivity, trichotomy, and length-first non-vacuity) for RFC 8949 / IPLD DAG-CBOR map key ordering (`dagCborKeyLt`), `canonicalize` soundness (`IsCanonical`), idempotence, unconditional map lookup preservation across unsorted maps (`CborVal.lookup_canonicalize_map`), canonical map extensionality (`sorted_map_ext_lookup`), and arbitrary-permutation binary encoding equivalence (`DagCbor.encode_map_of_lookup_eq`).
  - `LeanPDS/Proofs/MST.lean`: Full inductive specification of ATProto v3 MSTs (`WfSub`, `WfMST`, including height-gap passthrough nodes and top-pruning, with multi-layer height-gap non-vacuity witness `WfMST.multilayer_gap_nonvacuous`), `O(log N)` BST lookup soundness & completeness (`WfMST.get_eq_some_iff`), **Fundamental Canonical Uniqueness (`WfMST.canonical_unique`)**, **Lookup & Serialization Extensionality (`WfMST.ext_get`, `WfMST.serialize_eq_of_ext_get`)**, insert/erase **Frame Laws** (`PureMST.get_insertWith_other`, `PureMST.get_erase_other`), full operational verification of `splitSub`, `joinSub`, `insertSub`, `eraseSub`, `PureMST.insertWith`, and `PureMST.erase`, **History Independence** (`PureMST.insert_comm`, `PureMST.erase_insert_cancel`, `PureMST.insertWith_overwrite`), and MST node prefix-compression bijection (`decompressEntries_compressEntries`).
  - `LeanPDS/Proofs/RepoSync.lean`: Verification of the repository commit & firehose engine (`RepoEngine.lean`)—proving `WfRepoState` invariant preservation, content-addressed blockstore closure, single-op frame laws, exact bidirectional `.ok` progress (`applySingleOpToMst_ok_iff`, `commitWriteBatch_ok_iff`), strict logical & UTF-8 TID `rev` and firehose `seq` monotonicity (`commitWriteBatch_sound`, `commitWriteBatch_revStr_strictMono`, `commitWriteBatch_trace_two`), **Two-Party PDS ↔ Relay Firehose & Serialization Agreement (`firehose_relay_root_agreement`, `relay_any_wf_root_agreement`)**, and zero-assumption multi-commit lifecycle non-vacuity (`repo_lifecycle_nonvacuous`).

---

## Build & Verify

Prerequisites: [Elan / Lean 4](https://lean-lang.org/) (`leanprover/lean4:v4.37.1`) and a C compiler with OpenSSL development headers (`libssl-dev` / `openssl-devel`).

```bash
# Build the leanpds server binary and typecheck all formal proofs
lake build leanpds

# Build and run the internal crypto vector, MST/CAR, OAuth DPoP, AppView proxy & firehose test suite
lake build leanpds-test && ./.lake/build/bin/leanpds-test
```

## CLI Usage & Operator Commands

By default, `leanpds serve` binds to `0.0.0.0:2583` (`http://localhost:2583`, `--data-dir ./data`) with `--publish-plc` and `--notify-relay` **disabled** for safe local development:

```bash
# Start local development PDS (http://localhost:2583)
./.lake/build/bin/leanpds serve

# Account administration
./.lake/build/bin/leanpds account create alice.localhost supersecret --email alice@example.com
./.lake/build/bin/leanpds account list --data-dir ./data
./.lake/build/bin/leanpds account reset-password alice.localhost newsecret --data-dir ./data
./.lake/build/bin/leanpds account takedown alice.localhost --data-dir ./data
./.lake/build/bin/leanpds account untakedown alice.localhost --data-dir ./data
./.lake/build/bin/leanpds account export-car alice.localhost alice.car --data-dir ./data
./.lake/build/bin/leanpds account tokens --data-dir ./data

# Invite management, hot backup, inspection & CARv1 verification
./.lake/build/bin/leanpds invite create 5 --data-dir ./data
./.lake/build/bin/leanpds invite list --data-dir ./data
./.lake/build/bin/leanpds backup ./backup-snapshot --data-dir ./data
./.lake/build/bin/leanpds inspect ./data
./.lake/build/bin/leanpds verify-car alice.car
```

### Server & Production Tuning Flags (`PDS_*` Env Vars Supported)

| Flag | Env Var | Default | Description |
| :--- | :--- | :--- | :--- |
| `--host <addr>` | `PDS_HOST` | `0.0.0.0` | TCP bind address (`::` for dual-stack IPv4+IPv6) |
| `--port <port>` | `PDS_PORT` | `2583` | TCP listen port |
| `--hostname <domain>` | `PDS_HOSTNAME` | `localhost` | Public PDS hostname |
| `--public-url <url>` | `PDS_PUBLIC_URL` | `http://localhost:2583` | Public base URL (`https://<hostname>` when non-local) |
| `--data-dir <dir>` | `PDS_DATA_DIR` | `./data` | Persistent sharded storage directory |
| `--appview-url <url>` | `PDS_APPVIEW_URL` | `https://api.bsky.app` | Downstream Bluesky AppView URL |
| `--plc-url <url>` | `PDS_PLC_URL` | `https://plc.directory` | DID PLC directory URL |
| `--relay-url <url>` | `PDS_RELAY_URL` | `https://bsky.network` | ATProto Relay URL for `requestCrawl` |
| `--publish-plc` | `PDS_PUBLISH_PLC` | `false` | Publish signed `did:plc` operations to `--plc-url` |
| `--notify-relay` | `PDS_NOTIFY_RELAY` | `false` | Notify `--relay-url` via `requestCrawl` on commits |
| `--invite-required` | `PDS_INVITE_REQUIRED` | `false` | Require invite codes for `createAccount` |
| `--admin-password <pw>` | `PDS_ADMIN_PASSWORD` | `admin` | HTTP Basic Auth password for `com.atproto.admin.*` & `/metrics` |
| `--contact-email <addr>` | `PDS_CONTACT_EMAIL` | *(unset)* | Operator contact email exposed in `describeServer` |
| `--mail-webhook-url <url>` | `PDS_MAIL_WEBHOOK_URL` | *(unset)* | HTTPS JSON webhook for confirmation/reset/2FA tokens |
| `--trust-proxy` | `PDS_TRUST_PROXY` | `false` | Trust `CF-Connecting-IP` / `X-Forwarded-For` from external proxies |
| `--max-connections <n>` | — | `1024` | Max concurrent HTTP connections (`503` backpressure) |
| `--max-ws-clients <n>` | — | `256` | Max concurrent `subscribeRepos` WebSocket clients |
| `--max-blob-mb <mb>` | `PDS_MAX_BLOB_MB` | `50` | Max single media blob upload size in MiB |
| `--account-quota-mb <mb>` | — | `10240` | Per-account blob storage quota in MiB |
| `--rate-limit <req/min>` | `PDS_RATE_LIMIT_PER_MIN` | `3000` | Per-IP HTTP request rate limit per minute (`0` = unlimited) |
| `--login-rate-limit <n>` | — | `30` | Failed login brute-force lockout threshold per 5 minutes |
| `--write-points-per-hour <n>` | — | `5000` | Per-account ATProto write-point budget per hour |

## External Oracle Harnesses & Regression Replays

```bash
# Run standalone regression replays
python3 repros/repro_001_outbound_tls_ca_bundle.py
python3 repros/repro_002_concurrent_writes_persistence_race.py
python3 repros/repro_003_oauth_dpop_htu_validation.py
python3 repros/repro_004_federated_service_auth_jwt.py
python3 repros/repro_005_sigterm_idle_keepalive_drain.py

# Run first-party PDS Lexicon parity, cross-PDS migration, keep-alive/byte-range & high-concurrency load suite
python3 scripts/first_party_parity_and_load_suite.py

# Run lexicon.garden parity, pure-Lean Lexicon v1 validator, MCP, granular OAuth permission-sets & ATProto Spaces suite
python3 scripts/lexicon_garden_and_spaces_suite.py

# Run clean-room OpenSSL + ATProto v3 MST stateful exploration harness
python3 scripts/real_test_harness.py --seed 20261219 --sequences 8 --steps 40
```

## Production Federation Deployment

Hardened reverse-proxy (`keepalive 64` upstream pooling) and `systemd` templates are provided in [`deploy/Caddyfile`](deploy/Caddyfile), [`deploy/nginx.conf`](deploy/nginx.conf), and [`deploy/leanpds.service`](deploy/leanpds.service):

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
  --trust-proxy \
  --admin-password "$LEANPDS_ADMIN_PASSWORD"
```
