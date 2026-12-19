# LeanPDS

**A Bluesky / AT Protocol Personal Data Server written — and mathematically proven — in Lean 4.**

---

## What is this?

Bluesky is built on an open network called the **AT Protocol**. Instead of locking your account inside one company's database forever, the network lets anyone run their own **Personal Data Server (PDS)** — the home server that holds your identity, posts, photos, videos, and social connections. If you ever want to switch servers later, you can pack up your account and move without losing your handle, posts, or followers.

**LeanPDS** is a complete, production-ready Personal Data Server built from scratch in **[Lean 4](https://lean-lang.org/)**, a programming language that is also a mathematical proof assistant.

### Why build a server in Lean 4?

Most software relies on testing: you try lots of inputs and hope no weird edge case slips through. LeanPDS still has extensive live test suites, **plus** computer-checked mathematical proofs covering its core storage engine. Before the server even compiles, Lean verifies that:

- Creating, editing, or deleting a post can never accidentally corrupt or hide another record.
- No matter what order thousands of edits happen in, your account's underlying data tree always settles into one exact, canonical shape.
- Every update broadcast to the Bluesky network matches your server's real state bit-for-bit.

It has **zero external Lean package dependencies**, compiles to a fast native binary, and speaks the exact same protocol as an official Bluesky PDS.

---

## What can it do?

- **Run real Bluesky accounts**: Create accounts, log in from the official Bluesky app or any AT Protocol client, publish posts, upload images and videos, follow people, like, and repost.
- **Move accounts in or out**: Migrate an existing Bluesky account onto LeanPDS — or move an account off LeanPDS to another server — while keeping your identity, posts, blobs, and followers.
- **Account security & self-service**: Email verification, optional email two-factor authentication (2FA), password resets, named App Passwords (with limited permissions), and full account export or deletion.
- **Modern OAuth sign-in with fine-grained permissions**: Supports AT Protocol OAuth 2.1 so third-party apps can ask for specific permissions (for example, *"allow creating posts, but not deleting old posts or reading my email"*).
- **Private & group Spaces**: Built-in support for AT Protocol Spaces — create private personal spaces (for bookmarks or drafts) or shared group spaces where invited members can read and write together.
- **Built-in Schema Directory & AI integration (`lexicon.garden` parity)**: Resolves, browses, and validates AT Protocol data schemas (`Lexicons`), serves clean documentation at `/llms.txt`, and exposes a read-only Model Context Protocol (`/mcp`) endpoint so AI tools can inspect schemas directly.
- **Built for real-world traffic**: Persistent HTTP/1.1 keep-alive connection pooling, smooth byte-range video/audio streaming, automatic rate limiting, login brute-force lockouts, admin moderation/takedown tools, hot backups, and Prometheus `/metrics`.

---

## Quick Start (Local Setup)

By default, LeanPDS runs in **safe local mode**: it listens on `http://localhost:2583` and does **not** broadcast test accounts to the public Bluesky network until you explicitly turn federation flags on.

### 1. Install prerequisites

You only need:
1. **[Elan / Lean 4](https://lean-lang.org/install/)** (automatically picks up `v4.37.1` from `lean-toolchain`)
2. **A C compiler and OpenSSL headers** (on Ubuntu/Debian: `sudo apt-get install build-essential libssl-dev`)

### 2. Build the server

```bash
lake build leanpds
```

### 3. Start the server

```bash
./.lake/build/bin/leanpds serve
```

Open **`http://localhost:2583`** in your web browser to see the live server dashboard.

### 4. Create an account

In another terminal, create a local account from the command line (or sign up through any Bluesky client pointed at `http://localhost:2583`):

```bash
./.lake/build/bin/leanpds account create alice.localhost my-secret-password --email alice@example.com
```

---

## Everyday Operator Commands

```bash
# List all accounts hosted on this server
./.lake/build/bin/leanpds account list --data-dir ./data

# Reset a user's password (also signs out old sessions)
./.lake/build/bin/leanpds account reset-password alice.localhost new-password --data-dir ./data

# Export a user's entire repository to a portable .car file (and verify it)
./.lake/build/bin/leanpds account export-car alice.localhost alice.car --data-dir ./data
./.lake/build/bin/leanpds verify-car alice.car

# Create and list invite codes (when --invite-required is enabled)
./.lake/build/bin/leanpds invite create 5 --data-dir ./data
./.lake/build/bin/leanpds invite list --data-dir ./data

# Take a clean backup snapshot or inspect storage details
./.lake/build/bin/leanpds backup ./backup-snapshot --data-dir ./data
./.lake/build/bin/leanpds inspect ./data

# Temporarily suspend (takedown) or restore an account
./.lake/build/bin/leanpds account takedown alice.localhost --data-dir ./data
./.lake/build/bin/leanpds account untakedown alice.localhost --data-dir ./data
```

---

## Configuration Options

Every setting can be passed as a command-line flag or an environment variable:

| Flag | Environment Variable | Default | What it controls |
| :--- | :--- | :--- | :--- |
| `--host <addr>` | `PDS_HOST` | `0.0.0.0` | Network address to listen on (`::` for dual IPv4 + IPv6) |
| `--port <port>` | `PDS_PORT` | `2583` | Port number to listen on |
| `--hostname <domain>` | `PDS_HOSTNAME` | `localhost` | Your server's domain name (e.g. `pds.example.com`) |
| `--public-url <url>` | `PDS_PUBLIC_URL` | `http://localhost:2583` | Full public URL of your server (e.g. `https://pds.example.com`) |
| `--data-dir <dir>` | `PDS_DATA_DIR` | `./data` | Folder where accounts, posts, and media files are stored |
| `--admin-password <pw>` | `PDS_ADMIN_PASSWORD` | `admin` | Password for admin moderation APIs and remote `/metrics` **(change in production!)** |
| `--invite-required` | `PDS_INVITE_REQUIRED` | `false` | Require an invite code before someone can create an account |
| `--publish-plc` | `PDS_PUBLISH_PLC` | `false` | Register new `did:plc` identities on the public directory (`plc.directory`) |
| `--notify-relay` | `PDS_NOTIFY_RELAY` | `false` | Notify the Bluesky Relay (`bsky.network`) when new posts are published |
| `--appview-url <url>` | `PDS_APPVIEW_URL` | `https://api.bsky.app` | Bluesky AppView used to fetch timelines, profiles, and search |
| `--plc-url <url>` | `PDS_PLC_URL` | `https://plc.directory` | Identity directory URL |
| `--relay-url <url>` | `PDS_RELAY_URL` | `https://bsky.network` | Relay URL notified when `--notify-relay` is turned on |
| `--contact-email <addr>` | `PDS_CONTACT_EMAIL` | *(unset)* | Public contact email shown in server metadata |
| `--mail-webhook-url <url>` | `PDS_MAIL_WEBHOOK_URL` | *(unset)* | Webhook URL to deliver verification, 2FA, and password-reset emails |
| `--trust-proxy` | `PDS_TRUST_PROXY` | `false` | Trust `X-Forwarded-For` / `CF-Connecting-IP` headers from your reverse proxy |
| `--max-blob-mb <mb>` | `PDS_MAX_BLOB_MB` | `50` | Largest single image/video upload allowed (in MiB) |
| `--account-quota-mb <mb>` | — | `10240` | Total media storage limit per account (in MiB, default 10 GiB) |
| `--max-connections <n>` | — | `1024` | Max simultaneous HTTP connections before returning `503` |
| `--max-ws-clients <n>` | — | `256` | Max simultaneous firehose WebSocket listeners |
| `--rate-limit <req/min>` | `PDS_RATE_LIMIT_PER_MIN` | `3000` | Max requests per IP address per minute (`0` disables the limit) |
| `--login-rate-limit <n>` | — | `30` | Failed login attempts per 5 minutes before temporary lockout |
| `--write-points-per-hour <n>` | — | `5000` | Hourly post/edit/delete write budget per account |

---

## Going Live on the Internet

To run LeanPDS as a public server connected to the live Bluesky network:

1. **Point a domain name** (for example, `pds.example.com` and wildcard `*.pds.example.com` for user handles) at your Linux server.
2. **Put Caddy or Nginx in front for HTTPS.** Ready-to-use templates are included in `deploy/Caddyfile`, `deploy/nginx.conf`, and `deploy/leanpds.service`.
3. **Start LeanPDS with live federation enabled** and a strong admin password:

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

---

## What Is Mathematically Proven?

All formal proofs live in `LeanPDS/Proofs/` and are checked from first principles by the Lean 4 kernel with **zero unproven shortcuts (`sorry`) and zero custom axioms**:

1. **IDs, Timestamps & Signatures (`LeanPDS/Proofs/Encoding.lean`)**
   - Binary length prefixes (varints) and content hashes (CIDs) always decode back to the exact values that produced them, with no ambiguous encodings.
   - Record timestamps (TIDs) always move strictly forward, and sorting them as plain text matches chronological order.
   - Digital signatures enforce canonical "Low-S" form, blocking signature-malleability tricks.
2. **Deterministic Binary Records (`LeanPDS/Proofs/DagCbor.lean`)**
   - Any two records with the same fields always serialize to the exact same DAG-CBOR bytes — even if their fields arrived in a different order — so cryptographic hashes never drift.
3. **Unbreakable Data Trees (`LeanPDS/Proofs/MST.lean`)**
   - Every user's repository is stored in a Merkle Search Tree (MST). We prove **history independence**: inserting or deleting records in *any* order always produces the exact same tree and root hash, and updating one key leaves every other key untouched.
4. **Guaranteed Network Sync (`LeanPDS/Proofs/RepoSync.lean`)**
   - Whenever an account commits a batch of changes, LeanPDS emits an event on its real-time firehose stream. We prove that any Bluesky Relay replaying those stream events arrives at the **exact same repository root hash** as the server itself.

---

## Running the Test Suites

To run the built-in Lean verification tests (cryptography vectors, MST/CAR checks, OAuth DPoP, AppView proxying, and firehose streaming):

```bash
lake build leanpds-test && ./.lake/build/bin/leanpds-test
```

If you have Python 3 with `httpx` and `cryptography` installed (`pip install httpx cryptography`), you can also run the full end-to-end process, load, migration, `lexicon.garden`, and fuzzing suites:

```bash
# Regression tests
python3 repros/repro_001_outbound_tls_ca_bundle.py
python3 repros/repro_002_concurrent_writes_persistence_race.py
python3 repros/repro_003_oauth_dpop_htu_validation.py
python3 repros/repro_004_federated_service_auth_jwt.py
python3 repros/repro_005_sigterm_idle_keepalive_drain.py

# First-party PDS parity, cross-PDS account migration & 24-thread load benchmark
python3 scripts/first_party_parity_and_load_suite.py

# Lexicon v1 validation, lexicon.garden + MCP parity, granular OAuth & ATProto Spaces suite
python3 scripts/lexicon_garden_and_spaces_suite.py

# Clean-room OpenSSL + randomized stateful exploration harness
python3 scripts/real_test_harness.py --seed 20261219 --sequences 8 --steps 40
```
