#!/usr/bin/env python3
"""
Regression Replay #004: Incoming Federated Inter-Service Auth (`ES256` / `ES256K`) Bearer JWT Verification

Discovered via `real-testing` Phase 1 T6 cross-PDS federation over live HTTPS tunnel.

- Specification: ATProto Inter-Service Authentication (`Authorization: Bearer <ES256K/ES256 JWT>`):
  When another ATProto service or PDS proxies a request (`atproto-proxy: <targetDid>#atproto_pds`)
  on behalf of an authenticated user, it attaches an asymmetric `ES256K` or `ES256` Service-Auth
  JWT (`iss = callerDid`, `aud = targetServiceDid`, `lxm = nsid`, `exp`). The receiving PDS must
  resolve `iss`'s `#atproto` signing key, verify the ECDSA signature, `aud`, `lxm`, and `exp`,
  accept valid federated calls to public/sync endpoints, and still block cross-user repo writes (`403`).
- Observed Bug (before fix):
  `authenticateRequest` treated all `Authorization: Bearer ...` headers as local `HS256` session
  tokens, failing with `401 {"error":"InvalidToken","message":"unexpected JWT alg 'ES256'"}`.
- Replay Command:
    python3 repros/repro_004_federated_service_auth_jwt.py
"""

import os
import shutil
import sys
import tempfile
import httpx

sys.path.insert(0, os.path.abspath(os.path.join(os.path.dirname(__file__), "..", "scripts")))
from real_test_harness import PdsDaemon


def main() -> int:
    tmp_dir = tempfile.mkdtemp(prefix="leanpds_repro_004_")
    port1, port2 = 15586, 15587
    # Configure PDS-1 and PDS-2 with `did:web:127.0.0.1%3A<port>` so each can resolve the other's
    # `/.well-known/did.json` directly over HTTP without external registries!
    did_svc1 = f"did:web:127.0.0.1%3A{port1}"
    did_svc2 = f"did:web:127.0.0.1%3A{port2}"

    pds1 = PdsDaemon(port1, os.path.join(tmp_dir, "pds1"), [
        "--hostname", f"127.0.0.1:{port1}",
        "--public-url", f"http://127.0.0.1:{port1}",
    ])
    pds2 = PdsDaemon(port2, os.path.join(tmp_dir, "pds2"), [
        "--hostname", f"127.0.0.1:{port2}",
        "--public-url", f"http://127.0.0.1:{port2}",
    ])
    pds1.start()
    pds2.start()

    try:
        c1 = httpx.Client(base_url=pds1.base_url, timeout=15.0)
        c2 = httpx.Client(base_url=pds2.base_url, timeout=15.0)

        # Create P-256 `did:web` account on PDS-1 and secp256k1 `did:web` account on PDS-2
        r_a1 = c1.post("/xrpc/com.atproto.server.createAccount", json={
            "handle": "alice.pds.local",
            "email": "alice@pds1.local",
            "password": "AlicePassword1!",
            "did": did_svc1,
            "keyType": "p256",
        })
        assert r_a1.status_code == 200, r_a1.text
        jwt1 = r_a1.json()["accessJwt"]

        r_a2 = c2.post("/xrpc/com.atproto.server.createAccount", json={
            "handle": "bob.pds.local",
            "email": "bob@pds2.local",
            "password": "BobPassword1!",
            "did": did_svc2,
            "keyType": "secp256k1",
        })
        assert r_a2.status_code == 200, r_a2.text

        # 1. Positive: PDS-1 proxies an authenticated ES256 `atproto-proxy` request to PDS-2!
        r_proxy = c1.get(
            "/xrpc/com.atproto.sync.listRepos",
            headers={
                "Authorization": f"Bearer {jwt1}",
                "atproto-proxy": f"{did_svc2}#atproto_pds",
            },
        )
        if r_proxy.status_code != 200:
            print(
                f"[FAIL] Cross-PDS authenticated ES256 atproto-proxy failed: {r_proxy.status_code} {r_proxy.text}",
                file=sys.stderr,
            )
            return 1
        assert any(x["did"] == did_svc2 for x in r_proxy.json().get("repos", []))

        # 2. Negative `aud` check: mint Service-Auth JWT on PDS-1 for `aud = did:web:wrong.example` and send to PDS-2!
        r_wrong_aud = c1.get(
            "/xrpc/com.atproto.server.getServiceAuth",
            params={"aud": "did:web:wrong.example", "lxm": "com.atproto.sync.listRepos"},
            headers={"Authorization": f"Bearer {jwt1}"},
        )
        assert r_wrong_aud.status_code == 200
        bad_aud_tok = r_wrong_aud.json()["token"]
        r_use_bad_aud = c2.get("/xrpc/com.atproto.sync.listRepos", headers={"Authorization": f"Bearer {bad_aud_tok}"})
        if r_use_bad_aud.status_code != 401:
            print(f"[FAIL] PDS-2 accepted Service-Auth JWT with wrong aud! status={r_use_bad_aud.status_code}", file=sys.stderr)
            return 1

        # 3. Negative `lxm` check: mint Service-Auth JWT for `describeRepo` and replay on `listRepos`!
        r_wrong_lxm = c1.get(
            "/xrpc/com.atproto.server.getServiceAuth",
            params={"aud": did_svc2, "lxm": "com.atproto.repo.describeRepo"},
            headers={"Authorization": f"Bearer {jwt1}"},
        )
        assert r_wrong_lxm.status_code == 200
        bad_lxm_tok = r_wrong_lxm.json()["token"]
        r_use_bad_lxm = c2.get("/xrpc/com.atproto.sync.listRepos", headers={"Authorization": f"Bearer {bad_lxm_tok}"})
        if r_use_bad_lxm.status_code != 401:
            print(f"[FAIL] PDS-2 accepted Service-Auth JWT with mismatched lxm! status={r_use_bad_lxm.status_code}", file=sys.stderr)
            return 1

        # 4. Negative cross-user authorization check: remote user `did_svc1` MUST NOT write to `did_svc2`'s repo!
        r_write_tok = c1.get(
            "/xrpc/com.atproto.server.getServiceAuth",
            params={"aud": did_svc2, "lxm": "com.atproto.repo.createRecord"},
            headers={"Authorization": f"Bearer {jwt1}"},
        )
        assert r_write_tok.status_code == 200
        remote_write_tok = r_write_tok.json()["token"]
        r_forbid = c2.post(
            "/xrpc/com.atproto.repo.createRecord",
            headers={"Authorization": f"Bearer {remote_write_tok}"},
            json={
                "repo": did_svc2,
                "collection": "app.bsky.feed.post",
                "record": {"text": "Unauthorized federated write!"},
            },
        )
        if r_forbid.status_code not in (401, 403):
            print(f"[FAIL] Remote Service-Auth JWT allowed unauthorized repo write! status={r_forbid.status_code}", file=sys.stderr)
            return 1

        c1.close()
        c2.close()
        print("[PASS] repro_004_federated_service_auth_jwt: Federated ES256/ES256K Service-Auth verified (with aud, lxm & cross-repo write enforcement)!")
        return 0
    finally:
        pds1.stop()
        pds2.stop()
        shutil.rmtree(tmp_dir, ignore_errors=True)


if __name__ == "__main__":
    sys.exit(main())
