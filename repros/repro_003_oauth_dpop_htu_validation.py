#!/usr/bin/env python3
"""
Regression Replay #003: OAuth 2.1 / RFC 9449 §4.3 DPoP `htu` Target URI Binding Enforcement

Discovered via `real-testing` Phase 2 OAuth/DPoP protocol compliance testing.

- Specification: RFC 9449 §4.3 item 7 & ATProto OAuth 2.1 Profile require both the Authorization
  Server (`/oauth/par`, `/oauth/token`) and Resource Server (`/xrpc/*`) to verify that the DPoP
  proof's `htu` claim matches the HTTP URI of the request (without query and fragment parts).
- Observed Bug (before fix):
  `handleOAuthPar`, `handleOAuthToken`, and `authenticateRequest` passed `expectedHtu = ""` into
  `verifyDpopProof`, allowing an attacker or cross-endpoint replay to use a DPoP proof signed for
  `https://evil.example/oauth/par` or `/xrpc/com.atproto.server.getSession` against `/oauth/par`,
  `/oauth/token`, or `/xrpc/com.atproto.repo.listRecords` (`status=201` / `status=200`).
- Expected Result:
  1. `/oauth/par` rejects DPoP proof signed for wrong `htu` with `400 invalid_dpop_proof`.
  2. `/oauth/token` rejects DPoP proof signed for wrong `htu` with `400 invalid_dpop_proof`.
  3. `/xrpc/com.atproto.repo.listRecords` rejects DPoP proof signed for `/xrpc/com.atproto.server.getSession`
     with `401 InvalidDpopProof`.
  4. Valid DPoP proofs with matching `htu` (stripping query parameters per RFC 9449 §4.3) succeed (`201` / `200`).
- Replay Command:
    python3 repros/repro_003_oauth_dpop_htu_validation.py
"""

import hashlib
import os
import shutil
import sys
import tempfile
import urllib.parse
import httpx
from cryptography.hazmat.primitives.asymmetric import ec

sys.path.insert(0, os.path.abspath(os.path.join(os.path.dirname(__file__), "..", "scripts")))
from real_test_harness import PdsDaemon, b64url_encode, make_openssl_dpop_proof


def main() -> int:
    tmp_dir = tempfile.mkdtemp(prefix="leanpds_repro_003_")
    port = 15585
    daemon = PdsDaemon(port, tmp_dir)
    daemon.start()
    try:
        client = httpx.Client(base_url=daemon.base_url, timeout=15.0)
        r_acc = client.post("/xrpc/com.atproto.server.createAccount", json={
            "handle": "dpop-htu.pds.local",
            "email": "dpop@pds.local",
            "password": "DpopPassword1!",
        })
        assert r_acc.status_code == 200
        did = r_acc.json()["did"]

        dpop_key = ec.generate_private_key(ec.SECP256R1())
        verifier = b64url_encode(os.urandom(32))
        challenge = b64url_encode(hashlib.sha256(verifier.encode("ascii")).digest())

        par_url = f"{daemon.base_url}/oauth/par"
        tok_url = f"{daemon.base_url}/oauth/token"

        # 1. Fetch server DPoP-Nonce
        p0, _ = make_openssl_dpop_proof(dpop_key, "POST", par_url)
        r0 = client.post(par_url, headers={"DPoP": p0}, data={"client_id": "https://app.test"})
        nonce = r0.headers["dpop-nonce"]

        # 2. Attempt PAR with DPoP proof signed for wrong origin/path `htu` -> MUST be 400 invalid_dpop_proof!
        p_bad_par, _ = make_openssl_dpop_proof(dpop_key, "POST", "https://evil.example/oauth/par", nonce=nonce)
        r_bad_par = client.post(par_url, headers={"DPoP": p_bad_par}, data={
            "client_id": "https://app.test/client.json",
            "redirect_uri": "https://app.test/cb",
            "code_challenge": challenge,
            "code_challenge_method": "S256",
        })
        if r_bad_par.status_code != 400 or r_bad_par.json().get("error") != "invalid_dpop_proof":
            print(
                f"[FAIL] /oauth/par accepted wrong-htu DPoP proof! status={r_bad_par.status_code} body={r_bad_par.text}",
                file=sys.stderr,
            )
            return 1

        # 3. Valid PAR + Authorize
        p_good_par, _ = make_openssl_dpop_proof(dpop_key, "POST", par_url, nonce=nonce)
        r_par = client.post(par_url, headers={"DPoP": p_good_par}, data={
            "client_id": "https://app.test/client.json",
            "redirect_uri": "https://app.test/cb",
            "code_challenge": challenge,
            "code_challenge_method": "S256",
        })
        assert r_par.status_code == 201, r_par.text
        req_uri = r_par.json()["request_uri"]

        r_az = client.post("/oauth/authorize", data={
            "request_uri": req_uri, "identifier": "dpop-htu.pds.local", "password": "DpopPassword1!"
        }, follow_redirects=False)
        assert r_az.status_code == 303
        code = urllib.parse.parse_qs(urllib.parse.urlparse(r_az.headers["location"]).query)["code"][0]

        # 4. Attempt /oauth/token exchange with DPoP proof signed for /oauth/par `htu` -> MUST be 400 invalid_dpop_proof!
        p_bad_tok, _ = make_openssl_dpop_proof(dpop_key, "POST", par_url, nonce=nonce)
        r_bad_tok = client.post(tok_url, headers={"DPoP": p_bad_tok}, data={
            "grant_type": "authorization_code", "code": code, "code_verifier": verifier
        })
        if r_bad_tok.status_code != 400 or r_bad_tok.json().get("error") != "invalid_dpop_proof":
            print(
                f"[FAIL] /oauth/token accepted wrong-htu DPoP proof! status={r_bad_tok.status_code} body={r_bad_tok.text}",
                file=sys.stderr,
            )
            return 1

        # 5. Valid /oauth/token exchange
        p_good_tok, _ = make_openssl_dpop_proof(dpop_key, "POST", tok_url, nonce=nonce)
        r_tok = client.post(tok_url, headers={"DPoP": p_good_tok}, data={
            "grant_type": "authorization_code", "code": code, "code_verifier": verifier
        })
        assert r_tok.status_code == 200, r_tok.text
        oat = r_tok.json()["access_token"]

        # 6. Attempt XRPC cross-endpoint DPoP replay (`getSession` proof used on `listRecords`) -> MUST be 401!
        gs_url = f"{daemon.base_url}/xrpc/com.atproto.server.getSession"
        lr_url = f"{daemon.base_url}/xrpc/com.atproto.repo.listRecords"
        p_gs, _ = make_openssl_dpop_proof(dpop_key, "GET", gs_url, nonce=nonce, access_token=oat)
        r_cross = client.get(
            "/xrpc/com.atproto.repo.listRecords",
            params={"repo": did, "collection": "app.bsky.feed.post"},
            headers={"Authorization": f"DPoP {oat}", "DPoP": p_gs},
        )
        if r_cross.status_code != 401:
            print(
                f"[FAIL] XRPC resource server accepted cross-endpoint DPoP proof! status={r_cross.status_code} body={r_cross.text}",
                file=sys.stderr,
            )
            return 1

        # 7. Valid XRPC with query parameters (`htu` matches base URI without query) -> MUST be 200!
        p_lr, _ = make_openssl_dpop_proof(dpop_key, "GET", lr_url, nonce=nonce, access_token=oat)
        r_ok = client.get(
            "/xrpc/com.atproto.repo.listRecords",
            params={"repo": did, "collection": "app.bsky.feed.post"},
            headers={"Authorization": f"DPoP {oat}", "DPoP": p_lr},
        )
        if r_ok.status_code != 200:
            print(f"[FAIL] Valid DPoP XRPC failed: {r_ok.status_code} {r_ok.text}", file=sys.stderr)
            return 1

        print("[PASS] repro_003_oauth_dpop_htu_validation: RFC 9449 §4.3 htu binding enforced on /oauth/par, /oauth/token, and /xrpc/*!")
        return 0
    finally:
        daemon.stop()
        shutil.rmtree(tmp_dir, ignore_errors=True)


if __name__ == "__main__":
    sys.exit(main())
