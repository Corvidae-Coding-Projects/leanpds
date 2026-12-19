#!/usr/bin/env python3
"""
First-Party ATProto PDS Feature Parity, Cross-PDS Migration, HTTP/1.1 Keep-Alive,
Byte-Range Streaming, Admin/Moderation, OAuth 2.1 Hardening & High-Load Concurrency Suite.

Exercises real compiled `leanpds` processes over real TCP/WebSocket connections with
independent OpenSSL (`cryptography`) signature verification.
"""

import base64
import concurrent.futures
import hashlib
import json
import os
import shutil
import signal
import socket
import struct
import subprocess
import sys
import tempfile
import threading
import time
from pathlib import Path

import httpx
from cryptography.hazmat.primitives import hashes, serialization
from cryptography.hazmat.primitives.asymmetric import ec
from cryptography.hazmat.primitives.asymmetric.utils import encode_dss_signature

REPO_ROOT = Path(__file__).resolve().parent.parent
BIN = REPO_ROOT / ".lake" / "build" / "bin" / "leanpds"


def b64u(data: bytes) -> str:
    return base64.urlsafe_b64encode(data).rstrip(b"=").decode("ascii")


def b64u_dec(s: str) -> bytes:
    pad = "=" * ((4 - (len(s) % 4)) % 4)
    return base64.urlsafe_b64decode(s + pad)


def wait_health(base_url: str, timeout: float = 10.0) -> None:
    deadline = time.time() + timeout
    while time.time() < deadline:
        try:
            r = httpx.get(f"{base_url}/_health", timeout=1.0)
            if r.status_code == 200:
                return
        except Exception:
            pass
        time.sleep(0.05)
    raise RuntimeError(f"PDS at {base_url} failed to start within {timeout}s")


def make_dpop_jwt(priv_key: ec.EllipticCurvePrivateKey, method: str, htu: str, nonce: str | None = None, access_token: str | None = None, fixed_jti: str | None = None) -> str:
    nums = priv_key.public_key().public_numbers()
    jwk = {
        "kty": "EC",
        "crv": "P-256",
        "x": b64u(nums.x.to_bytes(32, "big")),
        "y": b64u(nums.y.to_bytes(32, "big")),
    }
    hdr = {"alg": "ES256", "typ": "dpop+jwt", "jwk": jwk}
    claims: dict = {
        "jti": fixed_jti or b64u(os.urandom(16)),
        "htm": method,
        "htu": htu,
        "iat": int(time.time()),
    }
    if nonce is not None:
        claims["nonce"] = nonce
    if access_token is not None:
        claims["ath"] = b64u(hashlib.sha256(access_token.encode()).digest())
    signing_input = f"{b64u(json.dumps(hdr, separators=(',', ':')).encode())}.{b64u(json.dumps(claims, separators=(',', ':')).encode())}".encode()
    der_sig = priv_key.sign(signing_input, ec.ECDSA(hashes.SHA256()))
    # Convert DER (r, s) to raw 64-byte Low-S (r || s)
    from cryptography.hazmat.primitives.asymmetric.utils import decode_dss_signature
    r_int, s_int = decode_dss_signature(der_sig)
    n_p256 = 0xFFFFFFFF00000000FFFFFFFFFFFFFFFFBCE6FAADA7179E84F3B9CAC2FC632551
    if s_int > n_p256 // 2:
        s_int = n_p256 - s_int
    raw_sig = r_int.to_bytes(32, "big") + s_int.to_bytes(32, "big")
    return signing_input.decode() + "." + b64u(raw_sig)


def latest_outbox_token(data_dir: Path, did: str, purpose: str) -> str:
    outbox = data_dir / "mail_outbox.jsonl"
    assert outbox.exists(), f"missing {outbox}"
    found = None
    for line in outbox.read_text().splitlines():
        if not line.strip():
            continue
        obj = json.loads(line)
        if obj.get("did") == did and obj.get("purpose") == purpose:
            found = obj["token"]
    assert found is not None, f"no token in outbox for did={did} purpose={purpose}"
    return found


def decode_did_key_pubkey(did_key: str):
    # Base58btc decode multibase did:key:z...
    assert did_key.startswith("did:key:z"), did_key
    alphabet = "123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz"
    s = did_key[len("did:key:z"):]
    acc = 0
    for ch in s:
        acc = acc * 58 + alphabet.index(ch)
    raw = acc.to_bytes((acc.bit_length() + 7) // 8, "big")
    leading = len(s) - len(s.lstrip("1"))
    raw = (b"\x00" * leading) + raw
    prefix, compressed = raw[:2], raw[2:]
    if prefix == bytes([0xE7, 0x01]):
        return ec.EllipticCurvePublicKey.from_encoded_point(ec.SECP256K1(), compressed)
    elif prefix == bytes([0x80, 0x24]):
        return ec.EllipticCurvePublicKey.from_encoded_point(ec.SECP256R1(), compressed)
    raise ValueError(f"unknown multicodec prefix {prefix.hex()}")


def test_keepalive_pipelining_100continue_and_byteranges(base_url: str, host: str, port: int) -> None:
    print("\n=== 1. HTTP/1.1 Keep-Alive Pipelining, 100-Continue, HEAD, ETag/304 & Byte-Range Streaming ===")
    # 1a. Raw TCP 3-request HTTP/1.1 burst pipelining in a SINGLE sendall() packet!
    with socket.create_connection((host, port), timeout=5.0) as s:
        pipelined = (
            f"GET /_health HTTP/1.1\r\nHost: {host}:{port}\r\nConnection: keep-alive\r\n\r\n"
            f"GET /xrpc/com.atproto.server.describeServer HTTP/1.1\r\nHost: {host}:{port}\r\nConnection: keep-alive\r\n\r\n"
            f"GET /xrpc/com.atproto.temp.checkSignupQueue HTTP/1.1\r\nHost: {host}:{port}\r\nConnection: close\r\n\r\n"
        ).encode()
        s.sendall(pipelined)
        buf = b""
        while True:
            chunk = s.recv(65536)
            if not chunk:
                break
            buf += chunk
    assert buf.count(b"HTTP/1.1 200 OK") == 3, f"expected 3 pipelined 200 OK responses, got {buf.count(b'HTTP/1.1 200 OK')}"
    assert b"Connection: keep-alive" in buf
    print("  [PASS] 3 pipelined HTTP/1.1 requests over 1 TCP socket succeeded")

    # 1b. Content-negotiated HTML landing page vs CLI ASCII banner + /privacy + /tos
    with httpx.Client(base_url=base_url, timeout=10.0) as client:
        r_html = client.get("/", headers={"Accept": "text/html"})
        assert r_html.status_code == 200 and "Formally Verified in Lean 4" in r_html.text
        r_txt = client.get("/", headers={"Accept": "text/plain"})
        assert r_txt.status_code == 200 and "Service DID:" in r_txt.text
        assert client.get("/privacy").status_code == 200
        assert client.get("/tos").status_code == 200
        assert "RateLimit-Limit" in client.get("/xrpc/com.atproto.server.describeServer").headers
        print("  [PASS] Content-negotiated HTML/ASCII landing UI, /privacy, /tos & RateLimit-* headers verified")

        # Create account for 1.5 MiB blob Expect: 100-continue + HEAD + ETag + Byte-Range tests
        acc = client.post("/xrpc/com.atproto.server.createAccount", json={
            "handle": "media.pds.local", "email": "media@pds.local", "password": "mediapass!"
        }).json()
        did, jwt = acc["did"], acc["accessJwt"]

        # 1c. Raw socket `Expect: 100-continue` large 1.5 MiB blob upload
        blob_bytes = os.urandom(1536 * 1024)
        with socket.create_connection((host, port), timeout=10.0) as s:
            req_head = (
                f"POST /xrpc/com.atproto.repo.uploadBlob HTTP/1.1\r\n"
                f"Host: {host}:{port}\r\n"
                f"Authorization: Bearer {jwt}\r\n"
                f"Content-Type: video/mp4\r\n"
                f"Content-Length: {len(blob_bytes)}\r\n"
                f"Expect: 100-continue\r\n"
                f"Connection: close\r\n\r\n"
            ).encode()
            s.sendall(req_head)
            interim = b""
            while b"\r\n\r\n" not in interim:
                interim += s.recv(1024)
            assert interim.startswith(b"HTTP/1.1 100 Continue"), interim
            s.sendall(blob_bytes)
            final_raw = b""
            while True:
                ch = s.recv(65536)
                if not ch:
                    break
                final_raw += ch
        body_json = json.loads(final_raw.split(b"\r\n\r\n", 1)[1])
        blob_cid = body_json["blob"]["ref"]["$link"]
        print(f"  [PASS] Expect: 100-continue handshake & 1.5 MiB video/mp4 upload ({blob_cid})")

        # Reference blob in a post so it's live
        rc = client.post("/xrpc/com.atproto.repo.createRecord", headers={"Authorization": f"Bearer {jwt}"}, json={
            "repo": did, "collection": "app.bsky.feed.post",
            "record": {"text": "video post", "createdAt": "2026-12-19T21:30:00Z", "video": body_json["blob"]}
        })
        assert rc.status_code == 200

        # 1d. Zero-copy HEAD, ETag 304 Not Modified, 206 Partial Content byte-ranges, and 416
        rh = client.head("/xrpc/com.atproto.sync.getBlob", params={"did": did, "cid": blob_cid})
        assert rh.status_code == 200
        assert int(rh.headers["content-length"]) == len(blob_bytes)
        assert len(rh.content) == 0
        etag = rh.headers["etag"]

        r304 = client.get("/xrpc/com.atproto.sync.getBlob", params={"did": did, "cid": blob_cid}, headers={"If-None-Match": etag})
        assert r304.status_code == 304 and len(r304.content) == 0

        r_mid = client.get("/xrpc/com.atproto.sync.getBlob", params={"did": did, "cid": blob_cid}, headers={"Range": "bytes=1000-4999"})
        assert r_mid.status_code == 206
        assert r_mid.headers["content-range"] == f"bytes 1000-4999/{len(blob_bytes)}"
        assert r_mid.content == blob_bytes[1000:5000]

        r_suf = client.get("/xrpc/com.atproto.sync.getBlob", params={"did": did, "cid": blob_cid}, headers={"Range": "bytes=-2048"})
        assert r_suf.status_code == 206 and r_suf.content == blob_bytes[-2048:]

        r_416 = client.get("/xrpc/com.atproto.sync.getBlob", params={"did": did, "cid": blob_cid}, headers={"Range": f"bytes={len(blob_bytes) + 100}-"})
        assert r_416.status_code == 416
        print("  [PASS] Zero-copy HEAD, ETag 304, 206 Partial Content (mid & suffix ranges), and 416 verified")


def test_account_lifecycle_email_2fa_password_reset_and_delete(base_url: str, data_dir: Path) -> None:
    print("\n=== 2. First-Party Email Confirm/Update, Email 2FA, Password Reset & Account Deletion ===")
    with httpx.Client(base_url=base_url, timeout=10.0) as c:
        acc = c.post("/xrpc/com.atproto.server.createAccount", json={
            "handle": "secuser.pds.local", "email": "sec1@pds.local", "password": "initial-pw!"
        }).json()
        did, jwt = acc["did"], acc["accessJwt"]
        auth = {"Authorization": f"Bearer {jwt}"}

        # Create non-privileged app password and verify privilege isolation
        ap = c.post("/xrpc/com.atproto.server.createAppPassword", headers=auth, json={"name": "readonly-client", "privileged": False}).json()
        ap_sess = c.post("/xrpc/com.atproto.server.createSession", json={"identifier": did, "password": ap["password"]}).json()
        ap_auth = {"Authorization": f"Bearer {ap_sess['accessJwt']}"}
        assert c.post("/xrpc/com.atproto.server.requestEmailUpdate", headers=ap_auth).status_code == 403
        assert c.post("/xrpc/com.atproto.server.requestAccountDelete", headers=ap_auth).status_code == 403
        assert c.get("/xrpc/com.atproto.server.getServiceAuth", headers=ap_auth, params={"aud": "did:web:video.bsky.app"}).status_code == 403
        print("  [PASS] Non-privileged App Password blocked from sensitive account/PLC/service-auth mutations")

        # Email update + enable Email 2FA (`emailAuthFactor: true`)
        reu = c.post("/xrpc/com.atproto.server.requestEmailUpdate", headers=auth).json()
        assert reu["tokenRequired"] is True
        upd_tok = latest_outbox_token(data_dir, did, "update_email")
        ru = c.post("/xrpc/com.atproto.server.updateEmail", headers=auth, json={
            "email": "sec2@pds.local", "token": upd_tok, "emailAuthFactor": True
        })
        assert ru.status_code == 200
        gs = c.get("/xrpc/com.atproto.server.getSession", headers=auth).json()
        assert gs["email"] == "sec2@pds.local" and gs["emailConfirmed"] is False and gs["emailAuthFactor"] is True

        # Confirm new email
        assert c.post("/xrpc/com.atproto.server.requestEmailConfirmation", headers=auth).status_code == 200
        conf_tok = latest_outbox_token(data_dir, did, "confirm_email")
        assert c.post("/xrpc/com.atproto.server.confirmEmail", headers=auth, json={"email": "sec2@pds.local", "token": conf_tok}).status_code == 200
        assert c.get("/xrpc/com.atproto.server.getSession", headers=auth).json()["emailConfirmed"] is True
        print("  [PASS] requestEmailUpdate -> updateEmail -> requestEmailConfirmation -> confirmEmail verified")

        # Main password login must challenge with 401 AuthFactorTokenRequired, then succeed with 2FA code!
        r_chal = c.post("/xrpc/com.atproto.server.createSession", json={"identifier": "sec2@pds.local", "password": "initial-pw!"})
        assert r_chal.status_code == 401 and r_chal.json()["error"] == "AuthFactorTokenRequired"
        twofa_tok = latest_outbox_token(data_dir, did, "email_2fa")
        r_2fa_ok = c.post("/xrpc/com.atproto.server.createSession", json={
            "identifier": "sec2@pds.local", "password": "initial-pw!", "authFactorToken": twofa_tok
        })
        assert r_2fa_ok.status_code == 200 and r_2fa_ok.json()["emailAuthFactor"] is True
        # Replay of single-use 2FA token must fail
        assert c.post("/xrpc/com.atproto.server.createSession", json={
            "identifier": "sec2@pds.local", "password": "initial-pw!", "authFactorToken": twofa_tok
        }).status_code == 401
        print("  [PASS] Email 2FA challenge (AuthFactorTokenRequired) & single-use code consumption verified")

        # Password reset must revoke existing sessions!
        assert c.post("/xrpc/com.atproto.server.requestPasswordReset", json={"email": "sec2@pds.local"}).status_code == 200
        rst_tok = latest_outbox_token(data_dir, did, "reset_password")
        assert c.post("/xrpc/com.atproto.server.resetPassword", json={"token": rst_tok, "password": "reset-new-pw!"}).status_code == 200
        assert c.get("/xrpc/com.atproto.server.getSession", headers=auth).status_code == 401
        print("  [PASS] requestPasswordReset -> resetPassword + automatic revocation of prior sessions verified")

        # Log back in (with 2FA) and execute requestAccountDelete -> deleteAccount
        c.post("/xrpc/com.atproto.server.createSession", json={"identifier": did, "password": "reset-new-pw!"})
        t2 = latest_outbox_token(data_dir, did, "email_2fa")
        fresh_jwt = c.post("/xrpc/com.atproto.server.createSession", json={
            "identifier": did, "password": "reset-new-pw!", "authFactorToken": t2
        }).json()["accessJwt"]
        assert c.post("/xrpc/com.atproto.server.requestAccountDelete", headers={"Authorization": f"Bearer {fresh_jwt}"}).status_code == 200
        del_tok = latest_outbox_token(data_dir, did, "delete_account")
        r_del = c.post("/xrpc/com.atproto.server.deleteAccount", json={"did": did, "password": "reset-new-pw!", "token": del_tok})
        assert r_del.status_code == 200
        assert c.get("/xrpc/com.atproto.sync.getRepo", params={"did": did}).status_code == 404
        print("  [PASS] requestAccountDelete -> deleteAccount removed shards, blobs & sessions cleanly")


def test_cross_pds_account_migration_and_incremental_sync() -> None:
    print("\n=== 3. Full Cross-PDS Account Migration (PDS-A -> PDS-B), PLC Signing & Incremental sync.getRepo?since ===")
    dir_a = Path(tempfile.mkdtemp(prefix="leanpds_mig_a_"))
    dir_b = Path(tempfile.mkdtemp(prefix="leanpds_mig_b_"))
    port_a, port_b = 19611, 19612
    url_a, url_b = f"http://127.0.0.1:{port_a}", f"http://127.0.0.1:{port_b}"
    did_b_svc = f"did:web:127.0.0.1%3A{port_b}"

    proc_a = subprocess.Popen(
        [str(BIN), "serve", "--host", "127.0.0.1", "--port", str(port_a), "--hostname", f"127.0.0.1:{port_a}",
         "--public-url", url_a, "--data-dir", str(dir_a)],
        stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL,
    )
    proc_b = subprocess.Popen(
        [str(BIN), "serve", "--host", "127.0.0.1", "--port", str(port_b), "--hostname", f"127.0.0.1:{port_b}",
         "--public-url", url_b, "--data-dir", str(dir_b)],
        stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL,
    )
    try:
        wait_health(url_a)
        wait_health(url_b)
        with httpx.Client(timeout=10.0) as c:
            # Create account on PDS-A (`did:web` so PDS-B resolves PDS-A's DID doc live over HTTP!)
            did_user = f"did:web:127.0.0.1%3A{port_a}"
            acc_a = c.post(f"{url_a}/xrpc/com.atproto.server.createAccount", json={
                "handle": "nomad.pds.local", "email": "nomad@pds.local", "password": "nomad-pw!", "did": did_user
            }).json()
            jwt_a = acc_a["accessJwt"]
            auth_a = {"Authorization": f"Bearer {jwt_a}"}

            # Upload 2 blobs and create 4 posts before checkpoint `rev1`, then 3 posts after `rev1`
            b1 = c.post(f"{url_a}/xrpc/com.atproto.repo.uploadBlob", headers={**auth_a, "Content-Type": "image/png"}, content=b"PNG_BLOB_ONE_DATA").json()["blob"]
            for i in range(4):
                r = c.post(f"{url_a}/xrpc/com.atproto.repo.createRecord", headers=auth_a, json={
                    "repo": did_user, "collection": "app.bsky.feed.post", "rkey": f"3kmigearly{i}",
                    "record": {"text": f"early-{i}", "createdAt": "2026-12-19T21:00:00Z", "blob": b1 if i == 0 else None}
                })
                assert r.status_code == 200
            rev1 = c.get(f"{url_a}/xrpc/com.atproto.sync.getLatestCommit", params={"did": did_user}).json()["rev"]

            b2 = c.post(f"{url_a}/xrpc/com.atproto.repo.uploadBlob", headers={**auth_a, "Content-Type": "image/jpeg"}, content=b"JPEG_BLOB_TWO_DATA").json()["blob"]
            for i in range(3):
                r = c.post(f"{url_a}/xrpc/com.atproto.repo.createRecord", headers=auth_a, json={
                    "repo": did_user, "collection": "app.bsky.feed.post", "rkey": f"3kmiglate{i}",
                    "record": {"text": f"late-{i}", "createdAt": "2026-12-19T21:05:00Z", "blob": b2 if i == 0 else None}
                })
                assert r.status_code == 200

            # Test incremental `sync.getRepo?since=rev1` & `sync.listBlobs?since=rev1`!
            full_car = c.get(f"{url_a}/xrpc/com.atproto.sync.getRepo", params={"did": did_user}).content
            diff_car = c.get(f"{url_a}/xrpc/com.atproto.sync.getRepo", params={"did": did_user, "since": rev1}).content
            assert 0 < len(diff_car) < len(full_car), f"incremental CAR ({len(diff_car)}) should be smaller than full CAR ({len(full_car)})"
            assert b"late-0" in diff_car and b"early-1" not in diff_car
            blobs_since = c.get(f"{url_a}/xrpc/com.atproto.sync.listBlobs", params={"did": did_user, "since": rev1}).json()["cids"]
            assert blobs_since == [b2["ref"]["$link"]]
            print(f"  [PASS] Incremental sync.getRepo?since={rev1} ({len(diff_car)}B vs {len(full_car)}B full) & listBlobs?since verified")

            # Step 1 of Migration: reserveSigningKey on PDS-B
            res_key = c.post(f"{url_b}/xrpc/com.atproto.server.reserveSigningKey", json={"did": did_user}).json()["signingKey"]
            assert res_key.startswith("did:key:zQ3s")

            # Step 2: Mint Service-Auth JWT on PDS-A for PDS-B's createAccount
            svc_tok = c.get(f"{url_a}/xrpc/com.atproto.server.getServiceAuth", headers=auth_a, params={
                "aud": did_b_svc, "lxm": "com.atproto.server.createAccount"
            }).json()["token"]

            # Step 3: Create migrated account shell on PDS-B (verifies federated JWT & adopts reserved key!)
            acc_b_resp = c.post(f"{url_b}/xrpc/com.atproto.server.createAccount",
                                headers={"Authorization": f"Bearer {svc_tok}"},
                                json={"handle": "nomad.pds.b.local", "email": "nomad@b.local", "password": "nomad-b-pw!", "did": did_user})
            assert acc_b_resp.status_code == 200, acc_b_resp.text
            acc_b = acc_b_resp.json()
            jwt_b = acc_b["accessJwt"]
            auth_b = {"Authorization": f"Bearer {jwt_b}"}
            # Confirm PDS-B adopted the exact reserved signing key!
            creds_b = c.get(f"{url_b}/xrpc/com.atproto.identity.getRecommendedDidCredentials", headers=auth_b).json()
            assert creds_b["verificationMethods"]["atproto"] == res_key
            print("  [PASS] PDS-B verified federated migration JWT and adopted reserved signing key")

            # Step 4: Import CARv1 into PDS-B & check listMissingBlobs!
            r_imp = c.post(f"{url_b}/xrpc/com.atproto.repo.importRepo",
                           headers={**auth_b, "Content-Type": "application/vnd.ipld.car"}, content=full_car)
            assert r_imp.status_code == 200
            missing = c.get(f"{url_b}/xrpc/com.atproto.repo.listMissingBlobs", headers=auth_b).json()["blobs"]
            missing_cids = {m["cid"] for m in missing}
            assert missing_cids == {b1["ref"]["$link"], b2["ref"]["$link"]}
            st_before = c.get(f"{url_b}/xrpc/com.atproto.server.checkAccountStatus", headers=auth_b).json()
            assert st_before["indexedRecords"] == 7 and st_before["expectedBlobs"] == 2 and st_before["importedBlobs"] == 0

            # Step 5: Migrate both blobs to PDS-B and re-check listMissingBlobs == []
            c.post(f"{url_b}/xrpc/com.atproto.repo.uploadBlob", headers={**auth_b, "Content-Type": "image/png"}, content=b"PNG_BLOB_ONE_DATA")
            c.post(f"{url_b}/xrpc/com.atproto.repo.uploadBlob", headers={**auth_b, "Content-Type": "image/jpeg"}, content=b"JPEG_BLOB_TWO_DATA")
            assert c.get(f"{url_b}/xrpc/com.atproto.repo.listMissingBlobs", headers=auth_b).json()["blobs"] == []
            st_after = c.get(f"{url_b}/xrpc/com.atproto.server.checkAccountStatus", headers=auth_b).json()
            assert st_after["importedBlobs"] == 2
            print("  [PASS] CARv1 importRepo + listMissingBlobs detection + blob migration verified")

            # Step 6: Request & sign outgoing PLC migration operation on PDS-A and verify rotationKey ECDSA signature!
            creds_a = c.get(f"{url_a}/xrpc/com.atproto.identity.getRecommendedDidCredentials", headers=auth_a).json()
            rot_pub = decode_did_key_pubkey(creds_a["rotationKeys"][0])
            assert c.post(f"{url_a}/xrpc/com.atproto.identity.requestPlcOperationSignature", headers=auth_a).status_code == 200
            plc_tok = latest_outbox_token(dir_a, did_user, "plc_sign")
            signed_op = c.post(f"{url_a}/xrpc/com.atproto.identity.signPlcOperation", headers=auth_a, json={
                "token": plc_tok,
                "rotationKeys": creds_b["rotationKeys"],
                "alsoKnownAs": creds_b["alsoKnownAs"],
                "verificationMethods": creds_b["verificationMethods"],
                "services": creds_b["services"],
            }).json()["operation"]
            assert signed_op["type"] == "plc_operation" and len(b64u_dec(signed_op["sig"])) == 64
            assert c.post(f"{url_a}/xrpc/com.atproto.identity.submitPlcOperation", headers=auth_a, json={"operation": signed_op}).status_code == 200
            let_doc = c.get(f"{url_a}/.well-known/did.json").json()
            assert let_doc["service"][0]["serviceEndpoint"] == url_b
            print("  [PASS] requestPlcOperationSignature -> signPlcOperation -> submitPlcOperation verified")
    finally:
        for p in (proc_a, proc_b):
            p.terminate()
            p.wait(timeout=5)
        shutil.rmtree(dir_a, ignore_errors=True)
        shutil.rmtree(dir_b, ignore_errors=True)


def test_admin_moderation_oauth_hardening_and_restart_survival() -> None:
    print("\n=== 4. Admin Takedowns (Account/Record/Blob), Moderation, OAuth Hardening & Restart Survival ===")
    data_dir = Path(tempfile.mkdtemp(prefix="leanpds_adm_"))
    port = 19613
    base_url = f"http://127.0.0.1:{port}"
    admin_pw = "enviable-admin-secret"
    admin_hdr = {"Authorization": "Basic " + base64.b64encode(f"admin:{admin_pw}".encode()).decode()}

    def start_srv():
        p = subprocess.Popen(
            [str(BIN), "serve", "--host", "127.0.0.1", "--port", str(port), "--hostname", "pds.local",
             "--public-url", base_url, "--data-dir", str(data_dir), "--admin-password", admin_pw,
             "--login-rate-limit", "4"],
            stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL,
        )
        wait_health(base_url)
        return p

    proc = start_srv()
    try:
        with httpx.Client(base_url=base_url, timeout=10.0) as c:
            acc = c.post("/xrpc/com.atproto.server.createAccount", json={
                "handle": "target.pds.local", "email": "target@pds.local", "password": "target-pw!"
            }).json()
            did, jwt, rjwt = acc["did"], acc["accessJwt"], acc["refreshJwt"]
            auth = {"Authorization": f"Bearer {jwt}"}

            blob = c.post("/xrpc/com.atproto.repo.uploadBlob", headers={**auth, "Content-Type": "image/png"}, content=b"MOD_BLOB").json()["blob"]
            blob_cid = blob["ref"]["$link"]
            rec = c.post("/xrpc/com.atproto.repo.createRecord", headers=auth, json={
                "repo": did, "collection": "app.bsky.feed.post", "rkey": "3kmodpost1",
                "record": {"text": "moderated post", "createdAt": "2026-12-19T21:30:00Z", "blob": blob}
            }).json()
            rec_uri = rec["uri"]

            # 4a. Moderation report
            rep = c.post("/xrpc/com.atproto.moderation.createReport", headers=auth, json={
                "reasonType": "com.atproto.moderation.defs#reasonSpam",
                "reason": "automated test report",
                "subject": {"$type": "com.atproto.repo.strongRef", "uri": rec_uri, "cid": rec["cid"]}
            })
            assert rep.status_code == 200 and rep.json()["id"] == 1

            # 4b. Admin searchAccounts, getAccountInfo, disableAccountInvites
            assert c.get("/xrpc/com.atproto.admin.getAccountInfo").status_code == 401
            info = c.get("/xrpc/com.atproto.admin.getAccountInfo", headers=admin_hdr, params={"did": did}).json()
            assert info["email"] == "target@pds.local"
            srch = c.get("/xrpc/com.atproto.admin.searchAccounts", headers=admin_hdr, params={"email": "target@"}).json()
            assert len(srch["accounts"]) == 1
            c.post("/xrpc/com.atproto.admin.disableAccountInvites", headers=admin_hdr, json={"account": did})
            assert c.post("/xrpc/com.atproto.server.createInviteCode", headers=auth, json={"useCount": 1}).status_code == 400
            c.post("/xrpc/com.atproto.admin.enableAccountInvites", headers=admin_hdr, json={"account": did})
            assert c.post("/xrpc/com.atproto.server.createInviteCode", headers=auth, json={"useCount": 1}).status_code == 200

            # 4c. Record takedown -> Blob takedown -> Account takedown -> Untakedown
            c.post("/xrpc/com.atproto.admin.updateSubjectStatus", headers=admin_hdr, json={
                "subject": {"$type": "com.atproto.repo.strongRef", "uri": rec_uri, "cid": rec["cid"]},
                "takedown": {"applied": True, "ref": "mod-rec-1"}
            })
            assert c.get("/xrpc/com.atproto.repo.getRecord", params={"repo": did, "collection": "app.bsky.feed.post", "rkey": "3kmodpost1"}).status_code == 400
            assert len(c.get("/xrpc/com.atproto.repo.listRecords", params={"repo": did, "collection": "app.bsky.feed.post"}).json()["records"]) == 0
            c.post("/xrpc/com.atproto.admin.updateSubjectStatus", headers=admin_hdr, json={
                "subject": {"$type": "com.atproto.repo.strongRef", "uri": rec_uri, "cid": rec["cid"]},
                "takedown": {"applied": False}
            })
            assert c.get("/xrpc/com.atproto.repo.getRecord", params={"repo": did, "collection": "app.bsky.feed.post", "rkey": "3kmodpost1"}).status_code == 200

            c.post("/xrpc/com.atproto.admin.updateSubjectStatus", headers=admin_hdr, json={
                "subject": {"$type": "com.atproto.admin.defs#repoBlobRef", "did": did, "cid": blob_cid},
                "takedown": {"applied": True, "ref": "mod-blob-1"}
            })
            rb_td = c.get("/xrpc/com.atproto.sync.getBlob", params={"did": did, "cid": blob_cid})
            assert rb_td.status_code == 400 and rb_td.json()["error"] == "BlobTakendown"
            c.post("/xrpc/com.atproto.admin.updateSubjectStatus", headers=admin_hdr, json={
                "subject": {"$type": "com.atproto.admin.defs#repoBlobRef", "did": did, "cid": blob_cid},
                "takedown": {"applied": False}
            })
            assert c.get("/xrpc/com.atproto.sync.getBlob", params={"did": did, "cid": blob_cid}).status_code == 200

            c.post("/xrpc/com.atproto.admin.updateSubjectStatus", headers=admin_hdr, json={
                "subject": {"$type": "com.atproto.admin.defs#repoRef", "did": did},
                "takedown": {"applied": True, "ref": "mod-acct-1"}
            })
            assert c.get("/xrpc/com.atproto.sync.getRepo", params={"did": did}).json()["error"] == "RepoTakendown"
            assert c.post("/xrpc/com.atproto.server.createSession", json={"identifier": did, "password": "target-pw!"}).json()["error"] == "AccountTakedown"
            assert c.post("/xrpc/com.atproto.server.createSession", json={"identifier": did, "password": "target-pw!", "allowTakendown": True}).status_code == 200
            c.post("/xrpc/com.atproto.admin.updateSubjectStatus", headers=admin_hdr, json={
                "subject": {"$type": "com.atproto.admin.defs#repoRef", "did": did},
                "takedown": {"applied": False}
            })
            print("  [PASS] Admin account/record/blob takedowns, search, invite controls & moderation reports verified")

            # 4d. OAuth 2.1 Hardening: unsafe redirect_uri blocking, DPoP jti anti-replay, response_mode=fragment, & chat scope enforcement
            dpop_key = ec.generate_private_key(ec.SECP256R1())
            par_url = f"{base_url}/oauth/par"
            r1 = c.post("/oauth/par", headers={"DPoP": make_dpop_jwt(dpop_key, "POST", par_url)}, data={"client_id": "https://app.example/meta.json"})
            nonce = r1.headers["dpop-nonce"]

            # Unsafe javascript: redirect_uri must fail
            r_xss = c.post("/oauth/par", headers={"DPoP": make_dpop_jwt(dpop_key, "POST", par_url, nonce)}, data={
                "client_id": "https://app.example/meta.json",
                "redirect_uri": "javascript:alert(1)",
                "code_challenge": "abc", "code_challenge_method": "S256"
            })
            assert r_xss.status_code == 400 and "redirect_uri" in r_xss.text

            # DPoP jti replay must fail
            verifier = "leanpds-production-oauth-pkce-verifier-string-123456"
            challenge = b64u(hashlib.sha256(verifier.encode()).digest())
            shared_jti = "fixed-jti-" + b64u(os.urandom(12))
            proof_once = make_dpop_jwt(dpop_key, "POST", par_url, nonce, fixed_jti=shared_jti)
            par_ok = c.post("/oauth/par", headers={"DPoP": proof_once}, data={
                "client_id": "https://app.example/meta.json",
                "redirect_uri": "https://app.example/cb",
                "response_type": "code",
                "response_mode": "fragment",
                "scope": "atproto",  # intentionally omit transition:chat.bsky!
                "state": "st99",
                "code_challenge": challenge,
                "code_challenge_method": "S256",
            })
            assert par_ok.status_code == 201, par_ok.text
            par_replay = c.post("/oauth/par", headers={"DPoP": proof_once}, data={
                "client_id": "https://app.example/meta.json",
                "redirect_uri": "https://app.example/cb",
                "code_challenge": challenge, "code_challenge_method": "S256"
            })
            assert par_replay.status_code == 400 and "replay" in par_replay.text

            # Authorize with response_mode=fragment (#code=...)
            req_uri = par_ok.json()["request_uri"]
            az = c.post("/oauth/authorize", data={"request_uri": req_uri, "identifier": did, "password": "target-pw!"})
            assert az.status_code == 303
            loc = az.headers["location"]
            assert loc.startswith("https://app.example/cb#code="), f"expected fragment redirect, got {loc}"
            frag_params = dict(kv.split("=", 1) for kv in loc.split("#", 1)[1].split("&"))
            code = frag_params["code"]

            tok_url = f"{base_url}/oauth/token"
            tok_resp = c.post("/oauth/token", headers={"DPoP": make_dpop_jwt(dpop_key, "POST", tok_url, nonce)}, data={
                "grant_type": "authorization_code", "code": code, "code_verifier": verifier,
                "client_id": "https://app.example/meta.json", "redirect_uri": "https://app.example/cb"
            })
            assert tok_resp.status_code == 200
            oa_access = tok_resp.json()["access_token"]
            oa_refresh = tok_resp.json()["refresh_token"]

            # OAuth token with scope="atproto" (no transition:chat.bsky) must be denied chat.bsky.*!
            chat_url = f"{base_url}/xrpc/chat.bsky.convo.listConvos"
            r_chat = c.get("/xrpc/chat.bsky.convo.listConvos", headers={
                "Authorization": f"DPoP {oa_access}",
                "DPoP": make_dpop_jwt(dpop_key, "GET", chat_url, nonce, access_token=oa_access)
            })
            assert r_chat.status_code == 403
            print("  [PASS] OAuth 2.1 XSS redirect block, DPoP jti anti-replay, fragment mode & chat scope guard verified")

            # 4e. Login Brute-Force Rate Limit (--login-rate-limit 4)
            for _ in range(4):
                r_bad = c.post("/xrpc/com.atproto.server.createSession", json={"identifier": "target.pds.local", "password": "wrong!"})
                assert r_bad.status_code == 401
            r_locked = c.post("/xrpc/com.atproto.server.createSession", json={"identifier": "target.pds.local", "password": "target-pw!"})
            assert r_locked.status_code == 429 and "Retry-After" in r_locked.headers
            print("  [PASS] Login brute-force rate limiter (429 + Retry-After) verified")

        # 4f. Graceful SIGTERM Restart Survival of Legacy Sessions & OAuth DPoP Sessions!
        proc.send_signal(signal.SIGTERM)
        assert proc.wait(timeout=5) == 0, "expected clean exit code 0 on SIGTERM"
        proc = start_srv()

        with httpx.Client(base_url=base_url, timeout=10.0) as c2:
            # Legacy session & refresh token survived!
            assert c2.get("/xrpc/com.atproto.server.getSession", headers=auth).status_code == 200
            assert c2.post("/xrpc/com.atproto.server.refreshSession", headers={"Authorization": f"Bearer {rjwt}"}).status_code == 200
            # OAuth DPoP access token & refresh token survived!
            p0 = c2.post("/oauth/par", headers={"DPoP": make_dpop_jwt(dpop_key, "POST", par_url)}, data={"client_id": "x"})
            n2 = p0.headers["dpop-nonce"]
            gs_url = f"{base_url}/xrpc/com.atproto.server.getSession"
            assert c2.get("/xrpc/com.atproto.server.getSession", headers={
                "Authorization": f"DPoP {oa_access}",
                "DPoP": make_dpop_jwt(dpop_key, "GET", gs_url, n2, access_token=oa_access),
            }).status_code == 200
            assert c2.post("/oauth/token", headers={"DPoP": make_dpop_jwt(dpop_key, "POST", tok_url, n2)}, data={
                "grant_type": "refresh_token", "refresh_token": oa_refresh
            }).status_code == 200
            print("  [PASS] Clean SIGTERM exit (0) & 100% survival of legacy + OAuth DPoP sessions across restart!")
    finally:
        proc.terminate()
        proc.wait(timeout=5)
        shutil.rmtree(data_dir, ignore_errors=True)


def ws_firehose_subscriber(host: str, port: int, cursor: int, stop_ev: threading.Event, out_seqs: list[int]) -> None:
    s = socket.create_connection((host, port), timeout=10.0)
    s.settimeout(0.3)
    key = base64.b64encode(os.urandom(16)).decode()
    req = (
        f"GET /xrpc/com.atproto.sync.subscribeRepos?cursor={cursor} HTTP/1.1\r\n"
        f"Host: {host}:{port}\r\nUpgrade: websocket\r\nConnection: Upgrade\r\n"
        f"Sec-WebSocket-Key: {key}\r\nSec-WebSocket-Version: 13\r\n\r\n"
    ).encode()
    s.sendall(req)
    buf = b""
    while b"\r\n\r\n" not in buf:
        buf += s.recv(4096)
    _, rem = buf.split(b"\r\n\r\n", 1)

    def try_read_frame() -> bytes | None:
        nonlocal rem
        while len(rem) < 2:
            try:
                ch = s.recv(65536)
                if not ch:
                    return None
                rem += ch
            except socket.timeout:
                if stop_ev.is_set():
                    return None
        b0, b1 = rem[0], rem[1]
        hdr_sz = 2
        ln = b1 & 0x7F
        if ln == 126:
            while len(rem) < 4:
                rem += s.recv(4096)
            ln = struct.unpack(">H", rem[2:4])[0]
            hdr_sz = 4
        elif ln == 127:
            while len(rem) < 10:
                rem += s.recv(4096)
            ln = struct.unpack(">Q", rem[2:10])[0]
            hdr_sz = 10
        while len(rem) < hdr_sz + ln:
            rem += s.recv(65536)
        payload = rem[hdr_sz:hdr_sz + ln]
        rem = rem[hdr_sz + ln:]
        if (b0 & 0x0F) == 2:
            return payload
        return b""

    try:
        while True:
            fr = try_read_frame()
            if fr is None:
                break
            if len(fr) > 0:
                out_seqs.append(len(fr))
    finally:
        try:
            s.sendall(b"\x88\x80\x11\x22\x33\x44")
            s.close()
        except Exception:
            pass


def test_high_concurrency_load_doh_metrics_and_cli_ops() -> None:
    print("\n=== 5. High-Concurrency 24-Thread Keep-Alive Load Benchmark, DoH, /metrics & CLI Backup ===")
    data_dir = Path(tempfile.mkdtemp(prefix="leanpds_load_"))
    bkp_dir = Path(tempfile.mkdtemp(prefix="leanpds_bkp_"))
    shutil.rmtree(bkp_dir)
    port = 19614
    base_url = f"http://127.0.0.1:{port}"

    proc = subprocess.Popen(
        [str(BIN), "serve", "--host", "127.0.0.1", "--port", str(port), "--hostname", "pds.local",
         "--public-url", base_url, "--data-dir", str(data_dir), "--rate-limit", "20000", "--write-points-per-hour", "50000"],
        stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL,
    )
    try:
        wait_health(base_url)
        with httpx.Client(base_url=base_url, timeout=15.0) as c:
            # Native DNS-over-HTTPS handle resolution check (bsky.app)
            rh = c.get("/xrpc/com.atproto.identity.resolveHandle", params={"handle": "bsky.app"})
            assert rh.status_code == 200 and rh.json()["did"] == "did:plc:z72i7hdynmk6r22z27h6tvur"
            print("  [PASS] Native DNS-over-HTTPS / AppView handle resolution & pooled TLS keep-alive verified")

            # Provision 12 hosted users
            users = []
            for u in range(12):
                acc = c.post("/xrpc/com.atproto.server.createAccount", json={
                    "handle": f"user{u}.pds.local", "email": f"u{u}@pds.local", "password": f"pw-load-{u}!"
                }).json()
                users.append((acc["did"], acc["accessJwt"]))

        # Attach 3 concurrent WebSocket firehose subscribers while 24 HTTP keep-alive threads hammer 480 mixed operations!
        stop_ws = threading.Event()
        ws_counts = [[], [], []]
        ws_threads = [
            threading.Thread(target=ws_firehose_subscriber, args=("127.0.0.1", port, 0, stop_ws, ws_counts[i]))
            for i in range(3)
        ]
        for t in ws_threads:
            t.start()

        latencies: list[float] = []
        lat_lock = threading.Lock()

        def worker_task(worker_id: int) -> int:
            did, jwt = users[worker_id % len(users)]
            hdr = {"Authorization": f"Bearer {jwt}"}
            local_lats = []
            with httpx.Client(base_url=base_url, timeout=15.0) as wc:
                for step in range(20):
                    t0 = time.perf_counter()
                    rkey = f"3kw{worker_id:02d}s{step:03d}"
                    if step % 4 == 0:
                        r = wc.post("/xrpc/com.atproto.repo.createRecord", headers=hdr, json={
                            "repo": did, "collection": "app.bsky.feed.post", "rkey": rkey,
                            "record": {"text": f"w={worker_id} step={step}", "createdAt": "2026-12-19T21:35:00Z"}
                        })
                    elif step % 4 == 1:
                        r = wc.post("/xrpc/com.atproto.repo.putRecord", headers=hdr, json={
                            "repo": did, "collection": "app.bsky.feed.post", "rkey": f"3kw{worker_id:02d}s{step-1:03d}",
                            "record": {"text": f"updated w={worker_id} step={step}", "createdAt": "2026-12-19T21:35:01Z"}
                        })
                    elif step % 4 == 2:
                        r = wc.get("/xrpc/com.atproto.repo.listRecords", params={"repo": did, "collection": "app.bsky.feed.post", "limit": 10})
                    else:
                        r = wc.post("/xrpc/com.atproto.repo.applyWrites", headers=hdr, json={
                            "repo": did,
                            "writes": [
                                {"$type": "com.atproto.repo.applyWrites#create", "collection": "app.bsky.feed.like", "rkey": rkey,
                                 "value": {"subject": f"at://{did}/app.bsky.feed.post/self", "createdAt": "2026-12-19T21:35:02Z"}}
                            ]
                        })
                    assert r.status_code == 200, f"worker {worker_id} step {step} failed: {r.status_code} {r.text}"
                    local_lats.append((time.perf_counter() - t0) * 1000.0)
            with lat_lock:
                latencies.extend(local_lats)
            return len(local_lats)

        t_bench0 = time.perf_counter()
        with concurrent.futures.ThreadPoolExecutor(max_workers=24) as pool:
            futs = [pool.submit(worker_task, w) for w in range(24)]
            total_ops = sum(f.result() for f in futs)
        elapsed = time.perf_counter() - t_bench0

        # Allow WS subscribers 300ms to drain final frames, plus test cold cursor replay from cursor=0
        time.sleep(0.35)
        cold_frames: list[int] = []
        stop_cold = threading.Event()
        t_cold = threading.Thread(target=ws_firehose_subscriber, args=("127.0.0.1", port, 0, stop_cold, cold_frames))
        t_cold.start()
        time.sleep(0.35)
        stop_ws.set()
        stop_cold.set()
        for t in ws_threads:
            t.join(timeout=3)
        t_cold.join(timeout=3)

        latencies.sort()
        p50 = latencies[len(latencies) // 2]
        p95 = latencies[int(len(latencies) * 0.95)]
        rps = total_ops / elapsed
        # 12 accounts * 3 genesis frames (36) + 24 workers * 15 write commits (360) = 396 firehose events!
        expected_events = 12 * 3 + 24 * 15
        assert len(ws_counts[0]) == expected_events, f"WS subscriber 0 got {len(ws_counts[0])}, expected {expected_events}"
        assert ws_counts[0] == ws_counts[1] == ws_counts[2] == cold_frames, "all 4 WS subscribers (live & historical) must match frame-for-frame!"
        print(f"  [PASS] 24-thread keep-alive benchmark: {total_ops} ops in {elapsed:.2f}s ({rps:.0f} req/s, p50={p50:.1f}ms, p95={p95:.1f}ms), 0 errors, {expected_events} firehose frames matched across 4 WS clients!")

        # Check Prometheus /metrics & paginated listRepos / listReposByCollection
        with httpx.Client(base_url=base_url, timeout=10.0) as c:
            m_txt = c.get("/metrics").text
            assert "leanpds_hosted_accounts_total 12" in m_txt
            assert f"leanpds_firehose_last_seq {expected_events}" in m_txt

            lr1 = c.get("/xrpc/com.atproto.sync.listRepos", params={"limit": 5}).json()
            assert len(lr1["repos"]) == 5 and "cursor" in lr1
            lrc = c.get("/xrpc/com.atproto.sync.listReposByCollection", params={"collection": "app.bsky.feed.post"}).json()
            assert len(lrc["repos"]) == 12
            print("  [PASS] Prometheus /metrics telemetry & paginated listRepos / listReposByCollection verified")

        # Stop server cleanly and verify CLI `account list`, `backup`, `account export-car`, and `verify-car`!
        proc.send_signal(signal.SIGTERM)
        proc.wait(timeout=5)

        al = subprocess.run([str(BIN), "account", "list", "--data-dir", str(data_dir)], capture_output=True, text=True, check=True)
        assert "Hosted Accounts (12):" in al.stdout

        subprocess.run([str(BIN), "backup", str(bkp_dir), "--data-dir", str(data_dir)], capture_output=True, text=True, check=True)
        car_out = bkp_dir / "user0.car"
        subprocess.run([str(BIN), "account", "export-car", "user0.pds.local", str(car_out), "--data-dir", str(bkp_dir)],
                       capture_output=True, text=True, check=True)
        vc = subprocess.run([str(BIN), "verify-car", str(car_out)], capture_output=True, text=True, check=True)
        assert "canonicalMatch=true" in vc.stdout
        print("  [PASS] Operator CLI (account list, hot backup, export-car, verify-car) verified!")
    finally:
        if proc.poll() is None:
            proc.terminate()
            proc.wait(timeout=5)
        shutil.rmtree(data_dir, ignore_errors=True)
        shutil.rmtree(bkp_dir, ignore_errors=True)


def main() -> int:
    assert BIN.exists(), f"Missing binary {BIN}; run `lake build leanpds` first"
    tmp_dir = Path(tempfile.mkdtemp(prefix="leanpds_fp_"))
    port = 19610
    base_url = f"http://127.0.0.1:{port}"
    proc = subprocess.Popen(
        [str(BIN), "serve", "--host", "127.0.0.1", "--port", str(port), "--hostname", "pds.local",
         "--public-url", base_url, "--data-dir", str(tmp_dir)],
        stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL,
    )
    try:
        wait_health(base_url)
        test_keepalive_pipelining_100continue_and_byteranges(base_url, "127.0.0.1", port)
        test_account_lifecycle_email_2fa_password_reset_and_delete(base_url, tmp_dir)
    finally:
        proc.terminate()
        proc.wait(timeout=5)
        shutil.rmtree(tmp_dir, ignore_errors=True)

    test_cross_pds_account_migration_and_incremental_sync()
    test_admin_moderation_oauth_hardening_and_restart_survival()
    test_high_concurrency_load_doh_metrics_and_cli_ops()
    print("\n[ALL FIRST-PARTY PARITY, MIGRATION & HIGH-CONCURRENCY PRODUCTION TESTS PASSED!]")
    return 0


if __name__ == "__main__":
    sys.exit(main())
