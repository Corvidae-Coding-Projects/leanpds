#!/usr/bin/env python3
"""
Real-Testing Verification Suite for:
  1. Pure-Lean ATProto Lexicon v1 Validator (`com.atproto.lexicon.validate` & `repo.*` `validate` gate)
  2. `lexicon.garden` Parity (`com.atproto.lexicon.resolveLexicon` w/ ETag/304/412 & live network fallback,
     `garden.lexicon.browse` segment-aligned prefix & pagination, `/llms.txt`, `/lexicon/.../llms.txt`,
     and `POST /mcp` JSON-RPC 2.0 Streamable HTTP across all 6 MCP tools & resources)
  3. Granular OAuth 2.1 Scopes & `include:<permission-set-nsid>` (`app.bsky.authCreatePosts`) DPoP Enforcement
  4. Remaining `com.atproto.*` Endpoints (`identity.resolveDid`/`resolveIdentity`/`refreshIdentity`,
     `admin.sendEmail`/`updateAccountSigningKey`, `server.reserveKemKey`, `sync.getCheckout`/`getHostStatus`/`listHosts`,
     `label.queryLabels`)
  5. Native ATProto Spaces (`com.atproto.space.*` & `com.atproto.memberspace.*`) Multi-User Engine,
     Live `confirmRegistration` + `notifySpaceUpdate` Webhooks, STAR Export/Import & Restart Persistence.
"""

import base64
import hashlib
import http.server
import json
import os
import re
import shutil
import signal
import socket
import subprocess
import sys
import tempfile
import threading
import time
import urllib.parse
from pathlib import Path

import httpx
from cryptography.hazmat.primitives import hashes
from cryptography.hazmat.primitives.asymmetric import ec
from cryptography.hazmat.primitives.asymmetric.utils import decode_dss_signature

REPO_ROOT = Path(__file__).resolve().parent.parent
BIN = REPO_ROOT / ".lake" / "build" / "bin" / "leanpds"


def b64u(data: bytes) -> str:
    return base64.urlsafe_b64encode(data).rstrip(b"=").decode("ascii")


def b64u_dec(s: str) -> bytes:
    pad = "=" * ((4 - (len(s) % 4)) % 4)
    return base64.urlsafe_b64decode(s + pad)


def pick_free_port() -> int:
    with socket.socket(socket.AF_INET, socket.SOCK_STREAM) as s:
        s.bind(("127.0.0.1", 0))
        return s.getsockname()[1]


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


def make_dpop_jwt(
    priv_key: ec.EllipticCurvePrivateKey,
    method: str,
    htu: str,
    nonce: str | None = None,
    access_token: str | None = None,
) -> str:
    nums = priv_key.public_key().public_numbers()
    jwk = {
        "kty": "EC",
        "crv": "P-256",
        "x": b64u(nums.x.to_bytes(32, "big")),
        "y": b64u(nums.y.to_bytes(32, "big")),
    }
    hdr = {"alg": "ES256", "typ": "dpop+jwt", "jwk": jwk}
    claims: dict = {
        "jti": b64u(os.urandom(16)),
        "htm": method,
        "htu": htu,
        "iat": int(time.time()),
    }
    if nonce is not None:
        claims["nonce"] = nonce
    if access_token is not None:
        claims["ath"] = b64u(hashlib.sha256(access_token.encode()).digest())
    signing_input = (
        f"{b64u(json.dumps(hdr, separators=(',', ':')).encode())}."
        f"{b64u(json.dumps(claims, separators=(',', ':')).encode())}"
    ).encode()
    der_sig = priv_key.sign(signing_input, ec.ECDSA(hashes.SHA256()))
    r_int, s_int = decode_dss_signature(der_sig)
    n_p256 = 0xFFFFFFFF00000000FFFFFFFFFFFFFFFFBCE6FAADA7179E84F3B9CAC2FC632551
    if s_int > n_p256 // 2:
        s_int = n_p256 - s_int
    raw_sig = r_int.to_bytes(32, "big") + s_int.to_bytes(32, "big")
    return signing_input.decode() + "." + b64u(raw_sig)


def obtain_oauth_session(base_url: str, identifier: str, password: str, scope: str) -> tuple[str, ec.EllipticCurvePrivateKey, str]:
    dpop_key = ec.generate_private_key(ec.SECP256R1())
    code_verifier = b64u(os.urandom(32))
    code_challenge = b64u(hashlib.sha256(code_verifier.encode()).digest())
    par_url = f"{base_url}/oauth/par"
    par_form = {
        "client_id": "https://client.example/oauth-client-metadata.json",
        "redirect_uri": "https://client.example/cb",
        "response_type": "code",
        "scope": scope,
        "state": "st-123",
        "code_challenge": code_challenge,
        "code_challenge_method": "S256",
    }
    r1 = httpx.post(par_url, data=par_form, headers={"DPoP": make_dpop_jwt(dpop_key, "POST", par_url)})
    assert r1.status_code == 400 and r1.json()["error"] == "use_dpop_nonce", r1.text
    nonce = r1.headers["dpop-nonce"]

    r2 = httpx.post(par_url, data=par_form, headers={"DPoP": make_dpop_jwt(dpop_key, "POST", par_url, nonce=nonce)})
    if r2.status_code != 201:
        raise ValueError(f"PAR_REJECTED:{r2.status_code}:{r2.text}")
    request_uri = r2.json()["request_uri"]
    nonce = r2.headers.get("dpop-nonce", nonce)

    r_auth = httpx.post(
        f"{base_url}/oauth/authorize",
        data={"request_uri": request_uri, "identifier": identifier, "password": password},
        follow_redirects=False,
    )
    assert r_auth.status_code == 303, r_auth.text
    loc = r_auth.headers["location"]
    qs = urllib.parse.parse_qs(urllib.parse.urlparse(loc).query)
    code = qs["code"][0]

    tok_url = f"{base_url}/oauth/token"
    tok_form = {
        "grant_type": "authorization_code",
        "code": code,
        "redirect_uri": "https://client.example/cb",
        "client_id": "https://client.example/oauth-client-metadata.json",
        "code_verifier": code_verifier,
    }
    rt = httpx.post(tok_url, data=tok_form, headers={"DPoP": make_dpop_jwt(dpop_key, "POST", tok_url, nonce=nonce)})
    if rt.status_code == 400 and rt.json().get("error") == "use_dpop_nonce":
        nonce = rt.headers["dpop-nonce"]
        rt = httpx.post(tok_url, data=tok_form, headers={"DPoP": make_dpop_jwt(dpop_key, "POST", tok_url, nonce=nonce)})
    assert rt.status_code == 200, rt.text
    access_token = rt.json()["access_token"]
    nonce = rt.headers.get("dpop-nonce", nonce)
    return access_token, dpop_key, nonce


def dpop_request(
    client: httpx.Client,
    base_url: str,
    method: str,
    path: str,
    access_token: str,
    dpop_key: ec.EllipticCurvePrivateKey,
    nonce: str,
    **kwargs,
) -> tuple[httpx.Response, str]:
    htu_path = path.split("?")[0]
    htu = f"{base_url}{htu_path}"
    extra_headers = dict(kwargs.pop("headers", {}))
    extra_headers["Authorization"] = f"DPoP {access_token}"
    extra_headers["DPoP"] = make_dpop_jwt(dpop_key, method, htu, nonce=nonce, access_token=access_token)
    resp = client.request(method, f"{base_url}{path}", headers=extra_headers, **kwargs)
    if resp.status_code == 401 and "dpop-nonce" in resp.headers:
        nonce = resp.headers["dpop-nonce"]
        extra_headers["DPoP"] = make_dpop_jwt(dpop_key, method, htu, nonce=nonce, access_token=access_token)
        resp = client.request(method, f"{base_url}{path}", headers=extra_headers, **kwargs)
    return resp, nonce


def start_pds(data_dir: Path, port: int, admin_pw: str = "secret-admin-pw") -> subprocess.Popen:
    env = os.environ.copy()
    env["PDS_ADMIN_PASSWORD"] = admin_pw
    env["PDS_DEV_RETURN_TOKENS"] = "true"
    proc = subprocess.Popen(
        [
            str(BIN),
            "serve",
            "--host",
            "127.0.0.1",
            "--port",
            str(port),
            "--hostname",
            "localhost",
            "--public-url",
            f"http://127.0.0.1:{port}",
            "--data-dir",
            str(data_dir),
        ],
        env=env,
        stdout=subprocess.DEVNULL,
        stderr=subprocess.PIPE,
    )
    wait_health(f"http://127.0.0.1:{port}")
    return proc


def stop_pds(proc: subprocess.Popen) -> None:
    if proc.poll() is None:
        proc.send_signal(signal.SIGTERM)
        proc.wait(timeout=5)


def main() -> None:
    assert BIN.exists(), f"Missing compiled binary {BIN}"
    tmp_dir = Path(tempfile.mkdtemp(prefix="leanpds_lex_spaces_"))
    port = pick_free_port()
    base_url = f"http://127.0.0.1:{port}"
    admin_pw = "lex-spaces-admin-99"
    admin_hdr = {"Authorization": "Basic " + base64.b64encode(f"admin:{admin_pw}".encode()).decode()}

    webhook_events: list[dict] = []
    webhook_port = pick_free_port()

    class SpaceSyncWebhookHandler(http.server.BaseHTTPRequestHandler):
        def log_message(self, format, *args):
            pass

        def do_POST(self):
            ln = int(self.headers.get("Content-Length", "0"))
            raw = self.rfile.read(ln)
            payload = json.loads(raw.decode())
            if self.path == "/xrpc/com.atproto.space.confirmRegistration":
                resp = json.dumps({"challenge": payload["challenge"]}).encode()
                self.send_response(200)
                self.send_header("Content-Type", "application/json")
                self.send_header("Content-Length", str(len(resp)))
                self.end_headers()
                self.wfile.write(resp)
            elif self.path == "/xrpc/com.atproto.space.notifySpaceUpdate":
                webhook_events.append(payload)
                resp = b"{}"
                self.send_response(200)
                self.send_header("Content-Type", "application/json")
                self.send_header("Content-Length", "2")
                self.end_headers()
                self.wfile.write(resp)
            else:
                self.send_response(404)
                self.end_headers()

    webhook_srv = http.server.ThreadingHTTPServer(("127.0.0.1", webhook_port), SpaceSyncWebhookHandler)
    webhook_thread = threading.Thread(target=webhook_srv.serve_forever, daemon=True)
    webhook_thread.start()

    proc = start_pds(tmp_dir, port, admin_pw)
    try:
        with httpx.Client(timeout=15.0) as c:
            # Create Alice, Bob, and Carol accounts
            ra = c.post(f"{base_url}/xrpc/com.atproto.server.createAccount", json={
                "handle": "alice.localhost", "email": "alice@example.test", "password": "alice-password-1"
            })
            assert ra.status_code == 200, ra.text
            alice = ra.json()
            alice_hdr = {"Authorization": f"Bearer {alice['accessJwt']}"}

            rb = c.post(f"{base_url}/xrpc/com.atproto.server.createAccount", json={
                "handle": "bob.localhost", "email": "bob@example.test", "password": "bob-password-1"
            })
            assert rb.status_code == 200, rb.text
            bob = rb.json()
            bob_hdr = {"Authorization": f"Bearer {bob['accessJwt']}"}

            rc = c.post(f"{base_url}/xrpc/com.atproto.server.createAccount", json={
                "handle": "carol.localhost", "email": "carol@example.test", "password": "carol-password-1"
            })
            assert rc.status_code == 200, rc.text
            carol = rc.json()
            carol_hdr = {"Authorization": f"Bearer {carol['accessJwt']}"}

            # =========================================================================
            # SECTION 1: Lexicon v1 Schema & Data Validator + Record Validation Gate
            # =========================================================================
            print("[1/5] Testing pure-Lean Lexicon v1 validator & repo record validation gate...")
            note_schema = {
                "lexicon": 1,
                "id": "garden.lexicon.testNote",
                "defs": {
                    "main": {
                        "type": "record",
                        "description": "A verified note record with typed constraints.",
                        "key": "tid",
                        "record": {
                            "type": "object",
                            "required": ["text", "rating", "createdAt"],
                            "properties": {
                                "text": {"type": "string", "minLength": 2, "maxLength": 40},
                                "rating": {"type": "integer", "minimum": 1, "maximum": 5},
                                "createdAt": {"type": "string", "format": "datetime"},
                                "cover": {"type": "blob", "accept": ["image/*"], "maxSize": 1024},
                                "tag": {"type": "ref", "ref": "#tagObj"},
                            },
                        },
                    },
                    "tagObj": {
                        "type": "object",
                        "required": ["label"],
                        "properties": {
                            "label": {"type": "string", "enum": ["science", "lean4", "atproto"]},
                        },
                    },
                },
            }

            # 1a. Reject malformed com.atproto.lexicon.schema records
            bad_lex = {"lexicon": 2, "id": "garden.lexicon.bad", "defs": {"main": {"type": "object"}}}
            r_bad_pub = c.post(f"{base_url}/xrpc/com.atproto.repo.putRecord", headers=alice_hdr, json={
                "repo": alice["did"], "collection": "com.atproto.lexicon.schema",
                "rkey": "garden.lexicon.bad", "record": bad_lex
            })
            assert r_bad_pub.status_code == 400, f"Expected 400 on lexicon:2, got {r_bad_pub.status_code}"

            # 1b. Publish valid custom lexicon schema record to Alice's repo
            r_pub_lex = c.post(f"{base_url}/xrpc/com.atproto.repo.putRecord", headers=alice_hdr, json={
                "repo": alice["did"], "collection": "com.atproto.lexicon.schema",
                "rkey": "garden.lexicon.testNote", "record": note_schema
            })
            assert r_pub_lex.status_code == 200, r_pub_lex.text
            assert r_pub_lex.json()["validationStatus"] == "valid"
            published_lex_cid = r_pub_lex.json()["cid"]

            # 1c. Test POST /xrpc/com.atproto.lexicon.validate (valid, invalid bounds, flags)
            rv_ok = c.post(f"{base_url}/xrpc/com.atproto.lexicon.validate", json={
                "schema": note_schema,
                "record": {
                    "text": "Formally verified PDS!",
                    "rating": 5,
                    "createdAt": "2026-12-19T22:00:00Z",
                    "tag": {"label": "lean4"},
                },
            })
            assert rv_ok.status_code == 200 and rv_ok.json()["valid"] is True, rv_ok.text

            rv_bad = c.post(f"{base_url}/xrpc/com.atproto.lexicon.validate", json={
                "schema": note_schema,
                "record": {
                    "text": "x",  # below minLength 2
                    "rating": 9,  # above maximum 5
                    "createdAt": "not-a-date",
                    "tag": {"label": "invalid-enum"},
                },
            })
            assert rv_bad.status_code == 200 and rv_bad.json()["valid"] is False
            assert len(rv_bad.json()["errors"]) >= 4, rv_bad.json()

            # Lenient datetime & legacy blob flags
            rv_legacy_deny = c.post(f"{base_url}/xrpc/com.atproto.lexicon.validate", json={
                "schema": note_schema,
                "record": {
                    "text": "Legacy test",
                    "rating": 3,
                    "createdAt": "2026-12-19 22:00:00",
                    "cover": {"cid": published_lex_cid, "mimeType": "image/png"},
                },
            })
            assert rv_legacy_deny.json()["valid"] is False

            rv_legacy_allow = c.post(f"{base_url}/xrpc/com.atproto.lexicon.validate", json={
                "schema": note_schema,
                "record": {
                    "text": "Legacy test",
                    "rating": 3,
                    "createdAt": "2026-12-19 22:00:00",
                    "cover": {"cid": published_lex_cid, "mimeType": "image/png"},
                },
                "flags": {"allowLegacyBlob": True, "allowLenientDatetime": True},
            })
            assert rv_legacy_allow.json()["valid"] is True, rv_legacy_allow.text

            # 1d. Test repo.createRecord with validate=true / validate=false
            r_strict_fail = c.post(f"{base_url}/xrpc/com.atproto.repo.createRecord", headers=alice_hdr, json={
                "repo": alice["did"],
                "collection": "garden.lexicon.testNote",
                "validate": True,
                "record": {"text": "Too high rating", "rating": 42, "createdAt": "2026-12-19T22:00:00Z"},
            })
            assert r_strict_fail.status_code == 400, r_strict_fail.text

            r_unknown_lex = c.post(f"{base_url}/xrpc/com.atproto.repo.createRecord", headers=alice_hdr, json={
                "repo": alice["did"],
                "collection": "invalid.nonexistent9999.record",
                "validate": True,
                "record": {"hello": "world"},
            })
            assert r_unknown_lex.status_code == 400 and r_unknown_lex.json()["error"] == "LexiconNotFound", r_unknown_lex.text

            r_strict_ok = c.post(f"{base_url}/xrpc/com.atproto.repo.createRecord", headers=alice_hdr, json={
                "repo": alice["did"],
                "collection": "garden.lexicon.testNote",
                "validate": True,
                "record": {"text": "Strict valid note", "rating": 5, "createdAt": "2026-12-19T22:00:00Z"},
            })
            assert r_strict_ok.status_code == 200 and r_strict_ok.json()["validationStatus"] == "valid", r_strict_ok.text

            r_skip_val = c.post(f"{base_url}/xrpc/com.atproto.repo.createRecord", headers=alice_hdr, json={
                "repo": alice["did"],
                "collection": "garden.lexicon.testNote",
                "validate": False,
                "record": {"text": "Unvalidated custom payload", "rating": 999},
            })
            assert r_skip_val.status_code == 200 and r_skip_val.json()["validationStatus"] == "unknown", r_skip_val.text

            # =========================================================================
            # SECTION 2: lexicon.garden Parity (resolveLexicon, browse, llms.txt, MCP)
            # =========================================================================
            print("[2/5] Testing lexicon.garden XRPC (resolveLexicon, ETag/304/412, browse), llms.txt & MCP...")
            r_res_local = c.get(f"{base_url}/xrpc/com.atproto.lexicon.resolveLexicon", params={"nsid": "garden.lexicon.testNote"})
            assert r_res_local.status_code == 200, r_res_local.text
            assert r_res_local.json()["cid"] == published_lex_cid
            assert r_res_local.json()["uri"] == f"at://{alice['did']}/com.atproto.lexicon.schema/garden.lexicon.testNote"
            etag = r_res_local.headers["etag"]

            r_304 = c.get(
                f"{base_url}/xrpc/com.atproto.lexicon.resolveLexicon",
                params={"nsid": "garden.lexicon.testNote"},
                headers={"If-None-Match": etag},
            )
            assert r_304.status_code == 304

            r_412 = c.get(
                f"{base_url}/xrpc/com.atproto.lexicon.resolveLexicon",
                params={"nsid": "garden.lexicon.testNote"},
                headers={"If-Match": '"bafyreifake0000000"'},
            )
            assert r_412.status_code == 412

            # Live network fallback resolution from _lexicon DNS / https://lexicon.garden!
            r_live_ext = c.get(
                f"{base_url}/xrpc/com.atproto.lexicon.resolveLexicon",
                params={"nsid": "community.lexicon.bookmarks.bookmark"},
            )
            assert r_live_ext.status_code == 200, f"Live lexicon.garden resolution failed: {r_live_ext.text}"
            assert r_live_ext.json()["schema"]["id"] == "community.lexicon.bookmarks.bookmark"

            # garden.lexicon.browse segment-aligned prefix & pagination
            r_br_seg = c.get(f"{base_url}/xrpc/garden.lexicon.browse", params={"prefix": "garden.lex"})
            assert r_br_seg.status_code == 200 and r_br_seg.json()["lexicons"] == []

            r_br_hit = c.get(f"{base_url}/xrpc/garden.lexicon.browse", params={"prefix": "garden.lexicon"})
            assert r_br_hit.status_code == 200
            assert "garden.lexicon.browse" in r_br_hit.json()["lexicons"]
            assert "garden.lexicon.testNote" in r_br_hit.json()["lexicons"]

            r_br_ps = c.get(f"{base_url}/xrpc/garden.lexicon.browse", params={"prefix": "app.bsky", "lexiconType": "permission-set"})
            assert r_br_ps.status_code == 200
            assert r_br_ps.json()["lexicons"] == ["app.bsky.authCreatePosts", "app.bsky.authFullApp"]

            r_br_p1 = c.get(f"{base_url}/xrpc/garden.lexicon.browse", params={"prefix": "com.atproto", "limit": 3})
            assert r_br_p1.status_code == 200 and len(r_br_p1.json()["lexicons"]) == 3
            cur1 = r_br_p1.json()["cursor"]
            r_br_p2 = c.get(f"{base_url}/xrpc/garden.lexicon.browse", params={"prefix": "com.atproto", "limit": 3, "cursor": cur1})
            assert r_br_p2.status_code == 200 and len(r_br_p2.json()["lexicons"]) == 3
            assert set(r_br_p1.json()["lexicons"]).isdisjoint(set(r_br_p2.json()["lexicons"]))

            r_br_bad_cur = c.get(f"{base_url}/xrpc/garden.lexicon.browse", params={"prefix": "com.atproto", "cursor": "%%%invalid%%%"})
            assert r_br_bad_cur.status_code == 400 and r_br_bad_cur.json()["error"] == "InvalidCursor"

            # /llms.txt & /lexicon/<did>/<nsid>/llms.txt
            r_llms_root = c.get(f"{base_url}/llms.txt")
            assert r_llms_root.status_code == 200 and "garden.lexicon.testNote" in r_llms_root.text
            r_llms_lex = c.get(f"{base_url}/lexicon/{alice['did']}/garden.lexicon.testNote/llms.txt")
            assert r_llms_lex.status_code == 200 and "# garden.lexicon.testNote" in r_llms_lex.text

            # POST /mcp JSON-RPC 2.0 Streamable HTTP
            r_mcp_init = c.post(f"{base_url}/mcp", json={"jsonrpc": "2.0", "id": 1, "method": "initialize", "params": {}})
            assert r_mcp_init.status_code == 200 and "tools" in r_mcp_init.json()["result"]["capabilities"]

            r_mcp_notif = c.post(f"{base_url}/mcp", json={"jsonrpc": "2.0", "method": "notifications/initialized"})
            assert r_mcp_notif.status_code == 202

            r_mcp_tools = c.post(f"{base_url}/mcp", json={"jsonrpc": "2.0", "id": 2, "method": "tools/list", "params": {}})
            tool_names = [t["name"] for t in r_mcp_tools.json()["result"]["tools"]]
            assert set(tool_names) == {
                "resolve_lexicon", "search_lexicons", "describe_lexicon",
                "validate_lexicon", "check_compatibility", "discover_permission_sets"
            }

            r_mcp_res_read = c.post(f"{base_url}/mcp", json={
                "jsonrpc": "2.0", "id": 3, "method": "resources/read",
                "params": {"uri": "lexicon://browse/garden.lexicon"}
            })
            browse_res_obj = json.loads(r_mcp_res_read.json()["result"]["contents"][0]["text"])
            assert browse_res_obj["totalCount"] >= 2

            # MCP check_compatibility (compatible vs breaking)
            note_v2_compat = json.loads(json.dumps(note_schema))
            note_v2_compat["defs"]["main"]["record"]["properties"]["subtitle"] = {"type": "string", "maxLength": 100}
            r_compat_ok = c.post(f"{base_url}/mcp", json={
                "jsonrpc": "2.0", "id": 4, "method": "tools/call",
                "params": {"name": "check_compatibility", "arguments": {"from_schema": note_schema, "to_schema": note_v2_compat}}
            })
            assert r_compat_ok.json()["result"]["structuredContent"]["compatible"] is True

            note_v3_break = json.loads(json.dumps(note_v2_compat))
            note_v3_break["defs"]["main"]["record"]["required"].append("subtitle")
            r_compat_br = c.post(f"{base_url}/mcp", json={
                "jsonrpc": "2.0", "id": 5, "method": "tools/call",
                "params": {"name": "check_compatibility", "arguments": {"from_schema": note_schema, "to_schema": note_v3_break}}
            })
            assert r_compat_br.json()["result"]["structuredContent"]["compatible"] is False

            # MCP discover_permission_sets
            r_disc_ps = c.post(f"{base_url}/mcp", json={
                "jsonrpc": "2.0", "id": 6, "method": "tools/call",
                "params": {"name": "discover_permission_sets", "arguments": {"collections": ["app.bsky.feed.post"]}}
            })
            ps_found = [p["oauthScope"] for p in r_disc_ps.json()["result"]["structuredContent"]["permissionSets"]]
            assert "include:app.bsky.authCreatePosts" in ps_found
            assert "include:app.bsky.authFullApp" in ps_found

            # =========================================================================
            # SECTION 3: Granular OAuth 2.1 Scopes & permission-set Enforcement
            # =========================================================================
            print("[3/5] Testing granular OAuth 2.1 scopes & include:app.bsky.authCreatePosts DPoP enforcement...")
            # Reject non-permission-set NSID in include:<nsid> at PAR
            try:
                obtain_oauth_session(base_url, "alice.localhost", "alice-password-1", "atproto include:app.bsky.feed.post")
                raise AssertionError("Expected PAR to reject non-permission-set include:app.bsky.feed.post")
            except ValueError as e:
                assert "invalid_scope" in str(e)

            oa_tok, oa_key, oa_nonce = obtain_oauth_session(
                base_url,
                "alice.localhost",
                "alice-password-1",
                "atproto include:app.bsky.authCreatePosts blob:image/*",
            )

            # Allowed: createRecord on app.bsky.feed.post
            r_oa_create, oa_nonce = dpop_request(
                c, base_url, "POST", "/xrpc/com.atproto.repo.createRecord", oa_tok, oa_key, oa_nonce,
                json={
                    "repo": alice["did"],
                    "collection": "app.bsky.feed.post",
                    "record": {"text": "Post via granular authCreatePosts!", "createdAt": "2026-12-19T22:01:00Z"},
                },
            )
            assert r_oa_create.status_code == 200, r_oa_create.text
            created_rkey = r_oa_create.json()["uri"].split("/")[-1]

            # Denied: deleteRecord on app.bsky.feed.post (authCreatePosts only allows action=['create'])
            r_oa_del, oa_nonce = dpop_request(
                c, base_url, "POST", "/xrpc/com.atproto.repo.deleteRecord", oa_tok, oa_key, oa_nonce,
                json={"repo": alice["did"], "collection": "app.bsky.feed.post", "rkey": created_rkey},
            )
            assert r_oa_del.status_code == 403, f"Expected 403 on deleteRecord, got {r_oa_del.status_code}"

            # Denied: createRecord on app.bsky.graph.follow
            r_oa_follow, oa_nonce = dpop_request(
                c, base_url, "POST", "/xrpc/com.atproto.repo.createRecord", oa_tok, oa_key, oa_nonce,
                json={
                    "repo": alice["did"],
                    "collection": "app.bsky.graph.follow",
                    "record": {"subject": bob["did"], "createdAt": "2026-12-19T22:01:00Z"},
                },
            )
            assert r_oa_follow.status_code == 403, r_oa_follow.text

            # Allowed: uploadBlob image/png; Denied: uploadBlob application/pdf
            r_oa_img, oa_nonce = dpop_request(
                c, base_url, "POST", "/xrpc/com.atproto.repo.uploadBlob", oa_tok, oa_key, oa_nonce,
                content=b"\x89PNG\r\n\x1a\nfakeimage", headers={"Content-Type": "image/png"},
            )
            assert r_oa_img.status_code == 200, r_oa_img.text
            uploaded_blob_obj = r_oa_img.json()["blob"]

            r_oa_pdf, oa_nonce = dpop_request(
                c, base_url, "POST", "/xrpc/com.atproto.repo.uploadBlob", oa_tok, oa_key, oa_nonce,
                content=b"%PDF-1.7", headers={"Content-Type": "application/pdf"},
            )
            assert r_oa_pdf.status_code == 403

            # Email withheld from getSession without account:email / transition:email
            r_oa_sess, oa_nonce = dpop_request(c, base_url, "GET", "/xrpc/com.atproto.server.getSession", oa_tok, oa_key, oa_nonce)
            assert r_oa_sess.status_code == 200 and "email" not in r_oa_sess.json()

            # =========================================================================
            # SECTION 4: Remaining com.atproto.* Endpoints (Identity, Admin, KEM, Sync, Label)
            # =========================================================================
            print("[4/5] Testing reserveKemKey, resolveDid/resolveIdentity/refreshIdentity, admin, sync.listHosts & queryLabels...")
            kem_target_did = "did:plc:abcdefghijklmnopqrstuv23"
            r_kem = c.post(f"{base_url}/xrpc/com.atproto.server.reserveKemKey", json={"did": kem_target_did})
            assert r_kem.status_code == 200 and r_kem.json()["kemKey"].startswith("did:key:z")
            r_sig = c.post(f"{base_url}/xrpc/com.atproto.server.reserveSigningKey", json={"did": kem_target_did})
            assert r_sig.status_code == 200

            r_dave = c.post(f"{base_url}/xrpc/com.atproto.server.createAccount", json={
                "did": kem_target_did, "handle": "dave.localhost", "email": "dave@example.test", "password": "dave-password-1"
            })
            assert r_dave.status_code == 200, r_dave.text
            vm_ids = [vm["id"] for vm in r_dave.json()["didDoc"]["verificationMethod"]]
            assert f"{kem_target_did}#atproto" in vm_ids
            assert f"{kem_target_did}#atproto_kem" in vm_ids

            # resolveDid / resolveIdentity / refreshIdentity
            r_rdid = c.get(f"{base_url}/xrpc/com.atproto.identity.resolveDid", params={"did": alice["did"]})
            assert r_rdid.status_code == 200 and r_rdid.json()["didDoc"]["id"] == alice["did"]

            r_rid = c.get(f"{base_url}/xrpc/com.atproto.identity.resolveIdentity", params={"identifier": "alice.localhost"})
            assert r_rid.status_code == 200 and r_rid.json()["did"] == alice["did"] and r_rid.json()["handle"] == "alice.localhost"

            r_ref_id = c.post(f"{base_url}/xrpc/com.atproto.identity.refreshIdentity", json={"identifier": alice["did"]})
            assert r_ref_id.status_code == 200 and r_ref_id.json()["handle"] == "alice.localhost"

            # admin.sendEmail & admin.updateAccountSigningKey
            r_mail = c.post(f"{base_url}/xrpc/com.atproto.admin.sendEmail", headers=admin_hdr, json={
                "recipientDid": bob["did"], "senderDid": alice["did"],
                "subject": "Welcome to LeanPDS", "content": "Hello from verified Lean 4!"
            })
            assert r_mail.status_code == 200 and r_mail.json()["sent"] is True

            r_new_key = c.post(f"{base_url}/xrpc/com.atproto.server.reserveSigningKey", json={})
            new_did_key = r_new_key.json()["signingKey"]
            r_upd_key = c.post(f"{base_url}/xrpc/com.atproto.admin.updateAccountSigningKey", headers=admin_hdr, json={
                "did": kem_target_did, "signingKey": new_did_key
            })
            assert r_upd_key.status_code == 200

            # sync.getCheckout, sync.getHostStatus, sync.listHosts
            r_chk = c.get(f"{base_url}/xrpc/com.atproto.sync.getCheckout", params={"did": alice["did"]})
            assert r_chk.status_code == 200 and r_chk.headers["content-type"].startswith("application/vnd.ipld.car")

            r_hs = c.get(f"{base_url}/xrpc/com.atproto.sync.getHostStatus", params={"hostname": "localhost"})
            assert r_hs.status_code == 200 and r_hs.json()["status"] == "active" and r_hs.json()["accountCount"] >= 4
            assert c.get(f"{base_url}/xrpc/com.atproto.sync.getHostStatus", params={"hostname": "unknown.invalid"}).status_code == 404

            r_lh = c.get(f"{base_url}/xrpc/com.atproto.sync.listHosts")
            assert r_lh.status_code == 200 and len(r_lh.json()["hosts"]) == 1

            # label.queryLabels on taken-down record
            target_post_uri = f"at://{alice['did']}/app.bsky.feed.post/{created_rkey}"
            r_td = c.post(f"{base_url}/xrpc/com.atproto.admin.updateSubjectStatus", headers=admin_hdr, json={
                "subject": {"$type": "com.atproto.repo.strongRef", "uri": target_post_uri, "cid": r_oa_create.json()["cid"]},
                "takedown": {"applied": True, "ref": "mod-ticket-77"},
            })
            assert r_td.status_code == 200
            r_lbl = c.get(f"{base_url}/xrpc/com.atproto.label.queryLabels", params={"uriPatterns": f"at://{alice['did']}/*"})
            assert r_lbl.status_code == 200
            labels = r_lbl.json()["labels"]
            assert any(l["uri"] == target_post_uri and l["val"] == "!takedown" for l in labels), labels

            # =========================================================================
            # SECTION 5: Native ATProto Spaces Engine, Live Sync Webhooks & Restart
            # =========================================================================
            print("[5/5] Testing ATProto Spaces (personalspace, memberspace, multi-user writes, sync webhooks & restart)...")
            # 5a. Personal space creation & PolicyMismatch guard
            r_ps = c.post(f"{base_url}/xrpc/com.atproto.space.createSpace", headers=alice_hdr, json={
                "spaceType": "app.bsky.space.bookmarks",
                "skey": "personal-vault",
                "policy": {"$type": "com.atproto.personalspace.policy"},
            })
            assert r_ps.status_code == 200, r_ps.text
            personal_space = r_ps.json()["space"]
            assert personal_space == f"at://{alice['did']}/app.bsky.space.bookmarks/personal-vault"

            r_pm = c.get(f"{base_url}/xrpc/com.atproto.memberspace.listMembers", headers=alice_hdr, params={"space": personal_space})
            assert r_pm.status_code == 400 and r_pm.json()["error"] == "PolicyMismatch"

            # Bob cannot write to Alice's personal space
            r_bob_deny = c.post(f"{base_url}/xrpc/com.atproto.space.createRecord", headers=bob_hdr, json={
                "space": personal_space, "repo": bob["did"],
                "collection": "garden.lexicon.testNote",
                "record": {"text": "Unauthorized", "rating": 1, "createdAt": "2026-12-19T22:02:00Z"},
            })
            assert r_bob_deny.status_code == 403

            # 5b. Collaborative memberspace with Bob (read+write) and Carol (read-only)
            r_ms = c.post(f"{base_url}/xrpc/com.atproto.space.createSpace", headers=alice_hdr, json={
                "spaceType": "app.bsky.space.group",
                "skey": "lean4-dev-room",
                "policy": {"$type": "com.atproto.memberspace.policy", "publicRead": False, "publicWrite": False},
            })
            assert r_ms.status_code == 200, r_ms.text
            team_space = r_ms.json()["space"]

            r_put_m = c.post(f"{base_url}/xrpc/com.atproto.memberspace.putMembers", headers=alice_hdr, json={
                "space": team_space,
                "members": [
                    {"did": bob["did"], "read": True, "write": True},
                    {"did": carol["did"], "read": True, "write": False},
                ],
            })
            assert r_put_m.status_code == 200
            r_list_m = c.get(f"{base_url}/xrpc/com.atproto.memberspace.listMembers", headers=alice_hdr, params={"space": team_space})
            assert r_list_m.status_code == 200 and len(r_list_m.json()["members"]) == 2

            # 5c. Carol obtains delegation token -> authorizes external syncer with live webhook confirmation!
            r_del_tok = c.get(f"{base_url}/xrpc/com.atproto.space.getDelegationToken", headers=carol_hdr, params={"space": team_space})
            assert r_del_tok.status_code == 200
            del_token = r_del_tok.json()["token"]

            r_sync_auth = c.post(f"{base_url}/xrpc/com.atproto.space.authorizeSpaceSync", json={
                "space": team_space,
                "credentialKey": new_did_key,
                "delegationToken": del_token,
                "notify": {
                    "endpoint": f"http://127.0.0.1:{webhook_port}",
                    "token": "webhook-sync-tok-1",
                },
            })
            assert r_sync_auth.status_code == 200, r_sync_auth.text
            space_cred = r_sync_auth.json()["credential"]
            sync_hdr = {"Authorization": f"Bearer {space_cred}", "Accept-Signature": "space-mac"}

            # 5d. Alice writes a record with blob attachment; Bob applies a batch write; Carol is blocked from writing
            r_sp_alice = c.post(f"{base_url}/xrpc/com.atproto.space.createRecord", headers=alice_hdr, json={
                "space": team_space,
                "repo": alice["did"],
                "collection": "garden.lexicon.testNote",
                "validate": True,
                "record": {
                    "text": "Alice space note",
                    "rating": 5,
                    "createdAt": "2026-12-19T22:03:00Z",
                    "cover": uploaded_blob_obj,
                },
            })
            assert r_sp_alice.status_code == 200 and r_sp_alice.json()["validationStatus"] == "valid", r_sp_alice.text
            alice_sp_rkey = r_sp_alice.json()["uri"].split("/")[-1]

            r_sp_bob = c.post(f"{base_url}/xrpc/com.atproto.space.applyWrites", headers=bob_hdr, json={
                "space": team_space,
                "repo": bob["did"],
                "validate": True,
                "writes": [
                    {
                        "$type": "com.atproto.space.applyWrites#create",
                        "collection": "garden.lexicon.testNote",
                        "value": {"text": "Bob reply 1", "rating": 4, "createdAt": "2026-12-19T22:03:05Z"},
                    },
                    {
                        "$type": "com.atproto.space.applyWrites#create",
                        "collection": "garden.lexicon.testNote",
                        "value": {"text": "Bob reply 2", "rating": 5, "createdAt": "2026-12-19T22:03:06Z"},
                    },
                ],
            })
            assert r_sp_bob.status_code == 200 and len(r_sp_bob.json()["results"]) == 2, r_sp_bob.text

            r_sp_carol_write = c.post(f"{base_url}/xrpc/com.atproto.space.createRecord", headers=carol_hdr, json={
                "space": team_space, "repo": carol["did"],
                "collection": "garden.lexicon.testNote",
                "record": {"text": "Carol read-only", "rating": 3, "createdAt": "2026-12-19T22:03:07Z"},
            })
            assert r_sp_carol_write.status_code == 403

            # Wait briefly for async notifySpaceUpdate webhook deliveries
            deadline = time.time() + 3.0
            while len(webhook_events) < 2 and time.time() < deadline:
                time.sleep(0.05)
            assert len(webhook_events) >= 2, f"Expected >=2 notifySpaceUpdate webhooks, got {webhook_events}"
            assert all(ev["space"] == team_space and ev["token"] == "webhook-sync-tok-1" for ev in webhook_events)

            # 5e. Syncer reads writers, records, commits, ops, blobs & STAR repo archive using ONLY space_cred + MAC!
            r_writers = c.get(f"{base_url}/xrpc/com.atproto.space.listWriters", headers=sync_hdr, params={"space": team_space})
            assert r_writers.status_code == 200
            writer_dids = [w["repo"] for w in r_writers.json()["repos"]]
            assert set(writer_dids) == {alice["did"], bob["did"]}

            r_sget = c.get(f"{base_url}/xrpc/com.atproto.space.getRecord", headers=sync_hdr, params={
                "space": team_space, "repo": alice["did"], "collection": "garden.lexicon.testNote", "rkey": alice_sp_rkey
            })
            assert r_sget.status_code == 200 and "signature" in r_sget.headers

            r_sops = c.get(f"{base_url}/xrpc/com.atproto.space.listRepoOps", headers=sync_hdr, params={
                "space": team_space, "repo": bob["did"]
            })
            assert r_sops.status_code == 200 and len(r_sops.json()["ops"]) == 2
            assert r_sops.json()["commit"]["ver"] == 1

            r_sblobs = c.get(f"{base_url}/xrpc/com.atproto.space.listBlobs", headers=sync_hdr, params={
                "space": team_space, "repo": alice["did"]
            })
            blob_cid = uploaded_blob_obj["ref"]["$link"]
            assert r_sblobs.status_code == 200 and blob_cid in r_sblobs.json()["cids"]

            r_sblob_raw = c.get(f"{base_url}/xrpc/com.atproto.space.getBlob", headers=sync_hdr, params={
                "space": team_space, "repo": alice["did"], "cid": blob_cid
            })
            assert r_sblob_raw.status_code == 200 and r_sblob_raw.content == b"\x89PNG\r\n\x1a\nfakeimage"

            # Export STAR metadata & STAR repo archive
            r_exp_meta = c.get(f"{base_url}/xrpc/com.atproto.space.exportSpaceMeta", headers=alice_hdr, params={"space": team_space})
            assert r_exp_meta.status_code == 200 and r_exp_meta.headers["content-type"].startswith("application/vnd.dasl.star")
            r_exp_repo = c.get(f"{base_url}/xrpc/com.atproto.space.getRepo", headers=sync_hdr, params={"space": team_space, "repo": bob["did"]})
            assert r_exp_repo.status_code == 200 and r_exp_repo.headers["content-type"].startswith("application/vnd.dasl.star")

            # Revoke space credential JTI via notifyCredentialsRevoked
            cred_claims = json.loads(b64u_dec(space_cred.split(".")[1]).decode())
            r_rev = c.post(f"{base_url}/xrpc/com.atproto.space.notifyCredentialsRevoked", json={
                "space": team_space, "credentials": [cred_claims["jti"]]
            })
            assert r_rev.status_code == 200
            r_after_rev = c.get(f"{base_url}/xrpc/com.atproto.space.listWriters", headers=sync_hdr, params={"space": team_space})
            assert r_after_rev.status_code == 403

        # 5f. Graceful SIGTERM + Restart Persistence check!
        stop_pds(proc)
        proc = start_pds(tmp_dir, port, admin_pw)
        with httpx.Client(timeout=10.0) as c2:
            # Verify Spaces, Lexicon cache, and revoked space credentials all survived restart!
            r_ls_after = c2.get(f"{base_url}/xrpc/com.atproto.space.listSpaces", headers=alice_hdr)
            assert r_ls_after.status_code == 200
            listed_uris = [s["space"] for s in r_ls_after.json()["spaces"]]
            assert personal_space in listed_uris and team_space in listed_uris

            r_recs_after = c2.get(f"{base_url}/xrpc/com.atproto.space.listRecords", headers=alice_hdr, params={
                "space": team_space, "repo": bob["did"]
            })
            assert r_recs_after.status_code == 200 and len(r_recs_after.json()["records"]) == 2

            r_lex_after = c2.get(f"{base_url}/xrpc/com.atproto.lexicon.resolveLexicon", params={"nsid": "garden.lexicon.testNote"})
            assert r_lex_after.status_code == 200 and r_lex_after.json()["cid"] == published_lex_cid

            r_rev_still = c2.get(f"{base_url}/xrpc/com.atproto.space.listWriters", headers=sync_hdr, params={"space": team_space})
            assert r_rev_still.status_code == 403

        print("ALL 5 LEXICON.GARDEN, GRANULAR OAUTH & ATPROTO SPACES SUITES PASSED!")
    finally:
        stop_pds(proc)
        webhook_srv.shutdown()
        shutil.rmtree(tmp_dir, ignore_errors=True)


if __name__ == "__main__":
    main()
