#!/usr/bin/env python3
"""
Regression Replay #001: Outbound TLS CA Bundle Resolution under Static Elan OpenSSL

Discovered via `real-testing` Scenario S6.

- Interface: Real `leanpds serve` binary + HTTP XRPC proxy (`GET /xrpc/app.bsky.actor.getProfile?actor=bsky.app`)
- Prerequisites: Outbound HTTPS reachability to `https://api.bsky.app:443`
- Expected Result: HTTP 200 JSON containing `"did": "did:plc:z72i7hdynmk6r22z27h6tvur"`
- Original Observed Failure:
    HTTP 502 {"error":"UpstreamFailure","message":"Upstream XRPC proxy error: SSL_connect failed: error:0A000086:SSL routines::certificate verify failed"}
  Root Cause: Lean's toolchain links a static `libssl.a` whose compiled-in `OPENSSLDIR` does not
  match host Linux CA trust store paths (`/etc/ssl/cert.pem`, `/etc/pki/ca-trust/extracted/pem/tls-ca-bundle.pem`,
  `/etc/ssl/certs/ca-certificates.crt`), causing `SSL_CTX_set_default_verify_paths` to load 0 root CAs.
- Replay Command:
    python3 repros/repro_001_outbound_tls_ca_bundle.py
"""

import os
import shutil
import subprocess
import sys
import tempfile
import time
import httpx

BIN_PATH = os.path.abspath(os.path.join(os.path.dirname(__file__), "..", ".lake", "build", "bin", "leanpds"))


def main() -> int:
    tmp_dir = tempfile.mkdtemp(prefix="leanpds_repro_001_")
    port = 15583
    proc = subprocess.Popen(
        [
            BIN_PATH, "serve",
            "--host", "127.0.0.1",
            "--port", str(port),
            "--data-dir", tmp_dir,
            "--appview-url", "https://api.bsky.app",
        ],
        stdout=subprocess.PIPE,
        stderr=subprocess.STDOUT,
    )
    try:
        base = f"http://127.0.0.1:{port}"
        for _ in range(50):
            try:
                if httpx.get(f"{base}/xrpc/_health", timeout=0.5).status_code == 200:
                    break
            except Exception:
                time.sleep(0.08)

        resp = httpx.get(f"{base}/xrpc/app.bsky.actor.getProfile", params={"actor": "bsky.app"}, timeout=15.0)
        if resp.status_code != 200:
            print(f"[FAIL] Expected HTTP 200 from outbound TLS AppView proxy, got {resp.status_code}: {resp.text}", file=sys.stderr)
            return 1
        data = resp.json()
        if data.get("did") != "did:plc:z72i7hdynmk6r22z27h6tvur":
            print(f"[FAIL] Unexpected DID in proxied profile: {data}", file=sys.stderr)
            return 1
        print(f"[PASS] repro_001_outbound_tls_ca_bundle: HTTP 200 did={data['did']} handle={data.get('handle')}")
        return 0
    finally:
        proc.terminate()
        try:
            proc.wait(timeout=3)
        except subprocess.TimeoutExpired:
            proc.kill()
        shutil.rmtree(tmp_dir, ignore_errors=True)


if __name__ == "__main__":
    sys.exit(main())
