#!/usr/bin/env python3
"""
Regression Replay #005: Fast Graceful SIGTERM Drain With Open Keep-Alive Sockets

Bug discovered during real-testing:
When external clients or peer PDS connection pools held idle HTTP/1.1 Keep-Alive TCP
sockets open against `leanpds`, dedicated worker threads blocked inside a monolithic
25-second `poll()` in `leanpds_tcp_recv`, causing `SIGTERM` shutdown to hang for up to
25 seconds while Lean's runtime joined dedicated tasks.

Fix:
Sliced `leanpds_tcp_recv`'s `poll()` loop in `ffi/leanpds_net.c` into 100ms intervals
that check `g_stop_requested`, waking all idle keep-alive readers in <=100ms on SIGTERM.
"""

import shutil
import signal
import socket
import subprocess
import sys
import tempfile
import time
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parent.parent
BIN = REPO_ROOT / ".lake" / "build" / "bin" / "leanpds"


def main() -> int:
    tmp = Path(tempfile.mkdtemp(prefix="repro_005_"))
    port = 19695
    proc = subprocess.Popen(
        [str(BIN), "serve", "--host", "127.0.0.1", "--port", str(port),
         "--hostname", "pds.local", "--public-url", f"http://127.0.0.1:{port}",
         "--data-dir", str(tmp)],
        stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL,
    )
    sockets: list[socket.socket] = []
    try:
        # Wait for startup and open 8 persistent HTTP/1.1 Keep-Alive sockets left idle!
        for _ in range(40):
            try:
                s = socket.create_connection(("127.0.0.1", port), timeout=1.0)
                s.sendall(f"GET /_health HTTP/1.1\r\nHost: 127.0.0.1:{port}\r\nConnection: keep-alive\r\n\r\n".encode())
                resp = s.recv(4096)
                if b"200 OK" in resp:
                    sockets.append(s)
                    break
                s.close()
            except Exception:
                time.sleep(0.05)
        assert len(sockets) == 1, "PDS failed to start"

        for _ in range(7):
            s = socket.create_connection(("127.0.0.1", port), timeout=2.0)
            s.sendall(f"GET /xrpc/com.atproto.server.describeServer HTTP/1.1\r\nHost: 127.0.0.1:{port}\r\nConnection: keep-alive\r\n\r\n".encode())
            data = s.recv(4096)
            assert b"200 OK" in data and b"keep-alive" in data.lower()
            sockets.append(s)

        # Send SIGTERM while all 8 keep-alive sockets remain open and idle
        t0 = time.perf_counter()
        proc.send_signal(signal.SIGTERM)
        rc = proc.wait(timeout=2.5)
        elapsed_ms = (time.perf_counter() - t0) * 1000.0
        assert rc == 0, f"expected exit code 0, got {rc}"
        assert elapsed_ms < 1500.0, f"SIGTERM drain took too long ({elapsed_ms:.0f}ms)"
        print(f"[PASS] repro_005_sigterm_idle_keepalive_drain: 8 open keep-alive sockets drained cleanly in {elapsed_ms:.0f}ms (exit=0)!")
        return 0
    finally:
        for s in sockets:
            try:
                s.close()
            except Exception:
                pass
        if proc.poll() is None:
            proc.kill()
            proc.wait()
        shutil.rmtree(tmp, ignore_errors=True)


if __name__ == "__main__":
    sys.exit(main())
