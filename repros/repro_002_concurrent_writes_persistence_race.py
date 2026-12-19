#!/usr/bin/env python3
"""
Regression Replay #002: Concurrent XRPC Writes, Auto-TID `rkey` & Session Persistence Race

Discovered via `real-testing` concurrent multi-client exploration.

- Interface: Real `leanpds serve` binary hammered concurrently by 12 HTTP worker threads
  performing:
    * 25 parallel explicit-`rkey` `createRecord` mutations,
    * 20 parallel omitted-`rkey` (server-assigned TID) `createRecord` mutations,
    * 10 parallel `putRecord` upserts, and
    * 10 parallel `createSession` logins interleaved simultaneously,
  followed by OS process SIGTERM restart, WebSocket `subscribeRepos?cursor=0` WAL sequence
  order audit, and full `sync.getRepo` CARv1 OpenSSL + clean-room MST verification.
- Prerequisites: Local TCP port available
- Expected Result:
  1. All 55 parallel repo writes and 10 parallel `createSession` calls return HTTP 200
     (zero `state.json.tmp` rename races, zero microsecond auto-TID collisions, zero stale
     `createSession` state overwrites).
  2. After SIGTERM + daemon restart, WebSocket `subscribeRepos?cursor=0` streams strictly
     ordered contiguous `seq` numbers `1..58` (3 genesis frames + 55 commits).
  3. Exported `sync.getRepo` CARv1 after restart contains all expected records and matches
     the independent OpenSSL ECDSA + clean-room MST root oracle.
- Replay Command:
    python3 repros/repro_002_concurrent_writes_persistence_race.py
"""

import concurrent.futures
import os
import shutil
import sys
import tempfile
import httpx

sys.path.insert(0, os.path.abspath(os.path.join(os.path.dirname(__file__), "..", "scripts")))
from real_test_harness import PdsDaemon, RawWsClient, verify_exported_car_oracle


def main() -> int:
    tmp_dir = tempfile.mkdtemp(prefix="leanpds_repro_002_")
    port = 15584
    daemon = PdsDaemon(port, tmp_dir)
    daemon.start()
    try:
        with httpx.Client(base_url=daemon.base_url, timeout=15.0) as client:
            r_acc = client.post("/xrpc/com.atproto.server.createAccount", json={
                "handle": "concurrent.pds.local",
                "email": "concurrent@pds.local",
                "password": "ConcurrentPassword1!",
            })
            assert r_acc.status_code == 200, r_acc.text
            acc = r_acc.json()
            did = acc["did"]
            jwt = acc["accessJwt"]
            multibase = acc["didDoc"]["verificationMethod"][0]["publicKeyMultibase"]

        num_explicit = 25
        num_auto_tid = 20
        num_puts = 10
        num_sessions = 10

        def task_explicit_create(i: int):
            rkey = f"3conc_exp_{i:03d}"
            rec = {
                "$type": "app.bsky.feed.post",
                "text": f"Concurrent explicit post #{i}",
                "idx": i,
                "createdAt": "2026-12-19T20:00:00.000Z",
            }
            r = httpx.post(
                f"{daemon.base_url}/xrpc/com.atproto.repo.createRecord",
                headers={"Authorization": f"Bearer {jwt}"},
                json={"repo": did, "collection": "app.bsky.feed.post", "rkey": rkey, "record": rec},
                timeout=15.0,
            )
            return ("create_exp", i, r.status_code, r.json() if r.status_code == 200 else r.text, rec)

        def task_auto_tid_create(i: int):
            rec = {
                "$type": "app.bsky.feed.post",
                "text": f"Concurrent auto-TID post #{i}",
                "autoIdx": i,
                "createdAt": "2026-12-19T20:00:01.000Z",
            }
            r = httpx.post(
                f"{daemon.base_url}/xrpc/com.atproto.repo.createRecord",
                headers={"Authorization": f"Bearer {jwt}"},
                json={"repo": did, "collection": "app.bsky.feed.post", "record": rec},
                timeout=15.0,
            )
            return ("create_auto", i, r.status_code, r.json() if r.status_code == 200 else r.text, rec)

        def task_put_upsert(i: int):
            # Intentionally write distinct put keys concurrently alongside sessions & creates
            rkey = f"3conc_put_{i:03d}"
            rec = {
                "$type": "app.bsky.feed.like",
                "subject": f"at://{did}/app.bsky.feed.post/{i}",
                "createdAt": "2026-12-19T20:00:02.000Z",
            }
            r = httpx.post(
                f"{daemon.base_url}/xrpc/com.atproto.repo.putRecord",
                headers={"Authorization": f"Bearer {jwt}"},
                json={"repo": did, "collection": "app.bsky.feed.like", "rkey": rkey, "record": rec},
                timeout=15.0,
            )
            return ("put", i, r.status_code, r.json() if r.status_code == 200 else r.text, rec)

        def task_login_session(i: int):
            r = httpx.post(
                f"{daemon.base_url}/xrpc/com.atproto.server.createSession",
                json={"identifier": "concurrent.pds.local", "password": "ConcurrentPassword1!"},
                timeout=15.0,
            )
            return ("session", i, r.status_code, r.json() if r.status_code == 200 else r.text, None)

        expected_records = {}
        auto_uris = set()
        failures = []

        with concurrent.futures.ThreadPoolExecutor(max_workers=12) as pool:
            futs = []
            for i in range(num_explicit):
                futs.append(pool.submit(task_explicit_create, i))
            for i in range(num_auto_tid):
                futs.append(pool.submit(task_auto_tid_create, i))
            for i in range(num_puts):
                futs.append(pool.submit(task_put_upsert, i))
            for i in range(num_sessions):
                futs.append(pool.submit(task_login_session, i))

            for f in concurrent.futures.as_completed(futs):
                kind, idx, code, payload, rec = f.result()
                if code != 200:
                    failures.append((kind, idx, code, payload))
                    continue
                if kind in ("create_exp", "create_auto", "put"):
                    uri = payload["uri"]
                    path = uri.split(f"at://{did}/", 1)[1]
                    if kind == "create_auto":
                        auto_uris.add(uri)
                    expected_records[path] = rec

        if failures:
            print(f"[FAIL] {len(failures)} concurrent operations failed! Sample: {failures[:3]}", file=sys.stderr)
            return 1

        if len(auto_uris) != num_auto_tid:
            print(f"[FAIL] Auto-TID collision detected: got {len(auto_uris)} distinct URIs for {num_auto_tid} creates", file=sys.stderr)
            return 1

        # Restart daemon to verify `state.json` & `firehose.wal` on disk were not raced or overwritten!
        daemon.restart()

        total_commits = num_explicit + num_auto_tid + num_puts
        total_expected_events = 3 + total_commits
        ws = RawWsClient("127.0.0.1", port, "/xrpc/com.atproto.sync.subscribeRepos?cursor=0")
        seqs = []
        for _ in range(total_expected_events):
            _, body = ws.recv_firehose_cbor()
            seqs.append(body["seq"])
        ws.close()

        want_seqs = list(range(1, total_expected_events + 1))
        if seqs != want_seqs:
            print(f"[FAIL] Out-of-order or missing firehose.wal sequences under concurrency!\n  got:  {seqs}\n  want: {want_seqs}", file=sys.stderr)
            return 1

        r_car = httpx.get(f"{daemon.base_url}/xrpc/com.atproto.sync.getRepo", params={"did": did}, timeout=15.0)
        if r_car.status_code != 200:
            print(f"[FAIL] getRepo failed after restart: {r_car.status_code} {r_car.text}", file=sys.stderr)
            return 1

        try:
            verify_exported_car_oracle(r_car.content, did, multibase, expected_records)
        except Exception as e:
            print(f"[FAIL] Stale snapshot or missing blocks after concurrent writes + sessions + restart: {e}", file=sys.stderr)
            return 1

        print(
            f"[PASS] repro_002_concurrent_writes_persistence_race: "
            f"{total_commits} parallel writes ({num_auto_tid} auto-TID) + {num_sessions} concurrent logins, "
            f"contiguous WAL seqs 1..{total_expected_events}, and full CAR reload verified!"
        )
        return 0
    finally:
        daemon.stop()
        shutil.rmtree(tmp_dir, ignore_errors=True)


if __name__ == "__main__":
    sys.exit(main())
