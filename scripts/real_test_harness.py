#!/usr/bin/env python3
"""
Independent Real-Testing Harness & Stateful Action-Sequence Explorer for LeanPDS.

Per the `real-testing` skill:
- Exercises the actual compiled `.lake/build/bin/leanpds` binary over real CLI, TCP/HTTP/1.1,
  chunked transfer, OAuth HTML/DPoP, outbound TLS (`https://api.bsky.app`), WebSocket firehose,
  and real OS process SIGTERM + restart.
- Uses an INDEPENDENT reference oracle:
  * OpenSSL (`cryptography`) for secp256k1 & P-256 ECDSA signature verification, key decoding, and DPoP signing.
  * Standalone clean-room DAG-CBOR encoder/decoder, CIDv1/CARv1 verifier, and ATProto v3 MST
    builder written from the public ATProto spec (zero shared code with LeanPDS).
"""

import argparse
import base64
import concurrent.futures
import hashlib
import http.client
import json
import os
import random
import shutil
import signal
import socket
import struct
import subprocess
import sys
import tempfile
import time
import urllib.parse
from dataclasses import dataclass
from typing import Any, Dict, List, Optional, Tuple

import httpx
from cryptography.hazmat.primitives import hashes
from cryptography.hazmat.primitives.asymmetric import ec, utils

BIN_PATH = os.path.abspath(os.path.join(os.path.dirname(__file__), "..", ".lake", "build", "bin", "leanpds"))

B58_ALPHABET = "123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz"
SECP256K1_ORDER = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
P256_ORDER = 0xFFFFFFFF00000000FFFFFFFFFFFFFFFFBCE6FAADA7179E84F3B9CAC2FC632551


# ==============================================================================
# 1. Clean-Room Independent Reference Oracle (DAG-CBOR, CIDv1, CARv1, MST, OpenSSL)
# ==============================================================================

def b58_decode(s: str) -> bytes:
    leading = 0
    for ch in s:
        if ch == "1":
            leading += 1
        else:
            break
    num = 0
    for ch in s:
        num = num * 58 + B58_ALPHABET.index(ch)
    body = b"" if num == 0 else num.to_bytes((num.bit_length() + 7) // 8, "big")
    return (b"\x00" * leading) + body


def b32_lower_encode(raw: bytes) -> str:
    return base64.b32encode(raw).decode("ascii").lower().rstrip("=")


def b32_lower_decode(s: str) -> bytes:
    pad = (-len(s)) % 8
    return base64.b32decode(s.upper() + ("=" * pad))


def b64url_encode(raw: bytes) -> str:
    return base64.urlsafe_b64encode(raw).decode("ascii").rstrip("=")


def b64url_decode(s: str) -> bytes:
    pad = (-len(s)) % 4
    return base64.urlsafe_b64decode(s + ("=" * pad))


@dataclass(frozen=True)
class CidRef:
    raw_bytes: bytes  # 36-byte binary CIDv1

    @property
    def codec(self) -> int:
        return self.raw_bytes[1]

    @property
    def digest(self) -> bytes:
        return self.raw_bytes[4:]

    def to_str(self) -> str:
        return "b" + b32_lower_encode(self.raw_bytes)

    @staticmethod
    def from_str(s: str) -> "CidRef":
        assert s.startswith("b"), f"expected base32 multibase CID, got {s}"
        raw = b32_lower_decode(s[1:])
        assert len(raw) == 36 and raw[0] == 0x01 and raw[2] == 0x12 and raw[3] == 0x20
        return CidRef(raw)

    @staticmethod
    def for_dag_cbor(cbor_bytes: bytes) -> "CidRef":
        return CidRef(bytes([0x01, 0x71, 0x12, 0x20]) + hashlib.sha256(cbor_bytes).digest())

    @staticmethod
    def for_raw(blob_bytes: bytes) -> "CidRef":
        return CidRef(bytes([0x01, 0x55, 0x12, 0x20]) + hashlib.sha256(blob_bytes).digest())


def cbor_head(major: int, arg: int) -> bytes:
    m = major << 5
    if arg < 24:
        return bytes([m | arg])
    elif arg <= 0xFF:
        return bytes([m | 24, arg])
    elif arg <= 0xFFFF:
        return bytes([m | 25]) + struct.pack(">H", arg)
    elif arg <= 0xFFFFFFFF:
        return bytes([m | 26]) + struct.pack(">I", arg)
    elif arg <= 0xFFFFFFFFFFFFFFFF:
        return bytes([m | 27]) + struct.pack(">Q", arg)
    raise ValueError("CBOR integer overflow")


def dag_cbor_encode(val: Any) -> bytes:
    if val is None:
        return b"\xf6"
    if isinstance(val, bool):
        return b"\xf5" if val else b"\xf4"
    if isinstance(val, int):
        if val >= 0:
            return cbor_head(0, val)
        return cbor_head(1, -1 - val)
    if isinstance(val, (bytes, bytearray)):
        return cbor_head(2, len(val)) + bytes(val)
    if isinstance(val, str):
        utf8 = val.encode("utf-8")
        return cbor_head(3, len(utf8)) + utf8
    if isinstance(val, CidRef):
        payload = b"\x00" + val.raw_bytes
        return b"\xd8\x2a" + cbor_head(2, len(payload)) + payload
    if isinstance(val, list):
        return cbor_head(4, len(val)) + b"".join(dag_cbor_encode(x) for x in val)
    if isinstance(val, dict):
        # RFC 8949 / IPLD DAG-CBOR canonical sort: UTF-8 byte length first, then UTF-8 bytes
        encoded_keys = [(k.encode("utf-8"), k, v) for k, v in val.items()]
        encoded_keys.sort(key=lambda item: (len(item[0]), item[0]))
        out = [cbor_head(5, len(encoded_keys))]
        for kb, _, v in encoded_keys:
            out.append(cbor_head(3, len(kb)) + kb)
            out.append(dag_cbor_encode(v))
        return b"".join(out)
    raise TypeError(f"Unsupported DAG-CBOR value: {type(val)}")


def dag_cbor_decode_one(buf: bytes, off: int = 0) -> Tuple[Any, int]:
    if off >= len(buf):
        raise ValueError("EOF in CBOR")
    b0 = buf[off]
    major = b0 >> 5
    ai = b0 & 0x1F
    pos = off + 1
    if ai < 24:
        arg = ai
    elif ai == 24:
        arg = buf[pos]
        assert arg >= 24, "non-canonical 1-byte CBOR int"
        pos += 1
    elif ai == 25:
        arg = struct.unpack(">H", buf[pos:pos + 2])[0]
        assert arg > 0xFF, "non-canonical 2-byte CBOR int"
        pos += 2
    elif ai == 26:
        arg = struct.unpack(">I", buf[pos:pos + 4])[0]
        assert arg > 0xFFFF, "non-canonical 4-byte CBOR int"
        pos += 4
    elif ai == 27:
        arg = struct.unpack(">Q", buf[pos:pos + 8])[0]
        assert arg > 0xFFFFFFFF, "non-canonical 8-byte CBOR int"
        pos += 8
    else:
        raise ValueError(f"Invalid CBOR ai={ai}")

    if major == 0:
        return arg, pos
    if major == 1:
        return -1 - arg, pos
    if major == 2:
        return buf[pos:pos + arg], pos + arg
    if major == 3:
        return buf[pos:pos + arg].decode("utf-8"), pos + arg
    if major == 4:
        arr = []
        cur = pos
        for _ in range(arg):
            item, cur = dag_cbor_decode_one(buf, cur)
            arr.append(item)
        return arr, cur
    if major == 5:
        mp = {}
        cur = pos
        prev_kb: Optional[bytes] = None
        for _ in range(arg):
            k, cur = dag_cbor_decode_one(buf, cur)
            assert isinstance(k, str), "DAG-CBOR map key must be str"
            kb = k.encode("utf-8")
            if prev_kb is not None:
                assert (len(prev_kb), prev_kb) < (len(kb), kb), f"Non-canonical key order: {prev_kb} vs {kb}"
            prev_kb = kb
            v, cur = dag_cbor_decode_one(buf, cur)
            mp[k] = v
        return mp, cur
    if major == 6:
        assert arg == 42, f"Unexpected CBOR tag {arg}"
        raw_cid, cur = dag_cbor_decode_one(buf, pos)
        assert isinstance(raw_cid, bytes) and len(raw_cid) == 37 and raw_cid[0] == 0x00
        return CidRef(raw_cid[1:]), cur
    if major == 7:
        if arg == 20:
            return False, pos
        if arg == 21:
            return True, pos
        if arg == 22:
            return None, pos
    raise ValueError(f"Unsupported CBOR major={major} arg={arg}")


def read_uvarint(buf: bytes, off: int) -> Tuple[int, int]:
    acc = 0
    shift = 0
    cur = off
    while True:
        b = buf[cur]
        cur += 1
        acc |= (b & 0x7F) << shift
        if b < 0x80:
            return acc, cur
        shift += 7


def decode_car_v1(car_bytes: bytes) -> Tuple[List[CidRef], Dict[CidRef, bytes]]:
    hdr_len, pos = read_uvarint(car_bytes, 0)
    hdr, end_hdr = dag_cbor_decode_one(car_bytes[pos:pos + hdr_len], 0)
    assert end_hdr == hdr_len
    assert hdr["version"] == 1
    roots = hdr["roots"]
    cur = pos + hdr_len
    blocks: Dict[CidRef, bytes] = {}
    while cur < len(car_bytes):
        sec_len, sec_start = read_uvarint(car_bytes, cur)
        cid = CidRef(car_bytes[sec_start:sec_start + 36])
        blk = car_bytes[sec_start + 36:sec_start + sec_len]
        assert hashlib.sha256(blk).digest() == cid.digest, f"CAR SHA-256 mismatch for {cid.to_str()}"
        blocks[cid] = blk
        cur = sec_start + sec_len
    return roots, blocks


def atproto_json_to_cbor_obj(val: Any) -> Any:
    if val is None or isinstance(val, (bool, int, str)):
        return val
    if isinstance(val, list):
        return [atproto_json_to_cbor_obj(x) for x in val]
    if isinstance(val, dict):
        if set(val.keys()) == {"$link"} and isinstance(val["$link"], str):
            return CidRef.from_str(val["$link"])
        if set(val.keys()) == {"$bytes"} and isinstance(val["$bytes"], str):
            s = val["$bytes"]
            pad = (-len(s)) % 4
            return base64.b64decode(s.replace("-", "+").replace("_", "/") + ("=" * pad))
        return {k: atproto_json_to_cbor_obj(v) for k, v in val.items()}
    raise TypeError(f"Unsupported JSON value: {val}")


# Independent Clean-Room ATProto v3 MST Root CID Calculator (from flat dict[path -> CidRef])
def ref_key_height(key: str) -> int:
    digest = hashlib.sha256(key.encode("utf-8")).digest()
    zeros = 0
    for b in digest:
        if b == 0:
            zeros += 4
        else:
            if b < 4:
                zeros += 3
            elif b < 16:
                zeros += 2
            elif b < 64:
                zeros += 1
            break
    return zeros


def ref_mst_root_cid(records: Dict[str, CidRef]) -> CidRef:
    """Clean-room top-down interval partition MST builder per ATProto Repo v3 spec."""
    if not records:
        empty_bytes = dag_cbor_encode({"e": [], "l": None})
        return CidRef.for_dag_cbor(empty_bytes)

    sorted_items = sorted(records.items(), key=lambda kv: kv[0].encode("utf-8"))
    max_layer = max(ref_key_height(k) for k, _ in sorted_items)

    def build_layer(layer: int, items: List[Tuple[str, CidRef]]) -> Optional[CidRef]:
        if not items:
            return None
        if layer < 0:
            raise AssertionError("unreachable negative MST layer")
        # Partition `items` at keys whose height == layer
        pivots = [idx for idx, (k, _) in enumerate(items) if ref_key_height(k) == layer]
        if not pivots:
            # Height-gap passthrough node!
            child_cid = build_layer(layer - 1, items)
            node_bytes = dag_cbor_encode({"e": [], "l": child_cid})
            return CidRef.for_dag_cbor(node_bytes)

        left_cid = build_layer(layer - 1, items[:pivots[0]]) if layer > 0 else None
        entries = []
        prev_key_bytes = b""
        for i, piv_idx in enumerate(pivots):
            k_str, val_cid = items[piv_idx]
            next_piv = pivots[i + 1] if i + 1 < len(pivots) else len(items)
            right_slice = items[piv_idx + 1:next_piv]
            right_cid = build_layer(layer - 1, right_slice) if layer > 0 else None

            kb = k_str.encode("utf-8")
            p_len = 0
            while p_len < len(prev_key_bytes) and p_len < len(kb) and prev_key_bytes[p_len] == kb[p_len]:
                p_len += 1
            entries.append({
                "p": p_len,
                "k": kb[p_len:],
                "v": val_cid,
                "t": right_cid,
            })
            prev_key_bytes = kb

        node_bytes = dag_cbor_encode({"e": entries, "l": left_cid})
        return CidRef.for_dag_cbor(node_bytes)

    root = build_layer(max_layer, sorted_items)
    assert root is not None
    return root


def openssl_pubkey_from_multibase(multibase: str) -> Tuple[ec.EllipticCurvePublicKey, int]:
    assert multibase.startswith("z")
    raw = b58_decode(multibase[1:])
    assert len(raw) == 35
    prefix, sec1 = raw[:2], raw[2:]
    if prefix == b"\xe7\x01":
        return ec.EllipticCurvePublicKey.from_encoded_point(ec.SECP256K1(), sec1), SECP256K1_ORDER
    elif prefix == b"\x80\x24":
        return ec.EllipticCurvePublicKey.from_encoded_point(ec.SECP256R1(), sec1), P256_ORDER
    raise ValueError(f"Unknown multicodec prefix: {prefix.hex()}")


def openssl_verify_atproto_sig(multibase: str, msg: bytes, sig64: bytes, require_low_s: bool = True) -> None:
    assert len(sig64) == 64, f"Expected 64-byte compact signature, got {len(sig64)}"
    pub, order = openssl_pubkey_from_multibase(multibase)
    r = int.from_bytes(sig64[:32], "big")
    s = int.from_bytes(sig64[32:], "big")
    if require_low_s:
        assert 1 <= s <= order // 2, f"High-S signature violated ATProto Low-S requirement! s={s}"
    der_sig = utils.encode_dss_signature(r, s)
    pub.verify(der_sig, msg, ec.ECDSA(hashes.SHA256()))


def verify_exported_car_oracle(
    car_bytes: bytes,
    expected_did: str,
    multibase_pubkey: str,
    expected_records: Dict[str, Dict[str, Any]],
) -> Tuple[CidRef, str]:
    roots, blocks = decode_car_v1(car_bytes)
    assert len(roots) == 1
    commit_cid = roots[0]
    commit_obj, end_off = dag_cbor_decode_one(blocks[commit_cid], 0)
    assert end_off == len(blocks[commit_cid])
    assert commit_obj["did"] == expected_did
    assert commit_obj["version"] == 3
    assert "prev" in commit_obj and commit_obj["prev"] is None

    sig64 = commit_obj["sig"]
    unsigned_commit = {
        "did": commit_obj["did"],
        "version": commit_obj["version"],
        "data": commit_obj["data"],
        "rev": commit_obj["rev"],
        "prev": commit_obj["prev"],
    }
    openssl_verify_atproto_sig(multibase_pubkey, dag_cbor_encode(unsigned_commit), sig64, require_low_s=True)

    # Independently compute every expected record CID and independent MST root CID!
    rec_cids: Dict[str, CidRef] = {}
    for path, rec_json in expected_records.items():
        rec_cbor = dag_cbor_encode(atproto_json_to_cbor_obj(rec_json))
        rcid = CidRef.for_dag_cbor(rec_cbor)
        assert rcid in blocks, f"Record block {rcid.to_str()} for {path} missing from exported CAR!"
        assert blocks[rcid] == rec_cbor, f"Record CBOR mismatch for {path}"
        rec_cids[path] = rcid

    independent_mst_root = ref_mst_root_cid(rec_cids)
    got_mst_root: CidRef = commit_obj["data"]
    assert got_mst_root == independent_mst_root, (
        f"MST Root CID mismatch vs clean-room oracle!\n"
        f"  LeanPDS: {got_mst_root.to_str()}\n"
        f"  Oracle:  {independent_mst_root.to_str()}"
    )
    return commit_cid, commit_obj["rev"]


def verify_merkle_proof_car_oracle(
    car_bytes: bytes,
    expected_did: str,
    multibase_pubkey: str,
    target_path: str,
    expected_record: Optional[Dict[str, Any]],
) -> None:
    """Independently verify a `com.atproto.sync.getRecord` Merkle inclusion or non-inclusion proof CARv1."""
    roots, blocks = decode_car_v1(car_bytes)
    assert len(roots) == 1
    commit_cid = roots[0]
    commit_obj, _ = dag_cbor_decode_one(blocks[commit_cid], 0)
    assert commit_obj["did"] == expected_did and commit_obj["version"] == 3
    unsigned_commit = {
        "did": commit_obj["did"],
        "version": commit_obj["version"],
        "data": commit_obj["data"],
        "rev": commit_obj["rev"],
        "prev": commit_obj["prev"],
    }
    openssl_verify_atproto_sig(multibase_pubkey, dag_cbor_encode(unsigned_commit), commit_obj["sig"], require_low_s=True)

    target_kb = target_path.encode("utf-8")
    cur_cid: Optional[CidRef] = commit_obj["data"]
    found_val_cid: Optional[CidRef] = None

    while cur_cid is not None:
        assert cur_cid in blocks, f"Merkle proof missing interior MST node {cur_cid.to_str()}"
        node, end_off = dag_cbor_decode_one(blocks[cur_cid], 0)
        assert end_off == len(blocks[cur_cid])
        decompressed: List[Tuple[bytes, CidRef, Optional[CidRef]]] = []
        prev_kb = b""
        for ent in node["e"]:
            kb = prev_kb[:ent["p"]] + ent["k"]
            decompressed.append((kb, ent["v"], ent["t"]))
            prev_kb = kb

        next_cid: Optional[CidRef] = node["l"]
        matched = False
        for kb, v_cid, right_cid in decompressed:
            if target_kb == kb:
                found_val_cid = v_cid
                matched = True
                break
            elif target_kb > kb:
                next_cid = right_cid
            else:
                break
        if matched:
            break
        cur_cid = next_cid

    if expected_record is None:
        assert found_val_cid is None, f"Expected non-existence proof for {target_path}, but found {found_val_cid}"
    else:
        want_cbor = dag_cbor_encode(atproto_json_to_cbor_obj(expected_record))
        want_cid = CidRef.for_dag_cbor(want_cbor)
        assert found_val_cid == want_cid, f"Merkle proof CID mismatch for {target_path}: {found_val_cid} vs {want_cid}"
        assert want_cid in blocks and blocks[want_cid] == want_cbor, "Merkle proof CAR missing target record block"


def verify_firehose_replay_oracle(
    host: str,
    port: int,
    expected_did: str,
    multibase_pubkey: str,
    expected_total_frames: int,
    expected_final_model: Dict[str, Tuple[Dict[str, Any], str]],
) -> None:
    """Connect as an independent ATProto Relay (`subscribeRepos?cursor=0`), verify contiguous sequences,
    OpenSSL commit signatures, `since`/`prevData` chaining, CARv1 diffs, and clean-room MST replay."""
    ws = RawWsClient(host, port, "/xrpc/com.atproto.sync.subscribeRepos?cursor=0")
    frames = [ws.recv_firehose_cbor() for _ in range(expected_total_frames)]
    ws.close()

    seqs = [b["seq"] for _, b in frames]
    assert seqs == list(range(1, expected_total_frames + 1)), f"Non-contiguous firehose seqs: {seqs}"

    replayed: Dict[str, CidRef] = {}
    last_rev: Optional[str] = None
    last_mst_root: Optional[CidRef] = None

    for hdr, body in frames:
        assert hdr.get("op") == 1
        t = hdr.get("t")
        if t == "#commit":
            assert body["repo"] == expected_did
            assert body["since"] == last_rev, f"Firehose `since` mismatch at seq={body['seq']}: {body['since']} != {last_rev}"
            if last_rev is not None:
                assert body["rev"] > last_rev, f"Non-monotonic `rev`: {body['rev']} <= {last_rev}"
            assert body.get("prevData") == last_mst_root, f"Firehose `prevData` mismatch at seq={body['seq']}"

            c_roots, c_blocks = decode_car_v1(body["blocks"])
            commit_cid: CidRef = body["commit"]
            assert commit_cid in c_blocks and c_roots == [commit_cid]
            commit_obj, _ = dag_cbor_decode_one(c_blocks[commit_cid], 0)
            unsigned_commit = {
                "did": commit_obj["did"],
                "version": commit_obj["version"],
                "data": commit_obj["data"],
                "rev": commit_obj["rev"],
                "prev": commit_obj["prev"],
            }
            openssl_verify_atproto_sig(multibase_pubkey, dag_cbor_encode(unsigned_commit), commit_obj["sig"], require_low_s=True)

            for fop in body["ops"]:
                act = fop["action"]
                path = fop["path"]
                if act in ("create", "update"):
                    ocid: CidRef = fop["cid"]
                    assert ocid in c_blocks, f"Firehose diff CAR missing block for {act} {path}"
                    replayed[path] = ocid
                elif act == "delete":
                    assert path in replayed, f"Firehose delete for missing key {path}"
                    del replayed[path]
                else:
                    raise AssertionError(f"Unknown firehose op action: {act}")

            want_mst_root = ref_mst_root_cid(replayed)
            assert commit_obj["data"] == want_mst_root, (
                f"Firehose replay MST root mismatch at seq={body['seq']}!\n"
                f"  commit.data: {commit_obj['data'].to_str()}\n"
                f"  replayed:    {want_mst_root.to_str()}"
            )
            last_rev = body["rev"]
            last_mst_root = commit_obj["data"]
        elif t in ("#identity", "#account"):
            assert body["did"] == expected_did
        else:
            raise AssertionError(f"Unexpected firehose frame type: {t}")

    want_final = {p: CidRef.from_str(c) for p, (_, c) in expected_final_model.items()}
    assert replayed == want_final, "Final replayed firehose state did not match reference model!"


# ==============================================================================
# 2. Process Lifecycle & Raw WebSocket Helpers
# ==============================================================================

class PdsDaemon:
    def __init__(self, port: int, data_dir: str, extra_args: Optional[List[str]] = None):
        self.port = port
        self.data_dir = data_dir
        self.extra_args = extra_args or []
        self.proc: Optional[subprocess.Popen] = None
        self.base_url = f"http://127.0.0.1:{port}"
        self.log_path = os.path.join(data_dir, "daemon.log")
        self._log_fp = None

    def start(self) -> None:
        os.makedirs(self.data_dir, exist_ok=True)
        self._log_fp = open(self.log_path, "ab")
        cmd = [
            BIN_PATH, "serve",
            "--host", "127.0.0.1",
            "--port", str(self.port),
            "--hostname", "pds.local",
            "--public-url", self.base_url,
            "--data-dir", self.data_dir,
        ] + self.extra_args
        self.proc = subprocess.Popen(cmd, stdout=self._log_fp, stderr=subprocess.STDOUT)
        deadline = time.time() + 8.0
        while time.time() < deadline:
            if self.proc.poll() is not None:
                raise RuntimeError(f"leanpds exited prematurely with code {self.proc.returncode}")
            try:
                r = httpx.get(f"{self.base_url}/xrpc/_health", timeout=0.5)
                if r.status_code == 200 and "version" in r.json():
                    return
            except Exception:
                time.sleep(0.08)
        raise TimeoutError("leanpds failed to become ready within 8s")

    def stop(self) -> None:
        if self.proc is not None and self.proc.poll() is None:
            self.proc.terminate()
            try:
                self.proc.wait(timeout=4)
            except subprocess.TimeoutExpired:
                self.proc.kill()
                self.proc.wait(timeout=2)
        self.proc = None
        if self._log_fp is not None:
            self._log_fp.close()
            self._log_fp = None

    def restart(self) -> None:
        self.stop()
        self.start()


class RawWsClient:
    def __init__(self, host: str, port: int, path_with_query: str):
        self.sock = socket.create_connection((host, port), timeout=5.0)
        raw_nonce = os.urandom(16)
        sec_key = base64.b64encode(raw_nonce).decode("ascii")
        expected_accept = base64.b64encode(
            hashlib.sha1((sec_key + "258EAFA5-E914-47DA-95CA-C5AB0DC85B11").encode()).digest()
        ).decode("ascii")
        req = (
            f"GET {path_with_query} HTTP/1.1\r\n"
            f"Host: {host}:{port}\r\n"
            f"Upgrade: websocket\r\n"
            f"Connection: Upgrade\r\n"
            f"Sec-WebSocket-Key: {sec_key}\r\n"
            f"Sec-WebSocket-Version: 13\r\n\r\n"
        )
        self.sock.sendall(req.encode("ascii"))
        buf = b""
        while b"\r\n\r\n" not in buf:
            ch = self.sock.recv(4096)
            if not ch:
                raise RuntimeError("EOF during WS handshake")
            buf += ch
        hdr_bytes, self.rem = buf.split(b"\r\n\r\n", 1)
        hdr_text = hdr_bytes.decode("latin1")
        assert "101 Switching Protocols" in hdr_text, f"WS upgrade failed: {hdr_text}"
        assert f"Sec-WebSocket-Accept: {expected_accept}" in hdr_text, f"Bad Sec-WebSocket-Accept: {hdr_text}"

    def _read_exact(self, n: int) -> bytes:
        while len(self.rem) < n:
            ch = self.sock.recv(65536)
            if not ch:
                raise EOFError("WebSocket closed")
            self.rem += ch
        out, self.rem = self.rem[:n], self.rem[n:]
        return out

    def send_masked_frame(self, opcode: int, payload: bytes) -> None:
        mask = os.urandom(4)
        b0 = 0x80 | (opcode & 0x0F)
        n = len(payload)
        if n < 126:
            hdr = bytes([b0, 0x80 | n])
        elif n <= 0xFFFF:
            hdr = bytes([b0, 0x80 | 126]) + struct.pack(">H", n)
        else:
            hdr = bytes([b0, 0x80 | 127]) + struct.pack(">Q", n)
        masked = bytes(payload[i] ^ mask[i % 4] for i in range(n))
        self.sock.sendall(hdr + mask + masked)

    def recv_frame(self) -> Tuple[int, bytes]:
        b0, b1 = self._read_exact(2)
        opcode = b0 & 0x0F
        assert (b1 & 0x80) == 0, "Server-to-client WebSocket frame MUST NOT be masked (RFC 6455 §5.1)"
        ln = b1 & 0x7F
        if ln == 126:
            ln = struct.unpack(">H", self._read_exact(2))[0]
        elif ln == 127:
            ln = struct.unpack(">Q", self._read_exact(8))[0]
        payload = self._read_exact(ln)
        return opcode, payload

    def recv_firehose_cbor(self) -> Tuple[Dict[str, Any], Dict[str, Any]]:
        while True:
            op, payload = self.recv_frame()
            if op == 0x0A:
                continue  # skip pong if queued
            if op == 0x08:
                raise EOFError("Received WS Close frame")
            assert op == 0x02, f"Expected binary WS opcode 2, got {op}"
            hdr, off1 = dag_cbor_decode_one(payload, 0)
            body, off2 = dag_cbor_decode_one(payload, off1)
            assert off2 == len(payload), "Trailing bytes in firehose CBOR frame"
            return hdr, body

    def close(self) -> None:
        try:
            self.send_masked_frame(0x08, b"")
        except Exception:
            pass
        self.sock.close()


# ==============================================================================
# 3. Direct Observable Contract Scenarios (S1 - S7)
# ==============================================================================

def make_openssl_dpop_proof(
    priv_key: ec.EllipticCurvePrivateKey,
    method: str,
    htu: str,
    nonce: Optional[str] = None,
    access_token: Optional[str] = None,
) -> Tuple[str, str]:
    nums = priv_key.public_key().public_numbers()
    x_b64 = b64url_encode(nums.x.to_bytes(32, "big"))
    y_b64 = b64url_encode(nums.y.to_bytes(32, "big"))
    jwk = {"crv": "P-256", "kty": "EC", "x": x_b64, "y": y_b64}
    jkt_json = json.dumps(jwk, separators=(",", ":"), sort_keys=True).encode("utf-8")
    jkt = b64url_encode(hashlib.sha256(jkt_json).digest())

    hdr = {"alg": "ES256", "typ": "dpop+jwt", "jwk": jwk}
    claims: Dict[str, Any] = {
        "jti": b64url_encode(os.urandom(12)),
        "htm": method.upper(),
        "htu": htu,
        "iat": int(time.time()),
    }
    if nonce is not None:
        claims["nonce"] = nonce
    if access_token is not None:
        claims["ath"] = b64url_encode(hashlib.sha256(access_token.encode("utf-8")).digest())

    signing_input = (
        b64url_encode(json.dumps(hdr, separators=(",", ":")).encode("utf-8"))
        + "."
        + b64url_encode(json.dumps(claims, separators=(",", ":")).encode("utf-8"))
    )
    der_sig = priv_key.sign(signing_input.encode("ascii"), ec.ECDSA(hashes.SHA256()))
    r, s = utils.decode_dss_signature(der_sig)
    # Intentionally DO NOT normalize Low-S on half the calls to simulate real browser WebCrypto ES256!
    raw_sig = r.to_bytes(32, "big") + s.to_bytes(32, "big")
    return signing_input + "." + b64url_encode(raw_sig), jkt


def run_direct_scenarios(work_root: str) -> List[Tuple[str, str, str]]:
    results: List[Tuple[str, str, str]] = []

    # --- S1: CLI Lifecycle ---
    cli_dir = os.path.join(work_root, "s1_cli")
    inv_proc = subprocess.run(
        [BIN_PATH, "invite", "create", "2", "--data-dir", cli_dir],
        capture_output=True, text=True, check=True,
    )
    invite_code = inv_proc.stdout.strip()
    assert len(invite_code) > 6, f"Bad CLI invite code: {invite_code}"

    acc_proc = subprocess.run(
        [BIN_PATH, "account", "create", "cliuser.pds.local", "CliPass99!", "--data-dir", cli_dir],
        capture_output=True, text=True, check=True,
    )
    assert "did:plc:" in acc_proc.stdout and "bafyreie5737gdxlw5i64vzichcalba3z2v5n6icifvx5xytvske7mr3hpm" in acc_proc.stdout

    insp_proc = subprocess.run([BIN_PATH, "inspect", cli_dir], capture_output=True, text=True, check=True)
    assert "cliuser.pds.local" in insp_proc.stdout and "WAL events: 3" in insp_proc.stdout
    results.append(("S1: CLI account/invite/inspect", "PASS", f"Created {invite_code} & cliuser.pds.local, verified empty MST CID"))

    # --- Launch Live Daemon for S2 - S7 ---
    srv_dir = os.path.join(work_root, "s2_srv")
    port = 13583
    admin_pw = "RealTestAdminSecret!"
    daemon = PdsDaemon(port, srv_dir, ["--invite-required", "--admin-password", admin_pw])
    daemon.start()

    try:
        client = httpx.Client(base_url=daemon.base_url, timeout=15.0)

        # --- S2: Invite Enforcement, Multi-Curve Accounts, Isolation & Session Revocation ---
        r_no_inv = client.post("/xrpc/com.atproto.server.createAccount", json={
            "handle": "uninvited.pds.local", "email": "no@pds.local", "password": "password123"
        })
        assert r_no_inv.status_code == 400 and r_no_inv.json().get("error") == "InvalidInviteCode"

        basic_hdr = "Basic " + base64.b64encode(f"admin:{admin_pw}".encode()).decode()
        r_mk_inv = client.post(
            "/xrpc/com.atproto.server.createInviteCode",
            headers={"Authorization": basic_hdr},
            json={"useCount": 2},
        )
        assert r_mk_inv.status_code == 200
        code2 = r_mk_inv.json()["code"]

        # Create Alice (secp256k1) & Carol (P-256!)
        r_alice = client.post("/xrpc/com.atproto.server.createAccount", json={
            "handle": "alice.pds.local", "email": "alice@pds.local",
            "password": "AlicePassword1!", "inviteCode": code2, "keyType": "secp256k1"
        })
        assert r_alice.status_code == 200, r_alice.text
        alice = r_alice.json()

        r_carol = client.post("/xrpc/com.atproto.server.createAccount", json={
            "handle": "carol.pds.local", "email": "carol@pds.local",
            "password": "CarolPassword1!", "inviteCode": code2, "keyType": "p256"
        })
        assert r_carol.status_code == 200, r_carol.text
        carol = r_carol.json()

        # 3rd account on exhausted 2-use invite MUST fail
        r_exhausted = client.post("/xrpc/com.atproto.server.createAccount", json={
            "handle": "mallory.pds.local", "email": "mallory@pds.local",
            "password": "MalloryPassword1!", "inviteCode": code2
        })
        assert r_exhausted.status_code == 400 and r_exhausted.json().get("error") == "InvalidInviteCode"

        # Cross-account write attempt (Alice writing to Carol's repo) MUST fail 403
        r_cross = client.post(
            "/xrpc/com.atproto.repo.createRecord",
            headers={"Authorization": f"Bearer {alice['accessJwt']}"},
            json={
                "repo": carol["did"],
                "collection": "app.bsky.feed.post",
                "record": {"text": "Unauthorized cross-repo write", "createdAt": "2026-12-19T12:00:00Z"},
            },
        )
        assert r_cross.status_code == 403

        # App password privilege escalation check
        r_ap = client.post(
            "/xrpc/com.atproto.server.createAppPassword",
            headers={"Authorization": f"Bearer {alice['accessJwt']}"},
            json={"name": "graysky-mobile"},
        )
        assert r_ap.status_code == 200
        app_pw = r_ap.json()["password"]

        r_ap_sess = client.post("/xrpc/com.atproto.server.createSession", json={
            "identifier": "alice.pds.local", "password": app_pw
        })
        assert r_ap_sess.status_code == 200
        ap_jwt = r_ap_sess.json()["accessJwt"]
        ap_ref = r_ap_sess.json()["refreshJwt"]

        # App password MUST NOT be able to mint another app password
        r_ap_esc = client.post(
            "/xrpc/com.atproto.server.createAppPassword",
            headers={"Authorization": f"Bearer {ap_jwt}"},
            json={"name": "escalated"},
        )
        assert r_ap_esc.status_code == 403

        # Refresh token rotation & replay rejection
        r_rot1 = client.post("/xrpc/com.atproto.server.refreshSession", headers={"Authorization": f"Bearer {ap_ref}"})
        assert r_rot1.status_code == 200
        r_rot_replay = client.post("/xrpc/com.atproto.server.refreshSession", headers={"Authorization": f"Bearer {ap_ref}"})
        assert r_rot_replay.status_code == 400, f"Replayed refresh token should fail, got {r_rot_replay.status_code}"

        # Session deletion revocation
        del_jwt = r_rot1.json()["accessJwt"]
        r_del = client.post("/xrpc/com.atproto.server.deleteSession", headers={"Authorization": f"Bearer {del_jwt}"})
        assert r_del.status_code == 200
        r_after_del = client.get("/xrpc/com.atproto.server.getSession", headers={"Authorization": f"Bearer {del_jwt}"})
        assert r_after_del.status_code == 401
        results.append(("S2: Multi-account isolation, invites & token revocation", "PASS", "Enforced 2-use invite, 403 cross-repo/app-pass escalation, refresh rotation & session revocation"))

        # --- S3 & S4: OpenSSL Secp256k1 + P-256 Verification, Unicode, Special rkeys, 256KiB Chunked Blob & CAR import ---
        alice_multibase = alice["didDoc"]["verificationMethod"][0]["publicKeyMultibase"]
        carol_multibase = carol["didDoc"]["verificationMethod"][0]["publicKeyMultibase"]
        assert alice_multibase.startswith("zQ3s") and carol_multibase.startswith("zDna")

        # Send a Transfer-Encoding: chunked POST to Carol's P-256 repo with multi-plane UTF-8 & special rkey!
        unicode_text = "Lean 4 形式検証 PDS 🦋🔥 — line1\nline2\t\"quoted\" \\backslash\\ café"
        special_rkey = "custom:rkey_1.2~test-09"
        carol_rec = {
            "$type": "app.bsky.feed.post",
            "text": unicode_text,
            "createdAt": "2026-12-19T19:00:00.000Z",
            "langs": ["en", "ja"],
        }
        chunk_payload = json.dumps({
            "repo": carol["did"],
            "collection": "app.bsky.feed.post",
            "rkey": special_rkey,
            "record": carol_rec,
        }, ensure_ascii=False).encode("utf-8")

        hc = http.client.HTTPConnection("127.0.0.1", port, timeout=10)
        hc.putrequest("POST", "/xrpc/com.atproto.repo.createRecord")
        hc.putheader("Authorization", f"Bearer {carol['accessJwt']}")
        hc.putheader("Content-Type", "application/json; charset=utf-8")
        hc.putheader("Transfer-Encoding", "chunked")
        hc.endheaders()
        # Split body across 3 uneven HTTP chunks
        p1, p2, p3 = chunk_payload[:17], chunk_payload[17:61], chunk_payload[61:]
        for part in (p1, p2, p3):
            hc.send(f"{len(part):x}\r\n".encode("ascii") + part + b"\r\n")
        hc.send(b"0\r\n\r\n")
        c_resp = hc.getresponse()
        c_body = c_resp.read()
        hc.close()
        assert c_resp.status == 200, f"Chunked createRecord failed: {c_resp.status} {c_body}"

        # Read back Carol's Unicode record via getRecord AND verify Carol's P-256 signed CARv1 via OpenSSL!
        r_cget = client.get("/xrpc/com.atproto.repo.getRecord", params={
            "repo": carol["did"], "collection": "app.bsky.feed.post", "rkey": special_rkey
        })
        assert r_cget.status_code == 200
        assert r_cget.json()["value"]["text"] == unicode_text

        r_ccar = client.get("/xrpc/com.atproto.sync.getRepo", params={"did": carol["did"]})
        assert r_ccar.status_code == 200
        verify_exported_car_oracle(
            r_ccar.content,
            carol["did"],
            carol_multibase,
            {f"app.bsky.feed.post/{special_rkey}": carol_rec},
        )

        # Invalid rkey "." and ".." MUST be rejected with 400
        for bad_rk in [".", ".."]:
            r_bad = client.post(
                "/xrpc/com.atproto.repo.createRecord",
                headers={"Authorization": f"Bearer {carol['accessJwt']}"},
                json={"repo": carol["did"], "collection": "app.bsky.feed.post", "rkey": bad_rk, "record": carol_rec},
            )
            assert r_bad.status_code == 400, f"rkey '{bad_rk}' should have been rejected"

        # Upload 256 KiB random binary blob to Alice, attach to post, verify getBlob + CLI verify-car
        big_blob = os.urandom(256 * 1024)
        expected_blob_cid = CidRef.for_raw(big_blob).to_str()
        r_ub = client.post(
            "/xrpc/com.atproto.repo.uploadBlob",
            headers={"Authorization": f"Bearer {alice['accessJwt']}", "Content-Type": "image/jpeg"},
            content=big_blob,
        )
        assert r_ub.status_code == 200
        blob_ref = r_ub.json()["blob"]
        assert blob_ref["ref"]["$link"] == expected_blob_cid

        alice_post = {
            "$type": "app.bsky.feed.post",
            "text": "256KiB binary blob post",
            "image": blob_ref,
            "createdAt": "2026-12-19T19:05:00.000Z",
        }
        r_ap_post = client.post(
            "/xrpc/com.atproto.repo.createRecord",
            headers={"Authorization": f"Bearer {alice['accessJwt']}"},
            json={"repo": alice["did"], "collection": "app.bsky.feed.post", "rkey": "3blobpost01", "record": alice_post},
        )
        assert r_ap_post.status_code == 200

        r_gb = client.get("/xrpc/com.atproto.sync.getBlob", params={"did": alice["did"], "cid": expected_blob_cid})
        assert r_gb.status_code == 200 and r_gb.content == big_blob
        assert r_gb.headers.get("content-type") == "image/jpeg"
        assert "sandbox" in r_gb.headers.get("content-security-policy", "")

        r_acar = client.get("/xrpc/com.atproto.sync.getRepo", params={"did": alice["did"]})
        assert r_acar.status_code == 200
        verify_exported_car_oracle(
            r_acar.content,
            alice["did"],
            alice_multibase,
            {"app.bsky.feed.post/3blobpost01": alice_post},
        )
        car_file = os.path.join(work_root, "alice_export.car")
        with open(car_file, "wb") as fp:
            fp.write(r_acar.content)
        vcar = subprocess.run([BIN_PATH, "verify-car", car_file], capture_output=True, text=True, check=True)
        assert "canonicalMatch=true" in vcar.stdout
        results.append(("S3 & S4: OpenSSL K-256/P-256 CAR oracle, UTF-8, chunked HTTP & 256KiB blob", "PASS", "OpenSSL ECDSA + clean-room MST root matched for both curves; chunked UTF-8 & 256KiB blob verified"))

        # --- S5: OAuth 2.1 HTML UI + OpenSSL WebCrypto-style DPoP + Attacker Key-Mismatch Rejection ---
        dpop_key = ec.generate_private_key(ec.SECP256R1())
        attacker_key = ec.generate_private_key(ec.SECP256R1())
        verifier = b64url_encode(os.urandom(32))
        challenge = b64url_encode(hashlib.sha256(verifier.encode("ascii")).digest())
        par_url = f"{daemon.base_url}/oauth/par"

        proof0, _ = make_openssl_dpop_proof(dpop_key, "POST", par_url)
        r_par0 = client.post(par_url, headers={"DPoP": proof0}, data={
            "client_id": "https://app.example/client.json",
            "redirect_uri": "https://app.example/cb",
            "code_challenge": challenge,
            "code_challenge_method": "S256",
            "scope": "atproto transition:generic",
            "state": "st-99",
            "login_hint": "alice.pds.local",
        })
        assert r_par0.status_code == 400 and r_par0.json()["error"] == "use_dpop_nonce"
        nonce = r_par0.headers["dpop-nonce"]

        proof1, _ = make_openssl_dpop_proof(dpop_key, "POST", par_url, nonce=nonce)
        r_par1 = client.post(par_url, headers={"DPoP": proof1}, data={
            "client_id": "https://app.example/client.json",
            "redirect_uri": "https://app.example/cb",
            "code_challenge": challenge,
            "code_challenge_method": "S256",
            "scope": "atproto transition:generic",
            "state": "st-99",
            "login_hint": "alice.pds.local",
        })
        assert r_par1.status_code == 201, r_par1.text
        req_uri = r_par1.json()["request_uri"]

        # GET HTML UI check
        r_ui = client.get("/oauth/authorize", params={"request_uri": req_uri})
        assert r_ui.status_code == 200 and "<form method=\"POST\" action=\"/oauth/authorize\">" in r_ui.text
        assert "alice.pds.local" in r_ui.text

        r_authz = client.post("/oauth/authorize", data={
            "request_uri": req_uri, "identifier": "alice.pds.local", "password": "AlicePassword1!"
        }, follow_redirects=False)
        assert r_authz.status_code == 303
        cb_q = urllib.parse.parse_qs(urllib.parse.urlparse(r_authz.headers["location"]).query)
        oauth_code = cb_q["code"][0]

        # Wrong PKCE verifier MUST fail without burning or with 400 invalid_grant
        tok_url = f"{daemon.base_url}/oauth/token"
        proof_bad_pkce, _ = make_openssl_dpop_proof(dpop_key, "POST", tok_url, nonce=nonce)
        r_bad_pkce = client.post(tok_url, headers={"DPoP": proof_bad_pkce}, data={
            "grant_type": "authorization_code", "code": oauth_code, "code_verifier": "wrong-verifier"
        })
        assert r_bad_pkce.status_code == 400 and r_bad_pkce.json()["error"] == "invalid_grant"

        # Correct exchange
        proof_tok, _ = make_openssl_dpop_proof(dpop_key, "POST", tok_url, nonce=nonce)
        r_tok = client.post(tok_url, headers={"DPoP": proof_tok}, data={
            "grant_type": "authorization_code", "code": oauth_code, "code_verifier": verifier
        })
        assert r_tok.status_code == 200, r_tok.text
        oat = r_tok.json()["access_token"]

        # Replay of one-time authorization code MUST fail
        proof_rep, _ = make_openssl_dpop_proof(dpop_key, "POST", tok_url, nonce=nonce)
        r_rep = client.post(tok_url, headers={"DPoP": proof_rep}, data={
            "grant_type": "authorization_code", "code": oauth_code, "code_verifier": verifier
        })
        assert r_rep.status_code == 400 and r_rep.json()["error"] == "invalid_grant"

        # Stolen token used with attacker's DPoP key MUST be rejected (401 InvalidDpopKeyBinding)
        gs_url = f"{daemon.base_url}/xrpc/com.atproto.server.getSession"
        bad_proof, _ = make_openssl_dpop_proof(attacker_key, "GET", gs_url, nonce=nonce, access_token=oat)
        r_stolen = client.get("/xrpc/com.atproto.server.getSession", headers={
            "Authorization": f"DPoP {oat}", "DPoP": bad_proof
        })
        assert r_stolen.status_code == 401 and r_stolen.json()["error"] == "InvalidDpopKeyBinding"

        good_proof, _ = make_openssl_dpop_proof(dpop_key, "GET", gs_url, nonce=nonce, access_token=oat)
        r_good = client.get("/xrpc/com.atproto.server.getSession", headers={
            "Authorization": f"DPoP {oat}", "DPoP": good_proof
        })
        assert r_good.status_code == 200 and r_good.json()["did"] == alice["did"]
        results.append(("S5: OAuth 2.1 HTML UI, OpenSSL DPoP & negative key/PKCE/replay checks", "PASS", "HTML consent verified; PKCE mismatch, code replay, and attacker DPoP key binding rejected"))

        # --- S6: Live Outbound HTTPS Federation Proxy to Real `https://api.bsky.app` ---
        r_live_prof = client.get("/xrpc/app.bsky.actor.getProfile", params={"actor": "bsky.app"})
        assert r_live_prof.status_code == 200, f"Live api.bsky.app proxy failed: {r_live_prof.status_code} {r_live_prof.text}"
        prof_data = r_live_prof.json()
        assert prof_data.get("did") == "did:plc:z72i7hdynmk6r22z27h6tvur" and prof_data.get("handle") == "bsky.app"

        r_live_res = client.get("/xrpc/com.atproto.identity.resolveHandle", params={"handle": "bsky.app"})
        assert r_live_res.status_code == 200 and r_live_res.json().get("did") == "did:plc:z72i7hdynmk6r22z27h6tvur"
        results.append(("S6: Live outbound TLS proxy to https://api.bsky.app", "PASS", "Resolved bsky.app DID & fetched live profile from production Bluesky AppView"))

        # --- S7: Live Concurrent WebSocket Firehose, Ping/Pong, FutureCursor, & SIGTERM Process Restart ---
        # Test FutureCursor error frame
        ws_fut = RawWsClient("127.0.0.1", port, "/xrpc/com.atproto.sync.subscribeRepos?cursor=999999")
        fhdr, fbody = ws_fut.recv_firehose_cbor()
        assert fhdr.get("op") == -1 and fbody.get("error") == "FutureCursor", f"Unexpected FutureCursor frame: {fhdr} {fbody}"
        ws_fut.close()

        # Connect live subscriber WITHOUT cursor (streams only new events from now on!) + test Ping/Pong
        ws_live = RawWsClient("127.0.0.1", port, "/xrpc/com.atproto.sync.subscribeRepos")
        ping_payload = b"leanpds-ping-42"
        ws_live.send_masked_frame(0x09, ping_payload)
        pong_op, pong_data = ws_live.recv_frame()
        assert pong_op == 0x0A and pong_data == ping_payload, f"Expected WS Pong, got op={pong_op} data={pong_data}"

        # Trigger a live write while ws_live is connected
        r_live_w = client.post(
            "/xrpc/com.atproto.repo.createRecord",
            headers={"Authorization": f"Bearer {alice['accessJwt']}"},
            json={
                "repo": alice["did"],
                "collection": "app.bsky.feed.post",
                "rkey": "3livews01",
                "record": {"$type": "app.bsky.feed.post", "text": "Streamed live over WS!", "createdAt": "2026-12-19T19:10:00Z"},
            },
        )
        assert r_live_w.status_code == 200
        lhdr, lbody = ws_live.recv_firehose_cbor()
        assert lhdr == {"op": 1, "t": "#commit"}
        assert lbody["repo"] == alice["did"] and any(op["path"] == "app.bsky.feed.post/3livews01" for op in lbody["ops"])
        ws_live.close()

        # Kill and restart the real OS leanpds process, then verify full persistence!
        client.close()
        daemon.restart()
        client2 = httpx.Client(base_url=daemon.base_url, timeout=15.0)

        r_after_restart = client2.get("/xrpc/com.atproto.repo.getRecord", params={
            "repo": carol["did"], "collection": "app.bsky.feed.post", "rkey": special_rkey
        })
        assert r_after_restart.status_code == 200 and r_after_restart.json()["value"]["text"] == unicode_text

        r_blob_after = client2.get("/xrpc/com.atproto.sync.getBlob", params={"did": alice["did"], "cid": expected_blob_cid})
        assert r_blob_after.status_code == 200 and r_blob_after.content == big_blob

        ws_replay = RawWsClient("127.0.0.1", port, "/xrpc/com.atproto.sync.subscribeRepos?cursor=0")
        replayed = [ws_replay.recv_firehose_cbor() for _ in range(9)]
        ws_replay.close()
        seqs = [b["seq"] for _, b in replayed]
        assert seqs == list(range(1, 10)), f"Expected contiguous firehose WAL seqs 1..9 after restart, got {seqs}"

        # --- S8: Merkle Proofs (`sync.getRecord`), `repo.importRepo`, `.well-known/*`, Handle/Account/Prefs & Live PLC ---
        r_proof_hit = client2.get("/xrpc/com.atproto.sync.getRecord", params={
            "did": carol["did"], "collection": "app.bsky.feed.post", "rkey": special_rkey
        })
        assert r_proof_hit.status_code == 200
        verify_merkle_proof_car_oracle(
            r_proof_hit.content, carol["did"], carol_multibase,
            f"app.bsky.feed.post/{special_rkey}", carol_rec
        )

        r_proof_miss = client2.get("/xrpc/com.atproto.sync.getRecord", params={
            "did": carol["did"], "collection": "app.bsky.feed.post", "rkey": "nonexistent_merkle_key"
        })
        assert r_proof_miss.status_code == 200
        verify_merkle_proof_car_oracle(
            r_proof_miss.content, carol["did"], carol_multibase,
            "app.bsky.feed.post/nonexistent_merkle_key", None
        )

        # Well-known federation & OAuth discovery endpoints
        r_wk_did = client2.get("/.well-known/atproto-did", headers={"Host": "carol.pds.local"})
        assert r_wk_did.status_code == 200 and r_wk_did.text.strip() == carol["did"]
        r_wk_doc = client2.get("/.well-known/did.json")
        assert r_wk_doc.status_code == 200 and "service" in r_wk_doc.json()
        r_wk_pr = client2.get("/.well-known/oauth-protected-resource")
        assert r_wk_pr.status_code == 200 and daemon.base_url in r_wk_pr.json()["authorization_servers"]
        r_wk_as = client2.get("/.well-known/oauth-authorization-server")
        assert r_wk_as.status_code == 200 and r_wk_as.json()["require_pushed_authorization_requests"] is True
        r_jwks = client2.get("/oauth/jwks")
        assert r_jwks.status_code == 200 and len(r_jwks.json()["keys"]) == 1

        # Create Dave and import Carol's CARv1 archive via `com.atproto.repo.importRepo`, restart, and verify CAR oracle!
        r_inv3 = client2.post(
            "/xrpc/com.atproto.server.createInviteCode",
            headers={"Authorization": basic_hdr},
            json={"useCount": 1},
        )
        assert r_inv3.status_code == 200
        r_dave = client2.post("/xrpc/com.atproto.server.createAccount", json={
            "handle": "dave.pds.local", "email": "dave@pds.local",
            "password": "DavePassword1!", "inviteCode": r_inv3.json()["code"]
        })
        assert r_dave.status_code == 200
        dave = r_dave.json()
        dave_mb = dave["didDoc"]["verificationMethod"][0]["publicKeyMultibase"]

        r_imp = client2.post(
            "/xrpc/com.atproto.repo.importRepo",
            headers={"Authorization": f"Bearer {dave['accessJwt']}", "Content-Type": "application/vnd.ipld.car"},
            content=r_ccar.content,
        )
        assert r_imp.status_code == 200, r_imp.text

        # Preferences, updateHandle, deactivate/activate on Dave
        prefs_payload = [{"$type": "app.bsky.actor.defs#adultContentPref", "enabled": True}]
        assert client2.post(
            "/xrpc/app.bsky.actor.putPreferences",
            headers={"Authorization": f"Bearer {dave['accessJwt']}"},
            json={"preferences": prefs_payload},
        ).status_code == 200
        assert client2.post(
            "/xrpc/com.atproto.identity.updateHandle",
            headers={"Authorization": f"Bearer {dave['accessJwt']}"},
            json={"handle": "dave-renamed.pds.local"},
        ).status_code == 200
        assert client2.post(
            "/xrpc/com.atproto.server.deactivateAccount",
            headers={"Authorization": f"Bearer {dave['accessJwt']}"},
        ).status_code == 200
        assert client2.post(
            "/xrpc/com.atproto.server.activateAccount",
            headers={"Authorization": f"Bearer {dave['accessJwt']}"},
        ).status_code == 200

        client2.close()
        daemon.restart()
        client3 = httpx.Client(base_url=daemon.base_url, timeout=15.0)
        r_dave_sess = client3.post("/xrpc/com.atproto.server.createSession", json={
            "identifier": "dave-renamed.pds.local", "password": "DavePassword1!"
        })
        assert r_dave_sess.status_code == 200
        r_dprefs = client3.get(
            "/xrpc/app.bsky.actor.getPreferences",
            headers={"Authorization": f"Bearer {r_dave_sess.json()['accessJwt']}"},
        )
        assert r_dprefs.status_code == 200 and r_dprefs.json()["preferences"] == prefs_payload
        r_dcar = client3.get("/xrpc/com.atproto.sync.getRepo", params={"did": dave["did"]})
        assert r_dcar.status_code == 200
        verify_exported_car_oracle(
            r_dcar.content, dave["did"], dave_mb,
            {f"app.bsky.feed.post/{special_rkey}": carol_rec}
        )
        client3.close()

        results.append(("S7: Live WS Ping/Pong, FutureCursor, real-time push & SIGTERM restart", "PASS", "Verified WS Pong, FutureCursor op=-1, live #commit push, and 9-frame WAL + MST + blob survival across OS process restart"))
        results.append(("S8: Merkle inclusion/non-inclusion proofs, importRepo, handle/prefs & .well-known", "PASS", "Verified cryptographic Merkle proofs, CARv1 importRepo + restart, handle rename, prefs & OAuth discovery"))

    finally:
        daemon.stop()

    return results


# ==============================================================================
# 4. Bounded Systematic Stateful Action-Sequence Explorer
# ==============================================================================

COLLECTIONS = [
    "app.bsky.feed.post",
    "app.bsky.feed.like",
    "app.bsky.feed.repost",
    "app.bsky.graph.follow",
    "app.bsky.actor.profile",
]

BOUNDARY_INTS = [0, 1, 23, 24, 25, 127, 128, 255, 256, 65535, 65536, (1 << 32) - 1, 1 << 32, -1, -23, -24, -25, -255, -256, -70000]
UNICODE_SAMPLES = [
    "",
    "simple ascii",
    "🦋🔥✨ Bluesky emojis",
    "日本語と한국어とالعربية",
    "line1\nline2\r\n\"quotes\" and \\slashes\\ and \t tabs",
    "a" * 500,
]


def gen_random_record(rng: random.Random, collection: str, step_id: int) -> Dict[str, Any]:
    # Generate varied key lengths (1..25 chars) to stress RFC 8949 length-first DAG-CBOR map ordering
    num_extra = rng.randint(1, 6)
    rec: Dict[str, Any] = {
        "$type": collection,
        "text": rng.choice(UNICODE_SAMPLES) + f" [s={step_id}]",
        "n": rng.choice(BOUNDARY_INTS),
        "flag": rng.choice([True, False]),
        "nothing": None,
        "tags": [f"t{i}" for i in range(rng.randint(0, 4))],
    }
    for i in range(num_extra):
        klen = rng.choice([1, 2, 3, 5, 8, 13, 21])
        ch = chr(ord("a") + ((i + rng.randint(0, 20)) % 26))
        key = ch * klen + str(i)
        choice = rng.randint(0, 3)
        if choice == 0:
            rec[key] = rng.choice(BOUNDARY_INTS)
        elif choice == 1:
            rec[key] = {"$bytes": base64.b64encode(rng.randbytes(rng.randint(0, 24))).decode().rstrip("=")}
        elif choice == 2:
            rec[key] = {"$link": "bafyreie5737gdxlw5i64vzichcalba3z2v5n6icifvx5xytvske7mr3hpm"}
        else:
            rec[key] = {"z": 1, "aa": 2, "b": rng.choice(UNICODE_SAMPLES)}
    return rec


def gen_rkey(rng: random.Random, idx: int) -> str:
    # Include keys with shared prefixes to stress MST prefix compression!
    prefixes = ["3kshared_alpha_", "3kshared_alpha_beta_", "3k", "self", "rec:1.2~", "z_"]
    return rng.choice(prefixes) + f"{idx}_{rng.randint(0, 999)}"


def run_stateful_exploration(work_root: str, seed: int, num_sequences: int, steps_per_seq: int) -> Dict[str, Any]:
    rng = random.Random(seed)
    stats = {
        "seed": seed,
        "sequences": num_sequences,
        "steps_per_sequence": steps_per_seq,
        "total_actions": 0,
        "action_counts": {},
        "car_oracle_checks": 0,
        "restarts": 0,
    }

    def bump(name: str) -> None:
        stats["total_actions"] += 1
        stats["action_counts"][name] = stats["action_counts"].get(name, 0) + 1

    for seq_idx in range(num_sequences):
        seq_dir = os.path.join(work_root, f"explore_seq_{seq_idx}")
        port = 14500 + seq_idx
        curve = "p256" if seq_idx % 2 == 1 else "secp256k1"
        daemon = PdsDaemon(port, seq_dir)
        daemon.start()
        action_history: List[Dict[str, Any]] = []

        try:
            client = httpx.Client(base_url=daemon.base_url, timeout=15.0)
            r_acc = client.post("/xrpc/com.atproto.server.createAccount", json={
                "handle": f"u{seq_idx}.pds.local",
                "email": f"u{seq_idx}@pds.local",
                "password": "ExplorePassword123!",
                "keyType": curve,
            })
            assert r_acc.status_code == 200, r_acc.text
            acc = r_acc.json()
            did = acc["did"]
            jwt = acc["accessJwt"]
            multibase = acc["didDoc"]["verificationMethod"][0]["publicKeyMultibase"]
            headers = {"Authorization": f"Bearer {jwt}"}

            # Independent Reference Model of the Repository: dict[path -> (record_json, cid_str)]
            model: Dict[str, Tuple[Dict[str, Any], str]] = {}
            prev_rev = ""
            expected_wal_frames = 3  # createAccount emits #identity, #account, genesis #commit
            cur_handle = f"u{seq_idx}.pds.local"

            for step in range(steps_per_seq):
                op_kind = rng.choices(
                    [
                        "create", "put_upsert", "delete", "batch_ok",
                        "batch_fail_atomic", "bad_swap", "list_check",
                        "concurrent_burst", "identity_account_ops", "merkle_proof_check", "restart",
                    ],
                    weights=[20, 16, 12, 13, 7, 6, 7, 6, 5, 4, 4],
                    k=1,
                )[0]

                if op_kind == "create":
                    col = rng.choice(COLLECTIONS)
                    use_explicit = rng.random() < 0.75
                    rec = gen_random_record(rng, col, step)
                    body: Dict[str, Any] = {"repo": did, "collection": col, "record": rec}
                    if use_explicit:
                        rk = gen_rkey(rng, step)
                        path = f"{col}/{rk}"
                        if path in model:
                            continue
                        body["rkey"] = rk
                    action_history.append({"op": "create", "body": body})
                    bump("createRecord")
                    resp = client.post("/xrpc/com.atproto.repo.createRecord", headers=headers, json=body)
                    assert resp.status_code == 200, f"createRecord failed at seq={seq_idx} step={step}: {resp.text}"
                    out = resp.json()
                    actual_path = out["uri"].split(f"at://{did}/", 1)[1]
                    expected_cid = CidRef.for_dag_cbor(dag_cbor_encode(atproto_json_to_cbor_obj(rec))).to_str()
                    assert out["cid"] == expected_cid, f"Record CID mismatch: {out['cid']} vs {expected_cid}"
                    assert out["commit"]["rev"] > prev_rev
                    prev_rev = out["commit"]["rev"]
                    model[actual_path] = (rec, expected_cid)
                    expected_wal_frames += 1

                elif op_kind == "put_upsert":
                    if model and rng.random() < 0.65:
                        path = rng.choice(list(model.keys()))
                        col, rk = path.split("/", 1)
                        old_cid = model[path][1]
                        swap_rec: Any = old_cid if rng.random() < 0.5 else None
                        use_swap = swap_rec is not None
                    else:
                        col = rng.choice(COLLECTIONS)
                        rk = gen_rkey(rng, step)
                        path = f"{col}/{rk}"
                        use_swap = (path not in model) and (rng.random() < 0.5)
                        swap_rec = None
                    rec = gen_random_record(rng, col, step)
                    body = {"repo": did, "collection": col, "rkey": rk, "record": rec}
                    if use_swap:
                        body["swapRecord"] = swap_rec
                    action_history.append({"op": "put_upsert", "body": body})
                    bump("putRecord")
                    resp = client.post("/xrpc/com.atproto.repo.putRecord", headers=headers, json=body)
                    assert resp.status_code == 200, f"putRecord failed at seq={seq_idx} step={step}: {resp.text}"
                    out = resp.json()
                    expected_cid = CidRef.for_dag_cbor(dag_cbor_encode(atproto_json_to_cbor_obj(rec))).to_str()
                    assert out["cid"] == expected_cid
                    assert out["commit"]["rev"] > prev_rev
                    prev_rev = out["commit"]["rev"]
                    model[path] = (rec, expected_cid)
                    expected_wal_frames += 1

                elif op_kind == "delete":
                    if not model:
                        continue
                    path = rng.choice(list(model.keys()))
                    col, rk = path.split("/", 1)
                    body = {"repo": did, "collection": col, "rkey": rk}
                    action_history.append({"op": "delete", "body": body})
                    bump("deleteRecord")
                    resp = client.post("/xrpc/com.atproto.repo.deleteRecord", headers=headers, json=body)
                    assert resp.status_code == 200, f"deleteRecord failed: {resp.text}"
                    del model[path]
                    if "commit" in resp.json():
                        assert resp.json()["commit"]["rev"] > prev_rev
                        prev_rev = resp.json()["commit"]["rev"]
                        expected_wal_frames += 1
                    # Confirm getRecord now returns 400 RecordNotFound
                    r_gone = client.get("/xrpc/com.atproto.repo.getRecord", params={"repo": did, "collection": col, "rkey": rk})
                    assert r_gone.status_code == 400

                elif op_kind == "batch_ok":
                    writes = []
                    staged = dict(model)
                    used_paths = set()
                    for b_i in range(rng.randint(1, 4)):
                        sub_choice = rng.choice(["create", "update", "delete"])
                        if sub_choice == "create" or not staged:
                            col = rng.choice(COLLECTIONS)
                            rk = f"batch_{step}_{b_i}_{rng.randint(0, 999)}"
                            path = f"{col}/{rk}"
                            if path in staged or path in used_paths:
                                continue
                            used_paths.add(path)
                            rec = gen_random_record(rng, col, step * 10 + b_i)
                            ecid = CidRef.for_dag_cbor(dag_cbor_encode(atproto_json_to_cbor_obj(rec))).to_str()
                            writes.append({
                                "$type": "com.atproto.repo.applyWrites#create",
                                "collection": col, "rkey": rk, "value": rec,
                            })
                            staged[path] = (rec, ecid)
                        elif sub_choice == "update":
                            candidates = [p for p in staged.keys() if p not in used_paths]
                            if not candidates:
                                continue
                            path = rng.choice(candidates)
                            used_paths.add(path)
                            col, rk = path.split("/", 1)
                            rec = gen_random_record(rng, col, step * 10 + b_i)
                            ecid = CidRef.for_dag_cbor(dag_cbor_encode(atproto_json_to_cbor_obj(rec))).to_str()
                            writes.append({
                                "$type": "com.atproto.repo.applyWrites#update",
                                "collection": col, "rkey": rk, "value": rec,
                            })
                            staged[path] = (rec, ecid)
                        else:
                            candidates = [p for p in staged.keys() if p not in used_paths]
                            if not candidates:
                                continue
                            path = rng.choice(candidates)
                            used_paths.add(path)
                            col, rk = path.split("/", 1)
                            writes.append({
                                "$type": "com.atproto.repo.applyWrites#delete",
                                "collection": col, "rkey": rk,
                            })
                            del staged[path]
                    if not writes:
                        continue
                    action_history.append({"op": "batch_ok", "writes_len": len(writes)})
                    bump("applyWrites_valid")
                    resp = client.post("/xrpc/com.atproto.repo.applyWrites", headers=headers, json={
                        "repo": did, "writes": writes
                    })
                    assert resp.status_code == 200, f"applyWrites failed: {resp.text}"
                    assert resp.json()["commit"]["rev"] > prev_rev
                    prev_rev = resp.json()["commit"]["rev"]
                    model = staged
                    expected_wal_frames += 1

                elif op_kind == "batch_fail_atomic":
                    # Op 1 is a valid create, Op 2 is an INVALID delete of a non-existent record!
                    # Atomicity contract: HTTP 400 AND Op 1 MUST NOT be committed to the repo!
                    col = "app.bsky.feed.post"
                    ghost_rk = f"atomic_rollback_{step}"
                    ghost_path = f"{col}/{ghost_rk}"
                    rec = gen_random_record(rng, col, step)
                    writes = [
                        {"$type": "com.atproto.repo.applyWrites#create", "collection": col, "rkey": ghost_rk, "value": rec},
                        {"$type": "com.atproto.repo.applyWrites#delete", "collection": col, "rkey": f"nonexistent_{step}_xyz"},
                    ]
                    action_history.append({"op": "batch_fail_atomic", "ghost": ghost_path})
                    bump("applyWrites_atomic_rollback")
                    resp = client.post("/xrpc/com.atproto.repo.applyWrites", headers=headers, json={
                        "repo": did, "writes": writes
                    })
                    assert resp.status_code == 400, f"Expected atomic batch failure 400, got {resp.status_code}"
                    r_check = client.get("/xrpc/com.atproto.repo.getRecord", params={
                        "repo": did, "collection": col, "rkey": ghost_rk
                    })
                    assert r_check.status_code == 400, "ATOMICITY VIOLATION: Op 1 survived failed applyWrites batch!"

                elif op_kind == "bad_swap":
                    if not model:
                        continue
                    path = rng.choice(list(model.keys()))
                    col, rk = path.split("/", 1)
                    bogus_cid = "bafyreie5737gdxlw5i64vzichcalba3z2v5n6icifvx5xytvske7mr3hpm"
                    bump("invalid_swap_rejection")
                    resp = client.post("/xrpc/com.atproto.repo.putRecord", headers=headers, json={
                        "repo": did, "collection": col, "rkey": rk,
                        "swapRecord": bogus_cid,
                        "record": gen_random_record(rng, col, step),
                    })
                    assert resp.status_code == 400 and resp.json().get("error") == "InvalidSwap"

                elif op_kind == "list_check":
                    col = rng.choice(COLLECTIONS)
                    rev_flag = rng.choice([True, False])
                    limit = rng.choice([1, 2, 5, 25])
                    bump("listRecords_pagination")
                    collected = []
                    cursor: Optional[str] = None
                    while True:
                        params: Dict[str, Any] = {"repo": did, "collection": col, "limit": limit}
                        if rev_flag:
                            params["reverse"] = "true"
                        if cursor is not None:
                            params["cursor"] = cursor
                        r_list = client.get("/xrpc/com.atproto.repo.listRecords", params=params)
                        assert r_list.status_code == 200
                        lj = r_list.json()
                        for item in lj["records"]:
                            p = item["uri"].split(f"at://{did}/", 1)[1]
                            collected.append((p, item["cid"]))
                        cursor = lj.get("cursor")
                        if not cursor:
                            break
                    expected_col = sorted(
                        [(p, c) for p, (_, c) in model.items() if p.startswith(col + "/")],
                        key=lambda x: x[0],
                        reverse=(not rev_flag),
                    )
                    assert collected == expected_col, (
                        f"listRecords pagination mismatch for {col} (reverse={rev_flag}):\n"
                        f"  got:      {collected}\n"
                        f"  expected: {expected_col}"
                    )

                elif op_kind == "concurrent_burst":
                    # Hammer 6 parallel threads mixing auto-TID creates, explicit creates, and createSession!
                    burst_n = rng.randint(4, 7)
                    action_history.append({"op": "concurrent_burst", "n": burst_n})
                    bump("concurrent_write_session_burst")

                    # Pre-generate deterministic records before thread fan-out so `rng` is never shared across threads!
                    prepared_tasks = []
                    for b_idx in range(burst_n):
                        if b_idx == 0:
                            prepared_tasks.append(("sess", b_idx, None, None))
                        else:
                            col_b = COLLECTIONS[(step + b_idx) % len(COLLECTIONS)]
                            rec_b = gen_random_record(rng, col_b, step * 100 + b_idx)
                            payload_b = {"repo": did, "collection": col_b, "record": rec_b}
                            if b_idx % 2 == 1:
                                payload_b["rkey"] = f"cburst_{seq_idx}_{step}_{b_idx}"
                            prepared_tasks.append(("write", b_idx, payload_b, rec_b))

                    def exec_prepared(item):
                        kind_p, idx_p, payload_p, rec_p = item
                        if kind_p == "sess":
                            r_s = httpx.post(
                                f"{daemon.base_url}/xrpc/com.atproto.server.createSession",
                                json={"identifier": cur_handle, "password": "ExplorePassword123!"},
                                timeout=15.0,
                            )
                            return (kind_p, idx_p, r_s.status_code, r_s.json() if r_s.status_code == 200 else r_s.text, None)
                        r_w = httpx.post(
                            f"{daemon.base_url}/xrpc/com.atproto.repo.createRecord",
                            headers=headers,
                            json=payload_p,
                            timeout=15.0,
                        )
                        return (kind_p, idx_p, r_w.status_code, r_w.json() if r_w.status_code == 200 else r_w.text, rec_p)

                    max_burst_rev = prev_rev
                    with concurrent.futures.ThreadPoolExecutor(max_workers=6) as pool:
                        for kind_r, idx_r, code_r, out_r, rec_r in pool.map(exec_prepared, prepared_tasks):
                            assert code_r == 200, f"Concurrent burst {kind_r}[{idx_r}] failed: {code_r} {out_r}"
                            if kind_r == "write":
                                p_r = out_r["uri"].split(f"at://{did}/", 1)[1]
                                ecid_r = CidRef.for_dag_cbor(dag_cbor_encode(atproto_json_to_cbor_obj(rec_r))).to_str()
                                assert out_r["cid"] == ecid_r
                                assert p_r not in model, f"Auto-TID or explicit key collision on {p_r}"
                                model[p_r] = (rec_r, ecid_r)
                                expected_wal_frames += 1
                                if out_r["commit"]["rev"] > max_burst_rev:
                                    max_burst_rev = out_r["commit"]["rev"]
                    prev_rev = max_burst_rev

                elif op_kind == "identity_account_ops":
                    sub_id = rng.choice(["handle", "deact_act", "prefs"])
                    action_history.append({"op": "identity_account_ops", "sub": sub_id})
                    bump("identity_account_prefs")
                    if sub_id == "handle":
                        cur_handle = f"u{seq_idx}-s{step}.pds.local"
                        rh = client.post("/xrpc/com.atproto.identity.updateHandle", headers=headers, json={"handle": cur_handle})
                        assert rh.status_code == 200, rh.text
                        expected_wal_frames += 1
                        r_res = client.get("/xrpc/com.atproto.identity.resolveHandle", params={"handle": cur_handle})
                        assert r_res.status_code == 200 and r_res.json()["did"] == did
                    elif sub_id == "deact_act":
                        assert client.post("/xrpc/com.atproto.server.deactivateAccount", headers=headers).status_code == 200
                        assert client.post("/xrpc/com.atproto.server.activateAccount", headers=headers).status_code == 200
                        expected_wal_frames += 2
                    else:
                        p_obj = [{"$type": "app.bsky.actor.defs#mutedWordsPref", "items": [f"w{step}"]}]
                        assert client.post("/xrpc/app.bsky.actor.putPreferences", headers=headers, json={"preferences": p_obj}).status_code == 200
                        rgp = client.get("/xrpc/app.bsky.actor.getPreferences", headers=headers)
                        assert rgp.status_code == 200 and rgp.json()["preferences"] == p_obj

                elif op_kind == "merkle_proof_check":
                    bump("sync_getRecord_merkle_proof")
                    if model and rng.random() < 0.7:
                        path = rng.choice(list(model.keys()))
                        col, rk = path.split("/", 1)
                        exp_rec: Optional[Dict[str, Any]] = model[path][0]
                    else:
                        col = rng.choice(COLLECTIONS)
                        rk = f"missing_proof_{step}"
                        path = f"{col}/{rk}"
                        exp_rec = model[path][0] if path in model else None
                    rp = client.get("/xrpc/com.atproto.sync.getRecord", params={"did": did, "collection": col, "rkey": rk})
                    assert rp.status_code == 200
                    verify_merkle_proof_car_oracle(rp.content, did, multibase, path, exp_rec)

                elif op_kind == "restart":
                    bump("daemon_restart")
                    stats["restarts"] += 1
                    client.close()
                    daemon.restart()
                    client = httpx.Client(base_url=daemon.base_url, timeout=15.0)
                    # Mint fresh session after restart (since in-memory session table resets on restart)
                    r_sess = client.post("/xrpc/com.atproto.server.createSession", json={
                        "identifier": did, "password": "ExplorePassword123!"
                    })
                    assert r_sess.status_code == 200, f"createSession after restart failed: {r_sess.text}"
                    jwt = r_sess.json()["accessJwt"]
                    headers = {"Authorization": f"Bearer {jwt}"}

                # Every 8 steps (and on final step), export full CARv1 and verify OpenSSL sig + clean-room MST root!
                if (step + 1) % 8 == 0 or step + 1 == steps_per_seq:
                    r_car = client.get("/xrpc/com.atproto.sync.getRepo", params={"did": did})
                    assert r_car.status_code == 200
                    verify_exported_car_oracle(
                        r_car.content,
                        did,
                        multibase,
                        {p: rj for p, (rj, _) in model.items()},
                    )
                    stats["car_oracle_checks"] += 1

            # End-of-sequence independent Relay Firehose Replay Oracle (`subscribeRepos?cursor=0`)!
            verify_firehose_replay_oracle(
                "127.0.0.1", port, did, multibase, expected_wal_frames, model
            )
            stats["firehose_replay_checks"] = stats.get("firehose_replay_checks", 0) + 1
            stats["total_wal_frames_replayed"] = stats.get("total_wal_frames_replayed", 0) + expected_wal_frames

            client.close()
        except Exception as exc:
            # Save reproducible failure artifact per §6 of `real-testing`!
            repro_dir = os.path.abspath(os.path.join(os.path.dirname(__file__), "..", "repros"))
            os.makedirs(repro_dir, exist_ok=True)
            repro_file = os.path.join(repro_dir, f"failure_seed{seed}_seq{seq_idx}.json")
            with open(repro_file, "w") as fp:
                json.dump({
                    "seed": seed,
                    "sequence_index": seq_idx,
                    "curve": curve,
                    "error": str(exc),
                    "action_history": action_history,
                }, fp, indent=2, ensure_ascii=False)
            print(f"[EXPLORATION FAILURE] Saved concrete reproduction to {repro_file}", file=sys.stderr)
            raise
        finally:
            daemon.stop()

    return stats


def main() -> int:
    parser = argparse.ArgumentParser(description="Real-Testing external driver & stateful explorer for LeanPDS")
    parser.add_argument("--seed", type=int, default=20261219)
    parser.add_argument("--sequences", type=int, default=6)
    parser.add_argument("--steps", type=int, default=35)
    parser.add_argument("--skip-direct", action="store_true")
    parser.add_argument("--skip-explore", action="store_true")
    args = parser.parse_args()

    assert os.path.exists(BIN_PATH), f"Binary not found at {BIN_PATH}; build `lake build leanpds` first."
    work_root = tempfile.mkdtemp(prefix="leanpds_real_testing_")

    try:
        if not args.skip_direct:
            print("=== Running Direct Observable Contract Scenarios (S1 - S7) ===")
            direct_res = run_direct_scenarios(work_root)
            for name, status, note in direct_res:
                print(f"  [{status}] {name} — {note}")

        if not args.skip_explore:
            print(f"\n=== Running Stateful Action-Sequence Exploration (seed={args.seed}, sequences={args.sequences}, steps={args.steps}) ===")
            stats = run_stateful_exploration(work_root, args.seed, args.sequences, args.steps)
            print(json.dumps(stats, indent=2))

        print("\n[REAL-TESTING COMPLETE] All direct scenarios and generated stateful sequences passed!")
        return 0
    finally:
        shutil.rmtree(work_root, ignore_errors=True)


if __name__ == "__main__":
    sys.exit(main())
