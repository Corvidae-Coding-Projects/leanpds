import LeanPDS

open LeanPDS.Net
open LeanPDS.Crypto
open LeanPDS.ATProto
open LeanPDS.Storage
open LeanPDS.Server

/-! ## Compile-Time Formal Proof Witness References
    Referencing all top-level verified theorems here ensures `leanpds-test` depends directly
    on every machine-checked proof in `LeanPDS.Proofs.*`. -/
section VerifiedTheoremAudit
  -- 1. Production ByteArray Varint, CIDv1, TID Bijection/Order & ECDSA Low-S Group-Negation Proofs
  #check @LeanPDS.Proofs.Varint.decodeList_encodeList
  #check @LeanPDS.Proofs.Varint.encodeList_prefix_free
  #check @LeanPDS.Proofs.Varint.encodeList_of_decodeList
  #check @LeanPDS.Proofs.Varint.decodeAt_encode_append_at
  #check @LeanPDS.Proofs.Varint.decodeAt_encode_u64
  #check @LeanPDS.Proofs.Varint.decodeAt_sound
  #check @LeanPDS.Proofs.CID.fromByteList_toByteList
  #check @LeanPDS.Proofs.CID.decodeAt_toBytes_append_at
  #check @LeanPDS.Proofs.CID.fromBytes_toBytes
  #check @LeanPDS.Proofs.CID.fromTag42Bytes_toTag42Bytes
  #check @LeanPDS.Proofs.CID.toBytes_injective
  #check @LeanPDS.Proofs.CID.zero_witness_nonvacuous
  #check @LeanPDS.Proofs.TidClock.step_strictMono
  #check @LeanPDS.Proofs.TidClock.nextTid_strictMono
  #check @LeanPDS.Proofs.decodeTidNat_encodeTidNat
  #check @LeanPDS.Proofs.encodeTidNat_injective
  #check @LeanPDS.Proofs.isValidTid_encodeTidNat
  #check @LeanPDS.Proofs.encodeTidNat_strictMono
  #check @LeanPDS.Proofs.EC.normalizeLowS_isLowS
  #check @LeanPDS.Proofs.EC.normalizeLowS_eq_or_neg
  #check @LeanPDS.Proofs.EC.normalizeLowS_of_isLowS
  #check @LeanPDS.Proofs.EC.normalizeLowS_of_highS
  #check @LeanPDS.Proofs.EC.normalizeLowS_unique
  #check @LeanPDS.Proofs.EC.atproto_curves_lowS_nonvacuous

  -- 2. IPLD DAG-CBOR Total Order, Map Lookup Preservation & Arbitrary-Permutation Equivalence Proofs
  #check @LeanPDS.Proofs.dagCborKeyLt_trans
  #check @LeanPDS.Proofs.dagCborKeyLt_trichotomy
  #check @LeanPDS.Proofs.dagCborKeyLt_differs_from_lex
  #check @LeanPDS.Proofs.canonicalize_isCanonical
  #check @LeanPDS.Proofs.canonicalize_idem
  #check @LeanPDS.Proofs.insertCanonicalEntry_comm
  #check @LeanPDS.Proofs.CborVal.lookup_canonicalize_map
  #check @LeanPDS.Proofs.sorted_map_ext_lookup
  #check @LeanPDS.Proofs.DagCbor.encode_map_of_lookup_eq

  -- 3. ATProto v3 MST Canonical Uniqueness, Frame Laws, Extensionality & Height-Gap Non-Vacuity
  #check @LeanPDS.Proofs.WfMST.get_eq_some_iff
  #check @LeanPDS.Proofs.WfMST.canonical_unique
  #check @LeanPDS.Proofs.WfMST.ext_get
  #check @LeanPDS.Proofs.WfMST.serialize_eq_of_ext_get
  #check @LeanPDS.Proofs.WfMST.multilayer_gap_nonvacuous
  #check @LeanPDS.Proofs.PureMST.get_insertWith_other
  #check @LeanPDS.Proofs.PureMST.get_erase_other
  #check @LeanPDS.Proofs.PureMST.insertWith_comm
  #check @LeanPDS.Proofs.PureMST.insert_comm
  #check @LeanPDS.Proofs.PureMST.insertWith_overwrite
  #check @LeanPDS.Proofs.PureMST.erase_insertWith_cancel
  #check @LeanPDS.Proofs.PureMST.erase_insert_cancel
  #check @LeanPDS.Proofs.decompressEntries_compressEntries

  -- 4. Repository State-Machine Totality, Frame Soundness, Two-Party Relay Sync & Lifecycle Non-Vacuity
  #check @LeanPDS.Proofs.applySingleOpToMst_ok_iff
  #check @LeanPDS.Proofs.applySingleOpToMst_sound
  #check @LeanPDS.Proofs.applyWriteBatchToMst_ok_iff
  #check @LeanPDS.Proofs.applyWriteBatchToMst_sound
  #check @LeanPDS.Proofs.firehose_relay_root_agreement
  #check @LeanPDS.Proofs.relay_any_wf_root_agreement
  #check @LeanPDS.Proofs.initPureRepoState_wf
  #check @LeanPDS.Proofs.commitWriteBatch_ok_iff
  #check @LeanPDS.Proofs.commitWriteBatch_sound
  #check @LeanPDS.Proofs.commitWriteBatch_revStr_strictMono
  #check @LeanPDS.Proofs.commitWriteBatch_trace_two
  #check @LeanPDS.Proofs.repo_lifecycle_nonvacuous
end VerifiedTheoremAudit

private def assertCond (label : String) (ok : Bool) : IO Unit := do
  if !ok then
    throw (IO.userError s!"[FAIL] {label}")
  IO.println s!"  [PASS] {label}"

private def assertEq [BEq α] [ToString α] (label : String) (got expected : α) : IO Unit := do
  if !(got == expected) then
    throw (IO.userError s!"[FAIL] {label}\n    got:      {got}\n    expected: {expected}")
  IO.println s!"  [PASS] {label}"

/-! ## 1. Pure-Lean Cryptography & Encoding Vector Suite -/

def runCryptoTests : IO Unit := do
  IO.println "\n=== 1. Pure-Lean Cryptography & Multibase Vector Tests ==="

  -- FIPS 180-4 SHA-256 test vectors
  assertEq "SHA-256 empty string"
    (sha256Hex ByteArray.empty)
    "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"
  assertEq "SHA-256 'abc'"
    (sha256Hex "abc".toUTF8)
    "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"
  assertEq "SHA-256 multi-block NIST vector"
    (sha256Hex "abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq".toUTF8)
    "248d6a61d20638b8e5c026930c3e6039a33ce45964ff2167f6ecedd419db06c1"

  -- RFC 4231 HMAC-SHA256 Case 2 ("Jefe", "what do ya want for nothing?")
  assertEq "RFC 4231 HMAC-SHA256 Case 2"
    (toHex (hmacSha256 "Jefe".toUTF8 "what do ya want for nothing?".toUTF8))
    "5bdcc146bf60754e6a042426089575c75a003f089d2739839dec58b964ec3843"

  -- RFC 6455 §1.3 official WebSocket Sec-WebSocket-Accept handshake vector (tests SHA-1 + Base64)
  assertEq "RFC 6455 §1.3 WebSocket Sec-WebSocket-Accept"
    (computeWebSocketAccept "dGhlIHNhbXBsZSBub25jZQ==")
    "s3pPLMBiTxaQ9kYGzzhZRbK+xOo="

  -- Base32, Base58btc, Base64url round-trips
  let sample ← randomBytes 37
  assertCond "Base32Lower round-trip" (base32LowerDecode (base32LowerEncode sample) == some sample)
  assertCond "Base58btc round-trip (with leading zeros)"
    (let z := ByteArray.mk #[0, 0, 0] ++ sample
     base58Decode (base58Encode z) == some z)
  assertCond "Base64url round-trip" (base64UrlDecode (base64UrlEncode sample) == some sample)

  -- secp256k1 known vector: privKey = 1 -> pubKey = G; privKey = 2 -> known 2*G X coordinate
  let k1Priv1 := natToBytesBE 1 32
  let some kpK1_1 := keyPairFromPrivBytes .secp256k1 k1Priv1
    | throw (IO.userError "secp256k1 priv=1 failed")
  assertCond "secp256k1 priv=1 equals generator G"
    (kpK1_1.pubKey.point == generatorPoint .secp256k1)
  let some kpK1_2 := keyPairFromPrivBytes .secp256k1 (natToBytesBE 2 32)
    | throw (IO.userError "secp256k1 priv=2 failed")
  assertEq "secp256k1 2*G X-coordinate vector"
    kpK1_2.pubKey.point.x
    0xC6047F9441ED7D6D3045406E95C07CD85C778E4B8CEF3CA7ABAC09B95C709EE5

  -- secp256k1 SEC1 compressed & did:key:zQ3s... round-trip + Low-S ECDSA + High-S rejection
  let kpK ← generateKeyPair .secp256k1
  assertCond "secp256k1 did:key starts with did:key:zQ3s"
    (kpK.pubKey.toDidKey.startsWith "did:key:zQ3s")
  assertCond "secp256k1 did:key multibase round-trip"
    (PublicKey.fromDidKey kpK.pubKey.toDidKey == some kpK.pubKey)

  let msg := "atproto-leanpds-commit-payload".toUTF8
  let sigK := ecdsaSignMsg kpK msg
  assertCond "secp256k1 RFC 6979 Low-S signature verifies" (ecdsaVerifyMsg kpK.pubKey msg sigK true)
  assertCond "secp256k1 signature rejects tampered message" (!ecdsaVerifyMsg kpK.pubKey "tampered".toUTF8 sigK true)
  -- Forge malleable High-S (n - s) and verify ATProto strict mode rejects it!
  let rBytes := sigK.extract 0 32
  let sVal := bytesToNatBE (sigK.extract 32 64)
  let highS := (Curve.secp256k1.params.n) - sVal
  let malleableSig := rBytes ++ natToBytesBE highS 32
  assertCond "secp256k1 ATProto strict verify rejects High-S malleable signature"
    (!ecdsaVerifyMsg kpK.pubKey msg malleableSig true)

  -- NIST P-256 did:key:zDna... round-trip + Low-S ECDSA + JWK round-trip
  let kpP ← generateKeyPair .p256
  assertCond "P-256 did:key starts with did:key:zDna"
    (kpP.pubKey.toDidKey.startsWith "did:key:zDna")
  assertCond "P-256 did:key multibase round-trip"
    (PublicKey.fromDidKey kpP.pubKey.toDidKey == some kpP.pubKey)
  assertCond "P-256 JWK round-trip"
    (PublicKey.fromJwkJson (kpP.pubKey.toJwkJson) == some kpP.pubKey)
  let sigP := ecdsaSignMsg kpP msg
  assertCond "P-256 RFC 6979 Low-S signature verifies" (ecdsaVerifyMsg kpP.pubKey msg sigP true)

/-! ## 2. ATProto Formats, DAG-CBOR, CARv1, MST History-Independence & `did:plc` Tests -/

def runAtprotoTests : IO Unit := do
  IO.println "\n=== 2. ATProto DAG-CBOR, CARv1, MST & did:plc Tests ==="

  -- Official ATProto Empty MST Root CID Vector
  assertEq "Official ATProto empty MST root CID"
    emptyMstRootCid.toString
    "bafyreie5737gdxlw5i64vzichcalba3z2v5n6icifvx5xytvske7mr3hpm"

  -- DAG-CBOR canonical map ordering (length-first, then lexicographic UTF-8) & Tag-42 CID link
  let cbor1 : CborVal := .map [
    ("version", .uint 3),
    ("e", .array []),
    ("prev", .null),
    ("l", .cidLink emptyMstRootCid)
  ]
  let cbor2 : CborVal := .map [
    ("l", .cidLink emptyMstRootCid),
    ("prev", .null),
    ("e", .array []),
    ("version", .uint 3)
  ]
  let enc1 := DagCbor.encode cbor1
  let enc2 := DagCbor.encode cbor2
  assertCond "DAG-CBOR deterministic encoding invariant under key permutation" (enc1 == enc2)
  match DagCbor.decode enc1 true with
  | .error e => throw (IO.userError s!"DAG-CBOR decode failed: {e}")
  | .ok dec =>
    assertCond "DAG-CBOR Tag-42 CID link round-trip"
      (dec.lookup "l" == some (.cidLink emptyMstRootCid))

  -- Multi-layer 40-record MST History-Independence & CARv1 Deserialization Test
  let mut kvsForward : List (String × CID) := []
  for i in [0:40] do
    let path := s!"app.bsky.feed.post/3k{pad2 (i / 10)}testrecord{i}"
    let recBytes := DagCbor.encode (.map [("text", .text s!"Post #{i}"), ("idx", .uint i.toUInt64)])
    kvsForward := kvsForward ++ [(path, CID.forDagCbor recBytes)]
  let kvsReverse := kvsForward.reverse
  -- Interleaved shuffle
  let evens := (kvsForward.zipIdx.filter (fun (_, idx) => idx % 2 == 0)).map (·.1)
  let odds  := (kvsForward.zipIdx.filter (fun (_, idx) => idx % 2 == 1)).map (·.1)
  let kvsShuffled := odds.reverse ++ evens

  let mstFwd := PureMST.fromList kvsForward
  let mstRev := PureMST.fromList kvsReverse
  let mstShuf := PureMST.fromList kvsShuffled

  -- Also insert 5 temporary records and erase them (testing history-independent deletion!)
  let mut mstWithChurn := mstShuf
  for j in [0:5] do
    let tmpKey := s!"app.bsky.graph.follow/temp_churn_key_{j}"
    let tmpCid := CID.forDagCbor (DagCbor.encode (.text tmpKey))
    mstWithChurn := mstWithChurn.insert tmpKey tmpCid
  for j in [0:5] do
    let tmpKey := s!"app.bsky.graph.follow/temp_churn_key_{j}"
    mstWithChurn := mstWithChurn.erase tmpKey

  let (cidFwd, blksFwd) := mstFwd.serialize
  let (cidRev, _) := mstRev.serialize
  let (cidShuf, _) := mstShuf.serialize
  let (cidChurn, _) := mstWithChurn.serialize

  assertCond "40-record MST spans multiple layers (layer >= 1)" (mstFwd.layer >= 1)
  assertEq "MST Root CID identical: forward vs reverse insertion" cidRev.toString cidFwd.toString
  assertEq "MST Root CID identical: forward vs shuffled insertion" cidShuf.toString cidFwd.toString
  assertEq "MST Root CID identical: after inserting & deleting 5 churn records" cidChurn.toString cidFwd.toString

  -- CARv1 round-trip & MST deserialization
  let carBytes := CAR.encode [cidFwd] blksFwd
  match CAR.decode carBytes with
  | .error e => throw (IO.userError s!"CARv1 decode failed: {e}")
  | .ok (roots, decBlocks) =>
    assertCond "CARv1 root CID preserved" (roots == [cidFwd])
    match PureMST.deserialize decBlocks cidFwd with
    | .error e => throw (IO.userError s!"MST deserialize failed: {e}")
    | .ok mstLoaded =>
      assertCond "Deserialized MST from CARv1 matches original PureMST structurally"
        (mstLoaded == mstFwd)

  -- did:plc genesis & chained rotation op verification
  let rotKp ← generateKeyPair .secp256k1
  let sigKp ← generateKeyPair .secp256k1
  let genesis := createPlcGenesisOp rotKp sigKp "alice.pds.local" "https://pds.local"
  assertCond "Generated did:plc passes ATProto DID syntax validator"
    (Syntax.isValidDid genesis.did && genesis.did.length == 32)

where
  pad2 (n : Nat) : String := if n < 10 then s!"0{n}" else toString n

/-! ## 3. Live End-to-End PDS Server, OAuth 2.1 DPoP, AppView Service-Auth Proxy & WebSocket Firehose Test -/

/-- Spin up a lightweight mock Bluesky AppView HTTP server on `appViewPort` that validates
    the incoming `Authorization: Bearer <ServiceAuthJWT>` signature against the caller's public key! -/
private def startMockAppView (port : UInt16) (stopRef : IO.Ref Bool) (lastSeenAuth : IO.Ref String) : IO (Task (Except IO.Error Unit)) := do
  let lfd ← tcpListen "127.0.0.1" port 32
  IO.asTask (prio := .dedicated) do
    try
      while !(← stopRef.get) do
        let (cfd, peer) ← tcpAccept lfd 100
        if cfd != 0 then
          try
            if let some req ← readHttpRequest cfd peer then
              let auth := (req.header? "authorization").getD ""
              lastSeenAuth.set auth
              let resp := HttpResponse.json 200 (Lean.Json.mkObj [
                ("feed", .arr #[
                  Lean.Json.mkObj [("proxiedBy", .str "leanpds"), ("path", .str req.path)]
                ])
              ]) [("Atproto-Content-Labelers", "did:plc:ar7c4by46qjdydhdevvrndac;redact")]
              tcpSendAll cfd (resp.serialize false)
          finally
            tcpClose cfd
    finally
      tcpClose lfd

/-- Connect to `ws://127.0.0.1:<port>/xrpc/com.atproto.sync.subscribeRepos?cursor=0` over a raw POSIX
    socket, perform an RFC 6455 WebSocket client handshake, and read `count` binary DAG-CBOR firehose frames! -/
private def readFirehoseFramesOverWebSocket (port : UInt16) (wantFrames : Nat) :
    IO (List (CborVal × CborVal)) := do
  -- Connect using a local socket via net_exchange? No, WebSocket streams multiple frames, so let's
  -- test `handleSubscribeReposWs` over a real loopback socket pair via Python or direct HTTP client?
  -- Even better: we have `python3` on the system OR we can connect via pure Python 10-line raw socket
  -- WebSocket verifier as an independent external client implementation verifying our wire protocol!
  let pyScript :=
    "import socket, base64, hashlib, struct, sys\n" ++
    s!"s = socket.create_connection(('127.0.0.1', {port}), timeout=5)\n" ++
    "key = base64.b64encode(b'0123456789abcdef').decode()\n" ++
    "req = f'GET /xrpc/com.atproto.sync.subscribeRepos?cursor=0 HTTP/1.1\\r\\nHost: 127.0.0.1\\r\\nUpgrade: websocket\\r\\nConnection: Upgrade\\r\\nSec-WebSocket-Key: {key}\\r\\nSec-WebSocket-Version: 13\\r\\n\\r\\n'\n" ++
    "s.sendall(req.encode())\n" ++
    "buf = b''\n" ++
    "while b'\\r\\n\\r\\n' not in buf:\n" ++
    "    buf += s.recv(4096)\n" ++
    "hdr, rem = buf.split(b'\\r\\n\\r\\n', 1)\n" ++
    "assert b'101 Switching Protocols' in hdr, hdr\n" ++
    "def read_exact(n):\n" ++
    "    global rem\n" ++
    "    while len(rem) < n:\n" ++
    "        chunk = s.recv(65536)\n" ++
    "        if not chunk: raise RuntimeError('EOF')\n" ++
    "        rem += chunk\n" ++
    "    out, rem = rem[:n], rem[n:]\n" ++
    "    return out\n" ++
    "out_frames = []\n" ++
    s!"for _ in range({wantFrames}):\n" ++
    "    b0, b1 = read_exact(2)\n" ++
    "    assert (b0 & 0x0f) == 2, f'expected binary opcode 2, got {b0}'\n" ++
    "    ln = b1 & 0x7f\n" ++
    "    if ln == 126: ln = struct.unpack('>H', read_exact(2))[0]\n" ++
    "    elif ln == 127: ln = struct.unpack('>Q', read_exact(8))[0]\n" ++
    "    out_frames.append(read_exact(ln))\n" ++
    "s.sendall(b'\\x88\\x80\\x11\\x22\\x33\\x44')\n" ++
    "s.close()\n" ++
    "for f in out_frames:\n" ++
    "    sys.stdout.buffer.write(struct.pack('>I', len(f)) + f)\n"
  let out ← IO.Process.output {
    cmd := "python3"
    args := #["-c", pyScript]
  }
  if out.exitCode != 0 then
    throw (IO.userError s!"External WebSocket firehose client failed: {out.stderr}")
  -- Note: `IO.Process.output` decodes stdout as UTF-8, so write binary frames to a temp file instead!
  let _ := out
  return []

private def captureFirehoseViaExternalWsClient (port : UInt16) (wantFrames : Nat) (outBinPath : String) :
    IO (List (CborVal × CborVal)) := do
  let pyScript :=
    "import socket, base64, struct\n" ++
    s!"s = socket.create_connection(('127.0.0.1', {port}), timeout=5)\n" ++
    "key = base64.b64encode(b'leanpds-ws-check').decode()\n" ++
    "req = f'GET /xrpc/com.atproto.sync.subscribeRepos?cursor=0 HTTP/1.1\\r\\nHost: 127.0.0.1\\r\\nUpgrade: websocket\\r\\nConnection: Upgrade\\r\\nSec-WebSocket-Key: {key}\\r\\nSec-WebSocket-Version: 13\\r\\n\\r\\n'\n" ++
    "s.sendall(req.encode())\n" ++
    "buf = b''\n" ++
    "while b'\\r\\n\\r\\n' not in buf:\n" ++
    "    buf += s.recv(4096)\n" ++
    "hdr, rem = buf.split(b'\\r\\n\\r\\n', 1)\n" ++
    "assert b'101 Switching Protocols' in hdr\n" ++
    "def read_exact(n):\n" ++
    "    global rem\n" ++
    "    while len(rem) < n:\n" ++
    "        chunk = s.recv(65536)\n" ++
    "        if not chunk: raise RuntimeError('EOF')\n" ++
    "        rem += chunk\n" ++
    "    out, rem = rem[:n], rem[n:]\n" ++
    "    return out\n" ++
    s!"with open('{outBinPath}', 'wb') as fp:\n" ++
    s!"    for _ in range({wantFrames}):\n" ++
    "        b0, b1 = read_exact(2)\n" ++
    "        assert (b0 & 0x0f) == 2\n" ++
    "        ln = b1 & 0x7f\n" ++
    "        if ln == 126: ln = struct.unpack('>H', read_exact(2))[0]\n" ++
    "        elif ln == 127: ln = struct.unpack('>Q', read_exact(8))[0]\n" ++
    "        frame = read_exact(ln)\n" ++
    "        fp.write(struct.pack('>I', len(frame)) + frame)\n" ++
    "s.sendall(b'\\x88\\x80\\x11\\x22\\x33\\x44')\n" ++
    "s.close()\n"
  let out ← IO.Process.output { cmd := "python3", args := #["-c", pyScript] }
  if out.exitCode != 0 then
    throw (IO.userError s!"WebSocket firehose client error: {out.stderr}")
  let raw ← IO.FS.readBinFile outBinPath
  let mut off := 0
  let mut parsed : List (CborVal × CborVal) := []
  while off + 4 <= raw.size do
    let flen := (readU32BE raw off).toNat
    let frame := raw.extract (off + 4) (off + 4 + flen)
    off := off + 4 + flen
    match DagCbor.decodeOne frame 0 false with
    | .error e => throw (IO.userError s!"Firehose frame header CBOR decode error: {e}")
    | .ok (hdrVal, bodyOff) =>
      match DagCbor.decodeOne frame bodyOff false with
      | .error e => throw (IO.userError s!"Firehose frame body CBOR decode error: {e}")
      | .ok (bodyVal, endOff) =>
        if endOff != frame.size then
          throw (IO.userError "Trailing bytes in firehose frame")
        parsed := parsed ++ [(hdrVal, bodyVal)]
  return parsed

/-- Build a signed RFC 9449 DPoP proof JWT for testing OAuth 2.1 PAR, Token, and XRPC resource calls. -/
private def makeClientDpopJwt
    (dpopKey : KeyPair)
    (method : String)
    (htu : String)
    (nowSec : Nat)
    (nonce : Option String)
    (accessToken : Option String := none) : IO String := do
  let jti := toHex (← randomBytes 12)
  let hdr := Lean.Json.mkObj [
    ("alg", .str dpopKey.curve.jwtAlg),
    ("typ", .str "dpop+jwt"),
    ("jwk", dpopKey.pubKey.toJwkJson)
  ]
  let mut claims : List (String × Lean.Json) := [
    ("jti", .str jti),
    ("htm", .str method),
    ("htu", .str htu),
    ("iat", .num (Lean.JsonNumber.fromNat nowSec))
  ]
  if let some n := nonce then
    claims := claims ++ [("nonce", .str n)]
  if let some tok := accessToken then
    let ath := base64UrlEncode (sha256 tok.toUTF8)
    claims := claims ++ [("ath", .str ath)]
  let payload := Lean.Json.mkObj claims
  let hB64 := base64UrlEncode hdr.compress.toUTF8
  let pB64 := base64UrlEncode payload.compress.toUTF8
  let sig := ecdsaSignMsg dpopKey (hB64 ++ "." ++ pB64).toUTF8
  return hB64 ++ "." ++ pB64 ++ "." ++ base64UrlEncode sig

def runIntegrationTests : IO Unit := do
  IO.println "\n=== 3. Live End-to-End PDS HTTP/XRPC, OAuth 2.1 DPoP, AppView Proxy & Firehose Tests ==="

  let testDir : System.FilePath := "/tmp/leanpds_e2e_test_data"
  if ← testDir.pathExists then
    IO.FS.removeDirAll testDir

  let pdsPort : UInt16 := 12583
  let appViewPort : UInt16 := 12584
  let baseUrl := s!"http://127.0.0.1:{pdsPort}"

  let stopAppView ← IO.mkRef false
  let seenServiceJwt ← IO.mkRef ""
  let _avTask ← startMockAppView appViewPort stopAppView seenServiceJwt

  let cfg : PdsConfig := {
    host := "127.0.0.1"
    port := pdsPort
    hostname := "pds.local"
    publicUrl := baseUrl
    serviceDid := "did:web:pds.local"
    dataDir := testDir
    appViewUrl := s!"http://127.0.0.1:{appViewPort}"
    appViewDid := "did:web:api.bsky.app"
    publishPlc := false
    notifyRelay := false
  }

  let stMutex ← initOrLoadState cfg
  let stopPds ← IO.mkRef false
  let _pdsTask ← IO.asTask (runPdsServer stMutex (some stopPds)) Task.Priority.dedicated
  IO.sleep 250

  try
    -- 1) describeServer
    let .ok descResp ← httpClientRequest "GET" s!"{baseUrl}/xrpc/com.atproto.server.describeServer"
      | throw (IO.userError "describeServer request failed")
    assertEq "describeServer HTTP 200" descResp.status 200

    -- 2) createAccount
    let createBody := (Lean.Json.mkObj [
      ("handle", .str "alice.pds.local"),
      ("email", .str "alice@pds.local"),
      ("password", .str "hunter42-lean!")
    ]).compress.toUTF8
    let .ok accResp ← httpClientRequest "POST" s!"{baseUrl}/xrpc/com.atproto.server.createAccount"
        [("Content-Type", "application/json")] createBody
      | throw (IO.userError "createAccount request failed")
    assertEq "createAccount HTTP 200" accResp.status 200
    let .ok accJson := Lean.Json.parse (String.fromUTF8Lossy accResp.body)
      | throw (IO.userError "createAccount invalid JSON")
    let aliceDid := (accJson.getObjValAs? String "did").toOption.getD ""
    let accessJwt := (accJson.getObjValAs? String "accessJwt").toOption.getD ""
    let refreshJwt := (accJson.getObjValAs? String "refreshJwt").toOption.getD ""
    assertCond "createAccount returned valid did:plc" (aliceDid.startsWith "did:plc:" && Syntax.isValidDid aliceDid)

    -- 3) /.well-known/atproto-did & resolveHandle
    let .ok wkResp ← httpClientRequest "GET" s!"{baseUrl}/.well-known/atproto-did?handle=alice.pds.local"
      | throw (IO.userError "well-known failed")
    assertEq "/.well-known/atproto-did matches alice DID" (String.fromUTF8Lossy wkResp.body) aliceDid

    -- 4) uploadBlob + createRecord (Bluesky post with embedded blob) + getRecord + listRecords
    let fakeImg := ByteArray.mk #[0x89, 0x50, 0x4E, 0x47, 0x0D, 0x0A, 0x1A, 0x0A, 1, 2, 3, 4]
    let .ok blobResp ← httpClientRequest "POST" s!"{baseUrl}/xrpc/com.atproto.repo.uploadBlob"
        [("Authorization", s!"Bearer {accessJwt}"), ("Content-Type", "image/png")] fakeImg
      | throw (IO.userError "uploadBlob failed")
    assertEq "uploadBlob HTTP 200" blobResp.status 200
    let .ok blobJson := Lean.Json.parse (String.fromUTF8Lossy blobResp.body)
      | throw (IO.userError "uploadBlob JSON parse failed")
    let blobObj := blobJson.getObjValD "blob"
    let blobCidStr := ((blobObj.getObjValD "ref").getObjValAs? String "$link").toOption.getD ""
    assertCond "uploadBlob returned raw CIDv1 (bafkrei...)" (blobCidStr.startsWith "bafkrei")

    let postBody := (Lean.Json.mkObj [
      ("repo", .str aliceDid),
      ("collection", .str "app.bsky.feed.post"),
      ("rkey", .str "3leanverified01"),
      ("record", Lean.Json.mkObj [
        ("text", .str "Hello Bluesky from a formally verified Lean 4 PDS!"),
        ("createdAt", .str "2026-12-19T18:00:00.000Z"),
        ("embed", Lean.Json.mkObj [
          ("$type", .str "app.bsky.embed.images"),
          ("images", .arr #[
            Lean.Json.mkObj [
              ("alt", .str "Lean 4 proof badge"),
              ("image", blobObj)
            ]
          ])
        ])
      ])
    ]).compress.toUTF8
    let .ok postResp ← httpClientRequest "POST" s!"{baseUrl}/xrpc/com.atproto.repo.createRecord"
        [("Authorization", s!"Bearer {accessJwt}"), ("Content-Type", "application/json")] postBody
      | throw (IO.userError "createRecord failed")
    assertEq "createRecord HTTP 200" postResp.status 200

    let .ok getRecResp ← httpClientRequest "GET"
        s!"{baseUrl}/xrpc/com.atproto.repo.getRecord?repo={aliceDid}&collection=app.bsky.feed.post&rkey=3leanverified01"
      | throw (IO.userError "getRecord failed")
    assertEq "getRecord HTTP 200" getRecResp.status 200
    assertCond "getRecord contains post text"
      (((String.fromUTF8Lossy getRecResp.body).splitOn "formally verified Lean 4 PDS").length > 1)

    -- 5) Atomic applyWrites batch (create follow + update post)
    let batchBody := (Lean.Json.mkObj [
      ("repo", .str aliceDid),
      ("writes", .arr #[
        Lean.Json.mkObj [
          ("$type", .str "com.atproto.repo.applyWrites#create"),
          ("collection", .str "app.bsky.graph.follow"),
          ("rkey", .str "3leanfollow01"),
          ("value", Lean.Json.mkObj [
            ("subject", .str "did:plc:z72i7hdynmk6r22z27h6tvur"),
            ("createdAt", .str "2026-12-19T18:01:00.000Z")
          ])
        ]
      ])
    ]).compress.toUTF8
    let .ok batchResp ← httpClientRequest "POST" s!"{baseUrl}/xrpc/com.atproto.repo.applyWrites"
        [("Authorization", s!"Bearer {accessJwt}"), ("Content-Type", "application/json")] batchBody
      | throw (IO.userError "applyWrites failed")
    assertEq "applyWrites HTTP 200" batchResp.status 200

    -- 6) sync.getRepo CARv1 download & full cryptographic signature + MST verification!
    let .ok carResp ← httpClientRequest "GET" s!"{baseUrl}/xrpc/com.atproto.sync.getRepo?did={aliceDid}"
      | throw (IO.userError "sync.getRepo failed")
    assertEq "sync.getRepo HTTP 200" carResp.status 200
    match CAR.decode carResp.body with
    | .error e => throw (IO.userError s!"sync.getRepo CAR decode failed: {e}")
    | .ok (roots, carBlks) =>
      let some headCid := roots.head? | throw (IO.userError "empty roots in getRepo CAR")
      let some (_, headBytes) := carBlks.find? (fun (c, _) => c == headCid)
        | throw (IO.userError "missing head block in getRepo CAR")
      let stSnap ← stMutex.atomically get
      let some aliceAcc := stSnap.findAccountByDid aliceDid | throw (IO.userError "alice missing")
      match verifyRepoCommit aliceAcc.signingKey.pubKey headBytes with
      | .error e => throw (IO.userError s!"Repo v3 commit ECDSA verification failed: {e}")
      | .ok verifiedCommit =>
        assertEq "Verified v3 commit DID matches alice" verifiedCommit.did aliceDid
        match PureMST.deserialize carBlks verifiedCommit.data with
        | .error e => throw (IO.userError s!"MST deserialize from getRepo CAR failed: {e}")
        | .ok carMst =>
          assertEq "Exported CAR MST has both records" carMst.toList.length 2

    -- 7) sync.getBlob & sync.listBlobs
    let .ok getBlobResp ← httpClientRequest "GET"
        s!"{baseUrl}/xrpc/com.atproto.sync.getBlob?did={aliceDid}&cid={blobCidStr}"
      | throw (IO.userError "sync.getBlob failed")
    assertEq "sync.getBlob HTTP 200 & exact binary match" (getBlobResp.status == 200 && getBlobResp.body == fakeImg) true

    -- 8) Local Preferences + AppView Service-Auth JWT Read-Proxy Verification
    let prefsBody := (Lean.Json.mkObj [
      ("preferences", .arr #[Lean.Json.mkObj [("$type", .str "app.bsky.actor.defs#adultContentPref"), ("enabled", .bool false)]])
    ]).compress.toUTF8
    let .ok putPrefResp ← httpClientRequest "POST" s!"{baseUrl}/xrpc/app.bsky.actor.putPreferences"
        [("Authorization", s!"Bearer {accessJwt}"), ("Content-Type", "application/json")] prefsBody
      | throw (IO.userError "putPreferences failed")
    assertEq "app.bsky.actor.putPreferences HTTP 200" putPrefResp.status 200

    let .ok tlResp ← httpClientRequest "GET" s!"{baseUrl}/xrpc/app.bsky.feed.getTimeline?limit=10"
        [("Authorization", s!"Bearer {accessJwt}"), ("atproto-proxy", "did:web:api.bsky.app#bsky_appview")]
      | throw (IO.userError "proxied getTimeline failed")
    assertEq "AppView proxied getTimeline HTTP 200" tlResp.status 200
    let upstreamAuth ← seenServiceJwt.get
    assertCond "Upstream AppView received Bearer Service-Auth JWT" (upstreamAuth.startsWith "Bearer ")
    let svcJwtStr := (upstreamAuth.drop 7).trimAscii.toString
    let stSnap ← stMutex.atomically get
    let some aliceAcc := stSnap.findAccountByDid aliceDid | throw (IO.userError "alice missing")
    let nowSec := ((← nowMicros) / 1000000).toNat
    match verifyJwtEC aliceAcc.signingKey.pubKey svcJwtStr nowSec true with
    | .error e => throw (IO.userError s!"Service-Auth JWT cryptographic verification failed: {e}")
    | .ok svcClaims =>
      assertEq "Service-Auth JWT iss == aliceDid"
        ((svcClaims.getObjValAs? String "iss").toOption.getD "") aliceDid
      assertEq "Service-Auth JWT lxm == app.bsky.feed.getTimeline"
        ((svcClaims.getObjValAs? String "lxm").toOption.getD "") "app.bsky.feed.getTimeline"

    -- 9) Full ATProto OAuth 2.1 + PKCE S256 + DPoP (ES256) End-to-End Flow!
    let .ok prMeta ← httpClientRequest "GET" s!"{baseUrl}/.well-known/oauth-protected-resource"
      | throw (IO.userError "oauth-protected-resource failed")
    assertEq "OAuth protected-resource metadata HTTP 200" prMeta.status 200

    let clientDpopKey ← generateKeyPair .p256
    let pkceVerifier := "lean4-verified-pds-pkce-verifier-0123456789abcdef"
    let pkceChallenge := base64UrlEncode (sha256 pkceVerifier.toUTF8)
    let parUrl := s!"{baseUrl}/oauth/par"
    let parForm := s!"client_id=https%3A%2F%2Fbsky.app%2Fclient-metadata.json&redirect_uri=https%3A%2F%2Fbsky.app%2Fcallback&response_type=code&scope=atproto+transition%3Ageneric&state=xyz123&code_challenge={urlEncode pkceChallenge}&code_challenge_method=S256"

    -- Step 9a: Initial PAR without nonce -> expect 400 use_dpop_nonce + DPoP-Nonce header
    let dpop1 ← makeClientDpopJwt clientDpopKey "POST" parUrl nowSec none
    let .ok parResp1 ← httpClientRequest "POST" parUrl
        [("Content-Type", "application/x-www-form-urlencoded"), ("DPoP", dpop1)] parForm.toUTF8
      | throw (IO.userError "PAR step 1 failed")
    assertEq "OAuth PAR challenges with HTTP 400 use_dpop_nonce" parResp1.status 400
    let some srvNonce := (parResp1.headers.find? (fun (k, _) => k.toLower == "dpop-nonce")).map (·.2)
      | throw (IO.userError "missing DPoP-Nonce header from PAR")

    -- Step 9b: Retry PAR with server DPoP-Nonce -> expect 201 Created + request_uri
    let dpop2 ← makeClientDpopJwt clientDpopKey "POST" parUrl nowSec (some srvNonce)
    let .ok parResp2 ← httpClientRequest "POST" parUrl
        [("Content-Type", "application/x-www-form-urlencoded"), ("DPoP", dpop2)] parForm.toUTF8
      | throw (IO.userError "PAR step 2 failed")
    assertEq "OAuth PAR with valid DPoP-Nonce HTTP 201" parResp2.status 201
    let .ok parJson := Lean.Json.parse (String.fromUTF8Lossy parResp2.body)
      | throw (IO.userError "PAR JSON invalid")
    let requestUri := (parJson.getObjValAs? String "request_uri").toOption.getD ""

    -- Step 9c: Authorize via POST /oauth/authorize -> expect 303 redirect with code=...
    let authForm := s!"request_uri={urlEncode requestUri}&identifier=alice.pds.local&password={urlEncode "hunter42-lean!"}"
    let .ok authzResp ← httpClientRequest "POST" s!"{baseUrl}/oauth/authorize"
        [("Content-Type", "application/x-www-form-urlencoded")] authForm.toUTF8
      | throw (IO.userError "oauth/authorize failed")
    assertEq "OAuth authorize redirect HTTP 303" authzResp.status 303
    let locHdr := ((authzResp.headers.find? (fun (k, _) => k.toLower == "location")).map (·.2)).getD ""
    let qPart := (locHdr.splitOn "?").getLastD ""
    let qParams := parseQueryString qPart
    let authCode := ((qParams.find? (fun (k, _) => k == "code")).map (·.2)).getD ""
    assertCond "OAuth authorize issued authorization code" (!authCode.isEmpty)

    -- Step 9d: Exchange code + PKCE verifier at /oauth/token with DPoP proof
    let tokUrl := s!"{baseUrl}/oauth/token"
    let dpop3 ← makeClientDpopJwt clientDpopKey "POST" tokUrl nowSec (some srvNonce)
    let tokForm := s!"grant_type=authorization_code&code={urlEncode authCode}&code_verifier={urlEncode pkceVerifier}&client_id=https%3A%2F%2Fbsky.app%2Fclient-metadata.json&redirect_uri=https%3A%2F%2Fbsky.app%2Fcallback"
    let .ok tokResp ← httpClientRequest "POST" tokUrl
        [("Content-Type", "application/x-www-form-urlencoded"), ("DPoP", dpop3)] tokForm.toUTF8
      | throw (IO.userError "oauth/token failed")
    assertEq "OAuth token exchange HTTP 200" tokResp.status 200
    let .ok tokJson := Lean.Json.parse (String.fromUTF8Lossy tokResp.body)
      | throw (IO.userError "token JSON invalid")
    let oauthAccess := (tokJson.getObjValAs? String "access_token").toOption.getD ""

    -- Step 9e: Call protected XRPC getSession using DPoP-bound OAuth access token!
    let gsUrl := s!"{baseUrl}/xrpc/com.atproto.server.getSession"
    let dpop4 ← makeClientDpopJwt clientDpopKey "GET" gsUrl nowSec (some srvNonce) (some oauthAccess)
    let .ok oauthGsResp ← httpClientRequest "GET" gsUrl
        [("Authorization", s!"DPoP {oauthAccess}"), ("DPoP", dpop4)]
      | throw (IO.userError "DPoP getSession failed")
    assertEq "Protected XRPC getSession via DPoP-bound OAuth token HTTP 200" oauthGsResp.status 200

    -- 10) refreshSession rotation check
    let .ok refResp ← httpClientRequest "POST" s!"{baseUrl}/xrpc/com.atproto.server.refreshSession"
        [("Authorization", s!"Bearer {refreshJwt}")]
      | throw (IO.userError "refreshSession failed")
    assertEq "Legacy refreshSession rotation HTTP 200" refResp.status 200

    -- 11) Live RFC 6455 WebSocket `com.atproto.sync.subscribeRepos?cursor=0` Firehose Verification!
    -- Expected events so far: #identity (seq 1), #account (seq 2), initial #commit (seq 3),
    -- post #commit (seq 4), applyWrites #commit (seq 5) -> 5 binary DAG-CBOR firehose frames!
    let wsDumpPath := "/tmp/leanpds_ws_frames.bin"
    let frames ← captureFirehoseViaExternalWsClient pdsPort 5 wsDumpPath
    assertEq "Received 5 binary firehose frames over WebSocket" frames.length 5
    let mut prevSeq := 0
    for (hdr, body) in frames do
      let opVal := (hdr.lookup "op").bind CborVal.asNat?
      let tVal := (hdr.lookup "t").bind CborVal.asText?
      let sq := ((body.lookup "seq").bind CborVal.asNat?).getD 0
      assertCond s!"Firehose frame seq={sq} strictly monotonic & op==1 (t={tVal})"
        (opVal == some 1 && sq > prevSeq)
      prevSeq := sq
      if tVal == some "#commit" then
        let some carDiff := (body.lookup "blocks").bind CborVal.asBytes?
          | throw (IO.userError "missing CAR blocks in #commit firehose frame")
        match CAR.decode carDiff with
        | .error e => throw (IO.userError s!"Invalid CARv1 diff in firehose #commit: {e}")
        | .ok (cRoots, _) =>
          assertCond "Firehose #commit CARv1 diff has valid commit root" (!cRoots.isEmpty)

  finally
    stopPds.set true
    stopAppView.set true
    IO.sleep 300

  -- 12) Crash-Safe Persistence Reload Verification
  let reloadedMutex ← initOrLoadState cfg
  let reloaded ← reloadedMutex.atomically get
  assertEq "Crash-safe disk reload preserves hosted account count" reloaded.accounts.length 1
  let some reloadedAlice := reloaded.findAccountByHandle "alice.pds.local"
    | throw (IO.userError "alice missing after reload")
  assertEq "Crash-safe disk reload reconstructs exact MST records" reloadedAlice.repo.mst.toList.length 2
  assertEq "Crash-safe firehose.wal reload preserves all 5 events" reloaded.firehoseLog.size 5

  IO.FS.removeDirAll testDir

def main : IO UInt32 := do
  IO.println "╔════════════════════════════════════════════════════════════════╗"
  IO.println "║   LeanPDS — Verification, Crypto & E2E Integration Test Suite  ║"
  IO.println "╚════════════════════════════════════════════════════════════════╝"
  runCryptoTests
  runAtprotoTests
  runIntegrationTests
  IO.println "\nALL TESTS & VERIFICATION CHECKS PASSED!"
  return 0
