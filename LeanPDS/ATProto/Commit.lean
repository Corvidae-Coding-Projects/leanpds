import Lean.Data.Json
import LeanPDS.Crypto.ByteUtils
import LeanPDS.Crypto.Sha256
import LeanPDS.Crypto.Encoding
import LeanPDS.Crypto.EC
import LeanPDS.ATProto.CID
import LeanPDS.ATProto.DagCbor

namespace LeanPDS.ATProto

open LeanPDS.Crypto

/-! ## ATProto Repository v3 Signed Commit Objects -/

structure RepoCommit where
  did     : String
  version : Nat := 3
  data    : CID
  rev     : String
  prev    : Option CID := none
  sig     : ByteArray
  deriving DecidableEq

def encodeUnsignedCommit (did : String) (data : CID) (rev : String) (prev : Option CID := none) : ByteArray :=
  let unsignedVal : CborVal := .map [
    ("did", .text did),
    ("version", .uint 3),
    ("data", .cidLink data),
    ("rev", .text rev),
    ("prev", match prev with | some c => .cidLink c | none => .null)
  ]
  DagCbor.encode unsignedVal

def RepoCommit.toCborVal (c : RepoCommit) : CborVal :=
  .map [
    ("did", .text c.did),
    ("version", .uint c.version.toUInt64),
    ("data", .cidLink c.data),
    ("rev", .text c.rev),
    ("prev", match c.prev with | some p => .cidLink p | none => .null),
    ("sig", .bytes c.sig)
  ]

def RepoCommit.encode (c : RepoCommit) : ByteArray :=
  DagCbor.encode c.toCborVal

/-- Create and cryptographically sign an ATProto v3 repository commit, returning `(commit, commitCid, commitBytes)`. -/
def signRepoCommit
    (signingKey : KeyPair)
    (did : String)
    (mstRootCid : CID)
    (rev : String)
    (prev : Option CID := none) : RepoCommit × CID × ByteArray :=
  let unsignedBytes := encodeUnsignedCommit did mstRootCid rev prev
  let sig64 := ecdsaSignMsg signingKey unsignedBytes
  let commit : RepoCommit := {
    did := did
    version := 3
    data := mstRootCid
    rev := rev
    prev := prev
    sig := sig64
  }
  let cborBytes := commit.encode
  let cid := CID.forDagCbor cborBytes
  (commit, cid, cborBytes)

/-- Decode a v3 `RepoCommit` and verify its low-S ECDSA signature against `pubKey`. -/
def verifyRepoCommit (pubKey : PublicKey) (commitBytes : ByteArray) : Except String RepoCommit := do
  let val ← DagCbor.decode commitBytes false
  let some did := (val.lookup "did").bind CborVal.asText?
    | throw "missing 'did' in repo commit"
  let some ver := (val.lookup "version").bind CborVal.asNat?
    | throw "missing 'version' in repo commit"
  if ver != 3 then
    throw s!"unsupported repo commit version {ver} (expected 3)"
  let some dataCid := (val.lookup "data").bind CborVal.asCid?
    | throw "missing 'data' CID in repo commit"
  let some rev := (val.lookup "rev").bind CborVal.asText?
    | throw "missing 'rev' TID in repo commit"
  let prevCid : Option CID ←
    match val.lookup "prev" with
    | some .null | none => pure none
    | some (.cidLink pc) => pure (some pc)
    | _ => throw "invalid 'prev' field in repo commit"
  let some sigBytes := (val.lookup "sig").bind CborVal.asBytes?
    | throw "missing 'sig' bytes in repo commit"
  let unsignedBytes := encodeUnsignedCommit did dataCid rev prevCid
  if !ecdsaVerifyMsg pubKey unsignedBytes sigBytes true then
    throw "repo commit cryptographic signature verification failed"
  return {
    did := did
    version := ver
    data := dataCid
    rev := rev
    prev := prevCid
    sig := sigBytes
  }

/-! ## `did:plc` Operations & W3C / ATProto DID Documents (`did:plc` & `did:web`) -/

structure SignedPlcOp where
  did        : String
  opCid      : CID
  cborBytes  : ByteArray
  json       : Lean.Json

private def mkPlcUnsignedFields
    (rotationDidKeys : List String)
    (atprotoDidKey : String)
    (handle : String)
    (pdsEndpoint : String)
    (prevCidStr : Option String) : List (String × CborVal) :=
  [
    ("type", .text "plc_operation"),
    ("rotationKeys", .array (rotationDidKeys.map CborVal.text)),
    ("verificationMethods", .map [("atproto", .text atprotoDidKey)]),
    ("alsoKnownAs", .array [.text ("at://" ++ handle)]),
    ("services", .map [
      ("atproto_pds", .map [
        ("type", .text "AtprotoPersonalDataServer"),
        ("endpoint", .text pdsEndpoint)
      ])
    ]),
    ("prev", match prevCidStr with | some s => .text s | none => .null)
  ]

private def mkPlcJson
    (rotationDidKeys : List String)
    (atprotoDidKey : String)
    (handle : String)
    (pdsEndpoint : String)
    (prevCidStr : Option String)
    (sigB64Url : String) : Lean.Json :=
  Lean.Json.mkObj [
    ("type", .str "plc_operation"),
    ("rotationKeys", .arr (rotationDidKeys.map Lean.Json.str).toArray),
    ("verificationMethods", Lean.Json.mkObj [("atproto", .str atprotoDidKey)]),
    ("alsoKnownAs", .arr #[.str ("at://" ++ handle)]),
    ("services", Lean.Json.mkObj [
      ("atproto_pds", Lean.Json.mkObj [
        ("type", .str "AtprotoPersonalDataServer"),
        ("endpoint", .str pdsEndpoint)
      ])
    ]),
    ("prev", match prevCidStr with | some s => .str s | none => .null),
    ("sig", .str sigB64Url)
  ]

/-- Create and sign a `did:plc` genesis operation, deterministically deriving `did:plc:<24-base32>`. -/
def createPlcGenesisOp
    (rotationKey : KeyPair)
    (signingKey : KeyPair)
    (handle : String)
    (pdsEndpoint : String) : SignedPlcOp :=
  let rotDidKey := rotationKey.pubKey.toDidKey
  let sigDidKey := signingKey.pubKey.toDidKey
  let unsignedFields := mkPlcUnsignedFields [rotDidKey] sigDidKey handle pdsEndpoint none
  let unsignedBytes := DagCbor.encode (.map unsignedFields)
  let sig64 := ecdsaSignMsg rotationKey unsignedBytes
  let sigStr := base64UrlEncode sig64
  let signedCborVal : CborVal := .map (("sig", .text sigStr) :: unsignedFields)
  let signedBytes := DagCbor.encode signedCborVal
  let opCid := CID.forDagCbor signedBytes
  let b32Hash := base32LowerEncode (sha256 signedBytes)
  let plcSuffix := (b32Hash.take 24).toString
  let did := "did:plc:" ++ plcSuffix
  let json := mkPlcJson [rotDidKey] sigDidKey handle pdsEndpoint none sigStr
  { did := did, opCid := opCid, cborBytes := signedBytes, json := json }

/-- Create and sign a `did:plc` update operation (e.g., handle change or key rotation) chained to `prevOpCid`. -/
def createPlcUpdateOp
    (did : String)
    (rotationKey : KeyPair)
    (signingKey : KeyPair)
    (handle : String)
    (pdsEndpoint : String)
    (prevOpCid : CID) : SignedPlcOp :=
  let rotDidKey := rotationKey.pubKey.toDidKey
  let sigDidKey := signingKey.pubKey.toDidKey
  let prevStr := some prevOpCid.toString
  let unsignedFields := mkPlcUnsignedFields [rotDidKey] sigDidKey handle pdsEndpoint prevStr
  let unsignedBytes := DagCbor.encode (.map unsignedFields)
  let sig64 := ecdsaSignMsg rotationKey unsignedBytes
  let sigStr := base64UrlEncode sig64
  let signedCborVal : CborVal := .map (("sig", .text sigStr) :: unsignedFields)
  let signedBytes := DagCbor.encode signedCborVal
  let opCid := CID.forDagCbor signedBytes
  let json := mkPlcJson [rotDidKey] sigDidKey handle pdsEndpoint prevStr sigStr
  { did := did, opCid := opCid, cborBytes := signedBytes, json := json }

/-- Build an ATProto-compliant W3C DID Document (for both `did:plc` resolution cache and `did:web` `/.well-known/did.json`). -/
def buildDidDocument
    (did : String)
    (handle : String)
    (pdsEndpoint : String)
    (signingPubKey : PublicKey) : Lean.Json :=
  let multikeyCtx :=
    match signingPubKey.curve with
    | .secp256k1 => "https://w3id.org/security/suites/secp256k1-2019/v1"
    | .p256      => "https://w3id.org/security/multikey/v1"
  Lean.Json.mkObj [
    ("@context", .arr #[
      .str "https://www.w3.org/ns/did/v1",
      .str "https://w3id.org/security/multikey/v1",
      .str multikeyCtx
    ]),
    ("id", .str did),
    ("alsoKnownAs", .arr #[.str ("at://" ++ handle)]),
    ("verificationMethod", .arr #[
      Lean.Json.mkObj [
        ("id", .str (did ++ "#atproto")),
        ("type", .str "Multikey"),
        ("controller", .str did),
        ("publicKeyMultibase", .str signingPubKey.toMultibase)
      ]
    ]),
    ("service", .arr #[
      Lean.Json.mkObj [
        ("id", .str "#atproto_pds"),
        ("type", .str "AtprotoPersonalDataServer"),
        ("serviceEndpoint", .str pdsEndpoint)
      ]
    ])
  ]

/-- Sign a custom user-specified `plc_operation` (used by `com.atproto.identity.signPlcOperation`
    for outgoing account migrations, rotation key updates, and custom DID credentials). -/
def signCustomPlcOperation
    (did : String)
    (rotationKey : KeyPair)
    (rotationKeysJson : Lean.Json)
    (alsoKnownAsJson : Lean.Json)
    (verificationMethodsJson : Lean.Json)
    (servicesJson : Lean.Json)
    (prevOpCid : Option CID) : Except String SignedPlcOp := do
  let prevJson : Lean.Json := match prevOpCid with
    | some c => .str c.toString
    | none   => .null
  let unsignedJson := Lean.Json.mkObj [
    ("type", .str "plc_operation"),
    ("rotationKeys", rotationKeysJson),
    ("verificationMethods", verificationMethodsJson),
    ("alsoKnownAs", alsoKnownAsJson),
    ("services", servicesJson),
    ("prev", prevJson)
  ]
  let unsignedCbor ← CborVal.fromJson unsignedJson
  let unsignedBytes := DagCbor.encode unsignedCbor
  let sig64 := ecdsaSignMsg rotationKey unsignedBytes
  let sigStr := base64UrlEncode sig64
  let signedJson := Lean.Json.mkObj [
    ("type", .str "plc_operation"),
    ("rotationKeys", rotationKeysJson),
    ("verificationMethods", verificationMethodsJson),
    ("alsoKnownAs", alsoKnownAsJson),
    ("services", servicesJson),
    ("prev", prevJson),
    ("sig", .str sigStr)
  ]
  let signedCbor ← CborVal.fromJson signedJson
  let signedBytes := DagCbor.encode signedCbor
  let opCid := CID.forDagCbor signedBytes
  return { did := did, opCid := opCid, cborBytes := signedBytes, json := signedJson }

end LeanPDS.ATProto
