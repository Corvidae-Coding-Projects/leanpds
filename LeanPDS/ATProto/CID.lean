import LeanPDS.Crypto.ByteUtils
import LeanPDS.Crypto.Sha256
import LeanPDS.Crypto.Encoding
import LeanPDS.ATProto.Varint

namespace LeanPDS.ATProto

open LeanPDS.Crypto

/-- ATProto blessed CIDv1 codecs:
    - `dagCbor` (`0x71`) for commits, MST nodes, and records
    - `raw` (`0x55`) for media blobs -/
inductive CidCodec where
  | dagCbor
  | raw
  deriving DecidableEq, Repr, Inhabited

def CidCodec.toByte : CidCodec → UInt8
  | .dagCbor => 0x71
  | .raw     => 0x55

def CidCodec.fromByte : UInt8 → Option CidCodec
  | 0x71 => some .dagCbor
  | 0x55 => some .raw
  | _    => none

/-- ATProto CIDv1 (`version = 1`, `sha2-256` multihash `0x12`, 32-byte digest `0x20`). -/
structure CID where
  codec : CidCodec
  hash  : ByteArray
  deriving DecidableEq, Inhabited

def CID.WellFormed (c : CID) : Prop :=
  c.hash.size = 32

/-- Encode CIDv1 to its 36-byte binary representation: `[0x01, codec, 0x12, 0x20] ++ hash32`. -/
def CID.toBytes (c : CID) : ByteArray :=
  ByteArray.mk #[0x01, c.codec.toByte, 0x12, 0x20] ++ c.hash

/-- List-level binary encoding (convenient for formal proofs). -/
def CID.toByteList (codec : CidCodec) (digest32 : List UInt8) : List UInt8 :=
  0x01 :: codec.toByte :: 0x12 :: 0x20 :: digest32

def CID.fromByteList (bs : List UInt8) : Option (CidCodec × List UInt8) :=
  match bs with
  | 0x01 :: cb :: 0x12 :: 0x20 :: rest =>
    if rest.length == 32 then
      match CidCodec.fromByte cb with
      | some c => some (c, rest)
      | none => none
    else none
  | _ => none

/-- Decode a 36-byte binary CIDv1 from `ByteArray` at `off`, returning `(cid, nextOffset)`.
    Directly executes the formally verified `CID.fromByteList` on a 36-byte window. -/
def CID.decodeAt (ba : ByteArray) (off : Nat := 0) : Option (CID × Nat) :=
  match CID.fromByteList (Varint.sliceToList ba off 36) with
  | some (codec, digest) => some (⟨codec, ByteArray.mk digest.toArray⟩, off + 36)
  | none => none

def CID.fromBytes (ba : ByteArray) : Option CID :=
  if ba.size != 36 then none
  else (CID.decodeAt ba 0).map (·.1)

/-- DAG-CBOR Tag 42 payload bytes (`0x00` multibase identity prefix + 36-byte binary CID). -/
def CID.toTag42Bytes (c : CID) : ByteArray :=
  ByteArray.mk #[0x00] ++ c.toBytes

def CID.fromTag42Bytes (ba : ByteArray) : Option CID :=
  if ba.size != 37 then none
  else
    match Varint.sliceToList ba 0 1 with
    | [0x00] => (CID.decodeAt ba 1).map (·.1)
    | _ => none

/-- Canonical lowercase Base32 multibase string (`bafyrei...` or `bafkrei...`). -/
def CID.toString (c : CID) : String :=
  "b" ++ base32LowerEncode c.toBytes

instance : ToString CID where
  toString := CID.toString

instance : Repr CID where
  reprPrec c _ := Std.Format.text s!"CID({c.toString})"

def CID.fromString (s : String) : Option CID := do
  if !s.startsWith "b" then none
  let raw ← base32LowerDecode (s.drop 1).toString
  CID.fromBytes raw

def CID.forDagCbor (cborBytes : ByteArray) : CID :=
  ⟨.dagCbor, sha256 cborBytes⟩

def CID.forRawBlob (blobBytes : ByteArray) : CID :=
  ⟨.raw, sha256 blobBytes⟩

def CID.verifyBlock (c : CID) (blockBytes : ByteArray) : Bool :=
  c.hash.size == 32 && ctEq c.hash (sha256 blockBytes)

end LeanPDS.ATProto
