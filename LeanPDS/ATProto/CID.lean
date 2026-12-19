import LeanPDS.Crypto.ByteUtils
import LeanPDS.Crypto.Sha256
import LeanPDS.Crypto.Encoding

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

/-- Decode a 36-byte binary CIDv1 from `ByteArray` at `off`, returning `(cid, nextOffset)`. -/
def CID.decodeAt (ba : ByteArray) (off : Nat := 0) : Option (CID × Nat) := do
  if off + 36 > ba.size then none
  if ba.get! off != 0x01 then none
  let codec ← CidCodec.fromByte (ba.get! (off + 1))
  if ba.get! (off + 2) != 0x12 then none
  if ba.get! (off + 3) != 0x20 then none
  let digest := ba.extract (off + 4) (off + 36)
  some (⟨codec, digest⟩, off + 36)

def CID.fromBytes (ba : ByteArray) : Option CID := do
  let (c, next) ← CID.decodeAt ba 0
  if next != ba.size then none
  some c

/-- DAG-CBOR Tag 42 payload bytes (`0x00` multibase identity prefix + 36-byte binary CID). -/
def CID.toTag42Bytes (c : CID) : ByteArray :=
  ByteArray.mk #[0x00] ++ c.toBytes

def CID.fromTag42Bytes (ba : ByteArray) : Option CID := do
  if ba.size != 37 || ba.get! 0 != 0x00 then none
  CID.fromBytes (ba.extract 1 37)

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
