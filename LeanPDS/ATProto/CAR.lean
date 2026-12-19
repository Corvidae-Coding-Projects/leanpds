import LeanPDS.ATProto.Varint
import LeanPDS.ATProto.CID
import LeanPDS.ATProto.DagCbor

namespace LeanPDS.ATProto.CAR

/-- Encode a CAR v1 archive (`{ version: 1, roots: [...] }` header followed by `[varint(len) || cid || block]` sections). -/
def encode (roots : List CID) (blocks : List (CID × ByteArray)) : ByteArray := Id.run do
  let hdrVal : CborVal := .map [
    ("roots", .array (roots.map CborVal.cidLink)),
    ("version", .uint 1)
  ]
  let hdrBytes := DagCbor.encode hdrVal
  let mut out := Varint.encode hdrBytes.size ++ hdrBytes
  for (cid, blk) in blocks do
    let cidBytes := cid.toBytes
    let sectionLen := cidBytes.size + blk.size
    out := out ++ Varint.encode sectionLen ++ cidBytes ++ blk
  return out

/-- Decode and cryptographically verify a CAR v1 archive, returning `(roots, blocks)`. -/
def decode (carBytes : ByteArray) : Except String (List CID × List (CID × ByteArray)) := do
  let some (hdrLen, off1) := Varint.decodeAt carBytes 0
    | throw "invalid CARv1 header length varint"
  if off1 + hdrLen > carBytes.size then
    throw "CARv1 header truncated"
  let hdrBytes := carBytes.extract off1 (off1 + hdrLen)
  let hdrVal ← DagCbor.decode hdrBytes false
  let some ver := (hdrVal.lookup "version").bind CborVal.asNat?
    | throw "missing version in CARv1 header"
  if ver != 1 then
    throw s!"unsupported CAR version {ver} (expected 1)"
  let roots : List CID ←
    match (hdrVal.lookup "roots").bind CborVal.asArray? with
    | some arr =>
      arr.mapM fun item =>
        match item.asCid? with
        | some c => pure c
        | none => throw "non-CID element in CARv1 roots"
    | none => pure []

  let mut cur := off1 + hdrLen
  let mut blocks : Array (CID × ByteArray) := #[]
  while cur < carBytes.size do
    let some (secLen, secStart) := Varint.decodeAt carBytes cur
      | throw s!"invalid CARv1 block varint at offset {cur}"
    if secStart + secLen > carBytes.size then
      throw "CARv1 block section truncated"
    if secLen < 36 then
      throw "CARv1 block section too short for CIDv1"
    let some (cid, blkStart) := CID.decodeAt carBytes secStart
      | throw s!"unsupported or malformed CID in CARv1 at offset {secStart}"
    let blkEnd := secStart + secLen
    let blk := carBytes.extract blkStart blkEnd
    if !cid.verifyBlock blk then
      throw s!"CARv1 block hash mismatch for CID {cid}"
    blocks := blocks.push (cid, blk)
    cur := blkEnd

  return (roots, blocks.toList)

end LeanPDS.ATProto.CAR
