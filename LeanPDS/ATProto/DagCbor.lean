import Lean.Data.Json
import LeanPDS.Crypto.ByteUtils
import LeanPDS.Crypto.Encoding
import LeanPDS.ATProto.CID

namespace LeanPDS.ATProto

open LeanPDS.Crypto

/-- IPLD DAG-CBOR Abstract Syntax Tree. -/
inductive CborVal where
  | uint    (n : UInt64)
  | nint    (n : UInt64) -- represents -1 - n
  | bytes   (b : ByteArray)
  | text    (s : String)
  | array   (xs : List CborVal)
  | map     (kvs : List (String × CborVal))
  | bool    (b : Bool)
  | null
  | cidLink (c : CID)    -- Tag 42
  deriving Inhabited

def CborVal.beq : CborVal → CborVal → Bool
  | .uint a, .uint b => a == b
  | .nint a, .nint b => a == b
  | .bytes a, .bytes b => a == b
  | .text a, .text b => a == b
  | .bool a, .bool b => a == b
  | .null, .null => true
  | .cidLink a, .cidLink b => a == b
  | .array xs, .array ys => beqList xs ys
  | .map xs, .map ys => beqMap xs ys
  | _, _ => false
where
  beqList : List CborVal → List CborVal → Bool
    | [], [] => true
    | x :: xs, y :: ys => CborVal.beq x y && beqList xs ys
    | _, _ => false
  beqMap : List (String × CborVal) → List (String × CborVal) → Bool
    | [], [] => true
    | (kx, vx) :: xs, (ky, vy) :: ys => kx == ky && CborVal.beq vx vy && beqMap xs ys
    | _, _ => false

instance : BEq CborVal := ⟨CborVal.beq⟩

/-! ## Canonical DAG-CBOR Map Key Ordering (RFC 8949 §4.2.1 / IPLD DAG-CBOR)
    Keys are ordered by UTF-8 byte length first, then lexicographically by UTF-8 bytes. -/

def bytesLexLt : List UInt8 → List UInt8 → Bool
  | [], [] => false
  | [], _ :: _ => true
  | _ :: _, [] => false
  | x :: xs, y :: ys =>
    if x < y then true
    else if y < x then false
    else bytesLexLt xs ys

def dagCborKeyLt (a b : String) : Bool :=
  let ba := a.toUTF8.data.toList
  let bb := b.toUTF8.data.toList
  if ba.length < bb.length then true
  else if bb.length < ba.length then false
  else bytesLexLt ba bb

/-- Insert `(k, v)` into a canonically sorted association list, replacing any existing entry with key `k`. -/
def insertCanonicalEntry (k : String) (v : CborVal) : List (String × CborVal) → List (String × CborVal)
  | [] => [(k, v)]
  | (k', v') :: rest =>
    if dagCborKeyLt k k' then
      (k, v) :: (k', v') :: rest
    else if k == k' then
      (k, v) :: rest
    else
      (k', v') :: insertCanonicalEntry k v rest

def sortCanonicalMap (kvs : List (String × CborVal)) : List (String × CborVal) :=
  kvs.foldl (fun acc (k, v) => insertCanonicalEntry k v acc) []

/-- Recursively canonicalize a `CborVal` so all maps at every depth have strictly sorted, unique keys. -/
def canonicalize : CborVal → CborVal
  | .uint n => .uint n
  | .nint n => .nint n
  | .bytes b => .bytes b
  | .text s => .text s
  | .bool b => .bool b
  | .null => .null
  | .cidLink c => .cidLink c
  | .array xs => .array (encodeListCanon xs)
  | .map kvs => .map (encodeMapCanon kvs)
where
  encodeListCanon : List CborVal → List CborVal
    | [] => []
    | x :: xs => canonicalize x :: encodeListCanon xs
  encodeMapCanon : List (String × CborVal) → List (String × CborVal)
    | [] => []
    | (k, v) :: rest => insertCanonicalEntry k (canonicalize v) (encodeMapCanon rest)

/-! ## Canonical DAG-CBOR Binary Encoder -/

def encodeHead (major : UInt8) (arg : UInt64) : ByteArray :=
  let m := major <<< 5
  if arg < 24 then
    ByteArray.mk #[m ||| arg.toUInt8]
  else if arg <= 0xff then
    ByteArray.mk #[m ||| 24, arg.toUInt8]
  else if arg <= 0xffff then
    pushU16BE (ByteArray.mk #[m ||| 25]) arg.toUInt16
  else if arg <= 0xffffffff then
    pushU32BE (ByteArray.mk #[m ||| 26]) arg.toUInt32
  else
    pushU64BE (ByteArray.mk #[m ||| 27]) arg

/-- Encode a `CborVal` into canonical DAG-CBOR bytes (canonicalizing map key order automatically). -/
def encodeRaw : CborVal → ByteArray
  | .uint n => encodeHead 0 n
  | .nint n => encodeHead 1 n
  | .bytes b => encodeHead 2 b.size.toUInt64 ++ b
  | .text s =>
    let utf8 := s.toUTF8
    encodeHead 3 utf8.size.toUInt64 ++ utf8
  | .array xs =>
    encodeHead 4 xs.length.toUInt64 ++ encodeArrayItems xs
  | .map kvs =>
    encodeHead 5 kvs.length.toUInt64 ++ encodeMapItems kvs
  | .bool false => ByteArray.mk #[0xf4]
  | .bool true  => ByteArray.mk #[0xf5]
  | .null       => ByteArray.mk #[0xf6]
  | .cidLink c  =>
    let tagPayload := c.toTag42Bytes
    ByteArray.mk #[0xd8, 0x2a] ++ encodeHead 2 tagPayload.size.toUInt64 ++ tagPayload
where
  encodeArrayItems : List CborVal → ByteArray
    | [] => ByteArray.empty
    | x :: xs => encodeRaw x ++ encodeArrayItems xs
  encodeMapItems : List (String × CborVal) → ByteArray
    | [] => ByteArray.empty
    | (k, v) :: rest =>
      let kb := k.toUTF8
      encodeHead 3 kb.size.toUInt64 ++ kb ++ encodeRaw v ++ encodeMapItems rest

def DagCbor.encode (v : CborVal) : ByteArray :=
  encodeRaw (canonicalize v)

/-! ## Strict DAG-CBOR Binary Decoder -/

private def decodeHead (ba : ByteArray) (off : Nat) : Except String (UInt8 × UInt64 × Nat) := do
  if off >= ba.size then
    throw "unexpected EOF reading CBOR header"
  let initial := ba.get! off
  let major := initial >>> 5
  let ai := initial &&& 0x1f
  if ai < 24 then
    return (major, ai.toUInt64, off + 1)
  else if ai == 24 then
    if off + 2 > ba.size then throw "unexpected EOF in 1-byte CBOR arg"
    let v := (ba.get! (off + 1)).toUInt64
    if v < 24 then throw "non-canonical 1-byte CBOR integer width"
    return (major, v, off + 2)
  else if ai == 25 then
    if off + 3 > ba.size then throw "unexpected EOF in 2-byte CBOR arg"
    let v := (readU16BE ba (off + 1)).toUInt64
    if v <= 0xff then throw "non-canonical 2-byte CBOR integer width"
    return (major, v, off + 3)
  else if ai == 26 then
    if off + 5 > ba.size then throw "unexpected EOF in 4-byte CBOR arg"
    let v := (readU32BE ba (off + 1)).toUInt64
    if v <= 0xffff then throw "non-canonical 4-byte CBOR integer width"
    return (major, v, off + 5)
  else if ai == 27 then
    if off + 9 > ba.size then throw "unexpected EOF in 8-byte CBOR arg"
    let v := readU64BE ba (off + 1)
    if v <= 0xffffffff then throw "non-canonical 8-byte CBOR integer width"
    return (major, v, off + 9)
  else if ai == 31 then
    throw "indefinite-length items are forbidden in DAG-CBOR"
  else
    throw s!"invalid CBOR additional info {ai}"

private def decodeFuel (fuel : Nat) (ba : ByteArray) (off : Nat) (strictKeyOrder : Bool) :
    Except String (CborVal × Nat) := do
  match fuel with
  | 0 => throw "CBOR nesting/length fuel exhausted"
  | fuel' + 1 =>
    let (major, arg, pos) ← decodeHead ba off
    match major with
    | 0 => return (.uint arg, pos)
    | 1 => return (.nint arg, pos)
    | 2 =>
      let len := arg.toNat
      if pos + len > ba.size then throw "unexpected EOF in CBOR byte string"
      return (.bytes (ba.extract pos (pos + len)), pos + len)
    | 3 =>
      let len := arg.toNat
      if pos + len > ba.size then throw "unexpected EOF in CBOR text string"
      let raw := ba.extract pos (pos + len)
      let some s := String.fromUTF8? raw | throw "invalid UTF-8 in CBOR text string"
      return (.text s, pos + len)
    | 4 =>
      let count := arg.toNat
      if count > ba.size - pos then throw "CBOR array length exceeds remaining bytes"
      let mut cur := pos
      let mut acc : Array CborVal := Array.mkEmpty count
      for _ in [0:count] do
        let (item, next) ← decodeFuel fuel' ba cur strictKeyOrder
        acc := acc.push item
        cur := next
      return (.array acc.toList, cur)
    | 5 =>
      let count := arg.toNat
      if count > ba.size - pos then throw "CBOR map length exceeds remaining bytes"
      let mut cur := pos
      let mut acc : Array (String × CborVal) := Array.mkEmpty count
      let mut prevKey : Option String := none
      for _ in [0:count] do
        let (kMajor, kArg, kPos) ← decodeHead ba cur
        if kMajor != 3 then throw "DAG-CBOR map keys must be UTF-8 text strings (major type 3)"
        let kLen := kArg.toNat
        if kPos + kLen > ba.size then throw "unexpected EOF in CBOR map key"
        let some key := String.fromUTF8? (ba.extract kPos (kPos + kLen))
          | throw "invalid UTF-8 in CBOR map key"
        if strictKeyOrder then
          if let some pk := prevKey then
            if !dagCborKeyLt pk key then
              throw s!"non-canonical or duplicate DAG-CBOR map key order: '{pk}' before '{key}'"
        prevKey := some key
        let (val, next) ← decodeFuel fuel' ba (kPos + kLen) strictKeyOrder
        acc := acc.push (key, val)
        cur := next
      return (.map acc.toList, cur)
    | 6 =>
      if arg != 42 then
        throw s!"unsupported CBOR tag {arg} in DAG-CBOR (only tag 42 allowed)"
      let (bMajor, bArg, bPos) ← decodeHead ba pos
      if bMajor != 2 then throw "CBOR tag 42 must wrap a byte string"
      let bLen := bArg.toNat
      if bPos + bLen > ba.size then throw "unexpected EOF in tag 42 CID bytes"
      let rawCid := ba.extract bPos (bPos + bLen)
      let some cid := CID.fromTag42Bytes rawCid
        | throw "invalid CIDv1 inside DAG-CBOR tag 42"
      return (.cidLink cid, bPos + bLen)
    | 7 =>
      if arg == 20 then return (.bool false, pos)
      else if arg == 21 then return (.bool true, pos)
      else if arg == 22 then return (.null, pos)
      else throw s!"unsupported CBOR simple/float value (ai={arg}) in ATProto data model"
    | _ => throw "unreachable CBOR major type"

/-- Decode a single DAG-CBOR item starting at `off`, returning `(val, nextOffset)`.
    Essential for ATProto firehose frames (`header || body` concatenated DAG-CBOR). -/
def DagCbor.decodeOne (ba : ByteArray) (off : Nat := 0) (strictKeyOrder : Bool := true) :
    Except String (CborVal × Nat) :=
  decodeFuel (ba.size - off + 1) ba off strictKeyOrder

/-- Decode an entire `ByteArray` containing exactly one DAG-CBOR item. -/
def DagCbor.decode (ba : ByteArray) (strictKeyOrder : Bool := true) : Except String CborVal := do
  let (v, next) ← DagCbor.decodeOne ba 0 strictKeyOrder
  if next != ba.size then
    throw s!"trailing bytes after DAG-CBOR item ({ba.size - next} extra bytes)"
  return v

/-! ## Helpers for Inspecting `CborVal` Maps -/

def CborVal.lookup (v : CborVal) (key : String) : Option CborVal :=
  match v with
  | .map kvs => (kvs.find? (fun (k, _) => k == key)).map (·.2)
  | _ => none

def CborVal.asText? : CborVal → Option String
  | .text s => some s
  | _ => none

def CborVal.asNat? : CborVal → Option Nat
  | .uint n => some n.toNat
  | _ => none

def CborVal.asBytes? : CborVal → Option ByteArray
  | .bytes b => some b
  | _ => none

def CborVal.asCid? : CborVal → Option CID
  | .cidLink c => some c
  | _ => none

def CborVal.asArray? : CborVal → Option (List CborVal)
  | .array xs => some xs
  | _ => none

/-! ## ATProto Lexicon JSON (`Lean.Json`) <-> `CborVal` Bridge -/

partial def CborVal.fromJson (j : Lean.Json) : Except String CborVal := do
  match j with
  | .null => return .null
  | .bool b => return .bool b
  | .str s => return .text s
  | .num num =>
    let scale : Int := Int.ofNat (10 ^ num.exponent)
    if num.mantissa % scale != 0 then
      throw "floating-point numbers are not permitted in ATProto DAG-CBOR records"
    let iv := num.mantissa / scale
    if iv >= 0 then
      let n := iv.toNat
      if n >= (1 <<< 64) then throw "integer overflow (> uint64) in ATProto record"
      return .uint (UInt64.ofNat n)
    else
      let negIdx := (-iv - 1).toNat
      if negIdx >= (1 <<< 64) then throw "negative integer overflow in ATProto record"
      return .nint (UInt64.ofNat negIdx)
  | .arr xs =>
    let mut out : Array CborVal := Array.mkEmpty xs.size
    for item in xs do
      out := out.push (← CborVal.fromJson item)
    return .array out.toList
  | .obj kvs =>
    let pairs := kvs.toList
    match pairs with
    | [("$link", .str cidStr)] =>
      let some cid := CID.fromString cidStr
        | throw s!"invalid CID in $link: '{cidStr}'"
      return .cidLink cid
    | [("$bytes", .str b64Str)] =>
      let some raw := base64DecodeAny b64Str
        | throw "invalid base64 in $bytes"
      return .bytes raw
    | _ =>
      let mut out : List (String × CborVal) := []
      for (k, v) in pairs do
        let cv ← CborVal.fromJson v
        out := insertCanonicalEntry k cv out
      return .map out

partial def CborVal.toJson : CborVal → Lean.Json
  | .null => .null
  | .bool b => .bool b
  | .text s => .str s
  | .uint n => .num (Lean.JsonNumber.fromNat n.toNat)
  | .nint n => .num ⟨-(Int.ofNat n.toNat + 1), 0⟩
  | .bytes b =>
    let unpadded := ((base64Encode b).splitOn "=").headD ""
    Lean.Json.mkObj [("$bytes", .str unpadded)]
  | .cidLink c =>
    Lean.Json.mkObj [("$link", .str c.toString)]
  | .array xs =>
    .arr (xs.map CborVal.toJson).toArray
  | .map kvs =>
    Lean.Json.mkObj (kvs.map fun (k, v) => (k, v.toJson))

/-- Extract all referenced blob CIDs (`CidCodec.raw`, or `"$type": "blob"` `ref` CIDs) inside a record. -/
partial def CborVal.extractBlobCids (v : CborVal) : List CID :=
  let raw := go v
  raw.eraseDups
where
  go : CborVal → List CID
    | .cidLink c => if c.codec == .raw then [c] else []
    | .array xs => xs.flatMap go
    | .map kvs =>
      let isTypedBlob := (kvs.find? (fun (k, _) => k == "$type")).bind (fun (_, tv) => tv.asText?) == some "blob"
      let direct :=
        if isTypedBlob then
          match (kvs.find? (fun (k, _) => k == "ref")).bind (fun (_, rv) => rv.asCid?) with
          | some bc => [bc]
          | none => []
        else []
      direct ++ kvs.flatMap (fun (_, child) => go child)
    | _ => []

end LeanPDS.ATProto
