import LeanPDS.Crypto.ByteUtils

namespace LeanPDS.Crypto

/-! ## RFC 4648 Lowercase Base32 (no padding) — CIDv1 `b...` & `did:plc:...` -/

private def base32LowerChars : Array Char :=
  "abcdefghijklmnopqrstuvwxyz234567".toList.toArray

private def base32LowerIdx (c : Char) : Option Nat :=
  if 'a' ≤ c && c ≤ 'z' then some (c.toNat - 'a'.toNat)
  else if '2' ≤ c && c ≤ '7' then some (26 + (c.toNat - '2'.toNat))
  else if 'A' ≤ c && c ≤ 'Z' then some (c.toNat - 'A'.toNat)
  else none

def base32LowerEncode (ba : ByteArray) : String := Id.run do
  if ba.isEmpty then return ""
  let mut chars : Array Char := Array.mkEmpty ((ba.size * 8 + 4) / 5)
  let mut buffer : Nat := 0
  let mut bitsLeft : Nat := 0
  for i in [0:ba.size] do
    buffer := (buffer <<< 8) ||| (ba.get! i).toNat
    bitsLeft := bitsLeft + 8
    while bitsLeft >= 5 do
      bitsLeft := bitsLeft - 5
      let idx := (buffer >>> bitsLeft) &&& 0x1f
      chars := chars.push base32LowerChars[idx]!
  if bitsLeft > 0 then
    let idx := (buffer <<< (5 - bitsLeft)) &&& 0x1f
    chars := chars.push base32LowerChars[idx]!
  return String.ofList chars.toList

def base32LowerDecode (s : String) : Option ByteArray := do
  let clean := s.toList.filter (· != '=')
  let mut buffer : Nat := 0
  let mut bitsLeft : Nat := 0
  let mut out := ByteArray.emptyWithCapacity ((clean.length * 5) / 8)
  for c in clean do
    let v ← base32LowerIdx c
    buffer := (buffer <<< 5) ||| v
    bitsLeft := bitsLeft + 5
    if bitsLeft >= 8 then
      bitsLeft := bitsLeft - 8
      let b := UInt8.ofNat ((buffer >>> bitsLeft) &&& 0xff)
      out := out.push b
  some out

/-! ## ATProto Base32-Sortable (`234567abcdefghijklmnopqrstuvwxyz`) — TIDs -/

def base32SortDigitChar (d : Nat) : Char :=
  if d < 6 then
    Char.ofNat (50 + d)
  else
    Char.ofNat (97 + ((d - 6) % 26))

def base32SortCharIdx (c : Char) : Option Nat :=
  if '2' ≤ c && c ≤ '7' then some (c.toNat - '2'.toNat)
  else if 'a' ≤ c && c ≤ 'z' then some (6 + (c.toNat - 'a'.toNat))
  else none

/-- Encode `n` into `k` big-endian Base32-sortable characters (lowest `5 * k` bits). -/
def base32SortEncodeChars : Nat → Nat → List Char
  | 0, _ => []
  | k + 1, n =>
    base32SortDigitChar ((n / (32 ^ k)) % 32) :: base32SortEncodeChars k (n % (32 ^ k))

/-- Decode a big-endian list of Base32-sortable characters with accumulator `acc`. -/
def base32SortDecodeChars (acc : Nat) : List Char → Option Nat
  | [] => some acc
  | c :: cs =>
    match base32SortCharIdx c with
    | none => none
    | some d => base32SortDecodeChars (acc * 32 + d) cs

def base32SortEncodeU64 (v : UInt64) : String :=
  String.ofList (base32SortEncodeChars 13 v.toNat)

def base32SortDecodeU64 (s : String) : Option UInt64 :=
  let cs := s.toList
  if cs.length != 13 then none
  else
    match base32SortDecodeChars 0 cs with
    | none => none
    | some val =>
      if val < (1 <<< 63) then some (UInt64.ofNat val)
      else none

/-! ## Base58btc (`123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz`) -/

private def base58Chars : Array Char :=
  "123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz".toList.toArray

private def base58CharIdx (c : Char) : Option Nat := Id.run do
  for i in [0:58] do
    if base58Chars[i]! == c then
      return some i
  return none

def base58Encode (ba : ByteArray) : String := Id.run do
  let mut leadingZeros := 0
  while leadingZeros < ba.size && ba.get! leadingZeros == 0 do
    leadingZeros := leadingZeros + 1
  let mut n := bytesToNatBE ba
  let mut revDigits : List Char := []
  while n > 0 do
    let rem := n % 58
    n := n / 58
    revDigits := base58Chars[rem]! :: revDigits
  let prefixOnes := List.replicate leadingZeros '1'
  return String.ofList (prefixOnes ++ revDigits)

def base58Decode (s : String) : Option ByteArray := do
  let cs := s.toList
  let leadingOnes := (cs.takeWhile (· == '1')).length
  let mut acc : Nat := 0
  for c in cs do
    let d ← base58CharIdx c
    acc := acc * 58 + d
  let body := natToBytesBEMin acc
  let mut out := ByteArray.emptyWithCapacity (leadingOnes + body.size)
  for _ in [0:leadingOnes] do
    out := out.push 0
  some (out ++ body)

/-! ## Base64 & Base64url (RFC 4648) -/

private def b64StdChars : Array Char :=
  "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/".toList.toArray

private def b64UrlChars : Array Char :=
  "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789-_".toList.toArray

private def base64EncodeCore (ba : ByteArray) (alphabet : Array Char) (pad : Bool) : String := Id.run do
  if ba.isEmpty then return ""
  let mut out : Array Char := Array.mkEmpty (((ba.size + 2) / 3) * 4)
  let fullGroups := ba.size / 3
  for g in [0:fullGroups] do
    let i := g * 3
    let b0 := (ba.get! i).toNat
    let b1 := (ba.get! (i + 1)).toNat
    let b2 := (ba.get! (i + 2)).toNat
    let triple := (b0 <<< 16) ||| (b1 <<< 8) ||| b2
    out := out.push alphabet[(triple >>> 18) &&& 0x3f]!
    out := out.push alphabet[(triple >>> 12) &&& 0x3f]!
    out := out.push alphabet[(triple >>> 6) &&& 0x3f]!
    out := out.push alphabet[triple &&& 0x3f]!
  let rem := ba.size % 3
  let base := fullGroups * 3
  if rem == 1 then
    let b0 := (ba.get! base).toNat
    out := out.push alphabet[(b0 >>> 2) &&& 0x3f]!
    out := out.push alphabet[(b0 <<< 4) &&& 0x3f]!
    if pad then
      out := out.push '='
      out := out.push '='
  else if rem == 2 then
    let b0 := (ba.get! base).toNat
    let b1 := (ba.get! (base + 1)).toNat
    let pair := (b0 <<< 8) ||| b1
    out := out.push alphabet[(pair >>> 10) &&& 0x3f]!
    out := out.push alphabet[(pair >>> 4) &&& 0x3f]!
    out := out.push alphabet[(pair <<< 2) &&& 0x3f]!
    if pad then
      out := out.push '='
  return String.ofList out.toList

def base64Encode (ba : ByteArray) : String :=
  base64EncodeCore ba b64StdChars true

def base64UrlEncode (ba : ByteArray) : String :=
  base64EncodeCore ba b64UrlChars false

private def b64Val (c : Char) : Option Nat :=
  if 'A' ≤ c && c ≤ 'Z' then some (c.toNat - 'A'.toNat)
  else if 'a' ≤ c && c ≤ 'z' then some (26 + c.toNat - 'a'.toNat)
  else if '0' ≤ c && c ≤ '9' then some (52 + c.toNat - '0'.toNat)
  else if c == '+' || c == '-' then some 62
  else if c == '/' || c == '_' then some 63
  else none

def base64DecodeAny (s : String) : Option ByteArray := do
  let cs := (s.toList.filter fun c => c != '=' && c != '\r' && c != '\n' && c != ' ').toArray
  if cs.size % 4 == 1 then none
  let mut out := ByteArray.emptyWithCapacity ((cs.size * 3) / 4)
  let groups := cs.size / 4
  for g in [0:groups] do
    let i := g * 4
    let v0 ← b64Val cs[i]!
    let v1 ← b64Val cs[i + 1]!
    let v2 ← b64Val cs[i + 2]!
    let v3 ← b64Val cs[i + 3]!
    let triple := (v0 <<< 18) ||| (v1 <<< 12) ||| (v2 <<< 6) ||| v3
    out := out.push (UInt8.ofNat ((triple >>> 16) &&& 0xff))
    out := out.push (UInt8.ofNat ((triple >>> 8) &&& 0xff))
    out := out.push (UInt8.ofNat (triple &&& 0xff))
  let rem := cs.size % 4
  let base := groups * 4
  if rem == 2 then
    let v0 ← b64Val cs[base]!
    let v1 ← b64Val cs[base + 1]!
    let b0 := ((v0 <<< 2) ||| (v1 >>> 4)) &&& 0xff
    out := out.push (UInt8.ofNat b0)
  else if rem == 3 then
    let v0 ← b64Val cs[base]!
    let v1 ← b64Val cs[base + 1]!
    let v2 ← b64Val cs[base + 2]!
    let pair := (v0 <<< 12) ||| (v1 <<< 6) ||| v2
    out := out.push (UInt8.ofNat ((pair >>> 10) &&& 0xff))
    out := out.push (UInt8.ofNat ((pair >>> 2) &&& 0xff))
  some out

def base64Decode (s : String) : Option ByteArray := base64DecodeAny s
def base64UrlDecode (s : String) : Option ByteArray := base64DecodeAny s

/-! ## URL Percent-Encoding & Query Parsing -/

private def isUnreservedUrlChar (c : Char) : Bool :=
  ('A' ≤ c && c ≤ 'Z') || ('a' ≤ c && c ≤ 'z') || ('0' ≤ c && c ≤ '9') ||
  c == '-' || c == '_' || c == '.' || c == '~'

def urlEncode (s : String) : String := Id.run do
  let bytes := s.toUTF8
  let mut out : Array Char := Array.mkEmpty (bytes.size * 2)
  let hex := "0123456789ABCDEF".toList.toArray
  for i in [0:bytes.size] do
    let b := bytes.get! i
    let c := Char.ofNat b.toNat
    if b < 128 && isUnreservedUrlChar c then
      out := out.push c
    else
      out := out.push '%'
      out := out.push hex[(b >>> 4).toNat]!
      out := out.push hex[(b &&& 0x0f).toNat]!
  return String.ofList out.toList

def urlDecode (s : String) : String := Id.run do
  let bytes := s.toUTF8
  let mut out := ByteArray.emptyWithCapacity bytes.size
  let mut i := 0
  while i < bytes.size do
    let b := bytes.get! i
    if b == '+'.toNat.toUInt8 then
      out := out.push ' '.toNat.toUInt8
      i := i + 1
    else if b == '%'.toNat.toUInt8 && i + 2 < bytes.size then
      let c1 := Char.ofNat (bytes.get! (i + 1)).toNat
      let c2 := Char.ofNat (bytes.get! (i + 2)).toNat
      match fromHex (String.ofList [c1, c2]) with
      | some decoded =>
        out := out.push (decoded.get! 0)
        i := i + 3
      | none =>
        out := out.push b
        i := i + 1
    else
      out := out.push b
      i := i + 1
  return String.fromUTF8Lossy out

def parseQueryString (qs : String) : List (String × String) :=
  let raw := if qs.startsWith "?" then (qs.drop 1).toString else qs
  if raw.isEmpty then []
  else
    (raw.splitOn "&").filterMap fun part =>
      if part.isEmpty then none
      else
        match part.splitOn "=" with
        | [] => none
        | [k] => some (urlDecode k, "")
        | k :: vs => some (urlDecode k, urlDecode ("=".intercalate vs))

end LeanPDS.Crypto
