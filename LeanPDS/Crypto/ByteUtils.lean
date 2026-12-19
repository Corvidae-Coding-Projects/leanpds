namespace LeanPDS.Crypto

def ByteArray.sliceBytes (ba : ByteArray) (start len : Nat) : ByteArray :=
  if start >= ba.size || len == 0 then
    ByteArray.empty
  else
    let stop := Nat.min ba.size (start + len)
    ba.extract start stop

def ctEq (a b : ByteArray) : Bool :=
  if a.size != b.size then
    false
  else
    Id.run do
      let mut diff : UInt8 := 0
      for i in [0:a.size] do
        diff := diff ||| (a.get! i ^^^ b.get! i)
      return diff == 0

private def hexDigit (n : UInt8) : Char :=
  let v := n.toNat
  if v < 10 then Char.ofNat ('0'.toNat + v)
  else Char.ofNat ('a'.toNat + (v - 10))

def toHex (ba : ByteArray) : String := Id.run do
  let mut chars : Array Char := Array.mkEmpty (ba.size * 2)
  for i in [0:ba.size] do
    let b := ba.get! i
    chars := chars.push (hexDigit (b >>> 4))
    chars := chars.push (hexDigit (b &&& 0x0f))
  return String.ofList chars.toList

private def hexVal (c : Char) : Option UInt8 :=
  if '0' ≤ c && c ≤ '9' then some (UInt8.ofNat (c.toNat - '0'.toNat))
  else if 'a' ≤ c && c ≤ 'f' then some (UInt8.ofNat (c.toNat - 'a'.toNat + 10))
  else if 'A' ≤ c && c ≤ 'F' then some (UInt8.ofNat (c.toNat - 'A'.toNat + 10))
  else none

def fromHex (s : String) : Option ByteArray := do
  let cs := s.toList.toArray
  if cs.size % 2 != 0 then none
  let mut out := ByteArray.emptyWithCapacity (cs.size / 2)
  for i in [0 : cs.size / 2] do
    let hi ← hexVal cs[2 * i]!
    let lo ← hexVal cs[2 * i + 1]!
    out := out.push ((hi <<< 4) ||| lo)
  some out

def pushU16BE (ba : ByteArray) (v : UInt16) : ByteArray :=
  (ba.push (v >>> 8).toUInt8).push (v &&& 0xff).toUInt8

def pushU32BE (ba : ByteArray) (v : UInt32) : ByteArray :=
  (((ba.push (v >>> 24).toUInt8).push ((v >>> 16) &&& 0xff).toUInt8).push
    ((v >>> 8) &&& 0xff).toUInt8).push (v &&& 0xff).toUInt8

def pushU64BE (ba : ByteArray) (v : UInt64) : ByteArray :=
  let hi : UInt32 := (v >>> 32).toUInt32
  let lo : UInt32 := (v &&& 0xffffffff).toUInt32
  pushU32BE (pushU32BE ba hi) lo

def readU16BE (ba : ByteArray) (off : Nat) : UInt16 :=
  let b0 := (ba.get! off).toUInt16
  let b1 := (ba.get! (off + 1)).toUInt16
  (b0 <<< 8) ||| b1

def readU32BE (ba : ByteArray) (off : Nat) : UInt32 :=
  let b0 := (ba.get! off).toUInt32
  let b1 := (ba.get! (off + 1)).toUInt32
  let b2 := (ba.get! (off + 2)).toUInt32
  let b3 := (ba.get! (off + 3)).toUInt32
  (b0 <<< 24) ||| (b1 <<< 16) ||| (b2 <<< 8) ||| b3

def readU64BE (ba : ByteArray) (off : Nat) : UInt64 :=
  let hi := (readU32BE ba off).toUInt64
  let lo := (readU32BE ba (off + 4)).toUInt64
  (hi <<< 32) ||| lo

def bytesToNatBE (ba : ByteArray) : Nat := Id.run do
  let mut acc : Nat := 0
  for i in [0:ba.size] do
    acc := (acc <<< 8) + (ba.get! i).toNat
  return acc

def natToBytesBE (n : Nat) (width : Nat) : ByteArray := Id.run do
  let mut arr : Array UInt8 := Array.replicate width 0
  let mut cur := n
  for i in [0:width] do
    let idx := width - 1 - i
    arr := arr.set! idx (UInt8.ofNat (cur % 256))
    cur := cur / 256
  return ByteArray.mk arr

def natToBytesBEMin (n : Nat) : ByteArray :=
  if n == 0 then ByteArray.empty
  else
    let rec loop (k : Nat) (acc : List UInt8) : List UInt8 :=
      if h : k = 0 then acc
      else
        have : k / 256 < k := Nat.div_lt_self (Nat.pos_of_ne_zero h) (by decide)
        loop (k / 256) (UInt8.ofNat (k % 256) :: acc)
    termination_by k
    ByteArray.mk (loop n []).toArray

def xorBytes (a b : ByteArray) : ByteArray := Id.run do
  let n := Nat.min a.size b.size
  let mut out := ByteArray.emptyWithCapacity n
  for i in [0:n] do
    out := out.push (a.get! i ^^^ b.get! i)
  return out

def randomBytes (n : Nat) : IO ByteArray := do
  if n == 0 then return ByteArray.empty
  IO.FS.withFile "/dev/urandom" .read fun h => do
    let mut out := ByteArray.emptyWithCapacity n
    while out.size < n do
      let chunk ← h.read (USize.ofNat (n - out.size))
      if chunk.isEmpty then
        throw (IO.userError "unexpected EOF reading /dev/urandom")
      out := out ++ chunk
    return out

end LeanPDS.Crypto
