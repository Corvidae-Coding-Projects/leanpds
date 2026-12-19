namespace LeanPDS.ATProto.Varint

/-- Encode a `Nat` as a minimal unsigned LEB128 varint byte list. -/
def encodeList (n : Nat) : List UInt8 :=
  if h : n < 128 then
    [UInt8.ofNat n]
  else
    have : n / 128 < n := Nat.div_lt_self (by omega) (by decide)
    UInt8.ofNat ((n % 128) + 128) :: encodeList (n / 128)
termination_by n

/-- Decode a minimal unsigned LEB128 varint from the front of a byte list,
    rejecting non-minimal trailing zero bytes (`hi == 0`). -/
def decodeList : List UInt8 → Option (Nat × List UInt8)
  | [] => none
  | b :: rest =>
    if b.toNat < 128 then
      some (b.toNat, rest)
    else
      match decodeList rest with
      | none => none
      | some (hi, tail) =>
        if hi == 0 then none
        else some ((b.toNat - 128) + 128 * hi, tail)

def encode (n : Nat) : ByteArray :=
  ByteArray.mk (encodeList n).toArray

/-- Fast `ByteArray` varint decoder starting at `off`, returning `(value, nextOffset)`. -/
def decodeAt (ba : ByteArray) (off : Nat := 0) : Option (Nat × Nat) := Id.run do
  let mut acc : Nat := 0
  let mut shift : Nat := 0
  let mut idx := off
  let mut steps := 0
  while idx < ba.size && steps < 10 do
    let b := (ba.get! idx).toNat
    idx := idx + 1
    steps := steps + 1
    let low := b % 128
    if b < 128 then
      if steps > 1 && low == 0 then
        return none
      acc := acc + (low <<< shift)
      return some (acc, idx)
    else
      acc := acc + (low <<< shift)
      shift := shift + 7
  return none

end LeanPDS.ATProto.Varint
