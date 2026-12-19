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

/-- Read up to `fuel` bytes from `ba` starting at `off` without copying the rest of `ba`. -/
def sliceToList (ba : ByteArray) (off : Nat) : Nat → List UInt8
  | 0 => []
  | fuel + 1 =>
    if h : off < ba.size then
      ba[off] :: sliceToList ba (off + 1) fuel
    else
      []

/-- Fast `ByteArray` varint decoder starting at `off`, returning `(value, nextOffset)`.
    Directly executes the formally verified `decodeList` on a bounded 10-byte window. -/
def decodeAt (ba : ByteArray) (off : Nat := 0) : Option (Nat × Nat) :=
  let window := sliceToList ba off 10
  match decodeList window with
  | none => none
  | some (n, rem) => some (n, off + (window.length - rem.length))

end LeanPDS.ATProto.Varint
