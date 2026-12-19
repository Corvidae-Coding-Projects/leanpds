import LeanPDS.Crypto.Encoding

namespace LeanPDS.ATProto

open LeanPDS.Crypto

/-- Maximum valid 63-bit TID integer (`2^63 - 1`, top bit of 64-bit integer must be 0). -/
def maxTidVal : Nat := (1 <<< 63) - 1

/-- Monotonic logical+physical TID clock state (53-bit microsecond timestamp + 10-bit clockId). -/
structure TidClock where
  lastVal : Nat := 0
  clockId : Nat := 0
  deriving DecidableEq, Repr, Inhabited

/-- Pure monotonic step: always produces `val > clk.lastVal`. -/
def TidClock.step (clk : TidClock) (nowMicros : Nat) : Nat × TidClock :=
  let tsPart := (nowMicros % (1 <<< 53)) * 1024
  let cidPart := clk.clockId % 1024
  let candidate := tsPart + cidPart
  let nextVal := Nat.max candidate (clk.lastVal + 1)
  (nextVal, { clk with lastVal := nextVal })

/-- Encode a `Nat` (< 2^63) as a 13-character ATProto Base32-sortable TID string. -/
def encodeTidNat (v : Nat) : String :=
  base32SortEncodeU64 (UInt64.ofNat (v % (1 <<< 63)))

def decodeTidNat (s : String) : Option Nat :=
  (base32SortDecodeU64 s).map (·.toNat)

def isValidTid (s : String) : Bool :=
  if s.length != 13 then false
  else (decodeTidNat s).isSome

def TidClock.nextTid (clk : TidClock) (nowMicros : Nat) : String × TidClock :=
  let (v, clk') := clk.step nowMicros
  (encodeTidNat v, clk')

end LeanPDS.ATProto
