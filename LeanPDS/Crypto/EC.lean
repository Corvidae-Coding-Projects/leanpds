import Lean.Data.Json
import LeanPDS.Crypto.ByteUtils
import LeanPDS.Crypto.Sha256
import LeanPDS.Crypto.Encoding

namespace LeanPDS.Crypto

inductive Curve where
  | secp256k1
  | p256
  deriving DecidableEq, Repr, Inhabited

structure CurveParams where
  p  : Nat
  a  : Nat
  b  : Nat
  n  : Nat
  gx : Nat
  gy : Nat

def Curve.params : Curve → CurveParams
  | .secp256k1 => {
      p  := 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F
      a  := 0
      b  := 7
      n  := 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
      gx := 0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798
      gy := 0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8
    }
  | .p256 => {
      p  := 0xFFFFFFFF00000001000000000000000000000000FFFFFFFFFFFFFFFFFFFFFFFF
      a  := 0xFFFFFFFF00000001000000000000000000000000FFFFFFFFFFFFFFFFFFFFFFFC
      b  := 0x5AC635D8AA3A93E7B3EBBD55769886BC651D06B0CC53B0F63BCE3C3E27D2604B
      n  := 0xFFFFFFFF00000000FFFFFFFFFFFFFFFFBCE6FAADA7179E84F3B9CAC2FC632551
      gx := 0x6B17D1F2E12C4247F8BCE6E563A440F277037D812DEB33A0F4A13945D898C296
      gy := 0x4FE342E2FE1A7F9B8EE7EB4A7C0F9E162BCE33576B315ECECBB6406837BF51F5
    }

def Curve.jwtAlg : Curve → String
  | .secp256k1 => "ES256K"
  | .p256      => "ES256"

def Curve.jwkCrv : Curve → String
  | .secp256k1 => "secp256k1"
  | .p256      => "P-256"

def Curve.multicodecPrefix : Curve → ByteArray
  | .secp256k1 => ByteArray.mk #[0xe7, 0x01]
  | .p256      => ByteArray.mk #[0x80, 0x24]

/-! ## Prime-Field Modular Arithmetic (overflow/underflow safe on `Nat`) -/

@[inline] def modAdd (a b m : Nat) : Nat :=
  ((a % m) + (b % m)) % m

@[inline] def modSub (a b m : Nat) : Nat :=
  ((a % m) + m - (b % m)) % m

@[inline] def modMul (a b m : Nat) : Nat :=
  ((a % m) * (b % m)) % m

def modPow (base exp m : Nat) : Nat :=
  if m <= 1 then 0
  else
    let rec loop (b e acc : Nat) : Nat :=
      if h : e = 0 then acc
      else
        have : e / 2 < e := Nat.div_lt_self (Nat.pos_of_ne_zero h) (by decide)
        let acc' := if e % 2 == 1 then (acc * b) % m else acc
        loop ((b * b) % m) (e / 2) acc'
    termination_by e
    loop (base % m) exp 1

def modInv (a p : Nat) : Nat :=
  modPow a (p - 2) p

/-! ## Affine & Jacobian Projective Curve Arithmetic -/

structure AffinePoint where
  x : Nat
  y : Nat
  deriving DecidableEq, Repr, Inhabited

structure JacobianPoint where
  x : Nat
  y : Nat
  z : Nat
  deriving DecidableEq, Repr, Inhabited

def JacobianPoint.infinity : JacobianPoint := ⟨0, 1, 0⟩

def JacobianPoint.fromAffine (pt : AffinePoint) : JacobianPoint :=
  ⟨pt.x, pt.y, 1⟩

def JacobianPoint.toAffine (cp : CurveParams) (pt : JacobianPoint) : Option AffinePoint :=
  if pt.z == 0 then none
  else
    let zInv := modInv pt.z cp.p
    let zInv2 := modMul zInv zInv cp.p
    let zInv3 := modMul zInv2 zInv cp.p
    let ax := modMul pt.x zInv2 cp.p
    let ay := modMul pt.y zInv3 cp.p
    some ⟨ax, ay⟩

def isOnCurve (crv : Curve) (pt : AffinePoint) : Bool :=
  let cp := crv.params
  if pt.x >= cp.p || pt.y >= cp.p then false
  else
    let lhs := modMul pt.y pt.y cp.p
    let x2  := modMul pt.x pt.x cp.p
    let x3  := modMul x2 pt.x cp.p
    let ax  := modMul cp.a pt.x cp.p
    let rhs := modAdd (modAdd x3 ax cp.p) cp.b cp.p
    lhs == rhs

def jacobianDouble (cp : CurveParams) (pt : JacobianPoint) : JacobianPoint :=
  if pt.z == 0 || pt.y == 0 then
    JacobianPoint.infinity
  else
    let p := cp.p
    let y2 := modMul pt.y pt.y p
    let xy2 := modMul pt.x y2 p
    let s := modMul 4 xy2 p
    let x2 := modMul pt.x pt.x p
    let threeX2 := modMul 3 x2 p
    let m :=
      if cp.a == 0 then threeX2
      else
        let z2 := modMul pt.z pt.z p
        let z4 := modMul z2 z2 p
        modAdd threeX2 (modMul cp.a z4 p) p
    let m2 := modMul m m p
    let twoS := modAdd s s p
    let x3 := modSub m2 twoS p
    let y4 := modMul y2 y2 p
    let eightY4 := modMul 8 y4 p
    let y3 := modSub (modMul m (modSub s x3 p) p) eightY4 p
    let z3 := modMul 2 (modMul pt.y pt.z p) p
    ⟨x3, y3, z3⟩

def jacobianAdd (cp : CurveParams) (p1 p2 : JacobianPoint) : JacobianPoint :=
  if p1.z == 0 then p2
  else if p2.z == 0 then p1
  else
    let p := cp.p
    let z1z1 := modMul p1.z p1.z p
    let z2z2 := modMul p2.z p2.z p
    let u1 := modMul p1.x z2z2 p
    let u2 := modMul p2.x z1z1 p
    let s1 := modMul p1.y (modMul p2.z z2z2 p) p
    let s2 := modMul p2.y (modMul p1.z z1z1 p) p
    if u1 == u2 then
      if s1 == s2 then jacobianDouble cp p1
      else JacobianPoint.infinity
    else
      let h := modSub u2 u1 p
      let r := modSub s2 s1 p
      let hh := modMul h h p
      let hhh := modMul hh h p
      let u1hh := modMul u1 hh p
      let r2 := modMul r r p
      let twoU1hh := modAdd u1hh u1hh p
      let x3 := modSub (modSub r2 hhh p) twoU1hh p
      let y3 := modSub (modMul r (modSub u1hh x3 p) p) (modMul s1 hhh p) p
      let z3 := modMul h (modMul p1.z p2.z p) p
      ⟨x3, y3, z3⟩

def scalarMul (crv : Curve) (k : Nat) (pt : AffinePoint) : Option AffinePoint :=
  let cp := crv.params
  let kMod := k % cp.n
  if kMod == 0 then none
  else
    let rec loop (s : Nat) (cur acc : JacobianPoint) : JacobianPoint :=
      if h : s = 0 then acc
      else
        have : s / 2 < s := Nat.div_lt_self (Nat.pos_of_ne_zero h) (by decide)
        let acc' := if s % 2 == 1 then jacobianAdd cp acc cur else acc
        loop (s / 2) (jacobianDouble cp cur) acc'
    termination_by s
    let res := loop kMod (JacobianPoint.fromAffine pt) JacobianPoint.infinity
    res.toAffine cp

def generatorPoint (crv : Curve) : AffinePoint :=
  let cp := crv.params
  ⟨cp.gx, cp.gy⟩

/-! ## Public & Private Key Representations, SEC1, Multikey, `did:key` & JWK -/

structure PublicKey where
  curve : Curve
  point : AffinePoint
  deriving DecidableEq, Repr, Inhabited

structure KeyPair where
  curve   : Curve
  privKey : Nat
  pubKey  : PublicKey
  deriving Repr, Inhabited

def derivePublicKey (crv : Curve) (privScalar : Nat) : Option PublicKey := do
  let cp := crv.params
  if privScalar == 0 || privScalar >= cp.n then none
  let pt ← scalarMul crv privScalar (generatorPoint crv)
  if !isOnCurve crv pt then none
  some ⟨crv, pt⟩

def keyPairFromPrivBytes (crv : Curve) (privBytes : ByteArray) : Option KeyPair := do
  if privBytes.size != 32 then none
  let d := bytesToNatBE privBytes
  let pub ← derivePublicKey crv d
  some ⟨crv, d, pub⟩

def KeyPair.privBytes (kp : KeyPair) : ByteArray :=
  natToBytesBE kp.privKey 32

def generateKeyPair (crv : Curve := .secp256k1) : IO KeyPair := do
  let cp := crv.params
  for _ in [0:32] do
    let rnd ← randomBytes 32
    let d := bytesToNatBE rnd
    if d >= 1 && d < cp.n then
      if let some pub := derivePublicKey crv d then
        return ⟨crv, d, pub⟩
  throw (IO.userError "failed to sample valid EC private key")

/-- 33-byte SEC1 compressed public key (`0x02`/`0x03` || 32-byte X). -/
def PublicKey.toCompressed (pk : PublicKey) : ByteArray :=
  let tag : UInt8 := if pk.point.y % 2 == 0 then 0x02 else 0x03
  (ByteArray.mk #[tag]) ++ natToBytesBE pk.point.x 32

/-- 65-byte SEC1 uncompressed public key (`0x04` || 32-byte X || 32-byte Y). -/
def PublicKey.toUncompressed (pk : PublicKey) : ByteArray :=
  (ByteArray.mk #[0x04]) ++ natToBytesBE pk.point.x 32 ++ natToBytesBE pk.point.y 32

/-- Decode SEC1 compressed (33-byte) or uncompressed (65-byte) public key.
    Both secp256k1 and P-256 satisfy `p ≡ 3 (mod 4)`, so `sqrt(rhs) = rhs^((p+1)/4) mod p`. -/
def PublicKey.fromSec1 (crv : Curve) (sec1 : ByteArray) : Option PublicKey := do
  let cp := crv.params
  if sec1.size == 33 then
    let tag := sec1.get! 0
    if tag != 0x02 && tag != 0x03 then none
    let x := bytesToNatBE (sec1.extract 1 33)
    if x >= cp.p then none
    let x2 := modMul x x cp.p
    let x3 := modMul x2 x cp.p
    let ax := modMul cp.a x cp.p
    let rhs := modAdd (modAdd x3 ax cp.p) cp.b cp.p
    let yCand := modPow rhs ((cp.p + 1) / 4) cp.p
    if modMul yCand yCand cp.p != rhs then none
    let wantOdd := tag == 0x03
    let isOdd := yCand % 2 == 1
    let y := if wantOdd == isOdd then yCand else (cp.p - yCand) % cp.p
    let pt : AffinePoint := ⟨x, y⟩
    if !isOnCurve crv pt then none
    some ⟨crv, pt⟩
  else if sec1.size == 65 && sec1.get! 0 == 0x04 then
    let x := bytesToNatBE (sec1.extract 1 33)
    let y := bytesToNatBE (sec1.extract 33 65)
    let pt : AffinePoint := ⟨x, y⟩
    if !isOnCurve crv pt then none
    some ⟨crv, pt⟩
  else
    none

/-- Multibase Base58btc (`z...`) multicodec public key for DID documents (`publicKeyMultibase`). -/
def PublicKey.toMultibase (pk : PublicKey) : String :=
  "z" ++ base58Encode (pk.curve.multicodecPrefix ++ pk.toCompressed)

def PublicKey.toDidKey (pk : PublicKey) : String :=
  "did:key:" ++ pk.toMultibase

def PublicKey.fromMultibase (mb : String) : Option PublicKey := do
  if !mb.startsWith "z" then none
  let raw ← base58Decode (mb.drop 1).toString
  if raw.size != 35 then none
  let b0 := raw.get! 0
  let b1 := raw.get! 1
  let body := raw.extract 2 35
  if b0 == 0xe7 && b1 == 0x01 then
    PublicKey.fromSec1 .secp256k1 body
  else if b0 == 0x80 && b1 == 0x24 then
    PublicKey.fromSec1 .p256 body
  else
    none

def PublicKey.fromDidKey (did : String) : Option PublicKey :=
  if did.startsWith "did:key:" then
    PublicKey.fromMultibase (did.drop 8).toString
  else
    none

/-- JWK conversion & RFC 7638 JWK SHA-256 thumbprint (`jkt`) for ATProto OAuth DPoP! -/
def PublicKey.toJwkJson (pk : PublicKey) (kid : Option String := none) : Lean.Json :=
  let xB64 := base64UrlEncode (natToBytesBE pk.point.x 32)
  let yB64 := base64UrlEncode (natToBytesBE pk.point.y 32)
  let baseFields : List (String × Lean.Json) := [
    ("crv", Lean.Json.str pk.curve.jwkCrv),
    ("kty", Lean.Json.str "EC"),
    ("x", Lean.Json.str xB64),
    ("y", Lean.Json.str yB64)
  ]
  let fields := match kid with
    | some id => baseFields ++ [("kid", Lean.Json.str id)]
    | none => baseFields
  Lean.Json.mkObj fields

/-- RFC 7638 canonical EC JWK JSON (`{"crv":...,"kty":"EC","x":...,"y":...}` keys sorted lexicographically!) -/
def PublicKey.jwkThumbprint (pk : PublicKey) : String :=
  let xB64 := base64UrlEncode (natToBytesBE pk.point.x 32)
  let yB64 := base64UrlEncode (natToBytesBE pk.point.y 32)
  let canonical := s!"\{\"crv\":\"{pk.curve.jwkCrv}\",\"kty\":\"EC\",\"x\":\"{xB64}\",\"y\":\"{yB64}\"}"
  base64UrlEncode (sha256 canonical.toUTF8)

def PublicKey.fromJwkJson (j : Lean.Json) : Option PublicKey := do
  let kty ← (j.getObjValD "kty").getStr?.toOption
  if kty != "EC" then none
  let crvStr ← (j.getObjValD "crv").getStr?.toOption
  let crv ← match crvStr with
    | "P-256" => some Curve.p256
    | "secp256k1" => some Curve.secp256k1
    | _ => none
  let xStr ← (j.getObjValD "x").getStr?.toOption
  let yStr ← (j.getObjValD "y").getStr?.toOption
  let xb ← base64UrlDecode xStr
  let yb ← base64UrlDecode yStr
  if xb.size != 32 || yb.size != 32 then none
  let pt : AffinePoint := ⟨bytesToNatBE xb, bytesToNatBE yb⟩
  if !isOnCurve crv pt then none
  some ⟨crv, pt⟩

/-! ## RFC 6979 Deterministic ECDSA with ATProto Low-S Normalization -/

/-- Normalize an ECDSA `s` value into the lower half `[1, n / 2]` per ATProto crypto rules. -/
def normalizeLowS (n s : Nat) : Nat :=
  if s > n / 2 then n - s else s

def isLowS (n s : Nat) : Bool :=
  1 ≤ s && s ≤ n / 2

/-- Sign a 32-byte SHA-256 digest using RFC 6979 deterministic `k` and low-S normalization.
    Returns 64-byte compact `(r || s)` signature. -/
def ecdsaSignDigest (kp : KeyPair) (digest32 : ByteArray) : ByteArray := Id.run do
  let cp := kp.curve.params
  let n := cp.n
  let x := kp.privKey
  let z := bytesToNatBE digest32 % n
  let xOctets := natToBytesBE x 32
  let hOctets := natToBytesBE z 32

  let mut v := ByteArray.mk (Array.replicate 32 0x01)
  let mut kMac := ByteArray.mk (Array.replicate 32 0x00)

  kMac := hmacSha256 kMac (v ++ ByteArray.mk #[0x00] ++ xOctets ++ hOctets)
  v := hmacSha256 kMac v
  kMac := hmacSha256 kMac (v ++ ByteArray.mk #[0x01] ++ xOctets ++ hOctets)
  v := hmacSha256 kMac v

  for _ in [0:64] do
    v := hmacSha256 kMac v
    let kCand := bytesToNatBE v
    if kCand >= 1 && kCand < n then
      if let some rPt := scalarMul kp.curve kCand (generatorPoint kp.curve) then
        let r := rPt.x % n
        if r != 0 then
          let kInv := modInv kCand n
          let sRaw := modMul kInv (modAdd z (modMul r x n) n) n
          if sRaw != 0 then
            let sLow := normalizeLowS n sRaw
            return natToBytesBE r 32 ++ natToBytesBE sLow 32
    kMac := hmacSha256 kMac (v ++ ByteArray.mk #[0x00])
    v := hmacSha256 kMac v
  return ByteArray.mk (Array.replicate 64 0)

/-- Sign arbitrary message bytes (hashes with SHA-256 first, then RFC 6979 Low-S ECDSA). -/
def ecdsaSignMsg (kp : KeyPair) (msg : ByteArray) : ByteArray :=
  ecdsaSignDigest kp (sha256 msg)

/-- Verify a 64-byte compact `(r || s)` ECDSA signature over a 32-byte digest.
    `requireLowS = true` enforces ATProto strict non-malleable low-S (`s ≤ n / 2`).
    `requireLowS = false` allows high-S signatures produced by browser WebCrypto (e.g. OAuth DPoP). -/
def ecdsaVerifyDigest (pk : PublicKey) (digest32 sig64 : ByteArray) (requireLowS : Bool := true) : Bool :=
  if digest32.size != 32 || sig64.size != 64 then false
  else
    let cp := pk.curve.params
    let n := cp.n
    let r := bytesToNatBE (sig64.extract 0 32)
    let s := bytesToNatBE (sig64.extract 32 64)
    if r == 0 || r >= n || s == 0 || s >= n then false
    else if requireLowS && s > n / 2 then false
    else if !isOnCurve pk.curve pk.point then false
    else
      let z := bytesToNatBE digest32 % n
      let w := modInv s n
      let u1 := modMul z w n
      let u2 := modMul r w n
      let p1Opt := if u1 == 0 then some JacobianPoint.infinity else (scalarMul pk.curve u1 (generatorPoint pk.curve)).map JacobianPoint.fromAffine
      let p2Opt := if u2 == 0 then some JacobianPoint.infinity else (scalarMul pk.curve u2 pk.point).map JacobianPoint.fromAffine
      match p1Opt, p2Opt with
      | some j1, some j2 =>
        match (jacobianAdd cp j1 j2).toAffine cp with
        | some res => (res.x % n) == r
        | none => false
      | _, _ => false

def ecdsaVerifyMsg (pk : PublicKey) (msg sig64 : ByteArray) (requireLowS : Bool := true) : Bool :=
  ecdsaVerifyDigest pk (sha256 msg) sig64 requireLowS

end LeanPDS.Crypto
