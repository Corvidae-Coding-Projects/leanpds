import LeanPDS.Crypto.ByteUtils

namespace LeanPDS.Crypto

private def rotr32 (x : UInt32) (n : UInt32) : UInt32 :=
  (x >>> n) ||| (x <<< (32 - n))

private def rotl32 (x : UInt32) (n : UInt32) : UInt32 :=
  (x <<< n) ||| (x >>> (32 - n))

private def sha256K : Array UInt32 := #[
  0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
  0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
  0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
  0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
  0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
  0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
  0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
  0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2
]

/-- Pure Lean FIPS 180-4 SHA-256 implementation. -/
def sha256 (msg : ByteArray) : ByteArray := Id.run do
  let bitLen : UInt64 := msg.size.toUInt64 * 8
  let rem := (msg.size + 9) % 64
  let padZeros := if rem == 0 then 0 else 64 - rem
  let totalLen := msg.size + 1 + padZeros + 8
  let mut padded := ByteArray.emptyWithCapacity totalLen
  padded := padded ++ msg
  padded := padded.push 0x80
  for _ in [0:padZeros] do
    padded := padded.push 0x00
  padded := pushU64BE padded bitLen

  let mut h0 : UInt32 := 0x6a09e667
  let mut h1 : UInt32 := 0xbb67ae85
  let mut h2 : UInt32 := 0x3c6ef372
  let mut h3 : UInt32 := 0xa54ff53a
  let mut h4 : UInt32 := 0x510e527f
  let mut h5 : UInt32 := 0x9b05688c
  let mut h6 : UInt32 := 0x1f83d9ab
  let mut h7 : UInt32 := 0x5be0cd19

  let numBlocks := padded.size / 64
  let mut w : Array UInt32 := Array.replicate 64 0

  for blk in [0:numBlocks] do
    let base := blk * 64
    for i in [0:16] do
      w := w.set! i (readU32BE padded (base + i * 4))
    for i in [16:64] do
      let w15 := w[i - 15]!
      let w2  := w[i - 2]!
      let s0 := rotr32 w15 7 ^^^ rotr32 w15 18 ^^^ (w15 >>> 3)
      let s1 := rotr32 w2 17 ^^^ rotr32 w2 19 ^^^ (w2 >>> 10)
      w := w.set! i (w[i - 16]! + s0 + w[i - 7]! + s1)

    let mut a := h0
    let mut b := h1
    let mut c := h2
    let mut d := h3
    let mut e := h4
    let mut f := h5
    let mut g := h6
    let mut h := h7

    for i in [0:64] do
      let S1 := rotr32 e 6 ^^^ rotr32 e 11 ^^^ rotr32 e 25
      let ch := (e &&& f) ^^^ ((~~~e) &&& g)
      let temp1 := h + S1 + ch + sha256K[i]! + w[i]!
      let S0 := rotr32 a 2 ^^^ rotr32 a 13 ^^^ rotr32 a 22
      let maj := (a &&& b) ^^^ (a &&& c) ^^^ (b &&& c)
      let temp2 := S0 + maj
      h := g
      g := f
      f := e
      e := d + temp1
      d := c
      c := b
      b := a
      a := temp1 + temp2

    h0 := h0 + a
    h1 := h1 + b
    h2 := h2 + c
    h3 := h3 + d
    h4 := h4 + e
    h5 := h5 + f
    h6 := h6 + g
    h7 := h7 + h

  let mut out := ByteArray.emptyWithCapacity 32
  out := pushU32BE out h0
  out := pushU32BE out h1
  out := pushU32BE out h2
  out := pushU32BE out h3
  out := pushU32BE out h4
  out := pushU32BE out h5
  out := pushU32BE out h6
  out := pushU32BE out h7
  return out

def sha256Hex (msg : ByteArray) : String :=
  toHex (sha256 msg)

/-- Pure Lean RFC 2104 HMAC-SHA256. -/
def hmacSha256 (key msg : ByteArray) : ByteArray := Id.run do
  let k := if key.size > 64 then sha256 key else key
  let mut kPad := ByteArray.emptyWithCapacity 64
  kPad := kPad ++ k
  for _ in [k.size : 64] do
    kPad := kPad.push 0x00

  let mut iKeyPad := ByteArray.emptyWithCapacity 64
  let mut oKeyPad := ByteArray.emptyWithCapacity 64
  for i in [0:64] do
    let kb := kPad.get! i
    iKeyPad := iKeyPad.push (kb ^^^ 0x36)
    oKeyPad := oKeyPad.push (kb ^^^ 0x5c)

  let inner := sha256 (iKeyPad ++ msg)
  return sha256 (oKeyPad ++ inner)

/-- Pure Lean RFC 8018 PBKDF2-HMAC-SHA256 for password hashing. -/
def pbkdf2Sha256 (password salt : ByteArray) (iterations : Nat) (dkLen : Nat := 32) : ByteArray := Id.run do
  let iters := if iterations == 0 then 1 else iterations
  let blocks := (dkLen + 31) / 32
  let mut dk := ByteArray.emptyWithCapacity (blocks * 32)
  for blkIdx in [1 : blocks + 1] do
    let saltBlk := pushU32BE salt blkIdx.toUInt32
    let mut u := hmacSha256 password saltBlk
    let mut t := u
    for _ in [1 : iters] do
      u := hmacSha256 password u
      t := xorBytes t u
    dk := dk ++ t
  return dk.extract 0 dkLen

/-- Pure Lean SHA-1 (used exclusively for RFC 6455 WebSocket Sec-WebSocket-Accept). -/
def sha1 (msg : ByteArray) : ByteArray := Id.run do
  let bitLen : UInt64 := msg.size.toUInt64 * 8
  let rem := (msg.size + 9) % 64
  let padZeros := if rem == 0 then 0 else 64 - rem
  let mut padded := ByteArray.emptyWithCapacity (msg.size + 1 + padZeros + 8)
  padded := padded ++ msg
  padded := padded.push 0x80
  for _ in [0:padZeros] do
    padded := padded.push 0x00
  padded := pushU64BE padded bitLen

  let mut h0 : UInt32 := 0x67452301
  let mut h1 : UInt32 := 0xEFCDAB89
  let mut h2 : UInt32 := 0x98BADCFE
  let mut h3 : UInt32 := 0x10325476
  let mut h4 : UInt32 := 0xC3D2E1F0

  let numBlocks := padded.size / 64
  let mut w : Array UInt32 := Array.replicate 80 0

  for blk in [0:numBlocks] do
    let base := blk * 64
    for i in [0:16] do
      w := w.set! i (readU32BE padded (base + i * 4))
    for i in [16:80] do
      let x := w[i - 3]! ^^^ w[i - 8]! ^^^ w[i - 14]! ^^^ w[i - 16]!
      w := w.set! i (rotl32 x 1)

    let mut a := h0
    let mut b := h1
    let mut c := h2
    let mut d := h3
    let mut e := h4

    for i in [0:80] do
      let (f, k) :=
        if i < 20 then
          ((b &&& c) ||| ((~~~b) &&& d), (0x5A827999 : UInt32))
        else if i < 40 then
          (b ^^^ c ^^^ d, (0x6ED9EBA1 : UInt32))
        else if i < 60 then
          ((b &&& c) ||| (b &&& d) ||| (c &&& d), (0x8F1BBCDC : UInt32))
        else
          (b ^^^ c ^^^ d, (0xCA62C1D6 : UInt32))
      let temp := rotl32 a 5 + f + e + k + w[i]!
      e := d
      d := c
      c := rotl32 b 30
      b := a
      a := temp

    h0 := h0 + a
    h1 := h1 + b
    h2 := h2 + c
    h3 := h3 + d
    h4 := h4 + e

  let mut out := ByteArray.emptyWithCapacity 20
  out := pushU32BE out h0
  out := pushU32BE out h1
  out := pushU32BE out h2
  out := pushU32BE out h3
  out := pushU32BE out h4
  return out

end LeanPDS.Crypto
