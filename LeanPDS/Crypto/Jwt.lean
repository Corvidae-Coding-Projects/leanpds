import Lean.Data.Json
import LeanPDS.Crypto.ByteUtils
import LeanPDS.Crypto.Sha256
import LeanPDS.Crypto.Encoding
import LeanPDS.Crypto.EC

namespace LeanPDS.Crypto

structure ParsedJwt where
  header      : Lean.Json
  payload     : Lean.Json
  signingData : ByteArray
  signature   : ByteArray

def parseJwt (token : String) : Except String ParsedJwt := do
  let parts := token.splitOn "."
  match parts with
  | [hB64, pB64, sB64] =>
    let some hBytes := base64UrlDecode hB64 | throw "invalid base64url in JWT header"
    let some pBytes := base64UrlDecode pB64 | throw "invalid base64url in JWT payload"
    let some sBytes := base64UrlDecode sB64 | throw "invalid base64url in JWT signature"
    let some hStr := String.fromUTF8? hBytes | throw "invalid UTF-8 in JWT header"
    let some pStr := String.fromUTF8? pBytes | throw "invalid UTF-8 in JWT payload"
    let hJson ← Lean.Json.parse hStr
    let pJson ← Lean.Json.parse pStr
    return {
      header := hJson
      payload := pJson
      signingData := (hB64 ++ "." ++ pB64).toUTF8
      signature := sBytes
    }
  | _ => throw "malformed JWT (expected 3 dot-separated segments)"

/-- Sign an HS256 JWT (used for local PDS legacy session accessJwt/refreshJwt). -/
def signJwtHS256 (secret : ByteArray) (typ : String) (payload : Lean.Json) : String :=
  let hdr := Lean.Json.mkObj [("alg", .str "HS256"), ("typ", .str typ)]
  let hB64 := base64UrlEncode hdr.compress.toUTF8
  let pB64 := base64UrlEncode payload.compress.toUTF8
  let signingInput := (hB64 ++ "." ++ pB64).toUTF8
  let sig := hmacSha256 secret signingInput
  hB64 ++ "." ++ pB64 ++ "." ++ base64UrlEncode sig

/-- Verify an HS256 JWT and check expiration (`nowSec`) and optional `typ` / `scope`. -/
def verifyJwtHS256
    (secret : ByteArray)
    (token : String)
    (nowSec : Nat)
    (expectedTyp : Option String := none) : Except String Lean.Json := do
  let jwt ← parseJwt token
  let alg ← jwt.header.getObjValAs? String "alg"
  if alg != "HS256" then throw s!"unexpected JWT alg '{alg}'"
  if let some wantTyp := expectedTyp then
    let gotTyp ← jwt.header.getObjValAs? String "typ"
    if gotTyp != wantTyp then throw s!"unexpected JWT typ '{gotTyp}' (expected '{wantTyp}')"
  let expectedSig := hmacSha256 secret jwt.signingData
  if !ctEq expectedSig jwt.signature then
    throw "InvalidToken: signature mismatch"
  if let .ok exp := jwt.payload.getObjValAs? Nat "exp" then
    if nowSec > exp then
      throw "ExpiredToken"
  return jwt.payload

/-- Sign an asymmetric ES256K or ES256 JWT (used for ATProto Service Auth `getServiceAuth` / AppView proxy,
    and OAuth asymmetric tokens). -/
def signJwtEC (kp : KeyPair) (typ : String) (payload : Lean.Json) (kid : Option String := none) : String :=
  let baseHdr : List (String × Lean.Json) := [
    ("alg", .str kp.curve.jwtAlg),
    ("typ", .str typ)
  ]
  let hdrFields := match kid with
    | some k => baseHdr ++ [("kid", .str k)]
    | none => baseHdr
  let hdr := Lean.Json.mkObj hdrFields
  let hB64 := base64UrlEncode hdr.compress.toUTF8
  let pB64 := base64UrlEncode payload.compress.toUTF8
  let signingInput := (hB64 ++ "." ++ pB64).toUTF8
  let sig := ecdsaSignMsg kp signingInput
  hB64 ++ "." ++ pB64 ++ "." ++ base64UrlEncode sig

/-- Build an ATProto Inter-Service Auth JWT (`com.atproto.server.getServiceAuth` & AppView proxy). -/
def createServiceAuthJwt
    (accountKey : KeyPair)
    (issDid : String)
    (audDid : String)
    (lxm : Option String)
    (nowSec : Nat)
    (ttlSec : Nat := 60)
    (jti : String) : String :=
  let baseClaims : List (String × Lean.Json) := [
    ("iss", .str issDid),
    ("aud", .str audDid),
    ("iat", .num nowSec),
    ("exp", .num (nowSec + ttlSec)),
    ("jti", .str jti)
  ]
  let claims := match lxm with
    | some method => if method.isEmpty then baseClaims else baseClaims ++ [("lxm", .str method)]
    | none => baseClaims
  signJwtEC accountKey "JWT" (Lean.Json.mkObj claims)

def verifyJwtEC (pk : PublicKey) (token : String) (nowSec : Nat) (requireLowS : Bool := false) : Except String Lean.Json := do
  let jwt ← parseJwt token
  let alg ← jwt.header.getObjValAs? String "alg"
  if alg != pk.curve.jwtAlg then
    throw s!"JWT alg '{alg}' does not match public key curve '{pk.curve.jwtAlg}'"
  if !ecdsaVerifyMsg pk jwt.signingData jwt.signature requireLowS then
    throw "ECDSA JWT signature verification failed"
  if let .ok exp := jwt.payload.getObjValAs? Nat "exp" then
    if nowSec > exp then
      throw "ExpiredToken"
  return jwt.payload

/-! ## RFC 9449 OAuth 2.1 DPoP Proof Verification -/

structure VerifiedDpop where
  jkt   : String
  jti   : String
  htm   : String
  htu   : String
  iat   : Nat
  nonce : Option String
  ath   : Option String
  deriving Repr

/-- Verify an ATProto OAuth DPoP proof header (`DPoP: <jwt>`).
    Checks `typ == "dpop+jwt"`, extracts embedded public `jwk`, verifies `ES256`/`ES256K` signature,
    checks `htm` (HTTP method), `htu` (target URL without query/fragment), `iat` freshness,
    optional server `nonce`, and optional `ath` (SHA-256 base64url of access token). -/
def verifyDpopProof
    (dpopJwt : String)
    (expectedMethod : String)
    (expectedHtu : String)
    (nowSec : Nat)
    (expectedNonce : Option String := none)
    (expectedAccessToken : Option String := none) : Except String VerifiedDpop := do
  let jwt ← parseJwt dpopJwt
  let typ ← jwt.header.getObjValAs? String "typ"
  if typ.toLower != "dpop+jwt" then
    throw s!"invalid DPoP typ '{typ}' (expected 'dpop+jwt')"
  let alg ← jwt.header.getObjValAs? String "alg"
  let jwkObj := jwt.header.getObjValD "jwk"
  let some pubKey := PublicKey.fromJwkJson jwkObj
    | throw "invalid or unsupported EC JWK in DPoP header"
  if alg != pubKey.curve.jwtAlg then
    throw s!"DPoP alg '{alg}' mismatch with JWK curve"
  -- Note: Browser WebCrypto ES256 signatures do not normalize low-S, so requireLowS := false
  if !ecdsaVerifyMsg pubKey jwt.signingData jwt.signature false then
    throw "invalid DPoP cryptographic signature"

  let jti ← jwt.payload.getObjValAs? String "jti"
  let htm ← jwt.payload.getObjValAs? String "htm"
  let htu ← jwt.payload.getObjValAs? String "htu"
  let iat ← jwt.payload.getObjValAs? Nat "iat"

  if htm.toUpper != expectedMethod.toUpper then
    throw s!"DPoP htm mismatch: got '{htm}', expected '{expectedMethod}'"
  -- RFC 9449 §4.3 item 7: compare target URI without query and fragment parts
  let stripQF (u : String) := (((u.splitOn "?").headD u).splitOn "#").headD u
  if !expectedHtu.isEmpty && stripQF htu != stripQF expectedHtu then
    throw s!"DPoP htu mismatch: got '{htu}', expected '{stripQF expectedHtu}'"
  if iat > nowSec + 120 || nowSec > iat + 300 then
    throw "DPoP proof iat outside acceptable clock window"

  let gotNonce := (jwt.payload.getObjValAs? String "nonce").toOption
  if let some wantN := expectedNonce then
    if gotNonce != some wantN then
      throw "use_dpop_nonce"

  let gotAth := (jwt.payload.getObjValAs? String "ath").toOption
  if let some tok := expectedAccessToken then
    let wantAth := base64UrlEncode (sha256 tok.toUTF8)
    if gotAth != some wantAth then
      throw "DPoP ath mismatch with access token"

  return {
    jkt := pubKey.jwkThumbprint
    jti := jti
    htm := htm
    htu := htu
    iat := iat
    nonce := gotNonce
    ath := gotAth
  }

/-- Verify OAuth 2.1 PKCE `S256` (`BASE64URL(SHA256(code_verifier)) == code_challenge`). -/
def verifyPkceS256 (codeVerifier codeChallenge : String) : Bool :=
  let computed := base64UrlEncode (sha256 codeVerifier.toUTF8)
  ctEq computed.toUTF8 codeChallenge.toUTF8

end LeanPDS.Crypto
