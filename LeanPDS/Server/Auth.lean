import Lean.Data.Json
import LeanPDS.Net.Http
import LeanPDS.Crypto.ByteUtils
import LeanPDS.Crypto.Sha256
import LeanPDS.Crypto.Encoding
import LeanPDS.Crypto.EC
import LeanPDS.Crypto.Jwt
import LeanPDS.Storage.Engine

namespace LeanPDS.Server

open LeanPDS.Net
open LeanPDS.Crypto
open LeanPDS.Storage

structure AuthContext where
  account       : AccountRecord
  isAppPassword : Bool := false
  isOAuth       : Bool := false
  scope         : String := "com.atproto.access"

inductive AuthFailure where
  | missing
  | remoteServiceAuth (issDid : String)
  | expired (msg : String)
  | useDpopNonce (freshNonce : String)
  | forbidden (msg : String)
  | invalid (code : String) (msg : String)

/-- Mint a new legacy `accessJwt` + `refreshJwt` pair and `SessionRecord` without touching `PdsState`. -/
def mintLegacySessionRecord
    (jwtSecret : ByteArray)
    (did : String)
    (nowSec : Nat)
    (isAppPassword : Bool := false)
    (appPassName : Option String := none)
    (privileged : Bool := false) : IO (String × String × SessionRecord) := do
  let accessJti := toHex (← randomBytes 16)
  let refreshJti := toHex (← randomBytes 16)
  let accessScope :=
    if !isAppPassword then "com.atproto.access"
    else if privileged then "com.atproto.appPassPrivileged"
    else "com.atproto.appPass"
  let accessPayload := Lean.Json.mkObj [
    ("scope", .str accessScope),
    ("sub", .str did),
    ("iat", .num (Lean.JsonNumber.fromNat nowSec)),
    ("exp", .num (Lean.JsonNumber.fromNat (nowSec + 7200))), -- 2 hours
    ("jti", .str accessJti)
  ]
  let refreshPayload := Lean.Json.mkObj [
    ("scope", .str "com.atproto.refresh"),
    ("sub", .str did),
    ("iat", .num (Lean.JsonNumber.fromNat nowSec)),
    ("exp", .num (Lean.JsonNumber.fromNat (nowSec + 90 * 86400))), -- 90 days
    ("jti", .str refreshJti)
  ]
  let accessJwt := signJwtHS256 jwtSecret "at+jwt" accessPayload
  let refreshJwt := signJwtHS256 jwtSecret "refresh+jwt" refreshPayload
  let sess : SessionRecord := {
    accessJti := accessJti
    refreshJti := refreshJti
    did := did
    isAppPassword := isAppPassword
    appPassName := appPassName
    createdAtSec := nowSec
    revoked := false
  }
  return (accessJwt, refreshJwt, sess)

/-- Mint a new legacy `accessJwt` + `refreshJwt` pair for `did` and record the session in `PdsState`. -/
def mintLegacySession
    (st : PdsState)
    (did : String)
    (nowSec : Nat)
    (isAppPassword : Bool := false)
    (appPassName : Option String := none)
    (privileged : Bool := false) : IO (String × String × PdsState) := do
  let (accessJwt, refreshJwt, sess) ←
    mintLegacySessionRecord st.jwtSecret did nowSec isAppPassword appPassName privileged
  return (accessJwt, refreshJwt, { st with sessions := sess :: st.sessions })

/-- Check HTTP Basic admin credentials (`Authorization: Basic <base64("admin:<adminPassword>")>`). -/
def isAdminRequest (st : PdsState) (req : HttpRequest) : Bool :=
  match req.header? "authorization" with
  | some hdr =>
    if hdr.startsWith "Basic " then
      match base64Decode ((hdr.drop 6).trimAscii.toString) with
      | some raw =>
        let cred := String.fromUTF8Lossy raw
        let expected := "admin:" ++ st.config.adminPassword
        ctEq cred.toUTF8 expected.toUTF8
      | none => false
    else false
  | none => false

/-- Authenticate an incoming XRPC request via either Legacy `Bearer <jwt>` or OAuth 2.1 `DPoP <token>`. -/
def authenticateRequest (st : PdsState) (req : HttpRequest) (nowSec : Nat) :
    Except AuthFailure AuthContext := do
  let some authHdr := req.header? "authorization"
    | throw .missing
  if authHdr.startsWith "Bearer " then
    let token := (authHdr.drop 7).trimAscii.toString
    match verifyJwtHS256 st.jwtSecret token nowSec none with
    | .error e =>
      if e == "ExpiredToken" then throw (.expired "Token has expired")
      else throw (.invalid "InvalidToken" e)
    | .ok payload =>
      let some sub := (payload.getObjValAs? String "sub").toOption
        | throw (.invalid "InvalidToken" "missing sub claim")
      let scope := (payload.getObjValAs? String "scope").toOption.getD "com.atproto.access"
      if scope == "com.atproto.refresh" then
        throw (.invalid "InvalidToken" "refresh token cannot be used as access token")
      let jti := (payload.getObjValAs? String "jti").toOption.getD ""
      if st.sessions.any (fun s => s.accessJti == jti && s.revoked) then
        throw (.invalid "InvalidToken" "session has been revoked")
      let some acc := st.findAccountByDid sub
        | throw (.invalid "AccountNotFound" "account for token not found")
      return {
        account := acc
        isAppPassword := scope.startsWith "com.atproto.appPass"
        isOAuth := false
        scope := scope
      }
  else if authHdr.startsWith "DPoP " then
    let accessToken := (authHdr.drop 5).trimAscii.toString
    let freshNonce := currentDpopNonce st.dpopNonceSeed nowSec
    let some dpopHdr := req.header? "dpop"
      | throw (.invalid "InvalidToken" "missing DPoP proof header")
    let fullHtu := st.config.publicUrl ++ req.path
    let verified ←
      match verifyDpopProof dpopHdr req.method fullHtu nowSec none (some accessToken) with
      | .ok v => pure v
      | .error e => throw (.invalid "InvalidDpopProof" e)
    match verified.nonce with
    | none => throw (.useDpopNonce freshNonce)
    | some n =>
      if !isValidDpopNonce st.dpopNonceSeed nowSec n then
        throw (.useDpopNonce freshNonce)
    let some osess := st.oauthSessions.find? (fun s => s.accessToken == accessToken && !s.revoked)
      | throw (.invalid "InvalidToken" "unknown or revoked OAuth access token")
    if nowSec > osess.expiresAtSec then
      throw (.expired "OAuth access token has expired")
    if !ctEq osess.dpopJkt.toUTF8 verified.jkt.toUTF8 then
      throw (.invalid "InvalidDpopKeyBinding" "DPoP JWK thumbprint does not match bound access token")
    let some acc := st.findAccountByDid osess.did
      | throw (.invalid "AccountNotFound" "account for OAuth token not found")
    return {
      account := acc
      isAppPassword := false
      isOAuth := true
      scope := osess.scope
    }
  else
    throw (.invalid "AuthMissing" "unsupported Authorization scheme")

def authFailureToResponse (fail : AuthFailure) : HttpResponse :=
  match fail with
  | .missing =>
    HttpResponse.xrpcError 401 "AuthMissing" "Authentication Required"
  | .remoteServiceAuth iss =>
    HttpResponse.xrpcError 403 "Forbidden" s!"Federated Service-Auth principal '{iss}' does not own a local account on this PDS"
  | .expired msg =>
    HttpResponse.xrpcError 400 "ExpiredToken" msg
  | .useDpopNonce nonce =>
    HttpResponse.xrpcError 401 "use_dpop_nonce" "Authorization server requires nonce in DPoP proof" [
      ("DPoP-Nonce", nonce),
      ("WWW-Authenticate", "DPoP error=\"use_dpop_nonce\"")
    ]
  | .forbidden msg =>
    HttpResponse.xrpcError 403 "Forbidden" msg
  | .invalid code msg =>
    HttpResponse.xrpcError 401 code msg

/-- Verify account login credentials (accepts main account password OR any named App Password). -/
def verifyAccountLogin (acc : AccountRecord) (password : String) : Option (Bool × Option String × Bool) :=
  if verifyPasswordHash password acc.passwordSaltHex acc.passwordHashHex then
    some (false, none, true)
  else
    match acc.appPasswords.find? (fun ap => verifyPasswordHash password ap.saltHex ap.hashHex) with
    | some ap => some (true, some ap.name, ap.privileged)
    | none => none

end LeanPDS.Server
