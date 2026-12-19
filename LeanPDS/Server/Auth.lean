import Lean.Data.Json
import LeanPDS.Net.Http
import LeanPDS.Crypto.ByteUtils
import LeanPDS.Crypto.Sha256
import LeanPDS.Crypto.Encoding
import LeanPDS.Crypto.EC
import LeanPDS.Crypto.Jwt
import LeanPDS.ATProto.Lexicon
import LeanPDS.Storage.Engine

namespace LeanPDS.Server

open LeanPDS.Net
open LeanPDS.Crypto
open LeanPDS.ATProto
open LeanPDS.Storage

structure AuthContext where
  account       : AccountRecord
  isAppPassword : Bool := false
  isPrivileged  : Bool := true
  isOAuth       : Bool := false
  scope         : String := "com.atproto.access"

inductive AuthFailure where
  | missing
  | remoteServiceAuth (issDid : String)
  | expired (msg : String)
  | useDpopNonce (freshNonce : String)
  | accountTakedown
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
    privileged := !isAppPassword || privileged
    createdAtSec := nowSec
    revoked := false
  }
  return (accessJwt, refreshJwt, sess)

/-- Mint a new legacy `accessJwt` + `refreshJwt` pair for `did` and record the session in `PdsState` in `O(1)`. -/
def mintLegacySession
    (st : PdsState)
    (did : String)
    (nowSec : Nat)
    (isAppPassword : Bool := false)
    (appPassName : Option String := none)
    (privileged : Bool := false) : IO (String × String × PdsState) := do
  let (accessJwt, refreshJwt, sess) ←
    mintLegacySessionRecord st.jwtSecret did nowSec isAppPassword appPassName privileged
  return (accessJwt, refreshJwt, st.insertSession sess)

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

/-- Parse query-style modifiers on an ATProto granular OAuth scope token (e.g. `?action=create&action=update`). -/
private def parseScopeParams (qs : String) : List (String × String) :=
  if qs.isEmpty then []
  else
    (qs.splitOn "&").filterMap fun kv =>
      match kv.splitOn "=" with
      | k :: v :: _ => some (urlDecode k, urlDecode v)
      | _ => none

private def scopeMimeMatches (pattern mime : String) : Bool :=
  let pat := ((pattern.splitOn ";").headD "").trimAscii.toString.toLower
  let m := ((mime.splitOn ";").headD "").trimAscii.toString.toLower
  if pat == "*/*" || pat == "*" then true
  else if pat.endsWith "/*" then
    let pref := (pat.dropEnd 1).toString
    m.startsWith pref
  else pat == m

/-- Expand an ATProto OAuth 2.1 scope string (including `repo:...`, `rpc:...`, `blob:...`, `account:...`,
    `identity:...`, and `include:<permission-set-nsid>`) into normalized `Lexicon.PermissionEntry` rules. -/
def expandOAuthScopePermissions
    (lookupLex : String → Option Lean.Json)
    (scope : String) : (Bool × List Lexicon.PermissionEntry) := Id.run do
  let tokens := (scope.splitOn " ").filter (fun s => !s.isEmpty)
  let hasGeneric := tokens.any (· == "transition:generic")
  let mut entries : List Lexicon.PermissionEntry := []
  for tok in tokens do
    let (headPart, qsPart) :=
      match tok.splitOn "?" with
      | [h] => (h, "")
      | h :: rest => (h, "?".intercalate rest)
      | [] => ("", "")
    let qParams := parseScopeParams qsPart
    let qVals (k : String) : List String :=
      (qParams.filterMap fun (pk, pv) => if pk == k then some pv else none).flatMap (·.splitOn ",")

    if headPart == "transition:chat.bsky" then
      entries := entries ++ [{ resource := "rpc", lxms := ["chat.bsky.*"] }]
    else if headPart == "transition:email" then
      entries := entries ++ [{ resource := "account", collections := ["email"], actions := ["read"] }]
    else if headPart.startsWith "include:" then
      let psNsid := (headPart.drop 8).toString
      let audOverride := (qVals "aud").head?
      if let some sch := lookupLex psNsid then
        let psEntries := Lexicon.extractPermissionEntries sch
        let mapped := psEntries.map fun e =>
          if e.inheritAud && audOverride.isSome then { e with aud := audOverride } else e
        entries := entries ++ mapped
    else if headPart.startsWith "repo:" then
      let col := (headPart.drop 5).toString
      let acts := let a := qVals "action"; if a.isEmpty then ["create", "update", "delete"] else a
      entries := entries ++ [{ resource := "repo", collections := [col], actions := acts }]
    else if headPart == "repo" then
      let cols := let c := qVals "collection"; if c.isEmpty then ["*"] else c
      let acts := let a := qVals "action"; if a.isEmpty then ["create", "update", "delete"] else a
      entries := entries ++ [{ resource := "repo", collections := cols, actions := acts }]
    else if headPart.startsWith "rpc:" then
      let lxm := (headPart.drop 4).toString
      let audOpt := (qVals "aud").head?
      entries := entries ++ [{ resource := "rpc", lxms := [lxm], aud := audOpt }]
    else if headPart == "rpc" then
      let lxms := let l := qVals "lxm"; if l.isEmpty then ["*"] else l
      let audOpt := (qVals "aud").head?
      entries := entries ++ [{ resource := "rpc", lxms := lxms, aud := audOpt }]
    else if headPart.startsWith "blob:" then
      let mimePat := (headPart.drop 5).toString
      entries := entries ++ [{ resource := "blob", accept := [mimePat] }]
    else if headPart == "blob" then
      let accs := let a := qVals "accept"; if a.isEmpty then ["*/*"] else a
      entries := entries ++ [{ resource := "blob", accept := accs }]
    else if headPart.startsWith "account:" then
      let attr := (headPart.drop 8).toString
      let acts := let a := qVals "action"; if a.isEmpty then ["read"] else a
      entries := entries ++ [{ resource := "account", collections := [attr], actions := acts }]
    else if headPart.startsWith "identity:" then
      let attr := (headPart.drop 9).toString
      entries := entries ++ [{ resource := "identity", collections := [attr], actions := ["manage"] }]
  return (hasGeneric, entries)

/-- Check whether an authenticated context is permitted to perform a repository write (`create` | `update` | `delete`) on `collection`. -/
def authAllowsRepoAction
    (lookupLex : String → Option Lean.Json)
    (ctx : AuthContext)
    (collection action : String) : Bool :=
  if !ctx.isOAuth then true
  else
    let (hasGen, entries) := expandOAuthScopePermissions lookupLex ctx.scope
    if hasGen then true
    else
      entries.any fun e =>
        (e.resource == "repo" &&
         (e.collections.any (fun c => c == "*" || c == collection)) &&
         (e.actions.isEmpty || e.actions.any (fun a => a == "*" || a == action))) ||
        (e.resource == "account" && e.collections.any (· == "repo") && e.actions.any (· == "manage"))

/-- Check whether an authenticated context is permitted to upload a blob of `mimeType`. -/
def authAllowsBlobMime
    (lookupLex : String → Option Lean.Json)
    (ctx : AuthContext)
    (mimeType : String) : Bool :=
  if !ctx.isOAuth then true
  else
    let (hasGen, entries) := expandOAuthScopePermissions lookupLex ctx.scope
    if hasGen then true
    else
      entries.any fun e =>
        e.resource == "blob" &&
        (e.accept.isEmpty || e.accept.any (fun pat => scopeMimeMatches pat mimeType))

/-- Check whether an authenticated context is permitted to invoke an XRPC method `lxm` (including `chat.bsky.*`). -/
def authAllowsRpcMethod
    (lookupLex : String → Option Lean.Json)
    (ctx : AuthContext)
    (lxm : String) : Bool :=
  if !ctx.isOAuth then true
  else
    let (hasGen, entries) := expandOAuthScopePermissions lookupLex ctx.scope
    let matchesEntry := entries.any fun e =>
      e.resource == "rpc" &&
      e.lxms.any (fun pat =>
        pat == "*" || pat == lxm ||
        (pat.endsWith ".*" && lxm.startsWith ((pat.dropEnd 1).toString)))
    if lxm.startsWith "chat.bsky." then
      matchesEntry
    else
      hasGen || matchesEntry

def authAllowsEmailRead (lookupLex : String → Option Lean.Json) (ctx : AuthContext) : Bool :=
  if !ctx.isOAuth then true
  else
    let (hasGen, entries) := expandOAuthScopePermissions lookupLex ctx.scope
    hasGen || entries.any (fun e => e.resource == "account" && e.collections.any (fun c => c == "email" || c == "*"))

def authAllowsIdentityHandle (lookupLex : String → Option Lean.Json) (ctx : AuthContext) : Bool :=
  if !ctx.isOAuth then true
  else
    let (hasGen, entries) := expandOAuthScopePermissions lookupLex ctx.scope
    hasGen || entries.any (fun e => e.resource == "identity" && e.collections.any (fun c => c == "handle" || c == "*"))

/-- Check whether an OAuth scope string grants access to `chat.bsky.*`. -/
def oauthScopeAllowsChat (scope : String) : Bool :=
  let parts := scope.splitOn " "
  parts.any (fun s =>
    s == "transition:chat.bsky" ||
    s.startsWith "rpc:chat.bsky." ||
    s == "rpc:*")

/-- Authenticate an incoming XRPC request via either Legacy `Bearer <jwt>` or OAuth 2.1 `DPoP <token>` using `O(1)` `HashMap` lookups. -/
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
      if let some sr := st.sessionByAccess.get? jti then
        if sr.revoked then
          throw (.invalid "InvalidToken" "session has been revoked")
      let some acc := st.findAccountByDid sub
        | throw (.invalid "AccountNotFound" "account for token not found")
      if acc.status == some "takendown" then
        throw .accountTakedown
      let isApp := scope.startsWith "com.atproto.appPass"
      let isPriv := !isApp || scope == "com.atproto.appPassPrivileged"
      return {
        account := acc
        isAppPassword := isApp
        isPrivileged := isPriv
        isOAuth := false
        scope := scope
      }
  else if authHdr.startsWith "DPoP " then
    let accessToken := (authHdr.drop 5).trimAscii.toString
    let freshNonce := currentDpopNonce st.dpopNonceSeed nowSec
    let some dpopHdr := req.header? "dpop"
      | throw (.invalid "InvalidToken" "missing DPoP proof header")
    let effectiveMethod := if req.method == "HEAD" then "GET" else req.method
    let fullHtu := st.config.publicUrl ++ req.path
    let verified ←
      match verifyDpopProof dpopHdr effectiveMethod fullHtu nowSec none (some accessToken) with
      | .ok v => pure v
      | .error e => throw (.invalid "InvalidDpopProof" e)
    match verified.nonce with
    | none => throw (.useDpopNonce freshNonce)
    | some n =>
      if !isValidDpopNonce st.dpopNonceSeed nowSec n then
        throw (.useDpopNonce freshNonce)
    let some osess := st.oauthByAccess.get? accessToken
      | throw (.invalid "InvalidToken" "unknown or revoked OAuth access token")
    if osess.revoked then
      throw (.invalid "InvalidToken" "OAuth access token has been revoked")
    if nowSec > osess.expiresAtSec then
      throw (.expired "OAuth access token has expired")
    if !ctEq osess.dpopJkt.toUTF8 verified.jkt.toUTF8 then
      throw (.invalid "InvalidDpopKeyBinding" "DPoP JWK thumbprint does not match bound access token")
    let some acc := st.findAccountByDid osess.did
      | throw (.invalid "AccountNotFound" "account for OAuth token not found")
    if acc.status == some "takendown" then
      throw .accountTakedown
    return {
      account := acc
      isAppPassword := false
      isPrivileged := true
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
  | .accountTakedown =>
    HttpResponse.xrpcError 401 "AccountTakedown" "Account has been taken down"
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
