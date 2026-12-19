import Std.Sync.Mutex
import Lean.Data.Json
import LeanPDS.Net.Http
import LeanPDS.Crypto.ByteUtils
import LeanPDS.Crypto.Sha256
import LeanPDS.Crypto.Encoding
import LeanPDS.Crypto.EC
import LeanPDS.Crypto.Jwt
import LeanPDS.Storage.Engine
import LeanPDS.Server.Auth

namespace LeanPDS.Server

open LeanPDS.Net
open LeanPDS.Crypto
open LeanPDS.Storage

/-- RFC 9728 `/.well-known/oauth-protected-resource` required by ATProto OAuth clients. -/
def handleOAuthProtectedResource (st : PdsState) : HttpResponse :=
  HttpResponse.json 200 (Lean.Json.mkObj [
    ("resource", .str st.config.publicUrl),
    ("authorization_servers", .arr #[.str st.config.publicUrl]),
    ("scopes_supported", .arr #[]),
    ("bearer_methods_supported", .arr #[.str "header"]),
    ("resource_documentation", .str "https://atproto.com")
  ])

/-- RFC 8414 `/.well-known/oauth-authorization-server` compliant with the ATProto OAuth 2.1 Profile. -/
def handleOAuthAuthServerMeta (st : PdsState) : HttpResponse :=
  let base := st.config.publicUrl
  HttpResponse.json 200 (Lean.Json.mkObj [
    ("issuer", .str base),
    ("request_parameter_supported", .bool true),
    ("request_uri_parameter_supported", .bool true),
    ("require_request_uri_registration", .bool true),
    ("scopes_supported", .arr #[
      .str "atproto",
      .str "transition:generic",
      .str "transition:chat.bsky"
    ]),
    ("subject_types_supported", .arr #[.str "public"]),
    ("response_types_supported", .arr #[.str "code"]),
    ("response_modes_supported", .arr #[.str "query", .str "fragment", .str "form_post"]),
    ("grant_types_supported", .arr #[.str "authorization_code", .str "refresh_token"]),
    ("code_challenge_methods_supported", .arr #[.str "S256"]),
    ("ui_locales_supported", .arr #[.str "en-US", .str "en"]),
    ("display_values_supported", .arr #[.str "page", .str "popup", .str "touch"]),
    ("authorization_response_iss_parameter_supported", .bool true),
    (" client_id_metadata_document_supported".trimAscii.toString, .bool true),
    ("dpop_signing_alg_values_supported", .arr #[.str "ES256", .str "ES256K"]),
    ("require_pushed_authorization_requests", .bool true),
    ("authorization_endpoint", .str s!"{base}/oauth/authorize"),
    ("token_endpoint", .str s!"{base}/oauth/token"),
    ("jwks_uri", .str s!"{base}/oauth/jwks"),
    ("pushed_authorization_request_endpoint", .str s!"{base}/oauth/par"),
    ("revocation_endpoint", .str s!"{base}/oauth/revoke"),
    ("token_endpoint_auth_methods_supported", .arr #[.str "none", .str "private_key_jwt"]),
    ("token_endpoint_auth_signing_alg_values_supported", .arr #[.str "ES256", .str "ES256K"])
  ])

/-- Serve `/oauth/jwks` containing the PDS OAuth server public JWK. -/
def handleOAuthJwks (st : PdsState) : HttpResponse :=
  let jwk := st.oauthKey.pubKey.toJwkJson (some "leanpds-oauth-1")
  HttpResponse.json 200 (Lean.Json.mkObj [
    ("keys", .arr #[jwk])
  ])

private def parseFormBody (req : HttpRequest) : List (String × String) :=
  let ct := ((req.header? "content-type").getD "").toLower
  if (ct.splitOn "application/json").length > 1 then
    match req.jsonBody with
    | .ok (.obj kvs) =>
      kvs.toList.filterMap fun (k, v) =>
        match v.getStr? with
        | .ok s => some (k, s)
        | .error _ => none
    | _ => []
  else
    parseQueryString (String.fromUTF8Lossy req.body)

/-- `POST /oauth/par` — Pushed Authorization Request with mandatory DPoP + rotating `DPoP-Nonce`. -/
def handleOAuthPar (stMutex : Std.Mutex PdsState) (req : HttpRequest) : IO HttpResponse := do
  let nowUs ← LeanPDS.Net.nowMicros
  let nowSec := (nowUs / 1000000).toNat
  let st ← stMutex.atomically get
  let freshNonce := currentDpopNonce st.dpopNonceSeed nowSec

  let some dpopHdr := req.header? "dpop"
    | return HttpResponse.json 400 (Lean.Json.mkObj [
        ("error", .str "invalid_dpop_proof"),
        ("error_description", .str "DPoP proof header is required")
      ]) [("DPoP-Nonce", freshNonce)]

  let expectedParHtu := st.config.publicUrl ++ "/oauth/par"
  let dpop ←
    match verifyDpopProof dpopHdr "POST" expectedParHtu nowSec none none with
    | .ok v => pure v
    | .error e =>
      return HttpResponse.json 400 (Lean.Json.mkObj [
        ("error", .str "invalid_dpop_proof"),
        ("error_description", .str e)
      ]) [("DPoP-Nonce", freshNonce)]

  match dpop.nonce with
  | none =>
    return HttpResponse.json 400 (Lean.Json.mkObj [
      ("error", .str "use_dpop_nonce"),
      ("error_description", .str "Authorization server requires nonce in DPoP proof")
    ]) [("DPoP-Nonce", freshNonce)]
  | some n =>
    if !isValidDpopNonce st.dpopNonceSeed nowSec n then
      return HttpResponse.json 400 (Lean.Json.mkObj [
        ("error", .str "use_dpop_nonce"),
        ("error_description", .str "Stale or invalid DPoP nonce")
      ]) [("DPoP-Nonce", freshNonce)]

  let form := parseFormBody req
  let getParam (k : String) := (form.find? (fun (fk, _) => fk == k)).map (·.2)
  let some clientId := getParam "client_id"
    | return HttpResponse.json 400 (Lean.Json.mkObj [("error", .str "invalid_request"), ("error_description", .str "missing client_id")]) [("DPoP-Nonce", freshNonce)]
  let some redirectUri := getParam "redirect_uri"
    | return HttpResponse.json 400 (Lean.Json.mkObj [("error", .str "invalid_request"), ("error_description", .str "missing redirect_uri")]) [("DPoP-Nonce", freshNonce)]
  let some codeChallenge := getParam "code_challenge"
    | return HttpResponse.json 400 (Lean.Json.mkObj [("error", .str "invalid_request"), ("error_description", .str "missing PKCE code_challenge")]) [("DPoP-Nonce", freshNonce)]
  let method := (getParam "code_challenge_method").getD "S256"
  if method != "S256" then
    return HttpResponse.json 400 (Lean.Json.mkObj [("error", .str "invalid_request"), ("error_description", .str "PKCE S256 is required")]) [("DPoP-Nonce", freshNonce)]

  let scope := (getParam "scope").getD "atproto transition:generic"
  let stateParam := (getParam "state").getD ""
  let loginHint := getParam "login_hint"
  let reqId := toHex (← randomBytes 16)
  let requestUri := s!"urn:ietf:params:oauth:request_uri:{reqId}"

  let parRec : OAuthParRecord := {
    requestUri := requestUri
    clientId := clientId
    redirectUri := redirectUri
    scope := scope
    state := stateParam
    codeChallenge := codeChallenge
    codeChallengeMethod := method
    dpopJkt := dpop.jkt
    loginHint := loginHint
    createdAtSec := nowSec
  }
  stMutex.atomically do
    modify fun s => { s with oauthPars := parRec :: s.oauthPars }

  return HttpResponse.json 201 (Lean.Json.mkObj [
    ("request_uri", .str requestUri),
    ("expires_in", .num 300)
  ]) [("DPoP-Nonce", freshNonce)]

private def htmlEscape (s : String) : String :=
  (((s.replace "&" "&amp;").replace "<" "&lt;").replace ">" "&gt;").replace "\"" "&quot;"

/-- `GET / POST /oauth/authorize` — HTML5 Authorization & Sign-In UI for Bluesky OAuth clients. -/
def handleOAuthAuthorize (stMutex : Std.Mutex PdsState) (req : HttpRequest) : IO HttpResponse := do
  let nowUs ← LeanPDS.Net.nowMicros
  let nowSec := (nowUs / 1000000).toNat
  let st ← stMutex.atomically get

  if req.method == "GET" then
    let reqUri := (req.query? "request_uri").getD ""
    let some par := st.oauthPars.find? (fun p => p.requestUri == reqUri)
      | return HttpResponse.html 400 "<h1>Invalid or expired OAuth request_uri</h1>"
    let hint := htmlEscape (par.loginHint.getD "")
    let page :=
      "<!doctype html><html><head><meta charset=\"utf-8\"><meta name=\"viewport\" content=\"width=device-width,initial-scale=1\">" ++
      "<title>Sign in — LeanPDS (ATProto)</title>" ++
      "<style>body{font-family:system-ui,-apple-system,sans-serif;background:#0b1020;color:#e8eefc;display:flex;justify-content:center;align-items:center;min-height:100vh;margin:0}" ++
      ".card{background:#141c33;border:1px solid #28365e;border-radius:14px;padding:28px;max-width:420px;width:90%;box-shadow:0 16px 40px rgba(0,0,0,.45)}" ++
      "h1{font-size:1.25rem;margin:0 0 8px}p{color:#9fb0d9;font-size:.9rem;line-height:1.4}" ++
      "label{display:block;margin-top:14px;font-size:.85rem;color:#b8c7ec}input{width:100%;box-sizing:border-box;margin-top:6px;padding:10px 12px;border-radius:8px;border:1px solid #324475;background:#0d1326;color:#fff;font-size:.95rem}" ++
      "button{margin-top:20px;width:100%;padding:11px;border-radius:8px;border:0;background:#2563eb;color:#fff;font-weight:600;font-size:.95rem;cursor:pointer}button:hover{background:#1d4ed8}" ++
      ".badge{display:inline-block;background:#1e293b;color:#60a5fa;font-size:.75rem;padding:3px 8px;border-radius:99px;margin-bottom:10px}</style></head><body>" ++
      "<div class=\"card\"><span class=\"badge\">Formally Verified Lean 4 PDS</span>" ++
      s!"<h1>Authorize Bluesky Client</h1><p>Client: <strong>{htmlEscape par.clientId}</strong><br>Scopes: <code>{htmlEscape par.scope}</code></p>" ++
      "<form method=\"POST\" action=\"/oauth/authorize\">" ++
      s!"<input type=\"hidden\" name=\"request_uri\" value=\"{htmlEscape par.requestUri}\">" ++
      s!"<label>Handle, DID, or Email<input name=\"identifier\" value=\"{hint}\" required autofocus></label>" ++
      "<label>Password<input type=\"password\" name=\"password\" required></label>" ++
      "<button type=\"submit\">Sign In &amp; Authorize</button></form></div></body></html>"
    return HttpResponse.html 200 page
  else
    let form := parseFormBody req
    let getP (k : String) := (form.find? (fun (fk, _) => fk == k)).map (·.2)
    let reqUri := (getP "request_uri").getD ((req.query? "request_uri").getD "")
    let ident := (getP "identifier").getD ""
    let pass := (getP "password").getD ""
    let some _par := st.oauthPars.find? (fun p => p.requestUri == reqUri)
      | return HttpResponse.html 400 "<h1>Invalid or expired OAuth request_uri</h1>"
    let some acc := st.findAccountByIdentifier ident
      | return HttpResponse.html 401 "<h1>Invalid handle or password</h1>"
    let some _ := verifyAccountLogin acc pass
      | return HttpResponse.html 401 "<h1>Invalid handle or password</h1>"

    let code := "cod-" ++ toHex (← randomBytes 20)
    let consumed ← stMutex.atomically do
      let s ← get
      let some livePar := s.oauthPars.find? (fun p => p.requestUri == reqUri)
        | return none
      let codeRec : OAuthCodeRecord := {
        code := code
        did := acc.did
        clientId := livePar.clientId
        redirectUri := livePar.redirectUri
        scope := livePar.scope
        codeChallenge := livePar.codeChallenge
        dpopJkt := livePar.dpopJkt
        createdAtSec := nowSec
      }
      set {
        s with
        oauthPars := s.oauthPars.filter (fun p => p.requestUri != reqUri)
        oauthCodes := codeRec :: s.oauthCodes
      }
      return some livePar
    let some livePar := consumed
      | return HttpResponse.html 400 "<h1>Invalid or expired OAuth request_uri</h1>"

    let sep := if (livePar.redirectUri.splitOn "?").length > 1 then "&" else "?"
    let mut loc := s!"{livePar.redirectUri}{sep}code={urlEncode code}&iss={urlEncode st.config.publicUrl}"
    if !livePar.state.isEmpty then
      loc := loc ++ s!"&state={urlEncode livePar.state}"
    return HttpResponse.redirect loc 303

/-- `POST /oauth/token` — Authorization Code (+ PKCE S256) & Refresh Token exchange with DPoP binding. -/
def handleOAuthToken (stMutex : Std.Mutex PdsState) (req : HttpRequest) : IO HttpResponse := do
  let nowUs ← LeanPDS.Net.nowMicros
  let nowSec := (nowUs / 1000000).toNat
  let st ← stMutex.atomically get
  let freshNonce := currentDpopNonce st.dpopNonceSeed nowSec

  let some dpopHdr := req.header? "dpop"
    | return HttpResponse.json 400 (Lean.Json.mkObj [("error", .str "invalid_dpop_proof")]) [("DPoP-Nonce", freshNonce)]

  let expectedTokenHtu := st.config.publicUrl ++ "/oauth/token"
  let dpop ←
    match verifyDpopProof dpopHdr "POST" expectedTokenHtu nowSec none none with
    | .ok v => pure v
    | .error e =>
      return HttpResponse.json 400 (Lean.Json.mkObj [
        ("error", .str "invalid_dpop_proof"),
        ("error_description", .str e)
      ]) [("DPoP-Nonce", freshNonce)]

  match dpop.nonce with
  | none =>
    return HttpResponse.json 400 (Lean.Json.mkObj [("error", .str "use_dpop_nonce")]) [("DPoP-Nonce", freshNonce)]
  | some n =>
    if !isValidDpopNonce st.dpopNonceSeed nowSec n then
      return HttpResponse.json 400 (Lean.Json.mkObj [("error", .str "use_dpop_nonce")]) [("DPoP-Nonce", freshNonce)]

  let form := parseFormBody req
  let getP (k : String) := (form.find? (fun (fk, _) => fk == k)).map (·.2)
  let grantType := (getP "grant_type").getD ""

  if grantType == "authorization_code" then
    let code := (getP "code").getD ""
    let verifier := (getP "code_verifier").getD ""
    let accessTok := "oat-" ++ toHex (← randomBytes 24)
    let refreshTok := "ort-" ++ toHex (← randomBytes 24)
    let exchRes ← stMutex.atomically do
      let s ← get
      let some codeRec := s.oauthCodes.find? (fun c => c.code == code)
        | return Except.error ("invalid_grant", "unknown authorization code")
      if nowSec > codeRec.createdAtSec + 300 then
        return Except.error ("invalid_grant", "authorization code expired")
      if !verifyPkceS256 verifier codeRec.codeChallenge then
        return Except.error ("invalid_grant", "PKCE S256 verification failed")
      if !ctEq codeRec.dpopJkt.toUTF8 dpop.jkt.toUTF8 then
        return Except.error ("invalid_dpop_proof", "DPoP key mismatch with PAR")
      let sess : OAuthSessionRecord := {
        accessToken := accessTok
        refreshToken := refreshTok
        did := codeRec.did
        clientId := codeRec.clientId
        scope := codeRec.scope
        dpopJkt := dpop.jkt
        expiresAtSec := nowSec + 7200
        revoked := false
      }
      set {
        s with
        oauthCodes := s.oauthCodes.filter (fun c => c.code != code)
        oauthSessions := sess :: s.oauthSessions
      }
      return Except.ok codeRec
    match exchRes with
    | .error (errCode, errDesc) =>
      return HttpResponse.json 400 (Lean.Json.mkObj [("error", .str errCode), ("error_description", .str errDesc)]) [("DPoP-Nonce", freshNonce)]
    | .ok codeRec =>
      return HttpResponse.json 200 (Lean.Json.mkObj [
        ("access_token", .str accessTok),
        ("token_type", .str "DPoP"),
        ("expires_in", .num 7200),
        ("refresh_token", .str refreshTok),
        ("scope", .str codeRec.scope),
        ("sub", .str codeRec.did)
      ]) [("DPoP-Nonce", freshNonce), ("Cache-Control", "no-store")]

  else if grantType == "refresh_token" then
    let rtok := (getP "refresh_token").getD ""
    let newAccess := "oat-" ++ toHex (← randomBytes 24)
    let newRefresh := "ort-" ++ toHex (← randomBytes 24)
    let rotRes ← stMutex.atomically do
      let s ← get
      let some oldSess := s.oauthSessions.find? (fun x => x.refreshToken == rtok && !x.revoked)
        | return Except.error "invalid_grant"
      if !ctEq oldSess.dpopJkt.toUTF8 dpop.jkt.toUTF8 then
        return Except.error "invalid_dpop_proof"
      let newSess : OAuthSessionRecord := {
        oldSess with
        accessToken := newAccess
        refreshToken := newRefresh
        expiresAtSec := nowSec + 7200
      }
      set {
        s with
        oauthSessions := newSess :: (s.oauthSessions.filter (fun x => x.refreshToken != rtok))
      }
      return Except.ok newSess
    match rotRes with
    | .error errCode =>
      return HttpResponse.json 400 (Lean.Json.mkObj [("error", .str errCode)]) [("DPoP-Nonce", freshNonce)]
    | .ok newSess =>
      return HttpResponse.json 200 (Lean.Json.mkObj [
        ("access_token", .str newAccess),
        ("token_type", .str "DPoP"),
        ("expires_in", .num 7200),
        ("refresh_token", .str newRefresh),
        ("scope", .str newSess.scope),
        ("sub", .str newSess.did)
      ]) [("DPoP-Nonce", freshNonce), ("Cache-Control", "no-store")]

  else
    return HttpResponse.json 400 (Lean.Json.mkObj [("error", .str "unsupported_grant_type")]) [("DPoP-Nonce", freshNonce)]

def handleOAuthRevoke (stMutex : Std.Mutex PdsState) (req : HttpRequest) : IO HttpResponse := do
  let form := parseFormBody req
  if let some (_, tok) := form.find? (fun (k, _) => k == "token") then
    stMutex.atomically do
      modify fun s => {
        s with
        oauthSessions := s.oauthSessions.map fun os =>
          if os.accessToken == tok || os.refreshToken == tok then { os with revoked := true } else os
      }
  return HttpResponse.json 200 (Lean.Json.mkObj [])

end LeanPDS.Server
