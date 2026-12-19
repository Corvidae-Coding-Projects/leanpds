import Std.Sync.Mutex
import Lean.Data.Json
import LeanPDS.Net.Http
import LeanPDS.Crypto.ByteUtils
import LeanPDS.Crypto.Sha256
import LeanPDS.Crypto.Encoding
import LeanPDS.Crypto.EC
import LeanPDS.Crypto.Jwt
import LeanPDS.Storage.Engine
import LeanPDS.Server.RateLimit
import LeanPDS.Server.Auth
import LeanPDS.Server.Identity
import LeanPDS.Server.LexiconGarden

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
      .str "transition:chat.bsky",
      .str "transition:email",
      .str "repo:*",
      .str "rpc:*",
      .str "blob:*/*",
      .str "account:email",
      .str "account:repo",
      .str "account:status",
      .str "identity:handle",
      .str "identity:*",
      .str "include:*"
    ]),
    ("subject_types_supported", .arr #[.str "public"]),
    ("response_types_supported", .arr #[.str "code"]),
    ("response_modes_supported", .arr #[.str "query", .str "fragment"]),
    ("grant_types_supported", .arr #[.str "authorization_code", .str "refresh_token"]),
    ("code_challenge_methods_supported", .arr #[.str "S256"]),
    ("ui_locales_supported", .arr #[.str "en-US", .str "en"]),
    ("display_values_supported", .arr #[.str "page", .str "popup", .str "touch"]),
    ("authorization_response_iss_parameter_supported", .bool true),
    ("client_id_metadata_document_supported", .bool true),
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

/-- Reject dangerous `javascript:` / `data:` / `vbscript:` redirect URIs while permitting
    `https://`, loopback `http://127.0.0.1` / `http://localhost`, and RFC 8252 native custom schemes. -/
private def isSafeRedirectUri (uri : String) : Bool :=
  let u := uri.trimAscii.toString
  let ul := u.toLower
  if u.isEmpty || ul.startsWith "javascript:" || ul.startsWith "data:" || ul.startsWith "vbscript:" then
    false
  else if ul.startsWith "https://" then
    u.length > 8
  else if ul.startsWith "http://" then
    ul.startsWith "http://localhost" || ul.startsWith "http://127.0.0.1" || ul.startsWith "http://[::1]"
  else
    match ul.splitOn ":" with
    | scheme :: _ :: _ =>
      !scheme.isEmpty && scheme.toList.all (fun c => ('a' ≤ c && c ≤ 'z') || ('0' ≤ c && c ≤ '9') || c == '+' || c == '.' || c == '-')
    | _ => false

/-- Atomically check and record a DPoP proof `jti` to block proof replay within the 10-minute window. -/
private def recordAndCheckDpopJti (stMutex : Std.Mutex PdsState) (jti : String) (nowSec : Nat) : IO Bool := do
  if jti.isEmpty then return false
  stMutex.atomically do
    let s ← get
    if let some seenAt := s.usedDpopJtis.get? jti then
      if nowSec <= seenAt + 600 then
        return false
    let mut map := s.usedDpopJtis
    if map.size > 8192 then
      let mut pruned : Std.HashMap String Nat := {}
      for (k, ts) in map.toList do
        if nowSec <= ts + 600 then
          pruned := pruned.insert k ts
      map := pruned
    set { s with usedDpopJtis := map.insert jti nowSec }
    return true

/-- `POST /oauth/par` — Pushed Authorization Request with mandatory DPoP + rotating `DPoP-Nonce` + `jti` anti-replay. -/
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

  if !(← recordAndCheckDpopJti stMutex dpop.jti nowSec) then
    return HttpResponse.json 400 (Lean.Json.mkObj [
      ("error", .str "invalid_dpop_proof"),
      ("error_description", .str "DPoP proof jti replay detected")
    ]) [("DPoP-Nonce", freshNonce)]

  let form := parseFormBody req
  let getParam (k : String) := (form.find? (fun (fk, _) => fk == k)).map (·.2)
  let some clientId := getParam "client_id"
    | return HttpResponse.json 400 (Lean.Json.mkObj [("error", .str "invalid_request"), ("error_description", .str "missing client_id")]) [("DPoP-Nonce", freshNonce)]
  let some redirectUri := getParam "redirect_uri"
    | return HttpResponse.json 400 (Lean.Json.mkObj [("error", .str "invalid_request"), ("error_description", .str "missing redirect_uri")]) [("DPoP-Nonce", freshNonce)]
  if !isSafeRedirectUri redirectUri then
    return HttpResponse.json 400 (Lean.Json.mkObj [("error", .str "invalid_request"), ("error_description", .str "disallowed redirect_uri scheme")]) [("DPoP-Nonce", freshNonce)]
  let some codeChallenge := getParam "code_challenge"
    | return HttpResponse.json 400 (Lean.Json.mkObj [("error", .str "invalid_request"), ("error_description", .str "missing PKCE code_challenge")]) [("DPoP-Nonce", freshNonce)]
  let method := (getParam "code_challenge_method").getD "S256"
  if method != "S256" then
    return HttpResponse.json 400 (Lean.Json.mkObj [("error", .str "invalid_request"), ("error_description", .str "PKCE S256 is required")]) [("DPoP-Nonce", freshNonce)]
  let respMode := (getParam "response_mode").getD "query"
  if respMode != "query" && respMode != "fragment" then
    return HttpResponse.json 400 (Lean.Json.mkObj [("error", .str "invalid_request"), ("error_description", .str "unsupported response_mode")]) [("DPoP-Nonce", freshNonce)]

  let scope := (getParam "scope").getD "atproto transition:generic"
  -- Pre-resolve and validate any `include:<permission-set-nsid>` scopes so permission sets are cached for enforcement
  for rawTok in (scope.splitOn " ").filter (fun s => !s.isEmpty) do
    let headTok := (rawTok.splitOn "?").headD ""
    if headTok.startsWith "include:" then
      let psNsid := (headTok.drop 8).toString
      if !LeanPDS.ATProto.Syntax.isValidNsid psNsid then
        return HttpResponse.json 400 (Lean.Json.mkObj [
          ("error", .str "invalid_scope"),
          ("error_description", .str s!"Invalid permission-set NSID '{psNsid}' in scope")
        ]) [("DPoP-Nonce", freshNonce)]
      match ← resolveLexiconByNsid stMutex psNsid false none true with
      | none =>
        return HttpResponse.json 400 (Lean.Json.mkObj [
          ("error", .str "invalid_scope"),
          ("error_description", .str s!"Permission-set lexicon '{psNsid}' could not be resolved")
        ]) [("DPoP-Nonce", freshNonce)]
      | some lx =>
        if lx.lexiconType != "permission-set" then
          return HttpResponse.json 400 (Lean.Json.mkObj [
            ("error", .str "invalid_scope"),
            ("error_description", .str s!"Lexicon '{psNsid}' has type '{lx.lexiconType}', expected 'permission-set'")
          ]) [("DPoP-Nonce", freshNonce)]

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
    responseMode := respMode
    codeChallenge := codeChallenge
    codeChallengeMethod := method
    dpopJkt := dpop.jkt
    loginHint := loginHint
    createdAtSec := nowSec
  }
  stMutex.atomically do
    modify fun s =>
      let livePars := s.oauthPars.filter (fun p => nowSec <= p.createdAtSec + 600)
      { s with oauthPars := parRec :: (livePars.take 2048) }

  return HttpResponse.json 201 (Lean.Json.mkObj [
    ("request_uri", .str requestUri),
    ("expires_in", .num 300)
  ]) [("DPoP-Nonce", freshNonce)]

private def htmlEscape (s : String) : String :=
  (((s.replace "&" "&amp;").replace "<" "&lt;").replace ">" "&gt;").replace "\"" "&quot;"

private def renderOAuthSignInHtml
    (par : OAuthParRecord)
    (identVal : String)
    (need2fa : Bool := false)
    (errBanner : Option String := none) : String :=
  let errHtml := match errBanner with
    | none => ""
    | some msg => s!"<div style=\"background:#451a1a;border:1px solid #dc2626;color:#fecaca;padding:10px 12px;border-radius:8px;margin-top:12px;font-size:.85rem\">{htmlEscape msg}</div>"
  let twoFaHtml :=
    if need2fa then
      "<label>Email 2FA Code<input name=\"authFactorToken\" placeholder=\"XXXXX-XXXXX\" required autofocus></label>"
    else ""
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
  errHtml ++
  "<form method=\"POST\" action=\"/oauth/authorize\">" ++
  s!"<input type=\"hidden\" name=\"request_uri\" value=\"{htmlEscape par.requestUri}\">" ++
  s!"<label>Handle, DID, or Email<input name=\"identifier\" value=\"{htmlEscape identVal}\" required></label>" ++
  "<label>Password<input type=\"password\" name=\"password\" required></label>" ++
  twoFaHtml ++
  "<button type=\"submit\">Sign In &amp; Authorize</button></form></div></body></html>"

/-- `GET / POST /oauth/authorize` — HTML5 Authorization & Sign-In UI with brute-force protection, Email 2FA, and `query`/`fragment` response modes. -/
def handleOAuthAuthorize
    (stMutex : Std.Mutex PdsState)
    (req : HttpRequest)
    (rlMutexOpt : Option (Std.Mutex RateLimiterState) := none) : IO HttpResponse := do
  let (nowUs, isoNow) ← nowIso8601
  let nowSec := (nowUs / 1000000).toNat
  let st ← stMutex.atomically get
  let clientIp := req.effectiveClientIp st.config.trustProxy

  if req.method == "GET" || req.method == "HEAD" then
    let reqUri := (req.query? "request_uri").getD ""
    let some par := st.oauthPars.find? (fun p => p.requestUri == reqUri && nowSec <= p.createdAtSec + 600)
      | return HttpResponse.html 400 "<h1>Invalid or expired OAuth request_uri</h1>"
    return HttpResponse.html 200 (renderOAuthSignInHtml par (par.loginHint.getD ""))
  else
    let form := parseFormBody req
    let getP (k : String) := (form.find? (fun (fk, _) => fk == k)).map (·.2)
    let reqUri := (getP "request_uri").getD ((req.query? "request_uri").getD "")
    let ident := (getP "identifier").getD ""
    let pass := (getP "password").getD ""
    let twoFaOpt := getP "authFactorToken"

    let some par := st.oauthPars.find? (fun p => p.requestUri == reqUri && nowSec <= p.createdAtSec + 600)
      | return HttpResponse.html 400 "<h1>Invalid or expired OAuth request_uri</h1>"

    if let some rlM := rlMutexOpt then
      let gate ← checkLoginAllowed rlM st.config clientIp ident nowSec
      if !gate.allowed then
        return HttpResponse.html 429 (renderOAuthSignInHtml par ident false (some "Too many failed sign-in attempts; please wait 5 minutes."))

    let some acc := st.findAccountByIdentifier ident
      | do
        if let some rlM := rlMutexOpt then
          let _ ← recordLoginFailure rlM st.config clientIp ident nowSec
        return HttpResponse.html 401 (renderOAuthSignInHtml par ident false (some "Invalid handle or password"))

    if acc.status == some "takendown" then
      return HttpResponse.html 403 (renderOAuthSignInHtml par ident false (some "Account has been taken down"))

    let some (isAppPass, _, _) := verifyAccountLogin acc pass
      | do
        if let some rlM := rlMutexOpt then
          let _ ← recordLoginFailure rlM st.config clientIp ident nowSec
        return HttpResponse.html 401 (renderOAuthSignInHtml par ident false (some "Invalid handle or password"))

    if acc.emailAuthFactor && !isAppPass then
      match twoFaOpt with
      | none =>
        let alphabet := "ABCDEFGHJKLMNPQRSTUVWXYZ23456789".toList.toArray
        let rnd ← randomBytes 10
        let mut g1 : List Char := []
        let mut g2 : List Char := []
        for i in [0:5] do
          g1 := g1 ++ [alphabet[(rnd.get! i).toNat % alphabet.size]!]
          g2 := g2 ++ [alphabet[(rnd.get! (i + 5)).toNat % alphabet.size]!]
        let code2fa := String.ofList g1 ++ "-" ++ String.ofList g2
        let tokRec : ActionTokenRecord := {
          token := code2fa, did := acc.did, email := acc.email,
          purpose := .email2fa, expiresAtSec := nowSec + 600, used := false
        }
        stMutex.atomically do
          let s ← get
          let s' := { s with actionTokens := tokRec :: (s.actionTokens.filter (fun t => !(t.did == acc.did && t.purpose == .email2fa))) }
          set s'
          saveServerMeta s'
        deliverActionToken st.config acc.did acc.handle acc.email .email2fa code2fa isoNow
        return HttpResponse.html 401 (renderOAuthSignInHtml par ident true (some "Enter the 2FA confirmation code sent to your email"))
      | some supplied2fa =>
        let clean2fa := supplied2fa.trimAscii.toString.toUpper
        let ok2fa ← stMutex.atomically do
          let s ← get
          let hit := s.actionTokens.find? fun t =>
            !t.used && t.purpose == .email2fa && t.did == acc.did &&
            nowSec <= t.expiresAtSec && ctEq t.token.toUpper.toUTF8 clean2fa.toUTF8
          match hit with
          | none => return false
          | some _ =>
            let s' := { s with actionTokens := s.actionTokens.map fun t =>
              if t.did == acc.did && t.purpose == .email2fa && ctEq t.token.toUpper.toUTF8 clean2fa.toUTF8 then { t with used := true } else t }
            set s'
            saveServerMeta s'
            return true
        if !ok2fa then
          if let some rlM := rlMutexOpt then
            let _ ← recordLoginFailure rlM st.config clientIp ident nowSec
          return HttpResponse.html 401 (renderOAuthSignInHtml par ident true (some "Invalid or expired 2FA code"))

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
        oauthCodes := codeRec :: (s.oauthCodes.filter (fun c => nowSec <= c.createdAtSec + 300))
      }
      return some livePar
    let some livePar := consumed
      | return HttpResponse.html 400 "<h1>Invalid or expired OAuth request_uri</h1>"

    let mut paramsStr := s!"code={urlEncode code}&iss={urlEncode st.config.publicUrl}"
    if !livePar.state.isEmpty then
      paramsStr := paramsStr ++ s!"&state={urlEncode livePar.state}"
    let loc :=
      if livePar.responseMode == "fragment" then
        let sep := if (livePar.redirectUri.splitOn "#").length > 1 then "&" else "#"
        s!"{livePar.redirectUri}{sep}{paramsStr}"
      else
        let sep := if (livePar.redirectUri.splitOn "?").length > 1 then "&" else "?"
        s!"{livePar.redirectUri}{sep}{paramsStr}"
    return HttpResponse.redirect loc 303

/-- `POST /oauth/token` — Authorization Code (+ PKCE S256) & Refresh Token exchange with DPoP binding, `jti` anti-replay & disk persistence. -/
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

  if !(← recordAndCheckDpopJti stMutex dpop.jti nowSec) then
    return HttpResponse.json 400 (Lean.Json.mkObj [
      ("error", .str "invalid_dpop_proof"),
      ("error_description", .str "DPoP proof jti replay detected")
    ]) [("DPoP-Nonce", freshNonce)]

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
      let s1 := { s with oauthCodes := s.oauthCodes.filter (fun c => c.code != code) }
      let s2 := s1.insertOAuthSession sess
      set s2
      saveServerMeta s2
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
      let some oldSess := s.oauthByRefresh.get? rtok
        | return Except.error "invalid_grant"
      if oldSess.revoked then
        return Except.error "invalid_grant"
      if !ctEq oldSess.dpopJkt.toUTF8 dpop.jkt.toUTF8 then
        return Except.error "invalid_dpop_proof"
      let newSess : OAuthSessionRecord := {
        oldSess with
        accessToken := newAccess
        refreshToken := newRefresh
        expiresAtSec := nowSec + 7200
      }
      let s' := s.replaceOAuthRefresh rtok newSess
      set s'
      saveServerMeta s'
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
      let s' := (← get).revokeOAuthToken tok
      set s'
      saveServerMeta s'
  return HttpResponse.json 200 (Lean.Json.mkObj [])

end LeanPDS.Server
