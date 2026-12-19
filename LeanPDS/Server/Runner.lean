import Std.Sync.Mutex
import Lean.Data.Json
import LeanPDS.Net.Socket
import LeanPDS.Net.Http
import LeanPDS.Storage.Engine
import LeanPDS.Server.RateLimit
import LeanPDS.Server.Auth
import LeanPDS.Server.Identity
import LeanPDS.Server.LexiconGarden
import LeanPDS.Server.OAuth
import LeanPDS.Server.Proxy
import LeanPDS.Server.Admin
import LeanPDS.Server.Xrpc

namespace LeanPDS.Server

open LeanPDS.Net
open LeanPDS.Storage

private def htmlEscapeLanding (s : String) : String :=
  (((s.replace "&" "&amp;").replace "<" "&lt;").replace ">" "&gt;").replace "\"" "&quot;"

private def renderLandingHtml (st : PdsState) (nowSec : Nat) : String :=
  let uptime := if nowSec >= st.metrics.startedAtSec then nowSec - st.metrics.startedAtSec else 0
  let lastSeq := if st.nextSeq > 0 then st.nextSeq - 1 else 0
  let doms := ", ".intercalate st.config.availableDomains
  "<!doctype html><html lang=\"en\"><head><meta charset=\"utf-8\"><meta name=\"viewport\" content=\"width=device-width,initial-scale=1\">" ++
  s!"<title>LeanPDS — {htmlEscapeLanding st.config.hostname}</title>" ++
  "<style>:root{color-scheme:dark}body{font-family:system-ui,-apple-system,sans-serif;background:#080c17;color:#e6edf8;margin:0;padding:36px 20px;display:flex;justify-content:center}" ++
  ".wrap{max-width:740px;width:100%}.card{background:#11182b;border:1px solid #223154;border-radius:16px;padding:28px;box-shadow:0 20px 50px rgba(0,0,0,.5)}" ++
  ".pill{display:inline-block;background:#172554;color:#60a5fa;border:1px solid #1d4ed8;font-size:.78rem;font-weight:600;padding:4px 10px;border-radius:99px;margin-bottom:14px}" ++
  "h1{margin:0 0 8px;font-size:1.6rem;letter-spacing:-.02em}p{color:#9fb0d9;line-height:1.55;margin:0 0 20px}" ++
  ".grid{display:grid;grid-template-columns:repeat(auto-fit,minmax(160px,1fr));gap:12px;margin:20px 0}" ++
  ".stat{background:#0b1120;border:1px solid #1e293b;border-radius:12px;padding:14px}.k{font-size:.76rem;color:#7f93c0;text-transform:uppercase;letter-spacing:.05em}.v{font-size:1.1rem;font-weight:600;margin-top:4px;word-break:break-all}" ++
  "a{color:#60a5fa;text-decoration:none}a:hover{text-decoration:underline}.links{display:flex;flex-wrap:wrap;gap:14px;font-size:.88rem;margin-top:18px;padding-top:16px;border-top:1px solid #1e293b}</style></head><body>" ++
  "<div class=\"wrap\"><div class=\"card\">" ++
  "<span class=\"pill\">Formally Verified in Lean 4 &bull; Machine-Checked Proofs &bull; ATProto v3 + Sync 1.1</span>" ++
  s!"<h1>LeanPDS &mdash; {htmlEscapeLanding st.config.hostname}</h1>" ++
  "<p>First-party-compatible Bluesky / AT Protocol Personal Data Server with machine-checked proofs for MST canonicality, DAG-CBOR serialization, LEB128/CIDv1 framing, TID monotonicity, and Relay firehose equivalence.</p>" ++
  "<div class=\"grid\">" ++
  s!"<div class=\"stat\"><div class=\"k\">Service DID</div><div class=\"v\">{htmlEscapeLanding st.config.serviceDid}</div></div>" ++
  s!"<div class=\"stat\"><div class=\"k\">Hosted Accounts</div><div class=\"v\">{st.accounts.length}</div></div>" ++
  s!"<div class=\"stat\"><div class=\"k\">Firehose Cursor</div><div class=\"v\">{lastSeq}</div></div>" ++
  s!"<div class=\"stat\"><div class=\"k\">Uptime</div><div class=\"v\">{uptime}s</div></div>" ++
  "</div>" ++
  s!"<div class=\"stat\"><div class=\"k\">Available Handle Domains</div><div class=\"v\">{htmlEscapeLanding doms}</div></div>" ++
  "<div class=\"links\">" ++
  "<a href=\"/xrpc/com.atproto.server.describeServer\">describeServer</a>" ++
  "<a href=\"/xrpc/com.atproto.sync.listRepos\">listRepos</a>" ++
  "<a href=\"/xrpc/garden.lexicon.browse?prefix=com.atproto\">Lexicon Browse</a>" ++
  "<a href=\"/llms.txt\">llms.txt</a>" ++
  "<a href=\"/.well-known/oauth-authorization-server\">OAuth Metadata</a>" ++
  "<a href=\"/.well-known/did.json\">DID Document</a>" ++
  "<a href=\"/_health\">Health JSON</a>" ++
  "</div></div></div></body></html>"

/-- Top-level pure-Lean HTTP route dispatcher (for non-WebSocket HTTP/1.1 `GET`, `HEAD`, `POST`, `OPTIONS` requests). -/
def dispatchHttpRequest
    (stMutex : Std.Mutex PdsState)
    (req : HttpRequest)
    (rlMutexOpt : Option (Std.Mutex RateLimiterState) := none) : IO HttpResponse := do
  -- Handle CORS preflight OPTIONS everywhere
  if req.method == "OPTIONS" then
    return {
      status := 204
      statusText := "No Content"
      headers := defaultCorsHeaders
      body := ByteArray.empty
    }

  let nowUs ← nowMicros
  let nowSec := (nowUs / 1000000).toNat
  let st ← stMutex.atomically do
    let s ← get
    let s' := { s with metrics := { s.metrics with httpRequests := s.metrics.httpRequests + 1 } }
    set s'
    return s'

  -- Global IP Token-Bucket Rate Limiter (exempting health & metrics endpoints)
  let mut rlHeaders : List (String × String) := []
  if let some rlM := rlMutexOpt then
    if req.path != "/_health" && req.path != "/xrpc/_health" && req.path != "/metrics" then
      let clientIp := req.effectiveClientIp st.config.trustProxy
      let dec ← checkIpRateLimit rlM st.config clientIp nowSec
      rlHeaders := dec.toHeaders
      if !dec.allowed then
        stMutex.atomically (modify fun s => { s with metrics := { s.metrics with rateLimited := s.metrics.rateLimited + 1 } })
        return rateLimitExceededResponse dec

  let resp ← match req.path with
    | "/" =>
      let accept := ((req.header? "accept").getD "").toLower
      if (accept.splitOn "text/html").length > 1 then
        pure (HttpResponse.html 200 (renderLandingHtml st nowSec))
      else
        let banner :=
          "      _                    ____  ____  ____  \n" ++
          "     | |    ___  __ _ _ __|  _ \\|  _ \\/ ___| \n" ++
          "     | |   / _ \\/ _` | '_ \\ |_) | | | \\___ \\ \n" ++
          "     | |__|  __/ (_| | | | |  __/| |_| |___) |\n" ++
          "     |_____\\___|\\__,_|_| |_|_|   |____/|____/ \n\n" ++
          "This is an AT Protocol Personal Data Server (PDS) written & formally verified in Lean 4.\n" ++
          s!"Version:     {leanPdsVersion}\n" ++
          s!"Service DID: {st.config.serviceDid}\n" ++
          s!"Public URL:  {st.config.publicUrl}\n" ++
          s!"Hosted Repos: {st.accounts.length}\n\n" ++
          "API endpoints are located under /xrpc/* and /.well-known/*\n"
        pure (HttpResponse.text 200 banner)

    | "/robots.txt" =>
      pure (HttpResponse.text 200 "User-agent: *\nAllow: /xrpc/\nAllow: /.well-known/\nAllow: /llms.txt\nAllow: /lexicon/\nAllow: /mcp\n")

    | "/llms.txt" | "/browse/llms.txt" =>
      handleRootLlmsTxt stMutex

    | "/mcp" =>
      handleMcpHttpRequest stMutex req

    | "/privacy" =>
      pure (HttpResponse.text 200 s!"Privacy Policy — {st.config.hostname}\nPublic AT Protocol repository records and blobs are federated by design.")

    | "/tos" =>
      pure (HttpResponse.text 200 s!"Terms of Service — {st.config.hostname}\nOperate respectfully and comply with applicable laws.")

    | "/_health" =>
      let uptime := if nowSec >= st.metrics.startedAtSec then nowSec - st.metrics.startedAtSec else 0
      pure (HttpResponse.json 200 (Lean.Json.mkObj [
        ("version", .str leanPdsVersion),
        ("uptime", .num uptime),
        ("hostedAccounts", .num st.accounts.length),
        ("nextSeq", .num st.nextSeq)
      ]))

    | "/metrics" =>
      let isLoopback := req.peerIp == "127.0.0.1" || req.peerIp == "::1" || req.peerIp.isEmpty
      if !isLoopback && !isAdminRequest st req then
        pure (HttpResponse.xrpcError 401 "AuthMissing" "Admin Basic authentication required for /metrics" [
          ("WWW-Authenticate", "Basic realm=\"leanpds-metrics\"")
        ])
      else
        pure (HttpResponse.text 200 (renderPrometheusMetrics st nowSec) "text/plain; version=0.0.4; charset=utf-8")

    | "/.well-known/atproto-did" =>
      pure (handleWellKnownAtprotoDid st req)

    | "/.well-known/did.json" =>
      pure (handleWellKnownDidJson st req)

    | "/.well-known/oauth-protected-resource" =>
      pure (handleOAuthProtectedResource st)

    | "/.well-known/oauth-authorization-server" =>
      pure (handleOAuthAuthServerMeta st)

    | "/oauth/jwks" =>
      pure (handleOAuthJwks st)

    | "/oauth/par" =>
      handleOAuthPar stMutex req

    | "/oauth/authorize" =>
      handleOAuthAuthorize stMutex req rlMutexOpt

    | "/oauth/token" =>
      handleOAuthToken stMutex req

    | "/oauth/revoke" =>
      handleOAuthRevoke stMutex req

    | other =>
      if other.startsWith "/xrpc/" then
        let nsid := (other.drop 6).toString
        handleXrpcRequest stMutex req nsid rlMutexOpt
      else if other.startsWith "/lexicon/" then
        handleLexiconPathRequest stMutex ((other.drop 9).toString)
      else
        pure (HttpResponse.xrpcError 404 "NotFound" s!"Route '{other}' not found")

  if resp.status >= 400 then
    stMutex.atomically (modify fun s => { s with metrics := { s.metrics with httpErrors := s.metrics.httpErrors + 1 } })

  return resp.withHeaders rlHeaders

/-- Handle an accepted TCP client connection with full HTTP/1.1 persistent `keep-alive` pipelining,
    `maxConnections` backpressure, `HEAD` response framing, and WebSocket `subscribeRepos` upgrade. -/
def handleClientConnection
    (stMutex : Std.Mutex PdsState)
    (rlMutexOpt : Option (Std.Mutex RateLimiterState))
    (stopFlag : Option (IO.Ref Bool))
    (clientFd : UInt32)
    (peerIp : String) : IO Unit := do
  let (admitted, maxBodyBytes, trustProxy) ← stMutex.atomically do
    let s ← get
    let maxBody := Nat.max (64 * 1024 * 1024) (s.config.maxBlobBytes + 1048576)
    if s.metrics.activeHttpConns >= s.config.maxConnections then
      return (false, maxBody, s.config.trustProxy)
    set { s with metrics := { s.metrics with activeHttpConns := s.metrics.activeHttpConns + 1 } }
    return (true, maxBody, s.config.trustProxy)

  if !admitted then
    let busy := HttpResponse.xrpcError 503 "ServiceUnavailable" "Server is at maximum connection capacity; retry shortly" [("Retry-After", "1")]
    let _ ← (tcpSendAll clientFd (busy.serializeForRequest false false true)).toBaseIO
    tcpClose clientFd
    return

  try
    let mut leftover := ByteArray.empty
    let mut reqCount : Nat := 0
    let mut keepOpen := true
    while keepOpen && reqCount < 1000 do
      if (← shouldStop) != 0 then
        break
      if let some ref := stopFlag then
        if ← ref.get then
          break
      let idleWaitMs : UInt32 := if reqCount == 0 then 12000 else 25000
      match ← readHttpRequestBuffered clientFd leftover peerIp idleWaitMs maxBodyBytes with
      | none =>
        keepOpen := false
      | some (req, nextLeftover) =>
        leftover := nextLeftover
        reqCount := reqCount + 1
        if req.path == "/xrpc/com.atproto.sync.subscribeRepos" && req.webSocketKey?.isSome then
          handleSubscribeReposWs stMutex clientFd req
          keepOpen := false
        else
          let isHead := req.method == "HEAD"
          let resp ←
            match ← (dispatchHttpRequest stMutex req rlMutexOpt).toBaseIO with
            | .ok r => pure r
            | .error err =>
              pure (HttpResponse.xrpcError 500 "InternalServerError" (toString err))
          if req.path != "/xrpc/_health" && req.path != "/_health" && req.path != "/metrics" then
            let clientIp := req.effectiveClientIp trustProxy
            let ua := (req.header? "user-agent").getD ""
            IO.println s!"[leanpds] {req.method} {req.rawTarget} -> {resp.status} (peer={clientIp}, ua={ua})"
          let stopping ← match stopFlag with
            | some ref => do pure ((← ref.get) || (← shouldStop) != 0)
            | none => do pure ((← shouldStop) != 0)
          let canKeepAlive := req.wantsKeepAlive && !stopping && reqCount < 1000
          let wire := resp.serializeForRequest isHead canKeepAlive true
          match ← (tcpSendAll clientFd wire).toBaseIO with
          | .ok _ => keepOpen := canKeepAlive
          | .error _ => keepOpen := false
  catch e =>
    let errStr := toString e
    let errResp :=
      if (errStr.splitOn "PayloadTooLarge").length > 1 then
        HttpResponse.xrpcError 413 "PayloadTooLarge" "Request body exceeds maximum permitted size"
      else
        HttpResponse.xrpcError 400 "InvalidRequest" errStr
    let _ ← (tcpSendAll clientFd (errResp.serializeForRequest false false true)).toBaseIO
  finally
    stMutex.atomically do
      modify fun s => {
        s with metrics := {
          s.metrics with activeHttpConns :=
            if s.metrics.activeHttpConns > 0 then s.metrics.activeHttpConns - 1 else 0
        }
      }
    tcpClose clientFd

/-- Run the multi-threaded `LeanPDS` server accept loop until `stopFlag` or `SIGINT`/`SIGTERM` triggers graceful shutdown. -/
def runPdsServer (stMutex : Std.Mutex PdsState) (stopFlag : Option (IO.Ref Bool) := none) : IO Unit := do
  resetStopFlag
  let rlMutex ← Std.Mutex.new ({} : RateLimiterState)
  let cfg ← stMutex.atomically (return (← get).config)
  let listenFd ← tcpListen cfg.host cfg.port 1024
  IO.println s!"[leanpds] Listening on http://{cfg.host}:{cfg.port} (publicUrl={cfg.publicUrl}, serviceDid={cfg.serviceDid})"
  IO.println s!"[leanpds] Data directory: {cfg.dataDir} | AppView proxy: {cfg.appViewUrl} | PLC: {cfg.plcUrl} (publish={cfg.publishPlc})"
  try
    let mut running := true
    while running do
      if (← shouldStop) != 0 then
        running := false
        break
      if let some ref := stopFlag then
        if ← ref.get then
          running := false
          break
      let (cfd, peerIp) ← tcpAccept listenFd 150
      if cfd != 0 then
        let _ ← IO.asTask (handleClientConnection stMutex (some rlMutex) stopFlag cfd peerIp) Task.Priority.dedicated
  finally
    tcpClose listenFd
    let stFinal ← stMutex.atomically get
    let _ ← (saveServerMeta stFinal).toBaseIO

end LeanPDS.Server
