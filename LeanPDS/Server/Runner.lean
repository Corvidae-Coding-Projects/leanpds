import Std.Sync.Mutex
import Lean.Data.Json
import LeanPDS.Net.Socket
import LeanPDS.Net.Http
import LeanPDS.Storage.Engine
import LeanPDS.Server.Auth
import LeanPDS.Server.Identity
import LeanPDS.Server.OAuth
import LeanPDS.Server.Proxy
import LeanPDS.Server.Xrpc

namespace LeanPDS.Server

open LeanPDS.Net
open LeanPDS.Storage

/-- Top-level pure-Lean HTTP route dispatcher (for non-WebSocket HTTP/1.1 requests). -/
def dispatchHttpRequest (stMutex : Std.Mutex PdsState) (req : HttpRequest) : IO HttpResponse := do
  -- Handle CORS preflight OPTIONS everywhere
  if req.method == "OPTIONS" then
    return {
      status := 204
      statusText := "No Content"
      headers := defaultCorsHeaders
      body := ByteArray.empty
    }

  let st ← stMutex.atomically get

  match req.path with
  | "/" =>
    let banner :=
      "      _                    ____  ____  ____  \n" ++
      "     | |    ___  __ _ _ __|  _ \\|  _ \\/ ___| \n" ++
      "     | |   / _ \\/ _` | '_ \\ |_) | | | \\___ \\ \n" ++
      "     | |__|  __/ (_| | | | |  __/| |_| |___) |\n" ++
      "     |_____\\___|\\__,_|_| |_|_|   |____/|____/ \n\n" ++
      "This is an AT Protocol Personal Data Server (PDS) written & formally verified in Lean 4.\n" ++
      s!"Service DID: {st.config.serviceDid}\n" ++
      s!"Public URL:  {st.config.publicUrl}\n" ++
      s!"Hosted Repos: {st.accounts.length}\n\n" ++
      "API endpoints are located under /xrpc/* and /.well-known/*\n"
    return HttpResponse.text 200 banner

  | "/robots.txt" =>
    return HttpResponse.text 200 "User-agent: *\nAllow: /xrpc/\nAllow: /.well-known/\n"

  | "/_health" =>
    return HttpResponse.json 200 (Lean.Json.mkObj [("version", .str "leanpds-0.1.0-verified")])

  | "/.well-known/atproto-did" =>
    return handleWellKnownAtprotoDid st req

  | "/.well-known/did.json" =>
    return handleWellKnownDidJson st req

  | "/.well-known/oauth-protected-resource" =>
    return handleOAuthProtectedResource st

  | "/.well-known/oauth-authorization-server" =>
    return handleOAuthAuthServerMeta st

  | "/oauth/jwks" =>
    return handleOAuthJwks st

  | "/oauth/par" =>
    return ← handleOAuthPar stMutex req

  | "/oauth/authorize" =>
    return ← handleOAuthAuthorize stMutex req

  | "/oauth/token" =>
    return ← handleOAuthToken stMutex req

  | "/oauth/revoke" =>
    return ← handleOAuthRevoke stMutex req

  | other =>
    if other.startsWith "/xrpc/" then
      let nsid := (other.drop 6).toString
      return ← handleXrpcRequest stMutex req nsid
    else
      return HttpResponse.xrpcError 404 "NotFound" s!"Route '{other}' not found"

/-- Handle a single accepted TCP client connection (either HTTP/1.1 request/response or WebSocket firehose). -/
def handleClientConnection (stMutex : Std.Mutex PdsState) (clientFd : UInt32) (peerIp : String) : IO Unit := do
  try
    match ← readHttpRequest clientFd peerIp with
    | none => pure ()
    | some req =>
      if req.path == "/xrpc/com.atproto.sync.subscribeRepos" && req.webSocketKey?.isSome then
        handleSubscribeReposWs stMutex clientFd req
      else
        let resp ←
          match ← (dispatchHttpRequest stMutex req).toBaseIO with
          | .ok r => pure r
          | .error err =>
            pure (HttpResponse.xrpcError 500 "InternalServerError" (toString err))
        if req.path != "/xrpc/_health" && req.path != "/_health" then
          let cfIp := (req.header? "cf-connecting-ip").getD peerIp
          let ua := (req.header? "user-agent").getD ""
          IO.println s!"[leanpds] {req.method} {req.rawTarget} -> {resp.status} (peer={cfIp}, ua={ua})"
        let wire := resp.serialize true
        let _ ← (tcpSendAll clientFd wire).toBaseIO
  catch e =>
    let errResp :=
      if toString e == "PayloadTooLarge" then
        HttpResponse.xrpcError 413 "PayloadTooLarge" "Request body exceeds maximum permitted size"
      else
        HttpResponse.xrpcError 400 "InvalidRequest" (toString e)
    let _ ← (tcpSendAll clientFd (errResp.serialize true)).toBaseIO
  finally
    tcpClose clientFd

/-- Run the multi-threaded `LeanPDS` server accept loop until `stopFlag` becomes `true`. -/
def runPdsServer (stMutex : Std.Mutex PdsState) (stopFlag : Option (IO.Ref Bool) := none) : IO Unit := do
  let cfg ← stMutex.atomically (return (← get).config)
  let listenFd ← tcpListen cfg.host cfg.port 256
  IO.println s!"[leanpds] Listening on http://{cfg.host}:{cfg.port} (publicUrl={cfg.publicUrl}, serviceDid={cfg.serviceDid})"
  IO.println s!"[leanpds] Data directory: {cfg.dataDir} | AppView proxy: {cfg.appViewUrl} | PLC: {cfg.plcUrl} (publish={cfg.publishPlc})"
  try
    let mut running := true
    while running do
      if let some ref := stopFlag then
        if ← ref.get then
          running := false
          break
      let (cfd, peerIp) ← tcpAccept listenFd 200
      if cfd != 0 then
        let _ ← IO.asTask (handleClientConnection stMutex cfd peerIp) Task.Priority.dedicated
  finally
    tcpClose listenFd

end LeanPDS.Server
