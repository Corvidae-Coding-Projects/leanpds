import Std.Sync.Mutex
import Lean.Data.Json
import LeanPDS.Net.Http
import LeanPDS.Crypto.ByteUtils
import LeanPDS.Crypto.Jwt
import LeanPDS.Storage.Engine
import LeanPDS.Server.Auth
import LeanPDS.Server.Identity

namespace LeanPDS.Server

open LeanPDS.Net
open LeanPDS.Crypto
open LeanPDS.Storage

/-- Parse an `atproto-proxy` header value `<did>#<service_id>` into `(did, serviceId)`. -/
def parseAtprotoProxyHeader (hdr : String) : Option (String × String) :=
  match hdr.trimAscii.toString.splitOn "#" with
  | [did, svcId] =>
    if !did.isEmpty && !svcId.isEmpty then some (did, svcId) else none
  | _ => none

/-- Forward an XRPC request to a downstream ATProto service (e.g. `did:web:api.bsky.app#bsky_appview`,
    `did:web:api.bsky.chat#bsky_chat`, `did:web:video.bsky.app#bsky_video`, or labeler/Ozone services),
    signing a short-lived `ES256K`/`ES256` Service Auth JWT using the user's repository signing key! -/
def proxyXrpcToService
    (stMutex : Std.Mutex PdsState)
    (req : HttpRequest)
    (nsid : String)
    (targetDid : String)
    (serviceId : String)
    (authOpt : Option AuthContext)
    (nowSec : Nat) : IO HttpResponse := do
  stMutex.atomically do
    modify fun s => { s with metrics := { s.metrics with proxyRequests := s.metrics.proxyRequests + 1 } }

  let docRes ← resolveDidDocument stMutex targetDid
  let endpointBase ←
    match docRes with
    | .error e =>
      return HttpResponse.xrpcError 502 "UpstreamFailure" s!"Failed to resolve proxy target '{targetDid}': {e}"
    | .ok doc =>
      match extractServiceEndpoint doc serviceId with
      | some ep => pure ep
      | none =>
        return HttpResponse.xrpcError 502 "UpstreamFailure" s!"Service '#{serviceId}' not found in DID doc for '{targetDid}'"

  let cleanBase := if endpointBase.endsWith "/" then (endpointBase.dropEnd 1).toString else endpointBase
  let targetUrl :=
    if req.queryString.isEmpty then s!"{cleanBase}/xrpc/{nsid}"
    else s!"{cleanBase}/xrpc/{nsid}?{req.queryString}"

  let mut outHeaders : List (String × String) := []
  if let some ct := req.header? "content-type" then
    outHeaders := outHeaders ++ [("Content-Type", ct)]
  if let some lbl := req.header? "atproto-accept-labelers" then
    outHeaders := outHeaders ++ [("atproto-accept-labelers", lbl)]
  if let some lang := req.header? "accept-language" then
    outHeaders := outHeaders ++ [("Accept-Language", lang)]

  if let some auth := authOpt then
    let jti := toHex (← randomBytes 12)
    let svcJwt := createServiceAuthJwt auth.account.signingKey auth.account.did targetDid (some nsid) nowSec 60 jti
    outHeaders := outHeaders ++ [("Authorization", s!"Bearer {svcJwt}")]

  match ← httpClientRequest req.method targetUrl outHeaders req.body true 20000 with
  | .error e =>
    return HttpResponse.xrpcError 502 "UpstreamFailure" s!"Upstream XRPC proxy error: {e}"
  | .ok upResp =>
    let mut passthroughHeaders : List (String × String) := []
    for (hk, hv) in upResp.headers do
      let kl := hk.toLower
      if kl == "content-type" || kl == "atproto-content-labelers" || kl == "atproto-repo-rev" then
        passthroughHeaders := passthroughHeaders ++ [(hk, hv)]
    if !passthroughHeaders.any (fun (k, _) => k.toLower == "content-type") then
      passthroughHeaders := passthroughHeaders ++ [("Content-Type", "application/json; charset=utf-8")]
    return {
      status := upResp.status
      statusText := upResp.statusText
      headers := passthroughHeaders
      body := upResp.body
    }

end LeanPDS.Server
