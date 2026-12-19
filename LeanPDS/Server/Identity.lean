import Std.Sync.Mutex
import Lean.Data.Json
import LeanPDS.Net.Http
import LeanPDS.Crypto.Encoding
import LeanPDS.ATProto.Syntax
import LeanPDS.ATProto.Commit
import LeanPDS.Storage.Engine

namespace LeanPDS.Server

open LeanPDS.Net
open LeanPDS.Crypto
open LeanPDS.ATProto
open LeanPDS.Storage

/-- Serve `/.well-known/atproto-did` for HTTP handle verification. -/
def handleWellKnownAtprotoDid (st : PdsState) (req : HttpRequest) : HttpResponse :=
  let hostHdr := ((req.header? "host").getD "").splitOn ":" |>.headD ""
  let queryHandle := req.query? "handle"
  let accOpt :=
    match queryHandle with
    | some h => st.findAccountByHandle h
    | none =>
      match st.findAccountByHandle hostHdr with
      | some a => some a
      | none => st.accounts.head?
  match accOpt with
  | some acc => HttpResponse.text 200 acc.did
  | none => HttpResponse.text 404 "handle not found on this PDS"

/-- Serve `/.well-known/did.json` for `did:web` accounts or the PDS service's own `did:web` identity. -/
def handleWellKnownDidJson (st : PdsState) (req : HttpRequest) : HttpResponse :=
  let rawHost := (req.header? "host").getD st.config.hostname
  let hostHdr := rawHost.splitOn ":" |>.headD st.config.hostname
  let candidateDid := "did:web:" ++ hostHdr
  let candidatePortDid := "did:web:" ++ (rawHost.replace ":" "%3A")
  match (st.findAccountByDid candidatePortDid).orElse (fun _ => st.findAccountByDid candidateDid) with
  | some acc => HttpResponse.json 200 acc.didDoc
  | none =>
    match st.accounts.find? (fun a => a.did.startsWith "did:web:") with
    | some acc => HttpResponse.json 200 acc.didDoc
    | none =>
      let pdsDoc := Lean.Json.mkObj [
        ("@context", .arr #[.str "https://www.w3.org/ns/did/v1"]),
        ("id", .str st.config.serviceDid),
        ("service", .arr #[
          Lean.Json.mkObj [
            ("id", .str "#atproto_pds"),
            ("type", .str "AtprotoPersonalDataServer"),
            ("serviceEndpoint", .str st.config.publicUrl)
          ]
        ])
      ]
      HttpResponse.json 200 pdsDoc

/-- Extract a service endpoint URL from a W3C DID Document given fragment ID (e.g. `"bsky_appview"` or `"atproto_pds"`). -/
def extractServiceEndpoint (didDoc : Lean.Json) (fragmentId : String) : Option String := do
  let docDid := (didDoc.getObjValAs? String "id").toOption.getD ""
  let wantShort := if fragmentId.startsWith "#" then fragmentId else "#" ++ fragmentId
  let wantFull := docDid ++ wantShort
  let services ← (didDoc.getObjValD "service").getArr?.toOption
  for svc in services do
    if let .ok sid := svc.getObjValAs? String "id" then
      if sid == wantShort || sid == wantFull || sid == fragmentId then
        if let .ok ep := svc.getObjValAs? String "serviceEndpoint" then
          return ep
  none

/-- Extract the `#atproto` verification method `PublicKey` from a W3C DID Document. -/
def extractAtprotoPubKey (didDoc : Lean.Json) : Option PublicKey := do
  let docDid := (didDoc.getObjValAs? String "id").toOption.getD ""
  let vms ← (didDoc.getObjValD "verificationMethod").getArr?.toOption
  for vm in vms do
    if let .ok vid := vm.getObjValAs? String "id" then
      if vid == "#atproto" || vid == (docDid ++ "#atproto") || vid.endsWith "#atproto" then
        if let .ok mb := vm.getObjValAs? String "publicKeyMultibase" then
          if let some pk := PublicKey.fromMultibase mb then
            return pk
  none

/-- Resolve a DID (`did:plc:...` or `did:web:...`) to its DID Document, checking local accounts and cache first. -/
def resolveDidDocument (stMutex : Std.Mutex PdsState) (did : String) : IO (Except String Lean.Json) := do
  let (localAcc, cached, cfg) ← stMutex.atomically do
    let st ← get
    return (st.findAccountByDid did, (st.didCache.find? (fun (d, _) => d == did)).map (·.2), st.config)

  if let some acc := localAcc then
    return .ok acc.didDoc
  if let some doc := cached then
    return .ok doc

  -- Fast-path well-known Bluesky network service DIDs
  if did == cfg.appViewDid || did == "did:web:api.bsky.app" then
    let doc := Lean.Json.mkObj [
      ("id", .str did),
      ("service", .arr #[
        Lean.Json.mkObj [
          ("id", .str "#bsky_appview"),
          ("type", .str "BskyAppView"),
          ("serviceEndpoint", .str cfg.appViewUrl)
        ]
      ])
    ]
    return .ok doc
  if did == "did:web:api.bsky.chat" then
    let doc := Lean.Json.mkObj [
      ("id", .str did),
      ("service", .arr #[
        Lean.Json.mkObj [
          ("id", .str "#bsky_chat"),
          ("type", .str "BskyChatService"),
          ("serviceEndpoint", .str "https://api.bsky.chat")
        ]
      ])
    ]
    return .ok doc

  let fetchUrl ←
    if did.startsWith "did:plc:" then
      pure s!"{cfg.plcUrl}/{did}"
    else if did.startsWith "did:web:" then
      let host := urlDecode ((did.drop 8).toString)
      let scheme := if host.startsWith "localhost" || host.startsWith "127.0.0.1" then "http" else "https"
      pure s!"{scheme}://{host}/.well-known/did.json"
    else
      return .error s!"unsupported DID method in '{did}'"

  match ← httpClientRequest "GET" fetchUrl [("Accept", "application/json")] with
  | .error e => return .error s!"DID resolution network error for '{did}': {e}"
  | .ok resp =>
    if resp.status != 200 then
      return .error s!"DID resolution HTTP {resp.status} for '{did}'"
    match Lean.Json.parse (String.fromUTF8Lossy resp.body) with
    | .error e => return .error s!"invalid DID document JSON: {e}"
    | .ok doc =>
      stMutex.atomically do
        modify fun s =>
          let filtered := s.didCache.filter (fun (d, _) => d != did)
          { s with didCache := (did, doc) :: (filtered.take 256) }
      return .ok doc

/-- Resolve an ATProto Handle to a DID (local hosted accounts -> HTTPS `.well-known/atproto-did` -> AppView fallback). -/
def resolveHandleToDid (stMutex : Std.Mutex PdsState) (handle : String) : IO (Option String) := do
  let st ← stMutex.atomically get
  if let some acc := st.findAccountByHandle handle then
    return some acc.did
  let cfg := st.config

  -- Try direct HTTPS /.well-known/atproto-did
  let scheme := if handle.endsWith ".localhost" || handle.startsWith "localhost" then "http" else "https"
  if let .ok resp ← httpClientRequest "GET" s!"{scheme}://{handle}/.well-known/atproto-did" [] ByteArray.empty true 5000 then
    if resp.status == 200 then
      let candidate := (String.fromUTF8Lossy resp.body).trimAscii.toString
      if Syntax.isValidDid candidate then
        return some candidate

  -- Fallback to configured AppView com.atproto.identity.resolveHandle
  let avUrl := s!"{cfg.appViewUrl}/xrpc/com.atproto.identity.resolveHandle?handle={urlEncode handle}"
  if let .ok resp ← httpClientRequest "GET" avUrl [("Accept", "application/json")] ByteArray.empty true 5000 then
    if resp.status == 200 then
      if let .ok j := Lean.Json.parse (String.fromUTF8Lossy resp.body) then
        if let .ok d := j.getObjValAs? String "did" then
          if Syntax.isValidDid d then
            return some d
  return none

/-- Publish a signed `plc_operation` to `plc.directory` when `cfg.publishPlc` is enabled. -/
def publishPlcOperation (cfg : PdsConfig) (did : String) (plcOpJson : Lean.Json) : IO (Except String Unit) := do
  if !cfg.publishPlc || !did.startsWith "did:plc:" then
    return .ok ()
  let url := s!"{cfg.plcUrl}/{did}"
  match ← httpClientRequest "POST" url [("Content-Type", "application/json")] plcOpJson.compress.toUTF8 true 15000 with
  | .error e =>
    IO.eprintln s!"[leanpds] PLC publish network error for {did} ({url}): {e}"
    return .error s!"PLC publish failed: {e}"
  | .ok resp =>
    IO.println s!"[leanpds] Published PLC operation to {url} -> HTTP {resp.status}"
    if resp.status >= 200 && resp.status < 300 then
      return .ok ()
    else
      return .error s!"PLC directory rejected operation (HTTP {resp.status}): {String.fromUTF8Lossy resp.body}"

/-- Ping configured Relay (`bsky.network`) via `com.atproto.sync.requestCrawl` when `cfg.notifyRelay` is enabled. -/
def notifyRelayCrawl (cfg : PdsConfig) : IO Unit := do
  if !cfg.notifyRelay then return
  let body := (Lean.Json.mkObj [("hostname", .str cfg.hostname)]).compress.toUTF8
  let url := s!"{cfg.relayUrl}/xrpc/com.atproto.sync.requestCrawl"
  match ← httpClientRequest "POST" url [("Content-Type", "application/json")] body true 10000 with
  | .error e =>
    IO.eprintln s!"[leanpds] Relay requestCrawl network error ({url}, host={cfg.hostname}): {e}"
  | .ok resp =>
    IO.println s!"[leanpds] Relay requestCrawl ({url}, host={cfg.hostname}) -> HTTP {resp.status} {String.fromUTF8Lossy resp.body}"

end LeanPDS.Server
