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
    return .ok (Lean.Json.mkObj [
      ("id", .str did),
      ("service", .arr #[
        Lean.Json.mkObj [
          ("id", .str "#bsky_appview"),
          ("type", .str "BskyAppView"),
          ("serviceEndpoint", .str cfg.appViewUrl)
        ]
      ])
    ])
  if did == "did:web:api.bsky.chat" then
    return .ok (Lean.Json.mkObj [
      ("id", .str did),
      ("service", .arr #[
        Lean.Json.mkObj [
          ("id", .str "#bsky_chat"),
          ("type", .str "BskyChatService"),
          ("serviceEndpoint", .str "https://api.bsky.chat")
        ]
      ])
    ])
  if did == "did:web:video.bsky.app" then
    return .ok (Lean.Json.mkObj [
      ("id", .str did),
      ("service", .arr #[
        Lean.Json.mkObj [
          ("id", .str "#bsky_video"),
          ("type", .str "BskyVideoService"),
          ("serviceEndpoint", .str "https://video.bsky.app")
        ]
      ])
    ])
  if did == cfg.modServiceDid || did == "did:plc:ar7c4by46qjdydhdevvrndac" then
    return .ok (Lean.Json.mkObj [
      ("id", .str did),
      ("service", .arr #[
        Lean.Json.mkObj [
          ("id", .str "#atproto_labeler"),
          ("type", .str "AtprotoLabeler"),
          ("serviceEndpoint", .str "https://mod.bsky.app")
        ]
      ])
    ])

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
          { s with didCache := (did, doc) :: (filtered.take 512) }
      return .ok doc

/-- Resolve `_atproto.<handle>` DNS TXT record via Cloudflare JSON DNS-over-HTTPS (`did=did:...`). -/
def resolveHandleViaDoh (handle : String) : IO (Option String) := do
  if handle.endsWith ".localhost" || handle.endsWith ".local" || handle.endsWith ".test" || handle == "localhost" then
    return none
  let dohUrl := s!"https://cloudflare-dns.com/dns-query?name=_atproto.{urlEncode handle}&type=TXT"
  let .ok resp ← httpClientRequest "GET" dohUrl [("Accept", "application/dns-json")] ByteArray.empty true 3500
    | return none
  if resp.status != 200 then return none
  let .ok j := Lean.Json.parse (String.fromUTF8Lossy resp.body) | return none
  let some answers := (j.getObjValD "Answer").getArr?.toOption | return none
  for ans in answers do
    if let .ok rawData := ans.getObjValAs? String "data" then
      let stripped := ((rawData.trimAscii.toString.replace "\"" "").trimAscii).toString
      if stripped.startsWith "did=" then
        let candidate := (stripped.drop 4).trimAscii.toString
        if Syntax.isValidDid candidate then
          return some candidate
  return none

/-- Resolve an ATProto Handle to a DID:
    1. Local hosted accounts (`O(1)` HashMap)
    2. Native DNS TXT `_atproto.<handle>` via DNS-over-HTTPS
    3. Direct HTTPS `/.well-known/atproto-did`
    4. Configured AppView `com.atproto.identity.resolveHandle` fallback. -/
def resolveHandleToDid (stMutex : Std.Mutex PdsState) (handle : String) : IO (Option String) := do
  let st ← stMutex.atomically get
  if let some acc := st.findAccountByHandle handle then
    return some acc.did
  let cfg := st.config

  -- 1. Try DNS TXT _atproto.<handle>
  if let some did ← resolveHandleViaDoh handle then
    return some did

  -- 2. Try direct HTTPS /.well-known/atproto-did
  let scheme := if handle.endsWith ".localhost" || handle.startsWith "localhost" then "http" else "https"
  if let .ok resp ← httpClientRequest "GET" s!"{scheme}://{handle}/.well-known/atproto-did" [] ByteArray.empty true 4000 then
    if resp.status == 200 then
      let candidate := (String.fromUTF8Lossy resp.body).trimAscii.toString
      if Syntax.isValidDid candidate then
        return some candidate

  -- 3. Fallback to configured AppView com.atproto.identity.resolveHandle
  let avUrl := s!"{cfg.appViewUrl}/xrpc/com.atproto.identity.resolveHandle?handle={urlEncode handle}"
  if let .ok resp ← httpClientRequest "GET" avUrl [("Accept", "application/json")] ByteArray.empty true 4500 then
    if resp.status == 200 then
      if let .ok j := Lean.Json.parse (String.fromUTF8Lossy resp.body) then
        if let .ok d := j.getObjValAs? String "did" then
          if Syntax.isValidDid d then
            return some d
  return none

/-- Check whether `handle` is under one of the PDS's own hosted `availableDomains`. -/
def isHostedDomainHandle (cfg : PdsConfig) (handle : String) : Bool :=
  let hl := handle.toLower
  cfg.availableDomains.any fun dom =>
    let dl := dom.toLower
    if dl.startsWith "." then hl.endsWith dl
    else hl == dl || hl.endsWith ("." ++ dl)

/-- Fetch the latest `cid` from `plc.directory/<did>/log/audit` when migrating/updating an account without cached `plcLastOpCid`. -/
def fetchPlcLastOpCid (cfg : PdsConfig) (did : String) : IO (Option CID) := do
  if !did.startsWith "did:plc:" then return none
  let url := s!"{cfg.plcUrl}/{did}/log/audit"
  let .ok resp ← httpClientRequest "GET" url [("Accept", "application/json")] ByteArray.empty true 8000
    | return none
  if resp.status != 200 then return none
  let .ok j := Lean.Json.parse (String.fromUTF8Lossy resp.body) | return none
  let some arr := j.getArr?.toOption | return none
  if h : arr.size > 0 then
    let lastEntry := arr[arr.size - 1]
    if let .ok cidStr := lastEntry.getObjValAs? String "cid" then
      return CID.fromString cidStr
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

/-- Ping configured Relay (`bsky.network`) via `com.atproto.sync.requestCrawl` asynchronously when `cfg.notifyRelay` is enabled. -/
def notifyRelayCrawl (cfg : PdsConfig) : IO Unit := do
  if !cfg.notifyRelay then return
  let _ ← IO.asTask do
    let body := (Lean.Json.mkObj [("hostname", .str cfg.hostname)]).compress.toUTF8
    let url := s!"{cfg.relayUrl}/xrpc/com.atproto.sync.requestCrawl"
    match ← httpClientRequest "POST" url [("Content-Type", "application/json")] body true 10000 with
    | .error e =>
      IO.eprintln s!"[leanpds] Relay requestCrawl network error ({url}, host={cfg.hostname}): {e}"
    | .ok resp =>
      IO.println s!"[leanpds] Relay requestCrawl ({url}, host={cfg.hostname}) -> HTTP {resp.status}"

/-- Deliver an out-of-band transactional verification/reset/2FA/PLC token to `mail_outbox.jsonl`
    and asynchronously POST to `cfg.mailWebhookUrl` if configured. -/
def deliverActionToken
    (cfg : PdsConfig)
    (did handle email : String)
    (purpose : TokenPurpose)
    (token : String)
    (isoTime : String) : IO Unit := do
  appendMailOutboxLog cfg.dataDir did email purpose.toString token isoTime
  if let some webhookUrl := cfg.mailWebhookUrl then
    if !webhookUrl.isEmpty && !email.isEmpty then
      let _ ← IO.asTask do
        let payload := (Lean.Json.mkObj [
          ("to", .str email),
          ("did", .str did),
          ("handle", .str handle),
          ("purpose", .str purpose.toString),
          ("token", .str token),
          ("pds", .str cfg.publicUrl)
        ]).compress.toUTF8
        let _ ← httpClientRequest "POST" webhookUrl [("Content-Type", "application/json")] payload true 8000

/-- Resolve an ATProto identifier (`did:...` or `handle`) into `(did, verifiedHandle, didDoc)`,
    performing bi-directional handle verification against `didDoc.alsoKnownAs` (`"handle.invalid"` on mismatch).
    Returns `.error ("HandleNotFound" | "DidNotFound" | "DidDeactivated", message)` on failure. -/
def resolveFullIdentity
    (stMutex : Std.Mutex PdsState)
    (rawIdent : String)
    (forceRefresh : Bool := false) : IO (Except (String × String) (String × String × Lean.Json)) := do
  let ident := (if rawIdent.startsWith "@" then (rawIdent.drop 1).toString else rawIdent).trimAscii.toString
  if ident.isEmpty then
    return .error ("InvalidRequest", "Empty identifier")

  let targetDid ←
    if Syntax.isValidDid ident then
      pure ident
    else if Syntax.isValidHandle ident.toLower then
      match ← resolveHandleToDid stMutex ident.toLower with
      | some d => pure d
      | none => return .error ("HandleNotFound", s!"Handle '{ident}' could not be resolved to a DID")
    else
      return .error ("InvalidRequest", s!"Identifier '{ident}' is neither a valid DID nor a valid handle")

  if forceRefresh then
    stMutex.atomically do
      modify fun s => { s with didCache := s.didCache.filter (fun (d, _) => d != targetDid) }

  let st ← stMutex.atomically get
  if let some localAcc := st.findAccountByDid targetDid then
    if localAcc.status == some "deactivated" && !localAcc.active then
      return .error ("DidDeactivated", s!"DID '{targetDid}' has been deactivated")
    return .ok (localAcc.did, localAcc.handle, localAcc.didDoc)

  let didDoc ← match ← resolveDidDocument stMutex targetDid with
    | .ok doc => pure doc
    | .error e => return .error ("DidNotFound", e)

  -- Bi-directionally verify primary `at://<handle>` in `didDoc.alsoKnownAs`
  let akaArr := ((didDoc.getObjValD "alsoKnownAs").getArr?.toOption.getD #[]).toList
  let candidateHandleOpt : Option String := akaArr.findSome? fun x =>
    match x.getStr? with
    | .ok s =>
      if s.startsWith "at://" then
        let h := (s.drop 5).toString.toLower
        if Syntax.isValidHandle h then some h else none
      else none
    | .error _ => none

  let verifiedHandle ←
    match candidateHandleOpt with
    | none => pure "handle.invalid"
    | some cand =>
      match ← resolveHandleToDid stMutex cand with
      | some resolvedDid =>
        if resolvedDid == targetDid then pure cand else pure "handle.invalid"
      | none => pure "handle.invalid"

  return .ok (targetDid, verifiedHandle, didDoc)

end LeanPDS.Server
