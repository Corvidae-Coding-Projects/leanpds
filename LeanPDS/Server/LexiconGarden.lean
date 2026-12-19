import Std.Sync.Mutex
import Std.Data.HashMap
import Lean.Data.Json
import LeanPDS.Net.Socket
import LeanPDS.Net.Http
import LeanPDS.Crypto.Encoding
import LeanPDS.ATProto.CID
import LeanPDS.ATProto.Syntax
import LeanPDS.ATProto.DagCbor
import LeanPDS.ATProto.Lexicon
import LeanPDS.Storage.Engine
import LeanPDS.Server.Identity

namespace LeanPDS.Server

open LeanPDS.Net
open LeanPDS.Crypto
open LeanPDS.ATProto
open LeanPDS.Storage

/-! ## Lexicon Indexing, DNS `_lexicon.<authority>` Resolution & Network Fallback -/

private def loadAccountBlockBytes (dataDir : System.FilePath) (acc : AccountRecord) (cid : CID) : IO (Option ByteArray) := do
  match acc.repo.blocks.find? (fun (c, _) => c == cid) with
  | some (_, b) => return some b
  | none => loadBlockFromDisk dataDir cid

/-- Build an `IndexedLexiconRecord` from a validated or resolved Lexicon JSON schema. -/
def mkIndexedLexicon
    (nsid uri cid authorityDid : String)
    (schema : Lean.Json)
    (authoritative : Bool := true)
    (source : String := "local")
    (nowSec : Nat := 0) : IndexedLexiconRecord :=
  {
    nsid := nsid
    uri := uri
    cid := if cid.isEmpty then Lexicon.computeSchemaCid schema else cid
    authorityDid := authorityDid
    lexiconType := Lexicon.extractLexiconMainType schema
    schema := schema
    authoritative := authoritative
    source := source
    fetchedAtSec := nowSec
  }

/-- Look up a Lexicon schema synchronously from `st.lexiconCache` or `Lexicon.builtinLexiconMap`. -/
def lookupKnownLexiconPure (st : PdsState) (nsid : String) : Option Lean.Json :=
  match st.lexiconCache.get? nsid with
  | some recLx => some recLx.schema
  | none => Lexicon.builtinLexiconMap.get? nsid

/-- Scan hosted accounts for an authoritatively stored `com.atproto.lexicon.schema/<nsid>` record. -/
def findHostedLexiconRecord
    (st : PdsState)
    (nsid : String)
    (filterDidOpt : Option String := none)
    (nowSec : Nat := 0) : IO (Option IndexedLexiconRecord) := do
  let path := s!"com.atproto.lexicon.schema/{nsid}"
  for acc in st.accounts do
    if filterDidOpt.isNone || filterDidOpt == some acc.did then
      if acc.status != some "takendown" then
        if let some recCid := acc.repo.mst.get path then
          if let some bytes ← loadAccountBlockBytes st.config.dataDir acc recCid then
            if let .ok cv := DagCbor.decode bytes then
              let schemaJson := cv.toJson
              let uri := s!"at://{acc.did}/{path}"
              return some (mkIndexedLexicon nsid uri recCid.toString acc.did schemaJson true "hosted" nowSec)
  return none

/-- Resolve `_lexicon.<reversed-authority>` DNS TXT record via Cloudflare JSON DNS-over-HTTPS (`did=did:...`). -/
def resolveLexiconAuthorityViaDoh (nsid : String) : IO (Option String) := do
  let some dnsName := Lexicon.nsidToLexiconDnsName nsid
    | return none
  if dnsName.endsWith ".localhost" || dnsName.endsWith ".local" || dnsName.endsWith ".test" then
    return none
  let dohUrl := s!"https://cloudflare-dns.com/dns-query?name={urlEncode dnsName}&type=TXT"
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

/-- Fetch `com.atproto.lexicon.schema/<nsid>` from a specific authority DID's PDS over XRPC. -/
def fetchLexiconFromDidPds
    (stMutex : Std.Mutex PdsState)
    (authorityDid nsid : String)
    (sourceLabel : String)
    (nowSec : Nat) : IO (Option IndexedLexiconRecord) := do
  let st ← stMutex.atomically get
  if let some hosted ← findHostedLexiconRecord st nsid (some authorityDid) nowSec then
    return some hosted
  let .ok didDoc ← resolveDidDocument stMutex authorityDid
    | return none
  let some pdsUrl := extractServiceEndpoint didDoc "atproto_pds"
    | return none
  let recUrl := s!"{pdsUrl}/xrpc/com.atproto.repo.getRecord?repo={urlEncode authorityDid}&collection=com.atproto.lexicon.schema&rkey={urlEncode nsid}"
  let .ok resp ← httpClientRequest "GET" recUrl [("Accept", "application/json")] ByteArray.empty true 5000
    | return none
  if resp.status != 200 then return none
  let .ok bodyJson := Lean.Json.parse (String.fromUTF8Lossy resp.body)
    | return none
  let valJson := bodyJson.getObjValD "value"
  if (Lexicon.jsonObjPairs? valJson).isNone then return none
  let uri := (bodyJson.getObjValAs? String "uri").toOption.getD s!"at://{authorityDid}/com.atproto.lexicon.schema/{nsid}"
  let cid := (bodyJson.getObjValAs? String "cid").toOption.getD (Lexicon.computeSchemaCid valJson)
  return some (mkIndexedLexicon nsid uri cid authorityDid valJson true sourceLabel nowSec)

/-- Fetch a resolved Lexicon schema from upstream `https://lexicon.garden/xrpc/com.atproto.lexicon.resolveLexicon`. -/
def fetchLexiconFromGarden (nsid : String) (nowSec : Nat) : IO (Option IndexedLexiconRecord) := do
  let url := s!"https://lexicon.garden/xrpc/com.atproto.lexicon.resolveLexicon?nsid={urlEncode nsid}"
  let .ok resp ← httpClientRequest "GET" url [("Accept", "application/json")] ByteArray.empty true 5000
    | return none
  if resp.status != 200 then return none
  let .ok j := Lean.Json.parse (String.fromUTF8Lossy resp.body)
    | return none
  let schema := j.getObjValD "schema"
  if (Lexicon.jsonObjPairs? schema).isNone then return none
  let uri := (j.getObjValAs? String "uri").toOption.getD s!"at://did:web:lexicon.garden/com.atproto.lexicon.schema/{nsid}"
  let cid := (j.getObjValAs? String "cid").toOption.getD (Lexicon.computeSchemaCid schema)
  let authDid :=
    match Syntax.AtUri.parse uri with
    | some u => u.authority
    | none => "did:web:lexicon.garden"
  return some (mkIndexedLexicon nsid uri cid authDid schema true "lexicon.garden" nowSec)

/-- Resolve an ATProto Lexicon NSID across:
    1. Hosted local `com.atproto.lexicon.schema/<nsid>` records,
    2. In-memory / persisted `st.lexiconCache` (unless `refresh = true`),
    3. Built-in ATProto / Bluesky / Spaces / Lexicon Garden core registry (unless `refresh = true`),
    4. Live `_lexicon.<authority>` DNS-over-HTTPS TXT -> DID Document -> remote PDS `getRecord`,
    5. Live `https://lexicon.garden` upstream resolver fallback,
    6. Fallback to local cache / built-in registry if `refresh = true` and network is unreachable. -/
def resolveLexiconByNsid
    (stMutex : Std.Mutex PdsState)
    (nsid : String)
    (refresh : Bool := false)
    (identityOpt : Option String := none)
    (allowRemote : Bool := true) : IO (Option IndexedLexiconRecord) := do
  if !Syntax.isValidNsid nsid then
    return none
  let nowUs ← nowMicros
  let nowSec := (nowUs / 1000000).toNat
  let st ← stMutex.atomically get

  -- Explicit identity override (`did:...` or handle)
  if let some ident := identityOpt then
    let cleanIdent := ident.trimAscii.toString
    if !cleanIdent.isEmpty then
      let targetDidOpt ←
        if Syntax.isValidDid cleanIdent then pure (some cleanIdent)
        else resolveHandleToDid stMutex cleanIdent
      if let some targetDid := targetDidOpt then
        if let some hit ← fetchLexiconFromDidPds stMutex targetDid nsid "identity" nowSec then
          stMutex.atomically do
            modify fun s => { s with lexiconCache := s.lexiconCache.insert nsid hit }
          return some hit

  -- 1. Check hosted local account `com.atproto.lexicon.schema/<nsid>` records
  if let some hosted ← findHostedLexiconRecord st nsid none nowSec then
    stMutex.atomically do
      modify fun s => { s with lexiconCache := s.lexiconCache.insert nsid hosted }
    return some hosted

  -- 2. Check cached lexicons when not forcing refresh
  if !refresh then
    if let some cached := st.lexiconCache.get? nsid then
      return some cached
    if let some builtin := Lexicon.builtinLexiconMap.get? nsid then
      let cid := Lexicon.computeSchemaCid builtin
      let uri := s!"at://{st.config.serviceDid}/com.atproto.lexicon.schema/{nsid}"
      return some (mkIndexedLexicon nsid uri cid st.config.serviceDid builtin true "builtin" nowSec)

  -- 3. Live network resolution via `_lexicon.<authority>` DoH TXT -> remote PDS, then `lexicon.garden`
  if allowRemote then
    if let some authDid ← resolveLexiconAuthorityViaDoh nsid then
      if let some dnsHit ← fetchLexiconFromDidPds stMutex authDid nsid "dns" nowSec then
        stMutex.atomically do
          let s ← get
          let s' := { s with lexiconCache := s.lexiconCache.insert nsid dnsHit }
          set s'
          saveServerMeta s'
        return some dnsHit

    if let some gardenHit ← fetchLexiconFromGarden nsid nowSec then
      stMutex.atomically do
        let s ← get
        let s' := { s with lexiconCache := s.lexiconCache.insert nsid gardenHit }
        set s'
        saveServerMeta s'
      return some gardenHit

  -- 4. Fallback to cache / built-in if `refresh` could not reach network
  if let some cached := st.lexiconCache.get? nsid then
    return some cached
  if let some builtin := Lexicon.builtinLexiconMap.get? nsid then
    let cid := Lexicon.computeSchemaCid builtin
    let uri := s!"at://{st.config.serviceDid}/com.atproto.lexicon.schema/{nsid}"
    return some (mkIndexedLexicon nsid uri cid st.config.serviceDid builtin true "builtin" nowSec)
  return none

/-- Gather all currently known/indexed Lexicon records (merging built-in, cached, and hosted `com.atproto.lexicon.schema` records). -/
def collectAllIndexedLexicons (st : PdsState) (nowSec : Nat := 0) : IO (List IndexedLexiconRecord) := do
  let mut merged : Std.HashMap String IndexedLexiconRecord := {}
  for (nsid, sch) in Lexicon.builtinLexiconMap.toList do
    let cid := Lexicon.computeSchemaCid sch
    let uri := s!"at://{st.config.serviceDid}/com.atproto.lexicon.schema/{nsid}"
    merged := merged.insert nsid (mkIndexedLexicon nsid uri cid st.config.serviceDid sch true "builtin" nowSec)
  for (nsid, lx) in st.lexiconCache.toList do
    merged := merged.insert nsid lx
  for acc in st.accounts do
    if acc.status != some "takendown" then
      for (path, recCid) in acc.repo.mst.toList do
        if path.startsWith "com.atproto.lexicon.schema/" then
          let nsid := (path.drop 27).toString
          if Syntax.isValidNsid nsid then
            if let some bytes ← loadAccountBlockBytes st.config.dataDir acc recCid then
              if let .ok cv := DagCbor.decode bytes then
                let sch := cv.toJson
                let uri := s!"at://{acc.did}/{path}"
                merged := merged.insert nsid (mkIndexedLexicon nsid uri recCid.toString acc.did sch true "hosted" nowSec)
  let list := merged.toList.map (·.2)
  return list.mergeSort (fun a b => decide (a.nsid < b.nsid))

/-! ## Record Validation Gate for `repo.createRecord`, `putRecord`, `applyWrites`, and `space.*` -/

/-- Validate a repository or space record write according to ATProto `validate : Option Bool`:
    - `some false` -> skip Lexicon schema check, return `.ok "unknown"`
    - `some true`  -> strictly resolve Lexicon schema (including network/DNS/`lexicon.garden`) and validate `rkey` + `record`, returning `.ok "valid"` or `.error (400, errName, msg)`
    - `none`       -> strictly validate `com.atproto.lexicon.schema` records; optimistically validate other records against known local/cached/built-in schemas (returning `"valid"` if conforming, `"unknown"` otherwise). -/
def validateRepoRecordWrite
    (stMutex : Std.Mutex PdsState)
    (collection : String)
    (rkeyOpt : Option String)
    (recJson : Lean.Json)
    (validateOpt : Option Bool) : IO (Except (Nat × String × String) String) := do
  match validateOpt with
  | some false =>
    return .ok "unknown"
  | some true =>
    if collection == "com.atproto.lexicon.schema" then
      let schErrs := Lexicon.validateLexiconSchema recJson
      if !schErrs.isEmpty then
        return .error (400, "InvalidRequest", "Invalid Lexicon v1 schema: " ++ "; ".intercalate schErrs)
      if let (some rk, .ok idStr) := (rkeyOpt, recJson.getObjValAs? String "id") then
        if rk != idStr then
          return .error (400, "InvalidRequest", s!"Record key '{rk}' must match schema id '{idStr}'")
      return .ok "valid"
    let some lx ← resolveLexiconByNsid stMutex collection false none true
      | return .error (400, "LexiconNotFound", s!"No Lexicon schema resolved for collection '{collection}'")
    let st ← stMutex.atomically get
    let errs := Lexicon.validateRecordAgainstSchema lx.schema recJson rkeyOpt (lookupKnownLexiconPure st)
    if !errs.isEmpty then
      return .error (400, "InvalidRequest", s!"Record failed Lexicon validation for '{collection}': " ++ "; ".intercalate errs)
    return .ok "valid"
  | none =>
    if collection == "com.atproto.lexicon.schema" then
      let schErrs := Lexicon.validateLexiconSchema recJson
      if !schErrs.isEmpty then
        return .error (400, "InvalidRequest", "Invalid Lexicon v1 schema: " ++ "; ".intercalate schErrs)
      if let (some rk, .ok idStr) := (rkeyOpt, recJson.getObjValAs? String "id") then
        if rk != idStr then
          return .error (400, "InvalidRequest", s!"Record key '{rk}' must match schema id '{idStr}'")
      return .ok "valid"
    let st ← stMutex.atomically get
    match ← resolveLexiconByNsid stMutex collection false none false with
    | none => return .ok "unknown"
    | some lx =>
      let errs := Lexicon.validateRecordAgainstSchema lx.schema recJson rkeyOpt (lookupKnownLexiconPure st)
      if errs.isEmpty then return .ok "valid" else return .ok "unknown"

/-- Update `st.lexiconCache` when a hosted account creates, updates, or deletes a `com.atproto.lexicon.schema/<nsid>` record. -/
def syncHostedLexiconCacheOnWrite
    (stMutex : Std.Mutex PdsState)
    (authorDid : String)
    (actualPath : String)
    (recCidOpt : Option CID)
    (recJsonOpt : Option Lean.Json)
    (nowSec : Nat) : IO Unit := do
  if !actualPath.startsWith "com.atproto.lexicon.schema/" then
    return
  let nsid := (actualPath.drop 27).toString
  if !Syntax.isValidNsid nsid then
    return
  match recCidOpt, recJsonOpt with
  | some cid, some schJson =>
    let uri := s!"at://{authorDid}/{actualPath}"
    let entry := mkIndexedLexicon nsid uri cid.toString authorDid schJson true "hosted" nowSec
    stMutex.atomically do
      let s ← get
      let s' := { s with lexiconCache := s.lexiconCache.insert nsid entry }
      set s'
      saveServerMeta s'
  | _, _ =>
    stMutex.atomically do
      let s ← get
      let s' := { s with lexiconCache := s.lexiconCache.erase nsid }
      set s'
      saveServerMeta s'

/-! ## `lexicon.garden` XRPC Handlers (`resolveLexicon`, `validate`, `garden.lexicon.browse`) -/

private def etagMatchesHeader (etagVal : String) (hdr : String) : Bool :=
  let bare := (etagVal.replace "\"" "").trimAscii.toString
  (hdr.splitOn ",").any fun item =>
    let tok := ((item.trimAscii.toString.replace "W/" "").replace "\"" "").trimAscii.toString
    tok == "*" || tok == bare

/-- `GET /xrpc/com.atproto.lexicon.resolveLexicon?nsid=<nsid>[&refresh=true]` with `ETag`, `If-None-Match` (`304`), and `If-Match` (`412`). -/
def handleLexiconResolveXrpc (stMutex : Std.Mutex PdsState) (req : HttpRequest) : IO HttpResponse := do
  let some rawNsid := req.query? "nsid"
    | return HttpResponse.xrpcError 400 "InvalidRequest" "missing required 'nsid' query parameter"
  let nsid := rawNsid.trimAscii.toString
  if !Syntax.isValidNsid nsid then
    return HttpResponse.xrpcError 400 "InvalidRequest" s!"Invalid NSID '{nsid}'"
  let refresh := req.query? "refresh" == some "true" || req.query? "refresh" == some "1"
  let some lx ← resolveLexiconByNsid stMutex nsid refresh none true
    | return HttpResponse.xrpcError 404 "LexiconNotFound" s!"No lexicon was resolved for NSID '{nsid}'"
  let etag := s!"\"{lx.cid}\""
  let cacheHeaders := [("ETag", etag), ("Cache-Control", "public, max-age=300")]

  if let some ifMatch := req.header? "if-match" then
    if !etagMatchesHeader etag ifMatch then
      return {
        status := 412
        statusText := "Precondition Failed"
        headers := cacheHeaders
        body := ByteArray.empty
      }

  if let some ifNoneMatch := req.header? "if-none-match" then
    if etagMatchesHeader etag ifNoneMatch then
      return {
        status := 304
        statusText := "Not Modified"
        headers := cacheHeaders
        body := ByteArray.empty
      }

  return HttpResponse.json 200 (Lean.Json.mkObj [
    ("uri", .str lx.uri),
    ("cid", .str lx.cid),
    ("schema", lx.schema)
  ]) cacheHeaders

/-- Collect all external NSIDs referenced inside a Lexicon schema JSON so `validate` can pre-warm external refs when needed. -/
private partial def collectReferencedNsids (j : Lean.Json) : List String :=
  match j with
  | .obj kvs =>
    let pairs := kvs.toList
    let directRef : List String :=
      match (pairs.find? (fun (k, _) => k == "ref")).bind (fun (_, v) => v.getStr?.toOption) with
      | some r =>
        if r.startsWith "#" then []
        else [(r.splitOn "#").headD ""]
      | none => []
    let unionRefs : List String :=
      match (pairs.find? (fun (k, _) => k == "refs")).bind (fun (_, v) => Lexicon.jsonStringArray? v) with
      | some rs =>
        rs.filterMap fun r =>
          if r.startsWith "#" then none
          else some ((r.splitOn "#").headD "")
      | none => []
    let children := pairs.flatMap (fun (_, child) => collectReferencedNsids child)
    ((directRef ++ unionRefs ++ children).filter Syntax.isValidNsid).eraseDups
  | .arr xs =>
    (xs.toList.flatMap collectReferencedNsids).eraseDups
  | _ => []

/-- `POST /xrpc/com.atproto.lexicon.validate` — validates a Lexicon v1 schema and optional `record`, `params`, or `input`. -/
def handleLexiconValidateXrpc (stMutex : Std.Mutex PdsState) (req : HttpRequest) : IO HttpResponse := do
  if req.method != "POST" then
    return HttpResponse.xrpcError 405 "MethodNotAllowed" "POST required"
  let j ← match req.jsonBody with
    | .ok v => pure v
    | .error e => return HttpResponse.xrpcError 400 "InvalidRequest" e
  let some schema := (j.getObjVal? "schema").toOption
    | return HttpResponse.xrpcError 400 "InvalidRequest" "missing required 'schema' object"
  if (Lexicon.jsonObjPairs? schema).isNone then
    return HttpResponse.xrpcError 400 "InvalidRequest" "'schema' must be a JSON object"
  let recordOpt := match j.getObjVal? "record" with | .ok v => if v.isNull then none else some v | .error _ => none
  let paramsOpt := match j.getObjVal? "params" with | .ok v => if v.isNull then none else some v | .error _ => none
  let inputOpt  := match j.getObjVal? "input"  with | .ok v => if v.isNull then none else some v | .error _ => none
  let flags := Lexicon.parseValidationFlags (j.getObjValD "flags")

  let curId := (schema.getObjValAs? String "id").toOption.getD ""
  if !flags.skipExternalRefs && (recordOpt.isSome || paramsOpt.isSome || inputOpt.isSome) then
    for extNsid in collectReferencedNsids schema do
      if extNsid != curId && !(flags.externalSchemas.any (fun (k, _) => k == extNsid)) then
        let stNow ← stMutex.atomically get
        if (lookupKnownLexiconPure stNow extNsid).isNone then
          let _ ← resolveLexiconByNsid stMutex extNsid false none true

  let st ← stMutex.atomically get
  let (valid, errs) := Lexicon.evaluateLexiconValidate schema recordOpt paramsOpt inputOpt (lookupKnownLexiconPure st) flags
  return HttpResponse.json 200 (Lean.Json.mkObj [
    ("valid", .bool valid),
    ("errors", .arr (errs.map Lean.Json.str).toArray)
  ])

private def encodeBrowseCursor (nsid : String) : String :=
  base64UrlEncode nsid.toUTF8

private def decodeBrowseCursor (cur : String) : Option String := do
  let raw ← base64UrlDecode cur.trimAscii.toString
  let s := String.fromUTF8Lossy raw
  if Lexicon.isValidNsidPrefix s then some s else none

/-- `GET /xrpc/garden.lexicon.browse?prefix=<prefix>[&lexiconType=...][&limit=...][&cursor=...]` -/
def handleGardenBrowseXrpc (stMutex : Std.Mutex PdsState) (req : HttpRequest) : IO HttpResponse := do
  let some rawPrefix := req.query? "prefix"
    | return HttpResponse.xrpcError 400 "InvalidPrefix" "missing required 'prefix' query parameter"
  let pfx := rawPrefix.trimAscii.toString
  if !Lexicon.isValidNsidPrefix pfx then
    return HttpResponse.xrpcError 400 "InvalidPrefix" s!"'{pfx}' is not a valid NSID segment prefix"

  let typeFilterOpt := (req.query? "lexiconType").map (·.trimAscii.toString)
  if let some lt := typeFilterOpt then
    if !lt.isEmpty && lt != "record" && lt != "query" && lt != "procedure" && lt != "subscription" && lt != "permission-set" then
      return HttpResponse.xrpcError 400 "InvalidRequest" s!"Unsupported lexiconType '{lt}'"

  let limitRaw := (req.queryNat? "limit").getD 50
  if limitRaw < 1 || limitRaw > 100 then
    return HttpResponse.xrpcError 400 "InvalidRequest" "limit must be between 1 and 100"
  let limit := limitRaw

  let cursorAfterOpt ← match req.query? "cursor" with
    | none => pure none
    | some c =>
      if c.isEmpty then pure none
      else
        match decodeBrowseCursor c with
        | some decoded => pure (some decoded)
        | none => return HttpResponse.xrpcError 400 "InvalidCursor" "Cursor is malformed or does not decode"

  let nowUs ← nowMicros
  let nowSec := (nowUs / 1000000).toNat
  let st ← stMutex.atomically get
  let allLocal ← collectAllIndexedLexicons st nowSec
  let mut matchedNsids : List String :=
    (allLocal.filter fun lx =>
      Lexicon.nsidMatchesSegmentPrefix pfx lx.nsid &&
      (match typeFilterOpt with
       | none => true
       | some "" => true
       | some wantType => lx.lexiconType == wantType)).map (·.nsid)

  -- Optional upstream `lexicon.garden` federation when `federate=true` or when local catalog has 0 matches for an external prefix
  let wantFederate := req.query? "federate" == some "true"
  if wantFederate then
    let mut upUrl := s!"https://lexicon.garden/xrpc/garden.lexicon.browse?prefix={urlEncode pfx}&limit=100"
    if let some lt := typeFilterOpt then
      if !lt.isEmpty then upUrl := upUrl ++ s!"&lexiconType={urlEncode lt}"
    if let .ok resp ← httpClientRequest "GET" upUrl [("Accept", "application/json")] ByteArray.empty true 4500 then
      if resp.status == 200 then
        if let .ok uj := Lean.Json.parse (String.fromUTF8Lossy resp.body) then
          if let some remoteList := (uj.getObjVal? "lexicons").toOption.bind Lexicon.jsonStringArray? then
            matchedNsids := matchedNsids ++ (remoteList.filter (Lexicon.nsidMatchesSegmentPrefix pfx))

  let sortedUnique := (matchedNsids.mergeSort (fun a b => decide (a < b))).eraseDups
  let afterCur :=
    match cursorAfterOpt with
    | none => sortedUnique
    | some lastSeen => sortedUnique.filter (fun n => decide (lastSeen < n))
  let page := afterCur.take limit
  let mut fields : List (String × Lean.Json) := [
    ("lexicons", .arr (page.map Lean.Json.str).toArray)
  ]
  if afterCur.length > limit then
    if let some lastItem := page.getLast? then
      fields := fields ++ [("cursor", .str (encodeBrowseCursor lastItem))]
  return HttpResponse.json 200 (Lean.Json.mkObj fields)

/-! ## `llms.txt` & `/lexicon/<did>/<nsid>/llms.txt` Markdown Endpoints -/

def handleRootLlmsTxt (stMutex : Std.Mutex PdsState) : IO HttpResponse := do
  let nowUs ← nowMicros
  let nowSec := (nowUs / 1000000).toNat
  let st ← stMutex.atomically get
  let allLex ← collectAllIndexedLexicons st nowSec
  let base := st.config.publicUrl
  let mut doc :=
    s!"# LeanPDS & Lexicon Garden — {st.config.hostname}\n\n" ++
    "> Formally verified AT Protocol Personal Data Server (PDS) & Lexicon Garden Schema Resolver, Validator, Browser, and MCP Server written in Lean 4.\n\n" ++
    s!"- **Service DID**: `{st.config.serviceDid}`\n" ++
    s!"- **Base URL**: `{base}`\n" ++
    s!"- **Version**: `{leanPdsVersion}`\n\n" ++
    "## Lexicon & Identity XRPC API\n\n" ++
    "- `GET " ++ base ++ "/xrpc/com.atproto.lexicon.resolveLexicon?nsid=<nsid>[&refresh=true]` — Resolve an NSID to `{ uri, cid, schema }` with `ETag` conditional caching.\n" ++
    "- `POST " ++ base ++ "/xrpc/com.atproto.lexicon.validate` — Validate a Lexicon v1 schema and optional `record`, `params`, `input`, and `flags`.\n" ++
    "- `GET " ++ base ++ "/xrpc/garden.lexicon.browse?prefix=<prefix>[&lexiconType=...][&limit=...][&cursor=...]` — Browse segment-aligned NSID prefixes.\n" ++
    "- `GET " ++ base ++ "/xrpc/com.atproto.identity.resolveIdentity?identifier=<did-or-handle>` — Resolve and bi-directionally verify an ATProto identity.\n" ++
    "- `POST " ++ base ++ "/mcp` — Read-only Model Context Protocol (MCP) JSON-RPC 2.0 endpoint (`resolve_lexicon`, `search_lexicons`, `describe_lexicon`, `validate_lexicon`, `check_compatibility`, `discover_permission_sets`, and `lexicon://browse/{prefix}`).\n\n" ++
    "## Indexed & Hosted Lexicons\n\n"
  for lx in allLex do
    doc := doc ++ s!"- [`{lx.nsid}`]({base}/lexicon/{lx.authorityDid}/{lx.nsid}/llms.txt) (`{lx.lexiconType}`, source: `{lx.source}`)\n"
  return HttpResponse.text 200 doc "text/markdown; charset=utf-8"

def handleLexiconPathRequest (stMutex : Std.Mutex PdsState) (subPath : String) : IO HttpResponse := do
  -- Matches `/lexicon/<did-or-handle>/<nsid>` or `/lexicon/<did-or-handle>/<nsid>/llms.txt`
  let parts := (subPath.splitOn "/").filter (fun s => !s.isEmpty)
  match parts with
  | [ident, nsid] | [ident, nsid, "llms.txt"] =>
    let decIdent := urlDecode ident
    let decNsid := urlDecode nsid
    if !Syntax.isValidNsid decNsid then
      return HttpResponse.xrpcError 400 "InvalidRequest" s!"Invalid lexicon NSID '{decNsid}'"
    let some lx ← resolveLexiconByNsid stMutex decNsid false (some decIdent) true
      | return HttpResponse.xrpcError 404 "LexiconNotFound" s!"Lexicon '{decNsid}' not found"
    let md := Lexicon.renderLexiconMarkdown lx.nsid lx.uri lx.cid lx.authorityDid lx.schema
    return HttpResponse.text 200 md "text/markdown; charset=utf-8"
  | _ =>
    return HttpResponse.xrpcError 404 "NotFound" "Expected /lexicon/{did}/{nsid}/llms.txt"

/-! ## Model Context Protocol (`POST /mcp`) JSON-RPC 2.0 Server (`lexicon.garden/mcp` Parity) -/

private def mcpToolsDescriptor : Lean.Json :=
  Lean.Json.arr #[
    Lean.Json.mkObj [
      ("name", .str "resolve_lexicon"),
      ("description", .str "Resolve an ATProtocol lexicon by NSID through local hosting, `_lexicon` DNS authority, or lexicon.garden fallback. Returns schema, AT-URI, CID, authority DID, and resolution source."),
      ("inputSchema", Lean.Json.mkObj [
        ("type", .str "object"),
        ("required", .arr #[.str "nsid"]),
        ("properties", Lean.Json.mkObj [
          ("nsid", Lean.Json.mkObj [("type", .str "string"), ("description", .str "The NSID to resolve (e.g. 'app.bsky.feed.post')")]),
          ("refresh", Lean.Json.mkObj [("type", .str "boolean"), ("description", .str "Read fresh from the network even when cached")])
        ])
      ])
    ],
    Lean.Json.mkObj [
      ("name", .str "search_lexicons"),
      ("description", .str "Search indexed ATProtocol lexicons by NSID words, descriptions, definition names, or field names."),
      ("inputSchema", Lean.Json.mkObj [
        ("type", .str "object"),
        ("required", .arr #[.str "query"]),
        ("properties", Lean.Json.mkObj [
          ("query", Lean.Json.mkObj [("type", .str "string"), ("description", .str "Keywords or -excluded terms to search for")]),
          ("mode", Lean.Json.mkObj [("type", .str "string"), ("enum", .arr #[.str "keyword", .str "semantic"])]),
          ("lexicon_types", Lean.Json.mkObj [
            ("type", .str "array"),
            ("items", Lean.Json.mkObj [("type", .str "string"), ("enum", .arr #[.str "record", .str "query", .str "procedure", .str "subscription", .str "permission-set"])])
          ]),
          ("include_non_authoritative", Lean.Json.mkObj [("type", .str "boolean")]),
          ("limit", Lean.Json.mkObj [("type", .str "integer"), ("minimum", .num 1), ("maximum", .num 20)])
        ])
      ])
    ],
    Lean.Json.mkObj [
      ("name", .str "describe_lexicon"),
      ("description", .str "Get detailed Markdown & structured documentation for an ATProtocol lexicon schema or specific fragment (`nsid#def`)."),
      ("inputSchema", Lean.Json.mkObj [
        ("type", .str "object"),
        ("required", .arr #[.str "lexicon"]),
        ("properties", Lean.Json.mkObj [
          ("lexicon", Lean.Json.mkObj [("type", .str "string"), ("description", .str "Lexicon NSID or NSID#fragment")]),
          ("identity", Lean.Json.mkObj [("type", .str "string"), ("description", .str "Optional authority DID or handle")]),
          ("language", Lean.Json.mkObj [("type", .str "string"), ("description", .str "Optional preferred ISO 639 language tag")])
        ])
      ])
    ],
    Lean.Json.mkObj [
      ("name", .str "validate_lexicon"),
      ("description", .str "Validate a Lexicon v1 schema and optionally validate a record, query params, or procedure input against it."),
      ("inputSchema", Lean.Json.mkObj [
        ("type", .str "object"),
        ("required", .arr #[.str "schema"]),
        ("properties", Lean.Json.mkObj [
          ("schema", Lean.Json.mkObj [("type", .str "object")]),
          ("record", Lean.Json.mkObj [("type", .str "object")]),
          ("params", Lean.Json.mkObj [("type", .str "object")]),
          ("input", Lean.Json.mkObj [("type", .str "object")]),
          ("flags", Lean.Json.mkObj [("type", .str "object")])
        ])
      ])
    ],
    Lean.Json.mkObj [
      ("name", .str "check_compatibility"),
      ("description", .str "Check backward compatibility between two versions of an ATProtocol Lexicon schema (`from_schema` + `to_schema`)."),
      ("inputSchema", Lean.Json.mkObj [
        ("type", .str "object"),
        ("properties", Lean.Json.mkObj [
          ("from_schema", Lean.Json.mkObj [("type", .str "object")]),
          ("to_schema", Lean.Json.mkObj [("type", .str "object")]),
          ("nsid", Lean.Json.mkObj [("type", .str "string")]),
          ("from_cid", Lean.Json.mkObj [("type", .str "string")]),
          ("to_cid", Lean.Json.mkObj [("type", .str "string")])
        ])
      ])
    ],
    Lean.Json.mkObj [
      ("name", .str "discover_permission_sets"),
      ("description", .str "Discover ATProtocol `permission-set` lexicon schemas covering a list of collections and/or XRPC methods, returning `include:<nsid>` OAuth scope strings."),
      ("inputSchema", Lean.Json.mkObj [
        ("type", .str "object"),
        ("required", .arr #[.str "collections"]),
        ("properties", Lean.Json.mkObj [
          ("collections", Lean.Json.mkObj [("type", .str "array"), ("items", Lean.Json.mkObj [("type", .str "string")])]),
          ("methods", Lean.Json.mkObj [("type", .str "array"), ("items", Lean.Json.mkObj [("type", .str "string")])])
        ])
      ])
    ]
  ]

private def mkMcpToolResult (payload : Lean.Json) (isError : Bool := false) : Lean.Json :=
  Lean.Json.mkObj [
    ("content", .arr #[
      Lean.Json.mkObj [
        ("type", .str "text"),
        ("text", .str payload.pretty)
      ]
    ]),
    ("structuredContent", payload),
    ("isError", .bool isError)
  ]

private def jsonRpcOk (reqId : Lean.Json) (res : Lean.Json) : Lean.Json :=
  Lean.Json.mkObj [
    ("jsonrpc", .str "2.0"),
    ("id", reqId),
    ("result", res)
  ]

private def jsonRpcErr (reqId : Lean.Json) (code : Int) (msg : String) : Lean.Json :=
  Lean.Json.mkObj [
    ("jsonrpc", .str "2.0"),
    ("id", reqId),
    ("error", Lean.Json.mkObj [
      ("code", .num ⟨code, 0⟩),
      ("message", .str msg)
    ])
  ]

private def containsSubstrLower (haystackLower needleLower : String) : Bool :=
  needleLower.isEmpty || (haystackLower.splitOn needleLower).length > 1

private def handleSingleMcpRpc (stMutex : Std.Mutex PdsState) (rpcObj : Lean.Json) : IO (Option Lean.Json) := do
  let hasId := (rpcObj.getObjVal? "id").isOk
  let reqId := rpcObj.getObjValD "id"
  let some method := (rpcObj.getObjValAs? String "method").toOption
    | return some (jsonRpcErr reqId (-32600) "Invalid Request: missing 'method'")
  let params := rpcObj.getObjValD "params"

  -- JSON-RPC 2.0 notifications (e.g. `notifications/initialized`) require no response object
  if !hasId || method.startsWith "notifications/" then
    return none

  match method with
  | "ping" =>
    return some (jsonRpcOk reqId (Lean.Json.mkObj []))

  | "initialize" =>
    return some (jsonRpcOk reqId (Lean.Json.mkObj [
      ("protocolVersion", .str "2025-11-25"),
      ("capabilities", Lean.Json.mkObj [
        ("completions", Lean.Json.mkObj []),
        ("resources", Lean.Json.mkObj []),
        ("tools", Lean.Json.mkObj [])
      ]),
      ("serverInfo", Lean.Json.mkObj [
        ("name", .str "leanpds-lexicon-garden"),
        ("version", .str leanPdsVersion)
      ]),
      ("instructions", .str "Read-only, unauthenticated ATProtocol Lexicon Garden & LeanPDS MCP server. Use resolve_lexicon, search_lexicons, describe_lexicon, validate_lexicon, check_compatibility, discover_permission_sets, and the lexicon://browse/{prefix} resource.")
    ]))

  | "tools/list" =>
    return some (jsonRpcOk reqId (Lean.Json.mkObj [("tools", mcpToolsDescriptor)]))

  | "resources/list" =>
    return some (jsonRpcOk reqId (Lean.Json.mkObj [("resources", .arr #[])]))

  | "resources/templates/list" =>
    return some (jsonRpcOk reqId (Lean.Json.mkObj [
      ("resourceTemplates", .arr #[
        Lean.Json.mkObj [
          ("name", .str "Browse Lexicons"),
          ("description", .str "Browse the lexicon namespace tree. Use a dot-separated NSID prefix (e.g. 'app.bsky') or empty for root."),
          ("mimeType", .str "application/json"),
          ("uriTemplate", .str "lexicon://browse/{prefix}")
        ]
      ])
    ]))

  | "resources/read" =>
    let some uri := (params.getObjValAs? String "uri").toOption
      | return some (jsonRpcErr reqId (-32602) "Missing required 'uri' parameter")
    if !uri.startsWith "lexicon://browse" then
      return some (jsonRpcErr reqId (-32602) s!"Unsupported resource URI '{uri}'")
    let rawTail := (uri.drop 16).toString
    let pfx := (if rawTail.startsWith "/" then (rawTail.drop 1).toString else rawTail).trimAscii.toString
    let nowUs ← nowMicros
    let nowSec := (nowUs / 1000000).toNat
    let st ← stMutex.atomically get
    let allLex ← collectAllIndexedLexicons st nowSec
    let matching := allLex.filter (fun lx => Lexicon.nsidMatchesSegmentPrefix pfx lx.nsid)
    let pfxSegs := if pfx.isEmpty then 0 else (pfx.splitOn ".").length
    let mut childNamespaces : List String := []
    let mut directLexicons : List Lean.Json := []
    for lx in matching do
      let segs := lx.nsid.splitOn "."
      if segs.length == pfxSegs + 1 || pfx == lx.nsid then
        let shortName := segs.getLast!
        directLexicons := directLexicons ++ [Lean.Json.mkObj [
          ("did", .str lx.authorityDid),
          ("name", .str shortName),
          ("nsid", .str lx.nsid)
        ]]
      else if segs.length > pfxSegs + 1 then
        let nextNs := ".".intercalate (segs.take (pfxSegs + 1))
        if !childNamespaces.any (· == nextNs) then
          childNamespaces := childNamespaces ++ [nextNs]
    let payload := Lean.Json.mkObj [
      ("prefix", .str pfx),
      ("namespaces", .arr (childNamespaces.map Lean.Json.str).toArray),
      ("lexicons", .arr directLexicons.toArray),
      ("totalCount", .num matching.length)
    ]
    return some (jsonRpcOk reqId (Lean.Json.mkObj [
      ("contents", .arr #[
        Lean.Json.mkObj [
          ("uri", .str uri),
          ("mimeType", .str "application/json"),
          ("text", .str payload.compress)
        ]
      ])
    ]))

  | "tools/call" =>
    let some toolName := (params.getObjValAs? String "name").toOption
      | return some (jsonRpcErr reqId (-32602) "Missing tool 'name'")
    let args := params.getObjValD "arguments"
    let nowUs ← nowMicros
    let nowSec := (nowUs / 1000000).toNat

    match toolName with
    | "resolve_lexicon" =>
      let some nsid := (args.getObjValAs? String "nsid").toOption
        | return some (jsonRpcOk reqId (mkMcpToolResult (Lean.Json.mkObj [("error", .str "Missing 'nsid'")]) true))
      let refresh := (args.getObjValAs? Bool "refresh").toOption.getD false
      match ← resolveLexiconByNsid stMutex nsid.trimAscii.toString refresh none true with
      | none =>
        return some (jsonRpcOk reqId (mkMcpToolResult (Lean.Json.mkObj [
          ("error", .str "LexiconNotFound"),
          ("nsid", .str nsid)
        ]) true))
      | some lx =>
        return some (jsonRpcOk reqId (mkMcpToolResult (Lean.Json.mkObj [
          ("nsid", .str lx.nsid),
          ("uri", .str lx.uri),
          ("cid", .str lx.cid),
          ("authorityDid", .str lx.authorityDid),
          ("source", .str lx.source),
          ("schema", lx.schema)
        ])))

    | "search_lexicons" =>
      let some query := (args.getObjValAs? String "query").toOption
        | return some (jsonRpcOk reqId (mkMcpToolResult (Lean.Json.mkObj [("error", .str "Missing 'query'")]) true))
      let limit := Nat.min 20 (Nat.max 1 ((args.getObjValAs? Nat "limit").toOption.getD 10))
      let typeFilters := ((args.getObjVal? "lexicon_types").toOption.bind Lexicon.jsonStringArray?).getD []
      let incNonAuth := (args.getObjValAs? Bool "include_non_authoritative").toOption.getD false
      let rawTokens := (query.toLower.replace "\"" "").splitOn " " |>.filter (fun s => !s.isEmpty)
      let posTerms := rawTokens.filter (fun t => !t.startsWith "-")
      let negTerms := (rawTokens.filter (fun t => t.startsWith "-" && t.length > 1)).map (fun t => (t.drop 1).toString)
      let st ← stMutex.atomically get
      let allLex ← collectAllIndexedLexicons st nowSec
      let hits := (allLex.filter fun lx =>
        (incNonAuth || lx.authoritative) &&
        (typeFilters.isEmpty || typeFilters.any (· == lx.lexiconType)) &&
        (let hay := (lx.nsid ++ " " ++ lx.schema.compress).toLower
         posTerms.all (containsSubstrLower hay) &&
         !negTerms.any (containsSubstrLower hay))).take limit
      let resArr := hits.map fun lx =>
        let mainDef := (lx.schema.getObjValD "defs").getObjValD "main"
        let desc := (mainDef.getObjValAs? String "description").toOption.getD ""
        Lean.Json.mkObj [
          ("nsid", .str lx.nsid),
          ("lexiconType", .str lx.lexiconType),
          ("uri", .str lx.uri),
          ("cid", .str lx.cid),
          ("authorityDid", .str lx.authorityDid),
          ("description", .str desc)
        ]
      return some (jsonRpcOk reqId (mkMcpToolResult (Lean.Json.mkObj [
        ("query", .str query),
        ("results", .arr resArr.toArray),
        ("count", .num resArr.length)
      ])))

    | "describe_lexicon" =>
      let some rawLex := (args.getObjValAs? String "lexicon").toOption
        | return some (jsonRpcOk reqId (mkMcpToolResult (Lean.Json.mkObj [("error", .str "Missing 'lexicon'")]) true))
      let identOpt := (args.getObjValAs? String "identity").toOption
      let (baseNsid, fragOpt) :=
        match rawLex.trimAscii.toString.splitOn "#" with
        | [n] => (n, none)
        | n :: f :: _ => (n, some f)
        | [] => ("", none)
      match ← resolveLexiconByNsid stMutex baseNsid false identOpt true with
      | none =>
        return some (jsonRpcOk reqId (mkMcpToolResult (Lean.Json.mkObj [
          ("error", .str "LexiconNotFound"),
          ("lexicon", .str rawLex)
        ]) true))
      | some lx =>
        let md := Lexicon.renderLexiconMarkdown lx.nsid lx.uri lx.cid lx.authorityDid lx.schema
        let fragDef :=
          match fragOpt with
          | some f => (lx.schema.getObjValD "defs").getObjValD f
          | none => (lx.schema.getObjValD "defs").getObjValD "main"
        return some (jsonRpcOk reqId (mkMcpToolResult (Lean.Json.mkObj [
          ("nsid", .str lx.nsid),
          ("fragment", .str (fragOpt.getD "main")),
          ("uri", .str lx.uri),
          ("cid", .str lx.cid),
          ("authorityDid", .str lx.authorityDid),
          ("lexiconType", .str lx.lexiconType),
          ("definition", fragDef),
          ("documentation", .str md)
        ])))

    | "validate_lexicon" =>
      let some schema := (args.getObjVal? "schema").toOption
        | return some (jsonRpcOk reqId (mkMcpToolResult (Lean.Json.mkObj [("error", .str "Missing 'schema'")]) true))
      let recOpt := match args.getObjVal? "record" with | .ok v => if v.isNull then none else some v | .error _ => none
      let parOpt := match args.getObjVal? "params" with | .ok v => if v.isNull then none else some v | .error _ => none
      let inpOpt := match args.getObjVal? "input"  with | .ok v => if v.isNull then none else some v | .error _ => none
      let flags := Lexicon.parseValidationFlags (args.getObjValD "flags")
      let st ← stMutex.atomically get
      let (valid, errs) := Lexicon.evaluateLexiconValidate schema recOpt parOpt inpOpt (lookupKnownLexiconPure st) flags
      return some (jsonRpcOk reqId (mkMcpToolResult (Lean.Json.mkObj [
        ("valid", .bool valid),
        ("errors", .arr (errs.map Lean.Json.str).toArray)
      ])))

    | "check_compatibility" =>
      let fromOpt ← match args.getObjVal? "from_schema" with
        | .ok fs => pure (if fs.isNull then none else some fs)
        | .error _ =>
          match (args.getObjValAs? String "nsid").toOption with
          | some n => pure ((← resolveLexiconByNsid stMutex n false none true).map (·.schema))
          | none => pure none
      let toOpt ← match args.getObjVal? "to_schema" with
        | .ok ts => pure (if ts.isNull then none else some ts)
        | .error _ =>
          match (args.getObjValAs? String "nsid").toOption with
          | some n => pure ((← resolveLexiconByNsid stMutex n true none true).map (·.schema))
          | none => pure none
      match fromOpt, toOpt with
      | some oldSch, some newSch =>
        let report := Lexicon.checkLexiconCompatibility oldSch newSch
        return some (jsonRpcOk reqId (mkMcpToolResult report))
      | _, _ =>
        return some (jsonRpcOk reqId (mkMcpToolResult (Lean.Json.mkObj [
          ("error", .str "Provide 'from_schema' and 'to_schema' JSON objects (or resolvable 'nsid')")
        ]) true))

    | "discover_permission_sets" =>
      let wantCols := ((args.getObjVal? "collections").toOption.bind Lexicon.jsonStringArray?).getD []
      let wantMethods := ((args.getObjVal? "methods").toOption.bind Lexicon.jsonStringArray?).getD []
      let st ← stMutex.atomically get
      let allLex ← collectAllIndexedLexicons st nowSec
      let permLexs := allLex.filter (fun lx => lx.lexiconType == "permission-set")
      let mut matchesJson : List Lean.Json := []
      for lx in permLexs do
        let (covCols, covMethods) := Lexicon.permissionSetCoverage lx.schema wantCols wantMethods
        if !covCols.isEmpty || !covMethods.isEmpty then
          let mainDef := (lx.schema.getObjValD "defs").getObjValD "main"
          let title := (mainDef.getObjValAs? String "title").toOption.getD lx.nsid
          let detail := (mainDef.getObjValAs? String "detail").toOption.getD ""
          let coversAll :=
            wantCols.all (fun c => covCols.any (· == c)) &&
            wantMethods.all (fun m => covMethods.any (· == m))
          matchesJson := matchesJson ++ [Lean.Json.mkObj [
            ("nsid", .str lx.nsid),
            ("oauthScope", .str s!"include:{lx.nsid}"),
            ("title", .str title),
            ("detail", .str detail),
            ("coversAllRequested", .bool coversAll),
            ("coveredCollections", .arr (covCols.map Lean.Json.str).toArray),
            ("coveredMethods", .arr (covMethods.map Lean.Json.str).toArray),
            ("uri", .str lx.uri)
          ]]
      return some (jsonRpcOk reqId (mkMcpToolResult (Lean.Json.mkObj [
        ("permissionSets", .arr matchesJson.toArray),
        ("count", .num matchesJson.length)
      ])))

    | unknownTool =>
      return some (jsonRpcErr reqId (-32601) s!"Unknown MCP tool '{unknownTool}'")

  | unknownMethod =>
    return some (jsonRpcErr reqId (-32601) s!"Method not found: '{unknownMethod}'")

/-- `POST /mcp` — Read-only Model Context Protocol (MCP) JSON-RPC 2.0 Streamable HTTP handler. -/
def handleMcpHttpRequest (stMutex : Std.Mutex PdsState) (req : HttpRequest) : IO HttpResponse := do
  if req.method == "GET" then
    return HttpResponse.json 200 (Lean.Json.mkObj [
      ("name", .str "leanpds-lexicon-garden"),
      ("protocol", .str "MCP JSON-RPC 2.0 Streamable HTTP"),
      ("endpoint", .str "/mcp")
    ])
  if req.method != "POST" then
    return HttpResponse.xrpcError 405 "MethodNotAllowed" "POST required for /mcp"
  let bodyJson ← match req.jsonBody with
    | .ok v => pure v
    | .error e =>
      return HttpResponse.json 400 (jsonRpcErr .null (-32700) s!"Parse error: {e}")

  match bodyJson with
  | .arr batch =>
    if batch.isEmpty then
      return HttpResponse.json 400 (jsonRpcErr .null (-32600) "Empty JSON-RPC batch")
    let mut responses : List Lean.Json := []
    for item in batch do
      if let some r ← handleSingleMcpRpc stMutex item then
        responses := responses ++ [r]
    if responses.isEmpty then
      return { status := 202, statusText := "Accepted", headers := [], body := ByteArray.empty }
    return HttpResponse.json 200 (.arr responses.toArray)
  | single =>
    match ← handleSingleMcpRpc stMutex single with
    | none =>
      return { status := 202, statusText := "Accepted", headers := [], body := ByteArray.empty }
    | some r =>
      return HttpResponse.json 200 r

end LeanPDS.Server
