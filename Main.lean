import LeanPDS

open LeanPDS.Net
open LeanPDS.Crypto
open LeanPDS.ATProto
open LeanPDS.Storage
open LeanPDS.Server

private def printUsage : IO Unit := do
  IO.println s!"LeanPDS ({leanPdsVersion}) — Formally Verified Production AT Protocol PDS in Lean 4"
  IO.println ""
  IO.println "Usage:"
  IO.println "  leanpds serve [options]                                  Start the HTTP/1.1 + WebSocket PDS server"
  IO.println "  leanpds account create <handle> <password> [options]     Create a local hosted account"
  IO.println "  leanpds account list [options]                           List all hosted accounts & status"
  IO.println "  leanpds account reset-password <ident> <new-pw> [opts]   Reset an account password & revoke sessions"
  IO.println "  leanpds account takedown <ident> [options]               Apply admin takedown to an account"
  IO.println "  leanpds account untakedown <ident> [options]             Lift admin takedown on an account"
  IO.println "  leanpds account delete <ident> [options]                 Permanently delete a hosted account"
  IO.println "  leanpds account export-car <ident> <out.car> [options]   Export a hosted repository to a CARv1 file"
  IO.println "  leanpds account tokens [ident] [options]                 Inspect pending email/2FA/reset/PLC tokens"
  IO.println "  leanpds invite create [uses] [options]                   Generate an invite code"
  IO.println "  leanpds invite list [options]                            List invite codes & remaining uses"
  IO.println "  leanpds backup <destDir> [options]                       Create a consistent hot backup snapshot"
  IO.println "  leanpds inspect [dataDir]                                Inspect hosted accounts, head CIDs & MST stats"
  IO.println "  leanpds verify-car <file.car>                            Verify CARv1 block hashes & reconstruct MST"
  IO.println ""
  IO.println "Server & Tuning Options (also configurable via PDS_* environment variables):"
  IO.println "  --host <addr>               Bind address (default: 0.0.0.0 | env: PDS_HOST)"
  IO.println "  --port <port>               Bind TCP port (default: 2583 | env: PDS_PORT)"
  IO.println "  --hostname <domain>         Public PDS domain (default: localhost | env: PDS_HOSTNAME)"
  IO.println "  --public-url <url>          Public HTTPS URL (default: http://localhost:2583 | env: PDS_PUBLIC_URL)"
  IO.println "  --data-dir <dir>            Persistent storage directory (default: ./data | env: PDS_DATA_DIR)"
  IO.println "  --appview-url <url>         Bluesky AppView URL (default: https://api.bsky.app | env: PDS_APPVIEW_URL)"
  IO.println "  --plc-url <url>             PLC directory URL (default: https://plc.directory | env: PDS_PLC_URL)"
  IO.println "  --relay-url <url>           ATProto Relay URL (default: https://bsky.network | env: PDS_RELAY_URL)"
  IO.println "  --publish-plc               Publish did:plc operations to PLC directory (env: PDS_PUBLISH_PLC=true)"
  IO.println "  --notify-relay              Notify relay via requestCrawl on commits (env: PDS_NOTIFY_RELAY=true)"
  IO.println "  --invite-required           Require invite codes for createAccount (env: PDS_INVITE_REQUIRED=true)"
  IO.println "  --admin-password <pw>       Admin password for Basic Auth & /metrics (env: PDS_ADMIN_PASSWORD)"
  IO.println "  --contact-email <email>     Operator contact email in describeServer (env: PDS_CONTACT_EMAIL)"
  IO.println "  --mail-webhook-url <url>    HTTPS webhook for confirmation/reset/2FA emails (env: PDS_MAIL_WEBHOOK_URL)"
  IO.println "  --dev-return-tokens         Include verification tokens in JSON responses for automated testing"
  IO.println "  --trust-proxy               Trust X-Forwarded-For / CF-Connecting-IP from non-loopback proxies"
  IO.println "  --max-connections <n>       Max concurrent HTTP connections (default: 1024)"
  IO.println "  --max-ws-clients <n>        Max concurrent firehose WebSocket clients (default: 256)"
  IO.println "  --max-blob-mb <mb>          Max single blob upload size in MiB (default: 50)"
  IO.println "  --account-quota-mb <mb>     Per-account blob storage quota in MiB (default: 10240)"
  IO.println "  --rate-limit <req/min>      Per-IP HTTP request limit per minute (default: 3000, 0=unlimited)"
  IO.println "  --login-rate-limit <n>      Max failed logins per 5 minutes per IP+user (default: 30)"
  IO.println "  --write-points-per-hour <n> Per-account ATProto write points/hour (default: 5000)"

private def applyHostname (v : String) (cfg : PdsConfig) : PdsConfig :=
  let hostOnly := (v.splitOn ":").headD v
  let isLocal := hostOnly == "localhost" || hostOnly == "127.0.0.1"
  let pubUrl :=
    if (v.splitOn ":").length > 1 then s!"http://{v}"
    else if isLocal then s!"http://{v}:{cfg.port}"
    else s!"https://{v}"
  let svcDid := s!"did:web:{v.replace ":" "%3A"}"
  let doms := if isLocal then [".localhost", ".test", ".pds.local"] else [s!".{hostOnly}", hostOnly]
  { cfg with hostname := v, publicUrl := pubUrl, serviceDid := svcDid, availableDomains := doms }

private def isTruthyEnv (v : Option String) : Bool :=
  match v.map (·.trimAscii.toString.toLower) with
  | some "1" | some "true" | some "yes" => true
  | _ => false

/-- Load `PDS_*` environment variable defaults before applying explicit CLI flags. -/
private def loadEnvConfig : IO PdsConfig := do
  let mut cfg : PdsConfig := {}
  if let some h ← IO.getEnv "PDS_HOST" then
    if !h.isEmpty then cfg := { cfg with host := h }
  if let some pStr ← IO.getEnv "PDS_PORT" then
    if let some p := pStr.toNat? then cfg := { cfg with port := p.toUInt16 }
  if let some hn ← IO.getEnv "PDS_HOSTNAME" then
    if !hn.isEmpty then cfg := applyHostname hn cfg
  if let some pu ← IO.getEnv "PDS_PUBLIC_URL" then
    if !pu.isEmpty then
      let clean := if pu.endsWith "/" then (pu.dropEnd 1).toString else pu
      cfg := { cfg with publicUrl := clean }
  if let some dd ← IO.getEnv "PDS_DATA_DIR" then
    if !dd.isEmpty then cfg := { cfg with dataDir := dd }
  if let some av ← IO.getEnv "PDS_APPVIEW_URL" then
    if !av.isEmpty then cfg := { cfg with appViewUrl := av }
  if let some plc ← IO.getEnv "PDS_PLC_URL" then
    if !plc.isEmpty then cfg := { cfg with plcUrl := plc }
  if let some rel ← IO.getEnv "PDS_RELAY_URL" then
    if !rel.isEmpty then
      let clean := if rel.endsWith "/" then (rel.dropEnd 1).toString else rel
      cfg := { cfg with relayUrl := clean }
  if isTruthyEnv (← IO.getEnv "PDS_PUBLISH_PLC") then
    cfg := { cfg with publishPlc := true }
  if isTruthyEnv (← IO.getEnv "PDS_NOTIFY_RELAY") then
    cfg := { cfg with notifyRelay := true }
  if isTruthyEnv (← IO.getEnv "PDS_INVITE_REQUIRED") then
    cfg := { cfg with inviteRequired := true }
  if isTruthyEnv (← IO.getEnv "PDS_TRUST_PROXY") then
    cfg := { cfg with trustProxy := true }
  if isTruthyEnv (← IO.getEnv "PDS_DEV_RETURN_TOKENS") then
    cfg := { cfg with devReturnTokens := true }
  if let some pw ← IO.getEnv "PDS_ADMIN_PASSWORD" then
    if !pw.isEmpty then cfg := { cfg with adminPassword := pw }
  if let some ce ← IO.getEnv "PDS_CONTACT_EMAIL" then
    if !ce.isEmpty then cfg := { cfg with contactEmail := some ce }
  if let some wh ← IO.getEnv "PDS_MAIL_WEBHOOK_URL" then
    if !wh.isEmpty then cfg := { cfg with mailWebhookUrl := some wh }
  if let some mbStr ← IO.getEnv "PDS_MAX_BLOB_MB" then
    if let some mb := mbStr.toNat? then cfg := { cfg with maxBlobBytes := mb * 1024 * 1024 }
  if let some rlStr ← IO.getEnv "PDS_RATE_LIMIT_PER_MIN" then
    if let some rl := rlStr.toNat? then cfg := { cfg with rateLimitPerMin := rl }
  return cfg

private partial def parseFlags (args : List String) (cfg : PdsConfig) : PdsConfig :=
  match args with
  | [] => cfg
  | "--host" :: v :: rest => parseFlags rest { cfg with host := v }
  | "--port" :: v :: rest =>
    let p := (v.toNat?.getD 2583).toUInt16
    parseFlags rest { cfg with port := p }
  | "--hostname" :: v :: rest =>
    parseFlags rest (applyHostname v cfg)
  | "--public-url" :: v :: rest =>
    let clean := if v.endsWith "/" then (v.dropEnd 1).toString else v
    parseFlags rest { cfg with publicUrl := clean }
  | "--data-dir" :: v :: rest => parseFlags rest { cfg with dataDir := v }
  | "--appview-url" :: v :: rest => parseFlags rest { cfg with appViewUrl := v }
  | "--plc-url" :: v :: rest => parseFlags rest { cfg with plcUrl := v }
  | "--relay-url" :: v :: rest =>
    let clean := if v.endsWith "/" then (v.dropEnd 1).toString else v
    parseFlags rest { cfg with relayUrl := clean }
  | "--publish-plc" :: rest => parseFlags rest { cfg with publishPlc := true }
  | "--notify-relay" :: rest => parseFlags rest { cfg with notifyRelay := true }
  | "--invite-required" :: rest => parseFlags rest { cfg with inviteRequired := true }
  | "--admin-password" :: v :: rest => parseFlags rest { cfg with adminPassword := v }
  | "--contact-email" :: v :: rest => parseFlags rest { cfg with contactEmail := some v }
  | "--mail-webhook-url" :: v :: rest => parseFlags rest { cfg with mailWebhookUrl := some v }
  | "--dev-return-tokens" :: rest => parseFlags rest { cfg with devReturnTokens := true }
  | "--trust-proxy" :: rest => parseFlags rest { cfg with trustProxy := true }
  | "--max-connections" :: v :: rest =>
    parseFlags rest { cfg with maxConnections := v.toNat?.getD cfg.maxConnections }
  | "--max-ws-clients" :: v :: rest =>
    parseFlags rest { cfg with maxWsClients := v.toNat?.getD cfg.maxWsClients }
  | "--max-blob-mb" :: v :: rest =>
    parseFlags rest { cfg with maxBlobBytes := (v.toNat?.getD 50) * 1024 * 1024 }
  | "--account-quota-mb" :: v :: rest =>
    parseFlags rest { cfg with accountQuotaBytes := (v.toNat?.getD 10240) * 1024 * 1024 }
  | "--rate-limit" :: v :: rest =>
    parseFlags rest { cfg with rateLimitPerMin := v.toNat?.getD cfg.rateLimitPerMin }
  | "--login-rate-limit" :: v :: rest =>
    parseFlags rest { cfg with loginRateLimitPer5Min := v.toNat?.getD cfg.loginRateLimitPer5Min }
  | "--write-points-per-hour" :: v :: rest =>
    parseFlags rest { cfg with writePointsPerHour := v.toNat?.getD cfg.writePointsPerHour }
  | _ :: rest => parseFlags rest cfg

private partial def copyDirRecursive (src dst : System.FilePath) : IO Unit := do
  IO.FS.createDirAll dst
  for ent in (← src.readDir) do
    let dstPath := dst / ent.fileName
    if ← ent.path.isDir then
      copyDirRecursive ent.path dstPath
    else
      let bytes ← IO.FS.readBinFile ent.path
      IO.FS.writeBinFile dstPath bytes

private partial def findOptArg (flag : String) : List String → Option String
  | [] => none
  | f :: v :: rest => if f == flag then some v else findOptArg flag (v :: rest)
  | [_] => none

def main (args : List String) : IO UInt32 := do
  let envCfg ← loadEnvConfig
  match args with
  | [] | ["serve"] =>
    installSignalHandlers
    let stMutex ← initOrLoadState envCfg
    runPdsServer stMutex
    return 0

  | "serve" :: rest =>
    installSignalHandlers
    let cfg := parseFlags rest envCfg
    let stMutex ← initOrLoadState cfg
    runPdsServer stMutex
    return 0

  | "account" :: "create" :: handle :: password :: rest =>
    let cfg := parseFlags rest envCfg
    let stMutex ← initOrLoadState cfg
    let email := (findOptArg "--email" rest).getD s!"{handle}@local.pds"
    let crv : Curve := if rest.any (· == "--p256") then .p256 else .secp256k1
    match ← createHostedAccount stMutex handle email password none none crv true with
    | .error (_, code, msg) =>
      IO.eprintln s!"Error ({code}): {msg}"
      return 1
    | .ok (acc, _, _) =>
      IO.println "Created account:"
      IO.println s!"  Handle:      {acc.handle}"
      IO.println s!"  DID:         {acc.did}"
      IO.println s!"  Email:       {acc.email}"
      IO.println s!"  Curve:       {repr acc.signingKey.curve}"
      IO.println s!"  Signing Key: {acc.signingKey.pubKey.toDidKey}"
      IO.println s!"  Head Commit: {acc.repo.headCommit}"
      IO.println s!"  MST Root:    {acc.repo.mstRootCid}"
      IO.println s!"  Rev:         {acc.repo.revStr}"
      return 0

  | "account" :: "list" :: rest =>
    let cfg := parseFlags rest envCfg
    let stMutex ← initOrLoadState cfg
    let st ← stMutex.atomically get
    IO.println s!"Hosted Accounts ({st.accounts.length}):"
    for acc in st.accounts do
      let stTag := if acc.active then "active" else acc.status.getD "inactive"
      IO.println s!"  {acc.handle} | {acc.did} | {acc.email} | status={stTag} | rev={acc.repo.revStr} | records={acc.repo.mst.toList.length} | blobs={acc.blobs.length}"
    return 0

  | "account" :: "reset-password" :: ident :: newPw :: rest =>
    if newPw.length < 4 then
      IO.eprintln "Password must be at least 4 characters"
      return 1
    let cfg := parseFlags rest envCfg
    let stMutex ← initOrLoadState cfg
    let (saltHex, hashHex) ← createPasswordHash newPw
    let ok ← stMutex.atomically do
      let s ← get
      let some acc := s.findAccountByIdentifier ident | return false
      let updated := { acc with passwordSaltHex := saltHex, passwordHashHex := hashHex }
      let s' := (s.upsertAccount updated).revokeAllAccountSessions acc.did
      set s'
      saveAccountShard s'.config.dataDir updated
      saveServerMeta s'
      return true
    if !ok then
      IO.eprintln s!"Account '{ident}' not found"
      return 1
    IO.println s!"Password updated and existing sessions revoked for '{ident}'"
    return 0

  | "account" :: "takedown" :: ident :: rest =>
    let cfg := parseFlags rest envCfg
    let stMutex ← initOrLoadState cfg
    let (_, isoNow) ← nowIso8601
    let ok ← stMutex.atomically do
      let s ← get
      let some acc := s.findAccountByIdentifier ident | return false
      let sq := s.nextSeq
      let frame := encodeAccountFirehoseFrame sq acc.did false (some "takendown") isoNow
      let we ← appendFirehoseWalIndexed s.config.dataDir sq frame
      let updated := { acc with active := false, status := some "takendown", takedownRef := some "cli-takedown" }
      let s' := {
        (s.upsertAccount updated) with
        nextSeq := sq + 1
        firehoseLog := pushHotFirehoseFrame s.firehoseLog sq frame
        walIndex := s.walIndex.push we
      }
      set s'
      saveAccountShard s'.config.dataDir updated
      saveServerMeta s'
      return true
    if !ok then
      IO.eprintln s!"Account '{ident}' not found"
      return 1
    IO.println s!"Account '{ident}' taken down"
    return 0

  | "account" :: "untakedown" :: ident :: rest =>
    let cfg := parseFlags rest envCfg
    let stMutex ← initOrLoadState cfg
    let (_, isoNow) ← nowIso8601
    let ok ← stMutex.atomically do
      let s ← get
      let some acc := s.findAccountByIdentifier ident | return false
      let sq := s.nextSeq
      let frame := encodeAccountFirehoseFrame sq acc.did true none isoNow
      let we ← appendFirehoseWalIndexed s.config.dataDir sq frame
      let updated := { acc with active := true, status := none, takedownRef := none }
      let s' := {
        (s.upsertAccount updated) with
        nextSeq := sq + 1
        firehoseLog := pushHotFirehoseFrame s.firehoseLog sq frame
        walIndex := s.walIndex.push we
      }
      set s'
      saveAccountShard s'.config.dataDir updated
      saveServerMeta s'
      return true
    if !ok then
      IO.eprintln s!"Account '{ident}' not found"
      return 1
    IO.println s!"Account '{ident}' restored to active"
    return 0

  | "account" :: "delete" :: ident :: rest =>
    let cfg := parseFlags rest envCfg
    let stMutex ← initOrLoadState cfg
    let (_, isoNow) ← nowIso8601
    let ok ← stMutex.atomically do
      let s ← get
      let some acc := s.findAccountByIdentifier ident | return false
      let sq := s.nextSeq
      let frame := encodeAccountFirehoseFrame sq acc.did false (some "deleted") isoNow
      let we ← appendFirehoseWalIndexed s.config.dataDir sq frame
      let s' := {
        (s.removeAccount acc.did) with
        nextSeq := sq + 1
        firehoseLog := pushHotFirehoseFrame s.firehoseLog sq frame
        walIndex := s.walIndex.push we
      }
      set s'
      deleteAccountFilesFromDisk s'.config.dataDir acc.did
      saveStateSnapshot s'
      return true
    if !ok then
      IO.eprintln s!"Account '{ident}' not found"
      return 1
    IO.println s!"Account '{ident}' permanently deleted"
    return 0

  | "account" :: "export-car" :: ident :: outPath :: rest =>
    let cfg := parseFlags rest envCfg
    let stMutex ← initOrLoadState cfg
    let st ← stMutex.atomically get
    let some acc := st.findAccountByIdentifier ident
      | do IO.eprintln s!"Account '{ident}' not found"; return 1
    let headCid := acc.repo.headCommit
    let headOpt ← match acc.repo.blocks.find? (fun (c, _) => c == headCid) with
      | some (_, b) => pure (some b)
      | none => loadBlockFromDisk cfg.dataDir headCid
    let some headBytes := headOpt
      | do IO.eprintln "Head commit block missing"; return 1
    let (_, mstBlocks) := acc.repo.mst.serialize
    let mut recBlocks : List (CID × ByteArray) := []
    for (_, rCid) in acc.repo.mst.toList do
      if !recBlocks.any (fun (c, _) => c == rCid) then
        let rbOpt ← match acc.repo.blocks.find? (fun (c, _) => c == rCid) with
          | some (_, b) => pure (some b)
          | none => loadBlockFromDisk cfg.dataDir rCid
        if let some rb := rbOpt then
          recBlocks := recBlocks ++ [(rCid, rb)]
    let carBytes := CAR.encode [headCid] ((headCid, headBytes) :: (mstBlocks ++ recBlocks))
    IO.FS.writeBinFile outPath carBytes
    IO.println s!"Exported {acc.did} ({acc.repo.mst.toList.length} records, {carBytes.size} bytes) to {outPath}"
    return 0

  | "account" :: "tokens" :: rest =>
    let identOpt := match rest with
      | x :: _ => if x.startsWith "--" then none else some x
      | [] => none
    let cfg := parseFlags rest envCfg
    let stMutex ← initOrLoadState cfg
    let st ← stMutex.atomically get
    let targetDidOpt := identOpt.bind (fun id => (st.findAccountByIdentifier id).map (·.did))
    let toks := st.actionTokens.filter fun t =>
      !t.used && (match targetDidOpt with | some d => t.did == d | none => true)
    for t in toks do
      IO.println s!"{t.purpose.toString}\t{t.token}\t{t.did}\t{t.email}\texp={t.expiresAtSec}"
    return 0

  | "invite" :: "create" :: rest =>
    let uses := (rest.head?.bind String.toNat?).getD 1
    let cfg := parseFlags rest envCfg
    let stMutex ← initOrLoadState cfg
    let (_, isoNow) ← nowIso8601
    let rnd ← randomBytes 6
    let code := s!"{cfg.hostname}-{toHex rnd}"
    stMutex.atomically do
      let s ← get
      let s' := {
        s with
        invites := { code := code, availableUses := uses, uses := [], createdBy := "admin", createdAt := isoNow } :: s.invites
      }
      set s'
      saveStateSnapshot s'
    IO.println code
    return 0

  | "invite" :: "list" :: rest =>
    let cfg := parseFlags rest envCfg
    let stMutex ← initOrLoadState cfg
    let st ← stMutex.atomically get
    for iv in st.invites do
      IO.println s!"{iv.code}\tuses={iv.uses.length}/{iv.availableUses}\tdisabled={iv.disabled}\tcreatedBy={iv.createdBy}\tcreatedAt={iv.createdAt}"
    return 0

  | "backup" :: destDir :: rest =>
    let cfg := parseFlags rest envCfg
    let stMutex ← initOrLoadState cfg
    stMutex.atomically do
      let s ← get
      saveStateSnapshot s
      copyDirRecursive s.config.dataDir destDir
    IO.println s!"Backup completed: {cfg.dataDir} -> {destDir}"
    return 0

  | "inspect" :: rest =>
    let dir : System.FilePath := match rest with
      | d :: _ => if d.startsWith "--" then (parseFlags rest envCfg).dataDir else d
      | [] => envCfg.dataDir
    let cfg : PdsConfig := { envCfg with dataDir := dir }
    let stMutex ← initOrLoadState cfg
    let st ← stMutex.atomically get
    IO.println s!"LeanPDS Data Directory: {dir}"
    IO.println s!"Global Firehose Next Seq: {st.nextSeq} (WAL events: {st.walIndex.size}, hot buffered: {st.firehoseLog.size})"
    IO.println s!"Hosted Accounts ({st.accounts.length}):"
    for acc in st.accounts do
      IO.println s!"  - {acc.handle} ({acc.did}) [active={acc.active}, status={repr acc.status}]"
      IO.println s!"      Head Commit: {acc.repo.headCommit} (rev={acc.repo.revStr})"
      IO.println s!"      MST Root:    {acc.repo.mstRootCid} (layer={acc.repo.mst.layer}, records={acc.repo.mst.toList.length})"
      IO.println s!"      Hot Blocks:  {acc.repo.blocks.length} (rev-indexed: {acc.blockRevs.size}) | Blobs: {acc.blobs.length}"
    return 0

  | ["verify-car", carPath] =>
    let raw ← IO.FS.readBinFile carPath
    match CAR.decode raw with
    | .error e =>
      IO.eprintln s!"CAR verification failed: {e}"
      return 1
    | .ok (roots, blocks) =>
      IO.println s!"CARv1 header valid: {roots.length} root(s), {blocks.length} SHA-256 verified block(s)"
      if let some commitCid := roots.head? then
        if let some (_, commitBytes) := blocks.find? (fun (c, _) => c == commitCid) then
          match DagCbor.decode commitBytes false with
          | .error e =>
            IO.eprintln s!"Root commit DAG-CBOR decode failed: {e}"
            return 1
          | .ok cv =>
            let did := ((cv.lookup "did").bind CborVal.asText?).getD "?"
            let rev := ((cv.lookup "rev").bind CborVal.asText?).getD "?"
            if let some dataCid := (cv.lookup "data").bind CborVal.asCid? then
              match PureMST.deserialize blocks dataCid with
              | .error e =>
                IO.eprintln s!"MST verification failed: {e}"
                return 1
              | .ok mst =>
                let (recomputedRoot, _) := mst.serialize
                let canonicalMatch := recomputedRoot == dataCid
                IO.println s!"  Repo DID:       {did}"
                IO.println s!"  Commit Rev:     {rev}"
                IO.println s!"  MST Root CID:   {dataCid}"
                IO.println s!"  Recomputed CID: {recomputedRoot} (canonicalMatch={canonicalMatch})"
                IO.println s!"  Total Records:  {mst.toList.length}"
                if !canonicalMatch then return 1
      return 0

  | _ =>
    printUsage
    return 0
