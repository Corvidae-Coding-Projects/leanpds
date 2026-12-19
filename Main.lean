import LeanPDS

open LeanPDS.Crypto
open LeanPDS.ATProto
open LeanPDS.Storage
open LeanPDS.Server

private def printUsage : IO Unit := do
  IO.println "LeanPDS — Formally Verified Bluesky / AT Protocol PDS in Lean 4"
  IO.println ""
  IO.println "Usage:"
  IO.println "  leanpds serve [options]                      Start the HTTP + WebSocket PDS server"
  IO.println "  leanpds account create <handle> <password>   Create a local hosted account"
  IO.println "  leanpds invite create [uses]                 Generate an invite code"
  IO.println "  leanpds inspect [dataDir]                    Inspect hosted accounts, head CIDs & MST stats"
  IO.println "  leanpds verify-car <file.car>                Verify CARv1 block hashes & reconstruct MST"
  IO.println ""
  IO.println "Server Options:"
  IO.println "  --host <addr>           Bind address (default: 0.0.0.0)"
  IO.println "  --port <port>           Bind TCP port (default: 2583)"
  IO.println "  --hostname <domain>     Public PDS domain (default: localhost)"
  IO.println "  --public-url <url>      Public HTTPS URL (default: http://localhost:2583)"
  IO.println "  --data-dir <dir>        Persistent storage directory (default: ./data)"
  IO.println "  --appview-url <url>     Bluesky AppView URL (default: https://api.bsky.app)"
  IO.println "  --plc-url <url>         PLC directory URL (default: https://plc.directory)"
  IO.println "  --relay-url <url>       ATProto Relay URL (default: https://bsky.network)"
  IO.println "  --publish-plc           Publish did:plc operations to PLC directory"
  IO.println "  --notify-relay          Notify relay via requestCrawl on commits"
  IO.println "  --invite-required       Require invite codes for createAccount"
  IO.println "  --admin-password <pw>   Admin password for Basic Auth endpoints"

private partial def parseFlags (args : List String) (cfg : PdsConfig) : PdsConfig :=
  match args with
  | [] => cfg
  | "--host" :: v :: rest => parseFlags rest { cfg with host := v }
  | "--port" :: v :: rest =>
    let p := (v.toNat?.getD 2583).toUInt16
    parseFlags rest { cfg with port := p }
  | "--hostname" :: v :: rest =>
    let hostOnly := (v.splitOn ":").headD v
    let isLocal := hostOnly == "localhost" || hostOnly == "127.0.0.1"
    let pubUrl :=
      if (v.splitOn ":").length > 1 then s!"http://{v}"
      else if isLocal then s!"http://{v}:{cfg.port}"
      else s!"https://{v}"
    let svcDid := s!"did:web:{v.replace ":" "%3A"}"
    let doms := if isLocal then [".localhost", ".test", ".pds.local"] else [s!".{hostOnly}", hostOnly]
    parseFlags rest { cfg with hostname := v, publicUrl := pubUrl, serviceDid := svcDid, availableDomains := doms }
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
  | _ :: rest => parseFlags rest cfg

def main (args : List String) : IO UInt32 := do
  match args with
  | [] | ["serve"] =>
    let cfg : PdsConfig := {}
    let stMutex ← initOrLoadState cfg
    runPdsServer stMutex
    return 0

  | "serve" :: rest =>
    let cfg := parseFlags rest {}
    let stMutex ← initOrLoadState cfg
    runPdsServer stMutex
    return 0

  | "account" :: "create" :: handle :: password :: rest =>
    let cfg := parseFlags rest {}
    let stMutex ← initOrLoadState cfg
    let email := s!"{handle}@local.pds"
    match ← createHostedAccount stMutex handle email password none none .secp256k1 true with
    | .error (_, code, msg) =>
      IO.eprintln s!"Error ({code}): {msg}"
      return 1
    | .ok (acc, _, _) =>
      IO.println s!"Created account:"
      IO.println s!"  Handle:      {acc.handle}"
      IO.println s!"  DID:         {acc.did}"
      IO.println s!"  Signing Key: {acc.signingKey.pubKey.toDidKey}"
      IO.println s!"  Head Commit: {acc.repo.headCommit}"
      IO.println s!"  MST Root:    {acc.repo.mstRootCid}"
      IO.println s!"  Rev:         {acc.repo.revStr}"
      return 0

  | "invite" :: "create" :: rest =>
    let uses := (rest.head?.bind String.toNat?).getD 1
    let cfg := parseFlags rest {}
    let stMutex ← initOrLoadState cfg
    let (_, isoNow) ← nowIso8601
    let rnd ← randomBytes 6
    let code := s!"{cfg.hostname}-{toHex rnd}"
    stMutex.atomically do
      modify fun s => {
        s with
        invites := { code := code, availableUses := uses, uses := [], createdBy := "admin", createdAt := isoNow } :: s.invites
      }
      saveStateSnapshot (← get)
    IO.println code
    return 0

  | "inspect" :: rest =>
    let dir : System.FilePath := rest.headD "./data"
    let cfg : PdsConfig := { dataDir := dir }
    let stMutex ← initOrLoadState cfg
    let st ← stMutex.atomically get
    IO.println s!"LeanPDS Data Directory: {dir}"
    IO.println s!"Global Firehose Next Seq: {st.nextSeq} (WAL events: {st.firehoseLog.size})"
    IO.println s!"Hosted Accounts ({st.accounts.length}):"
    for acc in st.accounts do
      IO.println s!"  - {acc.handle} ({acc.did})"
      IO.println s!"      Head Commit: {acc.repo.headCommit} (rev={acc.repo.revStr})"
      IO.println s!"      MST Root:    {acc.repo.mstRootCid} (layer={acc.repo.mst.layer}, records={acc.repo.mst.toList.length})"
      IO.println s!"      Blocks:      {acc.repo.blocks.length} | Blobs: {acc.blobs.length}"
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
