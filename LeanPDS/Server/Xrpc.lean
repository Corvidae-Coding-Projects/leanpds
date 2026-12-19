import Std.Sync.Mutex
import Lean.Data.Json
import LeanPDS.Net.Socket
import LeanPDS.Net.Http
import LeanPDS.Crypto.ByteUtils
import LeanPDS.Crypto.Sha256
import LeanPDS.Crypto.Encoding
import LeanPDS.Crypto.EC
import LeanPDS.Crypto.Jwt
import LeanPDS.ATProto.CID
import LeanPDS.ATProto.TID
import LeanPDS.ATProto.Syntax
import LeanPDS.ATProto.DagCbor
import LeanPDS.ATProto.CAR
import LeanPDS.ATProto.MST
import LeanPDS.ATProto.Commit
import LeanPDS.ATProto.RepoEngine
import LeanPDS.ATProto.Lexicon
import LeanPDS.Storage.Engine
import LeanPDS.Server.RateLimit
import LeanPDS.Server.Auth
import LeanPDS.Server.Identity
import LeanPDS.Server.LexiconGarden
import LeanPDS.Server.Proxy
import LeanPDS.Server.Admin
import LeanPDS.Server.Spaces

namespace LeanPDS.Server

open LeanPDS.Net
open LeanPDS.Crypto
open LeanPDS.ATProto
open LeanPDS.Storage

/-! ## Internal Helpers for Block Retrieval, Action Tokens & Firehose Persistence -/

private def findBlockBytes (dataDir : System.FilePath) (acc : AccountRecord) (cid : CID) : IO (Option ByteArray) := do
  match acc.repo.blocks.find? (fun (c, _) => c == cid) with
  | some (_, b) => return some b
  | none => loadBlockFromDisk dataDir cid

private def ensureRecordType (collection : String) (j : Lean.Json) : Lean.Json :=
  match j with
  | .obj kvs =>
    let pairs := kvs.toList
    if pairs.any (fun (k, _) => k == "$type") then j
    else Lean.Json.mkObj (("$type", .str collection) :: pairs)
  | _ => j

private def generateFormattedCode (groups groupLen : Nat) : IO String := do
  let alphabet := "abcdefghijkmnpqrstuvwxyz23456789".toList.toArray
  let rnd ← randomBytes (groups * groupLen)
  let mut parts : List String := []
  for g in [0:groups] do
    let mut chars : List Char := []
    for i in [0:groupLen] do
      let b := (rnd.get! (g * groupLen + i)).toNat
      chars := chars ++ [alphabet[b % alphabet.size]!]
    parts := parts ++ [String.ofList chars]
  return "-".intercalate parts

private def generateActionCode : IO String := do
  let alphabet := "ABCDEFGHJKLMNPQRSTUVWXYZ23456789".toList.toArray
  let rnd ← randomBytes 10
  let mut g1 : List Char := []
  let mut g2 : List Char := []
  for i in [0:5] do
    g1 := g1 ++ [alphabet[(rnd.get! i).toNat % alphabet.size]!]
    g2 := g2 ++ [alphabet[(rnd.get! (i + 5)).toNat % alphabet.size]!]
  return String.ofList g1 ++ "-" ++ String.ofList g2

private def issueActionToken
    (stMutex : Std.Mutex PdsState)
    (did handle email : String)
    (purpose : TokenPurpose)
    (nowSec : Nat)
    (isoNow : String)
    (ttlSec : Nat := 900) : IO (String × PdsConfig) := do
  let code ← generateActionCode
  let recTok : ActionTokenRecord := {
    token := code
    did := did
    email := email
    purpose := purpose
    expiresAtSec := nowSec + ttlSec
    used := false
  }
  let cfg ← stMutex.atomically do
    let s ← get
    let pruned := s.actionTokens.filter fun t =>
      !t.used && t.expiresAtSec >= nowSec && !(t.did == did && t.purpose == purpose)
    let s' := { s with actionTokens := recTok :: pruned }
    set s'
    saveServerMeta s'
    return s'.config
  deliverActionToken cfg did handle email purpose code isoNow
  return (code, cfg)

private def consumeActionToken
    (stMutex : Std.Mutex PdsState)
    (purpose : TokenPurpose)
    (expectedDidOpt : Option String)
    (suppliedToken : String)
    (nowSec : Nat) : IO (Option ActionTokenRecord) := do
  let cleanTok := suppliedToken.trimAscii.toString.toUpper
  stMutex.atomically do
    let s ← get
    let matchOpt := s.actionTokens.find? fun t =>
      !t.used &&
      t.purpose == purpose &&
      nowSec <= t.expiresAtSec &&
      ctEq t.token.toUpper.toUTF8 cleanTok.toUTF8 &&
      (match expectedDidOpt with | some d => t.did == d | none => true)
    match matchOpt with
    | none => return none
    | some hit =>
      let updated := s.actionTokens.map fun t =>
        if t.purpose == purpose && t.did == hit.did && ctEq t.token.toUpper.toUTF8 cleanTok.toUTF8 then
          { t with used := true }
        else t
      let s' := { s with actionTokens := updated }
      set s'
      saveServerMeta s'
      return some hit

/-! ## Programmatic Account & Invite Creation (Shared by XRPC and CLI, with Migration Key Adoption) -/

def createHostedAccount
    (stMutex : Std.Mutex PdsState)
    (handle : String)
    (email : String)
    (password : String)
    (requestedDid : Option String := none)
    (inviteCode : Option String := none)
    (curve : Curve := .secp256k1)
    (bypassInvite : Bool := false)
    (recoveryDidKey : Option String := none) :
    IO (Except (Nat × String × String) (AccountRecord × String × String)) := do
  let handleNorm := handle.trimAscii.toString.toLower
  if !Syntax.isValidHandle handleNorm then
    return .error (400, "InvalidHandle", s!"Handle '{handleNorm}' is not valid ATProto syntax")
  if password.length < 4 then
    return .error (400, "InvalidPassword", "Password must be at least 4 characters")

  let (nowUs, isoNow) ← nowIso8601
  let nowSec := (nowUs / 1000000).toNat

  -- Adopt reserved signing key if migrating an existing DID!
  let reservedKpOpt : Option KeyPair ← stMutex.atomically do
    let s ← get
    match requestedDid with
    | none => return none
    | some reqD =>
      match s.reservedKeys.find? (fun rk => rk.didOpt == some reqD) with
      | some hit => return some hit.keyPair
      | none =>
        match s.reservedKeys.find? (fun rk => rk.didOpt.isNone) with
        | some hit => return some hit.keyPair
        | none => return none

  let sigKey ← match reservedKpOpt with
    | some kp => pure kp
    | none => generateKeyPair curve
  let rotKey ← generateKeyPair curve
  let (saltHex, hashHex) ← createPasswordHash password

  let cfg ← stMutex.atomically (return (← get).config)

  let (did, plcOpOpt, didDoc) ←
    match requestedDid with
    | some reqDid =>
      if !Syntax.isValidDid reqDid then
        return .error (400, "InvalidRequest", s!"Invalid requested DID '{reqDid}'")
      let doc := buildDidDocument reqDid handleNorm cfg.publicUrl sigKey.pubKey
      pure (reqDid, none, doc)
    | none =>
      let genesis ←
        match recoveryDidKey with
        | none => pure (createPlcGenesisOp rotKey sigKey handleNorm cfg.publicUrl)
        | some recKey =>
          let rotKeysJson := Lean.Json.arr #[.str recKey, .str rotKey.pubKey.toDidKey]
          let akaJson := Lean.Json.arr #[.str ("at://" ++ handleNorm)]
          let vmJson := Lean.Json.mkObj [("atproto", .str sigKey.pubKey.toDidKey)]
          let svcJson := Lean.Json.mkObj [("atproto_pds", Lean.Json.mkObj [
            ("type", .str "AtprotoPersonalDataServer"), ("endpoint", .str cfg.publicUrl)
          ])]
          match signCustomPlcOperation "" rotKey rotKeysJson akaJson vmJson svcJson none with
          | .error _ => pure (createPlcGenesisOp rotKey sigKey handleNorm cfg.publicUrl)
          | .ok customOp =>
            let b32Hash := base32LowerEncode (sha256 customOp.cborBytes)
            let genDid := "did:plc:" ++ (b32Hash.take 24).toString
            pure { customOp with did := genDid }
      let doc := buildDidDocument genesis.did handleNorm cfg.publicUrl sigKey.pubKey
      pure (genesis.did, some genesis, doc)

  if let some genesis := plcOpOpt then
    if let .error plcErr ← publishPlcOperation cfg did genesis.json then
      return .error (502, "UpstreamFailure", plcErr)

  let jwtSecret ← stMutex.atomically (return (← get).jwtSecret)
  let (accessJwt, refreshJwt, initSess) ← mintLegacySessionRecord jwtSecret did nowSec

  let checkAndInsert ← stMutex.atomically do
    let st ← get
    if st.findAccountByHandle handleNorm |>.isSome then
      return Except.error (400, "HandleNotAvailable", s!"Handle '{handleNorm}' is already taken")
    if !email.isEmpty && (st.findAccountByEmail email).isSome then
      return Except.error (400, "InvalidRequest", "Email is already registered")
    if st.findAccountByDid did |>.isSome then
      return Except.error (400, "AlreadyExists", s!"DID '{did}' is already hosted on this PDS")

    let mut updatedInvites := st.invites
    if st.config.inviteRequired && !bypassInvite then
      match inviteCode with
      | none =>
        return Except.error (400, "InvalidInviteCode", "An invite code is required on this PDS")
      | some code =>
        match st.invites.find? (fun iv => iv.code == code && !iv.disabled) with
        | none =>
          return Except.error (400, "InvalidInviteCode", "Invite code is invalid or disabled")
        | some iv =>
          if iv.uses.length >= iv.availableUses then
            return Except.error (400, "InvalidInviteCode", "Invite code has no remaining uses")
          updatedInvites := st.invites.map fun x =>
            if x.code == code then { x with uses := x.uses ++ [(did, isoNow)] } else x

    let seqId := st.nextSeq
    let seqAcc := seqId + 1
    let seqCommit := seqId + 2
    let (repoSt, initEv) := initPureRepoState sigKey did nowUs.toNat seqCommit
    let commitEv := { initEv with time := isoNow }
    let idFrame := encodeIdentityFirehoseFrame seqId did (some handleNorm) isoNow
    let accFrame := encodeAccountFirehoseFrame seqAcc did true none isoNow
    let commitFrame := commitEv.encodeFrame

    let mut initRevs : Std.HashMap String String := {}
    for (c, _) in repoSt.blocks do
      initRevs := initRevs.insert c.toString repoSt.revStr

    let kemOpt := st.reservedKemKeys.find? (fun rk => rk.didOpt == some did)
    let finalDidDoc : Lean.Json :=
      match kemOpt, Lexicon.jsonObjPairs? didDoc with
      | some kemRec, some docPairs =>
        let curVms := ((didDoc.getObjValD "verificationMethod").getArr?.toOption.getD #[])
        let kemVm := Lean.Json.mkObj [
          ("id", .str (did ++ "#atproto_kem")),
          ("type", .str "Multikey"),
          ("controller", .str did),
          ("publicKeyMultibase", .str kemRec.keyPair.pubKey.toMultibase)
        ]
        Lean.Json.mkObj (docPairs.map fun (k, v) =>
          if k == "verificationMethod" then (k, .arr (curVms.push kemVm)) else (k, v))
      | _, _ => didDoc

    let acc : AccountRecord := {
      did := did
      handle := handleNorm
      email := email
      emailConfirmed := true
      emailAuthFactor := false
      passwordSaltHex := saltHex
      passwordHashHex := hashHex
      signingKey := sigKey
      rotationKey := rotKey
      didDoc := finalDidDoc
      plcLastOpCid := plcOpOpt.map (·.opCid)
      plcOps := match plcOpOpt with | some op => [op.json] | none => []
      active := true
      status := none
      createdAt := isoNow
      repo := repoSt
      blockRevs := initRevs
      preferences := .arr #[]
      appPasswords := []
      blobs := []
    }

    persistBlocksToDisk st.config.dataDir repoSt.blocks
    let mut hot := st.firehoseLog
    let mut widx := st.walIndex
    for (sq, fr) in [(seqId, idFrame), (seqAcc, accFrame), (seqCommit, commitFrame)] do
      let we ← appendFirehoseWalIndexed st.config.dataDir sq fr
      hot := pushHotFirehoseFrame hot sq fr
      widx := widx.push we

    let remainingReserved := st.reservedKeys.filter fun rk =>
      rk.didOpt != some did && rk.didKey != sigKey.pubKey.toDidKey
    let remainingKem := st.reservedKemKeys.filter fun rk =>
      rk.didOpt != some did
    let st1 := (st.upsertAccount acc).insertSession initSess
    let st2 : PdsState := {
      st1 with
      nextSeq := seqCommit + 1
      invites := updatedInvites
      reservedKeys := remainingReserved
      reservedKemKeys := remainingKem
      firehoseLog := hot
      walIndex := widx
      metrics := { st1.metrics with repoCommits := st1.metrics.repoCommits + 1 }
    }
    set st2
    saveStateSnapshot st2
    return Except.ok acc

  match checkAndInsert with
  | .error err => return .error err
  | .ok acc =>
    notifyRelayCrawl cfg
    return .ok (acc, accessJwt, refreshJwt)

/-! ## WebSocket `com.atproto.sync.subscribeRepos` High-Scale `pread`-Indexed Firehose Handler -/

def handleSubscribeReposWs (stMutex : Std.Mutex PdsState) (fd : UInt32) (req : HttpRequest) : IO Unit := do
  let some secKey := req.webSocketKey? | return
  let (allowedWs, dataDir, trustProxy, curNextSeq, hotSnap, walIdxSnap) ← stMutex.atomically do
    let s ← get
    if s.metrics.activeWsClients >= s.config.maxWsClients then
      return (false, s.config.dataDir, s.config.trustProxy, s.nextSeq, s.firehoseLog, s.walIndex)
    set { s with metrics := { s.metrics with activeWsClients := s.metrics.activeWsClients + 1 } }
    return (true, s.config.dataDir, s.config.trustProxy, s.nextSeq, s.firehoseLog, s.walIndex)

  if !allowedWs then
    let busy := HttpResponse.xrpcError 503 "ServiceUnavailable" "Maximum concurrent firehose WebSocket subscribers reached" [("Retry-After", "2")]
    let _ ← (tcpSendAll fd (busy.serialize true)).toBaseIO
    return

  try
    let cursorOpt := req.queryNat? "cursor"
    let ua := (req.header? "user-agent").getD "unknown"
    let clientIp := req.effectiveClientIp trustProxy
    IO.println s!"[leanpds] WS subscribeRepos connected (peer={clientIp}, cursor={repr cursorOpt}, ua={ua})"
    sendWebSocketUpgrade fd secKey

    if let some cur := cursorOpt then
      if cur >= curNextSeq then
        let errFrame := encodeErrorFirehoseFrame "FutureCursor" "Requested cursor is in the future"
        let _ ← (sendWsBinaryFrame fd errFrame).toBaseIO
        sendWsCloseFrame fd 1008
        return
      if h : walIdxSnap.size > 0 then
        let oldestSeq := (walIdxSnap[0]).seq
        if oldestSeq > 1 && cur + 1 < oldestSeq then
          let infoFrame := encodeInfoFirehoseFrame "OutdatedCursor" (some "Requested cursor is older than earliest retained event")
          let _ ← (sendWsBinaryFrame fd infoFrame).toBaseIO

    let mut lastSentSeq : Nat :=
      match cursorOpt with
      | some c => c
      | none => if curNextSeq > 0 then curNextSeq - 1 else 0

    let mut alive := true
    while alive do
      if (← shouldStop) != 0 then
        sendWsCloseFrame fd 1001
        break
      let (liveNextSeq, hotLog, walIdx) ← stMutex.atomically do
        let s ← get
        return (s.nextSeq, s.firehoseLog, s.walIndex)
      if lastSentSeq + 1 < liveNextSeq then
        let batch ← readFirehoseBatch dataDir hotLog walIdx lastSentSeq 256
        for (sq, frame) in batch do
          match ← (sendWsBinaryFrame fd frame).toBaseIO with
          | .error _ =>
            alive := false
            break
          | .ok _ =>
            lastSentSeq := sq
      if alive then
        let waitMs : UInt32 := if lastSentSeq + 1 < liveNextSeq then 5 else 80
        match ← (pumpWsControl fd waitMs).toBaseIO with
        | .error _ => alive := false
        | .ok okFlag => alive := okFlag
  finally
    stMutex.atomically do
      modify fun s => {
        s with metrics := {
          s.metrics with activeWsClients :=
            if s.metrics.activeWsClients > 0 then s.metrics.activeWsClients - 1 else 0
        }
      }

/-! ## Atomic Sharded Write Execution (`createRecord`, `putRecord`, `deleteRecord`, `applyWrites`) -/

private inductive PendingRepoWriteOp where
  | create (collection : String) (rkeyOpt : Option String) (val : CborVal)
  | put    (collection : String) (rkey : String) (val : CborVal) (swapRecord : Option (Option String))
  | update (collection : String) (rkey : String) (val : CborVal)
  | delete (collection : String) (rkey : String) (swapRecord : Option String) (ignoreMissing : Bool)

private def pendingWritePoints : PendingRepoWriteOp → Nat
  | .create _ _ _   => 3
  | .put _ _ _ _    => 2
  | .update _ _ _   => 2
  | .delete _ _ _ _ => 1

private def executeRepoWrites
    (stMutex : Std.Mutex PdsState)
    (rlMutexOpt : Option (Std.Mutex RateLimiterState))
    (did : String)
    (pendingOps : List PendingRepoWriteOp)
    (swapCommit : Option CID := none) :
    IO (Except (Nat × String × String) (Option (PureRepoState × FirehoseCommitEvent × List (CID × String)))) := do
  let (nowUs0, _) ← nowIso8601
  let nowSec0 := (nowUs0 / 1000000).toNat
  if let some rlM := rlMutexOpt then
    let cfg0 ← stMutex.atomically (return (← get).config)
    let pts := pendingOps.foldl (fun acc op => acc + pendingWritePoints op) 0
    if pts > 0 then
      let dec ← checkAccountWritePoints rlM cfg0 did pts nowSec0
      if !dec.allowed then
        return .error (429, "RateLimitExceeded", "Hourly repository write-point budget exceeded")

  let res ← stMutex.atomically do
    let (nowUs, isoNow) ← nowIso8601
    let st ← get
    let some acc := st.findAccountByDid did
      | return Except.error (404, "RepoNotFound", s!"Repository '{did}' not found")
    if acc.status == some "takendown" then
      return Except.error (401, "AccountTakedown", "Account has been taken down")
    if let some expectedCommit := swapCommit then
      if acc.repo.headCommit != expectedCommit then
        return Except.error (400, "InvalidSwap", "Repository head commit did not match swapCommit")

    let mut revClk := acc.repo.revClock
    let mut ops : List RepoWriteOp := []
    let mut recBlocksToPersist : List (CID × ByteArray) := []
    for pop in pendingOps do
      match pop with
      | .create col rkeyOpt val =>
        let rk ←
          match rkeyOpt with
          | some r => pure r
          | none =>
            let (t, clk') := revClk.nextTid nowUs.toNat
            revClk := clk'
            pure t
        if !Syntax.isValidRkey rk then
          return Except.error (400, "InvalidRequest", s!"Invalid rkey '{rk}'")
        let rb := DagCbor.encode val
        recBlocksToPersist := (CID.forDagCbor rb, rb) :: recBlocksToPersist
        ops := ops ++ [.create s!"{col}/{rk}" val]
      | .put col rk val swapRecOpt =>
        let path := s!"{col}/{rk}"
        let existingCid := acc.repo.mst.get path
        match swapRecOpt with
        | some none =>
          if existingCid.isSome then
            return Except.error (400, "InvalidSwap", "Expected record not to exist (swapRecord: null)")
        | some (some wantStr) =>
          if existingCid.map (·.toString) != some wantStr then
            return Except.error (400, "InvalidSwap", "Existing record CID did not match swapRecord")
        | none => pure ()
        let rb := DagCbor.encode val
        recBlocksToPersist := (CID.forDagCbor rb, rb) :: recBlocksToPersist
        let resolved := if existingCid.isSome then RepoWriteOp.update path val else RepoWriteOp.create path val
        ops := ops ++ [resolved]
      | .update col rk val =>
        let rb := DagCbor.encode val
        recBlocksToPersist := (CID.forDagCbor rb, rb) :: recBlocksToPersist
        ops := ops ++ [.update s!"{col}/{rk}" val]
      | .delete col rk swapRecOpt ignoreMissing =>
        let path := s!"{col}/{rk}"
        let existingCid := acc.repo.mst.get path
        if let some wantStr := swapRecOpt then
          if existingCid.map (·.toString) != some wantStr then
            return Except.error (400, "InvalidSwap", "Record CID did not match swapRecord")
        if existingCid.isSome || !ignoreMissing then
          ops := ops ++ [.delete path]

    if ops.isEmpty then
      return Except.ok none

    let repoWithGlobalSeq := { acc.repo with revClock := revClk, nextSeq := st.nextSeq }
    match commitWriteBatch acc.signingKey repoWithGlobalSeq ops nowUs.toNat isoNow with
    | .error e =>
      let code := if (e.splitOn "InvalidSwap").length > 1 then "InvalidSwap" else "InvalidRequest"
      return Except.error (400, code, e)
    | .ok (newRepoRaw, commitEv) =>
      let (_, newMstBlks) := newRepoRaw.mst.serialize
      let headPairOpt := newRepoRaw.blocks.find? (fun (c, _) => c == newRepoRaw.headCommit)
      let deltaBlocks : List (CID × ByteArray) :=
        (match headPairOpt with | some p => [p] | none => []) ++ newMstBlks ++ recBlocksToPersist
      -- Flush ONLY newly generated commit/MST/record delta blocks to disk (`O(log N)`)!
      persistBlocksToDisk st.config.dataDir deltaBlocks

      let mut updatedRevs := acc.blockRevs
      for (c, _) in deltaBlocks do
        let cs := c.toString
        if !updatedRevs.contains cs then
          updatedRevs := updatedRevs.insert cs newRepoRaw.revStr

      let updatedBlobs := acc.blobs.map fun bm =>
        if commitEv.blobs.any (· == bm.cid) then
          { bm with referenced := true, sinceRev := bm.sinceRev.orElse (fun _ => some newRepoRaw.revStr) }
        else bm

      let trimmedRepo := trimRepoHotBlocks newRepoRaw
      let updatedAcc : AccountRecord := {
        acc with
        repo := trimmedRepo
        blockRevs := updatedRevs
        blobs := updatedBlobs
      }
      let frame := commitEv.encodeFrame
      let walEnt ← appendFirehoseWalIndexed st.config.dataDir commitEv.seq frame
      let st' : PdsState := {
        (st.upsertAccount updatedAcc) with
        nextSeq := commitEv.seq + 1
        firehoseLog := pushHotFirehoseFrame st.firehoseLog commitEv.seq frame
        walIndex := st.walIndex.push walEnt
        metrics := { st.metrics with repoCommits := st.metrics.repoCommits + 1 }
      }
      set st'
      -- Fast `O(1)` per-account shard save (no rewriting other hosted accounts!)
      saveAccountShard st'.config.dataDir updatedAcc
      let opResults : List (CID × String) :=
        commitEv.ops.filterMap fun fop =>
          match fop.cid with
          | some c => some (c, fop.path)
          | none => none
      return Except.ok (some (st'.config, trimmedRepo, commitEv, opResults))

  match res with
  | .error err => return .error err
  | .ok none => return .ok none
  | .ok (some (cfg, newRepo, commitEv, opResults)) =>
    notifyRelayCrawl cfg
    return .ok (some (newRepo, commitEv, opResults))

/-! ## Complete First-Party ATProto PDS XRPC Endpoint Router (`/xrpc/<nsid>`) -/

/-- Verify an incoming asymmetric (`ES256K` / `ES256`) ATProto Inter-Service Auth Bearer JWT. -/
private def authenticateServiceAuthBearer
    (stMutex : Std.Mutex PdsState)
    (st : PdsState)
    (token : String)
    (nsid : String)
    (nowSec : Nat) : IO (Except AuthFailure AuthContext) := do
  match parseJwt token with
  | .error e => return .error (.invalid "InvalidToken" e)
  | .ok jwt =>
    let some iss := (jwt.payload.getObjValAs? String "iss").toOption
      | return .error (.invalid "InvalidToken" "Service-Auth JWT missing 'iss'")
    let some aud := (jwt.payload.getObjValAs? String "aud").toOption
      | return .error (.invalid "InvalidToken" "Service-Auth JWT missing 'aud'")
    let audValid := (aud == st.config.serviceDid) || (st.findAccountByDid aud).isSome
    if !audValid then
      return .error (.invalid "InvalidToken" s!"Service-Auth JWT 'aud' ({aud}) does not match this PDS ({st.config.serviceDid})")
    if let .ok claimLxm := jwt.payload.getObjValAs? String "lxm" then
      if !claimLxm.isEmpty && claimLxm != nsid then
        return .error (.invalid "InvalidToken" s!"Service-Auth JWT 'lxm' ({claimLxm}) does not match '{nsid}'")
    let doc ←
      match ← resolveDidDocument stMutex iss with
      | .ok d => pure d
      | .error e => return .error (.invalid "InvalidToken" s!"Unable to resolve Service-Auth issuer '{iss}': {e}")
    let some pubKey := extractAtprotoPubKey doc
      | return .error (.invalid "InvalidToken" s!"No #atproto Multikey in DID document for '{iss}'")
    match verifyJwtEC pubKey token nowSec false with
    | .error e =>
      if e == "ExpiredToken" then return .error (.expired "Service-Auth JWT has expired")
      else return .error (.invalid "InvalidToken" e)
    | .ok _ =>
      match st.findAccountByDid iss with
      | some localAcc =>
        return .ok {
          account := localAcc
          isAppPassword := false
          isPrivileged := true
          isOAuth := false
          scope := "com.atproto.serviceAuth"
        }
      | none =>
        return .error (.remoteServiceAuth iss)

def handleXrpcRequest
    (stMutex : Std.Mutex PdsState)
    (req : HttpRequest)
    (nsid : String)
    (rlMutexOpt : Option (Std.Mutex RateLimiterState) := none) : IO HttpResponse := do
  let (nowUs, isoNow) ← nowIso8601
  let nowSec := (nowUs / 1000000).toNat
  let st ← stMutex.atomically get
  let clientIp := req.effectiveClientIp st.config.trustProxy

  -- Admin endpoints use HTTP Basic Auth (`Authorization: Basic ...`), handled cleanly before JWT auth
  if nsid.startsWith "com.atproto.admin." then
    return ← handleAdminXrpc stMutex st req nsid isoNow

  -- Check optional authentication upfront (local HS256 Bearer, OAuth 2.1 DPoP, or federated ES256/ES256K Service-Auth)
  let authRes ←
    match req.header? "authorization" with
    | some authHdr =>
      if authHdr.startsWith "Bearer " then
        let tok := (authHdr.drop 7).trimAscii.toString
        match parseJwt tok with
        | .ok jwt =>
          let alg := (jwt.header.getObjValAs? String "alg").toOption.getD ""
          if alg == "ES256K" || alg == "ES256" then
            authenticateServiceAuthBearer stMutex st tok nsid nowSec
          else
            pure (authenticateRequest st req nowSec)
        | .error _ =>
          pure (authenticateRequest st req nowSec)
      else if authHdr.startsWith "Basic " then
        pure (.error .missing)
      else
        pure (authenticateRequest st req nowSec)
    | none =>
      pure (authenticateRequest st req nowSec)

  -- Honor explicit `atproto-proxy: <did>#<serviceId>`
  if let some proxyHdr := req.header? "atproto-proxy" then
    match parseAtprotoProxyHeader proxyHdr with
    | none =>
      return HttpResponse.xrpcError 400 "InvalidRequest" s!"Malformed atproto-proxy header '{proxyHdr}'"
    | some (targetDid, svcId) =>
      if nsid != "app.bsky.actor.getPreferences" && nsid != "app.bsky.actor.putPreferences" then
        match authRes with
        | .error .missing | .error (.remoteServiceAuth _) =>
          return ← proxyXrpcToService stMutex req nsid targetDid svcId none nowSec
        | .error fail =>
          return authFailureToResponse fail
        | .ok authCtx =>
          if authCtx.isOAuth && !authAllowsRpcMethod (lookupKnownLexiconPure st) authCtx nsid then
            return HttpResponse.xrpcError 403 "Forbidden" s!"OAuth token scope does not permit RPC method '{nsid}'"
          return ← proxyXrpcToService stMutex req nsid targetDid svcId (some authCtx) nowSec

  -- Delegate ATProto Spaces & Memberspace endpoints directly (`handleSpacesXrpc` validates user auth or `space-cred+jwt`)
  if nsid.startsWith "com.atproto.space." || nsid.startsWith "com.atproto.memberspace." then
    return ← handleSpacesXrpc stMutex req nsid authRes

  -- Reject malformed/expired supplied Authorization/DPoP credentials on public endpoints
  if nsid != "com.atproto.server.refreshSession" &&
     nsid != "com.atproto.server.deleteSession" &&
     nsid != "com.atproto.server.createInviteCode" &&
     nsid != "com.atproto.server.createInviteCodes" then
    match authRes with
    | .error .missing | .error (.remoteServiceAuth _) => pure ()
    | .error fail => return authFailureToResponse fail
    | .ok _ => pure ()

  match nsid with

  /- ### Health & Server Description -/
  | "_health" =>
    let uptime := if nowSec >= st.metrics.startedAtSec then nowSec - st.metrics.startedAtSec else 0
    return HttpResponse.json 200 (Lean.Json.mkObj [
      ("version", .str leanPdsVersion),
      ("uptime", .num uptime),
      ("hostedAccounts", .num st.accounts.length),
      ("nextSeq", .num st.nextSeq)
    ])

  | "com.atproto.server.describeServer" =>
    let mut fields : List (String × Lean.Json) := [
      ("did", .str st.config.serviceDid),
      ("availableUserDomains", .arr (st.config.availableDomains.map Lean.Json.str).toArray),
      ("inviteCodeRequired", .bool st.config.inviteRequired),
      ("phoneVerificationRequired", .bool false),
      ("links", Lean.Json.mkObj [
        ("privacyPolicy", .str s!"{st.config.publicUrl}/privacy"),
        ("termsOfService", .str s!"{st.config.publicUrl}/tos")
      ])
    ]
    if let some ce := st.config.contactEmail then
      if !ce.isEmpty then
        fields := fields ++ [("contact", Lean.Json.mkObj [("email", .str ce)])]
    return HttpResponse.json 200 (Lean.Json.mkObj fields)

  /- ### Temporary / Onboarding Helpers (`com.atproto.temp.*`) -/
  | "com.atproto.temp.checkSignupQueue" =>
    return HttpResponse.json 200 (Lean.Json.mkObj [("activated", .bool true)])

  | "com.atproto.temp.checkHandleAvailability" =>
    let some h := req.query? "handle"
      | return HttpResponse.xrpcError 400 "InvalidRequest" "missing 'handle'"
    let hn := h.trimAscii.toString.toLower
    if !Syntax.isValidHandle hn then
      return HttpResponse.xrpcError 400 "InvalidHandle" "Invalid handle syntax"
    let avail := (st.findAccountByHandle hn).isNone
    let resObj :=
      if avail then Lean.Json.mkObj [("$type", .str "com.atproto.temp.checkHandleAvailability#resultAvailable")]
      else Lean.Json.mkObj [
        ("$type", .str "com.atproto.temp.checkHandleAvailability#resultUnavailable"),
        ("suggestions", .arr #[])
      ]
    return HttpResponse.json 200 (Lean.Json.mkObj [("handle", .str hn), ("result", resObj)])

  | "com.atproto.temp.requestPhoneVerification" =>
    return HttpResponse.json 200 (Lean.Json.mkObj [])

  /- ### Account, Session, Email, Password, 2FA & Migration Endpoints (`com.atproto.server.*`) -/
  | "com.atproto.server.createAccount" =>
    if req.method != "POST" then
      return HttpResponse.xrpcError 405 "MethodNotAllowed" "POST required"
    let j ← match req.jsonBody with
      | .ok v => pure v
      | .error e => return HttpResponse.xrpcError 400 "InvalidRequest" e
    let some handle := (j.getObjValAs? String "handle").toOption
      | return HttpResponse.xrpcError 400 "InvalidRequest" "missing 'handle'"
    let email := (j.getObjValAs? String "email").toOption.getD ""
    let some password := (j.getObjValAs? String "password").toOption
      | return HttpResponse.xrpcError 400 "InvalidRequest" "missing 'password'"
    let reqDid := (j.getObjValAs? String "did").toOption
    -- When migrating an existing DID using federated Service-Auth, verify the JWT's `iss` matches `did`!
    if let (some wantDid, .error (.remoteServiceAuth issDid)) := (reqDid, authRes) then
      if issDid != wantDid then
        return HttpResponse.xrpcError 403 "Forbidden" s!"Service-Auth issuer '{issDid}' does not match requested migration DID '{wantDid}'"
    let invCode := (j.getObjValAs? String "inviteCode").toOption
    let recKey := (j.getObjValAs? String "recoveryKey").toOption
    let crv : Curve :=
      if (j.getObjValAs? String "keyType").toOption == some "p256" then .p256 else .secp256k1
    match ← createHostedAccount stMutex handle email password reqDid invCode crv false recKey with
    | .error (code, errName, msg) =>
      return HttpResponse.xrpcError code errName msg
    | .ok (acc, accessJwt, refreshJwt) =>
      return HttpResponse.json 200 (Lean.Json.mkObj [
        ("handle", .str acc.handle),
        ("did", .str acc.did),
        ("didDoc", acc.didDoc),
        ("accessJwt", .str accessJwt),
        ("refreshJwt", .str refreshJwt)
      ])

  | "com.atproto.server.reserveSigningKey" =>
    let j := req.jsonBody.toOption.getD (Lean.Json.mkObj [])
    let didOpt := (j.getObjValAs? String "did").toOption
    if let some d := didOpt then
      if let some existing := st.reservedKeys.find? (fun rk => rk.didOpt == some d) then
        return HttpResponse.json 200 (Lean.Json.mkObj [("signingKey", .str existing.didKey)])
    let crv : Curve :=
      if (j.getObjValAs? String "keyType").toOption == some "p256" then .p256 else .secp256k1
    let kp ← generateKeyPair crv
    let didKey := kp.pubKey.toDidKey
    let recKey : ReservedSigningKeyRecord := {
      didOpt := didOpt
      didKey := didKey
      keyPair := kp
      createdAtSec := nowSec
    }
    stMutex.atomically do
      let s ← get
      let s' := { s with reservedKeys := recKey :: (s.reservedKeys.take 512) }
      set s'
      saveServerMeta s'
    return HttpResponse.json 200 (Lean.Json.mkObj [
      ("signingKey", .str didKey)
    ])

  | "com.atproto.server.reserveKemKey" =>
    let j := req.jsonBody.toOption.getD (Lean.Json.mkObj [])
    let didOpt := (j.getObjValAs? String "did").toOption
    if let some d := didOpt then
      if let some existing := st.reservedKemKeys.find? (fun rk => rk.didOpt == some d) then
        return HttpResponse.json 200 (Lean.Json.mkObj [("kemKey", .str existing.didKey)])
    let kp ← generateKeyPair .p256
    let didKey := kp.pubKey.toDidKey
    let recKey : ReservedSigningKeyRecord := {
      didOpt := didOpt
      didKey := didKey
      keyPair := kp
      createdAtSec := nowSec
    }
    stMutex.atomically do
      let s ← get
      let s' := { s with reservedKemKeys := recKey :: (s.reservedKemKeys.take 512) }
      set s'
      saveServerMeta s'
    return HttpResponse.json 200 (Lean.Json.mkObj [
      ("kemKey", .str didKey)
    ])

  | "com.atproto.server.createSession" =>
    if req.method != "POST" then
      return HttpResponse.xrpcError 405 "MethodNotAllowed" "POST required"
    let j ← match req.jsonBody with
      | .ok v => pure v
      | .error e => return HttpResponse.xrpcError 400 "InvalidRequest" e
    let some ident := (j.getObjValAs? String "identifier").toOption
      | return HttpResponse.xrpcError 400 "InvalidRequest" "missing 'identifier'"
    let some password := (j.getObjValAs? String "password").toOption
      | return HttpResponse.xrpcError 400 "InvalidRequest" "missing 'password'"
    let authFactorTokOpt := (j.getObjValAs? String "authFactorToken").toOption
    let allowTakendown := (j.getObjValAs? Bool "allowTakendown").toOption.getD false

    if let some rlM := rlMutexOpt then
      let gate ← checkLoginAllowed rlM st.config clientIp ident nowSec
      if !gate.allowed then
        stMutex.atomically (modify fun s => { s with metrics := { s.metrics with rateLimited := s.metrics.rateLimited + 1 } })
        return rateLimitExceededResponse gate "Too many failed sign-in attempts; please try again later"

    let some acc := st.findAccountByIdentifier ident
      | do
        if let some rlM := rlMutexOpt then
          let _ ← recordLoginFailure rlM st.config clientIp ident nowSec
        return HttpResponse.xrpcError 401 "AuthenticationRequired" "Invalid identifier or password"

    let some (isAppPass, appPassName, priv) := verifyAccountLogin acc password
      | do
        if let some rlM := rlMutexOpt then
          let _ ← recordLoginFailure rlM st.config clientIp ident nowSec
        return HttpResponse.xrpcError 401 "AuthenticationRequired" "Invalid identifier or password"

    if acc.status == some "takendown" && !allowTakendown then
      return HttpResponse.xrpcError 401 "AccountTakedown" "Account has been taken down"

    -- Enforce Email 2FA (`emailAuthFactor`) on main-password logins
    if acc.emailAuthFactor && !isAppPass then
      match authFactorTokOpt with
      | none =>
        let _ ← issueActionToken stMutex acc.did acc.handle acc.email .email2fa nowSec isoNow 600
        return HttpResponse.xrpcError 401 "AuthFactorTokenRequired" "A sign-in confirmation code has been sent to your email address"
      | some supplied2fa =>
        let some _ ← consumeActionToken stMutex .email2fa (some acc.did) supplied2fa nowSec
          | do
            if let some rlM := rlMutexOpt then
              let _ ← recordLoginFailure rlM st.config clientIp ident nowSec
            return HttpResponse.xrpcError 401 "InvalidToken" "Invalid or expired 2FA confirmation code"

    let (accessJwt, refreshJwt, sess) ← mintLegacySessionRecord st.jwtSecret acc.did nowSec isAppPass appPassName priv
    stMutex.atomically do
      let s ← get
      let s' := s.insertSession sess
      set s'
      saveServerMeta s'
    let mut fields : List (String × Lean.Json) := [
      ("handle", .str acc.handle),
      ("did", .str acc.did),
      ("didDoc", acc.didDoc),
      ("email", .str acc.email),
      ("emailConfirmed", .bool acc.emailConfirmed),
      ("emailAuthFactor", .bool acc.emailAuthFactor),
      ("active", .bool acc.active),
      ("accessJwt", .str accessJwt),
      ("refreshJwt", .str refreshJwt)
    ]
    if let some stStr := acc.status then
      fields := fields ++ [("status", .str stStr)]
    return HttpResponse.json 200 (Lean.Json.mkObj fields)

  | "com.atproto.server.refreshSession" =>
    let some authHdr := req.header? "authorization"
      | return HttpResponse.xrpcError 401 "AuthMissing" "Missing refresh Bearer token"
    if !authHdr.startsWith "Bearer " then
      return HttpResponse.xrpcError 401 "InvalidToken" "Expected Bearer refresh token"
    let rToken := (authHdr.drop 7).trimAscii.toString
    match verifyJwtHS256 st.jwtSecret rToken nowSec none with
    | .error e =>
      let code := if e == "ExpiredToken" then "ExpiredToken" else "InvalidToken"
      return HttpResponse.xrpcError 400 code e
    | .ok payload =>
      let scope := (payload.getObjValAs? String "scope").toOption.getD ""
      if scope != "com.atproto.refresh" then
        return HttpResponse.xrpcError 400 "InvalidToken" "Token is not a refresh token"
      let some did := (payload.getObjValAs? String "sub").toOption
        | return HttpResponse.xrpcError 400 "InvalidToken" "Missing sub in refresh token"
      let rJti := (payload.getObjValAs? String "jti").toOption.getD ""
      let some acc := st.findAccountByDid did
        | return HttpResponse.xrpcError 401 "AccountNotFound" "Account not found"
      if acc.status == some "takendown" then
        return HttpResponse.xrpcError 401 "AccountTakedown" "Account has been taken down"
      let oldSess := st.sessionByRefresh.get? rJti
      let isApp := (oldSess.map (·.isAppPassword)).getD false
      let apName := oldSess.bind (·.appPassName)
      let isPriv := (oldSess.map (·.privileged)).getD (!isApp)
      let (accessJwt, refreshJwt, newSess) ← mintLegacySessionRecord st.jwtSecret acc.did nowSec isApp apName isPriv
      let rotatedOk ← stMutex.atomically do
        let s ← get
        if let some existing := s.sessionByRefresh.get? rJti then
          if existing.revoked then
            return false
        let s1 := (s.revokeSessionByJti rJti).insertSession newSess
        set s1
        saveServerMeta s1
        return true
      if !rotatedOk then
        return HttpResponse.xrpcError 400 "ExpiredToken" "Refresh token has already been rotated or revoked"
      let mut fields : List (String × Lean.Json) := [
        ("handle", .str acc.handle),
        ("did", .str acc.did),
        ("didDoc", acc.didDoc),
        ("active", .bool acc.active),
        ("accessJwt", .str accessJwt),
        ("refreshJwt", .str refreshJwt)
      ]
      if let some stStr := acc.status then
        fields := fields ++ [("status", .str stStr)]
      return HttpResponse.json 200 (Lean.Json.mkObj fields)

  | "com.atproto.server.getSession" =>
    match authRes with
    | .error fail => return authFailureToResponse fail
    | .ok ctx =>
      let acc := ctx.account
      let canReadEmail := authAllowsEmailRead (lookupKnownLexiconPure st) ctx
      let mut fields : List (String × Lean.Json) := [
        ("handle", .str acc.handle),
        ("did", .str acc.did),
        ("didDoc", acc.didDoc),
        ("active", .bool acc.active)
      ]
      if canReadEmail then
        fields := fields ++ [
          ("email", .str acc.email),
          ("emailConfirmed", .bool acc.emailConfirmed),
          ("emailAuthFactor", .bool acc.emailAuthFactor)
        ]
      if let some s := acc.status then
        fields := fields ++ [("status", .str s)]
      return HttpResponse.json 200 (Lean.Json.mkObj fields)

  | "com.atproto.server.deleteSession" =>
    if let some authHdr := req.header? "authorization" then
      if authHdr.startsWith "Bearer " then
        let tok := (authHdr.drop 7).trimAscii.toString
        if let .ok jwt := parseJwt tok then
          let jti := (jwt.payload.getObjValAs? String "jti").toOption.getD ""
          stMutex.atomically do
            let s' := (← get).revokeSessionByJti jti
            set s'
            saveServerMeta s'
      else if authHdr.startsWith "DPoP " then
        let atok := (authHdr.drop 5).trimAscii.toString
        stMutex.atomically do
          let s' := (← get).revokeOAuthToken atok
          set s'
          saveServerMeta s'
    return HttpResponse.bytes 200 "application/json" ByteArray.empty

  | "com.atproto.server.requestAccountDelete" =>
    match authRes with
    | .error fail => return authFailureToResponse fail
    | .ok ctx =>
      if !ctx.isPrivileged then
        return HttpResponse.xrpcError 403 "Forbidden" "App password cannot request account deletion"
      let (tok, cfg) ← issueActionToken stMutex ctx.account.did ctx.account.handle ctx.account.email .deleteAccount nowSec isoNow 900
      if cfg.devReturnTokens then
        return HttpResponse.json 200 (Lean.Json.mkObj [("token", .str tok)])
      else
        return HttpResponse.json 200 (Lean.Json.mkObj [])

  | "com.atproto.server.deleteAccount" =>
    if req.method != "POST" then
      return HttpResponse.xrpcError 405 "MethodNotAllowed" "POST required"
    let j ← match req.jsonBody with
      | .ok v => pure v
      | .error e => return HttpResponse.xrpcError 400 "InvalidRequest" e
    let some did := (j.getObjValAs? String "did").toOption
      | return HttpResponse.xrpcError 400 "InvalidRequest" "missing 'did'"
    let some password := (j.getObjValAs? String "password").toOption
      | return HttpResponse.xrpcError 400 "InvalidRequest" "missing 'password'"
    let some token := (j.getObjValAs? String "token").toOption
      | return HttpResponse.xrpcError 400 "InvalidRequest" "missing 'token'"
    let some acc := st.findAccountByDid did
      | return HttpResponse.xrpcError 404 "AccountNotFound" "Account not found"
    if !verifyPasswordHash password acc.passwordSaltHex acc.passwordHashHex then
      return HttpResponse.xrpcError 401 "AuthenticationRequired" "Invalid account password"
    let some _ ← consumeActionToken stMutex .deleteAccount (some did) token nowSec
      | return HttpResponse.xrpcError 400 "ExpiredToken" "Invalid or expired account deletion token"
    stMutex.atomically do
      let s ← get
      let sq := s.nextSeq
      let frame := encodeAccountFirehoseFrame sq did false (some "deleted") isoNow
      let walEnt ← appendFirehoseWalIndexed s.config.dataDir sq frame
      let s' := {
        (s.removeAccount did) with
        nextSeq := sq + 1
        firehoseLog := pushHotFirehoseFrame s.firehoseLog sq frame
        walIndex := s.walIndex.push walEnt
      }
      set s'
      deleteAccountFilesFromDisk s'.config.dataDir did
      saveStateSnapshot s'
    return HttpResponse.json 200 (Lean.Json.mkObj [])

  | "com.atproto.server.requestPasswordReset" =>
    if req.method != "POST" then
      return HttpResponse.xrpcError 405 "MethodNotAllowed" "POST required"
    let j ← match req.jsonBody with
      | .ok v => pure v
      | .error e => return HttpResponse.xrpcError 400 "InvalidRequest" e
    let some email := (j.getObjValAs? String "email").toOption
      | return HttpResponse.xrpcError 400 "InvalidRequest" "missing 'email'"
    if let some acc := st.findAccountByEmail email then
      let (tok, cfg) ← issueActionToken stMutex acc.did acc.handle acc.email .resetPassword nowSec isoNow 900
      if cfg.devReturnTokens then
        return HttpResponse.json 200 (Lean.Json.mkObj [("token", .str tok)])
    return HttpResponse.json 200 (Lean.Json.mkObj [])

  | "com.atproto.server.resetPassword" =>
    if req.method != "POST" then
      return HttpResponse.xrpcError 405 "MethodNotAllowed" "POST required"
    let j ← match req.jsonBody with
      | .ok v => pure v
      | .error e => return HttpResponse.xrpcError 400 "InvalidRequest" e
    let some token := (j.getObjValAs? String "token").toOption
      | return HttpResponse.xrpcError 400 "InvalidRequest" "missing 'token'"
    let some newPassword := (j.getObjValAs? String "password").toOption
      | return HttpResponse.xrpcError 400 "InvalidRequest" "missing 'password'"
    if newPassword.length < 4 then
      return HttpResponse.xrpcError 400 "InvalidPassword" "Password must be at least 4 characters"
    let some hit ← consumeActionToken stMutex .resetPassword none token nowSec
      | return HttpResponse.xrpcError 400 "ExpiredToken" "Invalid or expired password reset token"
    let (saltHex, hashHex) ← createPasswordHash newPassword
    stMutex.atomically do
      let s ← get
      if let some acc := s.findAccountByDid hit.did then
        let updatedAcc := { acc with passwordSaltHex := saltHex, passwordHashHex := hashHex }
        let s' := (s.upsertAccount updatedAcc).revokeAllAccountSessions hit.did
        set s'
        saveAccountShard s'.config.dataDir updatedAcc
        saveServerMeta s'
    return HttpResponse.json 200 (Lean.Json.mkObj [])

  | "com.atproto.server.requestEmailConfirmation" =>
    match authRes with
    | .error fail => return authFailureToResponse fail
    | .ok ctx =>
      let (tok, cfg) ← issueActionToken stMutex ctx.account.did ctx.account.handle ctx.account.email .confirmEmail nowSec isoNow 900
      if cfg.devReturnTokens then
        return HttpResponse.json 200 (Lean.Json.mkObj [("token", .str tok)])
      else
        return HttpResponse.json 200 (Lean.Json.mkObj [])

  | "com.atproto.server.confirmEmail" =>
    match authRes with
    | .error fail => return authFailureToResponse fail
    | .ok ctx =>
      let j ← match req.jsonBody with
        | .ok v => pure v
        | .error e => return HttpResponse.xrpcError 400 "InvalidRequest" e
      let some token := (j.getObjValAs? String "token").toOption
        | return HttpResponse.xrpcError 400 "InvalidRequest" "missing 'token'"
      let some _ ← consumeActionToken stMutex .confirmEmail (some ctx.account.did) token nowSec
        | return HttpResponse.xrpcError 400 "ExpiredToken" "Invalid or expired email confirmation token"
      stMutex.atomically do
        let s ← get
        if let some acc := s.findAccountByDid ctx.account.did then
          let updated := { acc with emailConfirmed := true }
          let s' := s.upsertAccount updated
          set s'
          saveAccountShard s'.config.dataDir updated
      return HttpResponse.json 200 (Lean.Json.mkObj [])

  | "com.atproto.server.requestEmailUpdate" =>
    match authRes with
    | .error fail => return authFailureToResponse fail
    | .ok ctx =>
      if !ctx.isPrivileged then
        return HttpResponse.xrpcError 403 "Forbidden" "App password cannot update account email"
      if !ctx.account.emailConfirmed then
        return HttpResponse.json 200 (Lean.Json.mkObj [("tokenRequired", .bool false)])
      else
        let (tok, cfg) ← issueActionToken stMutex ctx.account.did ctx.account.handle ctx.account.email .updateEmail nowSec isoNow 900
        let mut fields : List (String × Lean.Json) := [("tokenRequired", .bool true)]
        if cfg.devReturnTokens then
          fields := fields ++ [("token", .str tok)]
        return HttpResponse.json 200 (Lean.Json.mkObj fields)

  | "com.atproto.server.updateEmail" =>
    match authRes with
    | .error fail => return authFailureToResponse fail
    | .ok ctx =>
      if !ctx.isPrivileged then
        return HttpResponse.xrpcError 403 "Forbidden" "App password cannot update account email"
      let j ← match req.jsonBody with
        | .ok v => pure v
        | .error e => return HttpResponse.xrpcError 400 "InvalidRequest" e
      let some newEmail := (j.getObjValAs? String "email").toOption
        | return HttpResponse.xrpcError 400 "InvalidRequest" "missing 'email'"
      let emailChanged := newEmail.trimAscii.toString.toLower != ctx.account.email.toLower
      let tokOpt := (j.getObjValAs? String "token").toOption
      let new2faOpt := (j.getObjValAs? Bool "emailAuthFactor").toOption
      if ctx.account.emailConfirmed && emailChanged then
        if let some supplied := tokOpt then
          let some _ ← consumeActionToken stMutex .updateEmail (some ctx.account.did) supplied nowSec
            | return HttpResponse.xrpcError 400 "ExpiredToken" "Invalid or expired email update token"
        else if st.config.publishPlc then
          return HttpResponse.xrpcError 400 "TokenRequired" "Email confirmation token required to change a confirmed email"
      let updRes ← stMutex.atomically do
        let s ← get
        if let some existing := s.findAccountByEmail newEmail then
          if existing.did != ctx.account.did then
            return Except.error "Email is already registered to another account"
        if let some acc := s.findAccountByDid ctx.account.did then
          let updated := {
            acc with
            email := newEmail.trimAscii.toString
            emailConfirmed := if emailChanged then false else acc.emailConfirmed
            emailAuthFactor := new2faOpt.getD acc.emailAuthFactor
          }
          let s' := s.upsertAccount updated
          set s'
          saveAccountShard s'.config.dataDir updated
        return Except.ok ()
      match updRes with
      | .error msg => return HttpResponse.xrpcError 400 "InvalidRequest" msg
      | .ok () => return HttpResponse.json 200 (Lean.Json.mkObj [])

  | "com.atproto.server.getServiceAuth" =>
    match authRes with
    | .error fail => return authFailureToResponse fail
    | .ok ctx =>
      if ctx.isAppPassword && !ctx.isPrivileged then
        return HttpResponse.xrpcError 403 "Forbidden" "Non-privileged app password cannot mint service auth tokens"
      let some aud := req.query? "aud"
        | return HttpResponse.xrpcError 400 "InvalidRequest" "missing 'aud' query parameter"
      let lxm := req.query? "lxm"
      if let some m := lxm then
        if (m.startsWith "com.atproto.admin." || m == "com.atproto.server.deleteAccount") then
          return HttpResponse.xrpcError 400 "InvalidRequest" s!"Cannot issue service auth token for protected method '{m}'"
      let maxTtl : Nat := if lxm == some "com.atproto.repo.uploadBlob" then 1800 else 3600
      let ttl : Nat :=
        match req.queryNat? "exp" with
        | some expSec => if expSec > nowSec then Nat.min maxTtl (expSec - nowSec) else 60
        | none => 60
      let jti := toHex (← randomBytes 12)
      let token := createServiceAuthJwt ctx.account.signingKey ctx.account.did aud lxm nowSec ttl jti
      return HttpResponse.json 200 (Lean.Json.mkObj [("token", .str token)])

  | "com.atproto.server.createAppPassword" =>
    match authRes with
    | .error fail => return authFailureToResponse fail
    | .ok ctx =>
      if ctx.isAppPassword then
        return HttpResponse.xrpcError 403 "Forbidden" "Cannot create an app password using an app password"
      let j ← match req.jsonBody with
        | .ok v => pure v
        | .error e => return HttpResponse.xrpcError 400 "InvalidRequest" e
      let some name := (j.getObjValAs? String "name").toOption
        | return HttpResponse.xrpcError 400 "InvalidRequest" "missing 'name'"
      let priv := (j.getObjValAs? Bool "privileged").toOption.getD false
      let rawPass ← generateFormattedCode 4 4
      let (saltHex, hashHex) ← createPasswordHash rawPass
      let recEntry : AppPasswordRecord := {
        name := name
        saltHex := saltHex
        hashHex := hashHex
        createdAt := isoNow
        privileged := priv
      }
      stMutex.atomically do
        let s ← get
        if let some acc := s.findAccountByDid ctx.account.did then
          let filtered := acc.appPasswords.filter (fun ap => ap.name != name)
          let updatedAcc := { acc with appPasswords := recEntry :: filtered }
          let s' := s.upsertAccount updatedAcc
          set s'
          saveAccountShard s'.config.dataDir updatedAcc
      return HttpResponse.json 200 (Lean.Json.mkObj [
        ("name", .str name),
        ("password", .str rawPass),
        ("createdAt", .str isoNow),
        ("privileged", .bool priv)
      ])

  | "com.atproto.server.listAppPasswords" =>
    match authRes with
    | .error fail => return authFailureToResponse fail
    | .ok ctx =>
      let items := ctx.account.appPasswords.map fun ap =>
        Lean.Json.mkObj [
          ("name", .str ap.name),
          ("createdAt", .str ap.createdAt),
          ("privileged", .bool ap.privileged)
        ]
      return HttpResponse.json 200 (Lean.Json.mkObj [("passwords", .arr items.toArray)])

  | "com.atproto.server.revokeAppPassword" =>
    match authRes with
    | .error fail => return authFailureToResponse fail
    | .ok ctx =>
      let j ← match req.jsonBody with
        | .ok v => pure v
        | .error e => return HttpResponse.xrpcError 400 "InvalidRequest" e
      let some name := (j.getObjValAs? String "name").toOption
        | return HttpResponse.xrpcError 400 "InvalidRequest" "missing 'name'"
      stMutex.atomically do
        let s ← get
        if let some acc := s.findAccountByDid ctx.account.did then
          let updatedAcc := { acc with appPasswords := acc.appPasswords.filter (·.name != name) }
          let s' := s.upsertAccount updatedAcc
          set s'
          saveAccountShard s'.config.dataDir updatedAcc
      return HttpResponse.json 200 (Lean.Json.mkObj [])

  | "com.atproto.server.createInviteCode" =>
    let isAdmin := isAdminRequest st req
    let creator ←
      if isAdmin then pure "admin"
      else
        match authRes with
        | .ok ctx =>
          if ctx.account.invitesDisabled then
            return HttpResponse.xrpcError 400 "InvalidRequest" "Invite code generation is disabled for this account"
          pure ctx.account.did
        | .error fail => return authFailureToResponse fail
    let j := (req.jsonBody).toOption.getD (Lean.Json.mkObj [])
    let useCount := (j.getObjValAs? Nat "useCount").toOption.getD 1
    let forAcc := (j.getObjValAs? String "forAccount").toOption.getD creator
    let suffix ← generateFormattedCode 2 5
    let code := s!"{st.config.hostname}-{suffix}"
    let inv : InviteCodeRecord := {
      code := code
      availableUses := useCount
      uses := []
      createdBy := forAcc
      createdAt := isoNow
    }
    stMutex.atomically do
      let s ← get
      let s' := { s with invites := inv :: s.invites }
      set s'
      saveServerMeta s'
    return HttpResponse.json 200 (Lean.Json.mkObj [("code", .str code)])

  | "com.atproto.server.createInviteCodes" =>
    if !isAdminRequest st req then
      return HttpResponse.xrpcError 401 "AuthMissing" "Admin Basic authentication required"
    let j := (req.jsonBody).toOption.getD (Lean.Json.mkObj [])
    let codeCount := Nat.min 500 ((j.getObjValAs? Nat "codeCount").toOption.getD 1)
    let useCount := (j.getObjValAs? Nat "useCount").toOption.getD 1
    let forAccounts := (((j.getObjValD "forAccounts").getArr?.toOption.getD #[]).toList).filterMap (·.getStr?.toOption)
    let targets := if forAccounts.isEmpty then ["admin"] else forAccounts
    let mut acctEntries : List Lean.Json := []
    let mut newInvites : List InviteCodeRecord := []
    for target in targets do
      let mut createdCodes : List String := []
      for _ in [0:codeCount] do
        let suffix ← generateFormattedCode 2 5
        let code := s!"{st.config.hostname}-{suffix}"
        createdCodes := createdCodes ++ [code]
        newInvites := newInvites ++ [{
          code := code
          availableUses := useCount
          uses := []
          createdBy := target
          createdAt := isoNow
        }]
      acctEntries := acctEntries ++ [Lean.Json.mkObj [
        ("account", .str target),
        ("codes", .arr (createdCodes.map Lean.Json.str).toArray)
      ]]
    stMutex.atomically do
      let s ← get
      let s' := { s with invites := newInvites ++ s.invites }
      set s'
      saveServerMeta s'
    return HttpResponse.json 200 (Lean.Json.mkObj [
      ("codes", .arr acctEntries.toArray)
    ])

  | "com.atproto.server.getAccountInviteCodes" =>
    match authRes with
    | .error fail => return authFailureToResponse fail
    | .ok ctx =>
      let includeUsed := (req.query? "includeUsed") != some "false"
      let mine := st.invites.filter fun iv =>
        iv.createdBy == ctx.account.did && !iv.disabled && (includeUsed || iv.uses.length < iv.availableUses)
      let items := mine.map fun iv =>
        Lean.Json.mkObj [
          ("code", .str iv.code),
          ("available", .num iv.availableUses),
          ("disabled", .bool iv.disabled),
          ("forAccount", .str iv.createdBy),
          ("createdBy", .str iv.createdBy),
          ("createdAt", .str iv.createdAt),
          ("uses", .arr (iv.uses.map fun (u, t) => Lean.Json.mkObj [("usedBy", .str u), ("usedAt", .str t)]).toArray)
        ]
      return HttpResponse.json 200 (Lean.Json.mkObj [("codes", .arr items.toArray)])

  | "com.atproto.server.checkAccountStatus" =>
    match authRes with
    | .error fail => return authFailureToResponse fail
    | .ok ctx =>
      let acc := ctx.account
      let recCount := acc.repo.mst.toList.length
      let mut expectedSet : Std.HashMap String Bool := {}
      for (_, rCid) in acc.repo.mst.toList do
        if let some raw ← findBlockBytes st.config.dataDir acc rCid then
          if let .ok cv := DagCbor.decode raw false then
            for bc in cv.extractBlobCids do
              expectedSet := expectedSet.insert bc.toString true
      let importedCount := acc.blobs.length
      return HttpResponse.json 200 (Lean.Json.mkObj [
        ("activated", .bool acc.active),
        ("validDid", .bool true),
        ("repoCommit", .str acc.repo.headCommit.toString),
        ("repoRev", .str acc.repo.revStr),
        ("repoBlocks", .num (Nat.max acc.repo.blocks.length acc.blockRevs.size)),
        ("indexedRecords", .num recCount),
        ("privateStateValues", .num (Lean.JsonNumber.fromNat (1 + acc.appPasswords.length))),
        ("expectedBlobs", .num expectedSet.size),
        ("importedBlobs", .num importedCount)
      ])

  | "com.atproto.server.activateAccount" =>
    match authRes with
    | .error fail => return authFailureToResponse fail
    | .ok ctx =>
      stMutex.atomically do
        let s ← get
        if let some acc := s.findAccountByDid ctx.account.did then
          let sq := s.nextSeq
          let frame := encodeAccountFirehoseFrame sq acc.did true none isoNow
          let walEnt ← appendFirehoseWalIndexed s.config.dataDir sq frame
          let updated := { acc with active := true, status := none }
          let s' := {
            (s.upsertAccount updated) with
            nextSeq := sq + 1
            firehoseLog := pushHotFirehoseFrame s.firehoseLog sq frame
            walIndex := s.walIndex.push walEnt
          }
          set s'
          saveAccountShard s'.config.dataDir updated
          saveServerMeta s'
      notifyRelayCrawl st.config
      return HttpResponse.json 200 (Lean.Json.mkObj [])

  | "com.atproto.server.deactivateAccount" =>
    match authRes with
    | .error fail => return authFailureToResponse fail
    | .ok ctx =>
      stMutex.atomically do
        let s ← get
        if let some acc := s.findAccountByDid ctx.account.did then
          let sq := s.nextSeq
          let frame := encodeAccountFirehoseFrame sq acc.did false (some "deactivated") isoNow
          let walEnt ← appendFirehoseWalIndexed s.config.dataDir sq frame
          let updated := { acc with active := false, status := some "deactivated" }
          let s' := {
            (s.upsertAccount updated) with
            nextSeq := sq + 1
            firehoseLog := pushHotFirehoseFrame s.firehoseLog sq frame
            walIndex := s.walIndex.push walEnt
          }
          set s'
          saveAccountShard s'.config.dataDir updated
          saveServerMeta s'
      return HttpResponse.json 200 (Lean.Json.mkObj [])

  /- ### Identity & Outgoing PLC Migration Endpoints (`com.atproto.identity.*`) -/
  | "com.atproto.identity.resolveHandle" =>
    let some handle := req.query? "handle"
      | return HttpResponse.xrpcError 400 "InvalidRequest" "missing 'handle' parameter"
    match ← resolveHandleToDid stMutex handle with
    | some did => return HttpResponse.json 200 (Lean.Json.mkObj [("did", .str did)])
    | none => return HttpResponse.xrpcError 400 "UnableToResolveHandle" s!"Unable to resolve handle '{handle}'"

  | "com.atproto.identity.resolveDid" =>
    let some rawDid := req.query? "did"
      | return HttpResponse.xrpcError 400 "InvalidRequest" "missing 'did' query parameter"
    let did := rawDid.trimAscii.toString
    if !Syntax.isValidDid did then
      return HttpResponse.xrpcError 400 "InvalidRequest" s!"Invalid DID '{did}'"
    if let some localAcc := st.findAccountByDid did then
      if localAcc.status == some "deactivated" && !localAcc.active then
        return HttpResponse.xrpcError 400 "DidDeactivated" s!"DID '{did}' has been deactivated"
      return HttpResponse.json 200 (Lean.Json.mkObj [("didDoc", localAcc.didDoc)])
    match ← resolveDidDocument stMutex did with
    | .ok doc => return HttpResponse.json 200 (Lean.Json.mkObj [("didDoc", doc)])
    | .error e => return HttpResponse.xrpcError 404 "DidNotFound" e

  | "com.atproto.identity.resolveIdentity" =>
    let some ident := req.query? "identifier"
      | return HttpResponse.xrpcError 400 "InvalidRequest" "missing 'identifier' query parameter"
    match ← resolveFullIdentity stMutex ident false with
    | .error (errName, msg) =>
      let code := if errName == "HandleNotFound" || errName == "DidNotFound" then 404 else 400
      return HttpResponse.xrpcError code errName msg
    | .ok (did, verifiedHandle, didDoc) =>
      return HttpResponse.json 200 (Lean.Json.mkObj [
        ("did", .str did),
        ("handle", .str verifiedHandle),
        ("didDoc", didDoc)
      ])

  | "com.atproto.identity.refreshIdentity" =>
    if req.method != "POST" then
      return HttpResponse.xrpcError 405 "MethodNotAllowed" "POST required"
    let j ← match req.jsonBody with
      | .ok v => pure v
      | .error e => return HttpResponse.xrpcError 400 "InvalidRequest" e
    let some ident := (j.getObjValAs? String "identifier").toOption
      | return HttpResponse.xrpcError 400 "InvalidRequest" "missing 'identifier'"
    match ← resolveFullIdentity stMutex ident true with
    | .error (errName, msg) =>
      let code := if errName == "HandleNotFound" || errName == "DidNotFound" then 404 else 400
      return HttpResponse.xrpcError code errName msg
    | .ok (did, verifiedHandle, didDoc) =>
      return HttpResponse.json 200 (Lean.Json.mkObj [
        ("did", .str did),
        ("handle", .str verifiedHandle),
        ("didDoc", didDoc)
      ])

  | "com.atproto.identity.updateHandle" =>
    match authRes with
    | .error fail => return authFailureToResponse fail
    | .ok ctx =>
      if ctx.isOAuth && !authAllowsIdentityHandle (lookupKnownLexiconPure st) ctx then
        return HttpResponse.xrpcError 403 "Forbidden" "OAuth token scope does not permit identity:handle updates"
      let j ← match req.jsonBody with
        | .ok v => pure v
        | .error e => return HttpResponse.xrpcError 400 "InvalidRequest" e
      let some rawH := (j.getObjValAs? String "handle").toOption
        | return HttpResponse.xrpcError 400 "InvalidRequest" "missing 'handle'"
      let newHandle := rawH.trimAscii.toString.toLower
      if !Syntax.isValidHandle newHandle then
        return HttpResponse.xrpcError 400 "InvalidHandle" "Invalid handle syntax"
      if (st.findAccountByHandle newHandle).any (fun a => a.did != ctx.account.did) then
        return HttpResponse.xrpcError 400 "HandleNotAvailable" "Handle is already taken"
      -- Verify ownership of external custom domains via DNS TXT / .well-known when live PLC publishing is active
      if st.config.publishPlc && !isHostedDomainHandle st.config newHandle then
        match ← resolveHandleToDid stMutex newHandle with
        | some resolvedDid =>
          if resolvedDid != ctx.account.did then
            return HttpResponse.xrpcError 400 "InvalidHandle" s!"External handle '{newHandle}' resolves to '{resolvedDid}', expected '{ctx.account.did}'"
        | none =>
          return HttpResponse.xrpcError 400 "InvalidHandle" s!"External handle '{newHandle}' could not be verified via _atproto DNS TXT or /.well-known/atproto-did"
      let acc := ctx.account
      let newDoc := buildDidDocument acc.did newHandle st.config.publicUrl acc.signingKey.pubKey
      let prevCidOpt ← match acc.plcLastOpCid with
        | some c => pure (some c)
        | none =>
          if st.config.publishPlc then fetchPlcLastOpCid st.config acc.did else pure none
      let mut newPlcCid := prevCidOpt
      let mut newPlcOps := acc.plcOps
      if let some prevOpCid := prevCidOpt then
        let upd := createPlcUpdateOp acc.did acc.rotationKey acc.signingKey newHandle st.config.publicUrl prevOpCid
        if let .error e ← publishPlcOperation st.config acc.did upd.json then
          return HttpResponse.xrpcError 502 "UpstreamFailure" e
        newPlcCid := some upd.opCid
        newPlcOps := acc.plcOps ++ [upd.json]
      let handleErr ← stMutex.atomically do
        let s ← get
        if (s.findAccountByHandle newHandle).any (fun a => a.did != ctx.account.did) then
          return some "Handle is already taken"
        if let some liveAcc := s.findAccountByDid ctx.account.did then
          let sq := s.nextSeq
          let frame := encodeIdentityFirehoseFrame sq liveAcc.did (some newHandle) isoNow
          let walEnt ← appendFirehoseWalIndexed s.config.dataDir sq frame
          let updatedAcc := { liveAcc with handle := newHandle, didDoc := newDoc, plcLastOpCid := newPlcCid, plcOps := newPlcOps }
          let s' := {
            (s.upsertAccount updatedAcc) with
            nextSeq := sq + 1
            firehoseLog := pushHotFirehoseFrame s.firehoseLog sq frame
            walIndex := s.walIndex.push walEnt
          }
          set s'
          saveAccountShard s'.config.dataDir updatedAcc
          saveServerMeta s'
        return none
      if let some msg := handleErr then
        return HttpResponse.xrpcError 400 "HandleNotAvailable" msg
      return HttpResponse.json 200 (Lean.Json.mkObj [])

  | "com.atproto.identity.getRecommendedDidCredentials" =>
    match authRes with
    | .error fail => return authFailureToResponse fail
    | .ok ctx =>
      let acc := ctx.account
      return HttpResponse.json 200 (Lean.Json.mkObj [
        ("rotationKeys", .arr #[.str acc.rotationKey.pubKey.toDidKey]),
        ("alsoKnownAs", .arr #[.str ("at://" ++ acc.handle)]),
        ("verificationMethods", Lean.Json.mkObj [("atproto", .str acc.signingKey.pubKey.toDidKey)]),
        ("services", Lean.Json.mkObj [
          ("atproto_pds", Lean.Json.mkObj [
            ("type", .str "AtprotoPersonalDataServer"),
            ("endpoint", .str st.config.publicUrl)
          ])
        ])
      ])

  | "com.atproto.identity.requestPlcOperationSignature" =>
    match authRes with
    | .error fail => return authFailureToResponse fail
    | .ok ctx =>
      if !ctx.isPrivileged then
        return HttpResponse.xrpcError 403 "Forbidden" "App password cannot request PLC operation signature"
      let (tok, cfg) ← issueActionToken stMutex ctx.account.did ctx.account.handle ctx.account.email .plcSign nowSec isoNow 900
      if cfg.devReturnTokens then
        return HttpResponse.json 200 (Lean.Json.mkObj [("token", .str tok)])
      else
        return HttpResponse.json 200 (Lean.Json.mkObj [])

  | "com.atproto.identity.signPlcOperation" =>
    match authRes with
    | .error fail => return authFailureToResponse fail
    | .ok ctx =>
      if !ctx.isPrivileged then
        return HttpResponse.xrpcError 403 "Forbidden" "App password cannot sign PLC operations"
      let j ← match req.jsonBody with
        | .ok v => pure v
        | .error e => return HttpResponse.xrpcError 400 "InvalidRequest" e
      let some token := (j.getObjValAs? String "token").toOption
        | return HttpResponse.xrpcError 400 "InvalidRequest" "missing 'token' (call requestPlcOperationSignature first)"
      let some _ ← consumeActionToken stMutex .plcSign (some ctx.account.did) token nowSec
        | return HttpResponse.xrpcError 400 "ExpiredToken" "Invalid or expired PLC operation token"
      let acc := ctx.account
      let defaultRot := Lean.Json.arr #[.str acc.rotationKey.pubKey.toDidKey]
      let defaultAka := Lean.Json.arr #[.str ("at://" ++ acc.handle)]
      let defaultVm  := Lean.Json.mkObj [("atproto", .str acc.signingKey.pubKey.toDidKey)]
      let defaultSvc := Lean.Json.mkObj [
        ("atproto_pds", Lean.Json.mkObj [
          ("type", .str "AtprotoPersonalDataServer"),
          ("endpoint", .str st.config.publicUrl)
        ])
      ]
      let rotJson := match j.getObjVal? "rotationKeys" with | .ok v => if v.isNull then defaultRot else v | _ => defaultRot
      let akaJson := match j.getObjVal? "alsoKnownAs" with | .ok v => if v.isNull then defaultAka else v | _ => defaultAka
      let vmJson  := match j.getObjVal? "verificationMethods" with | .ok v => if v.isNull then defaultVm else v | _ => defaultVm
      let svcJson := match j.getObjVal? "services" with | .ok v => if v.isNull then defaultSvc else v | _ => defaultSvc
      let prevCidOpt ← match acc.plcLastOpCid with
        | some c => pure (some c)
        | none =>
          if st.config.publishPlc then fetchPlcLastOpCid st.config acc.did else pure none
      match signCustomPlcOperation acc.did acc.rotationKey rotJson akaJson vmJson svcJson prevCidOpt with
      | .error e => return HttpResponse.xrpcError 400 "InvalidRequest" s!"Failed to sign PLC operation: {e}"
      | .ok signedOp =>
        return HttpResponse.json 200 (Lean.Json.mkObj [("operation", signedOp.json)])

  | "com.atproto.identity.submitPlcOperation" =>
    match authRes with
    | .error fail => return authFailureToResponse fail
    | .ok ctx =>
      if !ctx.isPrivileged then
        return HttpResponse.xrpcError 403 "Forbidden" "App password cannot submit PLC operations"
      let j ← match req.jsonBody with
        | .ok v => pure v
        | .error e => return HttpResponse.xrpcError 400 "InvalidRequest" e
      let opJson := j.getObjValD "operation"
      if (opJson.getObjValAs? String "type").toOption != some "plc_operation" ||
         ((opJson.getObjValAs? String "sig").toOption.getD "").isEmpty then
        return HttpResponse.xrpcError 400 "InvalidRequest" "Invalid signed plc_operation object"
      let opCbor ← match CborVal.fromJson opJson with
        | .ok cv => pure cv
        | .error e => return HttpResponse.xrpcError 400 "InvalidRequest" e
      let opCid := CID.forDagCbor (DagCbor.encode opCbor)
      if let .error e ← publishPlcOperation st.config ctx.account.did opJson then
        return HttpResponse.xrpcError 502 "UpstreamFailure" e

      -- Extract updated handle or endpoint if changed in `alsoKnownAs` / `services`
      let akaArr := ((opJson.getObjValD "alsoKnownAs").getArr?.toOption.getD #[]).toList
      let extractedHandleOpt : Option String := akaArr.findSome? fun x =>
        match x.getStr? with
        | .ok s => if s.startsWith "at://" then some ((s.drop 5).toString.toLower) else none
        | .error _ => none
      let extractedEndpoint : String :=
        (((opJson.getObjValD "services").getObjValD "atproto_pds").getObjValAs? String "endpoint").toOption.getD st.config.publicUrl
      let extractedPubKey : PublicKey :=
        match (((opJson.getObjValD "verificationMethods").getObjValAs? String "atproto").toOption).bind PublicKey.fromDidKey with
        | some pk => pk
        | none => ctx.account.signingKey.pubKey

      stMutex.atomically do
        let s ← get
        if let some liveAcc := s.findAccountByDid ctx.account.did then
          let finalHandle := extractedHandleOpt.getD liveAcc.handle
          let newDoc := buildDidDocument liveAcc.did finalHandle extractedEndpoint extractedPubKey
          let sq := s.nextSeq
          let frame := encodeIdentityFirehoseFrame sq liveAcc.did (some finalHandle) isoNow
          let walEnt ← appendFirehoseWalIndexed s.config.dataDir sq frame
          let updatedAcc := {
            liveAcc with
            handle := finalHandle
            didDoc := newDoc
            plcLastOpCid := some opCid
            plcOps := liveAcc.plcOps ++ [opJson]
          }
          let s' := {
            (s.upsertAccount updatedAcc) with
            nextSeq := sq + 1
            firehoseLog := pushHotFirehoseFrame s.firehoseLog sq frame
            walIndex := s.walIndex.push walEnt
          }
          set s'
          saveAccountShard s'.config.dataDir updatedAcc
          saveServerMeta s'
      return HttpResponse.json 200 (Lean.Json.mkObj [])

  /- ### Repository Endpoints (`com.atproto.repo.*`) -/
  | "com.atproto.repo.describeRepo" =>
    let some repoParam := req.query? "repo"
      | return HttpResponse.xrpcError 400 "InvalidRequest" "missing 'repo' parameter"
    match st.findAccountByIdentifier repoParam with
    | none =>
      return ← proxyXrpcToService stMutex req nsid st.config.appViewDid "bsky_appview" authRes.toOption nowSec
    | some acc =>
      if acc.status == some "takendown" then
        return HttpResponse.xrpcError 400 "RepoTakendown" "Repository has been taken down"
      let collections := (acc.repo.mst.toList.filterMap fun (path, _) =>
        (path.splitOn "/").head?).eraseDups
      return HttpResponse.json 200 (Lean.Json.mkObj [
        ("handle", .str acc.handle),
        ("did", .str acc.did),
        ("didDoc", acc.didDoc),
        ("collections", .arr (collections.map Lean.Json.str).toArray),
        ("handleIsCorrect", .bool true)
      ]) [("Atproto-Repo-Rev", acc.repo.revStr)]

  | "com.atproto.repo.createRecord" =>
    match authRes with
    | .error fail => return authFailureToResponse fail
    | .ok ctx =>
      let j ← match req.jsonBody with
        | .ok v => pure v
        | .error e => return HttpResponse.xrpcError 400 "InvalidRequest" e
      let some repoParam := (j.getObjValAs? String "repo").toOption
        | return HttpResponse.xrpcError 400 "InvalidRequest" "missing 'repo'"
      let some targetAcc := st.findAccountByIdentifier repoParam
        | return HttpResponse.xrpcError 404 "RepoNotFound" "Repository not found"
      if targetAcc.did != ctx.account.did then
        return HttpResponse.xrpcError 403 "Forbidden" "Cannot write to another user's repository"
      let some collection := (j.getObjValAs? String "collection").toOption
        | return HttpResponse.xrpcError 400 "InvalidRequest" "missing 'collection'"
      if !Syntax.isValidNsid collection then
        return HttpResponse.xrpcError 400 "InvalidRequest" s!"Invalid collection NSID '{collection}'"
      let rkeyOpt := (j.getObjValAs? String "rkey").toOption
      if let some rk := rkeyOpt then
        if !Syntax.isValidRkey rk then
          return HttpResponse.xrpcError 400 "InvalidRequest" s!"Invalid rkey '{rk}'"
      if ctx.isOAuth && !authAllowsRepoAction (lookupKnownLexiconPure st) ctx collection "create" then
        return HttpResponse.xrpcError 403 "Forbidden" s!"OAuth token scope does not permit 'create' on '{collection}'"
      let validateOpt := (j.getObjValAs? Bool "validate").toOption
      let swapCommit := ((j.getObjValAs? String "swapCommit").toOption).bind CID.fromString
      let recJson := ensureRecordType collection (j.getObjValD "record")
      let valStatus ← match ← validateRepoRecordWrite stMutex collection rkeyOpt recJson validateOpt with
        | .ok vs => pure vs
        | .error (c, n, m) => return HttpResponse.xrpcError c n m
      let recCbor ← match CborVal.fromJson recJson with
        | .ok cv => pure cv
        | .error e => return HttpResponse.xrpcError 400 "InvalidRequest" e
      match ← executeRepoWrites stMutex rlMutexOpt targetAcc.did [.create collection rkeyOpt recCbor] swapCommit with
      | .error (code, errName, msg) => return HttpResponse.xrpcError code errName msg
      | .ok none => return HttpResponse.xrpcError 500 "InternalServerError" "Empty createRecord result"
      | .ok (some (newRepo, _, results)) =>
        let (recCid, actualPath) :=
          results.head?.getD (CID.forDagCbor (DagCbor.encode recCbor), s!"{collection}/{rkeyOpt.getD "self"}")
        syncHostedLexiconCacheOnWrite stMutex targetAcc.did actualPath (some recCid) (some recJson) nowSec
        let uri := s!"at://{targetAcc.did}/{actualPath}"
        return HttpResponse.json 200 (Lean.Json.mkObj [
          ("uri", .str uri),
          ("cid", .str recCid.toString),
          ("commit", Lean.Json.mkObj [
            ("cid", .str newRepo.headCommit.toString),
            ("rev", .str newRepo.revStr)
          ]),
          ("validationStatus", .str valStatus)
        ])

  | "com.atproto.repo.putRecord" =>
    match authRes with
    | .error fail => return authFailureToResponse fail
    | .ok ctx =>
      let j ← match req.jsonBody with
        | .ok v => pure v
        | .error e => return HttpResponse.xrpcError 400 "InvalidRequest" e
      let some repoParam := (j.getObjValAs? String "repo").toOption
        | return HttpResponse.xrpcError 400 "InvalidRequest" "missing 'repo'"
      let some targetAcc := st.findAccountByIdentifier repoParam
        | return HttpResponse.xrpcError 404 "RepoNotFound" "Repository not found"
      if targetAcc.did != ctx.account.did then
        return HttpResponse.xrpcError 403 "Forbidden" "Cannot write to another user's repository"
      let some collection := (j.getObjValAs? String "collection").toOption
        | return HttpResponse.xrpcError 400 "InvalidRequest" "missing 'collection'"
      let some rkey := (j.getObjValAs? String "rkey").toOption
        | return HttpResponse.xrpcError 400 "InvalidRequest" "missing 'rkey'"
      if !Syntax.isValidNsid collection || !Syntax.isValidRkey rkey then
        return HttpResponse.xrpcError 400 "InvalidRequest" "Invalid collection NSID or rkey"
      let path := s!"{collection}/{rkey}"
      let requiredAction := if (targetAcc.repo.mst.get path).isSome then "update" else "create"
      if ctx.isOAuth && !authAllowsRepoAction (lookupKnownLexiconPure st) ctx collection requiredAction then
        return HttpResponse.xrpcError 403 "Forbidden" s!"OAuth token scope does not permit '{requiredAction}' on '{collection}'"
      let validateOpt := (j.getObjValAs? Bool "validate").toOption
      let swapRecOpt : Option (Option String) :=
        match j.getObjVal? "swapRecord" with
        | .ok .null => some none
        | .ok (.str wantStr) => some (some wantStr)
        | _ => none
      let swapCommit := ((j.getObjValAs? String "swapCommit").toOption).bind CID.fromString
      let recJson := ensureRecordType collection (j.getObjValD "record")
      let valStatus ← match ← validateRepoRecordWrite stMutex collection (some rkey) recJson validateOpt with
        | .ok vs => pure vs
        | .error (c, n, m) => return HttpResponse.xrpcError c n m
      let recCbor ← match CborVal.fromJson recJson with
        | .ok cv => pure cv
        | .error e => return HttpResponse.xrpcError 400 "InvalidRequest" e
      match ← executeRepoWrites stMutex rlMutexOpt targetAcc.did [.put collection rkey recCbor swapRecOpt] swapCommit with
      | .error (code, errName, msg) => return HttpResponse.xrpcError code errName msg
      | .ok none => return HttpResponse.xrpcError 500 "InternalServerError" "Empty putRecord result"
      | .ok (some (newRepo, _, results)) =>
        let recCid := (results.head?.map (·.1)).getD (CID.forDagCbor (DagCbor.encode recCbor))
        syncHostedLexiconCacheOnWrite stMutex targetAcc.did path (some recCid) (some recJson) nowSec
        return HttpResponse.json 200 (Lean.Json.mkObj [
          ("uri", .str s!"at://{targetAcc.did}/{path}"),
          ("cid", .str recCid.toString),
          ("commit", Lean.Json.mkObj [
            ("cid", .str newRepo.headCommit.toString),
            ("rev", .str newRepo.revStr)
          ]),
          ("validationStatus", .str valStatus)
        ])

  | "com.atproto.repo.deleteRecord" =>
    match authRes with
    | .error fail => return authFailureToResponse fail
    | .ok ctx =>
      let j ← match req.jsonBody with
        | .ok v => pure v
        | .error e => return HttpResponse.xrpcError 400 "InvalidRequest" e
      let some repoParam := (j.getObjValAs? String "repo").toOption
        | return HttpResponse.xrpcError 400 "InvalidRequest" "missing 'repo'"
      let some targetAcc := st.findAccountByIdentifier repoParam
        | return HttpResponse.xrpcError 404 "RepoNotFound" "Repository not found"
      if targetAcc.did != ctx.account.did then
        return HttpResponse.xrpcError 403 "Forbidden" "Cannot write to another user's repository"
      let some collection := (j.getObjValAs? String "collection").toOption
        | return HttpResponse.xrpcError 400 "InvalidRequest" "missing 'collection'"
      let some rkey := (j.getObjValAs? String "rkey").toOption
        | return HttpResponse.xrpcError 400 "InvalidRequest" "missing 'rkey'"
      if ctx.isOAuth && !authAllowsRepoAction (lookupKnownLexiconPure st) ctx collection "delete" then
        return HttpResponse.xrpcError 403 "Forbidden" s!"OAuth token scope does not permit 'delete' on '{collection}'"
      let swapRecOpt := (j.getObjValAs? String "swapRecord").toOption
      let swapCommit := ((j.getObjValAs? String "swapCommit").toOption).bind CID.fromString
      match ← executeRepoWrites stMutex rlMutexOpt targetAcc.did [.delete collection rkey swapRecOpt true] swapCommit with
      | .error (code, errName, msg) => return HttpResponse.xrpcError code errName msg
      | .ok none => return HttpResponse.json 200 (Lean.Json.mkObj [])
      | .ok (some (newRepo, _, _)) =>
        syncHostedLexiconCacheOnWrite stMutex targetAcc.did s!"{collection}/{rkey}" none none nowSec
        return HttpResponse.json 200 (Lean.Json.mkObj [
          ("commit", Lean.Json.mkObj [
            ("cid", .str newRepo.headCommit.toString),
            ("rev", .str newRepo.revStr)
          ])
        ])

  | "com.atproto.repo.applyWrites" =>
    match authRes with
    | .error fail => return authFailureToResponse fail
    | .ok ctx =>
      let j ← match req.jsonBody with
        | .ok v => pure v
        | .error e => return HttpResponse.xrpcError 400 "InvalidRequest" e
      let some repoParam := (j.getObjValAs? String "repo").toOption
        | return HttpResponse.xrpcError 400 "InvalidRequest" "missing 'repo'"
      let some targetAcc := st.findAccountByIdentifier repoParam
        | return HttpResponse.xrpcError 404 "RepoNotFound" "Repository not found"
      if targetAcc.did != ctx.account.did then
        return HttpResponse.xrpcError 403 "Forbidden" "Cannot write to another user's repository"
      let some writesArr := (j.getObjValD "writes").getArr?.toOption
        | return HttpResponse.xrpcError 400 "InvalidRequest" "missing 'writes' array"
      if writesArr.size > 200 then
        return HttpResponse.xrpcError 400 "InvalidRequest" "applyWrites batch exceeds ATProto limit of 200 operations"
      let validateOpt := (j.getObjValAs? Bool "validate").toOption
      let swapCommit := ((j.getObjValAs? String "swapCommit").toOption).bind CID.fromString
      let mut ops : List PendingRepoWriteOp := []
      let mut opStatuses : List (String × Option Lean.Json) := []
      for item in writesArr do
        let wType := (item.getObjValAs? String "$type").toOption.getD ""
        let some col := (item.getObjValAs? String "collection").toOption
          | return HttpResponse.xrpcError 400 "InvalidRequest" "write item missing 'collection'"
        if !Syntax.isValidNsid col then
          return HttpResponse.xrpcError 400 "InvalidRequest" s!"Invalid collection '{col}'"
        if wType.endsWith "#create" || wType == "create" then
          if ctx.isOAuth && !authAllowsRepoAction (lookupKnownLexiconPure st) ctx col "create" then
            return HttpResponse.xrpcError 403 "Forbidden" s!"OAuth token scope does not permit 'create' on '{col}'"
          let rkOpt := (item.getObjValAs? String "rkey").toOption
          let recJ := ensureRecordType col (item.getObjValD "value")
          let vs ← match ← validateRepoRecordWrite stMutex col rkOpt recJ validateOpt with
            | .ok s => pure s
            | .error (c, n, m) => return HttpResponse.xrpcError c n m
          let cv ← match CborVal.fromJson recJ with
            | .ok v => pure v
            | .error e => return HttpResponse.xrpcError 400 "InvalidRequest" e
          ops := ops ++ [.create col rkOpt cv]
          opStatuses := opStatuses ++ [(vs, some recJ)]
        else if wType.endsWith "#update" || wType == "update" then
          if ctx.isOAuth && !authAllowsRepoAction (lookupKnownLexiconPure st) ctx col "update" then
            return HttpResponse.xrpcError 403 "Forbidden" s!"OAuth token scope does not permit 'update' on '{col}'"
          let some rk := (item.getObjValAs? String "rkey").toOption
            | return HttpResponse.xrpcError 400 "InvalidRequest" "update item missing 'rkey'"
          let recJ := ensureRecordType col (item.getObjValD "value")
          let vs ← match ← validateRepoRecordWrite stMutex col (some rk) recJ validateOpt with
            | .ok s => pure s
            | .error (c, n, m) => return HttpResponse.xrpcError c n m
          let cv ← match CborVal.fromJson recJ with
            | .ok v => pure v
            | .error e => return HttpResponse.xrpcError 400 "InvalidRequest" e
          ops := ops ++ [.update col rk cv]
          opStatuses := opStatuses ++ [(vs, some recJ)]
        else if wType.endsWith "#delete" || wType == "delete" then
          if ctx.isOAuth && !authAllowsRepoAction (lookupKnownLexiconPure st) ctx col "delete" then
            return HttpResponse.xrpcError 403 "Forbidden" s!"OAuth token scope does not permit 'delete' on '{col}'"
          let some rk := (item.getObjValAs? String "rkey").toOption
            | return HttpResponse.xrpcError 400 "InvalidRequest" "delete item missing 'rkey'"
          ops := ops ++ [.delete col rk none false]
          opStatuses := opStatuses ++ [("valid", none)]
        else
          return HttpResponse.xrpcError 400 "InvalidRequest" s!"Unsupported applyWrites $type '{wType}'"

      match ← executeRepoWrites stMutex rlMutexOpt targetAcc.did ops swapCommit with
      | .error (code, errName, msg) => return HttpResponse.xrpcError code errName msg
      | .ok none =>
        let headAcc ← stMutex.atomically (return (← get).findAccountByDid targetAcc.did)
        let curHead := (headAcc.map (·.repo.headCommit.toString)).getD targetAcc.repo.headCommit.toString
        let curRev := (headAcc.map (·.repo.revStr)).getD targetAcc.repo.revStr
        return HttpResponse.json 200 (Lean.Json.mkObj [
          ("commit", Lean.Json.mkObj [("cid", .str curHead), ("rev", .str curRev)]),
          ("results", .arr #[])
        ])
      | .ok (some (newRepo, commitEv, _)) =>
        let mut resItems : List Lean.Json := []
        for (fop, idx) in commitEv.ops.zipIdx do
          let (vs, recJOpt) := opStatuses[idx]?.getD ("valid", none)
          syncHostedLexiconCacheOnWrite stMutex targetAcc.did fop.path fop.cid recJOpt nowSec
          if fop.action == "create" then
            resItems := resItems ++ [Lean.Json.mkObj [
              ("$type", .str "com.atproto.repo.applyWrites#createResult"),
              ("uri", .str s!"at://{targetAcc.did}/{fop.path}"),
              ("cid", .str ((fop.cid.map (·.toString)).getD "")),
              ("validationStatus", .str vs)
            ]]
          else if fop.action == "update" then
            resItems := resItems ++ [Lean.Json.mkObj [
              ("$type", .str "com.atproto.repo.applyWrites#updateResult"),
              ("uri", .str s!"at://{targetAcc.did}/{fop.path}"),
              ("cid", .str ((fop.cid.map (·.toString)).getD "")),
              ("validationStatus", .str vs)
            ]]
          else
            resItems := resItems ++ [Lean.Json.mkObj [
              ("$type", .str "com.atproto.repo.applyWrites#deleteResult")
            ]]
        return HttpResponse.json 200 (Lean.Json.mkObj [
          ("commit", Lean.Json.mkObj [
            ("cid", .str newRepo.headCommit.toString),
            ("rev", .str newRepo.revStr)
          ]),
          ("results", .arr resItems.toArray)
        ])

  | "com.atproto.repo.getRecord" =>
    let some repoParam := req.query? "repo"
      | return HttpResponse.xrpcError 400 "InvalidRequest" "missing 'repo'"
    let some collection := req.query? "collection"
      | return HttpResponse.xrpcError 400 "InvalidRequest" "missing 'collection'"
    let some rkey := req.query? "rkey"
      | return HttpResponse.xrpcError 400 "InvalidRequest" "missing 'rkey'"
    match st.findAccountByIdentifier repoParam with
    | none =>
      return ← proxyXrpcToService stMutex req nsid st.config.appViewDid "bsky_appview" authRes.toOption nowSec
    | some acc =>
      if acc.status == some "takendown" then
        return HttpResponse.xrpcError 400 "RepoTakendown" "Repository has been taken down"
      let path := s!"{collection}/{rkey}"
      let fullUri := s!"at://{acc.did}/{path}"
      if st.recordTakedowns.contains fullUri then
        return HttpResponse.xrpcError 400 "RecordNotFound" "Record has been taken down"
      let some recCid := acc.repo.mst.get path
        | return HttpResponse.xrpcError 400 "RecordNotFound" s!"Record not found at '{path}'"
      if let some wantCid := req.query? "cid" then
        if recCid.toString != wantCid then
          return HttpResponse.xrpcError 400 "RecordNotFound" "Record CID mismatch"
      let some rawBytes ← findBlockBytes st.config.dataDir acc recCid
        | return HttpResponse.xrpcError 500 "InternalServerError" "Record block missing from blockstore"
      match DagCbor.decode rawBytes false with
      | .error e => return HttpResponse.xrpcError 500 "InternalServerError" e
      | .ok cv =>
        return HttpResponse.json 200 (Lean.Json.mkObj [
          ("uri", .str fullUri),
          ("cid", .str recCid.toString),
          ("value", cv.toJson)
        ]) [("Atproto-Repo-Rev", acc.repo.revStr)]

  | "com.atproto.repo.listRecords" =>
    let some repoParam := req.query? "repo"
      | return HttpResponse.xrpcError 400 "InvalidRequest" "missing 'repo'"
    let some collection := req.query? "collection"
      | return HttpResponse.xrpcError 400 "InvalidRequest" "missing 'collection'"
    match st.findAccountByIdentifier repoParam with
    | none =>
      return ← proxyXrpcToService stMutex req nsid st.config.appViewDid "bsky_appview" authRes.toOption nowSec
    | some acc =>
      if acc.status == some "takendown" then
        return HttpResponse.xrpcError 400 "RepoTakendown" "Repository has been taken down"
      let limit := Nat.min 100 ((req.queryNat? "limit").getD 50)
      let reverse := (req.query? "reverse") == some "true"
      let cursor := req.query? "cursor"
      let prefixStr := collection ++ "/"
      let matching := acc.repo.mst.toList.filter fun (p, _) =>
        p.startsWith prefixStr && !st.recordTakedowns.contains s!"at://{acc.did}/{p}"
      let ordered := if reverse then matching else matching.reverse
      let afterCursor :=
        match cursor with
        | none => ordered
        | some cur =>
          let curPath := if (cur.splitOn "/").length > 1 then cur else prefixStr ++ cur
          ordered.filter fun (p, _) => if reverse then curPath < p else p < curPath
      let page := afterCursor.take limit
      let mut items : Array Lean.Json := Array.mkEmpty page.length
      for (path, recCid) in page do
        if let some raw ← findBlockBytes st.config.dataDir acc recCid then
          if let .ok cv := DagCbor.decode raw false then
            items := items.push (Lean.Json.mkObj [
              ("uri", .str s!"at://{acc.did}/{path}"),
              ("cid", .str recCid.toString),
              ("value", cv.toJson)
            ])
      let nextCursor : Option String :=
        if afterCursor.length > limit then
          page.getLast?.map fun (p, _) => (p.drop prefixStr.length).toString
        else none
      let mut fields : List (String × Lean.Json) := [("records", .arr items)]
      if let some nc := nextCursor then
        fields := fields ++ [("cursor", .str nc)]
      return HttpResponse.json 200 (Lean.Json.mkObj fields) [("Atproto-Repo-Rev", acc.repo.revStr)]

  | "com.atproto.repo.uploadBlob" =>
    match authRes with
    | .error fail => return authFailureToResponse fail
    | .ok ctx =>
      if req.body.size > st.config.maxBlobBytes then
        return HttpResponse.xrpcError 413 "PayloadTooLarge" s!"Blob size ({req.body.size} bytes) exceeds maximum limit ({st.config.maxBlobBytes} bytes)"
      let existingBytes := ctx.account.blobs.foldl (fun accSz bm => accSz + bm.size) 0
      if st.config.accountQuotaBytes > 0 && existingBytes + req.body.size > st.config.accountQuotaBytes then
        return HttpResponse.xrpcError 413 "PayloadTooLarge" "Account blob storage quota exceeded"
      let mime := ((req.header? "content-type").getD "application/octet-stream").splitOn ";" |>.headD "application/octet-stream" |>.trimAscii.toString
      let effectiveMime := if mime.isEmpty then "application/octet-stream" else mime
      if ctx.isOAuth && !authAllowsBlobMime (lookupKnownLexiconPure st) ctx effectiveMime then
        return HttpResponse.xrpcError 403 "Forbidden" s!"OAuth token scope does not permit blob upload for MIME type '{effectiveMime}'"
      let blobCid := CID.forRawBlob req.body
      saveBlobToDisk st.config.dataDir ctx.account.did blobCid req.body
      let metaEntry : BlobMeta := {
        cid := blobCid
        mimeType := if mime.isEmpty then "application/octet-stream" else mime
        size := req.body.size
        uploadedAt := isoNow
        referenced := false
      }
      stMutex.atomically do
        let s ← get
        if let some acc := s.findAccountByDid ctx.account.did then
          let hasAlready := acc.blobs.any (fun b => b.cid == blobCid)
          let blobs' := if hasAlready then acc.blobs else metaEntry :: acc.blobs
          let updatedAcc := { acc with blobs := blobs' }
          let s' := s.upsertAccount updatedAcc
          set s'
          saveAccountShard s'.config.dataDir updatedAcc
      return HttpResponse.json 200 (Lean.Json.mkObj [
        ("blob", Lean.Json.mkObj [
          ("$type", .str "blob"),
          ("ref", Lean.Json.mkObj [("$link", .str blobCid.toString)]),
          ("mimeType", .str metaEntry.mimeType),
          ("size", .num req.body.size)
        ])
      ])

  | "com.atproto.repo.listMissingBlobs" =>
    match authRes with
    | .error fail => return authFailureToResponse fail
    | .ok ctx =>
      let acc := ctx.account
      let limit := Nat.min 1000 ((req.queryNat? "limit").getD 500)
      let cursorOpt := req.query? "cursor"
      let haveSet : Std.HashMap String Bool :=
        acc.blobs.foldl (fun m b => m.insert b.cid.toString true) {}
      let mut missingMap : Std.HashMap String String := {}
      let mut missingOrder : List (String × String) := []
      for (path, rCid) in acc.repo.mst.toList do
        if let some raw ← findBlockBytes st.config.dataDir acc rCid then
          if let .ok cv := DagCbor.decode raw false then
            for bc in cv.extractBlobCids do
              let cs := bc.toString
              if !haveSet.contains cs && !missingMap.contains cs then
                let recUri := s!"at://{acc.did}/{path}"
                missingMap := missingMap.insert cs recUri
                missingOrder := missingOrder ++ [(cs, recUri)]
      let afterCur : List (String × String) :=
        match cursorOpt with
        | none => missingOrder
        | some cur => (missingOrder.dropWhile (fun (cs, _) => cs != cur)).drop 1
      let page := afterCur.take limit
      let items := page.map fun (cs, uri) =>
        Lean.Json.mkObj [("cid", .str cs), ("recordUri", .str uri)]
      let mut fields : List (String × Lean.Json) := [("blobs", .arr items.toArray)]
      if afterCur.length > limit then
        if let some (lastCid, _) := page.getLast? then
          fields := fields ++ [("cursor", .str lastCid)]
      return HttpResponse.json 200 (Lean.Json.mkObj fields)

  | "com.atproto.repo.importRepo" =>
    match authRes with
    | .error fail => return authFailureToResponse fail
    | .ok ctx =>
      -- Decode CARv1 & verify SHA-256 block hashes + MST structure completely outside `stMutex`!
      let (roots, carBlocks) ←
        match CAR.decode req.body with
        | .ok r => pure r
        | .error e => return HttpResponse.xrpcError 400 "InvalidRequest" s!"Invalid CARv1 archive: {e}"
      let some commitCid := roots.head?
        | return HttpResponse.xrpcError 400 "InvalidRequest" "CARv1 archive has no root commit CID"
      let some (_, commitBytes) := carBlocks.find? (fun (c, _) => c == commitCid)
        | return HttpResponse.xrpcError 400 "InvalidRequest" "Root commit block missing from CARv1 archive"
      let commitVal ←
        match DagCbor.decode commitBytes false with
        | .ok v => pure v
        | .error e => return HttpResponse.xrpcError 400 "InvalidRequest" e
      let some dataRoot := (commitVal.lookup "data").bind CborVal.asCid?
        | return HttpResponse.xrpcError 400 "InvalidRequest" "Commit block missing 'data' MST root CID"
      let importedMst ←
        match PureMST.deserialize carBlocks dataRoot with
        | .ok m => pure m
        | .error e => return HttpResponse.xrpcError 400 "InvalidRequest" s!"Invalid MST in imported CAR: {e}"

      persistBlocksToDisk st.config.dataDir carBlocks

      stMutex.atomically do
        let s ← get
        if let some acc := s.findAccountByDid ctx.account.did then
          let (newRevNat, newClk) := acc.repo.revClock.step nowUs.toNat
          let newRevStr := encodeTidNat newRevNat
          let (mstRoot, mstBlks) := importedMst.serialize
          let (_, newHeadCid, newHeadBytes) := signRepoCommit acc.signingKey acc.did mstRoot newRevStr none
          let newBlocks := (newHeadCid, newHeadBytes) :: mstBlks
          persistBlocksToDisk s.config.dataDir newBlocks

          let mut updatedRevs := acc.blockRevs
          for (c, _) in carBlocks ++ newBlocks do
            let cs := c.toString
            if !updatedRevs.contains cs then
              updatedRevs := updatedRevs.insert cs newRevStr

          -- Mark any already-uploaded blobs referenced by imported records
          let mut refBlobCids : Std.HashMap String Bool := {}
          for (_, rCid) in importedMst.toList do
            if let some (_, raw) := carBlocks.find? (fun (c, _) => c == rCid) then
              if let .ok cv := DagCbor.decode raw false then
                for bc in cv.extractBlobCids do
                  refBlobCids := refBlobCids.insert bc.toString true
          let updatedBlobs := acc.blobs.map fun bm =>
            if refBlobCids.contains bm.cid.toString then
              { bm with referenced := true, sinceRev := bm.sinceRev.orElse (fun _ => some newRevStr) }
            else bm

          let mergedBlocks := insertBlocks (insertBlocks acc.repo.blocks carBlocks) newBlocks
          let sq := s.nextSeq
          let syncFrame := encodeSyncFirehoseFrame sq acc.did newHeadCid newHeadBytes newRevStr isoNow
          let walEnt ← appendFirehoseWalIndexed s.config.dataDir sq syncFrame
          let newRepo : PureRepoState := trimRepoHotBlocks {
            acc.repo with
            mst := importedMst
            mstRootCid := mstRoot
            headCommit := newHeadCid
            revClock := newClk
            revNat := newRevNat
            revStr := newRevStr
            nextSeq := sq + 1
            blocks := mergedBlocks
          }
          let updatedAcc := { acc with repo := newRepo, blockRevs := updatedRevs, blobs := updatedBlobs }
          let s' := {
            (s.upsertAccount updatedAcc) with
            nextSeq := sq + 1
            firehoseLog := pushHotFirehoseFrame s.firehoseLog sq syncFrame
            walIndex := s.walIndex.push walEnt
            metrics := { s.metrics with repoCommits := s.metrics.repoCommits + 1 }
          }
          set s'
          saveAccountShard s'.config.dataDir updatedAcc
      notifyRelayCrawl st.config
      return HttpResponse.json 200 (Lean.Json.mkObj [])

  /- ### Sync Endpoints (`com.atproto.sync.*`) — Incremental `since`, Pagination, ETag & Byte-Range Streaming -/
  | "com.atproto.sync.getRepo" | "com.atproto.sync.getCheckout" =>
    let some did := req.query? "did"
      | return HttpResponse.xrpcError 400 "InvalidRequest" "missing 'did'"
    let sinceOpt := req.query? "since"
    let some acc := st.findAccountByDid did
      | return HttpResponse.xrpcError 404 "RepoNotFound" s!"Repository '{did}' not found"
    if acc.status == some "takendown" then
      return HttpResponse.xrpcError 400 "RepoTakendown" "Repository has been taken down"
    if !acc.active && acc.status == some "deactivated" then
      return HttpResponse.xrpcError 400 "RepoDeactivated" "Repository is deactivated"
    let headCid := acc.repo.headCommit
    let some headBytes ← findBlockBytes st.config.dataDir acc headCid
      | return HttpResponse.xrpcError 500 "InternalServerError" "Head commit block missing"
    let includeBlockCid (c : CID) : Bool :=
      match sinceOpt with
      | none => true
      | some sinceRev =>
        match acc.blockRevs.get? c.toString with
        | some blkRev => decide (sinceRev < blkRev)
        | none => true
    let (_, mstBlocksAll) := acc.repo.mst.serialize
    let mstBlocks := mstBlocksAll.filter (fun (c, _) => includeBlockCid c)
    let mut seenRec : Std.HashMap String Bool := {}
    let mut recBlocks : List (CID × ByteArray) := []
    for (_, rCid) in acc.repo.mst.toList do
      let cs := rCid.toString
      if !seenRec.contains cs && includeBlockCid rCid then
        seenRec := seenRec.insert cs true
        if let some rb ← findBlockBytes st.config.dataDir acc rCid then
          recBlocks := recBlocks ++ [(rCid, rb)]
    let allCarBlocks := (headCid, headBytes) :: (mstBlocks ++ recBlocks)
    let carBytes := CAR.encode [headCid] allCarBlocks
    return HttpResponse.car carBytes (some "repo.car") [("Atproto-Repo-Rev", acc.repo.revStr)]

  | "com.atproto.sync.getLatestCommit" =>
    let some did := req.query? "did"
      | return HttpResponse.xrpcError 400 "InvalidRequest" "missing 'did'"
    let some acc := st.findAccountByDid did
      | return HttpResponse.xrpcError 404 "RepoNotFound" s!"Repository '{did}' not found"
    if acc.status == some "takendown" then
      return HttpResponse.xrpcError 400 "RepoTakendown" "Repository has been taken down"
    if !acc.active && acc.status == some "deactivated" then
      return HttpResponse.xrpcError 400 "RepoDeactivated" "Repository is deactivated"
    return HttpResponse.json 200 (Lean.Json.mkObj [
      ("cid", .str acc.repo.headCommit.toString),
      ("rev", .str acc.repo.revStr)
    ]) [("Atproto-Repo-Rev", acc.repo.revStr)]

  | "com.atproto.sync.getHead" =>
    let some did := req.query? "did"
      | return HttpResponse.xrpcError 400 "InvalidRequest" "missing 'did'"
    let some acc := st.findAccountByDid did
      | return HttpResponse.xrpcError 404 "RepoNotFound" s!"Repository '{did}' not found"
    if acc.status == some "takendown" then
      return HttpResponse.xrpcError 400 "RepoTakendown" "Repository has been taken down"
    return HttpResponse.json 200 (Lean.Json.mkObj [
      ("root", .str acc.repo.headCommit.toString)
    ])

  | "com.atproto.sync.getRecord" =>
    let some did := req.query? "did"
      | return HttpResponse.xrpcError 400 "InvalidRequest" "missing 'did'"
    let some collection := req.query? "collection"
      | return HttpResponse.xrpcError 400 "InvalidRequest" "missing 'collection'"
    let some rkey := req.query? "rkey"
      | return HttpResponse.xrpcError 400 "InvalidRequest" "missing 'rkey'"
    let some acc := st.findAccountByDid did
      | return HttpResponse.xrpcError 404 "RepoNotFound" s!"Repository '{did}' not found"
    if acc.status == some "takendown" then
      return HttpResponse.xrpcError 400 "RepoTakendown" "Repository has been taken down"
    if !acc.active && acc.status == some "deactivated" then
      return HttpResponse.xrpcError 400 "RepoDeactivated" "Repository is deactivated"
    let path := s!"{collection}/{rkey}"
    if st.recordTakedowns.contains s!"at://{acc.did}/{path}" then
      return HttpResponse.xrpcError 400 "RecordNotFound" "Record has been taken down"
    let headCid := acc.repo.headCommit
    let some headBytes ← findBlockBytes st.config.dataDir acc headCid
      | return HttpResponse.xrpcError 500 "InternalServerError" "Head commit block missing"
    let (_, proofMstBlocks) := acc.repo.mst.merkleProofForKey path
    let mut blocks := (headCid, headBytes) :: proofMstBlocks
    if let some recCid := acc.repo.mst.get path then
      if let some recBytes ← findBlockBytes st.config.dataDir acc recCid then
        blocks := blocks ++ [(recCid, recBytes)]
    return HttpResponse.car (CAR.encode [headCid] blocks) (some "record-proof.car") [("Atproto-Repo-Rev", acc.repo.revStr)]

  | "com.atproto.sync.getBlocks" =>
    let some did := req.query? "did"
      | return HttpResponse.xrpcError 400 "InvalidRequest" "missing 'did'"
    let cidStrs := req.queryAll "cids"
    let some acc := st.findAccountByDid did
      | return HttpResponse.xrpcError 404 "RepoNotFound" s!"Repository '{did}' not found"
    if acc.status == some "takendown" then
      return HttpResponse.xrpcError 400 "RepoTakendown" "Repository has been taken down"
    if !acc.active && acc.status == some "deactivated" then
      return HttpResponse.xrpcError 400 "RepoDeactivated" "Repository is deactivated"
    let mut outBlocks : List (CID × ByteArray) := []
    for cs in cidStrs do
      if let some cid := CID.fromString cs then
        if let some b ← findBlockBytes st.config.dataDir acc cid then
          outBlocks := outBlocks ++ [(cid, b)]
    return HttpResponse.car (CAR.encode [acc.repo.headCommit] outBlocks) none [("Atproto-Repo-Rev", acc.repo.revStr)]

  | "com.atproto.sync.listRepos" =>
    let limit := Nat.min 1000 ((req.queryNat? "limit").getD 500)
    let cursorOpt := req.query? "cursor"
    let afterCur : List AccountRecord :=
      match cursorOpt with
      | none => st.accounts
      | some cur => (st.accounts.dropWhile (fun (a : AccountRecord) => a.did != cur)).drop 1
    let page := afterCur.take limit
    let items := page.map fun acc =>
      let base : List (String × Lean.Json) := [
        ("did", .str acc.did),
        ("head", .str acc.repo.headCommit.toString),
        ("rev", .str acc.repo.revStr),
        ("active", .bool acc.active)
      ]
      let fields := match acc.status with
        | some s => base ++ [("status", .str s)]
        | none   => base
      Lean.Json.mkObj fields
    let mut outFields : List (String × Lean.Json) := [("repos", .arr items.toArray)]
    if afterCur.length > limit then
      if let some lastAcc := page.getLast? then
        outFields := outFields ++ [("cursor", .str lastAcc.did)]
    return HttpResponse.json 200 (Lean.Json.mkObj outFields)

  | "com.atproto.sync.listReposByCollection" =>
    let some collection := req.query? "collection"
      | return HttpResponse.xrpcError 400 "InvalidRequest" "missing 'collection'"
    let limit := Nat.min 2000 ((req.queryNat? "limit").getD 500)
    let cursorOpt := req.query? "cursor"
    let pfx := collection ++ "/"
    let matching : List AccountRecord := st.accounts.filter fun a =>
      a.active && a.repo.mst.toList.any (fun (p, _) => p.startsWith pfx)
    let afterCur : List AccountRecord :=
      match cursorOpt with
      | none => matching
      | some cur => (matching.dropWhile (fun (a : AccountRecord) => a.did != cur)).drop 1
    let page := afterCur.take limit
    let items := page.map fun a => Lean.Json.mkObj [("did", .str a.did)]
    let mut outFields : List (String × Lean.Json) := [("repos", .arr items.toArray)]
    if afterCur.length > limit then
      if let some lastAcc := page.getLast? then
        outFields := outFields ++ [("cursor", .str lastAcc.did)]
    return HttpResponse.json 200 (Lean.Json.mkObj outFields)

  | "com.atproto.sync.getRepoStatus" =>
    let some did := req.query? "did"
      | return HttpResponse.xrpcError 400 "InvalidRequest" "missing 'did'"
    let some acc := st.findAccountByDid did
      | return HttpResponse.xrpcError 404 "RepoNotFound" s!"Repository '{did}' not found"
    let mut fields : List (String × Lean.Json) := [
      ("did", .str acc.did),
      ("active", .bool acc.active)
    ]
    if acc.active then
      fields := fields ++ [("rev", .str acc.repo.revStr)]
    if let some s := acc.status then
      fields := fields ++ [("status", .str s)]
    return HttpResponse.json 200 (Lean.Json.mkObj fields)

  | "com.atproto.sync.listBlobs" =>
    let some did := req.query? "did"
      | return HttpResponse.xrpcError 400 "InvalidRequest" "missing 'did'"
    let sinceOpt := req.query? "since"
    let cursorOpt := req.query? "cursor"
    let limit := Nat.min 1000 ((req.queryNat? "limit").getD 500)
    let some acc := st.findAccountByDid did
      | return HttpResponse.xrpcError 404 "RepoNotFound" s!"Repository '{did}' not found"
    if acc.status == some "takendown" then
      return HttpResponse.xrpcError 400 "RepoTakendown" "Repository has been taken down"
    if !acc.active && acc.status == some "deactivated" then
      return HttpResponse.xrpcError 400 "RepoDeactivated" "Repository is deactivated"
    let matchingCids : List String :=
      (acc.blobs.filter fun bm =>
        bm.referenced && bm.takedownRef.isNone &&
        (match sinceOpt, bm.sinceRev with
         | some sRev, some bRev => decide (sRev < bRev)
         | _, _ => true)).map (·.cid.toString)
    let afterCur :=
      match cursorOpt with
      | none => matchingCids
      | some cur => (matchingCids.dropWhile (· != cur)).drop 1
    let page := afterCur.take limit
    let mut fields : List (String × Lean.Json) := [
      ("cids", .arr (page.map Lean.Json.str).toArray)
    ]
    if afterCur.length > limit then
      if let some lastCid := page.getLast? then
        fields := fields ++ [("cursor", .str lastCid)]
    return HttpResponse.json 200 (Lean.Json.mkObj fields)

  | "com.atproto.sync.getBlob" =>
    let some did := req.query? "did"
      | return HttpResponse.xrpcError 400 "InvalidRequest" "missing 'did'"
    let some cidStr := req.query? "cid"
      | return HttpResponse.xrpcError 400 "InvalidRequest" "missing 'cid'"
    let some cid := CID.fromString cidStr
      | return HttpResponse.xrpcError 400 "InvalidRequest" "invalid 'cid'"
    let some acc := st.findAccountByDid did
      | return HttpResponse.xrpcError 404 "RepoNotFound" s!"Repository '{did}' not found"
    if acc.status == some "takendown" then
      return HttpResponse.xrpcError 400 "RepoTakendown" "Repository has been taken down"
    if !acc.active && acc.status == some "deactivated" then
      return HttpResponse.xrpcError 400 "RepoDeactivated" "Repository is deactivated"
    let bmOpt := acc.blobs.find? (·.cid == cid)
    if let some bm := bmOpt then
      if bm.takedownRef.isSome then
        return HttpResponse.xrpcError 400 "BlobTakendown" "Blob has been taken down"

    let etag := s!"\"{cid.toString}\""
    let securityHeaders : List (String × String) := [
      ("ETag", etag),
      ("Accept-Ranges", "bytes"),
      ("Cache-Control", "public, max-age=31536000, immutable"),
      ("Content-Security-Policy", "default-src 'none'; sandbox"),
      ("X-Content-Type-Options", "nosniff")
    ]
    if let some inm := req.header? "if-none-match" then
      let cleaned := inm.trimAscii.toString
      if cleaned == etag || cleaned == cid.toString || cleaned == "*" then
        return { status := 304, statusText := "Not Modified", headers := securityHeaders, body := ByteArray.empty }

    let p := blobFilePath st.config.dataDir acc.did cid
    let (ex, fszU64) ← fileSizeBytes p.toString
    if ex == 0 then
      return HttpResponse.xrpcError 404 "BlobNotFound" "Blob not found"
    let totalSize := fszU64.toNat
    let mime := (bmOpt.map (·.mimeType)).getD "application/octet-stream"

    -- Zero-copy `HEAD` response without reading blob bytes into RAM!
    if req.method == "HEAD" then
      return {
        status := 200
        statusText := "OK"
        headers := [("Content-Type", mime), ("Content-Length", toString totalSize)] ++ securityHeaders
        body := ByteArray.empty
      }

    -- Zero-copy `pread` `Range: bytes=start-end` (`206 Partial Content`) media streaming!
    if let some rangeHdr := req.header? "range" then
      match parseSingleByteRange rangeHdr totalSize with
      | none => pure ()
      | some none =>
        return {
          status := 416
          statusText := "Range Not Satisfiable"
          headers := [("Content-Range", s!"bytes */{totalSize}")] ++ securityHeaders
          body := ByteArray.empty
        }
      | some (some (lo, hi)) =>
        let sliceLen := hi - lo + 1
        if let some slice ← readBlobRangeFromDisk st.config.dataDir acc.did cid lo sliceLen then
          return HttpResponse.bytes 206 mime slice (
            [("Content-Range", s!"bytes {lo}-{hi}/{totalSize}")] ++ securityHeaders
          )

    let some bytes ← readBlobFromDisk st.config.dataDir acc.did cid
      | return HttpResponse.xrpcError 404 "BlobNotFound" "Blob not found"
    return HttpResponse.bytes 200 mime bytes securityHeaders

  | "com.atproto.sync.requestCrawl" | "com.atproto.sync.notifyOfUpdate" =>
    return HttpResponse.json 200 (Lean.Json.mkObj [])

  | "com.atproto.sync.getHostStatus" =>
    let some hostname := req.query? "hostname"
      | return HttpResponse.xrpcError 400 "InvalidRequest" "missing 'hostname'"
    let cleanHost := hostname.trimAscii.toString.toLower
    let myHost := st.config.hostname.toLower
    let pubHost := (((st.config.publicUrl.splitOn "://").getLast!).splitOn ":" |>.headD "").toLower
    if cleanHost != myHost && cleanHost != pubHost && cleanHost != "localhost" && cleanHost != "127.0.0.1" then
      return HttpResponse.xrpcError 404 "HostNotFound" s!"Host '{hostname}' is not hosted or tracked by this server"
    let lastSeq := if st.nextSeq > 0 then st.nextSeq - 1 else 0
    return HttpResponse.json 200 (Lean.Json.mkObj [
      ("hostname", .str hostname),
      ("seq", .num lastSeq),
      ("accountCount", .num st.accounts.length),
      ("status", .str "active")
    ])

  | "com.atproto.sync.listHosts" =>
    let cursorOpt := req.query? "cursor"
    if cursorOpt.isSome && cursorOpt != some "" then
      return HttpResponse.json 200 (Lean.Json.mkObj [("hosts", .arr #[])])
    let lastSeq := if st.nextSeq > 0 then st.nextSeq - 1 else 0
    let hostEntry := Lean.Json.mkObj [
      ("hostname", .str st.config.hostname),
      ("seq", .num lastSeq),
      ("accountCount", .num st.accounts.length),
      ("status", .str "active")
    ]
    return HttpResponse.json 200 (Lean.Json.mkObj [
      ("hosts", .arr #[hostEntry])
    ])

  /- ### Label Query Endpoint (`com.atproto.label.queryLabels`) -/
  | "com.atproto.label.queryLabels" =>
    let uriPatterns := (req.queryAll "uriPatterns").filter (fun s => !s.isEmpty)
    if uriPatterns.isEmpty then
      return HttpResponse.xrpcError 400 "InvalidRequest" "missing required 'uriPatterns' query parameter"
    let sources := (req.queryAll "sources").filter (fun s => !s.isEmpty)
    let limit := Nat.min 250 (Nat.max 1 ((req.queryNat? "limit").getD 50))
    let cursorOpt := req.queryNat? "cursor"
    let matchesUriPattern (targetUri : String) : Bool :=
      uriPatterns.any fun pat =>
        if pat == "*" then true
        else if pat.endsWith "*" then
          targetUri.startsWith ((pat.dropEnd 1).toString)
        else
          targetUri == pat
    let includeLocal := sources.isEmpty || sources.any (· == st.config.serviceDid)
    let mut labels : List Lean.Json := []
    if includeLocal then
      for (tdUri, _) in st.recordTakedowns.toList do
        if matchesUriPattern tdUri then
          labels := labels ++ [Lean.Json.mkObj [
            ("ver", .num 1),
            ("src", .str st.config.serviceDid),
            ("uri", .str tdUri),
            ("val", .str "!takedown"),
            ("cts", .str isoNow)
          ]]
      for acc in st.accounts do
        if acc.status == some "takendown" then
          let accUri := s!"at://{acc.did}"
          if matchesUriPattern accUri || matchesUriPattern acc.did then
            labels := labels ++ [Lean.Json.mkObj [
              ("ver", .num 1),
              ("src", .str st.config.serviceDid),
              ("uri", .str acc.did),
              ("val", .str "!takedown"),
              ("cts", .str acc.createdAt)
            ]]
    let startIdx := cursorOpt.getD 0
    let remaining := labels.drop startIdx
    let page := remaining.take limit
    let mut fields : List (String × Lean.Json) := [("labels", .arr page.toArray)]
    if remaining.length > limit then
      fields := fields ++ [("cursor", .str (toString (startIdx + limit)))]
    return HttpResponse.json 200 (Lean.Json.mkObj fields)

  /- ### Lexicon Resolution, Validation & `lexicon.garden` Browse (`com.atproto.lexicon.*`, `garden.lexicon.browse`) -/
  | "com.atproto.lexicon.resolveLexicon" =>
    return ← handleLexiconResolveXrpc stMutex req

  | "com.atproto.lexicon.validate" =>
    return ← handleLexiconValidateXrpc stMutex req

  | "garden.lexicon.browse" =>
    return ← handleGardenBrowseXrpc stMutex req

  /- ### Moderation Report Endpoint (`com.atproto.moderation.createReport`) -/
  | "com.atproto.moderation.createReport" =>
    match authRes with
    | .error fail => return authFailureToResponse fail
    | .ok ctx =>
      let j ← match req.jsonBody with
        | .ok v => pure v
        | .error e => return HttpResponse.xrpcError 400 "InvalidRequest" e
      let some reasonType := (j.getObjValAs? String "reasonType").toOption
        | return HttpResponse.xrpcError 400 "InvalidRequest" "missing 'reasonType'"
      let reason := (j.getObjValAs? String "reason").toOption.getD ""
      let subj := j.getObjValD "subject"
      let rep ← stMutex.atomically do
        let s ← get
        let r : ModerationReportRecord := {
          id := s.nextReportId
          reasonType := reasonType
          reason := reason
          subject := subj
          reportedBy := ctx.account.did
          createdAt := isoNow
        }
        let s' := { s with reports := r :: s.reports, nextReportId := s.nextReportId + 1 }
        set s'
        saveServerMeta s'
        return r
      return HttpResponse.json 200 (Lean.Json.mkObj [
        ("id", .num rep.id),
        ("reasonType", .str rep.reasonType),
        ("reason", .str rep.reason),
        ("subject", rep.subject),
        ("reportedBy", .str rep.reportedBy),
        ("createdAt", .str rep.createdAt)
      ])

  /- ### Native Bluesky Actor Preferences (`app.bsky.actor.getPreferences` / `putPreferences`) -/
  | "app.bsky.actor.getPreferences" =>
    match authRes with
    | .error fail => return authFailureToResponse fail
    | .ok ctx =>
      if ctx.isOAuth && !authAllowsRpcMethod (lookupKnownLexiconPure st) ctx nsid then
        return HttpResponse.xrpcError 403 "Forbidden" "OAuth token scope does not permit app.bsky.actor.getPreferences"
      return HttpResponse.json 200 (Lean.Json.mkObj [
        ("preferences", ctx.account.preferences)
      ])

  | "app.bsky.actor.putPreferences" =>
    match authRes with
    | .error fail => return authFailureToResponse fail
    | .ok ctx =>
      if ctx.isOAuth && !authAllowsRpcMethod (lookupKnownLexiconPure st) ctx nsid then
        return HttpResponse.xrpcError 403 "Forbidden" "OAuth token scope does not permit app.bsky.actor.putPreferences"
      let j ← match req.jsonBody with
        | .ok v => pure v
        | .error e => return HttpResponse.xrpcError 400 "InvalidRequest" e
      let prefs := j.getObjValD "preferences"
      stMutex.atomically do
        let s ← get
        if let some acc := s.findAccountByDid ctx.account.did then
          let updatedAcc := { acc with preferences := prefs }
          let s' := s.upsertAccount updatedAcc
          set s'
          saveAccountShard s'.config.dataDir updatedAcc
      return HttpResponse.json 200 (Lean.Json.mkObj [])

  /- ### Automatic Downstream AppView / Chat / Video / Ozone Service Proxying -/
  | otherNsid =>
    if otherNsid.startsWith "app.bsky.video." then
      match authRes with
      | .error .missing =>
        return ← proxyXrpcToService stMutex req otherNsid "did:web:video.bsky.app" "bsky_video" none nowSec
      | .error fail =>
        return authFailureToResponse fail
      | .ok authCtx =>
        if authCtx.isOAuth && !authAllowsRpcMethod (lookupKnownLexiconPure st) authCtx otherNsid then
          return HttpResponse.xrpcError 403 "Forbidden" s!"OAuth token scope does not permit '{otherNsid}'"
        return ← proxyXrpcToService stMutex req otherNsid "did:web:video.bsky.app" "bsky_video" (some authCtx) nowSec
    else if otherNsid.startsWith "app.bsky." then
      match authRes with
      | .error .missing =>
        return ← proxyXrpcToService stMutex req otherNsid st.config.appViewDid "bsky_appview" none nowSec
      | .error fail =>
        return authFailureToResponse fail
      | .ok authCtx =>
        if authCtx.isOAuth && !authAllowsRpcMethod (lookupKnownLexiconPure st) authCtx otherNsid then
          return HttpResponse.xrpcError 403 "Forbidden" s!"OAuth token scope does not permit '{otherNsid}'"
        return ← proxyXrpcToService stMutex req otherNsid st.config.appViewDid "bsky_appview" (some authCtx) nowSec
    else if otherNsid.startsWith "chat.bsky." then
      match authRes with
      | .error fail => return authFailureToResponse fail
      | .ok authCtx =>
        if authCtx.isOAuth && !authAllowsRpcMethod (lookupKnownLexiconPure st) authCtx otherNsid then
          return HttpResponse.xrpcError 403 "Forbidden" "OAuth token lacks 'transition:chat.bsky' scope"
        return ← proxyXrpcToService stMutex req otherNsid "did:web:api.bsky.chat" "bsky_chat" (some authCtx) nowSec
    else if otherNsid.startsWith "tools.ozone." then
      match authRes with
      | .error fail => return authFailureToResponse fail
      | .ok authCtx =>
        return ← proxyXrpcToService stMutex req otherNsid st.config.modServiceDid "atproto_labeler" (some authCtx) nowSec
    else
      return HttpResponse.xrpcError 501 "MethodNotImplemented" s!"XRPC method '{otherNsid}' is not implemented on this PDS"

end LeanPDS.Server
