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
import LeanPDS.Storage.Engine
import LeanPDS.Server.Auth
import LeanPDS.Server.Identity
import LeanPDS.Server.Proxy

namespace LeanPDS.Server

open LeanPDS.Net
open LeanPDS.Crypto
open LeanPDS.ATProto
open LeanPDS.Storage

/-! ## Internal Helpers for Account Lookup, Block Retrieval & Firehose Persistence -/

private def emitFirehoseFrame (stMutex : Std.Mutex PdsState) (frameBuilder : Nat → ByteArray) : IO Nat := do
  stMutex.atomically do
    let st ← get
    let seq := st.nextSeq
    let frame := frameBuilder seq
    set { st with nextSeq := seq + 1, firehoseLog := st.firehoseLog.push (seq, frame) }
    appendFirehoseWal st.config.dataDir seq frame
    return seq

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

/-! ## Programmatic Account & Invite Creation (Shared by XRPC and CLI) -/

def createHostedAccount
    (stMutex : Std.Mutex PdsState)
    (handle : String)
    (email : String)
    (password : String)
    (requestedDid : Option String := none)
    (inviteCode : Option String := none)
    (curve : Curve := .secp256k1)
    (bypassInvite : Bool := false) :
    IO (Except (Nat × String × String) (AccountRecord × String × String)) := do
  let handleNorm := handle.trimAscii.toString.toLower
  if !Syntax.isValidHandle handleNorm then
    return .error (400, "InvalidHandle", s!"Handle '{handleNorm}' is not valid ATProto syntax")
  if password.length < 4 then
    return .error (400, "InvalidPassword", "Password must be at least 4 characters")

  let (nowUs, isoNow) ← nowIso8601
  let nowSec := (nowUs / 1000000).toNat

  let sigKey ← generateKeyPair curve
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
      let genesis := createPlcGenesisOp rotKey sigKey handleNorm cfg.publicUrl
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
    if !email.isEmpty && (st.accounts.any (fun a => a.email.toLower == email.toLower)) then
      return Except.error (400, "InvalidRequest", "Email is already registered")
    if st.findAccountByDid did |>.isSome then
      return Except.error (400, "InvalidRequest", s!"DID '{did}' is already hosted on this PDS")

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

    let acc : AccountRecord := {
      did := did
      handle := handleNorm
      email := email
      emailConfirmed := true
      passwordSaltHex := saltHex
      passwordHashHex := hashHex
      signingKey := sigKey
      rotationKey := rotKey
      didDoc := didDoc
      plcLastOpCid := plcOpOpt.map (·.opCid)
      plcOps := match plcOpOpt with | some op => [op.json] | none => []
      active := true
      status := none
      createdAt := isoNow
      repo := repoSt
      preferences := .arr #[]
      appPasswords := []
      blobs := []
    }

    let st1 : PdsState := {
      st with
      nextSeq := seqCommit + 1
      accounts := st.accounts ++ [acc]
      invites := updatedInvites
      sessions := initSess :: st.sessions
      firehoseLog := ((st.firehoseLog.push (seqId, idFrame)).push (seqAcc, accFrame)).push (seqCommit, commitFrame)
    }
    set st1
    for (sq, fr) in [(seqId, idFrame), (seqAcc, accFrame), (seqCommit, commitFrame)] do
      appendFirehoseWal st1.config.dataDir sq fr
    saveStateSnapshot st1
    return Except.ok acc

  match checkAndInsert with
  | .error err => return .error err
  | .ok acc =>
    notifyRelayCrawl cfg
    return .ok (acc, accessJwt, refreshJwt)

/-! ## WebSocket `com.atproto.sync.subscribeRepos` Live Firehose Handler -/

def handleSubscribeReposWs (stMutex : Std.Mutex PdsState) (fd : UInt32) (req : HttpRequest) : IO Unit := do
  let some secKey := req.webSocketKey? | return
  let cursorOpt := req.queryNat? "cursor"
  let ua := (req.header? "user-agent").getD "unknown"
  let cfIp := (req.header? "cf-connecting-ip").getD req.peerIp
  IO.println s!"[leanpds] WS subscribeRepos connected (peer={cfIp}, cursor={repr cursorOpt}, ua={ua})"
  sendWebSocketUpgrade fd secKey
  let (curNextSeq, logSnap) ← stMutex.atomically do
    let st ← get
    return (st.nextSeq, st.firehoseLog)

  if let some cur := cursorOpt then
    if cur >= curNextSeq then
      let errFrame := encodeErrorFirehoseFrame "FutureCursor" "Requested cursor is in the future"
      let _ ← (sendWsBinaryFrame fd errFrame).toBaseIO
      let _ ← (tcpSendAll fd (encodeWsFrame 0x08 ByteArray.empty)).toBaseIO
      return
    if h : logSnap.size > 0 then
      let oldestSeq := (logSnap[0]).1
      if oldestSeq > 1 && cur + 1 < oldestSeq then
        let infoFrame := encodeInfoFirehoseFrame "OutdatedCursor" (some "Requested cursor is older than earliest retained event")
        let _ ← (sendWsBinaryFrame fd infoFrame).toBaseIO

  let mut lastSentSeq : Nat :=
    match cursorOpt with
    | some c => c
    | none => if curNextSeq > 0 then curNextSeq - 1 else 0

  -- Replay any historical buffered events with `seq > lastSentSeq`
  for (sq, frame) in logSnap do
    if sq > lastSentSeq then
      match ← (sendWsBinaryFrame fd frame).toBaseIO with
      | .error _ => return
      | .ok _ => lastSentSeq := sq

  -- Live streaming loop
  let mut alive := true
  while alive do
    let pending : Array (Nat × ByteArray) ← stMutex.atomically do
      let st ← get
      return st.firehoseLog.filter (fun (sq, _) => sq > lastSentSeq)
    for (sq, frame) in pending do
      match ← (sendWsBinaryFrame fd frame).toBaseIO with
      | .error _ =>
        alive := false
        break
      | .ok _ =>
        lastSentSeq := sq
    if alive then
      match ← (pumpWsControl fd 120).toBaseIO with
      | .error _ => alive := false
      | .ok okFlag => alive := okFlag

/-! ## Atomic Write Execution Helper (`createRecord`, `putRecord`, `deleteRecord`, `applyWrites`) -/

private inductive PendingRepoWriteOp where
  | create (collection : String) (rkeyOpt : Option String) (val : CborVal)
  | put    (collection : String) (rkey : String) (val : CborVal) (swapRecord : Option (Option String))
  | update (collection : String) (rkey : String) (val : CborVal)
  | delete (collection : String) (rkey : String) (swapRecord : Option String) (ignoreMissing : Bool)

private def executeRepoWrites
    (stMutex : Std.Mutex PdsState)
    (did : String)
    (pendingOps : List PendingRepoWriteOp)
    (swapCommit : Option CID := none) :
    IO (Except (Nat × String × String) (Option (PureRepoState × FirehoseCommitEvent × List (CID × String)))) := do
  let res ← stMutex.atomically do
    let (nowUs, isoNow) ← nowIso8601
    let st ← get
    let some acc := st.findAccountByDid did
      | return Except.error (404, "RepoNotFound", s!"Repository '{did}' not found")
    if let some expectedCommit := swapCommit then
      if acc.repo.headCommit != expectedCommit then
        return Except.error (400, "InvalidSwap", "Repository head commit did not match swapCommit")

    let mut revClk := acc.repo.revClock
    let mut ops : List RepoWriteOp := []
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
        let resolved := if existingCid.isSome then RepoWriteOp.update path val else RepoWriteOp.create path val
        ops := ops ++ [resolved]
      | .update col rk val =>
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
    | .ok (newRepo, commitEv) =>
      -- Mark referenced blobs on this account
      let updatedBlobs := acc.blobs.map fun bm =>
        if commitEv.blobs.any (· == bm.cid) then { bm with referenced := true } else bm
      let updatedAcc : AccountRecord := {
        acc with
        repo := newRepo
        blobs := updatedBlobs
      }
      let frame := commitEv.encodeFrame
      let st' : PdsState := {
        (st.updateAccount updatedAcc) with
        nextSeq := commitEv.seq + 1
        firehoseLog := st.firehoseLog.push (commitEv.seq, frame)
      }
      set st'
      appendFirehoseWal st'.config.dataDir commitEv.seq frame
      saveStateSnapshot st'
      let opResults : List (CID × String) :=
        commitEv.ops.filterMap fun fop =>
          match fop.cid with
          | some c => some (c, fop.path)
          | none => none
      return Except.ok (some (st'.config, newRepo, commitEv, opResults))

  match res with
  | .error err => return .error err
  | .ok none => return .ok none
  | .ok (some (cfg, newRepo, commitEv, opResults)) =>
    notifyRelayCrawl cfg
    return .ok (some (newRepo, commitEv, opResults))

/-! ## Complete XRPC Endpoint Router (`/xrpc/<nsid>`) -/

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
          isOAuth := false
          scope := "com.atproto.serviceAuth"
        }
      | none =>
        return .error (.remoteServiceAuth iss)

def handleXrpcRequest (stMutex : Std.Mutex PdsState) (req : HttpRequest) (nsid : String) : IO HttpResponse := do
  let (nowUs, isoNow) ← nowIso8601
  let nowSec := (nowUs / 1000000).toNat
  let st ← stMutex.atomically get

  -- Check optional authentication upfront (local HS256 Bearer, OAuth 2.1 DPoP, or federated ES256/ES256K Service-Auth!)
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
      else
        pure (authenticateRequest st req nowSec)
    | none =>
      pure (authenticateRequest st req nowSec)

  -- If client explicitly requested `atproto-proxy: <did>#<serviceId>`, authenticate and proxy!
  if let some proxyHdr := req.header? "atproto-proxy" then
    match parseAtprotoProxyHeader proxyHdr with
    | none =>
      return HttpResponse.xrpcError 400 "InvalidRequest" s!"Malformed atproto-proxy header '{proxyHdr}'"
    | some (targetDid, svcId) =>
      -- Local preferences MUST still be served by PDS if not targeting external labeler/chat
      if nsid != "app.bsky.actor.getPreferences" && nsid != "app.bsky.actor.putPreferences" then
        match authRes with
        | .error .missing | .error (.remoteServiceAuth _) =>
          return ← proxyXrpcToService stMutex req nsid targetDid svcId none nowSec
        | .error fail =>
          return authFailureToResponse fail
        | .ok authCtx =>
          return ← proxyXrpcToService stMutex req nsid targetDid svcId (some authCtx) nowSec

  -- RFC 6750 / RFC 9449 / ATProto XRPC: never silently ignore a supplied but invalid/expired
  -- Authorization / DPoP credential on public XRPC endpoints.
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
    return HttpResponse.json 200 (Lean.Json.mkObj [
      ("version", .str "leanpds-0.1.0-verified")
    ])

  | "com.atproto.server.describeServer" =>
    return HttpResponse.json 200 (Lean.Json.mkObj [
      ("did", .str st.config.serviceDid),
      ("availableUserDomains", .arr (st.config.availableDomains.map Lean.Json.str).toArray),
      ("inviteCodeRequired", .bool st.config.inviteRequired),
      ("phoneVerificationRequired", .bool false),
      ("links", Lean.Json.mkObj [
        ("privacyPolicy", .str s!"{st.config.publicUrl}/privacy"),
        ("termsOfService", .str s!"{st.config.publicUrl}/tos")
      ])
    ])

  /- ### Account & Session Management (`com.atproto.server.*`) -/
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
    let invCode := (j.getObjValAs? String "inviteCode").toOption
    let crv : Curve :=
      if (j.getObjValAs? String "keyType").toOption == some "p256" then .p256 else .secp256k1
    match ← createHostedAccount stMutex handle email password reqDid invCode crv false with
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
    let some acc := st.findAccountByIdentifier ident
      | return HttpResponse.xrpcError 401 "AuthenticationRequired" "Invalid identifier or password"
    let some (isAppPass, appPassName, priv) := verifyAccountLogin acc password
      | return HttpResponse.xrpcError 401 "AuthenticationRequired" "Invalid identifier or password"
    if acc.status == some "takendown" then
      return HttpResponse.xrpcError 401 "AccountTakedown" "Account has been taken down"
    let (accessJwt, refreshJwt, sess) ← mintLegacySessionRecord st.jwtSecret acc.did nowSec isAppPass appPassName priv
    stMutex.atomically do
      modify fun s => { s with sessions := sess :: s.sessions }
    let mut fields : List (String × Lean.Json) := [
      ("handle", .str acc.handle),
      ("did", .str acc.did),
      ("didDoc", acc.didDoc),
      ("email", .str acc.email),
      ("emailConfirmed", .bool acc.emailConfirmed),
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
      let oldSess := st.sessions.find? (fun s => s.refreshJti == rJti)
      let isApp := (oldSess.map (·.isAppPassword)).getD false
      let apName := oldSess.bind (·.appPassName)
      let (accessJwt, refreshJwt, newSess) ← mintLegacySessionRecord st.jwtSecret acc.did nowSec isApp apName true
      let rotatedOk ← stMutex.atomically do
        let s ← get
        if s.sessions.any (fun sr => sr.refreshJti == rJti && sr.revoked) then
          return false
        let revokedList := s.sessions.map fun sr =>
          if sr.refreshJti == rJti then { sr with revoked := true } else sr
        set { s with sessions := newSess :: revokedList }
        return true
      if !rotatedOk then
        return HttpResponse.xrpcError 400 "ExpiredToken" "Refresh token has already been rotated or revoked"
      return HttpResponse.json 200 (Lean.Json.mkObj [
        ("handle", .str acc.handle),
        ("did", .str acc.did),
        ("didDoc", acc.didDoc),
        ("active", .bool acc.active),
        ("accessJwt", .str accessJwt),
        ("refreshJwt", .str refreshJwt)
      ])

  | "com.atproto.server.getSession" =>
    match authRes with
    | .error fail => return authFailureToResponse fail
    | .ok ctx =>
      let acc := ctx.account
      let mut fields : List (String × Lean.Json) := [
        ("handle", .str acc.handle),
        ("did", .str acc.did),
        ("didDoc", acc.didDoc),
        ("email", .str acc.email),
        ("emailConfirmed", .bool acc.emailConfirmed),
        ("active", .bool acc.active)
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
            modify fun s => {
              s with
              sessions := s.sessions.map fun sr =>
                if sr.accessJti == jti || sr.refreshJti == jti then { sr with revoked := true } else sr
            }
    return HttpResponse.bytes 200 "application/json" ByteArray.empty

  | "com.atproto.server.getServiceAuth" =>
    match authRes with
    | .error fail => return authFailureToResponse fail
    | .ok ctx =>
      let some aud := req.query? "aud"
        | return HttpResponse.xrpcError 400 "InvalidRequest" "missing 'aud' query parameter"
      let lxm := req.query? "lxm"
      let ttl : Nat :=
        match req.queryNat? "exp" with
        | some expSec => if expSec > nowSec then Nat.min 3600 (expSec - nowSec) else 60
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
          let s' := s.updateAccount { acc with appPasswords := recEntry :: filtered }
          set s'
          saveStateSnapshot s'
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
          let s' := s.updateAccount { acc with appPasswords := acc.appPasswords.filter (·.name != name) }
          set s'
          saveStateSnapshot s'
      return HttpResponse.json 200 (Lean.Json.mkObj [])

  | "com.atproto.server.createInviteCode" =>
    let isAdmin := isAdminRequest st req
    let creator ←
      if isAdmin then pure "admin"
      else
        match authRes with
        | .ok ctx => pure ctx.account.did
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
      modify fun s => { s with invites := inv :: s.invites }
      saveStateSnapshot (← get)
    return HttpResponse.json 200 (Lean.Json.mkObj [("code", .str code)])

  | "com.atproto.server.createInviteCodes" =>
    if !isAdminRequest st req then
      return HttpResponse.xrpcError 401 "AuthMissing" "Admin Basic authentication required"
    let j := (req.jsonBody).toOption.getD (Lean.Json.mkObj [])
    let codeCount := (j.getObjValAs? Nat "codeCount").toOption.getD 1
    let useCount := (j.getObjValAs? Nat "useCount").toOption.getD 1
    let mut createdCodes : List String := []
    let mut newInvites : List InviteCodeRecord := []
    for _ in [0:codeCount] do
      let suffix ← generateFormattedCode 2 5
      let code := s!"{st.config.hostname}-{suffix}"
      createdCodes := createdCodes ++ [code]
      newInvites := newInvites ++ [{
        code := code
        availableUses := useCount
        uses := []
        createdBy := "admin"
        createdAt := isoNow
      }]
    stMutex.atomically do
      modify fun s => { s with invites := newInvites ++ s.invites }
      saveStateSnapshot (← get)
    return HttpResponse.json 200 (Lean.Json.mkObj [
      ("codes", .arr #[
        Lean.Json.mkObj [
          ("account", .str "admin"),
          ("codes", .arr (createdCodes.map Lean.Json.str).toArray)
        ]
      ])
    ])

  | "com.atproto.server.getAccountInviteCodes" =>
    match authRes with
    | .error fail => return authFailureToResponse fail
    | .ok ctx =>
      let mine := st.invites.filter (fun iv => iv.createdBy == ctx.account.did)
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
      let blobCount := acc.blobs.length
      let refBlobs := (acc.blobs.filter (·.referenced)).length
      return HttpResponse.json 200 (Lean.Json.mkObj [
        ("activated", .bool acc.active),
        ("validDid", .bool true),
        ("repoCommit", .str acc.repo.headCommit.toString),
        ("repoRev", .str acc.repo.revStr),
        ("repoBlocks", .num acc.repo.blocks.length),
        ("indexedRecords", .num recCount),
        ("privateStateValues", .num 1),
        ("expectedBlobs", .num refBlobs),
        ("importedBlobs", .num blobCount)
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
          let updated := { acc with active := true, status := none }
          let s' := {
            (s.updateAccount updated) with
            nextSeq := sq + 1
            firehoseLog := s.firehoseLog.push (sq, frame)
          }
          set s'
          appendFirehoseWal s'.config.dataDir sq frame
          saveStateSnapshot s'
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
          let updated := { acc with active := false, status := some "deactivated" }
          let s' := {
            (s.updateAccount updated) with
            nextSeq := sq + 1
            firehoseLog := s.firehoseLog.push (sq, frame)
          }
          set s'
          appendFirehoseWal s'.config.dataDir sq frame
          saveStateSnapshot s'
      return HttpResponse.json 200 (Lean.Json.mkObj [])

  | "com.atproto.server.updateEmail" =>
    match authRes with
    | .error fail => return authFailureToResponse fail
    | .ok ctx =>
      let j ← match req.jsonBody with
        | .ok v => pure v
        | .error e => return HttpResponse.xrpcError 400 "InvalidRequest" e
      let some newEmail := (j.getObjValAs? String "email").toOption
        | return HttpResponse.xrpcError 400 "InvalidRequest" "missing 'email'"
      stMutex.atomically do
        let s ← get
        if let some acc := s.findAccountByDid ctx.account.did then
          let s' := s.updateAccount { acc with email := newEmail }
          set s'
          saveStateSnapshot s'
      return HttpResponse.json 200 (Lean.Json.mkObj [])

  | "com.atproto.server.reserveSigningKey" =>
    let kp ← generateKeyPair .secp256k1
    return HttpResponse.json 200 (Lean.Json.mkObj [
      ("signingKey", .str kp.pubKey.toDidKey)
    ])

  /- ### Identity Endpoints (`com.atproto.identity.*`) -/
  | "com.atproto.identity.resolveHandle" =>
    let some handle := req.query? "handle"
      | return HttpResponse.xrpcError 400 "InvalidRequest" "missing 'handle' parameter"
    match ← resolveHandleToDid stMutex handle with
    | some did => return HttpResponse.json 200 (Lean.Json.mkObj [("did", .str did)])
    | none => return HttpResponse.xrpcError 400 "UnableToResolveHandle" s!"Unable to resolve handle '{handle}'"

  | "com.atproto.identity.updateHandle" =>
    match authRes with
    | .error fail => return authFailureToResponse fail
    | .ok ctx =>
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
      let acc := ctx.account
      let newDoc := buildDidDocument acc.did newHandle st.config.publicUrl acc.signingKey.pubKey
      let mut newPlcCid := acc.plcLastOpCid
      let mut newPlcOps := acc.plcOps
      if let some prevOpCid := acc.plcLastOpCid then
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
          let updatedAcc := { liveAcc with handle := newHandle, didDoc := newDoc, plcLastOpCid := newPlcCid, plcOps := newPlcOps }
          let s' := {
            (s.updateAccount updatedAcc) with
            nextSeq := sq + 1
            firehoseLog := s.firehoseLog.push (sq, frame)
          }
          set s'
          appendFirehoseWal s'.config.dataDir sq frame
          saveStateSnapshot s'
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

  /- ### Repository Endpoints (`com.atproto.repo.*`) -/
  | "com.atproto.repo.describeRepo" =>
    let some repoParam := req.query? "repo"
      | return HttpResponse.xrpcError 400 "InvalidRequest" "missing 'repo' parameter"
    match st.findAccountByIdentifier repoParam with
    | none =>
      -- Proxy non-hosted repo description to AppView
      return ← proxyXrpcToService stMutex req nsid st.config.appViewDid "bsky_appview" authRes.toOption nowSec
    | some acc =>
      let collections := (acc.repo.mst.toList.filterMap fun (path, _) =>
        (path.splitOn "/").head?).eraseDups
      return HttpResponse.json 200 (Lean.Json.mkObj [
        ("handle", .str acc.handle),
        ("did", .str acc.did),
        ("didDoc", acc.didDoc),
        ("collections", .arr (collections.map Lean.Json.str).toArray),
        ("handleIsCorrect", .bool true)
      ])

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
      let swapCommit := ((j.getObjValAs? String "swapCommit").toOption).bind CID.fromString
      let recJson := ensureRecordType collection (j.getObjValD "record")
      let recCbor ← match CborVal.fromJson recJson with
        | .ok cv => pure cv
        | .error e => return HttpResponse.xrpcError 400 "InvalidRequest" e
      match ← executeRepoWrites stMutex targetAcc.did [.create collection rkeyOpt recCbor] swapCommit with
      | .error (code, errName, msg) => return HttpResponse.xrpcError code errName msg
      | .ok none => return HttpResponse.xrpcError 500 "InternalServerError" "Empty createRecord result"
      | .ok (some (newRepo, _, results)) =>
        let (recCid, actualPath) :=
          results.head?.getD (CID.forDagCbor (DagCbor.encode recCbor), s!"{collection}/{rkeyOpt.getD "self"}")
        let uri := s!"at://{targetAcc.did}/{actualPath}"
        return HttpResponse.json 200 (Lean.Json.mkObj [
          ("uri", .str uri),
          ("cid", .str recCid.toString),
          ("commit", Lean.Json.mkObj [
            ("cid", .str newRepo.headCommit.toString),
            ("rev", .str newRepo.revStr)
          ]),
          ("validationStatus", .str "valid")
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
      let swapRecOpt : Option (Option String) :=
        match j.getObjVal? "swapRecord" with
        | .ok .null => some none
        | .ok (.str wantStr) => some (some wantStr)
        | _ => none
      let swapCommit := ((j.getObjValAs? String "swapCommit").toOption).bind CID.fromString
      let recJson := ensureRecordType collection (j.getObjValD "record")
      let recCbor ← match CborVal.fromJson recJson with
        | .ok cv => pure cv
        | .error e => return HttpResponse.xrpcError 400 "InvalidRequest" e
      match ← executeRepoWrites stMutex targetAcc.did [.put collection rkey recCbor swapRecOpt] swapCommit with
      | .error (code, errName, msg) => return HttpResponse.xrpcError code errName msg
      | .ok none => return HttpResponse.xrpcError 500 "InternalServerError" "Empty putRecord result"
      | .ok (some (newRepo, _, results)) =>
        let recCid := (results.head?.map (·.1)).getD (CID.forDagCbor (DagCbor.encode recCbor))
        return HttpResponse.json 200 (Lean.Json.mkObj [
          ("uri", .str s!"at://{targetAcc.did}/{path}"),
          ("cid", .str recCid.toString),
          ("commit", Lean.Json.mkObj [
            ("cid", .str newRepo.headCommit.toString),
            ("rev", .str newRepo.revStr)
          ]),
          ("validationStatus", .str "valid")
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
      let swapRecOpt := (j.getObjValAs? String "swapRecord").toOption
      let swapCommit := ((j.getObjValAs? String "swapCommit").toOption).bind CID.fromString
      match ← executeRepoWrites stMutex targetAcc.did [.delete collection rkey swapRecOpt true] swapCommit with
      | .error (code, errName, msg) => return HttpResponse.xrpcError code errName msg
      | .ok none => return HttpResponse.json 200 (Lean.Json.mkObj [])
      | .ok (some (newRepo, _, _)) =>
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
      let swapCommit := ((j.getObjValAs? String "swapCommit").toOption).bind CID.fromString
      let mut ops : List PendingRepoWriteOp := []
      for item in writesArr do
        let wType := (item.getObjValAs? String "$type").toOption.getD ""
        let some col := (item.getObjValAs? String "collection").toOption
          | return HttpResponse.xrpcError 400 "InvalidRequest" "write item missing 'collection'"
        if !Syntax.isValidNsid col then
          return HttpResponse.xrpcError 400 "InvalidRequest" s!"Invalid collection '{col}'"
        if wType.endsWith "#create" || wType == "create" then
          let rkOpt := (item.getObjValAs? String "rkey").toOption
          let cv ← match CborVal.fromJson (ensureRecordType col (item.getObjValD "value")) with
            | .ok v => pure v
            | .error e => return HttpResponse.xrpcError 400 "InvalidRequest" e
          ops := ops ++ [.create col rkOpt cv]
        else if wType.endsWith "#update" || wType == "update" then
          let some rk := (item.getObjValAs? String "rkey").toOption
            | return HttpResponse.xrpcError 400 "InvalidRequest" "update item missing 'rkey'"
          let cv ← match CborVal.fromJson (ensureRecordType col (item.getObjValD "value")) with
            | .ok v => pure v
            | .error e => return HttpResponse.xrpcError 400 "InvalidRequest" e
          ops := ops ++ [.update col rk cv]
        else if wType.endsWith "#delete" || wType == "delete" then
          let some rk := (item.getObjValAs? String "rkey").toOption
            | return HttpResponse.xrpcError 400 "InvalidRequest" "delete item missing 'rkey'"
          ops := ops ++ [.delete col rk none false]
        else
          return HttpResponse.xrpcError 400 "InvalidRequest" s!"Unsupported applyWrites $type '{wType}'"

      match ← executeRepoWrites stMutex targetAcc.did ops swapCommit with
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
        let resItems : List Lean.Json := commitEv.ops.map fun fop =>
          if fop.action == "create" then
            Lean.Json.mkObj [
              ("$type", .str "com.atproto.repo.applyWrites#createResult"),
              ("uri", .str s!"at://{targetAcc.did}/{fop.path}"),
              ("cid", .str ((fop.cid.map (·.toString)).getD "")),
              ("validationStatus", .str "valid")
            ]
          else if fop.action == "update" then
            Lean.Json.mkObj [
              ("$type", .str "com.atproto.repo.applyWrites#updateResult"),
              ("uri", .str s!"at://{targetAcc.did}/{fop.path}"),
              ("cid", .str ((fop.cid.map (·.toString)).getD "")),
              ("validationStatus", .str "valid")
            ]
          else
            Lean.Json.mkObj [
              ("$type", .str "com.atproto.repo.applyWrites#deleteResult")
            ]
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
      let path := s!"{collection}/{rkey}"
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
          ("uri", .str s!"at://{acc.did}/{path}"),
          ("cid", .str recCid.toString),
          ("value", cv.toJson)
        ])

  | "com.atproto.repo.listRecords" =>
    let some repoParam := req.query? "repo"
      | return HttpResponse.xrpcError 400 "InvalidRequest" "missing 'repo'"
    let some collection := req.query? "collection"
      | return HttpResponse.xrpcError 400 "InvalidRequest" "missing 'collection'"
    match st.findAccountByIdentifier repoParam with
    | none =>
      return ← proxyXrpcToService stMutex req nsid st.config.appViewDid "bsky_appview" authRes.toOption nowSec
    | some acc =>
      let limit := Nat.min 100 ((req.queryNat? "limit").getD 50)
      let reverse := (req.query? "reverse") == some "true"
      let cursor := req.query? "cursor"
      let prefixStr := collection ++ "/"
      let matching := acc.repo.mst.toList.filter (fun (p, _) => p.startsWith prefixStr)
      -- ATProto listRecords defaults to reverse-chronological (descending rkey) unless reverse=true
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
      return HttpResponse.json 200 (Lean.Json.mkObj fields)

  | "com.atproto.repo.uploadBlob" =>
    match authRes with
    | .error fail => return authFailureToResponse fail
    | .ok ctx =>
      let mime := (req.header? "content-type").getD "application/octet-stream"
      let blobCid := CID.forRawBlob req.body
      saveBlobToDisk st.config.dataDir ctx.account.did blobCid req.body
      let metaEntry : BlobMeta := {
        cid := blobCid
        mimeType := mime
        size := req.body.size
        uploadedAt := isoNow
        referenced := false
      }
      stMutex.atomically do
        let s ← get
        if let some acc := s.findAccountByDid ctx.account.did then
          let hasAlready := acc.blobs.any (fun b => b.cid == blobCid)
          let blobs' := if hasAlready then acc.blobs else metaEntry :: acc.blobs
          let s' := s.updateAccount { acc with blobs := blobs' }
          set s'
          saveStateSnapshot s'
      return HttpResponse.json 200 (Lean.Json.mkObj [
        ("blob", Lean.Json.mkObj [
          ("$type", .str "blob"),
          ("ref", Lean.Json.mkObj [("$link", .str blobCid.toString)]),
          ("mimeType", .str mime),
          ("size", .num req.body.size)
        ])
      ])

  | "com.atproto.repo.listMissingBlobs" =>
    match authRes with
    | .error fail => return authFailureToResponse fail
    | .ok _ =>
      return HttpResponse.json 200 (Lean.Json.mkObj [("blobs", .arr #[])])

  | "com.atproto.repo.importRepo" =>
    match authRes with
    | .error fail => return authFailureToResponse fail
    | .ok ctx =>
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

      stMutex.atomically do
        let s ← get
        if let some acc := s.findAccountByDid ctx.account.did then
          let (newRevNat, newClk) := acc.repo.revClock.step nowUs.toNat
          let newRevStr := encodeTidNat newRevNat
          let (mstRoot, mstBlks) := importedMst.serialize
          let (_, newHeadCid, newHeadBytes) := signRepoCommit acc.signingKey acc.did mstRoot newRevStr none
          let mergedBlocks := insertBlocks (insertBlocks acc.repo.blocks carBlocks) ((newHeadCid, newHeadBytes) :: mstBlks)
          let sq := s.nextSeq
          let syncFrame := encodeSyncFirehoseFrame sq acc.did newHeadCid newHeadBytes newRevStr isoNow
          let newRepo : PureRepoState := {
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
          let s' := {
            (s.updateAccount { acc with repo := newRepo }) with
            nextSeq := sq + 1
            firehoseLog := s.firehoseLog.push (sq, syncFrame)
          }
          set s'
          appendFirehoseWal s'.config.dataDir sq syncFrame
          saveStateSnapshot s'
      notifyRelayCrawl st.config
      return HttpResponse.json 200 (Lean.Json.mkObj [])

  /- ### Sync Endpoints (`com.atproto.sync.*`) -/
  | "com.atproto.sync.getRepo" =>
    let some did := req.query? "did"
      | return HttpResponse.xrpcError 400 "InvalidRequest" "missing 'did'"
    let some acc := st.findAccountByDid did
      | return HttpResponse.xrpcError 404 "RepoNotFound" s!"Repository '{did}' not found"
    let headCid := acc.repo.headCommit
    let some headBytes ← findBlockBytes st.config.dataDir acc headCid
      | return HttpResponse.xrpcError 500 "InternalServerError" "Head commit block missing"
    let (_, mstBlocks) := acc.repo.mst.serialize
    let mut recBlocks : List (CID × ByteArray) := []
    for (_, rCid) in acc.repo.mst.toList do
      if !recBlocks.any (fun (c, _) => c == rCid) then
        if let some rb ← findBlockBytes st.config.dataDir acc rCid then
          recBlocks := recBlocks ++ [(rCid, rb)]
    let allCarBlocks := (headCid, headBytes) :: (mstBlocks ++ recBlocks)
    let carBytes := CAR.encode [headCid] allCarBlocks
    return HttpResponse.car carBytes (some "repo.car")

  | "com.atproto.sync.getLatestCommit" =>
    let some did := req.query? "did"
      | return HttpResponse.xrpcError 400 "InvalidRequest" "missing 'did'"
    let some acc := st.findAccountByDid did
      | return HttpResponse.xrpcError 404 "RepoNotFound" s!"Repository '{did}' not found"
    return HttpResponse.json 200 (Lean.Json.mkObj [
      ("cid", .str acc.repo.headCommit.toString),
      ("rev", .str acc.repo.revStr)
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
    let headCid := acc.repo.headCommit
    let some headBytes ← findBlockBytes st.config.dataDir acc headCid
      | return HttpResponse.xrpcError 500 "InternalServerError" "Head commit block missing"
    let path := s!"{collection}/{rkey}"
    let (_, proofMstBlocks) := acc.repo.mst.merkleProofForKey path
    let mut blocks := (headCid, headBytes) :: proofMstBlocks
    if let some recCid := acc.repo.mst.get path then
      if let some recBytes ← findBlockBytes st.config.dataDir acc recCid then
        blocks := blocks ++ [(recCid, recBytes)]
    return HttpResponse.car (CAR.encode [headCid] blocks) (some "record-proof.car")

  | "com.atproto.sync.getBlocks" =>
    let some did := req.query? "did"
      | return HttpResponse.xrpcError 400 "InvalidRequest" "missing 'did'"
    let cidStrs := req.queryAll "cids"
    let some acc := st.findAccountByDid did
      | return HttpResponse.xrpcError 404 "RepoNotFound" s!"Repository '{did}' not found"
    let mut outBlocks : List (CID × ByteArray) := []
    for cs in cidStrs do
      if let some cid := CID.fromString cs then
        if let some b ← findBlockBytes st.config.dataDir acc cid then
          outBlocks := outBlocks ++ [(cid, b)]
    return HttpResponse.car (CAR.encode [acc.repo.headCommit] outBlocks)

  | "com.atproto.sync.listRepos" =>
    let items := st.accounts.map fun acc =>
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
    return HttpResponse.json 200 (Lean.Json.mkObj [("repos", .arr items.toArray)])

  | "com.atproto.sync.getRepoStatus" =>
    let some did := req.query? "did"
      | return HttpResponse.xrpcError 400 "InvalidRequest" "missing 'did'"
    let some acc := st.findAccountByDid did
      | return HttpResponse.xrpcError 404 "RepoNotFound" s!"Repository '{did}' not found"
    let mut fields : List (String × Lean.Json) := [
      ("did", .str acc.did),
      ("active", .bool acc.active),
      ("rev", .str acc.repo.revStr)
    ]
    if let some s := acc.status then
      fields := fields ++ [("status", .str s)]
    return HttpResponse.json 200 (Lean.Json.mkObj fields)

  | "com.atproto.sync.listBlobs" =>
    let some did := req.query? "did"
      | return HttpResponse.xrpcError 400 "InvalidRequest" "missing 'did'"
    let some acc := st.findAccountByDid did
      | return HttpResponse.xrpcError 404 "RepoNotFound" s!"Repository '{did}' not found"
    let cids := (acc.blobs.filter (·.referenced)).map (fun b => Lean.Json.str b.cid.toString)
    return HttpResponse.json 200 (Lean.Json.mkObj [("cids", .arr cids.toArray)])

  | "com.atproto.sync.getBlob" =>
    let some did := req.query? "did"
      | return HttpResponse.xrpcError 400 "InvalidRequest" "missing 'did'"
    let some cidStr := req.query? "cid"
      | return HttpResponse.xrpcError 400 "InvalidRequest" "missing 'cid'"
    let some cid := CID.fromString cidStr
      | return HttpResponse.xrpcError 400 "InvalidRequest" "invalid 'cid'"
    let some acc := st.findAccountByDid did
      | return HttpResponse.xrpcError 404 "RepoNotFound" s!"Repository '{did}' not found"
    let some bytes ← readBlobFromDisk st.config.dataDir acc.did cid
      | return HttpResponse.xrpcError 404 "BlobNotFound" "Blob not found"
    let mime := ((acc.blobs.find? (·.cid == cid)).map (·.mimeType)).getD "application/octet-stream"
    return HttpResponse.bytes 200 mime bytes [
      ("Content-Security-Policy", "default-src 'none'; sandbox"),
      ("X-Content-Type-Options", "nosniff")
    ]

  | "com.atproto.sync.requestCrawl" | "com.atproto.sync.notifyOfUpdate" =>
    return HttpResponse.json 200 (Lean.Json.mkObj [])

  /- ### Native Bluesky Actor Preferences (`app.bsky.actor.getPreferences` / `putPreferences`) -/
  | "app.bsky.actor.getPreferences" =>
    match authRes with
    | .error fail => return authFailureToResponse fail
    | .ok ctx =>
      return HttpResponse.json 200 (Lean.Json.mkObj [
        ("preferences", ctx.account.preferences)
      ])

  | "app.bsky.actor.putPreferences" =>
    match authRes with
    | .error fail => return authFailureToResponse fail
    | .ok ctx =>
      let j ← match req.jsonBody with
        | .ok v => pure v
        | .error e => return HttpResponse.xrpcError 400 "InvalidRequest" e
      let prefs := j.getObjValD "preferences"
      stMutex.atomically do
        let s ← get
        if let some acc := s.findAccountByDid ctx.account.did then
          let s' := s.updateAccount { acc with preferences := prefs }
          set s'
          saveStateSnapshot s'
      return HttpResponse.json 200 (Lean.Json.mkObj [])

  /- ### Automatic Downstream AppView / Chat Service Proxying (`app.bsky.*` & `chat.bsky.*`) -/
  | otherNsid =>
    if otherNsid.startsWith "app.bsky." then
      match authRes with
      | .error .missing =>
        return ← proxyXrpcToService stMutex req otherNsid st.config.appViewDid "bsky_appview" none nowSec
      | .error fail =>
        return authFailureToResponse fail
      | .ok authCtx =>
        return ← proxyXrpcToService stMutex req otherNsid st.config.appViewDid "bsky_appview" (some authCtx) nowSec
    else if otherNsid.startsWith "chat.bsky." then
      match authRes with
      | .error fail => return authFailureToResponse fail
      | .ok authCtx =>
        return ← proxyXrpcToService stMutex req otherNsid "did:web:api.bsky.chat" "bsky_chat" (some authCtx) nowSec
    else
      return HttpResponse.xrpcError 501 "MethodNotImplemented" s!"XRPC method '{otherNsid}' is not implemented on this PDS"

end LeanPDS.Server
