import Std.Sync.Mutex
import Lean.Data.Json
import LeanPDS.Net.Http
import LeanPDS.Crypto.ByteUtils
import LeanPDS.Crypto.Encoding
import LeanPDS.ATProto.CID
import LeanPDS.ATProto.Syntax
import LeanPDS.ATProto.Commit
import LeanPDS.ATProto.RepoEngine
import LeanPDS.Storage.Engine
import LeanPDS.Server.Auth
import LeanPDS.Server.Identity

namespace LeanPDS.Server

open LeanPDS.Net
open LeanPDS.Crypto
open LeanPDS.ATProto
open LeanPDS.Storage

/-- Format an `AccountRecord` as an ATProto `com.atproto.admin.defs#accountView` JSON object. -/
def accountToAdminView (st : PdsState) (acc : AccountRecord) : Lean.Json := Id.run do
  let myInvites := st.invites.filter (fun iv => iv.createdBy == acc.did)
  let invJson := myInvites.map fun iv =>
    Lean.Json.mkObj [
      ("code", .str iv.code),
      ("available", .num iv.availableUses),
      ("disabled", .bool iv.disabled),
      ("forAccount", .str iv.createdBy),
      ("createdBy", .str iv.createdBy),
      ("createdAt", .str iv.createdAt),
      ("uses", .arr (iv.uses.map fun (u, t) => Lean.Json.mkObj [("usedBy", .str u), ("usedAt", .str t)]).toArray)
    ]
  let invitedByOpt := st.invites.find? (fun iv => iv.uses.any (fun (u, _) => u == acc.did))
  let mut fields : List (String × Lean.Json) := [
    ("did", .str acc.did),
    ("handle", .str acc.handle),
    ("email", .str acc.email),
    ("indexedAt", .str acc.createdAt),
    ("emailConfirmedAt", if acc.emailConfirmed then .str acc.createdAt else .null),
    ("invitesDisabled", .bool acc.invitesDisabled),
    ("invites", .arr invJson.toArray)
  ]
  if let some iv := invitedByOpt then
    fields := fields ++ [("invitedBy", Lean.Json.mkObj [
      ("code", .str iv.code),
      ("available", .num iv.availableUses),
      ("disabled", .bool iv.disabled),
      ("forAccount", .str iv.createdBy),
      ("createdBy", .str iv.createdBy),
      ("createdAt", .str iv.createdAt),
      ("uses", .arr (iv.uses.map fun (u, t) => Lean.Json.mkObj [("usedBy", .str u), ("usedAt", .str t)]).toArray)
    ])]
  if !acc.active && acc.status == some "deactivated" then
    fields := fields ++ [("deactivatedAt", .str acc.createdAt)]
  return Lean.Json.mkObj fields

/-- Handle all `com.atproto.admin.*` XRPC endpoints (requires HTTP Basic `admin:<adminPassword>`). -/
def handleAdminXrpc
    (stMutex : Std.Mutex PdsState)
    (st : PdsState)
    (req : HttpRequest)
    (nsid : String)
    (isoNow : String) : IO HttpResponse := do
  if !isAdminRequest st req then
    return HttpResponse.xrpcError 401 "AuthMissing" "Admin Basic authentication required" [
      ("WWW-Authenticate", "Basic realm=\"leanpds-admin\"")
    ]

  match nsid with
  | "com.atproto.admin.getAccountInfo" =>
    let some did := req.query? "did"
      | return HttpResponse.xrpcError 400 "InvalidRequest" "missing 'did' parameter"
    let some acc := st.findAccountByDid did
      | return HttpResponse.xrpcError 404 "NotFound" s!"Account '{did}' not found"
    return HttpResponse.json 200 (accountToAdminView st acc)

  | "com.atproto.admin.getAccountInfos" =>
    let dids := req.queryAll "dids"
    let infos := dids.filterMap fun d => (st.findAccountByDid d).map (accountToAdminView st)
    return HttpResponse.json 200 (Lean.Json.mkObj [("infos", .arr infos.toArray)])

  | "com.atproto.admin.searchAccounts" =>
    let emailFilter := (req.query? "email").map (·.toLower)
    let cursor := req.query? "cursor"
    let limit := Nat.min 100 ((req.queryNat? "limit").getD 50)
    let matching := st.accounts.filter fun a =>
      match emailFilter with
      | none => true
      | some ef => (a.email.toLower.splitOn ef).length > 1 || (a.handle.toLower.splitOn ef).length > 1
    let afterCur : List AccountRecord := match cursor with
      | none => matching
      | some c => (matching.dropWhile (fun (a : AccountRecord) => a.did != c)).drop 1
    let page := afterCur.take limit
    let mut fields : List (String × Lean.Json) := [
      ("accounts", .arr (page.map (accountToAdminView st)).toArray)
    ]
    if afterCur.length > limit then
      if let some lastAcc := page.getLast? then
        fields := fields ++ [("cursor", .str lastAcc.did)]
    return HttpResponse.json 200 (Lean.Json.mkObj fields)

  | "com.atproto.admin.updateAccountEmail" =>
    let j ← match req.jsonBody with
      | .ok v => pure v
      | .error e => return HttpResponse.xrpcError 400 "InvalidRequest" e
    let some acctIdent := (j.getObjValAs? String "account").toOption
      | return HttpResponse.xrpcError 400 "InvalidRequest" "missing 'account'"
    let some newEmail := (j.getObjValAs? String "email").toOption
      | return HttpResponse.xrpcError 400 "InvalidRequest" "missing 'email'"
    let res ← stMutex.atomically do
      let s ← get
      let some acc := s.findAccountByIdentifier acctIdent
        | return Except.error (404, "AccountNotFound", "Account not found")
      if let some other := s.findAccountByEmail newEmail then
        if other.did != acc.did then
          return Except.error (400, "InvalidRequest", "Email is already registered to another account")
      let updated := { acc with email := newEmail, emailConfirmed := true }
      let s' := s.upsertAccount updated
      set s'
      saveAccountShard s'.config.dataDir updated
      return Except.ok ()
    match res with
    | .error (c, code, msg) => return HttpResponse.xrpcError c code msg
    | .ok () => return HttpResponse.json 200 (Lean.Json.mkObj [])

  | "com.atproto.admin.updateAccountHandle" =>
    let j ← match req.jsonBody with
      | .ok v => pure v
      | .error e => return HttpResponse.xrpcError 400 "InvalidRequest" e
    let some did := (j.getObjValAs? String "did").toOption
      | return HttpResponse.xrpcError 400 "InvalidRequest" "missing 'did'"
    let some rawH := (j.getObjValAs? String "handle").toOption
      | return HttpResponse.xrpcError 400 "InvalidRequest" "missing 'handle'"
    let newHandle := rawH.trimAscii.toString.toLower
    if !Syntax.isValidHandle newHandle then
      return HttpResponse.xrpcError 400 "InvalidHandle" "Invalid handle syntax"
    let some acc := st.findAccountByDid did
      | return HttpResponse.xrpcError 404 "AccountNotFound" "Account not found"
    if (st.findAccountByHandle newHandle).any (fun a => a.did != did) then
      return HttpResponse.xrpcError 400 "HandleNotAvailable" "Handle is already taken"
    let newDoc := buildDidDocument acc.did newHandle st.config.publicUrl acc.signingKey.pubKey
    let mut newPlcCid := acc.plcLastOpCid
    let mut newPlcOps := acc.plcOps
    if let some prevCid := acc.plcLastOpCid then
      let upd := createPlcUpdateOp acc.did acc.rotationKey acc.signingKey newHandle st.config.publicUrl prevCid
      if let .error e ← publishPlcOperation st.config acc.did upd.json then
        return HttpResponse.xrpcError 502 "UpstreamFailure" e
      newPlcCid := some upd.opCid
      newPlcOps := acc.plcOps ++ [upd.json]
    stMutex.atomically do
      let s ← get
      if let some liveAcc := s.findAccountByDid did then
        let sq := s.nextSeq
        let frame := encodeIdentityFirehoseFrame sq did (some newHandle) isoNow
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
    return HttpResponse.json 200 (Lean.Json.mkObj [])

  | "com.atproto.admin.updateAccountPassword" =>
    let j ← match req.jsonBody with
      | .ok v => pure v
      | .error e => return HttpResponse.xrpcError 400 "InvalidRequest" e
    let some did := (j.getObjValAs? String "did").toOption
      | return HttpResponse.xrpcError 400 "InvalidRequest" "missing 'did'"
    let some newPassword := (j.getObjValAs? String "password").toOption
      | return HttpResponse.xrpcError 400 "InvalidRequest" "missing 'password'"
    if newPassword.length < 4 then
      return HttpResponse.xrpcError 400 "InvalidPassword" "Password must be at least 4 characters"
    if (st.findAccountByDid did).isNone then
      return HttpResponse.xrpcError 404 "AccountNotFound" "Account not found"
    let (saltHex, hashHex) ← createPasswordHash newPassword
    stMutex.atomically do
      let s ← get
      if let some liveAcc := s.findAccountByDid did then
        let updatedAcc := { liveAcc with passwordSaltHex := saltHex, passwordHashHex := hashHex }
        let s' := (s.upsertAccount updatedAcc).revokeAllAccountSessions did
        set s'
        saveAccountShard s'.config.dataDir updatedAcc
        saveServerMeta s'
    return HttpResponse.json 200 (Lean.Json.mkObj [])

  | "com.atproto.admin.deleteAccount" =>
    let j ← match req.jsonBody with
      | .ok v => pure v
      | .error e => return HttpResponse.xrpcError 400 "InvalidRequest" e
    let some did := (j.getObjValAs? String "did").toOption
      | return HttpResponse.xrpcError 400 "InvalidRequest" "missing 'did'"
    let found ← stMutex.atomically do
      let s ← get
      if (s.findAccountByDid did).isNone then
        return false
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
      return true
    if !found then
      return HttpResponse.xrpcError 404 "AccountNotFound" "Account not found"
    return HttpResponse.json 200 (Lean.Json.mkObj [])

  | "com.atproto.admin.getInviteCodes" =>
    let limit := Nat.min 500 ((req.queryNat? "limit").getD 100)
    let cursor := req.query? "cursor"
    let afterCur : List InviteCodeRecord := match cursor with
      | none => st.invites
      | some c => (st.invites.dropWhile (fun (iv : InviteCodeRecord) => iv.code != c)).drop 1
    let page := afterCur.take limit
    let items := page.map fun iv =>
      Lean.Json.mkObj [
        ("code", .str iv.code),
        ("available", .num iv.availableUses),
        ("disabled", .bool iv.disabled),
        ("forAccount", .str iv.createdBy),
        ("createdBy", .str iv.createdBy),
        ("createdAt", .str iv.createdAt),
        ("uses", .arr (iv.uses.map fun (u, t) => Lean.Json.mkObj [("usedBy", .str u), ("usedAt", .str t)]).toArray)
      ]
    let mut fields : List (String × Lean.Json) := [("codes", .arr items.toArray)]
    if afterCur.length > limit then
      if let some lastIv := page.getLast? then
        fields := fields ++ [("cursor", .str lastIv.code)]
    return HttpResponse.json 200 (Lean.Json.mkObj fields)

  | "com.atproto.admin.disableInviteCodes" =>
    let j := req.jsonBody.toOption.getD (Lean.Json.mkObj [])
    let codes := (((j.getObjValD "codes").getArr?.toOption.getD #[]).toList).filterMap (·.getStr?.toOption)
    let accts := (((j.getObjValD "accounts").getArr?.toOption.getD #[]).toList).filterMap (·.getStr?.toOption)
    stMutex.atomically do
      let s ← get
      let updated := s.invites.map fun iv =>
        if codes.any (· == iv.code) || accts.any (· == iv.createdBy) then { iv with disabled := true } else iv
      let s' := { s with invites := updated }
      set s'
      saveServerMeta s'
    return HttpResponse.json 200 (Lean.Json.mkObj [])

  | "com.atproto.admin.disableAccountInvites" =>
    let j ← match req.jsonBody with
      | .ok v => pure v
      | .error e => return HttpResponse.xrpcError 400 "InvalidRequest" e
    let some acct := (j.getObjValAs? String "account").toOption
      | return HttpResponse.xrpcError 400 "InvalidRequest" "missing 'account'"
    let note := (j.getObjValAs? String "note").toOption
    stMutex.atomically do
      let s ← get
      if let some acc := s.findAccountByIdentifier acct then
        let updated := { acc with invitesDisabled := true, adminNote := note.orElse (fun _ => acc.adminNote) }
        let s' := s.upsertAccount updated
        set s'
        saveAccountShard s'.config.dataDir updated
    return HttpResponse.json 200 (Lean.Json.mkObj [])

  | "com.atproto.admin.enableAccountInvites" =>
    let j ← match req.jsonBody with
      | .ok v => pure v
      | .error e => return HttpResponse.xrpcError 400 "InvalidRequest" e
    let some acct := (j.getObjValAs? String "account").toOption
      | return HttpResponse.xrpcError 400 "InvalidRequest" "missing 'account'"
    let note := (j.getObjValAs? String "note").toOption
    stMutex.atomically do
      let s ← get
      if let some acc := s.findAccountByIdentifier acct then
        let updated := { acc with invitesDisabled := false, adminNote := note.orElse (fun _ => acc.adminNote) }
        let s' := s.upsertAccount updated
        set s'
        saveAccountShard s'.config.dataDir updated
    return HttpResponse.json 200 (Lean.Json.mkObj [])

  | "com.atproto.admin.getSubjectStatus" =>
    if let some uri := req.query? "uri" then
      let applied := st.recordTakedowns.contains uri
      let tdRef := st.recordTakedowns.get? uri
      let mut tdFields : List (String × Lean.Json) := [("applied", .bool applied)]
      if let some r := tdRef then tdFields := tdFields ++ [("ref", .str r)]
      return HttpResponse.json 200 (Lean.Json.mkObj [
        ("subject", Lean.Json.mkObj [
          ("$type", .str "com.atproto.repo.strongRef"),
          ("uri", .str uri),
          ("cid", .str "")
        ]),
        ("takedown", Lean.Json.mkObj tdFields)
      ])
    else if let (some did, some blobCidStr) := (req.query? "did", req.query? "blob") then
      let some acc := st.findAccountByDid did
        | return HttpResponse.xrpcError 404 "NotFound" "Account not found"
      let some bm := acc.blobs.find? (fun b => b.cid.toString == blobCidStr)
        | return HttpResponse.xrpcError 404 "NotFound" "Blob not found"
      let mut tdFields : List (String × Lean.Json) := [("applied", .bool bm.takedownRef.isSome)]
      if let some r := bm.takedownRef then tdFields := tdFields ++ [("ref", .str r)]
      return HttpResponse.json 200 (Lean.Json.mkObj [
        ("subject", Lean.Json.mkObj [
          ("$type", .str "com.atproto.admin.defs#repoBlobRef"),
          ("did", .str did),
          ("cid", .str blobCidStr)
        ]),
        ("takedown", Lean.Json.mkObj tdFields)
      ])
    else if let some did := req.query? "did" then
      let some acc := st.findAccountByDid did
        | return HttpResponse.xrpcError 404 "NotFound" "Account not found"
      let isTd := acc.status == some "takendown"
      let mut tdFields : List (String × Lean.Json) := [("applied", .bool isTd)]
      if let some r := acc.takedownRef then tdFields := tdFields ++ [("ref", .str r)]
      return HttpResponse.json 200 (Lean.Json.mkObj [
        ("subject", Lean.Json.mkObj [
          ("$type", .str "com.atproto.admin.defs#repoRef"),
          ("did", .str did)
        ]),
        ("takedown", Lean.Json.mkObj tdFields),
        ("deactivated", Lean.Json.mkObj [("applied", .bool (acc.status == some "deactivated"))])
      ])
    else
      return HttpResponse.xrpcError 400 "InvalidRequest" "Expected 'did', 'uri', or 'did'+'blob' query parameters"

  | "com.atproto.admin.updateSubjectStatus" =>
    let j ← match req.jsonBody with
      | .ok v => pure v
      | .error e => return HttpResponse.xrpcError 400 "InvalidRequest" e
    let subj := j.getObjValD "subject"
    let tdObj := j.getObjValD "takedown"
    let applied := (tdObj.getObjValAs? Bool "applied").toOption.getD false
    let refStr := (tdObj.getObjValAs? String "ref").toOption.getD "admin-takedown"

    -- Case 1: Record takedown (`uri` field present)
    if let .ok uri := subj.getObjValAs? String "uri" then
      stMutex.atomically do
        let s ← get
        let map' := if applied then s.recordTakedowns.insert uri refStr else s.recordTakedowns.erase uri
        let s' := { s with recordTakedowns := map' }
        set s'
        saveServerMeta s'
      return HttpResponse.json 200 (Lean.Json.mkObj [
        ("subject", subj),
        ("takedown", tdObj)
      ])
    -- Case 2: Blob takedown (`did` + `cid` fields present)
    else if let (.ok did, .ok blobCidStr) := (subj.getObjValAs? String "did", subj.getObjValAs? String "cid") then
      let ok ← stMutex.atomically do
        let s ← get
        let some acc := s.findAccountByDid did | return false
        let blobs' := acc.blobs.map fun bm =>
          if bm.cid.toString == blobCidStr then
            { bm with takedownRef := if applied then some refStr else none }
          else bm
        let updatedAcc := { acc with blobs := blobs' }
        let s' := s.upsertAccount updatedAcc
        set s'
        saveAccountShard s'.config.dataDir updatedAcc
        return true
      if !ok then return HttpResponse.xrpcError 404 "NotFound" "Account not found"
      return HttpResponse.json 200 (Lean.Json.mkObj [
        ("subject", subj),
        ("takedown", tdObj)
      ])
    -- Case 3: Account / Repo takedown (`did` field present)
    else if let .ok did := subj.getObjValAs? String "did" then
      let ok ← stMutex.atomically do
        let s ← get
        let some acc := s.findAccountByDid did | return false
        let newActive := !applied
        let newStatus := if applied then some "takendown" else none
        let newTdRef := if applied then some refStr else none
        let sq := s.nextSeq
        let frame := encodeAccountFirehoseFrame sq did newActive newStatus isoNow
        let walEnt ← appendFirehoseWalIndexed s.config.dataDir sq frame
        let updatedAcc := { acc with active := newActive, status := newStatus, takedownRef := newTdRef }
        let s' := {
          (s.upsertAccount updatedAcc) with
          nextSeq := sq + 1
          firehoseLog := pushHotFirehoseFrame s.firehoseLog sq frame
          walIndex := s.walIndex.push walEnt
        }
        set s'
        saveAccountShard s'.config.dataDir updatedAcc
        saveServerMeta s'
        return true
      if !ok then return HttpResponse.xrpcError 404 "NotFound" "Account not found"
      return HttpResponse.json 200 (Lean.Json.mkObj [
        ("subject", subj),
        ("takedown", tdObj)
      ])
    else
      return HttpResponse.xrpcError 400 "InvalidRequest" "Invalid subject in updateSubjectStatus"

  | "com.atproto.admin.sendEmail" =>
    let j ← match req.jsonBody with
      | .ok v => pure v
      | .error e => return HttpResponse.xrpcError 400 "InvalidRequest" e
    let some recipientDid := (j.getObjValAs? String "recipientDid").toOption
      | return HttpResponse.xrpcError 400 "InvalidRequest" "missing 'recipientDid'"
    let some content := (j.getObjValAs? String "content").toOption
      | return HttpResponse.xrpcError 400 "InvalidRequest" "missing 'content'"
    let some senderDid := (j.getObjValAs? String "senderDid").toOption
      | return HttpResponse.xrpcError 400 "InvalidRequest" "missing 'senderDid'"
    let subject := (j.getObjValAs? String "subject").toOption.getD s!"Message from {st.config.hostname} Administration"
    let some acc := st.findAccountByDid recipientDid
      | return HttpResponse.xrpcError 404 "AccountNotFound" "Recipient account not found"
    if acc.email.isEmpty then
      return HttpResponse.json 200 (Lean.Json.mkObj [("sent", .bool false)])
    appendMailOutboxLog st.config.dataDir recipientDid acc.email s!"admin_email:{senderDid}:{subject}" content isoNow
    if let some webhookUrl := st.config.mailWebhookUrl then
      if !webhookUrl.isEmpty then
        let _ ← IO.asTask do
          let payload := (Lean.Json.mkObj [
            ("to", .str acc.email),
            ("did", .str recipientDid),
            ("senderDid", .str senderDid),
            ("subject", .str subject),
            ("content", .str content),
            ("pds", .str st.config.publicUrl)
          ]).compress.toUTF8
          let _ ← httpClientRequest "POST" webhookUrl [("Content-Type", "application/json")] payload true 8000
    return HttpResponse.json 200 (Lean.Json.mkObj [("sent", .bool true)])

  | "com.atproto.admin.updateAccountSigningKey" =>
    let j ← match req.jsonBody with
      | .ok v => pure v
      | .error e => return HttpResponse.xrpcError 400 "InvalidRequest" e
    let some did := (j.getObjValAs? String "did").toOption
      | return HttpResponse.xrpcError 400 "InvalidRequest" "missing 'did'"
    let some signingKey := (j.getObjValAs? String "signingKey").toOption
      | return HttpResponse.xrpcError 400 "InvalidRequest" "missing 'signingKey'"
    let some newPubKey := PublicKey.fromDidKey signingKey
      | return HttpResponse.xrpcError 400 "InvalidRequest" s!"Invalid did:key signingKey '{signingKey}'"
    let updatedOk ← stMutex.atomically do
      let s ← get
      let some acc := s.findAccountByDid did | return false
      let newDoc := buildDidDocument acc.did acc.handle s.config.publicUrl newPubKey
      let sq := s.nextSeq
      let frame := encodeIdentityFirehoseFrame sq acc.did (some acc.handle) isoNow
      let walEnt ← appendFirehoseWalIndexed s.config.dataDir sq frame
      let updatedAcc := { acc with didDoc := newDoc }
      let s' := {
        (s.upsertAccount updatedAcc) with
        nextSeq := sq + 1
        firehoseLog := pushHotFirehoseFrame s.firehoseLog sq frame
        walIndex := s.walIndex.push walEnt
      }
      set s'
      saveAccountShard s'.config.dataDir updatedAcc
      saveServerMeta s'
      return true
    if !updatedOk then
      return HttpResponse.xrpcError 404 "AccountNotFound" "Account not found"
    return HttpResponse.json 200 (Lean.Json.mkObj [])

  | _ =>
    return HttpResponse.xrpcError 501 "MethodNotImplemented" s!"Admin XRPC method '{nsid}' is not implemented"

end LeanPDS.Server
