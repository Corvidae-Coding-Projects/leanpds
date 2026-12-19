import Std.Sync.Mutex
import Std.Data.HashMap
import Lean.Data.Json
import LeanPDS.Net.Socket
import LeanPDS.Net.Http
import LeanPDS.Crypto.ByteUtils
import LeanPDS.Crypto.Sha256
import LeanPDS.Crypto.Encoding
import LeanPDS.Crypto.Jwt
import LeanPDS.ATProto.CID
import LeanPDS.ATProto.TID
import LeanPDS.ATProto.Syntax
import LeanPDS.ATProto.DagCbor
import LeanPDS.ATProto.Lexicon
import LeanPDS.Storage.Engine
import LeanPDS.Server.Auth
import LeanPDS.Server.LexiconGarden

namespace LeanPDS.Server

open LeanPDS.Net
open LeanPDS.Crypto
open LeanPDS.ATProto
open LeanPDS.Storage

/-! ## Native ATProto Spaces Engine (`com.atproto.space.*` & `com.atproto.memberspace.*`) -/

private def supportedSpacePolicies : List String := [
  "com.atproto.personalspace.policy",
  "com.atproto.memberspace.policy",
  "com.atproto.managedspace.policy"
]

private def getPolicyType (policy : Lean.Json) : Option String :=
  (policy.getObjValAs? String "$type").toOption

private def isSupportedSpacePolicy (policy : Lean.Json) : Bool :=
  match getPolicyType policy with
  | some pt => supportedSpacePolicies.any (· == pt)
  | none => false

private def bytesToAtprotoJson (b : ByteArray) : Lean.Json :=
  let unpadded := ((base64Encode b).splitOn "=").headD ""
  Lean.Json.mkObj [("$bytes", .str unpadded)]

/-- Compute deterministic 32-byte SHA-256 digest of a Space repo's sorted `(collection/rkey, cid)` state. -/
private def computeSpaceRepoDigest (recordsJson : Array Lean.Json) : ByteArray := Id.run do
  let mut pairs : List (String × String) := []
  for r in recordsJson do
    let col := (r.getObjValAs? String "collection").toOption.getD ""
    let rk  := (r.getObjValAs? String "rkey").toOption.getD ""
    let cid := (r.getObjValAs? String "cid").toOption.getD ""
    pairs := pairs ++ [(s!"{col}/{rk}", cid)]
  let sorted := pairs.mergeSort (fun a b => decide (a.1 < b.1))
  let mut accStr := "leanpds-space-lthash-v1:"
  for (path, cid) in sorted do
    accStr := accStr ++ path ++ "=" ++ cid ++ ";"
  return sha256 accStr.toUTF8

private def nextSpaceTid (prevOpt : Option String) (nowUs : UInt64) : String :=
  let prevNat := (prevOpt.bind decodeTidNat).getD 0
  let clk : TidClock := { lastVal := prevNat }
  let (nextNat, _) := clk.step nowUs.toNat
  encodeTidNat nextNat

private def parseSpaceRefParts (spaceUri : String) : Option (String × String × String) := do
  let u ← Syntax.AtUri.parse spaceUri
  let col ← u.collection
  let rk ← u.rkey
  if !Syntax.isValidDid u.authority then none
  some (u.authority, col, rk)

/-- Check if `actorDidOpt` (or bearer space credential JWT for `spaceUri`) has **read** access to `spaceObj`. -/
private def checkSpaceReadAccess
    (st : PdsState)
    (req : HttpRequest)
    (authRes : Except AuthFailure AuthContext)
    (spaceUri : String)
    (spaceObj : Lean.Json)
    (targetRepoOpt : Option String)
    (nowSec : Nat) : Bool := Id.run do
  let authorityDid := (spaceObj.getObjValAs? String "authorityDid").toOption.getD ""
  let policy := spaceObj.getObjValD "policy"
  let policyType := (getPolicyType policy).getD ""

  -- 1. Check space sync credential JWT (`Authorization: Bearer <space-cred-jwt>`)
  if let some authHdr := req.header? "authorization" then
    if authHdr.startsWith "Bearer " then
      let tok := (authHdr.drop 7).trimAscii.toString
      if let .ok payload := verifyJwtHS256 st.jwtSecret tok nowSec none then
        if (payload.getObjValAs? String "scope").toOption == some "com.atproto.space.sync" &&
           (payload.getObjValAs? String "space").toOption == some spaceUri then
          let jti := (payload.getObjValAs? String "jti").toOption.getD ""
          if !st.revokedSpaceJtis.contains jti then
            return true

  -- 2. Public read policy on memberspace
  if policyType == "com.atproto.memberspace.policy" then
    if (policy.getObjValAs? Bool "publicRead").toOption == some true then
      return true

  -- 3. Authenticated local user
  let actorDid : String :=
    match authRes with
    | .ok ctx => ctx.account.did
    | .error (.remoteServiceAuth iss) => iss
    | _ => ""
  if actorDid.isEmpty then
    return false
  if actorDid == authorityDid then
    return true
  if targetRepoOpt == some actorDid then
    return true

  if policyType == "com.atproto.memberspace.policy" then
    let members := ((spaceObj.getObjValD "members").getArr?.toOption.getD #[]).toList
    return members.any fun m =>
      (m.getObjValAs? String "did").toOption == some actorDid &&
      (m.getObjValAs? Bool "read").toOption == some true
  else if policyType == "com.atproto.managedspace.policy" then
    return true
  else
    return false

/-- Check if `actorDid` has **write** access to `spaceObj`. -/
private def checkSpaceWriteAccess (spaceObj : Lean.Json) (actorDid : String) : Bool := Id.run do
  let authorityDid := (spaceObj.getObjValAs? String "authorityDid").toOption.getD ""
  if actorDid == authorityDid then
    return true
  let policy := spaceObj.getObjValD "policy"
  let policyType := (getPolicyType policy).getD ""
  if policyType == "com.atproto.memberspace.policy" then
    let members := ((spaceObj.getObjValD "members").getArr?.toOption.getD #[]).toList
    let memberEntryOpt := members.find? (fun m => (m.getObjValAs? String "did").toOption == some actorDid)
    let pubWrite := (policy.getObjValAs? Bool "publicWrite").toOption.getD false
    match memberEntryOpt with
    | some m => (m.getObjValAs? Bool "write").toOption.getD false
    | none => pubWrite
  else if policyType == "com.atproto.managedspace.policy" then
    return true
  else
    return false

private def attachSpaceMacIfRequested (st : PdsState) (req : HttpRequest) (resp : HttpResponse) : HttpResponse :=
  if (req.header? "accept-signature").isSome then
    let mac := base64Encode (hmacSha256 st.jwtSecret resp.body)
    resp.withHeaders [("Signature", s!"space-mac=:{mac}:")]
  else
    resp

private def buildSpaceCommitJson (spaceUri repoDid revStr : String) (digestBytes : ByteArray) : Lean.Json :=
  Lean.Json.mkObj [
    ("ver", .num 1),
    ("repo", .str repoDid),
    ("space", .str spaceUri),
    ("rev", .str revStr),
    ("data", bytesToAtprotoJson digestBytes)
  ]

private def getSpaceRepoObj (spaceObj : Lean.Json) (repoDid : String) : Option Lean.Json :=
  match (spaceObj.getObjValD "repos").getObjVal? repoDid with
  | .ok v => if v.isNull then none else some v
  | .error _ => none

private def upsertJsonObjField (obj : Lean.Json) (key : String) (val : Lean.Json) : Lean.Json :=
  let pairs := (Lexicon.jsonObjPairs? obj).getD []
  let filtered := pairs.filter (fun (k, _) => k != key)
  Lean.Json.mkObj (filtered ++ [(key, val)])

private def eraseJsonObjField (obj : Lean.Json) (key : String) : Lean.Json :=
  let pairs := (Lexicon.jsonObjPairs? obj).getD []
  Lean.Json.mkObj (pairs.filter (fun (k, _) => k != key))

/-- Asynchronously dispatch `notifySpaceUpdate` to any syncers registered via `authorizeSpaceSync`. -/
private def dispatchSpaceNotifications (spaceObj : Lean.Json) (spaceUri : String) (updatePayload : Lean.Json) : IO Unit := do
  let subs := ((spaceObj.getObjValD "notifySubs").getArr?.toOption.getD #[]).toList
  for sub in subs do
    if let (.ok ep, .ok tok) := (sub.getObjValAs? String "endpoint", sub.getObjValAs? String "token") then
      let url := (if ep.endsWith "/" then (ep.dropEnd 1).toString else ep) ++ "/xrpc/com.atproto.space.notifySpaceUpdate"
      let body := (Lean.Json.mkObj [
        ("space", .str spaceUri),
        ("token", .str tok),
        ("update", updatePayload)
      ]).compress.toUTF8
      let _ ← IO.asTask do
        let _ ← httpClientRequest "POST" url [("Content-Type", "application/json")] body true 4000

/-- Apply a list of `(action, collection, rkeyOpt, valueOpt)` mutations atomically to `repoDid` inside `spaceUri`. -/
private def applySpaceRepoMutations
    (stMutex : Std.Mutex PdsState)
    (spaceUri repoDid : String)
    (mutations : List (String × String × Option String × Option Lean.Json × String))
    (nowUs : UInt64) : IO (Except (Nat × String × String) (List (String × String × String × String) × Lean.Json × Lean.Json)) := do
  stMutex.atomically do
    let s ← get
    let some spaceObj := s.spacesStore.get? spaceUri
      | return .error (404, "SpaceNotFound", s!"Space '{spaceUri}' not found")
    let prevSpaceRevOpt := (spaceObj.getObjValAs? String "spaceRev").toOption
    let repoObj := (getSpaceRepoObj spaceObj repoDid).getD (Lean.Json.mkObj [
      ("rev", .str ""),
      ("records", .arr #[]),
      ("ops", .arr #[])
    ])
    let prevRepoRevOpt :=
      let r := (repoObj.getObjValAs? String "rev").toOption.getD ""
      if r.isEmpty then none else some r
    let newRepoRev := nextSpaceTid prevRepoRevOpt nowUs
    let newSpaceRev := nextSpaceTid prevSpaceRevOpt (nowUs + 1)

    let mut curRecords : List Lean.Json := ((repoObj.getObjValD "records").getArr?.toOption.getD #[]).toList
    let mut newOps : List Lean.Json := []
    let mut results : List (String × String × String × String) := [] -- (action, uri, cid, valStatus)
    let mut tidStep : UInt64 := 0

    for (act, col, rkOpt, valOpt, valStatus) in mutations do
      tidStep := tidStep + 1
      let rk :=
        match rkOpt with
        | some explicitRk => explicitRk
        | none => nextSpaceTid (some newRepoRev) (nowUs + tidStep)
      let existingOpt := curRecords.find? fun r =>
        (r.getObjValAs? String "collection").toOption == some col &&
        (r.getObjValAs? String "rkey").toOption == some rk

      if act == "create" then
        if existingOpt.isSome then
          return .error (400, "RecordAlreadyExists", s!"Record '{col}/{rk}' already exists in space repo")
        let some valJson := valOpt
          | return .error (400, "InvalidRequest", "create missing value")
        let cv ← match CborVal.fromJson valJson with
          | .ok v => pure v
          | .error e => return .error (400, "InvalidRequest", e)
        let cidStr := (CID.forDagCbor (DagCbor.encode cv)).toString
        let recEntry := Lean.Json.mkObj [
          ("collection", .str col),
          ("rkey", .str rk),
          ("cid", .str cidStr),
          ("value", valJson)
        ]
        curRecords := curRecords ++ [recEntry]
        newOps := newOps ++ [Lean.Json.mkObj [
          ("rev", .str newRepoRev),
          ("collection", .str col),
          ("rkey", .str rk),
          ("cid", .str cidStr),
          ("prev", .null),
          ("value", valJson)
        ]]
        results := results ++ [("create", s!"at://{repoDid}/{col}/{rk}", cidStr, valStatus)]

      else if act == "put" || act == "update" then
        if act == "update" && existingOpt.isNone then
          return .error (404, "RecordNotFound", s!"Record '{col}/{rk}' not found for update")
        let some valJson := valOpt
          | return .error (400, "InvalidRequest", "put/update missing value")
        let cv ← match CborVal.fromJson valJson with
          | .ok v => pure v
          | .error e => return .error (400, "InvalidRequest", e)
        let cidStr := (CID.forDagCbor (DagCbor.encode cv)).toString
        let prevCidJson : Lean.Json :=
          match existingOpt.bind (fun r => (r.getObjValAs? String "cid").toOption) with
          | some pc => .str pc
          | none => .null
        let recEntry := Lean.Json.mkObj [
          ("collection", .str col),
          ("rkey", .str rk),
          ("cid", .str cidStr),
          ("value", valJson)
        ]
        curRecords := (curRecords.filter fun r =>
          !((r.getObjValAs? String "collection").toOption == some col &&
            (r.getObjValAs? String "rkey").toOption == some rk)) ++ [recEntry]
        newOps := newOps ++ [Lean.Json.mkObj [
          ("rev", .str newRepoRev),
          ("collection", .str col),
          ("rkey", .str rk),
          ("cid", .str cidStr),
          ("prev", prevCidJson),
          ("value", valJson)
        ]]
        results := results ++ [(act, s!"at://{repoDid}/{col}/{rk}", cidStr, valStatus)]

      else if act == "delete" then
        if act == "delete" then
          if let some ex := existingOpt then
            let prevCid := (ex.getObjValAs? String "cid").toOption.getD ""
            curRecords := curRecords.filter fun r =>
              !((r.getObjValAs? String "collection").toOption == some col &&
                (r.getObjValAs? String "rkey").toOption == some rk)
            newOps := newOps ++ [Lean.Json.mkObj [
              ("rev", .str newRepoRev),
              ("collection", .str col),
              ("rkey", .str rk),
              ("cid", .null),
              ("prev", .str prevCid)
            ]]
          results := results ++ [("delete", s!"at://{repoDid}/{col}/{rk}", "", "valid")]

    let sortedRecords := curRecords.mergeSort fun a b =>
      let ka := ((a.getObjValAs? String "collection").toOption.getD "") ++ "/" ++ ((a.getObjValAs? String "rkey").toOption.getD "")
      let kb := ((b.getObjValAs? String "collection").toOption.getD "") ++ "/" ++ ((b.getObjValAs? String "rkey").toOption.getD "")
      decide (ka < kb)
    let recArr := sortedRecords.toArray
    let digest := computeSpaceRepoDigest recArr
    let digestJson := bytesToAtprotoJson digest
    let oldOps := ((repoObj.getObjValD "ops").getArr?.toOption.getD #[]).toList
    let mergedOps := (oldOps ++ newOps).reverse.take 2048 |>.reverse
    let updatedRepoObj := Lean.Json.mkObj [
      ("rev", .str newRepoRev),
      ("data", digestJson),
      ("records", .arr recArr),
      ("ops", .arr mergedOps.toArray)
    ]
    let updatedRepos := upsertJsonObjField (spaceObj.getObjValD "repos") repoDid updatedRepoObj

    -- Update writer set entry for `repoDid`
    let oldWriters := ((spaceObj.getObjValD "writers").getArr?.toOption.getD #[]).toList
    let writerEntry := Lean.Json.mkObj [
      ("$type", .str "com.atproto.space.defs#repoWrite"),
      ("repo", .str repoDid),
      ("repoRev", .str newRepoRev),
      ("data", digestJson),
      ("spaceRev", .str newSpaceRev)
    ]
    let updatedWriters := (oldWriters.filter (fun w => (w.getObjValAs? String "repo").toOption != some repoDid)) ++ [writerEntry]

    let mut notifFields : List (String × Lean.Json) := [
      ("$type", .str "com.atproto.space.defs#repoWrite"),
      ("repo", .str repoDid),
      ("repoRev", .str newRepoRev),
      ("data", digestJson),
      ("spaceRev", .str newSpaceRev)
    ]
    if let some prevSr := prevSpaceRevOpt then
      notifFields := notifFields ++ [("prevSpaceRev", .str prevSr)]

    let updatedSpaceObj :=
      upsertJsonObjField
        (upsertJsonObjField
          (upsertJsonObjField spaceObj "spaceRev" (.str newSpaceRev))
          "repos" updatedRepos)
        "writers" (.arr updatedWriters.toArray)

    let newMap := s.spacesStore.insert spaceUri updatedSpaceObj
    set { s with spacesStore := newMap }
    saveSpacesStore s.config.dataDir newMap
    return .ok (results, updatedSpaceObj, Lean.Json.mkObj notifFields)

private def ensureSpaceRecordType (collection : String) (j : Lean.Json) : Lean.Json :=
  match Lexicon.jsonObjPairs? j with
  | some pairs =>
    if pairs.any (fun (k, _) => k == "$type") then j
    else Lean.Json.mkObj (("$type", .str collection) :: pairs)
  | none => j

/-- Dispatch all `com.atproto.space.*` and `com.atproto.memberspace.*` XRPC methods. -/
def handleSpacesXrpc
    (stMutex : Std.Mutex PdsState)
    (req : HttpRequest)
    (nsid : String)
    (authRes : Except AuthFailure AuthContext) : IO HttpResponse := do
  let (nowUs, _) ← nowIso8601
  let nowSec := (nowUs / 1000000).toNat
  let st ← stMutex.atomically get

  match nsid with

  | "com.atproto.space.createSpace" =>
    let .ok ctx := authRes | return authFailureToResponse (match authRes with | .error f => f | .ok _ => .missing)
    let j ← match req.jsonBody with
      | .ok v => pure v
      | .error e => return HttpResponse.xrpcError 400 "InvalidRequest" e
    let some spaceType := (j.getObjValAs? String "spaceType").toOption
      | return HttpResponse.xrpcError 400 "InvalidRequest" "missing 'spaceType'"
    if !Syntax.isValidNsid spaceType then
      return HttpResponse.xrpcError 400 "InvalidRequest" s!"Invalid spaceType NSID '{spaceType}'"
    let policy := j.getObjValD "policy"
    if !isSupportedSpacePolicy policy then
      return HttpResponse.xrpcError 400 "UnsupportedPolicy" "Policy must be personalspace.policy, memberspace.policy, or managedspace.policy"
    let skey :=
      match (j.getObjValAs? String "skey").toOption with
      | some sk => sk
      | none => nextSpaceTid none nowUs
    if !Syntax.isValidRkey skey then
      return HttpResponse.xrpcError 400 "InvalidRequest" s!"Invalid space key '{skey}'"
    let spaceUri := s!"at://{ctx.account.did}/{spaceType}/{skey}"
    let created ← stMutex.atomically do
      let s ← get
      if s.spacesStore.contains spaceUri then
        return false
      let initDigest := bytesToAtprotoJson (computeSpaceRepoDigest #[])
      let spaceDoc := Lean.Json.mkObj [
        ("space", .str spaceUri),
        ("authorityDid", .str ctx.account.did),
        ("spaceType", .str spaceType),
        ("skey", .str skey),
        ("policy", policy),
        ("members", .arr #[]),
        ("writers", .arr #[]),
        ("notifySubs", .arr #[]),
        ("repos", Lean.Json.mkObj [
          (ctx.account.did, Lean.Json.mkObj [
            ("rev", .str (nextSpaceTid none nowUs)),
            ("data", initDigest),
            ("records", .arr #[]),
            ("ops", .arr #[])
          ])
        ])
      ]
      let newMap := s.spacesStore.insert spaceUri spaceDoc
      set { s with spacesStore := newMap }
      saveSpacesStore s.config.dataDir newMap
      return true
    if !created then
      return HttpResponse.xrpcError 400 "SpaceAlreadyExists" s!"Space '{spaceUri}' already exists"
    return HttpResponse.json 200 (Lean.Json.mkObj [("space", .str spaceUri)])

  | "com.atproto.space.getSpace" =>
    let .ok ctx := authRes | return authFailureToResponse (match authRes with | .error f => f | .ok _ => .missing)
    let some spaceUri := req.query? "space"
      | return HttpResponse.xrpcError 400 "InvalidRequest" "missing 'space'"
    let some spaceObj := st.spacesStore.get? spaceUri
      | return HttpResponse.xrpcError 404 "SpaceNotFound" s!"Space '{spaceUri}' not found"
    if (spaceObj.getObjValAs? String "authorityDid").toOption != some ctx.account.did then
      return HttpResponse.xrpcError 403 "NotAuthorized" "Only the space authority may read space policy configuration"
    return HttpResponse.json 200 (Lean.Json.mkObj [
      ("space", .str spaceUri),
      ("policy", spaceObj.getObjValD "policy")
    ])

  | "com.atproto.space.updateSpace" =>
    let .ok ctx := authRes | return authFailureToResponse (match authRes with | .error f => f | .ok _ => .missing)
    let j ← match req.jsonBody with
      | .ok v => pure v
      | .error e => return HttpResponse.xrpcError 400 "InvalidRequest" e
    let some spaceUri := (j.getObjValAs? String "space").toOption
      | return HttpResponse.xrpcError 400 "InvalidRequest" "missing 'space'"
    let newPolicy := j.getObjValD "policy"
    if !isSupportedSpacePolicy newPolicy then
      return HttpResponse.xrpcError 400 "UnsupportedPolicy" "Unsupported space policy type"
    let updRes ← stMutex.atomically do
      let s ← get
      let some spaceObj := s.spacesStore.get? spaceUri
        | return Except.error (404, "SpaceNotFound", "Space not found")
      if (spaceObj.getObjValAs? String "authorityDid").toOption != some ctx.account.did then
        return Except.error (403, "NotAuthorized", "Only the space authority can update policy")
      let oldType := getPolicyType (spaceObj.getObjValD "policy")
      let newType := getPolicyType newPolicy
      let base := upsertJsonObjField spaceObj "policy" newPolicy
      let updated :=
        if oldType != newType then upsertJsonObjField base "members" (.arr #[])
        else base
      let newMap := s.spacesStore.insert spaceUri updated
      set { s with spacesStore := newMap }
      saveSpacesStore s.config.dataDir newMap
      return Except.ok ()
    match updRes with
    | .error (c, n, m) => return HttpResponse.xrpcError c n m
    | .ok () => return HttpResponse.json 200 (Lean.Json.mkObj [])

  | "com.atproto.space.deleteSpace" =>
    let .ok ctx := authRes | return authFailureToResponse (match authRes with | .error f => f | .ok _ => .missing)
    let j ← match req.jsonBody with
      | .ok v => pure v
      | .error e => return HttpResponse.xrpcError 400 "InvalidRequest" e
    let some spaceUri := (j.getObjValAs? String "space").toOption
      | return HttpResponse.xrpcError 400 "InvalidRequest" "missing 'space'"
    let delRes ← stMutex.atomically do
      let s ← get
      let some spaceObj := s.spacesStore.get? spaceUri
        | return Except.error (404, "SpaceNotFound", "Space not found")
      if (spaceObj.getObjValAs? String "authorityDid").toOption != some ctx.account.did then
        return Except.error (403, "NotAuthorized", "Only the space authority can delete the space")
      let newMap := s.spacesStore.erase spaceUri
      set { s with spacesStore := newMap }
      saveSpacesStore s.config.dataDir newMap
      return Except.ok spaceObj
    match delRes with
    | .error (c, n, m) => return HttpResponse.xrpcError c n m
    | .ok deletedObj =>
      dispatchSpaceNotifications deletedObj spaceUri (Lean.Json.mkObj [("$type", .str "com.atproto.space.notifySpaceUpdate#spaceDeleted")])
      return HttpResponse.json 200 (Lean.Json.mkObj [])

  | "com.atproto.space.listSpaces" =>
    let .ok ctx := authRes | return authFailureToResponse (match authRes with | .error f => f | .ok _ => .missing)
    let filterDidOpt := req.query? "spaceDid"
    let filterTypeOpt := req.query? "spaceType"
    let limit := Nat.min 100 (Nat.max 1 ((req.queryNat? "limit").getD 50))
    let cursorOpt := req.query? "cursor"
    let allSpaces := (st.spacesStore.toList.map (·.2)).mergeSort fun a b =>
      let sa := (a.getObjValAs? String "space").toOption.getD ""
      let sb := (b.getObjValAs? String "space").toOption.getD ""
      decide (sa < sb)
    let relevant := allSpaces.filter fun sp =>
      let authDid := (sp.getObjValAs? String "authorityDid").toOption.getD ""
      let spType := (sp.getObjValAs? String "spaceType").toOption.getD ""
      let hasMyRepo := (getSpaceRepoObj sp ctx.account.did).isSome
      (authDid == ctx.account.did || hasMyRepo) &&
      (filterDidOpt.isNone || filterDidOpt == some authDid) &&
      (filterTypeOpt.isNone || filterTypeOpt == some spType)
    let afterCur : List Lean.Json :=
      match cursorOpt with
      | none => relevant
      | some cur => (relevant.dropWhile (fun (sp : Lean.Json) => (sp.getObjValAs? String "space").toOption != some cur)).drop 1
    let page := afterCur.take limit
    let views := page.map fun sp => Id.run do
      let spUri := (sp.getObjValAs? String "space").toOption.getD ""
      let authDid := (sp.getObjValAs? String "authorityDid").toOption.getD ""
      let mut fs : List (String × Lean.Json) := [("space", .str spUri)]
      if authDid == ctx.account.did then
        if let .ok sr := sp.getObjValAs? String "spaceRev" then
          if !sr.isEmpty then fs := fs ++ [("spaceRev", .str sr)]
      if let some myRepo := getSpaceRepoObj sp ctx.account.did then
        if let .ok rr := myRepo.getObjValAs? String "rev" then
          if !rr.isEmpty then fs := fs ++ [("repoRev", .str rr)]
        if let .ok dObj := myRepo.getObjVal? "data" then
          fs := fs ++ [("data", dObj)]
      return Lean.Json.mkObj fs
    let mut outFields : List (String × Lean.Json) := [("spaces", .arr views.toArray)]
    if afterCur.length > limit then
      if let some lastSp := page.getLast? then
        if let .ok lastUri := lastSp.getObjValAs? String "space" then
          outFields := outFields ++ [("cursor", .str lastUri)]
    return HttpResponse.json 200 (Lean.Json.mkObj outFields)

  /- ### Memberspace Management (`com.atproto.memberspace.*`) -/
  | "com.atproto.memberspace.listMembers" =>
    let .ok ctx := authRes | return authFailureToResponse (match authRes with | .error f => f | .ok _ => .missing)
    let some spaceUri := req.query? "space"
      | return HttpResponse.xrpcError 400 "InvalidRequest" "missing 'space'"
    let limit := Nat.min 1000 (Nat.max 1 ((req.queryNat? "limit").getD 100))
    let cursorOpt := req.query? "cursor"
    let some spaceObj := st.spacesStore.get? spaceUri
      | return HttpResponse.xrpcError 404 "SpaceNotFound" "Space not found"
    if (spaceObj.getObjValAs? String "authorityDid").toOption != some ctx.account.did then
      return HttpResponse.xrpcError 403 "NotAuthorized" "Only the space authority can list members"
    if getPolicyType (spaceObj.getObjValD "policy") != some "com.atproto.memberspace.policy" then
      return HttpResponse.xrpcError 400 "PolicyMismatch" "Space does not have a memberspace policy"
    let members := ((spaceObj.getObjValD "members").getArr?.toOption.getD #[]).toList
    let afterCur : List Lean.Json :=
      match cursorOpt with
      | none => members
      | some cur => (members.dropWhile (fun (m : Lean.Json) => (m.getObjValAs? String "did").toOption != some cur)).drop 1
    let page := afterCur.take limit
    let mut fields : List (String × Lean.Json) := [("members", .arr page.toArray)]
    if afterCur.length > limit then
      if let some lastM := page.getLast? then
        if let .ok lastDid := lastM.getObjValAs? String "did" then
          fields := fields ++ [("cursor", .str lastDid)]
    return HttpResponse.json 200 (Lean.Json.mkObj fields)

  | "com.atproto.memberspace.putMembers" =>
    let .ok ctx := authRes | return authFailureToResponse (match authRes with | .error f => f | .ok _ => .missing)
    let j ← match req.jsonBody with
      | .ok v => pure v
      | .error e => return HttpResponse.xrpcError 400 "InvalidRequest" e
    let some spaceUri := (j.getObjValAs? String "space").toOption
      | return HttpResponse.xrpcError 400 "InvalidRequest" "missing 'space'"
    let some incomingArr := (j.getObjValD "members").getArr?.toOption
      | return HttpResponse.xrpcError 400 "InvalidRequest" "missing 'members' array"
    if incomingArr.size > 100 then
      return HttpResponse.xrpcError 400 "InvalidRequest" "putMembers exceeds maximum batch size of 100"
    let mut normalizedIncoming : List Lean.Json := []
    for m in incomingArr do
      let some mDid := (m.getObjValAs? String "did").toOption
        | return HttpResponse.xrpcError 400 "InvalidRequest" "member entry missing 'did'"
      if !Syntax.isValidDid mDid then
        return HttpResponse.xrpcError 400 "InvalidRequest" s!"Invalid member DID '{mDid}'"
      let canRead := (m.getObjValAs? Bool "read").toOption.getD true
      let canWrite := (m.getObjValAs? Bool "write").toOption.getD false
      normalizedIncoming := normalizedIncoming ++ [Lean.Json.mkObj [
        ("did", .str mDid),
        ("read", .bool canRead),
        ("write", .bool canWrite)
      ]]
    let res ← stMutex.atomically do
      let s ← get
      let some spaceObj := s.spacesStore.get? spaceUri
        | return Except.error (404, "SpaceNotFound", "Space not found")
      if (spaceObj.getObjValAs? String "authorityDid").toOption != some ctx.account.did then
        return Except.error (403, "NotAuthorized", "Only the space authority can modify members")
      if getPolicyType (spaceObj.getObjValD "policy") != some "com.atproto.memberspace.policy" then
        return Except.error (400, "PolicyMismatch", "Space does not have a memberspace policy")
      let mut curMembers := ((spaceObj.getObjValD "members").getArr?.toOption.getD #[]).toList
      for nm in normalizedIncoming do
        let nmDid := (nm.getObjValAs? String "did").toOption.getD ""
        curMembers := (curMembers.filter (fun em => (em.getObjValAs? String "did").toOption != some nmDid)) ++ [nm]
      let updated := upsertJsonObjField spaceObj "members" (.arr curMembers.toArray)
      let newMap := s.spacesStore.insert spaceUri updated
      set { s with spacesStore := newMap }
      saveSpacesStore s.config.dataDir newMap
      return Except.ok ()
    match res with
    | .error (c, n, m) => return HttpResponse.xrpcError c n m
    | .ok () => return HttpResponse.json 200 (Lean.Json.mkObj [])

  | "com.atproto.memberspace.removeMembers" =>
    let .ok ctx := authRes | return authFailureToResponse (match authRes with | .error f => f | .ok _ => .missing)
    let j ← match req.jsonBody with
      | .ok v => pure v
      | .error e => return HttpResponse.xrpcError 400 "InvalidRequest" e
    let some spaceUri := (j.getObjValAs? String "space").toOption
      | return HttpResponse.xrpcError 400 "InvalidRequest" "missing 'space'"
    let some removeDids := (j.getObjVal? "dids").toOption.bind Lexicon.jsonStringArray?
      | return HttpResponse.xrpcError 400 "InvalidRequest" "missing 'dids' array"
    let res ← stMutex.atomically do
      let s ← get
      let some spaceObj := s.spacesStore.get? spaceUri
        | return Except.error (404, "SpaceNotFound", "Space not found")
      if (spaceObj.getObjValAs? String "authorityDid").toOption != some ctx.account.did then
        return Except.error (403, "NotAuthorized", "Only the space authority can remove members")
      if getPolicyType (spaceObj.getObjValD "policy") != some "com.atproto.memberspace.policy" then
        return Except.error (400, "PolicyMismatch", "Space does not have a memberspace policy")
      let curMembers := ((spaceObj.getObjValD "members").getArr?.toOption.getD #[]).toList
      let remaining := curMembers.filter fun em =>
        let d := (em.getObjValAs? String "did").toOption.getD ""
        !removeDids.any (· == d)
      let updated := upsertJsonObjField spaceObj "members" (.arr remaining.toArray)
      let newMap := s.spacesStore.insert spaceUri updated
      set { s with spacesStore := newMap }
      saveSpacesStore s.config.dataDir newMap
      return Except.ok ()
    match res with
    | .error (c, n, m) => return HttpResponse.xrpcError c n m
    | .ok () => return HttpResponse.json 200 (Lean.Json.mkObj [])

  /- ### Space Repo Record Mutations (`createRecord`, `putRecord`, `deleteRecord`, `applyWrites`, `clearRecords`) -/
  | "com.atproto.space.createRecord" =>
    let .ok ctx := authRes | return authFailureToResponse (match authRes with | .error f => f | .ok _ => .missing)
    let j ← match req.jsonBody with
      | .ok v => pure v
      | .error e => return HttpResponse.xrpcError 400 "InvalidRequest" e
    let some spaceUri := (j.getObjValAs? String "space").toOption
      | return HttpResponse.xrpcError 400 "InvalidRequest" "missing 'space'"
    let some repoDid := (j.getObjValAs? String "repo").toOption
      | return HttpResponse.xrpcError 400 "InvalidRequest" "missing 'repo'"
    let some collection := (j.getObjValAs? String "collection").toOption
      | return HttpResponse.xrpcError 400 "InvalidRequest" "missing 'collection'"
    if repoDid != ctx.account.did then
      return HttpResponse.xrpcError 403 "NotAuthorized" "Cannot write to another user's space repo"
    if !Syntax.isValidNsid collection then
      return HttpResponse.xrpcError 400 "InvalidRequest" s!"Invalid collection NSID '{collection}'"
    let rkeyOpt := (j.getObjValAs? String "rkey").toOption
    if let some rk := rkeyOpt then
      if !Syntax.isValidRkey rk then
        return HttpResponse.xrpcError 400 "InvalidRequest" s!"Invalid rkey '{rk}'"
    let some spaceObj := st.spacesStore.get? spaceUri
      | return HttpResponse.xrpcError 404 "SpaceNotFound" s!"Space '{spaceUri}' not found"
    if !checkSpaceWriteAccess spaceObj ctx.account.did then
      return HttpResponse.xrpcError 403 "NotAuthorized" "Account does not have write permission in this space"
    let validateOpt := (j.getObjValAs? Bool "validate").toOption
    let recJson := ensureSpaceRecordType collection (j.getObjValD "record")
    let valStatus ← match ← validateRepoRecordWrite stMutex collection rkeyOpt recJson validateOpt with
      | .ok vs => pure vs
      | .error (c, n, m) => return HttpResponse.xrpcError c n m
    match ← applySpaceRepoMutations stMutex spaceUri repoDid [("create", collection, rkeyOpt, some recJson, valStatus)] nowUs with
    | .error (c, n, m) => return HttpResponse.xrpcError c n m
    | .ok (results, updatedSpace, notifPayload) =>
      dispatchSpaceNotifications updatedSpace spaceUri notifPayload
      let (_, uri, cid, vs) := results.headD ("create", "", "", valStatus)
      return HttpResponse.json 200 (Lean.Json.mkObj [
        ("uri", .str uri),
        ("cid", .str cid),
        ("validationStatus", .str vs)
      ])

  | "com.atproto.space.putRecord" =>
    let .ok ctx := authRes | return authFailureToResponse (match authRes with | .error f => f | .ok _ => .missing)
    let j ← match req.jsonBody with
      | .ok v => pure v
      | .error e => return HttpResponse.xrpcError 400 "InvalidRequest" e
    let some spaceUri := (j.getObjValAs? String "space").toOption
      | return HttpResponse.xrpcError 400 "InvalidRequest" "missing 'space'"
    let some repoDid := (j.getObjValAs? String "repo").toOption
      | return HttpResponse.xrpcError 400 "InvalidRequest" "missing 'repo'"
    let some collection := (j.getObjValAs? String "collection").toOption
      | return HttpResponse.xrpcError 400 "InvalidRequest" "missing 'collection'"
    let some rkey := (j.getObjValAs? String "rkey").toOption
      | return HttpResponse.xrpcError 400 "InvalidRequest" "missing 'rkey'"
    if repoDid != ctx.account.did then
      return HttpResponse.xrpcError 403 "NotAuthorized" "Cannot write to another user's space repo"
    if !Syntax.isValidNsid collection || !Syntax.isValidRkey rkey then
      return HttpResponse.xrpcError 400 "InvalidRequest" "Invalid collection NSID or rkey"
    let some spaceObj := st.spacesStore.get? spaceUri
      | return HttpResponse.xrpcError 404 "SpaceNotFound" "Space not found"
    if !checkSpaceWriteAccess spaceObj ctx.account.did then
      return HttpResponse.xrpcError 403 "NotAuthorized" "Account does not have write permission in this space"
    let validateOpt := (j.getObjValAs? Bool "validate").toOption
    let recJson := ensureSpaceRecordType collection (j.getObjValD "record")
    let valStatus ← match ← validateRepoRecordWrite stMutex collection (some rkey) recJson validateOpt with
      | .ok vs => pure vs
      | .error (c, n, m) => return HttpResponse.xrpcError c n m
    match ← applySpaceRepoMutations stMutex spaceUri repoDid [("put", collection, some rkey, some recJson, valStatus)] nowUs with
    | .error (c, n, m) => return HttpResponse.xrpcError c n m
    | .ok (results, updatedSpace, notifPayload) =>
      dispatchSpaceNotifications updatedSpace spaceUri notifPayload
      let (_, uri, cid, vs) := results.headD ("put", "", "", valStatus)
      return HttpResponse.json 200 (Lean.Json.mkObj [
        ("uri", .str uri),
        ("cid", .str cid),
        ("validationStatus", .str vs)
      ])

  | "com.atproto.space.deleteRecord" =>
    let .ok ctx := authRes | return authFailureToResponse (match authRes with | .error f => f | .ok _ => .missing)
    let j ← match req.jsonBody with
      | .ok v => pure v
      | .error e => return HttpResponse.xrpcError 400 "InvalidRequest" e
    let some spaceUri := (j.getObjValAs? String "space").toOption
      | return HttpResponse.xrpcError 400 "InvalidRequest" "missing 'space'"
    let some repoDid := (j.getObjValAs? String "repo").toOption
      | return HttpResponse.xrpcError 400 "InvalidRequest" "missing 'repo'"
    let some collection := (j.getObjValAs? String "collection").toOption
      | return HttpResponse.xrpcError 400 "InvalidRequest" "missing 'collection'"
    let some rkey := (j.getObjValAs? String "rkey").toOption
      | return HttpResponse.xrpcError 400 "InvalidRequest" "missing 'rkey'"
    if repoDid != ctx.account.did then
      return HttpResponse.xrpcError 403 "NotAuthorized" "Cannot write to another user's space repo"
    let some spaceObj := st.spacesStore.get? spaceUri
      | return HttpResponse.xrpcError 404 "SpaceNotFound" "Space not found"
    if !checkSpaceWriteAccess spaceObj ctx.account.did then
      return HttpResponse.xrpcError 403 "NotAuthorized" "Account does not have write permission in this space"
    match ← applySpaceRepoMutations stMutex spaceUri repoDid [("delete", collection, some rkey, none, "valid")] nowUs with
    | .error (c, n, m) => return HttpResponse.xrpcError c n m
    | .ok (_, updatedSpace, notifPayload) =>
      dispatchSpaceNotifications updatedSpace spaceUri notifPayload
      return HttpResponse.json 200 (Lean.Json.mkObj [])

  | "com.atproto.space.applyWrites" =>
    let .ok ctx := authRes | return authFailureToResponse (match authRes with | .error f => f | .ok _ => .missing)
    let j ← match req.jsonBody with
      | .ok v => pure v
      | .error e => return HttpResponse.xrpcError 400 "InvalidRequest" e
    let some spaceUri := (j.getObjValAs? String "space").toOption
      | return HttpResponse.xrpcError 400 "InvalidRequest" "missing 'space'"
    let some repoDid := (j.getObjValAs? String "repo").toOption
      | return HttpResponse.xrpcError 400 "InvalidRequest" "missing 'repo'"
    let some writesArr := (j.getObjValD "writes").getArr?.toOption
      | return HttpResponse.xrpcError 400 "InvalidRequest" "missing 'writes' array"
    if repoDid != ctx.account.did then
      return HttpResponse.xrpcError 403 "NotAuthorized" "Cannot write to another user's space repo"
    let some spaceObj := st.spacesStore.get? spaceUri
      | return HttpResponse.xrpcError 404 "SpaceNotFound" "Space not found"
    if !checkSpaceWriteAccess spaceObj ctx.account.did then
      return HttpResponse.xrpcError 403 "NotAuthorized" "Account does not have write permission in this space"
    let validateOpt := (j.getObjValAs? Bool "validate").toOption
    let mut mutations : List (String × String × Option String × Option Lean.Json × String) := []
    for item in writesArr do
      let wType := (item.getObjValAs? String "$type").toOption.getD ""
      let some col := (item.getObjValAs? String "collection").toOption
        | return HttpResponse.xrpcError 400 "InvalidRequest" "write item missing 'collection'"
      if !Syntax.isValidNsid col then
        return HttpResponse.xrpcError 400 "InvalidRequest" s!"Invalid collection '{col}'"
      if wType.endsWith "#create" || wType == "create" then
        let rkOpt := (item.getObjValAs? String "rkey").toOption
        let valJ := ensureSpaceRecordType col (item.getObjValD "value")
        let vs ← match ← validateRepoRecordWrite stMutex col rkOpt valJ validateOpt with
          | .ok v => pure v
          | .error (c, n, m) => return HttpResponse.xrpcError c n m
        mutations := mutations ++ [("create", col, rkOpt, some valJ, vs)]
      else if wType.endsWith "#update" || wType == "update" then
        let some rk := (item.getObjValAs? String "rkey").toOption
          | return HttpResponse.xrpcError 400 "InvalidRequest" "update item missing 'rkey'"
        let valJ := ensureSpaceRecordType col (item.getObjValD "value")
        let vs ← match ← validateRepoRecordWrite stMutex col (some rk) valJ validateOpt with
          | .ok v => pure v
          | .error (c, n, m) => return HttpResponse.xrpcError c n m
        mutations := mutations ++ [("update", col, some rk, some valJ, vs)]
      else if wType.endsWith "#delete" || wType == "delete" then
        let some rk := (item.getObjValAs? String "rkey").toOption
          | return HttpResponse.xrpcError 400 "InvalidRequest" "delete item missing 'rkey'"
        mutations := mutations ++ [("delete", col, some rk, none, "valid")]
      else
        return HttpResponse.xrpcError 400 "InvalidRequest" s!"Unsupported space applyWrites $type '{wType}'"
    match ← applySpaceRepoMutations stMutex spaceUri repoDid mutations nowUs with
    | .error (c, n, m) => return HttpResponse.xrpcError c n m
    | .ok (results, updatedSpace, notifPayload) =>
      dispatchSpaceNotifications updatedSpace spaceUri notifPayload
      let outItems := results.map fun (act, uri, cid, vs) =>
        if act == "create" then
          Lean.Json.mkObj [
            ("$type", .str "com.atproto.space.applyWrites#createResult"),
            ("uri", .str uri),
            ("cid", .str cid),
            ("validationStatus", .str vs)
          ]
        else if act == "update" then
          Lean.Json.mkObj [
            ("$type", .str "com.atproto.space.applyWrites#updateResult"),
            ("uri", .str uri),
            ("cid", .str cid),
            ("validationStatus", .str vs)
          ]
        else
          Lean.Json.mkObj [("$type", .str "com.atproto.space.applyWrites#deleteResult")]
      return HttpResponse.json 200 (Lean.Json.mkObj [("results", .arr outItems.toArray)])

  | "com.atproto.space.clearRecords" =>
    let .ok ctx := authRes | return authFailureToResponse (match authRes with | .error f => f | .ok _ => .missing)
    let j ← match req.jsonBody with
      | .ok v => pure v
      | .error e => return HttpResponse.xrpcError 400 "InvalidRequest" e
    let some spaceUri := (j.getObjValAs? String "space").toOption
      | return HttpResponse.xrpcError 400 "InvalidRequest" "missing 'space'"
    let some repoDid := (j.getObjValAs? String "repo").toOption
      | return HttpResponse.xrpcError 400 "InvalidRequest" "missing 'repo'"
    if repoDid != ctx.account.did then
      return HttpResponse.xrpcError 403 "NotAuthorized" "Cannot clear another user's space repo"
    let some spaceObj := st.spacesStore.get? spaceUri
      | return HttpResponse.xrpcError 404 "SpaceNotFound" "Space not found"
    let existingRecs :=
      match getSpaceRepoObj spaceObj repoDid with
      | some ro => ((ro.getObjValD "records").getArr?.toOption.getD #[]).toList
      | none => []
    let delMuts := existingRecs.filterMap fun r =>
      match (r.getObjValAs? String "collection").toOption, (r.getObjValAs? String "rkey").toOption with
      | some c, some rk => some ("delete", c, some rk, (none : Option Lean.Json), "valid")
      | _, _ => none
    if !delMuts.isEmpty then
      let _ ← applySpaceRepoMutations stMutex spaceUri repoDid delMuts nowUs
    return HttpResponse.json 200 (Lean.Json.mkObj [])

  /- ### Space Repo Reads, Commits, Ops, Blobs & Writers -/
  | "com.atproto.space.getRecord" =>
    let some spaceUri := req.query? "space"
      | return HttpResponse.xrpcError 400 "InvalidRequest" "missing 'space'"
    let some repoDid := req.query? "repo"
      | return HttpResponse.xrpcError 400 "InvalidRequest" "missing 'repo'"
    let some collection := req.query? "collection"
      | return HttpResponse.xrpcError 400 "InvalidRequest" "missing 'collection'"
    let some rkey := req.query? "rkey"
      | return HttpResponse.xrpcError 400 "InvalidRequest" "missing 'rkey'"
    let some spaceObj := st.spacesStore.get? spaceUri
      | return HttpResponse.xrpcError 404 "SpaceNotFound" "Space not found"
    if !checkSpaceReadAccess st req authRes spaceUri spaceObj (some repoDid) nowSec then
      return HttpResponse.xrpcError 403 "NotAuthorized" "Not authorized to read this space"
    let some repoObj := getSpaceRepoObj spaceObj repoDid
      | return HttpResponse.xrpcError 404 "RepoNotFound" "Space repo not found"
    let recs := ((repoObj.getObjValD "records").getArr?.toOption.getD #[]).toList
    let some hit := recs.find? (fun r =>
      (r.getObjValAs? String "collection").toOption == some collection &&
      (r.getObjValAs? String "rkey").toOption == some rkey)
      | return HttpResponse.xrpcError 404 "RecordNotFound" "Record not found in space repo"
    let resp := HttpResponse.json 200 (Lean.Json.mkObj [
      ("uri", .str s!"at://{repoDid}/{collection}/{rkey}"),
      ("cid", .str ((hit.getObjValAs? String "cid").toOption.getD "")),
      ("value", hit.getObjValD "value")
    ])
    return attachSpaceMacIfRequested st req resp

  | "com.atproto.space.listRecords" =>
    let some spaceUri := req.query? "space"
      | return HttpResponse.xrpcError 400 "InvalidRequest" "missing 'space'"
    let some repoDid := req.query? "repo"
      | return HttpResponse.xrpcError 400 "InvalidRequest" "missing 'repo'"
    let colFilter := req.query? "collection"
    let excludeVals := req.query? "excludeValues" == some "true"
    let limit := Nat.min 1000 (Nat.max 1 ((req.queryNat? "limit").getD 50))
    let cursorOpt := req.query? "cursor"
    let some spaceObj := st.spacesStore.get? spaceUri
      | return HttpResponse.xrpcError 404 "SpaceNotFound" "Space not found"
    if !checkSpaceReadAccess st req authRes spaceUri spaceObj (some repoDid) nowSec then
      return HttpResponse.xrpcError 403 "NotAuthorized" "Not authorized to read this space"
    let some repoObj := getSpaceRepoObj spaceObj repoDid
      | return HttpResponse.xrpcError 404 "RepoNotFound" "Space repo not found"
    let allRecs := ((repoObj.getObjValD "records").getArr?.toOption.getD #[]).toList
    let filtered := allRecs.filter fun r =>
      match colFilter with
      | none => true
      | some c => (r.getObjValAs? String "collection").toOption == some c
    let recKeyStr (r : Lean.Json) : String :=
      ((r.getObjValAs? String "collection").toOption.getD "") ++ "/" ++ ((r.getObjValAs? String "rkey").toOption.getD "")
    let afterCur : List Lean.Json :=
      match cursorOpt with
      | none => filtered
      | some cur => (filtered.dropWhile (fun (r : Lean.Json) => recKeyStr r != cur)).drop 1
    let page := afterCur.take limit
    let items := page.map fun r =>
      let col := (r.getObjValAs? String "collection").toOption.getD ""
      let rk  := (r.getObjValAs? String "rkey").toOption.getD ""
      let cid := (r.getObjValAs? String "cid").toOption.getD ""
      let baseFields : List (String × Lean.Json) := [
        ("collection", .str col),
        ("rkey", .str rk),
        ("cid", .str cid)
      ]
      Lean.Json.mkObj (if excludeVals then baseFields else baseFields ++ [("value", r.getObjValD "value")])
    let mut outFields : List (String × Lean.Json) := [("records", .arr items.toArray)]
    if afterCur.length > limit then
      if let some lastR := page.getLast? then
        outFields := outFields ++ [("cursor", .str (recKeyStr lastR))]
    return attachSpaceMacIfRequested st req (HttpResponse.json 200 (Lean.Json.mkObj outFields))

  | "com.atproto.space.getLatestCommit" =>
    let some spaceUri := req.query? "space"
      | return HttpResponse.xrpcError 400 "InvalidRequest" "missing 'space'"
    let some repoDid := req.query? "repo"
      | return HttpResponse.xrpcError 400 "InvalidRequest" "missing 'repo'"
    let some spaceObj := st.spacesStore.get? spaceUri
      | return HttpResponse.xrpcError 404 "SpaceNotFound" "Space not found"
    if !checkSpaceReadAccess st req authRes spaceUri spaceObj (some repoDid) nowSec then
      return HttpResponse.xrpcError 403 "NotAuthorized" "Not authorized to read this space"
    let some repoObj := getSpaceRepoObj spaceObj repoDid
      | return HttpResponse.xrpcError 404 "RepoNotFound" "Space repo not found"
    let rev := (repoObj.getObjValAs? String "rev").toOption.getD (nextSpaceTid none nowUs)
    let recsArr := (repoObj.getObjValD "records").getArr?.toOption.getD #[]
    let commitJson := buildSpaceCommitJson spaceUri repoDid rev (computeSpaceRepoDigest recsArr)
    let resp := HttpResponse.json 200 (Lean.Json.mkObj [("commit", commitJson)])
    return attachSpaceMacIfRequested st req resp

  | "com.atproto.space.listRepoOps" =>
    let some spaceUri := req.query? "space"
      | return HttpResponse.xrpcError 400 "InvalidRequest" "missing 'space'"
    let some repoDid := req.query? "repo"
      | return HttpResponse.xrpcError 400 "InvalidRequest" "missing 'repo'"
    let sinceOpt := req.query? "since"
    let excludeVals := req.query? "excludeValues" == some "true"
    let limit := Nat.min 1000 (Nat.max 1 ((req.queryNat? "limit").getD 100))
    let cursorOpt := req.queryNat? "cursor"
    let some spaceObj := st.spacesStore.get? spaceUri
      | return HttpResponse.xrpcError 404 "SpaceNotFound" "Space not found"
    if !checkSpaceReadAccess st req authRes spaceUri spaceObj (some repoDid) nowSec then
      return HttpResponse.xrpcError 403 "NotAuthorized" "Not authorized to read this space"
    let some repoObj := getSpaceRepoObj spaceObj repoDid
      | return HttpResponse.xrpcError 404 "RepoNotFound" "Space repo not found"
    let allOps := ((repoObj.getObjValD "ops").getArr?.toOption.getD #[]).toList
    let sinceFiltered :=
      match sinceOpt with
      | none => allOps
      | some sRev => allOps.filter fun op =>
        let r := (op.getObjValAs? String "rev").toOption.getD ""
        decide (sRev < r)
    let startIdx := cursorOpt.getD 0
    let remaining := sinceFiltered.drop startIdx
    let page := remaining.take limit
    let mappedOps := page.map fun op =>
      if excludeVals then eraseJsonObjField op "value" else op
    let rev := (repoObj.getObjValAs? String "rev").toOption.getD (nextSpaceTid none nowUs)
    let recsArr := (repoObj.getObjValD "records").getArr?.toOption.getD #[]
    let commitJson := buildSpaceCommitJson spaceUri repoDid rev (computeSpaceRepoDigest recsArr)
    let mut fields : List (String × Lean.Json) := [
      ("ops", .arr mappedOps.toArray),
      ("commit", commitJson)
    ]
    if remaining.length > limit then
      fields := fields ++ [("cursor", .str (toString (startIdx + limit)))]
    return attachSpaceMacIfRequested st req (HttpResponse.json 200 (Lean.Json.mkObj fields))

  | "com.atproto.space.listBlobs" =>
    let some spaceUri := req.query? "space"
      | return HttpResponse.xrpcError 400 "InvalidRequest" "missing 'space'"
    let some repoDid := req.query? "repo"
      | return HttpResponse.xrpcError 400 "InvalidRequest" "missing 'repo'"
    let limit := Nat.min 1000 (Nat.max 1 ((req.queryNat? "limit").getD 500))
    let cursorOpt := req.query? "cursor"
    let some spaceObj := st.spacesStore.get? spaceUri
      | return HttpResponse.xrpcError 404 "SpaceNotFound" "Space not found"
    if !checkSpaceReadAccess st req authRes spaceUri spaceObj (some repoDid) nowSec then
      return HttpResponse.xrpcError 403 "NotAuthorized" "Not authorized to read this space"
    let some repoObj := getSpaceRepoObj spaceObj repoDid
      | return HttpResponse.xrpcError 404 "RepoNotFound" "Space repo not found"
    let recs := ((repoObj.getObjValD "records").getArr?.toOption.getD #[]).toList
    let mut cids : List String := []
    for r in recs do
      if let .ok cv := CborVal.fromJson (r.getObjValD "value") then
        for bc in cv.extractBlobCids do
          let cs := bc.toString
          if !cids.any (· == cs) then cids := cids ++ [cs]
    let afterCur := match cursorOpt with | none => cids | some c => (cids.dropWhile (· != c)).drop 1
    let page := afterCur.take limit
    let mut fields : List (String × Lean.Json) := [("cids", .arr (page.map Lean.Json.str).toArray)]
    if afterCur.length > limit then
      if let some lastC := page.getLast? then
        fields := fields ++ [("cursor", .str lastC)]
    return HttpResponse.json 200 (Lean.Json.mkObj fields)

  | "com.atproto.space.getBlob" =>
    let some spaceUri := req.query? "space"
      | return HttpResponse.xrpcError 400 "InvalidRequest" "missing 'space'"
    let some repoDid := req.query? "repo"
      | return HttpResponse.xrpcError 400 "InvalidRequest" "missing 'repo'"
    let some cidStr := req.query? "cid"
      | return HttpResponse.xrpcError 400 "InvalidRequest" "missing 'cid'"
    let some cid := CID.fromString cidStr
      | return HttpResponse.xrpcError 400 "InvalidRequest" "invalid 'cid'"
    let some spaceObj := st.spacesStore.get? spaceUri
      | return HttpResponse.xrpcError 404 "SpaceNotFound" "Space not found"
    if !checkSpaceReadAccess st req authRes spaceUri spaceObj (some repoDid) nowSec then
      return HttpResponse.xrpcError 403 "NotAuthorized" "Not authorized to read this space"
    let some acc := st.findAccountByDid repoDid
      | return HttpResponse.xrpcError 404 "RepoNotFound" "Account not found"
    if acc.status == some "takendown" then
      return HttpResponse.xrpcError 400 "RepoTakendown" "Account taken down"
    let some bytes ← readBlobFromDisk st.config.dataDir repoDid cid
      | return HttpResponse.xrpcError 404 "BlobNotFound" "Blob not found"
    let mime := ((acc.blobs.find? (·.cid == cid)).map (·.mimeType)).getD "application/octet-stream"
    return HttpResponse.bytes 200 mime bytes

  | "com.atproto.space.listWriters" =>
    let some spaceUri := req.query? "space"
      | return HttpResponse.xrpcError 400 "InvalidRequest" "missing 'space'"
    let cursorOpt := req.query? "cursor"
    let limit := Nat.min 1000 (Nat.max 1 ((req.queryNat? "limit").getD 100))
    let some spaceObj := st.spacesStore.get? spaceUri
      | return HttpResponse.xrpcError 404 "SpaceNotFound" "Space not found"
    if !checkSpaceReadAccess st req authRes spaceUri spaceObj none nowSec then
      return HttpResponse.xrpcError 403 "NotAuthorized" "Not authorized to list writers for this space"
    let writers := ((spaceObj.getObjValD "writers").getArr?.toOption.getD #[]).toList
    let sorted := writers.mergeSort fun a b =>
      let sa := (a.getObjValAs? String "spaceRev").toOption.getD ""
      let sb := (b.getObjValAs? String "spaceRev").toOption.getD ""
      decide (sa < sb)
    let afterCur :=
      match cursorOpt with
      | none => sorted
      | some cur => sorted.filter fun w =>
        let sr := (w.getObjValAs? String "spaceRev").toOption.getD ""
        decide (cur < sr)
    let page := afterCur.take limit
    let mut fields : List (String × Lean.Json) := [("repos", .arr page.toArray)]
    if afterCur.length > limit then
      if let some lastW := page.getLast? then
        if let .ok sr := lastW.getObjValAs? String "spaceRev" then
          fields := fields ++ [("cursor", .str sr)]
    return HttpResponse.json 200 (Lean.Json.mkObj fields)

  | "com.atproto.space.removeWriter" =>
    let .ok ctx := authRes | return authFailureToResponse (match authRes with | .error f => f | .ok _ => .missing)
    let j ← match req.jsonBody with
      | .ok v => pure v
      | .error e => return HttpResponse.xrpcError 400 "InvalidRequest" e
    let some spaceUri := (j.getObjValAs? String "space").toOption
      | return HttpResponse.xrpcError 400 "InvalidRequest" "missing 'space'"
    let some targetRepo := (j.getObjValAs? String "repo").toOption
      | return HttpResponse.xrpcError 400 "InvalidRequest" "missing 'repo'"
    let remRes ← stMutex.atomically do
      let s ← get
      let some spaceObj := s.spacesStore.get? spaceUri
        | return Except.error (404, "SpaceNotFound", "Space not found")
      if (spaceObj.getObjValAs? String "authorityDid").toOption != some ctx.account.did then
        return Except.error (403, "NotAuthorized", "Only the space authority can remove writers")
      let oldWriters := ((spaceObj.getObjValD "writers").getArr?.toOption.getD #[]).toList
      if !oldWriters.any (fun w => (w.getObjValAs? String "repo").toOption == some targetRepo) then
        return Except.ok none
      let prevSrOpt := (spaceObj.getObjValAs? String "spaceRev").toOption
      let newSr := nextSpaceTid prevSrOpt nowUs
      let removedEntry := Lean.Json.mkObj [
        ("$type", .str "com.atproto.space.defs#repoRemoved"),
        ("repo", .str targetRepo),
        ("spaceRev", .str newSr)
      ]
      let updatedWriters := (oldWriters.filter (fun w => (w.getObjValAs? String "repo").toOption != some targetRepo)) ++ [removedEntry]
      let updatedSpace :=
        upsertJsonObjField
          (upsertJsonObjField spaceObj "spaceRev" (.str newSr))
          "writers" (.arr updatedWriters.toArray)
      let newMap := s.spacesStore.insert spaceUri updatedSpace
      set { s with spacesStore := newMap }
      saveSpacesStore s.config.dataDir newMap
      return Except.ok (some (updatedSpace, removedEntry))
    match remRes with
    | .error (c, n, m) => return HttpResponse.xrpcError c n m
    | .ok none => return HttpResponse.json 200 (Lean.Json.mkObj [])
    | .ok (some (updSp, notif)) =>
      dispatchSpaceNotifications updSp spaceUri notif
      return HttpResponse.json 200 (Lean.Json.mkObj [])

  /- ### Space Repo & Space Meta STAR Archive Export / Import (`application/vnd.dasl.star`) -/
  | "com.atproto.space.getRepo" =>
    let some spaceUri := req.query? "space"
      | return HttpResponse.xrpcError 400 "InvalidRequest" "missing 'space'"
    let some repoDid := req.query? "repo"
      | return HttpResponse.xrpcError 400 "InvalidRequest" "missing 'repo'"
    let some spaceObj := st.spacesStore.get? spaceUri
      | return HttpResponse.xrpcError 404 "SpaceNotFound" "Space not found"
    if !checkSpaceReadAccess st req authRes spaceUri spaceObj (some repoDid) nowSec then
      return HttpResponse.xrpcError 403 "NotAuthorized" "Not authorized to export this space repo"
    let some repoObj := getSpaceRepoObj spaceObj repoDid
      | return HttpResponse.xrpcError 404 "RepoNotFound" "Space repo not found"
    let starEnvelope := Lean.Json.mkObj [
      ("format", .str "dasl.star.repo.v1"),
      ("space", .str spaceUri),
      ("repo", .str repoDid),
      ("repoState", repoObj)
    ]
    let resp := HttpResponse.bytes 200 "application/vnd.dasl.star" starEnvelope.compress.toUTF8
    return attachSpaceMacIfRequested st req resp

  | "com.atproto.space.importRepo" =>
    let .ok ctx := authRes | return authFailureToResponse (match authRes with | .error f => f | .ok _ => .missing)
    let archiveJson ← match Lean.Json.parse (String.fromUTF8Lossy req.body) with
      | .ok v => pure v
      | .error _ => return HttpResponse.xrpcError 400 "InvalidRepoFile" "Malformed STAR repository archive"
    if (archiveJson.getObjValAs? String "format").toOption != some "dasl.star.repo.v1" then
      return HttpResponse.xrpcError 400 "InvalidRepoFile" "Invalid STAR repository header"
    let some spaceUri := (archiveJson.getObjValAs? String "space").toOption
      | return HttpResponse.xrpcError 400 "InvalidRepoFile" "Missing space in STAR archive"
    let some repoDid := (archiveJson.getObjValAs? String "repo").toOption
      | return HttpResponse.xrpcError 400 "InvalidRepoFile" "Missing repo in STAR archive"
    if repoDid != ctx.account.did then
      return HttpResponse.xrpcError 400 "RepoMismatch" "STAR archive repo does not belong to authenticated account"
    let repoState := archiveJson.getObjValD "repoState"
    let impRes ← stMutex.atomically do
      let s ← get
      match s.spacesStore.get? spaceUri with
      | none =>
        if let some (authDid, _, _) := parseSpaceRefParts spaceUri then
          if authDid == ctx.account.did then
            return Except.error (400, "SpaceNotFound", "Authority must call importSpaceMeta before importRepo")
        return Except.error (404, "SpaceNotFound", "Space not found")
      | some spaceObj =>
        let updatedRepos := upsertJsonObjField (spaceObj.getObjValD "repos") repoDid repoState
        let updatedSpace := upsertJsonObjField spaceObj "repos" updatedRepos
        let newMap := s.spacesStore.insert spaceUri updatedSpace
        set { s with spacesStore := newMap }
        saveSpacesStore s.config.dataDir newMap
        return Except.ok ()
    match impRes with
    | .error (c, n, m) => return HttpResponse.xrpcError c n m
    | .ok () => return HttpResponse.json 200 (Lean.Json.mkObj [])

  | "com.atproto.space.exportSpaceMeta" =>
    let .ok ctx := authRes | return authFailureToResponse (match authRes with | .error f => f | .ok _ => .missing)
    let some spaceUri := req.query? "space"
      | return HttpResponse.xrpcError 400 "InvalidRequest" "missing 'space'"
    let some spaceObj := st.spacesStore.get? spaceUri
      | return HttpResponse.xrpcError 404 "SpaceNotFound" "Space not found"
    if (spaceObj.getObjValAs? String "authorityDid").toOption != some ctx.account.did then
      return HttpResponse.xrpcError 403 "NotAuthorized" "Only the space authority can export space metadata"
    let metaEnvelope := Lean.Json.mkObj [
      ("format", .str "dasl.star.meta.v1"),
      ("space", .str spaceUri),
      ("meta", eraseJsonObjField spaceObj "repos")
    ]
    return HttpResponse.bytes 200 "application/vnd.dasl.star" metaEnvelope.compress.toUTF8

  | "com.atproto.space.importSpaceMeta" =>
    let .ok ctx := authRes | return authFailureToResponse (match authRes with | .error f => f | .ok _ => .missing)
    let metaEnvelope ← match Lean.Json.parse (String.fromUTF8Lossy req.body) with
      | .ok v => pure v
      | .error _ => return HttpResponse.xrpcError 400 "InvalidSpaceMeta" "Malformed STAR space metadata archive"
    if (metaEnvelope.getObjValAs? String "format").toOption != some "dasl.star.meta.v1" then
      return HttpResponse.xrpcError 400 "InvalidSpaceMeta" "Invalid STAR metadata header"
    let some spaceUri := (metaEnvelope.getObjValAs? String "space").toOption
      | return HttpResponse.xrpcError 400 "InvalidSpaceMeta" "Missing space URI"
    let metaObj := metaEnvelope.getObjValD "meta"
    if (metaObj.getObjValAs? String "authorityDid").toOption != some ctx.account.did then
      return HttpResponse.xrpcError 403 "NotAuthorized" "Space authority does not match authenticated account"
    if !isSupportedSpacePolicy (metaObj.getObjValD "policy") then
      return HttpResponse.xrpcError 400 "UnsupportedPolicy" "Unsupported space policy in imported metadata"
    stMutex.atomically do
      let s ← get
      let existingRepos :=
        match s.spacesStore.get? spaceUri with
        | some ex => ex.getObjValD "repos"
        | none => Lean.Json.mkObj []
      let fullDoc := upsertJsonObjField metaObj "repos" existingRepos
      let newMap := s.spacesStore.insert spaceUri fullDoc
      set { s with spacesStore := newMap }
      saveSpacesStore s.config.dataDir newMap
    return HttpResponse.json 200 (Lean.Json.mkObj [])

  /- ### Delegation Tokens, Sync Authorization & Webhook Notifications -/
  | "com.atproto.space.getDelegationToken" =>
    let .ok ctx := authRes | return authFailureToResponse (match authRes with | .error f => f | .ok _ => .missing)
    let some spaceUri := req.query? "space"
      | return HttpResponse.xrpcError 400 "InvalidRequest" "missing 'space'"
    if !Lexicon.isValidSpaceRef spaceUri then
      return HttpResponse.xrpcError 400 "InvalidRequest" s!"Invalid space-ref '{spaceUri}'"
    let jti := toHex (← randomBytes 16)
    let tok := signJwtHS256 st.jwtSecret "space-delegation+jwt" (Lean.Json.mkObj [
      ("scope", .str "com.atproto.space.delegate"),
      ("sub", .str ctx.account.did),
      ("space", .str spaceUri),
      ("iat", .num (Lean.JsonNumber.fromNat nowSec)),
      ("exp", .num (Lean.JsonNumber.fromNat (nowSec + 900))),
      ("jti", .str jti)
    ])
    return HttpResponse.json 200 (Lean.Json.mkObj [("token", .str tok)])

  | "com.atproto.space.authorizeSpaceSync" =>
    let j ← match req.jsonBody with
      | .ok v => pure v
      | .error e => return HttpResponse.xrpcError 400 "InvalidRequest" e
    let some spaceUri := (j.getObjValAs? String "space").toOption
      | return HttpResponse.xrpcError 400 "InvalidRequest" "missing 'space'"
    let some credKey := (j.getObjValAs? String "credentialKey").toOption
      | return HttpResponse.xrpcError 400 "InvalidRequest" "missing 'credentialKey'"
    let some spaceObj := st.spacesStore.get? spaceUri
      | return HttpResponse.xrpcError 404 "SpaceNotFound" "Space not found"

    -- Determine whether caller is authorized via delegationToken, direct auth, or publicRead
    let mut authorized := checkSpaceReadAccess st req authRes spaceUri spaceObj none nowSec
    if let some delTok := (j.getObjValAs? String "delegationToken").toOption then
      match verifyJwtHS256 st.jwtSecret delTok nowSec none with
      | .error _ => return HttpResponse.xrpcError 401 "InvalidDelegationToken" "Delegation token is invalid or expired"
      | .ok payload =>
        if (payload.getObjValAs? String "scope").toOption != some "com.atproto.space.delegate" ||
           (payload.getObjValAs? String "space").toOption != some spaceUri then
          return HttpResponse.xrpcError 401 "InvalidDelegationToken" "Delegation token scope or space mismatch"
        let delegatedDid := (payload.getObjValAs? String "sub").toOption.getD ""
        let fakeAuth : Except AuthFailure AuthContext :=
          match st.findAccountByDid delegatedDid with
          | some acc => .ok { account := acc }
          | none => .error (.remoteServiceAuth delegatedDid)
        if checkSpaceReadAccess st req fakeAuth spaceUri spaceObj none nowSec then
          authorized := true
        else
          return HttpResponse.xrpcError 403 "AccountNotAuthorized" "Delegated account is not authorized to read this space"

    if !authorized then
      return HttpResponse.xrpcError 403 "NotAuthorized" "Not authorized to sync this space"

    -- Optional sync notification endpoint confirmation (`confirmRegistration`)
    if let .ok notifyObj := j.getObjVal? "notify" then
      if !notifyObj.isNull then
        let some ep := (notifyObj.getObjValAs? String "endpoint").toOption
          | return HttpResponse.xrpcError 400 "InvalidRequest" "notify.endpoint is required"
        let some nTok := (notifyObj.getObjValAs? String "token").toOption
          | return HttpResponse.xrpcError 400 "InvalidRequest" "notify.token is required"
        let challenge := toHex (← randomBytes 16)
        let confirmUrl := (if ep.endsWith "/" then (ep.dropEnd 1).toString else ep) ++ "/xrpc/com.atproto.space.confirmRegistration"
        let confirmBody := (Lean.Json.mkObj [
          ("space", .str spaceUri),
          ("token", .str nTok),
          ("challenge", .str challenge)
        ]).compress.toUTF8
        match ← httpClientRequest "POST" confirmUrl [("Content-Type", "application/json")] confirmBody true 5000 with
        | .error _ =>
          return HttpResponse.xrpcError 400 "RegistrationNotConfirmed" "Failed to reach notify endpoint for confirmRegistration"
        | .ok cResp =>
          let echoed :=
            match Lean.Json.parse (String.fromUTF8Lossy cResp.body) with
            | .ok cj => (cj.getObjValAs? String "challenge").toOption
            | .error _ => none
          if cResp.status != 200 || echoed != some challenge then
            return HttpResponse.xrpcError 400 "RegistrationNotConfirmed" "Notify endpoint did not echo challenge"
        stMutex.atomically do
          let s ← get
          if let some liveSp := s.spacesStore.get? spaceUri then
            let oldSubs := ((liveSp.getObjValD "notifySubs").getArr?.toOption.getD #[]).toList
            let subEntry := Lean.Json.mkObj [("endpoint", .str ep), ("token", .str nTok)]
            let mergedSubs := (oldSubs.filter fun x =>
              !((x.getObjValAs? String "endpoint").toOption == some ep &&
                (x.getObjValAs? String "token").toOption == some nTok)) ++ [subEntry]
            let updSp := upsertJsonObjField liveSp "notifySubs" (.arr mergedSubs.toArray)
            let newMap := s.spacesStore.insert spaceUri updSp
            set { s with spacesStore := newMap }
            saveSpacesStore s.config.dataDir newMap

    let credJti := toHex (← randomBytes 16)
    let credential := signJwtHS256 st.jwtSecret "space-cred+jwt" (Lean.Json.mkObj [
      ("scope", .str "com.atproto.space.sync"),
      ("space", .str spaceUri),
      ("cnf", .str credKey),
      ("iat", .num (Lean.JsonNumber.fromNat nowSec)),
      ("exp", .num (Lean.JsonNumber.fromNat (nowSec + 3600))),
      ("jti", .str credJti)
    ])
    let mut outFields : List (String × Lean.Json) := [("credential", .str credential)]
    if let .ok sr := spaceObj.getObjValAs? String "spaceRev" then
      if !sr.isEmpty then outFields := outFields ++ [("spaceRev", .str sr)]
    return HttpResponse.json 200 (Lean.Json.mkObj outFields)

  | "com.atproto.space.confirmRegistration" =>
    let j ← match req.jsonBody with
      | .ok v => pure v
      | .error e => return HttpResponse.xrpcError 400 "InvalidRequest" e
    let some challenge := (j.getObjValAs? String "challenge").toOption
      | return HttpResponse.xrpcError 400 "InvalidRequest" "missing 'challenge'"
    return HttpResponse.json 200 (Lean.Json.mkObj [("challenge", .str challenge)])

  | "com.atproto.space.notifyCredentialsRevoked" =>
    let j ← match req.jsonBody with
      | .ok v => pure v
      | .error e => return HttpResponse.xrpcError 400 "InvalidRequest" e
    let some credIds := (j.getObjVal? "credentials").toOption.bind Lexicon.jsonStringArray?
      | return HttpResponse.xrpcError 400 "InvalidRequest" "missing 'credentials' array"
    stMutex.atomically do
      let s ← get
      let mut revMap := s.revokedSpaceJtis
      for jti in credIds do
        if !jti.isEmpty then
          revMap := revMap.insert jti nowSec
      let s' := { s with revokedSpaceJtis := revMap }
      set s'
      saveServerMeta s'
    return HttpResponse.json 200 (Lean.Json.mkObj [])

  | "com.atproto.space.notifyRepoUpdate" =>
    let j ← match req.jsonBody with
      | .ok v => pure v
      | .error e => return HttpResponse.xrpcError 400 "InvalidRequest" e
    let some spaceUri := (j.getObjValAs? String "space").toOption
      | return HttpResponse.xrpcError 400 "InvalidRequest" "missing 'space'"
    let some repoDid := (j.getObjValAs? String "repo").toOption
      | return HttpResponse.xrpcError 400 "InvalidRequest" "missing 'repo'"
    let some repoRev := (j.getObjValAs? String "repoRev").toOption
      | return HttpResponse.xrpcError 400 "InvalidRequest" "missing 'repoRev'"
    let dataObj := j.getObjValD "data"
    let updRes ← stMutex.atomically do
      let s ← get
      let some spaceObj := s.spacesStore.get? spaceUri
        | return Except.error (404, "SpaceNotFound", "Space not found")
      let prevSrOpt := (spaceObj.getObjValAs? String "spaceRev").toOption
      let newSr := nextSpaceTid prevSrOpt nowUs
      let writerEntry := Lean.Json.mkObj [
        ("$type", .str "com.atproto.space.defs#repoWrite"),
        ("repo", .str repoDid),
        ("repoRev", .str repoRev),
        ("data", dataObj),
        ("spaceRev", .str newSr)
      ]
      let oldWriters := ((spaceObj.getObjValD "writers").getArr?.toOption.getD #[]).toList
      let updatedWriters := (oldWriters.filter (fun w => (w.getObjValAs? String "repo").toOption != some repoDid)) ++ [writerEntry]
      let updatedSpace :=
        upsertJsonObjField
          (upsertJsonObjField spaceObj "spaceRev" (.str newSr))
          "writers" (.arr updatedWriters.toArray)
      let newMap := s.spacesStore.insert spaceUri updatedSpace
      set { s with spacesStore := newMap }
      saveSpacesStore s.config.dataDir newMap
      return Except.ok (updatedSpace, writerEntry)
    match updRes with
    | .error (c, n, m) => return HttpResponse.xrpcError c n m
    | .ok (updSp, notif) =>
      dispatchSpaceNotifications updSp spaceUri notif
      return HttpResponse.json 200 (Lean.Json.mkObj [])

  | "com.atproto.space.notifySpaceUpdate" =>
    return HttpResponse.json 200 (Lean.Json.mkObj [])

  | _ =>
    return HttpResponse.xrpcError 501 "MethodNotImplemented" s!"Spaces XRPC method '{nsid}' is not implemented"

end LeanPDS.Server
