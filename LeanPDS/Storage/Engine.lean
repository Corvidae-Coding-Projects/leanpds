import Std.Sync.Mutex
import Lean.Data.Json
import LeanPDS.Net.Socket
import LeanPDS.Crypto.ByteUtils
import LeanPDS.Crypto.Sha256
import LeanPDS.Crypto.Encoding
import LeanPDS.Crypto.EC
import LeanPDS.Crypto.Jwt
import LeanPDS.ATProto.CID
import LeanPDS.ATProto.TID
import LeanPDS.ATProto.DagCbor
import LeanPDS.ATProto.CAR
import LeanPDS.ATProto.MST
import LeanPDS.ATProto.Commit
import LeanPDS.ATProto.RepoEngine

namespace LeanPDS.Storage

open System
open LeanPDS.Crypto
open LeanPDS.ATProto

structure PdsConfig where
  host           : String := "0.0.0.0"
  port           : UInt16 := 2583
  hostname       : String := "localhost"
  publicUrl      : String := "http://localhost:2583"
  serviceDid     : String := "did:web:localhost"
  availableDomains : List String := [".localhost", ".test", ".pds.local"]
  dataDir        : FilePath := "./data"
  plcUrl         : String := "https://plc.directory"
  publishPlc     : Bool := false
  appViewUrl     : String := "https://api.bsky.app"
  appViewDid     : String := "did:web:api.bsky.app"
  relayUrl       : String := "https://bsky.network"
  notifyRelay    : Bool := false
  inviteRequired : Bool := false
  adminPassword  : String := "admin"

structure AppPasswordRecord where
  name       : String
  saltHex    : String
  hashHex    : String
  createdAt  : String
  privileged : Bool := false
  deriving Inhabited

structure BlobMeta where
  cid        : CID
  mimeType   : String
  size       : Nat
  uploadedAt : String
  referenced : Bool := false
  deriving Inhabited

structure AccountRecord where
  did             : String
  handle          : String
  email           : String
  emailConfirmed  : Bool := true
  passwordSaltHex : String
  passwordHashHex : String
  signingKey      : KeyPair
  rotationKey     : KeyPair
  didDoc          : Lean.Json
  plcLastOpCid    : Option CID := none
  plcOps          : List Lean.Json := []
  active          : Bool := true
  status          : Option String := none
  createdAt       : String
  repo            : PureRepoState
  preferences     : Lean.Json := .arr #[]
  appPasswords    : List AppPasswordRecord := []
  blobs           : List BlobMeta := []

structure InviteCodeRecord where
  code          : String
  availableUses : Nat
  uses          : List (String × String) -- (usedByDid, usedAt)
  createdBy     : String
  createdAt     : String
  disabled      : Bool := false
  deriving Inhabited

structure SessionRecord where
  accessJti     : String
  refreshJti    : String
  did           : String
  isAppPassword : Bool := false
  appPassName   : Option String := none
  createdAtSec  : Nat
  revoked       : Bool := false
  deriving Inhabited

structure OAuthParRecord where
  requestUri          : String
  clientId            : String
  redirectUri         : String
  scope               : String
  state               : String
  codeChallenge       : String
  codeChallengeMethod : String
  dpopJkt             : String
  loginHint           : Option String
  createdAtSec        : Nat
  deriving Inhabited

structure OAuthCodeRecord where
  code          : String
  did           : String
  clientId      : String
  redirectUri   : String
  scope         : String
  codeChallenge : String
  dpopJkt       : String
  createdAtSec  : Nat
  deriving Inhabited

structure OAuthSessionRecord where
  accessToken  : String
  refreshToken : String
  did          : String
  clientId     : String
  scope        : String
  dpopJkt      : String
  expiresAtSec : Nat
  revoked      : Bool := false
  deriving Inhabited

structure PdsState where
  config        : PdsConfig
  jwtSecret     : ByteArray
  oauthKey      : KeyPair
  dpopNonceSeed : ByteArray
  nextSeq       : Nat := 1
  accounts      : List AccountRecord := []
  invites       : List InviteCodeRecord := []
  sessions      : List SessionRecord := []
  oauthPars     : List OAuthParRecord := []
  oauthCodes    : List OAuthCodeRecord := []
  oauthSessions : List OAuthSessionRecord := []
  didCache      : List (String × Lean.Json) := []
  firehoseLog   : Array (Nat × ByteArray) := #[]

/-! ## ISO-8601 UTC Timestamp Formatting in Pure Lean -/

private def isLeapYear (y : Nat) : Bool :=
  (y % 4 == 0 && y % 100 != 0) || (y % 400 == 0)

private def pad2 (n : Nat) : String :=
  if n < 10 then s!"0{n}" else toString n

private def pad3 (n : Nat) : String :=
  if n < 10 then s!"00{n}" else if n < 100 then s!"0{n}" else toString n

/-- Convert Unix microseconds to ISO-8601 UTC string `YYYY-MM-DDTHH:MM:SS.mmmZ` (Howard Hinnant civil-from-days algorithm). -/
def formatIso8601Micros (micros : UInt64) : String :=
  let totalSec := (micros / 1000000).toNat
  let millis := ((micros % 1000000) / 1000).toNat
  let daysSinceEpoch := totalSec / 86400
  let secOfDay := totalSec % 86400
  let hour := secOfDay / 3600
  let minute := (secOfDay % 3600) / 60
  let second := secOfDay % 60
  -- Hinnant civil_from_days
  let z := daysSinceEpoch + 719468
  let era := z / 146097
  let doe := z - era * 146097
  let yoe := (doe - doe / 1460 + doe / 36524 - doe / 146096) / 365
  let yBase := yoe + era * 400
  let doy := doe - (365 * yoe + yoe / 4 - yoe / 100)
  let mp := (5 * doy + 2) / 153
  let day := doy - (153 * mp + 2) / 5 + 1
  let month := if mp < 10 then mp + 3 else mp - 9
  let year := if month <= 2 then yBase + 1 else yBase
  s!"{year}-{pad2 month}-{pad2 day}T{pad2 hour}:{pad2 minute}:{pad2 second}.{pad3 millis}Z"

def nowIso8601 : IO (UInt64 × String) := do
  let us ← LeanPDS.Net.nowMicros
  return (us, formatIso8601Micros us)

/-! ## Password Hashing & DPoP Rotating Nonce Helpers -/

def passwordIterations : Nat := 10000

def hashPasswordWithSalt (password : String) (salt : ByteArray) : ByteArray :=
  pbkdf2Sha256 password.toUTF8 salt passwordIterations 32

def createPasswordHash (password : String) : IO (String × String) := do
  let salt ← randomBytes 16
  let digest := hashPasswordWithSalt password salt
  return (toHex salt, toHex digest)

def verifyPasswordHash (password saltHex expectedHashHex : String) : Bool :=
  match fromHex saltHex, fromHex expectedHashHex with
  | some salt, some expected =>
    let computed := hashPasswordWithSalt password salt
    ctEq computed expected
  | _, _ => false

/-- Time-bucketed stateless HMAC-SHA256 DPoP nonce (valid across current & previous 5-minute window). -/
def currentDpopNonce (seed : ByteArray) (nowSec : Nat) : String :=
  let bucket := nowSec / 300
  let mac := hmacSha256 seed (pushU64BE ByteArray.empty bucket.toUInt64)
  base64UrlEncode (mac.extract 0 16)

def isValidDpopNonce (seed : ByteArray) (nowSec : Nat) (nonce : String) : Bool :=
  let bNow := nowSec / 300
  let n0 := base64UrlEncode ((hmacSha256 seed (pushU64BE ByteArray.empty bNow.toUInt64)).extract 0 16)
  let nPrev :=
    if bNow > 0 then
      base64UrlEncode ((hmacSha256 seed (pushU64BE ByteArray.empty (bNow - 1).toUInt64)).extract 0 16)
    else n0
  ctEq nonce.toUTF8 n0.toUTF8 || ctEq nonce.toUTF8 nPrev.toUTF8

/-! ## Pure Lean Crash-Safe Disk Persistence (Blocks, Blobs, Firehose WAL & Atomic State Snapshot) -/

def ensureDataDirs (dataDir : FilePath) : IO Unit := do
  IO.FS.createDirAll dataDir
  IO.FS.createDirAll (dataDir / "blocks")
  IO.FS.createDirAll (dataDir / "blobs")

def blockFilePath (dataDir : FilePath) (c : CID) : FilePath :=
  let s := c.toString
  let shard := (s.take 6).toString
  dataDir / "blocks" / shard / s!"{s}.blk"

def persistBlocksToDisk (dataDir : FilePath) (blks : List (CID × ByteArray)) : IO Unit := do
  for (cid, bytes) in blks do
    let p := blockFilePath dataDir cid
    if let some parent := p.parent then
      IO.FS.createDirAll parent
    if !(← p.pathExists) then
      IO.FS.writeBinFile p bytes

def loadBlockFromDisk (dataDir : FilePath) (c : CID) : IO (Option ByteArray) := do
  let p := blockFilePath dataDir c
  if ← p.pathExists then
    let b ← IO.FS.readBinFile p
    return some b
  else
    return none

def blobFilePath (dataDir : FilePath) (did : String) (c : CID) : FilePath :=
  let safeDid := (did.replace ":" "_").replace "/" "_"
  dataDir / "blobs" / safeDid / c.toString

def saveBlobToDisk (dataDir : FilePath) (did : String) (c : CID) (bytes : ByteArray) : IO Unit := do
  let p := blobFilePath dataDir did c
  if let some parent := p.parent then
    IO.FS.createDirAll parent
  IO.FS.writeBinFile p bytes

def readBlobFromDisk (dataDir : FilePath) (did : String) (c : CID) : IO (Option ByteArray) := do
  let p := blobFilePath dataDir did c
  if ← p.pathExists then
    return some (← IO.FS.readBinFile p)
  else
    return none

/-- Append a firehose event frame to `firehose.wal`: `[u64_be(seq) || u32_be(len) || frameBytes]`. -/
def appendFirehoseWal (dataDir : FilePath) (seq : Nat) (frame : ByteArray) : IO Unit := do
  let walPath := dataDir / "firehose.wal"
  let mut entry := ByteArray.emptyWithCapacity (12 + frame.size)
  entry := pushU64BE entry seq.toUInt64
  entry := pushU32BE entry frame.size.toUInt32
  entry := entry ++ frame
  IO.FS.withFile walPath .append fun h => do
    h.write entry
    h.flush

/-- Replay `firehose.wal` from disk on startup. -/
def loadFirehoseWal (dataDir : FilePath) : IO (Array (Nat × ByteArray)) := do
  let walPath := dataDir / "firehose.wal"
  if !(← walPath.pathExists) then
    return #[]
  let raw ← IO.FS.readBinFile walPath
  let mut off := 0
  let mut out : Array (Nat × ByteArray) := #[]
  while off + 12 <= raw.size do
    let seq := (readU64BE raw off).toNat
    let len := (readU32BE raw (off + 8)).toNat
    if off + 12 + len > raw.size then
      break
    let frame := raw.extract (off + 12) (off + 12 + len)
    out := out.push (seq, frame)
    off := off + 12 + len
  return out

/-! ## JSON Serialization of `AccountRecord`, `InviteCodeRecord` & Snapshot -/

private def curveToStr : Curve → String
  | .secp256k1 => "secp256k1"
  | .p256      => "p256"

private def strToCurve : String → Curve
  | "p256" => .p256
  | _      => .secp256k1

private def appPassToJson (ap : AppPasswordRecord) : Lean.Json :=
  Lean.Json.mkObj [
    ("name", .str ap.name),
    ("saltHex", .str ap.saltHex),
    ("hashHex", .str ap.hashHex),
    ("createdAt", .str ap.createdAt),
    ("privileged", .bool ap.privileged)
  ]

private def appPassFromJson (j : Lean.Json) : Option AppPasswordRecord := do
  let name ← (j.getObjValAs? String "name").toOption
  let salt ← (j.getObjValAs? String "saltHex").toOption
  let hash ← (j.getObjValAs? String "hashHex").toOption
  let created ← (j.getObjValAs? String "createdAt").toOption
  let priv := (j.getObjValAs? Bool "privileged").toOption.getD false
  some { name := name, saltHex := salt, hashHex := hash, createdAt := created, privileged := priv }

private def blobMetaToJson (bm : BlobMeta) : Lean.Json :=
  Lean.Json.mkObj [
    ("cid", .str bm.cid.toString),
    ("mimeType", .str bm.mimeType),
    ("size", .num bm.size),
    ("uploadedAt", .str bm.uploadedAt),
    ("referenced", .bool bm.referenced)
  ]

private def blobMetaFromJson (j : Lean.Json) : Option BlobMeta := do
  let cidStr ← (j.getObjValAs? String "cid").toOption
  let cid ← CID.fromString cidStr
  let mime ← (j.getObjValAs? String "mimeType").toOption
  let sz ← (j.getObjValAs? Nat "size").toOption
  let up ← (j.getObjValAs? String "uploadedAt").toOption
  let ref := (j.getObjValAs? Bool "referenced").toOption.getD false
  some { cid := cid, mimeType := mime, size := sz, uploadedAt := up, referenced := ref }

private def accountToJson (acc : AccountRecord) : Lean.Json :=
  let blockCidList := acc.repo.blocks.map (fun (c, _) => Lean.Json.str c.toString)
  Lean.Json.mkObj [
    ("did", .str acc.did),
    ("handle", .str acc.handle),
    ("email", .str acc.email),
    ("emailConfirmed", .bool acc.emailConfirmed),
    ("passwordSaltHex", .str acc.passwordSaltHex),
    ("passwordHashHex", .str acc.passwordHashHex),
    ("signingCurve", .str (curveToStr acc.signingKey.curve)),
    ("signingPrivHex", .str (toHex acc.signingKey.privBytes)),
    ("rotationCurve", .str (curveToStr acc.rotationKey.curve)),
    ("rotationPrivHex", .str (toHex acc.rotationKey.privBytes)),
    ("didDoc", acc.didDoc),
    ("plcLastOpCid", match acc.plcLastOpCid with | some c => .str c.toString | none => .null),
    ("plcOps", .arr acc.plcOps.toArray),
    ("active", .bool acc.active),
    ("status", match acc.status with | some s => .str s | none => .null),
    ("createdAt", .str acc.createdAt),
    ("mstRootCid", .str acc.repo.mstRootCid.toString),
    ("headCommit", .str acc.repo.headCommit.toString),
    ("revNat", .num acc.repo.revNat),
    ("revStr", .str acc.repo.revStr),
    ("repoNextSeq", .num acc.repo.nextSeq),
    ("blockCids", .arr blockCidList.toArray),
    ("preferences", acc.preferences),
    ("appPasswords", .arr (acc.appPasswords.map appPassToJson).toArray),
    ("blobs", .arr (acc.blobs.map blobMetaToJson).toArray)
  ]

private def inviteToJson (inv : InviteCodeRecord) : Lean.Json :=
  Lean.Json.mkObj [
    ("code", .str inv.code),
    ("availableUses", .num inv.availableUses),
    ("uses", .arr (inv.uses.map fun (u, t) => Lean.Json.mkObj [("usedBy", .str u), ("usedAt", .str t)]).toArray),
    ("createdBy", .str inv.createdBy),
    ("createdAt", .str inv.createdAt),
    ("disabled", .bool inv.disabled)
  ]

private def inviteFromJson (j : Lean.Json) : Option InviteCodeRecord := do
  let code ← (j.getObjValAs? String "code").toOption
  let avail ← (j.getObjValAs? Nat "availableUses").toOption
  let createdBy ← (j.getObjValAs? String "createdBy").toOption
  let createdAt ← (j.getObjValAs? String "createdAt").toOption
  let disabled := (j.getObjValAs? Bool "disabled").toOption.getD false
  let usesArr := (j.getObjValD "uses").getArr?.toOption.getD #[]
  let uses := usesArr.toList.filterMap fun u => do
    let byDid ← (u.getObjValAs? String "usedBy").toOption
    let atTime ← (u.getObjValAs? String "usedAt").toOption
    some (byDid, atTime)
  some { code := code, availableUses := avail, uses := uses, createdBy := createdBy, createdAt := createdAt, disabled := disabled }

/-- Atomically persist `state.json` via unique temporary file + `IO.FS.rename` and flush all repo blocks to disk. -/
def saveStateSnapshot (st : PdsState) : IO Unit := do
  ensureDataDirs st.config.dataDir
  for acc in st.accounts do
    persistBlocksToDisk st.config.dataDir acc.repo.blocks
  let snapJson := Lean.Json.mkObj [
    ("nextSeq", .num st.nextSeq),
    ("accounts", .arr (st.accounts.map accountToJson).toArray),
    ("invites", .arr (st.invites.map inviteToJson).toArray)
  ]
  let tmpTag := toHex (← randomBytes 8)
  let tmpPath := st.config.dataDir / s!"state.json.{tmpTag}.tmp"
  let finalPath := st.config.dataDir / "state.json"
  IO.FS.writeFile tmpPath snapJson.pretty
  IO.FS.rename tmpPath finalPath

private def loadAccountFromJson (dataDir : FilePath) (j : Lean.Json) : IO (Option AccountRecord) := do
  let some did := (j.getObjValAs? String "did").toOption | return none
  let some handle := (j.getObjValAs? String "handle").toOption | return none
  let some email := (j.getObjValAs? String "email").toOption | return none
  let emailConfirmed := (j.getObjValAs? Bool "emailConfirmed").toOption.getD true
  let some saltHex := (j.getObjValAs? String "passwordSaltHex").toOption | return none
  let some hashHex := (j.getObjValAs? String "passwordHashHex").toOption | return none
  let sigCrv := strToCurve ((j.getObjValAs? String "signingCurve").toOption.getD "secp256k1")
  let rotCrv := strToCurve ((j.getObjValAs? String "rotationCurve").toOption.getD "secp256k1")
  let some sigHex := (j.getObjValAs? String "signingPrivHex").toOption | return none
  let some rotHex := (j.getObjValAs? String "rotationPrivHex").toOption | return none
  let some sigBytes := fromHex sigHex | return none
  let some rotBytes := fromHex rotHex | return none
  let some sigKp := keyPairFromPrivBytes sigCrv sigBytes | return none
  let some rotKp := keyPairFromPrivBytes rotCrv rotBytes | return none
  let didDoc := j.getObjValD "didDoc"
  let plcLast := ((j.getObjValAs? String "plcLastOpCid").toOption).bind CID.fromString
  let plcOps := ((j.getObjValD "plcOps").getArr?.toOption.getD #[]).toList
  let active := (j.getObjValAs? Bool "active").toOption.getD true
  let status := (j.getObjValAs? String "status").toOption
  let createdAt := (j.getObjValAs? String "createdAt").toOption.getD ""
  let some mstRootStr := (j.getObjValAs? String "mstRootCid").toOption | return none
  let some mstRootCid := CID.fromString mstRootStr | return none
  let some headStr := (j.getObjValAs? String "headCommit").toOption | return none
  let some headCid := CID.fromString headStr | return none
  let some revNat := (j.getObjValAs? Nat "revNat").toOption | return none
  let some revStr := (j.getObjValAs? String "revStr").toOption | return none
  let repoNextSeq := (j.getObjValAs? Nat "repoNextSeq").toOption.getD 1

  let cidArr := ((j.getObjValD "blockCids").getArr?.toOption.getD #[]).toList
  let mut loadedBlocks : List (CID × ByteArray) := []
  for cItem in cidArr do
    if let .ok cStr := cItem.getStr? then
      if let some cid := CID.fromString cStr then
        if let some b ← loadBlockFromDisk dataDir cid then
          loadedBlocks := (cid, b) :: loadedBlocks

  let mst ←
    match PureMST.deserialize loadedBlocks mstRootCid with
    | .ok m => pure m
    | .error _ => pure PureMST.empty

  let prefs := j.getObjValD "preferences"
  let appPassArr := ((j.getObjValD "appPasswords").getArr?.toOption.getD #[]).toList.filterMap appPassFromJson
  let blobsArr := ((j.getObjValD "blobs").getArr?.toOption.getD #[]).toList.filterMap blobMetaFromJson

  let repoState : PureRepoState := {
    did := did
    mst := mst
    mstRootCid := mstRootCid
    headCommit := headCid
    revClock := { lastVal := revNat, clockId := 0 }
    revNat := revNat
    revStr := revStr
    nextSeq := repoNextSeq
    blocks := loadedBlocks
  }
  return some {
    did := did
    handle := handle
    email := email
    emailConfirmed := emailConfirmed
    passwordSaltHex := saltHex
    passwordHashHex := hashHex
    signingKey := sigKp
    rotationKey := rotKp
    didDoc := didDoc
    plcLastOpCid := plcLast
    plcOps := plcOps
    active := active
    status := status
    createdAt := createdAt
    repo := repoState
    preferences := prefs
    appPasswords := appPassArr
    blobs := blobsArr
  }

/-- Initialize or reload persistent `PdsState` from `cfg.dataDir`. -/
def initOrLoadState (cfg : PdsConfig) : IO (Std.Mutex PdsState) := do
  ensureDataDirs cfg.dataDir

  let jwtSecretPath := cfg.dataDir / "jwt.secret"
  let jwtSecret ←
    if ← jwtSecretPath.pathExists then
      IO.FS.readBinFile jwtSecretPath
    else do
      let s ← randomBytes 32
      IO.FS.writeBinFile jwtSecretPath s
      pure s

  let oauthKeyPath := cfg.dataDir / "oauth_p256.key"
  let oauthKey ←
    if ← oauthKeyPath.pathExists then
      let raw ← IO.FS.readBinFile oauthKeyPath
      match keyPairFromPrivBytes .p256 raw with
      | some kp => pure kp
      | none =>
        let kp ← generateKeyPair .p256
        IO.FS.writeBinFile oauthKeyPath kp.privBytes
        pure kp
    else do
      let kp ← generateKeyPair .p256
      IO.FS.writeBinFile oauthKeyPath kp.privBytes
      pure kp

  let nonceSeed := sha256 ("dpop-nonce:".toUTF8 ++ jwtSecret)
  let wal ← loadFirehoseWal cfg.dataDir

  let statePath := cfg.dataDir / "state.json"
  if !(← statePath.pathExists) then
    let st0 : PdsState := {
      config := cfg
      jwtSecret := jwtSecret
      oauthKey := oauthKey
      dpopNonceSeed := nonceSeed
      nextSeq := if h : wal.size > 0 then (wal[wal.size - 1]).1 + 1 else 1
      firehoseLog := wal
    }
    Std.Mutex.new st0
  else
    let rawJson ← IO.FS.readFile statePath
    match Lean.Json.parse rawJson with
    | .error _ =>
      Std.Mutex.new {
        config := cfg
        jwtSecret := jwtSecret
        oauthKey := oauthKey
        dpopNonceSeed := nonceSeed
        firehoseLog := wal
      }
    | .ok j =>
      let snapSeq := (j.getObjValAs? Nat "nextSeq").toOption.getD 1
      let walNext := if h : wal.size > 0 then (wal[wal.size - 1]).1 + 1 else 1
      let nextSeq := Nat.max snapSeq walNext
      let accJsons := ((j.getObjValD "accounts").getArr?.toOption.getD #[]).toList
      let mut accounts : List AccountRecord := []
      for aj in accJsons do
        if let some acc ← loadAccountFromJson cfg.dataDir aj then
          accounts := accounts ++ [acc]
      let invites := ((j.getObjValD "invites").getArr?.toOption.getD #[]).toList.filterMap inviteFromJson
      Std.Mutex.new {
        config := cfg
        jwtSecret := jwtSecret
        oauthKey := oauthKey
        dpopNonceSeed := nonceSeed
        nextSeq := nextSeq
        accounts := accounts
        invites := invites
        firehoseLog := wal
      }

/-! ## Lookup & Mutation Helpers on `PdsState` -/

def PdsState.findAccountByDid (st : PdsState) (did : String) : Option AccountRecord :=
  st.accounts.find? (fun a => a.did == did)

def PdsState.findAccountByHandle (st : PdsState) (handle : String) : Option AccountRecord :=
  let hl := handle.toLower
  st.accounts.find? (fun a => a.handle.toLower == hl)

def PdsState.findAccountByIdentifier (st : PdsState) (ident : String) : Option AccountRecord :=
  let clean := if ident.startsWith "@" then (ident.drop 1).toString else ident
  st.accounts.find? (fun a =>
    a.did == clean || a.handle.toLower == clean.toLower || a.email.toLower == clean.toLower)

def PdsState.updateAccount (st : PdsState) (updated : AccountRecord) : PdsState :=
  { st with accounts := st.accounts.map (fun a => if a.did == updated.did then updated else a) }

end LeanPDS.Storage
