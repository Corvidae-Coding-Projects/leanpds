import Std.Sync.Mutex
import Std.Data.HashMap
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

def leanPdsVersion : String := "leanpds-1.0.0-verified"

structure PdsConfig where
  host                  : String := "0.0.0.0"
  port                  : UInt16 := 2583
  hostname              : String := "localhost"
  publicUrl             : String := "http://localhost:2583"
  serviceDid            : String := "did:web:localhost"
  availableDomains      : List String := [".localhost", ".test", ".pds.local"]
  dataDir               : FilePath := "./data"
  plcUrl                : String := "https://plc.directory"
  publishPlc            : Bool := false
  appViewUrl            : String := "https://api.bsky.app"
  appViewDid            : String := "did:web:api.bsky.app"
  relayUrl              : String := "https://bsky.network"
  notifyRelay           : Bool := false
  inviteRequired        : Bool := false
  adminPassword         : String := "admin"
  contactEmail          : Option String := none
  mailWebhookUrl        : Option String := none
  devReturnTokens       : Bool := false
  trustProxy            : Bool := false
  maxConnections        : Nat := 1024
  maxWsClients          : Nat := 256
  maxBlobBytes          : Nat := 50 * 1024 * 1024
  accountQuotaBytes     : Nat := 10 * 1024 * 1024 * 1024
  rateLimitPerMin       : Nat := 3000
  loginRateLimitPer5Min : Nat := 30
  writePointsPerHour    : Nat := 5000
  modServiceDid         : String := "did:plc:ar7c4by46qjdydhdevvrndac"

structure AppPasswordRecord where
  name       : String
  saltHex    : String
  hashHex    : String
  createdAt  : String
  privileged : Bool := false
  deriving Inhabited

structure BlobMeta where
  cid         : CID
  mimeType    : String
  size        : Nat
  uploadedAt  : String
  referenced  : Bool := false
  sinceRev    : Option String := none
  takedownRef : Option String := none
  deriving Inhabited

structure AccountRecord where
  did             : String
  handle          : String
  email           : String
  emailConfirmed  : Bool := true
  emailAuthFactor : Bool := false
  invitesDisabled : Bool := false
  adminNote       : Option String := none
  takedownRef     : Option String := none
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
  blockRevs       : Std.HashMap String String := {}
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
  privileged    : Bool := true
  createdAtSec  : Nat
  revoked       : Bool := false
  deriving Inhabited

structure OAuthParRecord where
  requestUri          : String
  clientId            : String
  redirectUri         : String
  scope               : String
  state               : String
  responseMode        : String := "query"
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

inductive TokenPurpose where
  | confirmEmail
  | updateEmail
  | resetPassword
  | deleteAccount
  | email2fa
  | plcSign
  deriving DecidableEq, Repr, Inhabited

def TokenPurpose.toString : TokenPurpose → String
  | .confirmEmail  => "confirm_email"
  | .updateEmail   => "update_email"
  | .resetPassword => "reset_password"
  | .deleteAccount => "delete_account"
  | .email2fa      => "email_2fa"
  | .plcSign       => "plc_sign"

def TokenPurpose.fromString? : String → Option TokenPurpose
  | "confirm_email"  => some .confirmEmail
  | "update_email"   => some .updateEmail
  | "reset_password" => some .resetPassword
  | "delete_account" => some .deleteAccount
  | "email_2fa"      => some .email2fa
  | "plc_sign"       => some .plcSign
  | _                => none

structure ActionTokenRecord where
  token        : String
  did          : String
  email        : String
  purpose      : TokenPurpose
  expiresAtSec : Nat
  used         : Bool := false
  deriving Inhabited

structure ReservedSigningKeyRecord where
  didOpt       : Option String
  didKey       : String
  keyPair      : KeyPair
  createdAtSec : Nat

structure IndexedLexiconRecord where
  nsid          : String
  uri           : String
  cid           : String
  authorityDid  : String
  lexiconType   : String
  schema        : Lean.Json
  authoritative : Bool := true
  source        : String := "local"
  fetchedAtSec  : Nat := 0
  deriving Inhabited

structure ModerationReportRecord where
  id         : Nat
  reasonType : String
  reason     : String
  subject    : Lean.Json
  reportedBy : String
  createdAt  : String
  deriving Inhabited

/-- Disk offset entry for `firehose.wal` enabling O(1) `pread` streaming of arbitrary historical cursors. -/
structure WalOffsetEntry where
  seq        : Nat
  fileOffset : UInt64
  frameLen   : UInt32
  deriving Inhabited

/-- Live runtime telemetry counters exposed on `/_health` and Prometheus `/metrics`. -/
structure PdsMetrics where
  startedAtSec     : Nat := 0
  httpRequests     : Nat := 0
  httpErrors       : Nat := 0
  repoCommits      : Nat := 0
  proxyRequests    : Nat := 0
  rateLimited      : Nat := 0
  activeHttpConns  : Nat := 0
  activeWsClients  : Nat := 0
  deriving Inhabited

def maxHotFirehoseFrames : Nat := 8192

structure PdsState where
  config           : PdsConfig
  jwtSecret        : ByteArray
  oauthKey         : KeyPair
  dpopNonceSeed    : ByteArray
  nextSeq          : Nat := 1
  accounts         : List AccountRecord := []
  accountByDid     : Std.HashMap String AccountRecord := {}
  didByHandle      : Std.HashMap String String := {}
  didByEmail       : Std.HashMap String String := {}
  invites          : List InviteCodeRecord := []
  sessions         : List SessionRecord := []
  sessionByAccess  : Std.HashMap String SessionRecord := {}
  sessionByRefresh : Std.HashMap String SessionRecord := {}
  oauthPars        : List OAuthParRecord := []
  oauthCodes       : List OAuthCodeRecord := []
  oauthSessions    : List OAuthSessionRecord := []
  oauthByAccess    : Std.HashMap String OAuthSessionRecord := {}
  oauthByRefresh   : Std.HashMap String OAuthSessionRecord := {}
  actionTokens     : List ActionTokenRecord := []
  reservedKeys     : List ReservedSigningKeyRecord := []
  reservedKemKeys  : List ReservedSigningKeyRecord := []
  lexiconCache     : Std.HashMap String IndexedLexiconRecord := {}
  spacesStore      : Std.HashMap String Lean.Json := {}
  revokedSpaceJtis : Std.HashMap String Nat := {}
  recordTakedowns  : Std.HashMap String String := {}
  reports          : List ModerationReportRecord := []
  nextReportId     : Nat := 1
  usedDpopJtis     : Std.HashMap String Nat := {}
  didCache         : List (String × Lean.Json) := []
  firehoseLog      : Array (Nat × ByteArray) := #[]
  walIndex         : Array WalOffsetEntry := #[]
  metrics          : PdsMetrics := {}

/-! ## ISO-8601 UTC Timestamp Formatting in Pure Lean -/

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

/-! ## Pure Lean Crash-Safe Sharded Disk Persistence (Blocks, Blobs, Firehose WAL & Per-Account Snapshots) -/

def ensureDataDirs (dataDir : FilePath) : IO Unit := do
  IO.FS.createDirAll dataDir
  IO.FS.createDirAll (dataDir / "accounts")
  IO.FS.createDirAll (dataDir / "blocks")
  IO.FS.createDirAll (dataDir / "blobs")

def safeDidFilename (did : String) : String :=
  ((did.replace ":" "_").replace "/" "_").replace "%" "_"

def accountShardPath (dataDir : FilePath) (did : String) : FilePath :=
  dataDir / "accounts" / s!"{safeDidFilename did}.json"

def blockFilePath (dataDir : FilePath) (c : CID) : FilePath :=
  let s := c.toString
  let shard := (s.take 6).toString
  dataDir / "blocks" / shard / s!"{s}.blk"

/-- Write only newly generated IPLD blocks (`O(log N)` delta per commit instead of scanning historical blocks). -/
def persistBlocksToDisk (dataDir : FilePath) (blks : List (CID × ByteArray)) : IO Unit := do
  for (cid, bytes) in blks do
    let p := blockFilePath dataDir cid
    let (ex, _) ← LeanPDS.Net.fileSizeBytes p.toString
    if ex == 0 then
      if let some parent := p.parent then
        IO.FS.createDirAll parent
      IO.FS.writeBinFile p bytes

def loadBlockFromDisk (dataDir : FilePath) (c : CID) : IO (Option ByteArray) := do
  let p := blockFilePath dataDir c
  let (ex, _) ← LeanPDS.Net.fileSizeBytes p.toString
  if ex != 0 then
    return some (← IO.FS.readBinFile p)
  else
    return none

def blobFilePath (dataDir : FilePath) (did : String) (c : CID) : FilePath :=
  dataDir / "blobs" / safeDidFilename did / c.toString

def saveBlobToDisk (dataDir : FilePath) (did : String) (c : CID) (bytes : ByteArray) : IO Unit := do
  let p := blobFilePath dataDir did c
  let (ex, _) ← LeanPDS.Net.fileSizeBytes p.toString
  if ex == 0 then
    if let some parent := p.parent then
      IO.FS.createDirAll parent
    IO.FS.writeBinFile p bytes

def readBlobFromDisk (dataDir : FilePath) (did : String) (c : CID) : IO (Option ByteArray) := do
  let p := blobFilePath dataDir did c
  let (ex, _) ← LeanPDS.Net.fileSizeBytes p.toString
  if ex != 0 then
    return some (← IO.FS.readBinFile p)
  else
    return none

def readBlobRangeFromDisk (dataDir : FilePath) (did : String) (c : CID) (offset len : Nat) : IO (Option ByteArray) := do
  let p := blobFilePath dataDir did c
  let (ex, _) ← LeanPDS.Net.fileSizeBytes p.toString
  if ex == 0 then
    return none
  else
    return some (← LeanPDS.Net.preadFileSlice p.toString offset.toUInt64 len.toUInt32)

def deleteAccountFilesFromDisk (dataDir : FilePath) (did : String) : IO Unit := do
  let shardFile := accountShardPath dataDir did
  if ← shardFile.pathExists then
    let _ ← (IO.FS.removeFile shardFile).toBaseIO
  let blobDir := dataDir / "blobs" / safeDidFilename did
  if ← blobDir.pathExists then
    let _ ← (IO.FS.removeDirAll blobDir).toBaseIO

/-- Append an outbox notification entry to `mail_outbox.jsonl` for local audit / non-SMTP operators. -/
def appendMailOutboxLog (dataDir : FilePath) (did email purpose token : String) (isoTime : String) : IO Unit := do
  let outPath := dataDir / "mail_outbox.jsonl"
  let line := (Lean.Json.mkObj [
    ("time", .str isoTime),
    ("did", .str did),
    ("email", .str email),
    ("purpose", .str purpose),
    ("token", .str token)
  ]).compress ++ "\n"
  IO.FS.withFile outPath .append fun h => do
    h.putStr line
    h.flush

/-- Append a firehose event frame to `firehose.wal`: `[u64_be(seq) || u32_be(len) || frameBytes]`,
    returning its `WalOffsetEntry` for O(1) historical `pread` cursor seeking. -/
def appendFirehoseWalIndexed (dataDir : FilePath) (seq : Nat) (frame : ByteArray) : IO WalOffsetEntry := do
  let walPath := dataDir / "firehose.wal"
  let (ex, curSize) ← LeanPDS.Net.fileSizeBytes walPath.toString
  let baseOff : UInt64 := if ex != 0 then curSize else 0
  let mut entry := ByteArray.emptyWithCapacity (12 + frame.size)
  entry := pushU64BE entry seq.toUInt64
  entry := pushU32BE entry frame.size.toUInt32
  entry := entry ++ frame
  IO.FS.withFile walPath .append fun h => do
    h.write entry
    h.flush
  return { seq := seq, fileOffset := baseOff + 12, frameLen := frame.size.toUInt32 }

def appendFirehoseWal (dataDir : FilePath) (seq : Nat) (frame : ByteArray) : IO Unit := do
  let _ ← appendFirehoseWalIndexed dataDir seq frame

def pushHotFirehoseFrame (hot : Array (Nat × ByteArray)) (seq : Nat) (frame : ByteArray) : Array (Nat × ByteArray) :=
  let pushed := hot.push (seq, frame)
  if pushed.size > maxHotFirehoseFrames then
    pushed.extract (pushed.size - maxHotFirehoseFrames) pushed.size
  else
    pushed

/-- Binary search for the first index in `arr` whose sequence number is `> afterSeq`. -/
def lowerBoundAfterSeq {α : Type} (getSeq : α → Nat) (arr : Array α) (afterSeq : Nat) : Nat := Id.run do
  let mut lo := 0
  let mut hi := arr.size
  while lo < hi do
    let mid := lo + (hi - lo) / 2
    if h : mid < arr.size then
      if getSeq arr[mid] <= afterSeq then
        lo := mid + 1
      else
        hi := mid
    else
      break
  return lo

/-- Fetch up to `maxBatch` firehose frames with `seq > afterSeq` in `O(log N + batch)`,
    serving recent frames directly from the hot ring buffer and older historical frames via `pread` from `firehose.wal`! -/
def readFirehoseBatch
    (dataDir : FilePath)
    (hotLog : Array (Nat × ByteArray))
    (walIdx : Array WalOffsetEntry)
    (afterSeq : Nat)
    (maxBatch : Nat := 256) : IO (Array (Nat × ByteArray)) := do
  -- Fast path: if `hotLog` covers `afterSeq + 1`, slice directly in RAM with O(log N) binary search!
  if h : hotLog.size > 0 then
    let firstHotSeq := (hotLog[0]).1
    if afterSeq + 1 >= firstHotSeq then
      let startIdx := lowerBoundAfterSeq (·.1) hotLog afterSeq
      let endIdx := Nat.min hotLog.size (startIdx + maxBatch)
      return hotLog.extract startIdx endIdx

  -- Cold path: stream directly from `firehose.wal` using `walIdx` + `preadFileSlice`!
  let walPath := (dataDir / "firehose.wal").toString
  let startIdx := lowerBoundAfterSeq (·.seq) walIdx afterSeq
  let endIdx := Nat.min walIdx.size (startIdx + maxBatch)
  let mut out : Array (Nat × ByteArray) := Array.mkEmpty (endIdx - startIdx)
  for i in [startIdx : endIdx] do
    if hi : i < walIdx.size then
      let ent := walIdx[i]
      let bytes ← LeanPDS.Net.preadFileSlice walPath ent.fileOffset ent.frameLen
      if bytes.size == ent.frameLen.toNat then
        out := out.push (ent.seq, bytes)
  return out

/-- Replay `firehose.wal` index + hot ring buffer from disk on startup. -/
def loadFirehoseWalAndIndex (dataDir : FilePath) : IO (Array (Nat × ByteArray) × Array WalOffsetEntry) := do
  let walPath := dataDir / "firehose.wal"
  let (ex, _) ← LeanPDS.Net.fileSizeBytes walPath.toString
  if ex == 0 then
    return (#[], #[])
  let raw ← IO.FS.readBinFile walPath
  let mut off := 0
  let mut hot : Array (Nat × ByteArray) := #[]
  let mut idx : Array WalOffsetEntry := #[]
  while off + 12 <= raw.size do
    let seq := (readU64BE raw off).toNat
    let len := (readU32BE raw (off + 8)).toNat
    if off + 12 + len > raw.size then
      break
    let frame := raw.extract (off + 12) (off + 12 + len)
    hot := pushHotFirehoseFrame hot seq frame
    idx := idx.push { seq := seq, fileOffset := (off + 12).toUInt64, frameLen := len.toUInt32 }
    off := off + 12 + len
  return (hot, idx)

def loadFirehoseWal (dataDir : FilePath) : IO (Array (Nat × ByteArray)) := do
  return (← loadFirehoseWalAndIndex dataDir).1

/-! ## JSON Serialization of `AccountRecord`, Sessions, OAuth, Migration Tokens & Metadata -/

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

private def blobMetaToJson (bm : BlobMeta) : Lean.Json := Id.run do
  let mut fields : List (String × Lean.Json) := [
    ("cid", .str bm.cid.toString),
    ("mimeType", .str bm.mimeType),
    ("size", .num bm.size),
    ("uploadedAt", .str bm.uploadedAt),
    ("referenced", .bool bm.referenced)
  ]
  if let some sr := bm.sinceRev then
    fields := fields ++ [("sinceRev", .str sr)]
  if let some td := bm.takedownRef then
    fields := fields ++ [("takedownRef", .str td)]
  return Lean.Json.mkObj fields

private def blobMetaFromJson (j : Lean.Json) : Option BlobMeta := do
  let cidStr ← (j.getObjValAs? String "cid").toOption
  let cid ← CID.fromString cidStr
  let mime ← (j.getObjValAs? String "mimeType").toOption
  let sz ← (j.getObjValAs? Nat "size").toOption
  let up ← (j.getObjValAs? String "uploadedAt").toOption
  let ref := (j.getObjValAs? Bool "referenced").toOption.getD false
  let sinceRev := (j.getObjValAs? String "sinceRev").toOption
  let takedownRef := (j.getObjValAs? String "takedownRef").toOption
  some {
    cid := cid, mimeType := mime, size := sz, uploadedAt := up,
    referenced := ref, sinceRev := sinceRev, takedownRef := takedownRef
  }

/-- Trim in-memory historical `repo.blocks` to live blocks (`headCommit` + current MST nodes + current records)
    so RAM stays `O(live_records)` while cold historical blocks remain content-addressed on disk! -/
def trimRepoHotBlocks (repo : PureRepoState) : PureRepoState := Id.run do
  let (_, mstBlks) := repo.mst.serialize
  let mut keep : Std.HashMap String Bool := ({} : Std.HashMap String Bool).insert repo.headCommit.toString true
  for (c, _) in mstBlks do
    keep := keep.insert c.toString true
  for (_, rCid) in repo.mst.toList do
    keep := keep.insert rCid.toString true
  let trimmed := repo.blocks.filter fun (c, _) => keep.contains c.toString
  return { repo with blocks := trimmed }

private def accountToJson (acc : AccountRecord) : Lean.Json :=
  let liveHot := trimRepoHotBlocks acc.repo
  let blockCidList := liveHot.blocks.map (fun (c, _) => Lean.Json.str c.toString)
  let blockRevPairs := acc.blockRevs.toList.map fun (c, r) =>
    Lean.Json.arr #[.str c, .str r]
  Lean.Json.mkObj [
    ("did", .str acc.did),
    ("handle", .str acc.handle),
    ("email", .str acc.email),
    ("emailConfirmed", .bool acc.emailConfirmed),
    ("emailAuthFactor", .bool acc.emailAuthFactor),
    ("invitesDisabled", .bool acc.invitesDisabled),
    ("adminNote", match acc.adminNote with | some n => .str n | none => .null),
    ("takedownRef", match acc.takedownRef with | some t => .str t | none => .null),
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
    ("blockRevs", .arr blockRevPairs.toArray),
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

private def sessionToJson (s : SessionRecord) : Lean.Json :=
  Lean.Json.mkObj [
    ("accessJti", .str s.accessJti),
    ("refreshJti", .str s.refreshJti),
    ("did", .str s.did),
    ("isAppPassword", .bool s.isAppPassword),
    ("appPassName", match s.appPassName with | some n => .str n | none => .null),
    ("privileged", .bool s.privileged),
    ("createdAtSec", .num s.createdAtSec),
    ("revoked", .bool s.revoked)
  ]

private def sessionFromJson (j : Lean.Json) : Option SessionRecord := do
  let accessJti ← (j.getObjValAs? String "accessJti").toOption
  let refreshJti ← (j.getObjValAs? String "refreshJti").toOption
  let did ← (j.getObjValAs? String "did").toOption
  let isApp := (j.getObjValAs? Bool "isAppPassword").toOption.getD false
  let apName := (j.getObjValAs? String "appPassName").toOption
  let priv := (j.getObjValAs? Bool "privileged").toOption.getD true
  let createdAtSec ← (j.getObjValAs? Nat "createdAtSec").toOption
  let revoked := (j.getObjValAs? Bool "revoked").toOption.getD false
  some {
    accessJti := accessJti, refreshJti := refreshJti, did := did,
    isAppPassword := isApp, appPassName := apName, privileged := priv,
    createdAtSec := createdAtSec, revoked := revoked
  }

private def oauthSessionToJson (os : OAuthSessionRecord) : Lean.Json :=
  Lean.Json.mkObj [
    ("accessToken", .str os.accessToken),
    ("refreshToken", .str os.refreshToken),
    ("did", .str os.did),
    ("clientId", .str os.clientId),
    ("scope", .str os.scope),
    ("dpopJkt", .str os.dpopJkt),
    ("expiresAtSec", .num os.expiresAtSec),
    ("revoked", .bool os.revoked)
  ]

private def oauthSessionFromJson (j : Lean.Json) : Option OAuthSessionRecord := do
  let atok ← (j.getObjValAs? String "accessToken").toOption
  let rtok ← (j.getObjValAs? String "refreshToken").toOption
  let did ← (j.getObjValAs? String "did").toOption
  let cid ← (j.getObjValAs? String "clientId").toOption
  let scope ← (j.getObjValAs? String "scope").toOption
  let jkt ← (j.getObjValAs? String "dpopJkt").toOption
  let exp ← (j.getObjValAs? Nat "expiresAtSec").toOption
  let rev := (j.getObjValAs? Bool "revoked").toOption.getD false
  some {
    accessToken := atok, refreshToken := rtok, did := did, clientId := cid,
    scope := scope, dpopJkt := jkt, expiresAtSec := exp, revoked := rev
  }

private def actionTokenToJson (t : ActionTokenRecord) : Lean.Json :=
  Lean.Json.mkObj [
    ("token", .str t.token),
    ("did", .str t.did),
    ("email", .str t.email),
    ("purpose", .str t.purpose.toString),
    ("expiresAtSec", .num t.expiresAtSec),
    ("used", .bool t.used)
  ]

private def actionTokenFromJson (j : Lean.Json) : Option ActionTokenRecord := do
  let tok ← (j.getObjValAs? String "token").toOption
  let did ← (j.getObjValAs? String "did").toOption
  let email := (j.getObjValAs? String "email").toOption.getD ""
  let pStr ← (j.getObjValAs? String "purpose").toOption
  let purpose ← TokenPurpose.fromString? pStr
  let exp ← (j.getObjValAs? Nat "expiresAtSec").toOption
  let used := (j.getObjValAs? Bool "used").toOption.getD false
  some { token := tok, did := did, email := email, purpose := purpose, expiresAtSec := exp, used := used }

private def reservedKeyToJson (rk : ReservedSigningKeyRecord) : Lean.Json :=
  Lean.Json.mkObj [
    ("did", match rk.didOpt with | some d => .str d | none => .null),
    ("didKey", .str rk.didKey),
    ("curve", .str (curveToStr rk.keyPair.curve)),
    ("privHex", .str (toHex rk.keyPair.privBytes)),
    ("createdAtSec", .num rk.createdAtSec)
  ]

private def reservedKeyFromJson (j : Lean.Json) : Option ReservedSigningKeyRecord := do
  let didOpt := (j.getObjValAs? String "did").toOption
  let didKey ← (j.getObjValAs? String "didKey").toOption
  let crv := strToCurve ((j.getObjValAs? String "curve").toOption.getD "secp256k1")
  let privHex ← (j.getObjValAs? String "privHex").toOption
  let privBytes ← fromHex privHex
  let kp ← keyPairFromPrivBytes crv privBytes
  let created ← (j.getObjValAs? Nat "createdAtSec").toOption
  some { didOpt := didOpt, didKey := didKey, keyPair := kp, createdAtSec := created }

private def reportToJson (r : ModerationReportRecord) : Lean.Json :=
  Lean.Json.mkObj [
    ("id", .num r.id),
    ("reasonType", .str r.reasonType),
    ("reason", .str r.reason),
    ("subject", r.subject),
    ("reportedBy", .str r.reportedBy),
    ("createdAt", .str r.createdAt)
  ]

private def reportFromJson (j : Lean.Json) : Option ModerationReportRecord := do
  let id ← (j.getObjValAs? Nat "id").toOption
  let rtype ← (j.getObjValAs? String "reasonType").toOption
  let reason := (j.getObjValAs? String "reason").toOption.getD ""
  let subj := j.getObjValD "subject"
  let byDid ← (j.getObjValAs? String "reportedBy").toOption
  let atTime ← (j.getObjValAs? String "createdAt").toOption
  some { id := id, reasonType := rtype, reason := reason, subject := subj, reportedBy := byDid, createdAt := atTime }

private def indexedLexiconToJson (lx : IndexedLexiconRecord) : Lean.Json :=
  Lean.Json.mkObj [
    ("nsid", .str lx.nsid),
    ("uri", .str lx.uri),
    ("cid", .str lx.cid),
    ("authorityDid", .str lx.authorityDid),
    ("lexiconType", .str lx.lexiconType),
    ("schema", lx.schema),
    ("authoritative", .bool lx.authoritative),
    ("source", .str lx.source),
    ("fetchedAtSec", .num lx.fetchedAtSec)
  ]

private def indexedLexiconFromJson (j : Lean.Json) : Option IndexedLexiconRecord := do
  let nsid ← (j.getObjValAs? String "nsid").toOption
  let uri ← (j.getObjValAs? String "uri").toOption
  let cid ← (j.getObjValAs? String "cid").toOption
  let authDid := (j.getObjValAs? String "authorityDid").toOption.getD ""
  let ltype := (j.getObjValAs? String "lexiconType").toOption.getD "defs"
  let schema := j.getObjValD "schema"
  let authoritative := (j.getObjValAs? Bool "authoritative").toOption.getD true
  let source := (j.getObjValAs? String "source").toOption.getD "local"
  let fetched := (j.getObjValAs? Nat "fetchedAtSec").toOption.getD 0
  some {
    nsid := nsid
    uri := uri
    cid := cid
    authorityDid := authDid
    lexiconType := ltype
    schema := schema
    authoritative := authoritative
    source := source
    fetchedAtSec := fetched
  }

def atomicWriteJsonFile (finalPath : FilePath) (j : Lean.Json) : IO Unit := do
  if let some parent := finalPath.parent then
    IO.FS.createDirAll parent
  let tmpTag := toHex (← randomBytes 8)
  let tmpPath : FilePath := s!"{finalPath}.{tmpTag}.tmp"
  IO.FS.writeFile tmpPath j.compress
  IO.FS.rename tmpPath finalPath

/-- Persist hosted ATProto Spaces store (`data/spaces.json`) atomically. -/
def saveSpacesStore (dataDir : FilePath) (spaces : Std.HashMap String Lean.Json) : IO Unit := do
  let pairs := spaces.toList
  atomicWriteJsonFile (dataDir / "spaces.json") (Lean.Json.mkObj pairs)

/-- Fast `O(1)` per-account shard persistence (`data/accounts/<safeDid>.json`).
    Called on single-user repo writes, blob uploads, and preference updates without touching other hosted accounts! -/
def saveAccountShard (dataDir : FilePath) (acc : AccountRecord) : IO Unit := do
  atomicWriteJsonFile (accountShardPath dataDir acc.did) (accountToJson acc)

/-- Persist global non-repo metadata (`server_meta.json`: invites, sessions, OAuth tokens, reserved keys, lexicons, takedowns, reports). -/
def saveServerMeta (st : PdsState) : IO Unit := do
  let tdArr := st.recordTakedowns.toList.map fun (u, ref) => Lean.Json.arr #[.str u, .str ref]
  let revSpaceArr := (st.revokedSpaceJtis.toList.take 4096).map fun (jti, ts) => Lean.Json.arr #[.str jti, .num ts]
  let lexArr := (st.lexiconCache.toList.take 2048).map fun (_, lx) => indexedLexiconToJson lx
  let didIndex := st.accounts.map (fun a => Lean.Json.str a.did)
  let metaJson := Lean.Json.mkObj [
    ("nextSeq", .num st.nextSeq),
    ("accountDids", .arr didIndex.toArray),
    ("invites", .arr (st.invites.map inviteToJson).toArray),
    ("sessions", .arr ((st.sessions.take 4096).map sessionToJson).toArray),
    ("oauthSessions", .arr ((st.oauthSessions.take 4096).map oauthSessionToJson).toArray),
    ("actionTokens", .arr ((st.actionTokens.take 2048).map actionTokenToJson).toArray),
    ("reservedKeys", .arr ((st.reservedKeys.take 512).map reservedKeyToJson).toArray),
    ("reservedKemKeys", .arr ((st.reservedKemKeys.take 512).map reservedKeyToJson).toArray),
    ("lexiconCache", .arr lexArr.toArray),
    ("revokedSpaceJtis", .arr revSpaceArr.toArray),
    ("recordTakedowns", .arr tdArr.toArray),
    ("reports", .arr ((st.reports.take 2048).map reportToJson).toArray),
    ("nextReportId", .num st.nextReportId)
  ]
  atomicWriteJsonFile (st.config.dataDir / "server_meta.json") metaJson

/-- Full snapshot persistence (writes all account shards + `server_meta.json` + legacy `state.json` index). -/
def saveStateSnapshot (st : PdsState) : IO Unit := do
  ensureDataDirs st.config.dataDir
  for acc in st.accounts do
    persistBlocksToDisk st.config.dataDir acc.repo.blocks
    saveAccountShard st.config.dataDir acc
  saveServerMeta st
  let snapJson := Lean.Json.mkObj [
    ("nextSeq", .num st.nextSeq),
    ("accounts", .arr (st.accounts.map accountToJson).toArray),
    ("invites", .arr (st.invites.map inviteToJson).toArray)
  ]
  atomicWriteJsonFile (st.config.dataDir / "state.json") snapJson

private def loadAccountFromJson (dataDir : FilePath) (j : Lean.Json) : IO (Option AccountRecord) := do
  let some did := (j.getObjValAs? String "did").toOption | return none
  let some handle := (j.getObjValAs? String "handle").toOption | return none
  let some email := (j.getObjValAs? String "email").toOption | return none
  let emailConfirmed := (j.getObjValAs? Bool "emailConfirmed").toOption.getD true
  let emailAuthFactor := (j.getObjValAs? Bool "emailAuthFactor").toOption.getD false
  let invitesDisabled := (j.getObjValAs? Bool "invitesDisabled").toOption.getD false
  let adminNote := (j.getObjValAs? String "adminNote").toOption
  let takedownRef := (j.getObjValAs? String "takedownRef").toOption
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

  let mut blockRevs : Std.HashMap String String := {}
  for pairJson in ((j.getObjValD "blockRevs").getArr?.toOption.getD #[]) do
    if let .ok arr := pairJson.getArr? then
      if h : arr.size >= 2 then
        if let (.ok cs, .ok rs) := (arr[0].getStr?, arr[1].getStr?) then
          blockRevs := blockRevs.insert cs rs

  let prefs := j.getObjValD "preferences"
  let appPassArr := ((j.getObjValD "appPasswords").getArr?.toOption.getD #[]).toList.filterMap appPassFromJson
  let blobsArr := ((j.getObjValD "blobs").getArr?.toOption.getD #[]).toList.filterMap blobMetaFromJson

  let repoState : PureRepoState := trimRepoHotBlocks {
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
    emailAuthFactor := emailAuthFactor
    invitesDisabled := invitesDisabled
    adminNote := adminNote
    takedownRef := takedownRef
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
    blockRevs := blockRevs
    preferences := prefs
    appPasswords := appPassArr
    blobs := blobsArr
  }

/-! ## `O(1)` `Std.HashMap` Index Maintenance & State Mutation Helpers -/

def rebuildStateIndexes (st : PdsState) : PdsState := Id.run do
  let mut byDid : Std.HashMap String AccountRecord := {}
  let mut byHandle : Std.HashMap String String := {}
  let mut byEmail : Std.HashMap String String := {}
  for acc in st.accounts do
    byDid := byDid.insert acc.did acc
    byHandle := byHandle.insert acc.handle.toLower acc.did
    if !acc.email.isEmpty then
      byEmail := byEmail.insert acc.email.toLower acc.did

  let mut sessAccess : Std.HashMap String SessionRecord := {}
  let mut sessRefresh : Std.HashMap String SessionRecord := {}
  for sr in st.sessions do
    sessAccess := sessAccess.insert sr.accessJti sr
    sessRefresh := sessRefresh.insert sr.refreshJti sr

  let mut oaAccess : Std.HashMap String OAuthSessionRecord := {}
  let mut oaRefresh : Std.HashMap String OAuthSessionRecord := {}
  for os in st.oauthSessions do
    oaAccess := oaAccess.insert os.accessToken os
    oaRefresh := oaRefresh.insert os.refreshToken os

  return {
    st with
    accountByDid := byDid
    didByHandle := byHandle
    didByEmail := byEmail
    sessionByAccess := sessAccess
    sessionByRefresh := sessRefresh
    oauthByAccess := oaAccess
    oauthByRefresh := oaRefresh
  }

def PdsState.findAccountByDid (st : PdsState) (did : String) : Option AccountRecord :=
  st.accountByDid.get? did

def PdsState.findAccountByHandle (st : PdsState) (handle : String) : Option AccountRecord :=
  (st.didByHandle.get? handle.toLower).bind (fun d => st.accountByDid.get? d)

def PdsState.findAccountByEmail (st : PdsState) (email : String) : Option AccountRecord :=
  if email.isEmpty then none
  else (st.didByEmail.get? email.toLower).bind (fun d => st.accountByDid.get? d)

def PdsState.findAccountByIdentifier (st : PdsState) (ident : String) : Option AccountRecord :=
  let clean := (if ident.startsWith "@" then (ident.drop 1).toString else ident).trimAscii.toString
  match st.findAccountByDid clean with
  | some a => some a
  | none =>
    match st.findAccountByHandle clean with
    | some a => some a
    | none => st.findAccountByEmail clean

def PdsState.upsertAccount (st : PdsState) (updated : AccountRecord) : PdsState := Id.run do
  let prevOpt := st.accountByDid.get? updated.did
  let mut byHandle := st.didByHandle
  let mut byEmail := st.didByEmail
  if let some prev := prevOpt then
    byHandle := byHandle.erase prev.handle.toLower
    if !prev.email.isEmpty then
      byEmail := byEmail.erase prev.email.toLower
  byHandle := byHandle.insert updated.handle.toLower updated.did
  if !updated.email.isEmpty then
    byEmail := byEmail.insert updated.email.toLower updated.did
  let accountsList :=
    if prevOpt.isSome then
      st.accounts.map (fun a => if a.did == updated.did then updated else a)
    else
      st.accounts ++ [updated]
  return {
    st with
    accounts := accountsList
    accountByDid := st.accountByDid.insert updated.did updated
    didByHandle := byHandle
    didByEmail := byEmail
  }

def PdsState.updateAccount (st : PdsState) (updated : AccountRecord) : PdsState :=
  st.upsertAccount updated

def PdsState.removeAccount (st : PdsState) (did : String) : PdsState := Id.run do
  let prevOpt := st.accountByDid.get? did
  let mut byHandle := st.didByHandle
  let mut byEmail := st.didByEmail
  if let some prev := prevOpt then
    byHandle := byHandle.erase prev.handle.toLower
    if !prev.email.isEmpty then
      byEmail := byEmail.erase prev.email.toLower
  let remainingSessions := st.sessions.filter (·.did != did)
  let remainingOAuth := st.oauthSessions.filter (·.did != did)
  return rebuildStateIndexes {
    st with
    accounts := st.accounts.filter (·.did != did)
    accountByDid := st.accountByDid.erase did
    didByHandle := byHandle
    didByEmail := byEmail
    sessions := remainingSessions
    oauthSessions := remainingOAuth
    actionTokens := st.actionTokens.filter (·.did != did)
  }

def PdsState.insertSession (st : PdsState) (sess : SessionRecord) : PdsState :=
  { st with
    sessions := sess :: st.sessions
    sessionByAccess := st.sessionByAccess.insert sess.accessJti sess
    sessionByRefresh := st.sessionByRefresh.insert sess.refreshJti sess }

def PdsState.revokeSessionByJti (st : PdsState) (jti : String) : PdsState :=
  let updated := st.sessions.map fun sr =>
    if sr.accessJti == jti || sr.refreshJti == jti then { sr with revoked := true } else sr
  rebuildStateIndexes { st with sessions := updated }

def PdsState.revokeAllAccountSessions (st : PdsState) (did : String) : PdsState :=
  let updatedSess := st.sessions.map fun sr =>
    if sr.did == did then { sr with revoked := true } else sr
  let updatedOAuth := st.oauthSessions.map fun os =>
    if os.did == did then { os with revoked := true } else os
  rebuildStateIndexes { st with sessions := updatedSess, oauthSessions := updatedOAuth }

def PdsState.insertOAuthSession (st : PdsState) (os : OAuthSessionRecord) : PdsState :=
  { st with
    oauthSessions := os :: st.oauthSessions
    oauthByAccess := st.oauthByAccess.insert os.accessToken os
    oauthByRefresh := st.oauthByRefresh.insert os.refreshToken os }

def PdsState.replaceOAuthRefresh (st : PdsState) (oldRefresh : String) (newSess : OAuthSessionRecord) : PdsState :=
  let filtered := st.oauthSessions.filter (·.refreshToken != oldRefresh)
  rebuildStateIndexes { st with oauthSessions := newSess :: filtered }

def PdsState.revokeOAuthToken (st : PdsState) (tok : String) : PdsState :=
  let updated := st.oauthSessions.map fun os =>
    if os.accessToken == tok || os.refreshToken == tok then { os with revoked := true } else os
  rebuildStateIndexes { st with oauthSessions := updated }

/-- Initialize or reload persistent `PdsState` from `cfg.dataDir` (merging `state.json`, per-account shards, `server_meta.json`, and `firehose.wal`). -/
def initOrLoadState (cfg : PdsConfig) : IO (Std.Mutex PdsState) := do
  ensureDataDirs cfg.dataDir
  let nowUs ← LeanPDS.Net.nowMicros
  let nowSec := (nowUs / 1000000).toNat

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
  let (hotWal, walIdx) ← loadFirehoseWalAndIndex cfg.dataDir
  let walNext := if h : walIdx.size > 0 then (walIdx[walIdx.size - 1]).seq + 1 else 1

  let mut nextSeq : Nat := walNext
  let mut accMap : Std.HashMap String AccountRecord := {}
  let mut accOrder : List String := []
  let mut invites : List InviteCodeRecord := []
  let mut sessions : List SessionRecord := []
  let mut oauthSessions : List OAuthSessionRecord := []
  let mut actionTokens : List ActionTokenRecord := []
  let mut reservedKeys : List ReservedSigningKeyRecord := []
  let mut reservedKemKeys : List ReservedSigningKeyRecord := []
  let mut lexiconCache : Std.HashMap String IndexedLexiconRecord := {}
  let mut spacesStore : Std.HashMap String Lean.Json := {}
  let mut revokedSpaceJtis : Std.HashMap String Nat := {}
  let mut recordTakedowns : Std.HashMap String String := {}
  let mut reports : List ModerationReportRecord := []
  let mut nextReportId : Nat := 1

  -- 1. Load legacy / base `state.json` if present
  let statePath := cfg.dataDir / "state.json"
  if ← statePath.pathExists then
    if let .ok j := Lean.Json.parse (← IO.FS.readFile statePath) then
      nextSeq := Nat.max nextSeq ((j.getObjValAs? Nat "nextSeq").toOption.getD 1)
      invites := ((j.getObjValD "invites").getArr?.toOption.getD #[]).toList.filterMap inviteFromJson
      for aj in ((j.getObjValD "accounts").getArr?.toOption.getD #[]) do
        if let some acc ← loadAccountFromJson cfg.dataDir aj then
          if !accMap.contains acc.did then
            accOrder := accOrder ++ [acc.did]
          accMap := accMap.insert acc.did acc

  -- 2. Overlay `server_meta.json` (sessions, OAuth sessions, invites, migration tokens, takedowns, reports)
  let metaPath := cfg.dataDir / "server_meta.json"
  let hasServerMeta ← metaPath.pathExists
  if hasServerMeta then
    if let .ok mj := Lean.Json.parse (← IO.FS.readFile metaPath) then
      nextSeq := Nat.max nextSeq ((mj.getObjValAs? Nat "nextSeq").toOption.getD 1)
      invites := ((mj.getObjValD "invites").getArr?.toOption.getD #[]).toList.filterMap inviteFromJson
      sessions := ((mj.getObjValD "sessions").getArr?.toOption.getD #[]).toList.filterMap sessionFromJson
      oauthSessions := ((mj.getObjValD "oauthSessions").getArr?.toOption.getD #[]).toList.filterMap oauthSessionFromJson
      actionTokens := (((mj.getObjValD "actionTokens").getArr?.toOption.getD #[]).toList.filterMap actionTokenFromJson).filter
        (fun t => !t.used && t.expiresAtSec >= nowSec)
      reservedKeys := ((mj.getObjValD "reservedKeys").getArr?.toOption.getD #[]).toList.filterMap reservedKeyFromJson
      reservedKemKeys := ((mj.getObjValD "reservedKemKeys").getArr?.toOption.getD #[]).toList.filterMap reservedKeyFromJson
      for lxJson in ((mj.getObjValD "lexiconCache").getArr?.toOption.getD #[]) do
        if let some lx := indexedLexiconFromJson lxJson then
          lexiconCache := lexiconCache.insert lx.nsid lx
      for pairJson in ((mj.getObjValD "revokedSpaceJtis").getArr?.toOption.getD #[]) do
        if let .ok arr := pairJson.getArr? then
          if h : arr.size >= 2 then
            if let (.ok jti, .ok ts) := (arr[0].getStr?, arr[1].getNat?) then
              revokedSpaceJtis := revokedSpaceJtis.insert jti ts
      reports := ((mj.getObjValD "reports").getArr?.toOption.getD #[]).toList.filterMap reportFromJson
      nextReportId := (mj.getObjValAs? Nat "nextReportId").toOption.getD (reports.length + 1)
      for pairJson in ((mj.getObjValD "recordTakedowns").getArr?.toOption.getD #[]) do
        if let .ok arr := pairJson.getArr? then
          if h : arr.size >= 2 then
            if let (.ok u, .ok r) := (arr[0].getStr?, arr[1].getStr?) then
              recordTakedowns := recordTakedowns.insert u r
      -- Honor authoritative `accountDids` order & deletions from `server_meta.json`
      if let .ok didArr := (mj.getObjValD "accountDids").getArr? then
        let metaDids := didArr.toList.filterMap (fun x => x.getStr?.toOption)
        accOrder := metaDids
        let mut prunedMap : Std.HashMap String AccountRecord := {}
        for d in metaDids do
          if let some existing := accMap.get? d then
            prunedMap := prunedMap.insert d existing
        accMap := prunedMap

  -- 3. Overlay newer per-account shards (`data/accounts/*.json`)
  let accDir := cfg.dataDir / "accounts"
  if ← accDir.pathExists then
    let entries ← accDir.readDir
    for ent in entries do
      if ent.fileName.endsWith ".json" then
        if let .ok aj := Lean.Json.parse (← IO.FS.readFile ent.path) then
          if let some acc ← loadAccountFromJson cfg.dataDir aj then
            if !hasServerMeta || accOrder.any (· == acc.did) then
              if !accOrder.any (· == acc.did) then
                accOrder := accOrder ++ [acc.did]
              accMap := accMap.insert acc.did acc
              nextSeq := Nat.max nextSeq acc.repo.nextSeq

  -- 4. Load hosted ATProto Spaces store (`data/spaces.json`) if present
  let spacesPath := cfg.dataDir / "spaces.json"
  if ← spacesPath.pathExists then
    if let .ok (.obj kvs) := Lean.Json.parse (← IO.FS.readFile spacesPath) then
      for (k, v) in kvs.toList do
        spacesStore := spacesStore.insert k v

  let orderedAccounts := accOrder.filterMap (fun d => accMap.get? d)
  let baseState : PdsState := {
    config := cfg
    jwtSecret := jwtSecret
    oauthKey := oauthKey
    dpopNonceSeed := nonceSeed
    nextSeq := nextSeq
    accounts := orderedAccounts
    invites := invites
    sessions := sessions
    oauthSessions := oauthSessions
    actionTokens := actionTokens
    reservedKeys := reservedKeys
    reservedKemKeys := reservedKemKeys
    lexiconCache := lexiconCache
    spacesStore := spacesStore
    revokedSpaceJtis := revokedSpaceJtis
    recordTakedowns := recordTakedowns
    reports := reports
    nextReportId := nextReportId
    firehoseLog := hotWal
    walIndex := walIdx
    metrics := { startedAtSec := nowSec }
  }
  Std.Mutex.new (rebuildStateIndexes baseState)

end LeanPDS.Storage
