import LeanPDS.Crypto.EC
import LeanPDS.ATProto.CID
import LeanPDS.ATProto.TID
import LeanPDS.ATProto.DagCbor
import LeanPDS.ATProto.CAR
import LeanPDS.ATProto.MST
import LeanPDS.ATProto.Commit

namespace LeanPDS.ATProto

open LeanPDS.Crypto

/-- Atomic repository write operation (`createRecord`, `putRecord`, `deleteRecord`, `applyWrites`). -/
inductive RepoWriteOp where
  | create (path : String) (record : CborVal)
  | update (path : String) (record : CborVal)
  | delete (path : String)

/-- Per-operation diff entry inside `com.atproto.sync.subscribeRepos#commit`. -/
structure FirehoseRepoOp where
  action : String      -- "create" | "update" | "delete"
  path   : String      -- "<collection>/<rkey>"
  cid    : Option CID  -- new record CID for create/update; none for delete
  prev   : Option CID  -- previous record CID for update/delete; none for create
  deriving DecidableEq, Repr

/-- Structured `#commit` firehose event payload per `com.atproto.sync.subscribeRepos`. -/
structure FirehoseCommitEvent where
  seq      : Nat
  repo     : String
  rev      : String
  since    : Option String
  commit   : CID
  prevData : Option CID
  ops      : List FirehoseRepoOp
  blocks   : ByteArray
  blobs    : List CID
  time     : String

/-- Encode a `FirehoseRepoOp` into its DAG-CBOR map value. -/
def FirehoseRepoOp.toCborVal (op : FirehoseRepoOp) : CborVal :=
  let base : List (String × CborVal) := [
    ("action", .text op.action),
    ("path", .text op.path),
    ("cid", match op.cid with | some c => .cidLink c | none => .null)
  ]
  let fields := match op.prev with
    | some p => base ++ [("prev", .cidLink p)]
    | none   => base
  .map fields

/-- Encode a `#commit` firehose event as two concatenated DAG-CBOR items (`header || body`)
    ready to be sent as a WebSocket binary frame on `com.atproto.sync.subscribeRepos`. -/
def FirehoseCommitEvent.encodeFrame (ev : FirehoseCommitEvent) : ByteArray :=
  let hdr : CborVal := .map [
    ("op", .uint 1),
    ("t", .text "#commit")
  ]
  let baseBody : List (String × CborVal) := [
    ("seq", .uint ev.seq.toUInt64),
    ("rebase", .bool false),
    ("tooBig", .bool false),
    ("repo", .text ev.repo),
    ("commit", .cidLink ev.commit),
    ("rev", .text ev.rev),
    ("since", match ev.since with | some s => .text s | none => .null),
    ("blocks", .bytes ev.blocks),
    ("ops", .array (ev.ops.map FirehoseRepoOp.toCborVal)),
    ("blobs", .array (ev.blobs.map CborVal.cidLink)),
    ("time", .text ev.time)
  ]
  let bodyFields := match ev.prevData with
    | some pd => baseBody ++ [("prevData", .cidLink pd)]
    | none    => baseBody
  DagCbor.encode hdr ++ DagCbor.encode (.map bodyFields)

/-- Encode a `#sync` firehose frame (emitted on `importRepo` full state replacement). -/
def encodeSyncFirehoseFrame (seq : Nat) (did : String) (commitCid : CID) (commitBytes : ByteArray) (rev : String) (time : String) : ByteArray :=
  let hdr : CborVal := .map [("op", .uint 1), ("t", .text "#sync")]
  let carBytes := CAR.encode [commitCid] [(commitCid, commitBytes)]
  let body : CborVal := .map [
    ("seq", .uint seq.toUInt64),
    ("did", .text did),
    ("blocks", .bytes carBytes),
    ("rev", .text rev),
    ("time", .text time)
  ]
  DagCbor.encode hdr ++ DagCbor.encode body

/-- Encode an `#identity` firehose frame (emitted on handle or DID doc updates). -/
def encodeIdentityFirehoseFrame (seq : Nat) (did : String) (handle : Option String) (time : String) : ByteArray :=
  let hdr : CborVal := .map [("op", .uint 1), ("t", .text "#identity")]
  let base : List (String × CborVal) := [
    ("seq", .uint seq.toUInt64),
    ("did", .text did),
    ("time", .text time)
  ]
  let fields := match handle with
    | some h => base ++ [("handle", .text h)]
    | none   => base
  DagCbor.encode hdr ++ DagCbor.encode (.map fields)

/-- Encode an `#account` firehose frame (emitted on account creation, activation, or deactivation). -/
def encodeAccountFirehoseFrame
    (seq : Nat) (did : String) (active : Bool) (status : Option String) (time : String) : ByteArray :=
  let hdr : CborVal := .map [("op", .uint 1), ("t", .text "#account")]
  let base : List (String × CborVal) := [
    ("seq", .uint seq.toUInt64),
    ("did", .text did),
    ("active", .bool active),
    ("time", .text time)
  ]
  let fields := match status with
    | some st => base ++ [("status", .text st)]
    | none    => base
  DagCbor.encode hdr ++ DagCbor.encode (.map fields)

/-- Encode an `#info` firehose frame (e.g. `OutdatedCursor`). -/
def encodeInfoFirehoseFrame (name : String) (message : Option String) : ByteArray :=
  let hdr : CborVal := .map [("op", .uint 1), ("t", .text "#info")]
  let base : List (String × CborVal) := [("name", .text name)]
  let fields := match message with
    | some m => base ++ [("message", .text m)]
    | none   => base
  DagCbor.encode hdr ++ DagCbor.encode (.map fields)

/-- Encode a firehose error frame (`op = -1`). -/
def encodeErrorFirehoseFrame (errName : String) (message : String) : ByteArray :=
  let hdr : CborVal := .map [("op", .nint 0)] -- -1 - 0 = -1
  let body : CborVal := .map [("error", .text errName), ("message", .text message)]
  DagCbor.encode hdr ++ DagCbor.encode body

/-! ## Pure Verified Repository Transition & Firehose Replay Functions -/

/-- Apply a single write operation to a `PureMST CID`, returning
    `(newMst, firehoseOp, optionalNewRecordBlock, referencedBlobs)`. -/
def applySingleOpToMst (m : PureMST CID) (op : RepoWriteOp) :
    Except String (PureMST CID × FirehoseRepoOp × Option (CID × ByteArray) × List CID) :=
  match op with
  | .create path rec =>
    match m.get path with
    | some _ => .error s!"InvalidSwap: record already exists at '{path}'"
    | none =>
      let recBytes := DagCbor.encode rec
      let recCid := CID.forDagCbor recBytes
      let m' := m.insert path recCid
      let fop : FirehoseRepoOp := {
        action := "create"
        path := path
        cid := some recCid
        prev := none
      }
      .ok (m', fop, some (recCid, recBytes), rec.extractBlobCids)
  | .update path rec =>
    match m.get path with
    | none => .error s!"InvalidSwap: cannot update non-existent record at '{path}'"
    | some oldCid =>
      let recBytes := DagCbor.encode rec
      let recCid := CID.forDagCbor recBytes
      let m' := m.insert path recCid
      let fop : FirehoseRepoOp := {
        action := "update"
        path := path
        cid := some recCid
        prev := some oldCid
      }
      .ok (m', fop, some (recCid, recBytes), rec.extractBlobCids)
  | .delete path =>
    match m.get path with
    | none => .error s!"InvalidSwap: cannot delete non-existent record at '{path}'"
    | some oldCid =>
      let m' := m.erase path
      let fop : FirehoseRepoOp := {
        action := "delete"
        path := path
        cid := none
        prev := some oldCid
      }
      .ok (m', fop, none, [])

/-- Apply an atomic batch of write operations (`applyWrites`) to `PureMST CID`. -/
def applyWriteBatchToMst (m : PureMST CID) :
    List RepoWriteOp →
    Except String (PureMST CID × List FirehoseRepoOp × List (CID × ByteArray) × List CID)
  | [] => .ok (m, [], [], [])
  | op :: rest => do
    let (m1, fop, blkOpt, blobs1) ← applySingleOpToMst m op
    let (m2, fopsRest, blksRest, blobsRest) ← applyWriteBatchToMst m1 rest
    let blks := match blkOpt with
      | some b => b :: blksRest
      | none   => blksRest
    .ok (m2, fop :: fopsRest, blks, (blobs1 ++ blobsRest).eraseDups)

/-- Downstream Relay / AppView state reconstruction by replaying `FirehoseRepoOp`s on an MST. -/
def replayFirehoseOp (m : PureMST CID) (fop : FirehoseRepoOp) : Except String (PureMST CID) :=
  if fop.action == "create" then
    match fop.cid with
    | some c => .ok (m.insert fop.path c)
    | none => .error "create op missing cid"
  else if fop.action == "update" then
    match fop.cid with
    | some c => .ok (m.insert fop.path c)
    | none => .error "update op missing cid"
  else if fop.action == "delete" then
    match fop.cid with
    | none => .ok (m.erase fop.path)
    | some _ => .error "delete op must not carry new cid"
  else
    .error s!"unknown firehose op action '{fop.action}'"

def replayFirehoseOps (m : PureMST CID) : List FirehoseRepoOp → Except String (PureMST CID)
  | [] => .ok m
  | fop :: rest => do
    let m1 ← replayFirehoseOp m fop
    replayFirehoseOps m1 rest

/-! ## Pure Repository State & Atomic Commit Execution -/

structure PureRepoState where
  did        : String
  mst        : PureMST CID
  mstRootCid : CID
  headCommit : CID
  revClock   : TidClock
  revNat     : Nat
  revStr     : String
  nextSeq    : Nat
  blocks     : List (CID × ByteArray)

def insertBlockIfMissing (blks : List (CID × ByteArray)) (c : CID) (b : ByteArray) :
    List (CID × ByteArray) :=
  if blks.any (fun (c', _) => c' == c) then blks else (c, b) :: blks

def insertBlocks (blks : List (CID × ByteArray)) (newBlks : List (CID × ByteArray)) :
    List (CID × ByteArray) :=
  newBlks.foldl (fun acc (c, b) => insertBlockIfMissing acc c b) blks

/-- Initialize a brand-new empty v3 repository with a signed initial commit. -/
def initPureRepoState
    (signingKey : KeyPair)
    (did : String)
    (nowMicros : Nat)
    (initialSeq : Nat := 1) : PureRepoState × FirehoseCommitEvent :=
  let clk0 : TidClock := { lastVal := 0, clockId := 0 }
  let (revNat, clk1) := clk0.step nowMicros
  let revStr := encodeTidNat revNat
  let mst0 : PureMST CID := PureMST.empty
  let (mstRoot, mstBlocks) := mst0.serialize
  let (_, commitCid, commitBytes) := signRepoCommit signingKey did mstRoot revStr none
  let allBlocks := insertBlocks [] ((commitCid, commitBytes) :: mstBlocks)
  let carBytes := CAR.encode [commitCid] ((commitCid, commitBytes) :: mstBlocks)
  let ev : FirehoseCommitEvent := {
    seq := initialSeq
    repo := did
    rev := revStr
    since := none
    commit := commitCid
    prevData := none
    ops := []
    blocks := carBytes
    blobs := []
    time := ""
  }
  let st : PureRepoState := {
    did := did
    mst := mst0
    mstRootCid := mstRoot
    headCommit := commitCid
    revClock := clk1
    revNat := revNat
    revStr := revStr
    nextSeq := initialSeq + 1
    blocks := allBlocks
  }
  (st, ev)

/-- Execute an atomic batch of writes against `PureRepoState`, producing the updated state
    and a differential CARv1 `#commit` firehose event. -/
def commitWriteBatch
    (signingKey : KeyPair)
    (st : PureRepoState)
    (ops : List RepoWriteOp)
    (nowMicros : Nat)
    (isoTime : String := "") :
    Except String (PureRepoState × FirehoseCommitEvent) := do
  let (newMst, fops, recBlocks, blobCids) ← applyWriteBatchToMst st.mst ops
  let (newRevNat, newClock) := st.revClock.step nowMicros
  let newRevStr := encodeTidNat newRevNat
  let (_, oldMstBlocks) := st.mst.serialize
  let (newMstRoot, newMstBlocks) := newMst.serialize
  let diffMstBlocks := newMstBlocks.filter fun (c, _) =>
    !oldMstBlocks.any (fun (oldC, _) => oldC == c)
  -- ATProto Sync v1.1 inductive firehose completeness: include both previous (`prevData`) and new
  -- (`commit.data`) Merkle search-spine blocks for every mutated key path, plus all new MST blocks.
  let inductiveSpineBlocks := fops.flatMap fun fop =>
    (st.mst.merkleProofForKey fop.path).2 ++ (newMst.merkleProofForKey fop.path).2
  let combinedMstDiff := insertBlocks [] (inductiveSpineBlocks ++ diffMstBlocks)
  let mstCarBlocks := if combinedMstDiff.isEmpty then newMstBlocks.take 1 else combinedMstDiff.reverse
  let (_, commitCid, commitBytes) := signRepoCommit signingKey st.did newMstRoot newRevStr none
  let carBlocks := insertBlocks [] ((commitCid, commitBytes) :: (mstCarBlocks ++ recBlocks))
  let carBytes := CAR.encode [commitCid] carBlocks.reverse
  let updatedBlocks := insertBlocks st.blocks ((commitCid, commitBytes) :: (newMstBlocks ++ recBlocks))
  let ev : FirehoseCommitEvent := {
    seq := st.nextSeq
    repo := st.did
    rev := newRevStr
    since := some st.revStr
    commit := commitCid
    prevData := some st.mstRootCid
    ops := fops
    blocks := carBytes
    blobs := blobCids
    time := isoTime
  }
  let st' : PureRepoState := {
    did := st.did
    mst := newMst
    mstRootCid := newMstRoot
    headCommit := commitCid
    revClock := newClock
    revNat := newRevNat
    revStr := newRevStr
    nextSeq := st.nextSeq + 1
    blocks := updatedBlocks
  }
  return (st', ev)

end LeanPDS.ATProto
