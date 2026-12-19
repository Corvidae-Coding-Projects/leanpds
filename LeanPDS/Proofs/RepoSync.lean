import LeanPDS.ATProto.RepoEngine
import LeanPDS.Proofs.Encoding
import LeanPDS.Proofs.MST

namespace LeanPDS.Proofs

open LeanPDS.Crypto
open LeanPDS.ATProto

/-! ## 1. Blockstore Monotonicity & Content-Addressed Closure Lemmas -/

def hasBlockCid (blks : List (CID × ByteArray)) (c : CID) : Bool :=
  blks.any (fun (c', _) => c' == c)

theorem insertBlockIfMissing_preserves_has (blks : List (CID × ByteArray))
    (c : CID) (b : ByteArray) {q : CID}
    (hq : hasBlockCid blks q = true) :
    hasBlockCid (insertBlockIfMissing blks c b) q = true := by
  unfold insertBlockIfMissing hasBlockCid at *
  split
  · exact hq
  · simp [List.any_cons, hq]

theorem insertBlockIfMissing_has_self (blks : List (CID × ByteArray)) (c : CID) (b : ByteArray) :
    hasBlockCid (insertBlockIfMissing blks c b) c = true := by
  unfold insertBlockIfMissing hasBlockCid
  by_cases h : (blks.any fun x => x.1 == c) = true
  · simp [h]
  · simp [h, List.any_cons]

theorem insertBlocks_preserves_has (newBlks : List (CID × ByteArray)) :
    ∀ (blks : List (CID × ByteArray)) {q : CID},
      hasBlockCid blks q = true →
      hasBlockCid (insertBlocks blks newBlks) q = true := by
  induction newBlks with
  | nil => intro blks _ hq; exact hq
  | cons hd rest ih =>
    intro blks q hq
    rcases hd with ⟨c, b⟩
    simp only [insertBlocks, List.foldl_cons]
    exact ih (insertBlockIfMissing blks c b) (insertBlockIfMissing_preserves_has blks c b hq)

theorem insertBlocks_has_new :
    ∀ (newBlks blks : List (CID × ByteArray)) {c : CID} {b : ByteArray},
      (c, b) ∈ newBlks →
      hasBlockCid (insertBlocks blks newBlks) c = true
  | [], _, _, _, hmem => nomatch hmem
  | (c0, b0) :: rest, blks, c, b, hmem => by
    simp only [insertBlocks, List.foldl_cons]
    cases hmem with
    | head =>
      exact insertBlocks_preserves_has rest (insertBlockIfMissing blks c0 b0)
        (insertBlockIfMissing_has_self blks c0 b0)
    | tail _ htail =>
      exact insertBlocks_has_new rest (insertBlockIfMissing blks c0 b0) htail

/-! ## 2. Single-Op & Batch `applyWrites` Soundness, Frame Laws, Totality & Firehose Replay -/

def writeOpPath : RepoWriteOp → String
  | .create p _ => p
  | .update p _ => p
  | .delete p   => p

theorem PureMST.get_insert_self {m : PureMST CID} (hwf : WfMST atprotoKeyHeight m)
    (k : String) (v : CID) :
    (m.insert k v).get k = some v :=
  PureMST.get_insertWith_self hwf k v

theorem PureMST.get_erase_self {m : PureMST CID} (hwf : WfMST atprotoKeyHeight m) (k : String) :
    (m.erase k).get k = none :=
  PureMST.get_erase_self_gen hwf k

/-- Exact precondition under which a single `RepoWriteOp` succeeds against `m`. -/
def ValidSingleOp (m : PureMST CID) : RepoWriteOp → Prop
  | .create path _ => m.get path = none
  | .update path _ => ∃ oldC, m.get path = some oldC
  | .delete path   => ∃ oldC, m.get path = some oldC

/-- **Single-Op Progress & Exact `.ok` Characterization (`applySingleOpToMst_ok_iff`)**:
    `applySingleOpToMst m op` succeeds with `.ok` **if and only if** `ValidSingleOp m op` holds,
    proving `applySingleOpToMst` never fails spuriously or vacuously. -/
theorem applySingleOpToMst_ok_iff (m : PureMST CID) (op : RepoWriteOp) :
    (∃ res, applySingleOpToMst m op = .ok res) ↔ ValidSingleOp m op := by
  cases op with
  | create path rec =>
    simp only [applySingleOpToMst, ValidSingleOp]
    cases hget : m.get path with
    | none => simp
    | some c => simp
  | update path rec =>
    simp only [applySingleOpToMst, ValidSingleOp]
    cases hget : m.get path with
    | none => simp
    | some c => simp
  | delete path =>
    simp only [applySingleOpToMst, ValidSingleOp]
    cases hget : m.get path with
    | none => simp
    | some c => simp

/-- **Single-Operation Soundness, Frame Law & Firehose Replay Equivalence (`applySingleOpToMst_sound`)**:
    Every valid `create`, `update`, or `delete`:
    1. Preserves `WfMST`.
    2. Emits a `FirehoseRepoOp` that replays deterministically to `m'`.
    3. Satisfies the **Frame Law** (`∀ q, q ≠ op.path → m'.get q = m.get q`), leaving all other records untouched.
    4. Enforces exact precondition/postcondition CID lookup semantics at `op.path`. -/
theorem applySingleOpToMst_sound {m m' : PureMST CID} {op : RepoWriteOp}
    {fop : FirehoseRepoOp} {blkOpt : Option (CID × ByteArray)} {blobs : List CID}
    (hwf : WfMST atprotoKeyHeight m)
    (hok : applySingleOpToMst m op = .ok (m', fop, blkOpt, blobs)) :
    WfMST atprotoKeyHeight m' ∧
    replayFirehoseOp m fop = .ok m' ∧
    fop.path = writeOpPath op ∧
    (∀ q, q ≠ writeOpPath op → m'.get q = m.get q) ∧
    match op with
    | .create path rec =>
        m.get path = none ∧
        fop.cid = some (CID.forDagCbor (DagCbor.encode rec)) ∧
        fop.prev = none ∧
        m'.get path = some (CID.forDagCbor (DagCbor.encode rec))
    | .update path rec =>
        ∃ oldC,
          m.get path = some oldC ∧
          fop.prev = some oldC ∧
          fop.cid = some (CID.forDagCbor (DagCbor.encode rec)) ∧
          m'.get path = some (CID.forDagCbor (DagCbor.encode rec))
    | .delete path =>
        ∃ oldC,
          m.get path = some oldC ∧
          fop.prev = some oldC ∧
          fop.cid = none ∧
          m'.get path = none := by
  cases op with
  | create path rec =>
    simp only [applySingleOpToMst] at hok
    cases hget : m.get path with
    | some _ => simp [hget] at hok
    | none =>
      simp only [hget, Except.ok.injEq, Prod.mk.injEq] at hok
      rcases hok with ⟨hm', hfop, _, _⟩
      subst hm'; subst hfop
      refine ⟨PureMST.insertWith_wf hwf path _, rfl, rfl,
              fun q hne => PureMST.get_insert_other hwf hne _,
              hget, rfl, rfl, PureMST.get_insert_self hwf path _⟩
  | update path rec =>
    simp only [applySingleOpToMst] at hok
    cases hget : m.get path with
    | none => simp [hget] at hok
    | some oldC =>
      simp only [hget, Except.ok.injEq, Prod.mk.injEq] at hok
      rcases hok with ⟨hm', hfop, _, _⟩
      subst hm'; subst hfop
      refine ⟨PureMST.insertWith_wf hwf path _, rfl, rfl,
              fun q hne => PureMST.get_insert_other hwf hne _,
              oldC, hget, rfl, rfl, PureMST.get_insert_self hwf path _⟩
  | delete path =>
    simp only [applySingleOpToMst] at hok
    cases hget : m.get path with
    | none => simp [hget] at hok
    | some oldC =>
      simp only [hget, Except.ok.injEq, Prod.mk.injEq] at hok
      rcases hok with ⟨hm', hfop, _, _⟩
      subst hm'; subst hfop
      refine ⟨PureMST.erase_wf hwf path, rfl, rfl,
              fun q hne => PureMST.get_erase_other hwf hne,
              oldC, hget, rfl, rfl, PureMST.get_erase_self hwf path⟩

/-- Inductive precondition characterizing valid atomic `applyWrites` batches. -/
inductive ValidWriteBatch : PureMST CID → List RepoWriteOp → Prop where
  | nil (m : PureMST CID) : ValidWriteBatch m []
  | cons {m m₁ : PureMST CID} {op : RepoWriteOp} {rest : List RepoWriteOp}
      {fop : FirehoseRepoOp} {blkOpt : Option (CID × ByteArray)} {blobs : List CID} :
      applySingleOpToMst m op = .ok (m₁, fop, blkOpt, blobs) →
      ValidWriteBatch m₁ rest →
      ValidWriteBatch m (op :: rest)

/-- **Batch Progress & Exact `.ok` Characterization (`applyWriteBatchToMst_ok_iff`)**:
    `applyWriteBatchToMst m ops` returns `.ok` iff `ValidWriteBatch m ops` holds. -/
theorem applyWriteBatchToMst_ok_iff (m : PureMST CID) (ops : List RepoWriteOp) :
    (∃ res, applyWriteBatchToMst m ops = .ok res) ↔ ValidWriteBatch m ops := by
  induction ops generalizing m with
  | nil =>
    simp only [applyWriteBatchToMst]
    exact ⟨fun _ => ValidWriteBatch.nil m, fun _ => ⟨(m, [], [], []), rfl⟩⟩
  | cons op rest ih =>
    constructor
    · rintro ⟨res, hok⟩
      simp only [applyWriteBatchToMst, bind, Except.bind] at hok
      cases h1 : applySingleOpToMst m op with
      | error _ => simp [h1] at hok
      | ok r1 =>
        rcases r1 with ⟨m1, fop, blkOpt, blobs1⟩
        simp only [h1] at hok
        cases h2 : applyWriteBatchToMst m1 rest with
        | error _ => simp [h2] at hok
        | ok r2 =>
          exact ValidWriteBatch.cons h1 ((ih m1).mp ⟨r2, h2⟩)
    · intro hvb
      cases hvb with
      | cons h1 hrest =>
        rcases (ih _).mpr hrest with ⟨⟨m2, fopsRest, blksRest, blobsRest⟩, h2⟩
        simp only [applyWriteBatchToMst, bind, Except.bind, h1, h2]
        exact ⟨_, rfl⟩

/-- **Atomic Batch Soundness & Firehose Replay Equivalence (`applyWriteBatchToMst_sound`)**:
    Applying any atomic batch of `RepoWriteOp`s preserves `WfMST` and produces a firehose `ops` list
    whose `replayFirehoseOps` transitions deterministically from `m` to `m'`! -/
theorem applyWriteBatchToMst_sound :
    ∀ (ops : List RepoWriteOp) {m m' : PureMST CID}
      {fops : List FirehoseRepoOp} {recBlks : List (CID × ByteArray)} {blobs : List CID},
      WfMST atprotoKeyHeight m →
      applyWriteBatchToMst m ops = .ok (m', fops, recBlks, blobs) →
      WfMST atprotoKeyHeight m' ∧ replayFirehoseOps m fops = .ok m'
  | [], m, m', fops, recBlks, blobs, hwf, hok => by
    simp only [applyWriteBatchToMst, Except.ok.injEq, Prod.mk.injEq] at hok
    rcases hok with ⟨rfl, rfl, _, _⟩
    exact ⟨hwf, rfl⟩
  | op :: rest, m, m', fops, recBlks, blobs, hwf, hok => by
    simp only [applyWriteBatchToMst, bind, Except.bind] at hok
    cases h1 : applySingleOpToMst m op with
    | error _ => simp [h1] at hok
    | ok res1 =>
      rcases res1 with ⟨m1, fop, blkOpt, blobs1⟩
      simp only [h1] at hok
      cases h2 : applyWriteBatchToMst m1 rest with
      | error _ => simp [h2] at hok
      | ok res2 =>
        rcases res2 with ⟨m2, fopsRest, blksRest, blobsRest⟩
        simp only [h2, Except.ok.injEq, Prod.mk.injEq] at hok
        rcases hok with ⟨hm', hfops, _, _⟩
        subst hm'; subst hfops
        have ⟨hwf1, hrep1, _⟩ := applySingleOpToMst_sound hwf h1
        have ⟨hwf2, hrep2⟩ := applyWriteBatchToMst_sound rest hwf1 h2
        refine ⟨hwf2, ?_⟩
        simp only [replayFirehoseOps, bind, Except.bind, hrep1]
        exact hrep2

theorem replayFirehoseOps_append :
    ∀ (ops₁ ops₂ : List FirehoseRepoOp) {m m₁ m₂ : PureMST CID},
      replayFirehoseOps m ops₁ = .ok m₁ →
      replayFirehoseOps m₁ ops₂ = .ok m₂ →
      replayFirehoseOps m (ops₁ ++ ops₂) = .ok m₂
  | [], _, _, _, _, h1, h2 => by
    simp only [replayFirehoseOps, Except.ok.injEq] at h1
    subst h1
    exact h2
  | op :: rest, ops₂, m, m₁, m₂, h1, h2 => by
    simp only [replayFirehoseOps, List.cons_append, bind, Except.bind] at h1 ⊢
    cases hstep : replayFirehoseOp m op with
    | error _ => simp [hstep] at h1
    | ok mNext =>
      simp only [hstep] at h1 ⊢
      exact replayFirehoseOps_append rest ops₂ h1 h2

/-- **Two-Party Relay / AppView Synchronization Agreement Theorem (`firehose_relay_root_agreement`)**:
    Suppose the PDS holds a well-formed MST `m_pds` and any downstream Relay or AppView holds an
    independently constructed well-formed MST `m_relay` with identical record lookups
    (`∀ k, m_relay.get k = m_pds.get k`). When the PDS executes `applyWriteBatchToMst m_pds ops`
    producing `(m_pds', fops, ...)`, replaying `fops` on `m_relay` succeeds with `m_relay'` such that:
    1. `m_relay'` is well-formed (`WfMST atprotoKeyHeight m_relay'`),
    2. `m_relay'` and `m_pds'` agree on every record lookup (`∀ k, m_relay'.get k = m_pds'.get k`),
    3. `(m_relay'.serialize).1 = (m_pds'.serialize).1` (Relay's Merkle root CID equals PDS's Merkle root CID), and
    4. `(m_relay'.serialize).2 = (m_pds'.serialize).2` (Relay's serialized IPLD blocks equal PDS's IPLD blocks). -/
theorem firehose_relay_root_agreement
    {m_pds m_pds' m_relay : PureMST CID}
    {ops : List RepoWriteOp} {fops : List FirehoseRepoOp}
    {recBlks : List (CID × ByteArray)} {blobs : List CID}
    (hwf_pds : WfMST atprotoKeyHeight m_pds)
    (hwf_relay : WfMST atprotoKeyHeight m_relay)
    (hlookup_init : ∀ k, m_relay.get k = m_pds.get k)
    (hbatch : applyWriteBatchToMst m_pds ops = .ok (m_pds', fops, recBlks, blobs)) :
    ∃ m_relay',
      replayFirehoseOps m_relay fops = .ok m_relay' ∧
      WfMST atprotoKeyHeight m_relay' ∧
      (∀ k, m_relay'.get k = m_pds'.get k) ∧
      (m_relay'.serialize).1 = (m_pds'.serialize).1 ∧
      (m_relay'.serialize).2 = (m_pds'.serialize).2 := by
  have heq_init : m_relay = m_pds := WfMST.ext_get hwf_relay hwf_pds hlookup_init
  have ⟨hwf_pds', hrep_pds⟩ := applyWriteBatchToMst_sound ops hwf_pds hbatch
  refine ⟨m_pds', ?_, hwf_pds', fun _ => rfl, rfl, rfl⟩
  rw [heq_init]
  exact hrep_pds

/-- **History-Independent Relay Reconstruction Agreement (`relay_any_wf_root_agreement`)**:
    Even if a downstream Relay or verifier reconstructs `m_relay'` from scratch in a completely
    different insertion/deletion order (rather than via `replayFirehoseOps`), as long as `m_relay'`
    is well-formed and has the same key-value lookups as `m_pds'`, its serialized Merkle root CID
    and serialized IPLD block list are **identically equal** to `(m_pds'.serialize)`. -/
theorem relay_any_wf_root_agreement
    {m_pds m_pds' m_relay' : PureMST CID}
    {ops : List RepoWriteOp} {fops : List FirehoseRepoOp}
    {recBlks : List (CID × ByteArray)} {blobs : List CID}
    (hwf_pds : WfMST atprotoKeyHeight m_pds)
    (hbatch : applyWriteBatchToMst m_pds ops = .ok (m_pds', fops, recBlks, blobs))
    (hwf_relay' : WfMST atprotoKeyHeight m_relay')
    (hlookup' : ∀ k, m_relay'.get k = m_pds'.get k) :
    (m_relay'.serialize).1 = (m_pds'.serialize).1 ∧
    (m_relay'.serialize).2 = (m_pds'.serialize).2 := by
  have ⟨hwf_pds', _⟩ := applyWriteBatchToMst_sound ops hwf_pds hbatch
  have ⟨_, hser⟩ := WfMST.serialize_eq_of_ext_get hwf_relay' hwf_pds' hlookup'
  exact ⟨congrArg Prod.fst hser, congrArg Prod.snd hser⟩

/-! ## 3. Full Repository State-Machine, Totality, Block Closure & End-to-End Non-Vacuity Proofs -/

/-- Comprehensive state invariant of a running `PureRepoState` instance. -/
structure WfRepoState (st : PureRepoState) : Prop where
  wfMst       : WfMST atprotoKeyHeight st.mst
  rootCidEq   : st.mstRootCid = (st.mst.serialize).1
  clockSync   : st.revClock.lastVal = st.revNat
  revStrSync  : st.revStr = encodeTidNat st.revNat
  headStored  : hasBlockCid st.blocks st.headCommit = true
  mstStored   : ∀ c b, (c, b) ∈ (st.mst.serialize).2 → hasBlockCid st.blocks c = true

/-- Initializing a repository via `initPureRepoState` establishes `WfRepoState` and emits
    initial commit event at `initialSeq`. -/
theorem initPureRepoState_wf (signingKey : KeyPair) (did : String) (nowMicros : Nat) (initialSeq : Nat) :
    let (st, ev) := initPureRepoState signingKey did nowMicros initialSeq
    WfRepoState st ∧ ev.seq = initialSeq ∧ st.nextSeq = initialSeq + 1 ∧ st.mst = PureMST.empty := by
  unfold initPureRepoState
  dsimp only
  generalize hser : (PureMST.empty : PureMST CID).serialize = ser
  rcases ser with ⟨mstRoot, mstBlocks⟩
  generalize hsig : signRepoCommit signingKey did mstRoot
    (encodeTidNat (({ lastVal := 0, clockId := 0 } : TidClock).step nowMicros).1) none = signed
  rcases signed with ⟨commitObj, commitCid, commitBytes⟩
  dsimp only
  refine ⟨?_, rfl, rfl, rfl⟩
  exact {
    wfMst := PureMST.empty_wf atprotoKeyHeight
    rootCidEq := by simp [hser]
    clockSync := TidClock.step_lastVal _ _
    revStrSync := rfl
    headStored := insertBlocks_has_new ((commitCid, commitBytes) :: mstBlocks) [] (List.Mem.head _)
    mstStored := fun c b hmem => by
      rw [hser] at hmem
      exact insertBlocks_has_new ((commitCid, commitBytes) :: mstBlocks) [] (List.Mem.tail _ hmem)
  }

/-- **`commitWriteBatch` Progress & Exact `.ok` Characterization (`commitWriteBatch_ok_iff`)**:
    `commitWriteBatch` succeeds with `.ok (st', ev)` **if and only if** `ValidWriteBatch st.mst ops`
    holds, ruling out vacuous `.error`-returning implementations. -/
theorem commitWriteBatch_ok_iff
    (signingKey : KeyPair) (st : PureRepoState) (ops : List RepoWriteOp)
    (nowMicros : Nat) (isoTime : String) :
    (∃ res, commitWriteBatch signingKey st ops nowMicros isoTime = .ok res) ↔
    ValidWriteBatch st.mst ops := by
  rw [← applyWriteBatchToMst_ok_iff st.mst ops]
  unfold commitWriteBatch
  cases hbatch : applyWriteBatchToMst st.mst ops with
  | error e =>
    simp [bind, Except.bind]
  | ok batchRes =>
    rcases batchRes with ⟨newMst, fops, recBlocks, blobCids⟩
    simp [bind, Except.bind, pure, Except.pure]

/-- **End-to-End Repository Transition & Firehose Invariant Theorem (`commitWriteBatch_sound`)**:
    Every successful `commitWriteBatch` transition `st →[ev] st'`:
    1. Preserves `WfRepoState st'` (MST canonicality, CID root consistency, head & MST block closure).
    2. Monotonically retains all historical blocks in `st.blocks`.
    3. Strictly advances the repository revision clock (`st.revNat < st'.revNat`).
    4. Emits firehose sequence `ev.seq = st.nextSeq` and strictly advances `st.nextSeq = st.nextSeq + 1`.
    5. Links `ev.since = some st.revStr`, `ev.prevData = some st.mstRootCid`, `ev.commit = st'.headCommit`,
       and guarantees `replayFirehoseOps st.mst ev.ops = .ok st'.mst`! -/
theorem commitWriteBatch_sound
    {signingKey : KeyPair} {st st' : PureRepoState}
    {ops : List RepoWriteOp} {nowMicros : Nat} {isoTime : String}
    {ev : FirehoseCommitEvent}
    (hwf : WfRepoState st)
    (hok : commitWriteBatch signingKey st ops nowMicros isoTime = .ok (st', ev)) :
    WfRepoState st' ∧
    (∀ q, hasBlockCid st.blocks q = true → hasBlockCid st'.blocks q = true) ∧
    st.revNat < st'.revNat ∧
    ev.seq = st.nextSeq ∧
    st'.nextSeq = st.nextSeq + 1 ∧
    st.nextSeq < st'.nextSeq ∧
    ev.repo = st.did ∧
    ev.since = some st.revStr ∧
    ev.prevData = some st.mstRootCid ∧
    ev.commit = st'.headCommit ∧
    replayFirehoseOps st.mst ev.ops = .ok st'.mst := by
  unfold commitWriteBatch at hok
  cases hbatch : applyWriteBatchToMst st.mst ops with
  | error e =>
    simp [hbatch, bind, Except.bind] at hok
  | ok batchRes =>
    rcases batchRes with ⟨newMst, fops, recBlocks, blobCids⟩
    simp only [hbatch, bind, Except.bind, pure, Except.pure] at hok
    generalize hser : newMst.serialize = ser at hok
    rcases ser with ⟨newMstRoot, newMstBlocks⟩
    generalize hsig : signRepoCommit signingKey st.did newMstRoot
      (encodeTidNat (st.revClock.step nowMicros).1) none = signed at hok
    rcases signed with ⟨commitObj, commitCid, commitBytes⟩
    dsimp only at hok
    injection hok with hpair
    injection hpair with hst' hev
    subst hst'; subst hev
    have ⟨hwfNewMst, hreplay⟩ := applyWriteBatchToMst_sound ops hwf.wfMst hbatch
    have hrev_lt : st.revNat < (st.revClock.step nowMicros).1 := by
      rw [← hwf.clockSync]
      exact TidClock.step_strictMono st.revClock nowMicros
    refine ⟨?_, ?_, hrev_lt, rfl, rfl, Nat.lt_succ_self _, rfl, rfl, rfl, rfl, hreplay⟩
    · exact {
        wfMst := hwfNewMst
        rootCidEq := by simp [hser]
        clockSync := TidClock.step_lastVal st.revClock nowMicros
        revStrSync := rfl
        headStored := insertBlocks_has_new
          ((commitCid, commitBytes) :: (newMstBlocks ++ recBlocks)) st.blocks (List.Mem.head _)
        mstStored := fun c b hmem => by
          rw [hser] at hmem
          exact insertBlocks_has_new
            ((commitCid, commitBytes) :: (newMstBlocks ++ recBlocks)) st.blocks
            (List.Mem.tail _ (List.mem_append_left recBlocks hmem))
      }
    · intro q hq
      exact insertBlocks_preserves_has
        ((commitCid, commitBytes) :: (newMstBlocks ++ recBlocks)) st.blocks hq

/-- **Commit Revision String Lexicographic Monotonicity (`commitWriteBatch_revStr_strictMono`)**:
    Across any commit within the 63-bit TID horizon (`st'.revNat < 2^63`), the repository's
    13-character Base32-sortable `rev` string strictly increases under UTF-8 `String` `<` order
    and passes `isValidTid`. -/
theorem commitWriteBatch_revStr_strictMono
    {signingKey : KeyPair} {st st' : PureRepoState}
    {ops : List RepoWriteOp} {nowMicros : Nat} {isoTime : String}
    {ev : FirehoseCommitEvent}
    (hwf : WfRepoState st)
    (hok : commitWriteBatch signingKey st ops nowMicros isoTime = .ok (st', ev))
    (hbound : st'.revNat < 2 ^ 63) :
    st.revStr < st'.revStr ∧ isValidTid st'.revStr = true := by
  have ⟨hwf', _, hrev_lt, _⟩ := commitWriteBatch_sound hwf hok
  rw [hwf.revStrSync, hwf'.revStrSync]
  exact ⟨encodeTidNat_strictMono hrev_lt hbound, isValidTid_encodeTidNat hbound⟩

/-- **Two-Step Firehose Stream Composition & Monotonicity Corollary**:
    Across sequential commits `st₀ →[ev₁] st₁ →[ev₂] st₂`, firehose sequence numbers and
    logical revisions strictly increase (`ev₁.seq < ev₂.seq`, `st₀.revNat < st₁.revNat < st₂.revNat`),
    and replaying the concatenated firehose op stream `ev₁.ops ++ ev₂.ops` from `st₀.mst`
    reconstructs `st₂.mst`! -/
theorem commitWriteBatch_trace_two
    {kp : KeyPair} {st₀ st₁ st₂ : PureRepoState}
    {ops₁ ops₂ : List RepoWriteOp} {t₁ t₂ : Nat} {iso₁ iso₂ : String}
    {ev₁ ev₂ : FirehoseCommitEvent}
    (hwf₀ : WfRepoState st₀)
    (hc₁ : commitWriteBatch kp st₀ ops₁ t₁ iso₁ = .ok (st₁, ev₁))
    (hc₂ : commitWriteBatch kp st₁ ops₂ t₂ iso₂ = .ok (st₂, ev₂)) :
    WfRepoState st₂ ∧
    ev₁.seq < ev₂.seq ∧
    st₀.revNat < st₁.revNat ∧
    st₁.revNat < st₂.revNat ∧
    replayFirehoseOps st₀.mst (ev₁.ops ++ ev₂.ops) = .ok st₂.mst := by
  have ⟨hwf₁, _, hrev₁, hseq₁, _, hnext₁, _, _, _, _, hrep₁⟩ := commitWriteBatch_sound hwf₀ hc₁
  have ⟨hwf₂, _, hrev₂, hseq₂, _, _, _, _, _, _, hrep₂⟩ := commitWriteBatch_sound hwf₁ hc₂
  have hseq_lt : ev₁.seq < ev₂.seq := by
    rw [hseq₁, hseq₂]
    exact hnext₁
  exact ⟨hwf₂, hseq_lt, hrev₁, hrev₂, replayFirehoseOps_append ev₁.ops ev₂.ops hrep₁ hrep₂⟩

/-- **End-to-End Multi-Commit Reachability & Non-Vacuity Theorem (`repo_lifecycle_nonvacuous`)**:
    With **zero `.ok` hypotheses** and **zero `WfRepoState` assumptions**, starting from
    `initPureRepoState signingKey did t₀ 1` for any distinct record paths `k₁ ≠ k₂`:
    1. Commit 1 (`[.create k₁ r₁, .create k₂ r₂]`) unconditionally succeeds with `.ok (st₁, ev₁)`.
    2. Commit 2 (`[.update k₁ r₁', .delete k₂]`) unconditionally succeeds with `.ok (st₂, ev₂)`.
    3. `WfRepoState` holds at every state (`st₀`, `st₁`, `st₂`).
    4. `st₁` binds `k₁ ↦ cid(r₁)` and `k₂ ↦ cid(r₂)`, while `st₂` updates `k₁ ↦ cid(r₁')`,
       deletes `k₂` (`none`), and preserves `none` on every other path `q ∉ {k₁, k₂}`.
    5. Firehose sequence numbers advance `ev₀.seq = 1`, `ev₁.seq = 2`, `ev₂.seq = 3`,
       revisions satisfy `st₀.revNat < st₁.revNat < st₂.revNat`, and replaying `ev₁.ops ++ ev₂.ops`
       on `st₀.mst` reconstructs `st₂.mst`! -/
theorem repo_lifecycle_nonvacuous
    (signingKey : KeyPair) (did : String)
    {k₁ k₂ : String} (hne : k₁ ≠ k₂)
    (r₁ r₁' r₂ : CborVal)
    (t₀ t₁ t₂ : Nat) (iso₁ iso₂ : String) :
    let (st₀, ev₀) := initPureRepoState signingKey did t₀ 1
    ∃ (st₁ : PureRepoState) (ev₁ : FirehoseCommitEvent)
      (st₂ : PureRepoState) (ev₂ : FirehoseCommitEvent),
      commitWriteBatch signingKey st₀ [.create k₁ r₁, .create k₂ r₂] t₁ iso₁ = .ok (st₁, ev₁) ∧
      commitWriteBatch signingKey st₁ [.update k₁ r₁', .delete k₂] t₂ iso₂ = .ok (st₂, ev₂) ∧
      WfRepoState st₀ ∧ WfRepoState st₁ ∧ WfRepoState st₂ ∧
      st₁.mst.get k₁ = some (CID.forDagCbor (DagCbor.encode r₁)) ∧
      st₁.mst.get k₂ = some (CID.forDagCbor (DagCbor.encode r₂)) ∧
      st₂.mst.get k₁ = some (CID.forDagCbor (DagCbor.encode r₁')) ∧
      st₂.mst.get k₂ = none ∧
      (∀ q, q ≠ k₁ → q ≠ k₂ → st₂.mst.get q = none) ∧
      ev₀.seq = 1 ∧ ev₁.seq = 2 ∧ ev₂.seq = 3 ∧
      st₀.revNat < st₁.revNat ∧ st₁.revNat < st₂.revNat ∧
      replayFirehoseOps st₀.mst (ev₁.ops ++ ev₂.ops) = .ok st₂.mst := by
  dsimp only
  have hinit := initPureRepoState_wf signingKey did t₀ 1
  dsimp only at hinit
  rcases hinit with ⟨hwf₀, hev₀_seq, hst₀_next, hst₀_mst⟩
  let st₀ := (initPureRepoState signingKey did t₀ 1).1
  let ev₀ := (initPureRepoState signingKey did t₀ 1).2
  let c₁ := CID.forDagCbor (DagCbor.encode r₁)
  let c₁' := CID.forDagCbor (DagCbor.encode r₁')
  let c₂ := CID.forDagCbor (DagCbor.encode r₂)
  -- Step 1: Commit 1 ([.create k₁ r₁, .create k₂ r₂]) unconditionally succeeds
  have h₀_get : ∀ q, st₀.mst.get q = none := by
    intro q; rw [hst₀_mst]; exact PureMST.empty_get q
  have hop1_1 : ∃ fop blk blobs,
      applySingleOpToMst st₀.mst (.create k₁ r₁) = .ok (st₀.mst.insert k₁ c₁, fop, blk, blobs) := by
    simp [applySingleOpToMst, h₀_get k₁, c₁]
  rcases hop1_1 with ⟨fop1_1, blk1_1, blobs1_1, h1_1⟩
  have hwf_m1 : WfMST atprotoKeyHeight (st₀.mst.insert k₁ c₁) :=
    PureMST.insertWith_wf hwf₀.wfMst k₁ c₁
  have hm1_k₂ : (st₀.mst.insert k₁ c₁).get k₂ = none := by
    rw [PureMST.get_insert_other hwf₀.wfMst hne.symm c₁, h₀_get k₂]
  have hop1_2 : ∃ fop blk blobs,
      applySingleOpToMst (st₀.mst.insert k₁ c₁) (.create k₂ r₂) =
        .ok ((st₀.mst.insert k₁ c₁).insert k₂ c₂, fop, blk, blobs) := by
    simp [applySingleOpToMst, hm1_k₂, c₂]
  rcases hop1_2 with ⟨fop1_2, blk1_2, blobs1_2, h1_2⟩
  have hvb₁ : ValidWriteBatch st₀.mst [.create k₁ r₁, .create k₂ r₂] :=
    ValidWriteBatch.cons h1_1 (ValidWriteBatch.cons h1_2 (ValidWriteBatch.nil _))
  rcases (commitWriteBatch_ok_iff signingKey st₀ [.create k₁ r₁, .create k₂ r₂] t₁ iso₁).mpr hvb₁ with
    ⟨⟨st₁, ev₁⟩, hc₁⟩
  have hst₁_mst : st₁.mst = (st₀.mst.insert k₁ c₁).insert k₂ c₂ := by
    unfold commitWriteBatch at hc₁
    simp only [applyWriteBatchToMst, bind, Except.bind, pure, Except.pure, h1_1, h1_2] at hc₁
    injection hc₁ with hpair
    injection hpair with hst _
    rw [← hst]
  have ⟨hwf₁, _, hrev₁, hev₁_seq, hst₁_next, _⟩ := commitWriteBatch_sound hwf₀ hc₁
  have hst₁_k₁ : st₁.mst.get k₁ = some c₁ := by
    rw [hst₁_mst, PureMST.get_insert_other hwf_m1 hne c₂, PureMST.get_insert_self hwf₀.wfMst k₁ c₁]
  have hst₁_k₂ : st₁.mst.get k₂ = some c₂ := by
    rw [hst₁_mst, PureMST.get_insert_self hwf_m1 k₂ c₂]
  have hst₁_other : ∀ q, q ≠ k₁ → q ≠ k₂ → st₁.mst.get q = none := by
    intro q hq1 hq2
    rw [hst₁_mst, PureMST.get_insert_other hwf_m1 hq2 c₂,
        PureMST.get_insert_other hwf₀.wfMst hq1 c₁, h₀_get q]
  -- Step 2: Commit 2 ([.update k₁ r₁', .delete k₂]) unconditionally succeeds
  have hop2_1 : ∃ fop blk blobs,
      applySingleOpToMst st₁.mst (.update k₁ r₁') = .ok (st₁.mst.insert k₁ c₁', fop, blk, blobs) := by
    simp [applySingleOpToMst, hst₁_k₁, c₁']
  rcases hop2_1 with ⟨fop2_1, blk2_1, blobs2_1, h2_1⟩
  have hwf_m3 : WfMST atprotoKeyHeight (st₁.mst.insert k₁ c₁') :=
    PureMST.insertWith_wf hwf₁.wfMst k₁ c₁'
  have hm3_k₂ : (st₁.mst.insert k₁ c₁').get k₂ = some c₂ := by
    rw [PureMST.get_insert_other hwf₁.wfMst hne.symm c₁', hst₁_k₂]
  have hop2_2 : ∃ fop blk blobs,
      applySingleOpToMst (st₁.mst.insert k₁ c₁') (.delete k₂) =
        .ok ((st₁.mst.insert k₁ c₁').erase k₂, fop, blk, blobs) := by
    simp [applySingleOpToMst, hm3_k₂]
  rcases hop2_2 with ⟨fop2_2, blk2_2, blobs2_2, h2_2⟩
  have hvb₂ : ValidWriteBatch st₁.mst [.update k₁ r₁', .delete k₂] :=
    ValidWriteBatch.cons h2_1 (ValidWriteBatch.cons h2_2 (ValidWriteBatch.nil _))
  rcases (commitWriteBatch_ok_iff signingKey st₁ [.update k₁ r₁', .delete k₂] t₂ iso₂).mpr hvb₂ with
    ⟨⟨st₂, ev₂⟩, hc₂⟩
  have hst₂_mst : st₂.mst = (st₁.mst.insert k₁ c₁').erase k₂ := by
    unfold commitWriteBatch at hc₂
    simp only [applyWriteBatchToMst, bind, Except.bind, pure, Except.pure, h2_1, h2_2] at hc₂
    injection hc₂ with hpair
    injection hpair with hst _
    rw [← hst]
  have ⟨hwf₂, _, hrev₂, hev₂_seq, _⟩ := commitWriteBatch_sound hwf₁ hc₂
  have ⟨_, _, _, _, htrace_rep⟩ := commitWriteBatch_trace_two hwf₀ hc₁ hc₂
  have hst₂_k₁ : st₂.mst.get k₁ = some c₁' := by
    rw [hst₂_mst, PureMST.get_erase_other hwf_m3 hne, PureMST.get_insert_self hwf₁.wfMst k₁ c₁']
  have hst₂_k₂ : st₂.mst.get k₂ = none := by
    rw [hst₂_mst, PureMST.get_erase_self hwf_m3 k₂]
  have hst₂_other : ∀ q, q ≠ k₁ → q ≠ k₂ → st₂.mst.get q = none := by
    intro q hq1 hq2
    rw [hst₂_mst, PureMST.get_erase_other hwf_m3 hq2,
        PureMST.get_insert_other hwf₁.wfMst hq1 c₁', hst₁_other q hq1 hq2]
  refine ⟨st₁, ev₁, st₂, ev₂, hc₁, hc₂, hwf₀, hwf₁, hwf₂,
          hst₁_k₁, hst₁_k₂, hst₂_k₁, hst₂_k₂, hst₂_other,
          hev₀_seq, ?_, ?_, hrev₁, hrev₂, htrace_rep⟩
  · omega
  · omega

end LeanPDS.Proofs
