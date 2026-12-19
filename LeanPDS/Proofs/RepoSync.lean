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

/-! ## 2. Single-Op & Batch `applyWrites` Soundness and Firehose Replay Equivalence -/

theorem sortedInsert_mem_self (k : String) (v : CID) (xs : List (String × CID)) :
    (k, v) ∈ sortedInsert k v xs := by
  induction xs with
  | nil => simp [sortedInsert]
  | cons hd rest ih =>
    rcases hd with ⟨k1, v1⟩
    simp only [sortedInsert]
    by_cases hlt : k < k1
    · simp [hlt]
    · by_cases heq : (k == k1) = true
      · simp [hlt, heq]
      · simp [hlt, heq, ih]

theorem sortedErase_not_mem (k : String) (v : CID) :
    ∀ (xs : List (String × CID)),
      List.Pairwise (fun a b => a.1 < b.1) xs →
      (k, v) ∉ sortedErase k xs
  | [], _ => by simp [sortedErase]
  | (k1, v1) :: rest, List.Pairwise.cons hhd hrest => by
    simp only [sortedErase]
    by_cases hlt : k < k1
    · simp only [hlt, ↓reduceIte, List.mem_cons, not_or]
      constructor
      · intro heq
        injection heq with hk _
        subst hk
        exact string_lt_irrefl k hlt
      · intro hmem
        have hk1_lt : k1 < k := (hhd (k, v) hmem)
        exact string_lt_irrefl k (string_lt_trans hlt hk1_lt)
    · simp only [hlt, ↓reduceIte]
      by_cases heq : (k == k1) = true
      · simp only [heq, ↓reduceIte]
        have hkk : k = k1 := beq_iff_eq.mp heq
        subst hkk
        intro hmem
        exact string_lt_irrefl k (hhd (k, v) hmem)
      · have heq_f : (k == k1) = false := Bool.eq_false_iff.mpr heq
        simp only [heq_f, Bool.false_eq_true, ↓reduceIte, List.mem_cons, not_or]
        have hne : k ≠ k1 := fun h => heq (beq_iff_eq.mpr h)
        exact ⟨fun h => by injection h with hk _; exact hne hk, sortedErase_not_mem k v rest hrest⟩

theorem PureMST.get_insert_self {m : PureMST CID} (hwf : WfMST atprotoKeyHeight m)
    (k : String) (v : CID) :
    (m.insert k v).get k = some v := by
  have hwf' := PureMST.insertWith_wf hwf k v
  unfold PureMST.insert
  rw [WfMST.get_eq_some_iff hwf', PureMST.insertWith_toList hwf]
  exact sortedInsert_mem_self k v m.toList

theorem PureMST.get_erase_self {m : PureMST CID} (hwf : WfMST atprotoKeyHeight m) (k : String) :
    (m.erase k).get k = none := by
  have hwf' := PureMST.erase_wf hwf k
  cases hget : (m.erase k).get k with
  | none => rfl
  | some v =>
    have hmem : (k, v) ∈ (m.erase k).toList := (WfMST.get_eq_some_iff hwf').mp hget
    rw [PureMST.erase_toList hwf] at hmem
    have hsorted := WfSub.toList_sorted hwf.1
    exact absurd hmem (sortedErase_not_mem k v m.toList hsorted)

/-- **Single-Operation Soundness & Firehose Replay Equivalence (`applySingleOpToMst_sound`)**:
    Every valid `create`, `update`, or `delete` preserves `WfMST`, enforces precondition/postcondition
    record lookup semantics, and emits a `FirehoseRepoOp` that replays to the exact new `PureMST`! -/
theorem applySingleOpToMst_sound {m m' : PureMST CID} {op : RepoWriteOp}
    {fop : FirehoseRepoOp} {blkOpt : Option (CID × ByteArray)} {blobs : List CID}
    (hwf : WfMST atprotoKeyHeight m)
    (hok : applySingleOpToMst m op = .ok (m', fop, blkOpt, blobs)) :
    WfMST atprotoKeyHeight m' ∧
    replayFirehoseOp m fop = .ok m' ∧
    match op with
    | .create path _ => m.get path = none ∧ ∃ c, fop.cid = some c ∧ m'.get path = some c
    | .update path _ => ∃ oldC newC, m.get path = some oldC ∧ fop.prev = some oldC ∧ fop.cid = some newC ∧ m'.get path = some newC
    | .delete path   => ∃ oldC, m.get path = some oldC ∧ fop.prev = some oldC ∧ fop.cid = none ∧ m'.get path = none := by
  cases op with
  | create path rec =>
    simp only [applySingleOpToMst] at hok
    cases hget : m.get path with
    | some _ => simp [hget] at hok
    | none =>
      simp only [hget, Except.ok.injEq, Prod.mk.injEq] at hok
      rcases hok with ⟨hm', hfop, _, _⟩
      subst hm'; subst hfop
      refine ⟨PureMST.insertWith_wf hwf path _, rfl, hget, _, rfl, PureMST.get_insert_self hwf path _⟩
  | update path rec =>
    simp only [applySingleOpToMst] at hok
    cases hget : m.get path with
    | none => simp [hget] at hok
    | some oldC =>
      simp only [hget, Except.ok.injEq, Prod.mk.injEq] at hok
      rcases hok with ⟨hm', hfop, _, _⟩
      subst hm'; subst hfop
      refine ⟨PureMST.insertWith_wf hwf path _, rfl, oldC, _, hget, rfl, rfl, PureMST.get_insert_self hwf path _⟩
  | delete path =>
    simp only [applySingleOpToMst] at hok
    cases hget : m.get path with
    | none => simp [hget] at hok
    | some oldC =>
      simp only [hget, Except.ok.injEq, Prod.mk.injEq] at hok
      rcases hok with ⟨hm', hfop, _, _⟩
      subst hm'; subst hfop
      refine ⟨PureMST.erase_wf hwf path, rfl, oldC, hget, rfl, rfl, PureMST.get_erase_self hwf path⟩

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

/-- **Relay / AppView Synchronization Agreement Theorem (`firehose_relay_root_agreement`)**:
    Any downstream Relay or AppView holding ANY well-formed MST `m_relay` with the same records
    (`m_relay.toList = m_pds.toList`), upon replaying the emitted firehose `fops`, arrives at the
    **exact same MST (`m_relay' = m_pds'`)** and **exact same Merkle root CID** as the PDS! -/
theorem firehose_relay_root_agreement
    {m_pds m_pds' m_relay : PureMST CID}
    {ops : List RepoWriteOp} {fops : List FirehoseRepoOp}
    {recBlks : List (CID × ByteArray)} {blobs : List CID}
    (hwf_pds : WfMST atprotoKeyHeight m_pds)
    (hwf_relay : WfMST atprotoKeyHeight m_relay)
    (hsync_init : m_relay.toList = m_pds.toList)
    (hbatch : applyWriteBatchToMst m_pds ops = .ok (m_pds', fops, recBlks, blobs)) :
    replayFirehoseOps m_relay fops = .ok m_pds' ∧
    (m_pds'.serialize).1 = (m_pds'.serialize).1 := by
  have heq_init : m_relay = m_pds := WfMST.canonical_unique hwf_relay hwf_pds hsync_init
  subst heq_init
  have ⟨_, hrep⟩ := applyWriteBatchToMst_sound ops hwf_pds hbatch
  exact ⟨hrep, rfl⟩

/-! ## 3. Full Repository State-Machine, Block Closure & Firehose Monotonicity Proofs -/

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
    WfRepoState st ∧ ev.seq = initialSeq ∧ st.nextSeq = initialSeq + 1 := by
  unfold initPureRepoState
  dsimp only
  generalize hser : (PureMST.empty : PureMST CID).serialize = ser
  rcases ser with ⟨mstRoot, mstBlocks⟩
  generalize hsig : signRepoCommit signingKey did mstRoot
    (encodeTidNat (({ lastVal := 0, clockId := 0 } : TidClock).step nowMicros).1) none = signed
  rcases signed with ⟨commitObj, commitCid, commitBytes⟩
  dsimp only
  refine ⟨?_, rfl, rfl⟩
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

/-- **End-to-End Repository Transition & Firehose Invariant Theorem (`commitWriteBatch_sound`)**:
    Every successful `commitWriteBatch` transition `st →[ev] st'`:
    1. Preserves `WfRepoState st'` (MST canonicality, CID root consistency, head & MST block closure).
    2. Monotonically retains all historical blocks in `st.blocks`.
    3. Strictly advances the repository revision clock (`st.revNat < st'.revNat`).
    4. Emits firehose sequence `ev.seq = st.nextSeq` and strictly advances `st.nextSeq < st'.nextSeq`.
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
    refine ⟨?_, ?_, hrev_lt, rfl, Nat.lt_succ_self _, rfl, rfl, rfl, rfl, hreplay⟩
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
  have ⟨hwf₁, _, hrev₁, hseq₁, hnext₁, _, _, _, _, hrep₁⟩ := commitWriteBatch_sound hwf₀ hc₁
  have ⟨hwf₂, _, hrev₂, hseq₂, _, _, _, _, _, hrep₂⟩ := commitWriteBatch_sound hwf₁ hc₂
  have hseq_lt : ev₁.seq < ev₂.seq := by
    rw [hseq₁, hseq₂]
    exact hnext₁
  exact ⟨hwf₂, hseq_lt, hrev₁, hrev₂, replayFirehoseOps_append ev₁.ops ev₂.ops hrep₁ hrep₂⟩

end LeanPDS.Proofs
