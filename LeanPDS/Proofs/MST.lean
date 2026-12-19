import LeanPDS.ATProto.MST

namespace LeanPDS.Proofs

open LeanPDS.ATProto

/-! ## 1. Strict Linear Order Helpers on `String` Keys -/

theorem string_lt_irrefl (a : String) : ¬(a < a) :=
  Std.lt_irrefl

theorem string_lt_trans {a b c : String} (h1 : a < b) (h2 : b < c) : a < c :=
  Std.lt_trans h1 h2

theorem string_lt_asymm {a b : String} (h : a < b) : ¬(b < a) :=
  fun hba => Std.lt_irrefl (Std.lt_trans h hba)

theorem string_lt_trichotomy (a b : String) : a < b ∨ a = b ∨ b < a :=
  Std.lt_trichotomy a b

theorem string_ne_of_lt {a b : String} (h : a < b) : a ≠ b := by
  intro heq
  subst heq
  exact string_lt_irrefl a h

/-! ## 2. Key Interval Bounds & ATProto v3 MST Inductive Well-Formedness -/

def BelowLo (lo : Option String) (k : String) : Prop :=
  match lo with
  | none => True
  | some a => a < k

def AboveHi (hi : Option String) (k : String) : Prop :=
  match hi with
  | none => True
  | some b => k < b

def InBounds (lo hi : Option String) (k : String) : Prop :=
  BelowLo lo k ∧ AboveHi hi k

theorem BelowLo.trans_lt {lo : Option String} {a b : String}
    (h1 : BelowLo lo a) (h2 : a < b) : BelowLo lo b := by
  cases lo with
  | none => trivial
  | some _ => exact string_lt_trans h1 h2

theorem AboveHi.trans_lt {hi : Option String} {a b : String}
    (h1 : a < b) (h2 : AboveHi hi b) : AboveHi hi a := by
  cases hi with
  | none => trivial
  | some _ => exact string_lt_trans h1 h2

section MSTProofs
variable {V : Type}

-- First-order inductive specification of canonical ATProto v3 MST subtrees:
-- 1. Empty non-root subtrees are uniquely `.empty` (no empty node `{ l: null, e: [] }`).
-- 2. Every entry key `k` at layer `L` has `height k = L` and strictly lies in `(lo, hi)`.
-- 3. Children below layer `0` are `.empty`; children below `L + 1` satisfy `WfSub` at `L`.
mutual
  inductive WfSub (height : String → Nat) : Nat → Option String → Option String → MstSub V → Prop where
    | empty {L lo hi} : WfSub height L lo hi .empty
    | node {L lo hi l es} :
        (l ≠ .empty ∨ es ≠ .nil) →
        WfEntries height L lo hi l es →
        WfSub height L lo hi (.node l es)

  inductive WfChild (height : String → Nat) : Nat → Option String → Option String → MstSub V → Prop where
    | zero {lo hi} : WfChild height 0 lo hi .empty
    | succ {L lo hi t} : WfSub height L lo hi t → WfChild height (L + 1) lo hi t

  inductive WfEntries (height : String → Nat) :
      Nat → Option String → Option String → MstSub V → MstEntries V → Prop where
    | nil {L lo hi l} : WfChild height L lo hi l → WfEntries height L lo hi l .nil
    | cons {L lo hi k v l r rest} :
        InBounds lo hi k →
        height k = L →
        WfChild height L lo (some k) l →
        WfEntries height L (some k) hi r rest →
        WfEntries height L lo hi l (.cons k v r rest)
end

/-- Top-level repository MST invariant (including ATProto Top-Pruning & Layer-0 Empty Root rules). -/
def WfMST (height : String → Nat) (m : PureMST V) : Prop :=
  WfSub height m.layer none none m.root ∧
  match m.root with
  | .empty => m.layer = 0
  | .node _ .nil => False
  | .node _ (.cons _ _ _ _) => True

theorem WfSub.of_mkSub {height : String → Nat} {L : Nat} {lo hi : Option String}
    {l : MstSub V} {es : MstEntries V} (hes : WfEntries height L lo hi l es) :
    WfSub height L lo hi (mkSub l es) := by
  cases l with
  | empty =>
    cases es with
    | nil => exact WfSub.empty
    | cons _ _ _ _ => exact WfSub.node (Or.inr (by intro h; nomatch h)) hes
  | node _ _ =>
    cases es with
    | nil => exact WfSub.node (Or.inl (by intro h; nomatch h)) hes
    | cons _ _ _ _ => exact WfSub.node (Or.inl (by intro h; nomatch h)) hes

@[simp] theorem mkSub_toList (l : MstSub V) (es : MstEntries V) :
    (mkSub l es).toList = l.toList ++ es.toList := by
  cases l <;> cases es <;> rfl

/-! ## 3. Bound Widening, Member Bounds & Non-Emptiness Lemmas -/

mutual
  theorem WfSub.widen {height : String → Nat} {L : Nat} {lo lo' hi hi' : Option String} {t : MstSub V}
      (hlo : ∀ x, BelowLo lo x → BelowLo lo' x)
      (hhi : ∀ x, AboveHi hi x → AboveHi hi' x)
      (hwf : WfSub height L lo hi t) :
      WfSub height L lo' hi' t := by
    cases t with
    | empty => exact WfSub.empty
    | node l es =>
      cases hwf with
      | node hne hes => exact WfSub.node hne (WfEntries.widen hlo hhi hes)
  termination_by (L, 2 * t.sz + 1)

  theorem WfChild.widen {height : String → Nat} {L : Nat} {lo lo' hi hi' : Option String} {t : MstSub V}
      (hlo : ∀ x, BelowLo lo x → BelowLo lo' x)
      (hhi : ∀ x, AboveHi hi x → AboveHi hi' x)
      (hwf : WfChild height L lo hi t) :
      WfChild height L lo' hi' t := by
    cases L with
    | zero =>
      cases hwf with
      | zero => exact WfChild.zero
    | succ L' =>
      cases hwf with
      | succ hs => exact WfChild.succ (WfSub.widen hlo hhi hs)
  termination_by (L, 2 * t.sz)

  theorem WfEntries.widen {height : String → Nat} {L : Nat} {lo lo' hi hi' : Option String}
      {l : MstSub V} {es : MstEntries V}
      (hlo : ∀ x, BelowLo lo x → BelowLo lo' x)
      (hhi : ∀ x, AboveHi hi x → AboveHi hi' x)
      (hwf : WfEntries height L lo hi l es) :
      WfEntries height L lo' hi' l es := by
    cases es with
    | nil =>
      cases hwf with
      | nil hc => exact WfEntries.nil (WfChild.widen hlo hhi hc)
    | cons k v r rest =>
      cases hwf with
      | cons hb hh hcl hrest =>
        exact WfEntries.cons ⟨hlo _ hb.1, hhi _ hb.2⟩ hh
          (WfChild.widen hlo (fun _ hx => hx) hcl)
          (WfEntries.widen (fun _ hx => hx) hhi hrest)
  termination_by (L, 2 * (l.sz + es.sz))
end

mutual
  theorem WfSub.mem_props {height : String → Nat} {L : Nat} {lo hi : Option String}
      {t : MstSub V} {k : String} {v : V}
      (hwf : WfSub height L lo hi t) (hmem : (k, v) ∈ t.toList) :
      InBounds lo hi k ∧ height k ≤ L := by
    cases t with
    | empty => simp [MstSub.toList] at hmem
    | node l es =>
      cases hwf with
      | node _ hes =>
        simp only [MstSub.toList, List.mem_append] at hmem
        exact WfEntries.mem_props hes hmem
  termination_by (L, 2 * t.sz + 1)

  theorem WfChild.mem_props {height : String → Nat} {L : Nat} {lo hi : Option String}
      {t : MstSub V} {k : String} {v : V}
      (hwf : WfChild height L lo hi t) (hmem : (k, v) ∈ t.toList) :
      InBounds lo hi k ∧ height k < L := by
    cases L with
    | zero =>
      cases hwf with
      | zero => simp [MstSub.toList] at hmem
    | succ L' =>
      cases hwf with
      | succ hs =>
        have ⟨hb, hle⟩ := WfSub.mem_props hs hmem
        exact ⟨hb, Nat.lt_succ_of_le hle⟩
  termination_by (L, 2 * t.sz)

  theorem WfEntries.mem_props {height : String → Nat} {L : Nat} {lo hi : Option String}
      {l : MstSub V} {es : MstEntries V} {k : String} {v : V}
      (hwf : WfEntries height L lo hi l es)
      (hmem : (k, v) ∈ l.toList ∨ (k, v) ∈ es.toList) :
      InBounds lo hi k ∧ height k ≤ L := by
    cases es with
    | nil =>
      cases hwf with
      | nil hc =>
        simp only [MstEntries.toList, List.not_mem_nil, or_false] at hmem
        have ⟨hb, hlt⟩ := WfChild.mem_props hc hmem
        exact ⟨hb, Nat.le_of_lt hlt⟩
    | cons k1 v1 r rest =>
      cases hwf with
      | cons hb1 hh1 hcl hrest =>
        rcases hmem with hl | hes
        · have ⟨⟨hblo, hahi⟩, hlt⟩ := WfChild.mem_props hcl hl
          exact ⟨⟨hblo, AboveHi.trans_lt hahi hb1.2⟩, Nat.le_of_lt hlt⟩
        · simp only [MstEntries.toList, List.mem_cons, List.mem_append] at hes
          rcases hes with heq | hr_or_rest
          · injection heq with hk _
            subst hk
            exact ⟨hb1, Nat.le_of_eq hh1⟩
          · have ⟨⟨hblo, hahi⟩, hle⟩ := WfEntries.mem_props hrest hr_or_rest
            exact ⟨⟨BelowLo.trans_lt hb1.1 hblo, hahi⟩, hle⟩
  termination_by (L, 2 * (l.sz + es.sz))
end

theorem WfSub.node_toList_ne_nil {height : String → Nat} {L : Nat} {lo hi : Option String}
    {l : MstSub V} {es : MstEntries V} (hwf : WfSub height L lo hi (.node l es)) :
    (MstSub.node l es).toList ≠ [] := by
  cases hwf with
  | node hne hes =>
    cases es with
    | cons _ _ _ _ =>
      simp [MstSub.toList, MstEntries.toList]
    | nil =>
      cases hes with
      | nil hc =>
        cases L with
        | zero =>
          cases hc with
          | zero =>
            rcases hne with h1 | h2
            · exact absurd rfl h1
            · exact absurd rfl h2
        | succ L' =>
          cases hc with
          | succ hs =>
            cases l with
            | empty =>
              rcases hne with h1 | h2
              · exact absurd rfl h1
              · exact absurd rfl h2
            | node ll les =>
              simp only [MstSub.toList, MstEntries.toList, List.append_nil]
              exact WfSub.node_toList_ne_nil hs
termination_by L

/-! ## 4. Key Sortedness & `O(log N)` BST Lookup (`get`) Soundness and Completeness -/

mutual
  theorem WfSub.toList_sorted {height : String → Nat} {L : Nat} {lo hi : Option String} {t : MstSub V}
      (hwf : WfSub height L lo hi t) :
      List.Pairwise (fun a b => a.1 < b.1) t.toList := by
    cases t with
    | empty => exact List.Pairwise.nil
    | node l es =>
      cases hwf with
      | node _ hes => exact WfEntries.toList_sorted hes
  termination_by (L, 2 * t.sz + 1)

  theorem WfChild.toList_sorted {height : String → Nat} {L : Nat} {lo hi : Option String} {t : MstSub V}
      (hwf : WfChild height L lo hi t) :
      List.Pairwise (fun a b => a.1 < b.1) t.toList := by
    cases L with
    | zero =>
      cases hwf with
      | zero => exact List.Pairwise.nil
    | succ L' =>
      cases hwf with
      | succ hs => exact WfSub.toList_sorted hs
  termination_by (L, 2 * t.sz)

  theorem WfEntries.toList_sorted {height : String → Nat} {L : Nat} {lo hi : Option String}
      {l : MstSub V} {es : MstEntries V} (hwf : WfEntries height L lo hi l es) :
      List.Pairwise (fun a b => a.1 < b.1) (l.toList ++ es.toList) := by
    cases es with
    | nil =>
      cases hwf with
      | nil hc =>
        simp only [MstEntries.toList, List.append_nil]
        exact WfChild.toList_sorted hc
    | cons k v r rest =>
      cases hwf with
      | cons _ _ hcl hrest =>
        simp only [MstEntries.toList]
        rw [List.pairwise_append]
        refine ⟨WfChild.toList_sorted hcl, ?_, ?_⟩
        · apply List.Pairwise.cons
          · intro p hp
            simp only [List.mem_append] at hp
            exact (WfEntries.mem_props hrest hp).1.1
          · exact WfEntries.toList_sorted hrest
        · intro a ha b hb
          have ha_lt := (WfChild.mem_props hcl ha).1.2
          simp only [List.mem_cons, List.mem_append] at hb
          rcases hb with rfl | hbr
          · exact ha_lt
          · exact string_lt_trans ha_lt (WfEntries.mem_props hrest hbr).1.1
  termination_by (L, 2 * (l.sz + es.sz))
end

mutual
  theorem WfSub.get_eq_some_iff {height : String → Nat} {L : Nat} {lo hi : Option String}
      {t : MstSub V} {q : String} {v : V} (hwf : WfSub height L lo hi t) :
      t.get q = some v ↔ (q, v) ∈ t.toList := by
    cases t with
    | empty => simp [MstSub.get, MstSub.toList]
    | node l es =>
      cases hwf with
      | node _ hes =>
        simp only [MstSub.get, MstSub.toList, List.mem_append]
        exact WfEntries.get_eq_some_iff hes
  termination_by (L, 2 * t.sz + 1)

  theorem WfChild.get_eq_some_iff {height : String → Nat} {L : Nat} {lo hi : Option String}
      {t : MstSub V} {q : String} {v : V} (hwf : WfChild height L lo hi t) :
      t.get q = some v ↔ (q, v) ∈ t.toList := by
    cases L with
    | zero =>
      cases hwf with
      | zero => simp [MstSub.get, MstSub.toList]
    | succ L' =>
      cases hwf with
      | succ hs => exact WfSub.get_eq_some_iff hs
  termination_by (L, 2 * t.sz)

  theorem WfEntries.get_eq_some_iff {height : String → Nat} {L : Nat} {lo hi : Option String}
      {l : MstSub V} {es : MstEntries V} {q : String} {v : V}
      (hwf : WfEntries height L lo hi l es) :
      es.getWithLeft l q = some v ↔ ((q, v) ∈ l.toList ∨ (q, v) ∈ es.toList) := by
    cases es with
    | nil =>
      cases hwf with
      | nil hc =>
        simp only [MstEntries.getWithLeft, MstEntries.toList, List.not_mem_nil, or_false]
        exact WfChild.get_eq_some_iff hc
    | cons k vk r rest =>
      cases hwf with
      | cons _ _ hcl hrest =>
        simp only [MstEntries.getWithLeft, MstEntries.toList, List.mem_cons, List.mem_append]
        by_cases hqk : q < k
        · simp only [hqk, ↓reduceIte]
          rw [WfChild.get_eq_some_iff hcl]
          constructor
          · exact Or.inl
          · intro hor
            rcases hor with hl | heq | hrr
            · exact hl
            · injection heq with hq _
              subst hq
              exact absurd hqk (string_lt_irrefl q)
            · have hkq : k < q := (WfEntries.mem_props hrest hrr).1.1
              exact absurd (string_lt_trans hqk hkq) (string_lt_irrefl q)
        · simp only [hqk, ↓reduceIte]
          by_cases hqeq : (q == k) = true
          · simp only [hqeq, ↓reduceIte]
            have hqk_eq : q = k := beq_iff_eq.mp hqeq
            subst hqk_eq
            constructor
            · intro hs; injection hs with hv; subst hv; exact Or.inr (Or.inl rfl)
            · intro hor
              rcases hor with hl | heq | hrr
              · exact absurd (WfChild.mem_props hcl hl).1.2 (string_lt_irrefl q)
              · injection heq with _ hv; subst hv; rfl
              · exact absurd (WfEntries.mem_props hrest hrr).1.1 (string_lt_irrefl q)
          · have hqeq_f : (q == k) = false := Bool.eq_false_iff.mpr hqeq
            simp only [hqeq_f, Bool.false_eq_true, ↓reduceIte]
            rw [WfEntries.get_eq_some_iff hrest]
            have hne : q ≠ k := fun h => hqeq (beq_iff_eq.mpr h)
            constructor
            · exact fun hrr => Or.inr (Or.inr hrr)
            · intro hor
              rcases hor with hl | heq | hrr
              · exact absurd (WfChild.mem_props hcl hl).1.2 hqk
              · injection heq with hq _
                exact absurd hq hne
              · exact hrr
  termination_by (L, 2 * (l.sz + es.sz))
end

theorem WfMST.get_eq_some_iff {height : String → Nat} {m : PureMST V} {q : String} {v : V}
    (hwf : WfMST height m) :
    m.get q = some v ↔ (q, v) ∈ m.toList :=
  WfSub.get_eq_some_iff hwf.1

/-! ## 5. Fundamental Canonical Uniqueness Theorem of Merkle Search Trees -/

private theorem append_cons_unique_of_first {α : Type} (P : α → Prop) :
    ∀ {as bs xs ys : List α} {a b : α},
      (∀ x ∈ as, ¬ P x) →
      (∀ y ∈ bs, ¬ P y) →
      P a →
      P b →
      as ++ a :: xs = bs ++ b :: ys →
      as = bs ∧ a = b ∧ xs = ys
  | [], [], _, _, _, _, _, _, _, _, h => by
    simp at h
    exact ⟨rfl, h.1, h.2⟩
  | [], _ :: _, _, _, a, _, _, hbs, ha, _, h => by
    simp at h
    rcases h with ⟨rfl, _⟩
    exact absurd ha (hbs a (List.Mem.head _))
  | a0 :: _, [], _, _, _, b, has, _, _, hb, h => by
    simp at h
    rcases h with ⟨h0, _⟩
    subst h0
    exact absurd hb (has a0 (List.Mem.head _))
  | a0 :: _, _ :: _, _, _, _, _, has, hbs, ha, hb, h => by
    simp at h
    rcases h with ⟨rfl, htail⟩
    have ⟨has_eq, hab, hxs_eq⟩ :=
      append_cons_unique_of_first P
        (fun x hx => has x (List.Mem.tail _ hx))
        (fun y hy => hbs y (List.Mem.tail _ hy))
        ha hb htail
    exact ⟨congrArg (a0 :: ·) has_eq, hab, hxs_eq⟩

set_option maxRecDepth 8192 in
mutual
  theorem WfSub.canonical_unique {height : String → Nat} {L : Nat}
      {lo₁ hi₁ lo₂ hi₂ : Option String} {t₁ t₂ : MstSub V}
      (hwf₁ : WfSub height L lo₁ hi₁ t₁)
      (hwf₂ : WfSub height L lo₂ hi₂ t₂)
      (heq : t₁.toList = t₂.toList) :
      t₁ = t₂ := by
    cases t₁ with
    | empty =>
      cases t₂ with
      | empty => rfl
      | node l₂ es₂ =>
        exact absurd heq.symm (WfSub.node_toList_ne_nil hwf₂)
    | node l₁ es₁ =>
      cases t₂ with
      | empty =>
        exact absurd heq (WfSub.node_toList_ne_nil hwf₁)
      | node l₂ es₂ =>
        cases hwf₁ with
        | node _ hes₁ =>
          cases hwf₂ with
          | node _ hes₂ =>
            simp only [MstSub.toList] at heq
            have ⟨hl, hes⟩ := WfEntries.canonical_unique hes₁ hes₂ heq
            rw [hl, hes]
  termination_by (L, 2 * t₁.sz + 1)

  theorem WfChild.canonical_unique {height : String → Nat} {L : Nat}
      {lo₁ hi₁ lo₂ hi₂ : Option String} {t₁ t₂ : MstSub V}
      (hwf₁ : WfChild height L lo₁ hi₁ t₁)
      (hwf₂ : WfChild height L lo₂ hi₂ t₂)
      (heq : t₁.toList = t₂.toList) :
      t₁ = t₂ := by
    cases L with
    | zero =>
      cases hwf₁ with
      | zero =>
        cases hwf₂ with
        | zero => rfl
    | succ L' =>
      cases hwf₁ with
      | succ hs₁ =>
        cases hwf₂ with
        | succ hs₂ => exact WfSub.canonical_unique hs₁ hs₂ heq
  termination_by (L, 2 * t₁.sz)

  theorem WfEntries.canonical_unique {height : String → Nat} {L : Nat}
      {lo₁ hi₁ lo₂ hi₂ : Option String} {l₁ l₂ : MstSub V} {es₁ es₂ : MstEntries V}
      (hwf₁ : WfEntries height L lo₁ hi₁ l₁ es₁)
      (hwf₂ : WfEntries height L lo₂ hi₂ l₂ es₂)
      (heq : l₁.toList ++ es₁.toList = l₂.toList ++ es₂.toList) :
      l₁ = l₂ ∧ es₁ = es₂ := by
    cases es₁ with
    | nil =>
      cases hwf₁ with
      | nil hc₁ =>
        cases es₂ with
        | nil =>
          cases hwf₂ with
          | nil hc₂ =>
            simp only [MstEntries.toList, List.append_nil] at heq
            exact ⟨WfChild.canonical_unique hc₁ hc₂ heq, rfl⟩
        | cons k₂ v₂ r₂ rest₂ =>
          cases hwf₂ with
          | cons _ hh₂ _ _ =>
            simp only [MstEntries.toList, List.append_nil] at heq
            have hmem : (k₂, v₂) ∈ l₁.toList := by
              rw [heq]
              exact List.mem_append_right _ (List.Mem.head _)
            have hlt := (WfChild.mem_props hc₁ hmem).2
            omega
    | cons k₁ v₁ r₁ rest₁ =>
      cases hwf₁ with
      | cons _ hh₁ hcl₁ hrest₁ =>
        cases es₂ with
        | nil =>
          cases hwf₂ with
          | nil hc₂ =>
            simp only [MstEntries.toList, List.append_nil] at heq
            have hmem : (k₁, v₁) ∈ l₂.toList := by
              rw [← heq]
              exact List.mem_append_right _ (List.Mem.head _)
            have hlt := (WfChild.mem_props hc₂ hmem).2
            omega
        | cons k₂ v₂ r₂ rest₂ =>
          cases hwf₂ with
          | cons _ hh₂ hcl₂ hrest₂ =>
            simp only [MstEntries.toList] at heq
            have ⟨hl_list, hkv, htail⟩ :=
              append_cons_unique_of_first (fun (p : String × V) => height p.1 = L)
                (fun p hp hEq => by have hlt := (WfChild.mem_props hcl₁ hp).2; omega)
                (fun p hp hEq => by have hlt := (WfChild.mem_props hcl₂ hp).2; omega)
                hh₁ hh₂ heq
            injection hkv with hk hv
            have hl_eq := WfChild.canonical_unique hcl₁ hcl₂ hl_list
            have ⟨hr_eq, hrest_eq⟩ := WfEntries.canonical_unique hrest₁ hrest₂ htail
            subst hk; subst hv; subst hl_eq; subst hr_eq; subst hrest_eq
            exact ⟨rfl, rfl⟩
  termination_by (L, 2 * (l₁.sz + es₁.sz))
end

theorem WfMST.layer_eq_maxHeight {height : String → Nat} {m : PureMST V} (hwf : WfMST height m) :
    m.layer = m.toList.foldl (fun acc p => Nat.max acc (height p.1)) 0 := by
  rcases hwf with ⟨hsub, htop⟩
  cases hroot : m.root with
  | empty =>
    rw [hroot] at htop
    simp [PureMST.toList, hroot, MstSub.toList, htop]
  | node l es =>
    rw [hroot] at htop hsub
    cases es with
    | nil => exact False.elim htop
    | cons k v r rest =>
      have foldl_ge : ∀ (xs : List (String × V)) (init : Nat),
          (∀ p ∈ xs, height p.1 ≤ m.layer) →
          init ≤ m.layer →
          xs.foldl (fun acc p => Nat.max acc (height p.1)) init ≤ m.layer := by
        intro xs
        induction xs with
        | nil => intro init _ hinit; exact hinit
        | cons x xs ih =>
          intro init hxs hinit
          simp only [List.foldl_cons]
          apply ih
          · intro p hp; exact hxs p (List.Mem.tail _ hp)
          · exact Nat.max_le.mpr ⟨hinit, hxs x (List.Mem.head _)⟩
      have foldl_mono : ∀ (xs : List (String × V)) {a b : Nat},
          a ≤ b →
          a ≤ xs.foldl (fun acc p => Nat.max acc (height p.1)) b := by
        intro xs
        induction xs with
        | nil => intro a b hab; exact hab
        | cons x xs ih =>
          intro a b hab
          simp only [List.foldl_cons]
          exact ih (Nat.le_trans hab (Nat.le_max_left _ _))
      have foldl_mem_ge : ∀ (xs : List (String × V)) (init : Nat) (q : String × V),
          q ∈ xs →
          height q.1 ≤ xs.foldl (fun acc p => Nat.max acc (height p.1)) init := by
        intro xs
        induction xs with
        | nil => intro _ _ hmem; nomatch hmem
        | cons x xs ih =>
          intro init q hmem
          simp only [List.foldl_cons]
          cases hmem with
          | head => exact foldl_mono xs (Nat.le_max_right init (height x.1))
          | tail _ htail => exact ih _ q htail
      have hle : m.toList.foldl (fun acc p => Nat.max acc (height p.1)) 0 ≤ m.layer := by
        apply foldl_ge
        · intro p hp
          simp only [PureMST.toList, hroot] at hp
          exact (WfSub.mem_props hsub hp).2
        · exact Nat.zero_le _
      have hk_height : height k = m.layer := by
        cases hsub with
        | node _ hes =>
          cases hes with
          | cons _ hh _ _ => exact hh
      have hk_mem : (k, v) ∈ m.toList := by
        simp [PureMST.toList, hroot, MstSub.toList, MstEntries.toList]
      have hge : m.layer ≤ m.toList.foldl (fun acc p => Nat.max acc (height p.1)) 0 := by
        rw [← hk_height]
        exact foldl_mem_ge m.toList 0 (k, v) hk_mem
      exact Nat.le_antisymm hge hle

/-- **Fundamental Canonical Uniqueness Theorem (`WfMST.canonical_unique`)**:
    Any two well-formed top-level `PureMST` repositories with equal key-value lists
    are **identically equal (`m₁ = m₂`)**! -/
theorem WfMST.canonical_unique {height : String → Nat} {m₁ m₂ : PureMST V}
    (hwf₁ : WfMST height m₁) (hwf₂ : WfMST height m₂)
    (heq : m₁.toList = m₂.toList) :
    m₁ = m₂ := by
  have hlayer : m₁.layer = m₂.layer := by
    rw [WfMST.layer_eq_maxHeight hwf₁, WfMST.layer_eq_maxHeight hwf₂, heq]
  cases m₁ with
  | mk l₁ r₁ =>
    cases m₂ with
    | mk l₂ r₂ =>
      simp only at hlayer
      subst hlayer
      have hroot : r₁ = r₂ := WfSub.canonical_unique hwf₁.1 hwf₂.1 heq
      subst hroot
      rfl

/-! ## 6. Canonical Sorted Map Specification & Algebraic Laws -/

def sortedInsert (k : String) (v : V) : List (String × V) → List (String × V)
  | [] => [(k, v)]
  | (k1, v1) :: rest =>
    if k < k1 then (k, v) :: (k1, v1) :: rest
    else if k == k1 then (k, v) :: rest
    else (k1, v1) :: sortedInsert k v rest

def sortedErase (k : String) : List (String × V) → List (String × V)
  | [] => []
  | (k1, v1) :: rest =>
    if k < k1 then (k1, v1) :: rest
    else if k == k1 then rest
    else (k1, v1) :: sortedErase k rest

theorem sortedInsert_append_left (k : String) (v : V) (xs ys : List (String × V))
    (hys : ∀ q ∈ ys, k < q.1) :
    sortedInsert k v (xs ++ ys) = sortedInsert k v xs ++ ys := by
  induction xs with
  | nil =>
    cases ys with
    | nil => rfl
    | cons y ys' =>
      rcases y with ⟨ky, vy⟩
      have hlt : k < ky := hys (ky, vy) (List.Mem.head _)
      simp [sortedInsert, hlt]
  | cons x xs' ih =>
    rcases x with ⟨kx, vx⟩
    simp only [List.cons_append, sortedInsert]
    by_cases hlt : k < kx
    · simp [hlt]
    · by_cases heq : (k == kx) = true
      · simp [hlt, heq]
      · simp [hlt, heq, ih]

theorem sortedInsert_append_right (k : String) (v : V) (xs ys : List (String × V))
    (hxs : ∀ p ∈ xs, p.1 < k) :
    sortedInsert k v (xs ++ ys) = xs ++ sortedInsert k v ys := by
  induction xs with
  | nil => rfl
  | cons x xs' ih =>
    rcases x with ⟨kx, vx⟩
    have hkx : kx < k := hxs (kx, vx) (List.Mem.head _)
    have hnot_lt : ¬(k < kx) := string_lt_asymm hkx
    have hne : (k == kx) = false := beq_eq_false_iff_ne.mpr (string_ne_of_lt hkx).symm
    simp [sortedInsert, hnot_lt, hne, ih (fun p hp => hxs p (List.Mem.tail _ hp))]

theorem sortedInsert_between (k : String) (v : V) (xs ys : List (String × V))
    (hxs : ∀ p ∈ xs, p.1 < k) (hys : ∀ q ∈ ys, k < q.1) :
    sortedInsert k v (xs ++ ys) = xs ++ (k, v) :: ys := by
  rw [sortedInsert_append_right k v xs ys hxs]
  have h0 := sortedInsert_append_left k v [] ys hys
  simpa [sortedInsert] using congrArg (xs ++ ·) h0

theorem sortedErase_append_left (k : String) (xs ys : List (String × V))
    (hys : ∀ q ∈ ys, k < q.1) :
    sortedErase k (xs ++ ys) = sortedErase k xs ++ ys := by
  induction xs with
  | nil =>
    cases ys with
    | nil => rfl
    | cons y ys' =>
      rcases y with ⟨ky, vy⟩
      have hlt : k < ky := hys (ky, vy) (List.Mem.head _)
      simp [sortedErase, hlt]
  | cons x xs' ih =>
    rcases x with ⟨kx, vx⟩
    simp only [List.cons_append, sortedErase]
    by_cases hlt : k < kx
    · simp [hlt]
    · by_cases heq : (k == kx) = true
      · simp [hlt, heq]
      · simp [hlt, heq, ih]

theorem sortedErase_append_right (k : String) (xs ys : List (String × V))
    (hxs : ∀ p ∈ xs, p.1 < k) :
    sortedErase k (xs ++ ys) = xs ++ sortedErase k ys := by
  induction xs with
  | nil => rfl
  | cons x xs' ih =>
    rcases x with ⟨kx, vx⟩
    have hkx : kx < k := hxs (kx, vx) (List.Mem.head _)
    have hnot_lt : ¬(k < kx) := string_lt_asymm hkx
    have hne : (k == kx) = false := beq_eq_false_iff_ne.mpr (string_ne_of_lt hkx).symm
    simp [sortedErase, hnot_lt, hne, ih (fun p hp => hxs p (List.Mem.tail _ hp))]

theorem sortedErase_hit (k : String) (v : V) (xs ys : List (String × V))
    (hxs : ∀ p ∈ xs, p.1 < k) :
    sortedErase k (xs ++ (k, v) :: ys) = xs ++ ys := by
  rw [sortedErase_append_right k xs ((k, v) :: ys) hxs]
  simp [sortedErase, string_lt_irrefl k]

theorem sortedInsert_comm {k₁ k₂ : String} (hne : k₁ ≠ k₂) (v₁ v₂ : V)
    (xs : List (String × V)) :
    sortedInsert k₁ v₁ (sortedInsert k₂ v₂ xs) =
    sortedInsert k₂ v₂ (sortedInsert k₁ v₁ xs) := by
  induction xs with
  | nil =>
    simp only [sortedInsert]
    rcases string_lt_trichotomy k₁ k₂ with h12 | heq | h21
    · have h21_n := string_lt_asymm h12
      have hne21 : (k₂ == k₁) = false := beq_eq_false_iff_ne.mpr hne.symm
      simp [h12, h21_n, hne21]
    · exact absurd heq hne
    · have h12_n := string_lt_asymm h21
      have hne12 : (k₁ == k₂) = false := beq_eq_false_iff_ne.mpr hne
      simp [h21, h12_n, hne12]
  | cons hd rest ih =>
    rcases hd with ⟨k, v⟩
    have hne12 : (k₁ == k₂) = false := beq_eq_false_iff_ne.mpr hne
    have hne21 : (k₂ == k₁) = false := beq_eq_false_iff_ne.mpr hne.symm
    rcases string_lt_trichotomy k₁ k with h1_lt | rfl | h1_gt
    · have h1_eq : (k₁ == k) = false := beq_eq_false_iff_ne.mpr (string_ne_of_lt h1_lt)
      rcases string_lt_trichotomy k₂ k with h2_lt | rfl | h2_gt
      · rcases string_lt_trichotomy k₁ k₂ with h12 | heq | h21
        · have h21_n := string_lt_asymm h12
          simp [sortedInsert, h1_lt, h2_lt, h12, h21_n, hne21]
        · exact absurd heq hne
        · have h12_n := string_lt_asymm h21
          simp [sortedInsert, h1_lt, h2_lt, h21, h12_n, hne12]
      · have h2_lt_n := string_lt_irrefl k₂
        have h21_n := string_lt_asymm h1_lt
        simp [sortedInsert, h1_lt, h2_lt_n, h21_n, hne21]
      · have h2_lt_n := string_lt_asymm h2_gt
        have h2_eq : (k₂ == k) = false := beq_eq_false_iff_ne.mpr (string_ne_of_lt h2_gt).symm
        have h12 := string_lt_trans h1_lt h2_gt
        have h21_n := string_lt_asymm h12
        simp [sortedInsert, h1_lt, h2_lt_n, h2_eq, h21_n, hne21]
    · have h1_lt_n := string_lt_irrefl k₁
      rcases string_lt_trichotomy k₂ k₁ with h21 | heq | h12
      · have h12_n := string_lt_asymm h21
        simp [sortedInsert, h1_lt_n, h21, h12_n, hne12]
      · exact absurd heq.symm hne
      · have h21_n := string_lt_asymm h12
        simp [sortedInsert, h1_lt_n, h21_n, hne21]
    · have h1_lt_n := string_lt_asymm h1_gt
      have h1_eq : (k₁ == k) = false := beq_eq_false_iff_ne.mpr (string_ne_of_lt h1_gt).symm
      rcases string_lt_trichotomy k₂ k with h2_lt | rfl | h2_gt
      · have h21 := string_lt_trans h2_lt h1_gt
        have h12_n := string_lt_asymm h21
        simp [sortedInsert, h1_lt_n, h1_eq, h2_lt, h12_n, hne12]
      · have h2_lt_n := string_lt_irrefl k₂
        simp [sortedInsert, h1_lt_n, h1_eq, h2_lt_n]
      · have h2_lt_n := string_lt_asymm h2_gt
        have h2_eq : (k₂ == k) = false := beq_eq_false_iff_ne.mpr (string_ne_of_lt h2_gt).symm
        simp [sortedInsert, h1_lt_n, h1_eq, h2_lt_n, h2_eq, ih]

theorem sortedInsert_overwrite (k : String) (v₁ v₂ : V) (xs : List (String × V)) :
    sortedInsert k v₂ (sortedInsert k v₁ xs) = sortedInsert k v₂ xs := by
  induction xs with
  | nil =>
    simp [sortedInsert, string_lt_irrefl k]
  | cons hd rest ih =>
    rcases hd with ⟨k1, v1⟩
    simp only [sortedInsert]
    by_cases hlt : k < k1
    · simp [hlt, sortedInsert, string_lt_irrefl k]
    · by_cases heq : (k == k1) = true
      · have hk : k = k1 := beq_iff_eq.mp heq
        subst hk
        simp [string_lt_irrefl k, sortedInsert]
      · simp [hlt, heq, sortedInsert, ih]

theorem sortedErase_sortedInsert_cancel (k : String) (v : V) (xs : List (String × V))
    (hnot : ∀ p ∈ xs, p.1 ≠ k) :
    sortedErase k (sortedInsert k v xs) = xs := by
  induction xs with
  | nil =>
    simp [sortedInsert, sortedErase, string_lt_irrefl k]
  | cons hd rest ih =>
    rcases hd with ⟨k1, v1⟩
    have hne : k ≠ k1 := fun h => hnot (k1, v1) (List.Mem.head _) h.symm
    have hbeq : (k == k1) = false := beq_eq_false_iff_ne.mpr hne
    simp only [sortedInsert, hbeq, Bool.false_eq_true, ↓reduceIte]
    by_cases hlt : k < k1
    · simp [hlt, sortedErase, string_lt_irrefl k]
    · simp [hlt, sortedErase, hbeq, ih (fun p hp => hnot p (List.Mem.tail _ hp))]

/-! ## 7. Operational Verification of `joinSub`, `splitSub`, `insertSub`, `eraseSub` -/

mutual
  theorem joinSub_toList (t₁ t₂ : MstSub V) :
      (joinSub t₁ t₂).toList = t₁.toList ++ t₂.toList := by
    cases t₁ with
    | empty => simp [joinSub, MstSub.toList]
    | node l₁ es₁ =>
      cases t₂ with
      | empty =>
        cases l₁ <;> cases es₁ <;> simp [joinSub, MstSub.toList]
      | node l₂ es₂ =>
        simp only [joinSub]
        rw [mkSub_toList]
        exact appendEntriesJoin_toList l₁ es₁ l₂ es₂
  termination_by t₁.sz

  theorem appendEntriesJoin_toList (l₁ : MstSub V) (es₁ : MstEntries V)
      (l₂ : MstSub V) (es₂ : MstEntries V) :
      (appendEntriesJoin l₁ es₁ l₂ es₂).1.toList ++ (appendEntriesJoin l₁ es₁ l₂ es₂).2.toList =
      (l₁.toList ++ es₁.toList) ++ (l₂.toList ++ es₂.toList) := by
    cases es₁ with
    | nil =>
      have hj := joinSub_toList l₁ l₂
      simp [appendEntriesJoin, MstEntries.toList, hj, List.append_assoc]
    | cons k v r rest =>
      simp only [appendEntriesJoin, MstEntries.toList]
      have ih := appendEntriesJoin_toList r rest l₂ es₂
      simp [ih, List.append_assoc]
  termination_by l₁.sz + es₁.sz
end

mutual
  theorem WfSub.join {height : String → Nat} {L : Nat} {lo hi : Option String} {mid : String}
      {t₁ t₂ : MstSub V}
      (hmid : InBounds lo hi mid)
      (hwf₁ : WfSub height L lo (some mid) t₁)
      (hwf₂ : WfSub height L (some mid) hi t₂) :
      WfSub height L lo hi (joinSub t₁ t₂) := by
    cases t₁ with
    | empty =>
      simp only [joinSub]
      exact WfSub.widen (lo := some mid) (hi := hi)
        (fun _ hx => BelowLo.trans_lt hmid.1 hx) (fun _ hx => hx) hwf₂
    | node l₁ es₁ =>
      cases hwf₁ with
      | node hne₁ hes₁ =>
        cases t₂ with
        | empty =>
          have hkeep : joinSub (.node l₁ es₁) .empty = .node l₁ es₁ := by
            cases l₁ <;> cases es₁ <;> simp [joinSub]
          rw [hkeep]
          exact WfSub.node hne₁
            (WfEntries.widen (lo := lo) (hi := some mid)
              (fun _ hx => hx) (fun _ hx => AboveHi.trans_lt hx hmid.2) hes₁)
        | node l₂ es₂ =>
          cases hwf₂ with
          | node _ hes₂ =>
            simp only [joinSub]
            exact WfSub.of_mkSub (WfEntries.appendJoin hmid hes₁ hes₂)
  termination_by (L, 2 * t₁.sz + 1)

  theorem WfChild.join {height : String → Nat} {L : Nat} {lo hi : Option String} {mid : String}
      {t₁ t₂ : MstSub V}
      (hmid : InBounds lo hi mid)
      (hwf₁ : WfChild height L lo (some mid) t₁)
      (hwf₂ : WfChild height L (some mid) hi t₂) :
      WfChild height L lo hi (joinSub t₁ t₂) := by
    cases L with
    | zero =>
      cases hwf₁ with
      | zero =>
        cases hwf₂ with
        | zero =>
          simp only [joinSub]
          exact WfChild.zero
    | succ L' =>
      cases hwf₁ with
      | succ hs₁ =>
        cases hwf₂ with
        | succ hs₂ => exact WfChild.succ (WfSub.join hmid hs₁ hs₂)
  termination_by (L, 2 * t₁.sz)

  theorem WfEntries.appendJoin {height : String → Nat} {L : Nat} {lo hi : Option String} {mid : String}
      {l₁ l₂ : MstSub V} {es₁ es₂ : MstEntries V}
      (hmid : InBounds lo hi mid)
      (hwf₁ : WfEntries height L lo (some mid) l₁ es₁)
      (hwf₂ : WfEntries height L (some mid) hi l₂ es₂) :
      WfEntries height L lo hi (appendEntriesJoin l₁ es₁ l₂ es₂).1 (appendEntriesJoin l₁ es₁ l₂ es₂).2 := by
    cases es₁ with
    | nil =>
      cases hwf₁ with
      | nil hc₁ =>
        simp only [appendEntriesJoin]
        cases es₂ with
        | nil =>
          cases hwf₂ with
          | nil hc₂ => exact WfEntries.nil (WfChild.join hmid hc₁ hc₂)
        | cons k₂ v₂ r₂ rest₂ =>
          cases hwf₂ with
          | cons hb₂ hh₂ hcl₂ hrest₂ =>
            exact WfEntries.cons ⟨BelowLo.trans_lt hmid.1 hb₂.1, hb₂.2⟩ hh₂
              (WfChild.join (lo := lo) (hi := some k₂) ⟨hmid.1, hb₂.1⟩ hc₁ hcl₂) hrest₂
    | cons k₁ v₁ r₁ rest₁ =>
      cases hwf₁ with
      | cons hb₁ hh₁ hcl₁ hrest₁ =>
        simp only [appendEntriesJoin]
        have hmid' : InBounds (some k₁) hi mid := ⟨hb₁.2, hmid.2⟩
        have hrec := WfEntries.appendJoin hmid' hrest₁ hwf₂
        exact WfEntries.cons ⟨hb₁.1, AboveHi.trans_lt hb₁.2 hmid.2⟩ hh₁ hcl₁ hrec
  termination_by (L, 2 * (l₁.sz + es₁.sz))
end

mutual
  theorem WfSub.split {height : String → Nat} {L : Nat} {lo hi : Option String} {piv : String}
      {t : MstSub V}
      (hpiv : InBounds lo hi piv)
      (hnot : ∀ v, (piv, v) ∉ t.toList)
      (hwf : WfSub height L lo hi t) :
      WfSub height L lo (some piv) (splitSub piv t).1 ∧
      WfSub height L (some piv) hi (splitSub piv t).2 ∧
      (splitSub piv t).1.toList ++ (splitSub piv t).2.toList = t.toList := by
    cases t with
    | empty =>
      rw [splitSub]
      exact ⟨WfSub.empty, WfSub.empty, rfl⟩
    | node l es =>
      cases hwf with
      | node _ hes =>
        simp only [splitSub]
        have hnot' : ∀ v, ¬((piv, v) ∈ l.toList ∨ (piv, v) ∈ es.toList) := fun v hor => by
          apply hnot v
          simpa [MstSub.toList] using hor
        have ⟨hwfl, hwfr, hlist⟩ := WfEntries.split hpiv hnot' hes
        refine ⟨WfSub.of_mkSub hwfl, hwfr, ?_⟩
        rw [mkSub_toList]
        exact hlist
  termination_by (L, 2 * t.sz + 1)

  theorem WfChild.split {height : String → Nat} {L : Nat} {lo hi : Option String} {piv : String}
      {t : MstSub V}
      (hpiv : InBounds lo hi piv)
      (hnot : ∀ v, (piv, v) ∉ t.toList)
      (hwf : WfChild height L lo hi t) :
      WfChild height L lo (some piv) (splitSub piv t).1 ∧
      WfChild height L (some piv) hi (splitSub piv t).2 ∧
      (splitSub piv t).1.toList ++ (splitSub piv t).2.toList = t.toList := by
    cases L with
    | zero =>
      cases hwf with
      | zero =>
        rw [splitSub]
        exact ⟨WfChild.zero, WfChild.zero, rfl⟩
    | succ L' =>
      cases hwf with
      | succ hs =>
        have ⟨h1, h2, h3⟩ := WfSub.split hpiv hnot hs
        exact ⟨WfChild.succ h1, WfChild.succ h2, h3⟩
  termination_by (L, 2 * t.sz)

  theorem WfEntries.split {height : String → Nat} {L : Nat} {lo hi : Option String} {piv : String}
      {l : MstSub V} {es : MstEntries V}
      (hpiv : InBounds lo hi piv)
      (hnot : ∀ v, ¬((piv, v) ∈ l.toList ∨ (piv, v) ∈ es.toList))
      (hwf : WfEntries height L lo hi l es) :
      WfEntries height L lo (some piv) (splitEntries piv l es).1 (splitEntries piv l es).2.1 ∧
      WfSub height L (some piv) hi (splitEntries piv l es).2.2 ∧
      ((splitEntries piv l es).1.toList ++ (splitEntries piv l es).2.1.toList) ++
        (splitEntries piv l es).2.2.toList = l.toList ++ es.toList := by
    cases es with
    | nil =>
      cases hwf with
      | nil hc =>
        have hnotL : ∀ v, (piv, v) ∉ l.toList := fun v hv => hnot v (Or.inl hv)
        have ⟨h1, h2, h3⟩ := WfChild.split hpiv hnotL hc
        have hmk : (splitEntries piv l MstEntries.nil) =
            ((splitSub piv l).1, MstEntries.nil, mkSub (splitSub piv l).2 MstEntries.nil) := by
          rw [splitEntries]
        rw [hmk]
        refine ⟨WfEntries.nil h1, WfSub.of_mkSub (WfEntries.nil h2), ?_⟩
        rw [mkSub_toList]
        simp only [MstEntries.toList, List.append_nil]
        exact h3
    | cons k vk r rest =>
      cases hwf with
      | cons hb hh hcl hrest =>
        simp only [splitEntries]
        by_cases hlt : piv < k
        · simp only [hlt, ↓reduceIte]
          have hnotL : ∀ v, (piv, v) ∉ l.toList := fun v hv => hnot v (Or.inl hv)
          have ⟨h1, h2, h3⟩ := WfChild.split (lo := lo) (hi := some k) ⟨hpiv.1, hlt⟩ hnotL hcl
          have hwfr : WfSub height L (some piv) hi (.node (splitSub piv l).2 (.cons k vk r rest)) :=
            WfSub.node (Or.inr (by intro h; nomatch h))
              (WfEntries.cons ⟨hlt, hb.2⟩ hh h2 hrest)
          refine ⟨WfEntries.nil h1, hwfr, ?_⟩
          simp only [MstSub.toList, MstEntries.toList, List.append_nil]
          rw [← List.append_assoc, h3]
        · simp only [hlt, ↓reduceIte]
          by_cases heq : (piv == k) = true
          · have hpiv_eq : piv = k := beq_iff_eq.mp heq
            subst hpiv_eq
            exfalso
            exact hnot vk (Or.inr (by simp [MstEntries.toList]))
          · have heq_f : (piv == k) = false := Bool.eq_false_iff.mpr heq
            simp only [heq_f, Bool.false_eq_true, ↓reduceIte]
            have hne : piv ≠ k := fun h => heq (beq_iff_eq.mpr h)
            have hkpiv : k < piv := by
              rcases string_lt_trichotomy piv k with h1 | h2 | h3
              · exact absurd h1 hlt
              · exact absurd h2 hne
              · exact h3
            have hnotR : ∀ v, ¬((piv, v) ∈ r.toList ∨ (piv, v) ∈ rest.toList) :=
              fun v hor => hnot v (Or.inr (by
                simp only [MstEntries.toList, List.mem_cons, List.mem_append]
                exact Or.inr hor))
            have ⟨h1, h2, h3⟩ := WfEntries.split (lo := some k) (hi := hi) ⟨hkpiv, hpiv.2⟩ hnotR hrest
            refine ⟨WfEntries.cons ⟨hb.1, hkpiv⟩ hh hcl h1, h2, ?_⟩
            simp only [MstEntries.toList]
            calc
              (l.toList ++ (k, vk) :: ((splitEntries piv r rest).1.toList ++ (splitEntries piv r rest).2.1.toList)) ++
                  (splitEntries piv r rest).2.2.toList
                = l.toList ++ (k, vk) :: (((splitEntries piv r rest).1.toList ++ (splitEntries piv r rest).2.1.toList) ++
                    (splitEntries piv r rest).2.2.toList) := by simp [List.append_assoc]
              _ = l.toList ++ (k, vk) :: (r.toList ++ rest.toList) := by rw [h3]
  termination_by (L, 2 * (l.sz + es.sz))
end

private theorem mst_node_ne_empty {l : MstSub V} {es : MstEntries V} :
    MstSub.node l es ≠ MstSub.empty := fun h => by cases h

private theorem mst_cons_ne_nil {k : String} {v : V} {r : MstSub V} {rest : MstEntries V} :
    MstEntries.cons k v r rest ≠ MstEntries.nil := fun h => by cases h

theorem insertEntriesHere_wf_toList {height : String → Nat} {L : Nat} {hi : Option String}
    {k : String} {v : V} (es : MstEntries V) {lo : Option String} {l : MstSub V}
    (hk_bounds : InBounds lo hi k) (hk_height : height k = L)
    (hwf : WfEntries height L lo hi l es) :
    (insertEntriesHere k v l es).2 ≠ .nil ∧
    WfEntries height L lo hi (insertEntriesHere k v l es).1 (insertEntriesHere k v l es).2 ∧
    (insertEntriesHere k v l es).1.toList ++ (insertEntriesHere k v l es).2.toList =
      sortedInsert k v (l.toList ++ es.toList) := by
  cases es with
  | nil =>
    cases hwf with
    | nil hc =>
      simp only [insertEntriesHere, MstEntries.toList, List.append_nil]
      have hnot : ∀ v', (k, v') ∉ l.toList := fun v' hmem => by
        have hlt := (WfChild.mem_props hc hmem).2
        omega
      have ⟨hc1, hc2, hsplit_list⟩ := WfChild.split hk_bounds hnot hc
      refine ⟨mst_cons_ne_nil,
              WfEntries.cons hk_bounds hk_height hc1 (WfEntries.nil hc2), ?_⟩
      have hlt_left : ∀ p ∈ (splitSub k l).1.toList, p.1 < k :=
        fun p hp => (WfChild.mem_props hc1 hp).1.2
      have hgt_right : ∀ q ∈ (splitSub k l).2.toList, k < q.1 :=
        fun q hq => (WfChild.mem_props hc2 hq).1.1
      rw [← hsplit_list, sortedInsert_between k v _ _ hlt_left hgt_right]
  | cons k1 v1 r rest =>
    cases hwf with
    | cons hb1 hh1 hcl hrest =>
      simp only [insertEntriesHere]
      by_cases hlt : k < k1
      · simp only [hlt, ↓reduceIte]
        have hnot : ∀ v', (k, v') ∉ l.toList := fun v' hmem => by
          have hh := (WfChild.mem_props hcl hmem).2
          omega
        have ⟨hc1, hc2, hsplit_list⟩ := WfChild.split (lo := lo) (hi := some k1) ⟨hk_bounds.1, hlt⟩ hnot hcl
        refine ⟨mst_cons_ne_nil,
                WfEntries.cons hk_bounds hk_height hc1 (WfEntries.cons ⟨hlt, hb1.2⟩ hh1 hc2 hrest), ?_⟩
        simp only [MstEntries.toList]
        have hlt_left : ∀ p ∈ (splitSub k l).1.toList, p.1 < k :=
          fun p hp => (WfChild.mem_props hc1 hp).1.2
        have hgt_right : ∀ q ∈ (splitSub k l).2.toList ++ (k1, v1) :: (r.toList ++ rest.toList), k < q.1 := by
          intro q hq
          simp only [List.mem_append, List.mem_cons] at hq
          rcases hq with hq1 | rfl | hq2
          · exact (WfChild.mem_props hc2 hq1).1.1
          · exact hlt
          · exact string_lt_trans hlt (WfEntries.mem_props hrest hq2).1.1
        have htotal : l.toList ++ (k1, v1) :: (r.toList ++ rest.toList) =
            (splitSub k l).1.toList ++ ((splitSub k l).2.toList ++ (k1, v1) :: (r.toList ++ rest.toList)) := by
          rw [← List.append_assoc, hsplit_list]
        rw [htotal, sortedInsert_between k v _ _ hlt_left hgt_right]
      · simp only [hlt, ↓reduceIte]
        by_cases heq : (k == k1) = true
        · simp only [heq, ↓reduceIte]
          have hkk : k = k1 := beq_iff_eq.mp heq
          subst hkk
          refine ⟨mst_cons_ne_nil, WfEntries.cons hb1 hh1 hcl hrest, ?_⟩
          simp only [MstEntries.toList]
          have hlt_l : ∀ p ∈ l.toList, p.1 < k := fun p hp => (WfChild.mem_props hcl hp).1.2
          rw [sortedInsert_append_right k v l.toList _ hlt_l]
          simp [sortedInsert, string_lt_irrefl k]
        · have heq_f : (k == k1) = false := Bool.eq_false_iff.mpr heq
          simp only [heq_f, Bool.false_eq_true, ↓reduceIte]
          have hne : k ≠ k1 := fun h => heq (beq_iff_eq.mpr h)
          have hk1_lt : k1 < k := by
            rcases string_lt_trichotomy k k1 with h1 | h2 | h3
            · exact absurd h1 hlt
            · exact absurd h2 hne
            · exact h3
          have ⟨_, hwfr, hlistr⟩ :=
            insertEntriesHere_wf_toList (v := v) rest (lo := some k1) (l := r) ⟨hk1_lt, hk_bounds.2⟩ hk_height hrest
          refine ⟨mst_cons_ne_nil, WfEntries.cons hb1 hh1 hcl hwfr, ?_⟩
          simp only [MstEntries.toList]
          have hlt_l : ∀ p ∈ l.toList, p.1 < k :=
            fun p hp => string_lt_trans (WfChild.mem_props hcl hp).1.2 hk1_lt
          rw [sortedInsert_append_right k v l.toList _ hlt_l]
          simp [sortedInsert, hlt, heq_f, hlistr]

mutual
  theorem insertSub_wf_toList {height : String → Nat}
      (L : Nat) {lo hi : Option String} {k : String} (v : V) {t : MstSub V}
      (hkb : InBounds lo hi k)
      (hkh : height k ≤ L)
      (hwf : WfSub height L lo hi t) :
      insertSub height L k v t ≠ .empty ∧
      WfSub height L lo hi (insertSub height L k v t) ∧
      (insertSub height L k v t).toList = sortedInsert k v t.toList := by
    cases L with
    | zero =>
      have hk0 : height k = 0 := Nat.eq_zero_of_le_zero hkh
      cases t with
      | empty =>
        rw [insertSub]
        exact ⟨mst_node_ne_empty,
               WfSub.node (Or.inr mst_cons_ne_nil)
                 (WfEntries.cons hkb hk0 WfChild.zero (WfEntries.nil WfChild.zero)),
               by simp [MstSub.toList, MstEntries.toList, sortedInsert]⟩
      | node l es =>
        cases hwf with
        | node _ hes =>
          rw [insertSub]
          have ⟨hne, hwfe, hlist⟩ := insertEntriesHere_wf_toList (v := v) es hkb hk0 hes
          exact ⟨mst_node_ne_empty, WfSub.node (Or.inr hne) hwfe, by simpa [MstSub.toList] using hlist⟩
    | succ L' =>
      rw [insertSub.eq_def]
      by_cases heqL : (height k == L' + 1) = true
      · simp only [heqL, ↓reduceIte]
        have hkL : height k = L' + 1 := beq_iff_eq.mp heqL
        cases t with
        | empty =>
          exact ⟨mst_node_ne_empty,
                 WfSub.node (Or.inr mst_cons_ne_nil)
                   (WfEntries.cons hkb hkL (WfChild.succ WfSub.empty)
                     (WfEntries.nil (WfChild.succ WfSub.empty))),
                 by simp [MstSub.toList, MstEntries.toList, sortedInsert]⟩
        | node l es =>
          cases hwf with
          | node _ hes =>
            have ⟨hne, hwfe, hlist⟩ := insertEntriesHere_wf_toList (v := v) es hkb hkL hes
            exact ⟨mst_node_ne_empty, WfSub.node (Or.inr hne) hwfe, by simpa [MstSub.toList] using hlist⟩
      · have heqL_f : (height k == L' + 1) = false := Bool.eq_false_iff.mpr heqL
        simp only [heqL_f, Bool.false_eq_true, ↓reduceIte]
        have hk_le : height k ≤ L' := by
          have : height k ≠ L' + 1 := fun h => heqL (beq_iff_eq.mpr h)
          omega
        cases t with
        | empty =>
          have ⟨hne_sub, hwf_sub, hlist_sub⟩ :=
            insertSub_wf_toList L' v hkb hk_le WfSub.empty
          refine ⟨mst_node_ne_empty,
                  WfSub.node (Or.inl hne_sub) (WfEntries.nil (WfChild.succ hwf_sub)), ?_⟩
          simp [MstSub.toList, MstEntries.toList, hlist_sub]
        | node l es =>
          cases hwf with
          | node _ hes =>
            have ⟨hne', hwfe', hlist'⟩ := insertEntriesBelow_wf_toList L' es v hkb hk_le hes
            exact ⟨mst_node_ne_empty, WfSub.node hne' hwfe', by simpa [MstSub.toList] using hlist'⟩

  theorem insertEntriesBelow_wf_toList {height : String → Nat}
      (L' : Nat) (es0 : MstEntries V) {lo' hi : Option String} {k : String} (v : V) {l0 : MstSub V}
      (hkb' : InBounds lo' hi k)
      (hk_le : height k ≤ L')
      (hes0 : WfEntries height (L' + 1) lo' hi l0 es0) :
      ((insertSub.insertEntriesBelow height L' k v l0 es0).1 ≠ .empty ∨
       (insertSub.insertEntriesBelow height L' k v l0 es0).2 ≠ .nil) ∧
      WfEntries height (L' + 1) lo' hi
        (insertSub.insertEntriesBelow height L' k v l0 es0).1
        (insertSub.insertEntriesBelow height L' k v l0 es0).2 ∧
      (insertSub.insertEntriesBelow height L' k v l0 es0).1.toList ++
        (insertSub.insertEntriesBelow height L' k v l0 es0).2.toList =
        sortedInsert k v (l0.toList ++ es0.toList) := by
    cases es0 with
    | nil =>
      cases hes0 with
      | nil hc1 =>
        cases hc1 with
        | succ hs1 =>
          simp only [insertSub.insertEntriesBelow, MstEntries.toList, List.append_nil]
          have ⟨hne1, hwf1, hlist1⟩ := insertSub_wf_toList L' v hkb' hk_le hs1
          exact ⟨Or.inl hne1, WfEntries.nil (WfChild.succ hwf1), hlist1⟩
    | cons k1 v1 r1 rest1 =>
      cases hes0 with
      | cons hb1 hh1 hcl1 hrest1 =>
        cases hcl1 with
        | succ hsl1 =>
          simp only [insertSub.insertEntriesBelow]
          by_cases hlt : k < k1
          · simp only [hlt, ↓reduceIte]
            have ⟨_, hwf1, hlist1⟩ :=
              insertSub_wf_toList L' v (lo := lo') (hi := some k1) ⟨hkb'.1, hlt⟩ hk_le hsl1
            refine ⟨Or.inr mst_cons_ne_nil,
                    WfEntries.cons hb1 hh1 (WfChild.succ hwf1) hrest1, ?_⟩
            simp only [MstEntries.toList]
            have hgt_tail : ∀ q ∈ (k1, v1) :: (r1.toList ++ rest1.toList), k < q.1 := by
              intro q hq
              simp only [List.mem_cons, List.mem_append] at hq
              rcases hq with rfl | hqr
              · exact hlt
              · exact string_lt_trans hlt (WfEntries.mem_props hrest1 hqr).1.1
            rw [hlist1, ← sortedInsert_append_left k v l0.toList _ hgt_tail]
          · simp only [hlt, ↓reduceIte]
            have hne : k ≠ k1 := by intro heq; subst heq; omega
            have heq_f : (k == k1) = false := beq_eq_false_iff_ne.mpr hne
            simp only [heq_f, Bool.false_eq_true, ↓reduceIte]
            have hk1_lt : k1 < k := by
              rcases string_lt_trichotomy k k1 with h1 | h2 | h3
              · exact absurd h1 hlt
              · exact absurd h2 hne
              · exact h3
            have ⟨_, hwfr, hlistr⟩ :=
              insertEntriesBelow_wf_toList L' rest1 v (lo' := some k1) (l0 := r1) ⟨hk1_lt, hkb'.2⟩ hk_le hrest1
            refine ⟨Or.inr mst_cons_ne_nil,
                    WfEntries.cons hb1 hh1 (WfChild.succ hsl1) hwfr, ?_⟩
            simp only [MstEntries.toList]
            have hlt_l : ∀ p ∈ l0.toList, p.1 < k :=
              fun p hp => string_lt_trans (WfSub.mem_props hsl1 hp).1.2 hk1_lt
            rw [sortedInsert_append_right k v l0.toList _ hlt_l]
            simp [sortedInsert, hlt, heq_f, hlistr]
end

mutual
  theorem WfSub.erase {height : String → Nat} {L : Nat} {lo hi : Option String}
      (k : String) {t : MstSub V} (hwf : WfSub height L lo hi t) :
      WfSub height L lo hi (eraseSub k t) ∧
      (eraseSub k t).toList = sortedErase k t.toList := by
    cases t with
    | empty =>
      rw [eraseSub]
      exact ⟨WfSub.empty, by simp [MstSub.toList, sortedErase]⟩
    | node l es =>
      cases hwf with
      | node _ hes =>
        simp only [eraseSub, MstSub.toList]
        have ⟨hwfe, hlist⟩ := WfEntries.erase k hes
        exact ⟨WfSub.of_mkSub hwfe, by rw [mkSub_toList, hlist]⟩
  termination_by (L, 2 * t.sz + 1)

  theorem WfChild.erase {height : String → Nat} {L : Nat} {lo hi : Option String}
      (k : String) {t : MstSub V} (hwf : WfChild height L lo hi t) :
      WfChild height L lo hi (eraseSub k t) ∧
      (eraseSub k t).toList = sortedErase k t.toList := by
    cases L with
    | zero =>
      cases hwf with
      | zero =>
        rw [eraseSub]
        exact ⟨WfChild.zero, by simp [MstSub.toList, sortedErase]⟩
    | succ L' =>
      cases hwf with
      | succ hs =>
        have ⟨h1, h2⟩ := WfSub.erase k hs
        exact ⟨WfChild.succ h1, h2⟩
  termination_by (L, 2 * t.sz)

  theorem WfEntries.erase {height : String → Nat} {L : Nat} {lo hi : Option String}
      (k : String) {l : MstSub V} {es : MstEntries V} (hwf : WfEntries height L lo hi l es) :
      WfEntries height L lo hi (eraseEntries k l es).1 (eraseEntries k l es).2 ∧
      (eraseEntries k l es).1.toList ++ (eraseEntries k l es).2.toList =
        sortedErase k (l.toList ++ es.toList) := by
    cases es with
    | nil =>
      cases hwf with
      | nil hc =>
        simp only [eraseEntries, MstEntries.toList, List.append_nil]
        have ⟨h1, h2⟩ := WfChild.erase k hc
        exact ⟨WfEntries.nil h1, h2⟩
    | cons k1 v1 r rest =>
      cases hwf with
      | cons hb1 hh1 hcl hrest =>
        simp only [eraseEntries]
        by_cases hlt : k < k1
        · simp only [hlt, ↓reduceIte]
          have ⟨hc1, hlist1⟩ := WfChild.erase k hcl
          refine ⟨WfEntries.cons hb1 hh1 hc1 hrest, ?_⟩
          simp only [MstEntries.toList]
          have hgt_tail : ∀ q ∈ (k1, v1) :: (r.toList ++ rest.toList), k < q.1 := by
            intro q hq
            simp only [List.mem_cons, List.mem_append] at hq
            rcases hq with rfl | hqr
            · exact hlt
            · exact string_lt_trans hlt (WfEntries.mem_props hrest hqr).1.1
          rw [hlist1, ← sortedErase_append_left k l.toList _ hgt_tail]
        · simp only [hlt, ↓reduceIte]
          by_cases heq : (k == k1) = true
          · simp only [heq, ↓reduceIte]
            have hkk : k = k1 := beq_iff_eq.mp heq
            subst hkk
            have hjoin_wf : WfEntries height L lo hi (joinSub l r) rest := by
              cases rest with
              | nil =>
                cases hrest with
                | nil hcr => exact WfEntries.nil (WfChild.join hb1 hcl hcr)
              | cons k2 v2 r2 rest2 =>
                cases hrest with
                | cons hb2 hh2 hcr2 hrest2 =>
                  exact WfEntries.cons ⟨BelowLo.trans_lt hb1.1 hb2.1, hb2.2⟩ hh2
                    (WfChild.join (lo := lo) (hi := some k2) ⟨hb1.1, hb2.1⟩ hcl hcr2) hrest2
            refine ⟨hjoin_wf, ?_⟩
            simp only [MstEntries.toList]
            have hlt_l : ∀ p ∈ l.toList, p.1 < k := fun p hp => (WfChild.mem_props hcl hp).1.2
            rw [joinSub_toList, List.append_assoc, sortedErase_hit k v1 l.toList _ hlt_l]
          · have heq_f : (k == k1) = false := Bool.eq_false_iff.mpr heq
            simp only [heq_f, Bool.false_eq_true, ↓reduceIte]
            have hne : k ≠ k1 := fun h => heq (beq_iff_eq.mpr h)
            have hk1_lt : k1 < k := by
              rcases string_lt_trichotomy k k1 with h1 | h2 | h3
              · exact absurd h1 hlt
              · exact absurd h2 hne
              · exact h3
            have ⟨hwfr, hlistr⟩ := WfEntries.erase k hrest
            refine ⟨WfEntries.cons hb1 hh1 hcl hwfr, ?_⟩
            simp only [MstEntries.toList]
            have hlt_l : ∀ p ∈ l.toList, p.1 < k :=
              fun p hp => string_lt_trans (WfChild.mem_props hcl hp).1.2 hk1_lt
            rw [sortedErase_append_right k l.toList _ hlt_l]
            simp [sortedErase, hlt, heq_f, hlistr]
  termination_by (L, 2 * (l.sz + es.sz))
end

/-! ## 8. Top-Level `PureMST` Verification (`raiseSubSteps`, `topPrune`, `insertWith`, `erase`) -/

theorem raiseSubSteps_wf_toList {height : String → Nat} :
    ∀ (steps L : Nat) {t : MstSub V},
      WfSub height L none none t →
      WfSub height (L + steps) none none (raiseSubSteps steps t) ∧
      (raiseSubSteps steps t).toList = t.toList
  | 0, _, _, hwf => ⟨hwf, rfl⟩
  | _ + 1, _, .empty, _ => ⟨WfSub.empty, rfl⟩
  | n + 1, L, .node l es, hwf => by
    simp only [raiseSubSteps]
    have ⟨hwf_n, hlist_n⟩ := raiseSubSteps_wf_toList n L hwf
    have hne_n : raiseSubSteps n (.node l es) ≠ .empty := by
      intro hemp
      have hnil : (raiseSubSteps n (.node l es)).toList = [] := by simp [hemp, MstSub.toList]
      rw [hlist_n] at hnil
      exact WfSub.node_toList_ne_nil hwf hnil
    have hstep : L + (n + 1) = (L + n) + 1 := by omega
    rw [hstep]
    refine ⟨WfSub.node (Or.inl hne_n) (WfEntries.nil (WfChild.succ hwf_n)), ?_⟩
    simp [MstSub.toList, MstEntries.toList, hlist_n]

theorem topPrune_wf_toList {height : String → Nat} :
    ∀ (L : Nat) {t : MstSub V},
      WfSub height L none none t →
      WfMST height (topPrune L t) ∧
      (topPrune L t).toList = t.toList
  | L, .empty, _ => by
    cases L <;> exact ⟨⟨WfSub.empty, rfl⟩, rfl⟩
  | 0, .node l .nil, hwf => by
    cases hwf with
    | node _ hes =>
      cases hes with
      | nil hc =>
        cases hc with
        | zero =>
          exact ⟨⟨WfSub.empty, rfl⟩, by simp [topPrune, PureMST.empty, PureMST.toList, MstSub.toList, MstEntries.toList]⟩
  | L' + 1, .node l .nil, hwf => by
    cases hwf with
    | node _ hes =>
      cases hes with
      | nil hc =>
        cases hc with
        | succ hs =>
          simp only [topPrune, MstSub.toList, MstEntries.toList, List.append_nil]
          exact topPrune_wf_toList L' hs
  | L, .node l (.cons k v r rest), hwf => by
    cases L <;> exact ⟨⟨hwf, trivial⟩, rfl⟩

theorem PureMST.empty_wf (height : String → Nat) : WfMST height (PureMST.empty : PureMST V) :=
  ⟨WfSub.empty, rfl⟩

theorem PureMST.insertWith_wf_toList {height : String → Nat} {m : PureMST V}
    (hwf : WfMST height m) (k : String) (v : V) :
    WfMST height (m.insertWith height k v) ∧
    (m.insertWith height k v).toList = sortedInsert k v m.toList := by
  unfold PureMST.insertWith
  have hbounds : InBounds none none k := ⟨trivial, trivial⟩
  by_cases hlt : m.layer < height k
  · simp only [hlt, ↓reduceIte]
    have ⟨hwf_r, hlist_r⟩ := raiseSubSteps_wf_toList (height k - m.layer) m.layer hwf.1
    have hlayer_eq : m.layer + (height k - m.layer) = height k := by omega
    rw [hlayer_eq] at hwf_r
    have ⟨_, hwf_i, hlist_i⟩ := insertSub_wf_toList (height k) v hbounds (Nat.le_refl _) hwf_r
    have ⟨hwf_tp, hlist_tp⟩ := topPrune_wf_toList (height k) hwf_i
    refine ⟨hwf_tp, ?_⟩
    rw [hlist_tp, hlist_i, hlist_r]
    rfl
  · simp only [hlt, ↓reduceIte]
    have hle : height k ≤ m.layer := by omega
    have ⟨_, hwf_i, hlist_i⟩ := insertSub_wf_toList m.layer v hbounds hle hwf.1
    have ⟨hwf_tp, hlist_tp⟩ := topPrune_wf_toList m.layer hwf_i
    refine ⟨hwf_tp, ?_⟩
    rw [hlist_tp, hlist_i]
    rfl

theorem PureMST.insertWith_wf {height : String → Nat} {m : PureMST V}
    (hwf : WfMST height m) (k : String) (v : V) :
    WfMST height (m.insertWith height k v) :=
  (PureMST.insertWith_wf_toList hwf k v).1

theorem PureMST.insertWith_toList {height : String → Nat} {m : PureMST V}
    (hwf : WfMST height m) (k : String) (v : V) :
    (m.insertWith height k v).toList = sortedInsert k v m.toList :=
  (PureMST.insertWith_wf_toList hwf k v).2

theorem PureMST.erase_wf_toList {height : String → Nat} {m : PureMST V}
    (hwf : WfMST height m) (k : String) :
    WfMST height (m.erase k) ∧
    (m.erase k).toList = sortedErase k m.toList := by
  unfold PureMST.erase
  have ⟨hwf_e, hlist_e⟩ := WfSub.erase k hwf.1
  have ⟨hwf_tp, hlist_tp⟩ := topPrune_wf_toList m.layer hwf_e
  exact ⟨hwf_tp, by rw [hlist_tp, hlist_e]; rfl⟩

theorem PureMST.erase_wf {height : String → Nat} {m : PureMST V}
    (hwf : WfMST height m) (k : String) :
    WfMST height (m.erase k) :=
  (PureMST.erase_wf_toList hwf k).1

theorem PureMST.erase_toList {height : String → Nat} {m : PureMST V}
    (hwf : WfMST height m) (k : String) :
    (m.erase k).toList = sortedErase k m.toList :=
  (PureMST.erase_wf_toList hwf k).2

theorem PureMST.fromListWith_wf (height : String → Nat) (kvs : List (String × V)) :
    WfMST height (PureMST.fromListWith height kvs) := by
  unfold PureMST.fromListWith
  have go : ∀ (xs : List (String × V)) (acc : PureMST V),
      WfMST height acc →
      WfMST height (xs.foldl (fun a p => a.insertWith height p.1 p.2) acc) := by
    intro xs
    induction xs with
    | nil => intro acc h; exact h
    | cons kv rest ih =>
      intro acc h
      exact ih _ (PureMST.insertWith_wf h kv.1 kv.2)
  exact go kvs PureMST.empty (PureMST.empty_wf height)

/-! ## 9. History Independence Theorems (Out-of-Order Inserts & Insert-Delete Cancellation) -/

/-- **History Independence — Out-of-Order Insert Commutativity (`PureMST.insertWith_comm`)**:
    Inserting `(k₁, v₁)` then `(k₂, v₂)` (for `k₁ ≠ k₂`) produces the **exact same `PureMST`**
    (and therefore the **exact same Merkle blocks and root CID**) as inserting `(k₂, v₂)` then `(k₁, v₁)`. -/
theorem PureMST.insertWith_comm {height : String → Nat} {m : PureMST V}
    (hwf : WfMST height m) {k₁ k₂ : String} (hne : k₁ ≠ k₂) (v₁ v₂ : V) :
    (m.insertWith height k₁ v₁).insertWith height k₂ v₂ =
    (m.insertWith height k₂ v₂).insertWith height k₁ v₁ := by
  have hwf1 := PureMST.insertWith_wf hwf k₁ v₁
  have hwf12 := PureMST.insertWith_wf hwf1 k₂ v₂
  have hwf2 := PureMST.insertWith_wf hwf k₂ v₂
  have hwf21 := PureMST.insertWith_wf hwf2 k₁ v₁
  apply WfMST.canonical_unique hwf12 hwf21
  rw [PureMST.insertWith_toList hwf1, PureMST.insertWith_toList hwf,
      PureMST.insertWith_toList hwf2, PureMST.insertWith_toList hwf]
  exact sortedInsert_comm hne.symm v₂ v₁ m.toList

theorem PureMST.insert_comm {m : PureMST V}
    (hwf : WfMST atprotoKeyHeight m) {k₁ k₂ : String} (hne : k₁ ≠ k₂) (v₁ v₂ : V) :
    (m.insert k₁ v₁).insert k₂ v₂ = (m.insert k₂ v₂).insert k₁ v₁ :=
  PureMST.insertWith_comm hwf hne v₁ v₂

/-- **History Independence — Overwrite Collapse (`PureMST.insertWith_overwrite`)**:
    Updating an existing record leaves zero historical trace of the old value in the MST structure. -/
theorem PureMST.insertWith_overwrite {height : String → Nat} {m : PureMST V}
    (hwf : WfMST height m) (k : String) (v₁ v₂ : V) :
    (m.insertWith height k v₁).insertWith height k v₂ = m.insertWith height k v₂ := by
  have hwf1 := PureMST.insertWith_wf hwf k v₁
  have hwf12 := PureMST.insertWith_wf hwf1 k v₂
  have hwf2 := PureMST.insertWith_wf hwf k v₂
  apply WfMST.canonical_unique hwf12 hwf2
  rw [PureMST.insertWith_toList hwf1, PureMST.insertWith_toList hwf,
      PureMST.insertWith_toList hwf]
  exact sortedInsert_overwrite k v₁ v₂ m.toList

/-- **History Independence — Insert-then-Erase Cancellation (`PureMST.erase_insertWith_cancel`)**:
    Inserting a new key `k` (`m.get k = none`) and subsequently deleting `k` restores the
    **exact original `PureMST` structure and root CID** without tombstones! -/
theorem PureMST.erase_insertWith_cancel {height : String → Nat} {m : PureMST V}
    (hwf : WfMST height m) {k : String} (hnone : m.get k = none) (v : V) :
    (m.insertWith height k v).erase k = m := by
  have hwf1 := PureMST.insertWith_wf hwf k v
  have hwfe := PureMST.erase_wf hwf1 k
  apply WfMST.canonical_unique hwfe hwf
  rw [PureMST.erase_toList hwf1, PureMST.insertWith_toList hwf]
  apply sortedErase_sortedInsert_cancel
  intro p hp heq
  rcases p with ⟨pk, pv⟩
  simp only at heq
  subst heq
  have hsome : m.get pk = some pv := (WfMST.get_eq_some_iff hwf).mpr hp
  rw [hnone] at hsome
  nomatch hsome

theorem PureMST.erase_insert_cancel {m : PureMST V}
    (hwf : WfMST atprotoKeyHeight m) {k : String} (hnone : m.get k = none) (v : V) :
    (m.insert k v).erase k = m :=
  PureMST.erase_insertWith_cancel hwf hnone v

/-! ### Frame Laws, Lookup Extensionality & Multi-Layer Height-Gap Non-Vacuity -/

theorem sortedInsert_mem_self_gen (k : String) (v : V) (xs : List (String × V)) :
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

theorem sortedInsert_mem_other {k q : String} (hne : q ≠ k) (v u : V) :
    ∀ (xs : List (String × V)),
      ((q, u) ∈ sortedInsert k v xs) ↔ ((q, u) ∈ xs)
  | [] => by
    simp only [sortedInsert, List.mem_singleton, Prod.mk.injEq, List.not_mem_nil, iff_false]
    rintro ⟨hqk, _⟩
    exact hne hqk
  | (k1, v1) :: rest => by
    simp only [sortedInsert]
    have hneq_pair : (q, u) ≠ (k, v) := fun h => by
      injection h with hqk _
      exact hne hqk
    by_cases hlt : k < k1
    · simp [hlt, hneq_pair]
    · simp only [hlt, ↓reduceIte]
      by_cases heq : (k == k1) = true
      · have hkk1 : k = k1 := beq_iff_eq.mp heq
        subst hkk1
        have hneq1 : (q, u) ≠ (k, v1) := fun h => by
          injection h with hqk _
          exact hne hqk
        simp [hneq_pair, hneq1]
      · have heq_f : (k == k1) = false := Bool.eq_false_iff.mpr heq
        simp [heq_f, sortedInsert_mem_other hne v u rest]

theorem sortedErase_not_mem_gen (k : String) (v : V) :
    ∀ (xs : List (String × V)),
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
        exact string_lt_irrefl k (string_lt_trans hlt (hhd (k, v) hmem))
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
        exact ⟨fun h => by injection h with hk _; exact hne hk, sortedErase_not_mem_gen k v rest hrest⟩

theorem sortedErase_mem_other {k q : String} (hne : q ≠ k) (u : V) :
    ∀ (xs : List (String × V)),
      ((q, u) ∈ sortedErase k xs) ↔ ((q, u) ∈ xs)
  | [] => Iff.rfl
  | (k1, v1) :: rest => by
    simp only [sortedErase]
    by_cases hlt : k < k1
    · simp [hlt]
    · simp only [hlt, ↓reduceIte]
      by_cases heq : (k == k1) = true
      · have hkk1 : k = k1 := beq_iff_eq.mp heq
        subst hkk1
        have hneq1 : (q, u) ≠ (k, v1) := fun h => by
          injection h with hqk _
          exact hne hqk
        simp [hneq1]
      · have heq_f : (k == k1) = false := Bool.eq_false_iff.mpr heq
        simp [heq_f, sortedErase_mem_other hne u rest]

private theorem option_eq_of_eq_some_iff {α : Type} {o₁ o₂ : Option α}
    (h : ∀ x, o₁ = some x ↔ o₂ = some x) : o₁ = o₂ := by
  cases o₁ with
  | none =>
    cases o₂ with
    | none => rfl
    | some y =>
      have := (h y).mpr rfl
      nomatch this
  | some x =>
    exact ((h x).mp rfl).symm

theorem PureMST.get_insertWith_self {height : String → Nat} {m : PureMST V}
    (hwf : WfMST height m) (k : String) (v : V) :
    (m.insertWith height k v).get k = some v := by
  have hwf' := PureMST.insertWith_wf hwf k v
  rw [WfMST.get_eq_some_iff hwf', PureMST.insertWith_toList hwf]
  exact sortedInsert_mem_self_gen k v m.toList

theorem PureMST.empty_get (q : String) : (PureMST.empty : PureMST V).get q = none := by
  have hwf0 : WfMST (fun _ => 0) (PureMST.empty : PureMST V) := PureMST.empty_wf _
  cases hget : (PureMST.empty : PureMST V).get q with
  | none => rfl
  | some v =>
    have hmem := (WfMST.get_eq_some_iff hwf0).mp hget
    nomatch hmem

/-- **MST Insert Frame Law (`PureMST.get_insertWith_other`)**:
    Inserting or updating key `k` leaves the lookup of every other key `q ≠ k` strictly unchanged. -/
theorem PureMST.get_insertWith_other {height : String → Nat} {m : PureMST V}
    (hwf : WfMST height m) {k q : String} (hne : q ≠ k) (v : V) :
    (m.insertWith height k v).get q = m.get q := by
  have hwf' := PureMST.insertWith_wf hwf k v
  apply option_eq_of_eq_some_iff
  intro u
  rw [WfMST.get_eq_some_iff hwf', PureMST.insertWith_toList hwf,
      sortedInsert_mem_other hne v u m.toList, ← WfMST.get_eq_some_iff hwf]

theorem PureMST.get_insert_other {m : PureMST V}
    (hwf : WfMST atprotoKeyHeight m) {k q : String} (hne : q ≠ k) (v : V) :
    (m.insert k v).get q = m.get q :=
  PureMST.get_insertWith_other hwf hne v

theorem PureMST.get_erase_self_gen {height : String → Nat} {m : PureMST V}
    (hwf : WfMST height m) (k : String) :
    (m.erase k).get k = none := by
  have hwf' := PureMST.erase_wf hwf k
  cases hget : (m.erase k).get k with
  | none => rfl
  | some v =>
    have hmem : (k, v) ∈ (m.erase k).toList := (WfMST.get_eq_some_iff hwf').mp hget
    rw [PureMST.erase_toList hwf] at hmem
    exact absurd hmem (sortedErase_not_mem_gen k v m.toList (WfSub.toList_sorted hwf.1))

/-- **MST Erase Frame Law (`PureMST.get_erase_other`)**:
    Deleting key `k` leaves the lookup of every other key `q ≠ k` strictly unchanged. -/
theorem PureMST.get_erase_other {height : String → Nat} {m : PureMST V}
    (hwf : WfMST height m) {k q : String} (hne : q ≠ k) :
    (m.erase k).get q = m.get q := by
  have hwf' := PureMST.erase_wf hwf k
  apply option_eq_of_eq_some_iff
  intro u
  rw [WfMST.get_eq_some_iff hwf', PureMST.erase_toList hwf,
      sortedErase_mem_other hne u m.toList, ← WfMST.get_eq_some_iff hwf]

private theorem pairwise_lt_eq_of_mem_iff :
    ∀ {xs ys : List (String × V)},
      List.Pairwise (fun a b => a.1 < b.1) xs →
      List.Pairwise (fun a b => a.1 < b.1) ys →
      (∀ p, p ∈ xs ↔ p ∈ ys) →
      xs = ys
  | [], [], _, _, _ => rfl
  | [], y :: _, _, _, hmem => by
    have := (hmem y).mpr (List.Mem.head _)
    nomatch this
  | x :: _, [], _, _, hmem => by
    have := (hmem x).mp (List.Mem.head _)
    nomatch this
  | x :: xs, y :: ys, List.Pairwise.cons hx_hd hx_tl, List.Pairwise.cons hy_hd hy_tl, hmem => by
    have hxy_in : x ∈ y :: ys := (hmem x).mp (List.Mem.head _)
    have hyx_in : y ∈ x :: xs := (hmem y).mpr (List.Mem.head _)
    have hxy : x = y := by
      rcases List.mem_cons.mp hxy_in with h1 | h1_tl
      · exact h1
      · rcases List.mem_cons.mp hyx_in with h2 | h2_tl
        · exact h2.symm
        · exact absurd (string_lt_trans (hy_hd x h1_tl) (hx_hd y h2_tl)) (string_lt_irrefl y.1)
    subst hxy
    congr 1
    apply pairwise_lt_eq_of_mem_iff hx_tl hy_tl
    intro p
    constructor
    · intro hp_xs
      have hp_ne : p ≠ x := fun heq => by
        subst heq
        exact string_lt_irrefl p.1 (hx_hd p hp_xs)
      rcases List.mem_cons.mp ((hmem p).mp (List.Mem.tail _ hp_xs)) with rfl | hp_ys
      · exact absurd rfl hp_ne
      · exact hp_ys
    · intro hp_ys
      have hp_ne : p ≠ x := fun heq => by
        subst heq
        exact string_lt_irrefl p.1 (hy_hd p hp_ys)
      rcases List.mem_cons.mp ((hmem p).mpr (List.Mem.tail _ hp_ys)) with rfl | hp_xs
      · exact absurd rfl hp_ne
      · exact hp_xs

/-- **Lookup Extensionality of Canonical MSTs (`WfMST.ext_get`)**:
    Any two well-formed `PureMST`s that agree on key-value lookups (`∀ k, m₁.get k = m₂.get k`)
    are **structurally identical (`m₁ = m₂`)** regardless of construction history! -/
theorem WfMST.ext_get {height : String → Nat} {m₁ m₂ : PureMST V}
    (hwf₁ : WfMST height m₁) (hwf₂ : WfMST height m₂)
    (hget : ∀ k, m₁.get k = m₂.get k) :
    m₁ = m₂ := by
  apply WfMST.canonical_unique hwf₁ hwf₂
  apply pairwise_lt_eq_of_mem_iff (WfSub.toList_sorted hwf₁.1) (WfSub.toList_sorted hwf₂.1)
  intro p
  rcases p with ⟨k, v⟩
  change (k, v) ∈ m₁.toList ↔ (k, v) ∈ m₂.toList
  rw [← WfMST.get_eq_some_iff hwf₁, ← WfMST.get_eq_some_iff hwf₂, hget k]

/-! ## 10. MST Node `TreeEntry` Prefix-Compression Bijection Proof -/

theorem sharedPrefixLenList_le_left : ∀ (a b : List UInt8),
    sharedPrefixLenList a b ≤ a.length
  | [], _ => Nat.zero_le _
  | _ :: _, [] => Nat.zero_le _
  | x :: xs, y :: ys => by
    simp only [sharedPrefixLenList]
    split
    · exact Nat.succ_le_succ (sharedPrefixLenList_le_left xs ys)
    · exact Nat.zero_le _

theorem take_sharedPrefixLenList_eq : ∀ (a b : List UInt8),
    a.take (sharedPrefixLenList a b) = b.take (sharedPrefixLenList a b)
  | [], _ => rfl
  | _ :: _, [] => rfl
  | x :: xs, y :: ys => by
    simp only [sharedPrefixLenList]
    by_cases hxy : (x == y) = true
    · simp only [hxy, ↓reduceIte, List.take_succ_cons]
      have hx : x = y := beq_iff_eq.mp hxy
      rw [hx, take_sharedPrefixLenList_eq xs ys]
    · have hxy_f : (x == y) = false := Bool.eq_false_iff.mpr hxy
      simp [hxy_f]

theorem decompressEntriesAux_compressEntriesAux :
    ∀ (prev : List UInt8) (xs : List (List UInt8 × V × Option CID)),
      decompressEntriesAux prev (compressEntriesAux prev xs) = some xs
  | _, [] => rfl
  | prev, (fullKey, v, r) :: rest => by
    simp only [compressEntriesAux, decompressEntriesAux]
    have hle : sharedPrefixLenList prev fullKey ≤ prev.length :=
      sharedPrefixLenList_le_left prev fullKey
    have hnotgt : ¬(sharedPrefixLenList prev fullKey > prev.length) := by omega
    simp only [hnotgt, ↓reduceIte]
    have hrec : prev.take (sharedPrefixLenList prev fullKey) ++
        fullKey.drop (sharedPrefixLenList prev fullKey) = fullKey := by
      rw [take_sharedPrefixLenList_eq prev fullKey, List.take_append_drop]
    rw [hrec, decompressEntriesAux_compressEntriesAux fullKey rest]

/-- **MST Prefix-Compression Round-Trip Theorem**:
    Compressing any `TreeEntry` list inside an MST node and decompressing it recovers
    the exact full keys, values, and child CIDs without loss or ambiguity. -/
theorem decompressEntries_compressEntries (xs : List (List UInt8 × V × Option CID)) :
    decompressEntries (compressEntries xs) = some xs := by
  cases xs with
  | nil => rfl
  | cons first rest =>
    rcases first with ⟨fk, fv, fr⟩
    have hp0 : sharedPrefixLenList [] fk = 0 := rfl
    unfold compressEntries decompressEntries
    simp only [compressEntriesAux, hp0]
    have hne0 : ((0 : Nat) != 0) = false := rfl
    simp only [hne0, Bool.false_eq_true, ↓reduceIte]
    exact decompressEntriesAux_compressEntriesAux [] ((fk, fv, fr) :: rest)

end MSTProofs

/-- **Merkle Serialization Extensionality (`WfMST.serialize_eq_of_ext_get`)**:
    Any two well-formed ATProto MSTs with identical key-value lookups serialize to the
    **exact same Merkle root CID and exact same IPLD DAG-CBOR block list**. -/
theorem WfMST.serialize_eq_of_ext_get {m₁ m₂ : PureMST CID}
    (hwf₁ : WfMST atprotoKeyHeight m₁) (hwf₂ : WfMST atprotoKeyHeight m₂)
    (hget : ∀ k, m₁.get k = m₂.get k) :
    m₁ = m₂ ∧ m₁.serialize = m₂.serialize := by
  have heq := WfMST.ext_get hwf₁ hwf₂ hget
  exact ⟨heq, congrArg PureMST.serialize heq⟩

/-- **Multi-Layer Height-Gap Non-Vacuity Witness (`WfMST.multilayer_gap_nonvacuous`)**:
    Constructively exhibits a well-formed 3-layer (`layer = 2`) MST containing records at
    height `0` (`"a"`) and height `2` (`"b"`) with an intermediate layer-`1` passthrough node,
    confirming that `WfMST` is non-vacuously inhabited on multi-layer height-gap trees. -/
theorem WfMST.multilayer_gap_nonvacuous :
    let gapHeight : String → Nat := fun k => if k == "b" then 2 else 0
    let m : PureMST Nat := PureMST.fromListWith gapHeight [("a", 10), ("b", 20)]
    WfMST gapHeight m ∧
    m.layer = 2 ∧
    m.get "a" = some 10 ∧
    m.get "b" = some 20 ∧
    m.get "c" = none := by
  dsimp only
  let gapHeight : String → Nat := fun k => if k == "b" then 2 else 0
  have hwf0 : WfMST gapHeight (PureMST.empty : PureMST Nat) := PureMST.empty_wf gapHeight
  have hwf1 : WfMST gapHeight ((PureMST.empty : PureMST Nat).insertWith gapHeight "a" 10) :=
    PureMST.insertWith_wf hwf0 "a" 10
  have hwf2 : WfMST gapHeight (((PureMST.empty : PureMST Nat).insertWith gapHeight "a" 10).insertWith gapHeight "b" 20) :=
    PureMST.insertWith_wf hwf1 "b" 20
  have hne_ab : ("a" : String) ≠ "b" := by decide
  have hne_cb : ("c" : String) ≠ "b" := by decide
  have hne_ca : ("c" : String) ≠ "a" := by decide
  have hlt_ab : ("a" : String) < "b" := by decide
  have hnot_ba : ¬(("b" : String) < "a") := string_lt_asymm hlt_ab
  have hbeq_ba : (("b" : String) == "a") = false := beq_eq_false_iff_ne.mpr hne_ab.symm
  have hlist2 : (((PureMST.empty : PureMST Nat).insertWith gapHeight "a" 10).insertWith gapHeight "b" 20).toList =
      [("a", 10), ("b", 20)] := by
    rw [PureMST.insertWith_toList hwf1, PureMST.insertWith_toList hwf0]
    have hemp : (PureMST.empty : PureMST Nat).toList = [] := rfl
    rw [hemp]
    simp [sortedInsert, hnot_ba, hbeq_ba]
  have hlayer2 : (((PureMST.empty : PureMST Nat).insertWith gapHeight "a" 10).insertWith gapHeight "b" 20).layer = 2 := by
    rw [WfMST.layer_eq_maxHeight hwf2, hlist2]
    decide
  have hfrom : PureMST.fromListWith gapHeight [("a", 10), ("b", 20)] =
      ((PureMST.empty : PureMST Nat).insertWith gapHeight "a" 10).insertWith gapHeight "b" 20 := rfl
  change WfMST gapHeight (PureMST.fromListWith gapHeight [("a", 10), ("b", 20)]) ∧
    (PureMST.fromListWith gapHeight [("a", 10), ("b", 20)]).layer = 2 ∧
    (PureMST.fromListWith gapHeight [("a", 10), ("b", 20)]).get "a" = some 10 ∧
    (PureMST.fromListWith gapHeight [("a", 10), ("b", 20)]).get "b" = some 20 ∧
    (PureMST.fromListWith gapHeight [("a", 10), ("b", 20)]).get "c" = none
  rw [hfrom]
  refine ⟨hwf2, hlayer2, ?_, ?_, ?_⟩
  · rw [PureMST.get_insertWith_other hwf1 hne_ab, PureMST.get_insertWith_self hwf0]
  · exact PureMST.get_insertWith_self hwf1 "b" 20
  · rw [PureMST.get_insertWith_other hwf1 hne_cb, PureMST.get_insertWith_other hwf0 hne_ca]
    exact PureMST.empty_get "c"

end LeanPDS.Proofs
