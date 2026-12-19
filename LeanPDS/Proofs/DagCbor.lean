import LeanPDS.ATProto.DagCbor

namespace LeanPDS.Proofs

open LeanPDS.ATProto

/-! ## 1. Strict Linear Order Proofs for `bytesLexLt` and `dagCborKeyLt` (RFC 8949 §4.2.1) -/

theorem uint8_lt_irrefl (x : UInt8) : ¬(x < x) :=
  UInt8.lt_irrefl x

theorem uint8_lt_trans {a b c : UInt8} (h1 : a < b) (h2 : b < c) : a < c :=
  UInt8.lt_trans h1 h2

theorem uint8_lt_asymm {a b : UInt8} (h : a < b) : ¬(b < a) :=
  fun hba => UInt8.lt_irrefl a (UInt8.lt_trans h hba)

theorem uint8_lt_trichotomy (a b : UInt8) : a < b ∨ a = b ∨ b < a := by
  by_cases h1 : a < b
  · exact Or.inl h1
  · by_cases h2 : b < a
    · exact Or.inr (Or.inr h2)
    · exact Or.inr (Or.inl (UInt8.le_antisymm (UInt8.not_lt.mp h2) (UInt8.not_lt.mp h1)))

theorem bytesLexLt_irrefl : ∀ (xs : List UInt8), bytesLexLt xs xs = false
  | [] => rfl
  | x :: xs => by
    simp only [bytesLexLt, uint8_lt_irrefl x, ↓reduceIte]
    exact bytesLexLt_irrefl xs

theorem bytesLexLt_asym : ∀ (xs ys : List UInt8),
    bytesLexLt xs ys = true → bytesLexLt ys xs = false
  | [], [], h => by simp [bytesLexLt] at h
  | [], _ :: _, _ => rfl
  | _ :: _, [], h => by simp [bytesLexLt] at h
  | x :: xs, y :: ys, h => by
    simp only [bytesLexLt] at h ⊢
    by_cases hxy : x < y
    · have hyx : ¬(y < x) := uint8_lt_asymm hxy
      simp [hxy, hyx]
    · by_cases hyx : y < x
      · simp [hxy, hyx] at h
      · simp only [hxy, hyx, ↓reduceIte] at h ⊢
        exact bytesLexLt_asym xs ys h

theorem bytesLexLt_trans : ∀ (xs ys zs : List UInt8),
    bytesLexLt xs ys = true → bytesLexLt ys zs = true → bytesLexLt xs zs = true
  | [], [], _, h1, _ => by simp [bytesLexLt] at h1
  | [], _ :: _, [], _, h2 => by simp [bytesLexLt] at h2
  | [], _ :: _, _ :: _, _, _ => rfl
  | _ :: _, [], _, h1, _ => by simp [bytesLexLt] at h1
  | _ :: _, _ :: _, [], _, h2 => by simp [bytesLexLt] at h2
  | x :: xs, y :: ys, z :: zs, h1, h2 => by
    simp only [bytesLexLt] at h1 h2 ⊢
    rcases uint8_lt_trichotomy x y with hxy | rfl | hyx
    · rcases uint8_lt_trichotomy y z with hyz | rfl | hzy
      · have hxz : x < z := uint8_lt_trans hxy hyz
        simp [hxz]
      · simp [hxy]
      · have hnot : ¬(y < z) := uint8_lt_asymm hzy
        simp [hnot, hzy] at h2
    · simp only [uint8_lt_irrefl x, ↓reduceIte] at h1
      rcases uint8_lt_trichotomy x z with hxz | rfl | hzx
      · simp [hxz]
      · simp only [uint8_lt_irrefl x, ↓reduceIte] at h2 ⊢
        exact bytesLexLt_trans xs ys zs h1 h2
      · have hnot : ¬(x < z) := uint8_lt_asymm hzx
        simp [hnot, hzx] at h2
    · have hnot : ¬(x < y) := uint8_lt_asymm hyx
      simp [hnot, hyx] at h1

theorem bytesLexLt_trichotomy : ∀ (xs ys : List UInt8),
    bytesLexLt xs ys = true ∨ xs = ys ∨ bytesLexLt ys xs = true
  | [], [] => Or.inr (Or.inl rfl)
  | [], _ :: _ => Or.inl rfl
  | _ :: _, [] => Or.inr (Or.inr rfl)
  | x :: xs, y :: ys => by
    simp only [bytesLexLt]
    rcases uint8_lt_trichotomy x y with hxy | rfl | hyx
    · simp [hxy]
    · simp only [uint8_lt_irrefl x, ↓reduceIte]
      rcases bytesLexLt_trichotomy xs ys with h1 | rfl | h2
      · exact Or.inl h1
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr h2)
    · have hnot : ¬(x < y) := uint8_lt_asymm hyx
      simp [hnot, hyx]

/-- RFC 8949 / DAG-CBOR map key order (`dagCborKeyLt`) is irreflexive. -/
theorem dagCborKeyLt_irrefl (a : String) : dagCborKeyLt a a = false := by
  simp [dagCborKeyLt, bytesLexLt_irrefl]

/-- RFC 8949 / DAG-CBOR map key order (`dagCborKeyLt`) is asymmetric. -/
theorem dagCborKeyLt_asym (a b : String) (h : dagCborKeyLt a b = true) :
    dagCborKeyLt b a = false := by
  dsimp only [dagCborKeyLt] at h ⊢
  by_cases h1 : a.toUTF8.data.toList.length < b.toUTF8.data.toList.length
  · have h2 : ¬(b.toUTF8.data.toList.length < a.toUTF8.data.toList.length) := by omega
    simp only [h1, h2, ↓reduceIte]
  · by_cases h2 : b.toUTF8.data.toList.length < a.toUTF8.data.toList.length
    · simp only [h1, h2, ↓reduceIte] at h
      contradiction
    · simp only [h1, h2, ↓reduceIte] at h ⊢
      exact bytesLexLt_asym _ _ h

/-- RFC 8949 / DAG-CBOR map key order (`dagCborKeyLt`) is transitive. -/
theorem dagCborKeyLt_trans (a b c : String)
    (h1 : dagCborKeyLt a b = true) (h2 : dagCborKeyLt b c = true) :
    dagCborKeyLt a c = true := by
  dsimp only [dagCborKeyLt] at h1 h2 ⊢
  by_cases hab : a.toUTF8.data.toList.length < b.toUTF8.data.toList.length
  · by_cases hbc : b.toUTF8.data.toList.length < c.toUTF8.data.toList.length
    · have hac : a.toUTF8.data.toList.length < c.toUTF8.data.toList.length := by omega
      simp only [hac, ↓reduceIte]
    · by_cases hcb : c.toUTF8.data.toList.length < b.toUTF8.data.toList.length
      · simp only [hbc, hcb, ↓reduceIte] at h2
        contradiction
      · have hac : a.toUTF8.data.toList.length < c.toUTF8.data.toList.length := by omega
        simp only [hac, ↓reduceIte]
  · by_cases hba : b.toUTF8.data.toList.length < a.toUTF8.data.toList.length
    · simp only [hab, hba, ↓reduceIte] at h1
      contradiction
    · simp only [hab, hba, ↓reduceIte] at h1
      by_cases hbc : b.toUTF8.data.toList.length < c.toUTF8.data.toList.length
      · have hac : a.toUTF8.data.toList.length < c.toUTF8.data.toList.length := by omega
        simp only [hac, ↓reduceIte]
      · by_cases hcb : c.toUTF8.data.toList.length < b.toUTF8.data.toList.length
        · simp only [hbc, hcb, ↓reduceIte] at h2
          contradiction
        · simp only [hbc, hcb, ↓reduceIte] at h2
          have hac1 : ¬(a.toUTF8.data.toList.length < c.toUTF8.data.toList.length) := by omega
          have hac2 : ¬(c.toUTF8.data.toList.length < a.toUTF8.data.toList.length) := by omega
          simp only [hac1, hac2, ↓reduceIte]
          exact bytesLexLt_trans _ _ _ h1 h2

/-- Any two keys ordered by `dagCborKeyLt a b = true` are strictly distinct (`a ≠ b`). -/
theorem dagCborKeyLt_ne {a b : String} (h : dagCborKeyLt a b = true) : a ≠ b := by
  intro heq
  subst heq
  rw [dagCborKeyLt_irrefl] at h
  contradiction

theorem string_toUTF8_data_toList_inj {a b : String}
    (h : a.toUTF8.data.toList = b.toUTF8.data.toList) : a = b := by
  cases a with
  | ofByteArray ba va =>
    cases b with
    | ofByteArray bb vb =>
      cases ba with
      | mk arrA =>
        cases bb with
        | mk arrB =>
          have harr : arrA = arrB := Array.ext' h
          subst harr
          rfl

/-- **Strict Total Order Trichotomy for DAG-CBOR Map Keys**:
    For any two strings `a` and `b`, either `dagCborKeyLt a b`, `a = b`, or `dagCborKeyLt b a`. -/
theorem dagCborKeyLt_trichotomy (a b : String) :
    dagCborKeyLt a b = true ∨ a = b ∨ dagCborKeyLt b a = true := by
  dsimp only [dagCborKeyLt]
  by_cases h1 : a.toUTF8.data.toList.length < b.toUTF8.data.toList.length
  · left
    simp only [h1, ↓reduceIte]
  · by_cases h2 : b.toUTF8.data.toList.length < a.toUTF8.data.toList.length
    · right; right
      simp only [h2, ↓reduceIte]
    · simp only [h1, h2, ↓reduceIte]
      rcases bytesLexLt_trichotomy a.toUTF8.data.toList b.toUTF8.data.toList with hlt | heq | hgt
      · exact Or.inl hlt
      · exact Or.inr (Or.inl (string_toUTF8_data_toList_inj heq))
      · exact Or.inr (Or.inr hgt)

/-! ## 2. Canonical Map Invariant, Soundness, Idempotence & Permutation Invariance -/

/-- A `CborVal` is in canonical IPLD DAG-CBOR normal form iff every nested map has keys strictly
    sorted under `dagCborKeyLt` (which implies no duplicate keys) and every nested element is canonical. -/
def IsCanonical : CborVal → Prop
  | .uint _ | .nint _ | .bytes _ | .text _ | .bool _ | .null | .cidLink _ => True
  | .array xs => IsCanonicalList xs
  | .map kvs => List.Pairwise (fun p q => dagCborKeyLt p.1 q.1 = true) kvs ∧ IsCanonicalMapVals kvs
where
  IsCanonicalList : List CborVal → Prop
    | [] => True
    | x :: xs => IsCanonical x ∧ IsCanonicalList xs
  IsCanonicalMapVals : List (String × CborVal) → Prop
    | [] => True
    | (_, v) :: rest => IsCanonical v ∧ IsCanonicalMapVals rest

theorem insertCanonicalEntry_mem_keys {k : String} {v : CborVal} {kvs : List (String × CborVal)}
    {p : String × CborVal} (hp : p ∈ insertCanonicalEntry k v kvs) :
    p.1 = k ∨ p ∈ kvs := by
  induction kvs with
  | nil =>
    simp [insertCanonicalEntry] at hp
    subst hp
    exact Or.inl rfl
  | cons hd rest ih =>
    rcases hd with ⟨k', v'⟩
    simp only [insertCanonicalEntry] at hp
    by_cases hlt : dagCborKeyLt k k' = true
    · simp [hlt] at hp
      rcases hp with rfl | rfl | hrest
      · exact Or.inl rfl
      · exact Or.inr (List.Mem.head _)
      · exact Or.inr (List.Mem.tail _ hrest)
    · simp only [hlt, Bool.false_eq_true, ↓reduceIte] at hp
      by_cases heq : (k == k') = true
      · simp [heq] at hp
        rcases hp with rfl | hrest
        · exact Or.inl rfl
        · exact Or.inr (List.Mem.tail _ hrest)
      · simp [heq] at hp
        rcases hp with rfl | hrest
        · exact Or.inr (List.Mem.head _)
        · rcases ih hrest with hk | hmem
          · exact Or.inl hk
          · exact Or.inr (List.Mem.tail _ hmem)

theorem insertCanonicalEntry_sorted {k : String} {v : CborVal} {kvs : List (String × CborVal)}
    (hsorted : List.Pairwise (fun p q => dagCborKeyLt p.1 q.1 = true) kvs) :
    List.Pairwise (fun p q => dagCborKeyLt p.1 q.1 = true) (insertCanonicalEntry k v kvs) := by
  induction kvs with
  | nil =>
    simp [insertCanonicalEntry]
  | cons hd rest ih =>
    rcases hd with ⟨k', v'⟩
    cases hsorted with
    | cons hhd hrest =>
      simp only [insertCanonicalEntry]
      by_cases hlt : dagCborKeyLt k k' = true
      · simp only [hlt, ↓reduceIte]
        apply List.Pairwise.cons
        · intro q hq
          simp at hq
          rcases hq with rfl | hqr
          · exact hlt
          · exact dagCborKeyLt_trans k k' q.1 hlt (hhd q hqr)
        · exact List.Pairwise.cons hhd hrest
      · have hlt_f : dagCborKeyLt k k' = false := Bool.eq_false_iff.mpr hlt
        simp only [hlt_f, Bool.false_eq_true, ↓reduceIte]
        by_cases heq : (k == k') = true
        · simp only [heq, ↓reduceIte]
          have hkk : k = k' := beq_iff_eq.mp heq
          subst hkk
          exact List.Pairwise.cons hhd hrest
        · have heq_f : (k == k') = false := Bool.eq_false_iff.mpr heq
          simp only [heq_f, Bool.false_eq_true, ↓reduceIte]
          have hgt : dagCborKeyLt k' k = true := by
            rcases dagCborKeyLt_trichotomy k k' with h1 | h2 | h3
            · exact absurd h1 hlt
            · exact absurd (beq_iff_eq.mpr h2) heq
            · exact h3
          apply List.Pairwise.cons
          · intro q hq
            rcases insertCanonicalEntry_mem_keys hq with hqk | hqmem
            · rw [hqk]; exact hgt
            · exact hhd q hqmem
          · exact ih hrest

theorem insertCanonicalEntry_vals {k : String} {v : CborVal} {kvs : List (String × CborVal)}
    (hv : IsCanonical v) (hkvs : IsCanonical.IsCanonicalMapVals kvs) :
    IsCanonical.IsCanonicalMapVals (insertCanonicalEntry k v kvs) := by
  induction kvs with
  | nil =>
    exact ⟨hv, trivial⟩
  | cons hd rest ih =>
    rcases hd with ⟨k', v'⟩
    rcases hkvs with ⟨hv', hrest⟩
    simp only [insertCanonicalEntry]
    by_cases hlt : dagCborKeyLt k k' = true
    · simp only [hlt, ↓reduceIte]
      exact ⟨hv, hv', hrest⟩
    · have hlt_f : dagCborKeyLt k k' = false := Bool.eq_false_iff.mpr hlt
      simp only [hlt_f, Bool.false_eq_true, ↓reduceIte]
      by_cases heq : (k == k') = true
      · simp only [heq, ↓reduceIte]
        exact ⟨hv, hrest⟩
      · have heq_f : (k == k') = false := Bool.eq_false_iff.mpr heq
        simp only [heq_f, Bool.false_eq_true, ↓reduceIte]
        exact ⟨hv', ih hrest⟩

/-- **DAG-CBOR Canonicalization Soundness**: `canonicalize v` always produces a strictly canonical `CborVal`. -/
theorem canonicalize_isCanonical : ∀ (v : CborVal), IsCanonical (canonicalize v)
  | .uint _ | .nint _ | .bytes _ | .text _ | .bool _ | .null | .cidLink _ => trivial
  | .array xs => canonList xs
  | .map kvs => canonMap kvs
where
  canonList : ∀ (xs : List CborVal), IsCanonical.IsCanonicalList (canonicalize.encodeListCanon xs)
    | [] => trivial
    | x :: xs => ⟨canonicalize_isCanonical x, canonList xs⟩
  canonMap : ∀ (kvs : List (String × CborVal)),
      List.Pairwise (fun p q => dagCborKeyLt p.1 q.1 = true) (canonicalize.encodeMapCanon kvs) ∧
      IsCanonical.IsCanonicalMapVals (canonicalize.encodeMapCanon kvs)
    | [] => ⟨List.Pairwise.nil, trivial⟩
    | (k, v) :: rest => by
      have ⟨hsort, hvals⟩ := canonMap rest
      have hv := canonicalize_isCanonical v
      exact ⟨insertCanonicalEntry_sorted hsort, insertCanonicalEntry_vals hv hvals⟩

/-- Inserting a key smaller than every key in a sorted map simply prepends it. -/
theorem insertCanonicalEntry_prepend {k : String} {v : CborVal} {kvs : List (String × CborVal)}
    (hall : ∀ q ∈ kvs, dagCborKeyLt k q.1 = true) :
    insertCanonicalEntry k v kvs = (k, v) :: kvs := by
  cases kvs with
  | nil => rfl
  | cons hd rest =>
    rcases hd with ⟨k', v'⟩
    have hlt : dagCborKeyLt k k' = true := hall (k', v') (List.Mem.head _)
    simp [insertCanonicalEntry, hlt]

/-- **DAG-CBOR Canonicalization Identity on Canonical Values**:
    If `v` is already canonical, `canonicalize v = v`. -/
theorem canonicalize_eq_of_isCanonical : ∀ {v : CborVal}, IsCanonical v → canonicalize v = v
  | .uint _, _ | .nint _, _ | .bytes _, _ | .text _, _ | .bool _, _ | .null, _ | .cidLink _, _ => rfl
  | .array xs, h => congrArg CborVal.array (canonListEq xs h)
  | .map kvs, ⟨hsort, hvals⟩ => congrArg CborVal.map (canonMapEq kvs hsort hvals)
where
  canonListEq : ∀ (xs : List CborVal),
      IsCanonical.IsCanonicalList xs → canonicalize.encodeListCanon xs = xs
    | [], _ => rfl
    | x :: xs, ⟨hx, hxs⟩ => by
      simp only [canonicalize.encodeListCanon, canonicalize_eq_of_isCanonical hx, canonListEq xs hxs]
  canonMapEq : ∀ (kvs : List (String × CborVal)),
      List.Pairwise (fun p q => dagCborKeyLt p.1 q.1 = true) kvs →
      IsCanonical.IsCanonicalMapVals kvs →
      canonicalize.encodeMapCanon kvs = kvs
    | [], _, _ => rfl
    | (k, v) :: rest, List.Pairwise.cons hhd hrest, ⟨hv, hvals⟩ => by
      simp only [canonicalize.encodeMapCanon, canonicalize_eq_of_isCanonical hv,
                 canonMapEq rest hrest hvals]
      exact insertCanonicalEntry_prepend hhd

/-- **DAG-CBOR Canonicalization Idempotence**: `canonicalize (canonicalize v) = canonicalize v`
    and `DagCbor.encode (canonicalize v) = DagCbor.encode v`. -/
theorem canonicalize_idem (v : CborVal) :
    canonicalize (canonicalize v) = canonicalize v :=
  canonicalize_eq_of_isCanonical (canonicalize_isCanonical v)

theorem DagCbor.encode_canonicalize (v : CborVal) :
    DagCbor.encode (canonicalize v) = DagCbor.encode v := by
  simp [DagCbor.encode, canonicalize_idem]

/-- **Permutation Invariance of Distinct Map Keys (`insertCanonicalEntry_comm`)**:
    Inserting two distinct keys `k₁ ≠ k₂` into any canonical map produces the *exact same*
    map and therefore the *exact same* DAG-CBOR bytes regardless of insertion order! -/
theorem insertCanonicalEntry_comm {k₁ k₂ : String} (hne : k₁ ≠ k₂) (v₁ v₂ : CborVal)
    (kvs : List (String × CborVal)) :
    insertCanonicalEntry k₁ v₁ (insertCanonicalEntry k₂ v₂ kvs) =
    insertCanonicalEntry k₂ v₂ (insertCanonicalEntry k₁ v₁ kvs) := by
  induction kvs with
  | nil =>
    simp only [insertCanonicalEntry]
    rcases dagCborKeyLt_trichotomy k₁ k₂ with h12 | heq | h21
    · have h21_f : dagCborKeyLt k₂ k₁ = false := dagCborKeyLt_asym k₁ k₂ h12
      have hne21 : (k₂ == k₁) = false := beq_eq_false_iff_ne.mpr hne.symm
      simp [h12, h21_f, hne21]
    · exact absurd heq hne
    · have h12_f : dagCborKeyLt k₁ k₂ = false := dagCborKeyLt_asym k₂ k₁ h21
      have hne12 : (k₁ == k₂) = false := beq_eq_false_iff_ne.mpr hne
      simp [h21, h12_f, hne12]
  | cons hd rest ih =>
    rcases hd with ⟨k, v⟩
    have hne12 : (k₁ == k₂) = false := beq_eq_false_iff_ne.mpr hne
    have hne21 : (k₂ == k₁) = false := beq_eq_false_iff_ne.mpr hne.symm
    rcases dagCborKeyLt_trichotomy k₁ k with h1_lt | rfl | h1_gt
    · have h1_eq : (k₁ == k) = false := beq_eq_false_iff_ne.mpr (dagCborKeyLt_ne h1_lt)
      rcases dagCborKeyLt_trichotomy k₂ k with h2_lt | rfl | h2_gt
      · rcases dagCborKeyLt_trichotomy k₁ k₂ with h12 | heq | h21
        · have h21_f := dagCborKeyLt_asym k₁ k₂ h12
          simp [insertCanonicalEntry, h1_lt, h2_lt, h12, h21_f, hne21]
        · exact absurd heq hne
        · have h12_f := dagCborKeyLt_asym k₂ k₁ h21
          simp [insertCanonicalEntry, h1_lt, h2_lt, h21, h12_f, hne12]
      · have h2_lt_f := dagCborKeyLt_irrefl k₂
        have h21_f := dagCborKeyLt_asym k₁ k₂ h1_lt
        simp [insertCanonicalEntry, h1_lt, h2_lt_f, h21_f, hne21]
      · have h2_lt_f := dagCborKeyLt_asym k k₂ h2_gt
        have h2_eq : (k₂ == k) = false := beq_eq_false_iff_ne.mpr (dagCborKeyLt_ne h2_gt).symm
        have h12 : dagCborKeyLt k₁ k₂ = true := dagCborKeyLt_trans k₁ k k₂ h1_lt h2_gt
        have h21_f := dagCborKeyLt_asym k₁ k₂ h12
        simp [insertCanonicalEntry, h1_lt, h2_lt_f, h2_eq, h21_f, hne21]
    · have h1_lt_f := dagCborKeyLt_irrefl k₁
      rcases dagCborKeyLt_trichotomy k₂ k₁ with h21 | heq | h12
      · have h12_f := dagCborKeyLt_asym k₂ k₁ h21
        simp [insertCanonicalEntry, h1_lt_f, h21, h12_f, hne12]
      · exact absurd heq.symm hne
      · have h21_f := dagCborKeyLt_asym k₁ k₂ h12
        simp [insertCanonicalEntry, h1_lt_f, h21_f, hne21]
    · have h1_lt_f := dagCborKeyLt_asym k k₁ h1_gt
      have h1_eq : (k₁ == k) = false := beq_eq_false_iff_ne.mpr (dagCborKeyLt_ne h1_gt).symm
      rcases dagCborKeyLt_trichotomy k₂ k with h2_lt | rfl | h2_gt
      · have h21 : dagCborKeyLt k₂ k₁ = true := dagCborKeyLt_trans k₂ k k₁ h2_lt h1_gt
        have h12_f := dagCborKeyLt_asym k₂ k₁ h21
        simp [insertCanonicalEntry, h1_lt_f, h1_eq, h2_lt, h12_f, hne12]
      · have h2_lt_f := dagCborKeyLt_irrefl k₂
        simp [insertCanonicalEntry, h1_lt_f, h1_eq, h2_lt_f]
      · have h2_lt_f := dagCborKeyLt_asym k k₂ h2_gt
        have h2_eq : (k₂ == k) = false := beq_eq_false_iff_ne.mpr (dagCborKeyLt_ne h2_gt).symm
        simp [insertCanonicalEntry, h1_lt_f, h1_eq, h2_lt_f, h2_eq, ih]

/-! ## 3. Map Lookup Preservation, Canonical Map Extensionality & Order Non-Vacuity Proofs -/

@[simp] private theorem lookup_map_nil (q : String) :
    (CborVal.map []).lookup q = none := rfl

private theorem lookup_map_cons (k : String) (v : CborVal) (rest : List (String × CborVal)) (q : String) :
    (CborVal.map ((k, v) :: rest)).lookup q =
      if k == q then some v else (CborVal.map rest).lookup q := by
  unfold CborVal.lookup
  dsimp only [List.find?]
  by_cases h : (k == q) = true
  · simp [h]
  · have hf : (k == q) = false := Bool.eq_false_iff.mpr h
    simp [hf]

/-- `insertCanonicalEntry k v kvs` always binds `k` to `some v` regardless of whether `kvs` is sorted. -/
theorem lookup_insertCanonicalEntry_self (k : String) (v : CborVal)
    (kvs : List (String × CborVal)) :
    (CborVal.map (insertCanonicalEntry k v kvs)).lookup k = some v := by
  induction kvs with
  | nil =>
    simp [insertCanonicalEntry, lookup_map_cons]
  | cons hd rest ih =>
    rcases hd with ⟨k', v'⟩
    simp only [insertCanonicalEntry]
    by_cases hlt : dagCborKeyLt k k' = true
    · simp [hlt, lookup_map_cons]
    · have hlt_f : dagCborKeyLt k k' = false := Bool.eq_false_iff.mpr hlt
      simp only [hlt_f, Bool.false_eq_true, ↓reduceIte]
      by_cases heq : (k == k') = true
      · simp [heq, lookup_map_cons]
      · have heq_f : (k == k') = false := Bool.eq_false_iff.mpr heq
        have hne' : (k' == k) = false :=
          beq_eq_false_iff_ne.mpr (fun h => heq (beq_iff_eq.mpr h.symm))
        simp [heq_f, lookup_map_cons, hne', ih]

/-- **Frame Law for `insertCanonicalEntry`**:
    Inserting `(k, v)` leaves the lookup of every other key `q ≠ k` unchanged, even on unsorted maps. -/
theorem lookup_insertCanonicalEntry_other {k q : String} (hne : q ≠ k) (v : CborVal)
    (kvs : List (String × CborVal)) :
    (CborVal.map (insertCanonicalEntry k v kvs)).lookup q = (CborVal.map kvs).lookup q := by
  have hkq : (k == q) = false := beq_eq_false_iff_ne.mpr hne.symm
  induction kvs with
  | nil =>
    simp [insertCanonicalEntry, lookup_map_cons, hkq]
  | cons hd rest ih =>
    rcases hd with ⟨k', v'⟩
    simp only [insertCanonicalEntry]
    by_cases hlt : dagCborKeyLt k k' = true
    · simp [hlt, lookup_map_cons, hkq]
    · have hlt_f : dagCborKeyLt k k' = false := Bool.eq_false_iff.mpr hlt
      simp only [hlt_f, Bool.false_eq_true, ↓reduceIte]
      by_cases heq : (k == k') = true
      · have hkk' : k = k' := beq_iff_eq.mp heq
        subst hkk'
        simp [lookup_map_cons, hkq]
      · have heq_f : (k == k') = false := Bool.eq_false_iff.mpr heq
        simp only [heq_f, Bool.false_eq_true, ↓reduceIte, lookup_map_cons]
        by_cases hkp : (k' == q) = true
        · simp [hkp]
        · have hkp_f : (k' == q) = false := Bool.eq_false_iff.mpr hkp
          simp [hkp_f, ih]

/-- **Unconditional Map Lookup Preservation (`CborVal.lookup_canonicalize_map`)**:
    For *every* map `kvs` (sorted or unsorted), `canonicalize (.map kvs)` preserves the exact
    lookup semantics of every key `q` (`((.map kvs).lookup q).map canonicalize`), guaranteeing
    that `canonicalize` never drops, fabricates, or misbinds entries. -/
theorem CborVal.lookup_canonicalize_map (kvs : List (String × CborVal)) (q : String) :
    (canonicalize (.map kvs)).lookup q = ((CborVal.map kvs).lookup q).map canonicalize := by
  induction kvs with
  | nil => rfl
  | cons hd rest ih =>
    rcases hd with ⟨k, v⟩
    change (CborVal.map (insertCanonicalEntry k (canonicalize v) (canonicalize.encodeMapCanon rest))).lookup q =
      ((CborVal.map ((k, v) :: rest)).lookup q).map canonicalize
    by_cases hqk : q = k
    · subst hqk
      rw [lookup_insertCanonicalEntry_self, lookup_map_cons]
      simp
    · have hkq : (k == q) = false := beq_eq_false_iff_ne.mpr (fun h => hqk h.symm)
      rw [lookup_insertCanonicalEntry_other hqk, lookup_map_cons]
      simp only [hkq, Bool.false_eq_true, ↓reduceIte]
      exact ih

private theorem lookup_none_of_all_gt {q : String} :
    ∀ (kvs : List (String × CborVal)),
      (∀ p ∈ kvs, dagCborKeyLt q p.1 = true) →
      (CborVal.map kvs).lookup q = none
  | [], _ => rfl
  | (k, v) :: rest, hall => by
    have hlt : dagCborKeyLt q k = true := hall (k, v) (List.Mem.head _)
    have hkq : (k == q) = false := beq_eq_false_iff_ne.mpr (dagCborKeyLt_ne hlt).symm
    rw [lookup_map_cons]
    simp only [hkq, Bool.false_eq_true, ↓reduceIte]
    exact lookup_none_of_all_gt rest (fun p hp => hall p (List.Mem.tail _ hp))

/-- **Canonical Map Lookup Extensionality (`sorted_map_ext_lookup`)**:
    Two strictly sorted DAG-CBOR maps with identical key lookups are structurally equal. -/
theorem sorted_map_ext_lookup :
    ∀ {xs ys : List (String × CborVal)},
      List.Pairwise (fun p q => dagCborKeyLt p.1 q.1 = true) xs →
      List.Pairwise (fun p q => dagCborKeyLt p.1 q.1 = true) ys →
      (∀ q, (CborVal.map xs).lookup q = (CborVal.map ys).lookup q) →
      xs = ys
  | [], [], _, _, _ => rfl
  | [], (ky, vy) :: ys', _, _, h => by
    have hky := h ky
    rw [lookup_map_nil, lookup_map_cons] at hky
    simp at hky
  | (kx, vx) :: xs', [], _, _, h => by
    have hkx := h kx
    rw [lookup_map_cons, lookup_map_nil] at hkx
    simp at hkx
  | (kx, vx) :: xs', (ky, vy) :: ys', List.Pairwise.cons hx_hd hx_tl, List.Pairwise.cons hy_hd hy_tl, h => by
    rcases dagCborKeyLt_trichotomy kx ky with hlt | heq | hgt
    · have hnone : (CborVal.map ((ky, vy) :: ys')).lookup kx = none := by
        apply lookup_none_of_all_gt
        intro p hp
        rcases List.mem_cons.mp hp with rfl | hmem
        · exact hlt
        · exact dagCborKeyLt_trans kx ky p.1 hlt (hy_hd p hmem)
      have hkx := h kx
      rw [lookup_map_cons, hnone] at hkx
      simp at hkx
    · subst heq
      have hkx := h kx
      simp only [lookup_map_cons, beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hkx
      subst hkx
      congr 1
      apply sorted_map_ext_lookup hx_tl hy_tl
      intro q
      by_cases hq : q = kx
      · subst hq
        rw [lookup_none_of_all_gt xs' hx_hd, lookup_none_of_all_gt ys' hy_hd]
      · have hkq : (kx == q) = false := beq_eq_false_iff_ne.mpr (fun he => hq he.symm)
        have hq_all := h q
        simp only [lookup_map_cons, hkq, Bool.false_eq_true, ↓reduceIte] at hq_all
        exact hq_all
    · have hnone : (CborVal.map ((kx, vx) :: xs')).lookup ky = none := by
        apply lookup_none_of_all_gt
        intro p hp
        rcases List.mem_cons.mp hp with rfl | hmem
        · exact hgt
        · exact dagCborKeyLt_trans ky kx p.1 hgt (hx_hd p hmem)
      have hky := h ky
      rw [hnone, lookup_map_cons] at hky
      simp at hky

/-- **Full Arbitrary-Permutation Encoding Equivalence (`DagCbor.encode_map_of_lookup_eq`)**:
    Any two maps `xs` and `ys` (regardless of key order) with identical key-value lookups
    canonicalize to the exact same `CborVal` and serialize to the **exact same DAG-CBOR bytes**. -/
theorem DagCbor.encode_map_of_lookup_eq {xs ys : List (String × CborVal)}
    (hlookup : ∀ q, (CborVal.map xs).lookup q = (CborVal.map ys).lookup q) :
    canonicalize (.map xs) = canonicalize (.map ys) ∧
    DagCbor.encode (.map xs) = DagCbor.encode (.map ys) := by
  have hc_xs := (canonicalize_isCanonical (.map xs)).1
  have hc_ys := (canonicalize_isCanonical (.map ys)).1
  have heq_lists : canonicalize.encodeMapCanon xs = canonicalize.encodeMapCanon ys := by
    apply sorted_map_ext_lookup hc_xs hc_ys
    intro q
    change (canonicalize (.map xs)).lookup q = (canonicalize (.map ys)).lookup q
    rw [CborVal.lookup_canonicalize_map, CborVal.lookup_canonicalize_map, hlookup]
  have hcanon : canonicalize (.map xs) = canonicalize (.map ys) :=
    congrArg CborVal.map heq_lists
  refine ⟨hcanon, ?_⟩
  rw [← DagCbor.encode_canonicalize (.map xs), ← DagCbor.encode_canonicalize (.map ys), hcanon]

/-- **RFC 8949 Length-First vs. Lexicographic Order Non-Vacuity Witness**:
    Standard UTF-8 lexicographic order places `"aa" < "b"`, whereas RFC 8949 / IPLD DAG-CBOR
    places `"b"` strictly before `"aa"` (`dagCborKeyLt "b" "aa" = true`). -/
theorem dagCborKeyLt_differs_from_lex :
    ("aa" < "b") ∧ dagCborKeyLt "b" "aa" = true ∧ dagCborKeyLt "aa" "b" = false := by
  refine ⟨?_, rfl, rfl⟩
  decide

end LeanPDS.Proofs
