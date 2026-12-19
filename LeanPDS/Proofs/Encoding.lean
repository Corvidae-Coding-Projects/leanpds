import LeanPDS.Crypto.EC
import LeanPDS.ATProto.Varint
import LeanPDS.ATProto.CID
import LeanPDS.ATProto.TID

namespace LeanPDS.Proofs

open LeanPDS.Crypto
open LeanPDS.ATProto

/-! ## 1. Unsigned LEB128 Varint Canonical Bijection & Prefix-Free Framing Proofs -/

theorem uint8_ofNat_toNat_lt {n : Nat} (h : n < 256) : (UInt8.ofNat n).toNat = n := by
  simp [Nat.mod_eq_of_lt h]

/-- Every encoded LEB128 varint is non-empty. -/
theorem Varint.encodeList_ne_nil (n : Nat) : Varint.encodeList n ≠ [] := by
  unfold Varint.encodeList
  split <;> simp

/-- **Prefix-Free Round-Trip Theorem**: Decoding `encodeList n ++ tail` recovers `(n, tail)`
    regardless of what bytes follow in `tail` (guaranteeing unambiguous CARv1 block framing). -/
theorem Varint.decodeList_encodeList (n : Nat) (tail : List UInt8) :
    Varint.decodeList (Varint.encodeList n ++ tail) = some (n, tail) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [Varint.encodeList]
    split
    · next hlt =>
      simp only [List.singleton_append, Varint.decodeList]
      have hb : (UInt8.ofNat n).toNat = n := uint8_ofNat_toNat_lt (by omega)
      simp [hb, hlt]
    · next hge =>
      simp only [List.cons_append, Varint.decodeList]
      have hmod : (n % 128) + 128 < 256 := by omega
      have hb : (UInt8.ofNat ((n % 128) + 128)).toNat = (n % 128) + 128 :=
        uint8_ofNat_toNat_lt hmod
      have hnotlt : ¬((UInt8.ofNat ((n % 128) + 128)).toNat < 128) := by
        rw [hb]; omega
      simp only [hnotlt, ↓reduceIte]
      have hdiv_lt : n / 128 < n := Nat.div_lt_self (by omega) (by decide)
      rw [ih (n / 128) hdiv_lt]
      have hdiv_ne : (n / 128 == 0) = false := by
        cases hq : n / 128 == 0 with
        | false => rfl
        | true =>
          have hq0 : n / 128 = 0 := beq_iff_eq.mp hq
          omega
      simp only [hdiv_ne, Bool.false_eq_true, ↓reduceIte, hb]
      congr 1
      apply Prod.ext
      · omega
      · rfl

/-- **Varint Prefix-Freeness & Injectivity**: Concatenated varint frames determine both the integer
    and the remaining byte stream uniquely. -/
theorem Varint.encodeList_prefix_free {a b : Nat} {t₁ t₂ : List UInt8}
    (h : Varint.encodeList a ++ t₁ = Varint.encodeList b ++ t₂) :
    a = b ∧ t₁ = t₂ := by
  have h1 := Varint.decodeList_encodeList a t₁
  have h2 := Varint.decodeList_encodeList b t₂
  rw [h] at h1
  rw [h1] at h2
  injection h2 with hpair
  injection hpair with hab ht
  exact ⟨hab, ht⟩

theorem Varint.encodeList_injective {a b : Nat}
    (h : Varint.encodeList a = Varint.encodeList b) : a = b := by
  have h' : Varint.encodeList a ++ [] = Varint.encodeList b ++ [] := by simp [h]
  exact (Varint.encodeList_prefix_free h').1

/-- **Minimal-Encoding Canonicality Theorem**: Any byte sequence accepted by `Varint.decodeList`
    re-encodes under `Varint.encodeList` to the *exact* original bytes (rejecting non-canonical
    overlong varints). -/
theorem Varint.encodeList_of_decodeList :
    ∀ (bs : List UInt8) (n : Nat) (tail : List UInt8),
      Varint.decodeList bs = some (n, tail) →
      Varint.encodeList n ++ tail = bs
  | [], _, _, h => by simp [Varint.decodeList] at h
  | b :: rest, n, tail, h => by
    simp only [Varint.decodeList] at h
    have hb_lt256 : b.toNat < 256 := b.toBitVec.isLt
    split at h
    · next hlt =>
      injection h with hp
      injection hp with hn htail
      subst hn; subst htail
      rw [Varint.encodeList]
      simp [hlt, UInt8.ofNat_toNat]
    · next hge =>
      cases hdec : Varint.decodeList rest with
      | none => simp [hdec] at h
      | some pair =>
        rcases pair with ⟨hi, t'⟩
        simp only [hdec] at h
        split at h
        · simp at h
        · next hhi_ne =>
          have hhi_pos : 0 < hi := by
            cases h0 : hi == 0 with
            | false =>
              have : hi ≠ 0 := fun heq => by simp [heq] at h0
              omega
            | true => exact absurd h0 hhi_ne
          injection h with hp
          injection hp with hn htail
          subst htail
          have hn_ge : ¬(n < 128) := by omega
          have hn_mod : n % 128 = b.toNat - 128 := by omega
          have hn_div : n / 128 = hi := by omega
          rw [Varint.encodeList]
          simp only [hn_ge, ↓reduceDIte, List.cons_append, hn_mod, hn_div]
          have hb_eq : UInt8.ofNat ((b.toNat - 128) + 128) = b := by
            have : (b.toNat - 128) + 128 = b.toNat := by omega
            rw [this, UInt8.ofNat_toNat]
          rw [hb_eq]
          rw [Varint.encodeList_of_decodeList rest hi t' hdec]

/-! ## 2. CIDv1 Binary Round-Trip & Injectivity Proofs -/

theorem CidCodec.fromByte_toByte (c : CidCodec) :
    CidCodec.fromByte c.toByte = some c := by
  cases c <;> rfl

theorem CID.fromByteList_toByteList (c : CidCodec) (digest : List UInt8) (hlen : digest.length = 32) :
    CID.fromByteList (CID.toByteList c digest) = some (c, digest) := by
  simp [CID.toByteList, CID.fromByteList, hlen, CidCodec.fromByte_toByte]

theorem CID.toByteList_injective {c₁ c₂ : CidCodec} {d₁ d₂ : List UInt8}
    (h : CID.toByteList c₁ d₁ = CID.toByteList c₂ d₂) :
    c₁ = c₂ ∧ d₁ = d₂ := by
  simp [CID.toByteList] at h
  rcases h with ⟨hc, hd⟩
  have hcodec : c₁ = c₂ := by
    cases c₁ <;> cases c₂ <;> simp [CidCodec.toByte] at hc <;> rfl
  exact ⟨hcodec, hd⟩

/-! ## 3. Monotonic TID Clock & Low-S ECDSA Normalization Proofs -/

/-- Every step of `TidClock` produces a value strictly greater than `clk.lastVal`,
    even if the wall-clock `nowMicros` goes backwards or stays constant. -/
theorem TidClock.step_strictMono (clk : TidClock) (nowMicros : Nat) :
    clk.lastVal < (clk.step nowMicros).1 := by
  simp only [TidClock.step]
  exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_max_right _ _)

/-- State invariant: `TidClock.step` sets `clk'.lastVal` to the emitted TID value. -/
theorem TidClock.step_lastVal (clk : TidClock) (nowMicros : Nat) :
    (clk.step nowMicros).2.lastVal = (clk.step nowMicros).1 := by
  rfl

/-- Any two consecutive TIDs generated by `TidClock.step` satisfy `tid₁ < tid₂`. -/
theorem TidClock.two_steps_lt (clk : TidClock) (t₁ t₂ : Nat) :
    let r₁ := clk.step t₁
    let r₂ := r₁.2.step t₂
    r₁.1 < r₂.1 := by
  dsimp only
  have h := TidClock.step_strictMono (clk.step t₁).2 t₂
  rw [TidClock.step_lastVal] at h
  exact h

/-- ATProto Low-S normalization maps every valid non-zero ECDSA `s ∈ [1, n - 1]` into `[1, n / 2]`. -/
theorem EC.normalizeLowS_isLowS {n s : Nat} (_hn : 2 ≤ n) (hs_lo : 1 ≤ s) (hs_hi : s < n) :
    isLowS n (normalizeLowS n s) = true := by
  unfold normalizeLowS isLowS
  split
  · simp only [Bool.and_eq_true, decide_eq_true_eq]
    omega
  · simp only [Bool.and_eq_true, decide_eq_true_eq]
    omega

/-- Low-S normalization is idempotent. -/
theorem EC.normalizeLowS_idem (n s : Nat) (_hs_hi : s < n) :
    normalizeLowS n (normalizeLowS n s) = normalizeLowS n s := by
  unfold normalizeLowS
  split
  · next hgt =>
    have hnot : ¬(n - s > n / 2) := by omega
    simp [hnot]
  · next _hle =>
    simp

end LeanPDS.Proofs
