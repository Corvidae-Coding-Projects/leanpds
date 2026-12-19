import LeanPDS.Crypto.EC
import LeanPDS.ATProto.Varint
import LeanPDS.ATProto.CID
import LeanPDS.ATProto.TID

namespace LeanPDS.Proofs

open LeanPDS.Crypto
open LeanPDS.ATProto

/-! ## 1. Unsigned LEB128 Varint Canonical Bijection, Prefix-Free Framing & `ByteArray` Bridge Proofs -/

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

/-! ### Production `ByteArray` Bridge Lemmas (`Varint.sliceToList`, `Varint.encode`, `Varint.decodeAt`) -/

private theorem list_drop_append_exact :
    ∀ (xs ys : List UInt8), (xs ++ ys).drop xs.length = ys
  | [], _ => rfl
  | _ :: xs, ys => list_drop_append_exact xs ys

private theorem list_take_append_of_le :
    ∀ (xs ys : List UInt8) (k : Nat), xs.length ≤ k →
      (xs ++ ys).take k = xs ++ ys.take (k - xs.length)
  | [], _, _, _ => by simp
  | _ :: _, _, 0, h => by simp at h
  | x :: xs, ys, k + 1, h => by
    simp only [List.length_cons] at h
    simp only [List.cons_append, List.take_succ_cons, List.length_cons, Nat.add_sub_add_right]
    rw [list_take_append_of_le xs ys k (by omega)]

theorem Varint.sliceToList_eq_take_drop (ba : ByteArray) :
    ∀ (fuel off : Nat), Varint.sliceToList ba off fuel = (ba.data.toList.drop off).take fuel
  | 0, _ => by simp [Varint.sliceToList]
  | fuel + 1, off => by
    simp only [Varint.sliceToList]
    by_cases h : off < ba.size
    · have hlen : off < ba.data.toList.length := h
      have hget : ba[off] = ba.data[off] := rfl
      simp [h, hget, Varint.sliceToList_eq_take_drop ba fuel (off + 1),
            List.drop_eq_getElem_cons hlen]
    · have hge : ba.data.toList.length ≤ off := Nat.le_of_not_lt h
      simp [h, List.drop_of_length_le hge]

theorem Varint.encodeList_length_le :
    ∀ (k n : Nat), n < 128 ^ (k + 1) → (Varint.encodeList n).length ≤ k + 1
  | 0, n, h => by
    rw [Varint.encodeList]
    have hlt : n < 128 := by simpa using h
    simp [hlt]
  | k + 1, n, h => by
    rw [Varint.encodeList]
    split
    · simp
    · simp only [List.length_cons]
      have hdiv : n / 128 < 128 ^ (k + 1) := by
        have hp : 128 ^ (k + 1 + 1) = 128 ^ (k + 1) * 128 := Nat.pow_succ _ _
        rw [hp] at h
        exact Nat.div_lt_of_lt_mul (by omega)
      exact Nat.succ_le_succ (Varint.encodeList_length_le k (n / 128) hdiv)

/-- Every 64-bit unsigned integer (`n < 2^64`) encodes in at most 10 LEB128 bytes. -/
theorem Varint.encodeList_length_le_10_of_lt_u64 {n : Nat} (hn : n < 2 ^ 64) :
    (Varint.encodeList n).length ≤ 10 := by
  have h70 : n < 128 ^ (9 + 1) := by omega
  exact Varint.encodeList_length_le 9 n h70

theorem Varint.encode_size (n : Nat) :
    (Varint.encode n).size = (Varint.encodeList n).length := by
  rfl

/-- **Production `ByteArray` Varint Offset Framing Theorem**:
    `Varint.decodeAt` at offset `pfx.size` in `pfx ++ Varint.encode n ++ tail` recovers
    `some (n, pfx.size + (Varint.encode n).size)` regardless of surrounding prefix or tail bytes. -/
theorem Varint.decodeAt_encode_append_at (pfx tail : ByteArray) {n : Nat}
    (hlen : (Varint.encodeList n).length ≤ 10) :
    Varint.decodeAt (pfx ++ Varint.encode n ++ tail) pfx.size =
      some (n, pfx.size + (Varint.encode n).size) := by
  unfold Varint.decodeAt
  dsimp only
  rw [Varint.sliceToList_eq_take_drop]
  have hdata : (pfx ++ Varint.encode n ++ tail).data.toList =
      pfx.data.toList ++ (Varint.encodeList n ++ tail.data.toList) := by
    simp [Varint.encode, ByteArray.data_append]
  have hpfx : pfx.size = pfx.data.toList.length := rfl
  rw [hdata, hpfx, list_drop_append_exact, list_take_append_of_le _ _ 10 hlen]
  rw [Varint.decodeList_encodeList]
  simp only [List.length_append, Varint.encode_size]
  congr 1
  apply Prod.ext
  · rfl
  · omega

theorem Varint.decodeAt_encode_append (tail : ByteArray) {n : Nat}
    (hlen : (Varint.encodeList n).length ≤ 10) :
    Varint.decodeAt (Varint.encode n ++ tail) 0 = some (n, (Varint.encode n).size) := by
  have h := Varint.decodeAt_encode_append_at ByteArray.empty tail hlen
  have hemp : ByteArray.empty ++ Varint.encode n = Varint.encode n := by
    apply ByteArray.ext
    simp
  have hsize : ByteArray.empty.size = 0 := rfl
  rw [hemp, hsize, Nat.zero_add] at h
  exact h

theorem Varint.decodeAt_encode_u64 (tail : ByteArray) {n : Nat} (hn : n < 2 ^ 64) :
    Varint.decodeAt (Varint.encode n ++ tail) 0 = some (n, (Varint.encode n).size) :=
  Varint.decodeAt_encode_append tail (Varint.encodeList_length_le_10_of_lt_u64 hn)

/-- **Production `ByteArray` Minimal-Encoding Canonicality Theorem**:
    Whenever `Varint.decodeAt ba off = some (n, nextOff)`, `nextOff` advances by the exact canonical
    encoded byte size `(Varint.encode n).size`, stays in-bounds (`nextOff ≤ ba.size`), and the consumed
    bytes equal `Varint.encodeList n` (rejecting all overlong/non-canonical varints). -/
theorem Varint.decodeAt_sound {ba : ByteArray} {off n nextOff : Nat}
    (h : Varint.decodeAt ba off = some (n, nextOff)) :
    (Varint.encodeList n).length ≤ 10 ∧
    nextOff = off + (Varint.encode n).size ∧
    nextOff ≤ ba.size ∧
    (ba.data.toList.drop off).take (Varint.encode n).size = Varint.encodeList n := by
  unfold Varint.decodeAt at h
  dsimp only at h
  cases hdec : Varint.decodeList (Varint.sliceToList ba off 10) with
  | none => simp [hdec] at h
  | some pair =>
    rcases pair with ⟨val, rem⟩
    simp only [hdec, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨hval, hnext⟩
    have hval' : n = val := hval.symm
    subst hval'
    have hcanon := Varint.encodeList_of_decodeList _ n rem hdec
    rw [Varint.sliceToList_eq_take_drop] at hcanon hnext
    have hwin_le10 : ((ba.data.toList.drop off).take 10).length ≤ 10 := List.length_take_le _ _
    have hwin_le_drop : ((ba.data.toList.drop off).take 10).length ≤ (ba.data.toList.drop off).length :=
      List.length_take_le' _ _
    have hlen_eq : (Varint.encodeList n).length + rem.length =
        ((ba.data.toList.drop off).take 10).length := by
      have := congrArg List.length hcanon
      simpa [List.length_append] using this
    have hba_len : ba.data.toList.length = ba.size := rfl
    have hdrop_len : (ba.data.toList.drop off).length = ba.size - off := by
      simp [List.length_drop, hba_len]
    have hpos : 0 < (Varint.encodeList n).length := by
      cases hnil : Varint.encodeList n with
      | nil => exact absurd hnil (Varint.encodeList_ne_nil n)
      | cons _ _ => simp
    have htake_sub :
        (ba.data.toList.drop off).take (Varint.encodeList n).length = Varint.encodeList n := by
      have h1 : ((ba.data.toList.drop off).take 10).take (Varint.encodeList n).length =
          (Varint.encodeList n ++ rem).take (Varint.encodeList n).length := by
        rw [hcanon]
      rw [List.take_take, Nat.min_eq_left (by omega)] at h1
      rw [list_take_append_of_le _ _ _ (Nat.le_refl _), Nat.sub_self, List.take_zero,
          List.append_nil] at h1
      exact h1
    refine ⟨by omega, ?_, ?_, ?_⟩
    · rw [Varint.encode_size]; omega
    · omega
    · rw [Varint.encode_size]; exact htake_sub

/-! ## 2. CIDv1 Binary Round-Trip, `ByteArray` Framing, Tag-42 & Injectivity Proofs -/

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

theorem CID.toBytes_toList (c : CID) :
    c.toBytes.data.toList = CID.toByteList c.codec c.hash.data.toList := by
  simp [CID.toBytes, CID.toByteList, ByteArray.data_append]

theorem CID.toBytes_size {c : CID} (hwf : c.WellFormed) :
    c.toBytes.size = 36 := by
  have hlen : c.toBytes.size = c.toBytes.data.toList.length := rfl
  have hhash : c.hash.data.toList.length = 32 := hwf
  rw [hlen, CID.toBytes_toList]
  simp [CID.toByteList, hhash]

/-- **Production `ByteArray` CIDv1 Offset Framing Theorem**:
    `CID.decodeAt` at offset `pfx.size` in `pfx ++ c.toBytes ++ tail` recovers `some (c, pfx.size + 36)`
    for every well-formed CIDv1 `c`. -/
theorem CID.decodeAt_toBytes_append_at (pfx tail : ByteArray) {c : CID} (hwf : c.WellFormed) :
    CID.decodeAt (pfx ++ c.toBytes ++ tail) pfx.size = some (c, pfx.size + 36) := by
  unfold CID.decodeAt
  rw [Varint.sliceToList_eq_take_drop]
  have hdata : (pfx ++ c.toBytes ++ tail).data.toList =
      pfx.data.toList ++ (CID.toByteList c.codec c.hash.data.toList ++ tail.data.toList) := by
    simp [ByteArray.data_append, CID.toBytes_toList]
  have hpfx : pfx.size = pfx.data.toList.length := rfl
  have hhash_len : c.hash.data.toList.length = 32 := hwf
  have hcid_len : (CID.toByteList c.codec c.hash.data.toList).length = 36 := by
    simp [CID.toByteList, hhash_len]
  rw [hdata, hpfx, list_drop_append_exact,
      list_take_append_of_le _ _ 36 (by omega), hcid_len, Nat.sub_self, List.take_zero,
      List.append_nil]
  rw [CID.fromByteList_toByteList c.codec c.hash.data.toList hhash_len]

theorem CID.decodeAt_toBytes_append (tail : ByteArray) {c : CID} (hwf : c.WellFormed) :
    CID.decodeAt (c.toBytes ++ tail) 0 = some (c, 36) := by
  have h := CID.decodeAt_toBytes_append_at ByteArray.empty tail hwf
  have hemp : ByteArray.empty ++ c.toBytes = c.toBytes := by
    apply ByteArray.ext
    simp
  have hsize : ByteArray.empty.size = 0 := rfl
  rw [hemp, hsize, Nat.zero_add] at h
  exact h

/-- **Production `ByteArray` CIDv1 Round-Trip Theorem**: `CID.fromBytes c.toBytes = some c`. -/
theorem CID.fromBytes_toBytes {c : CID} (hwf : c.WellFormed) :
    CID.fromBytes c.toBytes = some c := by
  unfold CID.fromBytes
  have hsize : c.toBytes.size = 36 := CID.toBytes_size hwf
  have hdec := CID.decodeAt_toBytes_append ByteArray.empty hwf
  have happ : c.toBytes ++ ByteArray.empty = c.toBytes := by
    apply ByteArray.ext
    simp
  rw [happ] at hdec
  simp [hsize, hdec]

/-- **Production DAG-CBOR Tag-42 CIDv1 Round-Trip Theorem**:
    `CID.fromTag42Bytes c.toTag42Bytes = some c`. -/
theorem CID.fromTag42Bytes_toTag42Bytes {c : CID} (hwf : c.WellFormed) :
    CID.fromTag42Bytes c.toTag42Bytes = some c := by
  unfold CID.fromTag42Bytes CID.toTag42Bytes
  let pfx := ByteArray.mk #[0x00]
  have hpfx_size : pfx.size = 1 := rfl
  have htot_size : (pfx ++ c.toBytes).size = 37 := by
    have h1 : (pfx ++ c.toBytes).size = (pfx ++ c.toBytes).data.toList.length := rfl
    have h2 : c.toBytes.data.toList.length = 36 := CID.toBytes_size hwf
    rw [h1]
    simp [pfx, ByteArray.data_append, h2]
  have hhead : Varint.sliceToList (pfx ++ c.toBytes) 0 1 = [0x00] := by
    rw [Varint.sliceToList_eq_take_drop]
    simp [pfx, ByteArray.data_append]
  have hdec := CID.decodeAt_toBytes_append_at pfx ByteArray.empty hwf
  have happ : (pfx ++ c.toBytes) ++ ByteArray.empty = pfx ++ c.toBytes := by
    apply ByteArray.ext
    simp
  rw [happ, hpfx_size] at hdec
  change (if (pfx ++ c.toBytes).size != 37 then none
          else match Varint.sliceToList (pfx ++ c.toBytes) 0 1 with
               | [0x00] => (CID.decodeAt (pfx ++ c.toBytes) 1).map (·.1)
               | _ => none) = some c
  simp [htot_size, hhead, hdec]

/-- **Production `ByteArray` CIDv1 Injectivity Theorem**:
    Binary CIDv1 encoding `CID.toBytes` is unconditionally injective. -/
theorem CID.toBytes_injective {c₁ c₂ : CID} (h : c₁.toBytes = c₂.toBytes) : c₁ = c₂ := by
  have hlist : c₁.toBytes.data.toList = c₂.toBytes.data.toList := by rw [h]
  rw [CID.toBytes_toList, CID.toBytes_toList] at hlist
  have ⟨hc, hd⟩ := CID.toByteList_injective hlist
  cases c₁ with
  | mk codec₁ hash₁ =>
    cases c₂ with
    | mk codec₂ hash₂ =>
      simp only at hc hd
      subst hc
      congr 1
      apply ByteArray.ext
      exact Array.ext' hd

/-- Concrete non-vacuity witness for `CID.WellFormed`, `CID.fromBytes_toBytes`, and `CID.fromTag42Bytes_toTag42Bytes`. -/
theorem CID.zero_witness_nonvacuous :
    ∃ (c : CID),
      c.WellFormed ∧
      CID.fromBytes c.toBytes = some c ∧
      CID.fromTag42Bytes c.toTag42Bytes = some c := by
  let c : CID := ⟨.dagCbor, ByteArray.mk (Array.replicate 32 0)⟩
  have hwf : c.WellFormed := by simp [c, CID.WellFormed, ByteArray.size]
  exact ⟨c, hwf, CID.fromBytes_toBytes hwf, CID.fromTag42Bytes_toTag42Bytes hwf⟩

/-! ## 3. Monotonic TID Clock, 13-Char Base32-Sortable Bijection & Lexicographic Order Proofs -/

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

private theorem char_toNat_ofNat_lt128 {n : Nat} (h : n < 128) :
    (Char.ofNat n).toNat = n := by
  have hv : n.isValidChar := Or.inl (by omega)
  simp [Char.ofNat, Char.ofNatAux, Char.toNat, hv]

theorem base32SortDigitChar_toNat {d : Nat} (hd : d < 32) :
    (base32SortDigitChar d).toNat = if d < 6 then 50 + d else 97 + (d - 6) := by
  unfold base32SortDigitChar
  split
  · next hlt =>
    exact char_toNat_ofNat_lt128 (by omega)
  · next hge =>
    have hmod : (d - 6) % 26 = d - 6 := Nat.mod_eq_of_lt (by omega)
    rw [hmod]
    exact char_toNat_ofNat_lt128 (by omega)

theorem base32SortDigitChar_lt128 (d : Nat) :
    (base32SortDigitChar (d % 32)).toNat < 128 := by
  have hd : d % 32 < 32 := Nat.mod_lt _ (by decide)
  rw [base32SortDigitChar_toNat hd]
  split <;> omega

theorem base32SortCharIdx_digit {d : Nat} (hd : d < 32) :
    base32SortCharIdx (base32SortDigitChar d) = some d := by
  unfold base32SortCharIdx
  have htn := base32SortDigitChar_toNat hd
  have hle_iff : ∀ (a b : Char), (a ≤ b) ↔ a.toNat ≤ b.toNat := by
    intro a b
    rw [Char.le_def, UInt32.le_iff_toNat_le]
    rfl
  have h2 : '2'.toNat = 50 := rfl
  have h7 : '7'.toNat = 55 := rfl
  have ha : 'a'.toNat = 97 := rfl
  have hz : 'z'.toNat = 122 := rfl
  by_cases h6 : d < 6
  · have hc : (base32SortDigitChar d).toNat = 50 + d := by simp [htn, h6]
    have hlo : '2' ≤ base32SortDigitChar d := (hle_iff _ _).mpr (by omega)
    have hhi : base32SortDigitChar d ≤ '7' := (hle_iff _ _).mpr (by omega)
    simp [hlo, hhi, hc, h2]
  · have hc : (base32SortDigitChar d).toNat = 97 + (d - 6) := by simp [htn, h6]
    have hnot7 : ¬(base32SortDigitChar d ≤ '7') := by
      rw [hle_iff]; omega
    have hlo : 'a' ≤ base32SortDigitChar d := (hle_iff _ _).mpr (by omega)
    have hhi : base32SortDigitChar d ≤ 'z' := (hle_iff _ _).mpr (by omega)
    simp [hnot7, hlo, hhi, hc, ha]
    omega

theorem base32SortDigitChar_strictMono {d₁ d₂ : Nat} (hlt : d₁ < d₂) (h₂ : d₂ < 32) :
    (base32SortDigitChar d₁).toNat < (base32SortDigitChar d₂).toNat := by
  have h₁ : d₁ < 32 := Nat.lt_trans hlt h₂
  rw [base32SortDigitChar_toNat h₁, base32SortDigitChar_toNat h₂]
  split <;> split <;> omega

theorem base32SortEncodeChars_length :
    ∀ (k n : Nat), (base32SortEncodeChars k n).length = k
  | 0, _ => rfl
  | k + 1, n => by
    simp [base32SortEncodeChars, base32SortEncodeChars_length k]

theorem base32SortDecodeChars_encodeChars :
    ∀ (k acc n : Nat), n < 32 ^ k →
      base32SortDecodeChars acc (base32SortEncodeChars k n) = some (acc * (32 ^ k) + n)
  | 0, acc, n, hn => by
    have hn0 : n = 0 := by simpa using hn
    subst hn0
    simp [base32SortEncodeChars, base32SortDecodeChars]
  | k + 1, acc, n, hn => by
    have hpow : 32 ^ (k + 1) = (32 ^ k) * 32 := Nat.pow_succ _ _
    have hpos : 0 < 32 ^ k := Nat.pow_pos (by decide)
    have hq_lt : n / (32 ^ k) < 32 := by
      rw [hpow] at hn
      exact Nat.div_lt_of_lt_mul (by omega)
    have hq_mod : (n / (32 ^ k)) % 32 = n / (32 ^ k) := Nat.mod_eq_of_lt hq_lt
    have hr_lt : n % (32 ^ k) < 32 ^ k := Nat.mod_lt _ hpos
    simp only [base32SortEncodeChars, hq_mod, base32SortDecodeChars,
               base32SortCharIdx_digit hq_lt]
    rw [base32SortDecodeChars_encodeChars k (acc * 32 + n / (32 ^ k)) (n % (32 ^ k)) hr_lt]
    congr 1
    have hdivmod : (32 ^ k) * (n / (32 ^ k)) + n % (32 ^ k) = n := Nat.div_add_mod n (32 ^ k)
    rw [hpow, Nat.add_mul]
    have hmul1 : acc * 32 * 32 ^ k = acc * (32 ^ k * 32) := by
      rw [Nat.mul_assoc, Nat.mul_comm 32 (32 ^ k)]
    have hmul2 : n / 32 ^ k * 32 ^ k = 32 ^ k * (n / 32 ^ k) := Nat.mul_comm _ _
    rw [hmul1, hmul2, Nat.add_assoc, hdivmod]

/-- **TID 13-Character String Length Invariant**: Every encoded TID is exactly 13 characters. -/
theorem encodeTidNat_length (v : Nat) : (encodeTidNat v).length = 13 := by
  unfold encodeTidNat base32SortEncodeU64
  rw [String.length_ofList, base32SortEncodeChars_length]

/-- **TID String Round-Trip Bijection (`decodeTidNat_encodeTidNat`)**:
    For every valid 63-bit TID integer `v < 2^63`, encoding to a 13-character Base32-sortable
    string and decoding recovers `some v` without loss. -/
theorem decodeTidNat_encodeTidNat {v : Nat} (hv : v < 2 ^ 63) :
    decodeTidNat (encodeTidNat v) = some v := by
  have hshift : (1 <<< 63 : Nat) = 2 ^ 63 := by decide
  have hv_mod : v % (1 <<< 63) = v := by rw [hshift]; exact Nat.mod_eq_of_lt hv
  have hv_u64 : (UInt64.ofNat v).toNat = v := by
    simp [Nat.mod_eq_of_lt (by omega : v < 2 ^ 64)]
  have hv_32 : v < 32 ^ 13 := by omega
  unfold decodeTidNat encodeTidNat base32SortDecodeU64 base32SortEncodeU64
  rw [hv_mod, hv_u64, String.toList_ofList]
  have hlen : (base32SortEncodeChars 13 v).length = 13 := base32SortEncodeChars_length 13 v
  have hdec := base32SortDecodeChars_encodeChars 13 0 v hv_32
  rw [Nat.zero_mul, Nat.zero_add] at hdec
  simp [hlen, hdec, hv_u64]
  omega

/-- **TID String Injectivity (`encodeTidNat_injective`)**:
    Distinct 63-bit TID integers map to distinct 13-character TID strings. -/
theorem encodeTidNat_injective {v₁ v₂ : Nat} (h₁ : v₁ < 2 ^ 63) (h₂ : v₂ < 2 ^ 63)
    (heq : encodeTidNat v₁ = encodeTidNat v₂) : v₁ = v₂ := by
  have hd₁ := decodeTidNat_encodeTidNat h₁
  have hd₂ := decodeTidNat_encodeTidNat h₂
  rw [heq] at hd₁
  rw [hd₁] at hd₂
  injection hd₂

/-- **TID Syntax Validity (`isValidTid_encodeTidNat`)**:
    Every encoded 63-bit TID passes `isValidTid`. -/
theorem isValidTid_encodeTidNat {v : Nat} (hv : v < 2 ^ 63) :
    isValidTid (encodeTidNat v) = true := by
  unfold isValidTid
  rw [encodeTidNat_length, decodeTidNat_encodeTidNat hv]
  rfl

private theorem utf8EncodeChar_ascii {c : Char} (hc : c.toNat < 128) :
    String.utf8EncodeChar c = [UInt8.ofNat c.toNat] := by
  have hle : c.val.toNat ≤ 127 := by
    change c.toNat ≤ 127
    omega
  unfold String.utf8EncodeChar
  dsimp only
  simp only [hle, ↓reduceIte]
  rfl

private theorem utf8Encode_encodeChars_lex :
    ∀ (k n₁ n₂ : Nat), n₁ < n₂ → n₂ < 32 ^ k →
      List.Lex (fun a b : UInt8 => a < b)
        (List.flatMap String.utf8EncodeChar (base32SortEncodeChars k n₁))
        (List.flatMap String.utf8EncodeChar (base32SortEncodeChars k n₂))
  | 0, n₁, n₂, hlt, hn₂ => by
    have : n₂ = 0 := by simpa using hn₂
    omega
  | k + 1, n₁, n₂, hlt, hn₂ => by
    have hpow : 32 ^ (k + 1) = (32 ^ k) * 32 := Nat.pow_succ _ _
    have hpos : 0 < 32 ^ k := Nat.pow_pos (by decide)
    have hn₁ : n₁ < 32 ^ (k + 1) := Nat.lt_trans hlt hn₂
    have hq₁_lt : n₁ / (32 ^ k) < 32 := by
      rw [hpow] at hn₁; exact Nat.div_lt_of_lt_mul (by omega)
    have hq₂_lt : n₂ / (32 ^ k) < 32 := by
      rw [hpow] at hn₂; exact Nat.div_lt_of_lt_mul (by omega)
    have hq₁_mod : (n₁ / (32 ^ k)) % 32 = n₁ / (32 ^ k) := Nat.mod_eq_of_lt hq₁_lt
    have hq₂_mod : (n₂ / (32 ^ k)) % 32 = n₂ / (32 ^ k) := Nat.mod_eq_of_lt hq₂_lt
    have hc₁_ascii : (base32SortDigitChar (n₁ / (32 ^ k))).toNat < 128 := by
      have := base32SortDigitChar_lt128 (n₁ / (32 ^ k))
      rwa [hq₁_mod] at this
    have hc₂_ascii : (base32SortDigitChar (n₂ / (32 ^ k))).toNat < 128 := by
      have := base32SortDigitChar_lt128 (n₂ / (32 ^ k))
      rwa [hq₂_mod] at this
    simp only [base32SortEncodeChars, hq₁_mod, hq₂_mod, List.flatMap_cons,
               utf8EncodeChar_ascii hc₁_ascii, utf8EncodeChar_ascii hc₂_ascii, List.singleton_append]
    have hq_le : n₁ / (32 ^ k) ≤ n₂ / (32 ^ k) := Nat.div_le_div_right (Nat.le_of_lt hlt)
    by_cases hq_eq : n₁ / (32 ^ k) = n₂ / (32 ^ k)
    · have hdm₁ := Nat.div_add_mod n₁ (32 ^ k)
      have hdm₂ := Nat.div_add_mod n₂ (32 ^ k)
      rw [hq_eq] at hdm₁ ⊢
      apply List.Lex.cons
      have hr_lt : n₁ % (32 ^ k) < n₂ % (32 ^ k) := by omega
      have hr₂_bound : n₂ % (32 ^ k) < 32 ^ k := Nat.mod_lt _ hpos
      exact utf8Encode_encodeChars_lex k (n₁ % (32 ^ k)) (n₂ % (32 ^ k)) hr_lt hr₂_bound
    · have hq_strict : n₁ / (32 ^ k) < n₂ / (32 ^ k) := by omega
      apply List.Lex.rel
      have hchar_lt := base32SortDigitChar_strictMono hq_strict hq₂_lt
      rw [UInt8.lt_iff_toNat_lt,
          uint8_ofNat_toNat_lt (by omega),
          uint8_ofNat_toNat_lt (by omega)]
      exact hchar_lt

/-- **TID String Lexicographic Monotonicity (`encodeTidNat_strictMono`)**:
    Base32-sortable TID encoding is strictly order-preserving under Lean's UTF-8 `String` `<`
    order (`v₁ < v₂ < 2^63 → encodeTidNat v₁ < encodeTidNat v₂`), guaranteeing that monotonic
    `TidClock` steps emit strictly ascending MST record keys and commit revision strings. -/
theorem encodeTidNat_strictMono {v₁ v₂ : Nat} (hlt : v₁ < v₂) (h₂ : v₂ < 2 ^ 63) :
    encodeTidNat v₁ < encodeTidNat v₂ := by
  have h₁ : v₁ < 2 ^ 63 := Nat.lt_trans hlt h₂
  have hshift : (1 <<< 63 : Nat) = 2 ^ 63 := by decide
  have hm₁ : v₁ % (1 <<< 63) = v₁ := by rw [hshift]; exact Nat.mod_eq_of_lt h₁
  have hm₂ : v₂ % (1 <<< 63) = v₂ := by rw [hshift]; exact Nat.mod_eq_of_lt h₂
  have hu₁ : (UInt64.ofNat v₁).toNat = v₁ := by
    simp [Nat.mod_eq_of_lt (by omega : v₁ < 2 ^ 64)]
  have hu₂ : (UInt64.ofNat v₂).toNat = v₂ := by
    simp [Nat.mod_eq_of_lt (by omega : v₂ < 2 ^ 64)]
  unfold encodeTidNat base32SortEncodeU64
  rw [hm₁, hm₂, hu₁, hu₂]
  exact utf8Encode_encodeChars_lex 13 v₁ v₂ hlt (by omega)

/-- Consecutive `TidClock.nextTid` calls emit strictly lexicographically increasing TID strings. -/
theorem TidClock.nextTid_strictMono (clk : TidClock) (t₁ t₂ : Nat)
    (hbound : ((clk.step t₁).2.step t₂).1 < 2 ^ 63) :
    (clk.nextTid t₁).1 < ((clk.nextTid t₁).2.nextTid t₂).1 := by
  unfold TidClock.nextTid
  dsimp only
  exact encodeTidNat_strictMono (TidClock.two_steps_lt clk t₁ t₂) hbound

/-! ## 4. Complete ECDSA Low-S Group-Negation Normalization & Curve Non-Vacuity Proofs -/

/-- ATProto Low-S normalization maps every valid non-zero ECDSA `s ∈ [1, n - 1]` into `[1, n / 2]`. -/
theorem EC.normalizeLowS_isLowS {n s : Nat} (hs_lo : 1 ≤ s) (hs_hi : s < n) :
    isLowS n (normalizeLowS n s) = true := by
  unfold normalizeLowS isLowS
  split
  · simp only [Bool.and_eq_true, decide_eq_true_eq]
    omega
  · simp only [Bool.and_eq_true, decide_eq_true_eq]
    omega

/-- Low-S normalization is unconditionally idempotent. -/
theorem EC.normalizeLowS_idem (n s : Nat) :
    normalizeLowS n (normalizeLowS n s) = normalizeLowS n s := by
  unfold normalizeLowS
  split
  · next hgt =>
    have hnot : ¬(n - s > n / 2) := by omega
    simp [hnot]
  · next _hle =>
    simp

/-- **ECDSA Group-Negation Preservation (`EC.normalizeLowS_eq_or_neg`)**:
    `normalizeLowS n s` never fabricates an unrelated scalar: it equals either `s` itself or
    its modulo-`n` additive inverse `n - s` (`normalizeLowS n s + s = n`), preserving ECDSA
    verification validity `(r, ±s mod n)` while enforcing `s' ≤ n / 2`. -/
theorem EC.normalizeLowS_eq_or_neg {n s : Nat} (hs_le : s ≤ n) :
    normalizeLowS n s = s ∨ normalizeLowS n s + s = n := by
  unfold normalizeLowS
  split
  · right; omega
  · left; rfl

/-- Already-canonical Low-S signatures are fixed points of `normalizeLowS`. -/
theorem EC.normalizeLowS_of_isLowS {n s : Nat} (hlow : isLowS n s = true) :
    normalizeLowS n s = s := by
  unfold isLowS at hlow
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hlow
  unfold normalizeLowS
  have hnot : ¬(s > n / 2) := by omega
  simp [hnot]

/-- Malleable High-S signatures (`n / 2 < s < n`) are rejected by `isLowS` and reflected to `n - s`. -/
theorem EC.normalizeLowS_of_highS {n s : Nat} (hs_hi : s < n) (hhigh : n / 2 < s) :
    isLowS n s = false ∧ normalizeLowS n s = n - s ∧ isLowS n (normalizeLowS n s) = true := by
  refine ⟨?_, ?_, EC.normalizeLowS_isLowS (by omega) hs_hi⟩
  · unfold isLowS
    simp only [Bool.and_eq_false_imp, decide_eq_true_eq, decide_eq_false_iff_not]
    omega
  · unfold normalizeLowS
    simp [hhigh]

/-- **Unique Canonical Representative Theorem (`EC.normalizeLowS_unique`)**:
    For any odd group order `n` (such as prime-order `secp256k1` and `NIST P-256`) and valid
    `s ∈ [1, n - 1]`, `normalizeLowS n s` is the **unique** integer `s'` satisfying
    `isLowS n s' = true` and `(s' = s ∨ s' + s = n)`. -/
theorem EC.normalizeLowS_unique {n s s' : Nat}
    (hodd : n % 2 = 1) (hs_lo : 1 ≤ s) (hs_hi : s < n) :
    (isLowS n s' = true ∧ (s' = s ∨ s' + s = n)) ↔ s' = normalizeLowS n s := by
  constructor
  · rintro ⟨hlow', hrep⟩
    unfold isLowS at hlow'
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hlow'
    unfold normalizeLowS
    rcases hrep with rfl | hneg
    · have hnot : ¬(s' > n / 2) := by omega
      simp [hnot]
    · have hgt : s > n / 2 := by omega
      simp [hgt]
      omega
  · rintro rfl
    exact ⟨EC.normalizeLowS_isLowS hs_lo hs_hi, EC.normalizeLowS_eq_or_neg (Nat.le_of_lt hs_hi)⟩

/-- Concrete non-vacuity witness on ATProto's `secp256k1` and `NIST P-256` curve group orders. -/
theorem EC.atproto_curves_lowS_nonvacuous :
    Curve.secp256k1.params.n % 2 = 1 ∧
    2 < Curve.secp256k1.params.n ∧
    isLowS Curve.secp256k1.params.n (Curve.secp256k1.params.n - 1) = false ∧
    normalizeLowS Curve.secp256k1.params.n (Curve.secp256k1.params.n - 1) = 1 ∧
    Curve.p256.params.n % 2 = 1 ∧
    2 < Curve.p256.params.n ∧
    isLowS Curve.p256.params.n (Curve.p256.params.n - 1) = false ∧
    normalizeLowS Curve.p256.params.n (Curve.p256.params.n - 1) = 1 := by
  decide

end LeanPDS.Proofs
