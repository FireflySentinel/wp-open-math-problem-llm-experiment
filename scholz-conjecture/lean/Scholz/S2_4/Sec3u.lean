module

public import Scholz.S2_4.Sec3t

@[expose] public section

/-!
# 窗口门的物理次序与位模式的秩一

π i k = 窗口门 wg i k 在 20 个窗口门中按链序的秩。
* π 在 range 20 上单射，π p < π q ⇔ wg p < wg q；
* |π p − π q| ≥ 2 时有第三个窗口门在它们之间（链序）；
* 于是对 s（第 p、q 位为 0）：paths(s + 2^p + 2^q) · paths(s) = paths(s + 2^p) · paths(s + 2^q)。
-/

namespace Scholz.Setting

open Finset Chain

variable (P : Setting)

open Classical in
/-- 窗口门的物理秩。 -/
noncomputable def piw (i k : ℕ) : ℕ := ((Finset.range 20).filter (fun k' => P.wg i k' < P.wg i k)).card

section W

variable {i : ℕ} (hw : P.Win i)
include hw

lemma wg_inj' {k k' : ℕ} (hk : k < 20) (hk' : k' < 20) (h : P.wg i k = P.wg i k') : k = k' :=
  P.wg_inj (j := 20) (by have := hw.lt; omega) hk hk' h

lemma wg_Rem {k : ℕ} (hk : k < 20) : P.wg i k ∈ P.Rem := (hw.cl k hk).1

lemma piw_lt {p q : ℕ} (hp : p < 20) (hq : q < 20) (h : P.wg i p < P.wg i q) :
    P.piw i p < P.piw i q := by
  classical
  unfold piw
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · refine ⟨p, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_range]; exact ⟨hp, h⟩
    · simp
  · intro k hk; simp only [Finset.mem_filter] at hk ⊢; exact ⟨hk.1, lt_trans hk.2 h⟩

lemma piw_inj : Set.InjOn (P.piw i) (Finset.range 20) := by
  intro p hp q hq he
  simp only [Finset.coe_range, Set.mem_Iio] at hp hq
  by_contra hne
  have hne' : P.wg i p ≠ P.wg i q := fun h => hne (P.wg_inj' hw hp hq h)
  rcases lt_or_gt_of_ne hne' with h | h
  · have := P.piw_lt hw hp hq h; omega
  · have := P.piw_lt hw hq hp h; omega

/-- 分离的两位之间有第三个窗口门。 -/
lemma between {p q : ℕ} (hp : p < 20) (hq : q < 20) (hsep : P.piw i p + 2 ≤ P.piw i q) :
    ∃ k, k < 20 ∧ P.wg i p < P.wg i k ∧ P.wg i k < P.wg i q := by
  classical
  have hpq : P.wg i p < P.wg i q := by
    by_contra hc; rw [not_lt] at hc
    rcases lt_or_eq_of_le hc with h | h
    · have := P.piw_lt hw hq hp h; omega
    · have := P.wg_inj' hw hq hp h; subst this; omega
  set A := (Finset.range 20).filter (fun k' => P.wg i k' < P.wg i q)
  set B := (Finset.range 20).filter (fun k' => P.wg i k' ≤ P.wg i p)
  have hBA : B ⊆ A := by
    intro k hk; simp only [B, A, Finset.mem_filter] at hk ⊢; exact ⟨hk.1, lt_of_le_of_lt hk.2 hpq⟩
  have hB : B = insert p ((Finset.range 20).filter (fun k' => P.wg i k' < P.wg i p)) := by
    ext k; simp only [B, Finset.mem_filter, Finset.mem_insert, Finset.mem_range]
    constructor
    · rintro ⟨hk, hle⟩
      rcases lt_or_eq_of_le hle with h | h
      · exact Or.inr ⟨hk, h⟩
      · exact Or.inl (P.wg_inj' hw hk hp h)
    · rintro (rfl | ⟨hk, h⟩)
      · exact ⟨hp, le_rfl⟩
      · exact ⟨hk, h.le⟩
  have hBc : B.card = P.piw i p + 1 := by
    rw [hB, Finset.card_insert_of_notMem (by simp)]; rfl
  have hAc : A.card = P.piw i q := rfl
  have : (A \ B).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]; intro h
    have := Finset.card_sdiff_add_card_eq_card hBA
    rw [h, Finset.card_empty] at this; omega
  obtain ⟨k, hk⟩ := this
  simp only [A, B, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_range, not_and, not_le] at hk
  exact ⟨k, hk.1.1, hk.2 hk.1.1, hk.1.2⟩

lemma bitsF_add_two_pow {s p : ℕ} (hp : s.testBit p = false) :
    bitsF (s + 2 ^ p) = insert p (bitsF s) := by
  have hpb : p ∉ bitsF s := by rw [mem_bitsF]; simp [hp]
  have e : s + 2 ^ p = ∑ k ∈ insert p (bitsF s), 2 ^ k := by
    rw [Finset.sum_insert hpb]; unfold bitsF; rw [Finset.sum_toFinset_bitIndices_two_pow]; ring
  rw [e]; unfold bitsF; rw [Finset.toFinset_bitIndices_sum_two_pow]

lemma testBit_add_two_pow {s p q : ℕ} (hpq : p ≠ q) (hp : s.testBit p = false) :
    (s + 2 ^ p).testBit q = s.testBit q := by
  have h := P.bitsF_add_two_pow hw hp
  have : q ∈ bitsF (s + 2 ^ p) ↔ q ∈ bitsF s := by rw [h, Finset.mem_insert]; tauto
  rw [mem_bitsF, mem_bitsF] at this
  cases h1 : (s + 2 ^ p).testBit q <;> cases h2 : s.testBit q <;> simp_all

lemma Jset_add {s p : ℕ} (hp : s.testBit p = false) :
    P.Jset i (s + 2 ^ p) = insert (P.wg i p) (P.Jset i s) := by
  unfold Jset; rw [P.bitsF_add_two_pow hw hp, Finset.image_insert]

lemma Jset_Rem {s : ℕ} (hs : s < 2 ^ 20) : ∀ t ∈ P.Jset i s, t ∈ P.Rem := by
  intro t ht
  unfold Jset at ht; rw [Finset.mem_image] at ht
  obtain ⟨k, hk, rfl⟩ := ht
  exact P.wg_Rem hw (lt_of_mem_bitsF hs hk)

lemma wg_notin_Jset {s p : ℕ} (hs : s < 2 ^ 20) (hp : p < 20) (hpb : s.testBit p = false) :
    P.wg i p ∉ P.Jset i s := by
  intro h
  unfold Jset at h; rw [Finset.mem_image] at h
  obtain ⟨k, hk, he⟩ := h
  have := P.wg_inj' hw (lt_of_mem_bitsF hs hk) hp he
  subst this
  rw [mem_bitsF] at hk; rw [hk] at hpb; exact absurd hpb (by simp)

/-- 位模式的秩一。 -/
theorem paths_rank_one {p q s : ℕ} (hp : p < 20) (hq : q < 20)
    (hsep : 2 ≤ Int.natAbs ((P.piw i p : ℤ) - P.piw i q)) (hs : s + 2 ^ p + 2 ^ q < 2 ^ 20)
    (hpb : s.testBit p = false) (hqb : s.testBit q = false) (hpq : p ≠ q) :
    P.paths i (s + 2 ^ p + 2 ^ q) * P.paths i s = P.paths i (s + 2 ^ p) * P.paths i (s + 2 ^ q) := by
  classical
  have hs0 : s < 2 ^ 20 :=
    lt_of_le_of_lt (Nat.le_add_right _ _) (lt_of_le_of_lt (Nat.le_add_right _ _) hs)
  have hq' : (s + 2 ^ p).testBit q = false := by rw [P.testBit_add_two_pow hw hpq hpb]; exact hqb
  rw [show s + 2 ^ p + 2 ^ q = (s + 2 ^ p) + 2 ^ q from rfl]
  unfold paths
  rw [P.Jset_add hw hq', P.Jset_add hw hpb, P.Jset_add hw hqb]
  -- 取中间的窗口门 g
  have key : ∀ a b : ℕ, a < 20 → b < 20 → P.piw i a + 2 ≤ P.piw i b →
      ∀ T : Finset ℕ, (∀ t ∈ T, t ∈ P.Rem) →
        P.C.Prod (P.C.Fset 10) (P.xI i) P.C.N (insert (P.wg i a) (insert (P.wg i b) T)) *
            P.C.Prod (P.C.Fset 10) (P.xI i) P.C.N T =
          P.C.Prod (P.C.Fset 10) (P.xI i) P.C.N (insert (P.wg i a) T) *
            P.C.Prod (P.C.Fset 10) (P.xI i) P.C.N (insert (P.wg i b) T) := by
    intro a b ha hb hab T hT
    obtain ⟨k, hk, h1, h2⟩ := P.between hw ha hb hab
    have hg := hw.cl k hk
    have hIF := P.Iset_sub i (by have := hw.lt; omega)
    have hgI : P.wg i k ∉ P.Iset i := by
      intro h; unfold Iset at h; rw [Finset.mem_image] at h
      obtain ⟨m, hm, he⟩ := h
      rw [Finset.mem_range] at hm
      unfold wg at he
      have := P.gate_inj (by have := hw.lt; omega) (by have := hw.lt; omega) he
      omega
    have hIl : ∀ t ∈ P.Iset i, P.C.l 10 t ≤ P.C.l 10 (P.wg i k) := by
      intro t ht
      have hsub : P.Iset i ⊆ P.Iset (i + k + 1) := by
        intro x hx; unfold Iset at hx ⊢; rw [Finset.mem_image] at hx ⊢
        obtain ⟨m, hm, rfl⟩ := hx; exact ⟨m, by rw [Finset.mem_range] at hm ⊢; omega, rfl⟩
      exact P.l_le_of_mem (by have := hw.lt; omega) (hsub ht)
    -- 把 a 放在下方、b 放在上方
    have := P.rank_one hg hIF hgI hIl T hT (P.wg_Rem hw hb) (P.wg_Rem hw ha) h2 h1
    unfold xI
    rw [Finset.insert_comm]
    linarith [this]
  rcases Int.natAbs_eq ((P.piw i p : ℤ) - P.piw i q) with h | h
  · -- π p ≥ π q + 2
    have hqp : P.piw i q + 2 ≤ P.piw i p := by omega
    have := key q p hq hp hqp (P.Jset i s) (P.Jset_Rem hw hs0)
    rw [this]; ring
  · have hpq' : P.piw i p + 2 ≤ P.piw i q := by omega
    have := key p q hp hq hpq' (P.Jset i s) (P.Jset_Rem hw hs0)
    rw [Finset.insert_comm (P.wg i q) (P.wg i p), this]

end W

end Scholz.Setting
