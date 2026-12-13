module

public import Mathlib
public import Scholz.S9_12.Input

@[expose] public section

/-!
# 第 9–11 节的衔接（一）：坏列与第 11 节开头的删除

* 由 `Input912` 得第 10.1 节的输入 `Sec10Data`，于是 `|Bad1| < q^{3.91}`；
* `|Bad2| ≤ (2^{20} + 2^{29}) q^3`；
* 删去坏列、`dp > λ/1000` 的列、空档中的对后，剩下的对 `Pr` 至少 `q^7/2` 个。
-/

open Finset

namespace Scholz.S9_12

namespace Input912

noncomputable section

open Classical

variable {κ Bnd ι Node Ω RL CL Slot Head : Type*} [DecidableEq κ] [Fintype Bnd] [DecidableEq ι]
  [Fintype RL] [Fintype CL] (I : Input912 κ Bnd ι Node Ω RL CL Slot Head)

lemma pfin_good {e : ℕ × ℕ} (he : e ∈ I.D9.Pfin) : Good9 I.D9 e := by
  obtain ⟨hCH, -, -, -, hc, h0, hi0, hx, hp⟩ := I.D9.Pfin_mem he
  exact ⟨I.D9.Pfin_H he, h0, hi0, hx, hp, hc⟩

/-- 第 10.1 节的输入。 -/
def toSec10 : Sec10Data Bnd where
  P := I.D9.Pfin
  incP := I.D9.inc
  hinc_mem := fun e he => (I.D9.inc_spec (I.D9.Pfin_H he)).1
  hinc_inj := fun e he e' he' h => I.D9.inc_injOn (I.D9.Pfin_C he) (I.D9.Pfin_C he') h
  rowL := I.D9.rowL
  colL := I.D9.colL
  horient := fun e he => I.D9.orient he
  hP := I.D9.card_Pfin
  hcolDeg := I.D9.colDeg
  fe := I.fe
  colOfB := I.colOfB
  hfe := fun e he => (I.hcentral e (I.pfin_good he)).1
  hBnd := I.hBnd
  i0 := I.D9.i0
  hrow := fun e he => by
    have h1 := I.hrowLow e (I.D9.Pfin_H he)
    have h2 := (I.pfin_good he).2.2.1
    omega
  hcolHigh := fun e he => I.hcolHigh e (I.D9.Pfin_H he)
  Img := I.Img
  hImgFin := I.hImgFin
  hImg := I.hImg
  Qv := I.Qv
  hQ1 := I.hQ1
  hQz := I.hQz
  hcentral := fun e he => (I.hcentral e (I.pfin_good he)).2
  Bad := I.Bad1
  Nv := I.Nv
  hBadHigh := I.hBad1High
  hN1 := I.hN1
  hN2 := I.hN2
  hNz := I.hNz
  hNimg := I.hNimg

lemma card_Bad1 : (I.Bad1.card : ℝ) < (Tq q) ^ 391000 := I.toSec10.card_bad

lemma card_Bad2 : (I.Bad2.card : ℝ) ≤ (2 ^ 20 + 2 ^ 29) * (q : ℝ) ^ 3 := by
  set A := I.Bad2.filter fun i => ∃ t ∈ I.Exc, I.colOfSlot t = i with hA
  set B := I.Bad2.filter fun i => ¬ ∃ t ∈ I.Exc, I.colOfSlot t = i with hB
  have hsplit : I.Bad2 ⊆ A ∪ B := by
    intro i hi
    by_cases h : ∃ t ∈ I.Exc, I.colOfSlot t = i
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hi, h⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hi, h⟩)
  have hAc := card_exc_cols I.Exc I.colOfSlot A (fun i hi => (Finset.mem_filter.mp hi).2)
  have hBc := card_near_heads I.Sl I.colOfSlot I.hs I.Xh I.ht I.δ I.hsep B (fun i hi => by
    have hi' := Finset.mem_filter.mp hi
    rcases I.hBad2 i hi'.1 with h | h
    · exact absurd h hi'.2
    · exact h)
  have h1 := (Finset.card_le_card hsplit).trans (Finset.card_union_le A B)
  have h2 : (I.Bad2.card : ℝ) ≤ A.card + B.card := by exact_mod_cast h1
  have h3 : (A.card : ℝ) ≤ I.Exc.card := by exact_mod_cast hAc
  have h4 : (B.card : ℝ) ≤ I.Xh.card := by exact_mod_cast hBc
  have := I.hExc
  have := I.hXh
  nlinarith

/-- 第 11 节开头删除后剩下的对。 -/
def Pr : Finset (ℕ × ℕ) := I.D9.Pfin.filter fun e => e.2 ∉ I.Bad1 ∧ e.2 ∉ I.Bad2 ∧
  e.1 ∉ I.GapRows e.2 ∧ (I.dp e.2 : ℝ) ≤ lam q / 1000

lemma Pr_sub : I.Pr ⊆ I.D9.Pfin := Finset.filter_subset _ _

lemma Pr_dom {e : ℕ × ℕ} (he : e ∈ I.Pr) : Dom9 I.D9 I.Bad1 I.Bad2 I.GapRows I.dp e := by
  have he' := Finset.mem_filter.mp he
  exact ⟨I.pfin_good he'.1, he'.2.1, he'.2.2.1, he'.2.2.2.1, he'.2.2.2.2⟩

/-- 若干列中的对至多为列数乘 `(q+1)q²`。 -/
lemma card_in_cols (S : Finset ℕ) :
    ((I.D9.Pfin.filter fun e => e.2 ∈ S).card : ℝ) ≤ S.card * (2 * (q : ℝ) ^ 3) := by
  have hsub : (I.D9.Pfin.filter fun e => e.2 ∈ S) ⊆ S.biUnion fun i => I.D9.Pfin.filter fun e => e.2 = i := by
    intro e he
    have he' := Finset.mem_filter.mp he
    exact Finset.mem_biUnion.mpr ⟨e.2, he'.2, Finset.mem_filter.mpr ⟨he'.1, rfl⟩⟩
  have h1 := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  have h2 : ∑ i ∈ S, (I.D9.Pfin.filter fun e => e.2 = i).card ≤ S.card * ((q + 1) * q ^ 2) := by
    calc _ ≤ ∑ i ∈ S, (q + 1) * q ^ 2 := Finset.sum_le_sum (fun i _ => I.D9.colDeg i)
      _ = _ := by rw [Finset.sum_const, smul_eq_mul]
  have h3 : ((q + 1) * q ^ 2 : ℕ) ≤ (2 * (q : ℝ) ^ 3) := by
    have : (1 : ℝ) ≤ q := by have := q_prime.one_lt; exact_mod_cast this.le
    push_cast; nlinarith
  calc ((I.D9.Pfin.filter fun e => e.2 ∈ S).card : ℝ) ≤ S.card * (((q + 1) * q ^ 2 : ℕ) : ℝ) := by
        exact_mod_cast h1.trans h2
    _ ≤ S.card * (2 * (q : ℝ) ^ 3) := mul_le_mul_of_nonneg_left h3 (by positivity)

set_option maxHeartbeats 4000000 in
/-- 第 11 节开头：剩下的对至少 `q^7/2` 个。 -/
theorem card_Pr : (q : ℝ) ^ 7 / 2 ≤ I.Pr.card := by
  set cols := I.D9.H.image Prod.snd with hcols
  set BigD := cols.filter fun i => lam q / 1000 < (I.dp i : ℝ) with hBigD
  -- 覆盖
  have hcov : I.D9.Pfin ⊆ I.Pr ∪ (I.D9.Pfin.filter fun e => e.2 ∈ I.Bad1) ∪
      (I.D9.Pfin.filter fun e => e.2 ∈ I.Bad2) ∪ (I.D9.Pfin.filter fun e => e.2 ∈ BigD) ∪
      (cols.biUnion fun i => (I.GapRows i) ×ˢ {i}) := by
    intro e he
    have hcol : e.2 ∈ cols := Finset.mem_image_of_mem _ (I.D9.Pfin_H he)
    simp only [Finset.mem_union, Finset.mem_filter]
    by_cases h1 : e.2 ∈ I.Bad1
    · left; left; left; right; exact ⟨he, h1⟩
    by_cases h2 : e.2 ∈ I.Bad2
    · left; left; right; exact ⟨he, h2⟩
    by_cases h3 : lam q / 1000 < (I.dp e.2 : ℝ)
    · left; right; exact ⟨he, Finset.mem_filter.mpr ⟨hcol, h3⟩⟩
    by_cases h4 : e.1 ∈ I.GapRows e.2
    · right
      refine Finset.mem_biUnion.mpr ⟨e.2, hcol, ?_⟩
      exact Finset.mem_product.mpr ⟨h4, Finset.mem_singleton.mpr rfl⟩
    left; left; left; left
    exact Finset.mem_filter.mpr ⟨he, h1, h2, h4, not_lt.mp h3⟩
  have hc1 := Finset.card_le_card hcov
  have u1 := Finset.card_union_le (I.Pr ∪ (I.D9.Pfin.filter fun e => e.2 ∈ I.Bad1) ∪
      (I.D9.Pfin.filter fun e => e.2 ∈ I.Bad2) ∪ (I.D9.Pfin.filter fun e => e.2 ∈ BigD))
      (cols.biUnion fun i => (I.GapRows i) ×ˢ {i})
  have u2 := Finset.card_union_le (I.Pr ∪ (I.D9.Pfin.filter fun e => e.2 ∈ I.Bad1) ∪
      (I.D9.Pfin.filter fun e => e.2 ∈ I.Bad2)) (I.D9.Pfin.filter fun e => e.2 ∈ BigD)
  have u3 := Finset.card_union_le (I.Pr ∪ (I.D9.Pfin.filter fun e => e.2 ∈ I.Bad1))
      (I.D9.Pfin.filter fun e => e.2 ∈ I.Bad2)
  have u4 := Finset.card_union_le I.Pr (I.D9.Pfin.filter fun e => e.2 ∈ I.Bad1)
  have hsum : (I.D9.Pfin.card : ℝ) ≤ I.Pr.card + (I.D9.Pfin.filter fun e => e.2 ∈ I.Bad1).card +
      (I.D9.Pfin.filter fun e => e.2 ∈ I.Bad2).card + (I.D9.Pfin.filter fun e => e.2 ∈ BigD).card +
      (cols.biUnion fun i => (I.GapRows i) ×ˢ {i}).card := by
    have : I.D9.Pfin.card ≤ I.Pr.card + (I.D9.Pfin.filter fun e => e.2 ∈ I.Bad1).card +
        (I.D9.Pfin.filter fun e => e.2 ∈ I.Bad2).card + (I.D9.Pfin.filter fun e => e.2 ∈ BigD).card +
        (cols.biUnion fun i => (I.GapRows i) ×ˢ {i}).card := by omega
    exact_mod_cast this
  -- 各项
  have e1 := I.card_in_cols I.Bad1
  have e2 := I.card_in_cols I.Bad2
  have e3 := I.card_in_cols BigD
  have hBigD : (BigD.card : ℝ) * (lam q / 1000) ≤ 2 ^ 300 * K := by
    have h1 : (BigD.card : ℝ) * (lam q / 1000) ≤ ∑ i ∈ BigD, (I.dp i : ℝ) := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_le_sum (fun i hi => (Finset.mem_filter.mp hi).2.le)
    have h2 : ∑ i ∈ BigD, (I.dp i : ℝ) ≤ ∑ i ∈ cols, (I.dp i : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => by positivity)
    have h3 : ∑ i ∈ cols, (I.dp i : ℝ) ≤ 2 ^ 300 * K := by
      have := I.hdp; exact_mod_cast this
    linarith
  have e4 : ((cols.biUnion fun i => (I.GapRows i) ×ˢ {i}).card : ℝ) ≤ 2 * (2 ^ 300 * K) := by
    have h1 := Finset.card_biUnion_le (s := cols) (t := fun i => (I.GapRows i) ×ˢ {i})
    have h2 : ∑ i ∈ cols, ((I.GapRows i) ×ˢ ({i} : Finset ℕ)).card ≤ ∑ i ∈ cols, 2 * I.dp i := by
      apply Finset.sum_le_sum; intro i _
      rw [Finset.card_product, Finset.card_singleton, mul_one]; exact I.hGap i
    have h3 : ∑ i ∈ cols, 2 * I.dp i ≤ 2 * (2 ^ 300 * K) := by
      rw [← Finset.mul_sum]; exact Nat.mul_le_mul_left 2 I.hdp
    have := h1.trans (h2.trans h3)
    exact_mod_cast this
  -- 数值
  have hP := I.D9.card_Pfin
  have hb1 := I.card_Bad1
  have hb2 := I.card_Bad2
  have hL := lam_huge
  have hT1 := one_le_Tq H30_q
  have hTZ := Tq_big H30_q
  have hq3 : (q : ℝ) ^ 3 = (Tq q) ^ 300000 := by rw [← Tq_pow H30_q, ← pow_mul]
  have hq7 : (q : ℝ) ^ 7 = (Tq q) ^ 700000 := by rw [← Tq_pow H30_q, ← pow_mul]
  have hK : (K : ℝ) ≤ 3 * (Tq q) ^ 400000 := by
    have := K_lt
    have h : (K : ℝ) ≤ 3 * (q : ℝ) ^ 4 := by exact_mod_cast this.le
    rwa [← Tq_pow H30_q, ← pow_mul] at h
  rw [hq3] at e1 e2 e3 hb2
  rw [hq7] at hP ⊢
  set T := Tq q
  have hZL : (2 : ℝ) ^ 300 * 2 ^ 16 ≤ lam q := by
    rw [← pow_add]; exact (two_pow_ge (300 + 16) (by norm_num)).trans hL
  have hZT : (2 : ℝ) ^ 300 * 2 ^ 8 ≤ T := by
    rw [← pow_add]; exact (two_pow_ge (300 + 8) (by norm_num)).trans hTZ
  have hZ30 : (2 : ℝ) ^ 30 ≤ T := (two_pow_ge 30 (by norm_num)).trans hTZ
  have hZ0 : (0 : ℝ) < 2 ^ 300 := by positivity
  have hLpos : (0 : ℝ) < lam q := lt_of_lt_of_le (by positivity) hZL
  generalize (2 : ℝ) ^ 300 = Z at hBigD e4 hZL hZT hZ0
  clear hTZ hL
  have h64 : (64 : ℝ) ≤ T := le_trans (by norm_num) hZ30
  have hT0 : (0 : ℝ) ≤ T := by linarith
  have hP7 : (0 : ℝ) ≤ T ^ 700000 := by positivity
  -- BigD 的列数
  have hZK : Z * K ≤ Z * (3 * T ^ 400000) := mul_le_mul_of_nonneg_left hK hZ0.le
  have hBigD' : (BigD.card : ℝ) * lam q ≤ 3000 * Z * T ^ 400000 := by
    have h1 : (BigD.card : ℝ) * lam q = 1000 * ((BigD.card : ℝ) * (lam q / 1000)) := by ring
    rw [h1]; linarith
  have hB1 : (BigD.card : ℝ) * (Z * 2 ^ 16) ≤ (BigD.card : ℝ) * lam q :=
    mul_le_mul_of_nonneg_left hZL (by positivity)
  have hB2 : (BigD.card : ℝ) * 2 ^ 16 ≤ 3000 * T ^ 400000 := by
    have : Z * ((BigD.card : ℝ) * 2 ^ 16) ≤ Z * (3000 * T ^ 400000) := by linarith
    exact le_of_mul_le_mul_left this hZ0
  -- 各损失的数值界
  have t1 : (I.D9.Pfin.filter fun e => e.2 ∈ I.Bad1).card ≤ (2 : ℝ) * T ^ 691000 := by
    calc ((I.D9.Pfin.filter fun e => e.2 ∈ I.Bad1).card : ℝ) ≤ I.Bad1.card * (2 * T ^ 300000) := e1
      _ ≤ T ^ 391000 * (2 * T ^ 300000) := mul_le_mul_of_nonneg_right hb1.le (by positivity)
      _ = 2 * T ^ 691000 := by ring
  have hZ29 : (2 : ℝ) ^ 20 + 2 ^ 29 ≤ T := by
    have : (2 : ℝ) ^ 20 + 2 ^ 29 ≤ 2 ^ 30 := by norm_num
    linarith
  have t2 : (I.D9.Pfin.filter fun e => e.2 ∈ I.Bad2).card ≤ (2 : ℝ) * T ^ 691000 := by
    calc ((I.D9.Pfin.filter fun e => e.2 ∈ I.Bad2).card : ℝ) ≤ I.Bad2.card * (2 * T ^ 300000) := e2
      _ ≤ ((2 ^ 20 + 2 ^ 29) * T ^ 300000) * (2 * T ^ 300000) :=
          mul_le_mul_of_nonneg_right hb2 (by positivity)
      _ ≤ (T * T ^ 300000) * (2 * T ^ 300000) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact mul_le_mul_of_nonneg_right hZ29 (by positivity)
      _ = 2 * T ^ 600001 := by ring
      _ ≤ 2 * T ^ 691000 := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hT1 (by norm_num)) (by norm_num)
  have t3 : ((I.D9.Pfin.filter fun e => e.2 ∈ BigD).card : ℝ) ≤ T ^ 700000 / 8 := by
    have h := mul_le_mul_of_nonneg_right hB2 (show (0 : ℝ) ≤ T ^ 300000 by positivity)
    have e : T ^ 400000 * T ^ 300000 = T ^ 700000 := by rw [← pow_add]
    rw [mul_assoc (3000 : ℝ), e] at h
    have : (BigD.card : ℝ) * (2 * T ^ 300000) ≤ T ^ 700000 / 8 := by nlinarith
    linarith
  have t4 : ((cols.biUnion fun i => (I.GapRows i) ×ˢ {i}).card : ℝ) ≤ T ^ 700000 / 32 := by
    have hZT' : Z * 2 ^ 8 * T ^ 400000 ≤ T * T ^ 400000 := mul_le_mul_of_nonneg_right hZT (by positivity)
    have hT4 : T * T ^ 400000 ≤ T ^ 700000 := by
      rw [← pow_succ']; exact pow_le_pow_right₀ hT1 (by norm_num)
    nlinarith
  have s1 : (2 : ℝ) * T ^ 691000 ≤ T ^ 700000 / 32 := by
    have h : (64 : ℝ) * T ^ 691000 ≤ T * T ^ 691000 := mul_le_mul_of_nonneg_right h64 (by positivity)
    have h2 : T * T ^ 691000 ≤ T ^ 700000 := by
      rw [← pow_succ']; exact pow_le_pow_right₀ hT1 (by norm_num)
    linarith
  have s2 : T ^ 680000 ≤ T ^ 700000 / 32 := by
    have h : (64 : ℝ) * T ^ 680000 ≤ T * T ^ 680000 := mul_le_mul_of_nonneg_right h64 (by positivity)
    have h2 : T * T ^ 680000 ≤ T ^ 700000 := by
      rw [← pow_succ']; exact pow_le_pow_right₀ hT1 (by norm_num)
    have : (0 : ℝ) ≤ T ^ 680000 := by positivity
    linarith
  linarith
end

end Input912

end Scholz.S9_12
