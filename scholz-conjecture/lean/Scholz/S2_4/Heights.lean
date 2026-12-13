module

public import Scholz.S2_4.Count2

@[expose] public section

/-!
# 2.2 节末：层高与对数的比较，(4)

阈值固定为 10。
* 对 j ≤ N：−D(10) ≤ log₂ a_j − h(j) ≤ J(10) + m_B(10)，从而 |log₂ a_j − h(j)| ≤ 2^{12} K；
* |H − n|、|b − c|、F 门的 |l_j − g_j| 都不超过 2^{15} K；
* (4)：#{j ∈ F : l_j ≤ x} ≤ 2^{17} K + 2 log₂(x + 2^{17} K)。
-/

namespace Scholz

open Finset

lemma logb_le_two_mul (x : ℝ) (hx : 0 < x) : Real.logb 2 x ≤ 2 * x := by
  have hl1 := Real.log_two_gt_d9
  have hlog2 : 0 < Real.log 2 := by linarith
  have h := Real.log_le_sub_one_of_pos hx
  rw [Real.logb, div_le_iff₀ hlog2]
  rcases le_or_gt 0 (Real.log x) with h0 | h0
  · nlinarith [mul_nonneg hx.le (show (0 : ℝ) ≤ Real.log 2 - 1 / 2 by linarith)]
  · nlinarith

/-- log₂ y ≤ s + 2y/2^s。 -/
lemma logb_le_shift (y : ℝ) (hy : 0 < y) (s : ℕ) :
    Real.logb 2 y ≤ s + 2 * (y / 2 ^ s) := by
  have hs : (0 : ℝ) < 2 ^ s := by positivity
  have e : y = 2 ^ s * (y / 2 ^ s) := by field_simp
  have h1 := logb_le_two_mul (y / 2 ^ s) (by positivity)
  rw [e, Real.logb_mul hs.ne' (by positivity), Real.logb_pow, Real.logb_self_eq_one (by norm_num),
    mul_one]
  have : y / 2 ^ s = 2 ^ s * (y / 2 ^ s) / 2 ^ s := by field_simp
  rw [← this]; linarith

namespace Chain

variable (C : Chain)

lemma sum_δ_upto : ∀ M, M ≤ C.N →
    ∑ j ∈ Icc 1 M, C.δ j = M - Real.logb 2 (C.a M) := by
  intro M
  induction M with
  | zero => intro _; simp [C.a_zero]
  | succ k ih =>
    intro hk
    rw [Finset.sum_Icc_succ_top (by omega), ih (by omega)]
    unfold δ
    simp only [Nat.add_sub_cancel]
    have h1 : (0 : ℝ) < C.a k := by exact_mod_cast C.a_pos (by omega)
    have h2 : (0 : ℝ) < C.a (k + 1) := by exact_mod_cast C.a_pos hk
    rw [Real.logb_div h2.ne' h1.ne']
    push_cast; ring

/-- log₂ a_j − h(j) 的上下界。 -/
lemma log_sub_h_bounds (z : ℕ) {j : ℕ} (hj : j ≤ C.N) :
    -C.Dsum z ≤ Real.logb 2 (C.a j) - C.h z j ∧
      Real.logb 2 (C.a j) - C.h z j ≤ C.Jsum z + C.nB z := by
  classical
  have hlog : Real.logb 2 (C.a j) = ∑ i ∈ Icc 1 j, (1 - C.δ i) := by
    rw [Finset.sum_sub_distrib, C.sum_δ_upto j hj]; simp
  have hh : (C.h z j : ℝ) = ∑ i ∈ Icc 1 j, (if i ∈ C.Gset z then (1 : ℝ) else 0) := by
    rw [C.h_eq_sum]; push_cast; rfl
  rw [hlog, hh, ← Finset.sum_sub_distrib]
  have hsub : Icc 1 j ⊆ Icc 1 C.N := by
    intro x hx; simp only [Finset.mem_Icc] at hx ⊢; omega
  constructor
  · -- 下界：每项 ≥ −[g<z] δ
    have h1 : ∀ i ∈ Icc 1 j, -(if C.g i < z then C.δ i else 0) ≤
        (1 - C.δ i) - (if i ∈ C.Gset z then (1 : ℝ) else 0) := by
      intro i hi
      simp only [Finset.mem_Icc] at hi
      have hiN : i ≤ C.N := by omega
      have hd0 := C.δ_nonneg (by omega) hiN
      have hd1 := C.δ_le_one (by omega) hiN
      by_cases hG : i ∈ C.Gset z
      · rw [if_pos hG, if_pos ((C.mem_Gset).mp hG).2.1]; linarith
      · rw [if_neg hG]; split_ifs <;> linarith
    have h2 := Finset.sum_le_sum h1
    rw [Finset.sum_neg_distrib] at h2
    have h3 : ∑ i ∈ Icc 1 j, (if C.g i < z then C.δ i else 0) ≤ C.Dsum z := by
      unfold Dsum
      rw [← Finset.sum_filter]
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro x hx; simp only [Finset.mem_filter] at hx ⊢; exact ⟨hsub hx.1, hx.2⟩
      · intro x hx _
        simp only [Finset.mem_filter, Finset.mem_Icc] at hx
        exact C.δ_nonneg (by omega) hx.1.2
    linarith
  · -- 上界：每项 ≤ [F] Jterm + [B]
    have h1 : ∀ i ∈ Icc 1 j, (1 - C.δ i) - (if i ∈ C.Gset z then (1 : ℝ) else 0) ≤
        (if i ∈ C.Fset z then Real.logb 2 ((C.a i : ℝ) / C.bv i) else 0) +
        (if i ∈ C.Bset z then (1 : ℝ) else 0) := by
      intro i hi
      simp only [Finset.mem_Icc] at hi
      have hiN : i ≤ C.N := by omega
      have hd0 := C.δ_nonneg (by omega) hiN
      have hd1 := C.δ_le_one (by omega) hiN
      rcases C.trichotomy z (by omega) hiN with hF | hB | hG
      · rw [if_pos hF, if_neg (C.F_not_G hF), if_neg (C.F_not_B hF)]
        have := C.F_δ_ge hF; linarith
      · rw [if_pos hB, if_neg (C.B_not_G hB), if_neg (fun h => C.F_not_B h hB)]
        linarith
      · rw [if_pos hG, if_neg (fun h => C.F_not_G h hG), if_neg (fun h => C.B_not_G h hG)]
        linarith
    have h2 := Finset.sum_le_sum h1
    rw [Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.sum_filter] at h2
    have h3 : ∑ i ∈ (Icc 1 j).filter (fun i => i ∈ C.Fset z),
        Real.logb 2 ((C.a i : ℝ) / C.bv i) ≤ C.Jsum z := by
      unfold Jsum
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro x hx; exact (Finset.mem_filter.mp hx).2
      · intro x hx _
        obtain ⟨⟨h0, hN⟩, -⟩ := (C.mem_Fset).mp hx
        exact C.Jterm_nonneg h0 hN
    have h4 : ∑ i ∈ (Icc 1 j).filter (fun i => i ∈ C.Bset z), (1 : ℝ) ≤ C.nB z := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_one]
      unfold nB
      exact_mod_cast Finset.card_le_card (fun x hx => (Finset.mem_filter.mp hx).2)
    linarith

end Chain

namespace Setting

variable (P : Setting)

lemma K_ge : (2 : ℝ) ^ 20 ≤ P.K := by exact_mod_cast P.hK

/-- D(10) + J(10) + m_B(10) ≤ 2^{12} K。 -/
lemma DJB_le : P.C.Dsum 10 + P.C.Jsum 10 + P.C.nB 10 ≤ 2 ^ 12 * P.K := by
  have h1 := P.D_le' 10 le_rfl
  have h2 := P.J_le' 10 le_rfl
  have h3 := P.nB_le' 10 le_rfl
  have hK := P.K_ge
  push_cast at h1 h2 h3
  nlinarith

/-- 层高与 log₂ a_j 相差至多 2^{12} K。 -/
theorem abs_log_sub_h (j : ℕ) (hj : j ≤ P.C.N) :
    |Real.logb 2 (P.C.a j) - P.C.h 10 j| ≤ 2 ^ 12 * P.K := by
  obtain ⟨h1, h2⟩ := P.C.log_sub_h_bounds 10 hj
  have h3 := P.DJB_le
  have hD := P.C.Dsum_nonneg 10
  have hJ := P.C.Jsum_nonneg 10
  have hB : (0 : ℝ) ≤ P.C.nB 10 := Nat.cast_nonneg _
  rw [abs_le]; constructor <;> linarith

/-- |H − n| ≤ 2^{15} K（两个方向）。 -/
theorem H_le_n : (P.C.H 10 : ℝ) ≤ P.n + 2 ^ 15 * P.K := by
  have h := P.abs_log_sub_h P.C.N le_rfl
  rw [abs_le] at h
  have h2 := P.logY_lt
  have hK : (0 : ℝ) ≤ P.K := Nat.cast_nonneg _
  unfold Chain.H; linarith

theorem n_le_H : (P.n : ℝ) ≤ P.C.H 10 + 2 ^ 15 * P.K := by
  have h := P.abs_log_sub_h P.C.N le_rfl
  rw [abs_le] at h
  have h2 := P.logY_ge
  have hK := P.K_ge
  unfold Chain.H; linarith

/-- b(10) ≤ c + 2^{15} K。 -/
theorem b_le_c : (P.C.nF 10 : ℝ) ≤ P.c + 2 ^ 15 * P.K := by
  have h1 := P.nF_le 10
  have h2 := P.J_le' 10 le_rfl
  have hD := P.C.Dsum_nonneg 10
  have hK := P.K_ge
  push_cast at h2
  linarith

/-- c ≤ b(10) + 2^{15} K。 -/
theorem c_le_b : (P.c : ℝ) ≤ P.C.nF 10 + 2 ^ 15 * P.K := by
  have h1 := P.c_lt 10 (by norm_num)
  have h3 := P.nB_le' 10 le_rfl
  have hK := P.K_ge
  set X : ℝ := (2 * ((10 : ℕ) : ℝ) + 4) * P.C.nB 10 + 1 with hX
  have hB : (0 : ℝ) ≤ P.C.nB 10 := Nat.cast_nonneg _
  have hpos : (0 : ℝ) < X := by rw [hX]; positivity
  have h4 := logb_le_shift X hpos 20
  have h5 : X / 2 ^ 20 ≤ P.K / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num), hX]
    push_cast at h3 ⊢
    nlinarith
  have h6 : (2 : ℝ) ^ 15 * P.K ≥ P.K + 20 := by nlinarith
  linarith

/-- F 门的 |l_j − g_j| ≤ 2^{15} K。 -/
theorem abs_l_sub_g {j : ℕ} (hj : j ∈ P.C.Fset 10) :
    |(P.C.l 10 j : ℝ) - P.C.g j| ≤ 2 ^ 15 * P.K := by
  obtain ⟨⟨h0, hN⟩, -⟩ := (P.C.mem_Fset).mp hj
  have hsp : P.C.sp j ≤ P.C.N := by have := P.C.sp_lt h0 hN; omega
  have e1 := P.abs_log_sub_h j hN
  have e2 := P.abs_log_sub_h (P.C.sp j) hsp
  have hmono := P.C.h_mono 10 (P.C.sp_lt h0 hN).le
  have hl : (P.C.l 10 j : ℝ) = P.C.h 10 j - P.C.h 10 (P.C.sp j) := by
    unfold Chain.l; rw [Nat.cast_sub hmono]
  have hs : (0 : ℝ) < P.C.sv j := by exact_mod_cast P.C.sv_pos h0 hN
  have hb : (0 : ℝ) < P.C.bv j := by exact_mod_cast P.C.bv_pos h0 hN
  have ha : (0 : ℝ) < P.C.a j := by exact_mod_cast P.C.a_pos hN
  -- log₂ a_j − log₂ sv_j ∈ [g, g+1]
  have hsum : (P.C.a j : ℝ) = P.C.bv j + P.C.sv j := by exact_mod_cast (P.C.bv_add_sv h0 hN).symm
  have hle : (P.C.sv j : ℝ) ≤ P.C.bv j := by exact_mod_cast P.C.sv_le_bv h0 hN
  have hd : Real.logb 2 (P.C.a j) - Real.logb 2 (P.C.sv j) = Real.logb 2 ((P.C.a j : ℝ) / P.C.sv j) :=
    (Real.logb_div ha.ne' hs.ne').symm
  have hg1 : P.C.g j ≤ Real.logb 2 ((P.C.a j : ℝ) / P.C.sv j) := by
    unfold Chain.g
    apply Real.logb_le_logb_of_le (by norm_num) (div_pos hb hs)
    apply div_le_div_of_nonneg_right _ hs.le; linarith
  have hg2 : Real.logb 2 ((P.C.a j : ℝ) / P.C.sv j) ≤ P.C.g j + 1 := by
    unfold Chain.g
    have : (P.C.a j : ℝ) / P.C.sv j ≤ 2 * ((P.C.bv j : ℝ) / P.C.sv j) := by
      rw [hsum, add_div, div_self hs.ne']
      have : (1 : ℝ) ≤ (P.C.bv j : ℝ) / P.C.sv j := by rw [le_div_iff₀ hs]; linarith
      linarith
    have := Real.logb_le_logb_of_le (b := 2) (by norm_num) (div_pos ha hs) this
    rw [Real.logb_mul (by norm_num) (div_pos hb hs).ne', Real.logb_self_eq_one (by norm_num)]
      at this
    linarith
  have hK := P.K_ge
  unfold Chain.sv at hd hg1 hg2
  rw [abs_le] at e1 e2 ⊢
  constructor <;> linarith [e1.1, e1.2, e2.1, e2.2]

end Setting

end Scholz
