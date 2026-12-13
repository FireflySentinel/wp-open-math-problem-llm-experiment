module

public import Scholz.S2_4.Setting

@[expose] public section

/-!
# 2.2 节：异常门数的估计

D(z) = Σ_{g_j<z} δ_j，J(z) = Σ_{j∈F(z)} log₂(a_j / b_j) = Σ log₂(1 + 2^{−g_j})。
* b(z) ≤ c + K − D(z) + J(z)，c < b(z) + log₂((2z+4) m_B(z) + 1)；
* m_B(z) ≤ 4 D(z)，D(z) ≤ 2(K + J(z) + z + 10)；
* (3)：z ≥ 10 时 J(z) ≤ 2^8 (K+z+20) 2^{−z}，m_B(z) ≤ 2^6 (K+z+20)。
-/

namespace Scholz

open Finset

/-! ## 实数辅助不等式 -/

lemma logb_one_add_le (D : ℝ) (hD : 0 ≤ D) : Real.logb 2 (1 + D) ≤ D / 2 + 1 := by
  have hl1 := Real.log_two_gt_d9
  have hl2 := Real.log_two_lt_d9
  have hpos : 0 < (1 + D) / 4 := by positivity
  have h := Real.log_le_sub_one_of_pos hpos
  rw [Real.log_div (by positivity) (by norm_num)] at h
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  rw [h4] at h
  have hlog2 : 0 < Real.log 2 := by linarith
  rw [Real.logb, div_le_iff₀ hlog2]
  nlinarith [mul_nonneg hD (show (0 : ℝ) ≤ Real.log 2 - 1 / 2 by linarith)]

lemma eight_mul_add_le_two_pow (z : ℕ) : 8 * z + 16 ≤ 2 ^ (z + 4) := by
  induction z with
  | zero => norm_num
  | succ k ih => rw [pow_succ]; omega

lemma logb_one_add_mul_le (z : ℕ) (D : ℝ) (hD : 0 ≤ D) :
    Real.logb 2 (1 + (8 * z + 16) * D) ≤ D / 2 + z + 5 := by
  have hA : (1 : ℝ) ≤ 8 * z + 16 := by have : (0 : ℝ) ≤ z := Nat.cast_nonneg z; linarith
  have h1 : 1 + (8 * (z : ℝ) + 16) * D ≤ (8 * z + 16) * (1 + D) := by nlinarith
  have h2 := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) h1
  rw [Real.logb_mul (by positivity) (by positivity)] at h2
  have h3 : Real.logb 2 (8 * (z : ℝ) + 16) ≤ z + 4 := by
    have : (8 * (z : ℝ) + 16) ≤ (2 : ℝ) ^ (z + 4) := by
      exact_mod_cast eight_mul_add_le_two_pow z
    have := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) this
    rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at this
    push_cast at this; linarith
  have h4 := logb_one_add_le D hD
  linarith

lemma logb_one_add_le_two_mul (x : ℝ) (hx : 0 ≤ x) : Real.logb 2 (1 + x) ≤ 2 * x := by
  have hl1 := Real.log_two_gt_d9
  have hlog2 : 0 < Real.log 2 := by linarith
  have h := Real.log_le_sub_one_of_pos (show 0 < 1 + x by linarith)
  rw [Real.logb, div_le_iff₀ hlog2]
  nlinarith [mul_nonneg hx (show (0 : ℝ) ≤ Real.log 2 - 1 / 2 by linarith)]

/-- Σ_{r=z}^{z+M-1} (1/2)^r = 2(1/2)^z − 2(1/2)^{z+M}。 -/
lemma geom_sum_eq (z M : ℕ) :
    ∑ r ∈ Ico z (z + M), (1 / 2 : ℝ) ^ r = 2 * (1 / 2) ^ z - 2 * (1 / 2) ^ (z + M) := by
  induction M with
  | zero => simp
  | succ m ih =>
    rw [show z + (m + 1) = (z + m) + 1 by ring, Finset.sum_Ico_succ_top (by omega), ih,
      pow_succ]
    ring

lemma geom_sum_le (z M : ℕ) : ∑ r ∈ Ico z (z + M), (1 / 2 : ℝ) ^ r ≤ 2 * (1 / 2) ^ z := by
  rw [geom_sum_eq]; have : (0 : ℝ) ≤ (1 / 2) ^ (z + M) := by positivity
  linarith

lemma geom_sum_mul_eq (z M : ℕ) :
    ∑ r ∈ Ico z (z + M), (r : ℝ) * (1 / 2 : ℝ) ^ r =
      2 * (z + 1) * (1 / 2) ^ z - 2 * ((z + M : ℕ) + 1) * (1 / 2) ^ (z + M) := by
  induction M with
  | zero => simp
  | succ m ih =>
    rw [show z + (m + 1) = (z + m) + 1 by ring, Finset.sum_Ico_succ_top (by omega), ih,
      pow_succ]
    push_cast
    ring

lemma geom_sum_mul_le (z M : ℕ) :
    ∑ r ∈ Ico z (z + M), (r : ℝ) * (1 / 2 : ℝ) ^ r ≤ 2 * (z + 1) * (1 / 2) ^ z := by
  rw [geom_sum_mul_eq]
  have : (0 : ℝ) ≤ 2 * ((z + M : ℕ) + 1) * (1 / 2) ^ (z + M) := by positivity
  linarith

namespace Chain

variable (C : Chain)

/-- D(z) = Σ_{g_j < z} δ_j。 -/
noncomputable def Dsum (z : ℕ) : ℝ :=
  ∑ j ∈ (Icc 1 C.N).filter (fun j => C.g j < z), C.δ j

/-- J(z) = Σ_{j∈F(z)} log₂(a_j / b_j)，即 Σ log₂(1 + 2^{−g_j})。 -/
noncomputable def Jsum (z : ℕ) : ℝ := ∑ j ∈ C.Fset z, Real.logb 2 ((C.a j : ℝ) / C.bv j)

lemma bv_pos {j : ℕ} (h0 : 0 < j) (hN : j ≤ C.N) : 0 < C.bv j :=
  C.a_pos (by have := C.bp_lt j h0 hN; omega)

lemma δ_le_one {j : ℕ} (h0 : 0 < j) (hN : j ≤ C.N) : C.δ j ≤ 1 := by
  unfold δ
  have hp : (0 : ℝ) < C.a (j - 1) := by exact_mod_cast C.a_pos (by omega)
  have : (1 : ℝ) ≤ (C.a j : ℝ) / C.a (j - 1) := by
    rw [le_div_iff₀ hp, one_mul]; exact_mod_cast (C.prev_lt h0 hN).le
  have := Real.logb_nonneg (b := 2) (by norm_num) this
  linarith

lemma Jterm_nonneg {j : ℕ} (h0 : 0 < j) (hN : j ≤ C.N) :
    0 ≤ Real.logb 2 ((C.a j : ℝ) / C.bv j) := by
  apply Real.logb_nonneg (by norm_num)
  have hb : (0 : ℝ) < C.bv j := by exact_mod_cast C.bv_pos h0 hN
  rw [le_div_iff₀ hb, one_mul]
  have := C.bv_add_sv h0 hN
  exact_mod_cast (show C.bv j ≤ C.a j by omega)

lemma Jsum_nonneg (z : ℕ) : 0 ≤ C.Jsum z := by
  apply Finset.sum_nonneg
  intro j hj
  obtain ⟨⟨h0, hN⟩, -⟩ := (C.mem_Fset).mp hj
  exact C.Jterm_nonneg h0 hN

lemma Fset_anti {z z' : ℕ} (h : z ≤ z') : C.Fset z' ⊆ C.Fset z := by
  intro j hj
  obtain ⟨hj1, hj2⟩ := (C.mem_Fset).mp hj
  exact (C.mem_Fset).mpr ⟨hj1, le_trans (by exact_mod_cast h) hj2⟩

lemma Jsum_anti {z z' : ℕ} (h : z ≤ z') : C.Jsum z' ≤ C.Jsum z := by
  apply Finset.sum_le_sum_of_subset_of_nonneg (C.Fset_anti h)
  intro j hj _
  obtain ⟨⟨h0, hN⟩, -⟩ := (C.mem_Fset).mp hj
  exact C.Jterm_nonneg h0 hN

lemma Dsum_nonneg (z : ℕ) : 0 ≤ C.Dsum z := by
  apply Finset.sum_nonneg
  intro j hj
  simp only [Finset.mem_filter, Finset.mem_Icc] at hj
  exact C.δ_nonneg (by omega) hj.1.2

lemma sum_δ_split (z : ℕ) :
    ∑ j ∈ Icc 1 C.N, C.δ j = C.Dsum z + ∑ j ∈ C.Fset z, C.δ j := by
  classical
  unfold Dsum Fset
  rw [← Finset.sum_filter_add_sum_filter_not (Icc 1 C.N) (fun j => C.g j < z)]
  congr 1
  apply Finset.sum_congr _ (fun _ _ => rfl)
  ext j; simp [not_lt]

lemma F_δ_ge {z j : ℕ} (hj : j ∈ C.Fset z) :
    1 - Real.logb 2 ((C.a j : ℝ) / C.bv j) ≤ C.δ j := by
  obtain ⟨⟨h0, hN⟩, -⟩ := (C.mem_Fset).mp hj
  unfold δ
  have hb : (0 : ℝ) < C.bv j := by exact_mod_cast C.bv_pos h0 hN
  have hp : (0 : ℝ) < C.a (j - 1) := by exact_mod_cast C.a_pos (by omega)
  have ha : (0 : ℝ) < C.a j := by exact_mod_cast C.a_pos hN
  have hle : (C.bv j : ℝ) ≤ C.a (j - 1) := by exact_mod_cast C.bv_le_prev h0 hN
  have : (C.a j : ℝ) / C.a (j - 1) ≤ (C.a j : ℝ) / C.bv j :=
    div_le_div_of_nonneg_left ha.le hb hle
  have := Real.logb_le_logb_of_le (b := 2) (by norm_num) (div_pos ha hp) this
  linarith

lemma sum_F_δ_ge (z : ℕ) : (C.nF z : ℝ) - C.Jsum z ≤ ∑ j ∈ C.Fset z, C.δ j := by
  unfold nF Jsum
  have : ∑ j ∈ C.Fset z, (1 - Real.logb 2 ((C.a j : ℝ) / C.bv j)) ≤
      ∑ j ∈ C.Fset z, C.δ j := Finset.sum_le_sum (fun j hj => C.F_δ_ge hj)
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one] at this
  exact this

lemma nB_le_four_D (z : ℕ) : (C.nB z : ℝ) ≤ 4 * C.Dsum z := by
  have hsub : C.Bset z ⊆ (Icc 1 C.N).filter (fun j => C.g j < z) := by
    intro j hj
    obtain ⟨⟨h0, hN⟩, hg, -⟩ := (C.mem_Bset).mp hj
    simp only [Finset.mem_filter, Finset.mem_Icc]; exact ⟨⟨by omega, hN⟩, hg⟩
  have h1 : ∑ j ∈ C.Bset z, C.δ j ≤ C.Dsum z := by
    apply Finset.sum_le_sum_of_subset_of_nonneg hsub
    intro j hj _
    simp only [Finset.mem_filter, Finset.mem_Icc] at hj
    exact C.δ_nonneg (by omega) hj.1.2
  have h2 : ∑ j ∈ C.Bset z, (1 / 4 : ℝ) ≤ ∑ j ∈ C.Bset z, C.δ j :=
    Finset.sum_le_sum (fun j hj => ((C.mem_Bset).mp hj).2.2)
  rw [Finset.sum_const, nsmul_eq_mul] at h2
  unfold nB
  linarith

end Chain

namespace Setting

variable (P : Setting)

lemma nF_le (z : ℕ) : (P.C.nF z : ℝ) ≤ P.c + P.K - P.C.Dsum z + P.C.Jsum z := by
  have h1 := P.sum_δ_le
  rw [P.C.sum_δ_split z] at h1
  have h2 := P.C.sum_F_δ_ge z
  linarith

lemma c_lt (z : ℕ) (hz : 1 ≤ z) :
    (P.c : ℝ) < P.C.nF z + Real.logb 2 ((2 * z + 4) * P.C.nB z + 1) := by
  have h := P.two_pow_c_lt z hz
  have h' : ((2 : ℝ) ^ P.c) < ((2 * z + 4) * P.C.nB z + 1) * (2 : ℝ) ^ P.C.nF z := by
    exact_mod_cast h
  have h2 := Real.logb_lt_logb (b := 2) (by norm_num) (by positivity) h'
  rw [Real.logb_mul (by positivity) (by positivity), Real.logb_pow, Real.logb_pow,
    Real.logb_self_eq_one (by norm_num), mul_one, mul_one] at h2
  linarith

/-- D(z) ≤ 2(K + J(z) + z + 10)。 -/
lemma D_le (z : ℕ) (hz : 1 ≤ z) : P.C.Dsum z ≤ 2 * (P.K + P.C.Jsum z + z + 10) := by
  have h1 := P.nF_le z
  have h2 := P.c_lt z hz
  have hB := P.C.nB_le_four_D z
  have hD := P.C.Dsum_nonneg z
  have h3 : ((2 * z + 4) * P.C.nB z + 1 : ℝ) ≤ 1 + (8 * z + 16) * P.C.Dsum z := by
    have : (0 : ℝ) ≤ 2 * z + 4 := by positivity
    nlinarith
  have h4 := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) h3
  have h5 := logb_one_add_mul_le z (P.C.Dsum z) hD
  linarith

/-- m_B(z) ≤ 8(K + J(z) + z + 10)。 -/
lemma nB_le (z : ℕ) (hz : 1 ≤ z) : (P.C.nB z : ℝ) ≤ 8 * (P.K + P.C.Jsum z + z + 10) := by
  have := P.D_le z hz
  have := P.C.nB_le_four_D z
  linarith

end Setting

end Scholz
