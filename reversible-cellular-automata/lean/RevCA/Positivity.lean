module

public import RevCA.Quat
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Algebra.GCDMonoid.Nat

@[expose] public section

namespace RevCA
open Quat

/-! ## Section 2: `L¹`-norm positivity bounds and positive integer matrices `M, N, U, V, W` -/

def qNorm1 (x : Quat) : ℚ := |x.c0| + |x.c1| + |x.c2| + |x.c3|

lemma qNorm1_nonneg (x : Quat) : 0 ≤ qNorm1 x := by
  unfold qNorm1; positivity

lemma qNorm1_add_le (x y : Quat) : qNorm1 (x + y) ≤ qNorm1 x + qNorm1 y := by
  unfold qNorm1
  simp only [add_c0, add_c1, add_c2, add_c3]
  have h0 := abs_add_le x.c0 y.c0
  have h1 := abs_add_le x.c1 y.c1
  have h2 := abs_add_le x.c2 y.c2
  have h3 := abs_add_le x.c3 y.c3
  linarith

lemma qNorm1_sub_le (x y : Quat) : qNorm1 (x - y) ≤ qNorm1 x + qNorm1 y := by
  unfold qNorm1
  simp only [sub_c0, sub_c1, sub_c2, sub_c3]
  have h0 := abs_sub x.c0 y.c0
  have h1 := abs_sub x.c1 y.c1
  have h2 := abs_sub x.c2 y.c2
  have h3 := abs_sub x.c3 y.c3
  linarith

lemma qNorm1_smul (q : ℚ) (x : Quat) : qNorm1 (q • x) = |q| * qNorm1 x := by
  unfold qNorm1
  simp only [smul_c0, smul_c1, smul_c2, smul_c3, abs_mul]
  ring

lemma qNorm1_qe : qNorm1 qe = 2 := by
  unfold qNorm1 qe; norm_num

lemma qNorm1_stdBasis (m : Fin 4) : qNorm1 (stdBasisElem m) = 1 := by
  fin_cases m <;> simp [qNorm1, qi, qj, qk]

lemma qNorm1_mul_le (x y : Quat) : qNorm1 (x * y) ≤ qNorm1 x * qNorm1 y := by
  have hd_abs : |dVal| ≤ 1 := by
    rw [abs_of_pos dVal_pos]; exact le_of_lt dVal_lt_one
  have hd_nonneg : 0 ≤ |dVal| := abs_nonneg _
  have hmul_d : ∀ a b : ℚ, |dVal| * |a| * |b| ≤ |a| * |b| := fun a b => by
    have hab : 0 ≤ |a| * |b| := by positivity
    nlinarith
  have h0 : |(x * y).c0| ≤ |x.c0| * |y.c0| + |x.c1| * |y.c1| + |x.c2| * |y.c2| + |x.c3| * |y.c3| := by
    simp only [mul_c0]
    have t1 := abs_add_le (x.c0 * y.c0 + dVal * x.c1 * y.c1 - x.c2 * y.c2) (dVal * x.c3 * y.c3)
    have t2 := abs_sub (x.c0 * y.c0 + dVal * x.c1 * y.c1) (x.c2 * y.c2)
    have t3 := abs_add_le (x.c0 * y.c0) (dVal * x.c1 * y.c1)
    have s1 := hmul_d x.c1 y.c1
    have s3 := hmul_d x.c3 y.c3
    simp only [abs_mul] at t1 t2 t3
    linarith
  have h1 : |(x * y).c1| ≤ |x.c0| * |y.c1| + |x.c1| * |y.c0| + |x.c2| * |y.c3| + |x.c3| * |y.c2| := by
    simp only [mul_c1]
    have t1 := abs_sub (x.c0 * y.c1 + x.c1 * y.c0 + x.c2 * y.c3) (x.c3 * y.c2)
    have t2 := abs_add_le (x.c0 * y.c1 + x.c1 * y.c0) (x.c2 * y.c3)
    have t3 := abs_add_le (x.c0 * y.c1) (x.c1 * y.c0)
    simp only [abs_mul] at t1 t2 t3
    linarith
  have h2 : |(x * y).c2| ≤ |x.c0| * |y.c2| + |x.c2| * |y.c0| + |x.c1| * |y.c3| + |x.c3| * |y.c1| := by
    simp only [mul_c2]
    have t1 := abs_add_le (x.c0 * y.c2 + x.c2 * y.c0) (dVal * (x.c1 * y.c3 - x.c3 * y.c1))
    have t2 := abs_add_le (x.c0 * y.c2) (x.c2 * y.c0)
    have t3 : |dVal| * |x.c1 * y.c3 - x.c3 * y.c1| ≤ |x.c1| * |y.c3| + |x.c3| * |y.c1| := by
      have s := abs_sub (x.c1 * y.c3) (x.c3 * y.c1)
      simp only [abs_mul] at s
      have hnn : 0 ≤ |x.c1 * y.c3 - x.c3 * y.c1| := abs_nonneg _
      nlinarith
    simp only [abs_mul] at t1 t2
    linarith
  have h3 : |(x * y).c3| ≤ |x.c0| * |y.c3| + |x.c3| * |y.c0| + |x.c1| * |y.c2| + |x.c2| * |y.c1| := by
    simp only [mul_c3]
    have t1 := abs_sub (x.c0 * y.c3 + x.c3 * y.c0 + x.c1 * y.c2) (x.c2 * y.c1)
    have t2 := abs_add_le (x.c0 * y.c3 + x.c3 * y.c0) (x.c1 * y.c2)
    have t3 := abs_add_le (x.c0 * y.c3) (x.c3 * y.c0)
    simp only [abs_mul] at t1 t2 t3
    linarith
  unfold qNorm1
  linarith

/-! ### `L¹` norm on `D ⊗ D` (`Fin 4 × Fin 4 → ℚ`) and operator norm of `S` -/

def tNorm1 (v : Fin 4 × Fin 4 → ℚ) : ℚ := ∑ p : Fin 4 × Fin 4, |v p|

def pureTensor (x y : Quat) : Fin 4 × Fin 4 → ℚ := fun p => toVec x p.1 * toVec y p.2

lemma tNorm1_nonneg (v : Fin 4 × Fin 4 → ℚ) : 0 ≤ tNorm1 v :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

lemma tNorm1_add_le (u v : Fin 4 × Fin 4 → ℚ) : tNorm1 (u + v) ≤ tNorm1 u + tNorm1 v := by
  unfold tNorm1
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun p _ => abs_add_le (u p) (v p)

lemma tNorm1_pureTensor (x y : Quat) : tNorm1 (pureTensor x y) = qNorm1 x * qNorm1 y := by
  unfold tNorm1 pureTensor qNorm1
  rw [Fintype.sum_prod_type]
  simp only [abs_mul, ← Finset.mul_sum, ← Finset.sum_mul, Fin.sum_univ_four,
    toVec_0, toVec_1, toVec_2, toVec_3]

lemma qNorm1_eq_sum_toVec (x : Quat) : qNorm1 x = ∑ i : Fin 4, |toVec x i| := by
  simp [qNorm1, Fin.sum_univ_four]

lemma SMat_mulVec_pureTensor (x y : Quat) :
    SMat.mulVec (pureTensor x y) =
      ∑ m : Fin 4, omegaCoeff m • pureTensor (x * stdBasisElem m) (y * stdBasisElem m) := by
  ext ⟨r1, r2⟩
  simp only [Matrix.mulVec, dotProduct, SMat, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    kron, pureTensor, Finset.sum_apply, Pi.smul_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Fintype.sum_prod_type]
  have h1 : toVec (x * stdBasisElem m) r1 = (lrMat 1 (stdBasisElem m)).mulVec (toVec x) r1 := by
    have := toVec_mul_eq 1 (stdBasisElem m) x
    simpa using congr_fun this r1
  have h2 : toVec (y * stdBasisElem m) r2 = (lrMat 1 (stdBasisElem m)).mulVec (toVec y) r2 := by
    have := toVec_mul_eq 1 (stdBasisElem m) y
    simpa using congr_fun this r2
  rw [h1, h2]
  simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c2 _ => Finset.sum_congr rfl fun c1 _ => ?_
  ring

lemma tNorm1_SMat_mulVec_le (v : Fin 4 × Fin 4 → ℚ) :
    tNorm1 (SMat.mulVec v) ≤ (201 / 100 : ℚ) * tNorm1 v := by
  have hcol : ∀ q : Fin 4 × Fin 4, ∑ p : Fin 4 × Fin 4, |SMat p q| ≤ 1 + 1 / dVal := by
    intro ⟨q1, q2⟩
    have hEq : (fun p => SMat p (q1, q2)) = SMat.mulVec (pureTensor (stdBasisElem q1) (stdBasisElem q2)) := by
      ext p
      simp only [Matrix.mulVec, dotProduct, pureTensor, Fintype.sum_prod_type]
      have hstd : ∀ (i j : Fin 4), toVec (stdBasisElem i) j = if i = j then 1 else 0 := by
        intro i j; fin_cases i <;> fin_cases j <;> simp [qi, qj, qk]
      simp [hstd]
    calc ∑ p : Fin 4 × Fin 4, |SMat p (q1, q2)|
        = tNorm1 (SMat.mulVec (pureTensor (stdBasisElem q1) (stdBasisElem q2))) := by
            unfold tNorm1
            exact Finset.sum_congr rfl fun p _ => by rw [congr_fun hEq p]
      _ = tNorm1 (∑ m : Fin 4, omegaCoeff m •
            pureTensor (stdBasisElem q1 * stdBasisElem m) (stdBasisElem q2 * stdBasisElem m)) := by
            rw [SMat_mulVec_pureTensor]
      _ ≤ ∑ m : Fin 4, |omegaCoeff m| *
            tNorm1 (pureTensor (stdBasisElem q1 * stdBasisElem m) (stdBasisElem q2 * stdBasisElem m)) := by
            unfold tNorm1
            calc ∑ p : Fin 4 × Fin 4, |∑ m : Fin 4, omegaCoeff m *
                    pureTensor (stdBasisElem q1 * stdBasisElem m) (stdBasisElem q2 * stdBasisElem m) p|
                ≤ ∑ p : Fin 4 × Fin 4, ∑ m : Fin 4, |omegaCoeff m| *
                    |pureTensor (stdBasisElem q1 * stdBasisElem m) (stdBasisElem q2 * stdBasisElem m) p| := by
                  refine Finset.sum_le_sum fun p _ => ?_
                  refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
                  refine Finset.sum_le_sum fun m _ => by rw [abs_mul]
              _ = ∑ m : Fin 4, |omegaCoeff m| * ∑ p : Fin 4 × Fin 4,
                    |pureTensor (stdBasisElem q1 * stdBasisElem m) (stdBasisElem q2 * stdBasisElem m) p| := by
                  rw [Finset.sum_comm]
                  refine Finset.sum_congr rfl fun m _ => (Finset.mul_sum _ _ _).symm
      _ ≤ ∑ m : Fin 4, |omegaCoeff m| * 1 := by
            refine Finset.sum_le_sum fun m _ => ?_
            apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
            rw [tNorm1_pureTensor]
            have h1 : qNorm1 (stdBasisElem q1 * stdBasisElem m) ≤ 1 := by
              have := qNorm1_mul_le (stdBasisElem q1) (stdBasisElem m)
              rw [qNorm1_stdBasis, qNorm1_stdBasis] at this; linarith
            have h2 : qNorm1 (stdBasisElem q2 * stdBasisElem m) ≤ 1 := by
              have := qNorm1_mul_le (stdBasisElem q2) (stdBasisElem m)
              rw [qNorm1_stdBasis, qNorm1_stdBasis] at this; linarith
            have hn1 := qNorm1_nonneg (stdBasisElem q1 * stdBasisElem m)
            have hn2 := qNorm1_nonneg (stdBasisElem q2 * stdBasisElem m)
            nlinarith
      _ = 1 + 1 / dVal := by
            simp only [Fin.sum_univ_four, omegaCoeff_0, omegaCoeff_1, omegaCoeff_2, omegaCoeff_3,
              mul_one]
            have hd : 0 < 2 * dVal := by linarith [dVal_pos]
            rw [abs_of_pos (by norm_num : (0 : ℚ) < 1 / 2),
                abs_of_neg (by norm_num : -(1 / 2 : ℚ) < 0),
                abs_of_pos (div_pos one_pos hd)]
            ring
  have h201 : 1 + 1 / dVal ≤ 201 / 100 := by
    unfold dVal deltaVal hVal; norm_num
  calc tNorm1 (SMat.mulVec v)
      = ∑ p : Fin 4 × Fin 4, |∑ q : Fin 4 × Fin 4, SMat p q * v q| := rfl
    _ ≤ ∑ p : Fin 4 × Fin 4, ∑ q : Fin 4 × Fin 4, |SMat p q| * |v q| := by
        refine Finset.sum_le_sum fun p _ => ?_
        refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
        refine Finset.sum_le_sum fun q _ => by rw [abs_mul]
    _ = ∑ q : Fin 4 × Fin 4, (∑ p : Fin 4 × Fin 4, |SMat p q|) * |v q| := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun q _ => (Finset.sum_mul _ _ _).symm
    _ ≤ ∑ q : Fin 4 × Fin 4, (201 / 100 : ℚ) * |v q| := by
        refine Finset.sum_le_sum fun q _ => ?_
        exact mul_le_mul_of_nonneg_right (le_trans (hcol q) h201) (abs_nonneg _)
    _ = (201 / 100 : ℚ) * tNorm1 v := (Finset.mul_sum _ _ _).symm

/-- `‖S(e ⊗ e) - e ⊗ e‖₁ ≤ 12 δ` (in fact `= δ + δ/d < 3 δ`). -/
lemma tNorm1_SMat_qe_sub :
    tNorm1 (SMat.mulVec (pureTensor qe qe) - pureTensor qe qe) ≤ 12 * deltaVal := by
  rw [SMat_mulVec_pureTensor]
  have h0 : qe * stdBasisElem 0 = ⟨1, 1, 0, 0⟩ := by ext <;> simp [qe]
  have h1 : qe * stdBasisElem 1 = ⟨dVal, 1, 0, 0⟩ := by ext <;> simp [qe, qi]
  have h2 : qe * stdBasisElem 2 = ⟨0, 0, 1, 1⟩ := by ext <;> simp [qe, qj]
  have h3 : qe * stdBasisElem 3 = ⟨0, 0, dVal, 1⟩ := by ext <;> simp [qe, qk]
  have hne : dVal ≠ 0 := dVal_ne_zero
  have hd : 0 < dVal := dVal_pos
  have hdel : 0 < deltaVal := deltaVal_pos
  have h1d : dVal = 1 - deltaVal := rfl
  unfold tNorm1
  rw [Fintype.sum_prod_type]
  simp only [Pi.sub_apply, Finset.sum_apply, Fin.sum_univ_four, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, omegaCoeff_0, omegaCoeff_1, omegaCoeff_2, omegaCoeff_3,
    h0, h1, h2, h3, pureTensor, toVec_0, toVec_1, toVec_2, toVec_3]
  simp only [qe, mul_zero, zero_mul, add_zero, zero_add, sub_zero, abs_zero]
  have e00 : 1 / 2 * (1 * 1) + 1 / (2 * dVal) * (dVal * dVal) - 1 * 1 = -(deltaVal / 2) := by
    field_simp [hne]; rw [h1d]; ring
  have e01 : 1 / 2 * (1 * 1) + 1 / (2 * dVal) * (dVal * 1) - 1 * 1 = 0 := by
    field_simp [hne]; ring
  have e10 : 1 / 2 * (1 * 1) + 1 / (2 * dVal) * (1 * dVal) - 1 * 1 = 0 := by
    field_simp [hne]; ring
  have e11 : 1 / 2 * (1 * 1) + 1 / (2 * dVal) * (1 * 1) - 1 * 1 = deltaVal / (2 * dVal) := by
    field_simp [hne]; rw [h1d]; ring
  have e22 : -(1 / 2) * (1 * 1) + 1 / (2 * dVal) * (dVal * dVal) = -(deltaVal / 2) := by
    field_simp [hne]; rw [h1d]; ring
  have e23 : -(1 / 2) * (1 * 1) + 1 / (2 * dVal) * (dVal * 1) = 0 := by
    field_simp [hne]; ring
  have e32 : -(1 / 2) * (1 * 1) + 1 / (2 * dVal) * (1 * dVal) = 0 := by
    field_simp [hne]; ring
  have e33 : -(1 / 2) * (1 * 1) + 1 / (2 * dVal) * (1 * 1) = deltaVal / (2 * dVal) := by
    field_simp [hne]; rw [h1d]; ring
  simp only [e00, e01, e10, e11, e22, e23, e32, e33, add_zero, zero_add, abs_zero, abs_neg]
  rw [abs_of_pos (by positivity : 0 < deltaVal / 2),
      abs_of_pos (by positivity : 0 < deltaVal / (2 * dVal))]
  have hhalf : (1 / 2 : ℚ) ≤ dVal := by unfold dVal deltaVal hVal; norm_num
  have hdiv : deltaVal / (2 * dVal) ≤ deltaVal := by
    rw [div_le_iff₀ (by linarith : 0 < 2 * dVal)]
    nlinarith
  linarith

/-! ### Bounds on `J_t⁻¹` and Inequality (8) -/

def cConst (t : ℚ) : ℚ := (1 + 1 / t) / 4

lemma abs_JInvMat_le {t : ℚ} (ht : 0 < t) (s r : Fin 4) :
    |JInvMat t s r| ≤ cConst t := by
  have hinv : 0 < t⁻¹ := by positivity
  unfold JInvMat cConst coords
  fin_cases s <;> fin_cases r <;>
    simp [qi, qj, qk, div_eq_mul_inv, abs_of_pos ht] <;>
    (try (rw [abs_le]; constructor)) <;> linarith

lemma coords_qe (t : ℚ) (s : Fin 4) : coords t qe s = 1 / 4 := by
  simp [coords, qe]

lemma abs_coords_le {t : ℚ} (ht : 0 < t) (x : Quat) (s : Fin 4) :
    |coords t x s| ≤ cConst t * qNorm1 x := by
  rw [coords_eq_mulVec, qNorm1_eq_sum_toVec]
  simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
  refine Finset.sum_le_sum fun r _ => ?_
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right (abs_JInvMat_le ht s r) (abs_nonneg _)

lemma abs_kron_JInvMat_mulVec_le {t : ℚ} (ht : 0 < t) (v : Fin 4 × Fin 4 → ℚ) (p : Fin 4 × Fin 4) :
    |((kron (JInvMat t) (JInvMat t)).mulVec v) p| ≤ (cConst t) ^ 2 * tNorm1 v := by
  simp only [Matrix.mulVec, dotProduct, kron, tNorm1, Finset.mul_sum]
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
  refine Finset.sum_le_sum fun q _ => ?_
  rw [abs_mul, abs_mul]
  have h1 := abs_JInvMat_le ht p.1 q.1
  have h2 := abs_JInvMat_le ht p.2 q.2
  have hc : 0 ≤ cConst t := by unfold cConst; positivity
  have hprod : |JInvMat t p.1 q.1| * |JInvMat t p.2 q.2| ≤ (cConst t) ^ 2 := by
    rw [sq]; exact mul_le_mul h1 h2 (abs_nonneg _) hc
  exact mul_le_mul_of_nonneg_right hprod (abs_nonneg _)

lemma kron_JInvMat_pureTensor_qe (t : ℚ) (p : Fin 4 × Fin 4) :
    ((kron (JInvMat t) (JInvMat t)).mulVec (pureTensor qe qe)) p = 1 / 16 := by
  simp only [Matrix.mulVec, dotProduct, kron, pureTensor, Fintype.sum_prod_type]
  have h1 : ∑ q1 : Fin 4, JInvMat t p.1 q1 * toVec qe q1 = 1 / 4 := by
    have := congr_fun (coords_eq_mulVec t qe) p.1
    rw [coords_qe] at this
    simpa [Matrix.mulVec, dotProduct] using this.symm
  have h2 : ∑ q2 : Fin 4, JInvMat t p.2 q2 * toVec qe q2 = 1 / 4 := by
    have := congr_fun (coords_eq_mulVec t qe) p.2
    rw [coords_qe] at this
    simpa [Matrix.mulVec, dotProduct] using this.symm
  calc ∑ q1 : Fin 4, ∑ q2 : Fin 4, JInvMat t p.1 q1 * JInvMat t p.2 q2 * (toVec qe q1 * toVec qe q2)
      = (∑ q1 : Fin 4, JInvMat t p.1 q1 * toVec qe q1) *
        (∑ q2 : Fin 4, JInvMat t p.2 q2 * toVec qe q2) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun q1 _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun q2 _ => by ring
    _ = 1 / 16 := by rw [h1, h2]; norm_num

/-- Equation (8): if `‖x - e‖₁, ‖y - e‖₁ ≤ w`, every entry of `(J_t⁻¹ ⊗ J_t⁻¹) S (x ⊗ y)`
is within `c_t² (2.01 (4w + w²) + 12 δ)` of `1/16`. -/
lemma ineq8 {t w : ℚ} (ht : 0 < t) (hw : 0 ≤ w) {x y : Quat}
    (hx : qNorm1 (x - qe) ≤ w) (hy : qNorm1 (y - qe) ≤ w) (p : Fin 4 × Fin 4) :
    |((kron (JInvMat t) (JInvMat t) * SMat).mulVec (pureTensor x y)) p - 1 / 16| ≤
      (cConst t) ^ 2 * (201 / 100 * (4 * w + w ^ 2) + 12 * deltaVal) := by
  have hdiff : pureTensor x y - pureTensor qe qe =
      pureTensor qe (y - qe) + pureTensor (x - qe) qe + pureTensor (x - qe) (y - qe) := by
    ext ⟨r1, r2⟩
    simp only [Pi.sub_apply, Pi.add_apply, pureTensor, map_sub]
    ring
  have hndiff : tNorm1 (pureTensor x y - pureTensor qe qe) ≤ 4 * w + w ^ 2 := by
    rw [hdiff]
    have h1 := tNorm1_add_le (pureTensor qe (y - qe) + pureTensor (x - qe) qe)
                             (pureTensor (x - qe) (y - qe))
    have h2 := tNorm1_add_le (pureTensor qe (y - qe)) (pureTensor (x - qe) qe)
    rw [tNorm1_pureTensor] at h1
    rw [tNorm1_pureTensor, tNorm1_pureTensor, qNorm1_qe] at h2
    have hnx := qNorm1_nonneg (x - qe)
    have hny := qNorm1_nonneg (y - qe)
    nlinarith
  have hSdiff : tNorm1 (SMat.mulVec (pureTensor x y) - pureTensor qe qe) ≤
      201 / 100 * (4 * w + w ^ 2) + 12 * deltaVal := by
    have hsplit : SMat.mulVec (pureTensor x y) - pureTensor qe qe =
        SMat.mulVec (pureTensor x y - pureTensor qe qe) +
        (SMat.mulVec (pureTensor qe qe) - pureTensor qe qe) := by
      ext q; simp [Matrix.mulVec_sub]
    rw [hsplit]
    have h1 := tNorm1_add_le (SMat.mulVec (pureTensor x y - pureTensor qe qe))
                             (SMat.mulVec (pureTensor qe qe) - pureTensor qe qe)
    have h2 := tNorm1_SMat_mulVec_le (pureTensor x y - pureTensor qe qe)
    have h3 := tNorm1_SMat_qe_sub
    linarith
  rw [← Matrix.mulVec_mulVec, ← kron_JInvMat_pureTensor_qe t p]
  have hsub : ((kron (JInvMat t) (JInvMat t)).mulVec (SMat.mulVec (pureTensor x y))) p -
      ((kron (JInvMat t) (JInvMat t)).mulVec (pureTensor qe qe)) p =
      ((kron (JInvMat t) (JInvMat t)).mulVec (SMat.mulVec (pureTensor x y) - pureTensor qe qe)) p := by
    simp [Matrix.mulVec_sub]
  rw [hsub]
  refine le_trans (abs_kron_JInvMat_mulVec_le ht _ p) ?_
  exact mul_le_mul_of_nonneg_left hSdiff (sq_nonneg _)

/-- Strict positivity of `RMat`. -/
lemma RMat_pos (p q : Fin 4 × Fin 4) : 0 < RMat p q := by
  have hcol : RMat p q =
      ((kron (JInvMat 1) (JInvMat 1) * SMat).mulVec (pureTensor (zVec etaVal q.1) (zVec etaVal q.2))) p := by
    unfold RMat
    simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct, kron, JMat, pureTensor]
  rw [hcol]
  have hz : ∀ c : Fin 4, qNorm1 (zVec etaVal c - qe) ≤ 3 * etaVal := by
    intro c; fin_cases c <;> simp [qNorm1, zVec, qe, etaVal] <;> norm_num
  have hb := ineq8 one_pos (by unfold etaVal; norm_num : (0 : ℚ) ≤ 3 * etaVal)
    (hz q.1) (hz q.2) p
  have hnum : (cConst 1) ^ 2 * (201 / 100 * (4 * (3 * etaVal) + (3 * etaVal) ^ 2) + 12 * deltaVal) < 1 / 16 := by
    unfold cConst etaVal deltaVal hVal; norm_num
  have hlt := lt_of_le_of_lt hb hnum
  linarith [(abs_lt.mp hlt).1]

/-! ### Inequality (9) and strict positivity of `KMat`, `N0Mat`, and `(K ⊗ K) R⁻¹` -/

lemma qNorm1_aElem_sub_qe (s : Fin 4) : qNorm1 (aElem s - qe) ≤ 3 * hVal := by
  fin_cases s <;> simp [qNorm1, aElem, zVec, qe, hVal] <;> norm_num

lemma qNorm1_bElem_sub_qe (t : Fin 4) : qNorm1 (bElem t - qe) ≤ 3 * hVal := by
  fin_cases t <;> simp [qNorm1, bElem, qe, dVal, deltaVal, hVal] <;> norm_num

lemma qNorm1_zVec_le {ρ : ℚ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (c : Fin 4) :
    qNorm1 (zVec ρ c) ≤ 5 := by
  fin_cases c <;> simp [qNorm1, zVec] <;>
    (have h1 : |ρ| = ρ := abs_of_nonneg hρ0
     have h2 : |1 + ρ| = 1 + ρ := abs_of_nonneg (by linarith)
     have h3 : |1 + -ρ| = 1 - ρ := by rw [abs_of_nonneg (by linarith)]; ring
     simp [h1, h2, h3]; linarith)

lemma qNorm1_eze_sub {ρ : ℚ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (c : Fin 4) :
    qNorm1 (qe * zVec ρ c * qe - (4 + 2 * ρ * signEps c) • qe) ≤ 9 * deltaVal := by
  have hd : dVal = 1 - deltaVal := rfl
  have hdel : 0 ≤ deltaVal := le_of_lt deltaVal_pos
  have hc0 : (qe * zVec ρ c * qe - (4 + 2 * ρ * signEps c) • qe).c0 =
      -(3 + 2 * ρ * signEps c) * deltaVal := by
    simp [qe, zVec, hd]; ring
  have hc1 : (qe * zVec ρ c * qe - (4 + 2 * ρ * signEps c) • qe).c1 =
      -(1 + ρ * signEps c) * deltaVal := by
    simp [qe, zVec, hd]; ring
  have hc2 : (qe * zVec ρ c * qe - (4 + 2 * ρ * signEps c) • qe).c2 =
      ρ * signNu c * deltaVal := by
    simp [qe, zVec, hd]; ring
  have hc3 : (qe * zVec ρ c * qe - (4 + 2 * ρ * signEps c) • qe).c3 =
      ρ * signEps c * signNu c * deltaVal := by
    simp [qe, zVec, hd]; ring
  unfold qNorm1
  rw [hc0, hc1, hc2, hc3]
  have ha1 : |2 * ρ + -3| = 3 - 2 * ρ := by rw [abs_of_nonpos (by linarith)]; ring
  have ha2 : |-(2 * ρ) + -3| = 3 + 2 * ρ := by rw [abs_of_nonpos (by linarith)]; ring
  have hb1 : |ρ + -1| = 1 - ρ := by rw [abs_of_nonpos (by linarith)]; ring
  have hb2 : |-ρ + -1| = 1 + ρ := by rw [abs_of_nonpos (by linarith)]; ring
  have hr : |ρ| = ρ := abs_of_nonneg hρ0
  fin_cases c <;>
    simp [abs_of_nonneg hdel, ha1, ha2, hb1, hb2, hr] <;>
    nlinarith

/-- Equation (9): `‖a_s z_c(ρ) b_t / m - e‖₁ ≤ 10⁻⁶` for `0 ≤ ρ ≤ 1`, `m = 4 + 2 ρ ε_c ≥ 2`. -/
lemma ineq9 {ρ : ℚ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (s t c : Fin 4) :
    let m := 4 + 2 * ρ * signEps c
    2 ≤ m ∧ qNorm1 ((1 / m) • (aElem s * zVec ρ c * bElem t) - qe) ≤ 1 / 1000000 := by
  intro m
  have hm : 2 ≤ m := by
    dsimp [m]; fin_cases c <;> simp <;> linarith
  refine ⟨hm, ?_⟩
  have hm_pos : 0 < m := by linarith
  have hrew : (1 / m) • (aElem s * zVec ρ c * bElem t) - qe =
      (1 / m) • ((qe * zVec ρ c * qe - m • qe) +
                 (aElem s - qe) * zVec ρ c * bElem t +
                 qe * zVec ρ c * (bElem t - qe)) := by
    ext <;> simp [smul_c0, smul_c1, smul_c2, smul_c3, add_c0, add_c1, add_c2, add_c3,
      sub_c0, sub_c1, sub_c2, sub_c3, mul_c0, mul_c1, mul_c2, mul_c3] <;>
      field_simp [ne_of_gt hm_pos] <;> ring
  rw [hrew, qNorm1_smul, abs_of_pos (by positivity : 0 < 1 / m)]
  have hb_norm : qNorm1 (bElem t) ≤ 2 + 3 * hVal := by
    have : bElem t = qe + (bElem t - qe) := by abel
    rw [this]
    have := qNorm1_add_le qe (bElem t - qe)
    linarith [qNorm1_qe, qNorm1_bElem_sub_qe t]
  have hz : qNorm1 (zVec ρ c) ≤ 5 := qNorm1_zVec_le hρ0 hρ1 c
  have ha : qNorm1 (aElem s - qe) ≤ 3 * hVal := qNorm1_aElem_sub_qe s
  have hb : qNorm1 (bElem t - qe) ≤ 3 * hVal := qNorm1_bElem_sub_qe t
  have hterm1 : qNorm1 (qe * zVec ρ c * qe - m • qe) ≤ 9 * deltaVal :=
    qNorm1_eze_sub hρ0 hρ1 c
  have hterm2 : qNorm1 ((aElem s - qe) * zVec ρ c * bElem t) ≤ (3 * hVal) * 5 * (2 + 3 * hVal) := by
    have t1 := qNorm1_mul_le ((aElem s - qe) * zVec ρ c) (bElem t)
    have t2 := qNorm1_mul_le (aElem s - qe) (zVec ρ c)
    have hn1 := qNorm1_nonneg (aElem s - qe)
    have hn2 := qNorm1_nonneg (zVec ρ c)
    have hn3 := qNorm1_nonneg (bElem t)
    have hn12 := qNorm1_nonneg ((aElem s - qe) * zVec ρ c)
    have hhh : 0 ≤ 3 * hVal := by positivity [hVal_pos]
    have t3 : qNorm1 ((aElem s - qe) * zVec ρ c) ≤ (3 * hVal) * 5 := by nlinarith
    nlinarith
  have hterm3 : qNorm1 (qe * zVec ρ c * (bElem t - qe)) ≤ 2 * 5 * (3 * hVal) := by
    have t1 := qNorm1_mul_le (qe * zVec ρ c) (bElem t - qe)
    have t2 := qNorm1_mul_le qe (zVec ρ c)
    rw [qNorm1_qe] at t2
    have hn2 := qNorm1_nonneg (zVec ρ c)
    have hn3 := qNorm1_nonneg (bElem t - qe)
    nlinarith
  have hsum : qNorm1 ((qe * zVec ρ c * qe - m • qe) +
      (aElem s - qe) * zVec ρ c * bElem t + qe * zVec ρ c * (bElem t - qe)) ≤
      9 * deltaVal + (3 * hVal) * 5 * (2 + 3 * hVal) + 2 * 5 * (3 * hVal) := by
    have s1 := qNorm1_add_le ((qe * zVec ρ c * qe - m • qe) + (aElem s - qe) * zVec ρ c * bElem t)
                             (qe * zVec ρ c * (bElem t - qe))
    have s2 := qNorm1_add_le (qe * zVec ρ c * qe - m • qe) ((aElem s - qe) * zVec ρ c * bElem t)
    linarith
  have hinv_le : 1 / m ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hm
  have hsum_nn := qNorm1_nonneg ((qe * zVec ρ c * qe - m • qe) +
      (aElem s - qe) * zVec ρ c * bElem t + qe * zVec ρ c * (bElem t - qe))
  have hnum : (1 / 2 : ℚ) * (9 * deltaVal + 3 * hVal * 5 * (2 + 3 * hVal) + 2 * 5 * (3 * hVal)) ≤
      1 / 1000000 := by
    unfold deltaVal hVal; norm_num
  nlinarith

lemma opMat_pos_of_rho {ρ : ℚ} (hρ_lo : etaVal ≤ ρ) (hρ_hi : ρ ≤ 1) (s t r c : Fin 4) :
    0 < opMat ρ (aElem s) (bElem t) r c := by
  have hρ0 : 0 < ρ := lt_of_lt_of_le etaVal_pos hρ_lo
  obtain ⟨hm, h9⟩ := ineq9 (le_of_lt hρ0) hρ_hi s t c
  have hm_pos : 0 < 4 + 2 * ρ * signEps c := by linarith
  set m := 4 + 2 * ρ * signEps c
  set x := (1 / m) • (aElem s * zVec ρ c * bElem t)
  have hdiff : coords ρ x r - 1 / 4 = coords ρ (x - qe) r := by
    rw [← coords_qe ρ r]
    change coordsLin ρ r x - coordsLin ρ r qe = coordsLin ρ r (x - qe)
    rw [map_sub]
  have hc_le : cConst ρ ≤ 33 := by
    unfold cConst
    have h1 : 1 / ρ ≤ 1 / etaVal := one_div_le_one_div_of_le etaVal_pos hρ_lo
    unfold etaVal at h1
    linarith
  have habs : |coords ρ x r - 1 / 4| ≤ 33 / 1000000 := by
    rw [hdiff]
    have h1 := abs_coords_le hρ0 (x - qe) r
    have hnn := qNorm1_nonneg (x - qe)
    nlinarith
  have hxpos : 0 < coords ρ x r := by
    have := (abs_le.mp habs).1; linarith
  have hscale : opMat ρ (aElem s) (bElem t) r c = m * coords ρ x r := by
    change coordsLin ρ r (aElem s * zVec ρ c * bElem t) =
      m * coordsLin ρ r ((1 / m) • (aElem s * zVec ρ c * bElem t))
    rw [map_smul, smul_eq_mul]
    field_simp [ne_of_gt hm_pos]
  rw [hscale]
  exact mul_pos hm_pos hxpos

lemma KMat_pos (s t r c : Fin 4) : 0 < KMat s t r c :=
  opMat_pos_of_rho le_rfl (by unfold etaVal; norm_num) s t r c

lemma N0Mat_pos (s t r c : Fin 4) : 0 < N0Mat s t r c :=
  opMat_pos_of_rho (by unfold etaVal; norm_num) le_rfl s t r c

lemma KMat_kron_RInvMat_pos (s t u v : Fin 4) (p q : Fin 4 × Fin 4) :
    0 < (kron (KMat s t) (KMat v u) * RInvMat) p q := by
  rw [KMat_kron_mul_RInvMat]
  obtain ⟨hm1, h9_1⟩ := ineq9 (by norm_num : (0 : ℚ) ≤ 1) le_rfl s u q.1
  obtain ⟨hm2, h9_2⟩ := ineq9 (by norm_num : (0 : ℚ) ≤ 1) le_rfl v t q.2
  set m1 := 4 + 2 * (1 : ℚ) * signEps q.1
  set m2 := 4 + 2 * (1 : ℚ) * signEps q.2
  have hm1_pos : 0 < m1 := by linarith
  have hm2_pos : 0 < m2 := by linarith
  set x1 := (1 / m1) • (aElem s * zVec 1 q.1 * bElem u)
  set x2 := (1 / m2) • (aElem v * zVec 1 q.2 * bElem t)
  have hcol : (kron (JInvMat etaVal) (JInvMat etaVal) * SMat *
      kron (lrMat (aElem s) (bElem u) * JMat 1) (lrMat (aElem v) (bElem t) * JMat 1)) p q =
      (m1 * m2) * ((kron (JInvMat etaVal) (JInvMat etaVal) * SMat).mulVec (pureTensor x1 x2)) p := by
    have hvec1 : ∀ r1, (lrMat (aElem s) (bElem u) * JMat 1) r1 q.1 = m1 * toVec x1 r1 := by
      intro r1
      have htv : toVec (aElem s * zVec 1 q.1 * bElem u) r1 =
          ((lrMat (aElem s) (bElem u)).mulVec (toVec (zVec 1 q.1))) r1 :=
        congr_fun (toVec_mul_eq (aElem s) (bElem u) (zVec 1 q.1)) r1
      have hjm : (lrMat (aElem s) (bElem u) * JMat 1) r1 q.1 =
          ((lrMat (aElem s) (bElem u)).mulVec (toVec (zVec 1 q.1))) r1 := by
        simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, JMat]
      rw [hjm, ← htv]
      dsimp [x1]; rw [map_smul]; simp only [Pi.smul_apply, smul_eq_mul]
      field_simp [ne_of_gt hm1_pos]
    have hvec2 : ∀ r2, (lrMat (aElem v) (bElem t) * JMat 1) r2 q.2 = m2 * toVec x2 r2 := by
      intro r2
      have htv : toVec (aElem v * zVec 1 q.2 * bElem t) r2 =
          ((lrMat (aElem v) (bElem t)).mulVec (toVec (zVec 1 q.2))) r2 :=
        congr_fun (toVec_mul_eq (aElem v) (bElem t) (zVec 1 q.2)) r2
      have hjm : (lrMat (aElem v) (bElem t) * JMat 1) r2 q.2 =
          ((lrMat (aElem v) (bElem t)).mulVec (toVec (zVec 1 q.2))) r2 := by
        simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, JMat]
      rw [hjm, ← htv]
      dsimp [x2]; rw [map_smul]; simp only [Pi.smul_apply, smul_eq_mul]
      field_simp [ne_of_gt hm2_pos]
    change ∑ k : Fin 4 × Fin 4,
      (kron (JInvMat etaVal) (JInvMat etaVal) * SMat) p k *
        ((lrMat (aElem s) (bElem u) * JMat 1) k.1 q.1 * (lrMat (aElem v) (bElem t) * JMat 1) k.2 q.2) =
      (m1 * m2) * ∑ k : Fin 4 × Fin 4,
        (kron (JInvMat etaVal) (JInvMat etaVal) * SMat) p k * (toVec x1 k.1 * toVec x2 k.2)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hvec1 k.1, hvec2 k.2]; ring
  rw [hcol]
  have hb := ineq8 etaVal_pos (by norm_num : (0 : ℚ) ≤ 1 / 1000000) h9_1 h9_2 p
  have hnum : (cConst etaVal) ^ 2 *
      (201 / 100 * (4 * (1 / 1000000) + (1 / 1000000) ^ 2) + 12 * deltaVal) < 1 / 16 := by
    unfold cConst etaVal deltaVal hVal; norm_num
  have hlt := lt_of_le_of_lt hb hnum
  have hpos : 0 < ((kron (JInvMat etaVal) (JInvMat etaVal) * SMat).mulVec (pureTensor x1 x2)) p := by
    linarith [(abs_lt.mp hlt).1]
  exact mul_pos (mul_pos hm1_pos hm2_pos) hpos

/-! ### Clearing denominators to positive integer matrices `M, N, U, V, W` -/

lemma exists_nat_of_den_dvd {L : ℕ} {q : ℚ} (hL : 0 < L) (hdvd : q.den ∣ L) (hq : 0 < q) :
    ∃ n : ℕ, 0 < n ∧ (n : ℚ) = (L : ℚ) * q := by
  obtain ⟨k, hk⟩ := hdvd
  have hmul : (L : ℚ) * q = ((k * q.num : ℤ) : ℚ) := by
    rw [hk]; push_cast
    have hqden : (q.den : ℚ) * q = (q.num : ℚ) := by
      have := q.mul_den_eq_num; linarith
    calc (q.den : ℚ) * (k : ℚ) * q = (k : ℚ) * ((q.den : ℚ) * q) := by ring
      _ = (k : ℚ) * (q.num : ℚ) := by rw [hqden]
  have hpos_q : (0 : ℚ) < ((k * q.num : ℤ) : ℚ) := by
    rw [← hmul]; exact mul_pos (by exact_mod_cast hL) hq
  have hpos_z : (0 : ℤ) < k * q.num := by exact_mod_cast hpos_q
  refine ⟨(k * q.num).toNat, by omega, ?_⟩
  rw [hmul]
  have : ((k * q.num).toNat : ℤ) = k * q.num := Int.toNat_of_nonneg (le_of_lt hpos_z)
  exact_mod_cast this

lemma exists_int_of_den_dvd {L : ℕ} {q : ℚ} (hdvd : q.den ∣ L) :
    ∃ z : ℤ, (z : ℚ) = (L : ℚ) * q := by
  obtain ⟨k, hk⟩ := hdvd
  refine ⟨k * q.num, ?_⟩
  rw [hk]; push_cast
  have hqden : (q.den : ℚ) * q = (q.num : ℚ) := by
    have := q.mul_den_eq_num; linarith
  calc (k : ℚ) * (q.num : ℚ) = (k : ℚ) * ((q.den : ℚ) * q) := by rw [hqden]
    _ = (q.den : ℚ) * (k : ℚ) * q := by ring

lemma exists_common_den {α : Type*} [Fintype α] (f : α → ℚ) :
    ∃ L : ℕ, 0 < L ∧ ∀ a : α, (f a).den ∣ L := by
  refine ⟨∏ a : α, (f a).den, ?_, ?_⟩
  · exact Finset.prod_pos fun a _ => (f a).pos
  · exact fun a => Finset.dvd_prod_of_mem _ (Finset.mem_univ a)

lemma exists_LVal :
    ∃ L : ℕ, 0 < L ∧
      (∀ s t r c : Fin 4, (KMat s t r c).den ∣ L) ∧
      (∀ s t r c : Fin 4, (N0Mat s t r c).den ∣ L) ∧
      (∀ p q : Fin 4 × Fin 4, (RMat p q).den ∣ L) ∧
      (∀ p q : Fin 4 × Fin 4, (RInvMat p q).den ∣ L) := by
  obtain ⟨L1, hL1, hd1⟩ := exists_common_den (fun x : Fin 4 × Fin 4 × Fin 4 × Fin 4 => KMat x.1 x.2.1 x.2.2.1 x.2.2.2)
  obtain ⟨L2, hL2, hd2⟩ := exists_common_den (fun x : Fin 4 × Fin 4 × Fin 4 × Fin 4 => N0Mat x.1 x.2.1 x.2.2.1 x.2.2.2)
  obtain ⟨L3, hL3, hd3⟩ := exists_common_den (fun x : (Fin 4 × Fin 4) × (Fin 4 × Fin 4) => RMat x.1 x.2)
  obtain ⟨L4, hL4, hd4⟩ := exists_common_den (fun x : (Fin 4 × Fin 4) × (Fin 4 × Fin 4) => RInvMat x.1 x.2)
  refine ⟨L1 * L2 * L3 * L4, by positivity, ?_, ?_, ?_, ?_⟩
  · intro s t r c
    exact dvd_trans (hd1 (s, t, r, c)) ⟨L2 * L3 * L4, by ring⟩
  · intro s t r c
    exact dvd_trans (hd2 (s, t, r, c)) ⟨L1 * L3 * L4, by ring⟩
  · intro p q
    exact dvd_trans (hd3 (p, q)) ⟨L1 * L2 * L4, by ring⟩
  · intro p q
    exact dvd_trans (hd4 (p, q)) ⟨L1 * L2 * L3, by ring⟩

/-- Common positive integer denominator `L` clearing all denominators of `K`, `N⁰`, `R`, `R⁻¹`. -/
noncomputable def LVal : ℕ := exists_LVal.choose

lemma LVal_pos : 0 < LVal := exists_LVal.choose_spec.1

lemma KMat_den_dvd_LVal (s t r c : Fin 4) : (KMat s t r c).den ∣ LVal :=
  exists_LVal.choose_spec.2.1 s t r c

lemma N0Mat_den_dvd_LVal (s t r c : Fin 4) : (N0Mat s t r c).den ∣ LVal :=
  exists_LVal.choose_spec.2.2.1 s t r c

lemma RMat_den_dvd_LVal (p q : Fin 4 × Fin 4) : (RMat p q).den ∣ LVal :=
  exists_LVal.choose_spec.2.2.2.1 p q

lemma RInvMat_den_dvd_LVal (p q : Fin 4 × Fin 4) : (RInvMat p q).den ∣ LVal :=
  exists_LVal.choose_spec.2.2.2.2 p q

noncomputable def K1Mat (s t : Fin 4) : Matrix (Fin 4) (Fin 4) ℕ :=
  fun r c => (exists_nat_of_den_dvd LVal_pos (KMat_den_dvd_LVal s t r c) (KMat_pos s t r c)).choose

lemma K1Mat_pos (s t r c : Fin 4) : 0 < K1Mat s t r c :=
  (exists_nat_of_den_dvd LVal_pos (KMat_den_dvd_LVal s t r c) (KMat_pos s t r c)).choose_spec.1

lemma K1Mat_cast (s t r c : Fin 4) : ((K1Mat s t r c : ℕ) : ℚ) = (LVal : ℚ) * KMat s t r c :=
  (exists_nat_of_den_dvd LVal_pos (KMat_den_dvd_LVal s t r c) (KMat_pos s t r c)).choose_spec.2

noncomputable def MMat (s t : Fin 4) : Matrix (Fin 4) (Fin 4) ℕ :=
  fun r c => LVal * K1Mat s t r c

lemma MMat_pos (s t r c : Fin 4) : 0 < MMat s t r c :=
  Nat.mul_pos LVal_pos (K1Mat_pos s t r c)

lemma MMat_cast (s t r c : Fin 4) : ((MMat s t r c : ℕ) : ℚ) = (LVal : ℚ) ^ 2 * KMat s t r c := by
  simp only [MMat, Nat.cast_mul, K1Mat_cast]; ring

noncomputable def N1Mat (s t : Fin 4) : Matrix (Fin 4) (Fin 4) ℕ :=
  fun r c => (exists_nat_of_den_dvd LVal_pos (N0Mat_den_dvd_LVal s t r c) (N0Mat_pos s t r c)).choose

lemma N1Mat_pos (s t r c : Fin 4) : 0 < N1Mat s t r c :=
  (exists_nat_of_den_dvd LVal_pos (N0Mat_den_dvd_LVal s t r c) (N0Mat_pos s t r c)).choose_spec.1

lemma N1Mat_cast (s t r c : Fin 4) : ((N1Mat s t r c : ℕ) : ℚ) = (LVal : ℚ) * N0Mat s t r c :=
  (exists_nat_of_den_dvd LVal_pos (N0Mat_den_dvd_LVal s t r c) (N0Mat_pos s t r c)).choose_spec.2

noncomputable def NMat (s t : Fin 4) : Matrix (Fin 4) (Fin 4) ℕ :=
  fun r c => LVal * N1Mat s t r c

lemma NMat_pos (s t r c : Fin 4) : 0 < NMat s t r c :=
  Nat.mul_pos LVal_pos (N1Mat_pos s t r c)

lemma NMat_cast (s t r c : Fin 4) : ((NMat s t r c : ℕ) : ℚ) = (LVal : ℚ) ^ 2 * N0Mat s t r c := by
  simp only [NMat, Nat.cast_mul, N1Mat_cast]; ring

noncomputable def UMat : Matrix (Fin 4 × Fin 4) (Fin 4 × Fin 4) ℕ :=
  fun p q => (exists_nat_of_den_dvd LVal_pos (RMat_den_dvd_LVal p q) (RMat_pos p q)).choose

lemma UMat_pos (p q : Fin 4 × Fin 4) : 0 < UMat p q :=
  (exists_nat_of_den_dvd LVal_pos (RMat_den_dvd_LVal p q) (RMat_pos p q)).choose_spec.1

lemma UMat_cast (p q : Fin 4 × Fin 4) : ((UMat p q : ℕ) : ℚ) = (LVal : ℚ) * RMat p q :=
  (exists_nat_of_den_dvd LVal_pos (RMat_den_dvd_LVal p q) (RMat_pos p q)).choose_spec.2

noncomputable def UInvInt : Matrix (Fin 4 × Fin 4) (Fin 4 × Fin 4) ℤ :=
  fun p q => (exists_int_of_den_dvd (RInvMat_den_dvd_LVal p q)).choose

lemma UInvInt_cast (p q : Fin 4 × Fin 4) : ((UInvInt p q : ℤ) : ℚ) = (LVal : ℚ) * RInvMat p q :=
  (exists_int_of_den_dvd (RInvMat_den_dvd_LVal p q)).choose_spec

lemma VMat_entry_exists (s t u v : Fin 4) (p q : Fin 4 × Fin 4) :
    ∃ n : ℕ, 0 < n ∧ (n : ℚ) = (LVal : ℚ) ^ 3 * (kron (KMat s t) (KMat v u) * RInvMat) p q := by
  let z : ℤ := ∑ k : Fin 4 × Fin 4, ((K1Mat s t p.1 k.1 : ℤ) * (K1Mat v u p.2 k.2 : ℤ)) * UInvInt k q
  have hz : (z : ℚ) = (LVal : ℚ) ^ 3 * (kron (KMat s t) (KMat v u) * RInvMat) p q := by
    dsimp [z]
    simp only [Int.cast_sum, Int.cast_mul, Int.cast_natCast, K1Mat_cast, UInvInt_cast,
      Matrix.mul_apply, kron, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => by ring
  have hpos_q : (0 : ℚ) < (z : ℚ) := by
    rw [hz]
    exact mul_pos (pow_pos (by exact_mod_cast LVal_pos) 3) (KMat_kron_RInvMat_pos s t u v p q)
  have hpos_z : (0 : ℤ) < z := by exact_mod_cast hpos_q
  refine ⟨z.toNat, by omega, ?_⟩
  rw [← hz]
  have : (z.toNat : ℤ) = z := Int.toNat_of_nonneg (le_of_lt hpos_z)
  exact_mod_cast this

noncomputable def VMat (s t u v : Fin 4) : Matrix (Fin 4 × Fin 4) (Fin 4 × Fin 4) ℕ :=
  fun p q => (VMat_entry_exists s t u v p q).choose

lemma VMat_pos (s t u v : Fin 4) (p q : Fin 4 × Fin 4) : 0 < VMat s t u v p q :=
  (VMat_entry_exists s t u v p q).choose_spec.1

lemma VMat_cast (s t u v : Fin 4) (p q : Fin 4 × Fin 4) :
    ((VMat s t u v p q : ℕ) : ℚ) = (LVal : ℚ) ^ 3 * (kron (KMat s t) (KMat v u) * RInvMat) p q :=
  (VMat_entry_exists s t u v p q).choose_spec.2

/-- Equation (7a): `V_{stuv} U = M_{st} ⊗ M_{vu}` in `ℕ`. -/
lemma VMat_mul_UMat (s t u v : Fin 4) :
    VMat s t u v * UMat = kron (MMat s t) (MMat v u) := by
  ext p q
  suffices h : (((VMat s t u v * UMat) p q : ℕ) : ℚ) = ((kron (MMat s t) (MMat v u) p q : ℕ) : ℚ) by
    exact_mod_cast h
  rw [Matrix.mul_apply, kron]
  simp only [Nat.cast_sum, Nat.cast_mul, VMat_cast, UMat_cast, MMat_cast]
  have h1 : (∑ k : Fin 4 × Fin 4,
      (LVal : ℚ) ^ 3 * (kron (KMat s t) (KMat v u) * RInvMat) p k * ((LVal : ℚ) * RMat k q)) =
      (LVal : ℚ) ^ 4 * ((kron (KMat s t) (KMat v u) * RInvMat * RMat) p q) := by
    conv_rhs => rw [Matrix.mul_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => by ring
  rw [h1, Matrix.mul_assoc, RInvMat_mul_RMat, Matrix.mul_one]
  simp only [kron]; ring

/-- Equation (7b): `U V_{stuv} = N_{su} ⊗ N_{vt}` in `ℕ`. -/
lemma UMat_mul_VMat (s t u v : Fin 4) :
    UMat * VMat s t u v = kron (NMat s u) (NMat v t) := by
  ext p q
  suffices h : (((UMat * VMat s t u v) p q : ℕ) : ℚ) = ((kron (NMat s u) (NMat v t) p q : ℕ) : ℚ) by
    exact_mod_cast h
  rw [Matrix.mul_apply, kron]
  simp only [Nat.cast_sum, Nat.cast_mul, VMat_cast, UMat_cast, NMat_cast]
  have h1 : (∑ k : Fin 4 × Fin 4,
      (LVal : ℚ) * RMat p k * ((LVal : ℚ) ^ 3 * (kron (KMat s t) (KMat v u) * RInvMat) k q)) =
      (LVal : ℚ) ^ 4 * ((RMat * (kron (KMat s t) (KMat v u) * RInvMat)) p q) := by
    conv_rhs => rw [Matrix.mul_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => by ring
  rw [h1, ← Matrix.mul_assoc, RMat_conj_KMat]
  simp only [kron]; ring

/-! ### Diagonal sum `H`, trace `λ`, and column matrix `W = o ⊗ r` -/

noncomputable def HMat : Matrix (Fin 4) (Fin 4) ℕ := ∑ s : Fin 4, MMat s s
noncomputable def lambdaVal : ℕ := Matrix.trace HMat

lemma HMat_cast (r c : Fin 4) : ((HMat r c : ℕ) : ℚ) = (LVal : ℚ) ^ 2 * H0Mat r c := by
  simp only [HMat, H0Mat, Matrix.sum_apply, Nat.cast_sum, MMat_cast, Finset.mul_sum]

lemma lambdaVal_cast : (lambdaVal : ℚ) = (LVal : ℚ) ^ 2 * (8 * (1 + dVal)) := by
  unfold lambdaVal
  simp only [Matrix.trace, Matrix.diag, Nat.cast_sum, HMat_cast, ← Finset.mul_sum]
  have htr : ∑ i : Fin 4, H0Mat i i = 8 * (1 + dVal) := trace_H0Mat
  rw [htr]

lemma lambdaVal_pos : 0 < lambdaVal := by
  have hq : (0 : ℚ) < (lambdaVal : ℚ) := by
    rw [lambdaVal_cast]
    have hL : (0 : ℚ) < LVal := by exact_mod_cast LVal_pos
    have hd : (0 : ℚ) < dVal := dVal_pos
    positivity
  exact_mod_cast hq

lemma HMat_sq : HMat * HMat = lambdaVal • HMat := by
  ext r c
  suffices h : (((HMat * HMat) r c : ℕ) : ℚ) = (((lambdaVal • HMat) r c : ℕ) : ℚ) by
    exact_mod_cast h
  simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, Nat.cast_sum, Nat.cast_mul,
    HMat_cast, lambdaVal_cast]
  have h1 : (∑ k : Fin 4, (LVal : ℚ) ^ 2 * H0Mat r k * ((LVal : ℚ) ^ 2 * H0Mat k c)) =
      (LVal : ℚ) ^ 4 * ((H0Mat * H0Mat) r c) := by
    simp only [Matrix.mul_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => by ring
  rw [h1, H0Mat_sq]
  simp only [Matrix.smul_apply, smul_eq_mul]; ring

lemma HMat_pow (l : ℕ) (hl : 1 ≤ l) : HMat ^ l = (lambdaVal ^ (l - 1)) • HMat := by
  induction l with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => simp
    | succ m =>
      rw [pow_succ, ih (by omega), Matrix.smul_mul, HMat_sq, smul_smul]
      simp [pow_succ]

lemma trace_HMat_pow (l : ℕ) (hl : 1 ≤ l) : Matrix.trace (HMat ^ l) = lambdaVal ^ l := by
  rw [HMat_pow l hl, Matrix.trace_smul, smul_eq_mul]
  change lambdaVal ^ (l - 1) * lambdaVal = lambdaVal ^ l
  cases l with
  | zero => omega
  | succ k => simp [pow_succ]

noncomputable def WMat : Matrix (Fin 4 × Fin 4) (Fin 4 × Fin 4) ℕ :=
  ∑ s : Fin 4, ∑ u : Fin 4, kron (NMat s u) (NMat u s)

lemma WMat_cast (p q : Fin 4 × Fin 4) :
    ((WMat p q : ℕ) : ℚ) = (LVal : ℚ) ^ 4 * W0Mat p q := by
  simp only [WMat, W0Mat, Matrix.sum_apply, kron, Nat.cast_sum, Nat.cast_mul, NMat_cast,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun u _ => by ring

lemma WMat_pos (p q : Fin 4 × Fin 4) : 0 < WMat p q := by
  unfold WMat
  simp only [Matrix.sum_apply]
  have h0 : 0 < kron (NMat 0 0) (NMat 0 0) p q :=
    Nat.mul_pos (NMat_pos 0 0 p.1 q.1) (NMat_pos 0 0 p.2 q.2)
  have hle : kron (NMat 0 0) (NMat 0 0) p q ≤
      ∑ u : Fin 4, kron (NMat 0 u) (NMat u 0) p q :=
    Finset.single_le_sum (f := fun u => kron (NMat 0 u) (NMat u 0) p q)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ 0)
  have hle2 : ∑ u : Fin 4, kron (NMat 0 u) (NMat u 0) p q ≤
      ∑ s : Fin 4, ∑ u : Fin 4, kron (NMat s u) (NMat u s) p q :=
    Finset.single_le_sum (f := fun s => ∑ u : Fin 4, kron (NMat s u) (NMat u s) p q)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ 0)
  omega

lemma WMat_rank_one (p₁ q₁ p₂ q₂ : Fin 4 × Fin 4) :
    WMat p₁ q₁ * WMat p₂ q₂ = WMat p₁ q₂ * WMat p₂ q₁ := by
  suffices h : ((WMat p₁ q₁ * WMat p₂ q₂ : ℕ) : ℚ) = ((WMat p₁ q₂ * WMat p₂ q₁ : ℕ) : ℚ) by
    exact_mod_cast h
  simp only [Nat.cast_mul, WMat_cast]
  have := W0Mat_rank_one p₁ q₁ p₂ q₂
  linear_combination (LVal : ℚ) ^ 8 * this

/-! ### Rank-1 positive integer factorization `W[p, q] = o_p * r_q` -/

noncomputable def wRowGcd0 : ℕ := Finset.univ.gcd (fun q : Fin 4 × Fin 4 => WMat (0, 0) q)

lemma wRowGcd0_pos : 0 < wRowGcd0 := by
  unfold wRowGcd0
  by_contra h0
  have hz : Finset.univ.gcd (fun q : Fin 4 × Fin 4 => WMat (0, 0) q) = 0 := by omega
  have hmem := (Finset.gcd_eq_zero_iff.mp hz) (0, 0) (Finset.mem_univ _)
  exact Nat.ne_of_gt (WMat_pos (0, 0) (0, 0)) hmem

noncomputable def inDeg (q : Fin 4 × Fin 4) : ℕ := WMat (0, 0) q / wRowGcd0

lemma wRowGcd0_mul_inDeg (q : Fin 4 × Fin 4) : wRowGcd0 * inDeg q = WMat (0, 0) q :=
  Nat.mul_div_cancel' (Finset.gcd_dvd (Finset.mem_univ q))

lemma inDeg_pos (q : Fin 4 × Fin 4) : 0 < inDeg q := by
  have h := wRowGcd0_mul_inDeg q
  have hw := WMat_pos (0, 0) q
  by_contra h0
  have hz : inDeg q = 0 := by omega
  rw [hz, mul_zero] at h
  omega

lemma gcd_inDeg_eq_one : Finset.univ.gcd inDeg = 1 := by
  have hmul : wRowGcd0 * Finset.univ.gcd inDeg = wRowGcd0 := by
    calc wRowGcd0 * Finset.univ.gcd inDeg
        = normalize wRowGcd0 * Finset.univ.gcd inDeg := by rw [normalize_eq]
      _ = Finset.univ.gcd (fun q => wRowGcd0 * inDeg q) := Finset.gcd_mul_left.symm
      _ = Finset.univ.gcd (fun q => WMat (0, 0) q) := by
            refine Finset.gcd_congr rfl fun q _ => wRowGcd0_mul_inDeg q
      _ = wRowGcd0 := rfl
  exact Nat.eq_of_mul_eq_mul_left wRowGcd0_pos (by rw [hmul, mul_one])

lemma inDeg0_dvd_WMat (p : Fin 4 × Fin 4) : inDeg (0, 0) ∣ WMat p (0, 0) := by
  have hdiv : ∀ q : Fin 4 × Fin 4, inDeg (0, 0) ∣ WMat p (0, 0) * inDeg q := by
    intro q
    have h1 : WMat p q * WMat (0, 0) (0, 0) = WMat p (0, 0) * WMat (0, 0) q :=
      WMat_rank_one p q (0, 0) (0, 0)
    rw [← wRowGcd0_mul_inDeg (0, 0), ← wRowGcd0_mul_inDeg q] at h1
    have h2 : wRowGcd0 * (WMat p q * inDeg (0, 0)) = wRowGcd0 * (WMat p (0, 0) * inDeg q) := by
      linarith
    have h3 : WMat p q * inDeg (0, 0) = WMat p (0, 0) * inDeg q :=
      Nat.eq_of_mul_eq_mul_left wRowGcd0_pos h2
    exact ⟨WMat p q, by linarith⟩
  have hgcd : inDeg (0, 0) ∣ Finset.univ.gcd (fun q => WMat p (0, 0) * inDeg q) :=
    Finset.dvd_gcd (fun q _ => hdiv q)
  have hrew : Finset.univ.gcd (fun q => WMat p (0, 0) * inDeg q) = WMat p (0, 0) := by
    rw [Finset.gcd_mul_left, gcd_inDeg_eq_one, mul_one, normalize_eq]
  rwa [hrew] at hgcd

noncomputable def outDeg (p : Fin 4 × Fin 4) : ℕ := WMat p (0, 0) / inDeg (0, 0)

lemma outDeg_pos (p : Fin 4 × Fin 4) : 0 < outDeg p := by
  have h := Nat.mul_div_cancel' (inDeg0_dvd_WMat p)
  have hw := WMat_pos p (0, 0)
  by_contra h0
  have hz : outDeg p = 0 := by omega
  change WMat p (0, 0) / inDeg (0, 0) = 0 at hz
  rw [hz, mul_zero] at h
  omega

/-- Equation (11) matrix factorization: `W[p, q] = o_p * r_q`. -/
lemma WMat_eq_outDeg_mul_inDeg (p q : Fin 4 × Fin 4) :
    WMat p q = outDeg p * inDeg q := by
  have h1 : WMat p q * WMat (0, 0) (0, 0) = WMat p (0, 0) * WMat (0, 0) q :=
    WMat_rank_one p q (0, 0) (0, 0)
  rw [← wRowGcd0_mul_inDeg (0, 0), ← wRowGcd0_mul_inDeg q] at h1
  have h2 : WMat p q * inDeg (0, 0) = WMat p (0, 0) * inDeg q :=
    Nat.eq_of_mul_eq_mul_left wRowGcd0_pos (by linarith)
  have h3 : inDeg (0, 0) * outDeg p = WMat p (0, 0) :=
    Nat.mul_div_cancel' (inDeg0_dvd_WMat p)
  have h4 : inDeg (0, 0) * WMat p q = inDeg (0, 0) * (outDeg p * inDeg q) := by
    calc inDeg (0, 0) * WMat p q = WMat p q * inDeg (0, 0) := by ring
      _ = WMat p (0, 0) * inDeg q := h2
      _ = (inDeg (0, 0) * outDeg p) * inDeg q := by rw [← h3]
      _ = inDeg (0, 0) * (outDeg p * inDeg q) := by ring
  exact Nat.eq_of_mul_eq_mul_left (inDeg_pos (0, 0)) h4

end RevCA
