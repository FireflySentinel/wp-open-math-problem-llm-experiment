import Mathlib

/-!
# Exponentials beat polynomials; the regime of large `t = log T`
-/

open Real Filter Topology

noncomputable section
namespace SpherePack.X.EntXAux

/-- exponentials beat polynomials -/
lemma ev_poly_exp (c C : ℝ) (hc : 0 < c) (k : ℕ) :
    ∀ᶠ t in atTop, C * (t + 1) ^ k ≤ Real.exp (c * t) := by
  have h1 : Tendsto (fun t : ℝ => Real.exp (c * t) / (c * t) ^ k) atTop atTop :=
    (Real.tendsto_exp_div_pow_atTop k).comp (tendsto_id.const_mul_atTop hc)
  set M := max C 1 * (2 / c) ^ k with hM
  filter_upwards [h1.eventually_ge_atTop M, eventually_ge_atTop 1] with t ht ht1
  have hct : 0 < c * t := by positivity
  rw [le_div_iff₀ (by positivity)] at ht
  have h2 : (t + 1) ^ k ≤ (2 * t) ^ k := pow_le_pow_left₀ (by linarith) (by linarith) k
  have h3 : C * (t + 1) ^ k ≤ max C 1 * (2 * t) ^ k := by
    have : 0 ≤ (t + 1) ^ k := by positivity
    calc C * (t + 1) ^ k ≤ max C 1 * (t + 1) ^ k := mul_le_mul_of_nonneg_right (le_max_left _ _) this
      _ ≤ max C 1 * (2 * t) ^ k := mul_le_mul_of_nonneg_left h2 (by positivity)
  have h4 : max C 1 * (2 * t) ^ k = M * (c * t) ^ k := by
    rw [hM, mul_assoc, ← mul_pow]; congr 2; field_simp
  linarith

/-- the regime of large `t` -/
def Reg (Cerr eps₀ CXmax : ℝ) (t : ℝ) : Prop :=
  200000 ≤ t ∧ 2 * (t + 1) ^ 1 ≤ Real.exp (6 / 1000 * t) ∧
    16 * CXmax * (t + 1) ^ 2 ≤ Real.exp (1 / 3 * t) ∧ 1 * (t + 1) ^ 3 ≤ Real.exp (1 / 4 * t) ∧
    130 / 3 * (t + 1) ^ 2 ≤ Real.exp (19 / 100 * t) ∧ 48 * (t + 1) ^ 4 ≤ Real.exp (2 / 3 * t) ∧
    2 * Real.log (16 / eps₀) ≤ t ∧ 32 * Real.exp 2 * (t + 1) ^ 0 ≤ Real.exp (1 / 3 * t) ∧
    2 * (64 * |Cerr| + 1) ≤ t

lemma ev_reg (Cerr eps₀ CXmax : ℝ) : ∀ᶠ t in atTop, Reg Cerr eps₀ CXmax t := by
  unfold Reg
  filter_upwards [eventually_ge_atTop 200000, ev_poly_exp (6 / 1000) 2 (by norm_num) 1,
    ev_poly_exp (1 / 3) (16 * CXmax) (by norm_num) 2, ev_poly_exp (1 / 4) 1 (by norm_num) 3,
    ev_poly_exp (19 / 100) (130 / 3) (by norm_num) 2, ev_poly_exp (2 / 3) 48 (by norm_num) 4,
    eventually_ge_atTop (2 * Real.log (16 / eps₀)),
    ev_poly_exp (1 / 3) (32 * Real.exp 2) (by norm_num) 0,
    eventually_ge_atTop (2 * (64 * |Cerr| + 1))] with t h1 h2 h3 h4 h5 h6 h7 h8 h9
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩

end SpherePack.X.EntXAux
