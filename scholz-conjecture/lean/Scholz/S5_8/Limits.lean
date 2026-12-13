module

public import Mathlib

@[expose] public section

/-!
# Limits used in §7 (M → ∞ with B_i = 1/M)

"在 (16) 中先令 B_i 趋零，随后让 B_{i0}, …, B_{i-1} 同时趋于正无穷。"

Every quantity is an affine form a + b M + c / M in the parameter M; we record the limits of
2^{-(a + bM + c/M)} and of the factors (1 - 2^{-x})/(1 - 2^{-y}).
-/

open Filter Topology

namespace Scholz.S58

theorem tendsto_inv_atTop' : Tendsto (fun M : ℝ => 1 / M) atTop (𝓝 0) := by
  simpa using tendsto_inv_atTop_zero

theorem tendsto_affine_const (a c : ℝ) :
    Tendsto (fun M : ℝ => a + 0 * M + c * (1 / M)) atTop (𝓝 a) := by
  have := (tendsto_inv_atTop'.const_mul c).const_add a
  simp only [mul_zero, add_zero] at this
  refine this.congr' (Eventually.of_forall fun M => by ring)

theorem tendsto_affine_top {a b c : ℝ} (hb : 0 < b) :
    Tendsto (fun M : ℝ => a + b * M + c * (1 / M)) atTop atTop := by
  have h1 : Tendsto (fun M : ℝ => a + b * M) atTop atTop :=
    tendsto_atTop_add_const_left _ a (Tendsto.const_mul_atTop hb tendsto_id)
  have h2 : Tendsto (fun M : ℝ => c * (1 / M)) atTop (𝓝 0) := by
    simpa using tendsto_inv_atTop'.const_mul c
  exact tendsto_atTop_add_right_of_le' _ (c * 0 - 1) h1 (by
    filter_upwards [h2.eventually (lt_mem_nhds (show c * 0 - 1 < 0 by ring_nf; norm_num))] with M hM
    linarith)

theorem tendsto_two_rpow_neg_atTop :
    Tendsto (fun x : ℝ => (2:ℝ) ^ (-x)) atTop (𝓝 0) := by
  have : Tendsto (fun x : ℝ => (2:ℝ)⁻¹ ^ x) atTop (𝓝 0) :=
    tendsto_rpow_atTop_of_base_lt_one _ (by norm_num) (by norm_num)
  refine this.congr' (Eventually.of_forall fun x => ?_)
  show (2:ℝ)⁻¹ ^ x = (2:ℝ) ^ (-x)
  rw [Real.inv_rpow (by norm_num), Real.rpow_neg (by norm_num)]

/-- 2^{-(a + bM + c/M)} → 0 if b > 0. -/
theorem tendsto_pow_affine_zero {a b c : ℝ} (hb : 0 < b) :
    Tendsto (fun M : ℝ => (2:ℝ) ^ (-(a + b * M + c * (1 / M)))) atTop (𝓝 0) :=
  tendsto_two_rpow_neg_atTop.comp (tendsto_affine_top hb)

/-- 2^{-(a + 0 M + c/M)} → 2^{-a}. -/
theorem tendsto_pow_affine_const (a c : ℝ) :
    Tendsto (fun M : ℝ => (2:ℝ) ^ (-(a + 0 * M + c * (1 / M)))) atTop (𝓝 ((2:ℝ) ^ (-a))) := by
  have hc : Continuous (fun x : ℝ => (2:ℝ) ^ (-x)) :=
    (Real.continuous_const_rpow (by norm_num)).comp continuous_neg
  exact (hc.tendsto a).comp (tendsto_affine_const a c)

/-- For b ≥ 0: the limit of 2^{-(a + bM + c/M)} is 2^{-a} if b = 0 and 0 if b > 0. -/
theorem tendsto_pow_affine {a b c : ℝ} (hb : 0 ≤ b) :
    Tendsto (fun M : ℝ => (2:ℝ) ^ (-(a + b * M + c * (1 / M)))) atTop
      (𝓝 (if b = 0 then (2:ℝ) ^ (-a) else 0)) := by
  rcases hb.lt_or_eq with h | h
  · rw [if_neg h.ne']; exact tendsto_pow_affine_zero h
  · rw [if_pos h.symm, ← h]; exact tendsto_pow_affine_const a c

end Scholz.S58
