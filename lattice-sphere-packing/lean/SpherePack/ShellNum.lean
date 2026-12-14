import Mathlib

/-!
# Numerical inequalities for `Shell.lean`
-/

open Real
noncomputable section
namespace SpherePack
namespace ShellAux

lemma shell_numerics {d s κ : ℝ} (hd : 10 ^ 40 ≤ d) (hs0 : 0 ≤ s) (hs : s ≤ 20 * Real.log d)
    (hκ0 : 0 ≤ κ) (hκ : κ ≤ d ^ (-(1:ℝ) / 3)) :
    8 * κ ≤ 1 / 2 ∧ 0 < d ^ (-(1:ℝ) / 4) ∧
    ∀ u, 0 ≤ u → u ≤ s → u / (1 - 8 * κ) ^ 2 ≤ 40 * Real.log d ∧
      u / (1 - 8 * κ) ^ 2 * (1 + 2 * d ^ (-(1:ℝ) / 4)) + d ^ (-(1:ℝ) / 4) ≤ u + 1 := by
  have hd0 : 0 < d := lt_of_lt_of_le (by norm_num) hd
  have hd1 : 1 ≤ d := le_trans (by norm_num) hd
  set t := d ^ ((1:ℝ) / 8) with ht
  have ht0 : 0 < t := Real.rpow_pos_of_pos hd0 _
  have ht8 : t ^ 8 = d := by
    rw [ht, ← Real.rpow_mul_natCast hd0.le]; norm_num
  have ht5 : 10 ^ 5 ≤ t := by
    apply le_of_pow_le_pow_left₀ (n := 8) (by norm_num) ht0.le
    rw [ht8]; norm_num; linarith
  have hε : d ^ (-(1:ℝ) / 4) = 1 / t ^ 2 := by
    rw [show (-(1:ℝ) / 4) = (1 / 8) * (-2 : ℝ) by norm_num, Real.rpow_mul hd0.le, ← ht,
      Real.rpow_neg ht0.le, one_div]
    norm_num
  have hκ' : κ ≤ 1 / t ^ 2 := by
    rw [← hε]
    exact hκ.trans (Real.rpow_le_rpow_of_exponent_le hd1 (by norm_num))
  have hlog : Real.log d ≤ 8 * t := by
    have := Real.log_le_rpow_div hd0.le (by norm_num : (0:ℝ) < 1 / 8)
    rw [← ht] at this
    linarith
  have hlog0 : 0 ≤ Real.log d := Real.log_nonneg hd1
  have hst : s ≤ 160 * t := by linarith
  have ht2 : 10 ^ 10 ≤ t ^ 2 := by nlinarith
  have hinv : 1 / t ^ 2 ≤ 1 / 10 ^ 10 := one_div_le_one_div_of_le (by norm_num) ht2
  have hκs : 8 * κ ≤ 1 / 4 := by
    have : (1:ℝ) / 10 ^ 10 ≤ 1 / 32 := by norm_num
    linarith
  set y := 8 * κ with hy
  have hy0 : 0 ≤ y := by positivity
  have h1y : 0 < 1 - y := by linarith
  -- A = 1/(1-y)^2 ≤ 1 + 4y
  have hA : 1 / (1 - y) ^ 2 ≤ 1 + 4 * y := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [mul_nonneg hy0 hy0, mul_nonneg (mul_nonneg hy0 hy0) hy0]
  refine ⟨by linarith, by rw [hε]; positivity, fun u hu0 hus => ⟨?_, ?_⟩⟩
  · have : u / (1 - y) ^ 2 = u * (1 / (1 - y) ^ 2) := by ring
    rw [this]
    have hA2 : 1 / (1 - y) ^ 2 ≤ 2 := by linarith
    calc u * (1 / (1 - y) ^ 2) ≤ s * 2 := mul_le_mul hus hA2 (by positivity) hs0
      _ ≤ 40 * Real.log d := by linarith
  · rw [hε]
    have e1 : u / (1 - y) ^ 2 = u * (1 / (1 - y) ^ 2) := by ring
    rw [e1]
    set ε := 1 / t ^ 2 with hεdef
    have hε0 : 0 ≤ ε := by positivity
    have hyε : y ≤ 8 * ε := by linarith
    have hε1 : ε ≤ 1 / 10 ^ 10 := hinv
    -- A (1 + 2ε) - 1 ≤ 35 ε
    have hB : 1 / (1 - y) ^ 2 * (1 + 2 * ε) ≤ 1 + 35 * ε := by
      have : 1 / (1 - y) ^ 2 * (1 + 2 * ε) ≤ (1 + 4 * y) * (1 + 2 * ε) :=
        mul_le_mul_of_nonneg_right hA (by positivity)
      nlinarith
    -- u * 35 ε ≤ 160 t * 35 / t^2 = 5600 / t ≤ 1/2
    have hu35 : u * (35 * ε) ≤ 1 / 2 := by
      have hut : u ≤ 160 * t := hus.trans hst
      have : u * (35 * ε) ≤ 160 * t * (35 * ε) := mul_le_mul_of_nonneg_right hut (by positivity)
      have h2 : 160 * t * (35 * ε) = 5600 / t := by
        rw [hεdef]; field_simp; norm_num
      have h3 : 5600 / t ≤ 1 / 2 := by
        rw [div_le_iff₀ ht0]; linarith
      linarith
    have : u * (1 / (1 - y) ^ 2) * (1 + 2 * ε) ≤ u * (1 + 35 * ε) := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hB hu0
    nlinarith

end ShellAux
end SpherePack
