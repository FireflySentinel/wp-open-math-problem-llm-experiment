import SpherePack.DigitSumAux3

/-!
# Digit sums: small arithmetic lemmas for the final assembly
-/

open Finset Real
noncomputable section
namespace SpherePack
namespace DigitSumAux

lemma geom_exp_le (s : ℝ) (hs : 0 < s) (n : ℕ) : ∑ j ∈ range n, Real.exp (-s) ^ j ≤ 1 + 1 / s := by
  have hr0 : 0 ≤ Real.exp (-s) := (Real.exp_pos _).le
  have hr1 : Real.exp (-s) < 1 := by
    have := Real.exp_lt_exp.2 (show -s < 0 by linarith)
    rwa [Real.exp_zero] at this
  have h3 : ∑ j ∈ range n, Real.exp (-s) ^ j ≤ 1 / (1 - Real.exp (-s)) := by
    have := geom_sum_Ico_le_of_lt_one (m := 0) (n := n) hr0 hr1
    rw [← range_eq_Ico, pow_zero] at this; exact this
  have h5 : Real.exp (-s) * (1 + s) ≤ 1 := by
    have h6 := Real.add_one_le_exp s
    have h7 : Real.exp (-s) * Real.exp s = 1 := by rw [← Real.exp_add]; simp
    have h8 : Real.exp (-s) * (s + 1) ≤ Real.exp (-s) * Real.exp s := mul_le_mul_of_nonneg_left h6 hr0
    linarith
  have h4 : 1 / (1 - Real.exp (-s)) ≤ 1 + 1 / s := by
    rw [div_le_iff₀ (by linarith)]
    have e : (1 + 1 / s) * (1 - Real.exp (-s)) = 1 + 1 / s - Real.exp (-s) * (1 + s) / s := by
      field_simp; ring
    rw [e]
    have : Real.exp (-s) * (1 + s) / s ≤ 1 / s := div_le_div_of_nonneg_right h5 hs.le
    linarith
  linarith

lemma final_arith (q P s : ℝ) (hq0 : 0 < q) (hq8 : q ≤ 1 / 8) (hP : 2 ≤ P) (hs : q / (8 * P) ≤ s)
    (hs0 : 0 < s) : 2 * q * (1 + 1 / s) / P ≤ 17 := by
  have hP0 : 0 < P := by linarith
  have h1 : 1 / s ≤ 8 * P / q := by
    rw [div_le_div_iff₀ hs0 hq0]
    rw [div_le_iff₀ (by positivity)] at hs; linarith
  have h2 : 2 * q * (1 + 1 / s) ≤ 2 * q * (1 + 8 * P / q) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have h3 : 2 * q * (1 + 8 * P / q) = 2 * q + 16 * P := by field_simp; ring
  rw [div_le_iff₀ hP0]
  linarith

/-- from a chord inequality `a b ≤ x y` to an explicit bound on `a` -/
lemma chord_bound (a b x y X Y B : ℝ) (hy : 0 ≤ y) (hab : a * b ≤ x * y) (hB : 0 < B) (hbB : B ≤ b)
    (hx : x ≤ X) (hyY : y ≤ Y) (hX : 0 ≤ X) : a ≤ X * Y / B := by
  rw [le_div_iff₀ hB]
  by_cases ha : a ≤ 0
  · have : 0 ≤ X * Y := mul_nonneg hX (le_trans hy hyY)
    nlinarith
  · push_neg at ha
    have h1 : a * B ≤ a * b := mul_le_mul_of_nonneg_left hbB ha.le
    have h2 : x * y ≤ X * y := mul_le_mul_of_nonneg_right hx hy
    have h3 : X * y ≤ X * Y := mul_le_mul_of_nonneg_left hyY hX
    linarith

end DigitSumAux
end SpherePack
