import SpherePack.DigitSumAux4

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

lemma group_dev (g m k lk c v τ sk : ℝ) (hg : 200 * lk ≤ g) (hgm : k / 2 ≤ g * m) (hv : c ^ 2 / 3 ≤ v)
    (hτ : τ ^ 2 = m * v / 2) (hsk : sk ^ 2 = k * lk) (hg0 : 0 ≤ g) (hm0 : 0 ≤ m) (hc0 : 0 ≤ c)
    (hτ0 : 0 ≤ τ) (hsk0 : 0 ≤ sk) (hk0 : 0 ≤ k) (hl0 : 0 ≤ lk) : 4 * c * sk ≤ g * τ := by
  have hA : (4 * c * sk) ^ 2 ≤ (g * τ) ^ 2 := by
    rw [mul_pow, mul_pow, hsk, mul_pow, hτ]
    have h3 : m * c ^ 2 / 6 ≤ m * v / 2 := by
      have := mul_le_mul_of_nonneg_left hv hm0
      linarith
    have h6 : g ^ 2 * (m * c ^ 2 / 6) ≤ g ^ 2 * (m * v / 2) := mul_le_mul_of_nonneg_left h3 (by positivity)
    have h4 : g * (k / 2) * c ^ 2 / 6 ≤ g ^ 2 * (m * c ^ 2 / 6) := by
      have h7 := mul_le_mul_of_nonneg_left hgm hg0
      have e : g ^ 2 * (m * c ^ 2 / 6) = g * (g * m) * c ^ 2 / 6 := by ring
      rw [e]
      have : g * (k / 2) * c ^ 2 ≤ g * (g * m) * c ^ 2 := mul_le_mul_of_nonneg_right h7 (by positivity)
      linarith
    have h5 : 16 * c ^ 2 * (k * lk) ≤ g * (k / 2) * c ^ 2 / 6 := by
      have := mul_le_mul_of_nonneg_right hg (by positivity : (0 : ℝ) ≤ k * c ^ 2)
      nlinarith only [this, (by positivity : (0 : ℝ) ≤ k * c ^ 2 * lk)]
    have e2 : (4 : ℝ) ^ 2 * c ^ 2 * (k * lk) = 16 * c ^ 2 * (k * lk) := by norm_num
    linarith
  exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num)).1 hA

lemma exp4_ge : (48 : ℝ) ≤ Real.exp 4 := by
  have h := Real.exp_one_gt_d9
  have e : Real.exp 4 = Real.exp 1 ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
  have h2 : (2.7182818283 : ℝ) ^ 4 ≤ Real.exp 1 ^ 4 := pow_le_pow_left₀ (by norm_num) h.le 4
  rw [e]; norm_num at h2 ⊢; linarith

end DigitSumAux
end SpherePack
