import SpherePack.PrimesX6Aux10

/-!
# The largeness conditions on `H = log log d` used in §6, and the fact that they hold eventually.
-/

open Filter Real
noncomputable section
namespace SpherePack
namespace X
namespace PrimesX6Aux

/-- `C_F = 10⁵ + 16 log(4/ε₀)` -/
def CF (eps₀ : ℝ) : ℝ := 100000 + 16 * Real.log (4 / eps₀)

/-- `c_L = log C_X^{max} + log 16` -/
def cLc (CXmax : ℝ) : ℝ := Real.log CXmax + Real.log 16

/-- the largeness conditions -/
structure HBig (H eps₀ CXmax : ℝ) : Prop where
  hF : HFacts H (cLc CXmax)
  hH1 : 2 * 10 ^ 10 ≤ H
  hQ4 : H ^ 4 ≤ Real.exp (H / 3)
  hQ5 : (2 * Real.exp (0.06 * H) * (H + 1) * H + H + 10) * H ≤ Real.exp (H / 3)
  hQ6 : Real.log 10 + 4 * Real.log H ≤ 17 / 3 * H
  hQ7 : Real.log 7 + 3 * Real.log H + Real.log (1 / eps₀) ≤ H / 15
  hQ8 : (6.25 * (CF eps₀ + 3) + 32) * H + 2 ≤ Real.exp (H / 3)
  hQ9 : 32 * H ^ 2 ≤ Real.exp (H / 3)

lemma ev_c_pow_le_exp (k : ℕ) (c b : ℝ) (hb : 0 < b) :
    ∀ᶠ x : ℝ in atTop, c * x ^ k ≤ Real.exp (b * x) := by
  rcases le_or_gt c 0 with hc | hc
  · filter_upwards [eventually_ge_atTop 0] with x hx
    have : c * x ^ k ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hc (by positivity)
    linarith [Real.exp_pos (b * x)]
  · have h := (isLittleO_pow_exp_pos_mul_atTop k hb).bound (show 0 < 1 / c by positivity)
    filter_upwards [h, eventually_ge_atTop 0] with x hx hx0
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (Real.exp_pos _).le] at hx
    have := mul_le_mul_of_nonneg_left hx hc.le
    rw [← mul_assoc, mul_one_div_cancel hc.ne', one_mul] at this
    exact this

lemma ev_log_le (c : ℝ) (hc : 0 < c) : ∀ᶠ x : ℝ in atTop, Real.log x ≤ c * x := by
  have h := (isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 by norm_num)).bound hc
  filter_upwards [h, eventually_ge_atTop 1] with x hx hx1
  rw [Real.norm_of_nonneg (Real.log_nonneg hx1), Real.rpow_one,
    Real.norm_of_nonneg (by linarith)] at hx
  exact hx

lemma ev_log_sq_le : ∀ᶠ x : ℝ in atTop, 9 * Real.log x ^ 2 ≤ x := by
  have h := (isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 / 2 by norm_num)).bound
    (show (0 : ℝ) < 1 / 3 by norm_num)
  filter_upwards [h, eventually_ge_atTop 1] with x hx hx1
  rw [Real.norm_of_nonneg (Real.log_nonneg hx1), Real.norm_of_nonneg (by positivity)] at hx
  have hl0 := Real.log_nonneg hx1
  have hsq : (x ^ ((1 : ℝ) / 2)) ^ 2 = x := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num
  have := pow_le_pow_left₀ hl0 hx 2
  calc 9 * Real.log x ^ 2 ≤ 9 * (1 / 3 * x ^ ((1 : ℝ) / 2)) ^ 2 := by gcongr
    _ = (x ^ ((1 : ℝ) / 2)) ^ 2 := by ring
    _ = x := hsq

/-- the largeness conditions hold for all large `H` -/
theorem ev_HBig (eps₀ CXmax : ℝ) (hCX : 1 ≤ CXmax) :
    ∀ᶠ H : ℝ in atTop, HBig H eps₀ CXmax := by
  have hcL : 0 ≤ cLc CXmax := by
    unfold cLc
    have := Real.log_nonneg hCX
    have := Real.log_nonneg (show (1 : ℝ) ≤ 16 by norm_num)
    linarith
  have hlog := Real.tendsto_log_atTop
  have hloglog := hlog.comp hlog
  -- conditions on `log H`
  have e1 : ∀ᶠ H : ℝ in atTop, 3 ≤ Real.log H := hlog.eventually_ge_atTop 3
  have e2 : ∀ᶠ H : ℝ in atTop, 3 / 2 ≤ Real.log (Real.log H) := hloglog.eventually_ge_atTop (3 / 2)
  have e3 : ∀ᶠ H : ℝ in atTop, Real.log (Real.log H) ≤ Real.log H := by
    filter_upwards [e1] with H h1
    have := Real.log_le_sub_one_of_pos (show 0 < Real.log H by linarith)
    linarith
  have e4 : ∀ᶠ H : ℝ in atTop, 9 * Real.log H ^ 2 ≤ H := ev_log_sq_le
  have e5 : ∀ᶠ H : ℝ in atTop, Real.log (Real.log H) + cLc CXmax + 1 ≤ (2 / 3) * Real.log H := by
    have h1 : ∀ᶠ y : ℝ in atTop, Real.log y + cLc CXmax + 1 ≤ (2 / 3) * y := by
      filter_upwards [ev_log_le (1 / 3) (by norm_num), eventually_ge_atTop (3 * (cLc CXmax + 1))]
        with y hy1 hy2
      linarith
    exact hlog.eventually h1
  have e6 : ∀ᶠ H : ℝ in atTop, 12 * Real.log H ≤ H := by
    filter_upwards [ev_log_le (1 / 12) (by norm_num)] with H h; linarith
  have e7 : ∀ᶠ H : ℝ in atTop, (2 * 10 ^ 10 : ℝ) ≤ H := eventually_ge_atTop _
  have e8 : ∀ᶠ H : ℝ in atTop, H ^ 4 ≤ Real.exp (H / 3) := by
    filter_upwards [ev_c_pow_le_exp 4 1 (1 / 3) (by norm_num)] with H h
    rw [one_mul] at h; rw [show H / 3 = 1 / 3 * H by ring]; exact h
  have e9 : ∀ᶠ H : ℝ in atTop,
      (2 * Real.exp (0.06 * H) * (H + 1) * H + H + 10) * H ≤ Real.exp (H / 3) := by
    filter_upwards [ev_c_pow_le_exp 3 8 0.27 (by norm_num), ev_c_pow_le_exp 2 4 (1 / 3) (by norm_num),
      eventually_ge_atTop 10] with H h1 h2 h3
    have hexp : Real.exp (0.06 * H) * Real.exp (0.27 * H) ≤ Real.exp (H / 3) := by
      rw [← Real.exp_add]; apply Real.exp_le_exp.2; linarith
    have he := Real.exp_pos (0.06 * H)
    have h4 : 2 * Real.exp (0.06 * H) * (H + 1) * H * H ≤ Real.exp (H / 3) / 2 := by
      have : 2 * (H + 1) * H * H ≤ 4 * H ^ 3 := by nlinarith
      calc 2 * Real.exp (0.06 * H) * (H + 1) * H * H = Real.exp (0.06 * H) * (2 * (H + 1) * H * H) := by ring
        _ ≤ Real.exp (0.06 * H) * (4 * H ^ 3) := by gcongr
        _ = Real.exp (0.06 * H) * (8 * H ^ 3) / 2 := by ring
        _ ≤ Real.exp (0.06 * H) * Real.exp (0.27 * H) / 2 := by gcongr
        _ ≤ Real.exp (H / 3) / 2 := by gcongr
    have h5 : (H + 10) * H ≤ Real.exp (H / 3) / 2 := by
      have : (H + 10) * H ≤ 2 * H ^ 2 := by nlinarith
      rw [show H / 3 = 1 / 3 * H by ring]
      linarith
    nlinarith
  have e10 : ∀ᶠ H : ℝ in atTop, Real.log 10 + 4 * Real.log H ≤ 17 / 3 * H := by
    filter_upwards [ev_log_le 1 (by norm_num), eventually_ge_atTop (Real.log 10)] with H h1 h2
    have := Real.log_nonneg (show (1 : ℝ) ≤ 10 by norm_num)
    linarith
  have e11 : ∀ᶠ H : ℝ in atTop, Real.log 7 + 3 * Real.log H + Real.log (1 / eps₀) ≤ H / 15 := by
    filter_upwards [ev_log_le (1 / 90) (by norm_num),
      eventually_ge_atTop (30 * (Real.log 7 + |Real.log (1 / eps₀)|))] with H h1 h2
    have := le_abs_self (Real.log (1 / eps₀))
    have : 0 ≤ |Real.log (1 / eps₀)| := abs_nonneg _
    have : 0 ≤ Real.log 7 := Real.log_nonneg (by norm_num)
    linarith
  have e12 : ∀ᶠ H : ℝ in atTop, (6.25 * (CF eps₀ + 3) + 32) * H + 2 ≤ Real.exp (H / 3) := by
    filter_upwards [ev_c_pow_le_exp 1 (2 * (6.25 * (CF eps₀ + 3) + 32)) (1 / 3) (by norm_num),
      ev_c_pow_le_exp 0 4 (1 / 3) (by norm_num)] with H h1 h2
    rw [pow_one] at h1; rw [pow_zero, mul_one] at h2
    rw [show H / 3 = 1 / 3 * H by ring]
    linarith
  have e13 : ∀ᶠ H : ℝ in atTop, 32 * H ^ 2 ≤ Real.exp (H / 3) := by
    filter_upwards [ev_c_pow_le_exp 2 32 (1 / 3) (by norm_num)] with H h
    rw [show H / 3 = 1 / 3 * H by ring]; exact h
  filter_upwards [e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13] with H h1 h2 h3 h4 h5 h6 h7
    h8 h9 h10 h11 h12 h13
  exact ⟨⟨hcL, by linarith, h1, h2, h3, h4, h5, h6⟩, h7, h8, h9, h10, h11, h12, h13⟩

end PrimesX6Aux
end X
end SpherePack
