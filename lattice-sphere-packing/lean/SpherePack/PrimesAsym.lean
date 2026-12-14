import Mathlib

/-!
# Asymptotic facts in `T = log d` (§2.1, §4.2 of the proof)

`X = T^400`, `x = (T / log X)^{1/3}` (so `k = 2⌊x/2⌋`).
-/

open Real
noncomputable section
namespace SpherePack
namespace PrimesAux

lemma rpow_third_cube (a : ℝ) (ha : 0 ≤ a) : (a ^ ((1 : ℝ) / 3)) ^ 3 = a := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul ha]; norm_num

lemma rpow_twothird_cube (a : ℝ) (ha : 0 ≤ a) : (a ^ ((2 : ℝ) / 3)) ^ 3 = a ^ 2 := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul ha]; norm_num

lemma floor_ge_half (y : ℝ) (hy : 2 ≤ y) : y / 2 ≤ ⌊y⌋₊ := by
  have := Nat.lt_floor_add_one y; linarith

lemma k_facts (x : ℝ) (hx : 40 ≤ x) :
    ((2 * ⌊x / 2⌋₊ : ℕ) : ℝ) ≤ x ∧ x / 2 ≤ ((2 * ⌊x / 2⌋₊ : ℕ) : ℝ) ∧ 16 ≤ 2 * ⌊x / 2⌋₊ ∧
      Even (2 * ⌊x / 2⌋₊) := by
  have h1 : (⌊x / 2⌋₊ : ℝ) ≤ x / 2 := Nat.floor_le (by linarith)
  have h2 := Nat.lt_floor_add_one (x / 2)
  refine ⟨by push_cast; linarith, by push_cast; linarith, ?_, even_two_mul _⟩
  have : (8 : ℝ) ≤ ⌊x / 2⌋₊ := by linarith
  have : 8 ≤ ⌊x / 2⌋₊ := by exact_mod_cast this
  omega

lemma log_le_half (y : ℝ) (hy : 16 ≤ y) : Real.log y ≤ y / 2 := by
  have h := Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 (by linarith : (0 : ℝ) < y))
  rw [Real.log_sqrt (by linarith)] at h
  have h4 : 4 ≤ √y := by
    rw [show (4 : ℝ) = √16 by rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt hy
  have hs : √y * √y = y := Real.mul_self_sqrt (by linarith)
  nlinarith

/-- all the asymptotic inequalities in `T` -/
theorem asym : ∃ T₀ : ℝ, 16 ≤ T₀ ∧ ∀ T : ℝ, T₀ ≤ T →
    let x := (T / Real.log (T ^ 400)) ^ ((1 : ℝ) / 3)
    1 ≤ Real.log T ∧ Real.log (T ^ 400) = 400 * Real.log T ∧
    x ^ 3 = T / Real.log (T ^ 400) ∧ 40 ≤ x ∧ x ≤ T / 4 ∧
    64 ≤ Real.log (T ^ 400) ∧ Real.log (T ^ 400) ^ 2 + 2 ≤ T ^ 400 ∧ 2 * T ≤ T ^ 400 ∧
    32 * T * T * Real.log (T ^ 400) < T ^ 400 ∧
    T / x ≤ 8 * T ^ ((2 : ℝ) / 3) * Real.log T ^ ((1 : ℝ) / 3) ∧
    4 * (T ^ 8 + 1) ≤ T ^ 9 := by
  have hev : ∀ᶠ T : ℝ in Filter.atTop, Real.log T ≤ 1 / 25600000 * T := by
    have := Real.isLittleO_log_id_atTop.bound (show (0 : ℝ) < 1 / 25600000 by norm_num)
    filter_upwards [this, Filter.eventually_ge_atTop 1] with T hT hT1
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg hT1), id,
      abs_of_nonneg (by linarith)] at hT
    exact hT
  obtain ⟨T₁, hT₁⟩ := Filter.eventually_atTop.1 hev
  refine ⟨max T₁ 16, le_max_right _ _, fun T hT => ?_⟩
  intro x
  have hT16 : 16 ≤ T := le_trans (le_max_right _ _) hT
  have hT0 : 0 < T := by linarith
  have hlog := hT₁ T (le_trans (le_max_left _ _) hT)
  have hlogT1 : 1 ≤ Real.log T := by
    rw [Real.le_log_iff_exp_le hT0]
    have := Real.exp_one_lt_d9
    linarith
  have hlogT : Real.log T ≤ T := by have := Real.log_le_sub_one_of_pos hT0; linarith
  have hℓ : Real.log (T ^ 400) = 400 * Real.log T := by rw [Real.log_pow]; norm_num
  have hℓ0 : 0 < Real.log (T ^ 400) := by rw [hℓ]; linarith
  have hx3 : x ^ 3 = T / Real.log (T ^ 400) := rpow_third_cube _ (by positivity)
  have hx0 : 0 ≤ x := Real.rpow_nonneg (by positivity) _
  have hx40 : 40 ≤ x := by
    have h1 : (40 : ℝ) ^ 3 ≤ x ^ 3 := by
      rw [hx3, hℓ, le_div_iff₀ (by positivity)]; nlinarith
    exact (pow_le_pow_iff_left₀ (by norm_num) hx0 (by norm_num)).1 h1
  have hxT : x ≤ T / 4 := by
    have h1 : x ^ 3 ≤ (T / 4) ^ 3 := by
      rw [hx3, hℓ, div_le_iff₀ (by positivity)]
      have : T ≤ T ^ 3 := le_self_pow₀ (by linarith) (by norm_num)
      nlinarith
    exact (pow_le_pow_iff_left₀ hx0 (by positivity) (by norm_num)).1 h1
  have hT400 : T ^ 5 * T ^ 395 = T ^ 400 := by rw [← pow_add]
  have hT5 : (16 : ℝ) ^ 5 ≤ T ^ 5 := pow_le_pow_left₀ (by norm_num) hT16 5
  have hT395 : T ^ 3 ≤ T ^ 395 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have hT3 : 16 * T ^ 2 ≤ T ^ 3 := by nlinarith
  refine ⟨hlogT1, hℓ, hx3, hx40, hxT, by rw [hℓ]; linarith, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hℓ]
    have : (400 * Real.log T) ^ 2 + 2 ≤ 160002 * T ^ 2 := by nlinarith
    nlinarith
  · nlinarith
  · rw [hℓ]
    have : 32 * T * T * (400 * Real.log T) ≤ 12800 * T ^ 3 := by nlinarith
    nlinarith
  · -- (T/x)^3 = T² log X ≤ 512 T² log T
    have hxpos : 0 < x := by linarith
    have hA : 0 ≤ T / x := by positivity
    have hB : 0 ≤ 8 * T ^ ((2 : ℝ) / 3) * Real.log T ^ ((1 : ℝ) / 3) := by positivity
    have h1 : (T / x) ^ 3 = T ^ 2 * Real.log (T ^ 400) := by
      rw [div_pow, hx3]; field_simp
    have h2 : (8 * T ^ ((2 : ℝ) / 3) * Real.log T ^ ((1 : ℝ) / 3)) ^ 3 = 512 * T ^ 2 * Real.log T := by
      rw [mul_pow, mul_pow, rpow_twothird_cube _ hT0.le, rpow_third_cube _ (by linarith)]; norm_num
    have h3 : (T / x) ^ 3 ≤ (8 * T ^ ((2 : ℝ) / 3) * Real.log T ^ ((1 : ℝ) / 3)) ^ 3 := by
      rw [h1, h2, hℓ]; nlinarith
    exact (pow_le_pow_iff_left₀ hA hB (by norm_num)).1 h3
  · have : T ^ 9 = T * T ^ 8 := by ring
    have h8 : 1 ≤ T ^ 8 := one_le_pow₀ (by linarith)
    nlinarith

end PrimesAux
end SpherePack
