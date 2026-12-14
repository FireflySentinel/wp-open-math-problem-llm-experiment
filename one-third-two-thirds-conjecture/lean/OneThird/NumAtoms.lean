import Mathlib

/-!
# Numerical lemma for the gap bounds (5) from (6)

`q = 6141/20000`, `U_j = q (1+1/ℓ)^j`.
-/

namespace OneThird

/-! ### The series `∑ 2/(2k+1) y^(2k+1)` -/

lemma atanh_series_le {y S : ℝ} (hy0 : 0 ≤ y) (hy1 : y < 1)
    (h : HasSum (fun k : ℕ => (2 : ℝ) * (1 / (2 * k + 1)) * y ^ (2 * k + 1)) S) :
    S ≤ 2 * y + 2 / 3 * y ^ 3 / (1 - y ^ 2) := by
  have hy2 : 0 ≤ y ^ 2 := sq_nonneg y
  have hy21 : y ^ 2 < 1 := by nlinarith
  have hg : HasSum (fun k : ℕ => 2 / 3 * y * (y ^ 2) ^ k + (if k = 0 then 4 / 3 * y else 0))
      (2 / 3 * y * (1 - y ^ 2)⁻¹ + 4 / 3 * y) :=
    ((hasSum_geometric_of_lt_one hy2 hy21).mul_left (2 / 3 * y)).add
      (hasSum_ite_eq 0 (4 / 3 * y))
  have hterm : ∀ k : ℕ, (2 : ℝ) * (1 / (2 * k + 1)) * y ^ (2 * k + 1) ≤
      2 / 3 * y * (y ^ 2) ^ k + (if k = 0 then 4 / 3 * y else 0) := by
    intro k
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · norm_num
      linarith
    · have hne : k ≠ 0 := by omega
      simp only [hne, ↓reduceIte, add_zero]
      have hpow : y ^ (2 * k + 1) = y * (y ^ 2) ^ k := by rw [pow_succ, pow_mul]; ring
      rw [hpow]
      have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
      have hc : (2 : ℝ) * (1 / (2 * k + 1)) ≤ 2 / 3 := by
        have : 1 / (2 * (k : ℝ) + 1) ≤ 1 / 3 :=
          one_div_le_one_div_of_le (by norm_num) (by linarith)
        linarith
      have hyk : 0 ≤ y * (y ^ 2) ^ k := by positivity
      calc (2 : ℝ) * (1 / (2 * k + 1)) * (y * (y ^ 2) ^ k)
          ≤ 2 / 3 * (y * (y ^ 2) ^ k) := mul_le_mul_of_nonneg_right hc hyk
        _ = 2 / 3 * y * (y ^ 2) ^ k := by ring
  have hle := hasSum_le hterm h hg
  have h1 : (1 - y ^ 2) ≠ 0 := by linarith
  calc S ≤ 2 / 3 * y * (1 - y ^ 2)⁻¹ + 4 / 3 * y := hle
    _ = 2 * y + 2 / 3 * y ^ 3 / (1 - y ^ 2) := by field_simp; ring

lemma atanh_series_ge {y S : ℝ} (hy0 : 0 ≤ y)
    (h : HasSum (fun k : ℕ => (2 : ℝ) * (1 / (2 * k + 1)) * y ^ (2 * k + 1)) S) (n : ℕ) :
    ∑ k ∈ Finset.range n, (2 : ℝ) * (1 / (2 * k + 1)) * y ^ (2 * k + 1) ≤ S :=
  sum_le_hasSum _ (fun k _ => by positivity) h

/-! ### Logarithm bounds -/

/-- `log (1 + 1/ℓ) ≥ 1/(ℓ + 1/2)`. -/
lemma log_R_lower {ℓ : ℝ} (hℓ : 0 < ℓ) : 1 ≤ (ℓ + 1 / 2) * Real.log (1 + 1 / ℓ) := by
  have h := Real.hasSum_log_one_add_inv hℓ
  have h1 := atanh_series_ge (by positivity) h 1
  have e : ∑ k ∈ Finset.range 1, (2 : ℝ) * (1 / (2 * k + 1)) * (1 / (2 * ℓ + 1)) ^ (2 * k + 1)
      = 2 / (2 * ℓ + 1) := by
    rw [Finset.sum_range_one]; norm_num; ring
  rw [e] at h1
  have e0 : Real.log (1 + 1 / ℓ) = Real.log (1 + ℓ⁻¹) := by rw [one_div]
  rw [e0]
  have hpos : 0 < 2 * ℓ + 1 := by linarith
  have hne : 2 * ℓ + 1 ≠ 0 := hpos.ne'
  calc (1 : ℝ) = (ℓ + 1 / 2) * (2 / (2 * ℓ + 1)) := by field_simp
    _ ≤ (ℓ + 1 / 2) * Real.log (1 + ℓ⁻¹) := mul_le_mul_of_nonneg_left h1 (by linarith)

/-- `log (1 + 1/ℓ) · (ℓ + 1/2 - 1/(12ℓ)) ≤ 1`. -/
lemma log_R_upper {ℓ : ℝ} (hℓ : 1 ≤ ℓ) :
    Real.log (1 + 1 / ℓ) * (ℓ + 1 / 2 - 1 / (12 * ℓ)) ≤ 1 := by
  have hℓ0 : 0 < ℓ := by linarith
  have h := Real.hasSum_log_one_add_inv hℓ0
  have hy0 : (0 : ℝ) ≤ 1 / (2 * ℓ + 1) := by positivity
  have hy1 : 1 / (2 * ℓ + 1) < 1 := by rw [div_lt_one (by linarith)]; linarith
  have hle := atanh_series_le hy0 hy1 h
  have hne0 : ℓ ≠ 0 := hℓ0.ne'
  have hne1 : ℓ + 1 ≠ 0 := by positivity
  have hne2 : 2 * ℓ + 1 ≠ 0 := by positivity
  have e1 : (1 : ℝ) - (1 / (2 * ℓ + 1)) ^ 2 = 4 * ℓ * (ℓ + 1) / (2 * ℓ + 1) ^ 2 := by
    field_simp; ring
  rw [e1] at hle
  have e2 : 2 * (1 / (2 * ℓ + 1)) + 2 / 3 * (1 / (2 * ℓ + 1)) ^ 3 / (4 * ℓ * (ℓ + 1) / (2 * ℓ + 1) ^ 2)
      = (12 * ℓ * (ℓ + 1) + 1) / (6 * ℓ * (ℓ + 1) * (2 * ℓ + 1)) := by
    field_simp; ring
  rw [e2] at hle
  have e0 : Real.log (1 + 1 / ℓ) = Real.log (1 + ℓ⁻¹) := by rw [one_div]
  rw [e0]
  have hP : 0 ≤ ℓ + 1 / 2 - 1 / (12 * ℓ) := by
    have : 1 / (12 * ℓ) ≤ 1 / 12 := one_div_le_one_div_of_le (by norm_num) (by linarith)
    linarith
  calc Real.log (1 + ℓ⁻¹) * (ℓ + 1 / 2 - 1 / (12 * ℓ))
      ≤ (12 * ℓ * (ℓ + 1) + 1) / (6 * ℓ * (ℓ + 1) * (2 * ℓ + 1)) * (ℓ + 1 / 2 - 1 / (12 * ℓ)) :=
        mul_le_mul_of_nonneg_right hle hP
    _ = 1 - (6 * ℓ + 1) / (72 * ℓ ^ 2 * (ℓ + 1) * (2 * ℓ + 1)) := by field_simp; ring
    _ ≤ 1 := by
        have : 0 ≤ (6 * ℓ + 1) / (72 * ℓ ^ 2 * (ℓ + 1) * (2 * ℓ + 1)) := by positivity
        linarith

/-- `log r ≤ (r - 1/r)/2` for `r ≥ 1`. -/
lemma log_le_half_sub_inv {r : ℝ} (hr : 1 ≤ r) : Real.log r ≤ (r - 1 / r) / 2 := by
  have ha : (0 : ℝ) ≤ r - 1 := by linarith
  have h := Real.hasSum_log_one_add ha
  rw [show (1 : ℝ) + (r - 1) = r by ring, show r - 1 + 2 = r + 1 by ring] at h
  have hr0 : 0 < r := by linarith
  have hr1 : (0 : ℝ) < r + 1 := by linarith
  have hne0 : r ≠ 0 := hr0.ne'
  have hne1 : r + 1 ≠ 0 := hr1.ne'
  have hy0 : (0 : ℝ) ≤ (r - 1) / (r + 1) := div_nonneg ha hr1.le
  have hy1 : (r - 1) / (r + 1) < 1 := by rw [div_lt_one hr1]; linarith
  have hle := atanh_series_le hy0 hy1 h
  have e1 : (1 : ℝ) - ((r - 1) / (r + 1)) ^ 2 = 4 * r / (r + 1) ^ 2 := by field_simp; ring
  rw [e1] at hle
  have e2 : 2 * ((r - 1) / (r + 1)) + 2 / 3 * ((r - 1) / (r + 1)) ^ 3 / (4 * r / (r + 1) ^ 2)
      = (r - 1 / r) / 2 - (r - 1) ^ 3 / (3 * r * (r + 1)) := by field_simp; ring
  rw [e2] at hle
  have : 0 ≤ (r - 1) ^ 3 / (3 * r * (r + 1)) := div_nonneg (pow_nonneg ha 3) (by positivity)
  linarith

/-- `log (513/1000 / (6141/20000)) ≥ 0.513`. -/
lemma log_tq : (513 / 1000 : ℝ) ≤ Real.log ((513 / 1000) / (6141 / 20000)) := by
  have h := Real.hasSum_log_one_add_inv (a := (2047 / 1373 : ℝ)) (by norm_num)
  have h3 := atanh_series_ge (by norm_num) h 7
  have e : (513 / 1000 : ℝ) / (6141 / 20000) = 1 + (2047 / 1373 : ℝ)⁻¹ := by norm_num
  rw [e]
  refine le_trans ?_ h3
  norm_num [Finset.sum_range_succ]

/-! ### Elementary inequalities -/

lemma g_bound {ℓ r : ℝ} (hℓ : 1 ≤ ℓ) (hr : 1 ≤ r) :
    -(1 / (8 * ℓ - 4)) ≤ ℓ * (r - 1) - (ℓ + 1 / 2) * ((r - 1 / r) / 2) := by
  have hr0 : 0 < r := by linarith
  have hl : 0 < 8 * ℓ - 4 := by linarith
  have hne0 : r ≠ 0 := hr0.ne'
  obtain ⟨k, hk⟩ : ∃ k, k = 8 * ℓ - 4 := ⟨_, rfl⟩
  rw [← hk]
  have hk0 : 0 < k := by rw [hk]; exact hl
  have hne1 : k ≠ 0 := hk0.ne'
  have key : ℓ * (r - 1) - (ℓ + 1 / 2) * ((r - 1 / r) / 2) + 1 / k
      = (((2 * ℓ - 1) * (r - 1) - 1) ^ 2 + (r - 1)) / (r * k) := by
    field_simp
    rw [hk]
    ring
  have : 0 ≤ (((2 * ℓ - 1) * (r - 1) - 1) ^ 2 + (r - 1)) / (r * k) := by
    apply div_nonneg
    · nlinarith [sq_nonneg ((2 * ℓ - 1) * (r - 1) - 1)]
    · positivity
  linarith

/-- Mixing the bounds (6, second form) at two consecutive indices so that the
mean of `U` equals `t`. -/
lemma mix_bound {ℓ d μ t u v J J' : ℝ} (hℓ : 0 < ℓ) (hμ : 0 ≤ μ)
    (hu : 0 < u) (hv : v = u * (1 + 1 / ℓ)) (hJ : J' = J + 1)
    (hut : u ≤ t) (htv : t ≤ v) (hv1 : v ≤ 1)
    (h0 : J - ℓ * u + μ / 2 * (max (1 - u) 0) ^ 2 + 1 / 2 * max (1 - u) 0 ≤ d)
    (h1 : J' - ℓ * v + μ / 2 * (max (1 - v) 0) ^ 2 + 1 / 2 * max (1 - v) 0 ≤ d) :
    J + ℓ * (t - u) / u - ℓ * t + μ / 2 * (1 - t) ^ 2 + (1 - t) / 2 ≤ d := by
  subst hv hJ
  obtain ⟨w, hw⟩ : ∃ w, w = u / ℓ := ⟨_, rfl⟩
  have hw0 : 0 < w := by rw [hw]; positivity
  have hne : ℓ ≠ 0 := hℓ.ne'
  have hune : u ≠ 0 := hu.ne'
  have hwne : w ≠ 0 := hw0.ne'
  have hR : u * (1 + 1 / ℓ) = u + w := by rw [hw]; ring
  rw [hR] at htv hv1 h1
  have hm0 : max (1 - u) 0 = 1 - u := max_eq_left (by linarith)
  have hm1 : max (1 - (u + w)) 0 = 1 - (u + w) := max_eq_left (by linarith)
  rw [hm0] at h0
  rw [hm1] at h1
  obtain ⟨s, hs⟩ : ∃ s, s = (t - u) / w := ⟨_, rfl⟩
  have hs0 : 0 ≤ s := by rw [hs]; exact div_nonneg (by linarith) hw0.le
  have hs1 : s ≤ 1 := by rw [hs, div_le_one hw0]; linarith
  have hsw : s * w = t - u := by rw [hs]; field_simp
  have hts : ℓ * (t - u) / u = s := by
    rw [hs, hw]; field_simp
  rw [hts]
  have ht : t = u + s * w := by linarith
  have key : (1 - s) * (J - ℓ * u + μ / 2 * (1 - u) ^ 2 + 1 / 2 * (1 - u))
      + s * ((J + 1) - ℓ * (u + w) + μ / 2 * (1 - (u + w)) ^ 2 + 1 / 2 * (1 - (u + w)))
      = J + s - ℓ * t + μ / 2 * (1 - t) ^ 2 + (1 - t) / 2 + μ / 2 * (s * (1 - s) * w ^ 2) := by
    rw [ht]; ring
  have hs1' : 0 ≤ 1 - s := by linarith
  have hV : 0 ≤ μ / 2 * (s * (1 - s) * w ^ 2) := by positivity
  nlinarith [mul_le_mul_of_nonneg_left h0 hs1', mul_le_mul_of_nonneg_left h1 hs0]

/-- Mixing the bounds (6, second form) at two consecutive indices so that the
mean of `U` equals `t`, keeping the variance term `(t - u)(v - t)`. -/
lemma mix_var {ℓ d μ t u v J J' : ℝ} (hℓ : 0 < ℓ)
    (hu : 0 < u) (hv : v = u * (1 + 1 / ℓ)) (hJ : J' = J + 1)
    (hut : u ≤ t) (htv : t ≤ v) (hv1 : v ≤ 1)
    (h0 : J - ℓ * u + μ / 2 * (max (1 - u) 0) ^ 2 + 1 / 2 * max (1 - u) 0 ≤ d)
    (h1 : J' - ℓ * v + μ / 2 * (max (1 - v) 0) ^ 2 + 1 / 2 * max (1 - v) 0 ≤ d) :
    J + ℓ * (t - u) / u - ℓ * t + μ / 2 * (1 - t) ^ 2 + (1 - t) / 2
      + μ / 2 * ((t - u) * (v - t)) ≤ d := by
  subst hJ
  obtain ⟨w, hw⟩ : ∃ w, w = u / ℓ := ⟨_, rfl⟩
  have hw0 : 0 < w := by rw [hw]; positivity
  have hne : ℓ ≠ 0 := hℓ.ne'
  have hune : u ≠ 0 := hu.ne'
  have hwne : w ≠ 0 := hw0.ne'
  have hR : v = u + w := by rw [hv, hw]; field_simp
  rw [hR] at htv hv1 h1 ⊢
  have hm0 : max (1 - u) 0 = 1 - u := max_eq_left (by linarith)
  have hm1 : max (1 - (u + w)) 0 = 1 - (u + w) := max_eq_left (by linarith)
  rw [hm0] at h0
  rw [hm1] at h1
  obtain ⟨s, hs⟩ : ∃ s, s = (t - u) / w := ⟨_, rfl⟩
  have hs0 : 0 ≤ s := by rw [hs]; exact div_nonneg (by linarith) hw0.le
  have hs1 : s ≤ 1 := by rw [hs, div_le_one hw0]; linarith
  have hsw : s * w = t - u := by rw [hs]; field_simp
  have hts : ℓ * (t - u) / u = s := by
    rw [hs, hw]; field_simp
  rw [hts]
  have ht : t = u + s * w := by linarith
  have key : (1 - s) * (J - ℓ * u + μ / 2 * (1 - u) ^ 2 + 1 / 2 * (1 - u))
      + s * ((J + 1) - ℓ * (u + w) + μ / 2 * (1 - (u + w)) ^ 2 + 1 / 2 * (1 - (u + w)))
      = J + s - ℓ * t + μ / 2 * (1 - t) ^ 2 + (1 - t) / 2
        + μ / 2 * ((t - u) * ((u + w) - t)) := by
    have hl : ℓ * w = u := by rw [hw]; field_simp
    rw [ht]; linear_combination (-(s) * (1 - s) + s * (1 - s)) * hl + (s - s) * hl
  have hs1' : 0 ≤ 1 - s := by linarith
  nlinarith [mul_le_mul_of_nonneg_left h0 hs1', mul_le_mul_of_nonneg_left h1 hs0]

/-! ### The ranges of `ℓ` -/

lemma direct_bound {ℓ d μ : ℝ}
    (h6b : ∀ j : ℕ, (j : ℝ) - ℓ * (6141/20000 * (1 + 1/ℓ) ^ j)
        + μ / 2 * (max (1 - 6141/20000 * (1 + 1/ℓ) ^ j) 0) ^ 2
        + 1/2 * max (1 - 6141/20000 * (1 + 1/ℓ) ^ j) 0 ≤ d) :
    -(ℓ * (6141/20000)) + μ / 2 * (1 - 6141/20000) ^ 2 + (1 - 6141/20000) / 2 ≤ d := by
  have h0 := h6b 0
  simp only [Nat.cast_zero, pow_zero, mul_one] at h0
  rw [max_eq_left (by norm_num : (0 : ℝ) ≤ 1 - 6141 / 20000)] at h0
  linarith

/-- Small `ℓ`: the `j = 0` bound alone. -/
lemma small_ell {ℓ d μ μ0 c ℓd : ℝ} (hℓ : ℓ ≤ ℓd) (hμ : μ0 ≤ μ)
    (hnum : ℓd * (6141/20000) + 11858/100000 * μ0 + c
      ≤ (1 - 6141/20000) ^ 2 / 2 * μ0 + (1 - 6141/20000) / 2)
    (h6b : ∀ j : ℕ, (j : ℝ) - ℓ * (6141/20000 * (1 + 1/ℓ) ^ j)
        + μ / 2 * (max (1 - 6141/20000 * (1 + 1/ℓ) ^ j) 0) ^ 2
        + 1/2 * max (1 - 6141/20000 * (1 + 1/ℓ) ^ j) 0 ≤ d) :
    11858 / 100000 * μ + c ≤ d := by
  have h0 := direct_bound h6b
  have hk : (11858 / 100000 : ℝ) ≤ (1 - 6141/20000) ^ 2 / 2 := by norm_num
  nlinarith [mul_le_mul_of_nonneg_left hμ (sub_nonneg.2 hk),
    mul_le_mul_of_nonneg_right hℓ (by norm_num : (0 : ℝ) ≤ 6141/20000)]

/-- Mixing the indices `0` and `1`, for `513/1000 ≤ q (1 + 1/ℓ)`. -/
lemma mid0_bound {ℓ d μ : ℝ} (hℓ : 1 ≤ ℓ) (hμ : 0 ≤ μ)
    (hvt : 513 / 1000 ≤ 6141/20000 * (1 + 1/ℓ))
    (h6b : ∀ j : ℕ, (j : ℝ) - ℓ * (6141/20000 * (1 + 1/ℓ) ^ j)
        + μ / 2 * (max (1 - 6141/20000 * (1 + 1/ℓ) ^ j) 0) ^ 2
        + 1/2 * max (1 - 6141/20000 * (1 + 1/ℓ) ^ j) 0 ≤ d) :
    ℓ * ((513 / 1000) / (6141 / 20000) - 1 - 513 / 1000) + (1 - 513 / 1000) / 2
      + μ / 2 * (1 - 513 / 1000) ^ 2 ≤ d := by
  have hℓ0 : 0 < ℓ := by linarith
  have hx : 1 / ℓ ≤ 1 := by rw [div_le_one hℓ0]; exact hℓ
  have h0 := h6b 0
  have h1 := h6b 1
  rw [Nat.cast_zero] at h0
  rw [Nat.cast_one] at h1
  have hmix := mix_var (t := 513 / 1000) hℓ0 (by positivity) (by ring) (by norm_num)
    (by norm_num) (by rw [pow_one]; exact hvt) (by rw [pow_one]; linarith) h0 h1
  simp only [pow_zero, mul_one, pow_one, zero_add] at hmix
  have hvar : 0 ≤ μ / 2 * ((513 / 1000 - 6141 / 20000) * (6141 / 20000 * (1 + 1 / ℓ) - 513 / 1000)) :=
    mul_nonneg (by linarith) (mul_nonneg (by norm_num) (by linarith))
  have e : ℓ * (513 / 1000 - 6141 / 20000) / (6141 / 20000)
      = ℓ * ((513 / 1000) / (6141 / 20000) - 1) := by ring
  linarith

/-- Mixing the indices `1` and `2`, for `q (1 + 1/ℓ) ≤ 513/1000` and `ℓ ≤ 17/5`. -/
lemma mid1_bound {ℓ d μ : ℝ} (hℓ1 : 149 / 100 ≤ ℓ) (hℓ2 : ℓ ≤ 17 / 5)
    (hut : 6141/20000 * (1 + 1/ℓ) ≤ 513 / 1000)
    (h6b : ∀ j : ℕ, (j : ℝ) - ℓ * (6141/20000 * (1 + 1/ℓ) ^ j)
        + μ / 2 * (max (1 - 6141/20000 * (1 + 1/ℓ) ^ j) 0) ^ 2
        + 1/2 * max (1 - 6141/20000 * (1 + 1/ℓ) ^ j) 0 ≤ d) :
    0 ≤ (513/1000 * ℓ - 6141/20000 * (ℓ + 1)) * (6141/20000 * (ℓ + 1) ^ 2 - 513/1000 * ℓ ^ 2) / ℓ ^ 3 ∧
    1 + (ℓ ^ 2 * (513/1000) / (6141/20000 * (ℓ + 1)) - ℓ) - ℓ * (513/1000) + (1 - 513/1000) / 2
      + μ / 2 * (1 - 513/1000) ^ 2
      + μ / 2 * ((513/1000 * ℓ - 6141/20000 * (ℓ + 1)) * (6141/20000 * (ℓ + 1) ^ 2 - 513/1000 * ℓ ^ 2)
          / ℓ ^ 3) ≤ d := by
  have hℓ0 : 0 < ℓ := by linarith
  have hy1 : 5 / 17 ≤ 1 / ℓ :=
    calc (5 / 17 : ℝ) = 1 / (17 / 5) := by norm_num
      _ ≤ 1 / ℓ := one_div_le_one_div_of_le hℓ0 hℓ2
  have hy2 : 1 / ℓ ≤ 100 / 149 :=
    calc 1 / ℓ ≤ 1 / (149 / 100) := one_div_le_one_div_of_le (by norm_num) hℓ1
      _ = 100 / 149 := by norm_num
  have hsq : (22 / 17 : ℝ) ^ 2 ≤ (1 + 1 / ℓ) ^ 2 := pow_le_pow_left₀ (by norm_num) (by linarith) 2
  have hsq2 : (1 + 1 / ℓ : ℝ) ^ 2 ≤ (17 / 10) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
  have h0 := h6b 1
  have h1 := h6b 2
  rw [Nat.cast_one] at h0
  have hmix := mix_var (t := 513 / 1000) hℓ0 (by positivity) (by ring) (by norm_num)
    (by rw [pow_one]; exact hut) (by nlinarith) (by nlinarith) h0 h1
  simp only [pow_one] at hmix
  have hne : ℓ ≠ 0 := hℓ0.ne'
  have hne1 : ℓ + 1 ≠ 0 := by positivity
  have eX : (513 / 1000 - 6141 / 20000 * (1 + 1 / ℓ)) * (6141 / 20000 * (1 + 1 / ℓ) ^ 2 - 513 / 1000)
      = (513/1000 * ℓ - 6141/20000 * (ℓ + 1)) * (6141/20000 * (ℓ + 1) ^ 2 - 513/1000 * ℓ ^ 2)
          / ℓ ^ 3 := by
    field_simp
  have es : ℓ * (513 / 1000 - 6141 / 20000 * (1 + 1 / ℓ)) / (6141 / 20000 * (1 + 1 / ℓ))
      = ℓ ^ 2 * (513/1000) / (6141/20000 * (ℓ + 1)) - ℓ := by
    field_simp
  have hX : 0 ≤ (513 / 1000 - 6141 / 20000 * (1 + 1 / ℓ)) * (6141 / 20000 * (1 + 1 / ℓ) ^ 2 - 513 / 1000) :=
    mul_nonneg (by linarith) (by nlinarith)
  rw [eX] at hX hmix
  rw [es] at hmix
  exact ⟨hX, by linarith [hmix]⟩

lemma mid1_num4 {ℓ : ℝ} (h1 : 149 / 100 ≤ ℓ) (h2 : ℓ ≤ 17 / 5) :
    0 ≤ 1 + (ℓ ^ 2 * (513/1000) / (6141/20000 * (ℓ + 1)) - ℓ) - ℓ * (513/1000) + (1 - 513/1000) / 2
      - 40/100 + 4 * (1/2 * (1 - 513/1000) ^ 2 - 11858/100000)
      + 4 / 2 * ((513/1000 * ℓ - 6141/20000 * (ℓ + 1)) * (6141/20000 * (ℓ + 1) ^ 2 - 513/1000 * ℓ ^ 2)
          / ℓ ^ 3) := by
  have hℓ0 : 0 < ℓ := by linarith
  have hpoly : 0 ≤ ((1 + (1 - 513/1000) / 2 - 40/100 + 4 * (1/2 * (1 - 513/1000) ^ 2 - 11858/100000)
        - ℓ * (1 + 513/1000)) * (6141/20000 * (ℓ + 1)) * ℓ ^ 3 + ℓ ^ 2 * (513/1000) * ℓ ^ 3
      + 4 / 2 * ((513/1000 * ℓ - 6141/20000 * (ℓ + 1)) * (6141/20000 * (ℓ + 1) ^ 2 - 513/1000 * ℓ ^ 2))
          * (6141/20000 * (ℓ + 1))) := by
    obtain ⟨y, rfl⟩ : ∃ y, ℓ = 149 / 100 + y := ⟨ℓ - 149 / 100, by ring⟩
    have hy : 0 ≤ y := by linarith
    have hy' : y ≤ 191 / 100 := by linarith
    nlinarith [pow_nonneg hy 2, pow_nonneg hy 3, pow_nonneg hy 4, pow_nonneg hy 5,
      mul_nonneg hy (sub_nonneg.2 hy')]
  have e : 1 + (ℓ ^ 2 * (513/1000) / (6141/20000 * (ℓ + 1)) - ℓ) - ℓ * (513/1000) + (1 - 513/1000) / 2
      - 40/100 + 4 * (1/2 * (1 - 513/1000) ^ 2 - 11858/100000)
      + 4 / 2 * ((513/1000 * ℓ - 6141/20000 * (ℓ + 1)) * (6141/20000 * (ℓ + 1) ^ 2 - 513/1000 * ℓ ^ 2)
          / ℓ ^ 3)
      = ((1 + (1 - 513/1000) / 2 - 40/100 + 4 * (1/2 * (1 - 513/1000) ^ 2 - 11858/100000)
        - ℓ * (1 + 513/1000)) * (6141/20000 * (ℓ + 1)) * ℓ ^ 3 + ℓ ^ 2 * (513/1000) * ℓ ^ 3
      + 4 / 2 * ((513/1000 * ℓ - 6141/20000 * (ℓ + 1)) * (6141/20000 * (ℓ + 1) ^ 2 - 513/1000 * ℓ ^ 2))
          * (6141/20000 * (ℓ + 1))) / (6141/20000 * (ℓ + 1) * ℓ ^ 3) := by
    field_simp; ring
  rw [e]
  exact div_nonneg hpoly (by positivity)

lemma mid1_num5 {ℓ : ℝ} (h1 : 33 / 20 ≤ ℓ) (h2 : ℓ ≤ 17 / 5) :
    0 ≤ 1 + (ℓ ^ 2 * (513/1000) / (6141/20000 * (ℓ + 1)) - ℓ) - ℓ * (513/1000) + (1 - 513/1000) / 2
      - 44/100 + 5 * (1/2 * (1 - 513/1000) ^ 2 - 11858/100000)
      + 5 / 2 * ((513/1000 * ℓ - 6141/20000 * (ℓ + 1)) * (6141/20000 * (ℓ + 1) ^ 2 - 513/1000 * ℓ ^ 2)
          / ℓ ^ 3) := by
  have hℓ0 : 0 < ℓ := by linarith
  have hpoly : 0 ≤ ((1 + (1 - 513/1000) / 2 - 44/100 + 5 * (1/2 * (1 - 513/1000) ^ 2 - 11858/100000)
        - ℓ * (1 + 513/1000)) * (6141/20000 * (ℓ + 1)) * ℓ ^ 3 + ℓ ^ 2 * (513/1000) * ℓ ^ 3
      + 5 / 2 * ((513/1000 * ℓ - 6141/20000 * (ℓ + 1)) * (6141/20000 * (ℓ + 1) ^ 2 - 513/1000 * ℓ ^ 2))
          * (6141/20000 * (ℓ + 1))) := by
    obtain ⟨y, rfl⟩ : ∃ y, ℓ = 33 / 20 + y := ⟨ℓ - 33 / 20, by ring⟩
    have hy : 0 ≤ y := by linarith
    have hy' : y ≤ 7 / 4 := by linarith
    nlinarith [pow_nonneg hy 2, pow_nonneg hy 3, pow_nonneg hy 4, pow_nonneg hy 5,
      mul_nonneg hy (sub_nonneg.2 hy')]
  have e : 1 + (ℓ ^ 2 * (513/1000) / (6141/20000 * (ℓ + 1)) - ℓ) - ℓ * (513/1000) + (1 - 513/1000) / 2
      - 44/100 + 5 * (1/2 * (1 - 513/1000) ^ 2 - 11858/100000)
      + 5 / 2 * ((513/1000 * ℓ - 6141/20000 * (ℓ + 1)) * (6141/20000 * (ℓ + 1) ^ 2 - 513/1000 * ℓ ^ 2)
          / ℓ ^ 3)
      = ((1 + (1 - 513/1000) / 2 - 44/100 + 5 * (1/2 * (1 - 513/1000) ^ 2 - 11858/100000)
        - ℓ * (1 + 513/1000)) * (6141/20000 * (ℓ + 1)) * ℓ ^ 3 + ℓ ^ 2 * (513/1000) * ℓ ^ 3
      + 5 / 2 * ((513/1000 * ℓ - 6141/20000 * (ℓ + 1)) * (6141/20000 * (ℓ + 1) ^ 2 - 513/1000 * ℓ ^ 2))
          * (6141/20000 * (ℓ + 1))) / (6141/20000 * (ℓ + 1) * ℓ ^ 3) := by
    field_simp; ring
  rw [e]
  exact div_nonneg hpoly (by positivity)

lemma mid1_num6 {ℓ : ℝ} (h1 : 2 ≤ ℓ) (h2 : ℓ ≤ 17 / 5) :
    0 ≤ 1 + (ℓ ^ 2 * (513/1000) / (6141/20000 * (ℓ + 1)) - ℓ) - ℓ * (513/1000) + (1 - 513/1000) / 2
      - 454/1000 + 6 * (1/2 * (1 - 513/1000) ^ 2 - 11858/100000)
      + 6 / 2 * ((513/1000 * ℓ - 6141/20000 * (ℓ + 1)) * (6141/20000 * (ℓ + 1) ^ 2 - 513/1000 * ℓ ^ 2)
          / ℓ ^ 3) := by
  have hℓ0 : 0 < ℓ := by linarith
  have hpoly : 0 ≤ ((1 + (1 - 513/1000) / 2 - 454/1000 + 6 * (1/2 * (1 - 513/1000) ^ 2 - 11858/100000)
        - ℓ * (1 + 513/1000)) * (6141/20000 * (ℓ + 1)) * ℓ ^ 3 + ℓ ^ 2 * (513/1000) * ℓ ^ 3
      + 6 / 2 * ((513/1000 * ℓ - 6141/20000 * (ℓ + 1)) * (6141/20000 * (ℓ + 1) ^ 2 - 513/1000 * ℓ ^ 2))
          * (6141/20000 * (ℓ + 1))) := by
    obtain ⟨y, rfl⟩ : ∃ y, ℓ = 2 + y := ⟨ℓ - 2, by ring⟩
    have hy : 0 ≤ y := by linarith
    have hy' : y ≤ 7 / 5 := by linarith
    nlinarith [pow_nonneg hy 2, pow_nonneg hy 3, pow_nonneg hy 4, pow_nonneg hy 5,
      mul_nonneg hy (sub_nonneg.2 hy'),
      mul_nonneg hy (sq_nonneg (y - 1 / 3))]
  have e : 1 + (ℓ ^ 2 * (513/1000) / (6141/20000 * (ℓ + 1)) - ℓ) - ℓ * (513/1000) + (1 - 513/1000) / 2
      - 454/1000 + 6 * (1/2 * (1 - 513/1000) ^ 2 - 11858/100000)
      + 6 / 2 * ((513/1000 * ℓ - 6141/20000 * (ℓ + 1)) * (6141/20000 * (ℓ + 1) ^ 2 - 513/1000 * ℓ ^ 2)
          / ℓ ^ 3)
      = ((1 + (1 - 513/1000) / 2 - 454/1000 + 6 * (1/2 * (1 - 513/1000) ^ 2 - 11858/100000)
        - ℓ * (1 + 513/1000)) * (6141/20000 * (ℓ + 1)) * ℓ ^ 3 + ℓ ^ 2 * (513/1000) * ℓ ^ 3
      + 6 / 2 * ((513/1000 * ℓ - 6141/20000 * (ℓ + 1)) * (6141/20000 * (ℓ + 1) ^ 2 - 513/1000 * ℓ ^ 2))
          * (6141/20000 * (ℓ + 1))) / (6141/20000 * (ℓ + 1) * ℓ ^ 3) := by
    field_simp; ring
  rw [e]
  exact div_nonneg hpoly (by positivity)

/-- Large `ℓ`: output of the logarithmic mixing argument (`t = 513/1000`). -/
lemma large_out {ℓ d μ : ℝ} (hℓ : 17 / 5 ≤ ℓ)
    (h6b : ∀ j : ℕ, (j : ℝ) - ℓ * (6141/20000 * (1 + 1/ℓ) ^ j)
        + μ / 2 * (max (1 - 6141/20000 * (1 + 1/ℓ) ^ j) 0) ^ 2
        + 1/2 * max (1 - 6141/20000 * (1 + 1/ℓ) ^ j) 0 ≤ d) :
    ∃ u r : ℝ, 395 / 1000 ≤ u ∧ 1 ≤ r ∧ r ≤ 1 + 1 / ℓ ∧ u * r = 513 / 1000 ∧
      513 / 1000 * (ℓ + 1 / 2 - 1 / (12 * ℓ)) - (ℓ + 1 / 2) * ((r - 1 / r) / 2)
        + ℓ * (r - 1) - ℓ * (513 / 1000) + μ / 2 * (1 - 513 / 1000) ^ 2 + (1 - 513 / 1000) / 2
        + μ / 2 * (u ^ 2 * ((r - 1) * (1 / ℓ - (r - 1)))) ≤ d := by
  classical
  have hℓ0 : 0 < ℓ := by linarith
  have hx0 : 0 < 1 / ℓ := by positivity
  have hx1 : 1 / ℓ ≤ 5 / 17 :=
    calc 1 / ℓ ≤ 1 / (17 / 5) := one_div_le_one_div_of_le (by norm_num) hℓ
      _ = 5 / 17 := by norm_num
  have hR1 : 1 < 1 + 1 / ℓ := by linarith
  have hex : ∃ n : ℕ, (513 / 1000 : ℝ) < 6141 / 20000 * (1 + 1 / ℓ) ^ n := by
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt ((513 / 1000 : ℝ) / (6141 / 20000)) hR1
    refine ⟨n, ?_⟩
    rw [div_lt_iff₀ (by norm_num)] at hn
    linarith
  have hNspec := Nat.find_spec hex
  have hN0 : Nat.find hex ≠ 0 := by
    intro h0
    rw [h0] at hNspec
    norm_num at hNspec
  obtain ⟨j, hj⟩ : ∃ j, Nat.find hex = j + 1 := ⟨Nat.find hex - 1, by omega⟩
  have hjmin : ¬ (513 / 1000 : ℝ) < 6141 / 20000 * (1 + 1 / ℓ) ^ j :=
    Nat.find_min hex (by omega)
  rw [hj] at hNspec
  have hut : 6141 / 20000 * (1 + 1 / ℓ) ^ j ≤ (513 / 1000 : ℝ) := not_lt.mp hjmin
  have hv : 6141 / 20000 * (1 + 1 / ℓ) ^ (j + 1)
      = 6141 / 20000 * (1 + 1 / ℓ) ^ j * (1 + 1 / ℓ) := by
    rw [pow_succ]; ring
  have hv1 : 6141 / 20000 * (1 + 1 / ℓ) ^ (j + 1) ≤ (1 : ℝ) := by
    rw [hv]
    calc 6141 / 20000 * (1 + 1 / ℓ) ^ j * (1 + 1 / ℓ) ≤ 513 / 1000 * (22 / 17) :=
          mul_le_mul hut (by linarith) (by positivity) (by norm_num)
      _ ≤ 1 := by norm_num
  have hmix := mix_var (μ := μ) (t := 513 / 1000) (J := (j : ℝ)) hℓ0 (by positivity) hv
    (by push_cast; ring) hut hNspec.le hv1 (h6b j) (h6b (j + 1))
  rw [hv] at hmix hNspec
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = 6141 / 20000 * (1 + 1 / ℓ) ^ j := ⟨_, rfl⟩
  rw [← hu] at hmix hut hNspec
  have hupos : 0 < u := by rw [hu]; positivity
  have hune : u ≠ 0 := hupos.ne'
  set L := Real.log (1 + 1 / ℓ) with hL
  have hLpos : 0 < L := Real.log_pos hR1
  have hlogu : Real.log u = Real.log (6141 / 20000) + j * L := by
    rw [hu, Real.log_mul (by norm_num) (by positivity), Real.log_pow]
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = (513 / 1000) / u := ⟨_, rfl⟩
  have hr1 : 1 ≤ r := by rw [hr, le_div_iff₀ hupos]; linarith
  have hB0 : 0 ≤ Real.log r := Real.log_nonneg hr1
  have hB1 : Real.log r ≤ (r - 1 / r) / 2 := log_le_half_sub_inv hr1
  have hA : 513 / 1000 ≤ Real.log ((513 / 1000) / (6141 / 20000)) := log_tq
  have hjL : (j : ℝ) * L = Real.log ((513 / 1000) / (6141 / 20000)) - Real.log r := by
    rw [hr, Real.log_div (by norm_num) (by norm_num), Real.log_div (by norm_num) hune, hlogu]
    ring
  have hLP : L * (ℓ + 1 / 2 - 1 / (12 * ℓ)) ≤ 1 := log_R_upper (by linarith)
  have hLl : 1 ≤ (ℓ + 1 / 2) * L := log_R_lower hℓ0
  have hP : 0 < ℓ + 1 / 2 - 1 / (12 * ℓ) := by
    have : 1 / (12 * ℓ) ≤ 1 / 12 := one_div_le_one_div_of_le (by norm_num) (by linarith)
    linarith
  have hA0 : 0 ≤ Real.log ((513 / 1000) / (6141 / 20000)) := by linarith
  have hJ : Real.log ((513 / 1000) / (6141 / 20000)) * (ℓ + 1 / 2 - 1 / (12 * ℓ))
      - Real.log r * (ℓ + 1 / 2) ≤ j := by
    have key : (Real.log ((513 / 1000) / (6141 / 20000)) * (ℓ + 1 / 2 - 1 / (12 * ℓ))
        - Real.log r * (ℓ + 1 / 2)) * L ≤ j * L := by
      rw [hjL]
      nlinarith [mul_le_mul_of_nonneg_left hLP hA0, mul_le_mul_of_nonneg_left hLl hB0]
    exact le_of_mul_le_mul_right key hLpos
  have hZ : ℓ * (513 / 1000 - u) / u = ℓ * (r - 1) := by
    rw [hr]; field_simp
  have hur : u * r = 513 / 1000 := by rw [hr]; field_simp
  have hVar : (513 / 1000 - u) * (u * (1 + 1 / ℓ) - 513 / 1000)
      = u ^ 2 * ((r - 1) * (1 / ℓ - (r - 1))) := by
    rw [← hur]; ring
  rw [hZ, hVar] at hmix
  have hAP : 513 / 1000 * (ℓ + 1 / 2 - 1 / (12 * ℓ)) ≤
      Real.log ((513 / 1000) / (6141 / 20000)) * (ℓ + 1 / 2 - 1 / (12 * ℓ)) :=
    mul_le_mul_of_nonneg_right hA hP.le
  have hBφ : Real.log r * (ℓ + 1 / 2) ≤ (r - 1 / r) / 2 * (ℓ + 1 / 2) :=
    mul_le_mul_of_nonneg_right hB1 (by linarith)
  refine ⟨u, r, ?_, hr1, ?_, hur, ?_⟩
  · nlinarith [mul_le_mul_of_nonneg_left (show (1 + 1 / ℓ : ℝ) ≤ 22 / 17 by linarith) hupos.le]
  · rw [hr, div_le_iff₀ hupos]; nlinarith [hNspec]
  · linarith [hmix, hJ, hAP, hBφ]

lemma quad_final {ℓ r m E : ℝ} (hℓ : 0 < ℓ) (hr1 : 1 ≤ r) (hrR : r ≤ 1 + 1 / ℓ)
    (hm : 0 ≤ m) (hβ : 0 < ℓ - 1 / 2 - m) (hE : 0 ≤ E)
    (hdisc : (ℓ - m - 2 * (ℓ * E)) ^ 2 ≤ 8 * (ℓ * E) * (ℓ * (ℓ - 1 / 2 - m))) :
    0 ≤ E + (r - 1) * ((ℓ - 1 / 2) * (r - 1) - 1) / (2 * r)
        + m / 2 * ((r - 1) * (1 / ℓ - (r - 1))) := by
  obtain ⟨x, rfl⟩ : ∃ x, r = 1 + x := ⟨r - 1, by ring⟩
  obtain ⟨y, hy⟩ : ∃ y, y = 1 / ℓ := ⟨_, rfl⟩
  have hly : ℓ * y = 1 := by rw [hy]; field_simp
  rw [← hy] at hrR ⊢
  simp only [add_sub_cancel_left]
  have hx0 : 0 ≤ x := by linarith
  have hxy : x ≤ y := by linarith
  have hw : 0 ≤ x * (y - x) := mul_nonneg hx0 (by linarith)
  have hpos : 0 < ℓ * (ℓ - 1 / 2 - m) := mul_pos hℓ hβ
  have hPq : 0 ≤ ℓ * (ℓ - 1 / 2 - m) * x ^ 2 - (ℓ - m - 2 * (ℓ * E)) * x + 2 * (ℓ * E) := by
    have h4 : 0 ≤ 4 * (ℓ * (ℓ - 1 / 2 - m)) *
        (ℓ * (ℓ - 1 / 2 - m) * x ^ 2 - (ℓ - m - 2 * (ℓ * E)) * x + 2 * (ℓ * E)) := by
      nlinarith [sq_nonneg (2 * (ℓ * (ℓ - 1 / 2 - m)) * x - (ℓ - m - 2 * (ℓ * E)))]
    by_contra hneg
    have hneg := not_le.mp hneg
    have := mul_neg_of_pos_of_neg (by linarith : 0 < 4 * (ℓ * (ℓ - 1 / 2 - m))) hneg
    linarith
  have hmain : 0 ≤ ℓ * (2 * E * (1 + x) + x * ((ℓ - 1 / 2) * x - 1) + m * (x * (y - x))) := by
    have e : ℓ * (2 * E * (1 + x) + x * ((ℓ - 1 / 2) * x - 1) + m * (x * (y - x)))
        = ℓ * (ℓ - 1 / 2 - m) * x ^ 2 - (ℓ - m - 2 * (ℓ * E)) * x + 2 * (ℓ * E) := by
      linear_combination (m * x) * hly
    rw [e]; exact hPq
  have hnn : 0 ≤ 2 * E * (1 + x) + x * ((ℓ - 1 / 2) * x - 1) + m * (x * (y - x)) := by
    by_contra hneg
    have hneg := not_le.mp hneg
    have := mul_neg_of_pos_of_neg hℓ hneg
    linarith
  have hN : 0 ≤ 2 * E * (1 + x) + x * ((ℓ - 1 / 2) * x - 1) + m * (x * (y - x)) * (1 + x) := by
    nlinarith [mul_nonneg (mul_nonneg hm hw) hx0]
  have e : E + x * ((ℓ - 1 / 2) * x - 1) / (2 * (1 + x)) + m / 2 * (x * (y - x))
      = (2 * E * (1 + x) + x * ((ℓ - 1 / 2) * x - 1) + m * (x * (y - x)) * (1 + x))
          / (2 * (1 + x)) := by
    have : (1 + x) ≠ 0 := by linarith
    field_simp
  rw [e]
  exact div_nonneg hN (by linarith)

lemma large_final {ℓ d μ μ0 c : ℝ} (hℓ : 17 / 5 ≤ ℓ) (hμ0 : 0 ≤ μ0) (hμ : μ0 ≤ μ)
    (hE : 0 ≤ (513 / 2000 + 487 / 2000 + μ0 * (1 / 2 * (487 / 1000) ^ 2 - 11858 / 100000) - c) * ℓ
      - 513 / 12000)
    (hβ : 0 < ℓ - 1 / 2 - μ0 * (395 / 1000) ^ 2)
    (hdisc : (ℓ - μ0 * (395 / 1000) ^ 2 - 2 * ((513 / 2000 + 487 / 2000 + μ0 * (1 / 2 * (487 / 1000) ^ 2 - 11858 / 100000) - c) * ℓ
      - 513 / 12000)) ^ 2 ≤ 8 * ((513 / 2000 + 487 / 2000 + μ0 * (1 / 2 * (487 / 1000) ^ 2 - 11858 / 100000) - c) * ℓ
      - 513 / 12000) * (ℓ * (ℓ - 1 / 2 - μ0 * (395 / 1000) ^ 2)))
    (h6b : ∀ j : ℕ, (j : ℝ) - ℓ * (6141/20000 * (1 + 1/ℓ) ^ j)
        + μ / 2 * (max (1 - 6141/20000 * (1 + 1/ℓ) ^ j) 0) ^ 2
        + 1/2 * max (1 - 6141/20000 * (1 + 1/ℓ) ^ j) 0 ≤ d) :
    11858 / 100000 * μ + c ≤ d := by
  obtain ⟨u, r, hu, hr1, hrR, hur, hd⟩ := large_out (μ := μ) hℓ h6b
  have hℓ0 : 0 < ℓ := by linarith
  obtain ⟨E, hEdef⟩ : ∃ E : ℝ, E = 513 / 1000 * (ℓ + 1 / 2 - 1 / (12 * ℓ)) - ℓ * (513 / 1000)
      + (1 - 513 / 1000) / 2 + μ0 * (1 / 2 * (1 - 513 / 1000) ^ 2 - 11858 / 100000) - c := ⟨_, rfl⟩
  have hEℓ : ℓ * E = (513 / 2000 + 487 / 2000 + μ0 * (1 / 2 * (487 / 1000) ^ 2 - 11858 / 100000) - c) * ℓ
      - 513 / 12000 := by
    rw [hEdef]; field_simp; ring
  have hE' : 0 ≤ E := by
    by_contra hneg
    have hneg := not_le.mp hneg
    have := mul_neg_of_pos_of_neg hℓ0 hneg
    rw [hEℓ] at this
    linarith
  have hq := quad_final (m := μ0 * (395 / 1000) ^ 2) hℓ0 hr1 hrR (by positivity) hβ hE'
    (by rw [hEℓ]; exact hdisc)
  have hK : ℓ * (r - 1) - (ℓ + 1 / 2) * ((r - 1 / r) / 2)
      = (r - 1) * ((ℓ - 1 / 2) * (r - 1) - 1) / (2 * r) := by
    have : r ≠ 0 := by linarith
    field_simp; ring
  have hw : 0 ≤ (r - 1) * (1 / ℓ - (r - 1)) := mul_nonneg (by linarith) (by linarith)
  have hmu : μ0 * (395 / 1000) ^ 2 ≤ μ * u ^ 2 :=
    mul_le_mul hμ (pow_le_pow_left₀ (by norm_num) hu 2) (by positivity) (by linarith)
  have h2 : μ0 * (395 / 1000) ^ 2 / 2 * ((r - 1) * (1 / ℓ - (r - 1)))
      ≤ μ / 2 * (u ^ 2 * ((r - 1) * (1 / ℓ - (r - 1)))) := by
    nlinarith [mul_le_mul_of_nonneg_right hmu hw]
  have h3 : 0 ≤ (μ - μ0) * (1 / 2 * (1 - 513 / 1000) ^ 2 - 11858 / 100000) :=
    mul_nonneg (by linarith) (by norm_num)
  rw [hEdef] at hq
  nlinarith [hd, hK, hq, h2, h3]

lemma large4 {ℓ d μ : ℝ} (hℓ : 17 / 5 ≤ ℓ) (hμ : 4 ≤ μ)
    (h6b : ∀ j : ℕ, (j : ℝ) - ℓ * (6141/20000 * (1 + 1/ℓ) ^ j)
        + μ / 2 * (max (1 - 6141/20000 * (1 + 1/ℓ) ^ j) 0) ^ 2
        + 1/2 * max (1 - 6141/20000 * (1 + 1/ℓ) ^ j) 0 ≤ d) :
    11858 / 100000 * μ + 40 / 100 ≤ d := by
  refine large_final (μ0 := 4) (c := 40 / 100) hℓ (by norm_num) hμ ?_ ?_ ?_ h6b
  · nlinarith
  · norm_num; linarith
  · obtain ⟨y, rfl⟩ : ∃ y, ℓ = 17 / 5 + y := ⟨ℓ - 17 / 5, by ring⟩
    have hy : 0 ≤ y := by linarith
    nlinarith [pow_nonneg hy 2, pow_nonneg hy 3, pow_nonneg hy 4]

lemma large5 {ℓ d μ : ℝ} (hℓ : 17 / 5 ≤ ℓ) (hμ : 5 ≤ μ)
    (h6b : ∀ j : ℕ, (j : ℝ) - ℓ * (6141/20000 * (1 + 1/ℓ) ^ j)
        + μ / 2 * (max (1 - 6141/20000 * (1 + 1/ℓ) ^ j) 0) ^ 2
        + 1/2 * max (1 - 6141/20000 * (1 + 1/ℓ) ^ j) 0 ≤ d) :
    11858 / 100000 * μ + 44 / 100 ≤ d := by
  refine large_final (μ0 := 5) (c := 44 / 100) hℓ (by norm_num) hμ ?_ ?_ ?_ h6b
  · nlinarith
  · norm_num; linarith
  · obtain ⟨y, rfl⟩ : ∃ y, ℓ = 17 / 5 + y := ⟨ℓ - 17 / 5, by ring⟩
    have hy : 0 ≤ y := by linarith
    nlinarith [pow_nonneg hy 2, pow_nonneg hy 3, pow_nonneg hy 4]

lemma large6 {ℓ d μ : ℝ} (hℓ : 17 / 5 ≤ ℓ) (hμ : 6 ≤ μ)
    (h6b : ∀ j : ℕ, (j : ℝ) - ℓ * (6141/20000 * (1 + 1/ℓ) ^ j)
        + μ / 2 * (max (1 - 6141/20000 * (1 + 1/ℓ) ^ j) 0) ^ 2
        + 1/2 * max (1 - 6141/20000 * (1 + 1/ℓ) ^ j) 0 ≤ d) :
    11858 / 100000 * μ + 454 / 1000 ≤ d := by
  refine large_final (μ0 := 6) (c := 454 / 1000) hℓ (by norm_num) hμ ?_ ?_ ?_ h6b
  · nlinarith
  · norm_num; linarith
  · obtain ⟨y, rfl⟩ : ∃ y, ℓ = 17 / 5 + y := ⟨ℓ - 17 / 5, by ring⟩
    have hy : 0 ≤ y := by linarith
    nlinarith [pow_nonneg hy 2, pow_nonneg hy 3, pow_nonneg hy 4]

lemma claim4 {ℓ d μ : ℝ} (hℓ : 1 ≤ ℓ) (hμ : 4 ≤ μ)
    (h6b : ∀ j : ℕ, (j : ℝ) - ℓ * (6141/20000 * (1 + 1/ℓ) ^ j)
        + μ / 2 * (max (1 - 6141/20000 * (1 + 1/ℓ) ^ j) 0) ^ 2
        + 1/2 * max (1 - 6141/20000 * (1 + 1/ℓ) ^ j) 0 ≤ d) :
    11858 / 100000 * μ + 40 / 100 ≤ d := by
  rcases le_or_gt ℓ (7 / 5) with h | h
  · exact small_ell h hμ (by norm_num) h6b
  rcases le_or_gt (513 / 1000 : ℝ) (6141/20000 * (1 + 1/ℓ)) with h' | h'
  · have := mid0_bound hℓ (by linarith) h' h6b
    nlinarith
  rcases le_or_gt ℓ (17 / 5) with h2 | h2
  · have hℓ32 : 149 / 100 ≤ ℓ := by
      by_contra hlt
      have hlt := not_le.mp hlt
      have : 100 / 149 ≤ 1 / ℓ := by
        calc (100 / 149 : ℝ) = 1 / (149 / 100) := by norm_num
          _ ≤ 1 / ℓ := one_div_le_one_div_of_le (by linarith) hlt.le
      linarith
    obtain ⟨hX, hd⟩ := mid1_bound hℓ32 h2 h'.le h6b
    have hT := mid1_num4 hℓ32 h2
    nlinarith [mul_nonneg (sub_nonneg.2 hμ) hX]
  · exact large4 h2.le hμ h6b

lemma claim5 {ℓ d μ : ℝ} (hℓ : 1 ≤ ℓ) (hμ : 5 ≤ μ)
    (h6b : ∀ j : ℕ, (j : ℝ) - ℓ * (6141/20000 * (1 + 1/ℓ) ^ j)
        + μ / 2 * (max (1 - 6141/20000 * (1 + 1/ℓ) ^ j) 0) ^ 2
        + 1/2 * max (1 - 6141/20000 * (1 + 1/ℓ) ^ j) 0 ≤ d) :
    11858 / 100000 * μ + 44 / 100 ≤ d := by
  rcases le_or_gt ℓ (33 / 20) with h | h
  · exact small_ell h hμ (by norm_num) h6b
  rcases le_or_gt ℓ (17 / 5) with h2 | h2
  · have hut : 6141/20000 * (1 + 1/ℓ) ≤ 513 / 1000 := by
      have : 1 / ℓ ≤ 20 / 33 :=
        calc 1 / ℓ ≤ 1 / (33 / 20) := one_div_le_one_div_of_le (by norm_num) h.le
          _ = 20 / 33 := by norm_num
      linarith
    obtain ⟨hX, hd⟩ := mid1_bound (by linarith) h2 hut h6b
    have hT := mid1_num5 h.le h2
    nlinarith [mul_nonneg (sub_nonneg.2 hμ) hX]
  · exact large5 h2.le hμ h6b

lemma claim6 {ℓ d μ : ℝ} (hℓ : 1 ≤ ℓ) (hμ : 6 ≤ μ)
    (h6b : ∀ j : ℕ, (j : ℝ) - ℓ * (6141/20000 * (1 + 1/ℓ) ^ j)
        + μ / 2 * (max (1 - 6141/20000 * (1 + 1/ℓ) ^ j) 0) ^ 2
        + 1/2 * max (1 - 6141/20000 * (1 + 1/ℓ) ^ j) 0 ≤ d) :
    11858 / 100000 * μ + 454 / 1000 ≤ d := by
  rcases le_or_gt ℓ 2 with h | h
  · exact small_ell h hμ (by norm_num) h6b
  rcases le_or_gt ℓ (17 / 5) with h2 | h2
  · have hut : 6141/20000 * (1 + 1/ℓ) ≤ 513 / 1000 := by
      have : 1 / ℓ ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) h.le
      linarith
    obtain ⟨hX, hd⟩ := mid1_bound (by linarith) h2 hut h6b
    have hT := mid1_num6 h.le h2
    nlinarith [mul_nonneg (sub_nonneg.2 hμ) hX]
  · exact large6 h2.le hμ h6b

theorem gap_from_atoms {ℓ d μ : ℝ} (hℓ : 1 ≤ ℓ) (hμ : 1 ≤ μ)
    (h6a : ∀ j k : ℕ, (j : ℝ) + k - k * (k - 1) / (2 * μ)
        - (ℓ + k) * (6141/20000 * (1 + 1/ℓ) ^ j) ≤ d)
    (h6b : ∀ j : ℕ, (j : ℝ) - ℓ * (6141/20000 * (1 + 1/ℓ) ^ j)
        + μ / 2 * (max (1 - 6141/20000 * (1 + 1/ℓ) ^ j) 0) ^ 2
        + 1/2 * max (1 - 6141/20000 * (1 + 1/ℓ) ^ j) 0 ≤ d) :
    (4 ≤ μ → 11858/100000 * μ + 40/100 ≤ d) ∧ (5 ≤ μ → 11858/100000 * μ + 44/100 ≤ d) ∧
      (6 ≤ μ → 11858/100000 * μ + 454/1000 ≤ d) :=
  ⟨fun h => claim4 hℓ h h6b, fun h => claim5 hℓ h h6b, fun h => claim6 hℓ h h6b⟩

lemma sum_range_cast_id (m : ℕ) : ∑ i ∈ Finset.range m, (i : ℝ) = m * (m - 1) / 2 := by
  induction m with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

/-- The trapezoid bound used for (6): a sum of the decreasing linear function
`(1 - U - i/μ)_+` over `i ≥ 0`. -/
theorem trapezoid {U μ : ℝ} (hμ : 0 < μ) (N : ℕ) (hN : (1 - U) * μ ≤ N) :
    μ / 2 * (max (1 - U) 0) ^ 2 + 1/2 * max (1 - U) 0 ≤
      ∑ i ∈ Finset.range N, max (1 - U - i / μ) 0 := by
  rcases le_or_gt (1 - U) 0 with hneg | hpos
  · rw [max_eq_right hneg]
    have : (0 : ℝ) ≤ ∑ i ∈ Finset.range N, max (1 - U - i / μ) 0 :=
      Finset.sum_nonneg fun i _ => le_max_right _ _
    norm_num
    exact this
  · rw [max_eq_left hpos.le]
    obtain ⟨a, ha⟩ : ∃ a, a = 1 - U := ⟨_, rfl⟩
    rw [← ha] at hpos hN ⊢
    have hmN : ⌈a * μ⌉₊ ≤ N := Nat.ceil_le.mpr hN
    have hm1 : a * μ ≤ ⌈a * μ⌉₊ := Nat.le_ceil _
    have hm2 : (⌈a * μ⌉₊ : ℝ) < a * μ + 1 := Nat.ceil_lt_add_one (by positivity)
    obtain ⟨m, hm⟩ : ∃ m, m = ⌈a * μ⌉₊ := ⟨_, rfl⟩
    rw [← hm] at hmN hm1 hm2
    have hne : μ ≠ 0 := hμ.ne'
    have hsum : ∑ i ∈ Finset.range m, (a - i / μ) = m * a - m * (m - 1) / 2 / μ := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        ← Finset.sum_div, sum_range_cast_id]
    have key : (m : ℝ) * a - m * (m - 1) / 2 / μ - (μ / 2 * a ^ 2 + 1 / 2 * a)
        = (m - a * μ) * (1 - (m - a * μ)) / (2 * μ) := by
      field_simp; ring
    have hk : 0 ≤ (m - a * μ) * (1 - (m - a * μ)) / (2 * μ) :=
      div_nonneg (mul_nonneg (by linarith) (by linarith)) (by positivity)
    calc μ / 2 * a ^ 2 + 1 / 2 * a ≤ ∑ i ∈ Finset.range m, (a - i / μ) := by
          rw [hsum]; linarith
      _ ≤ ∑ i ∈ Finset.range m, max (a - i / μ) 0 :=
          Finset.sum_le_sum fun i _ => le_max_left _ _
      _ ≤ ∑ i ∈ Finset.range N, max (a - i / μ) 0 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.mpr hmN)
            (fun i _ _ => le_max_right _ _)

end OneThird
