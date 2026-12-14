import Mathlib

/-!
# Numerical lemma for the gap bound (3), second inequality (display (4))

`q = 383/1250`, `θ = 0.83`, `η = 0.17`,
`G(ℓ,j,v) = (1+1/ℓ)^j (ℓ + 1/2 - v + v^2/(2(ℓ+1)))`.
-/

namespace OneThird

namespace NumSmooth

/-- `log (1 + 1/ℓ) ≤ 2/(2ℓ+1) + 1/(6ℓ(ℓ+1)(2ℓ+1))`. -/
lemma log_one_add_inv_le {ℓ : ℝ} (hℓ : 0 < ℓ) :
    Real.log (1 + 1/ℓ) ≤ 2 / (2*ℓ+1) + 1 / (6*ℓ*(ℓ+1)*(2*ℓ+1)) := by
  have h2l : 0 < 2*ℓ+1 := by linarith
  have hl1 : 0 < ℓ + 1 := by linarith
  have hsum := Real.hasSum_log_one_add_inv hℓ
  rw [← one_div] at hsum
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = 1 / (2*ℓ+1) := ⟨_, rfl⟩
  rw [← hs] at hsum
  have hs0 : 0 < s := by rw [hs]; exact div_pos one_pos h2l
  have hs1 : s < 1 := by
    rw [hs, div_lt_one h2l]; linarith
  have hs2 : s^2 < 1 := by nlinarith
  have hgeo : HasSum (fun k : ℕ => 2/3 * s * (s^2)^k) (2/3 * s * (1 - s^2)⁻¹) :=
    (hasSum_geometric_of_lt_one (by positivity) hs2).mul_left (2/3 * s)
  have hite : HasSum (fun k : ℕ => if k = 0 then 4/3 * s else 0) (4/3 * s) :=
    hasSum_ite_eq 0 (4/3 * s)
  have hle : Real.log (1 + 1/ℓ) ≤ 2/3 * s * (1 - s^2)⁻¹ + 4/3 * s := by
    refine hasSum_le (fun k => ?_) hsum (hgeo.add hite)
    show 2 * (1 / (2 * (k:ℝ) + 1)) * s ^ (2 * k + 1)
      ≤ 2/3 * s * (s^2)^k + (if k = 0 then 4/3 * s else 0)
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · norm_num
      try linarith
    · have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
      have h3 : (1:ℝ) / (2 * k + 1) ≤ 1/3 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
      have hp : s ^ (2*k+1) = s * (s^2)^k := by ring
      simp only [hk.ne', ↓reduceIte, add_zero]
      rw [hp]
      have hpos : 0 ≤ s * (s^2)^k := by positivity
      nlinarith [mul_le_mul_of_nonneg_right h3 hpos]
  have hid : 2/3 * s * (1 - s^2)⁻¹ + 4/3 * s
      = 2 / (2*ℓ+1) + 1 / (6*ℓ*(ℓ+1)*(2*ℓ+1)) := by
    have hne : (2*ℓ+1)^2 - 1 ≠ 0 := by nlinarith
    rw [hs]
    field_simp
    ring
  linarith

/-- The `v`-part of the smoothing bound, after the substitution `s = 1/(2ℓ+1)`,
`y = 2 s v`. -/
lemma poly_v {s y : ℝ} (hs : 0 < s) (hy0 : 0 ≤ y) (hy : y ≤ 2 * s) :
    (1 + y + y^2/2 + 2/9 * y^3) * ((1+s)*(1-y) + y^2/2) ≤ 1 + s := by
  have h1 : 0 ≤ 2*s - y := by linarith
  have h2 : 0 ≤ 10*s - y := by linarith
  have hb : 0 ≤ s/18 + 2/9*(2*s-y) + (y/36)*(10*s-y) + (y^2/9)*(2*s-y) := by
    nlinarith [mul_nonneg hy0 h2, mul_nonneg (sq_nonneg y) h1]
  have key : 1 + s - (1 + y + y^2/2 + 2/9 * y^3) * ((1+s)*(1-y) + y^2/2)
      = y^2 * (s/18 + 2/9*(2*s-y) + (y/36)*(10*s-y) + (y^2/9)*(2*s-y)) := by ring
  nlinarith [mul_nonneg (sq_nonneg y) hb]

/-- The polynomial inequality behind the case `ℓ ≥ 2`. -/
lemma poly_C {ℓ : ℝ} (hℓ : 2 ≤ ℓ) :
    383/1250 * (27182818286/10000000000) * (ℓ + 1/2) * (12*ℓ*(ℓ+1)*(2*ℓ+1)) ≤
      (8329/10000 * (ℓ + 502/1000) + 383/1250 * (1671/10000)) *
        (12*ℓ*(ℓ+1)*(2*ℓ+1) - (2*ℓ+3)) := by
  obtain ⟨t, rfl⟩ : ∃ t, ℓ = t + 2 := ⟨ℓ - 2, by ring⟩
  have ht : 0 ≤ t := by linarith
  nlinarith [pow_nonneg ht 2, pow_nonneg ht 3, pow_nonneg ht 4]

lemma G_ge {ℓ v : ℝ} (j : ℕ) (hℓ : 1 ≤ ℓ) (_hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    1671/10000 ≤ (1 + 1/ℓ) ^ j * (ℓ + 1/2 - v + v ^ 2 / (2 * (ℓ + 1))) := by
  have hℓ0 : 0 < ℓ := by linarith
  have hR : 1 ≤ (1 + 1/ℓ) ^ j :=
    one_le_pow₀ (by have : 0 < 1/ℓ := one_div_pos.2 hℓ0; linarith)
  have hB : 1/2 ≤ ℓ + 1/2 - v + v ^ 2 / (2 * (ℓ + 1)) := by
    have : 0 ≤ v ^ 2 / (2 * (ℓ + 1)) := div_nonneg (sq_nonneg v) (by linarith)
    linarith
  nlinarith [mul_nonneg (sub_nonneg.2 hR) (le_trans (by norm_num) hB)]

/-- Case `1 ≤ ℓ ≤ 3/2`: `j = 2`, `v = 3/2 - ℓ` (so `h = ℓ + 1`). -/
lemma case1 {ℓ : ℝ} (hℓ : 1 ≤ ℓ) :
    383/1250 * ((1 + 1/ℓ) ^ 2 * (ℓ + 1/2 - (3/2 - ℓ) + (3/2 - ℓ) ^ 2 / (2 * (ℓ + 1)))
        - 1671/10000) ≤
      8329/10000 * (((2:ℕ):ℝ) + 1/2 - (3/2 - ℓ) - 498/1000) := by
  have hℓ0 : 0 < ℓ := by linarith
  have hℓne : ℓ ≠ 0 := hℓ0.ne'
  have hl1 : ℓ + 1 ≠ 0 := by linarith
  have h2 : ((2:ℕ):ℝ) = 2 := by norm_num
  rw [h2]
  obtain ⟨G, hG⟩ : ∃ G : ℝ,
      G = (1 + 1/ℓ) ^ 2 * (ℓ + 1/2 - (3/2 - ℓ) + (3/2 - ℓ) ^ 2 / (2 * (ℓ + 1))) := ⟨_, rfl⟩
  rw [← hG]
  have hG2 : G * (2 * ℓ^2) = 5*ℓ^3 + 4*ℓ^2 - 3/4*ℓ + 1/4 := by
    rw [hG]; field_simp; ring
  have h1 : 0 ≤ ℓ - 1 := by linarith
  have hP : 383/1250 * (5*ℓ^3 + 4*ℓ^2 - 3/4*ℓ + 1/4) - 383/1250 * (1671/10000) * (2*ℓ^2)
      ≤ 8329/10000 * (2 + 1/2 - (3/2 - ℓ) - 498/1000) * (2*ℓ^2) := by
    nlinarith [mul_nonneg (mul_nonneg h1 h1) h1, mul_nonneg h1 h1, h1]
  have hpos : 0 < 2 * ℓ^2 := by positivity
  have : 383/1250 * (G - 1671/10000) * (2 * ℓ^2)
      ≤ 8329/10000 * (2 + 1/2 - (3/2 - ℓ) - 498/1000) * (2*ℓ^2) := by
    nlinarith [hG2, hP]
  exact le_of_mul_le_mul_right this hpos

/-- Case `3/2 ≤ ℓ ≤ 5/2`: `j = 3`, `v = 5/2 - ℓ` (so `h = ℓ + 1`). -/
lemma case_mid {ℓ : ℝ} (hℓ : 3/2 ≤ ℓ) :
    383/1250 * ((1 + 1/ℓ) ^ 3 * (ℓ + 1/2 - (5/2 - ℓ) + (5/2 - ℓ) ^ 2 / (2 * (ℓ + 1)))
        - 1671/10000) ≤
      8329/10000 * (((3:ℕ):ℝ) + 1/2 - (5/2 - ℓ) - 498/1000) := by
  have hℓ0 : 0 < ℓ := by linarith
  have hℓne : ℓ ≠ 0 := hℓ0.ne'
  have hl1 : ℓ + 1 ≠ 0 := by linarith
  have h3 : ((3:ℕ):ℝ) = 3 := by norm_num
  rw [h3]
  obtain ⟨G, hG⟩ : ∃ G : ℝ,
      G = (1 + 1/ℓ) ^ 3 * (ℓ + 1/2 - (5/2 - ℓ) + (5/2 - ℓ) ^ 2 / (2 * (ℓ + 1))) := ⟨_, rfl⟩
  rw [← hG]
  have hGd : G * (2 * ℓ^3 * (ℓ+1))
      = (ℓ+1)^3 * (2*(2*ℓ-2)*(ℓ+1) + (5/2-ℓ)^2) := by
    rw [hG]; field_simp; ring
  have ht : 0 ≤ ℓ - 3/2 := by linarith
  have hP : 383/1250 * ((ℓ+1)^3 * (2*(2*ℓ-2)*(ℓ+1) + (5/2-ℓ)^2))
      - 383/1250 * (1671/10000) * (2 * ℓ^3 * (ℓ+1))
      ≤ 8329/10000 * (ℓ + 502/1000) * (2 * ℓ^3 * (ℓ+1)) := by
    nlinarith [pow_nonneg ht 2, pow_nonneg ht 3, pow_nonneg ht 4, pow_nonneg ht 5]
  have hpos : 0 < 2 * ℓ^3 * (ℓ+1) := by positivity
  have : 383/1250 * (G - 1671/10000) * (2 * ℓ^3 * (ℓ+1))
      ≤ 8329/10000 * (3 + 1/2 - (5/2 - ℓ) - 498/1000) * (2 * ℓ^3 * (ℓ+1)) := by
    nlinarith [hGd, hP]
  exact le_of_mul_le_mul_right this hpos

/-- Case `ℓ ≥ 2`: `j = ⌈ℓ + 1/2⌉`, `v = j - ℓ - 1/2` (so `h = ℓ + 1`). -/
lemma case2 {ℓ : ℝ} (hℓ : 2 ≤ ℓ) : ∃ j : ℕ, 2 ≤ j ∧ ∃ v : ℝ, 0 ≤ v ∧ v ≤ 1 ∧
    1671/10000 ≤ (1 + 1/ℓ) ^ j * (ℓ + 1/2 - v + v ^ 2 / (2 * (ℓ + 1))) ∧
    383/1250 * ((1 + 1/ℓ) ^ j * (ℓ + 1/2 - v + v ^ 2 / (2 * (ℓ + 1))) - 1671/10000) ≤
      8329/10000 * ((j:ℝ) + 1/2 - v - 498/1000) := by
  have hℓ0 : 0 < ℓ := by linarith
  have hℓne : ℓ ≠ 0 := hℓ0.ne'
  have h2l : 0 < 2*ℓ+1 := by linarith
  have h2lne : 2*ℓ+1 ≠ 0 := h2l.ne'
  have hl1 : 0 < ℓ + 1 := by linarith
  have hl1ne : ℓ + 1 ≠ 0 := hl1.ne'
  obtain ⟨n, hn⟩ : ∃ n : ℕ, n = ⌈ℓ + 1/2⌉₊ := ⟨_, rfl⟩
  have hn1 : ℓ + 1/2 ≤ n := by rw [hn]; exact Nat.le_ceil _
  have hn2 : (n:ℝ) < ℓ + 1/2 + 1 := by rw [hn]; exact Nat.ceil_lt_add_one (by linarith)
  have hn3 : 2 ≤ n := by
    have : (2:ℝ) ≤ n := by linarith
    exact_mod_cast this
  obtain ⟨v, hv⟩ : ∃ v : ℝ, v = n - ℓ - 1/2 := ⟨_, rfl⟩
  have hv0 : 0 ≤ v := by linarith
  have hv1 : v ≤ 1 := by linarith
  refine ⟨n, hn3, v, hv0, hv1, G_ge n (by linarith) hv0 hv1, ?_⟩
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = ℓ + 1/2 - v + v ^ 2 / (2 * (ℓ + 1)) := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R : ℝ, R = 1 + 1/ℓ := ⟨_, rfl⟩
  rw [← hB, ← hR]
  have hB0 : 0 ≤ B := by
    have : 0 ≤ v ^ 2 / (2 * (ℓ + 1)) := div_nonneg (sq_nonneg v) (by linarith)
    rw [hB]; linarith
  have hRpos : 0 < R := by
    rw [hR]; have : 0 < 1/ℓ := one_div_pos.2 hℓ0; linarith
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = 1 / (2*ℓ+1) := ⟨_, rfl⟩
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = (2*ℓ + 3) / (12*ℓ*(ℓ+1)*(2*ℓ+1)) := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y : ℝ, y = 2 * s * v := ⟨_, rfl⟩
  have hs0 : 0 < s := by rw [hs]; exact div_pos one_pos h2l
  have hs4 : s ≤ 1/4 := by
    rw [hs, div_le_div_iff₀ h2l (by norm_num)]; linarith
  have hy0 : 0 ≤ y := by rw [hy]; positivity
  have hy2s : y ≤ 2 * s := by
    rw [hy]; nlinarith
  have hy1 : y ≤ 1 := by linarith
  -- the exponent
  have hlog : Real.log R ≤ 2 / (2*ℓ+1) + 1 / (6*ℓ*(ℓ+1)*(2*ℓ+1)) := by
    rw [hR]; exact log_one_add_inv_le hℓ0
  have hexpo : (n:ℝ) * Real.log R ≤ 1 + δ + y := by
    have h1 : (n:ℝ) * Real.log R ≤ n * (2 / (2*ℓ+1) + 1 / (6*ℓ*(ℓ+1)*(2*ℓ+1))) :=
      mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg n)
    have h2 : (n:ℝ) * (2 / (2*ℓ+1) + 1 / (6*ℓ*(ℓ+1)*(2*ℓ+1)))
        = 1 + δ + y + (v - 1) * (1 / (6*ℓ*(ℓ+1)*(2*ℓ+1))) := by
      have hnv : (n:ℝ) = ℓ + 1/2 + v := by linarith
      rw [hnv, hδ, hy, hs]
      field_simp
      ring
    have h3 : (v - 1) * (1 / (6*ℓ*(ℓ+1)*(2*ℓ+1))) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
    linarith
  have hRn : R ^ n ≤ Real.exp 1 * Real.exp δ * Real.exp y := by
    have : R ^ n = Real.exp (n * Real.log R) := by
      rw [Real.exp_nat_mul, Real.exp_log hRpos]
    rw [this, ← Real.exp_add, ← Real.exp_add]
    exact Real.exp_le_exp.2 hexpo
  -- `exp y * B ≤ ℓ + 1/2`
  have hexpy : Real.exp y ≤ 1 + y + y^2/2 + 2/9 * y^3 := by
    have := Real.exp_bound' hy0 hy1 (n := 3) (by norm_num)
    norm_num [Finset.sum_range_succ, Nat.factorial] at this
    linarith
  have hyB : Real.exp y * B ≤ ℓ + 1/2 := by
    have hc := poly_v hs0 hy0 hy2s
    have hK : 0 < 2 * s * (1 + s) := by positivity
    have e1 : (1+s)*(1-y) + y^2/2 = 2 * s * (1 + s) * B := by
      rw [hy, hB, hs]; field_simp; ring
    have e2 : 1 + s = (ℓ + 1/2) * (2 * s * (1 + s)) := by
      rw [hs]; field_simp
    rw [e1] at hc
    have h3 : (1 + y + y^2/2 + 2/9 * y^3) * B * (2 * s * (1 + s))
        ≤ (ℓ + 1/2) * (2 * s * (1 + s)) := by
      calc (1 + y + y^2/2 + 2/9 * y^3) * B * (2 * s * (1 + s))
          = (1 + y + y^2/2 + 2/9 * y^3) * (2 * s * (1 + s) * B) := by ring
        _ ≤ 1 + s := hc
        _ = (ℓ + 1/2) * (2 * s * (1 + s)) := e2
    have h4 := le_of_mul_le_mul_right h3 hK
    calc Real.exp y * B ≤ (1 + y + y^2/2 + 2/9 * y^3) * B :=
          mul_le_mul_of_nonneg_right hexpy hB0
      _ ≤ ℓ + 1/2 := h4
  -- `exp δ * (1 - δ) ≤ 1`
  have hδexp : Real.exp δ * (1 - δ) ≤ 1 := by
    have h := Real.add_one_le_exp (-δ)
    calc Real.exp δ * (1 - δ) ≤ Real.exp δ * Real.exp (-δ) :=
          mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add]; simp
  have hD : 0 < 12*ℓ*(ℓ+1)*(2*ℓ+1) := by positivity
  have hδ1 : 0 < 1 - δ := by
    have : δ < 1 := by
      have h10 : 10 ≤ (ℓ+1)*(2*ℓ+1) := by nlinarith
      rw [hδ, div_lt_one hD]
      nlinarith [mul_le_mul_of_nonneg_left h10 hℓ0.le]
    linarith
  have hE : Real.exp 1 < 27182818286/10000000000 := by
    have := Real.exp_one_lt_d9
    norm_num at this ⊢
    linarith
  have hGδ : R ^ n * B * (1 - δ) ≤ 27182818286/10000000000 * (ℓ + 1/2) := by
    have hBδ : 0 ≤ B * (1 - δ) := mul_nonneg hB0 hδ1.le
    have he1 : 0 < Real.exp 1 := Real.exp_pos 1
    have hexδ : 0 ≤ Real.exp δ * (1 - δ) := mul_nonneg (Real.exp_pos _).le hδ1.le
    calc R ^ n * B * (1 - δ) = R ^ n * (B * (1 - δ)) := by ring
      _ ≤ (Real.exp 1 * Real.exp δ * Real.exp y) * (B * (1 - δ)) :=
          mul_le_mul_of_nonneg_right hRn hBδ
      _ = Real.exp 1 * ((Real.exp y * B) * (Real.exp δ * (1 - δ))) := by ring
      _ ≤ Real.exp 1 * ((ℓ + 1/2) * 1) := by
          apply mul_le_mul_of_nonneg_left _ he1.le
          exact mul_le_mul hyB hδexp hexδ (by linarith)
      _ ≤ 27182818286/10000000000 * (ℓ + 1/2) := by
          nlinarith [mul_lt_mul_of_pos_right hE (show (0:ℝ) < ℓ + 1/2 by linarith)]
  -- the polynomial inequality
  have hδD : (1 - δ) * (12*ℓ*(ℓ+1)*(2*ℓ+1)) = 12*ℓ*(ℓ+1)*(2*ℓ+1) - (2*ℓ+3) := by
    rw [hδ]; field_simp
  have hP' : 383/1250 * (27182818286/10000000000) * (ℓ + 1/2) ≤
      (8329/10000 * (ℓ + 502/1000) + 383/1250 * (1671/10000)) * (1 - δ) := by
    have : 383/1250 * (27182818286/10000000000) * (ℓ + 1/2) * (12*ℓ*(ℓ+1)*(2*ℓ+1)) ≤
        ((8329/10000 * (ℓ + 502/1000) + 383/1250 * (1671/10000)) * (1 - δ))
          * (12*ℓ*(ℓ+1)*(2*ℓ+1)) := by
      calc 383/1250 * (27182818286/10000000000) * (ℓ + 1/2) * (12*ℓ*(ℓ+1)*(2*ℓ+1))
          ≤ (8329/10000 * (ℓ + 502/1000) + 383/1250 * (1671/10000)) *
              (12*ℓ*(ℓ+1)*(2*ℓ+1) - (2*ℓ+3)) := poly_C hℓ
        _ = (8329/10000 * (ℓ + 502/1000) + 383/1250 * (1671/10000)) *
              ((1 - δ) * (12*ℓ*(ℓ+1)*(2*ℓ+1))) := by rw [hδD]
        _ = ((8329/10000 * (ℓ + 502/1000) + 383/1250 * (1671/10000)) * (1 - δ))
              * (12*ℓ*(ℓ+1)*(2*ℓ+1)) := by ring
    exact le_of_mul_le_mul_right this hD
  have hfin : 383/1250 * (R ^ n * B) ≤ 8329/10000 * (ℓ + 502/1000) + 383/1250 * (1671/10000) := by
    have : 383/1250 * (R ^ n * B) * (1 - δ) ≤
        (8329/10000 * (ℓ + 502/1000) + 383/1250 * (1671/10000)) * (1 - δ) := by
      nlinarith [hGδ, hP']
    exact le_of_mul_le_mul_right this hδ1
  linarith

/-- For every `ℓ ≥ 1` some admissible `(j, v)` makes the right side of (4) at least `.414`. -/
lemma key {ℓ : ℝ} (hℓ : 1 ≤ ℓ) : ∃ j : ℕ, 2 ≤ j ∧ ∃ v : ℝ, 0 ≤ v ∧ v ≤ 1 ∧
    1671/10000 ≤ (1 + 1/ℓ) ^ j * (ℓ + 1/2 - v + v ^ 2 / (2 * (ℓ + 1))) ∧
    383/1250 * ((1 + 1/ℓ) ^ j * (ℓ + 1/2 - v + v ^ 2 / (2 * (ℓ + 1))) - 1671/10000) ≤
      8329/10000 * ((j:ℝ) + 1/2 - v - 498/1000) := by
  rcases le_or_gt ℓ (3/2) with h1 | h1
  · exact ⟨2, le_rfl, 3/2 - ℓ, by linarith, by linarith,
      G_ge 2 hℓ (by linarith) (by linarith), case1 hℓ⟩
  · rcases le_or_gt ℓ 2 with h2 | h2
    · exact ⟨3, by norm_num, 5/2 - ℓ, by linarith, by linarith,
        G_ge 3 hℓ (by linarith) (by linarith), case_mid h1.le⟩
    · exact case2 h2.le

end NumSmooth

open NumSmooth in
theorem gap_from_smoothing {ℓ d p w : ℝ} (hℓ : 1 ≤ ℓ) (hp0 : 0 ≤ p) (hpq : p ≤ 383/1250)
    (hw : 1 ≤ w)
    (hs : ∀ j : ℕ, 2 ≤ j → ∀ v : ℝ, 0 ≤ v → v ≤ 1 →
      8329/10000 * (1671/10000) * (2 * w - 1) / 2 ≤
        8329/10000 * (d - (j + 1/2 - v))
          + p * ((1 + 1/ℓ) ^ j * (ℓ + 1/2 - v + v ^ 2 / (2 * (ℓ + 1)))) - 1671/10000 * p) :
    414/1000 + 1671/10000 * w ≤ d := by
  obtain ⟨j, hj, v, hv0, hv1, hG, hkey⟩ := key hℓ
  have h := hs j hj v hv0 hv1
  obtain ⟨G, hGdef⟩ : ∃ G : ℝ,
      G = (1 + 1/ℓ) ^ j * (ℓ + 1/2 - v + v ^ 2 / (2 * (ℓ + 1))) := ⟨_, rfl⟩
  rw [← hGdef] at h hkey hG
  nlinarith [mul_nonneg (sub_nonneg.2 hpq) (sub_nonneg.2 hG)]

end OneThird
