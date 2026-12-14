import SpherePack.ConcSphere

/-!
# Numerical inequalities for `Concentration.lean` (large `d`)
-/

open Real Filter
noncomputable section
namespace SpherePack.Conc

lemma pow_ge_hundred {y : ℝ} (hy : 100 ≤ y) (n : ℕ) : (100 : ℝ) ^ n ≤ y ^ n :=
  pow_le_pow_left₀ (by norm_num) hy n

/-- `√(1/(1-2c)) ≤ exp(c + 3c²)` for `0 ≤ c ≤ 1/4`. -/
lemma sqrt_inv_one_sub_le {c : ℝ} (hc0 : 0 ≤ c) (hc : c ≤ 1 / 4) :
    √(1 / (1 - 2 * c)) ≤ Real.exp (c + 3 * c ^ 2) := by
  have hpos : 0 < 1 - 2 * c := by linarith
  rw [Real.sqrt_le_left (Real.exp_pos _).le, sq, ← Real.exp_add, one_div,
    ← Real.log_le_iff_le_exp (inv_pos.mpr hpos), Real.log_inv]
  have hx : |2 * c| ≤ 1 / 2 := by rw [abs_of_nonneg (by linarith)]; linarith
  have h := neg_log_one_sub_le hx (le_refl _)
  have e : (2 : ℝ) * c + (1 + 4 * (1 / 2)) * (2 * c) ^ 2 / 2 = c + 3 * c ^ 2 + (c + 3 * c ^ 2) := by
    ring
  linarith

lemma core_num {d m : ℕ} {y u lam κ c : ℝ} (hy : 100 ≤ y) (hD : (d : ℝ) = y ^ 20)
    (hm : y ^ 38 ≤ m) (hu0 : 0 ≤ u) (hu : u ≤ 40 * y ^ 2)
    (hlam : lam = y ^ 20 * √(u / m)) (hκ : κ = 12 * lam * y ^ 10)
    (hc : c = (1 + 8 * κ / y ^ 20) * lam ^ 2 / (y ^ 20) ^ 2) :
    κ ≤ y ^ 20 / 4 ∧ c ≤ 1 / 4 ∧
    √(π / (1 / 2 - c)) ^ m / √(2 * π) ^ m * Real.exp (u * y ^ 20 / m) +
        2 * 9 ^ d * Real.exp (-9 * y ^ 20 + lam ^ 2) ≤
      Real.exp (u + (u + 1) * (y ^ 5)⁻¹) := by
  have hy0 : 0 < y := by linarith
  have hmpos : (0 : ℝ) < m := lt_of_lt_of_le (by positivity) hm
  set r := u / (m : ℝ) with hr
  have hr0 : 0 ≤ r := div_nonneg hu0 hmpos.le
  have hrm : r * m = u := div_mul_cancel₀ u hmpos.ne'
  have hr36 : r * y ^ 36 ≤ 40 := by
    have h1 : r * y ^ 36 * y ^ 2 ≤ 40 * y ^ 2 := by
      calc r * y ^ 36 * y ^ 2 = r * y ^ 38 := by ring
        _ ≤ r * m := mul_le_mul_of_nonneg_left hm hr0
        _ = u := hrm
        _ ≤ _ := hu
    exact le_of_mul_le_mul_right h1 (by positivity)
  have hlam0 : 0 ≤ lam := by rw [hlam]; positivity
  have hlam2 : lam ^ 2 = y ^ 40 * r := by
    rw [hlam, mul_pow, Real.sq_sqrt hr0]
    ring
  have hlam2b : lam ^ 2 ≤ 40 * y ^ 4 := by
    rw [hlam2]
    calc y ^ 40 * r = (r * y ^ 36) * y ^ 4 := by ring
      _ ≤ 40 * y ^ 4 := mul_le_mul_of_nonneg_right hr36 (by positivity)
  have hlam7 : lam ≤ 7 * y ^ 2 := by
    have h : lam ^ 2 ≤ (7 * y ^ 2) ^ 2 := by
      calc lam ^ 2 ≤ 40 * y ^ 4 := hlam2b
        _ ≤ 49 * y ^ 4 := by linarith [pow_pos hy0 4]
        _ = (7 * y ^ 2) ^ 2 := by ring
    exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) h
  have hκ0 : 0 ≤ κ := by rw [hκ]; positivity
  have hκ1 : κ ≤ 84 * y ^ 12 := by
    calc κ = 12 * lam * y ^ 10 := hκ
      _ ≤ 12 * (7 * y ^ 2) * y ^ 10 := by gcongr
      _ = 84 * y ^ 12 := by ring
  have hy8 : (100 : ℝ) ^ 8 ≤ y ^ 8 := pow_ge_hundred hy 8
  have hy3 : (100 : ℝ) ^ 3 ≤ y ^ 3 := pow_ge_hundred hy 3
  have hy28 : (100 : ℝ) ^ 28 ≤ y ^ 28 := pow_ge_hundred hy 28
  have hy16 : (100 : ℝ) ^ 16 ≤ y ^ 16 := pow_ge_hundred hy 16
  have hκD : κ ≤ y ^ 20 / 4 := by
    calc κ ≤ 84 * y ^ 12 := hκ1
      _ = 336 * y ^ 12 / 4 := by ring
      _ ≤ y ^ 8 * y ^ 12 / 4 := by gcongr; norm_num at hy8; linarith
      _ = y ^ 20 / 4 := by ring
  set δ := 8 * κ / y ^ 20 with hδdef
  have hδ0 : 0 ≤ δ := by positivity
  have hδ : δ * y ^ 8 ≤ 672 := by
    have : δ * y ^ 8 = 8 * κ / y ^ 12 := by
      rw [hδdef]; field_simp
    rw [this, div_le_iff₀ (by positivity)]
    linarith
  have hδ1 : δ ≤ 1 := by
    have h : δ * y ^ 8 ≤ 1 * y ^ 8 := by norm_num at hy8; linarith
    exact le_of_mul_le_mul_right h (by positivity)
  have hc' : c = (1 + δ) * r := by
    rw [hc, hlam2]
    field_simp
  have hc0 : 0 ≤ c := by rw [hc']; positivity
  have hc36 : c * y ^ 36 ≤ 80 := by
    rw [hc']
    calc (1 + δ) * r * y ^ 36 = (1 + δ) * (r * y ^ 36) := by ring
      _ ≤ 2 * 40 := by
        apply mul_le_mul (by linarith) hr36 (by positivity) (by norm_num)
      _ = 80 := by norm_num
  have hc14 : c ≤ 1 / 4 := by
    have h36 : (100 : ℝ) ^ 36 ≤ y ^ 36 := pow_ge_hundred hy 36
    have h : c * y ^ 36 ≤ (1 / 4) * y ^ 36 := by norm_num at h36; linarith
    exact le_of_mul_le_mul_right h (by positivity)
  refine ⟨hκD, hc14, ?_⟩
  -- the main term
  set w := (y ^ 5)⁻¹ with hw
  have hw0 : 0 < w := by positivity
  have hT1 : √(π / (1 / 2 - c)) ^ m / √(2 * π) ^ m ≤ Real.exp ((1 + δ) * u + 3 * c * ((1 + δ) * u)) := by
    rw [← div_pow, ← Real.sqrt_div' _ (by positivity : (0 : ℝ) ≤ 2 * π)]
    have hq : π / (1 / 2 - c) / (2 * π) = 1 / (1 - 2 * c) := by
      have : 0 < 1 / 2 - c := by linarith
      field_simp
    rw [hq]
    have hmc : (m : ℝ) * c = (1 + δ) * u := by rw [hc', ← hrm]; ring
    calc √(1 / (1 - 2 * c)) ^ m ≤ Real.exp (c + 3 * c ^ 2) ^ m :=
          pow_le_pow_left₀ (Real.sqrt_nonneg _) (sqrt_inv_one_sub_le hc0 hc14) m
      _ = Real.exp (m * (c + 3 * c ^ 2)) := by rw [← Real.exp_nat_mul]
      _ = _ := by
        congr 1
        rw [← hmc]
        ring
  have hA : (1 + δ) * u + 3 * c * ((1 + δ) * u) + u * y ^ 20 / m ≤ u + u * w / 2 := by
    have hsmall : δ + 3 * c * (1 + δ) + y ^ 20 / m ≤ w / 2 := by
      have h1 : δ + 3 * c * (1 + δ) ≤ δ + 6 * c := by
        have := mul_le_mul_of_nonneg_left (by linarith : 1 + δ ≤ 2) hc0
        linarith
      have h2 : 6 * c * y ^ 8 ≤ 1 := by
        have h : 6 * c * y ^ 8 * y ^ 28 ≤ 1 * y ^ 28 := by
          calc 6 * c * y ^ 8 * y ^ 28 = 6 * (c * y ^ 36) := by ring
            _ ≤ 6 * 80 := by linarith
            _ ≤ 1 * y ^ 28 := by norm_num at hy28; linarith
        exact le_of_mul_le_mul_right h (by positivity)
      have hx : y ^ 20 / m * y ^ 8 ≤ 1 := by
        rw [div_mul_eq_mul_div, ← pow_add, div_le_one hmpos]
        have h28 : y ^ 28 ≤ y ^ 38 := pow_le_pow_right₀ (by linarith) (by norm_num)
        calc y ^ (20 + 8) = y ^ 28 := by norm_num
          _ ≤ y ^ 38 := h28
          _ ≤ m := hm
      have h3 : (δ + 6 * c + y ^ 20 / m) * y ^ 8 ≤ 674 := by
        have : (δ + 6 * c + y ^ 20 / m) * y ^ 8 = δ * y ^ 8 + 6 * c * y ^ 8 + y ^ 20 / m * y ^ 8 := by
          ring
        linarith
      have h4 : 674 * 2 * y ^ 5 ≤ y ^ 8 := by
        have : y ^ 8 = y ^ 3 * y ^ 5 := by ring
        rw [this]
        norm_num at hy3
        exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      have h5 : (δ + 6 * c + y ^ 20 / m) * (2 * y ^ 5) ≤ 1 := by
        have hnn : 0 ≤ δ + 6 * c + y ^ 20 / m := by positivity
        have e1 : (δ + 6 * c + y ^ 20 / m) * (674 * 2 * y ^ 5) ≤
            (δ + 6 * c + y ^ 20 / m) * y ^ 8 :=
          mul_le_mul_of_nonneg_left h4 hnn
        have e2 : (δ + 6 * c + y ^ 20 / m) * (2 * y ^ 5) * 674 ≤ 1 * 674 := by
          calc (δ + 6 * c + y ^ 20 / m) * (2 * y ^ 5) * 674 =
                (δ + 6 * c + y ^ 20 / m) * (674 * 2 * y ^ 5) := by ring
            _ ≤ _ := e1
            _ ≤ 674 := h3
            _ = 1 * 674 := by ring
        exact le_of_mul_le_mul_right e2 (by norm_num)
      rw [hw]
      have : δ + 6 * c + y ^ 20 / m ≤ (y ^ 5)⁻¹ / 2 := by
        rw [inv_eq_one_div, div_div, le_div_iff₀ (by positivity)]
        linarith
      linarith
    calc (1 + δ) * u + 3 * c * ((1 + δ) * u) + u * y ^ 20 / m =
          u + u * (δ + 3 * c * (1 + δ) + y ^ 20 / m) := by ring
      _ ≤ u + u * (w / 2) := by gcongr
      _ = u + u * w / 2 := by ring
  -- the error term
  have h9 : (9 : ℝ) ^ d ≤ Real.exp (3 * y ^ 20) := by
    rw [← hD]
    have hlog9 : Real.log 9 ≤ 3 := by
      rw [Real.log_le_iff_le_exp (by norm_num)]
      have := Real.exp_one_gt_d9
      have h3 : Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
      rw [h3]
      have e : (2.7 : ℝ) ≤ Real.exp 1 := by linarith
      calc (9 : ℝ) ≤ 2.7 ^ 3 := by norm_num
        _ ≤ Real.exp 1 ^ 3 := pow_le_pow_left₀ (by norm_num) e 3
    calc (9 : ℝ) ^ d = Real.exp (d * Real.log 9) := by
          rw [← Real.log_pow, Real.exp_log (by positivity)]
      _ ≤ Real.exp (3 * d) := by
          apply Real.exp_le_exp.mpr
          rw [mul_comm]
          exact mul_le_mul_of_nonneg_right hlog9 (Nat.cast_nonneg _)
  have hT2 : 2 * 9 ^ d * Real.exp (-9 * y ^ 20 + lam ^ 2) ≤ w / 2 := by
    have hlam4 : lam ^ 2 ≤ y ^ 20 := by
      have : 40 * y ^ 4 ≤ y ^ 20 := by
        have : y ^ 20 = y ^ 16 * y ^ 4 := by ring
        rw [this]
        norm_num at hy16
        exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      linarith
    calc 2 * 9 ^ d * Real.exp (-9 * y ^ 20 + lam ^ 2)
        ≤ 2 * Real.exp (3 * y ^ 20) * Real.exp (-9 * y ^ 20 + y ^ 20) := by
          gcongr
      _ = 2 * Real.exp (-(5 * y ^ 20)) := by
          rw [mul_assoc, ← Real.exp_add]
          ring_nf
      _ ≤ w / 2 := by
          rw [Real.exp_neg, hw]
          have he : 5 * y ^ 20 + 1 ≤ Real.exp (5 * y ^ 20) := Real.add_one_le_exp _
          have hy5 : 4 * y ^ 5 ≤ 5 * y ^ 20 := by
            have : 5 * y ^ 20 = (5 * y ^ 15) * y ^ 5 := by ring
            rw [this]
            have h15 : (100 : ℝ) ^ 15 ≤ y ^ 15 := pow_ge_hundred hy 15
            norm_num at h15
            exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
          have hE : 4 * y ^ 5 ≤ Real.exp (5 * y ^ 20) := by linarith
          have hinv := inv_anti₀ (by positivity : (0 : ℝ) < 4 * y ^ 5) hE
          calc 2 * (Real.exp (5 * y ^ 20))⁻¹ ≤ 2 * (4 * y ^ 5)⁻¹ := by linarith
            _ = (y ^ 5)⁻¹ / 2 := by ring
  -- combine
  set A := u + u * w / 2 with hAdef
  have hA0 : 0 ≤ A := by positivity
  calc √(π / (1 / 2 - c)) ^ m / √(2 * π) ^ m * Real.exp (u * y ^ 20 / m) +
        2 * 9 ^ d * Real.exp (-9 * y ^ 20 + lam ^ 2)
      ≤ Real.exp A + w / 2 := by
        refine add_le_add ?_ hT2
        calc √(π / (1 / 2 - c)) ^ m / √(2 * π) ^ m * Real.exp (u * y ^ 20 / m)
            ≤ Real.exp ((1 + δ) * u + 3 * c * ((1 + δ) * u)) * Real.exp (u * y ^ 20 / m) :=
              mul_le_mul_of_nonneg_right hT1 (Real.exp_pos _).le
          _ = Real.exp ((1 + δ) * u + 3 * c * ((1 + δ) * u) + u * y ^ 20 / m) :=
              (Real.exp_add _ _).symm
          _ ≤ Real.exp A := Real.exp_le_exp.mpr hA
    _ ≤ Real.exp A * Real.exp (w / 2) := by
        have h1 : 1 ≤ Real.exp A := Real.one_le_exp hA0
        have h2 : w / 2 + 1 ≤ Real.exp (w / 2) := Real.add_one_le_exp _
        calc Real.exp A + w / 2 ≤ Real.exp A + Real.exp A * (w / 2) := by
              have := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ w / 2)
              linarith
          _ = Real.exp A * (w / 2 + 1) := by ring
          _ ≤ Real.exp A * Real.exp (w / 2) :=
              mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le
    _ = Real.exp (A + w / 2) := (Real.exp_add _ _).symm
    _ ≤ Real.exp (u + (u + 1) * w) := by
        apply Real.exp_le_exp.mpr
        rw [hAdef]
        have := mul_nonneg hu0 hw0.le
        linarith

lemma eventually_large :
    ∀ᶠ x : ℝ in atTop, 100 ≤ x ^ ((1 : ℝ) / 20) ∧ Real.log x ≤ x ^ ((1 : ℝ) / 10) := by
  have h1 := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 20)).eventually_ge_atTop 100
  have h2 := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 10)).bound
    (by norm_num : (0 : ℝ) < 1)
  filter_upwards [h1, h2, eventually_ge_atTop 1] with x hx1 hx2 hx3
  refine ⟨hx1, ?_⟩
  rw [Real.norm_eq_abs, Real.norm_eq_abs, one_mul, abs_of_nonneg (Real.log_nonneg hx3),
    abs_of_nonneg (by positivity)] at hx2
  exact hx2

theorem conc_numerics : ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d → ∀ m : ℕ, (d : ℝ) ^ ((19 : ℝ) / 10) ≤ m →
    ∀ u : ℝ, 0 ≤ u → u ≤ 40 * Real.log d →
    ∀ lam κ c : ℝ, lam = d * √(u / m) → κ = 12 * lam * √(d : ℝ) →
      c = (1 + 8 * κ / d) * lam ^ 2 / (d : ℝ) ^ 2 →
    1 ≤ d ∧ κ ≤ (d : ℝ) / 4 ∧ c ≤ 1 / 4 ∧
    √(π / (1 / 2 - c)) ^ m / √(2 * π) ^ m * Real.exp (u * d / m) +
        2 * 9 ^ d * Real.exp (-9 * d + lam ^ 2) ≤
      Real.exp (u + (u + 1) * (d : ℝ) ^ (-(1 : ℝ) / 4)) := by
  have hev := tendsto_natCast_atTop_atTop.eventually eventually_large
  obtain ⟨d₀, hd₀⟩ := eventually_atTop.mp hev
  refine ⟨d₀, fun d hd m hm u hu0 hu lam κ c hlam hκ hc => ?_⟩
  obtain ⟨hy, hlog⟩ := hd₀ d hd
  set D : ℝ := (d : ℝ) with hDdef
  set y := D ^ ((1 : ℝ) / 20) with hydef
  have hD0 : 0 < D := by
    rcases (Nat.cast_nonneg d : (0 : ℝ) ≤ d).lt_or_eq with h | h
    · exact h
    · exfalso
      rw [hydef, hDdef, ← h, Real.zero_rpow (by norm_num)] at hy
      norm_num at hy
  have hpow : ∀ k : ℕ, D ^ ((k : ℝ) / 20) = y ^ k := by
    intro k
    rw [hydef, ← Real.rpow_natCast, ← Real.rpow_mul hD0.le]
    congr 1
    ring
  have hDy : D = y ^ 20 := by
    rw [← hpow 20]
    norm_num
  have h19 : D ^ ((19 : ℝ) / 10) = y ^ 38 := by
    rw [← hpow 38]
    norm_num
  have h10 : D ^ ((1 : ℝ) / 10) = y ^ 2 := by
    rw [← hpow 2]
    norm_num
  have hsq : √D = y ^ 10 := by
    rw [Real.sqrt_eq_rpow, ← hpow 10]
    norm_num
  have hq : D ^ (-(1 : ℝ) / 4) = (y ^ 5)⁻¹ := by
    rw [← hpow 5, ← Real.rpow_neg hD0.le]
    norm_num
  have hd1 : 1 ≤ d := by
    rcases Nat.eq_zero_or_pos d with h | h
    · exfalso
      rw [h] at hDdef
      simp at hDdef
      linarith
    · exact h
  rw [h19] at hm
  rw [h10] at hlog
  rw [hsq] at hκ
  rw [hq]
  have hu' : u ≤ 40 * y ^ 2 := by linarith
  rw [hDy] at hlam hc ⊢
  have hDy' : (d : ℝ) = y ^ 20 := hDy
  obtain ⟨h1, h2, h3⟩ := core_num hy hDy' hm hu0 hu' hlam hκ hc
  exact ⟨hd1, h1, h2, h3⟩

end SpherePack.Conc
