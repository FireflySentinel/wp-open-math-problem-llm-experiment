import Mathlib

/-!
# Numerical facts for the shell integral (Lemma 3.2)
-/

open Real
noncomputable section
namespace SpherePack.Ell

lemma shx_pow {ρ : ℝ} (h : 1000 ≤ ρ) (n : ℕ) : (1000 : ℝ) ^ n ≤ ρ ^ n :=
  pow_le_pow_left₀ (by norm_num) h n

/-- Reduction to the parameter `ρ = d ^ (1/30)`. -/
lemma shx_rho (d : ℕ) (hd : 10 ^ 90 ≤ d) :
    ∃ ρ : ℝ, 1000 ≤ ρ ∧ (d : ℝ) = ρ ^ 30 ∧ (d : ℝ) ^ (-(1 : ℝ) / 3) = (ρ ^ 10)⁻¹ ∧
      (d : ℝ) ^ ((19 : ℝ) / 10) = ρ ^ 57 ∧ Real.log d ≤ 30 * ρ := by
  have hD : (10 : ℝ) ^ 90 ≤ d := by exact_mod_cast hd
  have hD0 : 0 < (d : ℝ) := lt_of_lt_of_le (by positivity) hD
  set ρ := (d : ℝ) ^ ((1 : ℝ) / 30) with hρdef
  have hρ0 : 0 < ρ := Real.rpow_pos_of_pos hD0 _
  have hρ30 : ρ ^ 30 = d := by
    rw [hρdef, ← Real.rpow_mul_natCast hD0.le]; norm_num
  have hρ1000 : 1000 ≤ ρ := by
    apply le_of_pow_le_pow_left₀ (n := 30) (by norm_num) hρ0.le
    rw [hρ30]
    calc (1000 : ℝ) ^ 30 = (10 : ℝ) ^ 90 := by norm_num
      _ ≤ (d : ℝ) := hD
  refine ⟨ρ, hρ1000, hρ30.symm, ?_, ?_, ?_⟩
  · rw [show (-(1 : ℝ) / 3) = (1 / 30) * (-10 : ℝ) by norm_num, Real.rpow_mul hD0.le, ← hρdef,
      Real.rpow_neg hρ0.le]
    norm_num
  · rw [show ((19 : ℝ) / 10) = (1 / 30) * (57 : ℝ) by norm_num, Real.rpow_mul hD0.le, ← hρdef]
    norm_cast
  · have := Real.log_le_rpow_div hD0.le (by norm_num : (0 : ℝ) < 1 / 30)
    rw [← hρdef] at this
    linarith

lemma shx_c12 {ρ m t ε : ℝ} {j : ℕ} (hρ : 1000 ≤ ρ) (hε : ε = (ρ ^ 10)⁻¹)
    (hm : ρ ^ 57 ≤ m) (ht0 : 0 < t) (ht : t ≤ 601 * ρ) (hj : (j : ℝ) ≤ ρ ^ 30) :
    2 * t / (m * (1 - ε)) ≤ 1 / 2 ∧
    (1 - 2 * t / (m * (1 - ε))) ^ (-m / 2) *
        Real.exp (t * j / (2 * m * (1 - 2 * t / (m * (1 - ε))))) ≤ Real.exp (t + 1 / 4) := by
  have hρ0 : 0 < ρ := by linarith
  have hp10 : 0 < ρ ^ 10 := by positivity
  have hεp : ε * ρ ^ 10 = 1 := by rw [hε]; exact inv_mul_cancel₀ hp10.ne'
  have hε0 : 0 < ε := by rw [hε]; positivity
  have hε2 : ε ≤ 1 / 2 := by
    have h10 : (1000 : ℝ) ^ 10 ≤ ρ ^ 10 := shx_pow hρ 10
    norm_num at h10
    by_contra h
    have h := not_le.mp h
    have := mul_lt_mul_of_pos_right h hp10
    linarith
  have hm0 : 0 < m := lt_of_lt_of_le (by positivity) hm
  -- smallness facts
  have htε : t * ε ≤ 1 / 1000 := by
    have h9 : (1000 : ℝ) ^ 9 ≤ ρ ^ 9 := shx_pow hρ 9
    have h9' : (601000 : ℝ) ≤ ρ ^ 9 := by norm_num at h9; linarith
    have h1 : t * 1000 ≤ ρ ^ 10 := by
      calc t * 1000 ≤ 601 * ρ * 1000 := by nlinarith
        _ ≤ ρ * ρ ^ 9 := by nlinarith
        _ = ρ ^ 10 := by ring
    have h2 : (t * ε) * ρ ^ 10 ≤ (1 / 1000) * ρ ^ 10 := by
      calc (t * ε) * ρ ^ 10 = t * (ε * ρ ^ 10) := by ring
        _ = t := by rw [hεp, mul_one]
        _ ≤ (1 / 1000) * ρ ^ 10 := by linarith
    exact le_of_mul_le_mul_right h2 hp10
  have htt : 1000 * (t * t) ≤ m := by
    have h55 : (1000 : ℝ) ^ 55 ≤ ρ ^ 55 := shx_pow hρ 55
    have h55' : (361201000 : ℝ) ≤ ρ ^ 55 := by norm_num at h55; linarith
    have h1 : t * t ≤ (601 * ρ) * (601 * ρ) := mul_self_le_mul_self ht0.le ht
    have h2 := mul_le_mul_of_nonneg_left h55' (sq_nonneg ρ)
    calc 1000 * (t * t) ≤ 1000 * ((601 * ρ) * (601 * ρ)) := by linarith
      _ = 361201000 * ρ ^ 2 := by ring
      _ ≤ ρ ^ 2 * ρ ^ 55 := by linarith
      _ = ρ ^ 57 := by ring
      _ ≤ m := hm
  have h8t : 8 * t ≤ m := by
    have h56 : (1000 : ℝ) ^ 56 ≤ ρ ^ 56 := shx_pow hρ 56
    have h56' : (4808 : ℝ) ≤ ρ ^ 56 := by norm_num at h56; linarith
    have h2 := mul_le_mul_of_nonneg_left h56' hρ0.le
    calc 8 * t ≤ 8 * (601 * ρ) := by linarith
      _ = 4808 * ρ := by ring
      _ ≤ ρ * ρ ^ 56 := by linarith
      _ = ρ ^ 57 := by ring
      _ ≤ m := hm
  have hjε : (j : ℝ) ≤ ε * m := by
    have e1 : ε * ρ ^ 57 = ρ ^ 47 := by
      calc ε * ρ ^ 57 = (ε * ρ ^ 10) * ρ ^ 47 := by ring
        _ = ρ ^ 47 := by rw [hεp, one_mul]
    have e2 : ε * ρ ^ 57 ≤ ε * m := mul_le_mul_of_nonneg_left hm hε0.le
    have e3 : ρ ^ 30 ≤ ρ ^ 47 := pow_le_pow_right₀ (by linarith) (by norm_num)
    linarith
  have ha : 1 / 2 ≤ 1 - ε := by linarith
  have ha0 : 0 < 1 - ε := by linarith
  have hm' := hm0.ne'
  have ha' := ha0.ne'
  set x := 2 * t / (m * (1 - ε)) with hx
  have hx0 : 0 ≤ x := by rw [hx]; positivity
  have hxma : x * m * (1 - ε) = 2 * t := by rw [hx]; field_simp
  have hxm0 : 0 ≤ x * m := mul_nonneg hx0 hm0.le
  have hxm4 : x * m ≤ 4 * t := by nlinarith [mul_nonneg hxm0 (sub_nonneg.2 ha)]
  have hxm2 : x * m ≤ 2 * t + 4 * t * ε := by
    have e : x * m * (1 - ε) * (1 + 2 * ε) = 2 * t * (1 + 2 * ε) := by rw [hxma]
    nlinarith [mul_nonneg hxm0 (mul_nonneg hε0.le (by linarith : (0 : ℝ) ≤ 1 - 2 * ε))]
  have hx1 : x ≤ 1 / 2 := by
    have : x * m ≤ (1 / 2) * m := by linarith
    exact le_of_mul_le_mul_right this hm0
  refine ⟨hx1, ?_⟩
  have h1x : 0 < 1 - x := by linarith
  have hlog : -Real.log (1 - x) ≤ (1 - x)⁻¹ - 1 := by
    have := Real.one_sub_inv_le_log_of_pos h1x
    linarith
  have hinv : (1 - x)⁻¹ ≤ 1 + x + 2 * x ^ 2 := by
    rw [inv_eq_one_div, div_le_iff₀ h1x]
    nlinarith [mul_nonneg (sq_nonneg x) (by linarith : (0 : ℝ) ≤ 1 - 2 * x)]
  have hpow : (1 - x) ^ (-m / 2) = Real.exp (-Real.log (1 - x) * (m / 2)) := by
    rw [Real.rpow_def_of_pos h1x]; congr 1; ring
  have hA : -Real.log (1 - x) * (m / 2) ≤ (x + 2 * x ^ 2) * (m / 2) := by
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    linarith
  have hxx : m * x ^ 2 ≤ 16 / 1000 := by
    have h1 : (x * m) ^ 2 ≤ (4 * t) ^ 2 := pow_le_pow_left₀ hxm0 hxm4 2
    have h2 : (m * x ^ 2) * m ≤ (16 / 1000) * m := by nlinarith
    exact le_of_mul_le_mul_right h2 hm0
  have hsec : t * j / (2 * m * (1 - x)) ≤ 1 / 1000 := by
    rw [div_le_iff₀ (by positivity)]
    have h1 : t * j ≤ t * (ε * m) := mul_le_mul_of_nonneg_left hjε ht0.le
    have h2 : t * (ε * m) = (t * ε) * m := by ring
    have h3 : (t * ε) * m ≤ (1 / 1000) * m := mul_le_mul_of_nonneg_right htε hm0.le
    nlinarith [mul_nonneg hm0.le (by linarith : (0 : ℝ) ≤ 1 / 2 - x)]
  rw [hpow, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  nlinarith [hA, hxm2, hxx, hsec, htε]

lemma shx_big (d j : ℕ) (hj : j ≤ d) (hd : 1 ≤ d) :
    (2 : ℝ) ^ j * (2 * 9 ^ d) ≤ Real.exp (4 * d) := by
  have h18 : (18 : ℝ) ≤ Real.exp 3 := by
    have h1 : (2.7 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
    have e : Real.exp 3 = Real.exp 1 ^ 3 := by
      rw [← Real.exp_nat_mul]; norm_num
    rw [e]
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2.7) h1.le 3
    norm_num at this ⊢
    linarith
  have h2d : (2 : ℝ) ≤ Real.exp d := by
    have := Real.add_one_le_exp (d : ℝ)
    have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  calc (2 : ℝ) ^ j * (2 * 9 ^ d) ≤ 2 ^ d * (2 * 9 ^ d) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact pow_le_pow_right₀ (by norm_num) hj
    _ = 2 * 18 ^ d := by
        rw [show (18 : ℝ) = 2 * 9 by norm_num, mul_pow]; ring
    _ ≤ Real.exp d * Real.exp 3 ^ d := by
        apply mul_le_mul h2d (pow_le_pow_left₀ (by norm_num) h18 d) (by positivity)
        exact (Real.exp_pos _).le
    _ = Real.exp (4 * d) := by
        rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring

lemma shx_c3 {ρ m t ε : ℝ} {d j : ℕ} (hρ : 1000 ≤ ρ) (hε : ε = (ρ ^ 10)⁻¹)
    (hm : ρ ^ 57 ≤ m) (ht0 : 0 < t) (ht : t ≤ 601 * ρ) (hd : (d : ℝ) = ρ ^ 30) (hj : j ≤ d) :
    (2 : ℝ) ^ j * (2 * 9 ^ d) * Real.exp (-(ε ^ 2 * m) / (32 * t)) ≤ 1 := by
  have hρ0 : 0 < ρ := by linarith
  have hd1 : 1 ≤ d := by
    have : (1 : ℝ) ≤ d := by rw [hd]; exact one_le_pow₀ (by linarith)
    exact_mod_cast this
  have hp10 : 0 < ρ ^ 10 := by positivity
  have hεp : ε * ρ ^ 10 = 1 := by rw [hε]; exact inv_mul_cancel₀ hp10.ne'
  have hm0 : 0 < m := lt_of_lt_of_le (by positivity) hm
  have key : 4 * (d : ℝ) ≤ ε ^ 2 * m / (32 * t) := by
    rw [le_div_iff₀ (by positivity)]
    have h6 : (1000 : ℝ) ^ 6 ≤ ρ ^ 6 := shx_pow hρ 6
    have h6' : (76928 : ℝ) ≤ ρ ^ 6 := by norm_num at h6; linarith
    have e1 : ε ^ 2 * ρ ^ 57 = ρ ^ 37 := by
      calc ε ^ 2 * ρ ^ 57 = (ε * ρ ^ 10) ^ 2 * ρ ^ 37 := by ring
        _ = ρ ^ 37 := by rw [hεp]; ring
    have e2 : ε ^ 2 * ρ ^ 57 ≤ ε ^ 2 * m := mul_le_mul_of_nonneg_left hm (sq_nonneg ε)
    have h3 : 4 * (d : ℝ) * (32 * t) ≤ 128 * ρ ^ 30 * (601 * ρ) := by
      rw [hd]
      nlinarith [mul_nonneg (pow_pos hρ0 30).le (sub_nonneg.2 ht)]
    have h4 : 128 * ρ ^ 30 * (601 * ρ) ≤ ρ ^ 37 := by
      have := mul_le_mul_of_nonneg_left h6' (pow_pos hρ0 31).le
      nlinarith
    linarith
  have hbig := shx_big d j hj hd1
  calc (2 : ℝ) ^ j * (2 * 9 ^ d) * Real.exp (-(ε ^ 2 * m) / (32 * t))
      ≤ Real.exp (4 * d) * Real.exp (-(ε ^ 2 * m) / (32 * t)) :=
        mul_le_mul_of_nonneg_right hbig (Real.exp_pos _).le
    _ = Real.exp (4 * d + -(ε ^ 2 * m) / (32 * t)) := (Real.exp_add _ _).symm
    _ ≤ Real.exp 0 := by
        apply Real.exp_le_exp.mpr
        rw [neg_div]; linarith
    _ = 1 := Real.exp_zero

lemma shx_d {ρ m s : ℝ} {d j : ℕ} (hρ : 1000 ≤ ρ) (hm : ρ ^ 57 ≤ m) (hs1 : 1 ≤ s)
    (hs : s ≤ 600 * ρ) (hd : (d : ℝ) = ρ ^ 30) (hj : j ≤ d) :
    √(1 + 1 / (d : ℝ)) ^ j +
        (2 : ℝ) ^ j * Real.exp (-(m * (1 / (d : ℝ)) ^ 2) / (8 * s * (4 * s + 1) * (1 / (d : ℝ) ^ 4)))
        ≤ 3 := by
  have hρ0 : 0 < ρ := by linarith
  have hD0 : 0 < (d : ℝ) := by rw [hd]; positivity
  have hjD : (j : ℝ) ≤ d := by exact_mod_cast hj
  have hm0 : 0 < m := lt_of_lt_of_le (by positivity) hm
  have hs0 : 0 < s := by linarith
  have h1 : √(1 + 1 / (d : ℝ)) ^ j ≤ 2 := by
    have hz : √(1 + 1 / (d : ℝ)) ≤ Real.exp (1 / (2 * (d : ℝ))) := by
      rw [Real.sqrt_le_left (Real.exp_pos _).le, sq, ← Real.exp_add]
      have e : 1 / (2 * (d : ℝ)) + 1 / (2 * (d : ℝ)) = 1 / (d : ℝ) := by
        field_simp; ring
      rw [e]
      linarith [Real.add_one_le_exp (1 / (d : ℝ))]
    have hhalf : Real.exp (1 / 2) ≤ 2 := by
      have e : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by
        rw [sq, ← Real.exp_add]; norm_num
      have := Real.exp_one_lt_d9
      norm_num at this
      nlinarith [Real.exp_pos (1 / 2)]
    calc √(1 + 1 / (d : ℝ)) ^ j ≤ Real.exp (1 / (2 * (d : ℝ))) ^ j :=
          pow_le_pow_left₀ (Real.sqrt_nonneg _) hz j
      _ = Real.exp (j * (1 / (2 * (d : ℝ)))) := (Real.exp_nat_mul _ _).symm
      _ ≤ Real.exp (1 / 2) := by
          apply Real.exp_le_exp.mpr
          rw [mul_one_div, div_le_iff₀ (by positivity)]
          linarith
      _ ≤ 2 := hhalf
  have h2 : (2 : ℝ) ^ j *
      Real.exp (-(m * (1 / (d : ℝ)) ^ 2) / (8 * s * (4 * s + 1) * (1 / (d : ℝ) ^ 4))) ≤ 1 := by
    have hss : 0 < 8 * s * (4 * s + 1) := by positivity
    have hQ : (d : ℝ) ≤ m * (1 / (d : ℝ)) ^ 2 / (8 * s * (4 * s + 1) * (1 / (d : ℝ) ^ 4)) := by
      have e : m * (1 / (d : ℝ)) ^ 2 / (8 * s * (4 * s + 1) * (1 / (d : ℝ) ^ 4)) =
          m * (d : ℝ) ^ 2 / (8 * s * (4 * s + 1)) := by
        field_simp
      rw [e, le_div_iff₀ hss]
      have hs2 : s * s ≤ (600 * ρ) * (600 * ρ) := mul_self_le_mul_self hs0.le hs
      have h8 : 8 * s * (4 * s + 1) ≤ 40 * (s * s) := by nlinarith
      have h9 : (d : ℝ) * (8 * s * (4 * s + 1)) ≤ ρ ^ 30 * (14400000 * ρ ^ 2) := by
        rw [hd]
        apply mul_le_mul_of_nonneg_left _ (pow_pos hρ0 30).le
        nlinarith
      have h85 : (1000 : ℝ) ^ 85 ≤ ρ ^ 85 := shx_pow hρ 85
      have h85' : (14400000 : ℝ) ≤ ρ ^ 85 := by norm_num at h85; linarith
      have h10 : ρ ^ 57 * (d : ℝ) ^ 2 ≤ m * (d : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_right hm (sq_nonneg _)
      have h11 : ρ ^ 57 * (d : ℝ) ^ 2 = ρ ^ 117 := by rw [hd]; ring
      have h12 := mul_le_mul_of_nonneg_left h85' (pow_pos hρ0 32).le
      nlinarith
    have h2j : (2 : ℝ) ^ j ≤ Real.exp j := by
      have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      calc (2 : ℝ) ^ j ≤ Real.exp 1 ^ j := pow_le_pow_left₀ (by norm_num) h2e j
        _ = Real.exp (j * 1) := (Real.exp_nat_mul _ _).symm
        _ = Real.exp j := by rw [mul_one]
    calc (2 : ℝ) ^ j *
          Real.exp (-(m * (1 / (d : ℝ)) ^ 2) / (8 * s * (4 * s + 1) * (1 / (d : ℝ) ^ 4)))
        ≤ Real.exp j *
          Real.exp (-(m * (1 / (d : ℝ)) ^ 2) / (8 * s * (4 * s + 1) * (1 / (d : ℝ) ^ 4))) :=
          mul_le_mul_of_nonneg_right h2j (Real.exp_pos _).le
      _ = Real.exp (j + -(m * (1 / (d : ℝ)) ^ 2) / (8 * s * (4 * s + 1) * (1 / (d : ℝ) ^ 4))) :=
          (Real.exp_add _ _).symm
      _ ≤ Real.exp 0 := by
          apply Real.exp_le_exp.mpr
          rw [neg_div]; linarith
      _ = 1 := Real.exp_zero
  linarith

theorem shell_numerics : ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d → ∀ m : ℝ, (d : ℝ) ^ ((19 : ℝ) / 10) ≤ m →
    ∀ s : ℝ, 1 ≤ s → s ≤ 20 * Real.log d →
    (d : ℝ) ^ (-(1 : ℝ) / 3) ≤ 1 / 2 ∧ (8 : ℝ) ≤ d ∧
    (∀ t : ℝ, 0 < t → t ≤ s + 1 / 4 → ∀ j : ℕ, j ≤ d →
      2 * t / (m * (1 - (d : ℝ) ^ (-(1 : ℝ) / 3))) ≤ 1 / 2 ∧
      (1 - 2 * t / (m * (1 - (d : ℝ) ^ (-(1 : ℝ) / 3)))) ^ (-m / 2) *
          Real.exp (t * j / (2 * m * (1 - 2 * t / (m * (1 - (d : ℝ) ^ (-(1 : ℝ) / 3)))))) ≤
        Real.exp (t + 1 / 4) ∧
      (2 : ℝ) ^ j * (2 * 9 ^ d) * Real.exp (-(((d : ℝ) ^ (-(1 : ℝ) / 3)) ^ 2 * m) / (32 * t)) ≤ 1) ∧
    (∀ j : ℕ, j ≤ d →
      √(1 + 1 / (d : ℝ)) ^ j +
        (2 : ℝ) ^ j * Real.exp (-(m * (1 / (d : ℝ)) ^ 2) / (8 * s * (4 * s + 1) * (1 / (d : ℝ) ^ 4)))
        ≤ 3) := by
  refine ⟨10 ^ 90, fun d hd m hm s hs1 hs => ?_⟩
  obtain ⟨ρ, hρ, hdρ, hε, hm19, hlog⟩ := shx_rho d hd
  have hρ0 : 0 < ρ := by linarith
  have hmρ : ρ ^ 57 ≤ m := by rw [← hm19]; exact hm
  have hsρ : s ≤ 600 * ρ := by linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hε, inv_eq_one_div]
    apply one_div_le_one_div_of_le (by norm_num)
    have h10 : (1000 : ℝ) ^ 10 ≤ ρ ^ 10 := shx_pow hρ 10
    norm_num at h10
    linarith
  · have hD : (8 : ℕ) ≤ d := le_trans (by norm_num) hd
    exact_mod_cast hD
  · intro t ht0 hts j hj
    have htρ : t ≤ 601 * ρ := by linarith
    have hjρ : (j : ℝ) ≤ ρ ^ 30 := by rw [← hdρ]; exact_mod_cast hj
    obtain ⟨h1, h2⟩ := shx_c12 hρ hε hmρ ht0 htρ hjρ
    exact ⟨h1, h2, shx_c3 hρ hε hmρ ht0 htρ hdρ hj⟩
  · intro j hj
    exact shx_d hρ hmρ hs1 hsρ hdρ hj

end SpherePack.Ell
