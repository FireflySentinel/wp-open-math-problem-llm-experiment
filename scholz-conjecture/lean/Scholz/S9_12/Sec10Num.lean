module

public import Mathlib

@[expose] public section

/-!
# 第 10.1 节的数值

选取条件 `2m · 2^{q²} · (1 - 1/(2M))^{q³/2} < 1`，其中 `M = 2q^{1/4}`（以 `T = q^{1/100000}` 写成
`M = 2T^{25000}` 等）。用 `log(1 - x) ≤ -x`。
-/

namespace Scholz.S9_12

lemma sel_numeric (T Λc M : ℝ) (D0 D1 : ℕ) (hT : (10 : ℝ) ^ 7 ≤ T) (hΛ0 : 0 ≤ Λc)
    (hΛ : Λc ≤ 6 * T ^ 400000) (hD1 : (D1 : ℝ) = T ^ 200000)
    (hD0 : T ^ 300000 / 2 - 1 ≤ (D0 : ℝ)) (hM : M = 2 * T ^ 25000) :
    Λc * 2 ^ D1 * (1 - 1 / (2 * M)) ^ D0 < 1 := by
  have hT1 : 1 ≤ T := le_trans (by norm_num) hT
  have hT0 : 0 < T := by linarith
  have hMpos : 0 < M := by rw [hM]; positivity
  set x := 1 / (2 * M) with hx
  have hx0 : 0 ≤ x := by positivity
  have hx1 : x ≤ 1 := by
    rw [hx, div_le_one (by positivity)]
    rw [hM]
    have : (1 : ℝ) ≤ T ^ 25000 := one_le_pow₀ hT1
    linarith
  -- (1 - x)^D0 ≤ exp(-x D0)
  have h1 : (1 - x) ^ D0 ≤ Real.exp (-x * D0) := by
    have hb : 0 ≤ 1 - x := by linarith
    have : 1 - x ≤ Real.exp (-x) := by
      have := Real.add_one_le_exp (-x); linarith
    calc (1 - x) ^ D0 ≤ (Real.exp (-x)) ^ D0 := pow_le_pow_left₀ hb this D0
      _ = Real.exp (-x * D0) := by rw [← Real.exp_nat_mul]; ring_nf
  -- 2^D1 ≤ exp(D1)
  have h2 : (2 : ℝ) ^ D1 ≤ Real.exp D1 := by
    calc (2 : ℝ) ^ D1 = Real.exp (Real.log 2) ^ D1 := by rw [Real.exp_log (by norm_num)]
      _ = Real.exp (D1 * Real.log 2) := by rw [← Real.exp_nat_mul]
      _ ≤ Real.exp D1 := by
          apply Real.exp_le_exp.mpr
          have := Real.log_two_lt_d9
          have : (0 : ℝ) ≤ D1 := by positivity
          nlinarith
  -- Λc ≤ exp(log 6 + 400000 log T) ≤ exp(2 + 400000 T)
  have h3 : Λc ≤ Real.exp (2 + 400000 * T) := by
    refine hΛ.trans ?_
    have hlogT : Real.log T ≤ T := by
      have := Real.log_le_sub_one_of_pos hT0; linarith
    have hlog6 : Real.log 6 ≤ 2 := by
      rw [Real.log_le_iff_le_exp (by norm_num)]
      have he := Real.exp_one_gt_d9
      have e2 : Real.exp 2 = Real.exp 1 ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
      rw [e2]; nlinarith
    calc 6 * T ^ 400000 = Real.exp (Real.log (6 * T ^ 400000)) := (Real.exp_log (by positivity)).symm
      _ = Real.exp (Real.log 6 + 400000 * Real.log T) := by
          rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]; push_cast; ring_nf
      _ ≤ Real.exp (2 + 400000 * T) := by
          apply Real.exp_le_exp.mpr; nlinarith
  -- 指数为负
  have hneg : 2 + 400000 * T + D1 + (-x * D0) < 0 := by
    rw [hD1]
    have hxD : x * D0 ≥ T ^ 275000 / 8 - 1 := by
      rw [hx, hM]
      have hT25 : (0 : ℝ) < T ^ 25000 := by positivity
      rw [ge_iff_le, div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)]
      have : T ^ 275000 * T ^ 25000 = T ^ 300000 := by ring
      have hT25' : (1 : ℝ) ≤ T ^ 25000 := one_le_pow₀ hT1
      nlinarith
    have hbig : 3 + 400000 * T + T ^ 200000 < T ^ 275000 / 8 := by
      have a1 : T ≤ T ^ 200000 := by
        calc T = T ^ 1 := (pow_one T).symm
          _ ≤ T ^ 200000 := pow_le_pow_right₀ hT1 (by norm_num)
      have a2 : (1 : ℝ) ≤ T ^ 200000 := one_le_pow₀ hT1
      have a3 : (10 : ℝ) ^ 7 * T ^ 200000 ≤ T ^ 275000 := by
        calc (10 : ℝ) ^ 7 * T ^ 200000 ≤ T * T ^ 200000 := mul_le_mul_of_nonneg_right hT (by positivity)
          _ = T ^ 200001 := by ring
          _ ≤ T ^ 275000 := pow_le_pow_right₀ hT1 (by norm_num)
      nlinarith
    linarith
  have hpos2 : (0 : ℝ) ≤ 2 ^ D1 := by positivity
  have hpos3 : (0 : ℝ) ≤ (1 - x) ^ D0 := pow_nonneg (by linarith) D0
  calc Λc * 2 ^ D1 * (1 - x) ^ D0 ≤ Real.exp (2 + 400000 * T) * Real.exp D1 * Real.exp (-x * D0) := by
        apply mul_le_mul (mul_le_mul h3 h2 hpos2 (by positivity)) h1 hpos3 (by positivity)
    _ = Real.exp (2 + 400000 * T + D1 + (-x * D0)) := by rw [← Real.exp_add, ← Real.exp_add]
    _ < Real.exp 0 := Real.exp_lt_exp.mpr hneg
    _ = 1 := Real.exp_zero

end Scholz.S9_12
