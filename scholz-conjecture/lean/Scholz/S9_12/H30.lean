module

public import Mathlib
public import Scholz.S1.Facts
public import Scholz.S9_12.Num

@[expose] public section

/-!
# (30) 对第 1 节的 `q` 成立

`q > 2^{C^2} = 2^{2^{2·10^6}}`，故 `λ = log₂ q > 2^{2·10^6}`。用 `log L ≤ 2√L` 得
`2^{100000} (1+λ)^{100} < 2^{λ/1000} = q^{1/1000}`。
-/

namespace Scholz.S9_12

/-- 只用 `λ ≥ S²`、`S ≥ 10^6` 的数值部分。 -/
lemma H30_of_large (L S : ℝ) (hS6 : (10 : ℝ) ^ 6 ≤ S) (hSL : S ^ 2 ≤ L) :
    ((2 : ℝ) ^ 1000) ^ 100 * (1 + L) ^ 100 < (2 : ℝ) ^ (L / 1000) := by
  have hS0 : 0 ≤ S := le_trans (by norm_num) hS6
  have hL0 : 0 ≤ L := le_trans (by positivity) hSL
  have hsq : S ≤ Real.sqrt L := Real.le_sqrt_of_sq_le hSL
  have hlog : Real.log L ≤ 2 * Real.sqrt L := by
    have := Real.log_le_rpow_div hL0 (by norm_num : (0 : ℝ) < 1 / 2)
    rw [← Real.sqrt_eq_rpow] at this
    linarith
  have hL1 : 1 ≤ L := by nlinarith
  have hLpos : 0 < L := by linarith
  have hlog2 : (2 : ℝ) / 3 < Real.log 2 := by
    have := Real.log_two_gt_d9; linarith
  have hsq0 : 0 ≤ Real.sqrt L := Real.sqrt_nonneg L
  have hsqL : Real.sqrt L * Real.sqrt L = L := Real.mul_self_sqrt hL0
  have hlogbL : Real.logb 2 L ≤ 3 * Real.sqrt L := by
    unfold Real.logb
    rw [div_le_iff₀ (Real.log_pos (by norm_num))]
    nlinarith
  have hexp : 100100 + 100 * Real.logb 2 L < L / 1000 := by
    have hs6 : (10 : ℝ) ^ 6 ≤ Real.sqrt L := hS6.trans hsq
    have h1 : 1000 * Real.sqrt L ≤ L / 1000 := by
      rw [le_div_iff₀ (by norm_num)]; nlinarith
    nlinarith
  have hLr : L = (2 : ℝ) ^ (Real.logb 2 L) := (Real.rpow_logb (by norm_num) (by norm_num) hLpos).symm
  have hL100 : L ^ 100 = (2 : ℝ) ^ (100 * Real.logb 2 L) := by
    conv_lhs => rw [hLr]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; ring_nf
  have h1 : (1 + L) ^ 100 ≤ (2 * L) ^ 100 := pow_le_pow_left₀ (by linarith) (by linarith) 100
  have h3 : ((2 : ℝ) ^ 1000) ^ 100 * (2 * L) ^ 100 = (2 : ℝ) ^ (100100 + 100 * Real.logb 2 L) := by
    rw [mul_pow, hL100, Real.rpow_add (by norm_num)]
    have : ((2 : ℝ) ^ 1000) ^ 100 * 2 ^ 100 = (2 : ℝ) ^ (100100 : ℝ) := by
      rw [← pow_mul, ← pow_add, ← Real.rpow_natCast]; norm_num
    rw [← this]; ring
  calc ((2 : ℝ) ^ 1000) ^ 100 * (1 + L) ^ 100 ≤ ((2 : ℝ) ^ 1000) ^ 100 * (2 * L) ^ 100 :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = (2 : ℝ) ^ (100100 + 100 * Real.logb 2 L) := h3
    _ < (2 : ℝ) ^ (L / 1000) := Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hexp

theorem H30_q : H30 q := by
  have hqN : 2 ^ (2 ^ (2 * 10 ^ 6)) < q := q_gt'
  have hqpos : (0 : ℝ) < q := by have := q_prime.pos; exact_mod_cast this
  -- λ ≥ S² 其中 S = 2^(10^6)
  obtain ⟨S, hS6, hSL⟩ : ∃ S : ℝ, (10 : ℝ) ^ 6 ≤ S ∧ S ^ 2 ≤ lam q := by
    refine ⟨(2 : ℝ) ^ (10 ^ 6 : ℕ), ?_, ?_⟩
    · calc (10 : ℝ) ^ 6 ≤ 2 ^ 20 := by norm_num
        _ ≤ 2 ^ (10 ^ 6 : ℕ) := pow_le_pow_right₀ (by norm_num) (by norm_num)
    · have hqR : ((2 ^ (2 ^ (2 * 10 ^ 6)) : ℕ) : ℝ) < q := by exact_mod_cast hqN
      have e : ((2 ^ (2 ^ (2 * 10 ^ 6)) : ℕ) : ℝ) = (2 : ℝ) ^ (((2 : ℝ) ^ (10 ^ 6 : ℕ)) ^ 2) := by
        rw [Nat.cast_pow, ← Real.rpow_natCast]
        congr 1
        push_cast
        rw [← pow_mul]
      rw [e] at hqR
      unfold lam
      rw [Real.le_logb_iff_rpow_le (by norm_num) hqpos]
      exact hqR.le
  have hrhs : (q : ℝ) ^ ((1 : ℝ) / 1000) = (2 : ℝ) ^ (lam q / 1000) := by
    have : (q : ℝ) = (2 : ℝ) ^ lam q := by
      unfold lam; rw [Real.rpow_logb (by norm_num) (by norm_num) hqpos]
    conv_lhs => rw [this]
    rw [← Real.rpow_mul (by norm_num)]; ring_nf
  unfold H30
  rw [hrhs]
  exact H30_of_large (lam q) S hS6 hSL

/-- `λ ≥ 2^{1000}`（由 `q > 2^{2^{2·10^6}}`）。 -/
theorem lam_huge : (2 : ℝ) ^ 1000 ≤ lam q := by
  have hqN : 2 ^ (2 ^ (2 * 10 ^ 6)) < q := q_gt'
  have hqpos : (0 : ℝ) < q := by have := q_prime.pos; exact_mod_cast this
  have hqR : ((2 ^ (2 ^ (2 * 10 ^ 6)) : ℕ) : ℝ) < q := by exact_mod_cast hqN
  have e : ((2 ^ (2 ^ (2 * 10 ^ 6)) : ℕ) : ℝ) = (2 : ℝ) ^ (((2 ^ (2 * 10 ^ 6) : ℕ) : ℝ)) := by
    rw [Nat.cast_pow, ← Real.rpow_natCast]; push_cast; rfl
  rw [e] at hqR
  have h1 : (((2 ^ (2 * 10 ^ 6) : ℕ) : ℝ)) ≤ lam q := by
    unfold lam
    rw [Real.le_logb_iff_rpow_le (by norm_num) hqpos]
    exact hqR.le
  have h2 : (2 : ℝ) ^ 1000 ≤ (((2 ^ (2 * 10 ^ 6) : ℕ) : ℝ)) := by
    push_cast
    exact pow_le_pow_right₀ (by norm_num) (by norm_num)
  exact h2.trans h1

end Scholz.S9_12
