import Mathlib

/-!
# k ≥ 16 for large T (from k = 2⌊(T / log X)^{1/3}/2⌋, X = T^400)
-/

open Real

noncomputable section
namespace SpherePack
namespace EntAux

lemma k_ge_16 (T : ℝ) (hT : 2 * 10 ^ 13 ≤ T) :
    16 ≤ 2 * ⌊(T / Real.log (T ^ (400 : ℕ))) ^ ((1 : ℝ) / 3) / 2⌋₊ := by
  have hT0 : 0 < T := by linarith
  have hlog : Real.log (T ^ (400 : ℕ)) = 400 * Real.log T := by rw [Real.log_pow]; norm_num
  have hlogpos : 0 < Real.log T := Real.log_pos (by linarith)
  have hsq : Real.log T ≤ 2 * √T := by
    have h1 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 hT0)
    rw [Real.log_sqrt hT0.le] at h1
    linarith
  have hsqrt : 3276800 ≤ √T := by
    rw [show (3276800 : ℝ) = √((3276800 : ℝ) ^ 2) by rw [Real.sqrt_sq]; norm_num]
    exact Real.sqrt_le_sqrt (by norm_num; linarith)
  have hz : 4096 ≤ T / Real.log (T ^ (400 : ℕ)) := by
    rw [hlog, le_div_iff₀ (by positivity)]
    have hTsq : √T * √T = T := Real.mul_self_sqrt hT0.le
    have h1 := mul_le_mul_of_nonneg_right hsqrt (Real.sqrt_nonneg T)
    nlinarith
  have hy : 16 ≤ (T / Real.log (T ^ (400 : ℕ))) ^ ((1 : ℝ) / 3) := by
    have e : (16 : ℝ) = (4096 : ℝ) ^ ((1 : ℝ) / 3) := by
      rw [show (4096 : ℝ) = 16 ^ (3 : ℕ) by norm_num, ← Real.rpow_natCast,
        ← Real.rpow_mul (by norm_num)]
      norm_num
    rw [e]
    exact Real.rpow_le_rpow (by norm_num) hz (by norm_num)
  have hfl : 8 ≤ ⌊(T / Real.log (T ^ (400 : ℕ))) ^ ((1 : ℝ) / 3) / 2⌋₊ := by
    rw [Nat.le_floor_iff (by positivity)]
    push_cast; linarith
  omega

end EntAux
end SpherePack
