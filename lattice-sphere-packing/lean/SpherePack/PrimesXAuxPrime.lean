import Mathlib

/-!
# Many primes in `[X, 16X]` with logarithms in a window of width `w` (§2.1 of
the proof with explicit constants)

From Chebyshev's bounds `θ(16X) ≥ 16X log 2 - O(√X log X)` and `θ(X) ≤ X log 4` the primes in
`(X, 16X]` carry weight `∑ log p ≥ 9X`; sorting them by `⌊(log p - log X)/w⌋` gives a window of width
`w` with weight at least `9X / (⌊log 16 / w⌋ + 1)`.
-/

open Finset Real
noncomputable section
namespace SpherePack
namespace X
namespace PrimesXAux

lemma log_le_four_sqrt_sqrt (z : ℝ) (hz : 0 < z) : Real.log z ≤ 4 * √(√z) := by
  have h1 : Real.log z = 4 * Real.log (√(√z)) := by
    rw [Real.log_sqrt (Real.sqrt_nonneg _), Real.log_sqrt hz.le]; ring
  rw [h1]
  have := Real.log_le_sub_one_of_pos (show 0 < √(√z) by positivity)
  linarith

/-- the weight of the primes in `(X, 16X]` -/
lemma theta_window (X : ℝ) (hX : 10 ^ 12 ≤ X) :
    9 * X ≤ ∑ p ∈ (Ioc ⌊X⌋₊ ⌊16 * X⌋₊).filter Nat.Prime, Real.log p := by
  have hX0 : 0 < X := by linarith
  have hθ16 := Chebyshev.theta_ge' (x := 16 * X) (by linarith)
  have hθX := Chebyshev.theta_le_log4_mul_x (x := X) hX0.le
  have hfl : ⌊X⌋₊ ≤ ⌊16 * X⌋₊ := Nat.floor_le_floor (by linarith)
  have hsplit : Chebyshev.theta (16 * X) = Chebyshev.theta X +
      ∑ p ∈ (Ioc ⌊X⌋₊ ⌊16 * X⌋₊).filter Nat.Prime, Real.log p := by
    unfold Chebyshev.theta
    rw [sum_filter, sum_filter, sum_filter, ← sum_Ioc_consecutive _ (Nat.zero_le _) hfl]
  -- numerics with `r = √√X`
  set r := √(√X) with hr
  have hr2 : √X = r ^ 2 := by rw [hr, Real.sq_sqrt (Real.sqrt_nonneg _)]
  have hr4 : X = r ^ 4 := by
    have : r ^ 4 = (r ^ 2) ^ 2 := by ring
    rw [this, ← hr2, Real.sq_sqrt hX0.le]
  have hr1000 : 1000 ≤ r := by
    have h1 : (10 ^ 6 : ℝ) ≤ √X := by
      rw [show (10 ^ 6 : ℝ) = √((10 ^ 6) ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt (by norm_num; linarith)
    rw [hr, show (1000 : ℝ) = √(1000 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by norm_num; linarith)
  have hs16 : √(16 * X) = 4 * r ^ 2 := by
    rw [Real.sqrt_mul (by norm_num), show √(16 : ℝ) = 4 by
      rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)], hr2]
  have hss16 : √(√(16 * X)) = 2 * r := by
    rw [hs16, Real.sqrt_mul (by norm_num), show √(4 : ℝ) = 2 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)], Real.sqrt_sq (by positivity)]
  have hss81 : √(√(81 * X)) = 3 * r := by
    rw [Real.sqrt_mul (by norm_num), show √(81 : ℝ) = 9 by
      rw [show (81 : ℝ) = 9 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)], hr2,
      Real.sqrt_mul (by norm_num), show √(9 : ℝ) = 3 by
      rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)], Real.sqrt_sq (by positivity)]
  have hl16 : Real.log (16 * X) ≤ 8 * r := by
    have := log_le_four_sqrt_sqrt (16 * X) (by positivity)
    rw [hss16] at this; linarith
  have hl81 : Real.log (16 * X + 2) ≤ 12 * r := by
    have h1 : Real.log (16 * X + 2) ≤ Real.log (81 * X) := Real.log_le_log (by positivity) (by linarith)
    have := log_le_four_sqrt_sqrt (81 * X) (by positivity)
    rw [hss81] at this; linarith
  have hl2 : 0.693 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hl2' : Real.log 2 ≤ 0.7 := by linarith [Real.log_two_lt_d9]
  have hl4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; ring
  have hlogpos : 0 ≤ Real.log (16 * X) := Real.log_nonneg (by linarith)
  have hmain : 2 * √(16 * X) * Real.log (16 * X) ≤ 64 * r ^ 3 := by
    rw [hs16]
    have : 0 ≤ 8 * r ^ 2 := by positivity
    nlinarith
  have hpoly : 1 + 12 * r + 64 * r ^ 3 ≤ 0.7 * r ^ 4 := by
    have h1 : 64 * r ^ 3 ≤ 0.064 * r ^ 4 := by nlinarith [pow_pos (show (0 : ℝ) < r by linarith) 3]
    have h2 : 1 + 12 * r ≤ r ^ 2 := by nlinarith
    have h3 : r ^ 2 ≤ 0.001 * r ^ 4 := by nlinarith [pow_pos (show (0 : ℝ) < r by linarith) 2]
    nlinarith
  rw [hl4] at hθX
  have ha : (16 * X - 1) * 0.693 ≤ (16 * X - 1) * Real.log 2 :=
    mul_le_mul_of_nonneg_left hl2 (by linarith)
  have hb : 2 * Real.log 2 * X ≤ 1.4 * X := by nlinarith
  have hc : 0.7 * r ^ 4 = 0.7 * X := by rw [hr4]
  linarith

/-- a window of width `w` carrying many primes -/
theorem prime_window (X w : ℝ) (hX : 10 ^ 12 ≤ X) (hw0 : 0 < w) :
    ∃ (L : ℝ) (Q : Finset ℕ), Real.log X ≤ L ∧ L ≤ Real.log X + Real.log 16 ∧
      (∀ q ∈ Q, q.Prime ∧ X ≤ q ∧ (q : ℝ) ≤ 16 * X ∧ L ≤ Real.log q ∧ Real.log q ≤ L + w) ∧
      9 * X ≤ ((⌊Real.log 16 / w⌋₊ : ℝ) + 1) * ∑ q ∈ Q, Real.log q := by
  classical
  have hX0 : 0 < X := by linarith
  set P := (Ioc ⌊X⌋₊ ⌊16 * X⌋₊).filter Nat.Prime with hP
  set N := ⌊Real.log 16 / w⌋₊ + 1 with hN
  set f : ℕ → ℕ := fun p => ⌊(Real.log p - Real.log X) / w⌋₊ with hf
  have hmem : ∀ p ∈ P, X < p ∧ (p : ℝ) ≤ 16 * X ∧ p.Prime := by
    intro p hp
    rw [hP, mem_filter, mem_Ioc] at hp
    refine ⟨?_, ?_, hp.2⟩
    · have := Nat.lt_floor_add_one X
      have : (⌊X⌋₊ + 1 : ℝ) ≤ p := by exact_mod_cast hp.1.1
      linarith
    · have : (p : ℝ) ≤ ⌊16 * X⌋₊ := by exact_mod_cast hp.1.2
      exact le_trans this (Nat.floor_le (by positivity))
  have hlogp : ∀ p ∈ P, Real.log X < Real.log p ∧ Real.log p ≤ Real.log X + Real.log 16 := by
    intro p hp
    obtain ⟨h1, h2, -⟩ := hmem p hp
    refine ⟨Real.log_lt_log hX0 h1, ?_⟩
    rw [← Real.log_mul hX0.ne' (by norm_num)]
    exact Real.log_le_log (by linarith) (by linarith)
  have hmaps : ∀ p ∈ P, f p ∈ range N := by
    intro p hp
    rw [mem_range, hN, Nat.lt_succ_iff]
    apply Nat.floor_le_floor
    obtain ⟨-, h2⟩ := hlogp p hp
    exact div_le_div_of_nonneg_right (by linarith) hw0.le
  have hsum := theta_window X hX
  have hb : (range N).card • (9 * X / N) ≤ ∑ p ∈ P, Real.log p := by
    rw [card_range, nsmul_eq_mul]
    have hN0 : (0 : ℝ) < N := by rw [hN]; positivity
    rw [mul_div_cancel₀ _ hN0.ne']
    exact hsum
  obtain ⟨i, hi, hile⟩ := exists_le_sum_fiber_of_maps_to_of_nsmul_le_sum hmaps
    (nonempty_range_iff.2 (by omega)) hb
  refine ⟨Real.log X + i * w, P.filter (fun p => f p = i), ?_, ?_, ?_, ?_⟩
  · have : (0 : ℝ) ≤ i * w := by positivity
    linarith
  · have hi' : i ≤ ⌊Real.log 16 / w⌋₊ := by rw [mem_range, hN] at hi; omega
    have : (i : ℝ) ≤ Real.log 16 / w := by
      have := Nat.floor_le (show 0 ≤ Real.log 16 / w by
        apply div_nonneg (Real.log_nonneg (by norm_num)) hw0.le)
      have h' : (i : ℝ) ≤ ⌊Real.log 16 / w⌋₊ := by exact_mod_cast hi'
      linarith
    have : (i : ℝ) * w ≤ Real.log 16 := by rwa [le_div_iff₀ hw0] at this
    linarith
  · intro q hq
    rw [mem_filter] at hq
    obtain ⟨hqP, hfq⟩ := hq
    obtain ⟨h1, h2, h3⟩ := hmem q hqP
    obtain ⟨hl1, -⟩ := hlogp q hqP
    have hnn : 0 ≤ (Real.log q - Real.log X) / w := div_nonneg (by linarith) hw0.le
    have hfl1 : (i : ℝ) ≤ (Real.log q - Real.log X) / w := by
      rw [← hfq]; exact Nat.floor_le hnn
    have hfl2 : (Real.log q - Real.log X) / w < i + 1 := by
      rw [← hfq]; exact Nat.lt_floor_add_one _
    rw [le_div_iff₀ hw0] at hfl1
    rw [div_lt_iff₀ hw0] at hfl2
    refine ⟨h3, h1.le, h2, by linarith, by linarith⟩
  · have hN0 : (0 : ℝ) < N := by rw [hN]; positivity
    have : 9 * X / N ≤ ∑ p ∈ P.filter (fun p => f p = i), Real.log p := hile
    rw [div_le_iff₀ hN0] at this
    have e : ((⌊Real.log 16 / w⌋₊ : ℝ) + 1) = N := by rw [hN]; push_cast; ring
    rw [e]; linarith

end PrimesXAux
end X
end SpherePack
