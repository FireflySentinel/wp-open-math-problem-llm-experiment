import Mathlib

/-!
# Numerical lemma for the gap bounds (3), first and third inequalities

`q = 6141/20000`.  For `ℓ ≥ 1`, if `d ≥ j - q ℓ (1+1/ℓ)^j` for every integer `j ≥ 1` and
`d ≥ 2.5 - q(ℓ + 2.5 + 2/ℓ)`, then `d ≥ 0.8112` and `d ≥ 0.48 + 0.1807 ℓ`.
-/

namespace OneThird

/-- `exp 1.1807 < 20000/6141 = 1/q`. -/
lemma exp_11807_lt_inv_q : Real.exp (11807/10000) < 20000/6141 := by
  have h1 := Real.exp_one_lt_d9
  have h2 := Real.exp_bound' (x := 1807/10000) (by norm_num) (by norm_num) (n := 4) (by norm_num)
  norm_num [Finset.sum_range_succ, Nat.factorial] at h2
  have hpos : 0 < Real.exp (1807/10000) := Real.exp_pos _
  have e : Real.exp (11807/10000) = Real.exp 1 * Real.exp (1807/10000) := by
    rw [← Real.exp_add]; norm_num
  rw [e]
  nlinarith [mul_lt_mul_of_pos_right h1 hpos]

/-- `log (1/q) > 1.1807`. -/
lemma log_inv_q_gt_11807 : (11807/10000 : ℝ) < Real.log (20000/6141) :=
  (Real.lt_log_iff_exp_lt (by norm_num)).2 exp_11807_lt_inv_q

/-- `log (1+x) ≤ 11807 x / (11807 + 4800 x)` for `0 ≤ x ≤ 1`. -/
lemma log_one_add_le_11807 {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    Real.log (1 + x) ≤ 11807 * x / (11807 + 4800 * x) := by
  have hD : 0 < 11807 + 4800 * x := by linarith
  have hD' : (11807 + 4800 * x) ≠ 0 := hD.ne'
  have hB0 : 0 ≤ 11807 * x / (11807 + 4800 * x) := by positivity
  have hexp := Real.sum_le_exp_of_nonneg hB0 4
  norm_num [Finset.sum_range_succ, Nat.factorial] at hexp
  have key : 11807 * x / (11807 + 4800 * x) + (11807 * x / (11807 + 4800 * x)) ^ 2 / 2
      + (11807 * x / (11807 + 4800 * x)) ^ 3 / 6 - x
      = x ^ 2 * (923002153629 + 388994000543 * x - 663552000000 * x ^ 2)
        / (6 * (11807 + 4800 * x) ^ 3) := by
    field_simp
    ring
  have hnn : 0 ≤ x ^ 2 * (923002153629 + 388994000543 * x - 663552000000 * x ^ 2)
      / (6 * (11807 + 4800 * x) ^ 3) := by
    apply div_nonneg
    · apply mul_nonneg (sq_nonneg x)
      nlinarith
    · positivity
  rw [Real.log_le_iff_le_exp (by linarith)]
  linarith

/-- Third inequality of (3): `d ≥ 0.48 + 0.1807 ℓ`. -/
lemma tail_bound {ℓ d : ℝ} (hℓ : 1 ≤ ℓ)
    (hj : ∀ j : ℕ, 1 ≤ j → (j : ℝ) - 6141/20000 * ℓ * (1 + 1/ℓ) ^ j ≤ d) :
    48/100 + 1807/10000 * ℓ ≤ d := by
  have hℓpos : 0 < ℓ := by linarith
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = 1 / ℓ := ⟨_, rfl⟩
  have hx0 : 0 < x := by rw [hx]; positivity
  have hx1 : x ≤ 1 := by rw [hx, div_le_one hℓpos]; exact hℓ
  have hℓx : ℓ * x = 1 := by rw [hx]; field_simp
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = Real.log (1 + x) := ⟨_, rfl⟩
  have htpos : 0 < t := by rw [ht]; exact Real.log_pos (by linarith)
  have hexpt : Real.exp t = 1 + x := by rw [ht]; exact Real.exp_log (by linarith)
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : ℝ, Λ = Real.log (20000/6141) := ⟨_, rfl⟩
  have hΛ11807 : 11807/10000 < Λ := hΛ ▸ log_inv_q_gt_11807
  have hΛt : 0 < Λ / t := div_pos (by linarith) htpos
  -- the index `j = ⌈Λ / t⌉`
  obtain ⟨j, hjdef⟩ : ∃ j : ℕ, j = ⌈Λ / t⌉₊ := ⟨_, rfl⟩
  have hj1 : 1 ≤ j := by rw [hjdef]; exact Nat.ceil_pos.2 hΛt
  have hjge : Λ / t ≤ j := by rw [hjdef]; exact Nat.le_ceil _
  have hjlt : (j : ℝ) < Λ / t + 1 := by rw [hjdef]; exact Nat.ceil_lt_add_one hΛt.le
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = (j : ℝ) * t - Λ := ⟨_, rfl⟩
  have hs0 : 0 ≤ s := by
    have := (div_le_iff₀ htpos).1 hjge
    rw [hs]; linarith
  have hst : s ≤ t := by
    have h' : (j : ℝ) - 1 < Λ / t := by linarith
    have := (lt_div_iff₀ htpos).1 h'
    rw [hs]; linarith [show ((j : ℝ) - 1) * t = j * t - t by ring]
  -- convexity of `exp` on `[0, t]`
  have hconv : Real.exp s ≤ 1 + s / t * x := by
    have hst' : s / t ≤ 1 := (div_le_one htpos).2 hst
    have ha : (0 : ℝ) ≤ 1 - s / t := by linarith
    have hb : (0 : ℝ) ≤ s / t := div_nonneg hs0 htpos.le
    have h := convexOn_exp.2 (Set.mem_univ 0) (Set.mem_univ t) ha hb (by ring)
    simp only [smul_eq_mul] at h
    have e1 : (1 - s / t) * 0 + s / t * t = s := by
      rw [mul_zero, zero_add]; field_simp
    rw [e1, Real.exp_zero, hexpt] at h
    linarith [show (1 - s / t) * 1 + s / t * (1 + x) = 1 + s / t * x by ring]
  -- `q R^j = exp s`
  have hqR : 6141/20000 * (1 + 1/ℓ) ^ j = Real.exp s := by
    have e1 : (1 + 1/ℓ) ^ j = Real.exp (j * t) := by rw [Real.exp_nat_mul, hexpt, hx]
    have e2 : Real.exp (-Λ) = 6141/20000 := by
      rw [Real.exp_neg, hΛ, Real.exp_log (by norm_num)]; norm_num
    rw [e1, ← e2, ← Real.exp_add, hs]
    congr 1
    ring
  have hd := hj j hj1
  have h4 : ℓ * Real.exp s ≤ ℓ + s / t := by
    calc ℓ * Real.exp s ≤ ℓ * (1 + s / t * x) := mul_le_mul_of_nonneg_left hconv hℓpos.le
      _ = ℓ + s / t * (ℓ * x) := by ring
      _ = ℓ + s / t := by rw [hℓx, mul_one]
  have h5 : s / t = j - Λ / t := by rw [hs]; field_simp
  have h6 : Λ / t - ℓ ≤ d := by
    have : 6141/20000 * ℓ * (1 + 1/ℓ) ^ j = ℓ * Real.exp s := by rw [← hqR]; ring
    linarith
  -- `log (1 + 1/ℓ) ≤ 11807 x / (11807 + 4800 x)` gives `Λ / t ≥ 0.48 + 1.1807 ℓ`
  have hlog : t ≤ 11807 * x / (11807 + 4800 * x) := ht ▸ log_one_add_le_11807 hx0.le hx1
  have hc : (48/100 + 11807/10000 * ℓ) * (11807 * x / (11807 + 4800 * x)) = 11807/10000 := by
    rw [hx]; field_simp; ring
  have h7 : (48/100 + 11807/10000 * ℓ) * t ≤ 11807/10000 := by
    calc (48/100 + 11807/10000 * ℓ) * t
        ≤ (48/100 + 11807/10000 * ℓ) * (11807 * x / (11807 + 4800 * x)) :=
          mul_le_mul_of_nonneg_left hlog (by positivity)
      _ = 11807/10000 := hc
  have h8 : 48/100 + 11807/10000 * ℓ ≤ Λ / t := by
    rw [le_div_iff₀ htpos]; linarith
  linarith

theorem gap_from_tails {ℓ d : ℝ} (hℓ : 1 ≤ ℓ)
    (hj : ∀ j : ℕ, 1 ≤ j → (j : ℝ) - 6141/20000 * ℓ * (1 + 1/ℓ) ^ j ≤ d)
    (h0 : 5/2 - 6141/20000 * (ℓ + 5/2 + 2/ℓ) ≤ d) :
    8112/10000 ≤ d ∧ 48/100 + 1807/10000 * ℓ ≤ d := by
  have h3 : 48/100 + 1807/10000 * ℓ ≤ d := tail_bound hℓ hj
  refine ⟨?_, h3⟩
  rcases le_or_gt ℓ 2 with h2 | h2
  · have hℓpos : 0 < ℓ := by linarith
    have h2l : 2 / ℓ ≤ 3 - ℓ := by
      rw [div_le_iff₀ hℓpos]; nlinarith
    linarith
  · linarith

end OneThird
