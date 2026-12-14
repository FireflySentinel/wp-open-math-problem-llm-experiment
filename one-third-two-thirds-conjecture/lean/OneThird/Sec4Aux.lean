import Mathlib

/-!
# Section 4.1: the real-number part

All quantities are masses divided by `s = 1 - t`, as in §4.1 of the proof (Section 6.1 of the paper), and
`Q = q / c = 383/867`.

* `α = a_j/s`, `β = a_k/s`, `ρ = r/s`, `C = c_k/s`, `D = c_j/s`, `F = Pr(1jk)/s`;
* `a` is the first-place rate of `j` after `12k`, `u` the total first-place rate of the strict
  successors of `k` after `12k`, `v ≥ J_1/F`;
* `U1 = U_1`, `J1 = J_1`, `J2 = J_2`, `SU = ∑_i U_i` (so `∑_i J_i = β - SU`);
* `h = C/ρ`, `δ = D/ρ`.
-/

namespace OneThird

/-- `G(x) = ∑_{i=0}^{5} (6 - i)(1 - x)^i`. -/
noncomputable def G41 (x : ℝ) : ℝ :=
  6 + 5 * (1 - x) + 4 * (1 - x) ^ 2 + 3 * (1 - x) ^ 3 + 2 * (1 - x) ^ 4 + (1 - x) ^ 5

/-- The hypotheses of the beginning of §4.1: (16), (14), the count for `k ◁ j` with first-place
rate `β` resp. `h = C/ρ` after `12x`, and (19) before the monotonicity step
(`F/β = A`). -/
structure Sec41Base (α β ρ C D F : ℝ) : Prop where
  sum : α + β + ρ = 1
  α_pos : 0 < α
  β_pos : 0 < β
  ρ_pos : 0 < ρ
  α_le : α ≤ 383/867
  β_le : β ≤ 383/867
  ρ_le : ρ ≤ 383/867
  C_ge : ρ * β ≤ C
  F_ge : α * β ≤ F
  D_ge : ρ * α ≤ D
  DF : D + F ≤ α
  CF : C + F ≤ β
  CD : C + D ≤ ρ
  kj : β + 2 * C + 2 * (ρ - C - D) * β ≤ 383/867
  kj' : β + 2 * C + 2 * (ρ - C - D) * (C / ρ) ≤ 383/867
  j2 : α + F / β * (2 * β - F - C) ≤ 383/867

/-- §4.1: `.34 < α < .375`. -/
theorem sec41_alpha {α β ρ C D F : ℝ} (h : Sec41Base α β ρ C D F) :
    34/100 < α ∧ α < 375/1000 := by
  obtain ⟨hsum, hα, hβ, hρ, hαQ, hβQ, hρQ, hC, hF, hD, hDF, hCF, hCD, hkj, hkj', hj2⟩ := h
  have hρe : ρ = 1 - α - β := by linarith
  have hβ1 : β < 1 := by linarith
  have hD' : D ≤ α * (1 - β) := by nlinarith
  have hQ1 : β * (1 + 2 * ρ) ≤ 383/867 := by
    nlinarith [mul_nonneg (show (0:ℝ) ≤ ρ - C - D by linarith) hβ.le]
  have hQ2 : β + 2 * β * ρ + 2 * β * (1 - β) * (ρ - α) ≤ 383/867 := by
    nlinarith [mul_nonneg (show (0:ℝ) ≤ 1 - β by linarith) (show (0:ℝ) ≤ C - ρ * β by linarith),
      mul_nonneg hβ.le (show (0:ℝ) ≤ α * (1 - β) - D by linarith)]
  constructor
  · by_contra hle
    have hle := not_lt.mp hle
    have hβ2 : 218/1000 ≤ β := by linarith
    have hρ2 : 66/100 - β ≤ ρ := by linarith
    have hβ3 : β < 1/4 := by
      by_contra hb
      have hb := not_lt.mp hb
      nlinarith [mul_nonneg (show (0:ℝ) ≤ β - 1/4 by linarith) (show (0:ℝ) ≤ 91/100 - β by linarith),
        mul_nonneg hβ.le (show (0:ℝ) ≤ ρ - (66/100 - β) by linarith)]
    have hf : 383/867 < β + 2 * β * (66/100 - β) + 2 * β * (1 - β) * (32/100 - β) := by
      nlinarith [mul_nonneg (mul_nonneg (show (0:ℝ) ≤ β - 218/1000 by linarith)
        (show (0:ℝ) ≤ 25/100 - β by linarith)) (show (0:ℝ) ≤ 1852/1000 - β by linarith)]
    subst hρe
    nlinarith [mul_nonneg (show (0:ℝ) ≤ 34/100 - α by linarith)
      (show (0:ℝ) ≤ β * (6 - 4 * β) by nlinarith)]
  · by_contra hge
    have hge := not_lt.mp hge
    -- `α + F ≤ α + F/β * (2β - F - C) ≤ Q`, `F ≥ αβ`, `β ≥ 1 - Q - α`
    have hFβ : F ≤ F / β * (2 * β - F - C) := by
      have hFpos : 0 ≤ F := by nlinarith
      have : F = F / β * β := by field_simp
      nlinarith [mul_nonneg (div_nonneg hFpos hβ.le) (show (0:ℝ) ≤ β - F - C by linarith)]
    have h19 : α * (1 + β) ≤ 383/867 := by nlinarith
    have hβ' : 1 - 383/867 - α ≤ β := by linarith
    nlinarith [mul_nonneg (show (0:ℝ) ≤ α - 375/1000 by linarith)
      (show (0:ℝ) ≤ 383/867 - α by linarith)]

/-- §4.1.1, `k = 4`: the count `Q ≥ β + 2C + F + 3Dβ` for `k ◁ x` is impossible. -/
theorem sec41_k5 {α β ρ C D F : ℝ} (h : Sec41Base α β ρ C D F)
    (hk : β + 2 * C + F + 3 * D * β ≤ 383/867) : False := by
  obtain ⟨hα34, hα375⟩ := sec41_alpha h
  obtain ⟨hsum, hα, hβ, hρ, hαQ, hβQ, hρQ, hC, hF, hD, hDF, hCF, hCD, hkj, hkj', hj2⟩ := h
  have hρe : ρ = 1 - α - β := by linarith
  have hρ' : 625/1000 - β < ρ := by linarith
  have hβ1 : 183/1000 < β := by linarith
  have hQ1 : β * (1 + 2 * ρ) ≤ 383/867 := by
    have hD' : D ≤ α * (1 - β) := by nlinarith
    nlinarith [mul_nonneg (show (0:ℝ) ≤ ρ - C - D by linarith) hβ.le]
  have hβ2 : β < 261/1000 := by
    by_contra hb
    have hb := not_lt.mp hb
    nlinarith [mul_nonneg (show (0:ℝ) ≤ β - 261/1000 by linarith)
        (show (0:ℝ) ≤ 864/1000 - β by linarith),
      mul_nonneg hβ.le (show (0:ℝ) ≤ ρ - (625/1000 - β) by linarith)]
  have hmain : β + 2 * ρ * β + α * β + 3 * ρ * α * β ≤ 383/867 := by
    nlinarith [mul_le_mul_of_nonneg_right hD hβ.le]
  have s1 : (625/1000 - β) * (302/100) ≤ ρ * (2 + 3 * α) := by
    nlinarith [mul_nonneg (show (0:ℝ) ≤ ρ - (625/1000 - β) by linarith)
      (show (0:ℝ) ≤ 2 + 3 * α by linarith),
      mul_nonneg (show (0:ℝ) ≤ 625/1000 - β by linarith) (show (0:ℝ) ≤ 3 * α - 102/100 by linarith)]
  have s2 : 134/100 + (625/1000 - β) * (302/100) ≤ 1 + α + ρ * (2 + 3 * α) := by linarith
  have s3 := mul_le_mul_of_nonneg_left s2 hβ.le
  have s4 : 383/867 < β * (134/100 + (625/1000 - β) * (302/100)) := by
    nlinarith [mul_nonneg (show (0:ℝ) ≤ β - 183/1000 by linarith)
      (show (0:ℝ) ≤ 261/1000 - β by linarith)]
  nlinarith

end OneThird
