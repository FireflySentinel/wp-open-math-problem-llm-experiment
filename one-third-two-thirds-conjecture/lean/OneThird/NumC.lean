import Mathlib

/-!
# Numerical lemmas for the displacement bounds (§2 of the proof, Section 4 of the paper)

`q = 6141/20000`, `C_k(ℓ) = qℓ - 1 + q + kq/ℓ - k + qℓ(1+1/ℓ)^k`,
`H_k(ℓ) = C_k(ℓ) - qℓ + (k-1)q/ℓ²`.
-/

namespace OneThird

noncomputable def Ck (k : ℕ) (ℓ : ℝ) : ℝ :=
  6141/20000 * ℓ - 1 + 6141/20000 + k * (6141/20000) / ℓ - k + 6141/20000 * ℓ * (1 + 1/ℓ) ^ k

noncomputable def Hk (k : ℕ) (ℓ : ℝ) : ℝ :=
  Ck k ℓ - 6141/20000 * ℓ + (k - 1) * (6141/20000) / ℓ ^ 2

/-! ### `C_k` and `H_k` multiplied out -/

private lemma Ck_mul (k : ℕ) {ℓ : ℝ} (hℓ : 0 < ℓ) :
    ℓ ^ (k + 1) * Ck (k + 2) ℓ =
      6141/20000 * ℓ ^ (k + 2) + (6141/20000 - 1 - ((k:ℝ) + 2)) * ℓ ^ (k + 1)
        + ((k:ℝ) + 2) * (6141/20000) * ℓ ^ k + 6141/20000 * (ℓ + 1) ^ (k + 2) := by
  have h1 : ℓ * (1 + 1 / ℓ) = ℓ + 1 := by
    rw [mul_add, mul_one, mul_one_div_cancel hℓ.ne']
  have h2 : ℓ ^ (k + 1) * (1 / ℓ) = ℓ ^ k := by
    rw [pow_succ, mul_assoc, mul_one_div_cancel hℓ.ne', mul_one]
  have h3 : ℓ ^ (k + 1) * (ℓ * (1 + 1 / ℓ) ^ (k + 2)) = (ℓ + 1) ^ (k + 2) := by
    have key : ∀ a : ℝ, ℓ * a = ℓ + 1 →
        ℓ ^ (k + 1) * (ℓ * a ^ (k + 2)) = (ℓ + 1) ^ (k + 2) := by
      intro a ha
      rw [← ha]
      ring
    exact key _ h1
  unfold Ck
  push_cast
  calc _ = 6141/20000 * ℓ ^ (k + 2) + (6141/20000 - 1 - ((k:ℝ) + 2)) * ℓ ^ (k + 1)
        + ((k:ℝ) + 2) * (6141/20000) * (ℓ ^ (k + 1) * (1 / ℓ))
        + 6141/20000 * (ℓ ^ (k + 1) * (ℓ * (1 + 1 / ℓ) ^ (k + 2))) := by ring
    _ = _ := by rw [h2, h3]

private lemma Ck_le_of (k : ℕ) {ℓ B : ℝ} (hℓ : 0 < ℓ)
    (h : 6141/20000 * ℓ ^ (k + 2) + (6141/20000 - 1 - ((k:ℝ) + 2)) * ℓ ^ (k + 1)
        + ((k:ℝ) + 2) * (6141/20000) * ℓ ^ k + 6141/20000 * (ℓ + 1) ^ (k + 2) ≤ B * ℓ ^ (k + 1)) :
    Ck (k + 2) ℓ ≤ B := by
  rw [← Ck_mul k hℓ, mul_comm B] at h
  exact le_of_mul_le_mul_left h (pow_pos hℓ _)

private lemma Ck_mul3 (n : ℕ) {ℓ : ℝ} (hℓ : 0 < ℓ) :
    ℓ ^ (n + 2) * Ck (n + 3) ℓ =
      6141/20000 * ℓ ^ (n + 3) + (6141/20000 - 1 - ((n:ℝ) + 3)) * ℓ ^ (n + 2)
        + ((n:ℝ) + 3) * (6141/20000) * ℓ ^ (n + 1) + 6141/20000 * (ℓ + 1) ^ (n + 3) := by
  have h := Ck_mul (n + 1) hℓ
  have e1 : n + 1 + 1 = n + 2 := rfl
  have e2 : n + 1 + 2 = n + 3 := rfl
  rw [e1, e2] at h
  rw [h]
  push_cast
  ring

private lemma Hk_mul3 (n : ℕ) {ℓ : ℝ} (hℓ : 0 < ℓ) :
    ℓ ^ (n + 2) * Hk (n + 3) ℓ = ℓ ^ (n + 2) * Ck (n + 3) ℓ - 6141/20000 * ℓ ^ (n + 3)
      + ((n:ℝ) + 2) * (6141/20000) * ℓ ^ n := by
  have h : ℓ ^ (n + 2) * (1 / ℓ ^ 2) = ℓ ^ n := by
    rw [pow_add, mul_assoc, mul_one_div_cancel (pow_ne_zero 2 hℓ.ne'), mul_one]
  unfold Hk
  push_cast
  calc _ = ℓ ^ (n + 2) * Ck (n + 3) ℓ - 6141/20000 * ℓ ^ (n + 3)
        + ((n:ℝ) + 2) * (6141/20000) * (ℓ ^ (n + 2) * (1 / ℓ ^ 2)) := by ring
    _ = _ := by rw [h]

private lemma CH_le_of (n : ℕ) {ℓ γ B : ℝ} (hℓ : 0 < ℓ)
    (h : (1 + γ) * (6141/20000 * ℓ ^ (n + 3) + (6141/20000 - 1 - ((n:ℝ) + 3)) * ℓ ^ (n + 2)
        + ((n:ℝ) + 3) * (6141/20000) * ℓ ^ (n + 1) + 6141/20000 * (ℓ + 1) ^ (n + 3))
        + γ * (-(6141/20000) * ℓ ^ (n + 3) + ((n:ℝ) + 2) * (6141/20000) * ℓ ^ n)
        ≤ B * ℓ ^ (n + 2)) :
    Ck (n + 3) ℓ + γ * Hk (n + 3) ℓ ≤ B := by
  have e1 := Ck_mul3 n hℓ
  have e2 := Hk_mul3 n hℓ
  have hp := pow_pos hℓ (n + 2)
  have key : ℓ ^ (n + 2) * (Ck (n + 3) ℓ + γ * Hk (n + 3) ℓ) ≤ ℓ ^ (n + 2) * B := by
    have : ℓ ^ (n + 2) * (Ck (n + 3) ℓ + γ * Hk (n + 3) ℓ) =
        (1 + γ) * (ℓ ^ (n + 2) * Ck (n + 3) ℓ)
          + γ * (ℓ ^ (n + 2) * Hk (n + 3) ℓ - ℓ ^ (n + 2) * Ck (n + 3) ℓ) := by ring
    rw [this, e2, e1]
    linarith
  exact le_of_mul_le_mul_left key hp

private lemma QH_le_of (n : ℕ) {ℓ B : ℝ} (hℓ : 0 < ℓ)
    (h : 6141/20000 * ℓ ^ (n + 3) + (6141/20000 - 1 - ((n:ℝ) + 3)) * ℓ ^ (n + 2)
        + ((n:ℝ) + 3) * (6141/20000) * ℓ ^ (n + 1) + 6141/20000 * (ℓ + 1) ^ (n + 3)
        + ((n:ℝ) + 2) * (6141/20000) * ℓ ^ n ≤ B * ℓ ^ (n + 2)) :
    6141/20000 * ℓ + Hk (n + 3) ℓ ≤ B := by
  have e1 := Ck_mul3 n hℓ
  have e2 := Hk_mul3 n hℓ
  have key : ℓ ^ (n + 2) * (6141/20000 * ℓ + Hk (n + 3) ℓ) ≤ ℓ ^ (n + 2) * B := by
    have : ℓ ^ (n + 2) * (6141/20000 * ℓ + Hk (n + 3) ℓ) =
        6141/20000 * ℓ ^ (n + 3) + ℓ ^ (n + 2) * Hk (n + 3) ℓ := by ring
    rw [this, e2, e1]
    linarith
  exact le_of_mul_le_mul_left key (pow_pos hℓ (n + 2))

/-! ### The table of Section 2.1 (the difference of the two sides, multiplied out, has
nonnegative Bernstein coefficients on each interval) -/

private lemma C2_le {ℓ : ℝ} (h1 : 1 ≤ ℓ) (h2 : ℓ ≤ 16/10) :
    Ck 2 ℓ ≤ -5152/10000 := by
  have hℓ : 0 < ℓ := by linarith
  have ha : 0 ≤ ℓ - 1 := by linarith
  have hb : 0 ≤ 16/10 - ℓ := by linarith
  refine Ck_le_of 0 hℓ ?_
  norm_num
  linarith only [mul_nonneg (pow_nonneg ha 0) (pow_nonneg hb 2),
    mul_nonneg (pow_nonneg ha 1) (pow_nonneg hb 1),
    mul_nonneg (pow_nonneg ha 2) (pow_nonneg hb 0)]

private lemma C3_le {ℓ : ℝ} (h1 : 16/10 ≤ ℓ) (h2 : ℓ ≤ 21/10) :
    Ck 3 ℓ ≤ -5152/10000 := by
  have hℓ : 0 < ℓ := by linarith
  have ha : 0 ≤ ℓ - 16/10 := by linarith
  have hb : 0 ≤ 21/10 - ℓ := by linarith
  refine Ck_le_of 1 hℓ ?_
  norm_num
  linarith only [mul_nonneg (pow_nonneg ha 0) (pow_nonneg hb 3),
    mul_nonneg (pow_nonneg ha 1) (pow_nonneg hb 2),
    mul_nonneg (pow_nonneg ha 2) (pow_nonneg hb 1),
    mul_nonneg (pow_nonneg ha 3) (pow_nonneg hb 0)]

private lemma C3_le' {ℓ : ℝ} (h1 : 192/100 ≤ ℓ) (h2 : ℓ ≤ 21/10) :
    Ck 3 ℓ ≤ -535/1000 := by
  have hℓ : 0 < ℓ := by linarith
  have ha : 0 ≤ ℓ - 192/100 := by linarith
  have hb : 0 ≤ 21/10 - ℓ := by linarith
  refine Ck_le_of 1 hℓ ?_
  norm_num
  linarith only [mul_nonneg (pow_nonneg ha 0) (pow_nonneg hb 3),
    mul_nonneg (pow_nonneg ha 1) (pow_nonneg hb 2),
    mul_nonneg (pow_nonneg ha 2) (pow_nonneg hb 1),
    mul_nonneg (pow_nonneg ha 3) (pow_nonneg hb 0)]

private lemma CH3a {ℓ : ℝ} (h1 : 21/10 ≤ ℓ) (h2 : ℓ ≤ 247/100) :
    Ck 3 ℓ + 34/100 * Hk 3 ℓ ≤ -7911/10000 := by
  have hℓ : 0 < ℓ := by linarith
  have ha : 0 ≤ ℓ - 21/10 := by linarith
  have hb : 0 ≤ 247/100 - ℓ := by linarith
  refine CH_le_of 0 hℓ ?_
  norm_num
  linarith only [mul_nonneg (pow_nonneg ha 0) (pow_nonneg hb 3),
    mul_nonneg (pow_nonneg ha 1) (pow_nonneg hb 2),
    mul_nonneg (pow_nonneg ha 2) (pow_nonneg hb 1),
    mul_nonneg (pow_nonneg ha 3) (pow_nonneg hb 0)]

private lemma CH3b {ℓ : ℝ} (h1 : 21/10 ≤ ℓ) (h2 : ℓ ≤ 247/100) :
    Ck 3 ℓ + 1 * Hk 3 ℓ ≤ -15735/10000 := by
  have hℓ : 0 < ℓ := by linarith
  have ha : 0 ≤ ℓ - 21/10 := by linarith
  have hb : 0 ≤ 247/100 - ℓ := by linarith
  refine CH_le_of 0 hℓ ?_
  norm_num
  linarith only [mul_nonneg (pow_nonneg ha 0) (pow_nonneg hb 3),
    mul_nonneg (pow_nonneg ha 1) (pow_nonneg hb 2),
    mul_nonneg (pow_nonneg ha 2) (pow_nonneg hb 1),
    mul_nonneg (pow_nonneg ha 3) (pow_nonneg hb 0)]

private lemma CH4a {ℓ : ℝ} (h1 : 247/100 ≤ ℓ) (h2 : ℓ ≤ 335/100) :
    Ck 4 ℓ + 34/100 * Hk 4 ℓ ≤ -7911/10000 := by
  have hℓ : 0 < ℓ := by linarith
  have ha : 0 ≤ ℓ - 247/100 := by linarith
  have hb : 0 ≤ 335/100 - ℓ := by linarith
  refine CH_le_of 1 hℓ ?_
  norm_num
  linarith only [mul_nonneg (pow_nonneg ha 0) (pow_nonneg hb 4),
    mul_nonneg (pow_nonneg ha 1) (pow_nonneg hb 3),
    mul_nonneg (pow_nonneg ha 2) (pow_nonneg hb 2),
    mul_nonneg (pow_nonneg ha 3) (pow_nonneg hb 1),
    mul_nonneg (pow_nonneg ha 4) (pow_nonneg hb 0)]

private lemma CH4b {ℓ : ℝ} (h1 : 247/100 ≤ ℓ) (h2 : ℓ ≤ 335/100) :
    Ck 4 ℓ + 1 * Hk 4 ℓ ≤ -15735/10000 := by
  have hℓ : 0 < ℓ := by linarith
  have ha : 0 ≤ ℓ - 247/100 := by linarith
  have hb : 0 ≤ 335/100 - ℓ := by linarith
  refine CH_le_of 1 hℓ ?_
  norm_num
  linarith only [mul_nonneg (pow_nonneg ha 0) (pow_nonneg hb 4),
    mul_nonneg (pow_nonneg ha 1) (pow_nonneg hb 3),
    mul_nonneg (pow_nonneg ha 2) (pow_nonneg hb 2),
    mul_nonneg (pow_nonneg ha 3) (pow_nonneg hb 1),
    mul_nonneg (pow_nonneg ha 4) (pow_nonneg hb 0)]

private lemma CH5a {ℓ : ℝ} (h1 : 335/100 ≤ ℓ) (h2 : ℓ ≤ 415/100) :
    Ck 5 ℓ + 34/100 * Hk 5 ℓ ≤ -7911/10000 := by
  have hℓ : 0 < ℓ := by linarith
  have ha : 0 ≤ ℓ - 335/100 := by linarith
  have hb : 0 ≤ 415/100 - ℓ := by linarith
  refine CH_le_of 2 hℓ ?_
  norm_num
  linarith only [mul_nonneg (pow_nonneg ha 0) (pow_nonneg hb 5),
    mul_nonneg (pow_nonneg ha 1) (pow_nonneg hb 4),
    mul_nonneg (pow_nonneg ha 2) (pow_nonneg hb 3),
    mul_nonneg (pow_nonneg ha 3) (pow_nonneg hb 2),
    mul_nonneg (pow_nonneg ha 4) (pow_nonneg hb 1),
    mul_nonneg (pow_nonneg ha 5) (pow_nonneg hb 0)]

private lemma CH5b {ℓ : ℝ} (h1 : 335/100 ≤ ℓ) (h2 : ℓ ≤ 415/100) :
    Ck 5 ℓ + 1 * Hk 5 ℓ ≤ -15735/10000 := by
  have hℓ : 0 < ℓ := by linarith
  have ha : 0 ≤ ℓ - 335/100 := by linarith
  have hb : 0 ≤ 415/100 - ℓ := by linarith
  refine CH_le_of 2 hℓ ?_
  norm_num
  linarith only [mul_nonneg (pow_nonneg ha 0) (pow_nonneg hb 5),
    mul_nonneg (pow_nonneg ha 1) (pow_nonneg hb 4),
    mul_nonneg (pow_nonneg ha 2) (pow_nonneg hb 3),
    mul_nonneg (pow_nonneg ha 3) (pow_nonneg hb 2),
    mul_nonneg (pow_nonneg ha 4) (pow_nonneg hb 1),
    mul_nonneg (pow_nonneg ha 5) (pow_nonneg hb 0)]

private lemma CH6 {ℓ : ℝ} (h1 : 415/100 ≤ ℓ) (h2 : ℓ ≤ 49/10) :
    Ck 6 ℓ + 34/100 * Hk 6 ℓ ≤ -7911/10000 := by
  have hℓ : 0 < ℓ := by linarith
  have ha : 0 ≤ ℓ - 415/100 := by linarith
  have hb : 0 ≤ 49/10 - ℓ := by linarith
  refine CH_le_of 3 hℓ ?_
  norm_num
  linarith only [mul_nonneg (pow_nonneg ha 0) (pow_nonneg hb 6),
    mul_nonneg (pow_nonneg ha 1) (pow_nonneg hb 5),
    mul_nonneg (pow_nonneg ha 2) (pow_nonneg hb 4),
    mul_nonneg (pow_nonneg ha 3) (pow_nonneg hb 3),
    mul_nonneg (pow_nonneg ha 4) (pow_nonneg hb 2),
    mul_nonneg (pow_nonneg ha 5) (pow_nonneg hb 1),
    mul_nonneg (pow_nonneg ha 6) (pow_nonneg hb 0)]

private lemma CH7a {ℓ : ℝ} (h1 : 49/10 ≤ ℓ) (h2 : ℓ ≤ 545/100) :
    Ck 7 ℓ + 34/100 * Hk 7 ℓ ≤ -7911/10000 := by
  have hℓ : 0 < ℓ := by linarith
  have ha : 0 ≤ ℓ - 49/10 := by linarith
  have hb : 0 ≤ 545/100 - ℓ := by linarith
  refine CH_le_of 4 hℓ ?_
  norm_num
  linarith only [mul_nonneg (pow_nonneg ha 0) (pow_nonneg hb 7),
    mul_nonneg (pow_nonneg ha 1) (pow_nonneg hb 6),
    mul_nonneg (pow_nonneg ha 2) (pow_nonneg hb 5),
    mul_nonneg (pow_nonneg ha 3) (pow_nonneg hb 4),
    mul_nonneg (pow_nonneg ha 4) (pow_nonneg hb 3),
    mul_nonneg (pow_nonneg ha 5) (pow_nonneg hb 2),
    mul_nonneg (pow_nonneg ha 6) (pow_nonneg hb 1),
    mul_nonneg (pow_nonneg ha 7) (pow_nonneg hb 0)]

private lemma CH7 {ℓ : ℝ} (h1 : 49/10 ≤ ℓ) (h2 : ℓ ≤ 575/100) :
    Ck 7 ℓ + 5/10 * Hk 7 ℓ ≤ -9208/10000 := by
  have hℓ : 0 < ℓ := by linarith
  have ha : 0 ≤ ℓ - 49/10 := by linarith
  have hb : 0 ≤ 575/100 - ℓ := by linarith
  refine CH_le_of 4 hℓ ?_
  norm_num
  linarith only [mul_nonneg (pow_nonneg ha 0) (pow_nonneg hb 7),
    mul_nonneg (pow_nonneg ha 1) (pow_nonneg hb 6),
    mul_nonneg (pow_nonneg ha 2) (pow_nonneg hb 5),
    mul_nonneg (pow_nonneg ha 3) (pow_nonneg hb 4),
    mul_nonneg (pow_nonneg ha 4) (pow_nonneg hb 3),
    mul_nonneg (pow_nonneg ha 5) (pow_nonneg hb 2),
    mul_nonneg (pow_nonneg ha 6) (pow_nonneg hb 1),
    mul_nonneg (pow_nonneg ha 7) (pow_nonneg hb 0)]

private lemma CH8 {ℓ : ℝ} (h1 : 575/100 ≤ ℓ) (h2 : ℓ ≤ 66/10) :
    Ck 8 ℓ + 5/10 * Hk 8 ℓ ≤ -9208/10000 := by
  have hℓ : 0 < ℓ := by linarith
  have ha : 0 ≤ ℓ - 575/100 := by linarith
  have hb : 0 ≤ 66/10 - ℓ := by linarith
  refine CH_le_of 5 hℓ ?_
  norm_num
  linarith only [mul_nonneg (pow_nonneg ha 0) (pow_nonneg hb 8),
    mul_nonneg (pow_nonneg ha 1) (pow_nonneg hb 7),
    mul_nonneg (pow_nonneg ha 2) (pow_nonneg hb 6),
    mul_nonneg (pow_nonneg ha 3) (pow_nonneg hb 5),
    mul_nonneg (pow_nonneg ha 4) (pow_nonneg hb 4),
    mul_nonneg (pow_nonneg ha 5) (pow_nonneg hb 3),
    mul_nonneg (pow_nonneg ha 6) (pow_nonneg hb 2),
    mul_nonneg (pow_nonneg ha 7) (pow_nonneg hb 1),
    mul_nonneg (pow_nonneg ha 8) (pow_nonneg hb 0)]

private lemma CH9 {ℓ : ℝ} (h1 : 66/10 ≤ ℓ) (h2 : ℓ ≤ 736/100) :
    Ck 9 ℓ + 5/10 * Hk 9 ℓ ≤ -9208/10000 := by
  have hℓ : 0 < ℓ := by linarith
  have ha : 0 ≤ ℓ - 66/10 := by linarith
  have hb : 0 ≤ 736/100 - ℓ := by linarith
  refine CH_le_of 6 hℓ ?_
  norm_num
  linarith only [mul_nonneg (pow_nonneg ha 0) (pow_nonneg hb 9),
    mul_nonneg (pow_nonneg ha 1) (pow_nonneg hb 8),
    mul_nonneg (pow_nonneg ha 2) (pow_nonneg hb 7),
    mul_nonneg (pow_nonneg ha 3) (pow_nonneg hb 6),
    mul_nonneg (pow_nonneg ha 4) (pow_nonneg hb 5),
    mul_nonneg (pow_nonneg ha 5) (pow_nonneg hb 4),
    mul_nonneg (pow_nonneg ha 6) (pow_nonneg hb 3),
    mul_nonneg (pow_nonneg ha 7) (pow_nonneg hb 2),
    mul_nonneg (pow_nonneg ha 8) (pow_nonneg hb 1),
    mul_nonneg (pow_nonneg ha 9) (pow_nonneg hb 0)]

private lemma CH10 {ℓ : ℝ} (h1 : 736/100 ≤ ℓ) (h2 : ℓ ≤ 81/10) :
    Ck 10 ℓ + 5/10 * Hk 10 ℓ ≤ -9208/10000 := by
  have hℓ : 0 < ℓ := by linarith
  have ha : 0 ≤ ℓ - 736/100 := by linarith
  have hb : 0 ≤ 81/10 - ℓ := by linarith
  refine CH_le_of 7 hℓ ?_
  norm_num
  linarith only [mul_nonneg (pow_nonneg ha 0) (pow_nonneg hb 10),
    mul_nonneg (pow_nonneg ha 1) (pow_nonneg hb 9),
    mul_nonneg (pow_nonneg ha 2) (pow_nonneg hb 8),
    mul_nonneg (pow_nonneg ha 3) (pow_nonneg hb 7),
    mul_nonneg (pow_nonneg ha 4) (pow_nonneg hb 6),
    mul_nonneg (pow_nonneg ha 5) (pow_nonneg hb 5),
    mul_nonneg (pow_nonneg ha 6) (pow_nonneg hb 4),
    mul_nonneg (pow_nonneg ha 7) (pow_nonneg hb 3),
    mul_nonneg (pow_nonneg ha 8) (pow_nonneg hb 2),
    mul_nonneg (pow_nonneg ha 9) (pow_nonneg hb 1),
    mul_nonneg (pow_nonneg ha 10) (pow_nonneg hb 0)]

private lemma CH11 {ℓ : ℝ} (h1 : 81/10 ≤ ℓ) (h2 : ℓ ≤ 9) :
    Ck 11 ℓ + 5/10 * Hk 11 ℓ ≤ -9208/10000 := by
  have hℓ : 0 < ℓ := by linarith
  have ha : 0 ≤ ℓ - 81/10 := by linarith
  have hb : 0 ≤ 9 - ℓ := by linarith
  refine CH_le_of 8 hℓ ?_
  norm_num
  linarith only [mul_nonneg (pow_nonneg ha 0) (pow_nonneg hb 11),
    mul_nonneg (pow_nonneg ha 1) (pow_nonneg hb 10),
    mul_nonneg (pow_nonneg ha 2) (pow_nonneg hb 9),
    mul_nonneg (pow_nonneg ha 3) (pow_nonneg hb 8),
    mul_nonneg (pow_nonneg ha 4) (pow_nonneg hb 7),
    mul_nonneg (pow_nonneg ha 5) (pow_nonneg hb 6),
    mul_nonneg (pow_nonneg ha 6) (pow_nonneg hb 5),
    mul_nonneg (pow_nonneg ha 7) (pow_nonneg hb 4),
    mul_nonneg (pow_nonneg ha 8) (pow_nonneg hb 3),
    mul_nonneg (pow_nonneg ha 9) (pow_nonneg hb 2),
    mul_nonneg (pow_nonneg ha 10) (pow_nonneg hb 1),
    mul_nonneg (pow_nonneg ha 11) (pow_nonneg hb 0)]

private lemma CH12 {ℓ : ℝ} (h1 : 9 ≤ ℓ) (h2 : ℓ ≤ 96/10) :
    Ck 12 ℓ + 5/10 * Hk 12 ℓ ≤ -9208/10000 := by
  have hℓ : 0 < ℓ := by linarith
  have ha : 0 ≤ ℓ - 9 := by linarith
  have hb : 0 ≤ 96/10 - ℓ := by linarith
  refine CH_le_of 9 hℓ ?_
  norm_num
  linarith only [mul_nonneg (pow_nonneg ha 0) (pow_nonneg hb 12),
    mul_nonneg (pow_nonneg ha 1) (pow_nonneg hb 11),
    mul_nonneg (pow_nonneg ha 2) (pow_nonneg hb 10),
    mul_nonneg (pow_nonneg ha 3) (pow_nonneg hb 9),
    mul_nonneg (pow_nonneg ha 4) (pow_nonneg hb 8),
    mul_nonneg (pow_nonneg ha 5) (pow_nonneg hb 7),
    mul_nonneg (pow_nonneg ha 6) (pow_nonneg hb 6),
    mul_nonneg (pow_nonneg ha 7) (pow_nonneg hb 5),
    mul_nonneg (pow_nonneg ha 8) (pow_nonneg hb 4),
    mul_nonneg (pow_nonneg ha 9) (pow_nonneg hb 3),
    mul_nonneg (pow_nonneg ha 10) (pow_nonneg hb 2),
    mul_nonneg (pow_nonneg ha 11) (pow_nonneg hb 1),
    mul_nonneg (pow_nonneg ha 12) (pow_nonneg hb 0)]

private lemma QH3a {ℓ : ℝ} (h1 : 193/100 ≤ ℓ) (h2 : ℓ ≤ 21/10) :
    6141/20000 * ℓ + Hk 3 ℓ ≤ -384/1000 := by
  have hℓ : 0 < ℓ := by linarith
  have ha : 0 ≤ ℓ - 193/100 := by linarith
  have hb : 0 ≤ 21/10 - ℓ := by linarith
  refine QH_le_of 0 hℓ ?_
  norm_num
  linarith only [mul_nonneg (pow_nonneg ha 0) (pow_nonneg hb 3),
    mul_nonneg (pow_nonneg ha 1) (pow_nonneg hb 2),
    mul_nonneg (pow_nonneg ha 2) (pow_nonneg hb 1),
    mul_nonneg (pow_nonneg ha 3) (pow_nonneg hb 0)]

private lemma QH3 {ℓ : ℝ} (h1 : 21/10 ≤ ℓ) (h2 : ℓ ≤ 247/100) :
    6141/20000 * ℓ + Hk 3 ℓ ≤ -358/1000 := by
  have hℓ : 0 < ℓ := by linarith
  have ha : 0 ≤ ℓ - 21/10 := by linarith
  have hb : 0 ≤ 247/100 - ℓ := by linarith
  refine QH_le_of 0 hℓ ?_
  norm_num
  linarith only [mul_nonneg (pow_nonneg ha 0) (pow_nonneg hb 3),
    mul_nonneg (pow_nonneg ha 1) (pow_nonneg hb 2),
    mul_nonneg (pow_nonneg ha 2) (pow_nonneg hb 1),
    mul_nonneg (pow_nonneg ha 3) (pow_nonneg hb 0)]

private lemma QH4 {ℓ : ℝ} (h1 : 247/100 ≤ ℓ) (h2 : ℓ ≤ 335/100) :
    6141/20000 * ℓ + Hk 4 ℓ ≤ -291/1000 := by
  have hℓ : 0 < ℓ := by linarith
  have ha : 0 ≤ ℓ - 247/100 := by linarith
  have hb : 0 ≤ 335/100 - ℓ := by linarith
  refine QH_le_of 1 hℓ ?_
  norm_num
  linarith only [mul_nonneg (pow_nonneg ha 0) (pow_nonneg hb 4),
    mul_nonneg (pow_nonneg ha 1) (pow_nonneg hb 3),
    mul_nonneg (pow_nonneg ha 2) (pow_nonneg hb 2),
    mul_nonneg (pow_nonneg ha 3) (pow_nonneg hb 1),
    mul_nonneg (pow_nonneg ha 4) (pow_nonneg hb 0)]

private lemma QH5 {ℓ : ℝ} (h1 : 335/100 ≤ ℓ) (h2 : ℓ ≤ 415/100) :
    6141/20000 * ℓ + Hk 5 ℓ ≤ -227/1000 := by
  have hℓ : 0 < ℓ := by linarith
  have ha : 0 ≤ ℓ - 335/100 := by linarith
  have hb : 0 ≤ 415/100 - ℓ := by linarith
  refine QH_le_of 2 hℓ ?_
  norm_num
  linarith only [mul_nonneg (pow_nonneg ha 0) (pow_nonneg hb 5),
    mul_nonneg (pow_nonneg ha 1) (pow_nonneg hb 4),
    mul_nonneg (pow_nonneg ha 2) (pow_nonneg hb 3),
    mul_nonneg (pow_nonneg ha 3) (pow_nonneg hb 2),
    mul_nonneg (pow_nonneg ha 4) (pow_nonneg hb 1),
    mul_nonneg (pow_nonneg ha 5) (pow_nonneg hb 0)]

private lemma CH3c {ℓ : ℝ} (h1 : 193/100 ≤ ℓ) (h2 : ℓ ≤ 21/10) :
    Ck 3 ℓ + 1 * Hk 3 ℓ ≤ -1526/1000 := by
  have hℓ : 0 < ℓ := by linarith
  have ha : 0 ≤ ℓ - 193/100 := by linarith
  have hb : 0 ≤ 21/10 - ℓ := by linarith
  refine CH_le_of 0 hℓ ?_
  norm_num
  linarith only [mul_nonneg (pow_nonneg ha 0) (pow_nonneg hb 3),
    mul_nonneg (pow_nonneg ha 1) (pow_nonneg hb 2),
    mul_nonneg (pow_nonneg ha 2) (pow_nonneg hb 1),
    mul_nonneg (pow_nonneg ha 3) (pow_nonneg hb 0)]

/-- Section 2.1: from (9), (9') and (3), `qℓ - EB ≤ .296 + g e_j` with `g = 1.5`, and `g = 1.34`
when `d ≤ 1.46`; also `≤ d - .5152` if `ℓ ≤ 2.1`, `≤ 2d - 1.5735` if `2.1 ≤ ℓ ≤ 4.15`.  Here
`P0 = Pr(B > 0)`, `P1 = Pr(B > 1)` and `br = qℓ - E B`. -/
private lemma bracket_bound {ℓ d br P0 P1 : ℝ} (hℓ : 1 ≤ ℓ) (hd : 48/100 + 1807/10000 * ℓ ≤ d)
    (hd0 : 8112/10000 ≤ d) (hd2 : d ≤ 2205/1000) (hP1 : 0 ≤ P1)
    (hbr : br ≤ 6141/20000 * ℓ - P0 - P1)
    (h9 : ∀ k : ℕ, 6141/20000 * ℓ - P0 ≤ d + Ck k ℓ)
    (h9' : ∀ k : ℕ, 1 ≤ k → -P1 ≤ d + Hk k ℓ) :
    br ≤ 296/1000 + 15/10 * (d - 8112/10000) ∧
    (d ≤ 146/100 → br ≤ 296/1000 + 134/100 * (d - 8112/10000)) ∧
    (ℓ ≤ 21/10 → br ≤ d - 5152/10000) ∧
    (21/10 ≤ ℓ → ℓ ≤ 415/100 → br ≤ 2 * d - 15735/10000) := by
  have hℓ2 : ℓ ≤ 96/10 := by linarith
  have h0 : ∀ k : ℕ, br ≤ d + Ck k ℓ := fun k => by linarith [h9 k]
  have hγ : ∀ k : ℕ, 1 ≤ k → ∀ γ : ℝ, 0 ≤ γ → γ ≤ 1 →
      br ≤ (1 + γ) * d + (Ck k ℓ + γ * Hk k ℓ) := by
    intro k hk γ hγ0 hγ1
    have h1 := h9 k
    have h2 := h9' k hk
    have h3 : -P1 ≤ γ * (d + Hk k ℓ) := by
      nlinarith [mul_nonneg hγ0 (by linarith : (0:ℝ) ≤ d + Hk k ℓ + P1),
        mul_nonneg (by linarith : (0:ℝ) ≤ 1 - γ) hP1]
    linarith
  have h134 : ℓ ≤ 545/100 → br ≤ 296/1000 + 134/100 * (d - 8112/10000) := by
    intro hl
    rcases le_or_gt ℓ (16/10) with h1 | h1
    · have := h0 2; have := C2_le hℓ h1; linarith
    rcases le_or_gt ℓ (21/10) with h2 | h2
    · have := h0 3; have := C3_le h1.le h2; linarith
    rcases le_or_gt ℓ (247/100) with h3 | h3
    · have := hγ 3 (by norm_num) (34/100) (by norm_num) (by norm_num)
      have := CH3a h2.le h3; linarith
    rcases le_or_gt ℓ (335/100) with h4 | h4
    · have := hγ 4 (by norm_num) (34/100) (by norm_num) (by norm_num)
      have := CH4a h3.le h4; linarith
    rcases le_or_gt ℓ (415/100) with h5 | h5
    · have := hγ 5 (by norm_num) (34/100) (by norm_num) (by norm_num)
      have := CH5a h4.le h5; linarith
    rcases le_or_gt ℓ (49/10) with h6 | h6
    · have := hγ 6 (by norm_num) (34/100) (by norm_num) (by norm_num)
      have := CH6 h5.le h6; linarith
    · have := hγ 7 (by norm_num) (34/100) (by norm_num) (by norm_num)
      have := CH7a h6.le hl; linarith
  refine ⟨?_, fun h => h134 (by linarith), ?_, ?_⟩
  · rcases le_or_gt ℓ (545/100) with h | h
    · have := h134 h; linarith
    rcases le_or_gt ℓ (575/100) with h7 | h7
    · have := hγ 7 (by norm_num) (1/2) (by norm_num) (by norm_num)
      have := CH7 (by linarith) h7; linarith
    rcases le_or_gt ℓ (66/10) with h8 | h8
    · have := hγ 8 (by norm_num) (1/2) (by norm_num) (by norm_num)
      have := CH8 (by linarith) h8; linarith
    rcases le_or_gt ℓ (736/100) with h9 | h9
    · have := hγ 9 (by norm_num) (1/2) (by norm_num) (by norm_num)
      have := CH9 (by linarith) h9; linarith
    rcases le_or_gt ℓ (81/10) with h10 | h10
    · have := hγ 10 (by norm_num) (1/2) (by norm_num) (by norm_num)
      have := CH10 (by linarith) h10; linarith
    rcases le_or_gt ℓ 9 with h11 | h11
    · have := hγ 11 (by norm_num) (1/2) (by norm_num) (by norm_num)
      have := CH11 (by linarith) h11; linarith
    · have := hγ 12 (by norm_num) (1/2) (by norm_num) (by norm_num)
      have := CH12 (by linarith) hℓ2; linarith
  · intro hl
    rcases le_or_gt ℓ (16/10) with h1 | h1
    · have := h0 2; have := C2_le hℓ h1; linarith
    · have := h0 3; have := C3_le h1.le hl; linarith
  · intro hl1 hl2
    rcases le_or_gt ℓ (247/100) with h3 | h3
    · have := hγ 3 (by norm_num) 1 (by norm_num) (by norm_num)
      have := CH3b hl1 h3; linarith
    rcases le_or_gt ℓ (335/100) with h4 | h4
    · have := hγ 4 (by norm_num) 1 (by norm_num) (by norm_num)
      have := CH4b h3.le h4; linarith
    · have := hγ 5 (by norm_num) 1 (by norm_num) (by norm_num)
      have := CH5b h4.le hl2; linarith

/-! ### The terms `F_0` and `F_1` -/

/-- `F_0 ≤ 1 - τ/u_0` with `u_0 ≤ (.3784+x)/.1653`, `τ = .296`. -/
private lemma F0_chord {Γ lam u x : ℝ} (hx : 0 ≤ x) (hu : 1 ≤ u)
    (hg : 4328/10000 + 1653/10000 * u ≤ 8112/10000 + x) (hΓ1 : Γ ≤ 1) (hΓu : Γ ≤ lam * u) :
    1653/10000 * (296/1000) ≤ (1 - (Γ - lam * (296/1000))) * (3784/10000 + x) ∧
      Γ - lam * (296/1000) ≤ 1 := by
  have hu0 : 0 < u := by linarith
  have h1 : 296/1000 ≤ u * (1 - (Γ - lam * (296/1000))) := by
    have e2 : Γ * (u - 296/1000) ≤ 1 * (u - 296/1000) :=
      mul_le_mul_of_nonneg_right hΓ1 (by linarith)
    linarith
  have h2 : 0 ≤ 1 - (Γ - lam * (296/1000)) := by
    by_contra h
    have := mul_neg_of_pos_of_neg hu0 (not_le.mp h)
    linarith
  refine ⟨?_, by linarith⟩
  have h3 := mul_le_mul_of_nonneg_right (by linarith : 1653/10000 * u ≤ 3784/10000 + x) h2
  linarith

/-- `τ + F_0 - 1 + F_1 ≤ .450 + .630 x` follows from a bound `F_1 D ≤ N` and the chord bound
for `F_0` once the polynomial inequality holds. -/
private lemma B_of {F0 F1 N D x : ℝ} (hx : 0 ≤ x) (hD : 0 < D) (hF1 : F1 * D ≤ N)
    (hF0 : 1653/10000 * (296/1000) ≤ (1 - F0) * (3784/10000 + x))
    (hP : N * (3784/10000 + x) + 296/1000 * (3784/10000 + x - 1653/10000) * D ≤
      (450/1000 + 630/1000 * x) * (3784/10000 + x) * D) :
    296/1000 + F0 - 1 + F1 ≤ 450/1000 + 630/1000 * x := by
  have hS : (0:ℝ) < (3784/10000 + x) * D := mul_pos (by linarith) hD
  refine le_of_mul_le_mul_right ?_ hS
  have m1 := mul_le_mul_of_nonneg_right hF1 (by linarith : (0:ℝ) ≤ 3784/10000 + x)
  have m2 := mul_le_mul_of_nonneg_right hF0 hD.le
  linarith

set_option maxHeartbeats 1000000 in
/-- Global case: `B_* = τ + F_0 - 1 + F_1 ≤ .450 + .630 x`. -/
private lemma F01_global {Γ0 Γ1 lam0 lam1 u0 u1 x pp ℓ br P0 P1 : ℝ}
    (hx : 0 ≤ x) (hx1 : x ≤ 1888/10000) (hu0 : 1 ≤ u0)
    (hg0 : 4328/10000 + 1653/10000 * u0 ≤ 8112/10000 + x)
    (hlam0 : 0 ≤ lam0) (hlam1 : 0 ≤ lam1) (hlam11 : lam1 ≤ 1)
    (hΓ0 : Γ0 ≤ 1) (hΓ0u : Γ0 ≤ lam0 * u0)
    (hΓ1 : 0 < lam1 → Γ1 ≤ 1)
    (hg1 : 0 < lam1 → 4328/10000 + 1653/10000 * u1 ≤ 8112/10000 + x)
    (hΓ1u : 0 < lam1 → Γ1 ≤ lam1 * u1)
    (hzero : lam1 = 0 → Γ1 = 0)
    (hpair : 0 < lam1 → 1 ≤ ℓ ∧ 48/100 + 1807/10000 * ℓ ≤ 8112/10000 + x ∧
      0 ≤ pp ∧ pp ≤ 6141/20000 ∧
      Γ1 - lam1 * (8112/10000 + x) ≤ pp + lam1 * br ∧ 0 ≤ P1 ∧ br ≤ 6141/20000 * ℓ - P0 - P1 ∧
      (∀ k : ℕ, 6141/20000 * ℓ - P0 ≤ (8112/10000 + x) + Ck k ℓ) ∧
      (∀ k : ℕ, 1 ≤ k → -P1 ≤ (8112/10000 + x) + Hk k ℓ))
    (hrev : 0 < lam1 → Γ0 ≤ 1 - pp + lam0 * (pp * ℓ))
    (h9c : 0 < lam1 → Γ1 - lam1 * (8112/10000 + x) ≤
      pp + pp / ℓ + lam1 * (pp * ℓ - (1 - pp) - P1)) :
    296/1000 + (Γ0 - lam0 * (296/1000)) - 1 +
      (Γ1 - lam1 * ((8112/10000 + x) + 296/1000)) ≤ 450/1000 + 630/1000 * x := by
  obtain ⟨hF0c, hF01⟩ := F0_chord hx hu0 hg0 hΓ0 hΓ0u
  obtain ⟨F0, hF0⟩ : ∃ F0 : ℝ, F0 = Γ0 - lam0 * (296/1000) := ⟨_, rfl⟩
  obtain ⟨F1, hF1⟩ : ∃ F1 : ℝ, F1 = Γ1 - lam1 * ((8112/10000 + x) + 296/1000) := ⟨_, rfl⟩
  rw [← hF0] at hF0c hF01 ⊢
  rw [← hF1]
  rcases le_or_gt F1 0 with hF10 | hF10
  · linarith
  have h : 0 < lam1 := by
    rcases hlam1.eq_or_lt with h | h
    · rw [hF1, hzero h.symm, ← h] at hF10; simp at hF10
    · exact h
  obtain ⟨hℓ, hdℓ, hpp0, hpp1, hΓd, hP1, hbr, h9, h9'⟩ := hpair h
  obtain ⟨_, _, hc, hd⟩ :=
    bracket_bound hℓ hdℓ (by linarith) (by linarith) hP1 hbr h9 h9'
  have hℓ0 : 0 < ℓ := by linarith
  have h8 : F1 ≤ pp + lam1 * (br - 296/1000) := by rw [hF1]; linarith
  have hu : F1 ≤ lam1 * (1182/1000 + 505/100 * x) := by
    have h1 := hg1 h
    have h2 := hΓ1u h
    have : u1 - ((8112/10000 + x) + 296/1000) ≤ 1182/1000 + 505/100 * x := by linarith
    have := mul_le_mul_of_nonneg_left this h.le
    rw [hF1]; linarith
  -- `9c` with `p` replaced by `q`
  have hc9 : F1 - 6141/20000 ≤ 6141/20000 / ℓ +
      lam1 * (6141/20000 * ℓ - 69295/100000 - 296/1000 - P1) := by
    have c := h9c h
    have e1 : pp / ℓ ≤ 6141/20000 / ℓ := by gcongr
    have e2 := mul_nonneg h.le (mul_nonneg (by linarith : (0:ℝ) ≤ 6141/20000 - pp)
      (by linarith : (0:ℝ) ≤ ℓ + 1))
    rw [hF1]; linarith
  rcases le_or_gt ℓ (21/10) with hℓ21 | hℓ21
  · have hF1x : F1 ≤ pp + lam1 * x := by
      have := mul_le_mul_of_nonneg_left (hc hℓ21) h.le
      linarith
    have hr := hrev h
    rcases le_or_gt (pp * ℓ) (296/1000) with hpl | hpl
    · have h3 := mul_le_mul_of_nonneg_left hpl hlam0
      have h4 := mul_le_mul_of_nonneg_right hlam11 hx
      have : F0 ≤ 1 - pp := by rw [hF0]; linarith
      linarith
    · have hF0l : F0 ≤ 1 - 296/1000 / ℓ := by
        have e : 296/1000 / ℓ * ℓ = 296/1000 := div_mul_cancel₀ _ hℓ0.ne'
        obtain ⟨w, hw⟩ : ∃ w : ℝ, w = 296/1000 / ℓ := ⟨_, rfl⟩
        rw [← hw] at e ⊢
        rcases le_or_gt 1 (lam0 * ℓ) with hl | hl
        · have hw0 : 0 ≤ w := by
            rw [hw]; exact div_nonneg (by norm_num) hℓ0.le
          have h3 : w ≤ lam0 * (296/1000) := by
            have := mul_le_mul_of_nonneg_right hl hw0
            have e2 : lam0 * ℓ * w = lam0 * (296/1000) := by rw [mul_assoc, mul_comm ℓ, e]
            linarith
          rw [hF0]; linarith
        · have h3 : 0 ≤ (1 - lam0 * ℓ) * (pp - w) := by
            refine mul_nonneg (by linarith) ?_
            have : w * ℓ ≤ pp * ℓ := by rw [e]; linarith
            have := le_of_mul_le_mul_right this hℓ0
            linarith
          have e3 : (1 - lam0 * ℓ) * (pp - w) = pp - w - lam0 * (pp * ℓ) + lam0 * (296/1000) := by
            rw [← e]; ring
          rw [hF0]; linarith
      rcases le_or_gt ℓ (193/100) with hA | hA
      · have hw : 296/1000 * (100/193) ≤ 296/1000 / ℓ := by
          rw [le_div_iff₀ hℓ0]; linarith
        have hbx : F1 ≤ 6141/20000 + lam1 * x := by linarith
        have hu1 : F1 ≤ 1 - lam1 * (11072/10000 + x) := by
          have := hΓ1 h
          rw [hF1]; linarith
        have hkey : (F1 - 6141/20000) * (11072/10000 + 2 * x) ≤ 69295/100000 * x := by
          have m1 := mul_le_mul_of_nonneg_right (by linarith : F1 - 6141/20000 ≤ lam1 * x)
            (by linarith : (0:ℝ) ≤ 11072/10000 + x)
          have m2 := mul_le_mul_of_nonneg_left
            (by linarith : lam1 * (11072/10000 + x) ≤ 1 - F1) hx
          linarith
        have hF1b : F1 ≤ 6141/20000 + 627/1000 * x := by
          have hS : (0:ℝ) < 11072/10000 + 2 * x := by linarith
          have : F1 - 6141/20000 ≤ 627/1000 * x := by
            refine le_of_mul_le_mul_right (hkey.trans ?_) hS
            nlinarith only [hx, mul_nonneg hx hx]
          linarith
        linarith
      rcases le_or_gt x (3/100) with hx3 | hx3
      · have hw : 296/1000 * (10/21) ≤ 296/1000 / ℓ := by
          rw [le_div_iff₀ hℓ0]; linarith
        have hC := CH3c hA.le hℓ21
        have hbr2 : br ≤ 2 * (8112/10000 + x) - 1526/1000 := by
          have h1 := h9 3
          have h2 := h9' 3 (by norm_num)
          linarith
        have h1 : F1 ≤ 6141/20000 - lam1 * (139/1000) := by
          have := mul_le_mul_of_nonneg_left (by linarith : br - 296/1000 ≤ -(139/1000)) h.le
          linarith
        have h2 : F1 ≤ lam1 * (134/100) := by
          refine hu.trans (mul_le_mul_of_nonneg_left ?_ h.le)
          linarith
        have h3 : F1 * (1479/1000) ≤ 134/100 * (6141/20000) := by linarith
        linarith
      · have hw : 296/1000 * (10/21) ≤ 296/1000 / ℓ := by
          rw [le_div_iff₀ hℓ0]; linarith
        have hC := C3_le' (by linarith : 192/100 ≤ ℓ) hℓ21
        have hH := QH3a hA.le hℓ21
        have hbr1 : br ≤ (8112/10000 + x) - 535/1000 := by
          have h1 := h9 3
          linarith
        have h1 : F1 - 6141/20000 ≤ lam1 * (x - 19/1000) := by
          have := mul_le_mul_of_nonneg_left (by linarith : br - 296/1000 ≤ x - 19/1000) h.le
          linarith
        have h2 : F1 - 6141/20000 ≤ 160/1000 + lam1 * (x - 5615/10000) := by
          have hP := h9' 3 (by norm_num)
          have e1 : 6141/20000 / ℓ ≤ 160/1000 := by
            rw [div_le_iff₀ hℓ0]; linarith
          have e2 := mul_le_mul_of_nonneg_left
            (by linarith : 6141/20000 * ℓ - 69295/100000 - 296/1000 - P1 ≤ x - 5615/10000) h.le
          linarith
        have h3 : F1 - 6141/20000 ≤ 295/1000 * (x - 19/1000) := by
          have m1 := mul_le_mul_of_nonneg_right h1 (by linarith : (0:ℝ) ≤ 5615/10000 - x)
          have m2 := mul_le_mul_of_nonneg_right h2 (by linarith : (0:ℝ) ≤ x - 19/1000)
          linarith
        linarith
  · have hℓ3 : ℓ ≤ 335/100 := by linarith
    have h1 : F1 - 6141/20000 ≤ lam1 * (2 * x - 247/1000) := by
      have := mul_le_mul_of_nonneg_left (hd hℓ21.le (by linarith)) h.le
      linarith
    have h2 : F1 - 6141/20000 ≤ 1463/10000 + lam1 * (x - 4685/10000) := by
      have hH : 6141/20000 / ℓ ≤ 1463/10000 ∧
          6141/20000 * ℓ - 69295/100000 - 296/1000 - P1 ≤ x - 4685/10000 := by
        constructor
        · rw [div_le_iff₀ hℓ0]; linarith
        rcases le_or_gt ℓ (247/100) with h3 | h3
        · have := QH3 hℓ21.le h3
          have := h9' 3 (by norm_num)
          linarith
        · have := QH4 h3.le hℓ3
          have := h9' 4 (by norm_num)
          linarith
      have := mul_le_mul_of_nonneg_left hH.2 h.le
      linarith [hH.1]
    rcases le_or_gt x (75/1000) with ha | ha
    · have h3 : F1 ≤ lam1 * (157/100) := by
        refine hu.trans (mul_le_mul_of_nonneg_left ?_ h.le)
        linarith
      have h4 : F1 * (1817/1000 - 2 * x) ≤ 157/100 * (6141/20000) := by
        have m1 := mul_le_mul_of_nonneg_right h1 (by norm_num : (0:ℝ) ≤ 157/100)
        have m2 := mul_le_mul_of_nonneg_right h3 (by linarith : (0:ℝ) ≤ 247/1000 - 2 * x)
        linarith
      refine B_of hx (by linarith) h4 hF0c ?_
      have hb : 0 ≤ 75/1000 - x := by linarith
      nlinarith only [hx, hb, mul_nonneg hx hb, mul_nonneg (mul_nonneg hx hx) hb,
        mul_nonneg (mul_nonneg hx hb) hb, pow_nonneg hb 2, pow_nonneg hb 3, pow_nonneg hx 2,
        pow_nonneg hx 3]
    rcases le_or_gt x (1235/10000) with hb' | hb'
    · have h3 : F1 * 1 ≤ 6141/20000 := by
        have := mul_nonpos_of_nonneg_of_nonpos h.le (by linarith : 2 * x - 247/1000 ≤ 0)
        linarith
      refine B_of hx (by norm_num) h3 hF0c ?_
      nlinarith only [mul_nonneg (by linarith : (0:ℝ) ≤ x - 75/1000)
        (by linarith : (0:ℝ) ≤ 1235/10000 - x), ha, hb']
    · have h3 : F1 * (x + 2215/10000) ≤
          6141/20000 * (x + 2215/10000) + 1463/10000 * (2 * x - 247/1000) := by
        have m1 := mul_le_mul_of_nonneg_right h1 (by linarith : (0:ℝ) ≤ 4685/10000 - x)
        have m2 := mul_le_mul_of_nonneg_right h2 (by linarith : (0:ℝ) ≤ 2 * x - 247/1000)
        linarith
      refine B_of hx (by linarith) h3 hF0c ?_
      have hp : 0 ≤ x - 1235/10000 := by linarith
      have hq : 0 ≤ 1888/10000 - x := by linarith
      nlinarith only [hp, hq, mul_nonneg hp hq, mul_nonneg (mul_nonneg hp hp) hq,
        mul_nonneg (mul_nonneg hp hq) hq, pow_nonneg hp 2, pow_nonneg hp 3, pow_nonneg hq 2,
        pow_nonneg hq 3]

set_option maxHeartbeats 1000000 in
/-- Local case (`τ = 0`): `F_1 - q ≤ J(x) = .050 + .46 x`, from (8), (9b) and (9c). -/
private lemma F1_local {Γ1 lam1 x pp ℓ br P0 P1 : ℝ} (hx : 155/1000 ≤ x) (hx1 : x ≤ 4158/10000)
    (hlam1 : 0 ≤ lam1) (hΓ1 : 0 < lam1 → Γ1 ≤ 1) (hzero : lam1 = 0 → Γ1 = 0)
    (hpair : 0 < lam1 → 1 ≤ ℓ ∧ 48/100 + 1807/10000 * ℓ ≤ 8112/10000 + x ∧
      0 ≤ pp ∧ pp ≤ 6141/20000 ∧
      Γ1 - lam1 * (8112/10000 + x) ≤ pp + lam1 * br ∧ 0 ≤ P1 ∧ br ≤ 6141/20000 * ℓ - P0 - P1 ∧
      (∀ k : ℕ, 6141/20000 * ℓ - P0 ≤ (8112/10000 + x) + Ck k ℓ) ∧
      (∀ k : ℕ, 1 ≤ k → -P1 ≤ (8112/10000 + x) + Hk k ℓ))
    (h9b : 0 < lam1 → br ≤ 6141/20000 * ℓ - 206/1000 ∧ 37/1000 ≤ P1)
    (h9c : 0 < lam1 → Γ1 - lam1 * (8112/10000 + x) ≤
      pp + pp / ℓ + lam1 * (pp * ℓ - (1 - pp) - P1)) :
    Γ1 - lam1 * (8112/10000 + x) ≤ 6141/20000 + 50/1000 + 46/100 * x := by
  rcases hlam1.eq_or_lt with h | h
  · rw [← h, hzero h.symm]; linarith
  obtain ⟨hℓ, hdℓ, hpp0, hpp1, hΓd, hP1, hbr, h9, h9'⟩ := hpair h
  obtain ⟨hbrb, hP38⟩ := h9b h
  have hℓ0 : 0 < ℓ := by linarith
  obtain ⟨G, hG⟩ : ∃ G : ℝ, G = Γ1 - lam1 * (8112/10000 + x) - 6141/20000 := ⟨_, rfl⟩
  suffices G ≤ 50/1000 + 46/100 * x by rw [hG] at this; linarith
  have g8 : G ≤ lam1 * br := by rw [hG]; linarith
  have g9 : G ≤ 6141/20000 / ℓ + lam1 * (6141/20000 * ℓ - 69295/100000 - P1) := by
    have c := h9c h
    have e1 : pp / ℓ ≤ 6141/20000 / ℓ := by gcongr
    have e2 := mul_nonneg h.le (mul_nonneg (by linarith : (0:ℝ) ≤ 6141/20000 - pp)
      (by linarith : (0:ℝ) ≤ ℓ + 1))
    rw [hG]; linarith
  rcases le_or_gt ℓ (192/100) with hA | hA
  · have h1 : G ≤ lam1 * (6141/20000 * ℓ - 206/1000) :=
      g8.trans (mul_le_mul_of_nonneg_left hbrb h.le)
    have h2 : G ≤ 6141/20000 / ℓ - lam1 * (72995/100000 - 6141/20000 * ℓ) := by
      have := mul_nonneg h.le (by linarith : (0:ℝ) ≤ P1 - 37/1000)
      linarith
    suffices G ≤ 120/1000 by linarith
    rcases le_or_gt (6141/20000 * ℓ - 206/1000) 0 with ha | ha
    · have := mul_nonpos_of_nonneg_of_nonpos h.le ha
      linarith
    have hb : 0 ≤ 72995/100000 - 6141/20000 * ℓ := by linarith
    have m1 := mul_le_mul_of_nonneg_right h1 hb
    have m2 := mul_le_mul_of_nonneg_right h2 ha.le
    have m3 : 6141/20000 / ℓ * (6141/20000 * ℓ - 206/1000) ≤ 120/1000 * (52395/100000) := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hℓ0]
      linarith
    linarith
  rcases le_or_gt ℓ (21/10) with hB | hB
  · have hC := C3_le' hA.le hB
    have hbr3 : br ≤ (8112/10000 + x) - 535/1000 - 37/1000 := by
      have := h9 3
      linarith
    have h1 : G ≤ lam1 * (24/100 + x) := by
      refine g8.trans (mul_le_mul_of_nonneg_left ?_ h.le)
      linarith
    have h2 : G ≤ 6141/20000 / ℓ - lam1 * (72995/100000 - 6141/20000 * ℓ) := by
      have := mul_nonneg h.le (by linarith : (0:ℝ) ≤ P1 - 37/1000)
      linarith
    have hb : 0 ≤ 72995/100000 - 6141/20000 * ℓ := by linarith
    have m1 := mul_le_mul_of_nonneg_right h1 hb
    have m2 := mul_le_mul_of_nonneg_right h2 (by linarith : (0:ℝ) ≤ 24/100 + x)
    have hS : (0:ℝ) < 96995/100000 + x - 6141/20000 * ℓ := by linarith
    have m3 : 6141/20000 / ℓ * (24/100 + x) ≤
        (50/1000 + 46/100 * x) * (96995/100000 + x - 6141/20000 * ℓ) := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hℓ0]
      have e1 : 6141/20000 * (24/100 + x) ≤
          (50/1000 + 46/100 * x) * (96995/100000 + x - 6141/20000 * (192/100)) * (192/100) := by
        nlinarith only [sq_nonneg (x - 155/1000), hx]
      have e2 : 6141/20000 * (24/100 + x) ≤
          (50/1000 + 46/100 * x) * (96995/100000 + x - 6141/20000 * (21/10)) * (21/10) := by
        nlinarith only [sq_nonneg (x - 155/1000), hx]
      have hJ : (0:ℝ) ≤ 50/1000 + 46/100 * x := by linarith
      have n1 := mul_le_mul_of_nonneg_left e1 (by linarith : (0:ℝ) ≤ 21/10 - ℓ)
      have n2 := mul_le_mul_of_nonneg_left e2 (by linarith : (0:ℝ) ≤ ℓ - 192/100)
      have n3 := mul_nonneg hJ (mul_nonneg (by linarith : (0:ℝ) ≤ ℓ - 192/100)
        (by linarith : (0:ℝ) ≤ 21/10 - ℓ))
      linarith
    refine le_of_mul_le_mul_right ?_ hS
    linarith
  · have hℓ4 : ℓ ≤ 415/100 := by linarith
    obtain ⟨_, _, _, hd⟩ :=
      bracket_bound hℓ hdℓ (by linarith) (by linarith) hP1 hbr h9 h9'
    have h1 : G ≤ lam1 * (49/1000 + 2 * x) := by
      refine g8.trans (mul_le_mul_of_nonneg_left ?_ h.le)
      have := hd hB.le hℓ4
      linarith
    have h3 : G ≤ 69295/100000 - lam1 * (8112/10000 + x) := by
      have := hΓ1 h
      rw [hG]; linarith
    have key : ∀ (A B : ℝ) (k : ℕ), 1 ≤ k → 6141/20000 / ℓ ≤ A → 0 < B →
        6141/20000 * ℓ + Hk k ℓ ≤ -(B + 11825/100000) → A ≤ 69295/100000 →
        (x < B → A * (49/1000 + 2 * x) ≤
          (50/1000 + 46/100 * x) * (x + 49/1000 + B)) →
        (B ≤ x → A * (8112/10000 + x) + (x - B) * (69295/100000) ≤
          (50/1000 + 46/100 * x) * (8112/10000 + 2 * x - B)) →
        G ≤ 50/1000 + 46/100 * x := by
      intro A B k hk hA hB0 hH hA1 hq1 hq2
      have h2 : G ≤ A + lam1 * (x - B) := by
        have hP := h9' k hk
        have h4 : 6141/20000 * ℓ - 69295/100000 - P1 ≤ x - B := by linarith
        have := mul_le_mul_of_nonneg_left h4 h.le
        linarith
      rcases lt_or_ge x B with hxB | hxB
      · have hS : (0:ℝ) < x + 49/1000 + B := by linarith
        refine le_of_mul_le_mul_right ?_ hS
        have m1 := mul_le_mul_of_nonneg_right h1 (by linarith : (0:ℝ) ≤ B - x)
        have m2 := mul_le_mul_of_nonneg_right h2 (by linarith : (0:ℝ) ≤ 49/1000 + 2 * x)
        have := hq1 hxB
        linarith
      · have hS : (0:ℝ) < 8112/10000 + 2 * x - B := by linarith
        refine le_of_mul_le_mul_right ?_ hS
        have m1 := mul_le_mul_of_nonneg_right h2 (by linarith : (0:ℝ) ≤ 8112/10000 + x)
        have m2 := mul_le_mul_of_nonneg_right h3 (by linarith : (0:ℝ) ≤ x - B)
        have := hq2 hxB
        linarith
    rcases le_or_gt ℓ (247/100) with h4 | h4
    · have := QH3 hB.le h4
      refine key (1463/10000) (2397/10000) 3 (by norm_num) ?_ (by norm_num) (by linarith)
        (by norm_num) (fun hxB => ?_) (fun hxB => ?_)
      · rw [div_le_iff₀ hℓ0]; linarith
      · nlinarith only [sq_nonneg (x - 155/1000), hx, hxB,
          mul_nonneg (by linarith : (0:ℝ) ≤ x - 155/1000) (by linarith : (0:ℝ) ≤ 2397/10000 - x)]
      · nlinarith only [sq_nonneg (x - 2397/10000), sq_nonneg (x - 3/10), hx, hxB, hx1]
    rcases le_or_gt ℓ (335/100) with h5 | h5
    · have := QH4 h4.le h5
      refine key (1244/10000) (1727/10000) 4 (by norm_num) ?_ (by norm_num) (by linarith)
        (by norm_num) (fun hxB => ?_) (fun hxB => ?_)
      · rw [div_le_iff₀ hℓ0]; linarith
      · nlinarith only [sq_nonneg (x - 155/1000), hx, hxB,
          mul_nonneg (by linarith : (0:ℝ) ≤ x - 155/1000) (by linarith : (0:ℝ) ≤ 1727/10000 - x)]
      · nlinarith only [sq_nonneg (x - 1727/10000), sq_nonneg (x - 25/100), hx, hxB, hx1]
    · have := QH5 h5.le hℓ4
      refine key (917/10000) (1087/10000) 5 (by norm_num) ?_ (by norm_num) (by linarith)
        (by norm_num) (fun hxB => absurd hxB (by linarith)) (fun hxB => ?_)
      · rw [div_le_iff₀ hℓ0]; linarith
      · nlinarith only [sq_nonneg (x - 155/1000), sq_nonneg (x - 25/100), hx, hx1]

/-! ### The terms `F_j`, `j ≥ 2` -/

private lemma u_bd {u d d' : ℝ} (h1 : 4328/10000 + 1653/10000 * u ≤ d)
    (h2 : 4328/10000 + 1653/10000 * u ≤ d') (hd : 8112/10000 ≤ d) (_hd' : 8112/10000 ≤ d') :
    u - d ≤ 1478/1000 + 505/100 * (d - 8112/10000) ∧
      u - d ≤ 1478/1000 + 505/100 * (d' - 8112/10000) := by
  refine ⟨by linarith, ?_⟩
  rcases le_total d d' with h | h <;> linarith


/-- The data of Section 2 attached to a label: `τ = .295 - ω`, `F_j = Γ_j - λ_j (t_j + τ)`,
`t_j ≤ j + ε`, with `ε = ω = T = 0` in the global case and `ε = .214`, `ω = .295`, `T = .541`,
`x ≥ .157` in the local case. -/
private structure DispData (m : ℕ) (t u lam Γ ℓ br P0 P1 pp F : ℕ → ℝ) (x ω ε T : ℝ) :
    Prop where
  ht1 : t 1 = 8112/10000 + x
  hx0 : 0 ≤ x
  hcase : (ε = 0 ∧ ω = 0 ∧ T = 0) ∨
    (ε = 227/1000 ∧ ω = 296/1000 ∧ T = 574/1000 ∧ 155/1000 ≤ x)
  htj : ∀ i, i ≤ m → t i ≤ i + ε
  tlow2 : ∀ i, 1 ≤ i → i ≤ m → t 1 + 8112/10000 * ((i:ℝ) - 1) ≤ t i
  hgap : ∀ i, 1 ≤ i → i ≤ m → 8112/10000 ≤ t i - t (i - 1)
  hgapL : ∀ i, i < m → 4328/10000 + 1653/10000 * u i ≤ t (i + 1) - t i
  hgapR : ∀ i, 1 ≤ i → i < m → 4328/10000 + 1653/10000 * u i ≤ t i - t (i - 1)
  hlam : ∀ i, i < m → 0 ≤ lam i
  hlam1 : ∀ i, i < m → lam i ≤ 1
  hΓu : ∀ i, i < m → Γ i ≤ lam i * u i
  hpair : ∀ i, 1 ≤ i → i < m → 0 < lam i →
    1 ≤ ℓ i ∧ 48/100 + 1807/10000 * ℓ i ≤ t i - t (i - 1) ∧ 0 ≤ pp i ∧ pp i ≤ 6141/20000 ∧
    Γ i - lam i * (t i - t (i - 1)) ≤ pp i + lam i * br i ∧
    0 ≤ P1 i ∧ br i ≤ 6141/20000 * ℓ i - P0 i - P1 i ∧
    (∀ k : ℕ, 6141/20000 * ℓ i - P0 i ≤ (t i - t (i - 1)) + Ck k (ℓ i)) ∧
    (∀ k : ℕ, 1 ≤ k → -P1 i ≤ (t i - t (i - 1)) + Hk k (ℓ i))
  hzero : ∀ i, i < m → lam i = 0 → Γ i = 0
  hF : ∀ j, F j = Γ j - lam j * (t j + (296/1000 - ω))

section Terms

variable {m : ℕ} {t u lam Γ ℓ br P0 P1 pp F : ℕ → ℝ} {x ω ε T : ℝ}

private lemma DispData.bounds (D : DispData m t u lam Γ ℓ br P0 P1 pp F x ω ε T) :
    0 ≤ ε ∧ ε ≤ 227/1000 ∧ 0 ≤ ω ∧ ω ≤ 296/1000 ∧ ω ≤ x + 141/1000 ∧
      2525/1000 * ε ≤ T ∧ T ≤ 574/1000 := by
  have := D.hx0
  rcases D.hcase with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3, h4⟩ <;>
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

/-- `F_j ≤ 0` for `j ≥ 9`. -/
private lemma F_neg (D : DispData m t u lam Γ ℓ br P0 P1 pp F x ω ε T) :
    ∀ j, 9 ≤ j → j < m → F j ≤ 0 := by
  intro j hj hjm
  have hj1 : 1 ≤ j := by omega
  have hR := D.hgapR j hj1 hjm
  have hL := D.hgapL j hjm
  have hd := D.hgap j hj1 hjm.le
  have hd' : 8112/10000 ≤ t (j + 1) - t j := by
    have := D.hgap (j + 1) (by omega) hjm
    rwa [Nat.add_sub_cancel] at this
  have hT1 : t (j + 1) ≤ (j:ℝ) + 1 + ε := by
    have := D.htj (j + 1) hjm
    push_cast at this
    exact this
  have htl : t 1 + 8112/10000 * ((j:ℝ) - 2) ≤ t (j - 1) := by
    have := D.tlow2 (j - 1) (by omega) (by omega)
    rw [Nat.cast_sub hj1, Nat.cast_one] at this
    linarith
  have hj9 : (9:ℝ) ≤ j := by exact_mod_cast hj
  have ht1 := D.ht1
  have hx0 := D.hx0
  obtain ⟨h1, h2⟩ := u_bd hR hL hd hd'
  have hu : u j - t j - (296/1000 - ω) ≤ 0 := by
    rcases D.hcase with ⟨c1, c2, _⟩ | ⟨c1, c2, _, c4⟩ <;> linarith
  have := mul_le_mul_of_nonneg_left hu (D.hlam j hjm)
  rw [D.hF]
  linarith [D.hΓu j hjm]

/-- The term `j = 8`, which can only be positive in the local case. -/
private lemma raw8 (D : DispData m t u lam Γ ℓ br P0 P1 pp F x ω ε T) (h : 8 < m)
    (hpos : 0 < F 8) (E : ℝ) (hE : t 7 = 8112/10000 * 7 + E) :
    F 8 ≤ -2034/10000 + T + ω - 3525/1000 * E ∧
    0 < -2034/10000 + T + ω - 3525/1000 * E ∧
    -2034/10000 + T + ω - 3525/1000 * E ≤ 121/1000 := by
  obtain ⟨hε0, hε1, hω0, hω1, hωx, hTε, hT1⟩ := D.bounds
  have ht1 := D.ht1
  have hx0 := D.hx0
  have e87 : (8:ℕ) - 1 = 7 := rfl
  have hR := D.hgapR 8 (by norm_num) h
  have hL := D.hgapL 8 h
  have hd := D.hgap 8 (by norm_num) h.le
  have hd' : 8112/10000 ≤ t 9 - t 8 := D.hgap 9 (by norm_num) h
  have b9 : t 9 ≤ 9 + ε := by exact_mod_cast D.htj 9 h
  have htl : t 1 + 8112/10000 * 6 ≤ t 7 := by
    have := D.tlow2 7 (by norm_num) (by omega)
    norm_num at this ⊢
    linarith
  rw [e87] at hR hd
  obtain ⟨u1, u2⟩ := u_bd hR hL hd hd'
  have hxE : x ≤ E := by linarith
  have hU : u 8 - (t 8 - t 7) - (t 7 + (296/1000 - ω)) ≤
      -2034/10000 + T + ω - 3525/1000 * E := by linarith
  have hZ : -2034/10000 + T + ω - 3525/1000 * E ≤ 121/1000 := by
    rcases D.hcase with ⟨c1, c2, c3⟩ | ⟨c1, c2, c3, c4⟩ <;> linarith
  have h1 : F 8 ≤ lam 8 * (-2034/10000 + T + ω - 3525/1000 * E) := by
    have e1 := D.hΓu 8 h
    have e2 := mul_le_mul_of_nonneg_left hU (D.hlam 8 h)
    have e3 : F 8 = Γ 8 - lam 8 * ((t 8 - t 7) + (t 7 + (296/1000 - ω))) := by
      rw [D.hF]; ring
    linarith
  have hZ0 : 0 < -2034/10000 + T + ω - 3525/1000 * E := by
    rcases le_or_gt (-2034/10000 + T + ω - 3525/1000 * E) 0 with c | c
    · have := mul_nonpos_of_nonneg_of_nonpos (D.hlam 8 h) c
      linarith
    · exact c
  refine ⟨?_, hZ0, hZ⟩
  have := mul_le_mul_of_nonneg_right (D.hlam1 8 h) hZ0.le
  linarith

/-- (8), (10): the two bounds for a positive `F_j`, combined. -/
private lemma term (D : DispData m t u lam Γ ℓ br P0 P1 pp F x ω ε T) (j : ℕ) (g : ℝ)
    (hj2 : 2 ≤ j) (hg : g = 134/100 ∧ j ≤ 3 ∨ g = 15/10 ∧ j ≤ 7) (hjm : j < m)
    (hpos : 0 < F j) :
    br j ≤ 296/1000 + g * (t j - t (j - 1) - 8112/10000) ∧
    (∀ U C : ℝ, u j - (t j - t (j - 1)) ≤ U → br j ≤ C → C ≤ t (j - 1) + (296/1000 - ω) →
      0 < U - (t (j - 1) + (296/1000 - ω)) ∧
        F j * (U - C) ≤ 6141/20000 * (U - (t (j - 1) + (296/1000 - ω)))) := by
  have hj1 : 1 ≤ j := by omega
  have hlam := D.hlam j hjm
  have hlampos : 0 < lam j := by
    rcases hlam.eq_or_lt with h | h
    · exfalso
      rw [D.hF, D.hzero j hjm h.symm, ← h] at hpos
      simp at hpos
    · exact h
  obtain ⟨hℓ, hdℓ, hpp0, hpp1, hΓd, hP1, hbrP, h9, h9'⟩ := D.hpair j hj1 hjm hlampos
  have hd0 := D.hgap j hj1 hjm.le
  have htj : t j ≤ (j:ℝ) + ε := D.htj j hjm.le
  have htl : t 1 + 8112/10000 * ((j:ℝ) - 2) ≤ t (j - 1) := by
    have := D.tlow2 (j - 1) (by omega) (by omega)
    rw [Nat.cast_sub hj1, Nat.cast_one] at this
    linarith
  have ht1 := D.ht1
  have hx0 := D.hx0
  have hj7 : (j:ℝ) ≤ 7 := by
    have : j ≤ 7 := by rcases hg with ⟨_, h⟩ | ⟨_, h⟩ <;> omega
    exact_mod_cast this
  have hεx : ε ≤ x + 72/1000 ∧ ε ≤ 227/1000 := by
    rcases D.hcase with ⟨c1, _, _⟩ | ⟨c1, _, _, c4⟩ <;> constructor <;> linarith
  have hd2 : t j - t (j - 1) ≤ 2205/1000 := by linarith [hεx.1]
  obtain ⟨hb15, hb134, _, _⟩ := bracket_bound hℓ hdℓ hd0 hd2 hP1 hbrP h9 h9'
  have hbr : br j ≤ 296/1000 + g * (t j - t (j - 1) - 8112/10000) := by
    rcases hg with ⟨rfl, h3⟩ | ⟨rfl, _⟩
    · have h3' : (j:ℝ) ≤ 3 := by exact_mod_cast h3
      exact hb134 (by linarith [hεx.1])
    · exact hb15
  refine ⟨hbr, fun U C hU hC hCR => ?_⟩
  obtain ⟨R, hR⟩ : ∃ R : ℝ, R = t (j - 1) + (296/1000 - ω) := ⟨_, rfl⟩
  rw [← hR] at hCR ⊢
  have h1 : F j ≤ lam j * (U - R) := by
    have e1 := D.hΓu j hjm
    have e2 := mul_le_mul_of_nonneg_left hU hlam
    have e3 : F j = Γ j - lam j * ((t j - t (j - 1)) + R) := by rw [D.hF, hR]; ring
    linarith
  have h2 : F j ≤ 6141/20000 - lam j * (R - C) := by
    have e2 := mul_le_mul_of_nonneg_left hC hlam
    have e3 : F j = Γ j - lam j * ((t j - t (j - 1)) + R) := by rw [D.hF, hR]; ring
    linarith
  have hUR : 0 < U - R := by
    rcases le_or_gt (U - R) 0 with h | h
    · have := mul_nonpos_of_nonneg_of_nonpos hlam h
      linarith
    · exact h
  refine ⟨hUR, ?_⟩
  have m1 := mul_le_mul_of_nonneg_right h1 (by linarith : (0:ℝ) ≤ R - C)
  have m2 := mul_le_mul_of_nonneg_right h2 hUR.le
  linarith

/-- Section 2.2 for `j = 2`. -/
private lemma raw2 (D : DispData m t u lam Γ ℓ br P0 P1 pp F x ω ε T) (h : 2 < m)
    (hpos : 0 < F 2) (y : ℝ) (hy : t 2 = 16224/10000 + x + y) :
    0 ≤ y ∧ x + y ≤ 3776/10000 + ε ∧
    F 2 * (1182/1000 + 371/100 * y) ≤
      6141/20000 * (3708/10000 + 505/100 * y - x + ω) ∧
    F 2 * (2107016/1000000 + T - 134/100 * ε - 1185/1000 * x) ≤
      6141/20000 * (18018/10000 + T + ω - 3525/1000 * x) := by
  obtain ⟨hε0, hε1, hω0, hω1, hωx, hTε, hT1⟩ := D.bounds
  have ht1 := D.ht1
  have hx0 := D.hx0
  have e21 : (2:ℕ) - 1 = 1 := rfl
  have g2 : 8112/10000 ≤ t 2 - t 1 := D.hgap 2 (by norm_num) (by omega)
  have g3 : 8112/10000 ≤ t 3 - t 2 := D.hgap 3 (by norm_num) (by omega)
  have b2 : t 2 ≤ 2 + ε := by exact_mod_cast D.htj 2 (by omega)
  have b3 : t 3 ≤ 3 + ε := by exact_mod_cast D.htj 3 (by omega)
  have hR := D.hgapR 2 (by norm_num) h
  have hL : 4328/10000 + 1653/10000 * u 2 ≤ t 3 - t 2 := D.hgapL 2 h
  rw [e21] at hR
  have hy0 : 0 ≤ y := by linarith
  have hxy : x + y ≤ 3776/10000 + ε := by linarith
  obtain ⟨u1, u2⟩ := u_bd hR hL g2 g3
  obtain ⟨hbr, hgen⟩ := term D 2 (134/100) le_rfl (Or.inl ⟨rfl, by norm_num⟩) h hpos
  rw [e21] at hbr hgen
  have hbr' : br 2 ≤ 296/1000 + 134/100 * y := by linarith
  refine ⟨hy0, hxy, ?_, ?_⟩
  · have hC : 296/1000 + 134/100 * y ≤ t 1 + (296/1000 - ω) := by
      rcases D.hcase with ⟨c1, c2, _⟩ | ⟨c1, c2, _, c4⟩ <;> linarith
    obtain ⟨_, hh⟩ := hgen (1478/1000 + 505/100 * y) (296/1000 + 134/100 * y)
      (by linarith) hbr' hC
    rw [ht1] at hh
    linarith
  · have hU : u 2 - (t 2 - t 1) ≤ 1478/1000 + 477/1000 * 3 + T - 2525/1000 * x := by linarith
    have hbr2 : br 2 ≤ 296/1000 + 134/100 * (3776/10000 + ε - x) := by linarith
    have hC : 296/1000 + 134/100 * (3776/10000 + ε - x) ≤ t 1 + (296/1000 - ω) := by
      rcases D.hcase with ⟨c1, c2, _⟩ | ⟨c1, c2, _, c4⟩ <;> linarith
    obtain ⟨_, hh⟩ := hgen _ _ hU hbr2 hC
    rw [ht1] at hh
    have e1 : 1478/1000 + 477/1000 * 3 + T - 2525/1000 * x
        - (296/1000 + 134/100 * (3776/10000 + ε - x))
        = 2107016/1000000 + T - 134/100 * ε - 1185/1000 * x := by ring
    have e2 : 1478/1000 + 477/1000 * 3 + T - 2525/1000 * x
        - (8112/10000 + x + (296/1000 - ω))
        = 18018/10000 + T + ω - 3525/1000 * x := by ring
    rw [e1, e2] at hh
    exact hh

/-- Section 2.2 for `j = 3`. -/
private lemma raw3 (D : DispData m t u lam Γ ℓ br P0 P1 pp F x ω ε T) (h : 3 < m)
    (hpos : 0 < F 3) (y z : ℝ) (hy : t 2 = 16224/10000 + x + y)
    (hz : t 3 = 24336/10000 + x + y + z) :
    0 ≤ y ∧ 0 ≤ z ∧ x + y ≤ 3776/10000 + ε ∧
    F 3 * (1182/1000 + 371/100 * z) ≤
      6141/20000 * (-4404/10000 + 505/100 * z - x - y + ω) ∧
    F 3 * (1182/1000 + 371/100 * (3776/10000 + ε/2) - 1855/1000 * (x + y)) ≤
      6141/20000 * (-4404/10000 + 505/100 * (3776/10000 + ε/2) + ω - 3525/1000 * (x + y)) := by
  obtain ⟨hε0, hε1, hω0, hω1, hωx, hTε, hT1⟩ := D.bounds
  have ht1 := D.ht1
  have hx0 := D.hx0
  have e32 : (3:ℕ) - 1 = 2 := rfl
  have g2 : 8112/10000 ≤ t 2 - t 1 := D.hgap 2 (by norm_num) (by omega)
  have g3 : 8112/10000 ≤ t 3 - t 2 := D.hgap 3 (by norm_num) (by omega)
  have g4 : 8112/10000 ≤ t 4 - t 3 := D.hgap 4 (by norm_num) h
  have b2 : t 2 ≤ 2 + ε := by exact_mod_cast D.htj 2 (by omega)
  have b3 : t 3 ≤ 3 + ε := by exact_mod_cast D.htj 3 (by omega)
  have b4 : t 4 ≤ 4 + ε := by exact_mod_cast D.htj 4 h
  have hR := D.hgapR 3 (by norm_num) h
  have hL : 4328/10000 + 1653/10000 * u 3 ≤ t 4 - t 3 := D.hgapL 3 h
  rw [e32] at hR
  have hy0 : 0 ≤ y := by linarith
  have hz0 : 0 ≤ z := by linarith
  have hxy : x + y ≤ 3776/10000 + ε := by linarith
  obtain ⟨u1, u2⟩ := u_bd hR hL g3 g4
  obtain ⟨hbr, hgen⟩ := term D 3 (134/100) (by norm_num) (Or.inl ⟨rfl, le_rfl⟩) h hpos
  rw [e32] at hbr hgen
  have hbr' : br 3 ≤ 296/1000 + 134/100 * z := by linarith
  have hR2 : t 2 + (296/1000 - ω) = 19184/10000 + x + y - ω := by rw [hy]; ring
  refine ⟨hy0, hz0, hxy, ?_, ?_⟩
  · have hC : 296/1000 + 134/100 * z ≤ t 2 + (296/1000 - ω) := by
      rcases D.hcase with ⟨c1, c2, _⟩ | ⟨c1, c2, _, c4⟩ <;> linarith
    obtain ⟨_, hh⟩ := hgen (1478/1000 + 505/100 * z) (296/1000 + 134/100 * z)
      (by linarith) hbr' hC
    rw [hR2] at hh
    linarith
  · obtain ⟨v, hv⟩ : ∃ v : ℝ, v = min (t 3 - t 2) (t 4 - t 3) - 8112/10000 := ⟨_, rfl⟩
    have hv1 : v ≤ t 3 - t 2 - 8112/10000 := by
      rw [hv]; exact sub_le_sub_right (min_le_left _ _) _
    have hv2 : v ≤ t 4 - t 3 - 8112/10000 := by
      rw [hv]; exact sub_le_sub_right (min_le_right _ _) _
    have hv0 : 0 ≤ v := by
      rw [hv]; exact sub_nonneg.mpr (le_min g3 g4)
    have hU : u 3 - (t 3 - t 2) ≤ 1478/1000 + 505/100 * v := by
      rcases le_total (t 3 - t 2) (t 4 - t 3) with c | c
      · rw [min_eq_left c] at hv; rw [hv]; exact u1
      · rw [min_eq_right c] at hv; rw [hv]; exact u2
    have hbr3 : br 3 ≤ 296/1000 + 134/100 * (7552/10000 + ε - (x + y) - v) := by linarith
    have hC : 296/1000 + 134/100 * (7552/10000 + ε - (x + y) - v) ≤
        t 2 + (296/1000 - ω) := by
      rcases D.hcase with ⟨c1, c2, _⟩ | ⟨c1, c2, _, c4⟩ <;> linarith
    obtain ⟨hUR, hh⟩ := hgen _ _ hU hbr3 hC
    rw [hR2] at hUR hh
    have hid : (1478/1000 + 505/100 * v - (19184/10000 + x + y - ω)) * (639/100) ≤
        (1478/1000 + 505/100 * v
          - (296/1000 + 134/100 * (7552/10000 + ε - (x + y) - v))) * (505/100) := by
      rcases D.hcase with ⟨c1, c2, _⟩ | ⟨c1, c2, _, c4⟩ <;> linarith
    have hUC : 0 < 1478/1000 + 505/100 * v
        - (296/1000 + 134/100 * (7552/10000 + ε - (x + y) - v)) := by
      linarith
    have hFle : F 3 * (639/100) ≤ 6141/20000 * (505/100) := by
      refine le_of_mul_le_mul_right ?_ hUC
      have m1 := mul_le_mul_of_nonneg_right hh (by norm_num : (0:ℝ) ≤ 639/100)
      have m2 := mul_le_mul_of_nonneg_left hid (by norm_num : (0:ℝ) ≤ 6141/20000)
      linarith
    have hΔ : 0 ≤ 3776/10000 + ε/2 - (x + y) / 2 - v := by linarith
    have m3 := mul_le_mul_of_nonneg_right hFle hΔ
    linarith

/-- Section 2.2 for `4 ≤ j ≤ 7`. -/
private lemma rawj (D : DispData m t u lam Γ ℓ br P0 P1 pp F x ω ε T) (j : ℕ) (hj4 : 4 ≤ j)
    (hj7 : j ≤ 7) (h : j < m) (hpos : 0 < F j) (e E : ℝ)
    (he : t j - t (j - 1) = 8112/10000 + e)
    (hE : t (j - 1) = 8112/10000 * ((j:ℝ) - 1) + E) :
    F j * (1659/1000 + 1938/10000 * (j:ℝ) + T - 15/10 * ε - 1025/1000 * E) ≤
      6141/20000 * (24702/10000 - 3342/10000 * (j:ℝ) + T + ω - 3525/1000 * E) ∧
    0 < 24702/10000 - 3342/10000 * (j:ℝ) + T + ω - 3525/1000 * E ∧
    F j ≤ 31/100 * e := by
  obtain ⟨hε0, hε1, hω0, hω1, hωx, hTε, hT1⟩ := D.bounds
  have ht1 := D.ht1
  have hx0 := D.hx0
  have hj1 : 1 ≤ j := by omega
  have hJ4 : (4:ℝ) ≤ j := by exact_mod_cast hj4
  have hJ7 : (j:ℝ) ≤ 7 := by exact_mod_cast hj7
  have htl : t 1 + 8112/10000 * ((j:ℝ) - 2) ≤ t (j - 1) := by
    have := D.tlow2 (j - 1) (by omega) (by omega)
    rw [Nat.cast_sub hj1, Nat.cast_one] at this
    linarith
  have hxE : x ≤ E := by linarith
  have hd := D.hgap j hj1 h.le
  have hd' : 8112/10000 ≤ t (j + 1) - t j := by
    have := D.hgap (j + 1) (by omega) h
    rwa [Nat.add_sub_cancel] at this
  have htj : t j ≤ (j:ℝ) + ε := D.htj j h.le
  have htj1 : t (j + 1) ≤ (j:ℝ) + 1 + ε := by
    have := D.htj (j + 1) h
    push_cast at this
    exact this
  have hR := D.hgapR j hj1 h
  have hL := D.hgapL j h
  obtain ⟨u1, u2⟩ := u_bd hR hL hd hd'
  obtain ⟨hbr, hgen⟩ := term D j (15/10) (by omega) (Or.inr ⟨rfl, hj7⟩) h hpos
  have he0 : 0 ≤ e := by linarith
  have hbr' : br j ≤ 296/1000 + 15/10 * e := by linarith
  have heE : e ≤ 1888/10000 * (j:ℝ) + ε - E := by linarith
  have hC : 296/1000 + 15/10 * e ≤ t (j - 1) + (296/1000 - ω) := by
    rcases D.hcase with ⟨c1, c2, _⟩ | ⟨c1, c2, _, c4⟩ <;> linarith
  obtain ⟨hUR, hh⟩ := hgen (1478/1000 + 505/100 * e) (296/1000 + 15/10 * e)
    (by rw [he] at u1 ⊢; linarith) hbr' hC
  have hU : u j - (t j - t (j - 1)) ≤
      1478/1000 + 477/1000 * ((j:ℝ) + 1) + T - 2525/1000 * E := by linarith
  have hbr2 : br j ≤ 296/1000 + 15/10 * (1888/10000 * (j:ℝ) + ε - E) := by linarith
  have hC2 : 296/1000 + 15/10 * (1888/10000 * (j:ℝ) + ε - E) ≤
      t (j - 1) + (296/1000 - ω) := by
    rcases D.hcase with ⟨c1, c2, _⟩ | ⟨c1, c2, _, c4⟩ <;> linarith
  obtain ⟨hUR2, hh2⟩ := hgen _ _ hU hbr2 hC2
  rw [hE] at hUR hh hUR2 hh2
  refine ⟨by linarith, by linarith, ?_⟩
  have hEω : -141/1000 ≤ E - ω := by linarith
  have hS : (0:ℝ) < 1182/1000 + 355/100 * e := by linarith
  have h31 : F j * (1182/1000 + 355/100 * e) ≤ 31/100 * e * (1182/1000 + 355/100 * e) := by
    have hh' : F j * (1182/1000 + 355/100 * e) ≤ 6141/20000 * (505/100 * e - 11106/10000) := by
      have m := mul_le_mul_of_nonneg_left
        (by linarith : 1478/1000 + 505/100 * e - (8112/10000 * ((j:ℝ) - 1) + E
          + (296/1000 - ω)) ≤ 505/100 * e - 11106/10000) (by norm_num : (0:ℝ) ≤ 6141/20000)
      linarith
    refine hh'.trans ?_
    nlinarith only [sq_nonneg (e - 54/100)]
  exact le_of_mul_le_mul_right h31 hS

end Terms

/-! ### The tables and the combinations -/

/-- `F D ≤ q N` with `q ≤ .15 D` gives `F ≤ .15 N`. -/
private lemma tab15 {F N D : ℝ} (hF : 0 < F) (h : F * D ≤ 6141/20000 * N)
    (hD : 6141/20000 ≤ 15/100 * D) : F ≤ 15/100 * N := by
  have := mul_le_mul_of_nonneg_left hD hF.le
  linarith

private lemma div_le_of {F S N T : ℝ} (hS : 0 < S) (h : F * S ≤ N) (hT : N ≤ T * S) : F ≤ T :=
  le_of_mul_le_mul_right (h.trans hT) hS

/-- Cauchy's inequality in the form `p/A + r/B ≥ (p + r + 2L)/(A+B)` for `L² ≤ pr`. -/
private lemma cs_step {A B p r s2 s3 L : ℝ} (hA : 0 < A) (hB : 0 < B) (hp : 0 < p) (hr : 0 < r)
    (hL : L ^ 2 ≤ p * r) (h2 : p ≤ s2 * A) (h3 : r ≤ s3 * B) :
    p + r + 2 * L ≤ (s2 + s3) * (A + B) := by
  have hs2 : 0 < s2 := pos_of_mul_pos_left (lt_of_lt_of_le hp h2) hA.le
  have hs3 : 0 < s3 := pos_of_mul_pos_left (lt_of_lt_of_le hr h3) hB.le
  have hprod : p * r ≤ (s2 * B) * (s3 * A) := by
    have := mul_le_mul h2 h3 hr.le (mul_pos hs2 hA).le
    linarith
  have h0 : 0 ≤ s2 * B + s3 * A := by positivity
  have hsum : 2 * L ≤ s2 * B + s3 * A := by
    have hsq : (2 * L) ^ 2 ≤ (s2 * B + s3 * A) ^ 2 := by
      nlinarith [sq_nonneg (s2 * B - s3 * A)]
    exact (abs_le_of_sq_le_sq' hsq h0).2
  linarith

/-- Section 2.2: `F_2 + F_3` when both terms are positive. -/
private lemma comb23 {x y F2 F3 ω t r b0 L c T : ℝ} (hy : 0 ≤ y)
    (hB : 0 < t - 1855/1000 * (x + y))
    (h2 : F2 * (1182/1000 + 371/100 * y) ≤
      6141/20000 * (3708/10000 + 505/100 * y - x + ω))
    (h3 : F3 * (t - 1855/1000 * (x + y)) ≤
      6141/20000 * (r + ω - 3525/1000 * (x + y)))
    (hb : b0 ≤ 6141/20000 * (705/100 * t / (371/100) - r))
    (hp : 0 < 38016/100000 + 6141/20000 * (x - ω)) (hr : 0 < b0 - 6141/20000 * ω)
    (hL : L ^ 2 ≤ (38016/100000 + 6141/20000 * (x - ω)) * (2 * (b0 - 6141/20000 * ω)))
    (hQ : (c + 6141/20000 * (1210/371) - T) * (1182/1000 + 2 * t - 371/100 * x) <
      (38016/100000 + 6141/20000 * (x - ω)) + 2 * (b0 - 6141/20000 * ω) + 2 * L) :
    c + F2 + F3 < T := by
  have hA : 0 < 1182/1000 + 371/100 * y := by linarith
  have hB2 : 0 < 2 * (t - 1855/1000 * (x + y)) := by linarith
  have e2 : 38016/100000 + 6141/20000 * (x - ω) ≤
      (6141/20000 * (505/371) - F2) * (1182/1000 + 371/100 * y) := by linarith
  have e3 : 2 * (b0 - 6141/20000 * ω) ≤
      (6141/20000 * (705/371) - F3) * (2 * (t - 1855/1000 * (x + y))) := by linarith
  have key := cs_step hA hB2 hp (by linarith : 0 < 2 * (b0 - 6141/20000 * ω)) hL e2 e3
  have hW : 0 < (1182/1000 + 371/100 * y) + 2 * (t - 1855/1000 * (x + y)) := by linarith
  have hWe : (1182/1000 + 371/100 * y) + 2 * (t - 1855/1000 * (x + y))
      = 1182/1000 + 2 * t - 371/100 * x := by ring
  by_contra hcon
  have : ((6141/20000 * (505/371) - F2) + (6141/20000 * (705/371) - F3)) *
        ((1182/1000 + 371/100 * y) + 2 * (t - 1855/1000 * (x + y))) ≤
      (c + 6141/20000 * (1210/371) - T) *
        ((1182/1000 + 371/100 * y) + 2 * (t - 1855/1000 * (x + y))) :=
    mul_le_mul_of_nonneg_right (by linarith) hW.le
  rw [hWe] at this key
  linarith

private lemma nonpos_of {G : ℝ} (h : 0 < G → False) : G ≤ 0 := not_lt.mp h

private lemma pos_part_le {G b : ℝ} (h : 0 < G → G ≤ b) (hb : 0 ≤ b) : G ≤ b := by
  rcases le_or_gt G 0 with h0 | h0
  · exact h0.trans hb
  · exact h h0

/-- Section 2.3: the terms `j ≥ 4` together.  Here `K = T + ω`, `E = E_3`. -/
private lemma tail {K y z E w4 w5 w6 w7 G4 G5 G6 G7 G8 : ℝ}
    (h4 : 0 < G4 → 0 ≤ y ∧ 0 ≤ z ∧ 0 ≤ w4 ∧
      G4 ≤ 15/100 * (11334/10000 + K - 3525/1000 * E) ∧ G4 ≤ 31/100 * w4)
    (h5 : 0 < G5 → 0 ≤ y ∧ 0 ≤ z ∧ 0 ≤ w4 ∧ 0 ≤ w5 ∧
      G5 ≤ 15/100 * (7992/10000 + K - 3525/1000 * (E + w4)) ∧ G5 ≤ 31/100 * w5)
    (h6 : 0 < G6 → 0 ≤ y ∧ 0 ≤ z ∧ 0 ≤ w4 ∧ 0 ≤ w5 ∧ 0 ≤ w6 ∧
      G6 ≤ 15/100 * (4650/10000 + K - 3525/1000 * (E + w4 + w5)) ∧ G6 ≤ 31/100 * w6)
    (h7 : 0 < G7 → 0 ≤ y ∧ 0 ≤ z ∧ 0 ≤ w4 ∧ 0 ≤ w5 ∧ 0 ≤ w6 ∧ 0 ≤ w7 ∧
      G7 ≤ 15/100 * (1308/10000 + K - 3525/1000 * (E + w4 + w5 + w6)) ∧ G7 ≤ 31/100 * w7)
    (h8 : 0 < G8 → 0 ≤ y ∧ 0 ≤ z ∧ 0 ≤ w4 ∧ 0 ≤ w5 ∧ 0 ≤ w6 ∧ 0 ≤ w7 ∧
      G8 ≤ -2034/10000 + K - 3525/1000 * (E + w4 + w5 + w6 + w7) ∧
      0 < -2034/10000 + K - 3525/1000 * (E + w4 + w5 + w6 + w7) ∧
      -2034/10000 + K - 3525/1000 * (E + w4 + w5 + w6 + w7) ≤ 121/1000) :
    (G4 ≤ 0 ∧ G5 ≤ 0 ∧ G6 ≤ 0 ∧ G7 ≤ 0 ∧ G8 ≤ 0) ∨
    (0 ≤ y ∧ 0 ≤ z ∧
      G4 + G5 + G6 + G7 + G8 ≤ 15/100 * (11334/10000 + K - 3525/1000 * E)) := by
  have q : ∀ G w : ℝ, 0 ≤ w → (0 < G → G ≤ 31/100 * w) → G ≤ 31/100 * w := fun G w hw h =>
    pos_part_le h (by linarith)
  by_cases p8 : 0 < G8
  · obtain ⟨hy, hz, hw4, hw5, hw6, hw7, g8, z0, z1⟩ := h8 p8
    have a4 := q G4 w4 hw4 (fun p => (h4 p).2.2.2.2)
    have a5 := q G5 w5 hw5 (fun p => (h5 p).2.2.2.2.2)
    have a6 := q G6 w6 hw6 (fun p => (h6 p).2.2.2.2.2.2)
    have a7 := q G7 w7 hw7 (fun p => (h7 p).2.2.2.2.2.2.2)
    exact Or.inr ⟨hy, hz, by linarith⟩
  replace p8 := not_lt.mp p8
  by_cases p7 : 0 < G7
  · obtain ⟨hy, hz, hw4, hw5, hw6, hw7, g7, _⟩ := h7 p7
    have a4 := q G4 w4 hw4 (fun p => (h4 p).2.2.2.2)
    have a5 := q G5 w5 hw5 (fun p => (h5 p).2.2.2.2.2)
    have a6 := q G6 w6 hw6 (fun p => (h6 p).2.2.2.2.2.2)
    exact Or.inr ⟨hy, hz, by linarith⟩
  replace p7 := not_lt.mp p7
  by_cases p6 : 0 < G6
  · obtain ⟨hy, hz, hw4, hw5, hw6, g6, _⟩ := h6 p6
    have a4 := q G4 w4 hw4 (fun p => (h4 p).2.2.2.2)
    have a5 := q G5 w5 hw5 (fun p => (h5 p).2.2.2.2.2)
    exact Or.inr ⟨hy, hz, by linarith⟩
  replace p6 := not_lt.mp p6
  by_cases p5 : 0 < G5
  · obtain ⟨hy, hz, hw4, hw5, g5, _⟩ := h5 p5
    have a4 := q G4 w4 hw4 (fun p => (h4 p).2.2.2.2)
    exact Or.inr ⟨hy, hz, by linarith⟩
  replace p5 := not_lt.mp p5
  by_cases p4 : 0 < G4
  · obtain ⟨hy, hz, hw4, g4, _⟩ := h4 p4
    exact Or.inr ⟨hy, hz, by linarith⟩
  exact Or.inl ⟨not_lt.mp p4, p5, p6, p7, p8⟩

/-- Section 2.3, global case. -/
private lemma final_g {M x y z G2 G3 G4 G5 G6 G7 G8 B : ℝ}
    (hM : M ≤ B + G2 + G3 + G4 + G5 + G6 + G7 + G8) (hB : B ≤ 450/1000 + 630/1000 * x)
    (hx : 0 ≤ x) (hx1 : x ≤ 1888/10000)
    (h2 : 0 < G2 → 0 ≤ y ∧ G2 ≤ 272/1000 - 457/1000 * x ∧ G2 ≤ 124/1000 + 510/1000 * y)
    (h3 : 0 < G3 → 0 ≤ y ∧ 0 ≤ z ∧ G3 ≤ 507/1000 * z ∧ G3 ≤ 175/1000)
    (h23 : 0 < G2 → 0 < G3 → B + G2 + G3 < 782/1000)
    (ht : (G4 ≤ 0 ∧ G5 ≤ 0 ∧ G6 ≤ 0 ∧ G7 ≤ 0 ∧ G8 ≤ 0) ∨ (0 ≤ y ∧ 0 ≤ z ∧
      G4 + G5 + G6 + G7 + G8 ≤ 15/100 * (11334/10000 - 3525/1000 * (x + y + z)))) :
    M < 782/1000 := by
  rcases ht with ⟨n4, n5, n6, n7, n8⟩ | ⟨hy, hz, hS⟩
  · by_cases p3 : 0 < G3
    · by_cases p2 : 0 < G2
      · linarith [h23 p2 p3]
      replace p2 := not_lt.mp p2
      obtain ⟨_, _, _, g3⟩ := h3 p3
      linarith
    replace p3 := not_lt.mp p3
    have : G2 ≤ 272/1000 - 457/1000 * x := pos_part_le (fun p => (h2 p).2.1) (by linarith)
    linarith
  · have q2 : G2 ≤ 124/1000 + 510/1000 * y :=
      pos_part_le (fun p => (h2 p).2.2) (by linarith)
    have q3 : G3 ≤ 507/1000 * z := pos_part_le (fun p => (h3 p).2.2.1) (by linarith)
    linarith

/-- Section 2.3, local case. -/
private lemma final_l {W x y z G2 G3 G4 G5 G6 G7 G8 B : ℝ}
    (hM : W ≤ B + G2 + G3 + G4 + G5 + G6 + G7 + G8) (hB : B ≤ 971/10000 + 46/100 * x)
    (hx : 155/1000 ≤ x) (hx1 : x ≤ 4158/10000)
    (h2 : 0 < G2 → 0 ≤ y ∧ G2 ≤ 385/1000 - 450/1000 * x ∧ G2 ≤ 150/1000 + 519/1000 * y)
    (h3 : 0 < G3 → 0 ≤ y ∧ 0 ≤ z ∧ G3 ≤ 12/1000 + 516/1000 * z ∧ G3 ≤ 239/1000)
    (h23 : 0 < G2 → 0 < G3 → B + G2 + G3 < 555/1000)
    (ht : (G4 ≤ 0 ∧ G5 ≤ 0 ∧ G6 ≤ 0 ∧ G7 ≤ 0 ∧ G8 ≤ 0) ∨ (0 ≤ y ∧ 0 ≤ z ∧
      G4 + G5 + G6 + G7 + G8 ≤
        15/100 * (11334/10000 + 870/1000 - 3525/1000 * (x + y + z)))) :
    W < 555/1000 := by
  rcases ht with ⟨n4, n5, n6, n7, n8⟩ | ⟨hy, hz, hS⟩
  · by_cases p3 : 0 < G3
    · by_cases p2 : 0 < G2
      · linarith [h23 p2 p3]
      replace p2 := not_lt.mp p2
      obtain ⟨_, _, _, g3⟩ := h3 p3
      linarith
    replace p3 := not_lt.mp p3
    have : G2 ≤ 385/1000 - 450/1000 * x := pos_part_le (fun p => (h2 p).2.1) (by linarith)
    linarith
  · have q2 : G2 ≤ 150/1000 + 519/1000 * y :=
      pos_part_le (fun p => (h2 p).2.2) (by linarith)
    have q3 : G3 ≤ 12/1000 + 516/1000 * z :=
      pos_part_le (fun p => (h3 p).2.2.1) (by linarith)
    linarith

private lemma of_ite_pos {P : Prop} [Decidable P] {a : ℝ} (h : 0 < (if P then a else 0)) :
    P ∧ 0 < a ∧ (if P then a else 0) = a := by
  by_cases hP : P
  · rw [ite_eq_left hP] at h ⊢
    exact ⟨hP, h, rfl⟩
  · rw [ite_eq_right hP] at h
    exact absurd h (lt_irrefl 0)

/-- The terms with `j ≥ 9` are nonpositive, so the sum may be cut at `j = 8`. -/
private lemma sum_le_nine {m : ℕ} {F : ℕ → ℝ} (hneg : ∀ j, 9 ≤ j → j < m → F j ≤ 0) :
    ∑ j ∈ Finset.range m, F j ≤ ∑ j ∈ Finset.range 9, (if j < m then F j else 0) := by
  calc ∑ j ∈ Finset.range m, F j
      ≤ ∑ j ∈ Finset.range m, (if j < 9 then F j else 0) := by
        apply Finset.sum_le_sum
        intro j hj
        rw [Finset.mem_range] at hj
        split_ifs with h
        · exact le_rfl
        · exact hneg j (by omega) hj
    _ = ∑ j ∈ Finset.range 9, (if j < m then F j else 0) := by
        rw [← Finset.sum_filter, ← Finset.sum_filter]
        apply Finset.sum_congr _ (fun _ _ => rfl)
        ext j
        simp only [Finset.mem_filter, Finset.mem_range]
        omega

/-- `t_1 + .8112 (j-1) ≤ t_j`. -/
private lemma tlow2_of {m : ℕ} {t : ℕ → ℝ}
    (hgap : ∀ j, 1 ≤ j → j ≤ m → 8112/10000 ≤ t j - t (j - 1)) :
    ∀ j, 1 ≤ j → j ≤ m → t 1 + 8112/10000 * ((j:ℝ) - 1) ≤ t j := by
  intro j hj
  induction j, hj using Nat.le_induction with
  | base => intro _; simp
  | succ n hn ih =>
    intro hnm
    have h1 := hgap (n + 1) (by omega) hnm
    have h2 := ih (by omega)
    rw [Nat.add_sub_cancel] at h1
    push_cast
    linarith

set_option maxHeartbeats 2000000 in
/-- Section 2, global case (`τ = .296`): the weighted count (7) together with (3), (8), (9),
(9'), (9c) and the reversed cut of `Γ_0` on the pair `(m-1, m)` forces `M < .782`.  Here
`t j = h_m - h_{m-j}`, `u j = w_{m-j}`, `lam j = λ_j`, `Γ j = Γ_j`, and for `j ≥ 1` with
`λ_j > 0`, `ℓ j`, `pp j = Pr(b ◁ a)`, `P0 j = Pr(B > 0)`, `P1 j = Pr(B > 1)` and
`br j = qℓ - E B` refer to the pair `(a, b) = (m-j, m-j+1)`. -/
theorem displacement_numeric (m : ℕ) (hm : 1 ≤ m) (M : ℝ) (t u lam Γ ℓ br P0 P1 pp : ℕ → ℝ)
    (ht0 : t 0 = 0) (htj : ∀ j, j ≤ m → t j ≤ j)
    (hgap : ∀ j, 1 ≤ j → j ≤ m → 8112/10000 ≤ t j - t (j - 1))
    (hu0 : 1 ≤ u 0)
    (hgapL : ∀ j, j < m → 4328/10000 + 1653/10000 * u j ≤ t (j + 1) - t j)
    (hgapR : ∀ j, 1 ≤ j → j < m → 4328/10000 + 1653/10000 * u j ≤ t j - t (j - 1))
    (hlam : ∀ j, j < m → 0 ≤ lam j) (hsum : ∑ j ∈ Finset.range m, lam j = 1)
    (hΓ1 : ∀ j, j < m → Γ j ≤ 1) (hΓu : ∀ j, j < m → Γ j ≤ lam j * u j)
    (hpair : ∀ j, 1 ≤ j → j < m → 0 < lam j →
      1 ≤ ℓ j ∧ 48/100 + 1807/10000 * ℓ j ≤ t j - t (j - 1) ∧
      0 ≤ pp j ∧ pp j ≤ 6141/20000 ∧
      Γ j - lam j * (t j - t (j - 1)) ≤ pp j + lam j * br j ∧
      0 ≤ P1 j ∧ br j ≤ 6141/20000 * ℓ j - P0 j - P1 j ∧
      (∀ k : ℕ, 6141/20000 * ℓ j - P0 j ≤ (t j - t (j - 1)) + Ck k (ℓ j)) ∧
      (∀ k : ℕ, 1 ≤ k → -P1 j ≤ (t j - t (j - 1)) + Hk k (ℓ j)))
    (hrev : 2 ≤ m → 0 < lam 1 → Γ 0 ≤ 1 - pp 1 + lam 0 * (pp 1 * ℓ 1))
    (h9c : 2 ≤ m → 0 < lam 1 →
      Γ 1 - lam 1 * (t 1 - t 0) ≤ pp 1 + pp 1 / ℓ 1 + lam 1 * (pp 1 * ℓ 1 - (1 - pp 1) - P1 1))
    (hzero : ∀ j, j < m → lam j = 0 → Γ j = 0)
    (h7 : M + 1 ≤ ∑ j ∈ Finset.range m, (Γ j - lam j * t j)) :
    M < 782/1000 := by
  have hm0 : 0 < m := hm
  have h1a : 8112/10000 ≤ t 1 - t 0 := by
    have := hgap 1 le_rfl hm
    rwa [show (1:ℕ) - 1 = 0 from rfl] at this
  obtain ⟨x, hxd⟩ : ∃ x : ℝ, x = t 1 - 8112/10000 := ⟨_, rfl⟩
  have ht1 : t 1 = 8112/10000 + x := by rw [hxd]; ring
  have hx0 : 0 ≤ x := by rw [ht0] at h1a; linarith
  have hlam1 : ∀ i, i < m → lam i ≤ 1 := fun i hi => by
    rw [← hsum]
    exact Finset.single_le_sum (fun k hk => hlam k (Finset.mem_range.1 hk))
      (Finset.mem_range.2 hi)
  have hx1 : x ≤ 1888/10000 := by
    have := htj 1 hm
    push_cast at this
    rw [ht1] at this
    linarith
  obtain ⟨F, hF⟩ : ∃ F : ℕ → ℝ, ∀ j, F j = Γ j - lam j * (t j + (296/1000 - 0)) :=
    ⟨_, fun _ => rfl⟩
  have D : DispData m t u lam Γ ℓ br P0 P1 pp F x 0 0 0 :=
    ⟨ht1, hx0, Or.inl ⟨rfl, rfl, rfl⟩, fun i hi => by simpa using htj i hi, tlow2_of hgap, hgap, hgapL, hgapR, hlam, hlam1, hΓu, hpair,
      hzero, hF⟩
  have hsumF : ∑ j ∈ Finset.range m, (Γ j - lam j * t j) =
      (296/1000 - 0) + ∑ j ∈ Finset.range m, F j := by
    have : ∑ j ∈ Finset.range m, F j = ∑ j ∈ Finset.range m, (Γ j - lam j * t j)
        - (296/1000 - 0) * ∑ j ∈ Finset.range m, lam j := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl (fun j _ => by rw [hF]; ring)
    rw [this, hsum]; ring
  have hred := sum_le_nine (F_neg D)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at hred
  simp only [hm0, ↓reduceIte] at hred
  have hF0e : F 0 = Γ 0 - lam 0 * (296/1000 - 0) := by rw [hF, ht0, zero_add]
  obtain ⟨l1, hl1⟩ : ∃ l : ℝ, l = if 1 < m then lam 1 else 0 := ⟨_, rfl⟩
  obtain ⟨g1, hg1⟩ : ∃ g : ℝ, g = if 1 < m then Γ 1 else 0 := ⟨_, rfl⟩
  have hF1 : (if 1 < m then F 1 else 0) =
      g1 - l1 * ((8112/10000 + x) + (296/1000 - 0)) := by
    rw [hl1, hg1]
    split_ifs
    · rw [hF, ht1]
    · ring
  have hl10 : 0 ≤ l1 := by
    rw [hl1]
    split_ifs with h
    · exact hlam 1 h
    · exact le_rfl
  have hl1m : 0 < l1 → 1 < m ∧ l1 = lam 1 ∧ g1 = Γ 1 := by
    intro h
    rw [hl1] at h
    obtain ⟨h1, _, e⟩ := of_ite_pos h
    exact ⟨h1, by rw [hl1, e], by rw [hg1, ite_eq_left h1]⟩
  have hz1 : l1 = 0 → g1 = 0 := by
    intro h
    rw [hl1] at h
    rw [hg1]
    split_ifs with c
    · rw [ite_eq_left c] at h
      exact hzero 1 c h
    · rfl
  have hg1le : 0 < l1 → g1 ≤ 1 := by
    intro h
    obtain ⟨h1, _, e2⟩ := hl1m h
    rw [e2]; exact hΓ1 1 h1
  have hpair1 : 0 < l1 → 1 ≤ ℓ 1 ∧ 48/100 + 1807/10000 * ℓ 1 ≤ 8112/10000 + x ∧
      0 ≤ pp 1 ∧ pp 1 ≤ 6141/20000 ∧
      g1 - l1 * (8112/10000 + x) ≤ pp 1 + l1 * br 1 ∧ 0 ≤ P1 1 ∧
      br 1 ≤ 6141/20000 * ℓ 1 - P0 1 - P1 1 ∧
      (∀ k : ℕ, 6141/20000 * ℓ 1 - P0 1 ≤ (8112/10000 + x) + Ck k (ℓ 1)) ∧
      (∀ k : ℕ, 1 ≤ k → -P1 1 ≤ (8112/10000 + x) + Hk k (ℓ 1)) := by
    intro h
    obtain ⟨h1, e1, e2⟩ := hl1m h
    have hp := hpair 1 le_rfl h1 (e1 ▸ h)
    rw [show (1:ℕ) - 1 = 0 from rfl, ht0, sub_zero, ht1] at hp
    rw [e1, e2]
    exact hp
  have h9c1 : 0 < l1 → g1 - l1 * (8112/10000 + x) ≤
      pp 1 + pp 1 / ℓ 1 + l1 * (pp 1 * ℓ 1 - (1 - pp 1) - P1 1) := by
    intro h
    obtain ⟨h1, e1, e2⟩ := hl1m h
    have := h9c (by omega) (e1 ▸ h)
    rw [ht0, sub_zero, ht1] at this
    rw [e1, e2]
    exact this
  have hg0 : 4328/10000 + 1653/10000 * u 0 ≤ 8112/10000 + x := by
    have := hgapL 0 hm0
    rw [zero_add, ht0, sub_zero, ht1] at this
    exact this
  have h01 : 296/1000 + (Γ 0 - lam 0 * (296/1000)) - 1 +
      (g1 - l1 * ((8112/10000 + x) + 296/1000)) ≤ 450/1000 + 630/1000 * x := by
    refine F01_global (lam0 := lam 0) (u0 := u 0) (u1 := u 1) (pp := pp 1) (ℓ := ℓ 1)
      (br := br 1) (P0 := P0 1) (P1 := P1 1) hx0 hx1 hu0 hg0 (hlam 0 hm0) hl10 ?_ (hΓ1 0 hm0)
      (hΓu 0 hm0) hg1le ?_ ?_ hz1 hpair1 ?_ h9c1
    · rw [hl1]
      split_ifs with h
      · exact hlam1 1 h
      · norm_num
    · intro h
      obtain ⟨h1, _, _⟩ := hl1m h
      have := hgapR 1 le_rfl h1
      rw [show (1:ℕ) - 1 = 0 from rfl, ht0, sub_zero, ht1] at this
      exact this
    · intro h
      obtain ⟨h1, e1, e2⟩ := hl1m h
      rw [e1, e2]
      exact hΓu 1 h1
    · intro h
      obtain ⟨h1, e1, _⟩ := hl1m h
      exact hrev (by omega) (e1 ▸ h)
  obtain ⟨y, hy⟩ : ∃ y : ℝ, y = t 2 - 16224/10000 - x := ⟨_, rfl⟩
  obtain ⟨z, hz⟩ : ∃ z : ℝ, z = t 3 - 24336/10000 - x - y := ⟨_, rfl⟩
  obtain ⟨w4, hw4⟩ : ∃ w : ℝ, w = t 4 - t 3 - 8112/10000 := ⟨_, rfl⟩
  obtain ⟨w5, hw5⟩ : ∃ w : ℝ, w = t 5 - t 4 - 8112/10000 := ⟨_, rfl⟩
  obtain ⟨w6, hw6⟩ : ∃ w : ℝ, w = t 6 - t 5 - 8112/10000 := ⟨_, rfl⟩
  obtain ⟨w7, hw7⟩ : ∃ w : ℝ, w = t 7 - t 6 - 8112/10000 := ⟨_, rfl⟩
  have ht2 : t 2 = 16224/10000 + x + y := by rw [hy]; ring
  have ht3 : t 3 = 24336/10000 + x + y + z := by rw [hz]; ring
  have nn : ∀ i, 1 ≤ i → i ≤ m → 0 ≤ t i - t (i - 1) - 8112/10000 := fun i h1 h2 => by
    have := hgap i h1 h2
    linarith
  have G2 : 0 < (if 2 < m then F 2 else 0) →
      0 ≤ y ∧ x + y ≤ 3776/10000 + 0 ∧
      (if 2 < m then F 2 else 0) * (1182/1000 + 371/100 * y) ≤
        6141/20000 * (3708/10000 + 505/100 * y - x + 0) ∧
      (if 2 < m then F 2 else 0) * (2107016/1000000 + 0 - 134/100 * 0 - 1185/1000 * x) ≤
        6141/20000 * (18018/10000 + 0 + 0 - 3525/1000 * x) := by
    intro p
    obtain ⟨h, hp, e⟩ := of_ite_pos p
    rw [e]
    exact raw2 D h hp y ht2
  have G3 : 0 < (if 3 < m then F 3 else 0) →
      0 ≤ y ∧ 0 ≤ z ∧ x + y ≤ 3776/10000 + 0 ∧
      (if 3 < m then F 3 else 0) * (1182/1000 + 371/100 * z) ≤
        6141/20000 * (-4404/10000 + 505/100 * z - x - y + 0) ∧
      (if 3 < m then F 3 else 0) *
          (1182/1000 + 371/100 * (3776/10000 + 0/2) - 1855/1000 * (x + y)) ≤
        6141/20000 * (-4404/10000 + 505/100 * (3776/10000 + 0/2) + 0
          - 3525/1000 * (x + y)) := by
    intro p
    obtain ⟨h, hp, e⟩ := of_ite_pos p
    rw [e]
    exact raw3 D h hp y z ht2 ht3
  have e43 : (4:ℕ) - 1 = 3 := rfl
  have e54 : (5:ℕ) - 1 = 4 := rfl
  have e65 : (6:ℕ) - 1 = 5 := rfl
  have e76 : (7:ℕ) - 1 = 6 := rfl
  have nn' : ∀ k, k + 1 ≤ m → 0 ≤ t (k + 1) - t k - 8112/10000 := fun k h => by
    have := nn (k + 1) (by omega) h
    rwa [Nat.add_sub_cancel] at this
  have G4 : 0 < (if 4 < m then F 4 else 0) → 0 ≤ y ∧ 0 ≤ z ∧ 0 ≤ w4 ∧
      (if 4 < m then F 4 else 0) ≤
        15/100 * (11334/10000 + 0 - 3525/1000 * (x + y + z)) ∧
      (if 4 < m then F 4 else 0) ≤ 31/100 * w4 := by
    intro p
    obtain ⟨h, hp, e⟩ := of_ite_pos p
    rw [e]
    have n2 : 0 ≤ t 2 - t 1 - 8112/10000 := nn' 1 (by omega)
    have n3 : 0 ≤ t 3 - t 2 - 8112/10000 := nn' 2 (by omega)
    have n4 : 0 ≤ t 4 - t 3 - 8112/10000 := nn' 3 (by omega)
    obtain ⟨hD, hN, h31⟩ := rawj D 4 le_rfl (by norm_num) h hp w4 (x + y + z)
      (by rw [e43, hw4]; ring) (by rw [e43, ht3]; push_cast; ring)
    push_cast at hD hN
    refine ⟨by linarith, by linarith, by linarith, ?_, h31⟩
    have := tab15 hp hD (by linarith)
    linarith
  have G5 : 0 < (if 5 < m then F 5 else 0) → 0 ≤ y ∧ 0 ≤ z ∧ 0 ≤ w4 ∧ 0 ≤ w5 ∧
      (if 5 < m then F 5 else 0) ≤
        15/100 * (7992/10000 + 0 - 3525/1000 * (x + y + z + w4)) ∧
      (if 5 < m then F 5 else 0) ≤ 31/100 * w5 := by
    intro p
    obtain ⟨h, hp, e⟩ := of_ite_pos p
    rw [e]
    have n2 : 0 ≤ t 2 - t 1 - 8112/10000 := nn' 1 (by omega)
    have n3 : 0 ≤ t 3 - t 2 - 8112/10000 := nn' 2 (by omega)
    have n4 : 0 ≤ t 4 - t 3 - 8112/10000 := nn' 3 (by omega)
    have n5 : 0 ≤ t 5 - t 4 - 8112/10000 := nn' 4 (by omega)
    obtain ⟨hD, hN, h31⟩ := rawj D 5 (by norm_num) (by norm_num) h hp w5 (x + y + z + w4)
      (by rw [e54, hw5]; ring) (by rw [e54, hw4, ht3]; push_cast; ring)
    push_cast at hD hN
    refine ⟨by linarith, by linarith, by linarith, by linarith, ?_, h31⟩
    have := tab15 hp hD (by linarith)
    linarith
  have G6 : 0 < (if 6 < m then F 6 else 0) → 0 ≤ y ∧ 0 ≤ z ∧ 0 ≤ w4 ∧ 0 ≤ w5 ∧ 0 ≤ w6 ∧
      (if 6 < m then F 6 else 0) ≤
        15/100 * (4650/10000 + 0 - 3525/1000 * (x + y + z + w4 + w5)) ∧
      (if 6 < m then F 6 else 0) ≤ 31/100 * w6 := by
    intro p
    obtain ⟨h, hp, e⟩ := of_ite_pos p
    rw [e]
    have n2 : 0 ≤ t 2 - t 1 - 8112/10000 := nn' 1 (by omega)
    have n3 : 0 ≤ t 3 - t 2 - 8112/10000 := nn' 2 (by omega)
    have n4 : 0 ≤ t 4 - t 3 - 8112/10000 := nn' 3 (by omega)
    have n5 : 0 ≤ t 5 - t 4 - 8112/10000 := nn' 4 (by omega)
    have n6 : 0 ≤ t 6 - t 5 - 8112/10000 := nn' 5 (by omega)
    obtain ⟨hD, hN, h31⟩ := rawj D 6 (by norm_num) (by norm_num) h hp w6
      (x + y + z + w4 + w5) (by rw [e65, hw6]; ring)
      (by rw [e65, hw5, hw4, ht3]; push_cast; ring)
    push_cast at hD hN
    refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, ?_, h31⟩
    have := tab15 hp hD (by linarith)
    linarith
  have G7 : 0 < (if 7 < m then F 7 else 0) → 0 ≤ y ∧ 0 ≤ z ∧ 0 ≤ w4 ∧ 0 ≤ w5 ∧ 0 ≤ w6 ∧
      0 ≤ w7 ∧
      (if 7 < m then F 7 else 0) ≤
        15/100 * (1308/10000 + 0 - 3525/1000 * (x + y + z + w4 + w5 + w6)) ∧
      (if 7 < m then F 7 else 0) ≤ 31/100 * w7 := by
    intro p
    obtain ⟨h, hp, e⟩ := of_ite_pos p
    rw [e]
    have n2 : 0 ≤ t 2 - t 1 - 8112/10000 := nn' 1 (by omega)
    have n3 : 0 ≤ t 3 - t 2 - 8112/10000 := nn' 2 (by omega)
    have n4 : 0 ≤ t 4 - t 3 - 8112/10000 := nn' 3 (by omega)
    have n5 : 0 ≤ t 5 - t 4 - 8112/10000 := nn' 4 (by omega)
    have n6 : 0 ≤ t 6 - t 5 - 8112/10000 := nn' 5 (by omega)
    have n7 : 0 ≤ t 7 - t 6 - 8112/10000 := nn' 6 (by omega)
    obtain ⟨hD, hN, h31⟩ := rawj D 7 (by norm_num) le_rfl h hp w7 (x + y + z + w4 + w5 + w6)
      (by rw [e76, hw7]; ring) (by rw [e76, hw6, hw5, hw4, ht3]; push_cast; ring)
    push_cast at hD hN
    refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith, ?_,
      h31⟩
    have := tab15 hp hD (by linarith)
    linarith
  have G8 : 0 < (if 8 < m then F 8 else 0) → 0 ≤ y ∧ 0 ≤ z ∧ 0 ≤ w4 ∧ 0 ≤ w5 ∧ 0 ≤ w6 ∧
      0 ≤ w7 ∧
      (if 8 < m then F 8 else 0) ≤
        -2034/10000 + 0 - 3525/1000 * (x + y + z + w4 + w5 + w6 + w7) ∧
      0 < -2034/10000 + 0 - 3525/1000 * (x + y + z + w4 + w5 + w6 + w7) ∧
      -2034/10000 + 0 - 3525/1000 * (x + y + z + w4 + w5 + w6 + w7) ≤ 121/1000 := by
    intro p
    obtain ⟨h, hp, e⟩ := of_ite_pos p
    rw [e]
    have n2 : 0 ≤ t 2 - t 1 - 8112/10000 := nn' 1 (by omega)
    have n3 : 0 ≤ t 3 - t 2 - 8112/10000 := nn' 2 (by omega)
    have n4 : 0 ≤ t 4 - t 3 - 8112/10000 := nn' 3 (by omega)
    have n5 : 0 ≤ t 5 - t 4 - 8112/10000 := nn' 4 (by omega)
    have n6 : 0 ≤ t 6 - t 5 - 8112/10000 := nn' 5 (by omega)
    have n7 : 0 ≤ t 7 - t 6 - 8112/10000 := nn' 6 (by omega)
    obtain ⟨a, b, c⟩ := raw8 D h hp (x + y + z + w4 + w5 + w6 + w7)
      (by rw [hw7, hw6, hw5, hw4, ht3]; ring)
    exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith,
      by linarith, by linarith, by linarith⟩
  have hM : M ≤ ((296/1000 - 0) + F 0 - 1 + (if 1 < m then F 1 else 0))
      + (if 2 < m then F 2 else 0) + (if 3 < m then F 3 else 0) + (if 4 < m then F 4 else 0)
      + (if 5 < m then F 5 else 0) + (if 6 < m then F 6 else 0)
      + (if 7 < m then F 7 else 0) + (if 8 < m then F 8 else 0) := by
    rw [hsumF] at h7
    linarith
  have hB : (296/1000 - 0) + F 0 - 1 + (if 1 < m then F 1 else 0) ≤ 450/1000 + 630/1000 * x := by
    rw [hF0e, hF1]
    simp only [sub_zero]
    linarith
  have L2 : 0 < (if 2 < m then F 2 else 0) → 0 ≤ y ∧
      (if 2 < m then F 2 else 0) ≤ 272/1000 - 457/1000 * x ∧
      (if 2 < m then F 2 else 0) ≤ 124/1000 + 510/1000 * y := by
    intro p
    obtain ⟨hy0, hxy, hB2, hA2⟩ := G2 p
    refine ⟨hy0, ?_, ?_⟩
    · exact div_le_of (by linarith) hA2 (by nlinarith only [sq_nonneg (x - 1888/10000), hx0, hx1])
    · exact div_le_of (by linarith) hB2
        (by nlinarith only [sq_nonneg (y - 13/100), hx0, hy0])
  have L3 : 0 < (if 3 < m then F 3 else 0) → 0 ≤ y ∧ 0 ≤ z ∧
      (if 3 < m then F 3 else 0) ≤ 507/1000 * z ∧
      (if 3 < m then F 3 else 0) ≤ 175/1000 := by
    intro p
    obtain ⟨hy0, hz0, hxy, hz3, hc3⟩ := G3 p
    refine ⟨hy0, hz0, ?_, ?_⟩
    · exact div_le_of (by linarith) hz3
        (by nlinarith only [sq_nonneg (z - 26/100), hz0, hx0, hy0])
    · exact div_le_of (by linarith) hc3 (by linarith)
  have L23 : 0 < (if 2 < m then F 2 else 0) → 0 < (if 3 < m then F 3 else 0) →
      ((296/1000 - 0) + F 0 - 1 + (if 1 < m then F 1 else 0)) + (if 2 < m then F 2 else 0)
        + (if 3 < m then F 3 else 0) < 782/1000 := by
    intro p2 p3
    obtain ⟨hy0, hxy, hB2, _⟩ := G2 p2
    obtain ⟨_, _, _, _, hc3⟩ := G3 p3
    have key : (450/1000 + 630/1000 * x) + (if 2 < m then F 2 else 0)
        + (if 3 < m then F 3 else 0) < 782/1000 := by
      refine comb23 (x := x) (y := y) (ω := 0) (t := 2582896/1000000) (r := 146648/100000)
        (b0 := 105677/100000) (L := 8963/10000 + 349/1000 * x) hy0 (by linarith) hB2
        (by linarith) (by norm_num) (by linarith) (by norm_num) ?_ ?_
      · nlinarith only [mul_nonneg hx0 (by linarith : (0:ℝ) ≤ 1888/10000 - x), hx0, hx1]
      · nlinarith only [sq_nonneg (x - 1092/10000), hx0, hx1]
    linarith
  have T := tail (K := 0) (y := y) (z := z) (E := x + y + z) (w4 := w4) (w5 := w5) (w6 := w6)
    (w7 := w7) (G4 := if 4 < m then F 4 else 0) (G5 := if 5 < m then F 5 else 0)
    (G6 := if 6 < m then F 6 else 0) (G7 := if 7 < m then F 7 else 0)
    (G8 := if 8 < m then F 8 else 0) G4 G5 G6 G7 G8
  simp only [add_zero] at T
  exact final_g hM hB hx0 hx1 L2 L3 L23 T

set_option maxHeartbeats 2000000 in
/-- Section 2, local case (`ε = .227`, `τ = 0`): for a label `m` with `Δ = m - h_m ≥ .555 + 3ξ`
and `M < .782` one has `t_j ≤ j + .227`.  The weighted count holds with the nonnegative slack
`S = 𝒮` (`Δ + 1 = Σ (Γ_j - λ_j t_j) - S`); together with the two conditions (9a) on `x = e_1`
and on `F_0 - S`, and with (9b), (9c) on the pair `(m-1, m)`, it forces `Δ < .555 + 3ξ`. -/
theorem displacement_local (m : ℕ) (hm : 1 ≤ m) (Δ S ξ : ℝ) (t u lam Γ ℓ br P0 P1 pp : ℕ → ℝ)
    (ht0 : t 0 = 0) (htj : ∀ j, j ≤ m → t j ≤ j + 227/1000)
    (hgap : ∀ j, 1 ≤ j → j ≤ m → 8112/10000 ≤ t j - t (j - 1))
    (hu0 : 1 ≤ u 0)
    (hgapL : ∀ j, j < m → 4328/10000 + 1653/10000 * u j ≤ t (j + 1) - t j)
    (hgapR : ∀ j, 1 ≤ j → j < m → 4328/10000 + 1653/10000 * u j ≤ t j - t (j - 1))
    (hlam : ∀ j, j < m → 0 ≤ lam j) (hsum : ∑ j ∈ Finset.range m, lam j = 1)
    (hΓ1 : ∀ j, j < m → Γ j ≤ 1) (hΓu : ∀ j, j < m → Γ j ≤ lam j * u j)
    (hpair : ∀ j, 1 ≤ j → j < m → 0 < lam j →
      1 ≤ ℓ j ∧ 48/100 + 1807/10000 * ℓ j ≤ t j - t (j - 1) ∧
      0 ≤ pp j ∧ pp j ≤ 6141/20000 ∧
      Γ j - lam j * (t j - t (j - 1)) ≤ pp j + lam j * br j ∧
      0 ≤ P1 j ∧ br j ≤ 6141/20000 * ℓ j - P0 j - P1 j ∧
      (∀ k : ℕ, 6141/20000 * ℓ j - P0 j ≤ (t j - t (j - 1)) + Ck k (ℓ j)) ∧
      (∀ k : ℕ, 1 ≤ k → -P1 j ≤ (t j - t (j - 1)) + Hk k (ℓ j)))
    (hzero : ∀ j, j < m → lam j = 0 → Γ j = 0)
    (hS : 0 ≤ S) (hξ : 0 ≤ ξ)
    (hx : 155/1000 ≤ t 1 - t 0 - 8112/10000)
    (hF0 : Γ 0 - S ≤ 281/1000 * (2 + Δ) + 22/1000 + 2 * ξ)
    (h9b : 2 ≤ m → 0 < lam 1 → br 1 ≤ 6141/20000 * ℓ 1 - 206/1000 ∧ 37/1000 ≤ P1 1)
    (h9c : 2 ≤ m → 0 < lam 1 →
      Γ 1 - lam 1 * (t 1 - t 0) ≤ pp 1 + pp 1 / ℓ 1 + lam 1 * (pp 1 * ℓ 1 - (1 - pp 1) - P1 1))
    (h7 : Δ + 1 ≤ ∑ j ∈ Finset.range m, (Γ j - lam j * t j) - S) :
    Δ < 555/1000 + 3 * ξ := by
  by_contra hcon
  rw [not_lt] at hcon
  have hm0 : 0 < m := hm
  have h1a : 8112/10000 ≤ t 1 - t 0 := by
    have := hgap 1 le_rfl hm
    rwa [show (1:ℕ) - 1 = 0 from rfl] at this
  obtain ⟨x, hxd⟩ : ∃ x : ℝ, x = t 1 - 8112/10000 := ⟨_, rfl⟩
  have ht1 : t 1 = 8112/10000 + x := by rw [hxd]; ring
  have hx0 : 0 ≤ x := by rw [ht0] at h1a; linarith
  have hlam1 : ∀ i, i < m → lam i ≤ 1 := fun i hi => by
    rw [← hsum]
    exact Finset.single_le_sum (fun k hk => hlam k (Finset.mem_range.1 hk))
      (Finset.mem_range.2 hi)
  have hx16 : 155/1000 ≤ x := by rw [ht0, sub_zero, ← hxd] at hx; exact hx
  have hx1 : x ≤ 4158/10000 := by
    have := htj 1 hm
    push_cast at this
    rw [ht1] at this
    linarith
  obtain ⟨F, hF⟩ : ∃ F : ℕ → ℝ, ∀ j, F j = Γ j - lam j * (t j + (296/1000 - (296/1000))) :=
    ⟨_, fun _ => rfl⟩
  have D : DispData m t u lam Γ ℓ br P0 P1 pp F x (296/1000) (227/1000) (574/1000) :=
    ⟨ht1, hx0, Or.inr ⟨rfl, rfl, rfl, hx16⟩, htj, tlow2_of hgap, hgap, hgapL, hgapR, hlam, hlam1, hΓu, hpair,
      hzero, hF⟩
  have hsumF : ∑ j ∈ Finset.range m, (Γ j - lam j * t j) =
      (296/1000 - (296/1000)) + ∑ j ∈ Finset.range m, F j := by
    have : ∑ j ∈ Finset.range m, F j = ∑ j ∈ Finset.range m, (Γ j - lam j * t j)
        - (296/1000 - (296/1000)) * ∑ j ∈ Finset.range m, lam j := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl (fun j _ => by rw [hF]; ring)
    rw [this, hsum]; ring
  have hred := sum_le_nine (F_neg D)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at hred
  simp only [hm0, ↓reduceIte] at hred
  have hF0e : F 0 = Γ 0 - lam 0 * (296/1000 - (296/1000)) := by rw [hF, ht0, zero_add]
  obtain ⟨l1, hl1⟩ : ∃ l : ℝ, l = if 1 < m then lam 1 else 0 := ⟨_, rfl⟩
  obtain ⟨g1, hg1⟩ : ∃ g : ℝ, g = if 1 < m then Γ 1 else 0 := ⟨_, rfl⟩
  have hF1 : (if 1 < m then F 1 else 0) =
      g1 - l1 * ((8112/10000 + x) + (296/1000 - (296/1000))) := by
    rw [hl1, hg1]
    split_ifs
    · rw [hF, ht1]
    · ring
  have hl10 : 0 ≤ l1 := by
    rw [hl1]
    split_ifs with h
    · exact hlam 1 h
    · exact le_rfl
  have hl1m : 0 < l1 → 1 < m ∧ l1 = lam 1 ∧ g1 = Γ 1 := by
    intro h
    rw [hl1] at h
    obtain ⟨h1, _, e⟩ := of_ite_pos h
    exact ⟨h1, by rw [hl1, e], by rw [hg1, ite_eq_left h1]⟩
  have hz1 : l1 = 0 → g1 = 0 := by
    intro h
    rw [hl1] at h
    rw [hg1]
    split_ifs with c
    · rw [ite_eq_left c] at h
      exact hzero 1 c h
    · rfl
  have hg1le : 0 < l1 → g1 ≤ 1 := by
    intro h
    obtain ⟨h1, _, e2⟩ := hl1m h
    rw [e2]; exact hΓ1 1 h1
  have hpair1 : 0 < l1 → 1 ≤ ℓ 1 ∧ 48/100 + 1807/10000 * ℓ 1 ≤ 8112/10000 + x ∧
      0 ≤ pp 1 ∧ pp 1 ≤ 6141/20000 ∧
      g1 - l1 * (8112/10000 + x) ≤ pp 1 + l1 * br 1 ∧ 0 ≤ P1 1 ∧
      br 1 ≤ 6141/20000 * ℓ 1 - P0 1 - P1 1 ∧
      (∀ k : ℕ, 6141/20000 * ℓ 1 - P0 1 ≤ (8112/10000 + x) + Ck k (ℓ 1)) ∧
      (∀ k : ℕ, 1 ≤ k → -P1 1 ≤ (8112/10000 + x) + Hk k (ℓ 1)) := by
    intro h
    obtain ⟨h1, e1, e2⟩ := hl1m h
    have hp := hpair 1 le_rfl h1 (e1 ▸ h)
    rw [show (1:ℕ) - 1 = 0 from rfl, ht0, sub_zero, ht1] at hp
    rw [e1, e2]
    exact hp
  have h9c1 : 0 < l1 → g1 - l1 * (8112/10000 + x) ≤
      pp 1 + pp 1 / ℓ 1 + l1 * (pp 1 * ℓ 1 - (1 - pp 1) - P1 1) := by
    intro h
    obtain ⟨h1, e1, e2⟩ := hl1m h
    have := h9c (by omega) (e1 ▸ h)
    rw [ht0, sub_zero, ht1] at this
    rw [e1, e2]
    exact this
  have hFl : (if 1 < m then F 1 else 0) ≤ 6141/20000 + 50/1000 + 46/100 * x := by
    rw [hF1]
    have h := F1_local (Γ1 := g1) (lam1 := l1) (pp := pp 1) (ℓ := ℓ 1) (br := br 1)
      (P0 := P0 1) (P1 := P1 1) hx16 hx1 hl10 hg1le hz1 hpair1 (fun h => by
        obtain ⟨h1, e1, _⟩ := hl1m h
        exact h9b (by omega) (e1 ▸ h)) h9c1
    linarith
  obtain ⟨y, hy⟩ : ∃ y : ℝ, y = t 2 - 16224/10000 - x := ⟨_, rfl⟩
  obtain ⟨z, hz⟩ : ∃ z : ℝ, z = t 3 - 24336/10000 - x - y := ⟨_, rfl⟩
  obtain ⟨w4, hw4⟩ : ∃ w : ℝ, w = t 4 - t 3 - 8112/10000 := ⟨_, rfl⟩
  obtain ⟨w5, hw5⟩ : ∃ w : ℝ, w = t 5 - t 4 - 8112/10000 := ⟨_, rfl⟩
  obtain ⟨w6, hw6⟩ : ∃ w : ℝ, w = t 6 - t 5 - 8112/10000 := ⟨_, rfl⟩
  obtain ⟨w7, hw7⟩ : ∃ w : ℝ, w = t 7 - t 6 - 8112/10000 := ⟨_, rfl⟩
  have ht2 : t 2 = 16224/10000 + x + y := by rw [hy]; ring
  have ht3 : t 3 = 24336/10000 + x + y + z := by rw [hz]; ring
  have nn : ∀ i, 1 ≤ i → i ≤ m → 0 ≤ t i - t (i - 1) - 8112/10000 := fun i h1 h2 => by
    have := hgap i h1 h2
    linarith
  have G2 : 0 < (if 2 < m then F 2 else 0) →
      0 ≤ y ∧ x + y ≤ 3776/10000 + (227/1000) ∧
      (if 2 < m then F 2 else 0) * (1182/1000 + 371/100 * y) ≤
        6141/20000 * (3708/10000 + 505/100 * y - x + (296/1000)) ∧
      (if 2 < m then F 2 else 0) * (2107016/1000000 + (574/1000) - 134/100 * (227/1000) - 1185/1000 * x) ≤
        6141/20000 * (18018/10000 + (574/1000) + (296/1000) - 3525/1000 * x) := by
    intro p
    obtain ⟨h, hp, e⟩ := of_ite_pos p
    rw [e]
    exact raw2 D h hp y ht2
  have G3 : 0 < (if 3 < m then F 3 else 0) →
      0 ≤ y ∧ 0 ≤ z ∧ x + y ≤ 3776/10000 + (227/1000) ∧
      (if 3 < m then F 3 else 0) * (1182/1000 + 371/100 * z) ≤
        6141/20000 * (-4404/10000 + 505/100 * z - x - y + (296/1000)) ∧
      (if 3 < m then F 3 else 0) *
          (1182/1000 + 371/100 * (3776/10000 + (227/1000)/2) - 1855/1000 * (x + y)) ≤
        6141/20000 * (-4404/10000 + 505/100 * (3776/10000 + (227/1000)/2) + (296/1000)
          - 3525/1000 * (x + y)) := by
    intro p
    obtain ⟨h, hp, e⟩ := of_ite_pos p
    rw [e]
    exact raw3 D h hp y z ht2 ht3
  have e43 : (4:ℕ) - 1 = 3 := rfl
  have e54 : (5:ℕ) - 1 = 4 := rfl
  have e65 : (6:ℕ) - 1 = 5 := rfl
  have e76 : (7:ℕ) - 1 = 6 := rfl
  have nn' : ∀ k, k + 1 ≤ m → 0 ≤ t (k + 1) - t k - 8112/10000 := fun k h => by
    have := nn (k + 1) (by omega) h
    rwa [Nat.add_sub_cancel] at this
  have G4 : 0 < (if 4 < m then F 4 else 0) → 0 ≤ y ∧ 0 ≤ z ∧ 0 ≤ w4 ∧
      (if 4 < m then F 4 else 0) ≤
        15/100 * (11334/10000 + (870/1000) - 3525/1000 * (x + y + z)) ∧
      (if 4 < m then F 4 else 0) ≤ 31/100 * w4 := by
    intro p
    obtain ⟨h, hp, e⟩ := of_ite_pos p
    rw [e]
    have n2 : 0 ≤ t 2 - t 1 - 8112/10000 := nn' 1 (by omega)
    have n3 : 0 ≤ t 3 - t 2 - 8112/10000 := nn' 2 (by omega)
    have n4 : 0 ≤ t 4 - t 3 - 8112/10000 := nn' 3 (by omega)
    obtain ⟨hD, hN, h31⟩ := rawj D 4 le_rfl (by norm_num) h hp w4 (x + y + z)
      (by rw [e43, hw4]; ring) (by rw [e43, ht3]; push_cast; ring)
    push_cast at hD hN
    refine ⟨by linarith, by linarith, by linarith, ?_, h31⟩
    have := tab15 hp hD (by linarith)
    linarith
  have G5 : 0 < (if 5 < m then F 5 else 0) → 0 ≤ y ∧ 0 ≤ z ∧ 0 ≤ w4 ∧ 0 ≤ w5 ∧
      (if 5 < m then F 5 else 0) ≤
        15/100 * (7992/10000 + (870/1000) - 3525/1000 * (x + y + z + w4)) ∧
      (if 5 < m then F 5 else 0) ≤ 31/100 * w5 := by
    intro p
    obtain ⟨h, hp, e⟩ := of_ite_pos p
    rw [e]
    have n2 : 0 ≤ t 2 - t 1 - 8112/10000 := nn' 1 (by omega)
    have n3 : 0 ≤ t 3 - t 2 - 8112/10000 := nn' 2 (by omega)
    have n4 : 0 ≤ t 4 - t 3 - 8112/10000 := nn' 3 (by omega)
    have n5 : 0 ≤ t 5 - t 4 - 8112/10000 := nn' 4 (by omega)
    obtain ⟨hD, hN, h31⟩ := rawj D 5 (by norm_num) (by norm_num) h hp w5 (x + y + z + w4)
      (by rw [e54, hw5]; ring) (by rw [e54, hw4, ht3]; push_cast; ring)
    push_cast at hD hN
    refine ⟨by linarith, by linarith, by linarith, by linarith, ?_, h31⟩
    have := tab15 hp hD (by linarith)
    linarith
  have G6 : 0 < (if 6 < m then F 6 else 0) → 0 ≤ y ∧ 0 ≤ z ∧ 0 ≤ w4 ∧ 0 ≤ w5 ∧ 0 ≤ w6 ∧
      (if 6 < m then F 6 else 0) ≤
        15/100 * (4650/10000 + (870/1000) - 3525/1000 * (x + y + z + w4 + w5)) ∧
      (if 6 < m then F 6 else 0) ≤ 31/100 * w6 := by
    intro p
    obtain ⟨h, hp, e⟩ := of_ite_pos p
    rw [e]
    have n2 : 0 ≤ t 2 - t 1 - 8112/10000 := nn' 1 (by omega)
    have n3 : 0 ≤ t 3 - t 2 - 8112/10000 := nn' 2 (by omega)
    have n4 : 0 ≤ t 4 - t 3 - 8112/10000 := nn' 3 (by omega)
    have n5 : 0 ≤ t 5 - t 4 - 8112/10000 := nn' 4 (by omega)
    have n6 : 0 ≤ t 6 - t 5 - 8112/10000 := nn' 5 (by omega)
    obtain ⟨hD, hN, h31⟩ := rawj D 6 (by norm_num) (by norm_num) h hp w6
      (x + y + z + w4 + w5) (by rw [e65, hw6]; ring)
      (by rw [e65, hw5, hw4, ht3]; push_cast; ring)
    push_cast at hD hN
    refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, ?_, h31⟩
    have := tab15 hp hD (by linarith)
    linarith
  have G7 : 0 < (if 7 < m then F 7 else 0) → 0 ≤ y ∧ 0 ≤ z ∧ 0 ≤ w4 ∧ 0 ≤ w5 ∧ 0 ≤ w6 ∧
      0 ≤ w7 ∧
      (if 7 < m then F 7 else 0) ≤
        15/100 * (1308/10000 + (870/1000) - 3525/1000 * (x + y + z + w4 + w5 + w6)) ∧
      (if 7 < m then F 7 else 0) ≤ 31/100 * w7 := by
    intro p
    obtain ⟨h, hp, e⟩ := of_ite_pos p
    rw [e]
    have n2 : 0 ≤ t 2 - t 1 - 8112/10000 := nn' 1 (by omega)
    have n3 : 0 ≤ t 3 - t 2 - 8112/10000 := nn' 2 (by omega)
    have n4 : 0 ≤ t 4 - t 3 - 8112/10000 := nn' 3 (by omega)
    have n5 : 0 ≤ t 5 - t 4 - 8112/10000 := nn' 4 (by omega)
    have n6 : 0 ≤ t 6 - t 5 - 8112/10000 := nn' 5 (by omega)
    have n7 : 0 ≤ t 7 - t 6 - 8112/10000 := nn' 6 (by omega)
    obtain ⟨hD, hN, h31⟩ := rawj D 7 (by norm_num) le_rfl h hp w7 (x + y + z + w4 + w5 + w6)
      (by rw [e76, hw7]; ring) (by rw [e76, hw6, hw5, hw4, ht3]; push_cast; ring)
    push_cast at hD hN
    refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith, ?_,
      h31⟩
    have := tab15 hp hD (by linarith)
    linarith
  have G8 : 0 < (if 8 < m then F 8 else 0) → 0 ≤ y ∧ 0 ≤ z ∧ 0 ≤ w4 ∧ 0 ≤ w5 ∧ 0 ≤ w6 ∧
      0 ≤ w7 ∧
      (if 8 < m then F 8 else 0) ≤
        -2034/10000 + (870/1000) - 3525/1000 * (x + y + z + w4 + w5 + w6 + w7) ∧
      0 < -2034/10000 + (870/1000) - 3525/1000 * (x + y + z + w4 + w5 + w6 + w7) ∧
      -2034/10000 + (870/1000) - 3525/1000 * (x + y + z + w4 + w5 + w6 + w7) ≤ 121/1000 := by
    intro p
    obtain ⟨h, hp, e⟩ := of_ite_pos p
    rw [e]
    have n2 : 0 ≤ t 2 - t 1 - 8112/10000 := nn' 1 (by omega)
    have n3 : 0 ≤ t 3 - t 2 - 8112/10000 := nn' 2 (by omega)
    have n4 : 0 ≤ t 4 - t 3 - 8112/10000 := nn' 3 (by omega)
    have n5 : 0 ≤ t 5 - t 4 - 8112/10000 := nn' 4 (by omega)
    have n6 : 0 ≤ t 6 - t 5 - 8112/10000 := nn' 5 (by omega)
    have n7 : 0 ≤ t 7 - t 6 - 8112/10000 := nn' 6 (by omega)
    obtain ⟨a, b, c⟩ := raw8 D h hp (x + y + z + w4 + w5 + w6 + w7)
      (by rw [hw7, hw6, hw5, hw4, ht3]; ring)
    exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith,
      by linarith, by linarith, by linarith⟩
  have hF0' : F 0 - S ≤ 281/1000 * (2 + Δ) + 22/1000 + 2 * ξ := by
    rw [hF0e]
    have e : Γ 0 - lam 0 * (296/1000 - 296/1000) = Γ 0 := by ring
    rw [e]
    exact hF0
  have hM : Δ - 281/1000 * (Δ - 555/1000) - 2 * ξ ≤
      (((296/1000 - 296/1000) + F 0 - 1 + (if 1 < m then F 1 else 0) - S
          - 281/1000 * (Δ - 555/1000) - 2 * ξ))
      + (if 2 < m then F 2 else 0) + (if 3 < m then F 3 else 0) + (if 4 < m then F 4 else 0)
      + (if 5 < m then F 5 else 0) + (if 6 < m then F 6 else 0)
      + (if 7 < m then F 7 else 0) + (if 8 < m then F 8 else 0) := by
    rw [hsumF] at h7
    linarith
  have hB : (296/1000 - 296/1000) + F 0 - 1 + (if 1 < m then F 1 else 0) - S
      - 281/1000 * (Δ - 555/1000) - 2 * ξ ≤ 971/10000 + 46/100 * x := by
    linarith
  have L2 : 0 < (if 2 < m then F 2 else 0) → 0 ≤ y ∧
      (if 2 < m then F 2 else 0) ≤ 385/1000 - 450/1000 * x ∧
      (if 2 < m then F 2 else 0) ≤ 150/1000 + 519/1000 * y := by
    intro p
    obtain ⟨hy0, hxy, hB2, hA2⟩ := G2 p
    refine ⟨hy0, ?_, ?_⟩
    · exact div_le_of (by linarith) hA2
        (by nlinarith only [sq_nonneg (x - 4158/10000), hx16, hx1])
    · exact div_le_of (by linarith) hB2
        (by nlinarith only [sq_nonneg (y - 10/100), hx16, hy0])
  have L3 : 0 < (if 3 < m then F 3 else 0) → 0 ≤ y ∧ 0 ≤ z ∧
      (if 3 < m then F 3 else 0) ≤ 12/1000 + 516/1000 * z ∧
      (if 3 < m then F 3 else 0) ≤ 239/1000 := by
    intro p
    obtain ⟨hy0, hz0, hxy, hz3, hc3⟩ := G3 p
    refine ⟨hy0, hz0, ?_, ?_⟩
    · exact div_le_of (by linarith) hz3
        (by nlinarith only [sq_nonneg (z - 235/1000), hz0, hx16, hy0])
    · exact div_le_of (by linarith) hc3 (by linarith)
  have L23 : 0 < (if 2 < m then F 2 else 0) → 0 < (if 3 < m then F 3 else 0) →
      ((296/1000 - 296/1000) + F 0 - 1 + (if 1 < m then F 1 else 0) - S
          - 281/1000 * (Δ - 555/1000) - 2 * ξ) + (if 2 < m then F 2 else 0)
        + (if 3 < m then F 3 else 0) < 555/1000 := by
    intro p2 p3
    obtain ⟨hy0, hxy, hB2, _⟩ := G2 p2
    obtain ⟨_, _, _, _, hc3⟩ := G3 p3
    have key : (971/10000 + 46/100 * x) + (if 2 < m then F 2 else 0)
        + (if 3 < m then F 3 else 0) < 555/1000 := by
      refine comb23 (x := x) (y := y) (ω := 296/1000) (t := 3003981/1000000)
        (r := 2039655/1000000) (b0 := 112648/100000) (L := 779/1000 + 360/1000 * x) hy0
        (by linarith) hB2 (by linarith) (by norm_num) (by linarith) (by norm_num) ?_ ?_
      · nlinarith only [mul_nonneg (by linarith : (0:ℝ) ≤ x - 155/1000)
          (by linarith : (0:ℝ) ≤ 4158/10000 - x), hx16, hx1]
      · nlinarith only [sq_nonneg (x - 155/1000), hx16, hx1]
    linarith
  have T := tail (K := 870/1000) (y := y) (z := z) (E := x + y + z) (w4 := w4) (w5 := w5)
    (w6 := w6) (w7 := w7) (G4 := if 4 < m then F 4 else 0) (G5 := if 5 < m then F 5 else 0)
    (G6 := if 6 < m then F 6 else 0) (G7 := if 7 < m then F 7 else 0)
    (G8 := if 8 < m then F 8 else 0) G4 G5 G6 G7 G8
  have := final_l hM hB hx16 hx1 L2 L3 L23 T
  linarith

end OneThird
