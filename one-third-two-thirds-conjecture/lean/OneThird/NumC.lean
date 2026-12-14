import Mathlib

/-!
# Numerical lemmas for the displacement bounds (§2 of the proof, Section 4 of the paper)

`q = 383/1250`, `C_k(ℓ) = qℓ - 1 + q + kq/ℓ - k + qℓ(1+1/ℓ)^k`,
`H_k(ℓ) = C_k(ℓ) - qℓ + (k-1)q/ℓ²`.
-/

namespace OneThird

noncomputable def Ck (k : ℕ) (ℓ : ℝ) : ℝ :=
  383/1250 * ℓ - 1 + 383/1250 + k * (383/1250) / ℓ - k + 383/1250 * ℓ * (1 + 1/ℓ) ^ k

noncomputable def Hk (k : ℕ) (ℓ : ℝ) : ℝ :=
  Ck k ℓ - 383/1250 * ℓ + (k - 1) * (383/1250) / ℓ ^ 2
/-! ### `C_k` and `H_k` multiplied out -/

lemma Ck_mul (k : ℕ) {ℓ : ℝ} (hℓ : 0 < ℓ) :
    ℓ ^ (k + 1) * Ck (k + 2) ℓ =
      383/1250 * ℓ ^ (k + 2) + (383/1250 - 1 - ((k:ℝ) + 2)) * ℓ ^ (k + 1)
        + ((k:ℝ) + 2) * (383/1250) * ℓ ^ k + 383/1250 * (ℓ + 1) ^ (k + 2) := by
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
  calc _ = 383/1250 * ℓ ^ (k + 2) + (383/1250 - 1 - ((k:ℝ) + 2)) * ℓ ^ (k + 1)
        + ((k:ℝ) + 2) * (383/1250) * (ℓ ^ (k + 1) * (1 / ℓ))
        + 383/1250 * (ℓ ^ (k + 1) * (ℓ * (1 + 1 / ℓ) ^ (k + 2))) := by ring
    _ = _ := by rw [h2, h3]

lemma Ck_le_of (k : ℕ) {ℓ B : ℝ} (hℓ : 0 < ℓ)
    (h : 383/1250 * ℓ ^ (k + 2) + (383/1250 - 1 - ((k:ℝ) + 2)) * ℓ ^ (k + 1)
        + ((k:ℝ) + 2) * (383/1250) * ℓ ^ k + 383/1250 * (ℓ + 1) ^ (k + 2) ≤ B * ℓ ^ (k + 1)) :
    Ck (k + 2) ℓ ≤ B := by
  rw [← Ck_mul k hℓ, mul_comm B] at h
  exact le_of_mul_le_mul_left h (pow_pos hℓ _)

lemma Ck_mul3 (n : ℕ) {ℓ : ℝ} (hℓ : 0 < ℓ) :
    ℓ ^ (n + 2) * Ck (n + 3) ℓ =
      383/1250 * ℓ ^ (n + 3) + (383/1250 - 1 - ((n:ℝ) + 3)) * ℓ ^ (n + 2)
        + ((n:ℝ) + 3) * (383/1250) * ℓ ^ (n + 1) + 383/1250 * (ℓ + 1) ^ (n + 3) := by
  have h := Ck_mul (n + 1) hℓ
  have e1 : n + 1 + 1 = n + 2 := rfl
  have e2 : n + 1 + 2 = n + 3 := rfl
  rw [e1, e2] at h
  rw [h]
  push_cast
  ring

lemma Hk_mul3 (n : ℕ) {ℓ : ℝ} (hℓ : 0 < ℓ) :
    ℓ ^ (n + 2) * Hk (n + 3) ℓ = ℓ ^ (n + 2) * Ck (n + 3) ℓ - 383/1250 * ℓ ^ (n + 3)
      + ((n:ℝ) + 2) * (383/1250) * ℓ ^ n := by
  have h : ℓ ^ (n + 2) * (1 / ℓ ^ 2) = ℓ ^ n := by
    rw [pow_add, mul_assoc, mul_one_div_cancel (pow_ne_zero 2 hℓ.ne'), mul_one]
  unfold Hk
  push_cast
  calc _ = ℓ ^ (n + 2) * Ck (n + 3) ℓ - 383/1250 * ℓ ^ (n + 3)
        + ((n:ℝ) + 2) * (383/1250) * (ℓ ^ (n + 2) * (1 / ℓ ^ 2)) := by ring
    _ = _ := by rw [h]

lemma CH_le_of (n : ℕ) {ℓ γ B : ℝ} (hℓ : 0 < ℓ)
    (h : (1 + γ) * (383/1250 * ℓ ^ (n + 3) + (383/1250 - 1 - ((n:ℝ) + 3)) * ℓ ^ (n + 2)
        + ((n:ℝ) + 3) * (383/1250) * ℓ ^ (n + 1) + 383/1250 * (ℓ + 1) ^ (n + 3))
        + γ * (-(383/1250) * ℓ ^ (n + 3) + ((n:ℝ) + 2) * (383/1250) * ℓ ^ n)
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


/-! ### The table of Section 2.1 (each function is convex; the bounds are certified on the
interval by `ℓ^i (ℓ-a)(b-ℓ) ≥ 0` and `ℓ^{k-1}(ℓ-a), ℓ^{k-1}(b-ℓ) ≥ 0`) -/

lemma C2_le {ℓ : ℝ} (h1 : 1 ≤ ℓ) (h2 : ℓ ≤ 16/10) : Ck 2 ℓ ≤ -525/1000 := by
  have hℓ : 0 < ℓ := by linarith
  have p0 := hℓ.le
  have ha : 0 ≤ ℓ - 1 := by linarith
  have hb : 0 ≤ 16/10 - ℓ := by linarith
  have hab := mul_nonneg ha hb
  refine Ck_le_of 0 hℓ ?_
  norm_num
  linarith [mul_nonneg p0 ha, mul_nonneg p0 hb]

lemma C3_le {ℓ : ℝ} (h1 : 16/10 ≤ ℓ) (h2 : ℓ ≤ 21/10) : Ck 3 ℓ ≤ -525/1000 := by
  have hℓ : 0 < ℓ := by linarith
  have p0 := hℓ.le
  have ha : 0 ≤ ℓ - 16/10 := by linarith
  have hb : 0 ≤ 21/10 - ℓ := by linarith
  have hab := mul_nonneg ha hb
  refine Ck_le_of 1 hℓ ?_
  norm_num
  linarith [mul_nonneg (pow_nonneg p0 2) ha, mul_nonneg (pow_nonneg p0 2) hb,
    mul_nonneg p0 hab]

lemma CH3a {ℓ : ℝ} (h1 : 21/10 ≤ ℓ) (h2 : ℓ ≤ 247/100) :
    Ck 3 ℓ + 34/100 * Hk 3 ℓ ≤ -806/1000 := by
  have hℓ : 0 < ℓ := by linarith
  have p0 := hℓ.le
  have ha : 0 ≤ ℓ - 21/10 := by linarith
  have hb : 0 ≤ 247/100 - ℓ := by linarith
  have hab := mul_nonneg ha hb
  refine CH_le_of 0 hℓ ?_
  norm_num
  linarith [mul_nonneg (pow_nonneg p0 2) ha,
    mul_nonneg (pow_nonneg p0 2) hb,
    mul_nonneg p0 hab]

lemma CH3b {ℓ : ℝ} (h1 : 21/10 ≤ ℓ) (h2 : ℓ ≤ 247/100) :
    Ck 3 ℓ + 1 * Hk 3 ℓ ≤ -1588/1000 := by
  have hℓ : 0 < ℓ := by linarith
  have p0 := hℓ.le
  have ha : 0 ≤ ℓ - 21/10 := by linarith
  have hb : 0 ≤ 247/100 - ℓ := by linarith
  have hab := mul_nonneg ha hb
  refine CH_le_of 0 hℓ ?_
  norm_num
  linarith [mul_nonneg (pow_nonneg p0 2) ha,
    mul_nonneg (pow_nonneg p0 2) hb,
    mul_nonneg p0 hab]

lemma CH4a {ℓ : ℝ} (h1 : 247/100 ≤ ℓ) (h2 : ℓ ≤ 335/100) :
    Ck 4 ℓ + 34/100 * Hk 4 ℓ ≤ -806/1000 := by
  have hℓ : 0 < ℓ := by linarith
  have p0 := hℓ.le
  have ha : 0 ≤ ℓ - 247/100 := by linarith
  have hb : 0 ≤ 335/100 - ℓ := by linarith
  have hab := mul_nonneg ha hb
  refine CH_le_of 1 hℓ ?_
  norm_num
  linarith [mul_nonneg (pow_nonneg p0 3) ha,
    mul_nonneg (pow_nonneg p0 3) hb,
    mul_nonneg p0 hab,
    mul_nonneg (pow_nonneg p0 2) hab]

lemma CH4b {ℓ : ℝ} (h1 : 247/100 ≤ ℓ) (h2 : ℓ ≤ 335/100) :
    Ck 4 ℓ + 1 * Hk 4 ℓ ≤ -1588/1000 := by
  have hℓ : 0 < ℓ := by linarith
  have p0 := hℓ.le
  have ha : 0 ≤ ℓ - 247/100 := by linarith
  have hb : 0 ≤ 335/100 - ℓ := by linarith
  have hab := mul_nonneg ha hb
  refine CH_le_of 1 hℓ ?_
  norm_num
  linarith [mul_nonneg (pow_nonneg p0 3) ha,
    mul_nonneg (pow_nonneg p0 3) hb,
    mul_nonneg p0 hab,
    mul_nonneg (pow_nonneg p0 2) hab]

lemma CH5 {ℓ : ℝ} (h1 : 335/100 ≤ ℓ) (h2 : ℓ ≤ 415/100) :
    Ck 5 ℓ + 34/100 * Hk 5 ℓ ≤ -806/1000 := by
  have hℓ : 0 < ℓ := by linarith
  have p0 := hℓ.le
  have ha : 0 ≤ ℓ - 335/100 := by linarith
  have hb : 0 ≤ 415/100 - ℓ := by linarith
  have hab := mul_nonneg ha hb
  refine CH_le_of 2 hℓ ?_
  norm_num
  linarith [mul_nonneg (pow_nonneg p0 4) ha,
    mul_nonneg (pow_nonneg p0 4) hb,
    mul_nonneg p0 hab,
    mul_nonneg (pow_nonneg p0 2) hab,
    mul_nonneg (pow_nonneg p0 3) hab]

lemma CH6 {ℓ : ℝ} (h1 : 415/100 ≤ ℓ) (h2 : ℓ ≤ 487/100) :
    Ck 6 ℓ + 34/100 * Hk 6 ℓ ≤ -806/1000 := by
  have hℓ : 0 < ℓ := by linarith
  have p0 := hℓ.le
  have ha : 0 ≤ ℓ - 415/100 := by linarith
  have hb : 0 ≤ 487/100 - ℓ := by linarith
  have hab := mul_nonneg ha hb
  refine CH_le_of 3 hℓ ?_
  norm_num
  linarith [mul_nonneg (pow_nonneg p0 5) ha,
    mul_nonneg (pow_nonneg p0 5) hb,
    mul_nonneg p0 hab,
    mul_nonneg (pow_nonneg p0 2) hab,
    mul_nonneg (pow_nonneg p0 3) hab,
    mul_nonneg (pow_nonneg p0 4) hab]

lemma CH7a {ℓ : ℝ} (h1 : 487/100 ≤ ℓ) (h2 : ℓ ≤ 536/100) :
    Ck 7 ℓ + 34/100 * Hk 7 ℓ ≤ -806/1000 := by
  have hℓ : 0 < ℓ := by linarith
  have p0 := hℓ.le
  have ha : 0 ≤ ℓ - 487/100 := by linarith
  have hb : 0 ≤ 536/100 - ℓ := by linarith
  have hab := mul_nonneg ha hb
  refine CH_le_of 4 hℓ ?_
  norm_num
  linarith [mul_nonneg (pow_nonneg p0 6) ha,
    mul_nonneg (pow_nonneg p0 6) hb,
    mul_nonneg p0 hab,
    mul_nonneg (pow_nonneg p0 2) hab,
    mul_nonneg (pow_nonneg p0 3) hab,
    mul_nonneg (pow_nonneg p0 4) hab,
    mul_nonneg (pow_nonneg p0 5) hab]

lemma CH7 {ℓ : ℝ} (h1 : 487/100 ≤ ℓ) (h2 : ℓ ≤ 575/100) :
    Ck 7 ℓ + 1/2 * Hk 7 ℓ ≤ -937/1000 := by
  have hℓ : 0 < ℓ := by linarith
  have p0 := hℓ.le
  have ha : 0 ≤ ℓ - 487/100 := by linarith
  have hb : 0 ≤ 575/100 - ℓ := by linarith
  have hab := mul_nonneg ha hb
  refine CH_le_of 4 hℓ ?_
  norm_num
  linarith [mul_nonneg (pow_nonneg p0 6) ha,
    mul_nonneg (pow_nonneg p0 6) hb,
    mul_nonneg p0 hab,
    mul_nonneg (pow_nonneg p0 2) hab,
    mul_nonneg (pow_nonneg p0 3) hab,
    mul_nonneg (pow_nonneg p0 4) hab,
    mul_nonneg (pow_nonneg p0 5) hab]

lemma CH8 {ℓ : ℝ} (h1 : 575/100 ≤ ℓ) (h2 : ℓ ≤ 66/10) :
    Ck 8 ℓ + 1/2 * Hk 8 ℓ ≤ -937/1000 := by
  have hℓ : 0 < ℓ := by linarith
  have p0 := hℓ.le
  have ha : 0 ≤ ℓ - 575/100 := by linarith
  have hb : 0 ≤ 66/10 - ℓ := by linarith
  have hab := mul_nonneg ha hb
  refine CH_le_of 5 hℓ ?_
  norm_num
  linarith [mul_nonneg (pow_nonneg p0 7) ha,
    mul_nonneg (pow_nonneg p0 7) hb,
    mul_nonneg p0 hab,
    mul_nonneg (pow_nonneg p0 2) hab,
    mul_nonneg (pow_nonneg p0 3) hab,
    mul_nonneg (pow_nonneg p0 4) hab,
    mul_nonneg (pow_nonneg p0 5) hab,
    mul_nonneg (pow_nonneg p0 6) hab]

lemma CH9 {ℓ : ℝ} (h1 : 66/10 ≤ ℓ) (h2 : ℓ ≤ 736/100) :
    Ck 9 ℓ + 1/2 * Hk 9 ℓ ≤ -937/1000 := by
  have hℓ : 0 < ℓ := by linarith
  have p0 := hℓ.le
  have ha : 0 ≤ ℓ - 66/10 := by linarith
  have hb : 0 ≤ 736/100 - ℓ := by linarith
  have hab := mul_nonneg ha hb
  refine CH_le_of 6 hℓ ?_
  norm_num
  linarith [mul_nonneg (pow_nonneg p0 8) ha,
    mul_nonneg (pow_nonneg p0 8) hb,
    mul_nonneg p0 hab,
    mul_nonneg (pow_nonneg p0 2) hab,
    mul_nonneg (pow_nonneg p0 3) hab,
    mul_nonneg (pow_nonneg p0 4) hab,
    mul_nonneg (pow_nonneg p0 5) hab,
    mul_nonneg (pow_nonneg p0 6) hab,
    mul_nonneg (pow_nonneg p0 7) hab]

lemma CH10 {ℓ : ℝ} (h1 : 736/100 ≤ ℓ) (h2 : ℓ ≤ 81/10) :
    Ck 10 ℓ + 1/2 * Hk 10 ℓ ≤ -937/1000 := by
  have hℓ : 0 < ℓ := by linarith
  have p0 := hℓ.le
  have ha : 0 ≤ ℓ - 736/100 := by linarith
  have hb : 0 ≤ 81/10 - ℓ := by linarith
  have hab := mul_nonneg ha hb
  refine CH_le_of 7 hℓ ?_
  norm_num
  linarith [mul_nonneg (pow_nonneg p0 9) ha,
    mul_nonneg (pow_nonneg p0 9) hb,
    mul_nonneg p0 hab,
    mul_nonneg (pow_nonneg p0 2) hab,
    mul_nonneg (pow_nonneg p0 3) hab,
    mul_nonneg (pow_nonneg p0 4) hab,
    mul_nonneg (pow_nonneg p0 5) hab,
    mul_nonneg (pow_nonneg p0 6) hab,
    mul_nonneg (pow_nonneg p0 7) hab,
    mul_nonneg (pow_nonneg p0 8) hab]

lemma CH11 {ℓ : ℝ} (h1 : 81/10 ≤ ℓ) (h2 : ℓ ≤ 943/100) :
    Ck 11 ℓ + 1/2 * Hk 11 ℓ ≤ -937/1000 := by
  have hℓ : 0 < ℓ := by linarith
  have p0 := hℓ.le
  have ha : 0 ≤ ℓ - 81/10 := by linarith
  have hb : 0 ≤ 943/100 - ℓ := by linarith
  have hab := mul_nonneg ha hb
  refine CH_le_of 8 hℓ ?_
  norm_num
  linarith [mul_nonneg (pow_nonneg p0 10) ha,
    mul_nonneg (pow_nonneg p0 10) hb,
    mul_nonneg p0 hab,
    mul_nonneg (pow_nonneg p0 2) hab,
    mul_nonneg (pow_nonneg p0 3) hab,
    mul_nonneg (pow_nonneg p0 4) hab,
    mul_nonneg (pow_nonneg p0 5) hab,
    mul_nonneg (pow_nonneg p0 6) hab,
    mul_nonneg (pow_nonneg p0 7) hab,
    mul_nonneg (pow_nonneg p0 8) hab,
    mul_nonneg (pow_nonneg p0 9) hab]


/-- Section 2.1: from (9), (9') and (3), `qℓ - EB ≤ .29 + g e_j` with `g = 1.5`, and `g = 1.34`
when `d ≤ 1.4544`; and `≤ d - .525` if `ℓ ≤ 2.1`, `≤ 2d - 1.588` if `2.1 ≤ ℓ ≤ 3.35`.  Here
`P0 = Pr(B > 0)`, `P1 = Pr(B > 1)` and `br = qℓ - E B`. -/
theorem bracket_bound {ℓ d br P0 P1 : ℝ} (hℓ : 1 ≤ ℓ) (hd : 48/100 + 182/1000 * ℓ ≤ d)
    (hd0 : 8148/10000 ≤ d) (hd2 : d ≤ 21952/10000) (hP1 : 0 ≤ P1)
    (hbr : br ≤ 383/1250 * ℓ - P0 - P1)
    (h9 : ∀ k : ℕ, 383/1250 * ℓ - P0 ≤ d + Ck k ℓ)
    (h9' : ∀ k : ℕ, 1 ≤ k → -P1 ≤ d + Hk k ℓ) :
    br ≤ 29/100 + 15/10 * (d - 8148/10000) ∧
    (d ≤ 14544/10000 → br ≤ 29/100 + 134/100 * (d - 8148/10000)) ∧
    (ℓ ≤ 21/10 → br ≤ d - 525/1000) ∧
    (21/10 ≤ ℓ → ℓ ≤ 335/100 → br ≤ 2 * d - 1588/1000) := by
  have hℓ2 : ℓ ≤ 943/100 := by linarith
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
  have h134 : ℓ ≤ 536/100 → br ≤ 29/100 + 134/100 * (d - 8148/10000) := by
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
      have := CH5 h4.le h5; linarith
    rcases le_or_gt ℓ (487/100) with h6 | h6
    · have := hγ 6 (by norm_num) (34/100) (by norm_num) (by norm_num)
      have := CH6 h5.le h6; linarith
    · have := hγ 7 (by norm_num) (34/100) (by norm_num) (by norm_num)
      have := CH7a h6.le hl; linarith
  refine ⟨?_, fun h => h134 (by linarith), ?_, ?_⟩
  · rcases le_or_gt ℓ (536/100) with h | h
    · have := h134 h; linarith
    rcases le_or_gt ℓ (575/100) with h7 | h7
    · have := hγ 7 (by norm_num) (1/2) (by norm_num) (by norm_num)
      have := CH7 (by linarith) h7; linarith
    rcases le_or_gt ℓ (66/10) with h8 | h8
    · have := hγ 8 (by norm_num) (1/2) (by norm_num) (by norm_num)
      have := CH8 h7.le h8; linarith
    rcases le_or_gt ℓ (736/100) with h9 | h9
    · have := hγ 9 (by norm_num) (1/2) (by norm_num) (by norm_num)
      have := CH9 h8.le h9; linarith
    rcases le_or_gt ℓ (81/10) with h10 | h10
    · have := hγ 10 (by norm_num) (1/2) (by norm_num) (by norm_num)
      have := CH10 h9.le h10; linarith
    · have := hγ 11 (by norm_num) (1/2) (by norm_num) (by norm_num)
      have := CH11 h10.le hℓ2; linarith
  · intro hl
    rcases le_or_gt ℓ (16/10) with h1 | h1
    · have := h0 2; have := C2_le hℓ h1; linarith
    · have := h0 3; have := C3_le h1.le hl; linarith
  · intro hl1 hl2
    rcases le_or_gt ℓ (247/100) with h3 | h3
    · have := hγ 3 (by norm_num) 1 (by norm_num) (by norm_num)
      have := CH3b hl1 h3; linarith
    · have := hγ 4 (by norm_num) 1 (by norm_num) (by norm_num)
      have := CH4b h3.le hl2; linarith

lemma div_le_of {F S N T : ℝ} (hS : 0 < S) (h : F * S ≤ N) (hT : N ≤ T * S) : F ≤ T :=
  le_of_mul_le_mul_right (h.trans hT) hS

/-- The pair `(m-1, m)` with `λ_1 > 0`: either `ℓ ≤ 2.1` and `F_1 ≤ p`, or `ℓ > 2.1` and
`F_1 ≤ q + λ_1 (x - .2484)`, where `d = d_1 = .8148 + x ≤ 1.084`. -/
lemma F1_pair {Γ1 lam1 x pp ℓ br P0 P1 : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 2692/10000)
    (hlam1 : 0 < lam1)
    (hℓ : 1 ≤ ℓ) (hdℓ : 48/100 + 182/1000 * ℓ ≤ 8148/10000 + x) (hpp1 : pp ≤ 383/1250)
    (hΓd : Γ1 - lam1 * (8148/10000 + x) ≤ pp + lam1 * br) (hP1 : 0 ≤ P1)
    (hbr : br ≤ 383/1250 * ℓ - P0 - P1)
    (h9 : ∀ k : ℕ, 383/1250 * ℓ - P0 ≤ (8148/10000 + x) + Ck k ℓ)
    (h9' : ∀ k : ℕ, 1 ≤ k → -P1 ≤ (8148/10000 + x) + Hk k ℓ) :
    (ℓ ≤ 21/10 ∧ Γ1 - lam1 * ((8148/10000 + x) + (29/100 + x)) ≤ pp) ∨
    (21/10 < ℓ ∧ Γ1 - lam1 * ((8148/10000 + x) + (29/100 + x)) ≤
      383/1250 + lam1 * (x - 2484/10000)) := by
  have hb := bracket_bound hℓ hdℓ (by linarith) (by linarith) hP1 hbr h9 h9'
  obtain ⟨_, _, hc, hd⟩ := hb
  rcases le_or_gt ℓ (21/10) with h | h
  · left
    refine ⟨h, ?_⟩
    have := hc h
    nlinarith [mul_le_mul_of_nonneg_left this hlam1.le]
  · right
    refine ⟨h, ?_⟩
    have := hd h.le (by linarith)
    nlinarith [mul_le_mul_of_nonneg_left this hlam1.le]

/-- `F_0 ≤ 1 - τ/u_0` with `u_0 ≤ (.4008+x)/.1671`: global chord bound. -/
lemma F0_chord {Γ lam u x : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1852/10000) (hu : 1 ≤ u)
    (hg : 414/1000 + 1671/10000 * u ≤ 8148/10000 + x) (hΓ1 : Γ ≤ 1) (hΓu : Γ ≤ lam * u) :
    Γ - lam * (29/100 + x) ≤ 8791/10000 - 787/10000 * x := by
  have hu0 : 0 < u := by linarith
  have h1 : u * (Γ - lam * (29/100 + x)) ≤ u - (29/100 + x) := by
    have e1 : (29/100 + x) * Γ ≤ (29/100 + x) * (lam * u) :=
      mul_le_mul_of_nonneg_left hΓu (by linarith)
    have e2 : Γ * (u - (29/100 + x)) ≤ 1 * (u - (29/100 + x)) :=
      mul_le_mul_of_nonneg_right hΓ1 (by linarith)
    nlinarith
  have h2 : u - (29/100 + x) ≤ u * (8791/10000 - 787/10000 * x) := by
    nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ 8148/10000 + x - 414/1000 - 1671/10000 * u)
      (by linarith : (0:ℝ) ≤ 1209/10000 + 787/10000 * x),
      mul_nonneg hx (by linarith : (0:ℝ) ≤ 1852/10000 - x)]
  exact le_of_mul_le_mul_left (h1.trans h2) hu0

/-- Global case: `B_* = τ + F_0 - 1 + F_1 ≤ .4595 + .96 x`. -/
lemma F01_global {Γ0 Γ1 lam0 lam1 u0 u1 x pp ℓ br P0 P1 : ℝ}
    (hx : 0 ≤ x) (hx1 : x ≤ 1852/10000) (hu0 : 1 ≤ u0)
    (hg0 : 414/1000 + 1671/10000 * u0 ≤ 8148/10000 + x)
    (hg1 : 414/1000 + 1671/10000 * u1 ≤ 8148/10000 + x)
    (hlam0 : 0 ≤ lam0) (hlam1 : 0 ≤ lam1)
    (hΓ0 : Γ0 ≤ 1) (hΓ0u : Γ0 ≤ lam0 * u0) (hΓ1u : Γ1 ≤ lam1 * u1)
    (hzero : lam1 = 0 → Γ1 = 0)
    (hpair : 0 < lam1 → 1 ≤ ℓ ∧ 48/100 + 182/1000 * ℓ ≤ 8148/10000 + x ∧
      0 ≤ pp ∧ pp ≤ 383/1250 ∧
      Γ1 - lam1 * (8148/10000 + x) ≤ pp + lam1 * br ∧ 0 ≤ P1 ∧ br ≤ 383/1250 * ℓ - P0 - P1 ∧
      (∀ k : ℕ, 383/1250 * ℓ - P0 ≤ (8148/10000 + x) + Ck k ℓ) ∧
      (∀ k : ℕ, 1 ≤ k → -P1 ≤ (8148/10000 + x) + Hk k ℓ))
    (hrev : 0 < lam1 → Γ0 ≤ 1 - pp + lam0 * (pp * ℓ)) :
    (29/100 + x) + (Γ0 - lam0 * (29/100 + x)) - 1 +
      (Γ1 - lam1 * ((8148/10000 + x) + (29/100 + x))) ≤ 4595/10000 + 96/100 * x := by
  have hF0 := F0_chord hx hx1 hu0 hg0 hΓ0 hΓ0u
  have hF0le : Γ0 - lam0 * (29/100 + x) ≤ 1 := by
    nlinarith [mul_nonneg hlam0 (by linarith : (0:ℝ) ≤ 29/100 + x)]
  rcases hlam1.eq_or_lt with h | h
  · rw [← h, hzero h.symm]
    linarith
  · obtain ⟨hℓ, hdℓ, hpp0, hpp1, hΓd, hP1, hbr, h9, h9'⟩ := hpair h
    have hrev' := hrev h
    rcases F1_pair hx (by linarith) h hℓ hdℓ hpp1 hΓd hP1 hbr h9 h9' with
      ⟨hℓ21, hF1⟩ | ⟨hℓ21, hF1⟩
    · rcases le_or_gt (pp * ℓ) (29/100 + x) with hpl | hpl
      · have : Γ0 - lam0 * (29/100 + x) ≤ 1 - pp := by
          nlinarith [mul_le_mul_of_nonneg_left hpl hlam0]
        linarith
      · have hpp : 0 < pp := by
          rcases hpp0.eq_or_lt with h0 | h0
          · rw [← h0] at hpl; linarith
          · exact h0
        set A : ℝ := 1 - (Γ0 - lam0 * (29/100 + x)) with hA
        have e1 : lam0 * (29/100 + x) ≤ A := by rw [hA]; linarith
        have e2 : pp - lam0 * (pp * ℓ - (29/100 + x)) ≤ A := by rw [hA]; nlinarith
        have f1 := mul_le_mul_of_nonneg_right e1 (sub_pos.2 hpl).le
        have f2 := mul_le_mul_of_nonneg_right e2 (by linarith : (0:ℝ) ≤ 29/100 + x)
        have f3 : pp * (29/100 + x) ≤ pp * (A * ℓ) := by nlinarith
        have f4 : 29/100 + x ≤ A * ℓ := le_of_mul_le_mul_left f3 hpp
        have hA0 : 0 ≤ A := by rw [hA]; linarith
        have f5 : 29/100 + x ≤ A * (21/10) := by
          nlinarith [mul_le_mul_of_nonneg_left hℓ21 hA0]
        have hA' : Γ0 - lam0 * (29/100 + x) = 1 - A := by rw [hA]; ring
        rw [hA']
        linarith
    · have hu1 : u1 - (8148/10000 + x) - (29/100 + x) ≤ 204/100 := by linarith
      have hF1u : Γ1 - lam1 * ((8148/10000 + x) + (29/100 + x)) ≤ 204/100 * lam1 := by
        nlinarith [mul_le_mul_of_nonneg_left hu1 hlam1, hΓ1u]
      set F1 : ℝ := Γ1 - lam1 * ((8148/10000 + x) + (29/100 + x)) with hF1d
      have hS : 0 < 22884/10000 - x := by linarith
      have key : F1 * (22884/10000 - x) ≤ 204/100 * (383/1250) := by
        have h3 : 204/100 * F1 ≤ 204/100 * (383/1250) - F1 * (2484/10000 - x) := by
          have := mul_le_mul_of_nonneg_left hF1u (by linarith : (0:ℝ) ≤ 2484/10000 - x)
          nlinarith
        linarith
      have hF1c : F1 ≤ 2732/10000 + 13/100 * x :=
        div_le_of hS key (by nlinarith [mul_nonneg hx (by linarith : (0:ℝ) ≤ 1852/10000 - x)])
      linarith

/-- Local case: `F_1 ≤ q + .0104`. -/
lemma F1_local {Γ1 lam1 x pp ℓ br P0 P1 : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 2692/10000)
    (hΓ1 : Γ1 ≤ 1) (hlam1 : 0 ≤ lam1)
    (hzero : lam1 = 0 → Γ1 = 0)
    (hpair : 0 < lam1 → 1 ≤ ℓ ∧ 48/100 + 182/1000 * ℓ ≤ 8148/10000 + x ∧
      0 ≤ pp ∧ pp ≤ 383/1250 ∧
      Γ1 - lam1 * (8148/10000 + x) ≤ pp + lam1 * br ∧ 0 ≤ P1 ∧ br ≤ 383/1250 * ℓ - P0 - P1 ∧
      (∀ k : ℕ, 383/1250 * ℓ - P0 ≤ (8148/10000 + x) + Ck k ℓ) ∧
      (∀ k : ℕ, 1 ≤ k → -P1 ≤ (8148/10000 + x) + Hk k ℓ)) :
    Γ1 - lam1 * ((8148/10000 + x) + (29/100 + x)) ≤ 383/1250 + 104/10000 := by
  rcases hlam1.eq_or_lt with h | h
  · rw [← h, hzero h.symm]; norm_num
  · obtain ⟨hℓ, hdℓ, hpp0, hpp1, hΓd, hP1, hbr, h9, h9'⟩ := hpair h
    rcases F1_pair hx hx1 h hℓ hdℓ hpp1 hΓd hP1 hbr h9 h9' with
      ⟨_, hF1⟩ | ⟨_, hF1⟩
    · linarith
    · rcases le_or_gt lam1 (1/2) with hl | hl
      · rcases le_or_gt x (2484/10000) with hxx | hxx
        · nlinarith [mul_nonneg h.le (by linarith : (0:ℝ) ≤ 2484/10000 - x)]
        · nlinarith [mul_le_mul_of_nonneg_right hl (by linarith : (0:ℝ) ≤ x - 2484/10000)]
      · rcases le_or_gt x (2484/10000) with hxx | hxx
        · nlinarith [mul_nonneg h.le (by linarith : (0:ℝ) ≤ 2484/10000 - x)]
        · nlinarith [mul_le_mul_of_nonneg_right hl.le (by linarith : (0:ℝ) ≤ 1104800/1000000 + 2 * x)]

/-! ### The terms `F_j`, `j ≥ 2`: the two forms of (10) -/

/-- The two forms of (10), for `2 ≤ j ≤ 3` (so `g = 1.34`) and `F_j > 0`.
Here `tp = t_{j-1}`, `d = d_j`, `dn = d_{j+1}`, `E = E_{j-1}`, `e = e_j`; `t_j ≤ j + ε`. -/
lemma term_core134 {F lam Γ u br ℓ P0 P1 pp tp d dn x J E e ε T : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 84/1000) (hT : 24925/10000 * ε ≤ T)
    (hJ2 : 2 ≤ J) (hJ3 : J ≤ 3) (hx : 0 ≤ x)
    (hE : E = tp - 8148/10000 * (J - 1)) (he : e = d - 8148/10000)
    (htp : 8148/10000 * (J - 1) ≤ tp) (hd : 8148/10000 ≤ d) (_hdn : 8148/10000 ≤ dn)
    (htj : tp + d ≤ J + ε) (htj1 : tp + d + dn ≤ J + 1 + ε)
    (hlam : 0 ≤ lam) (hΓu : Γ ≤ lam * u)
    (hgR : 414/1000 + 1671/10000 * u ≤ d) (hgL : 414/1000 + 1671/10000 * u ≤ dn)
    (hpair : 0 < lam → 1 ≤ ℓ ∧ 48/100 + 182/1000 * ℓ ≤ d ∧ 0 ≤ pp ∧ pp ≤ 383/1250 ∧
      Γ - lam * d ≤ pp + lam * br ∧ 0 ≤ P1 ∧ br ≤ 383/1250 * ℓ - P0 - P1 ∧
      (∀ k : ℕ, 383/1250 * ℓ - P0 ≤ d + Ck k ℓ) ∧ (∀ k : ℕ, 1 ≤ k → -P1 ≤ d + Hk k ℓ))
    (hzero : lam = 0 → Γ = 0)
    (hF : F = Γ - lam * (tp + d + (29/100 + x))) (hFpos : 0 < F) :
    (0 < 25708/10000 - 3528/10000 * J + T - x - 3492/1000 * E ∧
      F * (1756/1000 + 213832/1000000 * J + (T - 134/100 * ε) - 1152/1000 * E) ≤
        383/1250 * (25708/10000 - 3528/10000 * J + T - x - 3492/1000 * E)) ∧
    (0 < 1294/1000 - 8148/10000 * (J - 1) + 4985/1000 * e - x - E ∧
      F * (1294/1000 + 3645/1000 * e) ≤
        383/1250 * (1294/1000 - 8148/10000 * (J - 1) + 4985/1000 * e - x - E)) := by
  have hlampos : 0 < lam := by
    rcases hlam.eq_or_lt with h | h
    · exfalso
      have hΓ0 := hzero h.symm
      rw [hF, hΓ0, ← h] at hFpos
      simp at hFpos
    · exact h
  obtain ⟨hℓ, hdℓ, hpp0, hpp1, hΓd, hP1, hbrP, h9, h9'⟩ := hpair hlampos
  have hbr' := (bracket_bound hℓ hdℓ hd (by linarith) hP1 hbrP h9 h9').2.1 (by linarith)
  have hlb := mul_le_mul_of_nonneg_left hbr' hlam
  have key : ∀ a b : ℝ, F ≤ lam * a → F ≤ 383/1250 - lam * b → 0 ≤ b →
      0 < a ∧ F * (a + b) ≤ 383/1250 * a := by
    intro a b h1 h2 hb
    have ha : 0 < a := by
      rcases le_or_gt a 0 with hcon | hcon
      · nlinarith [mul_le_mul_of_nonneg_left hcon hlam]
      · exact hcon
    exact ⟨ha, by nlinarith [mul_le_mul_of_nonneg_right h1 hb,
      mul_le_mul_of_nonneg_right h2 ha.le]⟩
  subst hE he
  constructor
  · have h1 : u - d - tp - (29/100 + x) ≤
        25708/10000 - 3528/10000 * J + T - x - 3492/1000 * (tp - 8148/10000 * (J - 1)) := by
      linarith
    have h1' := mul_le_mul_of_nonneg_left h1 hlam
    have hb1 : 566632/1000000 * J - 8148/10000 + x
          + 234/100 * (tp - 8148/10000 * (J - 1)) - 134/100 * ε ≤
        -134/100 * d + 1091832/1000000 + tp + x := by linarith
    have hb1' := mul_le_mul_of_nonneg_left hb1 hlam
    obtain ⟨ha, hab⟩ := key
      (25708/10000 - 3528/10000 * J + T - x - 3492/1000 * (tp - 8148/10000 * (J - 1)))
      (566632/1000000 * J - 8148/10000 + x + 234/100 * (tp - 8148/10000 * (J - 1))
        - 134/100 * ε)
      (by rw [hF]; linarith) (by rw [hF]; linarith) (by linarith)
    exact ⟨ha, by linarith⟩
  · have h2 : u - d - tp - (29/100 + x) ≤
        1294/1000 - 8148/10000 * (J - 1) + 4985/1000 * (d - 8148/10000) - x
          - (tp - 8148/10000 * (J - 1)) := by linarith
    have h2' := mul_le_mul_of_nonneg_left h2 hlam
    obtain ⟨ha, hab⟩ := key
      (1294/1000 - 8148/10000 * (J - 1) + 4985/1000 * (d - 8148/10000) - x
          - (tp - 8148/10000 * (J - 1)))
      (tp + x - 134/100 * (d - 8148/10000))
      (by rw [hF]; linarith) (by rw [hF]; linarith) (by linarith)
    exact ⟨ha, by linarith⟩

/-- The two forms of (10), for `4 ≤ j ≤ 7` (so `g = 1.5`) and `F_j > 0`. -/
lemma term_core15 {F lam Γ u br ℓ P0 P1 pp tp d dn x J E e ε T : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 84/1000) (hT : 24925/10000 * ε ≤ T)
    (hJ4 : 4 ≤ J) (hJ7 : J ≤ 7) (hx : 0 ≤ x)
    (hE : E = tp - 8148/10000 * (J - 1)) (he : e = d - 8148/10000)
    (htp : 8148/10000 * (J - 1) ≤ tp) (hd : 8148/10000 ≤ d) (_hdn : 8148/10000 ≤ dn)
    (htj : tp + d ≤ J + ε) (htj1 : tp + d + dn ≤ J + 1 + ε)
    (hlam : 0 ≤ lam) (hΓu : Γ ≤ lam * u)
    (hgR : 414/1000 + 1671/10000 * u ≤ d) (hgL : 414/1000 + 1671/10000 * u ≤ dn)
    (hpair : 0 < lam → 1 ≤ ℓ ∧ 48/100 + 182/1000 * ℓ ≤ d ∧ 0 ≤ pp ∧ pp ≤ 383/1250 ∧
      Γ - lam * d ≤ pp + lam * br ∧ 0 ≤ P1 ∧ br ≤ 383/1250 * ℓ - P0 - P1 ∧
      (∀ k : ℕ, 383/1250 * ℓ - P0 ≤ d + Ck k ℓ) ∧ (∀ k : ℕ, 1 ≤ k → -P1 ≤ d + Hk k ℓ))
    (hzero : lam = 0 → Γ = 0)
    (hF : F = Γ - lam * (tp + d + (29/100 + x))) (hFpos : 0 < F) :
    (0 < 25708/10000 - 3528/10000 * J + T - x - 3492/1000 * E ∧
      F * (1756/1000 + 1842/10000 * J + (T - 15/10 * ε) - 992/1000 * E) ≤
        383/1250 * (25708/10000 - 3528/10000 * J + T - x - 3492/1000 * E)) ∧
    (0 < 1294/1000 - 8148/10000 * (J - 1) + 4985/1000 * e - x - E ∧
      F * (1294/1000 + 3485/1000 * e) ≤
        383/1250 * (1294/1000 - 8148/10000 * (J - 1) + 4985/1000 * e - x - E)) := by
  have hlampos : 0 < lam := by
    rcases hlam.eq_or_lt with h | h
    · exfalso
      have hΓ0 := hzero h.symm
      rw [hF, hΓ0, ← h] at hFpos
      simp at hFpos
    · exact h
  obtain ⟨hℓ, hdℓ, hpp0, hpp1, hΓd, hP1, hbrP, h9, h9'⟩ := hpair hlampos
  have hbr' := (bracket_bound hℓ hdℓ hd (by linarith) hP1 hbrP h9 h9').1
  have hlb := mul_le_mul_of_nonneg_left hbr' hlam
  have key : ∀ a b : ℝ, F ≤ lam * a → F ≤ 383/1250 - lam * b → 0 ≤ b →
      0 < a ∧ F * (a + b) ≤ 383/1250 * a := by
    intro a b h1 h2 hb
    have ha : 0 < a := by
      rcases le_or_gt a 0 with hcon | hcon
      · nlinarith [mul_le_mul_of_nonneg_left hcon hlam]
      · exact hcon
    exact ⟨ha, by nlinarith [mul_le_mul_of_nonneg_right h1 hb,
      mul_le_mul_of_nonneg_right h2 ha.le]⟩
  subst hE he
  constructor
  · have h1 : u - d - tp - (29/100 + x) ≤
        25708/10000 - 3528/10000 * J + T - x - 3492/1000 * (tp - 8148/10000 * (J - 1)) := by
      linarith
    have h1' := mul_le_mul_of_nonneg_left h1 hlam
    have hb1 : 537/1000 * J - 8148/10000 + x
          + 25/10 * (tp - 8148/10000 * (J - 1)) - 15/10 * ε ≤
        -15/10 * d + 12222/10000 + tp + x := by linarith
    have hb1' := mul_le_mul_of_nonneg_left hb1 hlam
    obtain ⟨ha, hab⟩ := key
      (25708/10000 - 3528/10000 * J + T - x - 3492/1000 * (tp - 8148/10000 * (J - 1)))
      (537/1000 * J - 8148/10000 + x + 25/10 * (tp - 8148/10000 * (J - 1)) - 15/10 * ε)
      (by rw [hF]; linarith) (by rw [hF]; linarith) (by linarith)
    exact ⟨ha, by linarith⟩
  · have h2 : u - d - tp - (29/100 + x) ≤
        1294/1000 - 8148/10000 * (J - 1) + 4985/1000 * (d - 8148/10000) - x
          - (tp - 8148/10000 * (J - 1)) := by linarith
    have h2' := mul_le_mul_of_nonneg_left h2 hlam
    obtain ⟨ha, hab⟩ := key
      (1294/1000 - 8148/10000 * (J - 1) + 4985/1000 * (d - 8148/10000) - x
          - (tp - 8148/10000 * (J - 1)))
      (tp + x - 15/10 * (d - 8148/10000))
      (by rw [hF]; linarith) (by rw [hF]; linarith) (by linarith)
    exact ⟨ha, by linarith⟩

set_option maxHeartbeats 800000 in
/-- The sharper bound for `F_3`, keeping `v = min(e_3, e_4)`.
Here `tp = t_2`, `d = d_3`, `dn = d_4`, `E = E_2`. -/
lemma term_core3 {F lam Γ u br ℓ P0 P1 pp tp d dn x E ε T : ℝ}
    (_hε0 : 0 ≤ ε) (hε1 : ε ≤ 84/1000) (_hT : 24925/10000 * ε ≤ T) (hx : 0 ≤ x)
    (hE : E = tp - 16296/10000) (htp : 16296/10000 ≤ tp) (hd : 8148/10000 ≤ d)
    (hdn : 8148/10000 ≤ dn) (htj : tp + d ≤ 3 + ε) (htj1 : tp + d + dn ≤ 4 + ε)
    (hlam : 0 ≤ lam) (hΓu : Γ ≤ lam * u)
    (hgR : 414/1000 + 1671/10000 * u ≤ d) (hgL : 414/1000 + 1671/10000 * u ≤ dn)
    (hpair : 0 < lam → 1 ≤ ℓ ∧ 48/100 + 182/1000 * ℓ ≤ d ∧ 0 ≤ pp ∧ pp ≤ 383/1250 ∧
      Γ - lam * d ≤ pp + lam * br ∧ 0 ≤ P1 ∧ br ≤ 383/1250 * ℓ - P0 - P1 ∧
      (∀ k : ℕ, 383/1250 * ℓ - P0 ≤ d + Ck k ℓ) ∧ (∀ k : ℕ, 1 ≤ k → -P1 ≤ d + Hk k ℓ))
    (hzero : lam = 0 → Γ = 0)
    (hF : F = Γ - lam * (tp + d + (29/100 + x))) (hFpos : 0 < F) :
    F * (2644108/1000000 + 18225/10000 * ε - 18225/10000 * E) ≤
      383/1250 * (1510844/1000000 + 24925/10000 * ε - x - 34925/10000 * E) := by
  have hlampos : 0 < lam := by
    rcases hlam.eq_or_lt with h | h
    · exfalso
      have hΓ0 := hzero h.symm
      rw [hF, hΓ0, ← h] at hFpos
      simp at hFpos
    · exact h
  obtain ⟨hℓ, hdℓ, hpp0, hpp1, hΓd, hP1, hbrP, h9, h9'⟩ := hpair hlampos
  have hbr' := (bracket_bound hℓ hdℓ hd (by linarith) hP1 hbrP h9 h9').2.1 (by linarith)
  obtain ⟨mn, hmn⟩ : ∃ mn : ℝ, mn = min d dn := ⟨_, rfl⟩
  have hm1 : mn ≤ d := hmn ▸ min_le_left _ _
  have hm2 : mn ≤ dn := hmn ▸ min_le_right _ _
  have hm0 : 414/1000 + 1671/10000 * u ≤ mn := hmn ▸ le_min hgR hgL
  have hm3 : 8148/10000 ≤ mn := hmn ▸ le_min hd hdn
  subst hE
  obtain ⟨a, ha_def⟩ : ∃ a : ℝ,
      a = -3356/10000 + 4985/1000 * (mn - 8148/10000) - x - (tp - 16296/10000) := ⟨_, rfl⟩
  obtain ⟨b, hb_def⟩ : ∃ b : ℝ, b = 636928/1000000 - 134/100 * ε + x
      + 234/100 * (tp - 16296/10000) + 134/100 * (mn - 8148/10000) := ⟨_, rfl⟩
  have ha_le : u - d - tp - (29/100 + x) ≤ a := by rw [ha_def]; linarith
  have hb_le : br - tp - (29/100 + x) ≤ -b := by rw [hb_def]; linarith
  have h1 : F ≤ lam * a := by
    rw [hF]; linarith [mul_le_mul_of_nonneg_left ha_le hlam]
  have h2 : F ≤ 383/1250 - lam * b := by
    rw [hF]; linarith [mul_le_mul_of_nonneg_left hb_le hlam]
  have hb0 : 0 ≤ b := by rw [hb_def]; linarith
  have ha : 0 < a := by
    rcases le_or_gt a 0 with hcon | hcon
    · linarith [mul_le_mul_of_nonneg_left hcon hlam]
    · exact hcon
  have hab : F * (a + b) ≤ 383/1250 * a := by
    linarith [mul_le_mul_of_nonneg_right h1 hb0, mul_le_mul_of_nonneg_right h2 ha.le]
  have hS : 0 < a + b := by linarith
  have hc : 6325/1000 * a ≤ 4985/1000 * (a + b) := by rw [ha_def, hb_def]; linarith
  have hFle : 6325/1000 * F ≤ 383/1250 * (4985/1000) := by
    have h3 : 6325/1000 * F * (a + b) ≤ 383/1250 * (4985/1000) * (a + b) := by
      linarith [mul_le_mul_of_nonneg_left hc (by norm_num : (0:ℝ) ≤ 383/1250)]
    exact le_of_mul_le_mul_right h3 hS
  have hΔ : 0 ≤ (7408/10000 + ε - (tp - 16296/10000)) / 2 - (mn - 8148/10000) := by linarith
  have h4 := mul_le_mul_of_nonneg_right hFle hΔ
  rw [ha_def, hb_def] at hab
  linarith [h4, hab]

lemma term_at134 {m : ℕ} {t u lam Γ ℓ br P0 P1 pp : ℕ → ℝ} {x F E e ε T : ℝ} (j : ℕ)
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 84/1000) (hT : 24925/10000 * ε ≤ T)
    (hj2 : 2 ≤ j) (hj3 : j ≤ 3) (hjm : j < m) (hx : 0 ≤ x)
    (tlow : ∀ i, i ≤ m → 8148/10000 * (i:ℝ) ≤ t i)
    (htj : ∀ i, i ≤ m → t i ≤ i + ε)
    (hgap : ∀ i, 1 ≤ i → i ≤ m → 8148/10000 ≤ t i - t (i - 1))
    (hgapL : ∀ i, i < m → 414/1000 + 1671/10000 * u i ≤ t (i + 1) - t i)
    (hgapR : ∀ i, 1 ≤ i → i < m → 414/1000 + 1671/10000 * u i ≤ t i - t (i - 1))
    (hlam : ∀ i, i < m → 0 ≤ lam i)
    (hΓu : ∀ i, i < m → Γ i ≤ lam i * u i)
    (hpair : ∀ i, 1 ≤ i → i < m → 0 < lam i →
      1 ≤ ℓ i ∧ 48/100 + 182/1000 * ℓ i ≤ t i - t (i - 1) ∧ 0 ≤ pp i ∧ pp i ≤ 383/1250 ∧
      Γ i - lam i * (t i - t (i - 1)) ≤ pp i + lam i * br i ∧
      0 ≤ P1 i ∧ br i ≤ 383/1250 * ℓ i - P0 i - P1 i ∧
      (∀ k : ℕ, 383/1250 * ℓ i - P0 i ≤ (t i - t (i - 1)) + Ck k (ℓ i)) ∧
      (∀ k : ℕ, 1 ≤ k → -P1 i ≤ (t i - t (i - 1)) + Hk k (ℓ i)))
    (hzero : ∀ i, i < m → lam i = 0 → Γ i = 0)
    (hF : F = Γ j - lam j * (t j + (29/100 + x))) (hFpos : 0 < F)
    (hE : E = t (j - 1) - 8148/10000 * ((j:ℝ) - 1)) (he : e = t j - t (j - 1) - 8148/10000) :
    (0 < 25708/10000 - 3528/10000 * (j:ℝ) + T - x - 3492/1000 * E ∧
      F * (1756/1000 + 213832/1000000 * (j:ℝ) + (T - 134/100 * ε) - 1152/1000 * E) ≤
        383/1250 * (25708/10000 - 3528/10000 * (j:ℝ) + T - x - 3492/1000 * E)) ∧
    (0 < 1294/1000 - 8148/10000 * ((j:ℝ) - 1) + 4985/1000 * e - x - E ∧
      F * (1294/1000 + 3645/1000 * e) ≤
        383/1250 * (1294/1000 - 8148/10000 * ((j:ℝ) - 1) + 4985/1000 * e - x - E)) := by
  have hj1 : 1 ≤ j := by omega
  have htp : 8148/10000 * ((j:ℝ) - 1) ≤ t (j - 1) := by
    have := tlow (j - 1) (by omega)
    rwa [Nat.cast_sub hj1, Nat.cast_one] at this
  have hd := hgap j hj1 hjm.le
  have hdn : 8148/10000 ≤ t (j + 1) - t j := by
    have := hgap (j + 1) (by omega) hjm
    rwa [Nat.add_sub_cancel] at this
  have htj' : t j ≤ (j:ℝ) + ε := htj j hjm.le
  have htj1 : t (j + 1) ≤ (j:ℝ) + 1 + ε := by
    have := htj (j + 1) hjm
    push_cast at this
    exact this
  have hJ2 : (2:ℝ) ≤ j := by exact_mod_cast hj2
  have hJ3 : (j:ℝ) ≤ 3 := by exact_mod_cast hj3
  exact term_core134 hε0 hε1 hT hJ2 hJ3 hx hE he htp hd hdn (by linarith) (by linarith)
    (hlam j hjm) (hΓu j hjm) (hgapR j hj1 hjm) (hgapL j hjm) (hpair j hj1 hjm)
    (hzero j hjm) (by rw [hF]; ring) hFpos

lemma term_at15 {m : ℕ} {t u lam Γ ℓ br P0 P1 pp : ℕ → ℝ} {x F E e ε T : ℝ} (j : ℕ)
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 84/1000) (hT : 24925/10000 * ε ≤ T)
    (hj4 : 4 ≤ j) (hj7 : j ≤ 7) (hjm : j < m) (hx : 0 ≤ x)
    (tlow : ∀ i, i ≤ m → 8148/10000 * (i:ℝ) ≤ t i)
    (htj : ∀ i, i ≤ m → t i ≤ i + ε)
    (hgap : ∀ i, 1 ≤ i → i ≤ m → 8148/10000 ≤ t i - t (i - 1))
    (hgapL : ∀ i, i < m → 414/1000 + 1671/10000 * u i ≤ t (i + 1) - t i)
    (hgapR : ∀ i, 1 ≤ i → i < m → 414/1000 + 1671/10000 * u i ≤ t i - t (i - 1))
    (hlam : ∀ i, i < m → 0 ≤ lam i)
    (hΓu : ∀ i, i < m → Γ i ≤ lam i * u i)
    (hpair : ∀ i, 1 ≤ i → i < m → 0 < lam i →
      1 ≤ ℓ i ∧ 48/100 + 182/1000 * ℓ i ≤ t i - t (i - 1) ∧ 0 ≤ pp i ∧ pp i ≤ 383/1250 ∧
      Γ i - lam i * (t i - t (i - 1)) ≤ pp i + lam i * br i ∧
      0 ≤ P1 i ∧ br i ≤ 383/1250 * ℓ i - P0 i - P1 i ∧
      (∀ k : ℕ, 383/1250 * ℓ i - P0 i ≤ (t i - t (i - 1)) + Ck k (ℓ i)) ∧
      (∀ k : ℕ, 1 ≤ k → -P1 i ≤ (t i - t (i - 1)) + Hk k (ℓ i)))
    (hzero : ∀ i, i < m → lam i = 0 → Γ i = 0)
    (hF : F = Γ j - lam j * (t j + (29/100 + x))) (hFpos : 0 < F)
    (hE : E = t (j - 1) - 8148/10000 * ((j:ℝ) - 1)) (he : e = t j - t (j - 1) - 8148/10000) :
    (0 < 25708/10000 - 3528/10000 * (j:ℝ) + T - x - 3492/1000 * E ∧
      F * (1756/1000 + 1842/10000 * (j:ℝ) + (T - 15/10 * ε) - 992/1000 * E) ≤
        383/1250 * (25708/10000 - 3528/10000 * (j:ℝ) + T - x - 3492/1000 * E)) ∧
    (0 < 1294/1000 - 8148/10000 * ((j:ℝ) - 1) + 4985/1000 * e - x - E ∧
      F * (1294/1000 + 3485/1000 * e) ≤
        383/1250 * (1294/1000 - 8148/10000 * ((j:ℝ) - 1) + 4985/1000 * e - x - E)) := by
  have hj1 : 1 ≤ j := by omega
  have htp : 8148/10000 * ((j:ℝ) - 1) ≤ t (j - 1) := by
    have := tlow (j - 1) (by omega)
    rwa [Nat.cast_sub hj1, Nat.cast_one] at this
  have hd := hgap j hj1 hjm.le
  have hdn : 8148/10000 ≤ t (j + 1) - t j := by
    have := hgap (j + 1) (by omega) hjm
    rwa [Nat.add_sub_cancel] at this
  have htj' : t j ≤ (j:ℝ) + ε := htj j hjm.le
  have htj1 : t (j + 1) ≤ (j:ℝ) + 1 + ε := by
    have := htj (j + 1) hjm
    push_cast at this
    exact this
  have hJ4 : (4:ℝ) ≤ j := by exact_mod_cast hj4
  have hJ7 : (j:ℝ) ≤ 7 := by exact_mod_cast hj7
  exact term_core15 hε0 hε1 hT hJ4 hJ7 hx hE he htp hd hdn (by linarith) (by linarith)
    (hlam j hjm) (hΓu j hjm) (hgapR j hj1 hjm) (hgapL j hjm) (hpair j hj1 hjm)
    (hzero j hjm) (by rw [hF]; ring) hFpos

/-! ### The tables of Section 2.2 -/

lemma bnd2g {F x y J ε T : ℝ} (hJ : J = 2) (hε : ε = 0) (hT : T = 0) (hx : 0 ≤ x)
    (hx1 : x ≤ 1852/10000) (hy : 0 ≤ y) (hxy : x + y ≤ 3704/10000)
    (Tc : (0 < 25708/10000 - 3528/10000 * J + T - x - 3492/1000 * x ∧
      F * (1756/1000 + 213832/1000000 * J + (T - 134/100 * ε) - 1152/1000 * x) ≤
        383/1250 * (25708/10000 - 3528/10000 * J + T - x - 3492/1000 * x)) ∧
    (0 < 1294/1000 - 8148/10000 * (J - 1) + 4985/1000 * y - x - x ∧
      F * (1294/1000 + 3645/1000 * y) ≤
        383/1250 * (1294/1000 - 8148/10000 * (J - 1) + 4985/1000 * y - x - x))) :
    F ≤ 262/1000 - 492/1000 * x ∧ F ≤ 1355/10000 + 462/1000 * y - 231/1000 * x ∧
      F * (1294/1000 + 3645/1000 * y) ≤ 383/1250 * (4792/10000 + 4985/1000 * y - 2 * x) := by
  subst hJ hε hT
  obtain ⟨⟨_, h1⟩, ⟨_, h2⟩⟩ := Tc
  refine ⟨?_, ?_, by linarith⟩
  · exact div_le_of (by linarith) h1 (by nlinarith [sq_nonneg x])
  · exact div_le_of (by linarith) h2
      (by nlinarith [mul_nonneg hx (by linarith : (0:ℝ) ≤ 3704/10000 - x - y),
        sq_nonneg (y - 13/100), sq_nonneg x])

lemma bnd2l {F x y J ε T : ℝ} (hJ : J = 2) (hε : ε = 84/1000) (hT : T = 21/100) (hx : 0 ≤ x)
    (hy : 0 ≤ y) (hxy : x + y ≤ 4544/10000)
    (Tc : (0 < 25708/10000 - 3528/10000 * J + T - x - 3492/1000 * x ∧
      F * (1756/1000 + 213832/1000000 * J + (T - 134/100 * ε) - 1152/1000 * x) ≤
        383/1250 * (25708/10000 - 3528/10000 * J + T - x - 3492/1000 * x)) ∧
    (0 < 1294/1000 - 8148/10000 * (J - 1) + 4985/1000 * y - x - x ∧
      F * (1294/1000 + 3645/1000 * y) ≤
        383/1250 * (1294/1000 - 8148/10000 * (J - 1) + 4985/1000 * y - x - x))) :
    F ≤ 292/1000 - 578/1000 * x ∧ F ≤ 1355/10000 + 462/1000 * y - 207/1000 * x ∧
      F * (1294/1000 + 3645/1000 * y) ≤ 383/1250 * (4792/10000 + 4985/1000 * y - 2 * x) := by
  subst hJ hε hT
  obtain ⟨⟨_, h1⟩, ⟨_, h2⟩⟩ := Tc
  refine ⟨?_, ?_, by linarith⟩
  · exact div_le_of (by linarith) h1 (by nlinarith [sq_nonneg (x - 209/1000)])
  · exact div_le_of (by linarith) h2
      (by nlinarith [mul_nonneg hx (by linarith : (0:ℝ) ≤ 4544/10000 - x - y),
        sq_nonneg (y - 13/100), sq_nonneg x])

lemma bnd3 {F x y z J : ℝ} (hJ : J = 3) (hx : 0 ≤ x) (hy : 0 ≤ y) (_hz : 0 ≤ z)
    (T : (0 < 1294/1000 - 8148/10000 * (J - 1) + 4985/1000 * z - x - (x + y) ∧
      F * (1294/1000 + 3645/1000 * z) ≤
        383/1250 * (1294/1000 - 8148/10000 * (J - 1) + 4985/1000 * z - x - (x + y)))) :
    F ≤ 536/1000 * z := by
  subst hJ
  obtain ⟨_, h2⟩ := T
  exact div_le_of (by linarith) h2 (by nlinarith [sq_nonneg (z - 213/1000)])

lemma bnd4g {F x y z w J ε T : ℝ} (hJ : J = 4) (hε : ε = 0) (hT : T = 0) (hF : 0 < F)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (hw : 0 ≤ w)
    (Tc : (0 < 25708/10000 - 3528/10000 * J + T - x - 3492/1000 * (x + y + z) ∧
      F * (1756/1000 + 1842/10000 * J + (T - 15/10 * ε) - 992/1000 * (x + y + z)) ≤
        383/1250 * (25708/10000 - 3528/10000 * J + T - x - 3492/1000 * (x + y + z))) ∧
    (0 < 1294/1000 - 8148/10000 * (J - 1) + 4985/1000 * w - x - (x + y + z) ∧
      F * (1294/1000 + 3485/1000 * w) ≤
        383/1250 * (1294/1000 - 8148/10000 * (J - 1) + 4985/1000 * w - x - (x + y + z)))) :
    F ≤ 1426/10000 - 495/1000 * x - 372/1000 * (y + z) ∧
      F ≤ 2368/10000 * (1294/1000 - 8148/10000 * 3 + 4985/1000 * w - x - (x + y + z)) ∧
      0 < 25708/10000 - 3528/10000 * 4 - x - 3492/1000 * (x + y + z) ∧
      0 < 1294/1000 - 8148/10000 * 3 + 4985/1000 * w - x - (x + y + z) := by
  subst hJ hε hT
  obtain ⟨⟨ha1, h1⟩, ⟨ha2, h2⟩⟩ := Tc
  have hs : 0 ≤ y + z := by linarith
  refine ⟨div_le_of (by linarith) h1
    (by nlinarith [mul_nonneg hx hs, mul_nonneg hs hs, mul_nonneg hx hx]), ?_, by linarith, by linarith⟩
  have h3 : F * (1294/1000) ≤ 383/1250 * (1294/1000 - 8148/10000 * (4 - 1) + 4985/1000 * w - x - (x + y + z)) := by
    nlinarith [mul_nonneg hF.le hw]
  nlinarith

lemma bnd5g {F x y z w v J ε T : ℝ} (hJ : J = 5) (hε : ε = 0) (hT : T = 0)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (hw : 0 ≤ w)
    (Tc : (0 < 25708/10000 - 3528/10000 * J + T - x - 3492/1000 * (x + y + z + w) ∧
      F * (1756/1000 + 1842/10000 * J + (T - 15/10 * ε) - 992/1000 * (x + y + z + w)) ≤
        383/1250 * (25708/10000 - 3528/10000 * J + T - x - 3492/1000 * (x + y + z + w))) ∧
    (0 < 1294/1000 - 8148/10000 * (J - 1) + 4985/1000 * v - x - (x + y + z + w) ∧
      F * (1294/1000 + 3485/1000 * v) ≤
        383/1250 * (1294/1000 - 8148/10000 * (J - 1) + 4985/1000 * v - x
          - (x + y + z + w)))) :
    F ≤ 924/10000 - 479/1000 * x - 365/1000 * (y + z) ∧
      0 < 25708/10000 - 3528/10000 * 5 - x - 3492/1000 * (x + y + z + w) ∧
      0 < 1294/1000 - 8148/10000 * 4 + 4985/1000 * v - x - (x + y + z + w) := by
  subst hJ hε hT
  obtain ⟨⟨ha1, h1⟩, ⟨ha2, _⟩⟩ := Tc
  have hs : 0 ≤ y + z + w := by linarith
  have hs' : 0 ≤ y + z := by linarith
  refine ⟨div_le_of (by linarith) h1 ?_, by linarith, by linarith⟩
  nlinarith [mul_nonneg hx hs, mul_nonneg hs hs, mul_nonneg hx hx, mul_nonneg hx hw,
    mul_nonneg hs' hw, mul_nonneg hw hw]

lemma bnd6g {F x y z w v J ε T : ℝ} (hJ : J = 6) (hε : ε = 0) (hT : T = 0) (hx : 0 ≤ x)
    (hy : 0 ≤ y) (hz : 0 ≤ z) (hw : 0 ≤ w) (hv : 0 ≤ v)
    (Tc : (0 < 25708/10000 - 3528/10000 * J + T - x - 3492/1000 * (x + y + z + w + v) ∧
      F * (1756/1000 + 1842/10000 * J + (T - 15/10 * ε) - 992/1000 * (x + y + z + w + v)) ≤
        383/1250 * (25708/10000 - 3528/10000 * J + T - x - 3492/1000 * (x + y + z + w + v)))) :
    F ≤ 49/1000 ∧ 0 < 25708/10000 - 3528/10000 * 6 - x - 3492/1000 * (x + y + z + w + v) := by
  subst hJ hε hT
  obtain ⟨ha1, h1⟩ := Tc
  have hE : 0 ≤ x + y + z + w + v := by linarith
  exact ⟨div_le_of (by linarith) h1 (by nlinarith), by linarith⟩

lemma bnd7g {F x y z w v s J ε T : ℝ} (hJ : J = 7) (hε : ε = 0) (hT : T = 0) (hx : 0 ≤ x)
    (hy : 0 ≤ y) (hz : 0 ≤ z) (_hw : 0 ≤ w) (hv : 0 ≤ v) (hs : 0 ≤ s)
    (Tc : (0 < 25708/10000 - 3528/10000 * J + T - x - 3492/1000 * (x + y + z + w + v + s) ∧
      F * (1756/1000 + 1842/10000 * J + (T - 15/10 * ε) - 992/1000 * (x + y + z + w + v + s)) ≤
        383/1250 * (25708/10000 - 3528/10000 * J + T - x
          - 3492/1000 * (x + y + z + w + v + s)))) :
    F ≤ 11/1000 ∧
      0 < 25708/10000 - 3528/10000 * 7 - x - 3492/1000 * (x + y + z + w + v + s) := by
  subst hJ hε hT
  obtain ⟨ha1, h1⟩ := Tc
  have hE : 0 ≤ x + y + z + w + v + s := by linarith
  exact ⟨div_le_of (by linarith) h1 (by nlinarith), by linarith⟩

lemma bnd4l {F x y z w J ε T : ℝ} (hJ : J = 4) (hε : ε = 84/1000) (hT : T = 21/100) (hF : 0 < F)
    (hx0 : 148/1000 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (hw : 0 ≤ w)
    (Tc : (0 < 25708/10000 - 3528/10000 * J + T - x - 3492/1000 * (x + y + z) ∧
      F * (1756/1000 + 1842/10000 * J + (T - 15/10 * ε) - 992/1000 * (x + y + z)) ≤
        383/1250 * (25708/10000 - 3528/10000 * J + T - x - 3492/1000 * (x + y + z))) ∧
    (0 < 1294/1000 - 8148/10000 * (J - 1) + 4985/1000 * w - x - (x + y + z) ∧
      F * (1294/1000 + 3485/1000 * w) ≤
        383/1250 * (1294/1000 - 8148/10000 * (J - 1) + 4985/1000 * w - x - (x + y + z)))) :
    F ≤ 1502/10000 - 369/1000 * (x + y + z) ∧
      0 < 25708/10000 - 3528/10000 * 4 + 21/100 - x - 3492/1000 * (x + y + z) ∧
      0 < 1294/1000 - 8148/10000 * 3 + 4985/1000 * w - x - (x + y + z) := by
  subst hJ hε hT
  obtain ⟨⟨ha1, h1⟩, ⟨ha2, _⟩⟩ := Tc
  have hE : 0 ≤ x + y + z := by linarith
  have h2 : F * (2492800/1000000 - 992/1000 * (x + y + z)) ≤
      383/1250 * (12216/10000 - 3492/1000 * (x + y + z)) := by
    nlinarith
  refine ⟨div_le_of (by linarith) h2 (by nlinarith [mul_nonneg hE hE]), by linarith, by linarith⟩

lemma bnd5l {F x y z w v J ε T : ℝ} (hJ : J = 5) (hε : ε = 84/1000) (hT : T = 21/100) (hF : 0 < F)
    (hx0 : 148/1000 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (hw : 0 ≤ w)
    (Tc : (0 < 25708/10000 - 3528/10000 * J + T - x - 3492/1000 * (x + y + z + w) ∧
      F * (1756/1000 + 1842/10000 * J + (T - 15/10 * ε) - 992/1000 * (x + y + z + w)) ≤
        383/1250 * (25708/10000 - 3528/10000 * J + T - x - 3492/1000 * (x + y + z + w))) ∧
    (0 < 1294/1000 - 8148/10000 * (J - 1) + 4985/1000 * v - x - (x + y + z + w) ∧
      F * (1294/1000 + 3485/1000 * v) ≤
        383/1250 * (1294/1000 - 8148/10000 * (J - 1) + 4985/1000 * v - x
          - (x + y + z + w)))) :
    F ≤ 995/10000 - 362/1000 * (x + y + z + w) ∧
      0 < 25708/10000 - 3528/10000 * 5 + 21/100 - x - 3492/1000 * (x + y + z + w) ∧
      0 < 1294/1000 - 8148/10000 * 4 + 4985/1000 * v - x - (x + y + z + w) := by
  subst hJ hε hT
  obtain ⟨⟨ha1, h1⟩, ⟨ha2, _⟩⟩ := Tc
  have hE : 0 ≤ x + y + z + w := by linarith
  have h2 : F * (2677000/1000000 - 992/1000 * (x + y + z + w)) ≤
      383/1250 * (8688/10000 - 3492/1000 * (x + y + z + w)) := by
    nlinarith
  refine ⟨div_le_of (by linarith) h2 (by nlinarith [mul_nonneg hE hE]), by linarith, by linarith⟩

/-- Cauchy's inequality in the form `p/A + r/B ≥ (p + r + 2L)/(A+B)` for `L² ≤ pr`. -/
lemma cs_step {A B p r s2 s3 L : ℝ} (hA : 0 < A) (hB : 0 < B) (hp : 0 < p) (hr : 0 < r)
    (_hL0 : 0 ≤ L) (hL : L ^ 2 ≤ p * r) (h2 : p ≤ s2 * A) (h3 : r ≤ s3 * B) :
    p + r + 2 * L ≤ (s2 + s3) * (A + B) := by
  have hs2 : 0 < s2 := by
    by_contra h
    push_neg at h
    nlinarith [mul_nonneg_of_nonpos_of_nonpos h (by linarith : -A ≤ 0)]
  have hs3 : 0 < s3 := by
    by_contra h
    push_neg at h
    nlinarith [mul_nonneg_of_nonpos_of_nonpos h (by linarith : -B ≤ 0)]
  have hprod : p * r ≤ (s2 * B) * (s3 * A) := by
    have := mul_le_mul h2 h3 hr.le (by positivity)
    nlinarith
  have hsum : 2 * L ≤ s2 * B + s3 * A := by
    by_contra h
    push_neg at h
    have h0 : 0 ≤ s2 * B + s3 * A := by positivity
    nlinarith [sq_nonneg (s2 * B - s3 * A), mul_pos (by linarith : 0 < 2 * L - (s2 * B + s3 * A))
      (by linarith : 0 < 2 * L + (s2 * B + s3 * A))]
  nlinarith

/-- Section 2.2, global case: `F_2 + F_3` when both terms are positive. -/
lemma comb23g {x y F2 F3 : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1852/10000) (hy : 0 ≤ y)
    (hxy : x + y ≤ 3704/10000)
    (h2 : F2 * (1294/1000 + 3645/1000 * y) ≤
        383/1250 * (4792/10000 + 4985/1000 * y - 2 * x))
    (h3 : F3 * (2644108/1000000 - 18225/10000 * (x + y)) ≤
        383/1250 * (1510844/1000000 - x - 34925/10000 * (x + y))) :
    4595/10000 + 96/100 * x + F2 + F3 < 812/1000 := by
  have hA : 0 < 1294/1000 + 3645/1000 * y := by linarith
  have hB : 0 < 2 * (2644108/1000000 - 18225/10000 * (x + y)) := by linarith
  have e2 : 3954/10000 + 2 * (383/1250) * x ≤
      (4191/10000 - F2) * (1294/1000 + 3645/1000 * y) := by nlinarith
  have e3 : 2 * (10895/10000 + 383/1250 * x) ≤
      (5872/10000 - F3) * (2 * (2644108/1000000 - 18225/10000 * (x + y))) := by
    nlinarith
  have hp : 0 < 3954/10000 + 2 * (383/1250) * x := by positivity
  have hr : 0 < 2 * (10895/10000 + 383/1250 * x) := by positivity
  have hL0 : 0 ≤ 928/1000 + 82/100 * x := by positivity
  have hL : (928/1000 + 82/100 * x) ^ 2 ≤
      (3954/10000 + 2 * (383/1250) * x) * (2 * (10895/10000 + 383/1250 * x)) := by
    nlinarith [mul_nonneg hx (by linarith : (0:ℝ) ≤ 1852/10000 - x)]
  have key := cs_step hA hB hp hr hL0 hL e2 e3
  have hW : 0 < (1294/1000 + 3645/1000 * y)
      + 2 * (2644108/1000000 - 18225/10000 * (x + y)) := by linarith
  have hQ : (4595/10000 + 96/100 * x + 4191/10000 + 5872/10000 - 812/1000) *
      ((1294/1000 + 3645/1000 * y) + 2 * (2644108/1000000 - 18225/10000 * (x + y))) <
      (3954/10000 + 2 * (383/1250) * x) + 2 * (10895/10000 + 383/1250 * x)
        + 2 * (928/1000 + 82/100 * x) := by
    nlinarith [sq_nonneg (x - 153/1000)]
  by_contra hcon
  push_neg at hcon
  have : ((4191/10000 - F2) + (5872/10000 - F3)) *
      ((1294/1000 + 3645/1000 * y) + 2 * (2644108/1000000 - 18225/10000 * (x + y))) ≤
      (4595/10000 + 96/100 * x + 4191/10000 + 5872/10000 - 812/1000) *
      ((1294/1000 + 3645/1000 * y) + 2 * (2644108/1000000 - 18225/10000 * (x + y))) :=
    mul_le_mul_of_nonneg_right (by linarith) hW.le
  linarith

/-- Section 2.2, local case: `F_2 + F_3` when both terms are positive. -/
lemma comb23l {x y F2 F3 : ℝ} (hx0 : 148/1000 ≤ x) (hx1 : x ≤ 2692/10000) (hy : 0 ≤ y)
    (hxy : x + y ≤ 4544/10000)
    (h2 : F2 * (1294/1000 + 3645/1000 * y) ≤
        383/1250 * (4792/10000 + 4985/1000 * y - 2 * x))
    (h3 : F3 * (2797198/1000000 - 18225/10000 * (x + y)) ≤
        383/1250 * (1720214/1000000 - x - 34925/10000 * (x + y))) :
    739/1000 * x + F2 + F3 < 346/1000 := by
  have hA : 0 < 1294/1000 + 3645/1000 * y := by linarith
  have hB : 0 < 2 * (2797198/1000000 - 18225/10000 * (x + y)) := by linarith
  have e2 : 3954/10000 + 2 * (383/1250) * x ≤
      (4191/10000 - F2) * (1294/1000 + 3645/1000 * y) := by nlinarith
  have e3 : 2 * (11153/10000 + 383/1250 * x) ≤
      (5872/10000 - F3) * (2 * (2797198/1000000 - 18225/10000 * (x + y))) := by
    nlinarith
  have hp : 0 < 3954/10000 + 2 * (383/1250) * x := by positivity
  have hr : 0 < 2 * (11153/10000 + 383/1250 * x) := by positivity
  have hL0 : 0 ≤ 939/1000 + 815/1000 * x := by positivity
  have hL : (939/1000 + 815/1000 * x) ^ 2 ≤
      (3954/10000 + 2 * (383/1250) * x) * (2 * (11153/10000 + 383/1250 * x)) := by
    nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ x - 148/1000)
      (by linarith : (0:ℝ) ≤ 2692/10000 - x)]
  have key := cs_step hA hB hp hr hL0 hL e2 e3
  have hW : 0 < (1294/1000 + 3645/1000 * y)
      + 2 * (2797198/1000000 - 18225/10000 * (x + y)) := by linarith
  have hQ : (739/1000 * x + 4191/10000 + 5872/10000 - 346/1000) *
      ((1294/1000 + 3645/1000 * y) + 2 * (2797198/1000000 - 18225/10000 * (x + y))) <
      (3954/10000 + 2 * (383/1250) * x) + 2 * (11153/10000 + 383/1250 * x)
        + 2 * (939/1000 + 815/1000 * x) := by
    nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ x - 148/1000) (by linarith : (0:ℝ) ≤ x)]
  by_contra hcon
  push_neg at hcon
  have : ((4191/10000 - F2) + (5872/10000 - F3)) *
      ((1294/1000 + 3645/1000 * y) + 2 * (2797198/1000000 - 18225/10000 * (x + y))) ≤
      (739/1000 * x + 4191/10000 + 5872/10000 - 346/1000) *
      ((1294/1000 + 3645/1000 * y) + 2 * (2797198/1000000 - 18225/10000 * (x + y))) :=
    mul_le_mul_of_nonneg_right (by linarith) hW.le
  linarith

lemma or_of_imp {G : ℝ} {P : Prop} (h : 0 < G → P) : G ≤ 0 ∨ P :=
  (le_or_gt G 0).imp id h

set_option maxHeartbeats 8000000 in
/-- Section 2.3, global case: merging the positive terms according to the last positive one. -/
lemma final_combg {M x y z w4 w5 w6 G2 G3 G4 G5 G6 G7 : ℝ}
    (hM : M ≤ 4595/10000 + 96/100 * x + G2 + G3 + G4 + G5 + G6 + G7)
    (hx : 0 ≤ x) (hx1 : x ≤ 1852/10000)
    (h2 : 0 < G2 → 0 ≤ y ∧ G2 ≤ 262/1000 - 492/1000 * x ∧
      G2 ≤ 1355/10000 + 462/1000 * y - 231/1000 * x)
    (h3 : 0 < G3 → 0 ≤ y ∧ 0 ≤ z ∧ G3 ≤ 176/1000 - 38/100 * x ∧ G3 ≤ 536/1000 * z)
    (h23 : 0 < G2 → 0 < G3 → 4595/10000 + 96/100 * x + G2 + G3 < 812/1000)
    (h4 : 0 < G4 → 0 ≤ y ∧ 0 ≤ z ∧ 0 ≤ w4 ∧
      G4 ≤ 1426/10000 - 495/1000 * x - 372/1000 * (y + z) ∧
      G4 ≤ 2368/10000 * (1294/1000 - 8148/10000 * 3 + 4985/1000 * w4 - x - (x + y + z)) ∧
      0 < 25708/10000 - 3528/10000 * 4 - x - 3492/1000 * (x + y + z) ∧
      0 < 1294/1000 - 8148/10000 * 3 + 4985/1000 * w4 - x - (x + y + z))
    (h5 : 0 < G5 → 0 ≤ y ∧ 0 ≤ z ∧ 0 ≤ w4 ∧ 0 ≤ w5 ∧
      G5 ≤ 924/10000 - 479/1000 * x - 365/1000 * (y + z) ∧
      0 < 25708/10000 - 3528/10000 * 5 - x - 3492/1000 * (x + y + z + w4) ∧
      0 < 1294/1000 - 8148/10000 * 4 + 4985/1000 * w5 - x - (x + y + z + w4))
    (h6 : 0 < G6 → 0 ≤ y ∧ 0 ≤ z ∧ 0 ≤ w4 ∧ 0 ≤ w5 ∧ G6 ≤ 49/1000 ∧
      0 < 25708/10000 - 3528/10000 * 6 - x - 3492/1000 * (x + y + z + w4 + w5))
    (h7 : 0 < G7 → 0 ≤ y ∧ 0 ≤ z ∧ 0 ≤ w4 ∧ 0 ≤ w5 ∧ 0 ≤ w6 ∧ G7 ≤ 11/1000 ∧
      0 < 25708/10000 - 3528/10000 * 7 - x - 3492/1000 * (x + y + z + w4 + w5 + w6)) :
    M < 812/1000 := by
  have h23' : G2 ≤ 0 ∨ G3 ≤ 0 ∨ 4595/10000 + 96/100 * x + G2 + G3 < 812/1000 := by
    rcases le_or_gt G2 0 with a | a
    · exact Or.inl a
    rcases le_or_gt G3 0 with b | b
    · exact Or.inr (Or.inl b)
    exact Or.inr (Or.inr (h23 a b))
  rcases or_of_imp h2 with g2 | ⟨_, g2a, g2b⟩ <;>
  rcases or_of_imp h3 with g3 | ⟨_, _, g3a, g3b⟩ <;>
  rcases or_of_imp h4 with g4 | ⟨_, _, _, g4a, g4d, g4b, g4c⟩ <;>
  rcases or_of_imp h5 with g5 | ⟨_, _, _, _, g5a, g5b, g5c⟩ <;>
  rcases or_of_imp h6 with g6 | ⟨_, _, _, _, g6a, g6b⟩ <;>
  rcases or_of_imp h7 with g7 | ⟨_, _, _, _, _, g7a, g7b⟩ <;>
  rcases h23' with c | c | c <;>
  linarith

set_option maxHeartbeats 8000000 in
/-- Section 2.3, local case. -/
lemma final_combl {x y z w4 w5 G2 G3 G4 G5 : ℝ}
    (hx0 : 148/1000 ≤ x) (hx1 : x ≤ 2692/10000)
    (h2 : 0 < G2 → 0 ≤ y ∧ G2 ≤ 292/1000 - 578/1000 * x ∧
      G2 ≤ 1355/10000 + 462/1000 * y - 207/1000 * x)
    (h3 : 0 < G3 → 0 ≤ y ∧ 0 ≤ z ∧ G3 ≤ 13/100 ∧ G3 ≤ 536/1000 * z)
    (h23 : 0 < G2 → 0 < G3 → 739/1000 * x + G2 + G3 < 346/1000)
    (h4 : 0 < G4 → 0 ≤ y ∧ 0 ≤ z ∧ 0 ≤ w4 ∧
      G4 ≤ 1502/10000 - 369/1000 * (x + y + z) ∧
      0 < 25708/10000 - 3528/10000 * 4 + 21/100 - x - 3492/1000 * (x + y + z) ∧
      0 < 1294/1000 - 8148/10000 * 3 + 4985/1000 * w4 - x - (x + y + z))
    (h5 : 0 < G5 → 0 ≤ y ∧ 0 ≤ z ∧ 0 ≤ w4 ∧ 0 ≤ w5 ∧
      G5 ≤ 995/10000 - 362/1000 * (x + y + z + w4) ∧
      0 < 25708/10000 - 3528/10000 * 5 + 21/100 - x - 3492/1000 * (x + y + z + w4) ∧
      0 < 1294/1000 - 8148/10000 * 4 + 4985/1000 * w5 - x - (x + y + z + w4)) :
    739/1000 * x + G2 + G3 + G4 + G5 < 346/1000 := by
  have h23' : G2 ≤ 0 ∨ G3 ≤ 0 ∨ 739/1000 * x + G2 + G3 < 346/1000 := by
    rcases le_or_gt G2 0 with a | a
    · exact Or.inl a
    rcases le_or_gt G3 0 with b | b
    · exact Or.inr (Or.inl b)
    exact Or.inr (Or.inr (h23 a b))
  rcases or_of_imp h2 with g2 | ⟨_, g2a, g2b⟩ <;>
  rcases or_of_imp h3 with g3 | ⟨_, _, g3a, g3b⟩ <;>
  rcases or_of_imp h4 with g4 | ⟨_, _, _, g4a, g4b, g4c⟩ <;>
  rcases or_of_imp h5 with g5 | ⟨_, _, _, _, g5a, g5b, g5c⟩ <;>
  rcases h23' with c | c | c <;>
  linarith

/-! ### The terms `F_2, …, F_7` and `F_j`, `j ≥ 8`, in the global setting -/

section GfactsG

variable {m : ℕ} {t u lam Γ ℓ br P0 P1 pp F : ℕ → ℝ} {x y z w4 w5 w6 : ℝ}
  (hxd : x = t 1 - 8148/10000) (hyd : y = t 2 - t 1 - 8148/10000)
  (hzd : z = t 3 - t 2 - 8148/10000) (hw4d : w4 = t 4 - t 3 - 8148/10000)
  (hw5d : w5 = t 5 - t 4 - 8148/10000) (hw6d : w6 = t 6 - t 5 - 8148/10000)
  (hx0 : 0 ≤ x) (hx1 : x ≤ 1852/10000)
  (tlow : ∀ i, i ≤ m → 8148/10000 * (i:ℝ) ≤ t i)
  (htj : ∀ i, i ≤ m → t i ≤ i + 0)
  (hgap : ∀ i, 1 ≤ i → i ≤ m → 8148/10000 ≤ t i - t (i - 1))
  (hgapL : ∀ i, i < m → 414/1000 + 1671/10000 * u i ≤ t (i + 1) - t i)
  (hgapR : ∀ i, 1 ≤ i → i < m → 414/1000 + 1671/10000 * u i ≤ t i - t (i - 1))
  (hlam : ∀ i, i < m → 0 ≤ lam i)
  (hΓu : ∀ i, i < m → Γ i ≤ lam i * u i)
  (hpair : ∀ i, 1 ≤ i → i < m → 0 < lam i →
      1 ≤ ℓ i ∧ 48/100 + 182/1000 * ℓ i ≤ t i - t (i - 1) ∧ 0 ≤ pp i ∧ pp i ≤ 383/1250 ∧
      Γ i - lam i * (t i - t (i - 1)) ≤ pp i + lam i * br i ∧
      0 ≤ P1 i ∧ br i ≤ 383/1250 * ℓ i - P0 i - P1 i ∧
      (∀ k : ℕ, 383/1250 * ℓ i - P0 i ≤ (t i - t (i - 1)) + Ck k (ℓ i)) ∧
      (∀ k : ℕ, 1 ≤ k → -P1 i ≤ (t i - t (i - 1)) + Hk k (ℓ i)))
  (hzero : ∀ i, i < m → lam i = 0 → Γ i = 0)
  (hF : ∀ j, F j = Γ j - lam j * (t j + (29/100 + x)))
include hxd hyd hzd hw4d hw5d hw6d hx0 hx1 tlow htj hgap hgapL hgapR hlam hΓu hpair hzero hF

omit hxd hyd hzd hw4d hw5d hw6d hx1 hgap hpair hzero in
lemma F_negg : ∀ j, 8 ≤ j → j < m → F j ≤ 0 := by
  intro j hj8 hjm
  have hR := hgapR j (by omega) hjm
  have hL := hgapL j hjm
  have hT1 : t (j + 1) ≤ (j:ℝ) + 1 + 0 := by
    have := htj (j + 1) hjm
    push_cast at this
    exact this
  have htl : 8148/10000 * ((j:ℝ) - 1) ≤ t (j - 1) := by
    have := tlow (j - 1) (by omega)
    rwa [Nat.cast_sub (by omega : 1 ≤ j), Nat.cast_one] at this
  have hj8' : (8:ℝ) ≤ j := by exact_mod_cast hj8
  have hu : u j - t j - (29/100 + x) ≤ 0 := by linarith
  have := mul_le_mul_of_nonneg_left hu (hlam j hjm)
  rw [hF]
  nlinarith [hΓu j hjm]

omit hzd hw4d hw5d hw6d in
lemma G2_factsg : 0 < (if 2 < m then F 2 else 0) → 0 ≤ y ∧ x + y ≤ 3704/10000 ∧
    (if 2 < m then F 2 else 0) ≤ 262/1000 - 492/1000 * x ∧
    (if 2 < m then F 2 else 0) ≤ 1355/10000 + 462/1000 * y - 231/1000 * x ∧
    (if 2 < m then F 2 else 0) * (1294/1000 + 3645/1000 * y) ≤
      383/1250 * (4792/10000 + 4985/1000 * y - 2 * x) := by
  split_ifs with h
  · intro hpos
    have g2 : 8148/10000 ≤ t 2 - t 1 := hgap 2 (by norm_num) (by omega)
    have b2 : t 2 ≤ 2 + 0 := by exact_mod_cast htj 2 (by omega)
    have T := term_at134 2 (ε := 0) (T := 0) le_rfl (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) h hx0 tlow htj hgap hgapL hgapR hlam hΓu hpair hzero (hF 2) hpos
      (E := x) (e := y) (by rw [hxd]; norm_num) hyd
    have hxy : x + y ≤ 3704/10000 := by rw [hxd, hyd]; linarith
    obtain ⟨r1, r2, r3⟩ := bnd2g (by norm_num) rfl rfl hx0 hx1 (by linarith) hxy T
    exact ⟨by linarith, hxy, r1, r2, r3⟩
  · intro h0; exact absurd h0 (lt_irrefl 0)

omit hw4d hw5d hw6d hx1 in
lemma G3_factsg : 0 < (if 3 < m then F 3 else 0) → 0 ≤ y ∧ 0 ≤ z ∧ x + y ≤ 3704/10000 ∧
    (if 3 < m then F 3 else 0) ≤ 176/1000 - 38/100 * x ∧
    (if 3 < m then F 3 else 0) ≤ 536/1000 * z ∧
    (if 3 < m then F 3 else 0) * (2644108/1000000 - 18225/10000 * (x + y)) ≤
      383/1250 * (1510844/1000000 - x - 34925/10000 * (x + y)) := by
  split_ifs with h
  · intro hpos
    have g2 : 8148/10000 ≤ t 2 - t 1 := hgap 2 (by norm_num) (by omega)
    have g3 : 8148/10000 ≤ t 3 - t 2 := hgap 3 (by norm_num) (by omega)
    have g4 : 8148/10000 ≤ t 4 - t 3 := hgap 4 (by norm_num) h
    have b2 : t 2 ≤ 2 + 0 := by exact_mod_cast htj 2 (by omega)
    have b3 : t 3 ≤ 3 + 0 := by exact_mod_cast htj 3 (by omega)
    have b4 : t 4 ≤ 4 + 0 := by exact_mod_cast htj 4 h
    have h1a : 8148/10000 ≤ t 1 := by rw [hxd] at hx0; linarith
    have hy0 : 0 ≤ y := by linarith
    have hxy : x + y ≤ 3704/10000 := by rw [hxd, hyd]; linarith
    have T := term_at134 3 (ε := 0) (T := 0) le_rfl (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) h hx0 tlow htj hgap hgapL hgapR hlam hΓu hpair hzero (hF 3) hpos
      (E := x + y) (e := z) (by rw [hxd, hyd]; norm_num; linarith) hzd
    have r1 := bnd3 (by norm_num) hx0 hy0 (by linarith) T.2
    have r2 := term_core3 (tp := t 2) (d := t 3 - t 2) (dn := t 4 - t 3) (E := x + y)
      (ε := 0) (T := 0) le_rfl (by norm_num) (by norm_num) hx0
      (by rw [hxd, hyd]; ring) (by linarith) g3 g4 (by linarith) (by linarith)
      (hlam 3 h) (hΓu 3 h) (hgapR 3 (by norm_num) h) (hgapL 3 h) (hpair 3 (by norm_num) h)
      (hzero 3 h) (by rw [hF 3]; ring) hpos
    have r2' : F 3 * (2644108/1000000 - 18225/10000 * (x + y)) ≤
        383/1250 * (1510844/1000000 - x - 34925/10000 * (x + y)) := by
      linarith
    refine ⟨hy0, by linarith, hxy, ?_, r1, r2'⟩
    exact div_le_of (by linarith) r2' (by nlinarith [mul_nonneg hx0 hy0])
  · intro h0; exact absurd h0 (lt_irrefl 0)

omit hw5d hw6d hx1 in
lemma G4_factsg : 0 < (if 4 < m then F 4 else 0) → 0 ≤ y ∧ 0 ≤ z ∧ 0 ≤ w4 ∧
    (if 4 < m then F 4 else 0) ≤ 1426/10000 - 495/1000 * x - 372/1000 * (y + z) ∧
    (if 4 < m then F 4 else 0) ≤
      2368/10000 * (1294/1000 - 8148/10000 * 3 + 4985/1000 * w4 - x - (x + y + z)) ∧
    0 < 25708/10000 - 3528/10000 * 4 - x - 3492/1000 * (x + y + z) ∧
    0 < 1294/1000 - 8148/10000 * 3 + 4985/1000 * w4 - x - (x + y + z) := by
  split_ifs with h
  · intro hpos
    have g2 : 8148/10000 ≤ t 2 - t 1 := hgap 2 (by norm_num) (by omega)
    have g3 : 8148/10000 ≤ t 3 - t 2 := hgap 3 (by norm_num) (by omega)
    have g4 : 8148/10000 ≤ t 4 - t 3 := hgap 4 (by norm_num) (by omega)
    have T := term_at15 4 (ε := 0) (T := 0) le_rfl (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) h hx0 tlow htj hgap hgapL hgapR hlam hΓu hpair hzero (hF 4) hpos
      (E := x + y + z) (e := w4) (by rw [hxd, hyd, hzd]; norm_num; linarith) hw4d
    obtain ⟨r1, r2, r3, r4⟩ := bnd4g (by norm_num) rfl rfl hpos hx0 (by linarith) (by linarith)
      (by linarith) T
    exact ⟨by linarith, by linarith, by linarith, r1, r2, r3, r4⟩
  · intro h0; exact absurd h0 (lt_irrefl 0)

omit hw6d hx1 in
lemma G5_factsg : 0 < (if 5 < m then F 5 else 0) → 0 ≤ y ∧ 0 ≤ z ∧ 0 ≤ w4 ∧ 0 ≤ w5 ∧
    (if 5 < m then F 5 else 0) ≤ 924/10000 - 479/1000 * x - 365/1000 * (y + z) ∧
    0 < 25708/10000 - 3528/10000 * 5 - x - 3492/1000 * (x + y + z + w4) ∧
    0 < 1294/1000 - 8148/10000 * 4 + 4985/1000 * w5 - x - (x + y + z + w4) := by
  split_ifs with h
  · intro hpos
    have g2 : 8148/10000 ≤ t 2 - t 1 := hgap 2 (by norm_num) (by omega)
    have g3 : 8148/10000 ≤ t 3 - t 2 := hgap 3 (by norm_num) (by omega)
    have g4 : 8148/10000 ≤ t 4 - t 3 := hgap 4 (by norm_num) (by omega)
    have g5 : 8148/10000 ≤ t 5 - t 4 := hgap 5 (by norm_num) (by omega)
    have T := term_at15 5 (ε := 0) (T := 0) le_rfl (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) h hx0 tlow htj hgap hgapL hgapR hlam hΓu hpair hzero (hF 5) hpos
      (E := x + y + z + w4) (e := w5) (by rw [hxd, hyd, hzd, hw4d]; norm_num; linarith) hw5d
    obtain ⟨r1, r2, r3⟩ := bnd5g (by norm_num) rfl rfl hx0 (by linarith) (by linarith)
      (by linarith) T
    exact ⟨by linarith, by linarith, by linarith, by linarith, r1, r2, r3⟩
  · intro h0; exact absurd h0 (lt_irrefl 0)

omit hx1 in
lemma G6_factsg : 0 < (if 6 < m then F 6 else 0) → 0 ≤ y ∧ 0 ≤ z ∧ 0 ≤ w4 ∧ 0 ≤ w5 ∧
    (if 6 < m then F 6 else 0) ≤ 49/1000 ∧
    0 < 25708/10000 - 3528/10000 * 6 - x - 3492/1000 * (x + y + z + w4 + w5) := by
  split_ifs with h
  · intro hpos
    have g2 : 8148/10000 ≤ t 2 - t 1 := hgap 2 (by norm_num) (by omega)
    have g3 : 8148/10000 ≤ t 3 - t 2 := hgap 3 (by norm_num) (by omega)
    have g4 : 8148/10000 ≤ t 4 - t 3 := hgap 4 (by norm_num) (by omega)
    have g5 : 8148/10000 ≤ t 5 - t 4 := hgap 5 (by norm_num) (by omega)
    have g6 : 8148/10000 ≤ t 6 - t 5 := hgap 6 (by norm_num) (by omega)
    have T := term_at15 6 (ε := 0) (T := 0) le_rfl (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) h hx0 tlow htj hgap hgapL hgapR hlam hΓu hpair hzero (hF 6) hpos
      (E := x + y + z + w4 + w5) (e := w6)
      (by rw [hxd, hyd, hzd, hw4d, hw5d]; norm_num; linarith) hw6d
    obtain ⟨r1, r2⟩ := bnd6g (by norm_num) rfl rfl hx0 (by linarith) (by linarith)
      (by linarith) (by linarith) T.1
    exact ⟨by linarith, by linarith, by linarith, by linarith, r1, r2⟩
  · intro h0; exact absurd h0 (lt_irrefl 0)

omit hx1 in
lemma G7_factsg : 0 < (if 7 < m then F 7 else 0) → 0 ≤ y ∧ 0 ≤ z ∧ 0 ≤ w4 ∧ 0 ≤ w5 ∧
    0 ≤ w6 ∧ (if 7 < m then F 7 else 0) ≤ 11/1000 ∧
    0 < 25708/10000 - 3528/10000 * 7 - x - 3492/1000 * (x + y + z + w4 + w5 + w6) := by
  split_ifs with h
  · intro hpos
    have g2 : 8148/10000 ≤ t 2 - t 1 := hgap 2 (by norm_num) (by omega)
    have g3 : 8148/10000 ≤ t 3 - t 2 := hgap 3 (by norm_num) (by omega)
    have g4 : 8148/10000 ≤ t 4 - t 3 := hgap 4 (by norm_num) (by omega)
    have g5 : 8148/10000 ≤ t 5 - t 4 := hgap 5 (by norm_num) (by omega)
    have g6 : 8148/10000 ≤ t 6 - t 5 := hgap 6 (by norm_num) (by omega)
    have g7 : 8148/10000 ≤ t 7 - t 6 := hgap 7 (by norm_num) (by omega)
    have T := term_at15 7 (ε := 0) (T := 0) le_rfl (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) h hx0 tlow htj hgap hgapL hgapR hlam hΓu hpair hzero (hF 7) hpos
      (E := x + y + z + w4 + w5 + w6) (e := t 7 - t 6 - 8148/10000)
      (by rw [hxd, hyd, hzd, hw4d, hw5d, hw6d]; norm_num; linarith) rfl
    obtain ⟨r1, r2⟩ := bnd7g (by norm_num) rfl rfl hx0 (by linarith) (by linarith)
      (by linarith) (by linarith) (by linarith) T.1
    exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, r1, r2⟩
  · intro h0; exact absurd h0 (lt_irrefl 0)

end GfactsG

/-! ### The terms `F_2, …, F_5` and `F_j`, `j ≥ 6`, in the local setting -/

section GfactsL

variable {m : ℕ} {t u lam Γ ℓ br P0 P1 pp F : ℕ → ℝ} {x y z w4 w5 : ℝ}
  (hxd : x = t 1 - 8148/10000) (hyd : y = t 2 - t 1 - 8148/10000)
  (hzd : z = t 3 - t 2 - 8148/10000) (hw4d : w4 = t 4 - t 3 - 8148/10000)
  (hw5d : w5 = t 5 - t 4 - 8148/10000)
  (hx0 : 148/1000 ≤ x) (hx1 : x ≤ 2692/10000)
  (tlow : ∀ i, i ≤ m → 8148/10000 * (i:ℝ) ≤ t i)
  (tlow2 : ∀ i, 1 ≤ i → i ≤ m → t 1 + 8148/10000 * ((i:ℝ) - 1) ≤ t i)
  (htj : ∀ i, i ≤ m → t i ≤ i + 84/1000)
  (hgap : ∀ i, 1 ≤ i → i ≤ m → 8148/10000 ≤ t i - t (i - 1))
  (hgapL : ∀ i, i < m → 414/1000 + 1671/10000 * u i ≤ t (i + 1) - t i)
  (hgapR : ∀ i, 1 ≤ i → i < m → 414/1000 + 1671/10000 * u i ≤ t i - t (i - 1))
  (hlam : ∀ i, i < m → 0 ≤ lam i)
  (hΓu : ∀ i, i < m → Γ i ≤ lam i * u i)
  (hpair : ∀ i, 1 ≤ i → i < m → 0 < lam i →
      1 ≤ ℓ i ∧ 48/100 + 182/1000 * ℓ i ≤ t i - t (i - 1) ∧ 0 ≤ pp i ∧ pp i ≤ 383/1250 ∧
      Γ i - lam i * (t i - t (i - 1)) ≤ pp i + lam i * br i ∧
      0 ≤ P1 i ∧ br i ≤ 383/1250 * ℓ i - P0 i - P1 i ∧
      (∀ k : ℕ, 383/1250 * ℓ i - P0 i ≤ (t i - t (i - 1)) + Ck k (ℓ i)) ∧
      (∀ k : ℕ, 1 ≤ k → -P1 i ≤ (t i - t (i - 1)) + Hk k (ℓ i)))
  (hzero : ∀ i, i < m → lam i = 0 → Γ i = 0)
  (hF : ∀ j, F j = Γ j - lam j * (t j + (29/100 + x)))
include hxd hyd hzd hw4d hw5d hx0 hx1 tlow tlow2 htj hgap hgapL hgapR hlam hΓu hpair hzero hF

omit hyd hzd hw4d hw5d hx1 tlow hgap hpair hzero in
lemma F_negl : ∀ j, 6 ≤ j → j < m → F j ≤ 0 := by
  intro j hj6 hjm
  have hR := hgapR j (by omega) hjm
  have hL := hgapL j hjm
  have hT1 : t (j + 1) ≤ (j:ℝ) + 1 + 84/1000 := by
    have := htj (j + 1) hjm
    push_cast at this
    exact this
  have htl : t 1 + 8148/10000 * ((j:ℝ) - 2) ≤ t (j - 1) := by
    have := tlow2 (j - 1) (by omega) (by omega)
    rw [Nat.cast_sub (by omega : 1 ≤ j), Nat.cast_one] at this
    linarith
  have hj6' : (6:ℝ) ≤ j := by exact_mod_cast hj6
  have hu : u j - t j - (29/100 + x) ≤ 0 := by linarith
  have := mul_le_mul_of_nonneg_left hu (hlam j hjm)
  rw [hF]
  nlinarith [hΓu j hjm]

omit hzd hw4d hw5d tlow2 hx1 in
lemma G2_factsl : 0 < (if 2 < m then F 2 else 0) → 0 ≤ y ∧ x + y ≤ 4544/10000 ∧
    (if 2 < m then F 2 else 0) ≤ 292/1000 - 578/1000 * x ∧
    (if 2 < m then F 2 else 0) ≤ 1355/10000 + 462/1000 * y - 207/1000 * x ∧
    (if 2 < m then F 2 else 0) * (1294/1000 + 3645/1000 * y) ≤
      383/1250 * (4792/10000 + 4985/1000 * y - 2 * x) := by
  split_ifs with h
  · intro hpos
    have g2 : 8148/10000 ≤ t 2 - t 1 := hgap 2 (by norm_num) (by omega)
    have b2 : t 2 ≤ 2 + 84/1000 := by exact_mod_cast htj 2 (by omega)
    have T := term_at134 2 (ε := 84/1000) (T := 21/100) (by norm_num) le_rfl (by norm_num)
      (by norm_num) (by norm_num) h (by linarith) tlow htj hgap hgapL hgapR hlam hΓu hpair
      hzero (hF 2) hpos (E := x) (e := y) (by rw [hxd]; norm_num) hyd
    have hxy : x + y ≤ 4544/10000 := by rw [hxd, hyd]; linarith
    obtain ⟨r1, r2, r3⟩ := bnd2l (by norm_num) rfl rfl (by linarith) (by linarith) hxy T
    exact ⟨by linarith, hxy, r1, r2, r3⟩
  · intro h0; exact absurd h0 (lt_irrefl 0)

omit hw4d hw5d tlow2 hx1 in
lemma G3_factsl : 0 < (if 3 < m then F 3 else 0) → 0 ≤ y ∧ 0 ≤ z ∧ x + y ≤ 4544/10000 ∧
    (if 3 < m then F 3 else 0) ≤ 13/100 ∧
    (if 3 < m then F 3 else 0) ≤ 536/1000 * z ∧
    (if 3 < m then F 3 else 0) * (2797198/1000000 - 18225/10000 * (x + y)) ≤
      383/1250 * (1720214/1000000 - x - 34925/10000 * (x + y)) := by
  split_ifs with h
  · intro hpos
    have g2 : 8148/10000 ≤ t 2 - t 1 := hgap 2 (by norm_num) (by omega)
    have g3 : 8148/10000 ≤ t 3 - t 2 := hgap 3 (by norm_num) (by omega)
    have g4 : 8148/10000 ≤ t 4 - t 3 := hgap 4 (by norm_num) h
    have b2 : t 2 ≤ 2 + 84/1000 := by exact_mod_cast htj 2 (by omega)
    have b3 : t 3 ≤ 3 + 84/1000 := by exact_mod_cast htj 3 (by omega)
    have b4 : t 4 ≤ 4 + 84/1000 := by exact_mod_cast htj 4 h
    have h1a : 8148/10000 ≤ t 1 := by rw [hxd] at hx0; linarith
    have hy0 : 0 ≤ y := by linarith
    have hxy : x + y ≤ 4544/10000 := by rw [hxd, hyd]; linarith
    have T := term_at134 3 (ε := 84/1000) (T := 21/100) (by norm_num) le_rfl (by norm_num)
      (by norm_num) (by norm_num) h (by linarith) tlow htj hgap hgapL hgapR hlam hΓu hpair
      hzero (hF 3) hpos (E := x + y) (e := z) (by rw [hxd, hyd]; norm_num; linarith) hzd
    have r1 := bnd3 (by norm_num) (by linarith) hy0 (by linarith) T.2
    have r2 := term_core3 (tp := t 2) (d := t 3 - t 2) (dn := t 4 - t 3) (E := x + y)
      (x := x) (ε := 84/1000) (T := 21/100) (by norm_num) le_rfl (by norm_num) (by linarith)
      (by rw [hxd, hyd]; ring) (by linarith) g3 g4 (by linarith) (by linarith)
      (hlam 3 h) (hΓu 3 h) (hgapR 3 (by norm_num) h) (hgapL 3 h) (hpair 3 (by norm_num) h)
      (hzero 3 h) (by rw [hF 3]; ring) hpos
    have r2' : F 3 * (2797198/1000000 - 18225/10000 * (x + y)) ≤
        383/1250 * (1720214/1000000 - x - 34925/10000 * (x + y)) := by
      linarith
    refine ⟨hy0, by linarith, hxy, ?_, r1, r2'⟩
    exact div_le_of (by linarith) r2' (by linarith)
  · intro h0; exact absurd h0 (lt_irrefl 0)

omit hw5d tlow2 hx1 in
lemma G4_factsl : 0 < (if 4 < m then F 4 else 0) → 0 ≤ y ∧ 0 ≤ z ∧ 0 ≤ w4 ∧
    (if 4 < m then F 4 else 0) ≤ 1502/10000 - 369/1000 * (x + y + z) ∧
    0 < 25708/10000 - 3528/10000 * 4 + 21/100 - x - 3492/1000 * (x + y + z) ∧
    0 < 1294/1000 - 8148/10000 * 3 + 4985/1000 * w4 - x - (x + y + z) := by
  split_ifs with h
  · intro hpos
    have g2 : 8148/10000 ≤ t 2 - t 1 := hgap 2 (by norm_num) (by omega)
    have g3 : 8148/10000 ≤ t 3 - t 2 := hgap 3 (by norm_num) (by omega)
    have g4 : 8148/10000 ≤ t 4 - t 3 := hgap 4 (by norm_num) (by omega)
    have T := term_at15 4 (ε := 84/1000) (T := 21/100) (by norm_num) le_rfl (by norm_num)
      (by norm_num) (by norm_num) h (by linarith) tlow htj hgap hgapL hgapR hlam hΓu hpair
      hzero (hF 4) hpos (E := x + y + z) (e := w4)
      (by rw [hxd, hyd, hzd]; norm_num; linarith) hw4d
    obtain ⟨r1, r2, r3⟩ := bnd4l (by norm_num) rfl rfl hpos hx0 (by linarith) (by linarith)
      (by linarith) T
    exact ⟨by linarith, by linarith, by linarith, r1, r2, r3⟩
  · intro h0; exact absurd h0 (lt_irrefl 0)

omit tlow2 hx1 in
lemma G5_factsl : 0 < (if 5 < m then F 5 else 0) → 0 ≤ y ∧ 0 ≤ z ∧ 0 ≤ w4 ∧ 0 ≤ w5 ∧
    (if 5 < m then F 5 else 0) ≤ 995/10000 - 362/1000 * (x + y + z + w4) ∧
    0 < 25708/10000 - 3528/10000 * 5 + 21/100 - x - 3492/1000 * (x + y + z + w4) ∧
    0 < 1294/1000 - 8148/10000 * 4 + 4985/1000 * w5 - x - (x + y + z + w4) := by
  split_ifs with h
  · intro hpos
    have g2 : 8148/10000 ≤ t 2 - t 1 := hgap 2 (by norm_num) (by omega)
    have g3 : 8148/10000 ≤ t 3 - t 2 := hgap 3 (by norm_num) (by omega)
    have g4 : 8148/10000 ≤ t 4 - t 3 := hgap 4 (by norm_num) (by omega)
    have g5 : 8148/10000 ≤ t 5 - t 4 := hgap 5 (by norm_num) (by omega)
    have T := term_at15 5 (ε := 84/1000) (T := 21/100) (by norm_num) le_rfl (by norm_num)
      (by norm_num) (by norm_num) h (by linarith) tlow htj hgap hgapL hgapR hlam hΓu hpair
      hzero (hF 5) hpos (E := x + y + z + w4) (e := w5)
      (by rw [hxd, hyd, hzd, hw4d]; norm_num; linarith) hw5d
    obtain ⟨r1, r2, r3⟩ := bnd5l (by norm_num) rfl rfl hpos hx0 (by linarith) (by linarith)
      (by linarith) T
    exact ⟨by linarith, by linarith, by linarith, by linarith, r1, r2, r3⟩
  · intro h0; exact absurd h0 (lt_irrefl 0)

end GfactsL

/-- Section 2, global case: the weighted count (7) together with (3), (8), (9), (9') and the
reversed cut of `Γ_0` on the pair `(m-1, m)` forces `M < 0.812`.  Here `t j = h_m - h_{m-j}`,
`u j = w_{m-j}`, `lam j = λ_j`, `Γ j = Γ_j`, and for `j ≥ 1` with `λ_j > 0`, `ℓ j`,
`pp j = Pr(b ◁ a)`, `P0 j = Pr(B > 0)`, `P1 j = Pr(B > 1)` and `br j = qℓ - E B` refer to the
pair `(a, b) = (m-j, m-j+1)`. -/
theorem displacement_numeric (m : ℕ) (hm : 1 ≤ m) (M : ℝ) (t u lam Γ ℓ br P0 P1 pp : ℕ → ℝ)
    (ht0 : t 0 = 0) (htj : ∀ j, j ≤ m → t j ≤ j)
    (hgap : ∀ j, 1 ≤ j → j ≤ m → 8148/10000 ≤ t j - t (j - 1))
    (hu0 : 1 ≤ u 0)
    (hgapL : ∀ j, j < m → 414/1000 + 1671/10000 * u j ≤ t (j + 1) - t j)
    (hgapR : ∀ j, 1 ≤ j → j < m → 414/1000 + 1671/10000 * u j ≤ t j - t (j - 1))
    (hlam : ∀ j, j < m → 0 ≤ lam j) (hsum : ∑ j ∈ Finset.range m, lam j = 1)
    (hΓ1 : ∀ j, j < m → Γ j ≤ 1) (hΓu : ∀ j, j < m → Γ j ≤ lam j * u j)
    (hpair : ∀ j, 1 ≤ j → j < m → 0 < lam j →
      1 ≤ ℓ j ∧ 48/100 + 182/1000 * ℓ j ≤ t j - t (j - 1) ∧
      0 ≤ pp j ∧ pp j ≤ 383/1250 ∧
      Γ j - lam j * (t j - t (j - 1)) ≤ pp j + lam j * br j ∧
      0 ≤ P1 j ∧ br j ≤ 383/1250 * ℓ j - P0 j - P1 j ∧
      (∀ k : ℕ, 383/1250 * ℓ j - P0 j ≤ (t j - t (j - 1)) + Ck k (ℓ j)) ∧
      (∀ k : ℕ, 1 ≤ k → -P1 j ≤ (t j - t (j - 1)) + Hk k (ℓ j)))
    (hrev : 2 ≤ m → 0 < lam 1 → Γ 0 ≤ 1 - pp 1 + lam 0 * (pp 1 * ℓ 1))
    (hzero : ∀ j, j < m → lam j = 0 → Γ j = 0)
    (h7 : M + 1 ≤ ∑ j ∈ Finset.range m, (Γ j - lam j * t j)) :
    M < 812/1000 := by
  have tlow : ∀ j, j ≤ m → 8148/10000 * (j:ℝ) ≤ t j := by
    intro j
    induction j with
    | zero => intro _; simp [ht0]
    | succ n ih =>
      intro hn
      have h1 := hgap (n + 1) (by omega) hn
      have h2 := ih (by omega)
      rw [Nat.add_sub_cancel] at h1
      push_cast
      linarith
  have htj0 : ∀ i, i ≤ m → t i ≤ i + 0 := fun i hi => by simpa using htj i hi
  have hm0 : 0 < m := hm
  obtain ⟨x, hxd⟩ : ∃ x : ℝ, x = t 1 - 8148/10000 := ⟨_, rfl⟩
  obtain ⟨y, hyd⟩ : ∃ y : ℝ, y = t 2 - t 1 - 8148/10000 := ⟨_, rfl⟩
  obtain ⟨z, hzd⟩ : ∃ z : ℝ, z = t 3 - t 2 - 8148/10000 := ⟨_, rfl⟩
  obtain ⟨w4, hw4d⟩ : ∃ w : ℝ, w = t 4 - t 3 - 8148/10000 := ⟨_, rfl⟩
  obtain ⟨w5, hw5d⟩ : ∃ w : ℝ, w = t 5 - t 4 - 8148/10000 := ⟨_, rfl⟩
  obtain ⟨w6, hw6d⟩ : ∃ w : ℝ, w = t 6 - t 5 - 8148/10000 := ⟨_, rfl⟩
  have h1a : 8148/10000 ≤ t 1 := by
    have := hgap 1 le_rfl hm
    rw [show (1:ℕ) - 1 = 0 from rfl, ht0, sub_zero] at this
    exact this
  have h1b : t 1 ≤ 1 := by exact_mod_cast htj 1 hm
  have hx0 : 0 ≤ x := by rw [hxd]; linarith
  have hx1 : x ≤ 1852/10000 := by rw [hxd]; linarith
  have ht1 : t 1 = 8148/10000 + x := by rw [hxd]; ring
  obtain ⟨F, hF⟩ : ∃ F : ℕ → ℝ, ∀ j, F j = Γ j - lam j * (t j + (29/100 + x)) :=
    ⟨_, fun _ => rfl⟩
  have hsumF : ∑ j ∈ Finset.range m, (Γ j - lam j * t j) =
      (29/100 + x) + ∑ j ∈ Finset.range m, F j := by
    have : ∑ j ∈ Finset.range m, F j = ∑ j ∈ Finset.range m, (Γ j - lam j * t j)
        - (29/100 + x) * ∑ j ∈ Finset.range m, lam j := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl (fun j _ => by rw [hF]; ring)
    rw [this, hsum]; ring
  have hneg := F_negg hx0 tlow htj0 hgapL hgapR hlam hΓu hF
  have hred : ∑ j ∈ Finset.range m, F j ≤
      ∑ j ∈ Finset.range 8, (if j < m then F j else 0) := by
    calc ∑ j ∈ Finset.range m, F j
        ≤ ∑ j ∈ Finset.range m, (if j < 8 then F j else 0) := by
          apply Finset.sum_le_sum
          intro j hj
          rw [Finset.mem_range] at hj
          split_ifs with h
          · exact le_rfl
          · exact hneg j (by omega) hj
      _ = ∑ j ∈ Finset.range 8, (if j < m then F j else 0) := by
          rw [← Finset.sum_filter, ← Finset.sum_filter]
          apply Finset.sum_congr _ (fun _ _ => rfl)
          ext j
          simp only [Finset.mem_filter, Finset.mem_range]
          omega
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at hred
  simp only [hm0, ↓reduceIte] at hred
  have hF0 : F 0 = Γ 0 - lam 0 * (29/100 + x) := by rw [hF, ht0, zero_add]
  have hB : (29/100 + x) + F 0 - 1 + (if 1 < m then F 1 else 0) ≤ 4595/10000 + 96/100 * x := by
    by_cases h1m : 1 < m
    · rw [if_pos h1m]
      have hp1 : 0 < lam 1 → 1 ≤ ℓ 1 ∧ 48/100 + 182/1000 * ℓ 1 ≤ 8148/10000 + x ∧
          0 ≤ pp 1 ∧ pp 1 ≤ 383/1250 ∧
          Γ 1 - lam 1 * (8148/10000 + x) ≤ pp 1 + lam 1 * br 1 ∧ 0 ≤ P1 1 ∧
          br 1 ≤ 383/1250 * ℓ 1 - P0 1 - P1 1 ∧
          (∀ k : ℕ, 383/1250 * ℓ 1 - P0 1 ≤ (8148/10000 + x) + Ck k (ℓ 1)) ∧
          (∀ k : ℕ, 1 ≤ k → -P1 1 ≤ (8148/10000 + x) + Hk k (ℓ 1)) := by
        intro h
        have := hpair 1 le_rfl h1m h
        rw [show (1:ℕ) - 1 = 0 from rfl, ht0, sub_zero, ht1] at this
        exact this
      have hg0 : 414/1000 + 1671/10000 * u 0 ≤ 8148/10000 + x := by
        have := hgapL 0 hm0
        rw [zero_add, ht0, sub_zero, ht1] at this
        exact this
      have hg1 : 414/1000 + 1671/10000 * u 1 ≤ 8148/10000 + x := by
        have := hgapR 1 le_rfl h1m
        rw [show (1:ℕ) - 1 = 0 from rfl, ht0, sub_zero, ht1] at this
        exact this
      have := F01_global hx0 hx1 hu0 hg0 hg1 (hlam 0 hm0) (hlam 1 h1m) (hΓ1 0 hm0)
        (hΓu 0 hm0) (hΓu 1 h1m) (hzero 1 h1m) hp1 (fun h => hrev (by omega) h)
      rw [hF 1, hF0, ht1]
      linarith
    · rw [if_neg h1m, hF0]
      nlinarith [mul_nonneg (hlam 0 hm0) (by linarith : (0:ℝ) ≤ 29/100 + x), hΓ1 0 hm0]
  have hG2 := G2_factsg hxd hyd hx0 hx1 tlow htj0 hgap hgapL hgapR hlam hΓu hpair hzero hF
  have hG3 := G3_factsg hxd hyd hzd hx0 tlow htj0 hgap hgapL hgapR hlam hΓu hpair hzero hF
  have hG4 := G4_factsg hxd hyd hzd hw4d hx0 tlow htj0 hgap hgapL hgapR hlam hΓu hpair hzero hF
  have hG5 := G5_factsg hxd hyd hzd hw4d hw5d hx0 tlow htj0 hgap hgapL hgapR hlam hΓu hpair
    hzero hF
  have hG6 := G6_factsg hxd hyd hzd hw4d hw5d hw6d hx0 tlow htj0 hgap hgapL hgapR hlam hΓu
    hpair hzero hF
  have hG7 := G7_factsg hxd hyd hzd hw4d hw5d hw6d hx0 tlow htj0 hgap hgapL hgapR hlam hΓu
    hpair hzero hF
  have hM : M ≤ 4595/10000 + 96/100 * x + (if 2 < m then F 2 else 0)
      + (if 3 < m then F 3 else 0) + (if 4 < m then F 4 else 0)
      + (if 5 < m then F 5 else 0) + (if 6 < m then F 6 else 0)
      + (if 7 < m then F 7 else 0) := by
    rw [hsumF] at h7
    linarith
  have h23 : 0 < (if 2 < m then F 2 else 0) → 0 < (if 3 < m then F 3 else 0) →
      4595/10000 + 96/100 * x + (if 2 < m then F 2 else 0) + (if 3 < m then F 3 else 0)
        < 812/1000 := by
    intro p2 p3
    obtain ⟨hy, hxy, _, _, c2⟩ := hG2 p2
    obtain ⟨_, _, _, _, _, c3⟩ := hG3 p3
    exact comb23g hx0 hx1 hy hxy c2 c3
  refine final_combg hM hx0 hx1 ?_ ?_ h23 hG4 hG5 hG6 hG7
  · intro p2
    obtain ⟨hy, _, a, b, _⟩ := hG2 p2
    exact ⟨hy, a, b⟩
  · intro p3
    obtain ⟨hy, hz, _, a, b, _⟩ := hG3 p3
    exact ⟨hy, hz, a, b⟩

/-- Section 2, local case (`ε = .084`): for a label `m` with `Δ = m - h_m ≥ .73` and `M < .812`
one has `t_j ≤ j + .084`; together with the two conditions (9a) on `x = e_1` and `F_0`, the
weighted count (7) forces `Δ < .73`. -/
theorem displacement_local (m : ℕ) (hm : 1 ≤ m) (Δ : ℝ) (t u lam Γ ℓ br P0 P1 pp : ℕ → ℝ)
    (ht0 : t 0 = 0) (htj : ∀ j, j ≤ m → t j ≤ j + 84/1000)
    (hgap : ∀ j, 1 ≤ j → j ≤ m → 8148/10000 ≤ t j - t (j - 1))
    (hu0 : 1 ≤ u 0)
    (hgapL : ∀ j, j < m → 414/1000 + 1671/10000 * u j ≤ t (j + 1) - t j)
    (hgapR : ∀ j, 1 ≤ j → j < m → 414/1000 + 1671/10000 * u j ≤ t j - t (j - 1))
    (hlam : ∀ j, j < m → 0 ≤ lam j) (hsum : ∑ j ∈ Finset.range m, lam j = 1)
    (hΓ1 : ∀ j, j < m → Γ j ≤ 1) (hΓu : ∀ j, j < m → Γ j ≤ lam j * u j)
    (hpair : ∀ j, 1 ≤ j → j < m → 0 < lam j →
      1 ≤ ℓ j ∧ 48/100 + 182/1000 * ℓ j ≤ t j - t (j - 1) ∧
      0 ≤ pp j ∧ pp j ≤ 383/1250 ∧
      Γ j - lam j * (t j - t (j - 1)) ≤ pp j + lam j * br j ∧
      0 ≤ P1 j ∧ br j ≤ 383/1250 * ℓ j - P0 j - P1 j ∧
      (∀ k : ℕ, 383/1250 * ℓ j - P0 j ≤ (t j - t (j - 1)) + Ck k (ℓ j)) ∧
      (∀ k : ℕ, 1 ≤ k → -P1 j ≤ (t j - t (j - 1)) + Hk k (ℓ j)))
    (hzero : ∀ j, j < m → lam j = 0 → Γ j = 0)
    (hx : 148/1000 ≤ t 1 - t 0 - 8148/10000)
    (hF0 : Γ 0 - lam 0 * (29/100 + (t 1 - t 0 - 8148/10000)) ≤
      261/1000 * (2 + Δ - (29/100 + (t 1 - t 0 - 8148/10000))) + 14/100)
    (h7 : Δ + 1 ≤ ∑ j ∈ Finset.range m, (Γ j - lam j * t j)) :
    Δ < 73/100 := by
  have tlow : ∀ j, j ≤ m → 8148/10000 * (j:ℝ) ≤ t j := by
    intro j
    induction j with
    | zero => intro _; simp [ht0]
    | succ n ih =>
      intro hn
      have h1 := hgap (n + 1) (by omega) hn
      have h2 := ih (by omega)
      rw [Nat.add_sub_cancel] at h1
      push_cast
      linarith
  have tlow2 : ∀ j, 1 ≤ j → j ≤ m → t 1 + 8148/10000 * ((j:ℝ) - 1) ≤ t j := by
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
  have hm0 : 0 < m := hm
  obtain ⟨x, hxd⟩ : ∃ x : ℝ, x = t 1 - 8148/10000 := ⟨_, rfl⟩
  obtain ⟨y, hyd⟩ : ∃ y : ℝ, y = t 2 - t 1 - 8148/10000 := ⟨_, rfl⟩
  obtain ⟨z, hzd⟩ : ∃ z : ℝ, z = t 3 - t 2 - 8148/10000 := ⟨_, rfl⟩
  obtain ⟨w4, hw4d⟩ : ∃ w : ℝ, w = t 4 - t 3 - 8148/10000 := ⟨_, rfl⟩
  obtain ⟨w5, hw5d⟩ : ∃ w : ℝ, w = t 5 - t 4 - 8148/10000 := ⟨_, rfl⟩
  have hx0 : 148/1000 ≤ x := by rw [hxd]; rw [ht0, sub_zero] at hx; linarith
  have h1a : 8148/10000 ≤ t 1 := by
    have := hgap 1 le_rfl hm
    rw [show (1:ℕ) - 1 = 0 from rfl, ht0, sub_zero] at this
    exact this
  have hx1 : x ≤ 2692/10000 := by
    have := htj 1 hm
    rw [hxd]; push_cast at this; linarith
  have ht1 : t 1 = 8148/10000 + x := by rw [hxd]; ring
  obtain ⟨F, hF⟩ : ∃ F : ℕ → ℝ, ∀ j, F j = Γ j - lam j * (t j + (29/100 + x)) :=
    ⟨_, fun _ => rfl⟩
  have hsumF : ∑ j ∈ Finset.range m, (Γ j - lam j * t j) =
      (29/100 + x) + ∑ j ∈ Finset.range m, F j := by
    have : ∑ j ∈ Finset.range m, F j = ∑ j ∈ Finset.range m, (Γ j - lam j * t j)
        - (29/100 + x) * ∑ j ∈ Finset.range m, lam j := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl (fun j _ => by rw [hF]; ring)
    rw [this, hsum]; ring
  have hneg := F_negl hxd hx0 tlow2 htj hgapL hgapR hlam hΓu hF
  have hred : ∑ j ∈ Finset.range m, F j ≤
      ∑ j ∈ Finset.range 6, (if j < m then F j else 0) := by
    calc ∑ j ∈ Finset.range m, F j
        ≤ ∑ j ∈ Finset.range m, (if j < 6 then F j else 0) := by
          apply Finset.sum_le_sum
          intro j hj
          rw [Finset.mem_range] at hj
          split_ifs with h
          · exact le_rfl
          · exact hneg j (by omega) hj
      _ = ∑ j ∈ Finset.range 6, (if j < m then F j else 0) := by
          rw [← Finset.sum_filter, ← Finset.sum_filter]
          apply Finset.sum_congr _ (fun _ _ => rfl)
          ext j
          simp only [Finset.mem_filter, Finset.mem_range]
          omega
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at hred
  simp only [hm0, ↓reduceIte] at hred
  have hF0e : F 0 = Γ 0 - lam 0 * (29/100 + x) := by rw [hF, ht0, zero_add]
  have hx' : t 1 - t 0 - 8148/10000 = x := by rw [ht0, hxd]; ring
  rw [hx'] at hx hF0
  have hG1 : (if 1 < m then F 1 else 0) ≤ 383/1250 + 104/10000 := by
    by_cases h1m : 1 < m
    · rw [if_pos h1m]
      have hp1' : 0 < lam 1 → 1 ≤ ℓ 1 ∧ 48/100 + 182/1000 * ℓ 1 ≤ 8148/10000 + x ∧
          0 ≤ pp 1 ∧ pp 1 ≤ 383/1250 ∧
          Γ 1 - lam 1 * (8148/10000 + x) ≤ pp 1 + lam 1 * br 1 ∧ 0 ≤ P1 1 ∧
          br 1 ≤ 383/1250 * ℓ 1 - P0 1 - P1 1 ∧
          (∀ k : ℕ, 383/1250 * ℓ 1 - P0 1 ≤ (8148/10000 + x) + Ck k (ℓ 1)) ∧
          (∀ k : ℕ, 1 ≤ k → -P1 1 ≤ (8148/10000 + x) + Hk k (ℓ 1)) := by
        intro h
        have := hpair 1 le_rfl h1m h
        rw [show (1:ℕ) - 1 = 0 from rfl, ht0, sub_zero, ht1] at this
        exact this
      have := F1_local (by linarith) hx1 (hΓ1 1 h1m) (hlam 1 h1m) (hzero 1 h1m) hp1'
      rw [hF 1, ht1]
      exact this
    · rw [if_neg h1m]; norm_num
  have hG2 := G2_factsl hxd hyd hx0 tlow htj hgap hgapL hgapR hlam hΓu hpair hzero hF
  have hG3 := G3_factsl hxd hyd hzd hx0 tlow htj hgap hgapL hgapR hlam hΓu hpair hzero hF
  have hG4 := G4_factsl hxd hyd hzd hw4d hx0 tlow htj hgap hgapL hgapR hlam hΓu hpair hzero hF
  have hG5 := G5_factsl hxd hyd hzd hw4d hw5d hx0 tlow htj hgap hgapL hgapR hlam hΓu hpair
    hzero hF
  have h23 : 0 < (if 2 < m then F 2 else 0) → 0 < (if 3 < m then F 3 else 0) →
      739/1000 * x + (if 2 < m then F 2 else 0) + (if 3 < m then F 3 else 0) < 346/1000 := by
    intro p2 p3
    obtain ⟨hy, hxy, _, _, c2⟩ := hG2 p2
    obtain ⟨_, _, _, _, _, c3⟩ := hG3 p3
    exact comb23l hx0 hx1 hy hxy c2 c3
  have hfin := final_combl hx0 hx1 (fun p2 => by
      obtain ⟨hy, _, a, b, _⟩ := hG2 p2
      exact ⟨hy, a, b⟩) (fun p3 => by
      obtain ⟨hy, hz, _, a, b, _⟩ := hG3 p3
      exact ⟨hy, hz, a, b⟩) h23 hG4 hG5
  rw [hsumF] at h7
  linarith

end OneThird
