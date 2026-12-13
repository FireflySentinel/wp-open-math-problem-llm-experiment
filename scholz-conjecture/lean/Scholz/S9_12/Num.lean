module

public import Mathlib

@[expose] public section

/-!
# 第 9–12 节的数值记号

记 `λ = log₂ q`，`Z = 2^1000`。正文 (30) 为
`Z^100 < λ / 10^6` 与 `Z^100 (1+λ)^100 < q^{1/1000}`。

为了把 `q^{2.03}` 这类实数次幂写成自然数次幂，记 `T = q^{1/100000}`，则 `q = T^100000`，
`q^{2.03} = T^203000`。由 (30) 的第二式得 `Z (1+λ) < T`。
-/

namespace Scholz.S9_12

/-- λ = log₂ q。 -/
noncomputable def lam (q : ℕ) : ℝ := Real.logb 2 q

/-- T = q^{1/100000}。 -/
noncomputable def Tq (q : ℕ) : ℝ := (q : ℝ) ^ ((1 : ℝ) / 100000)

/-- 正文 (30) 的第二式。 -/
def H30 (q : ℕ) : Prop :=
  ((2 : ℝ) ^ 1000) ^ 100 * (1 + lam q) ^ 100 < (q : ℝ) ^ ((1 : ℝ) / 1000)

section
variable {q : ℕ}

lemma one_le_q (h : H30 q) : 1 ≤ q := by
  by_contra hq
  have hq0 : q = 0 := by omega
  unfold H30 lam at h
  rw [hq0] at h
  simp at h
  have : (0 : ℝ) < ((2 : ℝ) ^ 1000) ^ 100 := by positivity
  exact lt_asymm this h

lemma lam_nonneg (h : H30 q) : 0 ≤ lam q := by
  unfold lam
  apply Real.logb_nonneg (by norm_num)
  exact_mod_cast one_le_q h

lemma Tq_pos (h : H30 q) : 0 < Tq q := by
  unfold Tq
  apply Real.rpow_pos_of_pos
  exact_mod_cast one_le_q h

lemma Tq_pow (h : H30 q) : (Tq q) ^ 100000 = (q : ℝ) := by
  unfold Tq
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
  norm_num

lemma q_rpow_1000 (h : H30 q) : (q : ℝ) ^ ((1 : ℝ) / 1000) = (Tq q) ^ 100 := by
  unfold Tq
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
  norm_num

/-- `Z (1+λ) < T`。 -/
lemma Z_lt_Tq (h : H30 q) : (2 : ℝ) ^ 1000 * (1 + lam q) < Tq q := by
  have h' := h
  unfold H30 at h'
  rw [q_rpow_1000 h, ← mul_pow] at h'
  have h0 : 0 ≤ (2 : ℝ) ^ 1000 * (1 + lam q) := by
    have := lam_nonneg h; positivity
  exact (pow_lt_pow_iff_left₀ h0 (Tq_pos h).le (by norm_num)).mp h'

lemma Tq_big (h : H30 q) : (2 : ℝ) ^ 1000 ≤ Tq q := by
  have h1 := Z_lt_Tq h
  have h2 := lam_nonneg h
  have hZ : (0 : ℝ) < 2 ^ 1000 := by positivity
  have h3 := mul_le_mul_of_nonneg_left (by linarith : (1 : ℝ) ≤ 1 + lam q) hZ.le
  rw [mul_one] at h3
  exact h3.trans h1.le

lemma one_le_Tq (h : H30 q) : 1 ≤ Tq q :=
  le_trans (one_le_pow₀ (by norm_num)) (Tq_big h)

lemma lam_le_Tq (h : H30 q) : (2 : ℝ) ^ 1000 * lam q < Tq q := by
  have h1 := Z_lt_Tq h
  have hZ : (0 : ℝ) < 2 ^ 1000 := by positivity
  exact lt_trans (mul_lt_mul_of_pos_left (by linarith : lam q < 1 + lam q) hZ) h1

lemma q_cast_pow (h : H30 q) (k : ℕ) : ((q ^ k : ℕ) : ℝ) = (Tq q) ^ (100000 * k) := by
  push_cast
  rw [← Tq_pow h, ← pow_mul]

lemma Tq_pow_mono (h : H30 q) {a b : ℕ} (hab : a ≤ b) : (Tq q) ^ a ≤ (Tq q) ^ b :=
  pow_le_pow_right₀ (one_le_Tq h) hab

lemma two_le_q (h : H30 q) : 2 ≤ q := by
  have h1 : (2 : ℝ) ≤ (Tq q) ^ 100000 := by
    have h1 := Tq_big h
    have h2 : (2 : ℝ) ≤ 2 ^ 1000 := le_self_pow₀ (by norm_num) (by norm_num)
    have h3 : Tq q ≤ (Tq q) ^ 100000 := by
      calc Tq q = (Tq q) ^ 1 := (pow_one _).symm
        _ ≤ (Tq q) ^ 100000 := Tq_pow_mono h (by norm_num)
    exact h2.trans (h1.trans h3)
  rw [Tq_pow h] at h1
  exact_mod_cast h1

lemma one_le_lam (h : H30 q) : 1 ≤ lam q := by
  unfold lam
  rw [Real.le_logb_iff_rpow_le (by norm_num) (by exact_mod_cast (by have := two_le_q h; omega : 0 < q))]
  simp only [Real.rpow_one]
  exact_mod_cast two_le_q h

/-- `q^{n/100000} = T^n`。 -/
lemma q_rpow_eq (h : H30 q) (n : ℕ) : (q : ℝ) ^ ((n : ℝ) / 100000) = (Tq q) ^ n := by
  unfold Tq
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
  congr 1; ring

lemma two_pow_ge (n : ℕ) (hn : n ≤ 1000) : (2 : ℝ) ^ n ≤ 2 ^ 1000 :=
  pow_le_pow_right₀ (by norm_num) hn

/-- ˋ400 λ < q²ˋ。 -/
lemma q_sq_big (h : H30 q) : 400 * lam q < (q : ℝ) ^ 2 := by
  have h1 := lam_le_Tq h
  have hL := lam_nonneg h
  have h400 : (400 : ℝ) ≤ 2 ^ 1000 :=
    le_trans (by norm_num : (400 : ℝ) ≤ 2 ^ 9) (two_pow_ge 9 (by norm_num))
  have h2 : (400 : ℝ) * lam q ≤ 2 ^ 1000 * lam q := mul_le_mul_of_nonneg_right h400 hL
  have h3 : Tq q ≤ (q : ℝ) ^ 2 := by
    rw [← Tq_pow h, ← pow_mul]
    calc Tq q = Tq q ^ 1 := (pow_one _).symm
      _ ≤ _ := Tq_pow_mono h (by norm_num)
  exact lt_of_le_of_lt h2 (lt_of_lt_of_le h1 h3)

/-- 第 11.2 节用的数值：标签对数 ˋ|RL| |CL| < q^100 = 2^{100λ}ˋ。 -/
lemma card_lt_two_pow (h : H30 q) (A B : ℝ) (hA0 : 0 ≤ A) (hB0 : 0 ≤ B)
    (hA : A ≤ 2 ^ 1000 * (q : ℝ) ^ 4)
    (hB : B ≤ 2 ^ 1000 * (q : ℝ) ^ ((400100 : ℝ) / 100000)) (n : ℕ) (hn : 100 * lam q ≤ n) :
    A * B < 2 ^ n := by
  have hT1 := one_le_Tq h
  have hTZ := Tq_big h
  have hq4 : (q : ℝ) ^ 4 = (Tq q) ^ 400000 := by rw [← Tq_pow h, ← pow_mul]
  have hqB : (q : ℝ) ^ ((400100 : ℝ) / 100000) = (Tq q) ^ 400100 := by
    have := q_rpow_eq h 400100; push_cast at this; exact this
  rw [hq4] at hA
  rw [hqB] at hB
  have hZ0 : (0 : ℝ) ≤ 2 ^ 1000 := by positivity
  have hAB : A * B ≤ (Tq q) ^ 800102 := by
    calc A * B ≤ (2 ^ 1000 * (Tq q) ^ 400000) * (2 ^ 1000 * (Tq q) ^ 400100) :=
          mul_le_mul hA hB hB0 (by positivity)
      _ ≤ (Tq q * (Tq q) ^ 400000) * (Tq q * (Tq q) ^ 400100) := by
          apply mul_le_mul
          · exact mul_le_mul_of_nonneg_right hTZ (by positivity)
          · exact mul_le_mul_of_nonneg_right hTZ (by positivity)
          · positivity
          · positivity
      _ = (Tq q) ^ 800102 := by ring
  have hT2 : 1 < Tq q :=
    lt_of_lt_of_le (one_lt_pow₀ (by norm_num : (1:ℝ) < 2) (by norm_num : 1000 ≠ 0)) hTZ
  have hlt : (Tq q) ^ 800102 < (Tq q) ^ 10000000 := pow_lt_pow_right₀ hT2 (by norm_num)
  have hq100 : (Tq q) ^ 10000000 = (q : ℝ) ^ 100 := by rw [← Tq_pow h, ← pow_mul]
  have hqpos : (0 : ℝ) < q := by have := one_le_q h; exact_mod_cast (by omega : 0 < q)
  have h2 : (q : ℝ) ^ 100 ≤ 2 ^ n := by
    have e1 : (q : ℝ) ^ 100 = (2 : ℝ) ^ (100 * lam q) := by
      unfold lam
      rw [mul_comm, Real.rpow_mul (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) hqpos]
      norm_cast
    rw [e1, ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hn
  linarith

/-- ˋλ ≥ 10^8ˋ。 -/
lemma lam_big (h : H30 q) : (10 : ℝ) ^ 8 ≤ lam q := by
  have hT := Tq_big h
  have hq : (2 : ℝ) ^ (100000000 : ℕ) ≤ q := by
    rw [← Tq_pow h]
    calc (2 : ℝ) ^ (100000000 : ℕ) = ((2 : ℝ) ^ 1000) ^ 100000 := by rw [← pow_mul]
      _ ≤ (Tq q) ^ 100000 := pow_le_pow_left₀ (by positivity) hT 100000
  have hqpos : (0 : ℝ) < q := lt_of_lt_of_le (by positivity) hq
  unfold lam
  rw [Real.le_logb_iff_rpow_le (by norm_num) hqpos]
  calc (2 : ℝ) ^ ((10 : ℝ) ^ 8) = (2 : ℝ) ^ (100000000 : ℕ) := by
        rw [← Real.rpow_natCast]; norm_num
    _ ≤ q := hq

/-- ˋq > 2^1000 (1 + λ)ˋ。 -/
lemma q_gt_lam (h : H30 q) : (2 : ℝ) ^ 1000 * (1 + lam q) < q := by
  have h1 := Z_lt_Tq h
  have h2 : Tq q ≤ q := by
    rw [← Tq_pow h]
    calc Tq q = Tq q ^ 1 := (pow_one _).symm
      _ ≤ _ := Tq_pow_mono h (by norm_num)
  linarith

/-- ˋlog₂ q = λˋ，ˋlog₂ (q^k) = kλˋ。 -/
lemma logb_q_pow (h : H30 q) (k : ℕ) : Real.logb 2 ((q : ℝ) ^ k) = k * lam q := by
  unfold lam
  rw [Real.logb_pow]

end

end Scholz.S9_12
