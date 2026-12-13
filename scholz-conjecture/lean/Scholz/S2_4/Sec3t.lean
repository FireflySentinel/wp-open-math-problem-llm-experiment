module

public import Scholz.S2_4.Sec3s

@[expose] public section

/-!
# 窗口的数值界

窗口条件 Win i：第 i … i+20 位都存在且非 (7) 的例外，第 i … i+19 位的门都干净。
记 D = S_i。则 k ≤ 20 时 |l(wg i k) − 2^k D| ≤ D / 2^{70}，且 D ≥ 2^{100} K。
-/

namespace Scholz.Setting

open Finset Chain

variable (P : Setting)

/-- 窗口条件。 -/
structure Win (i : ℕ) : Prop where
  lt : i + 21 ≤ P.C.nF 10
  cl : ∀ k, k < 20 → P.Cl (P.wg i k)
  nex : ∀ k, k ≤ 20 → ¬ P.Exc (i + k)

lemma nonexc_bounds {j : ℕ} (h : ¬ P.Exc j) :
    (2 : ℝ) ^ 100 * P.K ≤ P.Sval j ∧
      |(P.C.l 10 (P.gate j) : ℝ) / P.Sval j - 1| ≤ (1 / 2 : ℝ) ^ 100 := by
  unfold Exc at h; push_neg at h; exact h

lemma t_bounds {j : ℕ} (h : ¬ P.Exc j) :
    (P.Sval j : ℝ) * (1 - (1 / 2) ^ 100) ≤ P.C.l 10 (P.gate j) ∧
      (P.C.l 10 (P.gate j) : ℝ) ≤ P.Sval j * (1 + (1 / 2) ^ 100) := by
  obtain ⟨h1, h2⟩ := P.nonexc_bounds h
  have hS : (0 : ℝ) < P.Sval j := by exact_mod_cast P.Sval_pos j
  rw [abs_le] at h2
  constructor
  · have : (1 : ℝ) - (1 / 2) ^ 100 ≤ (P.C.l 10 (P.gate j) : ℝ) / P.Sval j := by linarith
    rwa [le_div_iff₀ hS, mul_comm] at this
  · have : (P.C.l 10 (P.gate j) : ℝ) / P.Sval j ≤ 1 + (1 / 2) ^ 100 := by linarith
    rwa [div_le_iff₀ hS, mul_comm] at this

lemma S_step {j : ℕ} (hj : j < P.C.nF 10) (h : ¬ P.Exc j) :
    2 * (P.Sval j : ℝ) * (1 - (1 / 2) ^ 100) ≤ P.Sval (j + 1) ∧
      (P.Sval (j + 1) : ℝ) ≤ 2 * P.Sval j * (1 + (1 / 2) ^ 100) := by
  obtain ⟨t1, t2⟩ := P.t_bounds h
  obtain ⟨h1, -⟩ := P.nonexc_bounds h
  have hK := P.K_ge
  have hs : (P.Sval (j + 1) : ℝ) = P.Sval j + P.C.l 10 (P.gate j) + 1 := by
    rw [P.Sval_succ hj]; push_cast; ring
  have he : (1 : ℝ) ≤ (1 / 2) ^ 100 * P.Sval j := by
    have : (1 / 2 : ℝ) ^ 100 * 2 ^ 100 = 1 := by norm_num
    nlinarith
  rw [hs]; constructor <;> nlinarith

/-- (1 − ε)^k ≥ 1 − kε，(1 + ε)^k ≤ 1 + 2kε（0 ≤ ε ≤ 1，kε ≤ 1）。 -/
lemma _root_.Scholz.pow_bounds (ε : ℝ) (k : ℕ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hk : (k : ℝ) * ε ≤ 1) :
    1 - (k : ℝ) * ε ≤ (1 - ε) ^ k ∧ (1 + ε) ^ k ≤ 1 + 2 * ((k : ℝ) * ε) := by
  constructor
  · have := one_add_mul_le_pow (a := -ε) (by linarith) k
    rw [show (1 : ℝ) + -ε = 1 - ε by ring] at this; linarith
  · have h1 : (1 + ε) ^ k ≤ Real.exp ((k : ℝ) * ε) := by
      rw [Real.exp_nat_mul]
      apply pow_le_pow_left₀ (by positivity)
      have := Real.add_one_le_exp ε; linarith
    have hkε : |(k : ℝ) * ε| ≤ 1 := by rw [abs_of_nonneg (by positivity)]; exact hk
    have h2 := Real.abs_exp_sub_one_le hkε
    rw [abs_le, abs_of_nonneg (by positivity)] at h2
    linarith [h2.2]

section W

variable {i : ℕ} (hw : P.Win i)
include hw

lemma Sval_bounds : ∀ k, k ≤ 20 →
    (2 : ℝ) ^ k * P.Sval i * (1 - (1 / 2) ^ 100) ^ k ≤ P.Sval (i + k) ∧
      (P.Sval (i + k) : ℝ) ≤ 2 ^ k * P.Sval i * (1 + (1 / 2) ^ 100) ^ k := by
  intro k
  induction k with
  | zero => intro _; simp
  | succ k ih =>
    intro hk
    obtain ⟨a1, a2⟩ := ih (by omega)
    obtain ⟨s1, s2⟩ := P.S_step (j := i + k) (by have := hw.lt; omega) (hw.nex k (by omega))
    rw [show i + (k + 1) = i + k + 1 by ring]
    have hp1 : (0 : ℝ) ≤ 1 - (1 / 2) ^ 100 := by norm_num
    have hp2 : (0 : ℝ) ≤ 1 + (1 / 2) ^ 100 := by norm_num
    constructor
    · calc (2 : ℝ) ^ (k + 1) * P.Sval i * (1 - (1 / 2) ^ 100) ^ (k + 1)
          = 2 * ((2 : ℝ) ^ k * P.Sval i * (1 - (1 / 2) ^ 100) ^ k) * (1 - (1 / 2) ^ 100) := by ring
        _ ≤ 2 * (P.Sval (i + k) : ℝ) * (1 - (1 / 2) ^ 100) := by
            apply mul_le_mul_of_nonneg_right _ hp1; linarith
        _ ≤ _ := s1
    · calc (P.Sval (i + k + 1) : ℝ) ≤ 2 * P.Sval (i + k) * (1 + (1 / 2) ^ 100) := s2
        _ ≤ 2 * ((2 : ℝ) ^ k * P.Sval i * (1 + (1 / 2) ^ 100) ^ k) * (1 + (1 / 2) ^ 100) := by
            apply mul_le_mul_of_nonneg_right _ hp2; linarith
        _ = _ := by ring

lemma D_ge : (2 : ℝ) ^ 100 * P.K ≤ P.Sval i := by
  have := (P.nonexc_bounds (hw.nex 0 (by norm_num))).1
  simpa using this

/-- 窗口跨度：|l(wg i k) − 2^k D| ≤ D / 2^{70}（k ≤ 20）。 -/
theorem span_near (k : ℕ) (hk : k ≤ 20) :
    |(P.C.l 10 (P.wg i k) : ℝ) - 2 ^ k * P.Sval i| ≤ P.Sval i / 2 ^ 70 := by
  obtain ⟨s1, s2⟩ := P.Sval_bounds hw k hk
  obtain ⟨t1, t2⟩ := P.t_bounds (j := i + k) (hw.nex k hk)
  have hwg : P.wg i k = P.gate (i + k) := rfl
  rw [hwg]
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = (1 / 2) ^ 100 := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = (P.Sval i : ℝ) := ⟨_, rfl⟩
  obtain ⟨S, hS⟩ : ∃ S : ℝ, S = (P.Sval (i + k) : ℝ) := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = (P.C.l 10 (P.gate (i + k)) : ℝ) := ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = D / 2 ^ 100 := ⟨_, rfl⟩
  rw [← hε, ← hD, ← hS] at s1 s2
  rw [← hε, ← hS, ← ht] at t1 t2
  rw [← ht, ← hD]
  have hD0 : 0 ≤ D := by rw [hD]; exact Nat.cast_nonneg _
  have hε0 : 0 ≤ ε := by rw [hε]; positivity
  have hε' : ε * 2 ^ 100 = 1 := by rw [hε, ← mul_pow]; norm_num
  have hu' : u * 2 ^ 100 = D := by rw [hu]; field_simp
  have hεD : ε * D = u := by
    calc ε * D = ε * (u * 2 ^ 100) := by rw [hu']
      _ = u * (ε * 2 ^ 100) := by ring
      _ = u := by rw [hε', mul_one]
  have h70 : D / 2 ^ 70 = 2 ^ 30 * u := by
    rw [← hu']; field_simp; try ring
  have hu0 : 0 ≤ u := by rw [hu]; exact div_nonneg hD0 (by norm_num)
  have hk20 : (k : ℝ) ≤ 20 := by exact_mod_cast hk
  have h100 : (100 : ℝ) ≤ 2 ^ 100 := by norm_num
  have hεs : ε ≤ 1 / 100 := by nlinarith [mul_le_mul_of_nonneg_left h100 hε0]
  have hkε : (k : ℝ) * ε ≤ 1 := by
    have := mul_le_mul hk20 hεs hε0 (by norm_num); linarith
  obtain ⟨b1, b2⟩ := pow_bounds ε k hε0 (by linarith) hkε
  have h2k : (2 : ℝ) ^ k ≤ 2 ^ 20 := pow_le_pow_right₀ (by norm_num) hk
  have h2k0 : (0 : ℝ) ≤ 2 ^ k := by positivity
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  -- S 与 2^k D 之差
  have hS1 : (2 : ℝ) ^ k * D - (2 ^ k * k) * u ≤ S := by
    have := mul_le_mul_of_nonneg_left b1 (show (0 : ℝ) ≤ 2 ^ k * D by positivity)
    have e : (2 : ℝ) ^ k * D * (1 - k * ε) = 2 ^ k * D - (2 ^ k * k) * (ε * D) := by ring
    rw [hεD] at e; linarith
  have hS2 : S ≤ (2 : ℝ) ^ k * D + (2 ^ k * k) * (2 * u) := by
    have := mul_le_mul_of_nonneg_left b2 (show (0 : ℝ) ≤ 2 ^ k * D by positivity)
    have e : (2 : ℝ) ^ k * D * (1 + 2 * (k * ε)) = 2 ^ k * D + (2 ^ k * k) * (2 * (ε * D)) := by ring
    rw [hεD] at e; linarith
  have hkk : (2 : ℝ) ^ k * k ≤ 2 ^ 20 * 20 := mul_le_mul h2k hk20 hk0 (by positivity)
  -- εS ≤ 2^21 u
  have hSup : S ≤ 2 ^ 21 * D := by
    have : (2 ^ k * k) * (2 * u) ≤ (2 ^ 20 * 20) * (2 * u) := mul_le_mul_of_nonneg_right hkk (by positivity)
    have : (2 : ℝ) ^ k * D ≤ 2 ^ 20 * D := mul_le_mul_of_nonneg_right h2k hD0
    have : u ≤ D := by rw [hu]; exact div_le_self hD0 (by norm_num)
    nlinarith
  have hεS : ε * S ≤ 2 ^ 21 * u := by
    calc ε * S ≤ ε * (2 ^ 21 * D) := mul_le_mul_of_nonneg_left hSup hε0
      _ = 2 ^ 21 * (ε * D) := by ring
      _ = 2 ^ 21 * u := by rw [hεD]
  rw [abs_le, h70]
  have hku : (2 ^ k * k) * u ≤ (2 ^ 20 * 20) * u := mul_le_mul_of_nonneg_right hkk hu0
  constructor <;> nlinarith

end W

end Scholz.Setting
