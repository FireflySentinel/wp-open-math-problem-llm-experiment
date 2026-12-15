import SpherePack.EntXBasic
import SpherePack.EntXLayer

/-!
# `Sz` (and `64 Cerr ≤ L⁴`) from `Basic` and the regime `Reg`
-/

open Finset Real

set_option linter.unusedSectionVars false

noncomputable section
namespace SpherePack.X.EntXAux

lemma D_eq (Pm : PX) : Pm.D = Pm.K * Pm.L := rfl

variable {Pm : PX} {t Cerr eps₀ CXmax : ℝ} (B : Basic Pm t) (R : Reg Cerr eps₀ CXmax t)
include B R

lemma s_L2 : t / 2 ≤ Pm.L := by linarith [B.hL1, B.ht]
lemma s_Lpos : 0 < Pm.L := by linarith [s_L2 B R, B.ht]
lemma s_L1 : 1 ≤ Pm.L := by linarith [s_L2 B R, B.ht]

lemma s_t3 : (t + 1) ^ 3 ≤ Real.exp (t / 4) := by
  obtain ⟨-, -, -, r4, -⟩ := id R
  have e : Real.exp (t / 4) = Real.exp (1 / 4 * t) := by ring_nf
  rw [e]; linarith

lemma s_K3 : (t + 1) ^ 3 ≤ Pm.K := le_trans (s_t3 B R) B.hK1

lemma s_Kt : t + 1 ≤ Pm.K := by
  have h1 : t + 1 ≤ (t + 1) ^ 3 := le_self_pow₀ (by linarith [B.ht]) (by norm_num)
  linarith [s_K3 B R]

/-- `M e^{0.06 t} ≤ K` with `M = (130/3)(t+1)²` -/
lemma s_KE : 130 / 3 * (t + 1) ^ 2 * Real.exp (6 / 100 * t) ≤ Pm.K := by
  obtain ⟨-, -, -, -, r5, -⟩ := id R
  have e : Real.exp (t / 4) = Real.exp (19 / 100 * t) * Real.exp (6 / 100 * t) := by
    rw [← Real.exp_add]; ring_nf
  have h := mul_le_mul_of_nonneg_right r5 (Real.exp_pos (6 / 100 * t)).le
  linarith [B.hK1]

lemma s_X1 : 1 ≤ Real.exp (6 / 100 * t) := Real.one_le_exp (by linarith [B.ht])

lemma s_KL : (t + 1) * (t / 2) ≤ Pm.K * Pm.L :=
  mul_le_mul (s_Kt B R) (s_L2 B R) (by linarith [B.ht]) B.hK0.le

/-- `E ≤ D/2` -/
lemma s_ED : 2 * Pm.E ≤ Pm.D := by
  have hE := B.hE2
  have hKE := s_KE B R
  have hX := s_X1 B R
  have hL := s_L1 B R
  have ht : (2 : ℝ) ≤ 130 / 3 * (t + 1) ^ 2 := by nlinarith [B.ht]
  have h1 : 2 * Real.exp (6 / 100 * t) ≤ 130 / 3 * (t + 1) ^ 2 * Real.exp (6 / 100 * t) :=
    mul_le_mul_of_nonneg_right ht (by linarith)
  have h2 : Pm.K ≤ Pm.K * Pm.L := le_mul_of_one_le_right B.hK0.le hL
  rw [D_eq Pm]; linarith

lemma s_D1 : 1 ≤ Pm.D := by
  rw [D_eq Pm]; nlinarith [s_KL B R, B.ht]

/-- `n D ≤ (4/3) T` -/
lemma s_nTD : (Pm.c.n : ℝ) * Pm.D ≤ 4 / 3 * Pm.T := by
  have h1 := B.hn2
  have h2 := s_ED B R
  have hn : (0 : ℝ) ≤ Pm.c.n := Nat.cast_nonneg _
  have h3 : (Pm.c.n : ℝ) * (3 / 4 * Pm.D) ≤ Pm.c.n * (Pm.D - Pm.E / 2) :=
    mul_le_mul_of_nonneg_left (by linarith) hn
  linarith

lemma s_n_exp : (Pm.c.n : ℝ) ≤ 4 / 3 * Real.exp t := by
  have h1 := s_nTD B R
  have h2 := s_D1 B R
  rw [B.hT] at h1
  have hn : (0 : ℝ) ≤ Pm.c.n := Nat.cast_nonneg _
  have : (Pm.c.n : ℝ) * 1 ≤ Pm.c.n * Pm.D := mul_le_mul_of_nonneg_left h2 hn
  linarith

lemma s_nKL : 16 * Pm.c.n * Pm.K * Pm.L ≤ Real.exp (2 * Pm.L) := by
  obtain ⟨-, -, -, -, -, -, -, r8, -⟩ := id R
  have h1 := s_nTD B R
  rw [D_eq Pm, B.hT] at h1
  have ht := B.ht
  have r8' : 32 * Real.exp 2 ≤ Real.exp (1 / 3 * t) := by simpa using r8
  have h2 : Real.exp (t + 1 / 3 * t - 2) ≤ Real.exp (2 * Pm.L) :=
    Real.exp_le_exp.2 (by linarith [B.hL1])
  have e : Real.exp (t + 1 / 3 * t - 2) * Real.exp 2 = Real.exp t * Real.exp (1 / 3 * t) := by
    rw [← Real.exp_add, ← Real.exp_add]; ring_nf
  have h3 : 32 * Real.exp t * Real.exp 2 ≤ Real.exp (t + 1 / 3 * t - 2) * Real.exp 2 := by
    rw [e]
    have := mul_le_mul_of_nonneg_left r8' (Real.exp_pos t).le
    linarith
  have h4 : 32 * Real.exp t ≤ Real.exp (t + 1 / 3 * t - 2) :=
    le_of_mul_le_mul_right h3 (Real.exp_pos 2)
  have e2 : 16 * (Pm.c.n : ℝ) * Pm.K * Pm.L = 16 * (Pm.c.n * (Pm.K * Pm.L)) := by ring
  rw [e2]
  have := Real.exp_pos t
  linarith

lemma s_nDE : 4 * (Pm.c.n : ℝ) ≤ Real.exp (Pm.D - Pm.E) := by
  have ht := B.ht
  have hnE := s_n_exp B R
  have hED := s_ED B R
  have hKL := s_KL B R
  have h1 : 2 * t ≤ Pm.D - Pm.E := by
    rw [D_eq Pm] at hED ⊢
    have : 4 * t ≤ (t + 1) * (t / 2) := by nlinarith
    linarith
  have h2 : Real.exp (2 * t) ≤ Real.exp (Pm.D - Pm.E) := Real.exp_le_exp.2 h1
  have e : Real.exp (2 * t) = Real.exp t * Real.exp t := by rw [← Real.exp_add]; ring_nf
  have h3 : t + 1 ≤ Real.exp t := Real.add_one_le_exp t
  have h4 : 16 / 3 * Real.exp t ≤ Real.exp t * Real.exp t := by
    rw [mul_comm (16 / 3 : ℝ)]
    exact mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos t).le
  linarith

lemma s_L4 : 64 * Cerr ≤ Pm.L ^ 4 := by
  obtain ⟨-, -, -, -, -, -, -, -, r9⟩ := id R
  have hL := s_L2 B R
  have hL1 := s_L1 B R
  have h1 : Pm.L ≤ Pm.L ^ 4 := le_self_pow₀ hL1 (by norm_num)
  have h2 : Cerr ≤ |Cerr| := le_abs_self Cerr
  linarith

theorem sz_of : Sz Pm where
  kL_ge := B.hkL2
  E_log2 := by
    have := Real.log_two_lt_d9
    linarith [B.hE1, s_L1 B R]
  nKL := s_nKL B R
  nDE := s_nDE B R
  U1 := B.hU

end SpherePack.X.EntXAux
