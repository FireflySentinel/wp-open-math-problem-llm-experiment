import SpherePack.EntXBasic
import SpherePack.EntXLayer

/-!
# `Sz` from `Basic` and the regime `Reg`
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

lemma s_n1 : (1 : ℝ) ≤ Pm.c.n := by exact_mod_cast B.hn1

lemma s_nK : (Pm.c.n : ℝ) ≤ 28 / 300 * Pm.K ^ 2 := by
  have h1 := s_nTD B R
  rw [B.hKcube, D_eq Pm] at h1
  have hx := xstar_cube_bounds
  have hKL : 0 < Pm.K * Pm.L := mul_pos B.hK0 (s_Lpos B R)
  have hK3L : 0 ≤ Pm.K ^ 3 * Pm.L := by have := s_Lpos B R; have := B.hK0; positivity
  have h2 : 4 / 3 * (xstar ^ 3 * Pm.K ^ 3 * Pm.L) ≤ 28 / 300 * Pm.K ^ 2 * (Pm.K * Pm.L) := by
    have h3 : xstar ^ 3 * (Pm.K ^ 3 * Pm.L) ≤ 7 / 100 * (Pm.K ^ 3 * Pm.L) :=
      mul_le_mul_of_nonneg_right hx.2 hK3L
    have e1 : xstar ^ 3 * Pm.K ^ 3 * Pm.L = xstar ^ 3 * (Pm.K ^ 3 * Pm.L) := by ring
    have e2 : 28 / 300 * Pm.K ^ 2 * (Pm.K * Pm.L) = 4 / 3 * (7 / 100 * (Pm.K ^ 3 * Pm.L)) := by ring
    rw [e1, e2]; linarith
  exact le_of_mul_le_mul_right (h1.trans h2) hKL

lemma s_n_lo : xstar ^ 3 * Pm.K ^ 2 - 11 ≤ Pm.c.n := by
  have h1 := B.hn3
  rw [B.hKcube, D_eq Pm] at h1
  have hKL : 0 < Pm.K * Pm.L := mul_pos B.hK0 (s_Lpos B R)
  have h2 : (xstar ^ 3 * Pm.K ^ 2 - 11) * (Pm.K * Pm.L) ≤ Pm.c.n * (Pm.K * Pm.L) := by
    have e : (xstar ^ 3 * Pm.K ^ 2 - 11) * (Pm.K * Pm.L) =
        xstar ^ 3 * Pm.K ^ 3 * Pm.L - 11 * (Pm.K * Pm.L) := by ring
    rw [e]; linarith
  exact le_of_mul_le_mul_right h2 hKL

/-- `4 K⁵ L⁴ ≤ e^{3t}` -/
lemma s_poly : 4 * Pm.K ^ 5 * Pm.L ^ 4 ≤ Real.exp (3 * t) := by
  obtain ⟨-, -, -, -, -, r6, -⟩ := id R
  have ht := B.ht
  have hK5 : Pm.K ^ 5 ≤ (3 * Real.exp (t / 3)) ^ 5 := pow_le_pow_left₀ B.hK0.le B.hK2 5
  have e5 : (3 * Real.exp (t / 3)) ^ 5 = 243 * Real.exp (5 / 3 * t) := by
    rw [mul_pow, ← Real.exp_nat_mul]; ring_nf
  have hL4 : Pm.L ^ 4 ≤ (t + 1) ^ 4 := pow_le_pow_left₀ (s_Lpos B R).le (by linarith [B.hL2]) 4
  have h48 : (48 : ℝ) ≤ Real.exp (2 / 3 * t) := by
    have : (1 : ℝ) ≤ (t + 1) ^ 4 := one_le_pow₀ (by linarith)
    linarith
  have e3 : Real.exp (3 * t) = Real.exp (5 / 3 * t) * Real.exp (2 / 3 * t) * Real.exp (2 / 3 * t) := by
    rw [← Real.exp_add, ← Real.exp_add]; ring_nf
  have hE53 := Real.exp_pos (5 / 3 * t)
  have hE23 := Real.exp_pos (2 / 3 * t)
  have h1 : 4 * Pm.K ^ 5 * Pm.L ^ 4 ≤ 4 * (243 * Real.exp (5 / 3 * t)) * (Real.exp (2 / 3 * t) / 48) := by
    apply mul_le_mul _ (by linarith) (by positivity) (by positivity)
    linarith
  rw [e3]
  have h2 : 4 * (243 * Real.exp (5 / 3 * t)) * (Real.exp (2 / 3 * t) / 48) =
      81 / 4 * (Real.exp (5 / 3 * t) * Real.exp (2 / 3 * t)) := by ring
  have h3 : 81 / 4 * (Real.exp (5 / 3 * t) * Real.exp (2 / 3 * t)) ≤
      (Real.exp (5 / 3 * t) * Real.exp (2 / 3 * t)) * Real.exp (2 / 3 * t) := by
    rw [mul_comm (81 / 4 : ℝ)]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  linarith

lemma s_K1 : 1 ≤ Pm.K := by linarith [s_Kt B R, B.ht]

lemma s_log_le (y : ℝ) (hy0 : 0 < y) (hy : y ≤ 4 * Pm.K ^ 5 * Pm.L ^ 4) : Real.log y ≤ 3 * t := by
  rw [← Real.log_exp (3 * t)]
  exact Real.log_le_log hy0 (hy.trans (s_poly B R))

lemma s_Bbar : 0 ≤ Bbar Pm ∧ Bbar Pm ≤ 6 := by
  have hLp := s_Lpos B R
  have hL1 := s_L1 B R
  have hK1 := s_K1 B R
  have hn := s_n1 B R
  have hnK := s_nK B R
  have hL4 : 1 ≤ Pm.L ^ 4 := one_le_pow₀ hL1
  have harg1 : 1 ≤ 4 * Pm.K * Pm.L ^ 4 * Pm.c.n := by
    have h1 : (1 : ℝ) * 1 * 1 ≤ 4 * Pm.K * Pm.L ^ 4 * 1 :=
      mul_le_mul (mul_le_mul (by linarith) hL4 (by norm_num) (by positivity)) le_rfl (by norm_num)
        (by positivity)
    have h2 : 4 * Pm.K * Pm.L ^ 4 * 1 ≤ 4 * Pm.K * Pm.L ^ 4 * Pm.c.n :=
      mul_le_mul_of_nonneg_left hn (by positivity)
    linarith
  have harg2 : 4 * Pm.K * Pm.L ^ 4 * Pm.c.n ≤ 4 * Pm.K ^ 5 * Pm.L ^ 4 := by
    have hK2 : Pm.K ^ 2 ≤ Pm.K ^ 4 := pow_le_pow_right₀ hK1 (by norm_num)
    have hK20 : 0 ≤ Pm.K ^ 2 := sq_nonneg _
    have h1 : (Pm.c.n : ℝ) ≤ Pm.K ^ 4 := by linarith
    have h2 : 4 * Pm.K * Pm.L ^ 4 * Pm.c.n ≤ 4 * Pm.K * Pm.L ^ 4 * Pm.K ^ 4 :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    have e : 4 * Pm.K * Pm.L ^ 4 * Pm.K ^ 4 = 4 * Pm.K ^ 5 * Pm.L ^ 4 := by ring
    linarith
  have hlog := s_log_le B R _ (by linarith) harg2
  unfold Bbar
  constructor
  · exact div_nonneg (Real.log_nonneg harg1) hLp.le
  · rw [div_le_iff₀ hLp]; linarith [s_L2 B R]

lemma s_beta2 : 4 * Pm.K / Pm.betaF 2 =
    4 * Pm.K * Pm.L ^ 4 * (Pm.c.n : ℝ) ^ 2 * Real.exp (2 * Pm.E) := by
  have hLp := s_Lpos B R
  have hn0 : (0 : ℝ) < Pm.c.n := by linarith [s_n1 B R]
  unfold PX.betaF
  rw [if_pos rfl, Real.rpow_neg hLp.le,
    show Pm.L ^ (4 : ℝ) = Pm.L ^ (4 : ℕ) by exact_mod_cast Real.rpow_natCast Pm.L 4,
    show Real.exp (-2 * Pm.E) = (Real.exp (2 * Pm.E))⁻¹ by rw [← Real.exp_neg]; ring_nf]
  have : (0 : ℝ) < Real.exp (2 * Pm.E) := Real.exp_pos _
  field_simp
  norm_num

lemma s_BF2 : Pm.BF 2 ≤ 12 + Pm.E := by
  have hLp := s_Lpos B R
  have hL1 := s_L1 B R
  have hL2 := s_L2 B R
  have hK1 := s_K1 B R
  have hn := s_n1 B R
  have hnK := s_nK B R
  have ht := B.ht
  have hE0 : 0 ≤ Pm.E := by linarith [B.hE1]
  have hn0 : (0 : ℝ) < Pm.c.n := by linarith
  have hpos : 0 < 4 * Pm.K * Pm.L ^ 4 * (Pm.c.n : ℝ) ^ 2 := by
    have := B.hK0; positivity
  have harg2 : 4 * Pm.K * Pm.L ^ 4 * (Pm.c.n : ℝ) ^ 2 ≤ 4 * Pm.K ^ 5 * Pm.L ^ 4 := by
    have hK20 : 0 ≤ Pm.K ^ 2 := sq_nonneg _
    have h1 : (Pm.c.n : ℝ) ^ 2 ≤ (Pm.K ^ 2) ^ 2 := pow_le_pow_left₀ hn0.le (by linarith) 2
    have h2 : 4 * Pm.K * Pm.L ^ 4 * (Pm.c.n : ℝ) ^ 2 ≤ 4 * Pm.K * Pm.L ^ 4 * (Pm.K ^ 2) ^ 2 :=
      mul_le_mul_of_nonneg_left h1 (by have := B.hK0; positivity)
    have e : 4 * Pm.K * Pm.L ^ 4 * (Pm.K ^ 2) ^ 2 = 4 * Pm.K ^ 5 * Pm.L ^ 4 := by ring
    linarith
  have hlog := s_log_le B R _ hpos harg2
  unfold PX.BF
  rw [s_beta2 B R, Real.log_mul hpos.ne' (Real.exp_pos _).ne', Real.log_exp, div_le_iff₀ hLp]
  have h3 : (12 + Pm.E) * Pm.L = 12 * Pm.L + Pm.E * Pm.L := by ring
  have h4 : Pm.E * 2 ≤ Pm.E * Pm.L := mul_le_mul_of_nonneg_left (by linarith) hE0
  linarith

lemma s_hc2 : c2 Pm + Pm.E / Pm.L + 3 ≤ Pm.K / 10 := by
  have hLp := s_Lpos B R
  have hL1 := s_L1 B R
  have hE0 : 0 ≤ Pm.E := by linarith [B.hE1]
  have hEL : Pm.E / Pm.L ≤ Pm.E := div_le_self hE0 hL1
  have hBF := s_BF2 B R
  have hKE := s_KE B R
  have hX := s_X1 B R
  have hE := B.hE2
  have ht := B.ht
  have hM : (400 : ℝ) ≤ 130 / 3 * (t + 1) ^ 2 := by nlinarith
  have h1 : 400 * Real.exp (6 / 100 * t) ≤ 130 / 3 * (t + 1) ^ 2 * Real.exp (6 / 100 * t) :=
    mul_le_mul_of_nonneg_right hM (by linarith)
  unfold c2
  linarith

lemma s_lt : t ≤ Real.exp (t / 3) := by
  have h1 : t + 1 ≤ (t + 1) ^ 3 := le_self_pow₀ (by linarith [B.ht]) (by norm_num)
  have h2 : Real.exp (t / 4) ≤ Real.exp (t / 3) := Real.exp_le_exp.2 (by linarith [B.ht])
  linarith [s_t3 B R]

lemma s_Lam (he : 0 < eps₀) (heps : eps₀ ≤ Pm.eps) : 0 ≤ Lam Pm ∧ Lam Pm ≤ 3 * t := by
  obtain ⟨-, -, -, -, -, -, r7, -⟩ := id R
  have hLp := s_Lpos B R
  have hL1 := s_L1 B R
  have hn := s_n1 B R
  have hnE := s_n_exp B R
  have heps0 := B.heps0
  have heps1 := B.heps1
  have hLt := B.hL2
  have ht := B.ht
  have h16 : 16 / eps₀ ≤ Real.exp (t / 2) := by
    rw [← Real.exp_log (show 0 < 16 / eps₀ by positivity)]
    exact Real.exp_le_exp.2 (by linarith)
  unfold Lam
  constructor
  · apply Real.log_nonneg
    rw [le_div_iff₀ heps0]
    have : (1 : ℝ) * 1 ≤ Pm.c.n * Pm.L := mul_le_mul hn hL1 (by norm_num) (by linarith)
    linarith
  · rw [← Real.log_exp (3 * t)]
    apply Real.log_le_log (by positivity)
    rw [div_le_iff₀ heps0]
    have hLe : Pm.L ≤ Real.exp (t / 3) := hLt.trans (s_lt B R)
    have h1 : 8 * (Pm.c.n : ℝ) * Pm.L ≤ 8 * (4 / 3 * Real.exp t) * Real.exp (t / 3) := by
      apply mul_le_mul _ hLe hLp.le (by positivity)
      linarith
    have h2 : 16 ≤ eps₀ * Real.exp (t / 2) := by
      rw [div_le_iff₀ he] at h16; linarith
    have e : Real.exp (3 * t) =
        Real.exp t * Real.exp (t / 3) * Real.exp (t / 2) * Real.exp (7 / 6 * t) := by
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; ring_nf
    have h76 : 1 ≤ Real.exp (7 / 6 * t) := Real.one_le_exp (by linarith)
    have hp : 0 < Real.exp t * Real.exp (t / 3) := by positivity
    have h3 : 8 * (4 / 3 * Real.exp t) * Real.exp (t / 3) ≤
        Real.exp t * Real.exp (t / 3) * (eps₀ * Real.exp (t / 2)) := by
      have e2 : 8 * (4 / 3 * Real.exp t) * Real.exp (t / 3) = 32 / 3 * (Real.exp t * Real.exp (t / 3)) := by ring
      rw [e2, mul_comm (Real.exp t * Real.exp (t / 3))]
      exact mul_le_mul_of_nonneg_right (by linarith) hp.le
    have h4 : Real.exp t * Real.exp (t / 3) * (eps₀ * Real.exp (t / 2)) ≤
        Pm.eps * Real.exp (3 * t) := by
      rw [e]
      have hq : 0 ≤ Real.exp t * Real.exp (t / 3) * Real.exp (t / 2) := by positivity
      have h5 : eps₀ * (Real.exp t * Real.exp (t / 3) * Real.exp (t / 2)) * 1 ≤
          Pm.eps * (Real.exp t * Real.exp (t / 3) * Real.exp (t / 2)) * Real.exp (7 / 6 * t) :=
        mul_le_mul (mul_le_mul_of_nonneg_right heps hq) h76 (by norm_num) (by positivity)
      have e3 : Real.exp t * Real.exp (t / 3) * (eps₀ * Real.exp (t / 2)) =
          eps₀ * (Real.exp t * Real.exp (t / 3) * Real.exp (t / 2)) * 1 := by ring
      have e4 : Pm.eps * (Real.exp t * Real.exp (t / 3) * Real.exp (t / 2) * Real.exp (7 / 6 * t)) =
          Pm.eps * (Real.exp t * Real.exp (t / 3) * Real.exp (t / 2)) * Real.exp (7 / 6 * t) := by ring
      rw [e3, e4]; exact h5
    linarith

lemma s_hC2 (he : 0 < eps₀) (heps : eps₀ ≤ Pm.eps) :
    2 * Pm.hstar + C2 Pm * Pm.hstar ^ 2 + C2 Pm + Pm.E / Pm.L + 3 ≤ 3 / 10 * Pm.K := by
  obtain ⟨hL0, hL3⟩ := s_Lam B R he heps
  have hLp := s_Lpos B R
  have hL1 := s_L1 B R
  have hL2 := s_L2 B R
  have ht := B.ht
  have hh2 := B.hh2
  have hh0 : (0 : ℝ) ≤ Pm.hstar := Nat.cast_nonneg _
  have hE0 : 0 ≤ Pm.E := by linarith [B.hE1]
  have hEL : Pm.E / Pm.L ≤ Pm.E := div_le_self hE0 hL1
  have hC2a : 0 ≤ C2 Pm := by unfold C2; have := div_nonneg hL0 hLp.le; linarith
  have hC2b : C2 Pm ≤ 9 := by
    unfold C2
    have : Lam Pm / Pm.L ≤ 6 := by rw [div_le_iff₀ hLp]; linarith
    linarith
  have hh2' : (Pm.hstar : ℝ) ^ 2 ≤ t ^ 2 / 10000 := by
    have := pow_le_pow_left₀ hh0 hh2 2
    have e : (t / 100) ^ 2 = t ^ 2 / 10000 := by ring
    linarith
  have h1 : C2 Pm * Pm.hstar ^ 2 ≤ 9 * (t ^ 2 / 10000) :=
    mul_le_mul hC2b hh2' (by positivity) (by norm_num)
  have hKE := s_KE B R
  have hX := s_X1 B R
  have hE := B.hE2
  have hT2 : (12 : ℝ) ≤ (t + 1) ^ 2 := by nlinarith
  have h2 : (t + 1) ^ 2 * 1 ≤ (t + 1) ^ 2 * Real.exp (6 / 100 * t) :=
    mul_le_mul_of_nonneg_left hX (by positivity)
  have h2' : 1 * Real.exp (6 / 100 * t) ≤ (t + 1) ^ 2 * Real.exp (6 / 100 * t) :=
    mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have h3 : 2 * Pm.hstar + C2 Pm * Pm.hstar ^ 2 + C2 Pm + Pm.E / Pm.L + 3 ≤
      3 * ((t + 1) ^ 2 * Real.exp (6 / 100 * t)) := by nlinarith
  have h4 : 3 / 10 * (130 / 3 * (t + 1) ^ 2 * Real.exp (6 / 100 * t)) =
      13 * ((t + 1) ^ 2 * Real.exp (6 / 100 * t)) := by ring
  have h5 : 0 ≤ (t + 1) ^ 2 * Real.exp (6 / 100 * t) := by positivity
  linarith

lemma s_hhL : (Pm.hstar : ℝ) ^ 2 * Pm.L ≤ 12 * Pm.K := by
  have ht := B.ht
  have hh2 := B.hh2
  have hh0 : (0 : ℝ) ≤ Pm.hstar := Nat.cast_nonneg _
  have hLt := B.hL2
  have hK3 := s_K3 B R
  have h1 : (Pm.hstar : ℝ) ^ 2 ≤ (t + 1) ^ 2 := pow_le_pow_left₀ hh0 (by linarith) 2
  have h2 : (Pm.hstar : ℝ) ^ 2 * Pm.L ≤ (t + 1) ^ 2 * (t + 1) :=
    mul_le_mul h1 (by linarith) (s_Lpos B R).le (by positivity)
  have e : (t + 1) ^ 2 * (t + 1) = (t + 1) ^ 3 := by ring
  linarith [B.hK0]

lemma s_hK : (Pm.hstar : ℝ) ≤ Pm.K / 100 := by
  have := B.hh2; have := s_Kt B R; linarith

lemma s_bs : (Pm.K ^ 2 / (Pm.hstar : ℝ) ^ 2 ≤ Pm.bstar ∧
    (Pm.bstar : ℝ) ≤ 2 * Pm.K ^ 2 / (Pm.hstar : ℝ) ^ 2) ∧ 8 ≤ Pm.bstar ∧ Pm.bstar ≤ Pm.c.n := by
  have ht := B.ht
  have hh1 := B.hh1
  have hhK := s_hK B R
  have hK0 := B.hK0
  have hh0 : (0 : ℝ) < Pm.hstar := by linarith
  have hh2 : (0 : ℝ) < (Pm.hstar : ℝ) ^ 2 := by positivity
  have hx0 : 0 ≤ Pm.K ^ 2 / (Pm.hstar : ℝ) ^ 2 := by positivity
  have hsq : (Pm.hstar : ℝ) ^ 2 ≤ (Pm.K / 100) ^ 2 := pow_le_pow_left₀ hh0.le hhK 2
  have hx7 : 7 < Pm.K ^ 2 / (Pm.hstar : ℝ) ^ 2 := by
    rw [lt_div_iff₀ hh2]
    have : 0 < Pm.K ^ 2 := by positivity
    have e : (Pm.K / 100) ^ 2 = Pm.K ^ 2 / 10000 := by ring
    linarith
  have hb1 : (Pm.bstar : ℝ) < Pm.K ^ 2 / (Pm.hstar : ℝ) ^ 2 + 1 := Nat.ceil_lt_add_one hx0
  have hbs : Pm.K ^ 2 / (Pm.hstar : ℝ) ^ 2 ≤ Pm.bstar := Nat.le_ceil _
  have hb2 : (Pm.bstar : ℝ) ≤ 2 * Pm.K ^ 2 / (Pm.hstar : ℝ) ^ 2 := by
    have e : 2 * Pm.K ^ 2 / (Pm.hstar : ℝ) ^ 2 = 2 * (Pm.K ^ 2 / (Pm.hstar : ℝ) ^ 2) := by ring
    rw [e]; linarith
  refine ⟨⟨hbs, hb2⟩, ?_, ?_⟩
  · have h7 : (7 : ℝ) < Pm.bstar := lt_of_lt_of_le hx7 hbs
    have : 7 < Pm.bstar := by exact_mod_cast h7
    omega
  · have h100 : (100 : ℝ) ≤ (Pm.hstar : ℝ) ^ 2 := by nlinarith
    have hK20 : 0 ≤ Pm.K ^ 2 := sq_nonneg _
    have h1 : 2 * Pm.K ^ 2 / (Pm.hstar : ℝ) ^ 2 ≤ Pm.K ^ 2 / 50 := by
      rw [div_le_div_iff₀ hh2 (by norm_num)]
      have := mul_le_mul_of_nonneg_left h100 hK20
      linarith
    have hlo := s_n_lo B R
    have hx := xstar_cube_bounds
    have hK2 : 1000 ≤ Pm.K ^ 2 := by nlinarith [s_Kt B R]
    have h2 : Pm.K ^ 2 / 50 ≤ xstar ^ 3 * Pm.K ^ 2 - 11 := by
      have := mul_le_mul_of_nonneg_right hx.1 hK20
      linarith
    have : (Pm.bstar : ℝ) ≤ Pm.c.n := by linarith
    exact_mod_cast this

lemma s_lam : 0 ≤ Pm.lam ∧ Pm.lam ≤ 1 := by
  have ht := B.ht
  have hK := s_Kt B R
  have hK0 := B.hK0
  have hLp := s_Lpos B R
  have he : Real.exp 1 ≤ Pm.K := by
    have := Real.exp_one_lt_d9; linarith
  have hlogK : 1 ≤ Real.log Pm.K := by
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) he
  have hlogK2 : Real.log Pm.K ≤ Pm.K := by
    have := Real.log_le_sub_one_of_pos hK0; linarith
  have h1 : 1 ≤ Pm.K / Real.log Pm.K := by rw [le_div_iff₀ (by linarith)]; linarith
  have h2 : Pm.K / Real.log Pm.K ≤ Pm.K := div_le_self hK0.le hlogK
  have h3 : Real.log (Pm.K / Real.log Pm.K) ≤ Real.log Pm.K := Real.log_le_log (by linarith) h2
  have h4 : Real.log Pm.K ≤ Real.log 3 + t / 3 := by
    rw [← Real.log_exp (t / 3), ← Real.log_mul (by norm_num) (Real.exp_pos _).ne']
    exact Real.log_le_log hK0 B.hK2
  have h5 : Real.log 3 ≤ 2 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num); linarith
  unfold PX.lam
  constructor
  · exact div_nonneg (Real.log_nonneg h1) (by linarith)
  · rw [div_le_one (by linarith)]
    linarith [B.hL1]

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

theorem sz_of (he : 0 < eps₀) (heps : eps₀ ≤ Pm.eps) : Sz Pm := by
  have ht := B.ht
  obtain ⟨⟨hbs1, hbs2⟩, hbs8, hbsn⟩ := s_bs B R
  obtain ⟨hB0, hB6⟩ := s_Bbar B R
  obtain ⟨hl0, hl1⟩ := s_lam B R
  obtain ⟨hLam0, -⟩ := s_Lam B R he heps
  have hE0 : 0 ≤ Pm.E := by linarith [B.hE1, s_Lpos B R]
  have hlog2 : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
  exact
    { n1 := B.hn1
      L_big := by linarith [s_L2 B R]
      w_pos := B.hw0
      w_le := B.hw1
      Lj_ge := B.hLj1
      Lj_le := B.hLj2
      h20 := by linarith [B.hh1]
      bs_ge := hbs1
      bs_le := hbs2
      bs8 := hbs8
      bs_n := hbsn
      E0 := hE0
      K_pos := B.hK0
      hc2 := s_hc2 B R
      Bbar_nonneg := hB0
      hcbar := by unfold cbar; linarith [B.hh1]
      hC2 := s_hC2 B R he heps
      hhL := s_hhL B R
      nK := by linarith [s_nK B R, sq_nonneg Pm.K]
      lam0 := hl0
      lam1 := hl1
      eps0 := B.heps0
      eps1 := B.heps1
      Lam0 := hLam0
      kL_le := B.hkL1
      kL_ge := B.hkL2
      E_log2 := by linarith [B.hE1, s_L1 B R]
      nKL := s_nKL B R
      nDE := s_nDE B R
      U1 := B.hU }

end SpherePack.X.EntXAux
