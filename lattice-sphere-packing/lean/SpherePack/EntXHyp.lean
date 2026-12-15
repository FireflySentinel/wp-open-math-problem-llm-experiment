import SpherePack.EntXLayer
import SpherePack.EntXBlk

/-!
# `A_j'`, the multiplicities `u_I` and the size of `n β_l`, from `RecHyp` and `Sz`
-/

open Finset Real

set_option linter.unusedSectionVars false

noncomputable section
namespace SpherePack.X.EntXAux

variable {Pm : PX} (hR : Pm.RecHyp) (hS : Sz Pm)
include hR hS

/-! ### `n` against `e^{4L}` -/

/-- `256 n² L⁴ ≤ e^{4L}` -/
lemma n2L4 : 256 * (Pm.c.n : ℝ) ^ 2 * Pm.L ^ 4 ≤ Real.exp (4 * Pm.L) := by
  have hL := L_pos hR
  have hn := n_pos hR
  have hK := K_pos hR
  have h1 := hS.nKL
  have hLK : Pm.L ^ 2 ≤ Pm.K ^ 2 := pow_le_pow_left₀ hL.le (K_ge_L hR) 2
  have h2 : (16 * Pm.c.n * Pm.K * Pm.L) ^ 2 ≤ Real.exp (2 * Pm.L) ^ 2 :=
    pow_le_pow_left₀ (by positivity) h1 2
  have e : Real.exp (2 * Pm.L) ^ 2 = Real.exp (4 * Pm.L) := by
    rw [sq, ← Real.exp_add]; ring_nf
  have h3 : 256 * (Pm.c.n : ℝ) ^ 2 * Pm.L ^ 4 ≤ (16 * Pm.c.n * Pm.K * Pm.L) ^ 2 := by
    have e2 : (16 * (Pm.c.n : ℝ) * Pm.K * Pm.L) ^ 2 = 256 * Pm.c.n ^ 2 * Pm.L ^ 2 * Pm.K ^ 2 := by ring
    have e3 : 256 * (Pm.c.n : ℝ) ^ 2 * Pm.L ^ 4 = 256 * Pm.c.n ^ 2 * Pm.L ^ 2 * Pm.L ^ 2 := by ring
    rw [e2, e3]
    exact mul_le_mul_of_nonneg_left hLK (by positivity)
  linarith

/-- `n² e^{-4L} ≤ 1/(256 L⁴)` -/
lemma n2q : (Pm.c.n : ℝ) ^ 2 * Real.exp (-(4 * Pm.L)) ≤ 1 / (256 * Pm.L ^ 4) := by
  have hL := L_pos hR
  have h := n2L4 hR hS
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos _) (by positivity)]
  linarith

/-- `n e^{-4L} ≤ 1/(256 L⁴)` -/
lemma nq : (Pm.c.n : ℝ) * Real.exp (-(4 * Pm.L)) ≤ 1 / (256 * Pm.L ^ 4) := by
  have hn : (1 : ℝ) ≤ Pm.c.n := by exact_mod_cast hR.n1
  have h1 : (Pm.c.n : ℝ) ≤ (Pm.c.n : ℝ) ^ 2 := by nlinarith
  have := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-(4 * Pm.L))).le
  linarith [n2q hR hS]

/-- `n β_l ≤ 1/(256 L⁴)` on the front range -/
lemma nbeta_front (l : ℕ) (hl : l ≤ Pm.bstar) : Pm.beta l * Pm.c.n ≤ 1 / (256 * Pm.L ^ 4) := by
  rw [PX.beta_front Pm l hl]
  have h1 := betaF_le hR l
  have hn := n_pos hR
  have := mul_le_mul_of_nonneg_right h1 hn.le
  have h2 := nq hR hS
  linarith

/-! ### `A_j'` and the multiplicities -/

lemma Aj_le (j : Fin Pm.c.n) : Pm.Aj j ≤ Pm.Q := by
  unfold PX.Aj PX.Q
  have hp : (0 : ℝ) < Pm.c.p j := by exact_mod_cast (Pm.c.prime j).pos
  have e : (Pm.c.p j : ℝ) ^ (Pm.c.k j) = Real.exp (Pm.c.k j * Pm.Lj j) := by
    unfold PX.Lj; rw [← Real.log_pow, Real.exp_log (by positivity)]
  rw [e]
  have := Real.exp_le_exp.2 (hR.kL j).2
  linarith

lemma Aj_ge (j : Fin Pm.c.n) : Real.exp (Pm.D - Pm.E) ≤ Pm.Aj j := by
  unfold PX.Aj
  have hp2 : (2 : ℝ) ≤ Pm.c.p j := by exact_mod_cast (Pm.c.prime j).two_le
  have hp : (0 : ℝ) < Pm.c.p j := by linarith
  have e : (Pm.c.p j : ℝ) ^ (Pm.c.k j) = Real.exp (Pm.c.k j * Pm.Lj j) := by
    unfold PX.Lj; rw [← Real.log_pow, Real.exp_log (by positivity)]
  have hpk : (2 : ℝ) ≤ (Pm.c.p j : ℝ) ^ (Pm.c.k j) :=
    le_trans hp2 (le_self_pow₀ (by linarith) (by have := Pm.c.one_le_k j; omega))
  rw [e] at hpk ⊢
  have h1 : Real.exp (Pm.D - Pm.E) * 2 ≤ Real.exp (Pm.c.k j * Pm.Lj j) := by
    have h2 : Real.exp (Pm.D - Pm.E) * 2 ≤ Real.exp (Pm.D - Pm.E / 2) := by
      have : Real.exp (Pm.D - Pm.E / 2) = Real.exp (Pm.D - Pm.E) * Real.exp (Pm.E / 2) := by
        rw [← Real.exp_add]; ring_nf
      rw [this]
      apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
      have : Real.log 2 ≤ Pm.E / 2 := by linarith [hS.E_log2]
      calc (2 : ℝ) = Real.exp (Real.log 2) := (Real.exp_log (by norm_num)).symm
        _ ≤ Real.exp (Pm.E / 2) := Real.exp_le_exp.2 this
    exact h2.trans (Real.exp_le_exp.2 (hS.kL_ge j))
  linarith

lemma Aj_pos' (j : Fin Pm.c.n) : 0 < Pm.Aj j := lt_of_lt_of_le (Real.exp_pos _) (Aj_ge hR hS j)

lemma u_small (I : Finset (Fin Pm.c.n)) (h : I.card ≤ 1) : Pm.u I = Pm.U := by
  unfold PX.u; rw [if_pos h]

/-- the quantity inside the floor -/
def yI (Pm : PX) (I : Finset (Fin Pm.c.n)) : ℝ := Real.exp (-Pm.F I.card * Pm.L) * ∏ j ∈ I, Pm.Aj j

lemma yI_ge (I : Finset (Fin Pm.c.n)) (h2 : 2 ≤ I.card) : 2 ≤ yI Pm I := by
  unfold yI
  have hcn : I.card ≤ Pm.c.n := by have := Finset.card_le_univ I; rwa [Fintype.card_fin] at this
  have hF := lay_floor hR I.card h2 hcn
  have hL := L_pos hR
  have hprod : Real.exp (Pm.D - Pm.E) ^ I.card ≤ ∏ j ∈ I, Pm.Aj j := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod₀ (fun j _ => (Real.exp_pos _).le) (fun j _ => Aj_ge hR hS j)
  rw [← Real.exp_nat_mul] at hprod
  have h1 : Real.exp (Pm.L) ≤ Real.exp (-Pm.F I.card * Pm.L) * Real.exp (I.card * (Pm.D - Pm.E)) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.2
    have hD : Pm.D = Pm.K * Pm.L := rfl
    have := mul_le_mul_of_nonneg_right hF hL.le
    have e : ((I.card : ℝ) * (Pm.K - Pm.E / Pm.L) - 1) * Pm.L = I.card * (Pm.D - Pm.E) - Pm.L := by
      rw [hD]; field_simp
    nlinarith
  have h2' : Real.exp (-Pm.F I.card * Pm.L) * Real.exp (I.card * (Pm.D - Pm.E)) ≤
      Real.exp (-Pm.F I.card * Pm.L) * ∏ j ∈ I, Pm.Aj j :=
    mul_le_mul_of_nonneg_left hprod (Real.exp_pos _).le
  have h3 : (2 : ℝ) ≤ Real.exp Pm.L := by
    have := Real.add_one_le_exp Pm.L; linarith [hR.L_big]
  linarith

lemma u_big (I : Finset (Fin Pm.c.n)) (h2 : 2 ≤ I.card) :
    (Pm.U : ℝ) * yI Pm I / 2 ≤ Pm.u I ∧ (Pm.u I : ℝ) ≤ Pm.U * yI Pm I := by
  have hy := yI_ge hR hS I h2
  have hu : (Pm.u I : ℝ) = Pm.U * (⌊yI Pm I⌋₊ : ℝ) := by
    unfold PX.u; rw [if_neg (by omega)]; push_cast; rfl
  have hU : (0 : ℝ) ≤ Pm.U := Nat.cast_nonneg _
  have hfl1 : (⌊yI Pm I⌋₊ : ℝ) ≤ yI Pm I := Nat.floor_le (by linarith)
  have hfl2 : yI Pm I - 1 < (⌊yI Pm I⌋₊ : ℝ) := Nat.sub_one_lt_floor _
  rw [hu]
  constructor
  · have : yI Pm I / 2 ≤ (⌊yI Pm I⌋₊ : ℝ) := by linarith
    have := mul_le_mul_of_nonneg_left this hU
    linarith
  · exact mul_le_mul_of_nonneg_left hfl1 hU

lemma u_pos (I : Finset (Fin Pm.c.n)) : (0 : ℝ) < Pm.u I := by
  have hU : (1 : ℝ) ≤ Pm.U := by exact_mod_cast hS.U1
  by_cases h : I.card ≤ 1
  · rw [u_small hR hS I h]; linarith
  · have := u_big hR hS I (by omega)
    have := yI_ge hR hS I (by omega)
    nlinarith

end SpherePack.X.EntXAux
