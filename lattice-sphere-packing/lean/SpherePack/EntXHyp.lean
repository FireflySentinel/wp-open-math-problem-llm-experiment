import SpherePack.EntXLay2
import SpherePack.EntXBlk

/-!
# The hypotheses `BlkHyp` for every prefix, from `Sz`
-/

open Finset Real

set_option linter.unusedSectionVars false

noncomputable section
namespace SpherePack.X.EntXAux

variable {Pm : PX} (hS : Sz Pm)
include hS

/-! ### unified layer facts for `2 ≤ l ≤ n` -/

lemma lay_floor (l : ℕ) (h2 : 2 ≤ l) (hln : l ≤ Pm.c.n) : Pm.F l ≤ l * (Pm.K - Pm.E / Pm.L) - 1 := by
  by_cases h : l ≤ Pm.bstar
  · exact front_floor hS l h2 h
  · exact back_floor hS l (by omega) hln

lemma lay_a (l : ℕ) (h2 : 2 ≤ l) (hln : l ≤ Pm.c.n) : 2 ≤ Pm.F l - Pm.F (l - 1) := by
  by_cases h : l ≤ Pm.bstar
  · have := front_a hS l h2 h; have := BF_nonneg hS l h2 h; linarith
  · exact back_a hS l (by omega) hln

lemma lay_delta (l : ℕ) (h1 : 1 ≤ l) (hln : l ≤ Pm.c.n) :
    1 / (2 * Pm.L) ≤ Pm.delta l ∧ Pm.delta l ≤ 1 / 8 := by
  have hL := L_pos hS
  have hLb := hS.L_big
  by_cases h : l ≤ Pm.bstar
  · have hd : Pm.delta l = 1 / 8 := by
      by_cases h1' : l = 1
      · subst h1'; exact delta_one Pm
      · exact (layer_front Pm l (by omega) h).2
    rw [hd]
    refine ⟨?_, le_rfl⟩
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  · obtain ⟨-, -, -, h4, h5⟩ := back_inv hS l (by omega) hln
    refine ⟨le_trans ?_ h4, h5⟩
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith

lemma lay_dL (l : ℕ) (h1 : 1 ≤ l) (hln : l ≤ Pm.c.n) : 4 ≤ Pm.delta l * l * Pm.L := by
  have hL := L_pos hS
  have hLb := hS.L_big
  by_cases h : l ≤ Pm.bstar
  · have hd : Pm.delta l = 1 / 8 := by
      by_cases h1' : l = 1
      · subst h1'; exact delta_one Pm
      · exact (layer_front Pm l (by omega) h).2
    rw [hd]
    have : (1 : ℝ) ≤ l := by exact_mod_cast h1
    nlinarith
  · obtain ⟨-, -, -, h4, -⟩ := back_inv hS l (by omega) hln
    have hl9 : (9 : ℝ) ≤ l := by exact_mod_cast (show 9 ≤ l by have := hS.bs8; omega)
    have : 10 / 16 ≤ Pm.delta l * Pm.L := by
      have := mul_le_mul_of_nonneg_right h4 hL.le
      have e : 10 / (16 * Pm.L) * Pm.L = 10 / 16 := by field_simp
      linarith
    nlinarith

lemma z_front (l : ℕ) (h2 : 2 ≤ l) (hl : l ≤ Pm.bstar) (j : Fin Pm.c.n) :
    Pm.z l j = 2 * Pm.yF l (Pm.F (l - 1)) - 1 / 8 := by
  unfold PX.z; rw [if_neg (by omega), if_pos hl]

lemma z_back (l : ℕ) (hl : Pm.bstar < l) (j : Fin Pm.c.n) :
    Pm.z l j = 2 * (Pm.sB l (Pm.F (l - 1)) : ℝ) - Pm.delta l := by
  unfold PX.z; rw [if_neg (by have := hS.bs8; omega), if_neg (by omega)]

lemma lay_z (l : ℕ) (h2 : 2 ≤ l) (hln : l ≤ Pm.c.n) (j : Fin Pm.c.n) :
    Pm.F l / l + 4 * Pm.delta l ≤ Pm.z l j := by
  by_cases h : l ≤ Pm.bstar
  · rw [z_front hS l h2 h j, (layer_front Pm l h2 h).2]
    have := front_z hS l h2 h; linarith
  · rw [z_back hS l (by omega) j]; exact back_z hS l (by omega) hln

lemma lay_zd (l : ℕ) (h2 : 2 ≤ l) (hln : l ≤ Pm.c.n) (j : Fin Pm.c.n) :
    Pm.z l j + Pm.delta l ≤ 2 * Pm.K := by
  by_cases h : l ≤ Pm.bstar
  · rw [z_front hS l h2 h j, (layer_front Pm l h2 h).2]
    have := (front_y hS l h2 h).2; linarith
  · rw [z_back hS l (by omega) j]
    have := back_zs hS l (by omega) hln; linarith

lemma lay_Fpos (l : ℕ) (h1 : 1 ≤ l) (hln : l ≤ Pm.c.n) : 0 < Pm.F l := by
  by_cases h : l ≤ Pm.bstar
  · exact (front_inv hS l h1 h).2.1
  · exact (back_inv hS l (by omega) hln).2.1

lemma lay_z0 (l : ℕ) (h1 : 1 ≤ l) (hln : l ≤ Pm.c.n) (j : Fin Pm.c.n) : 0 ≤ Pm.z l j := by
  by_cases h : l = 1
  · subst h; unfold PX.z; simp only [↓reduceIte]
    have hL := L_pos hS
    have : 0 ≤ Pm.Lj j := by linarith [hS.Lj_ge j]
    have : (0 : ℝ) ≤ Pm.c.k j := Nat.cast_nonneg _
    exact add_nonneg (div_nonneg (mul_nonneg (by assumption) (by assumption)) hL.le) (by norm_num)
  · have h2 : 2 ≤ l := by omega
    have := lay_z hS l h2 hln j
    have := lay_Fpos hS l h1 hln
    have := (lay_delta hS l h1 hln).1
    have hL := L_pos hS
    have : 0 < 1 / (2 * Pm.L) := by positivity
    have : (0 : ℝ) < l := by exact_mod_cast (show 0 < l by omega)
    have : 0 ≤ Pm.F l / l := by positivity
    linarith

/-! ### `A_j'` and the multiplicities -/

lemma Aj_le (j : Fin Pm.c.n) : Pm.Aj j ≤ Pm.Q := by
  unfold PX.Aj PX.Q
  have hp : (0 : ℝ) < Pm.c.p j := by exact_mod_cast (Pm.c.prime j).pos
  have e : (Pm.c.p j : ℝ) ^ (Pm.c.k j) = Real.exp (Pm.c.k j * Pm.Lj j) := by
    unfold PX.Lj; rw [← Real.log_pow, Real.exp_log (by positivity)]
  rw [e]
  have := Real.exp_le_exp.2 (hS.kL_le j)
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

lemma Aj_pos' (j : Fin Pm.c.n) : 0 < Pm.Aj j := lt_of_lt_of_le (Real.exp_pos _) (Aj_ge hS j)

lemma u_small (I : Finset (Fin Pm.c.n)) (h : I.card ≤ 1) : Pm.u I = Pm.U := by
  unfold PX.u; rw [if_pos h]

/-- the quantity inside the floor -/
def yI (Pm : PX) (I : Finset (Fin Pm.c.n)) : ℝ := Real.exp (-Pm.F I.card * Pm.L) * ∏ j ∈ I, Pm.Aj j

lemma yI_ge (I : Finset (Fin Pm.c.n)) (h2 : 2 ≤ I.card) : 2 ≤ yI Pm I := by
  unfold yI
  have hcn : I.card ≤ Pm.c.n := by have := Finset.card_le_univ I; rwa [Fintype.card_fin] at this
  have hF := lay_floor hS I.card h2 hcn
  have hL := L_pos hS
  have hprod : Real.exp (Pm.D - Pm.E) ^ I.card ≤ ∏ j ∈ I, Pm.Aj j := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod₀ (fun j _ => (Real.exp_pos _).le) (fun j _ => Aj_ge hS j)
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
    have := Real.add_one_le_exp Pm.L; linarith [hS.L_big]
  linarith

lemma u_big (I : Finset (Fin Pm.c.n)) (h2 : 2 ≤ I.card) :
    (Pm.U : ℝ) * yI Pm I / 2 ≤ Pm.u I ∧ (Pm.u I : ℝ) ≤ Pm.U * yI Pm I := by
  have hy := yI_ge hS I h2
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
  · rw [u_small hS I h]; linarith
  · have := u_big hS I (by omega)
    have := yI_ge hS I (by omega)
    nlinarith

end SpherePack.X.EntXAux
