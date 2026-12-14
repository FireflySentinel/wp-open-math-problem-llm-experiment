import SpherePack.ParamsX

/-!
# The layer recursion of §2.2 of the proof with explicit constants, under explicit size hypotheses

`Sz Pm` collects the sizes of `L, K, E, h_*, b_*, n` that hold for large `d`; from it we derive the facts (7)
used in Lemma 5: `δ_l ≥ 1/(2L)`, `z_l ≥ f_l + 4δ_l`, `a_l ≥ 2`, `F_l ≤ l(K - E/L) - 1`, `z_l + δ_l ≤ 2K`.
Front segment: `F_l² ≥ K²(2l+1)/3` and `F_l ≤ √l (K + c₂ + (l-2) c̄)`; back segment: `F_l² ≥ (2/3) K² l`
and `f_l ≤ 2h_* + (3/20) K + C₂ (l - b_*)/b_*`.
-/

open Finset Real

set_option linter.unusedSectionVars false

noncomputable section
namespace SpherePack.X.EntXAux

variable (Pm : PX)

/-- `B̄ = log(4 K L⁴ n)/L`, a bound for `B_l` (`l ≥ 3`) -/
def Bbar : ℝ := Real.log (4 * Pm.K * Pm.L ^ 4 * Pm.c.n) / Pm.L
/-- `c̄ = 2 B̄ + 4` -/
def cbar : ℝ := 2 * Bbar Pm + 4
/-- `c₂ = 2 B₂ + 4` -/
def c2 : ℝ := 2 * Pm.BF 2 + 4
/-- `Λ = log(8 n L/ε)` -/
def Lam : ℝ := Real.log (8 * Pm.c.n * Pm.L / Pm.eps)
/-- `C₂ = 3 + Λ/L` -/
def C2 : ℝ := 3 + Lam Pm / Pm.L

/-- the size hypotheses -/
structure Sz : Prop where
  n1 : 1 ≤ Pm.c.n
  L_big : 10000 ≤ Pm.L
  w_pos : 0 < Pm.w
  w_le : Pm.w ≤ 1
  Lj_ge : ∀ j, Pm.L ≤ Pm.Lj j
  Lj_le : ∀ j, Pm.Lj j ≤ Pm.L + Pm.w
  h20 : (20 : ℝ) ≤ Pm.hstar
  bs_ge : Pm.K ^ 2 / (Pm.hstar : ℝ) ^ 2 ≤ Pm.bstar
  bs_le : (Pm.bstar : ℝ) ≤ 2 * Pm.K ^ 2 / (Pm.hstar : ℝ) ^ 2
  bs8 : 8 ≤ Pm.bstar
  bs_n : Pm.bstar ≤ Pm.c.n
  E0 : 0 ≤ Pm.E
  K_pos : 0 < Pm.K
  hc2 : c2 Pm + Pm.E / Pm.L + 3 ≤ Pm.K / 10
  Bbar_nonneg : 0 ≤ Bbar Pm
  hcbar : 10 * cbar Pm ≤ Pm.hstar
  hC2 : 2 * Pm.hstar + C2 Pm * Pm.hstar ^ 2 + C2 Pm + Pm.E / Pm.L + 3 ≤ 3 / 10 * Pm.K
  hhL : (Pm.hstar : ℝ) ^ 2 * Pm.L ≤ 12 * Pm.K
  nK : (Pm.c.n : ℝ) ≤ Pm.K ^ 2 / 6
  lam0 : 0 ≤ Pm.lam
  lam1 : Pm.lam ≤ 1
  eps0 : 0 < Pm.eps
  eps1 : Pm.eps ≤ 1 / 16
  Lam0 : 0 ≤ Lam Pm
  kL_le : ∀ j, (Pm.c.k j : ℝ) * Pm.Lj j ≤ Pm.D
  kL_ge : ∀ j, Pm.D - Pm.E / 2 ≤ (Pm.c.k j : ℝ) * Pm.Lj j
  E_log2 : 2 * Real.log 2 ≤ Pm.E
  nKL : 16 * Pm.c.n * Pm.K * Pm.L ≤ Real.exp (2 * Pm.L)
  nDE : 4 * Pm.c.n ≤ Real.exp (Pm.D - Pm.E)
  U1 : 1 ≤ Pm.U

/-! ### the recursion -/

lemma F_one : Pm.F 1 = Pm.K := by simp [PX.F, PX.layer]
lemma delta_one : Pm.delta 1 = 1 / 8 := by simp [PX.delta, PX.layer]

lemma layer_front (l : ℕ) (h2 : 2 ≤ l) (hl : l ≤ Pm.bstar) :
    Pm.F l = Pm.F (l - 1) + Pm.aF l (Pm.F (l - 1)) ∧ Pm.delta l = 1 / 8 := by
  obtain ⟨m, rfl⟩ : ∃ m, l = m + 2 := ⟨l - 2, by omega⟩
  have e : m + 2 - 1 = m + 1 := by omega
  simp only [PX.F, PX.delta, e]
  constructor <;> simp [PX.layer, hl]

lemma layer_back (l : ℕ) (h2 : 2 ≤ l) (hl : Pm.bstar < l) :
    Pm.F l = Pm.F (l - 1) + Pm.aB l (Pm.F (l - 1)) (Pm.delta (l - 1)) ∧
      Pm.delta l = Pm.deltaB l (Pm.F (l - 1)) := by
  obtain ⟨m, rfl⟩ : ∃ m, l = m + 2 := ⟨l - 2, by omega⟩
  have e : m + 2 - 1 = m + 1 := by omega
  have hn : ¬ (m + 2 ≤ Pm.bstar) := by omega
  simp only [PX.F, PX.delta, e]
  constructor <;> simp [PX.layer, hn]

section
variable {Pm}
variable (hS : Sz Pm)
include hS

lemma L_pos : 0 < Pm.L := by linarith [hS.L_big]

lemma Lm4 : Pm.L ^ (-(4 : ℝ)) = 1 / Pm.L ^ 4 := by
  rw [Real.rpow_neg (L_pos hS).le, one_div]
  congr 1
  exact_mod_cast Real.rpow_natCast Pm.L 4

lemma n_pos : (0 : ℝ) < Pm.c.n := by exact_mod_cast hS.n1

lemma nonempty_fin : Nonempty (Fin Pm.c.n) := ⟨⟨0, hS.n1⟩⟩

lemma hstar_pos : (0 : ℝ) < Pm.hstar := by linarith [hS.h20]

lemma K_ge_h : (Pm.hstar : ℝ) ≤ Pm.K := by
  have h1 := hS.bs_le
  have h8 : (8 : ℝ) ≤ Pm.bstar := by exact_mod_cast hS.bs8
  have hh := hstar_pos hS
  have : 4 * (Pm.hstar : ℝ) ^ 2 ≤ Pm.K ^ 2 := by
    rw [le_div_iff₀ (by positivity)] at h1; nlinarith
  nlinarith [hS.K_pos]

lemma betaF_pos (l : ℕ) (h2 : 2 ≤ l) : 0 < Pm.betaF l := by
  unfold PX.betaF
  rw [Lm4 hS]
  have hl : (1 : ℝ) < l := by exact_mod_cast h2
  have hL := L_pos hS
  have hn := n_pos hS
  have : 0 < (if l = 2 then Real.exp (-2 * Pm.E) / Pm.c.n else 1) := by
    split_ifs
    · positivity
    · norm_num
  have : 0 < (l : ℝ) - 1 := by linarith
  positivity

lemma betaF_le (l : ℕ) (h2 : 2 ≤ l) (hl : l ≤ Pm.bstar) : Pm.betaF l ≤ 1 / Pm.L ^ 4 := by
  unfold PX.betaF
  rw [Lm4 hS]
  have hL := L_pos hS
  have hn := n_pos hS
  have hln : (l : ℝ) - 1 ≤ Pm.c.n := by
    have : (l : ℝ) ≤ Pm.c.n := by exact_mod_cast hl.trans hS.bs_n
    linarith
  have hl1 : (0 : ℝ) ≤ (l : ℝ) - 1 := by
    have : (2 : ℝ) ≤ l := by exact_mod_cast h2
    linarith
  have hf : (if l = 2 then Real.exp (-2 * Pm.E) / Pm.c.n else 1) ≤ 1 := by
    split_ifs
    · rw [div_le_one hn]
      have : Real.exp (-2 * Pm.E) ≤ 1 := Real.exp_le_one_iff.2 (by linarith [hS.E0])
      have : (1 : ℝ) ≤ Pm.c.n := by exact_mod_cast hS.n1
      linarith
    · exact le_rfl
  have hf0 : 0 ≤ (if l = 2 then Real.exp (-2 * Pm.E) / Pm.c.n else 1) := by
    split_ifs
    · positivity
    · norm_num
  have h1 : 1 / Pm.L ^ 4 * ((l : ℝ) - 1) / Pm.c.n ≤ 1 / Pm.L ^ 4 := by
    rw [mul_div_assoc]
    have : ((l : ℝ) - 1) / Pm.c.n ≤ 1 := by rw [div_le_one hn]; exact hln
    have : 0 ≤ ((l : ℝ) - 1) / Pm.c.n := div_nonneg hl1 hn.le
    have : 0 < 1 / Pm.L ^ 4 := by positivity
    nlinarith
  have h0 : 0 ≤ 1 / Pm.L ^ 4 * ((l : ℝ) - 1) / Pm.c.n := by positivity
  nlinarith

lemma BF_nonneg (l : ℕ) (h2 : 2 ≤ l) (hl : l ≤ Pm.bstar) : 0 ≤ Pm.BF l := by
  unfold PX.BF
  have hb := betaF_pos hS l h2
  have hb1 := betaF_le hS l h2 hl
  have hL := L_pos hS
  have hL4 : 1 / Pm.L ^ 4 ≤ 1 := by
    rw [div_le_one (by positivity)]
    have : (1 : ℝ) ≤ Pm.L := by linarith [hS.L_big]
    exact one_le_pow₀ this
  have hK := hS.K_pos
  have hKh := K_ge_h hS
  have h20 := hS.h20
  apply div_nonneg _ hL.le
  apply Real.log_nonneg
  rw [le_div_iff₀ hb]
  linarith

lemma BF_le_Bbar (l : ℕ) (h3 : 3 ≤ l) (hl : l ≤ Pm.bstar) : Pm.BF l ≤ Bbar Pm := by
  unfold PX.BF Bbar
  have hb := betaF_pos hS l (by omega)
  have hL := L_pos hS
  have hn := n_pos hS
  have hK := hS.K_pos
  apply div_le_div_of_nonneg_right _ hL.le
  apply Real.log_le_log (by positivity)
  have hne : l ≠ 2 := by omega
  have hbeta : Pm.betaF l = 1 / Pm.L ^ 4 * ((l : ℝ) - 1) / Pm.c.n := by
    unfold PX.betaF; rw [Lm4 hS, if_neg hne, mul_one]
  rw [hbeta, div_le_iff₀ (by rw [← hbeta]; exact hb)]
  have hl1 : (1 : ℝ) ≤ (l : ℝ) - 1 := by
    have : (3 : ℝ) ≤ l := by exact_mod_cast h3
    linarith
  have e : 4 * Pm.K * Pm.L ^ 4 * Pm.c.n * (1 / Pm.L ^ 4 * ((l : ℝ) - 1) / Pm.c.n) =
      4 * Pm.K * ((l : ℝ) - 1) := by
    field_simp
  rw [e]
  nlinarith

lemma iSup_ge (f : Fin Pm.c.n → ℝ) (j : Fin Pm.c.n) : f j ≤ ⨆ i, f i :=
  le_ciSup (Set.finite_range f).bddAbove j

lemma iSup_le' (f : Fin Pm.c.n → ℝ) (b : ℝ) (h : ∀ j, f j ≤ b) : ⨆ i, f i ≤ b := by
  have := nonempty_fin hS
  exact ciSup_le h

lemma aF_ge (l : ℕ) (Fp : ℝ) (hy : 0 ≤ Pm.yF l Fp) : Pm.BF l + Pm.yF l Fp ≤ Pm.aF l Fp := by
  unfold PX.aF
  have j0 : Fin Pm.c.n := ⟨0, hS.n1⟩
  have hL := L_pos hS
  have hLj := (hS.Lj_ge j0)
  have hLj0 : 0 < Pm.Lj j0 := by linarith
  have h1 : Pm.yF l Fp * Pm.L / Pm.Lj j0 ≤ (Pm.sF l Fp j0 : ℝ) := Nat.le_ceil _
  have h2 : Pm.yF l Fp ≤ (Pm.sF l Fp j0 : ℝ) * Pm.Lj j0 / Pm.L := by
    rw [le_div_iff₀ hL]
    rw [div_le_iff₀ hLj0] at h1
    linarith
  have h3 := iSup_ge hS (fun j => (Pm.sF l Fp j : ℝ) * Pm.Lj j / Pm.L) j0
  linarith

lemma aF_le (l : ℕ) (Fp : ℝ) (hy : 0 ≤ Pm.yF l Fp) :
    Pm.aF l Fp ≤ Pm.BF l + Pm.yF l Fp + 1 + Pm.w / Pm.L := by
  unfold PX.aF
  have hL := L_pos hS
  suffices h : ⨆ j, (Pm.sF l Fp j : ℝ) * Pm.Lj j / Pm.L ≤ Pm.yF l Fp + 1 + Pm.w / Pm.L by linarith
  refine iSup_le' hS _ _ (fun j => ?_)
  have hLj := hS.Lj_ge j
  have hLj2 := hS.Lj_le j
  have hLj0 : 0 < Pm.Lj j := by linarith
  have h1 : (Pm.sF l Fp j : ℝ) < Pm.yF l Fp * Pm.L / Pm.Lj j + 1 :=
    Nat.ceil_lt_add_one (div_nonneg (mul_nonneg hy hL.le) hLj0.le)
  rw [div_le_iff₀ hL]
  have h2 : (Pm.sF l Fp j : ℝ) * Pm.Lj j ≤ (Pm.yF l Fp * Pm.L / Pm.Lj j + 1) * Pm.Lj j :=
    mul_le_mul_of_nonneg_right h1.le hLj0.le
  have e : (Pm.yF l Fp * Pm.L / Pm.Lj j + 1) * Pm.Lj j = Pm.yF l Fp * Pm.L + Pm.Lj j := by
    field_simp
  have e2 : (Pm.yF l Fp + 1 + Pm.w / Pm.L) * Pm.L = Pm.yF l Fp * Pm.L + Pm.L + Pm.w := by
    field_simp
  rw [e2]
  linarith

end

end SpherePack.X.EntXAux
