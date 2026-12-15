import SpherePack.RecX

/-!
# Consequences of Lemma 7.3 (`RecX`) used for the multiplicities `u_I`
-/

open Finset Real
noncomputable section
namespace SpherePack
namespace X
namespace PrimesXAux

variable {Pm : PX}

lemma rL0 (h : Pm.RecHyp) : 0 < Pm.L := by linarith [h.L_big]

lemma rK (h : Pm.RecHyp) : 4000 ≤ Pm.K := by
  have h1 := h.hK
  have h2 : (40 : ℝ) ≤ Pm.hstar := by exact_mod_cast h.h40
  linarith

lemma rK0 (h : Pm.RecHyp) : 0 < Pm.K := by linarith [rK h]

lemma rbstar1 (h : Pm.RecHyp) : 1 ≤ Pm.bstar := by
  have hh : (0 : ℝ) < Pm.hstar := by
    have : (40 : ℝ) ≤ Pm.hstar := by exact_mod_cast h.h40
    linarith
  exact Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (div_pos (pow_pos (rK0 h) 2) (pow_pos hh 2))).ne'

/-- `a_l ≤ 0.4 K` -/
lemma ra_le (h : Pm.RecHyp) (l : ℕ) (h2 : 2 ≤ l) (hln : l ≤ Pm.c.n) :
    Pm.F l - Pm.F (l - 1) ≤ 0.4 * Pm.K := by
  have ha : Pm.aL l ≤ 0.34 * Pm.K := (h.room l h2 hln ⟨0, by omega⟩).2.2.2.2.2.2
  have e : Pm.aL l = Pm.F l - Pm.F (l - 1) := rfl
  have hK := rK0 h
  linarith

/-- `a_l ≥ 2` -/
lemma ra_ge (h : Pm.RecHyp) (l : ℕ) (h2 : 2 ≤ l) (hln : l ≤ Pm.c.n) :
    2 ≤ Pm.F l - Pm.F (l - 1) :=
  (h.room l h2 hln ⟨0, by omega⟩).2.2.2.2.2.1

/-- `F_l ≤ K + 0.4 K (l - 1)` -/
lemma rF_le (h : Pm.RecHyp) : ∀ l, 1 ≤ l → l ≤ Pm.c.n → Pm.F l ≤ Pm.K + 0.4 * Pm.K * (l - 1) := by
  intro l hl
  induction l, hl using Nat.le_induction with
  | base => intro _; rw [PX.F_one]; norm_num
  | succ m hm ih =>
    intro hmn
    have ih' := ih (by omega)
    have ha := ra_le h (m + 1) (by omega) hmn
    rw [show m + 1 - 1 = m by omega] at ha
    push_cast
    linarith

/-- the ratio bound for the greedy count: `e^{-a_l L} ≤ (l-1)/(4n)` -/
lemma rexp_a_le (h : Pm.RecHyp) (l : ℕ) (h2 : 2 ≤ l) (hln : l ≤ Pm.c.n) :
    Real.exp (-((Pm.F l - Pm.F (l - 1)) * Pm.L)) ≤ ((l : ℝ) - 1) / (4 * Pm.c.n) := by
  have hL := rL0 h
  have hK := rK0 h
  have hn : (1 : ℝ) ≤ Pm.c.n := by exact_mod_cast h.n1
  have hlR : (2 : ℝ) ≤ l := by exact_mod_cast h2
  have ha := ra_ge h l h2 hln
  have hKe : 2 * Pm.K ≤ Real.exp Pm.L := by
    rw [← Real.exp_log (show (0 : ℝ) < 2 * Pm.K by positivity)]
    exact Real.exp_le_exp.mpr h.logK
  have he2 : Real.exp (2 * Pm.L) = Real.exp Pm.L ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
  have hnK := h.nK1
  have hsq : (2 * Pm.K) ^ 2 ≤ Real.exp Pm.L ^ 2 := pow_le_pow_left₀ (by positivity) hKe 2
  have h4n : 4 * (Pm.c.n : ℝ) ≤ Real.exp (2 * Pm.L) := by
    rw [he2]; nlinarith
  calc Real.exp (-((Pm.F l - Pm.F (l - 1)) * Pm.L)) ≤ Real.exp (-(2 * Pm.L)) :=
        Real.exp_le_exp.mpr (by nlinarith)
    _ = 1 / Real.exp (2 * Pm.L) := by rw [Real.exp_neg, one_div]
    _ ≤ 1 / (4 * Pm.c.n) := one_div_le_one_div_of_le (by positivity) h4n
    _ ≤ ((l : ℝ) - 1) / (4 * Pm.c.n) := div_le_div_of_nonneg_right (by linarith) (by positivity)

end PrimesXAux
end X
end SpherePack
