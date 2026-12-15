import SpherePack.PrimesX6Aux1
import SpherePack.PrimesX6Aux2
import SpherePack.RecX

/-!
# The back segment of the layer recursion for the actual parameters (Proposition 8.1)

From Lemma 7.3 (`RecX`): the recursion (8.1) `l ξ_l = (l-1) ξ_{l-1} + s_l + λ + ε_l` for `b_* < l ≤ n`, the
hypotheses `BackHyp` (`ξ_l` decreases on the whole back range, `s_l ≥ 2`, `s_l/5 ≤ l(ξ_{l-1} - ξ_l) ≤ 2 s_l`), and
`F_n ≤ (3+λ) n + (b_* Ψ(ξ_{b_*}) + 2M² + ∑ s_l ε_l)/(2-λ)`, `M = ξ_{b_*}/2 + 1`.
-/

open Finset Real
noncomputable section
namespace SpherePack
namespace X
namespace PrimesX6Aux
namespace PXc
variable {Pm : PX}

/-- `s_l` -/
def sS (Pm : PX) (l : ℕ) : ℕ := Pm.sB l (Pm.F (l - 1))
/-- `ε_l = (s_l w + log(4/β_l) + 10)/L` -/
def epsL (Pm : PX) (l : ℕ) : ℝ :=
  (sS Pm l : ℝ) * Pm.w / Pm.L + Real.log (4 / Pm.beta l) / Pm.L + 10 / Pm.L

lemma rec_Lpos (h : Pm.RecHyp) : 0 < Pm.L := by have := h.L_big; linarith

lemma rec_npos (h : Pm.RecHyp) : (0 : ℝ) < Pm.c.n := by
  exact_mod_cast (show 0 < Pm.c.n by have := h.n1; omega)

lemma rec_bstar_ge (h : Pm.RecHyp) : (10000 : ℝ) ≤ Pm.bstar := by
  have hh : (40 : ℝ) ≤ Pm.hstar := by exact_mod_cast h.h40
  have hK : 100 * (Pm.hstar : ℝ) ≤ Pm.K := h.hK
  have h1 : (10000 : ℝ) ≤ Pm.K ^ 2 / (Pm.hstar : ℝ) ^ 2 := by
    rw [le_div_iff₀ (by positivity)]
    have : 0 ≤ 100 * (Pm.hstar : ℝ) := by positivity
    nlinarith
  exact h1.trans (Nat.le_ceil _)

lemma rec_bstar_two (h : Pm.RecHyp) : 2 ≤ Pm.bstar := by
  have := rec_bstar_ge h
  have : (2 : ℝ) ≤ Pm.bstar := by linarith
  exact_mod_cast this

lemma sS_eq (l : ℕ) (hl : 1 ≤ l) : sS Pm l = ⌈Pm.xiL (l - 1) / 2⌉₊ := by
  unfold sS PX.sB PX.xiL
  congr 2
  rw [Nat.cast_sub hl]; push_cast; ring

/-- (8.1) -/
lemma rec_back (h : Pm.RecHyp) (l : ℕ) (hlb : Pm.bstar < l) :
    (l : ℝ) * Pm.xiL l = ((l : ℝ) - 1) * Pm.xiL (l - 1) + sS Pm l + Pm.lam + epsL Pm l := by
  have hb2 := rec_bstar_two h
  have hl : 2 ≤ l := by omega
  obtain ⟨hF, -⟩ := Pm.F_back l hl hlb
  have hβ := Pm.beta_back l hlb
  unfold PX.xiL epsL sS
  have hl' : (2 : ℝ) ≤ l := by exact_mod_cast hl
  have hl1 : ((l - 1 : ℕ) : ℝ) = (l : ℝ) - 1 := by rw [Nat.cast_sub (by omega : 1 ≤ l)]; simp
  rw [hl1, hF, hβ]
  unfold PX.aB PX.Lp
  have hLp := rec_Lpos h
  have hne : (l : ℝ) - 1 ≠ 0 := by linarith
  have hlne : (l : ℝ) ≠ 0 := by linarith
  field_simp
  ring

lemma beta_pos_le (h : Pm.RecHyp) (l : ℕ) (hlb : Pm.bstar < l) (hln : l ≤ Pm.c.n) :
    0 < Pm.beta l ∧ Pm.beta l ≤ 1 := by
  obtain ⟨h1, h2⟩ := h.beta_back_bounds l hlb (by omega)
  have hn := rec_npos h
  have hb : (0 : ℝ) < Pm.bstar := by have := rec_bstar_ge h; linarith
  have hL := rec_Lpos h
  have he := h.eps0
  constructor
  · exact lt_of_lt_of_le (by positivity) h1
  · refine h2.trans ?_
    rw [div_le_one (by positivity)]
    have hl0 : (0 : ℝ) ≤ (l : ℝ) - 1 := by
      have : (1 : ℝ) ≤ l := by exact_mod_cast (show 1 ≤ l by omega)
      linarith
    have hl1 : (l : ℝ) - 1 ≤ Pm.c.n := by
      have : (l : ℝ) ≤ Pm.c.n := by exact_mod_cast hln
      linarith
    have h3 := mul_le_mul_of_nonneg_right h.eps1 hl0
    nlinarith

lemma eps_nonneg (h : Pm.RecHyp) (l : ℕ) (hlb : Pm.bstar < l) (hln : l ≤ Pm.c.n) :
    0 ≤ epsL Pm l := by
  obtain ⟨hβ0, hβ1⟩ := beta_pos_le h l hlb hln
  have hL := rec_Lpos h
  have hlog : 0 ≤ Real.log (4 / Pm.beta l) := by
    apply Real.log_nonneg; rw [le_div_iff₀ hβ0]; linarith
  have := h.w0
  unfold epsL
  positivity

lemma xi_gt3 (h : Pm.RecHyp) (l : ℕ) (h1 : 1 ≤ l) (hn : l ≤ Pm.c.n) : 3 < Pm.xiL l := by
  have h3 := h.Fbar_gt3 l h1 hn
  have hL := rec_Lpos h
  unfold PX.xiL; unfold PX.Fbar at h3
  have : 0 < 10 / Pm.L := by positivity
  linarith

/-- the facts of Lemma 7.3 on the back range, in the form of `BackHyp` -/
theorem backHyp (h : Pm.RecHyp) : BackHyp Pm.lam Pm.xiL (epsL Pm) (sS Pm) Pm.bstar Pm.c.n := by
  have hb2 := rec_bstar_two h
  refine ⟨fun l hl _ => sS_eq l (by omega), fun l hl _ => rec_back h l hl,
    fun l hl hln => by have := xi_gt3 h l (by omega) hln; linarith, fun l hl hln => ?_,
    fun l hl hln => ?_, fun l hl hln => ?_⟩
  · exact (h.back l hl hln).2.2.1
  · exact (h.back l hl hln).2.2.2.2.2.2.1
  · exact (h.back l hl hln).2.2.2.2.2.2.2

/-- (8.2) at `l = n`: `F_n ≤ (3+λ) n + (b_* Ψ(ξ_{b_*}) + 2M² + ∑ s_l ε_l)/(2-λ)` -/
theorem F_n_le (h : Pm.RecHyp) :
    Pm.F Pm.c.n ≤ (3 + Pm.lam) * Pm.c.n +
      (Pm.bstar * Psi Pm.lam (Pm.xiL Pm.bstar) + 2 * (Pm.xiL Pm.bstar / 2 + 1) ^ 2 +
        ∑ l ∈ Ioc Pm.bstar Pm.c.n, (sS Pm l : ℝ) * epsL Pm l) / (2 - Pm.lam) := by
  have hB := backHyp h
  have hbn := h.bn
  have hLp := rec_Lpos h
  have hseg := hB.segment Pm.c.n hbn.le le_rfl
  have hxn : 0 < Pm.xiL Pm.c.n := by have := xi_gt3 h Pm.c.n h.n1 le_rfl; linarith
  have hxb : 3 < Pm.xiL Pm.bstar := xi_gt3 h Pm.bstar (by have := rec_bstar_two h; omega) hbn.le
  have hlam0 : 0 ≤ Pm.lam := by linarith [h.lam0]
  have hlam2 : Pm.lam < 2 := by linarith [h.lam1]
  have hPsi := le_of_Psi Pm.lam hlam2 hxn
  have hnpos := rec_npos h
  have hFn : Pm.F Pm.c.n ≤ Pm.c.n * Pm.xiL Pm.c.n := by
    unfold PX.xiL
    rw [mul_add, mul_div_cancel₀ _ hnpos.ne']
    have : 0 ≤ (Pm.c.n : ℝ) * (10 / Pm.L) := by positivity
    linarith
  have hsum : ∑ l ∈ Ioc Pm.bstar Pm.c.n, ((sS Pm l : ℝ) - 1 - Pm.lam) * epsL Pm l ≤
      ∑ l ∈ Ioc Pm.bstar Pm.c.n, (sS Pm l : ℝ) * epsL Pm l := by
    apply sum_le_sum; intro l hl
    have hl' := mem_Ioc.1 hl
    have := eps_nonneg h l hl'.1 hl'.2
    nlinarith
  set M := Pm.xiL Pm.bstar / 2 + 1 with hM
  have hM0 : 0 ≤ M := by rw [hM]; linarith
  have hc1 : (⌈Pm.xiL Pm.bstar / 2⌉₊ : ℝ) ≤ M := by
    have := Nat.ceil_lt_add_one (show 0 ≤ Pm.xiL Pm.bstar / 2 by linarith)
    rw [hM]; linarith
  have hc2 : 0 ≤ 2 * M * (⌈Pm.xiL Pm.c.n / 2⌉₊ : ℝ) := by positivity
  have hmain : (Pm.c.n : ℝ) * Psi Pm.lam (Pm.xiL Pm.c.n) ≤
      Pm.bstar * Psi Pm.lam (Pm.xiL Pm.bstar) + 2 * M ^ 2 +
        ∑ l ∈ Ioc Pm.bstar Pm.c.n, (sS Pm l : ℝ) * epsL Pm l := by
    have : 2 * M * (⌈Pm.xiL Pm.bstar / 2⌉₊ : ℝ) ≤ 2 * M ^ 2 := by
      rw [sq, ← mul_assoc]; exact mul_le_mul_of_nonneg_left hc1 (by positivity)
    linarith
  have h2l : (0 : ℝ) < 2 - Pm.lam := by linarith
  calc Pm.F Pm.c.n ≤ Pm.c.n * Pm.xiL Pm.c.n := hFn
    _ ≤ Pm.c.n * (3 + Pm.lam + Psi Pm.lam (Pm.xiL Pm.c.n) / (2 - Pm.lam)) := by gcongr
    _ = (3 + Pm.lam) * Pm.c.n + (Pm.c.n * Psi Pm.lam (Pm.xiL Pm.c.n)) / (2 - Pm.lam) := by ring
    _ ≤ _ := by gcongr

end PXc
end PrimesX6Aux
end X
end SpherePack
