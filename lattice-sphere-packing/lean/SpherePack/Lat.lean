import SpherePack.Params
import SpherePack.LatCount

/-!
# The global lattice and the exact section formula (§2.3, §4.1 of the proof)

For a configuration (a prefix of primes) the one-copy lattice `Λ` lives in `V (multL Ly)`. Reference lattice
`R`: integer points (on each component `ℤ^{u} ⊗ ⨂_{j} (sum-zero integer functions on ZMod p_j)`), each line
factor normalised to covolume 1. At the prime `p_j`, a fibre (all coordinates but the `j`-th fixed, `l-1` other
trivial ones) is `SP.FibX (p j) k (u_{l-1}) (g_l)` tensored with the reference lattice of the other non-trivial
factors (coordinate permutations of the multiplicity spaces only), and `L_j` is `SP.fibLatQ` there;
`R ⊆ L_j ⊆ p_j^{-k} R`. `Λ` is `L_j` at `p_j` and `R` elsewhere (CRT), with the product of the metric
scalings (`SP.fibScale`) of all primes; then `2 log covol(Λ ∩ V_S) = fiberSum (HsL) S` exactly and
`covol Λ = 1`. Finally `Γ₀ = (d v_d)^{1/d} ⊕_{b=-1}^{n} Λ_b^{R_b}` (`Λ₀ = ℤ^U`, `Λ₋₁ = ℤ`) in `V (Pm.mult)`.
-/

open Module Real
noncomputable section
namespace SpherePack
namespace Params

/-- `Γ₀` of §4.1: the glued lattice `LatL.Λtot` (`Lj j` at `p_j`, integral elsewhere) with the metric
`LatSec.τ` (the fibre scalings of all primes, the reference normalisation and `(d v_d)^{1/d}`). -/
def Gamma0 (Pm : Params) (d : ℕ) : Submodule ℤ (Pm.c.V Pm.mult) :=
  LatL.GammaT Pm (LatSec.τ Pm d) (fun i κ => (LatCount.τ_pos' d i κ).ne')

theorem Gamma0_props (Pm : Params) (d : ℕ) (hd : finrank ℝ (Pm.c.V Pm.mult) = d) (hd0 : 0 < d)
    (hg : ∀ l, 1 ≤ Pm.Ly.g l) (hU : 1 ≤ Pm.Ly.U)
    (hfib : ∀ (j : Fin Pm.c.n) (l : ℕ), 1 ≤ l → l ≤ Pm.c.n →
      HsL Pm.c Pm.Ly j l Finset.univ true = 0) :
    (∃ _ : DiscreteTopology (Pm.Gamma0 d), IsZLattice ℝ (Pm.Gamma0 d)) ∧
    (∀ a x, x ∈ Pm.Gamma0 d → Pm.c.actV Pm.mult a x ∈ Pm.Gamma0 d) ∧
    Pm.c.IsRatLattice Pm.mult (Pm.Gamma0 d) ∧
    ZLattice.covolume (Pm.Gamma0 d) = d * vball d ∧
    ∀ S : Finset Pm.c.Comp, S.Nonempty →
      Pm.c.secCovol Pm.mult (Pm.Gamma0 d) S =
        ((d : ℝ) * vball d) ^ ((Pm.c.dS Pm.mult S : ℝ) / d) *
          Real.exp ((∑ b ∈ (Finset.Icc 1 Pm.c.n).attach,
            (Pm.R b : ℝ) * (Pm.c.pre b (Finset.mem_Icc.mp b.2).2).fiberSum
              (HsL (Pm.c.pre b (Finset.mem_Icc.mp b.2).2) Pm.Ly)
              (Pm.c.secPre b (Finset.mem_Icc.mp b.2).2 S)) / 2) := by
  have hdv : 0 < (d : ℝ) * vball d := mul_pos (by exact_mod_cast hd0) (LatCount.vball_pos d)
  have hsec : ∀ S : Finset Pm.c.Comp, Pm.c.secCovol Pm.mult (Pm.Gamma0 d) S =
      ((d : ℝ) * vball d) ^ ((Pm.c.dS Pm.mult S : ℝ) / d) *
        Real.exp ((∑ b ∈ (Finset.Icc 1 Pm.c.n).attach,
          (Pm.R b : ℝ) * (Pm.c.pre b (Finset.mem_Icc.mp b.2).2).fiberSum
            (HsL (Pm.c.pre b (Finset.mem_Icc.mp b.2).2) Pm.Ly)
            (Pm.c.secPre b (Finset.mem_Icc.mp b.2).2 S)) / 2) := by
    intro S
    have h := LatSec.secCovol_GammaT d hdv S
    rw [LatY.card_YS, LatCount.sum_all] at h
    exact h
  refine ⟨LatL.GammaT_lat _ _, LatL.GammaT_actV _ _, LatL.GammaT_rat _ _, ?_, fun S _ => hsec S⟩
  obtain ⟨_, _⟩ := LatCount.GammaT_comap_lat (Pm := Pm) d Finset.univ
  show ZLattice.covolume (LatL.GammaT Pm (LatSec.τ Pm d) (fun i κ => (LatCount.τ_pos' d i κ).ne')) = _
  rw [LatCount.covol_eq_secCovol_univ, LatSec.secCovol_GammaT d hdv]
  have hc : (Fintype.card (LatY.YS Pm.c Pm.mult Finset.univ) : ℝ) = d := by
    rw [← hd, ← (LatY.ψV Pm.c Pm.mult).finrank_eq, Module.finrank_fintype_fun_eq_card]
  have hz : (∑ j : Fin Pm.c.n, ∑ o : LatSec.FibIdx j,
      SP.Hfib (Pm.c.p j) Pm.c.k (LatSec.ll o) (LatSec.ul o) (LatSec.gl o) (LatSec.sl o)
        (LatSec.secL Finset.univ o) (LatSec.secE Finset.univ o)) = 0 := by
    refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun o _ => ?_
    have h1 : LatSec.secL Finset.univ o = Finset.univ := by simp [LatSec.secL]
    have h2 : LatSec.secE Finset.univ o = true := by simp [LatSec.secE]
    rw [h1, h2]
    exact hfib j (LatSec.ll o) (LatL.cnt_pos Pm _ _ j (LatSec.ojb o) (LatSec.ohi o))
      (LatCount.ll_le j o)
  rw [hc, hz, zero_div, Real.exp_zero, mul_one, div_self (by exact_mod_cast hd0.ne'), Real.rpow_one]

end Params
end SpherePack
