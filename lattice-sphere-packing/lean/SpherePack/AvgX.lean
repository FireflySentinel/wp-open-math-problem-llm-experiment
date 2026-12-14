import SpherePack.SetupX
import SpherePack.Machine
import SpherePack.AvgMainX

/-!
# The averaging family (§4.3 of the proof)

Each non-trivial component `i` (rational structure `K_i^{r_i}`, `K_i = ℚ(ζ_{m_i})`, `m_i = ∏_{j ∈ i} p_j`)
is identified via `F ↦ ∑_t F(t) ζ^{∑_j t_j m_i/p_j}`; reduce modulo a prime `𝔭_i ∣ ℓ` of `ℤ[ζ_{m_i}]`, choose
random non-zero functionals on the residue spaces, keep the vectors whose reductions are killed, scale component
`i` by `q_i^{-1/d_i}`. Bad vectors are long (norm bound); the others are kept with probability `≤ ∏ q_i⁻¹`;
Riemann sums give the bounds of `AvgHyp` with `Wsub = V_S`, `D = secCovol S` over the proper supports.
-/

open Module Real
noncomputable section
namespace SpherePack
namespace X
namespace Config
variable (c : Config)

theorem avgHyp_of_rat (mult : c.Comp → ℕ) (hmult : ∀ i, 2 ≤ mult i) (Γ : Submodule ℤ (c.V mult))
    [DiscreteTopology Γ] [IsZLattice ℝ Γ] (hrat : c.IsRatLattice mult Γ)
    (hcov : ZLattice.covolume Γ = finrank ℝ (c.V mult) * vball (finrank ℝ (c.V mult)))
    (hprop : ∑ S ∈ Finset.univ.filter (fun S : Finset c.Comp => S.Nonempty ∧ S ≠ Finset.univ),
        vball (c.dS mult S) / c.secCovol mult Γ S ≤ 1 / (8 * (finrank ℝ (c.V mult) : ℝ) ^ 2)) :
    AvgHyp (Multiplicative c.Grp) (c.actV mult) (c.full mult) :=
  AvgAux.avgHyp_main hmult hrat hcov hprop

end Config
end X
end SpherePack
