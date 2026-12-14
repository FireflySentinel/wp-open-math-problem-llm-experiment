import SpherePack.ParamsX
import SpherePack.SPX
import SpherePack.LatXAuxCount

/-!
# The global lattice for the proof with explicit constants (§2.5, §4.1)

As `Lat.lean`, with per-prime `k_j` and fibres indexed by `(j, I)`: the fibre of `p_j` over `i'` (trivial set `I ∋ j`,
`J = I \ {j}`) is `SPX.FibX (p j) (k j) (u_J) (u_I)` tensored with the reference lattice of the other non-trivial
factors, and `L_j` there is `SPX.fibLatQ` with the parameters `fpar Pm j I` (layer `|I|`, `s_{|I|,j}`, `δ_{|I|}`,
`z_{|I|,j}`, `L`, front iff `|I| ≤ b_*`). `p_j^{k_j} R ⊆ L_j ⊆ p_j^{-k_j} R`; CRT; `2 log covol(Λ_b ∩ V_S) = fiberSum`.
`Γ₀ = (d v_d)^{1/d} ⊕_{b=-1}^{n} Λ_b^{R_b}` in `V (Pm.mult)`.
-/

open Module Real
noncomputable section
namespace SpherePack
namespace X
namespace PX

/-- the fibre parameters of the fibre `(j, I)` -/
def fpar (Pm : PX) (j : Fin Pm.c.n) (I : Finset (Fin Pm.c.n)) : SPX.FibPar where
  l := I.card
  s := Pm.s I.card j
  δ := Pm.delta I.card
  z := Pm.z I.card j
  L := Pm.L
  front := decide (I.card ≤ Pm.bstar)

/-- the fibre section functions of the prefix `b` -/
def HsX (Pm : PX) (b : ℕ) (hb : b ≤ Pm.c.n) (j : Fin (Pm.c.pre b hb).n) (I : Finset (Fin (Pm.c.pre b hb).n))
    (𝓛 : Finset (Line ((Pm.c.pre b hb).p j) ((Pm.c.pre b hb).k j))) (e : Bool) : ℝ :=
  SPX.Hfib (Pm.c.p (Fin.castLE hb j)) (Pm.c.k (Fin.castLE hb j))
    (Pm.u ((I.erase j).map (Fin.castLEEmb hb))) (Pm.u (I.map (Fin.castLEEmb hb)))
    (Pm.fpar (Fin.castLE hb j) (I.map (Fin.castLEEmb hb))) 𝓛 e

/-- `Γ₀`: the glued lattice `LatXAux.L.Λtot` (`Lj j` at `p_j`, integral elsewhere) with the metric
`LatXAux.Sec.τ` (the fibre scalings of all primes, the reference normalisation and `(d v_d)^{1/d}`). -/
def Gamma0 (Pm : PX) (d : ℕ) : Submodule ℤ (Pm.c.V Pm.mult) :=
  LatXAux.L.GammaT Pm (LatXAux.Sec.τ Pm d) (fun i κ => (LatXAux.Count.τ_pos' d i κ).ne')

theorem Gamma0_props (Pm : PX) (d : ℕ) (hd : finrank ℝ (Pm.c.V Pm.mult) = d) (hd0 : 0 < d)
    (hu : ∀ I, 1 ≤ Pm.u I)
    (hfib : ∀ (j : Fin Pm.c.n) (I : Finset (Fin Pm.c.n)), j ∈ I →
      SPX.Hfib (Pm.c.p j) (Pm.c.k j) (Pm.u (I.erase j)) (Pm.u I) (Pm.fpar j I) Finset.univ true = 0) :
    (∃ _ : DiscreteTopology (Pm.Gamma0 d), IsZLattice ℝ (Pm.Gamma0 d)) ∧
    (∀ a x, x ∈ Pm.Gamma0 d → Pm.c.actV Pm.mult a x ∈ Pm.Gamma0 d) ∧
    Pm.c.IsRatLattice Pm.mult (Pm.Gamma0 d) ∧
    ZLattice.covolume (Pm.Gamma0 d) = d * vball d ∧
    ∀ S : Finset Pm.c.Comp, S.Nonempty →
      Pm.c.secCovol Pm.mult (Pm.Gamma0 d) S =
        ((d : ℝ) * vball d) ^ ((Pm.c.dS Pm.mult S : ℝ) / d) *
          Real.exp ((∑ b ∈ (Finset.Icc 1 Pm.c.n).attach,
            (Pm.R b : ℝ) * (Pm.c.pre b (Finset.mem_Icc.mp b.2).2).fiberSum
              (Pm.HsX b (Finset.mem_Icc.mp b.2).2)
              (Pm.c.secPre b (Finset.mem_Icc.mp b.2).2 S)) / 2) := by
  have hdv : 0 < (d : ℝ) * vball d := mul_pos (by exact_mod_cast hd0) (LatXAux.Count.vball_pos d)
  have hsec : ∀ S : Finset Pm.c.Comp, Pm.c.secCovol Pm.mult (Pm.Gamma0 d) S =
      ((d : ℝ) * vball d) ^ ((Pm.c.dS Pm.mult S : ℝ) / d) *
        Real.exp ((∑ b ∈ (Finset.Icc 1 Pm.c.n).attach,
          (Pm.R b : ℝ) * (Pm.c.pre b (Finset.mem_Icc.mp b.2).2).fiberSum
            (Pm.HsX b (Finset.mem_Icc.mp b.2).2)
            (Pm.c.secPre b (Finset.mem_Icc.mp b.2).2 S)) / 2) := by
    intro S
    have h := LatXAux.Sec.secCovol_GammaT d hdv S
    rw [LatXAux.Y.card_YS, LatXAux.Count.sum_all] at h
    exact h
  refine ⟨LatXAux.L.GammaT_lat _ _, LatXAux.L.GammaT_actV _ _, LatXAux.L.GammaT_rat _ _, ?_,
    fun S _ => hsec S⟩
  obtain ⟨_, _⟩ := LatXAux.Count.GammaT_comap_lat (Pm := Pm) d Finset.univ
  show ZLattice.covolume
    (LatXAux.L.GammaT Pm (LatXAux.Sec.τ Pm d) (fun i κ => (LatXAux.Count.τ_pos' d i κ).ne')) = _
  rw [LatXAux.Count.covol_eq_secCovol_univ, LatXAux.Sec.secCovol_GammaT d hdv]
  have hc : (Fintype.card (LatXAux.Y.YS Pm.c Pm.mult Finset.univ) : ℝ) = d := by
    rw [← hd, ← (LatXAux.Y.ψV Pm.c Pm.mult).finrank_eq, Module.finrank_fintype_fun_eq_card]
  have hz : (∑ j : Fin Pm.c.n, ∑ o : LatXAux.Sec.FibIdx j,
      SPX.Hfib (Pm.c.p j) (Pm.c.k j) (LatXAux.Sec.ul o) (LatXAux.Sec.gl o) (LatXAux.Sec.fpo o)
        (LatXAux.Sec.secL Finset.univ o) (LatXAux.Sec.secE Finset.univ o)) = 0 := by
    refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun o _ => ?_
    have h1 : LatXAux.Sec.secL Finset.univ o = Finset.univ := by simp [LatXAux.Sec.secL]
    have h2 : LatXAux.Sec.secE Finset.univ o = true := by simp [LatXAux.Sec.secE]
    rw [h1, h2]
    exact hfib j _ (LatXAux.L.mem_Ib Pm _ _ j (LatXAux.Sec.ojb o) (LatXAux.Sec.ohi o))
  rw [hc, hz, zero_div, Real.exp_zero, mul_one, div_self (by exact_mod_cast hd0.ne'), Real.rpow_one]

end PX
end X
end SpherePack
