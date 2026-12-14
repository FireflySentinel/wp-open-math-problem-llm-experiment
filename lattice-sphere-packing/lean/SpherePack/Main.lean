import SpherePack.Machine
import SpherePack.Lat
import SpherePack.Ent
import SpherePack.Avg
import SpherePack.Comm
import SpherePack.Asy
import SpherePack.Primes
import SpherePack.MainAux

/-!
# Main theorem: `Δ_d^L ≥ 2^{-d} d³ exp(-C (log d)^{2/3} (log log d)^{1/3})` ((1) of the proof)
-/

open MeasureTheory Module Real Metric
noncomputable section
namespace SpherePack

/-- A lattice packing in `ℝ^d`: a full-rank lattice all of whose non-zero vectors have norm `≥ 1`
(balls of radius `1/2` centred at the lattice points are disjoint). -/
structure LatticePacking (d : ℕ) where
  L : Submodule ℤ (EuclideanSpace ℝ (Fin d))
  [discrete : DiscreteTopology L]
  [isLattice : IsZLattice ℝ L]
  sep : ∀ v ∈ L, v ≠ 0 → 1 ≤ ‖v‖

/-- density `vol(B(1/2)) / covol(L)` -/
def LatticePacking.density {d : ℕ} (P : LatticePacking d) : ℝ :=
  (volume (ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2))).toReal / ZLattice.covolume P.L

/-- `Δ_d^L`, the supremum of lattice packing densities -/
def latticeDensity (d : ℕ) : ℝ := ⨆ P : LatticePacking d, P.density

lemma density_le_one {d : ℕ} (P : LatticePacking d) : P.density ≤ 1 := by
  have := P.discrete
  have := P.isLattice
  unfold LatticePacking.density
  have hpos := ZLattice.covolume_pos P.L (volume : Measure (EuclideanSpace ℝ (Fin d)))
  rw [div_le_one hpos]
  let b := Module.Free.chooseBasis ℤ P.L
  have fund := ZLattice.isAddFundamentalDomain b (volume : Measure (EuclideanSpace ℝ (Fin d)))
  rw [ZLattice.covolume_eq_measure_fundamentalDomain P.L volume fund, measureReal_def]
  refine ENNReal.toReal_mono ((ZSpan.fundamentalDomain_isBounded _).measure_lt_top).ne ?_
  by_contra h
  rw [not_le] at h
  have : MeasurableVAdd P.L (EuclideanSpace ℝ (Fin d)) :=
    (inferInstance : MeasurableVAdd P.L.toAddSubgroup (EuclideanSpace ℝ (Fin d)))
  have : VAddInvariantMeasure P.L (EuclideanSpace ℝ (Fin d)) volume :=
    (inferInstance : VAddInvariantMeasure P.L.toAddSubgroup (EuclideanSpace ℝ (Fin d)) volume)
  obtain ⟨x, y, hxy, hne⟩ :=
    MeasureTheory.exists_pair_mem_lattice_not_disjoint_vadd fund
      measurableSet_ball.nullMeasurableSet h
  obtain ⟨z, hzx, hzy⟩ := Set.not_disjoint_iff.mp hne
  obtain ⟨u, hu, rfl⟩ := hzx
  obtain ⟨w, hw, hw'⟩ := hzy
  have hmem : ((x : EuclideanSpace ℝ (Fin d)) - y) ∈ P.L := sub_mem x.2 y.2
  have hne0 : ((x : EuclideanSpace ℝ (Fin d)) - y) ≠ 0 :=
    sub_ne_zero.mpr (fun h => hxy (Subtype.ext h))
  have h1 := P.sep _ hmem hne0
  have hw'' : (y : EuclideanSpace ℝ (Fin d)) + w = x + u := hw'
  have hxy' : (x : EuclideanSpace ℝ (Fin d)) - y = w - u := by
    rw [sub_eq_sub_iff_add_eq_add, ← hw'', add_comm]
  rw [hxy'] at h1
  have h2 := norm_sub_le w u
  rw [mem_ball_zero_iff] at hu hw
  linarith

lemma latticeDensity_bddAbove (d : ℕ) : BddAbove (Set.range (fun P : LatticePacking d => P.density)) :=
  ⟨1, by rintro _ ⟨P, rfl⟩; exact density_le_one P⟩

/-- Transport a lattice with minimum `≥ 1` in a `d`-dimensional inner product space to `ℝ^d`. -/
lemma exists_packing_of_lattice {d : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] (hfin : finrank ℝ V = d)
    (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L]
    (hsep : ∀ v ∈ L, v ≠ 0 → 1 ≤ ‖v‖) :
    ∃ P : LatticePacking d, ZLattice.covolume P.L = ZLattice.covolume L := by
  let e : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] V :=
    ((stdOrthonormalBasis ℝ V).reindex (finCongr hfin)).repr.symm
  let φ : EuclideanSpace ℝ (Fin d) ≃L[ℝ] V := e.toContinuousLinearEquiv
  refine ⟨{ L := ZLattice.comap ℝ L φ.toLinearMap
            discrete := inferInstance
            isLattice := inferInstance
            sep := ?_ }, ?_⟩
  · intro v hv hv0
    have hv' : e v ∈ L := hv
    have hev : e v ≠ 0 := fun h => hv0 (e.injective (h.trans (map_zero e).symm))
    have := hsep _ hv' hev
    rwa [LinearIsometryEquiv.norm_map] at this
  · have hmp : MeasurePreserving φ volume volume := e.measurePreserving
    exact ZLattice.covolume_comap L volume volume hmp

theorem exists_dense_packing : ∃ C : ℝ, 0 < C ∧ ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d →
    ∃ P : LatticePacking d, (2 : ℝ) ^ (-(d : ℝ)) * (d : ℝ) ^ 3 *
      Real.exp (-C * Real.log d ^ ((2 : ℝ) / 3) * Real.log (Real.log d) ^ ((1 : ℝ) / 3)) ≤ P.density := by
  obtain ⟨p₀, Cerr, hCerr, hlem3⟩ := SP.lemma3
  obtain ⟨c₀, d5, hc₀, hlem5⟩ := Params.lemma5 Cerr hCerr
  obtain ⟨dA, hasy⟩ := Params.proper_sum_le c₀ hc₀
  obtain ⟨dM, hmach⟩ := ellipsoid_machine
  obtain ⟨dG, hgood⟩ := Params.good_exists
  obtain ⟨C₁, hC₁, hfacts⟩ := Params.good_facts
  obtain ⟨dF, hfacts⟩ := hfacts p₀
  obtain ⟨dE, hE⟩ := Filter.eventually_atTop.mp
    ((eventually_m_bound C₁ hC₁.le).and (eventually_one_le_x.and (Filter.eventually_ge_atTop 1)))
  refine ⟨C₁ + 11, by linarith, max (max (max d5 dA) (max dM dG)) (max dF dE), fun d hd => ?_⟩
  obtain ⟨⟨⟨hd5, hdA⟩, hdM, hdG⟩, hdF, hdE⟩ := by simpa only [max_le_iff] using hd
  obtain ⟨hEm, hx, hd1⟩ := hE d hdE
  obtain ⟨Pm, hPm⟩ := hgood d hdG
  obtain ⟨hfin, hmult2, hg, hU, hMd, hk16, hpj, hs1, hsl, hprod⟩ := hfacts d hdF Pm hPm
  have hPm0 := hPm
  obtain ⟨hT, -, -, -, -, -, -, -, -, -, -, hg1, -⟩ := hPm0
  have hdpos : 0 < d := hd1
  have hdR : (0:ℝ) < d := by exact_mod_cast hdpos
  -- Lemmas 1-3 at every prime and every layer
  have hL3 : ∀ (j : Fin Pm.c.n) (l : ℕ), 1 ≤ l → l ≤ Pm.c.n →
      SP.Hfib (Pm.c.p j) Pm.c.k l (Pm.Ly.u (l - 1)) (Pm.Ly.g l) (Pm.Ly.s l) Finset.univ true = 0 ∧
      ∀ 𝓛 e, SP.rhs9 (Pm.c.p j) Pm.c.k l (Pm.Ly.u (l - 1)) (Pm.Ly.g l) (Pm.Ly.s l) Cerr 𝓛 e ≤
        SP.Hfib (Pm.c.p j) Pm.c.k l (Pm.Ly.u (l - 1)) (Pm.Ly.g l) (Pm.Ly.s l) 𝓛 e := by
    intro j l hl1 hln
    refine hlem3 (Pm.c.p j) Pm.c.k (hpj j).1 hk16 (hpj j).2 l _ _ _ hl1
      (Pm.Ly.one_le_u hU hg _) (fun h => ?_) (fun h2 => ?_)
    · subst h; exact ⟨hg1, hs1⟩
    · obtain ⟨ha, hb, hc⟩ := hsl l h2 hln
      exact ⟨ha, hb, hg l, hc j⟩
  -- the lattice Gamma0
  obtain ⟨⟨hdisc, hlat⟩, -, hrat, hcov, hsecf⟩ :=
    Pm.Gamma0_props d hfin hdpos hg hU (fun j l hl1 hln => (hL3 j l hl1 hln).1)
  -- (20), (21): the proper supports
  have hasyd := hasy d hdA Pm hPm hfin hg
    (fun b hb S => (Pm.c.pre b hb).fiberSum (HsL (Pm.c.pre b hb) Pm.Ly) S)
    (fun b hb hb1 => hlem5 d hd5 Pm hPm b hb hb1 (HsL (Pm.c.pre b hb) Pm.Ly)
      (fun j l 𝓛 e hl1 hlb => (hL3 (Fin.castLE hb j) l hl1 (hlb.trans hb)).2 𝓛 e))
  have hprop : ∑ S ∈ Finset.univ.filter (fun S : Finset Pm.c.Comp => S.Nonempty ∧ S ≠ Finset.univ),
      vball (Pm.c.dS Pm.mult S) / Pm.c.secCovol Pm.mult (Pm.Gamma0 d) S ≤
        1 / (8 * (finrank ℝ (Pm.c.V Pm.mult) : ℝ) ^ 2) := by
    rw [hfin]
    refine le_trans (le_of_eq ?_) hasyd
    refine Finset.sum_congr rfl (fun S hS => ?_)
    rw [Finset.mem_filter] at hS
    rw [hsecf S hS.2.1]
  have havg := Pm.c.avgHyp_of_rat Pm.mult hmult2 (Pm.Gamma0 d) hrat (by rw [hcov, hfin]) hprop
  -- deformations and free orbits
  obtain ⟨m, H, hHdef, hHcomm, hm⟩ := Pm.c.deform_exists Pm.mult (hmult2 _)
  obtain ⟨hf1, hf2, hf3⟩ := Pm.c.full_props Pm.mult
  have hcardG : (Fintype.card (Multiplicative Pm.c.Grp) : ℝ) = Pm.c.M := by
    exact_mod_cast Pm.c.card_Grp
  have hMpos : (0:ℝ) < Pm.c.M := by
    rw [← hcardG]; exact_mod_cast Fintype.card_pos
  rw [hT] at hprod
  have hm' : (d:ℝ) ^ ((19:ℝ) / 10) ≤ m := m_bound hdR hMd hprod hm hEm
  have hmpos : (0:ℝ) < m := lt_of_lt_of_le (Real.rpow_pos_of_pos hdR _) hm'
  -- the ellipsoid machine
  obtain ⟨L, ⟨hLd, hLl⟩, hLsep, hLcov⟩ := hmach (V := Pm.c.V Pm.mult) (by rw [hfin]; exact hdM)
    (Multiplicative Pm.c.Grp) (Pm.c.actV Pm.mult) H hHdef hHcomm (by rw [hfin]; exact hm')
    (by rw [hfin, hcardG]; exact hMd) (Pm.c.full Pm.mult) hf1 hf2 hf3 havg
  -- transport to R^d and the final estimate
  obtain ⟨P, hcovP⟩ := exists_packing_of_lattice hfin L hLsep
  refine ⟨P, ?_⟩
  unfold LatticePacking.density
  rw [hcovP, volume_ball_half_toReal d hdpos]
  rw [hfin, hcardG] at hLcov
  exact final_estimate hx (vball_pos d) (ZLattice.covolume_pos L volume) hMpos hmpos hprod hm hLcov

/-- (1) of the proof: `Δ_d^L ≥ 2^{-d} d³ exp(-C_* (log d)^{2/3} (log log d)^{1/3})`. -/
theorem main : ∃ C : ℝ, 0 < C ∧ ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d →
    (2 : ℝ) ^ (-(d : ℝ)) * (d : ℝ) ^ 3 *
      Real.exp (-C * Real.log d ^ ((2 : ℝ) / 3) * Real.log (Real.log d) ^ ((1 : ℝ) / 3)) ≤
      latticeDensity d := by
  obtain ⟨C, hC, d₀, h⟩ := exists_dense_packing
  refine ⟨C, hC, d₀, fun d hd => ?_⟩
  obtain ⟨P, hP⟩ := h d hd
  exact hP.trans (le_ciSup (latticeDensity_bddAbove d) P)

end SpherePack
