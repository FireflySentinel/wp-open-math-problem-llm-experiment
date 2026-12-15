import SpherePack.Defs

/-!
# Lattice packings and the lattice packing density `Δ_d^L`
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

end SpherePack
