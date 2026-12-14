import Mathlib

/-!
# Lattice packings: the upper density of the ball packing centred at a lattice

For a full-rank lattice `L ⊆ ℝ^d` with minimum `≥ 1`, the upper density of the packing of balls of
radius `1/2` centred at the points of `L` is at least `vol(B(1/2)) / covol(L)`
(lattice point counting, `ZLattice.covolume.tendsto_card_le_div'`).
-/

open MeasureTheory Module Real Metric Filter Topology
noncomputable section
namespace SpherePack
namespace GenAux

variable {d : ℕ}


/-- lattice points in the closed ball of radius `r` (written as `‖x‖^d ≤ r^d`) -/
def lpts (L : Submodule ℤ (EuclideanSpace ℝ (Fin d))) (r : ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | x ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin d))) ∧ ‖x‖ ^ d ≤ r ^ d} ∩ (L : Set (EuclideanSpace ℝ (Fin d)))

lemma nontrivial_of_pos (hd : 0 < d) : Nontrivial (EuclideanSpace ℝ (Fin d)) :=
  Module.nontrivial_of_finrank_pos (R := ℝ) (by simp [hd])

lemma setOf_norm_pow_le_one (hd : 0 < d) :
    {x : EuclideanSpace ℝ (Fin d) | x ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin d))) ∧ ‖x‖ ^ d ≤ 1} = closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 := by
  ext x
  simp only [Set.mem_univ, true_and, Set.mem_ofPred_eq, mem_closedBall_zero_iff]
  exact pow_le_one_iff_of_nonneg (norm_nonneg x) hd.ne'

/-- Lattice point counting in balls: `#(L ∩ B̄(0,r)) / r^d → vol(B(0,1)) / covol(L)`. -/
lemma tendsto_card_lpts (hd : 0 < d) (L : Submodule ℤ (EuclideanSpace ℝ (Fin d))) [DiscreteTopology L]
    [IsZLattice ℝ L] :
    Tendsto (fun r : ℝ => (Nat.card (lpts L r) : ℝ) / r ^ d) atTop
      (𝓝 (volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1) / ZLattice.covolume L)) := by
  have := nontrivial_of_pos hd
  have hfin : finrank ℝ (EuclideanSpace ℝ (Fin d)) = d := finrank_euclideanSpace_fin
  have h := ZLattice.covolume.tendsto_card_le_div' L (X := Set.univ)
    (F := fun x : EuclideanSpace ℝ (Fin d) => ‖x‖ ^ d) (fun _ _ _ _ => Set.mem_univ _)
    (fun x r hr => by rw [hfin, norm_smul, Real.norm_eq_abs, abs_of_nonneg hr, mul_pow])
    (by rw [setOf_norm_pow_le_one hd]; exact isBounded_closedBall)
    (by rw [setOf_norm_pow_le_one hd]; exact measurableSet_closedBall)
    (by rw [setOf_norm_pow_le_one hd, frontier_closedBall' (0 : EuclideanSpace ℝ (Fin d)) 1]
        exact Measure.addHaar_sphere volume 0 1)
  rw [setOf_norm_pow_le_one hd, Measure.addHaar_real_closedBall_eq_addHaar_real_ball] at h
  exact h.comp (tendsto_pow_atTop hd.ne')

/-- The balls of radius `1/2` around the lattice points of norm `≤ R - 1/2` lie in `B(0,R)`. -/
lemma card_mul_le (hd : 0 < d) (L : Submodule ℤ (EuclideanSpace ℝ (Fin d)))
    (hsep : ∀ v ∈ L, v ≠ 0 → 1 ≤ ‖v‖) {R : ℝ} (hR : 1 / 2 ≤ R) :
    (Nat.card (lpts L (R - 1 / 2)) : ENNReal) * volume (ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2)) ≤
      volume ((⋃ x ∈ (L : Set (EuclideanSpace ℝ (Fin d))), ball x (1 / 2)) ∩ ball (0 : EuclideanSpace ℝ (Fin d)) R) := by
  by_cases hS : (lpts L (R - 1 / 2)).Finite
  · rw [Nat.card_eq_card_finite_toFinset hS]
    have hdisj : Set.PairwiseDisjoint (↑hS.toFinset : Set (EuclideanSpace ℝ (Fin d))) (fun x => ball x (1 / 2)) := by
      intro x hx y hy hxy
      rw [Finset.mem_coe, Set.Finite.mem_toFinset] at hx hy
      apply ball_disjoint_ball
      have h1 := hsep (x - y) (sub_mem hx.2 hy.2) (sub_ne_zero.mpr hxy)
      rw [dist_eq_norm]
      linarith
    have hsub : (⋃ x ∈ hS.toFinset, ball x (1 / 2)) ⊆
        (⋃ x ∈ (L : Set (EuclideanSpace ℝ (Fin d))), ball x (1 / 2)) ∩ ball (0 : EuclideanSpace ℝ (Fin d)) R := by
      refine Set.iUnion₂_subset fun x hx => ?_
      rw [Set.Finite.mem_toFinset] at hx
      refine Set.subset_inter (Set.subset_biUnion_of_mem (u := fun x => ball x (1 / 2)) hx.2) ?_
      apply ball_subset_ball'
      have hx1 : ‖x‖ ^ d ≤ (R - 1 / 2) ^ d := hx.1.2
      have hx2 : ‖x‖ ≤ R - 1 / 2 :=
        (pow_le_pow_iff_left₀ (norm_nonneg x) (by linarith) hd.ne').mp hx1
      rw [dist_zero_right]
      linarith
    calc (hS.toFinset.card : ENNReal) * volume (ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2))
        = ∑ x ∈ hS.toFinset, volume (ball x (1 / 2)) := by
          rw [Finset.sum_congr rfl fun x _ => Measure.addHaar_ball_center volume x (1 / 2),
            Finset.sum_const, nsmul_eq_mul]
      _ = volume (⋃ x ∈ hS.toFinset, ball x (1 / 2)) :=
          (measure_biUnion_finset hdisj fun x _ => measurableSet_ball).symm
      _ ≤ _ := measure_mono hsub
  · rw [Set.Infinite.card_eq_zero hS]
    simp

/-- The upper density of the lattice packing is at least `vol(B(1/2)) / covol(L)`. -/
theorem le_limsup_lattice (hd : 0 < d) (L : Submodule ℤ (EuclideanSpace ℝ (Fin d))) [DiscreteTopology L]
    [IsZLattice ℝ L] (hsep : ∀ v ∈ L, v ≠ 0 → 1 ≤ ‖v‖) :
    ENNReal.ofReal ((volume (ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2))).toReal / ZLattice.covolume L) ≤
      limsup (fun R : ℝ => volume ((⋃ x ∈ (L : Set (EuclideanSpace ℝ (Fin d))), ball x (1 / 2)) ∩ ball (0 : EuclideanSpace ℝ (Fin d)) R) /
        volume (ball (0 : EuclideanSpace ℝ (Fin d)) R)) atTop := by
  have := nontrivial_of_pos hd
  have hfin : finrank ℝ (EuclideanSpace ℝ (Fin d)) = d := finrank_euclideanSpace_fin
  set ω := volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1) with hω
  set a := (volume (ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2))).toReal with ha
  set κ := ZLattice.covolume L with hκ
  have hω0 : 0 < ω := by
    rw [hω, measureReal_def]
    exact ENNReal.toReal_pos (measure_ball_pos volume 0 one_pos).ne' measure_ball_lt_top.ne
  have hκ0 : 0 < κ := ZLattice.covolume_pos L volume
  -- the lower bound function
  set g : ℝ → ℝ := fun R => (Nat.card (lpts L (R - 1 / 2)) : ℝ) * a / (R ^ d * ω) with hg
  have hsub : Tendsto (fun R : ℝ => R - 1 / 2) atTop atTop := by
    simpa [sub_eq_add_neg] using tendsto_atTop_add_const_right atTop (-(1 / 2 : ℝ)) tendsto_id
  have h1 := (tendsto_card_lpts hd L).comp hsub
  have h2 : Tendsto (fun R : ℝ => (1 - (1 / 2) / R) ^ d) atTop (𝓝 1) := by
    have : Tendsto (fun R : ℝ => 1 - (1 / 2) / R) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_id)
    simpa using this.pow d
  have hlim : Tendsto g atTop (𝓝 (a / κ)) := by
    have h3 := (h1.mul h2).mul (tendsto_const_nhds (x := a / ω))
    have hval : ω / κ * 1 * (a / ω) = a / κ := by field_simp
    rw [hval] at h3
    refine h3.congr' ?_
    filter_upwards [eventually_gt_atTop (1 / 2 : ℝ)] with R hR
    have hR0 : R ≠ 0 := by positivity
    have hR1 : R - 1 / 2 ≠ 0 := by linarith
    simp only [Function.comp_apply, hg]
    have : (1 - 1 / 2 / R) = (R - 1 / 2) / R := by field_simp
    rw [this, div_pow]
    generalize R - 1 / 2 = r at hR1 ⊢
    field_simp
  have hlim' := ENNReal.tendsto_ofReal hlim
  rw [← hlim'.limsup_eq]
  refine limsup_le_limsup ?_
  filter_upwards [eventually_ge_atTop (1 / 2 : ℝ)] with R hR
  have hR0 : 0 < R := by linarith
  have hball : volume (ball (0 : EuclideanSpace ℝ (Fin d)) R) = ENNReal.ofReal (R ^ d * ω) := by
    rw [Measure.addHaar_ball_of_pos volume _ hR0, hfin, hω, measureReal_def,
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal measure_ball_lt_top.ne]
  have hnum : ENNReal.ofReal ((Nat.card (lpts L (R - 1 / 2)) : ℝ) * a) =
      (Nat.card (lpts L (R - 1 / 2)) : ENNReal) * volume (ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2)) := by
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast, ha,
      ENNReal.ofReal_toReal measure_ball_lt_top.ne]
  simp only [hg]
  rw [ENNReal.ofReal_div_of_pos (by positivity), hnum, hball]
  exact ENNReal.div_le_div_right (card_mul_le hd L hsep hR) _

end GenAux
end SpherePack
