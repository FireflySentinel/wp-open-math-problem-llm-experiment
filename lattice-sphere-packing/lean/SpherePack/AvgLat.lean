import Mathlib

/-!
# Generic lattice facts used by the averaging argument (Avg.lean)

For a lattice `span ℤ (range b)` given by a real basis `b`, translates of the fundamental
domain are disjoint and lie within `∑ ‖b i‖` of their base point; this gives the counting bound
and the Riemann-sum upper bound used for `AvgHyp`.
-/

open MeasureTheory Module Metric ZSpan Submodule
noncomputable section
set_option linter.unusedSectionVars false
namespace SpherePack
namespace AvgLat

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [MeasurableSpace W] [BorelSpace W]
variable {ι : Type*} [Fintype ι] (b : Basis ι ℝ W)

/-- the translate `{x | x - w ∈ F}` of the fundamental domain -/
def tr (w : W) : Set W := (fun x => x - w) ⁻¹' fundamentalDomain b

lemma measurableSet_tr (w : W) : MeasurableSet (tr b w) :=
  (fundamentalDomain_measurableSet b).preimage (measurable_id.sub_const w)

lemma volume_tr (w : W) : volume (tr b w) = volume (fundamentalDomain b) := by
  unfold tr
  simp_rw [sub_eq_add_neg]
  exact measure_preimage_add_right volume (-w) _

lemma tr_disjoint {v w : W} (hv : v ∈ span ℤ (Set.range b)) (hw : w ∈ span ℤ (Set.range b))
    (hvw : v ≠ w) : Disjoint (tr b v) (tr b w) := by
  rw [Set.disjoint_left]
  intro x hxv hxw
  apply hvw
  have h1 : fract b (x - v) = x - v := (fract_eq_self (b := b)).2 hxv
  have h2 : fract b (x - w) = x - w := (fract_eq_self (b := b)).2 hxw
  have e1 : fract b (x - v) = fract b x := by
    rw [sub_eq_add_neg]; exact fract_add_ZSpan b x (neg_mem hv)
  have e2 : fract b (x - w) = fract b x := by
    rw [sub_eq_add_neg]; exact fract_add_ZSpan b x (neg_mem hw)
  have : x - v = x - w := by rw [← h1, ← h2, e1, e2]
  exact sub_right_injective this

lemma norm_sub_le_of_mem_tr {w x : W} (hx : x ∈ tr b w) : ‖x - w‖ ≤ ∑ i, ‖b i‖ := by
  have : fract b (x - w) = x - w := (fract_eq_self (b := b)).2 hx
  rw [← this]; exact norm_fract_le b _

lemma norm_le_of_mem_tr {w x : W} (hx : x ∈ tr b w) : ‖x‖ ≤ ‖w‖ + ∑ i, ‖b i‖ := by
  calc ‖x‖ = ‖w + (x - w)‖ := by rw [add_sub_cancel]
    _ ≤ ‖w‖ + ‖x - w‖ := norm_add_le _ _
    _ ≤ ‖w‖ + ∑ i, ‖b i‖ := by gcongr; exact norm_sub_le_of_mem_tr b hx

lemma pairwiseDisjoint_tr (A : Finset W) (hA : ∀ w ∈ A, w ∈ span ℤ (Set.range b)) :
    Set.PairwiseDisjoint (↑A) (tr b) :=
  fun v hv w hw hvw => tr_disjoint b (hA v hv) (hA w hw) hvw

/-- counting bound: `#A · vol F ≤ vol B(R + δ)` -/
lemma card_mul_vol_le (A : Finset W) (hA : ∀ w ∈ A, w ∈ span ℤ (Set.range b)) (R : ℝ)
    (hR : ∀ w ∈ A, ‖w‖ ≤ R) :
    (A.card : ℝ) * (volume (fundamentalDomain b)).toReal ≤
      (volume (closedBall (0 : W) (R + ∑ i, ‖b i‖))).toReal := by
  have hsub : (⋃ w ∈ A, tr b w) ⊆ closedBall 0 (R + ∑ i, ‖b i‖) := by
    intro x hx
    simp only [Set.mem_iUnion] at hx
    obtain ⟨w, hw, hx⟩ := hx
    rw [mem_closedBall, dist_zero_right]
    exact (norm_le_of_mem_tr b hx).trans (by gcongr; exact hR w hw)
  have hm : volume (⋃ w ∈ A, tr b w) = ∑ w ∈ A, volume (tr b w) :=
    measure_biUnion_finset (pairwiseDisjoint_tr b A hA) (fun w _ => measurableSet_tr b w)
  have hfin : volume (closedBall (0 : W) (R + ∑ i, ‖b i‖)) ≠ ⊤ := measure_closedBall_lt_top.ne
  have key : (A.card : ENNReal) * volume (fundamentalDomain b) ≤
      volume (closedBall (0 : W) (R + ∑ i, ‖b i‖)) := by
    calc (A.card : ENNReal) * volume (fundamentalDomain b) = ∑ w ∈ A, volume (tr b w) := by
          simp [volume_tr, Finset.sum_const, nsmul_eq_mul]
      _ = volume (⋃ w ∈ A, tr b w) := hm.symm
      _ ≤ _ := measure_mono hsub
  have := ENNReal.toReal_mono hfin key
  simpa [ENNReal.toReal_mul] using this

/-- Riemann-sum upper bound for a non-negative `K`-Lipschitz function supported in the `ρ`-ball. -/
lemma sum_mul_vol_le (A : Finset W) (hA : ∀ w ∈ A, w ∈ span ℤ (Set.range b)) {φ : W → ℝ}
    {K : NNReal} {ρ : ℝ} (hφ0 : ∀ v, 0 ≤ φ v) (hφK : LipschitzWith K φ)
    (hφρ : ∀ v, ρ < ‖v‖ → φ v = 0) :
    (∑ w ∈ A, φ w) * (volume (fundamentalDomain b)).toReal ≤
      (∫ x, φ x) + K * (∑ i, ‖b i‖) * (volume (closedBall (0 : W) (ρ + ∑ i, ‖b i‖))).toReal := by
  set δ := ∑ i, ‖b i‖ with hδ
  have hδ0 : 0 ≤ δ := Finset.sum_nonneg (fun i _ => norm_nonneg _)
  set B := closedBall (0 : W) (ρ + δ) with hB
  have hφc : Continuous φ := hφK.continuous
  have hφs : HasCompactSupport φ := by
    refine HasCompactSupport.intro (isCompact_closedBall (0 : W) ρ) (fun x hx => ?_)
    apply hφρ
    simpa [mem_closedBall, dist_zero_right, not_le] using hx
  have hφi : Integrable φ := hφc.integrable_of_hasCompactSupport hφs
  let g : W → ENNReal := fun x => ENNReal.ofReal (φ x) + B.indicator (fun _ => ENNReal.ofReal (K * δ)) x
  have hgm : Measurable g :=
    (hφc.measurable.ennreal_ofReal).add (measurable_const.indicator measurableSet_closedBall)
  have hpt : ∀ w ∈ A, ∀ x ∈ tr b w, ENNReal.ofReal (φ w) ≤ g x := by
    intro w _ x hx
    by_cases hw : φ w = 0
    · rw [hw, ENNReal.ofReal_zero]; exact bot_le
    have hwρ : ‖w‖ ≤ ρ := by
      by_contra h; exact hw (hφρ w (lt_of_not_ge h))
    have hxB : x ∈ B := by
      rw [hB, mem_closedBall, dist_zero_right]
      exact (norm_le_of_mem_tr b hx).trans (by rw [← hδ]; linarith)
    have hlip : φ w ≤ φ x + K * δ := by
      have h1 := hφK.dist_le_mul w x
      rw [Real.dist_eq, dist_eq_norm] at h1
      have h2 : ‖w - x‖ ≤ δ := by rw [norm_sub_rev]; exact norm_sub_le_of_mem_tr b hx
      have h3 : (K : ℝ) * ‖w - x‖ ≤ K * δ := mul_le_mul_of_nonneg_left h2 K.coe_nonneg
      have h4 := (abs_le.1 h1).2
      linarith
    simp only [g, Set.indicator_of_mem hxB]
    rw [← ENNReal.ofReal_add (hφ0 x) (mul_nonneg K.coe_nonneg hδ0)]
    exact ENNReal.ofReal_le_ofReal hlip
  have hsum : (∑ w ∈ A, ENNReal.ofReal (φ w)) * volume (fundamentalDomain b) ≤ ∫⁻ x, g x := by
    calc (∑ w ∈ A, ENNReal.ofReal (φ w)) * volume (fundamentalDomain b)
        = ∑ w ∈ A, ∫⁻ _ in tr b w, ENNReal.ofReal (φ w) := by
          rw [Finset.sum_mul]; congr 1; ext w; rw [setLIntegral_const, volume_tr]
      _ ≤ ∑ w ∈ A, ∫⁻ x in tr b w, g x :=
          Finset.sum_le_sum (fun w hw => setLIntegral_mono hgm (hpt w hw))
      _ = ∫⁻ x in ⋃ w ∈ A, tr b w, g x :=
          (lintegral_biUnion_finset (pairwiseDisjoint_tr b A hA) (fun w _ => measurableSet_tr b w) _).symm
      _ ≤ ∫⁻ x, g x := setLIntegral_le_lintegral _ _
  have hg : ∫⁻ x, g x = ENNReal.ofReal (∫ x, φ x) + ENNReal.ofReal (K * δ) * volume B := by
    rw [lintegral_add_left hφc.measurable.ennreal_ofReal, lintegral_indicator_const measurableSet_closedBall,
      ofReal_integral_eq_lintegral_ofReal hφi (Filter.Eventually.of_forall hφ0)]
  have hBfin : volume B ≠ ⊤ := measure_closedBall_lt_top.ne
  have hrhs : ENNReal.ofReal (∫ x, φ x) + ENNReal.ofReal (K * δ) * volume B ≠ ⊤ :=
    ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top, ENNReal.mul_ne_top ENNReal.ofReal_ne_top hBfin⟩
  rw [hg] at hsum
  have := ENNReal.toReal_mono hrhs hsum
  have hint0 : 0 ≤ ∫ x, φ x := integral_nonneg hφ0
  rw [ENNReal.toReal_mul, ENNReal.toReal_add ENNReal.ofReal_ne_top
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hBfin), ENNReal.toReal_mul,
      ENNReal.toReal_ofReal hint0, ENNReal.toReal_ofReal (mul_nonneg K.coe_nonneg hδ0),
      ← ENNReal.ofReal_sum_of_nonneg (fun w _ => hφ0 w),
      ENNReal.toReal_ofReal (Finset.sum_nonneg (fun w _ => hφ0 w))] at this
  exact this

/-- covolume of `span ℤ (range b)` -/
lemma covolume_span :
    ZLattice.covolume (span ℤ (Set.range b)) = (volume (fundamentalDomain b)).toReal :=
  ZLattice.covolume_eq_measure_fundamentalDomain _ _ (ZSpan.isAddFundamentalDomain b volume)

lemma map_span (f : W ≃ₗ[ℝ] W) :
    (span ℤ (Set.range b)).map (f.toLinearMap.restrictScalars ℤ) = span ℤ (Set.range (b.map f)) := by
  rw [Submodule.map_span]
  congr 1
  ext x
  simp

lemma volume_fundamentalDomain_map (f : W ≃ₗ[ℝ] W) :
    volume (fundamentalDomain (b.map f)) =
      ENNReal.ofReal |LinearMap.det (f : W →ₗ[ℝ] W)| * volume (fundamentalDomain b) := by
  rw [← map_fundamentalDomain]
  exact Measure.addHaar_image_linearMap volume (f : W →ₗ[ℝ] W) _

lemma vol_fd_map_toReal (f : W ≃ₗ[ℝ] W) :
    (volume (fundamentalDomain (b.map f))).toReal =
      |LinearMap.det (f : W →ₗ[ℝ] W)| * (volume (fundamentalDomain b)).toReal := by
  rw [volume_fundamentalDomain_map, ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _)]

end AvgLat
end SpherePack
