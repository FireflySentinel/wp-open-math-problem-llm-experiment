import SpherePack.Defs

/-!
# Auxiliary lemmas for `Shell.lean`: polar coordinates, Lipschitz gluing, properties of `Zfun`
-/

open MeasureTheory Real Module Metric Set
noncomputable section
namespace SpherePack
namespace ShellAux

set_option linter.unusedSectionVars false

section Polar

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- Polar coordinates for a nonnegative measurable function. -/
lemma lintegral_polar [Nontrivial V] (f : V → ENNReal) (hf : Measurable f) :
    ∫⁻ v, f v = ∫⁻ ω : sphere (0 : V) 1, (∫⁻ r in Ioi (0:ℝ),
      ENNReal.ofReal (r ^ (finrank ℝ V - 1)) * f (r • (ω : V))) ∂((volume : Measure V).toSphere) := by
  have h1 : ∫⁻ v, f v = ∫⁻ x : ({0}ᶜ : Set V), f x ∂((volume : Measure V).comap Subtype.val) := by
    rw [lintegral_subtype_comap (measurableSet_singleton 0).compl, restrict_compl_singleton]
  have h2 := (Measure.measurePreserving_homeomorphUnitSphereProd (volume : Measure V)).lintegral_comp_emb
    (Homeomorph.measurableEmbedding _) (fun p => f ((p.2 : ℝ) • (p.1 : V)))
  have h3 : ∀ x : ({0}ᶜ : Set V), ((homeomorphUnitSphereProd V x).2 : ℝ) •
      ((homeomorphUnitSphereProd V x).1 : V) = x := by
    intro x
    have hx : (x : V) ≠ 0 := x.2
    simp only [homeomorphUnitSphereProd_apply_snd_coe, homeomorphUnitSphereProd_apply_fst_coe,
      smul_smul]
    rw [mul_inv_cancel₀ (norm_ne_zero_iff.2 hx), one_smul]
  simp only [h3] at h2
  rw [h1, h2]
  have hmeas : Measurable fun p : sphere (0 : V) 1 × Ioi (0:ℝ) => f ((p.2 : ℝ) • (p.1 : V)) :=
    hf.comp (by fun_prop)
  rw [lintegral_prod _ hmeas.aemeasurable]
  congr 1
  ext ω
  unfold Measure.volumeIoiPow
  dsimp only
  have hg : Measurable fun y : Ioi (0:ℝ) => f ((y : ℝ) • (ω : V)) := hf.comp (by fun_prop)
  rw [lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) hg]
  exact lintegral_subtype_comap measurableSet_Ioi
    (fun r : ℝ => ENNReal.ofReal (r ^ (finrank ℝ V - 1)) * f (r • (ω : V)))

end Polar

section Lip

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- A locally Lipschitz function vanishing outside a ball is Lipschitz. -/
lemma lipschitz_of_locallyLipschitz {g : V → ℝ} (hg : LocallyLipschitz g) {R : ℝ}
    (hR : ∀ v, R < ‖v‖ → g v = 0) : ∃ K : NNReal, LipschitzWith K g := by
  have hc : IsCompact (closedBall (0 : V) (R + 1)) := isCompact_closedBall _ _
  obtain ⟨K, hK⟩ := hg.locallyLipschitzOn.exists_lipschitzOnWith_of_compact hc
  obtain ⟨M, hM⟩ := hc.exists_bound_of_continuousOn hg.continuous.continuousOn
  refine ⟨Real.toNNReal (K + max M 0), LipschitzWith.of_dist_le' fun x y => ?_⟩
  have hK0 : (0:ℝ) ≤ K := K.2
  have key : ∀ x y : V, R + 1 < ‖x‖ → dist (g x) (g y) ≤ (K + max M 0) * dist x y := by
    intro x y hx
    rw [hR x (by linarith)]
    by_cases hy : R < ‖y‖
    · rw [hR y hy, dist_self]; positivity
    · replace hy := not_lt.1 hy
      have hdist : 1 ≤ dist x y := by
        rw [dist_eq_norm]
        have := norm_sub_norm_le x y
        linarith
      have hgy : ‖g y‖ ≤ M := hM y (by rw [mem_closedBall_zero_iff]; linarith)
      rw [dist_comm, dist_zero_right]
      calc ‖g y‖ ≤ max M 0 := hgy.trans (le_max_left _ _)
        _ = max M 0 * 1 := (mul_one _).symm
        _ ≤ (K + max M 0) * dist x y := by
          apply mul_le_mul (by linarith) hdist (by norm_num) (by positivity)
  by_cases hx : R + 1 < ‖x‖
  · exact key x y hx
  by_cases hy : R + 1 < ‖y‖
  · rw [dist_comm, dist_comm x]; exact key y x hy
  replace hx := not_lt.1 hx
  replace hy := not_lt.1 hy
  have := hK.dist_le_mul x (by rwa [mem_closedBall_zero_iff]) y (by rwa [mem_closedBall_zero_iff])
  calc dist (g x) (g y) ≤ K * dist x y := this
    _ ≤ (K + max M 0) * dist x y := by
      apply mul_le_mul_of_nonneg_right _ dist_nonneg
      linarith [le_max_right M 0]

variable {m : ℕ} (H : Fin m → V →ₗ[ℝ] V)

lemma Zfun_smul (c : ℝ) (v : V) : Zfun H (c • v) = c ^ 4 * Zfun H v := by
  unfold Zfun
  simp only [map_smul, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  ring

lemma Zfun_nonneg (v : V) : 0 ≤ Zfun H v := by
  unfold Zfun
  apply mul_nonneg (by positivity)
  exact Finset.sum_nonneg fun k _ => sq_nonneg _

lemma Zfun_contDiff {n : WithTop ℕ∞} : ContDiff ℝ n (Zfun H) := by
  have hH : ∀ k, ContDiff ℝ n (H k) := fun k => by
    simpa using (LinearMap.toContinuousLinearMap (H k)).contDiff
  unfold Zfun
  exact contDiff_const.mul (ContDiff.sum fun k _ => ((hH k).inner ℝ contDiff_id).pow 2)

end Lip

lemma lip_log_max : LipschitzWith 1 (fun r : ℝ => Real.log (max r 1)) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simp only [Real.dist_eq, NNReal.coe_one, one_mul]
  have key : ∀ a b : ℝ, 1 ≤ b → b ≤ a → Real.log a - Real.log b ≤ a - b := by
    intro a b hb hab
    have hb0 : 0 < b := by linarith
    rw [← Real.log_div (by linarith) hb0.ne']
    have h1 := Real.log_le_sub_one_of_pos (div_pos (by linarith : (0:ℝ) < a) hb0)
    have h2 : a / b - 1 ≤ a - b := by
      rw [div_sub_one hb0.ne', div_le_iff₀ hb0]; nlinarith
    linarith
  have hm := abs_max_sub_max_le_abs x y 1
  refine le_trans ?_ hm
  have hx1 : 0 < max x 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hy1 : 0 < max y 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  rcases le_total (max y 1) (max x 1) with h | h
  · have h1 := key _ _ (le_max_right y 1) h
    have h2 := Real.log_le_log hy1 h
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
    exact h1
  · have h1 := key _ _ (le_max_right x 1) h
    have h2 := Real.log_le_log hx1 h
    rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
    linarith

lemma lip_inv_max : LipschitzWith 1 (fun r : ℝ => (max r 1)⁻¹) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simp only [Real.dist_eq, NNReal.coe_one, one_mul]
  have hx : 1 ≤ max x 1 := le_max_right _ _
  have hy : 1 ≤ max y 1 := le_max_right _ _
  have hm := abs_max_sub_max_le_abs x y 1
  refine le_trans ?_ hm
  rw [inv_sub_inv (by positivity) (by positivity), abs_div, abs_sub_comm,
    abs_of_pos (by positivity : (0:ℝ) < max x 1 * max y 1)]
  rw [div_le_iff₀ (by positivity)]
  have : 1 ≤ max x 1 * max y 1 := one_le_mul_of_one_le_of_one_le hx hy
  nlinarith [abs_nonneg (max x 1 - max y 1)]

end ShellAux
end SpherePack
