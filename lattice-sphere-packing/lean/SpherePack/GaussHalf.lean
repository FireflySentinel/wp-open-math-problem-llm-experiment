import SpherePack.Potential

/-!
# Gaussian integrals on `ℝ^m` for the random ellipsoid (Lemma 3.2)

`gw z = exp(-|z|²/2)` is the unnormalised standard Gaussian weight on `Fin m → ℝ`.
-/

open MeasureTheory Real ProbabilityTheory
open scoped ENNReal
noncomputable section
namespace SpherePack.Ell

/-- The unnormalised standard Gaussian weight `exp(-|z|²/2)` on `ℝ^m`. -/
def gw {m : ℕ} (z : Fin m → ℝ) : ℝ≥0∞ := ENNReal.ofReal (Real.exp (∑ k, -(z k) ^ 2 / 2))

theorem measurable_gw {m : ℕ} : Measurable (gw (m := m)) := by
  unfold gw
  exact Measurable.ennreal_ofReal (by fun_prop)

namespace GaussHalfAux

variable {m : ℕ}

lemma gw_eq (z : Fin m → ℝ) :
    gw z = ENNReal.ofReal (√(2 * π) ^ m) * ∏ k, gaussianPDF 0 1 (z k) := by
  have hc : 0 < √(2 * π) := Real.sqrt_pos.2 (by positivity)
  have hpdf : ∀ x : ℝ,
      gaussianPDF 0 1 x = ENNReal.ofReal ((√(2 * π))⁻¹ * Real.exp (-x ^ 2 / 2)) := by
    intro x
    simp only [gaussianPDF, gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
  simp only [gw, hpdf]
  rw [← ENNReal.ofReal_prod_of_nonneg (fun k _ =>
      mul_nonneg (inv_nonneg.2 hc.le) (Real.exp_pos (-(z k) ^ 2 / 2)).le),
    ← ENNReal.ofReal_mul (pow_nonneg hc.le m)]
  congr 1
  rw [Real.exp_sum, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hc.ne', one_pow, one_mul]

lemma measurable_prod_pdf :
    Measurable (fun z : Fin m → ℝ => ∏ k, gaussianPDF 0 1 (z k)) :=
  Finset.measurable_prod _ fun k _ => (measurable_gaussianPDF 0 1).comp (measurable_pi_apply k)

lemma pi_gauss_eq :
    Measure.pi (fun _ : Fin m => gaussianReal 0 1) =
      volume.withDensity (fun z : Fin m → ℝ => ∏ k, gaussianPDF 0 1 (z k)) := by
  refine Measure.pi_eq fun s hs => ?_
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs), volume_pi, Measure.restrict_pi_pi]
  have hint : ∀ k, Integrable (gaussianPDFReal 0 1) (volume.restrict (s k)) :=
    fun k => (integrable_gaussianPDFReal 0 1).restrict
  have hprod : Integrable (fun z : Fin m → ℝ => ∏ k, gaussianPDFReal 0 1 (z k))
      (Measure.pi fun k => volume.restrict (s k)) :=
    Integrable.fintype_prod (f := fun _ => gaussianPDFReal 0 1) hint
  calc ∫⁻ z, ∏ k, gaussianPDF 0 1 (z k) ∂Measure.pi (fun k => volume.restrict (s k))
      = ∫⁻ z, ENNReal.ofReal (∏ k, gaussianPDFReal 0 1 (z k))
          ∂Measure.pi (fun k => volume.restrict (s k)) := by
        congr 1
        funext z
        rw [ENNReal.ofReal_prod_of_nonneg (fun k _ => gaussianPDFReal_nonneg 0 1 (z k))]
        rfl
    _ = ENNReal.ofReal (∫ z, ∏ k, gaussianPDFReal 0 1 (z k)
          ∂Measure.pi (fun k => volume.restrict (s k))) :=
        (ofReal_integral_eq_lintegral_ofReal hprod (ae_of_all _ fun z =>
          Finset.prod_nonneg fun k _ => gaussianPDFReal_nonneg 0 1 _)).symm
    _ = ENNReal.ofReal (∏ k, ∫ x in s k, gaussianPDFReal 0 1 x) := by
        congr 1
        exact integral_fintype_prod_eq_prod (fun _ => gaussianPDFReal 0 1)
    _ = ∏ k, gaussianReal 0 1 (s k) := by
        rw [ENNReal.ofReal_prod_of_nonneg
          (fun k _ => setIntegral_nonneg (hs k) fun x _ => gaussianPDFReal_nonneg 0 1 x)]
        exact Finset.prod_congr rfl fun k _ =>
          (gaussianReal_apply_eq_integral 0 one_ne_zero (s k)).symm

lemma withDensity_gw :
    volume.withDensity (gw (m := m)) =
      ENNReal.ofReal (√(2 * π) ^ m) • Measure.pi (fun _ : Fin m => gaussianReal 0 1) := by
  rw [pi_gauss_eq, ← withDensity_smul _ measurable_prod_pdf]
  congr 1
  funext z
  rw [gw_eq]
  rfl

lemma map_pi_inner (u : Fin m → ℝ) (hu : ∑ k, u k ^ 2 = 1) :
    (Measure.pi (fun _ : Fin m => gaussianReal 0 1)).map (fun z => ∑ k, u k * z k) =
      gaussianReal 0 1 := by
  set L : StrongDual ℝ (EuclideanSpace ℝ (Fin m)) := innerSL ℝ (WithLp.toLp 2 u) with hL
  have hf : (fun z : Fin m → ℝ => ∑ k, u k * z k) = L ∘ WithLp.toLp 2 := by
    funext z
    simp [hL, PiLp.inner_apply, mul_comm]
  have hmm : ((Measure.pi (fun _ : Fin m => gaussianReal 0 1)).map (WithLp.toLp 2)).map L =
      (Measure.pi (fun _ : Fin m => gaussianReal 0 1)).map (L ∘ WithLp.toLp 2) :=
    Measure.map_map L.continuous.measurable (WithLp.measurable_toLp 2 (Fin m → ℝ))
  rw [hf, ← hmm, map_pi_eq_stdGaussian,
    IsGaussian.map_eq_gaussianReal, integral_strongDual_stdGaussian, variance_dual_stdGaussian,
    hL, innerSL_apply_norm, EuclideanSpace.real_norm_sq_eq]
  simp [hu]

lemma gaussianReal_Ici (β : ℝ) :
    gaussianReal 0 1 (Set.Ici β) = ENNReal.ofReal (erfc (β / √2) / 2) := by
  rw [gaussianReal_apply_eq_integral 0 one_ne_zero, integral_Ici_eq_integral_Ioi]
  congr 1
  simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
  rw [integral_const_mul]
  have h2 : (0:ℝ) < √2 := by positivity
  have hsub := integral_comp_mul_left_Ioi (fun x => Real.exp (-x ^ 2 / 2)) (β / √2) h2
  have hsq : ∀ w : ℝ, Real.exp (-(√2 * w) ^ 2 / 2) = Real.exp (-w ^ 2) := by
    intro w
    congr 1
    rw [mul_pow, Real.sq_sqrt (by norm_num)]
    ring
  have h2' : √2 ≠ 0 := h2.ne'
  have hb : √2 * (β / √2) = β := by field_simp
  simp only [hsq, hb, smul_eq_mul] at hsub
  have hI : ∫ x in Set.Ioi β, Real.exp (-x ^ 2 / 2) =
      √2 * ∫ x in Set.Ioi (β / √2), Real.exp (-x ^ 2) := by
    rw [hsub]
    field_simp
  rw [hI, erfc, Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]
  have hpi : 0 < √π := Real.sqrt_pos.2 Real.pi_pos
  field_simp

lemma measurableSet_half (u : Fin m → ℝ) (β : ℝ) :
    MeasurableSet {z : Fin m → ℝ | β ≤ ∑ k, u k * z k} :=
  measurableSet_le measurable_const
    (by fun_prop : Continuous fun z : Fin m → ℝ => ∑ k, u k * z k).measurable

lemma withDensity_gw_half (u : Fin m → ℝ) (hu : ∑ k, u k ^ 2 = 1) (β : ℝ) :
    volume.withDensity (gw (m := m)) {z : Fin m → ℝ | β ≤ ∑ k, u k * z k} =
      ENNReal.ofReal (√(2 * π) ^ m * (erfc (β / √2) / 2)) := by
  rw [withDensity_gw, Measure.smul_apply, smul_eq_mul]
  have : {z : Fin m → ℝ | β ≤ ∑ k, u k * z k} = (fun z => ∑ k, u k * z k) ⁻¹' Set.Ici β := rfl
  rw [this, ← Measure.map_apply
    (by fun_prop : Continuous fun z : Fin m → ℝ => ∑ k, u k * z k).measurable measurableSet_Ici,
    map_pi_inner u hu, gaussianReal_Ici, ← ENNReal.ofReal_mul (by positivity)]

end GaussHalfAux

open GaussHalfAux

/-- Gaussian measure of a half-space: for a unit vector `u`,
`∫ 1{β ≤ ⟨u,z⟩} e^{-|z|²/2} dz = (2π)^{m/2} erfc(β/√2)/2`. -/
theorem lintegral_gw_halfspace {m : ℕ} (u : Fin m → ℝ) (hu : ∑ k, u k ^ 2 = 1) (β : ℝ) :
    ∫⁻ z, {z : Fin m → ℝ | β ≤ ∑ k, u k * z k}.indicator gw z =
      ENNReal.ofReal (√(2 * π) ^ m * (erfc (β / √2) / 2)) := by
  rw [lintegral_indicator (measurableSet_half u β), ← withDensity_apply _ (measurableSet_half u β)]
  exact withDensity_gw_half u hu β

/-- Two-sided Gaussian tail bound for a linear form. -/
theorem lintegral_gw_tail_abs {m : ℕ} (a : Fin m → ℝ) {σ2 β : ℝ} (hσ0 : 0 < σ2)
    (hσ : ∑ k, a k ^ 2 ≤ σ2) (hβ : 0 ≤ β) :
    ∫⁻ z, {z : Fin m → ℝ | β ≤ |∑ k, a k * z k|}.indicator gw z ≤
      ENNReal.ofReal (2 * √(2 * π) ^ m * Real.exp (-β ^ 2 / (2 * σ2))) := by
  have hT : MeasurableSet {z : Fin m → ℝ | β ≤ |∑ k, a k * z k|} :=
    measurableSet_le measurable_const
      (continuous_abs.comp (by fun_prop : Continuous fun z : Fin m → ℝ => ∑ k, a k * z k)).measurable
  rw [lintegral_indicator hT, ← withDensity_apply _ hT]
  have hc : 0 ≤ √(2 * π) ^ m := by positivity
  have hexp : 0 ≤ Real.exp (-β ^ 2 / (2 * σ2)) := (Real.exp_pos _).le
  set s2 := ∑ k, a k ^ 2 with hs2
  rcases (Finset.sum_nonneg (fun k _ => sq_nonneg (a k)) : 0 ≤ s2).eq_or_lt with h0 | hpos
  · have ha : ∀ k, a k = 0 := by
      intro k
      have := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => sq_nonneg (a k))).1 h0.symm k
        (Finset.mem_univ k)
      exact pow_eq_zero_iff two_ne_zero |>.1 this
    simp only [ha, zero_mul, Finset.sum_const_zero, abs_zero]
    rcases hβ.eq_or_lt with rfl | hβ'
    · simp only [le_refl, Set.ofPred_true]
      rw [withDensity_gw, Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
      apply ENNReal.ofReal_le_ofReal
      rw [show -(0:ℝ) ^ 2 / (2 * σ2) = 0 by ring, Real.exp_zero]
      linarith
    · simp [not_le.2 hβ']
  · set s := √s2 with hsdef
    have hs : 0 < s := Real.sqrt_pos.2 hpos
    have hss : s ^ 2 = s2 := Real.sq_sqrt hpos.le
    set u : Fin m → ℝ := fun k => a k / s with hudef
    set v : Fin m → ℝ := fun k => -(a k / s) with hvdef
    have hu : ∑ k, u k ^ 2 = 1 := by
      simp only [hudef, div_pow, ← Finset.sum_div, hss]
      exact div_self hpos.ne'
    have hv : ∑ k, v k ^ 2 = 1 := by
      simp only [hvdef, neg_sq]
      exact hu
    have hsumu : ∀ z : Fin m → ℝ, ∑ k, u k * z k = (∑ k, a k * z k) / s := by
      intro z
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [hudef]
      ring
    have hsumv : ∀ z : Fin m → ℝ, ∑ k, v k * z k = (-∑ k, a k * z k) / s := by
      intro z
      rw [neg_div, ← hsumu, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [hudef, hvdef]
      ring
    have hsub : {z : Fin m → ℝ | β ≤ |∑ k, a k * z k|} ⊆
        {z | β / s ≤ ∑ k, u k * z k} ∪ {z | β / s ≤ ∑ k, v k * z k} := by
      intro z hz
      simp only [Set.mem_ofPred_eq] at hz
      simp only [Set.mem_union, Set.mem_ofPred_eq, hsumu, hsumv]
      rcases le_total 0 (∑ k, a k * z k) with h0 | h0
      · rw [abs_of_nonneg h0] at hz
        exact Or.inl ((div_le_div_iff_of_pos_right hs).2 hz)
      · rw [abs_of_nonpos h0] at hz
        exact Or.inr ((div_le_div_iff_of_pos_right hs).2 hz)
    have herfc := erfc_nonneg (β / s / √2)
    have h1 : erfc (β / s / √2) ≤ Real.exp (-(β / s / √2) ^ 2) := erfc_le_exp (by positivity)
    have h2 : -(β / s / √2) ^ 2 = -β ^ 2 / (2 * s2) := by
      rw [div_pow, div_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2), hss]
      ring
    have h3 : -β ^ 2 / (2 * s2) ≤ -β ^ 2 / (2 * σ2) := by
      rw [neg_div, neg_div, neg_le_neg_iff]
      exact div_le_div_of_nonneg_left (sq_nonneg β) (by positivity) (by linarith)
    rw [h2] at h1
    have h4 := h1.trans (Real.exp_le_exp.2 h3)
    calc volume.withDensity gw {z : Fin m → ℝ | β ≤ |∑ k, a k * z k|}
        ≤ volume.withDensity gw
            ({z | β / s ≤ ∑ k, u k * z k} ∪ {z | β / s ≤ ∑ k, v k * z k}) := measure_mono hsub
      _ ≤ volume.withDensity gw {z : Fin m → ℝ | β / s ≤ ∑ k, u k * z k} +
            volume.withDensity gw {z : Fin m → ℝ | β / s ≤ ∑ k, v k * z k} :=
          measure_union_le _ _
      _ = ENNReal.ofReal (√(2 * π) ^ m * (erfc (β / s / √2) / 2)) +
            ENNReal.ofReal (√(2 * π) ^ m * (erfc (β / s / √2) / 2)) := by
          rw [withDensity_gw_half u hu, withDensity_gw_half v hv]
      _ = ENNReal.ofReal (√(2 * π) ^ m * erfc (β / s / √2)) := by
          have hh : 0 ≤ √(2 * π) ^ m * (erfc (β / s / √2) / 2) :=
            mul_nonneg hc (div_nonneg herfc zero_le_two)
          rw [← ENNReal.ofReal_add hh hh]
          congr 1
          ring
      _ ≤ ENNReal.ofReal (2 * √(2 * π) ^ m * Real.exp (-β ^ 2 / (2 * σ2))) := by
          apply ENNReal.ofReal_le_ofReal
          calc √(2 * π) ^ m * erfc (β / s / √2)
              ≤ √(2 * π) ^ m * Real.exp (-β ^ 2 / (2 * σ2)) :=
                mul_le_mul_of_nonneg_left h4 hc
            _ ≤ 2 * √(2 * π) ^ m * Real.exp (-β ^ 2 / (2 * σ2)) := by
                nlinarith [mul_nonneg hc hexp]

end SpherePack.Ell
