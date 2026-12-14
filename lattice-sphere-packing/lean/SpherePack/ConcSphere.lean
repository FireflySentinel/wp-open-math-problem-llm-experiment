import SpherePack.ConcGauss
import SpherePack.Defs

/-!
# Exponential moments of quadratic forms on the unit sphere

`∫_sphere e^{⟪Mω,ω⟫} dσ ≤ σ(S) exp((1 + 8κ/d) tr(M²)/d²)` for a traceless symmetric `M` with
`|⟪Mv,v⟫| ≤ κ ‖v‖²`, `κ ≤ d/4`. Proof: `e^y ≤ (1 - 2y/d)^{-d/2}`, polar coordinates for
`∫_V exp(-(d/2)‖v‖² + ⟪Mv,v⟫) dv`, and the eigenbasis of `M`.
-/

open MeasureTheory Real Module Metric Set
open scoped ENNReal
noncomputable section
namespace SpherePack.Conc

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- Polar coordinates for lower Lebesgue integrals. -/
lemma lintegral_polar [Nontrivial V] (f : V → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ v, f v = ∫⁻ ω : sphere (0 : V) 1, (∫⁻ r in Ioi (0 : ℝ),
      ENNReal.ofReal (r ^ (finrank ℝ V - 1)) * f (r • (ω : V))) ∂((volume : Measure V).toSphere) := by
  set μ := (volume : Measure V)
  have hmeas : Measurable fun p : sphere (0 : V) 1 × Ioi (0 : ℝ) => f ((p.2 : ℝ) • (p.1 : V)) :=
    hf.comp ((measurable_subtype_coe.comp measurable_snd).smul
      (measurable_subtype_coe.comp measurable_fst))
  calc ∫⁻ v, f v ∂μ = ∫⁻ x : ({(0 : V)}ᶜ : Set V), f x ∂(μ.comap (↑)) := by
        rw [lintegral_subtype_comap (measurableSet_singleton _).compl,
          restrict_compl_singleton]
    _ = ∫⁻ p : sphere (0 : V) 1 × Ioi (0 : ℝ), f ((p.2 : ℝ) • (p.1 : V))
          ∂(μ.toSphere.prod (Measure.volumeIoiPow (finrank ℝ V - 1))) := by
        rw [← (μ.measurePreserving_homeomorphUnitSphereProd).lintegral_comp_emb
          (Homeomorph.measurableEmbedding _)]
        refine lintegral_congr fun x => ?_
        congr 1
        have hx : (x : V) ≠ 0 := x.2
        have hn : ‖(x : V)‖ ≠ 0 := norm_ne_zero_iff.mpr hx
        simp [smul_smul, hn]
    _ = ∫⁻ ω, ∫⁻ r, f ((r : ℝ) • (ω : V)) ∂(Measure.volumeIoiPow (finrank ℝ V - 1)) ∂μ.toSphere := by
        rw [lintegral_prod _ hmeas.aemeasurable]
    _ = _ := by
        refine lintegral_congr fun ω => ?_
        rw [Measure.volumeIoiPow, lintegral_withDensity_eq_lintegral_mul _ ?_ ?_]
        · rw [← lintegral_subtype_comap measurableSet_Ioi
            (fun r : ℝ => ENNReal.ofReal (r ^ (finrank ℝ V - 1)) * f (r • (ω : V)))]
          rfl
        · exact ENNReal.measurable_ofReal.comp (measurable_subtype_coe.pow_const _)
        · exact hf.comp (measurable_subtype_coe.smul_const _)

/-- The radial Gaussian moment. -/
lemma lintegral_radial {β : ℝ} (hβ : 0 < β) (n : ℕ) :
    ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ n) * ENNReal.ofReal (Real.exp (-(r ^ 2 * β))) =
      ENNReal.ofReal (β ^ (-((n : ℝ) + 1) / 2) * (1 / 2) * Real.Gamma (((n : ℝ) + 1) / 2)) := by
  have hn : (-1 : ℝ) < n := by linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]
  have hint := integrableOn_rpow_mul_exp_neg_mul_rpow (s := (n : ℝ)) (p := 2) (b := β) hn two_pos hβ
  have heq := integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := (n : ℝ)) (b := β) two_pos hn hβ
  have hcongr : EqOn (fun r : ℝ => r ^ (n : ℝ) * Real.exp (-β * r ^ (2 : ℝ)))
      (fun r => r ^ n * Real.exp (-(r ^ 2 * β))) (Ioi 0) := by
    intro r _
    simp only
    rw [rpow_natCast, rpow_two]
    ring_nf
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr] at heq
  have hint' := hint.congr_fun hcongr measurableSet_Ioi
  rw [← heq, ofReal_integral_eq_lintegral_ofReal hint']
  · refine setLIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
    rw [ENNReal.ofReal_mul (pow_nonneg (le_of_lt hr) _)]
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    exact mul_nonneg (pow_nonneg (le_of_lt hr) _) (Real.exp_pos _).le

/-- Gaussian integral of a positive definite quadratic form in polar coordinates. -/
lemma lintegral_exp_neg_quad_polar [Nontrivial V] (Q : V → ℝ) (hQc : Continuous Q)
    (hQ : ∀ (r : ℝ) (v : V), Q (r • v) = r ^ 2 * Q v)
    (hpos : ∀ ω : sphere (0 : V) 1, 0 < Q ω) :
    ∫⁻ v, ENNReal.ofReal (Real.exp (-Q v)) =
      ∫⁻ ω : sphere (0 : V) 1, ENNReal.ofReal (Q ω ^ (-(finrank ℝ V : ℝ) / 2) * (1 / 2) *
        Real.Gamma ((finrank ℝ V : ℝ) / 2)) ∂((volume : Measure V).toSphere) := by
  have hd : 1 ≤ finrank ℝ V := Module.finrank_pos
  have hcast : ((finrank ℝ V - 1 : ℕ) : ℝ) + 1 = finrank ℝ V := by
    rw [Nat.cast_sub hd]; ring
  have hm : Measurable fun v => ENNReal.ofReal (Real.exp (-Q v)) :=
    ENNReal.measurable_ofReal.comp (Real.continuous_exp.comp hQc.neg).measurable
  rw [lintegral_polar _ hm]
  refine lintegral_congr fun ω => ?_
  simp_rw [hQ]
  have := lintegral_radial (hpos ω) (finrank ℝ V - 1)
  rw [hcast] at this
  exact this

/-- Gaussian integral of `t‖v‖² - ⟪Mv,v⟫` computed in an eigenbasis of `M`. -/
lemma lintegral_exp_neg_quad_eigen (M : V →ₗ[ℝ] V) (hM : M.IsSymmetric) (t : ℝ)
    (ht : ∀ i, hM.eigenvalues rfl i < t) :
    ∫⁻ v, ENNReal.ofReal (Real.exp (-(t * ‖v‖ ^ 2 - inner ℝ (M v) v))) =
      ENNReal.ofReal (∏ i, √(π / (t - hM.eigenvalues rfl i))) := by
  set b := hM.eigenvectorBasis (rfl : finrank ℝ V = finrank ℝ V) with hb
  set μ := hM.eigenvalues (rfl : finrank ℝ V = finrank ℝ V) with hμ
  have key : ∀ c : EuclideanSpace ℝ (Fin (finrank ℝ V)),
      t * ‖b.repr.symm c‖ ^ 2 - inner ℝ (M (b.repr.symm c)) (b.repr.symm c) =
        ∑ i, (t - μ i) * (c i) ^ 2 := by
    intro c
    have h1 : ‖b.repr.symm c‖ ^ 2 = ∑ i, (c i) ^ 2 := by
      rw [LinearIsometryEquiv.norm_map, EuclideanSpace.norm_sq_eq]
      simp
    have h2 : inner ℝ (M (b.repr.symm c)) (b.repr.symm c) = ∑ i, μ i * (c i) ^ 2 := by
      rw [← b.repr.inner_map_map, PiLp.inner_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hb, hM.eigenvectorBasis_apply_self_apply, ← hb]
      simp only [LinearIsometryEquiv.apply_symm_apply]
      simp only [RCLike.inner_apply, conj_trivial, RCLike.ofReal_real_eq_id, id, hμ]
      ring
    rw [h1, h2, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have e1 := (b.measurePreserving_repr_symm).lintegral_comp_emb
    b.repr.symm.toHomeomorph.measurableEmbedding
    (fun v => ENNReal.ofReal (Real.exp (-(t * ‖v‖ ^ 2 - inner ℝ (M v) v))))
  rw [← e1]
  simp_rw [key]
  have e2 := (PiLp.volume_preserving_toLp (Fin (finrank ℝ V))).lintegral_comp_emb
    (MeasurableEquiv.toLp 2 (Fin (finrank ℝ V) → ℝ)).measurableEmbedding
    (fun c : EuclideanSpace ℝ (Fin (finrank ℝ V)) =>
      ENNReal.ofReal (Real.exp (-∑ i, (t - μ i) * (c i) ^ 2)))
  rw [← e2]
  have := lintegral_gauss_diag (fun i => t - μ i) (fun i => sub_pos.mpr (ht i))
  rw [← this]
  refine lintegral_congr fun x => ?_
  congr 2
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

/-- `σ(S) = d v_d`. -/
lemma toSphere_univ_eq [Nontrivial V] :
    (volume : Measure V).toSphere univ = ENNReal.ofReal (finrank ℝ V * vball (finrank ℝ V)) := by
  rw [Measure.toSphere_apply_univ, InnerProductSpace.volume_ball, vball]
  simp only [ENNReal.ofReal_one, one_pow, one_mul]
  rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]

lemma d_vball_eq (d : ℕ) (hd : 1 ≤ d) :
    (d : ℝ) * vball d = 2 * √π ^ d / Real.Gamma (d / 2) := by
  have hd' : (0 : ℝ) < d / 2 := by
    have : (1 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  rw [vball, Real.Gamma_add_one hd'.ne']
  have hG : 0 < Real.Gamma (d / 2) := Real.Gamma_pos_of_pos hd'
  field_simp

/-- Scalar inequality: `-log(1-x) ≤ x + (1+4a) x²/2` for `|x| ≤ a ≤ 1/2`. -/
lemma neg_log_one_sub_le {x a : ℝ} (hx : |x| ≤ a) (ha : a ≤ 1 / 2) :
    -Real.log (1 - x) ≤ x + (1 + 4 * a) * x ^ 2 / 2 := by
  have hx1 : |x| < 1 := by linarith
  have h := Real.abs_log_sub_add_sum_range_le hx1 2
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h
  have h2 := (abs_le.mp h).1
  have hden : 1 / 2 ≤ 1 - |x| := by linarith
  have h3 : |x| ^ 3 / (1 - |x|) ≤ 2 * a * x ^ 2 := by
    rw [div_le_iff₀ (by linarith)]
    have hx2 : |x| ^ 3 = |x| * x ^ 2 := by rw [pow_succ', sq_abs]
    rw [hx2]
    have hxa : |x| * x ^ 2 ≤ a * x ^ 2 := mul_le_mul_of_nonneg_right hx (sq_nonneg x)
    have ha0 : 0 ≤ a := (abs_nonneg x).trans hx
    nlinarith [mul_nonneg (mul_nonneg ha0 (sq_nonneg x)) (by linarith : (0:ℝ) ≤ 1 - |x| - 1 / 2)]
  nlinarith

/-- `exp y ≤ (t/(t-y))^t` for `y < t`, `t > 0`, written with real powers. -/
lemma exp_le_rpow_ratio {t y : ℝ} (ht : 0 < t) (hy : y < t) :
    Real.exp y ≤ t ^ t * (t - y) ^ (-t) := by
  have hty : 0 < t - y := by linarith
  rw [Real.rpow_def_of_pos ht, Real.rpow_def_of_pos hty, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hlog : Real.log ((t - y) / t) ≤ (t - y) / t - 1 := Real.log_le_sub_one_of_pos (by positivity)
  rw [Real.log_div hty.ne' ht.ne'] at hlog
  have : (t - y) / t - 1 = -y / t := by field_simp; ring
  rw [this] at hlog
  have h2 : t * (Real.log (t - y) - Real.log t) ≤ -y := by
    have := mul_le_mul_of_nonneg_left hlog ht.le
    rwa [mul_div_cancel₀ _ ht.ne'] at this
  nlinarith

omit [MeasurableSpace V] [BorelSpace V] in
/-- Eigenvalue facts for a symmetric operator. -/
lemma eigen_facts (M : V →ₗ[ℝ] V) (hM : M.IsSymmetric) :
    (∀ i, hM.eigenvalues rfl i =
      inner ℝ (M (hM.eigenvectorBasis rfl i)) (hM.eigenvectorBasis rfl i)) ∧
    LinearMap.trace ℝ V M = ∑ i, hM.eigenvalues rfl i ∧
    LinearMap.trace ℝ V (M ∘ₗ M) = ∑ i, (hM.eigenvalues rfl i) ^ 2 := by
  set b := hM.eigenvectorBasis (rfl : finrank ℝ V = finrank ℝ V) with hb
  set μ := hM.eigenvalues (rfl : finrank ℝ V = finrank ℝ V) with hμ
  have hMb : ∀ i, M (b i) = μ i • b i := by
    intro i
    rw [hb, hM.apply_eigenvectorBasis]
    simp [hμ]
  have hnorm : ∀ i, inner ℝ (b i) (b i) = (1 : ℝ) := by
    intro i
    rw [real_inner_self_eq_norm_sq, b.orthonormal.1 i]
    norm_num
  refine ⟨fun i => ?_, ?_, ?_⟩
  · rw [hMb, real_inner_smul_left, hnorm, mul_one]
  · rw [LinearMap.trace_eq_sum_inner M b]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hMb, real_inner_smul_right, hnorm, mul_one]
  · rw [LinearMap.trace_eq_sum_inner _ b]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [LinearMap.comp_apply]
    rw [hMb, map_smul, hMb, smul_smul, real_inner_smul_right, hnorm]
    ring

/-- Per-eigenvalue bound. -/
lemma sqrt_ratio_le {D κ μ : ℝ} (hD : 0 < D) (hκ : κ ≤ D / 4) (hμ : |μ| ≤ κ) :
    √((D / 2) / (D / 2 - μ)) ≤ Real.exp (μ / D + (1 + 8 * κ / D) * μ ^ 2 / D ^ 2) := by
  have hκ0 : 0 ≤ κ := (abs_nonneg μ).trans hμ
  have hx : |μ / (D / 2)| ≤ κ / (D / 2) := by
    rw [abs_div, abs_of_pos (by linarith : (0 : ℝ) < D / 2)]
    exact div_le_div_of_nonneg_right hμ (by linarith)
  have ha : κ / (D / 2) ≤ 1 / 2 := by
    rw [div_le_iff₀ (by linarith)]
    linarith
  have h := neg_log_one_sub_le hx ha
  have hμlt : μ < D / 2 := by
    have := (abs_le.mp hμ).2
    linarith
  have hpos : 0 < 1 - μ / (D / 2) := by
    rw [sub_pos, div_lt_one (by linarith)]
    exact hμlt
  have hrat : (D / 2) / (D / 2 - μ) = (1 - μ / (D / 2))⁻¹ := by
    field_simp
  rw [Real.sqrt_le_left (Real.exp_pos _).le, hrat, sq, ← Real.exp_add,
    ← Real.log_le_iff_le_exp (inv_pos.mpr hpos), Real.log_inv]
  have e : μ / (D / 2) + (1 + 4 * (κ / (D / 2))) * (μ / (D / 2)) ^ 2 / 2 =
      μ / D + (1 + 8 * κ / D) * μ ^ 2 / D ^ 2 + (μ / D + (1 + 8 * κ / D) * μ ^ 2 / D ^ 2) := by
    field_simp
    ring
  linarith

/-- **Exponential moment of a quadratic form on the sphere.** -/
lemma lintegral_sphere_exp_quad_le [Nontrivial V] (M : V →ₗ[ℝ] V) (hM : M.IsSymmetric)
    {κ : ℝ} (hκ : κ ≤ (finrank ℝ V : ℝ) / 4)
    (hop : ∀ v, |inner ℝ (M v) v| ≤ κ * ‖v‖ ^ 2) :
    ∫⁻ ω : sphere (0 : V) 1, ENNReal.ofReal (Real.exp (inner ℝ (M ω) ω))
        ∂((volume : Measure V).toSphere) ≤
      ENNReal.ofReal (finrank ℝ V * vball (finrank ℝ V) *
        Real.exp (LinearMap.trace ℝ V M / finrank ℝ V +
          (1 + 8 * κ / finrank ℝ V) * LinearMap.trace ℝ V (M ∘ₗ M) / (finrank ℝ V : ℝ) ^ 2)) := by
  set D : ℝ := (finrank ℝ V : ℝ) with hD
  have hd1 : 1 ≤ finrank ℝ V := Module.finrank_pos
  have hD1 : (1 : ℝ) ≤ D := by rw [hD]; exact_mod_cast hd1
  set t : ℝ := D / 2 with ht
  have ht0 : 0 < t := by rw [ht]; linarith
  obtain ⟨hμe, hμtr, hμsq⟩ := eigen_facts M hM
  set b := hM.eigenvectorBasis (rfl : finrank ℝ V = finrank ℝ V) with hb
  set μ := hM.eigenvalues (rfl : finrank ℝ V = finrank ℝ V) with hμ
  have hμκ : ∀ i, |μ i| ≤ κ := by
    intro i
    rw [hμe i]
    have := hop (b i)
    rwa [b.orthonormal.1 i, one_pow, mul_one] at this
  have hκt : κ < t := by rw [ht]; linarith
  have hμt : ∀ i, μ i < t := fun i => lt_of_le_of_lt ((le_abs_self _).trans (hμκ i)) hκt
  set Q : V → ℝ := fun v => t * ‖v‖ ^ 2 - inner ℝ (M v) v with hQ
  have hQc : Continuous Q := by
    rw [hQ]
    exact (continuous_const.mul (continuous_norm.pow 2)).sub
      ((M.continuous_of_finiteDimensional).inner continuous_id)
  have hQhom : ∀ (r : ℝ) (v : V), Q (r • v) = r ^ 2 * Q v := by
    intro r v
    simp only [hQ, map_smul, norm_smul, real_inner_smul_left, real_inner_smul_right,
      Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  have hQω : ∀ ω : sphere (0 : V) 1, Q ω = t - inner ℝ (M ω) ω := by
    intro ω
    simp [hQ, norm_eq_of_mem_sphere ω]
  have hy : ∀ ω : sphere (0 : V) 1, |inner ℝ (M ω) ω| ≤ κ := by
    intro ω
    have := hop ω
    rwa [norm_eq_of_mem_sphere ω, one_pow, mul_one] at this
  have hylt : ∀ ω : sphere (0 : V) 1, inner ℝ (M ω) ω < t := fun ω =>
    lt_of_le_of_lt ((le_abs_self _).trans (hy ω)) hκt
  have hQpos : ∀ ω : sphere (0 : V) 1, 0 < Q ω := by
    intro ω
    rw [hQω]
    linarith [hylt ω]
  set G := Real.Gamma (D / 2) with hG
  have hGpos : 0 < G := Real.Gamma_pos_of_pos (by linarith)
  set C : ℝ := 2 / G * t ^ t with hC
  have hC0 : 0 ≤ C := by positivity
  have hpt : ∀ ω : sphere (0 : V) 1, Real.exp (inner ℝ (M ω) ω) ≤
      C * (Q ω ^ (-D / 2) * (1 / 2) * G) := by
    intro ω
    have h1 := exp_le_rpow_ratio ht0 (hylt ω)
    rw [hQω]
    have e : -D / 2 = -t := by rw [ht]; ring
    rw [e, hC]
    calc _ ≤ t ^ t * (t - inner ℝ (M ω) ω) ^ (-t) := h1
      _ = _ := by field_simp
  have hsqrt_t : t ^ t = √t ^ finrank ℝ V := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul ht0.le]
    congr 1
    rw [ht, hD]
    ring
  have hreal : C * ∏ i, √(π / (t - μ i)) ≤
      D * vball (finrank ℝ V) * Real.exp (LinearMap.trace ℝ V M / D +
        (1 + 8 * κ / D) * LinearMap.trace ℝ V (M ∘ₗ M) / D ^ 2) := by
    have h1 : C * ∏ i, √(π / (t - μ i)) = D * vball (finrank ℝ V) * ∏ i, √(t / (t - μ i)) := by
      rw [hD, d_vball_eq _ hd1, ← hD, hC, hsqrt_t]
      have hsplit : ∀ i, √t * √(π / (t - μ i)) = √π * √(t / (t - μ i)) := by
        intro i
        have := hμt i
        rw [← Real.sqrt_mul ht0.le, ← Real.sqrt_mul Real.pi_pos.le]
        congr 1
        field_simp
      have hp : √t ^ finrank ℝ V * ∏ i, √(π / (t - μ i)) =
          √π ^ finrank ℝ V * ∏ i, √(t / (t - μ i)) := by
        rw [← Fin.prod_const, ← Fin.prod_const, ← Finset.prod_mul_distrib,
          ← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun i _ => hsplit i
      rw [← hG]
      calc 2 / G * √t ^ finrank ℝ V * ∏ i, √(π / (t - μ i))
          = 2 / G * (√t ^ finrank ℝ V * ∏ i, √(π / (t - μ i))) := by ring
        _ = _ := by rw [hp]; ring
    rw [h1]
    apply mul_le_mul_of_nonneg_left _ (by rw [hD, d_vball_eq _ hd1]; positivity)
    calc ∏ i, √(t / (t - μ i))
        ≤ ∏ i, Real.exp (μ i / D + (1 + 8 * κ / D) * μ i ^ 2 / D ^ 2) := by
          refine Finset.prod_le_prod₀ (fun i _ => Real.sqrt_nonneg _) fun i _ => ?_
          rw [ht]
          exact sqrt_ratio_le (by linarith) hκ (hμκ i)
      _ = Real.exp (LinearMap.trace ℝ V M / D +
            (1 + 8 * κ / D) * LinearMap.trace ℝ V (M ∘ₗ M) / D ^ 2) := by
          rw [← Real.exp_sum, Finset.sum_add_distrib, ← Finset.sum_div, ← hμtr, hμsq,
            Finset.mul_sum, Finset.sum_div]
  calc ∫⁻ ω, ENNReal.ofReal (Real.exp (inner ℝ (M ω) ω)) ∂((volume : Measure V).toSphere)
      ≤ ∫⁻ ω, ENNReal.ofReal C * ENNReal.ofReal (Q ω ^ (-D / 2) * (1 / 2) * G)
          ∂((volume : Measure V).toSphere) := by
        refine lintegral_mono fun ω => ?_
        rw [← ENNReal.ofReal_mul hC0]
        exact ENNReal.ofReal_le_ofReal (hpt ω)
    _ = ENNReal.ofReal C * ∫⁻ v, ENNReal.ofReal (Real.exp (-Q v)) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_exp_neg_quad_polar Q hQc hQhom hQpos]
    _ = ENNReal.ofReal C * ENNReal.ofReal (∏ i, √(π / (t - μ i))) := by
        rw [hQ, lintegral_exp_neg_quad_eigen M hM t hμt]
    _ = ENNReal.ofReal (C * ∏ i, √(π / (t - μ i))) := (ENNReal.ofReal_mul hC0).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal hreal

end SpherePack.Conc
