import SpherePack.ConcSphere

/-!
# Auxiliary lemmas for `Concentration.lean`: deformation families, Bessel, Fubini
-/

open MeasureTheory Real Module Metric Set
open scoped ENNReal
noncomputable section
namespace SpherePack.Conc

section Deform

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
variable {m : ℕ} (H : Fin m → V →ₗ[ℝ] V)

omit [FiniteDimensional ℝ V] in
lemma comb_apply_inner (c : Fin m → ℝ) (v : V) :
    inner ℝ ((∑ k, c k • H k) v) v = ∑ k, c k * inner ℝ (H k v) v := by
  simp [LinearMap.sum_apply, sum_inner, real_inner_smul_left]

variable {H}

omit [FiniteDimensional ℝ V] in
lemma comb_symm (hH : IsDeformFamily H) (c : Fin m → ℝ) : (∑ k, c k • H k).IsSymmetric := by
  intro x y
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, sum_inner, inner_sum,
    real_inner_smul_left, real_inner_smul_right]
  exact Finset.sum_congr rfl fun k _ => by rw [hH.symm k x y]

omit [FiniteDimensional ℝ V] in
lemma comb_trace (hH : IsDeformFamily H) (c : Fin m → ℝ) :
    LinearMap.trace ℝ V (∑ k, c k • H k) = 0 := by
  simp [map_sum, map_smul, hH.trace_zero]

omit [FiniteDimensional ℝ V] in
lemma comb_trace_sq (hH : IsDeformFamily H) (c : Fin m → ℝ) :
    LinearMap.trace ℝ V ((∑ k, c k • H k) ∘ₗ (∑ k, c k • H k)) = ∑ k, c k ^ 2 := by
  rw [← Module.End.mul_eq_comp, Finset.sum_mul_sum]
  simp_rw [smul_mul_assoc, mul_smul_comm, smul_smul, map_sum, map_smul, Module.End.mul_eq_comp,
    hH.orthonormal, smul_eq_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp [sq]

omit [FiniteDimensional ℝ V] in
lemma norm_apply_sq_le_trace [FiniteDimensional ℝ V] (Y : V →ₗ[ℝ] V) (hY : Y.IsSymmetric) (v : V) :
    ‖Y v‖ ^ 2 ≤ LinearMap.trace ℝ V (Y ∘ₗ Y) * ‖v‖ ^ 2 := by
  obtain ⟨-, -, hsq⟩ := eigen_facts Y hY
  set b := hY.eigenvectorBasis (rfl : finrank ℝ V = finrank ℝ V) with hb
  set μ := hY.eigenvalues (rfl : finrank ℝ V = finrank ℝ V) with hμ
  rw [hsq]
  have h1 : ‖Y v‖ ^ 2 = ∑ i, (μ i * b.repr v i) ^ 2 := by
    rw [← b.repr.norm_map, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hb, hY.eigenvectorBasis_apply_self_apply, ← hb]
    simp only [Real.norm_eq_abs, sq_abs]
    rfl
  have h2 : ‖v‖ ^ 2 = ∑ i, (b.repr v i) ^ 2 := by
    rw [← b.repr.norm_map, EuclideanSpace.norm_sq_eq]
    simp
  rw [h1, h2, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right
    (Finset.single_le_sum (f := fun j => μ j ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i))
    (sq_nonneg _)

/-- Bessel's inequality for the deformation family: `∑ ⟪H_k v, v⟫² ≤ ‖v‖⁴`. -/
lemma sum_sq_inner_le (hH : IsDeformFamily H) (v : V) :
    ∑ k, (inner ℝ (H k v) v) ^ 2 ≤ ‖v‖ ^ 4 := by
  set c : Fin m → ℝ := fun k => inner ℝ (H k v) v with hc
  set s := ∑ k, c k ^ 2 with hs
  have hs0 : 0 ≤ s := Finset.sum_nonneg fun k _ => sq_nonneg _
  set Y := ∑ k, c k • H k with hY
  have hYv : inner ℝ (Y v) v = s := by
    rw [hY, comb_apply_inner]
    simp [hs, hc, sq]
  have hnorm := norm_apply_sq_le_trace Y (comb_symm hH c) v
  rw [hY, comb_trace_sq hH c, ← hY, ← hs] at hnorm
  have hcs : s ^ 2 ≤ s * ‖v‖ ^ 4 := by
    have h1 : |inner ℝ (Y v) v| ≤ ‖Y v‖ * ‖v‖ := abs_real_inner_le_norm _ _
    rw [hYv, abs_of_nonneg hs0] at h1
    have h2 : s ^ 2 ≤ ‖Y v‖ ^ 2 * ‖v‖ ^ 2 := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ hs0 h1 2
    calc s ^ 2 ≤ ‖Y v‖ ^ 2 * ‖v‖ ^ 2 := h2
      _ ≤ s * ‖v‖ ^ 2 * ‖v‖ ^ 2 := mul_le_mul_of_nonneg_right hnorm (sq_nonneg _)
      _ = s * ‖v‖ ^ 4 := by ring
  rcases hs0.lt_or_eq with hpos | hzero
  · have := (mul_le_mul_iff_of_pos_left hpos).mp (by nlinarith : s * s ≤ s * ‖v‖ ^ 4)
    exact this
  · rw [← hzero]
    positivity

end Deform

section Fubini

variable {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}

/-- Fubini–Tonelli with the Gaussian in `ξ`. -/
lemma fubini_gauss (σ : Measure Ω) [SFinite σ] (a : Ω → Fin m → ℝ)
    (ha : ∀ k, Measurable fun ω => a ω k) (b : Fin m → ℝ) (c₀ : ℝ) :
    ∫⁻ ξ : Fin m → ℝ, ENNReal.ofReal (Real.exp (c₀ + ∑ k, (-(ξ k) ^ 2 / 2 + b k * ξ k))) *
        ∫⁻ ω, ENNReal.ofReal (Real.exp (∑ k, ξ k * a ω k)) ∂σ =
      ∫⁻ ω, ENNReal.ofReal (√(2 * π) ^ m * Real.exp (c₀ + ∑ k, (b k + a ω k) ^ 2 / 2)) ∂σ := by
  have hjoint : Measurable fun p : (Fin m → ℝ) × Ω =>
      ENNReal.ofReal (Real.exp (c₀ + ∑ k, (-(p.1 k) ^ 2 / 2 + (b k + a p.2 k) * p.1 k))) := by
    refine ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp ?_)
    refine measurable_const.add (Finset.measurable_sum _ fun k _ => ?_)
    have h1 : Measurable fun p : (Fin m → ℝ) × Ω => p.1 k := (measurable_pi_apply k).comp measurable_fst
    have h2 : Measurable fun p : (Fin m → ℝ) × Ω => a p.2 k := (ha k).comp measurable_snd
    exact ((h1.pow_const 2).neg.div_const 2).add ((measurable_const.add h2).mul h1)
  calc _ = ∫⁻ ξ : Fin m → ℝ, ∫⁻ ω, ENNReal.ofReal
          (Real.exp (c₀ + ∑ k, (-(ξ k) ^ 2 / 2 + (b k + a ω k) * ξ k))) ∂σ := by
        refine lintegral_congr fun ξ => ?_
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine lintegral_congr fun ω => ?_
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
        congr 2
        rw [add_assoc, ← Finset.sum_add_distrib]
        congr 1
        exact Finset.sum_congr rfl fun k _ => by ring
    _ = ∫⁻ ω, (∫⁻ ξ : Fin m → ℝ, ENNReal.ofReal
          (Real.exp (c₀ + ∑ k, (-(ξ k) ^ 2 / 2 + (b k + a ω k) * ξ k)))) ∂σ := by
        rw [lintegral_lintegral_swap]
        exact hjoint.aemeasurable
    _ = _ := by
        refine lintegral_congr fun ω => ?_
        simp_rw [Real.exp_add c₀]
        simp_rw [ENNReal.ofReal_mul (Real.exp_pos c₀).le]
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_gauss_lin (fun k => b k + a ω k), ← ENNReal.ofReal_mul (Real.exp_pos c₀).le]
        congr 1
        ring

end Fubini

end SpherePack.Conc
