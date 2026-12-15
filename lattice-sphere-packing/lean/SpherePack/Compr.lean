import SpherePack.DeformAux

/-!
# Compressions of operators to a subspace
-/

open MeasureTheory Real Module Metric Set
noncomputable section
namespace SpherePack.Conc

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- `P_W T|_W`. -/
def compr (W : Submodule ℝ V) (T : V →ₗ[ℝ] V) : W →ₗ[ℝ] W :=
  W.orthogonalProjectionOnto.toLinearMap ∘ₗ T ∘ₗ W.subtype

lemma compr_inner (W : Submodule ℝ V) (T : V →ₗ[ℝ] V) (w w' : W) :
    inner ℝ (compr W T w) w' = inner ℝ (T w) (w' : V) := by
  rw [Submodule.coe_inner]
  simp only [compr, LinearMap.comp_apply, Submodule.subtype_apply, ContinuousLinearMap.coe_coe,
    Submodule.coe_orthogonalProjectionOnto_apply]
  have := Submodule.starProjection_inner_eq_zero (K := W) (T w) w' w'.2
  rw [inner_sub_left, sub_eq_zero] at this
  exact this.symm

lemma compr_symm (W : Submodule ℝ V) {T : V →ₗ[ℝ] V} (hT : T.IsSymmetric) :
    (compr W T).IsSymmetric := by
  intro x y
  rw [compr_inner, hT, real_inner_comm, ← compr_inner, real_inner_comm]

lemma compr_norm_le (W : Submodule ℝ V) (T : V →ₗ[ℝ] V) (w : W) : ‖compr W T w‖ ≤ ‖T w‖ := by
  simp only [compr, LinearMap.comp_apply, Submodule.subtype_apply, ContinuousLinearMap.coe_coe]
  exact Submodule.norm_orthogonalProjectionOnto_apply_le W _

/-- `∑ ‖X e_i‖² ≤ tr(X²)` for an orthonormal family. -/
lemma sum_norm_sq_le_trace {ι : Type*} [Fintype ι] (X : V →ₗ[ℝ] V) (hX : X.IsSymmetric)
    (e : ι → V) (he : Orthonormal ℝ e) :
    ∑ i, ‖X (e i)‖ ^ 2 ≤ LinearMap.trace ℝ V (X ∘ₗ X) := by
  obtain ⟨-, -, hsq⟩ := eigen_facts X hX
  set b := hX.eigenvectorBasis (rfl : finrank ℝ V = finrank ℝ V) with hb
  set μ := hX.eigenvalues (rfl : finrank ℝ V = finrank ℝ V) with hμ
  rw [hsq]
  have h1 : ∀ v : V, ‖X v‖ ^ 2 = ∑ l, μ l ^ 2 * (inner ℝ (b l) v) ^ 2 := by
    intro v
    rw [← b.repr.norm_map, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [hb, hX.eigenvectorBasis_apply_self_apply, ← hb]
    simp only [Real.norm_eq_abs, sq_abs]
    rw [b.repr_apply_apply, mul_pow]
    rfl
  simp_rw [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun l _ => ?_
  rw [← Finset.mul_sum]
  have hB := he.sum_inner_products_le (x := b l) (s := Finset.univ)
  simp only [Real.norm_eq_abs, sq_abs, b.orthonormal.1 l, one_pow] at hB
  calc μ l ^ 2 * ∑ i, (inner ℝ (b l) (e i)) ^ 2 = μ l ^ 2 * ∑ i, (inner ℝ (e i) (b l)) ^ 2 := by
        simp_rw [real_inner_comm (b l)]
    _ ≤ μ l ^ 2 * 1 := mul_le_mul_of_nonneg_left hB (sq_nonneg _)
    _ = μ l ^ 2 := mul_one _

/-- The orthonormal basis of `W` used to compute traces. -/
abbrev wbasis (W : Submodule ℝ V) : OrthonormalBasis (Fin (finrank ℝ W)) ℝ W :=
  stdOrthonormalBasis ℝ W

lemma wbasis_orthonormal (W : Submodule ℝ V) :
    Orthonormal ℝ (fun i => ((wbasis W i : W) : V)) :=
  (wbasis W).orthonormal.comp_linearIsometry W.subtypeₗᵢ

lemma compr_trace (W : Submodule ℝ V) (T : V →ₗ[ℝ] V) :
    LinearMap.trace ℝ W (compr W T) = ∑ i, inner ℝ (T (wbasis W i)) ((wbasis W i : W) : V) := by
  rw [LinearMap.trace_eq_sum_inner _ (wbasis W)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [real_inner_comm, compr_inner]

lemma compr_trace_sq_le (W : Submodule ℝ V) {X : V →ₗ[ℝ] V} (hX : X.IsSymmetric) :
    LinearMap.trace ℝ W (compr W X ∘ₗ compr W X) ≤ LinearMap.trace ℝ V (X ∘ₗ X) := by
  rw [LinearMap.trace_eq_sum_inner _ (wbasis W)]
  calc ∑ i, inner ℝ (wbasis W i) ((compr W X ∘ₗ compr W X) (wbasis W i))
      = ∑ i, ‖compr W X (wbasis W i)‖ ^ 2 := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [LinearMap.comp_apply, ← compr_symm W hX, real_inner_self_eq_norm_sq]
    _ ≤ ∑ i, ‖X (wbasis W i)‖ ^ 2 := by
        refine Finset.sum_le_sum fun i _ => ?_
        exact pow_le_pow_left₀ (norm_nonneg _) (compr_norm_le W X _) 2
    _ ≤ _ := sum_norm_sq_le_trace X hX _ (wbasis_orthonormal W)

variable {m : ℕ} {H : Fin m → V →ₗ[ℝ] V}

/-- `τ_k = tr(P_W H_k)`. -/
def tauW (H : Fin m → V →ₗ[ℝ] V) (W : Submodule ℝ V) (k : Fin m) : ℝ :=
  ∑ i, inner ℝ (H k (wbasis W i)) ((wbasis W i : W) : V)

lemma compr_comb_trace (W : Submodule ℝ V) (c : Fin m → ℝ) :
    LinearMap.trace ℝ W (compr W (∑ k, c k • H k)) = ∑ k, c k * tauW H W k := by
  rw [compr_trace]
  simp_rw [comb_apply_inner, tauW, Finset.mul_sum]
  exact Finset.sum_comm

/-- `∑_k tr(P_W H_k)² ≤ dim W`. -/
lemma sum_tauW_sq_le (hH : IsDeformFamily H) (W : Submodule ℝ V) :
    ∑ k, (tauW H W k) ^ 2 ≤ finrank ℝ W := by
  set τ := tauW H W with hτ
  set s := ∑ k, τ k ^ 2 with hs
  have hs0 : 0 ≤ s := Finset.sum_nonneg fun k _ => sq_nonneg _
  set Y := ∑ k, τ k • H k with hY
  set J : ℝ := (finrank ℝ W : ℝ) with hJ
  have e1 : s = ∑ i, inner ℝ (Y (wbasis W i)) ((wbasis W i : W) : V) := by
    have := compr_comb_trace (H := H) W τ
    rw [compr_trace] at this
    rw [hY, this, hs]
    exact Finset.sum_congr rfl fun k _ => by ring
  have hY2 : LinearMap.trace ℝ V (Y ∘ₗ Y) = s := by rw [hY, comb_trace_sq hH]
  have hCS : s ^ 2 ≤ J * ∑ i, (inner ℝ (Y (wbasis W i)) ((wbasis W i : W) : V)) ^ 2 := by
    rw [e1]
    have h := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin (finrank ℝ W))))
      (f := fun i => inner ℝ (Y (wbasis W i)) ((wbasis W i : W) : V))
    simpa [Finset.card_univ, Fintype.card_fin, hJ] using h
  have hle : ∑ i, (inner ℝ (Y (wbasis W i)) ((wbasis W i : W) : V)) ^ 2 ≤ s := by
    calc _ ≤ ∑ i, ‖Y (wbasis W i)‖ ^ 2 := by
          refine Finset.sum_le_sum fun i _ => ?_
          have h1 := abs_real_inner_le_norm (Y (wbasis W i)) ((wbasis W i : W) : V)
          rw [(wbasis_orthonormal W).1 i, mul_one] at h1
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) h1 2
      _ ≤ LinearMap.trace ℝ V (Y ∘ₗ Y) :=
          sum_norm_sq_le_trace Y (comb_symm hH τ) _ (wbasis_orthonormal W)
      _ = s := hY2
  have : s ^ 2 ≤ J * s := hCS.trans (mul_le_mul_of_nonneg_left hle (by positivity))
  rcases hs0.lt_or_eq with hpos | hzero
  · nlinarith
  · rw [← hzero]; positivity

end SpherePack.Conc
