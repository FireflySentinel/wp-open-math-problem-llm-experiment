import Mathlib

/-!
# Eigenvalues of a symmetric operator: traces of `M` and `M²`
-/

open Module
noncomputable section
namespace SpherePack.Conc

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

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

end SpherePack.Conc
