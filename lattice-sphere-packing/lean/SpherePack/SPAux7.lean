import SpherePack.SPAux6

/-!
# The model section lattices `ℤ^A ∩ V_S`: lattice structure, special values of `H_R`, and the
determinant of the Gram matrix after a metric change
-/

open Finset Module Submodule Real
noncomputable section
namespace SpherePack
namespace SPAux

open SPReg

variable {p : ℕ} [hp : Fact p.Prime] {v : ℕ}

/-- the standard basis of `ℝ^A` -/
def stdB (p v : ℕ) [Fact p.Prime] : Basis (Ag p v) ℝ (RE p v) :=
  (EuclideanSpace.basisFun (Ag p v) ℝ).toBasis

lemma Zpts_eq : Zpts p v = span ℤ (Set.range (stdB p v)) := by
  apply le_antisymm
  · intro F hF
    rw [← (stdB p v).sum_repr F]
    refine Submodule.sum_mem _ (fun x _ => ?_)
    have hr : (stdB p v).repr F x = F x := by
      simp only [stdB, OrthonormalBasis.coe_toBasis_repr_apply]; rfl
    obtain ⟨m, hm⟩ := hF x
    rw [hr, hm, Int.cast_smul_eq_zsmul ℝ m (stdB p v x)]
    exact Submodule.smul_mem _ _ (subset_span ⟨x, rfl⟩)
  · rw [span_le]
    rintro _ ⟨x, rfl⟩ y
    by_cases h : y = x
    · exact ⟨1, by simp [stdB, h]⟩
    · exact ⟨0, by simp [stdB, Pi.single_apply, h]⟩

instance : DiscreteTopology (Zpts p v) := by
  rw [Zpts_eq]; infer_instance

/-- the model section lattice -/
abbrev ML (S : Finset (Ag p v)) : Submodule ℤ (VS p v S) :=
  (Zpts p v).comap ((VS p v S).subtype.restrictScalars ℤ)

instance (S : Finset (Ag p v)) : DiscreteTopology (ML (p := p) S) :=
  ZLattice.comap_discreteTopology (K := ℝ) (L := Zpts p v) (e := (VS p v S).subtype)
    continuous_subtype_val Subtype.val_injective

lemma ridgeVec_mem_ML (𝓛 : Finset (Line p v)) (e : Bool) (i : RIdx 𝓛 e) :
    ridgeVec 𝓛 e i ∈ ML (lineSet 𝓛 e) := by
  intro y
  rcases i with u | x
  · exact ⟨1, by simp [ridgeVec, ridgeFun]⟩
  · simp only [ridgeVec, ridgeFun, Submodule.coe_subtype, LinearMap.coe_restrictScalars]
    by_cases h1 : dot p v x.1.1.1 y = x.2.1
    · have h2 : dot p v x.1.1.1 y ≠ 0 := h1 ▸ x.2.2
      exact ⟨1, by simp [h1, x.2.2]⟩
    · by_cases h2 : dot p v x.1.1.1 y = 0
      · exact ⟨-1, by simp [h1, h2, Ne.symm x.2.2]⟩
      · exact ⟨0, by simp [h1, h2]⟩

lemma isZLattice_ML (hv : 1 ≤ v) (𝓛 : Finset (Line p v)) (e : Bool) :
    IsZLattice ℝ (ML (p := p) (lineSet 𝓛 e)) where
  span_top := by
    apply top_unique
    refine le_trans (ridgeVec_span hv 𝓛 e) (span_mono ?_)
    rintro _ ⟨i, rfl⟩
    exact ridgeVec_mem_ML 𝓛 e i

end SPAux
end SpherePack
