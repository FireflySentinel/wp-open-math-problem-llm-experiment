import Mathlib
import SpherePack.SPXBAuxSubAux

/-!
# Submodularity of coordinate sections of a lattice in `ι → ℝ` (for (6.3) in the proof of Proposition 6.1)

`β : ι → α` partitions the coordinates; `csec β Λ S` is the lattice of functions on the coordinates over
`S ⊆ α` whose extension by zero lies in `Λ`; `hc β Λ S = 2 log covol (csec β Λ S)` is submodular in `S`.
-/

open Module Real
noncomputable section
namespace SpherePack
namespace SPXBAux

variable {ι α : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq α] (β : ι → α)

/-- extension by zero from the coordinates over `S` -/
def ext0 (S : Finset α) : ({i : ι // β i ∈ S} → ℝ) →ₗ[ℝ] (ι → ℝ) where
  toFun f i := if h : β i ∈ S then f ⟨i, h⟩ else 0
  map_add' f g := by funext i; simp only [Pi.add_apply]; split_ifs <;> simp
  map_smul' c f := by funext i; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> simp

/-- the coordinate section of `Λ` over `S` -/
def csec (Λ : Submodule ℤ (ι → ℝ)) (S : Finset α) : Submodule ℤ ({i : ι // β i ∈ S} → ℝ) :=
  Λ.comap ((ext0 β S).restrictScalars ℤ)

lemma ext0_injective (S : Finset α) : Function.Injective (ext0 β S) := by
  intro f g h
  funext x
  have := congrFun h x.1
  simpa [ext0, x.2] using this

instance (Λ : Submodule ℤ (ι → ℝ)) [DiscreteTopology Λ] (S : Finset α) :
    DiscreteTopology (csec β Λ S) :=
  ZLattice.comap_discreteTopology (K := ℝ) (L := Λ) (e := ext0 β S)
    (LinearMap.continuous_of_finiteDimensional _) (ext0_injective β S)

/-- the section function `2 log covol` -/
def hc (Λ : Submodule ℤ (ι → ℝ)) [DiscreteTopology Λ] (S : Finset α) : ℝ :=
  2 * Real.log (ZLattice.covolume (csec β Λ S))

theorem hc_submodular (Λ : Submodule ℤ (ι → ℝ)) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    (hlat : ∀ S : Finset α, IsZLattice ℝ (csec β Λ S)) (S S' : Finset α) :
    hc β Λ (S ∪ S') + hc β Λ (S ∩ S') ≤ hc β Λ S + hc β Λ S' :=
  SubAux.main_aux β Λ (fun X => (hlat X).span_top) S S'

end SPXBAux
end SpherePack
