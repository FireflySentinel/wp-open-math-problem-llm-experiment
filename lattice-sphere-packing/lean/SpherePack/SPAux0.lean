import SpherePack.SPReg
import SpherePack.Setup

/-!
# Auxiliary copy of the coordinate definitions of `SpherePack.SP` (identical bodies, so that
`SP.lean` can identify them by `rfl`), with a version of `fibLat`/`Hfib` parametrised by the
rational lattice and the scaling.
-/

open Module Real
noncomputable section
namespace SpherePack
namespace SPAux

variable (p k : ℕ) [Fact p.Prime]

/-- fibre coordinates: line copies `(ℓ, κ, t)` and trivial copies -/
abbrev FibX (u g : ℕ) := (Line p k × Fin u × ZMod p) ⊕ Fin (u * g)
abbrev FibE (u g : ℕ) := EuclideanSpace ℝ (FibX p k u g)

instance (u g : ℕ) : DecidableEq (FibX p k u g) := Classical.decEq _

/-- the section subspace -/
def fibSec (u g : ℕ) (𝓛 : Finset (Line p k)) (e : Bool) : Submodule ℝ (FibE p k u g) where
  carrier := {x | (∀ ℓ κ, ∑ t : ZMod p, x (Sum.inl (ℓ, κ, t)) = 0) ∧
    (∀ ℓ ∉ 𝓛, ∀ κ t, x (Sum.inl (ℓ, κ, t)) = 0) ∧ (e = false → ∀ m, x (Sum.inr m) = 0)}
  add_mem' := by
    rintro x y ⟨hx1, hx2, hx3⟩ ⟨hy1, hy2, hy3⟩
    refine ⟨fun ℓ κ => ?_, fun ℓ hℓ κ t => ?_, fun he m => ?_⟩
    · simp [Finset.sum_add_distrib, hx1 ℓ κ, hy1 ℓ κ]
    · simp [hx2 ℓ hℓ κ t, hy2 ℓ hℓ κ t]
    · simp [hx3 he m, hy3 he m]
  zero_mem' := by
    refine ⟨fun ℓ κ => ?_, fun ℓ _ κ t => ?_, fun _ m => ?_⟩ <;> simp
  smul_mem' := by
    rintro c x ⟨hx1, hx2, hx3⟩
    refine ⟨fun ℓ κ => ?_, fun ℓ hℓ κ t => ?_, fun he m => ?_⟩
    · simp [← Finset.mul_sum, hx1 ℓ κ]
    · simp [hx2 ℓ hℓ κ t]
    · simp [hx3 he m]

/-- reference lattice: integer points with sum zero along `t` -/
def fibR (u g : ℕ) : Submodule ℤ (FibE p k u g) where
  carrier := {x | (∀ ℓ κ, ∑ t : ZMod p, x (Sum.inl (ℓ, κ, t)) = 0) ∧ (∀ y, ∃ m : ℤ, x y = m)}
  add_mem' := by
    rintro x y ⟨hx1, hx2⟩ ⟨hy1, hy2⟩
    refine ⟨fun ℓ κ => ?_, fun z => ?_⟩
    · simp [Finset.sum_add_distrib, hx1 ℓ κ, hy1 ℓ κ]
    · obtain ⟨a, ha⟩ := hx2 z; obtain ⟨b, hb⟩ := hy2 z
      exact ⟨a + b, by simp [ha, hb]⟩
  zero_mem' := by
    refine ⟨fun ℓ κ => by simp, fun z => ⟨0, by simp⟩⟩
  smul_mem' := by
    rintro c x ⟨hx1, hx2⟩
    refine ⟨fun ℓ κ => ?_, fun z => ?_⟩
    · simp [← Finset.mul_sum, hx1 ℓ κ]
    · obtain ⟨a, ha⟩ := hx2 z
      exact ⟨c * a, by simp [ha]⟩

/-- the scaled lattice, for a rational lattice `L` and a scaling `sc` -/
def fibLatG (u g : ℕ) (L : Submodule ℤ (FibE p k u g)) (sc : FibX p k u g → ℝ) :
    Submodule ℤ (FibE p k u g) :=
  L.map
    ((LinearMap.pi (fun y => (sc y) • LinearMap.proj y) :
        (FibX p k u g → ℝ) →ₗ[ℝ] (FibX p k u g → ℝ)).restrictScalars ℤ |>.comp
      (WithLp.linearEquiv 2 ℤ (FibX p k u g → ℝ)).toLinearMap |> fun f =>
        (WithLp.linearEquiv 2 ℤ (FibX p k u g → ℝ)).symm.toLinearMap.comp f)

/-- `2 log covol` of a section of the scaled lattice -/
def HfibG (u g : ℕ) (L : Submodule ℤ (FibE p k u g)) (sc : FibX p k u g → ℝ)
    (𝓛 : Finset (Line p k)) (e : Bool) : ℝ :=
  2 * Real.log (ZLattice.covolume (E := ↥(fibSec p k u g 𝓛 e))
    ((fibLatG p k u g L sc).comap ((fibSec p k u g 𝓛 e).subtype.restrictScalars ℤ))
    MeasureTheory.volume)

/-- translation by `a` on the fibre coordinates -/
def fibTransl (u g : ℕ) (a : Fin k → ZMod p) : FibX p k u g ≃ FibX p k u g where
  toFun
    | Sum.inl (ℓ, κ, t) => Sum.inl (ℓ, κ, t + lin ℓ a)
    | Sum.inr m => Sum.inr m
  invFun
    | Sum.inl (ℓ, κ, t) => Sum.inl (ℓ, κ, t - lin ℓ a)
    | Sum.inr m => Sum.inr m
  left_inv := by
    intro y; rcases y with ⟨ℓ, κ, t⟩ | m <;> simp
  right_inv := by
    intro y; rcases y with ⟨ℓ, κ, t⟩ | m <;> simp

end SPAux
end SpherePack
