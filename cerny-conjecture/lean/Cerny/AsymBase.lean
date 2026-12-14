import Cerny.Sec21
import Cerny.FirstHalf
import Cerny.Calc18
import Cerny.Spectral

/-!
# The asymptotic framework: sequences of automata along an ultrafilter
-/

open Filter Topology Finset

namespace Cerny

universe u

/-- A sequence of strongly connected synchronizing automata. -/
structure AutSeq where
  Q : ℕ → Type
  fin : ∀ k, Fintype (Q k)
  deq : ∀ k, DecidableEq (Q k)
  α : ℕ → Type u
  δ : ∀ k, Q k → α k → Q k
  sc : ∀ k, StronglyConnected (δ k)
  sync : ∀ k, Synchronizing (δ k)

attribute [instance] AutSeq.fin AutSeq.deq

namespace AutSeq

variable (A : AutSeq.{u})

/-- Number of states. -/
def n (k : ℕ) : ℕ := Fintype.card (A.Q k)

@[simp] lemma n_def (k : ℕ) : A.n k = Fintype.card (A.Q k) := rfl

end AutSeq

/-- "x = o(w)" along a filter. -/
def IsSmall (𝓕 : Filter ℕ) (x w : ℕ → ℝ) : Prop := ∀ ε > 0, ∀ᶠ k in 𝓕, x k ≤ ε * w k

section Basic

variable {𝓕 : Ultrafilter ℕ}

/-- Bounded real sequences converge along an ultrafilter. -/
lemma exists_ulim (x : ℕ → ℝ) (a b : ℝ) (h : ∀ᶠ k in (𝓕 : Filter ℕ), x k ∈ Set.Icc a b) :
    ∃ L ∈ Set.Icc a b, Tendsto x (𝓕 : Filter ℕ) (𝓝 L) := by
  have hc : IsCompact (Set.Icc a b) := isCompact_Icc
  obtain ⟨L, hL, hle⟩ := hc.ultrafilter_le_nhds (𝓕.map x) (by
    rw [le_principal_iff, Ultrafilter.coe_map, Filter.mem_map]; exact h)
  exact ⟨L, hL, hle⟩

lemma IsSmall.add {x y w : ℕ → ℝ} (hx : IsSmall 𝓕 x w) (hy : IsSmall 𝓕 y w) :
    IsSmall 𝓕 (x + y) w := by
  intro ε hε
  filter_upwards [hx (ε / 2) (by positivity), hy (ε / 2) (by positivity)] with k h1 h2
  simp only [Pi.add_apply]; linarith


end Basic

end Cerny
