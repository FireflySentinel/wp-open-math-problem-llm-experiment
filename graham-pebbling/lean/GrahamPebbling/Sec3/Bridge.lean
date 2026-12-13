module

public import Mathlib
public import GrahamPebbling.Sec3.Main
public import GrahamPebbling.FC

@[expose] public section

/-!
# Section 3 in the formal-conjectures vocabulary

IsReachable (formal-conjectures) is the same relation as Peb3.Reach, and under the
abstract hypotheses Hyp the pebbling number is 2^D, given the statement of
Sections 4-6 for the root s (hypothesis hS).
-/

namespace Peb3

set_option linter.unusedSectionVars false

open PebblingNumberConjecture

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

theorem isReachable_iff {A B : V → ℕ} : IsReachable G A B ↔ Reach G A B := by
  constructor
  · rintro ⟨p⟩
    induction p with
    | refl => exact Relation.ReflTransGen.refl
    | step p h ih => exact ih.tail h
  · intro h
    induction h with
    | refl => exact ⟨PebblePath.refl _⟩
    | tail _ h ih => obtain ⟨p⟩ := ih; exact ⟨PebblePath.step p h⟩

theorem solves_iff {A : V → ℕ} {t : V} :
    Solves G A t ↔ ∃ B, IsReachable G A B ∧ 1 ≤ B t := by
  constructor
  · rintro ⟨B, h, hB⟩; exact ⟨B, isReachable_iff.2 h, hB⟩
  · rintro ⟨B, h, hB⟩; exact ⟨B, isReachable_iff.1 h, hB⟩

variable {lev : V → ℕ} {x s hub : V} {D L : ℕ}

/-- pi(H) = 2^D, given the statement of Sections 4-6 for the root s. -/
theorem Hyp.pebblingNumber_eq (H : Hyp G lev x s hub D L)
    (hS : ∀ C : V → ℕ, ∑ v, C v = 2 ^ D →
      ∑ v ∈ Finset.univ.erase x, C v < 3 * Fintype.card V ^ 2 →
      (∀ v, v ≠ x → 0 < C v → lev v ≤ L - 2) → ∃ B, IsReachable G C B ∧ 1 ≤ B s) :
    PebblingNumber G = 2 ^ D := by
  have hS' : ∀ C : V → ℕ, ∑ v, C v = 2 ^ D →
      ∑ v ∈ Finset.univ.erase x, C v < 3 * Fintype.card V ^ 2 →
      (∀ v, v ≠ x → 0 < C v → lev v ≤ L - 2) → Solves G C s :=
    fun C h1 h2 h3 => solves_iff.2 (hS C h1 h2 h3)
  have hmem : 2 ^ D ∈ { n | ∀ D : PebbleDistribution V, NumberOfPebbles D = n →
      ∀ v, ∃ D', IsReachable G D D' ∧ 1 ≤ D' v } := by
    intro C hC t
    exact solves_iff.1 (H.solves_all hS' C hC t)
  unfold PebblingNumber
  apply le_antisymm (Nat.sInf_le hmem)
  apply le_csInf ⟨_, hmem⟩
  intro n hn
  by_contra hlt
  push Not at hlt
  have hnum : NumberOfPebbles (Pi.single x n : V → ℕ) = n := by
    simp [NumberOfPebbles]
  exact H.not_solves_lt n hlt (solves_iff.2 (hn (Pi.single x n) hnum s))

end Peb3
