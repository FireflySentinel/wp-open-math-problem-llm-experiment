module

public import GameColor.Game
public import GameColor.Graph

@[expose] public section

/-!
# The position after Section 3 (Bob to move)

The centre has colour c0; the pairs B_i, i in I, are all coloured, |I| = q = 2s+1; every colour
other than c0 occurs on some pair of I; at most 4q+3 vertices are coloured.
-/

namespace GameColor

/-- The position reached by Bob's colour placement of Section 3, with Bob to move. -/
structure PostSetup {s M h n : ℕ} (F : Vtx s M h → Option (Fin n)) (c₀ : Fin n)
    (I : Finset (Fin M)) : Prop where
  hp : F .ctr = some c₀
  hI : I.card = 2 * s + 1
  hcol : ∀ i ∈ I, ∀ b, F (.pt i b) ≠ none
  hcov : ∀ c, c ≠ c₀ → ∃ i ∈ I, ∃ b, F (.pt i b) = some c
  hfew : (Finset.univ.filter (fun v => F v ≠ none)).card ≤ 4 * (2 * s + 1) + 3

end GameColor
