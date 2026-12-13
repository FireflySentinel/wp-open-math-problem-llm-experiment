module

public import GameColor.Game
public import GameColor.Graph

@[expose] public section

/-!
# The statement

Zhu (1999), Question 1: if Alice has a winning strategy for the vertex colouring game on `G`
with `k` colours, does she also have one with `k + 1` colours?

`graph 50 100000 1000` is a finite simple graph on which Alice wins with 101 colours and Bob
wins with 102 colours, so the answer is no. This file derives the negative answer from the two
outcomes; `GameColor.Main` plugs in their proofs.
-/

namespace GameColor

/-- The monotonicity asked about in Zhu's Question 1. -/
def MonotoneInColours : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) (k : ℕ),
    AliceWinsGame G k → AliceWinsGame G (k + 1)

/-- The graph of the counterexample. -/
abbrev G₀ : SimpleGraph (Vtx 50 100000 1000) := graph 50 100000 1000

theorem not_monotone_of (hA : AliceWinsGame G₀ 101) (hB : BobWinsGame G₀ 102) :
    ¬ MonotoneInColours := by
  intro H
  exact hB.not_aliceWinsGame (H (Vtx 50 100000 1000) G₀ 101 hA)

theorem counterexample_of (hA : AliceWinsGame G₀ 101) (hB : BobWinsGame G₀ 102) :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : SimpleGraph V),
      AliceWinsGame G 101 ∧ BobWinsGame G 102 ∧ ¬ AliceWinsGame G 102 :=
  ⟨Vtx 50 100000 1000, inferInstance, inferInstance, G₀, hA, hB, hB.not_aliceWinsGame⟩

end GameColor
