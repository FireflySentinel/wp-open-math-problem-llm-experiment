module

public import GameColor.Statement
public import GameColor.Sec2
public import GameColor.Bob102

/-!
# Proofs of the statements in `Challenge.lean`

Both statements follow from the explicit finite simple graph `GameColor.G₀ = GameColor.graph 50 100000 1000`
constructed in `GameColor/Graph.lean`: `GameColor.alice_wins_101` (`GameColor/Sec2.lean`) proves
that Alice wins with 101 colours, and `GameColor.bob_wins_102` (`GameColor/Bob102.lean`) proves
that Bob wins with 102 colours. The game definitions (`Player`, `Legal`, `AliceWins`, `BobWins`,
`empty`, `AliceWinsGame`, `BobWinsGame`) in `GameColor/Game.lean` and `MonotoneInColours` in
`GameColor/Statement.lean` have the same text as in `Challenge.lean`.
-/

@[expose] public section

namespace GameColor

theorem not_monotoneInColours : ¬ MonotoneInColours :=
  not_monotone_of alice_wins_101 bob_wins_102

theorem counterexample :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : SimpleGraph V),
      AliceWinsGame G 101 ∧ BobWinsGame G 102 ∧ ¬ AliceWinsGame G 102 :=
  counterexample_of alice_wins_101 bob_wins_102

end GameColor
