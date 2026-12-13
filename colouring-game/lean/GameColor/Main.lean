module

public import GameColor.Statement
public import GameColor.Sec2
public import GameColor.Bob102

@[expose] public section

/-!
# Main theorem

Zhu (1999), Question 1 asks whether Alice having a winning strategy for the vertex colouring game
on a graph `G` with `k` colours implies that she has one with `k + 1` colours. The answer is no:
on the finite simple graph `G₀ = graph 50 100000 1000` (Section 1), with the game starting from the
uncoloured graph and Alice moving first, Alice wins with 101 colours (Section 2) and Bob wins with
102 colours (Sections 3–5).
-/

namespace GameColor

/-- Alice wins on `G₀` with 101 colours. -/
theorem main_alice : AliceWinsGame G₀ 101 := alice_wins_101

/-- Bob wins on `G₀` with 102 colours. -/
theorem main_bob : BobWinsGame G₀ 102 := bob_wins_102

/-- The counterexample. -/
theorem counterexample :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : SimpleGraph V),
      AliceWinsGame G 101 ∧ BobWinsGame G 102 ∧ ¬ AliceWinsGame G 102 :=
  counterexample_of main_alice main_bob

/-- Zhu's Question 1 has a negative answer. -/
theorem not_monotoneInColours : ¬ MonotoneInColours :=
  not_monotone_of main_alice main_bob

end GameColor
