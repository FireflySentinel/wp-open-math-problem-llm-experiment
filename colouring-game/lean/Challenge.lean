module

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Logic.Function.Basic

/-!
# The graph colouring game is not monotone in the number of colours

In the graph colouring game on a finite simple graph `G` with `k` colours (represented by `Fin k`),
Alice and Bob alternately colour an uncoloured vertex with a colour not yet used on any of its
neighbours; Alice moves first. The game ends when the player to move has no legal move: Alice wins
if all vertices are coloured, and Bob wins if some uncoloured vertex remains.

Zhu (*The game coloring number of planar graphs*, J. Combin. Theory Ser. B 75 (1999), 245–258,
Question 1) asked whether Alice, if she has a winning strategy on `G` with `k` colours, also has a
winning strategy on `G` with `k + 1` colours.

This file states that the answer is negative: there is a finite simple graph on which Alice wins
with 101 colours and Bob wins with 102 colours.

* `GameColor.not_monotoneInColours`: monotonicity in the number of colours fails.
* `GameColor.counterexample`: there exists a finite simple graph `G` on which Alice wins with 101
  colours and Bob wins (and Alice does not win) with 102 colours.
-/

@[expose] public section

namespace GameColor

/-- The two players. -/
inductive Player
  | alice
  | bob
  deriving DecidableEq

section Game

variable {V : Type*} [DecidableEq V] (G : SimpleGraph V) (n : ℕ)

/-- In position `f`, colouring `v` with `c` is a legal move. -/
def Legal (f : V → Option (Fin n)) (v : V) (c : Fin n) : Prop :=
  f v = none ∧ ∀ w, G.Adj v w → f w ≠ some c

/-- Alice has a winning strategy from position `f`, player `t` to move. -/
inductive AliceWins : Player → (V → Option (Fin n)) → Prop
  /-- every vertex is coloured: the game is over and Alice has won -/
  | done {t : Player} {f : V → Option (Fin n)} :
      (∀ v, f v ≠ none) → AliceWins t f
  /-- Alice to move: she has a move after which she wins -/
  | alice {f : V → Option (Fin n)} (v : V) (c : Fin n) :
      Legal G n f v c → AliceWins .bob (Function.update f v (some c)) → AliceWins .alice f
  /-- Bob to move: he has a legal move, and after each of them Alice wins -/
  | bob {f : V → Option (Fin n)} :
      (∃ v c, Legal G n f v c) →
      (∀ v c, Legal G n f v c → AliceWins .alice (Function.update f v (some c))) →
      AliceWins .bob f

/-- Bob has a winning strategy from position `f`, player `t` to move. -/
inductive BobWins : Player → (V → Option (Fin n)) → Prop
  /-- some vertex is uncoloured and nobody can move: the game is over and Bob has won -/
  | stuck {t : Player} {f : V → Option (Fin n)} :
      (∃ v, f v = none) → (∀ v c, ¬ Legal G n f v c) → BobWins t f
  /-- Bob to move: he has a move after which he wins -/
  | bob {f : V → Option (Fin n)} (v : V) (c : Fin n) :
      Legal G n f v c → BobWins .alice (Function.update f v (some c)) → BobWins .bob f
  /-- Alice to move: she has a legal move, and after each of them Bob wins -/
  | alice {f : V → Option (Fin n)} :
      (∃ v c, Legal G n f v c) →
      (∀ v c, Legal G n f v c → BobWins .bob (Function.update f v (some c))) →
      BobWins .alice f

/-- The empty position. -/
def empty : V → Option (Fin n) := fun _ => none

/-- With `n` colours, starting from the uncoloured graph with Alice to move, Alice wins. -/
def AliceWinsGame : Prop := AliceWins G n .alice (empty n)

/-- With `n` colours, starting from the uncoloured graph with Alice to move, Bob wins. -/
def BobWinsGame : Prop := BobWins G n .alice (empty n)

end Game

/-- The monotonicity asked about in Zhu's Question 1. -/
def MonotoneInColours : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) (k : ℕ),
    AliceWinsGame G k → AliceWinsGame G (k + 1)

/-- **Zhu's Question 1 has a negative answer.** Having a winning strategy for Alice in the vertex
colouring game with `k` colours does not imply having one with `k + 1` colours. -/
theorem not_monotoneInColours : ¬ MonotoneInColours := by
  sorry

/-- **Counterexample to monotonicity.** There is a finite simple graph `G` on which Alice wins the
colouring game with 101 colours, while Bob wins (and Alice does not win) with 102 colours. -/
theorem counterexample :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : SimpleGraph V),
      AliceWinsGame G 101 ∧ BobWinsGame G 102 ∧ ¬ AliceWinsGame G 102 := by
  sorry

end GameColor
