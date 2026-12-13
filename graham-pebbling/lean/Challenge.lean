module

public import Mathlib.Combinatorics.SimpleGraph.Prod
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Graham's pebbling conjecture is false

A pebble distribution on a finite graph assigns a number of pebbles to each vertex. A pebbling
move removes two pebbles from a vertex and places one pebble on an adjacent vertex. The pebbling
number `π(G)` is the least `n` such that from every distribution of `n` pebbles, for every target
vertex `r`, some sequence of moves puts a pebble on `r`. Graham's conjecture (stated in F. R. K.
Chung, *Pebbling in hypercubes*, SIAM J. Discrete Math. 2 (1989), 467–472) asserts that
`π(G □ H) ≤ π(G) π(H)` for all connected finite graphs `G` and `H`, where `G □ H` is the Cartesian
product.

This file states that the conjecture is false, already with `G = K₂`.

The definitions below (`PebbleDistribution`, `NumberOfPebbles`, `IsPebblingMove`, `PebblePath`,
`ExistsPebblePath`, `IsReachable`, `PebblingNumber`) are copied verbatim from the Formal
Conjectures project (google-deepmind/formal-conjectures, file
`FormalConjectures/Wikipedia/PebblingNumberConjecture.lean`, Apache-2.0). There `PebblingNumber G`
is the infimum of the set of `n` such that every distribution with exactly `n` pebbles can reach
every vertex; `G □ H` is Mathlib's `SimpleGraph.boxProd`, and `K₂` is `(⊤ : SimpleGraph (Fin 2))`.

* `PebblingNumberConjecture.not_pebbling_number_conjecture`: the negation of the Formal
  Conjectures statement `pebbling_number_conjecture`.
* `PebblingNumberConjecture.exists_counterexample_K2`: there are a connected finite graph `H` and
  `D` with `π(K₂) = 2`, `π(H) = 2^D` and `π(K₂ □ H) > 2^(D+1) = π(K₂) π(H)`.
-/

@[expose] public section

variable {V : Type} {G : SimpleGraph V} [DecidableEq V]

namespace PebblingNumberConjecture

/--
A Pebble distribution is an assignment of zero or more pebbles to each of the vertices.
-/
def PebbleDistribution (V : Type) := V → ℕ

/--
The number of pebbles of a distribution is the total number summed over all vertices.
-/
def NumberOfPebbles [Fintype V] : (PebbleDistribution V) → ℕ := fun D => ∑ v, D v

/--
A pebbling move on a graph consists of choosing a vertex with at least two pebbles, removing
two pebbles from it, and adding one to an adjacent vertex (the second removed pebble is discarded
from play).
-/
def IsPebblingMove (G : SimpleGraph V) (A B : PebbleDistribution V) : Prop :=
    ∃ v w : V, (A v) ≥ 2 ∧ G.Adj v w ∧
    B = (fun u =>
      if u = w then A u + 1
      else if u = v then A u - 2
      else A u)

/--
A pebble path is a series of pebbling moves.
-/
inductive PebblePath {α : Type} (r : α → α → Prop) : α → α → Type
  | refl (a : α) : PebblePath r a a
  | step {a b c : α} (p : PebblePath r a b) (h : r b c) : PebblePath r a c

/--
Indicates whether there exists a sequence of pebbling moves transforming one pebble distribution
to another.
-/
def ExistsPebblePath {α : Type} (r : α → α → Prop) (a b : α) : Prop :=
  Nonempty (PebblePath r a b)

/--
A pebble distribution `B` is reachable from another pebble distribution `A`, if there exists a
sequence of pebbling moves transforming the first into the second.
-/
def IsReachable (G : SimpleGraph V) (A B : PebbleDistribution V) : Prop :=
  ExistsPebblePath (IsPebblingMove G) A B

/--
The pebbling number of a graph `G`, is the lowest natural number `n` that satisfies the
following condition: Given any target or 'root' vertex in the graph and any initial
pebbles distribution with `n` pebbles on the graph, another pebble distribution is reachable
in which the designated root vertex has one or more pebbles.
-/
noncomputable def PebblingNumber [Fintype V] (G : SimpleGraph V) : ℕ :=
  sInf { n | ∀ D, NumberOfPebbles D = n → ∀ v, ∃ D', IsReachable G D D' ∧ 1 ≤ D' v }

/-- **Graham's pebbling conjecture is false.** It is not true that
`π(G □ H) ≤ π(G) π(H)` for all connected finite graphs `G` and `H`. The statement under the
negation is the Formal Conjectures theorem `PebblingNumberConjecture.pebbling_number_conjecture`
(with its section variable `[DecidableEq V]` written as a binder). -/
theorem not_pebbling_number_conjecture :
    ¬ ∀ {V W : Type} [DecidableEq V] [Fintype V] [Fintype W] [DecidableEq W]
      (G : SimpleGraph V) (H : SimpleGraph W), G.Connected → H.Connected →
      PebblingNumber (G □ H) ≤ PebblingNumber G * PebblingNumber H := by
  sorry

/-- **A counterexample with `G = K₂`.** There are a connected finite graph `H` and a natural
number `D` such that `π(K₂) = 2`, `π(H) = 2^D`, and `π(K₂ □ H) > 2^(D+1)`, so that
`π(K₂ □ H) > π(K₂) π(H)`. -/
theorem exists_counterexample_K2 :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (H : SimpleGraph W) (D : ℕ), H.Connected ∧
      PebblingNumber (⊤ : SimpleGraph (Fin 2)) = 2 ∧ PebblingNumber H = 2 ^ D ∧
      2 ^ (D + 1) < PebblingNumber ((⊤ : SimpleGraph (Fin 2)) □ H) := by
  sorry

end PebblingNumberConjecture
