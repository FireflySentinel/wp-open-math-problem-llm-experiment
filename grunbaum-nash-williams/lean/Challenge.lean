module

public import Mathlib

@[expose] public section

/-!
# Every finite 4-connected graph that can be drawn on the torus has a Hamilton cycle

This is the toroidal case of the Grünbaum–Nash-Williams conjecture.

Conventions. A finite simple graph `G` on a finite vertex type `V` is *4-connected* if it has more
than 4 vertices and stays connected after deleting any set of fewer than 4 vertices. A
*crossing-free drawing of `G` on the torus* `ℝ²/ℤ² = UnitAddTorus (Fin 2)` places the vertices at
distinct points and draws every edge as a simple arc (an injective path) between the positions of
its ends, such that the interior of an arc meets no vertex and the interiors of the arcs of
distinct edges are disjoint. Arcs are given for darts (oriented edges); the arc of the reversed
dart is the reversed path. A Hamilton cycle is Mathlib's `SimpleGraph.IsHamiltonian`.

* `GrunbaumNashWilliams.toroidal_four_connected_hamiltonian`: every finite 4-connected simple
  graph with a crossing-free drawing on the torus has a Hamilton cycle.
-/

namespace GrunbaumNashWilliams

/-- **Toroidal Grünbaum–Nash-Williams.** A finite 4-connected simple graph `G` that can be drawn
without crossings on the torus `ℝ²/ℤ²` is Hamiltonian. The drawing places the vertices at the
distinct points `pos v` and draws the edge of each dart `d` as a simple arc `arc d` from
`pos d.fst` to `pos d.snd`; reversed darts have reversed arcs, arc interiors avoid all vertices,
and the interiors of arcs of distinct edges are disjoint. -/
theorem toroidal_four_connected_hamiltonian {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V)
    (h4card : (4 : ℕ∞) < ENat.card V)
    (h4conn : ∀ S : Set V, S.encard < 4 → (G.induce Sᶜ).Connected)
    (pos : V → UnitAddTorus (Fin 2)) (hpos : Function.Injective pos)
    (arc : ∀ d : G.Dart, Path (pos d.fst) (pos d.snd))
    (harc_symm : ∀ d : G.Dart, arc d.symm = (arc d).symm)
    (harc_inj : ∀ d : G.Dart, Function.Injective (arc d))
    (harc_avoid : ∀ (d : G.Dart) (t : unitInterval), 0 < t → t < 1 → ∀ v, arc d t ≠ pos v)
    (harc_disj : ∀ (d e : G.Dart), d.edge ≠ e.edge → ∀ s t : unitInterval, 0 < s → s < 1 →
      arc d s ≠ arc e t) :
    G.IsHamiltonian := by
  sorry

end GrunbaumNashWilliams
