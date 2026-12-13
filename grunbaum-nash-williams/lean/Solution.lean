module

public import GNW.Main

@[expose] public section

/-!
# Proof of the statement in `Challenge.lean`

The drawing is packaged as `GNW.TorusDrawing`; `GNW.torusDrawingBridge` turns it into the
combinatorial embedding `SimpleGraph.IsToroidal` (a rotation system of Euler characteristic
`≥ 0` on a preconnected supergraph), and `GNW.grunbaum_nash_williams` proves the combinatorial
statement; `GNW.grunbaum_nash_williams_top` combines the two.
-/

namespace GrunbaumNashWilliams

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
  classical
  have h4 : G.IsKVertexConnected 4 :=
    ⟨by exact_mod_cast h4card, fun S hS => h4conn S (by exact_mod_cast hS)⟩
  exact GNW.grunbaum_nash_williams_top G h4
    ⟨{ pos := pos, pos_injective := hpos, arc := arc, arc_symm := harc_symm,
       arc_injective := harc_inj, arc_avoid := harc_avoid, arc_disjoint := harc_disj }⟩

end GrunbaumNashWilliams
