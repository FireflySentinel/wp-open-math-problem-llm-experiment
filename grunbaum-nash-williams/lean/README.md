# Four-connected toroidal graphs are Hamiltonian

Lean 4 formalization of the Grünbaum–Nash-Williams conjecture: every finite 4-connected graph that can be drawn without crossings on the torus has a Hamilton cycle.

## The result

Tutte proved in 1956 that every 4-connected planar graph has a Hamilton cycle. Grünbaum (1970) and Nash-Williams (1973) independently conjectured that the same holds for 4-connected graphs embedded in the torus. Thomas and Yu proved it in 1997 for 5-connected toroidal graphs. This repository proves the conjecture.

The paper is [hexagon:2612.01537](https://hexagonmath.org/2612.01537) (Qiyuan (Alex) Gu, *Four-connected toroidal graphs are Hamiltonian: a proof of the Grünbaum–Nash-Williams conjecture*). The paper is also available on Zenodo at [10.5281/zenodo.25141029](https://doi.org/10.5281/zenodo.25141029).

## Statement

[`Challenge.lean`](Challenge.lean) states the theorem using Mathlib only.

| Declaration | Statement |
|---|---|
| `GrunbaumNashWilliams.toroidal_four_connected_hamiltonian` | a finite simple graph with more than four vertices that stays connected after deleting any set of fewer than four vertices, and that has a crossing-free drawing on the torus ℝ²/ℤ², is Hamiltonian |

A drawing places the vertices at distinct points of `UnitAddTorus (Fin 2)` and draws every edge as an injective path between the positions of its ends; the interior of a path meets no vertex, and the interiors of the paths of distinct edges are disjoint. Graphs that can be drawn in the plane can also be drawn on the torus and are covered by the theorem.

[`Solution.lean`](Solution.lean) proves the statement from the development in [`GNW/`](GNW). [`comparator.json`](comparator.json) lists it for [Comparator](https://github.com/leanprover/comparator) with the axioms `propext`, `Quot.sound` and `Classical.choice`.

## Proof outline

The proof starts from Schrijver's description of the homotopy classes of families of disjoint cycles in a graph on the torus by an integer polygon. It cuts the torus along two curves through vertices of the graph, covers the resulting disc by disjoint paths with a prescribed pattern of ends on the boundary, and merges the cycles obtained in this way into a single cycle by changing the pattern on a block of consecutive paths.

| Step | Lean source |
|---|---|
| Combinatorial maps, rotation systems, Euler characteristic, cutting along curves; the combinatorial statement | `GNW/Embedding*.lean`, `GNW/Statement.lean`, `GNW/Main.lean` |
| From a drawing on ℝ²/ℤ² to a rotation system of nonnegative Euler characteristic | `GNW/EmbeddingBridge*.lean` |
| Tutte's theorem and the planar results on Tutte paths and Tutte subgraphs (Thomassen, Ozeki, Thomas–Yu) | `GNW/Planar*.lean` |
| Tutte linkages in a disc | `GNW/Disc*.lean` |
| Families of disjoint cycles on the torus (Schrijver), shortest curves, strips and the cut cylinder | `GNW/TorusHomology*.lean`, `GNW/TorusLattice.lean`, `GNW/TorusFamily*.lean`, `GNW/TorusTight*.lean`, `GNW/TorusStrip*.lean`, `GNW/TorusCyl*.lean` |
| Merging all cycles by one change of pattern | `GNW/TorusFold*.lean` |
| Short arcs and two rewirings | `GNW/TorusFive*.lean` |
| Both multiplicities equal to the length of the shortest curve | `GNW/TorusSix*.lean` |
| Case analysis | `GNW/TorusMain.lean` |

## Building

```
lake exe cache get
lake build
```

## AI use

The result and the Lean development were obtained with an internal agent harness using GPT-6.3 Astra, Claude Opus 5.5 and Claude Fable 5.2.
