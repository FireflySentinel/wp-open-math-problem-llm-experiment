# Open math problems

[![Lean](https://github.com/FireflySentinel/wp-open-math-problem-llm-experiment/actions/workflows/lean.yml/badge.svg)](https://github.com/FireflySentinel/wp-open-math-problem-llm-experiment/actions/workflows/lean.yml)

Each folder has the paper (PDF and LaTeX source) and, where linked, a Lean 4 formalization with no `sorry` (axioms: propext, Classical.choice, Quot.sound).

| Problem | Result | Files |
|---|---|---|
| Scholz conjecture | False: some n has ℓ(2ⁿ−1) > n−1+ℓ(n) | [paper](scholz-conjecture/paper/scholz-counterexample.pdf) · [Zenodo](https://doi.org/10.5281/zenodo.25153604) · [Lean](scholz-conjecture/lean) |
| Černý conjecture | Reset words of length ≤ (1/8−δ)n³ for all large n | [paper](cerny-conjecture/paper/cerny-below-one-eighth.pdf) · [Zenodo](https://doi.org/10.5281/zenodo.25217464) · [Lean](cerny-conjecture/lean) |
| Lattice sphere packing | Density ≥ 2⁻ᵈ·d³·exp(−C(log d)^(2/3)(log log d)^(1/3)), C = 3(169π/336)^(1/3) | [paper](lattice-sphere-packing/paper/lattice-packing-d3-explicit.pdf) · [Zenodo](https://doi.org/10.5281/zenodo.25217486) · [Lean](lattice-sphere-packing/lean) |
| 1/3–2/3 conjecture | Balance constant of finite posets > 6141/20000 | [paper](one-third-two-thirds-conjecture/paper/balance-constant-6141-20000.pdf) · [Zenodo](https://doi.org/10.5281/zenodo.25217456) · [Lean](one-third-two-thirds-conjecture/lean)¹ |
| Graham's pebbling conjecture | False: π(K₂□H) > π(K₂)π(H) for some H | [paper](graham-pebbling/paper/graham_pebbling_counterexample.pdf) · [Zenodo](https://doi.org/10.5281/zenodo.25153601) · [Lean](graham-pebbling/lean) |
| Grünbaum–Nash-Williams conjecture | True: every 4-connected toroidal graph is Hamiltonian | [paper](grunbaum-nash-williams/paper/grunbaum-nash-williams.pdf) · [Zenodo](https://doi.org/10.5281/zenodo.25153575) · [Lean](grunbaum-nash-williams/lean) |
| Collatz m-cycles | Every nontrivial cycle has at least 170 local minima | [paper](collatz-m-cycles/paper/collatz_m170.pdf) · [Zenodo](https://doi.org/10.5281/zenodo.25217463) |
| Leinster groups | There are infinitely many | [paper](leinster-groups/paper/leinster.pdf) · [Zenodo](https://doi.org/10.5281/zenodo.25217413) |
| Toffoli–Margolus conjecture | False: a 3D reversible cellular automaton that is not locally reversible | [paper](reversible-cellular-automata/paper/revca.pdf) · [Zenodo](https://doi.org/10.5281/zenodo.25217465) · [Lean](reversible-cellular-automata/lean) |
| Periodicity of octal games | False: a finite octal game with unbounded nim-sequence | [paper](octal-games/paper/octal_nonperiodic.pdf) · [Zenodo](https://doi.org/10.5281/zenodo.25217462) · [Lean](octal-games/lean) |
| Lander's conjecture | False: a Hadamard difference set in C₉ × C₈³ × C₂⁵ | [paper](lander-conjecture/paper/lander_counterexample.pdf) · [Zenodo](https://doi.org/10.5281/zenodo.25217082) · [Lean](lander-conjecture/lean) |
| Universal C-free graphs | Existence is Π¹₁-complete, hence undecidable | [paper](cfree-universality/paper/cfree-universal.pdf) · [Zenodo](https://doi.org/10.5281/zenodo.25185070) · [Lean](cfree-universality/lean) |
| Jacobson's conjecture | False: a counterexample in characteristic 5 | [paper](jacobson-conjecture/paper/jacobson-counterexample.pdf) · [Zenodo](https://doi.org/10.5281/zenodo.25165511) |
| Zhu's colouring game | Not monotone: Alice wins with 101 colours, Bob with 102 | [paper](colouring-game/paper/colouring-game-monotonicity.pdf) · [Zenodo](https://doi.org/10.5281/zenodo.25153843) · [Lean](colouring-game/lean) |

¹ The Lean proof takes the Kahn–Saks inequality and six results of Bai and Chan as hypotheses (`OneThird.Inputs`).
