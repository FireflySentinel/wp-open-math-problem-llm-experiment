# Wikipedia Open Math Problem LLM Experiment

[![Lean](https://github.com/FireflySentinel/wp-open-math-problem-llm-experiment/actions/workflows/lean.yml/badge.svg)](https://github.com/FireflySentinel/wp-open-math-problem-llm-experiment/actions/workflows/lean.yml)

Each folder has the paper (PDF and LaTeX source) and, where linked, a Lean 4 formalization with no `sorry` (axioms: propext, Classical.choice, Quot.sound).

| Problem | Result | Files |
|---|---|---|
| Scholz conjecture | False: some n has ℓ(2ⁿ−1) > n−1+ℓ(n) | [paper](scholz-conjecture/paper/scholz-counterexample.pdf) · [Lean](scholz-conjecture/lean) |
| Černý conjecture | Reset words of length ≤ (1/8−δ)n³ for all large n | [paper](cerny-conjecture/paper/cerny-below-one-eighth.pdf) · [Lean](cerny-conjecture/lean) |
| Lattice sphere packing | Density ≥ 2⁻ᵈ·d³·exp(−C(log d)^(2/3)(log log d)^(1/3)), C = 3(169π/336)^(1/3) | [paper](lattice-sphere-packing/paper/lattice-packing-d3-explicit.pdf) · [Lean](lattice-sphere-packing/lean) |
| Graham's pebbling conjecture | False: π(K₂□H) > π(K₂)π(H) for some H | [paper](graham-pebbling/paper/graham_pebbling_counterexample.pdf) · [Lean](graham-pebbling/lean) |
| Grünbaum–Nash-Williams conjecture | True: every 4-connected toroidal graph is Hamiltonian | [paper](grunbaum-nash-williams/paper/grunbaum-nash-williams.pdf) · [Lean](grunbaum-nash-williams/lean) |
| Leinster groups | There are infinitely many | [paper](leinster-groups/paper/leinster.pdf) |
| Toffoli–Margolus conjecture | False: a 3D reversible cellular automaton that is not locally reversible | [paper](reversible-cellular-automata/paper/revca.pdf) · [Lean](reversible-cellular-automata/lean) |
| Periodicity of octal games | False: a finite octal game with unbounded nim-sequence | [paper](octal-games/paper/octal_nonperiodic.pdf) · [Lean](octal-games/lean) |
| Lander's conjecture | False: a Hadamard difference set in C₉ × C₈³ × C₂⁵ | [paper](lander-conjecture/paper/lander_counterexample.pdf) · [Lean](lander-conjecture/lean) |
| Universal C-free graphs | Existence is Π¹₁-complete, hence undecidable | [paper](cfree-universality/paper/cfree-universal.pdf) · [Lean](cfree-universality/lean) |
| Shelah's conjecture on the local Hanf number below the continuum | Independent of ZFC even when $\aleph_{\omega_1} < 2^{\aleph_0}$ | [paper](shelah-hanf-number/paper/shelah.pdf) |

