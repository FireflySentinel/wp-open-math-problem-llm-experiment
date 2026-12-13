# Open math problems: results obtained with an internal agent harness

Results on named open problems, obtained with an internal agent harness using OpenAI's GPT-6.3 Astra and Anthropic's Claude Opus 5.5 and Claude Fable 5.2.

## Grünbaum–Nash-Williams conjecture

Every 4-connected graph embedded in the torus has a Hamilton cycle. Conjectured independently by Grünbaum (1970) and Nash-Williams (1973); see [Wikipedia](https://en.wikipedia.org/wiki/Gr%C3%BCnbaum%E2%80%93Nash-Williams_conjecture).

- Paper: [grunbaum-nash-williams/paper/grunbaum-nash-williams.pdf](grunbaum-nash-williams/paper/grunbaum-nash-williams.pdf) (LaTeX source alongside), also on Zenodo, [doi:10.5281/zenodo.25141030](https://doi.org/10.5281/zenodo.25141030), and submitted to Hexagon as hexagon:2612.01537.

- Lean 4 formalization: [grunbaum-nash-williams/lean](grunbaum-nash-williams/lean) — every 4-connected graph embeddable on the torus is Hamiltonian; no `sorry`, axioms propext, Classical.choice, Quot.sound.

## Graham's pebbling conjecture

Graham's conjecture (recorded by Chung, 1989) asserts that π(G□H) ≤ π(G)π(H) for all connected graphs G and H, where π is the pebbling number. We give a counterexample with G = K₂: a connected graph H and an integer D with π(H) = 2^D and π(K₂□H) > 2^(D+1).

- Paper: [graham-pebbling/paper/graham_pebbling_counterexample.pdf](graham-pebbling/paper/graham_pebbling_counterexample.pdf) (LaTeX source alongside).
- Zenodo: [doi:10.5281/zenodo.25141604](https://doi.org/10.5281/zenodo.25141604)
- Lean 4 formalization: [graham-pebbling/lean](graham-pebbling/lean) — the negation of the Formal Conjectures statement `PebblingNumberConjecture.pebbling_number_conjecture` and the counterexample with G = K₂; no `sorry`, axioms propext, Classical.choice, Quot.sound.

## Scholz conjecture

Scholz conjectured in 1937 that the shortest addition chain length satisfies ℓ(2ⁿ−1) ≤ n−1+ℓ(n) for every positive integer n. We give a counterexample: an integer n whose binary expansion records the point–line incidences of a finite projective plane, with integers c and K such that ℓ(n) ≤ c+K and ℓ(2ⁿ−1) > n−1+c+K.

- Paper: [scholz-conjecture/paper/scholz-counterexample.pdf](scholz-conjecture/paper/scholz-counterexample.pdf) (LaTeX source alongside).
- Zenodo: [doi:10.5281/zenodo.25144490](https://doi.org/10.5281/zenodo.25144490)
