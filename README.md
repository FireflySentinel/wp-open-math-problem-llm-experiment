# Open math problems: results obtained with an internal agent harness

[![Lean](https://github.com/FireflySentinel/wp-open-math-problem-llm-experiment/actions/workflows/lean.yml/badge.svg)](https://github.com/FireflySentinel/wp-open-math-problem-llm-experiment/actions/workflows/lean.yml)

Results on named open problems, obtained with an internal agent harness using OpenAI's GPT-6.3 Astra and Anthropic's Claude Opus 5.5 and Claude Fable 5.2.

## Scholz conjecture

Scholz conjectured in 1937 that the shortest addition chain length satisfies ℓ(2ⁿ−1) ≤ n−1+ℓ(n) for every positive integer n. We give a counterexample: an integer n whose binary expansion records the point–line incidences of a finite projective plane, with integers c and K such that ℓ(n) ≤ c+K and ℓ(2ⁿ−1) > n−1+c+K.

- Paper: [scholz-conjecture/paper/scholz-counterexample.pdf](scholz-conjecture/paper/scholz-counterexample.pdf) (LaTeX source alongside).
- Zenodo: [doi:10.5281/zenodo.25153604](https://doi.org/10.5281/zenodo.25153604)
- Lean 4 formalization: [scholz-conjecture/lean](scholz-conjecture/lean) — there is a positive integer n with ℓ(2ⁿ − 1) > n − 1 + ℓ(n), so the Scholz conjecture is false; no `sorry`, axioms propext, Classical.choice, Quot.sound.

## Diagonal Ramsey numbers

The diagonal Ramsey number R(k,k) is the least n such that every red/blue colouring of the edges of the complete graph Kₙ contains a monochromatic Kₖ; see [Wikipedia](https://en.wikipedia.org/wiki/Ramsey%27s_theorem). Spencer (1975) applied the Lovász local lemma to obtain R(k,k) ≥ (1+o(1))·(√2/e)·k·2^(k/2), and his argument gives R(k,k) > (√2/e)·2^(k/2)·(k − (3/2) ln k + O(1)). We prove that for every fixed ε > 0 and all sufficiently large k, R(k,k) > (√2/e)·2^(k/2)·(k + ½ ln k + ½ ln(2π) − 3 − ε); in particular R(k,k) − (√2/e)·k·2^(k/2) → ∞. The proof adapts the random recolouring method of Kozik and Shabanov to the hypergraph of k-cliques, which is far from simple.

- Paper: [diagonal-ramsey/paper/diagonal_ramsey_lower_bound.pdf](diagonal-ramsey/paper/diagonal_ramsey_lower_bound.pdf) (LaTeX source alongside).
- Zenodo: [doi:10.5281/zenodo.25196117](https://doi.org/10.5281/zenodo.25196117)

## Reset thresholds of synchronizing automata

An automaton is synchronizing if some word, called a reset word, sends every state to one and the same state. The Černý conjecture (1964) asserts that every synchronizing automaton with n states has a reset word of length at most (n−1)²; see [Wikipedia](https://en.wikipedia.org/wiki/Synchronizing_word). The best previous general upper bounds were cubic: Frankl (1982) and Pin (1983) proved (n³−n)/6, and the leading constant was later lowered to about 0.1664 by Szykuła (2018) and to about 0.1654 by Shitov (2019). We prove that there is an absolute constant δ > 0 such that, for all sufficiently large n, every synchronizing automaton with n states over any finite alphabet has a reset word of length at most (1/8−δ)n³. The proof studies the return maps p ↦ puv on the image R of a short word v of linear defect, and combines Hajnal's inequality for intersections of maximum cliques with a rank count for a family of linear functionals.

- Paper: [cerny-conjecture/paper/cerny-below-one-eighth.pdf](cerny-conjecture/paper/cerny-below-one-eighth.pdf) (LaTeX source alongside).
- Zenodo: [doi:10.5281/zenodo.25196201](https://doi.org/10.5281/zenodo.25196201)
- Lean 4 formalization: [cerny-conjecture/lean](cerny-conjecture/lean) — there is ρ < 1/8 such that, for all sufficiently large n, every synchronizing automaton with n states over any alphabet has a reset word of length at most ρn³ (`Cerny.cerny_main`, with the strongly connected case `Cerny.cerny_sc`); for the largest reset threshold R_n of an n-state synchronizing automaton, R_n ≤ (1/8−δ)n³ for all large n and limsup R_n/n³ < 1/8 (`Cerny.Rmax_bound`, `Cerny.limsup_Rmax_lt`); no `sorry`, axioms propext, Classical.choice, Quot.sound.

## Lattice sphere packings

A sphere packing in ℝᵈ is a family of equal balls with disjoint interiors; let Δ_d be the largest density of a sphere packing in ℝᵈ and Δ_d^L the largest density of a lattice packing, in which the centres form a lattice; see [Wikipedia](https://en.wikipedia.org/wiki/Sphere_packing). Klartag (2026) proved Δ_d^L ≥ c·d²·2^(−d) by deforming a lattice-free ball into a larger lattice-free ellipsoid through a stochastic process, and Gargava, Gröbner and Simkin (2026) improved this to Δ_d^L ≥ c·d²·log log d·2^(−d) by running the evolving ellipsoid in the space of quadratic forms invariant under a cyclic symmetry of glued cyclotomic lattices; this was the best known lower bound for Δ_d^L and for Δ_d. We prove that there is an absolute constant c > 0 such that Δ_d ≥ Δ_d^L ≥ c·d²·(log log d)²·2^(−d) for all sufficiently large d. The lattices carry an action of the product of the groups 𝔽_p² over the primes p up to about log d/(log log d)², and at each prime the trivial coordinates are glued to the nontrivial ones through a quotient of consecutive powers of the augmentation ideal of 𝔽_p[𝔽_p²]. The multiplicity of each isotypic component grows with the number of primes acting trivially on it, the successive layers contribute to the dimension of the space of invariant quadratic forms in proportion to the coefficients of 2(1 − √(1 − t)), whose sum is 2, and as a result each prime contributes a factor 1 + (2 + o(1))/p to the density.

- Paper: [lattice-sphere-packing/paper/lattice-packing-loglog-squared.pdf](lattice-sphere-packing/paper/lattice-packing-loglog-squared.pdf) (LaTeX source alongside).
- Zenodo: [doi:10.5281/zenodo.25202660](https://doi.org/10.5281/zenodo.25202660)

## The 1/3–2/3 conjecture

Let P be a finite poset that is not a chain and let f be a uniformly random linear extension of P. The 1/3–2/3 conjecture of Kislitsyn (1968) and Fredman (1976) asserts that P has two elements x, y with 1/3 ≤ Pr[f(x) < f(y)] ≤ 2/3; see [Wikipedia](https://en.wikipedia.org/wiki/1/3%E2%80%932/3_conjecture). Kahn and Saks (1984) proved this with the interval [3/11, 8/11], and Brightwell, Felsner and Trotter (1995) with [(5−√5)/10, (5+√5)/10], where (5−√5)/10 ≈ 0.2764 is attained by an infinite poset; Aires, Chan, Pak and Panova (2026) improved this for finite posets by an unspecified ε > 0. We prove that every finite poset that is not a chain has two incomparable elements x, y with 0.30001 < Pr[f(x) < f(y)] < 0.69999, that is, its balance constant exceeds 0.30001. The proof bounds the gaps between expected ranks, shows that the expected rank of every element differs from its position in the expected-rank order by less than 0.94, and then analyses the first few elements of a random linear extension, using that different initial segments can leave the same remaining poset.

- Paper: [one-third-two-thirds-conjecture/paper/balance-constant-030001.pdf](one-third-two-thirds-conjecture/paper/balance-constant-030001.pdf) (LaTeX source alongside).
- Zenodo: [doi:10.5281/zenodo.25201745](https://doi.org/10.5281/zenodo.25201745)

## Kissing numbers in dimensions 11, 12, 18, 19, 23, 34, 35, 42 and 128

The kissing number Kₙ is the largest number of non-overlapping unit spheres in ℝⁿ that touch a common unit sphere; see [Wikipedia](https://en.wikipedia.org/wiki/Kissing_number). We prove the upper bounds K₁₁ ≤ 865, K₁₂ ≤ 1347, K₁₈ ≤ 16368, K₁₉ ≤ 24366, K₂₃ ≤ 122084 and K₄₂ ≤ 106531936, and the lower bounds K₃₄ ≥ 401628, K₃₅ ≥ 446844 and K₁₂₈ ≥ 9038737368832. The previous bounds were 866 and 1352 (Kremer's four-point certificates, 2026), 16369, 24368, 122092 and 106919591 (Kremer, 2026, from the three-point bound of Bachoc and Vallentin, as listed in [Cohn's table of kissing numbers](https://cohn.mit.edu/kissing-numbers/)), 391018 and 415388 (Carder, 2026), and 8863556495104 (Edel, Rains and Sloane, 1998).

In dimensions 18, 19, 23 and 42 the proof keeps Kremer's three-point kernel coefficients, fixes the size N of a putative configuration, evaluates the scalar part of the kernel exactly at N, and counts explicit positive lower bounds for the two-point and three-point polynomials with the multiplicities N−1 and (N−1)(N−2); in dimension 42 it also counts monochromatic triangles in a two-colouring of the pairs and bounds the zeroth-order part of the kernel by convexity. In dimensions 11 and 12 it starts from Kremer's four-point sum-of-squares certificates and keeps terms that the cardinality bound discards: in dimension 11 the two-point sum-of-squares term, bounded below with the addition formula, and in dimension 12 the trivial block of the ordinary kernel and four degree-zero blocks of the two-pole kernel, which depend on the other points only through moments shared by the four blocks. In dimensions 34 and 35 new families of dense vectors, built from shifted length-24 codes made of the same eight-bit words as the Cheng–Sloane [32,17,8] code, are added to a selection of the sparse vectors of Carder's configurations. In dimension 128 the 32-coordinate layer of the Edel–Rains–Sloane construction is replaced by three families in which support and signs are chosen together.

- Paper: [kissing-numbers/paper/kissing-numbers-v2.pdf](kissing-numbers/paper/kissing-numbers-v2.pdf) (LaTeX source alongside; the programs in `kissing-numbers/paper/anc/` prove all inequalities and code properties in exact arithmetic).
- Zenodo: [doi:10.5281/zenodo.25202749](https://doi.org/10.5281/zenodo.25202749)

## Graham's pebbling conjecture

Graham's conjecture (recorded by Chung, 1989) asserts that π(G□H) ≤ π(G)π(H) for all connected graphs G and H, where π is the pebbling number. We give a counterexample with G = K₂: a connected graph H and an integer D with π(H) = 2^D and π(K₂□H) > 2^(D+1).

- Paper: [graham-pebbling/paper/graham_pebbling_counterexample.pdf](graham-pebbling/paper/graham_pebbling_counterexample.pdf) (LaTeX source alongside).
- Zenodo: [doi:10.5281/zenodo.25153601](https://doi.org/10.5281/zenodo.25153601)
- Lean 4 formalization: [graham-pebbling/lean](graham-pebbling/lean) — the negation of the Formal Conjectures statement `PebblingNumberConjecture.pebbling_number_conjecture` and the counterexample with G = K₂; no `sorry`, axioms propext, Classical.choice, Quot.sound.

## Grünbaum–Nash-Williams conjecture

Every 4-connected graph embedded in the torus has a Hamilton cycle. Conjectured independently by Grünbaum (1970) and Nash-Williams (1973); see [Wikipedia](https://en.wikipedia.org/wiki/Gr%C3%BCnbaum%E2%80%93Nash-Williams_conjecture).

- Paper: [grunbaum-nash-williams/paper/grunbaum-nash-williams.pdf](grunbaum-nash-williams/paper/grunbaum-nash-williams.pdf) (LaTeX source alongside), also on Zenodo, [doi:10.5281/zenodo.25153575](https://doi.org/10.5281/zenodo.25153575), and submitted to Hexagon as hexagon:2612.01537.

- Lean 4 formalization: [grunbaum-nash-williams/lean](grunbaum-nash-williams/lean) — every 4-connected graph embeddable on the torus is Hamiltonian; no `sorry`, axioms propext, Classical.choice, Quot.sound.

## Collatz m-cycles

The weak Collatz conjecture asks whether the Collatz map has any cycle on the positive integers other than 1 → 4 → 2 → 1; see [Wikipedia](https://en.wikipedia.org/wiki/Collatz_conjecture#Cycles). The best previous bound on the number m of local minima of such a cycle was m ≥ 92 (Hercher, 2023). We prove that every nontrivial cycle has at least 170 local minima, that is, there is no Collatz m-cycle with m ≤ 169. The new ingredient is an auxiliary polynomial argument that treats peaks of the cycle at widely separated heights simultaneously.

- Paper: [collatz-m-cycles/paper/collatz_m170.pdf](collatz-m-cycles/paper/collatz_m170.pdf) (LaTeX source alongside).
- Zenodo: [doi:10.5281/zenodo.25187308](https://doi.org/10.5281/zenodo.25187308)

## Erdős minimum overlap problem

Split {1, …, 2n} into two sets A and B of n elements each and count, for each integer d, the pairs (a, b) ∈ A × B with a − b = d. Erdős's minimum overlap problem asks for the limit, divided by n, of the smallest possible maximum count; this is the constant C₁b of [Tao's table of optimization constants](https://teorth.github.io/optimizationproblems/constants/1b.html), where the smallest recorded upper bound was 0.380854886984288583. We prove C₁b ≤ 13224609047328062227366477217684175/34723485241451659765797694201659392 < 0.380854886984126670, with an explicit step function on 54,784 equal cells and heights in multiples of 2⁻⁵⁰ whose overlap is computed exactly at every shift. The step function changes 240 cells of the previous record profile ([E. N. Lee, v1.2.0](https://doi.org/10.5281/zenodo.25143416)) by paired jumps in mirror-image cells: the even part of the profile then cancels from the change in autocorrelation, and the four shifts k, −k, N−k, k−N of each pair are balanced through a single prefix sum.

- Proof: [erdos-minimum-overlap/PROOF.md](erdos-minimum-overlap/PROOF.md). The certificate `witness.json`, the exact checkers `verify.py` (Python standard library) and `direct.cpp`, and `construct.py`, which rebuilds the certificate from `lee-v1.2.0.json`, are alongside.

## Cap set growth constant

A cap set in 𝔽₃ⁿ is a set containing no line, that is, no three distinct points summing to zero; see [Wikipedia](https://en.wikipedia.org/wiki/Cap_set). With r(n) the largest size of a cap set in 𝔽₃ⁿ, the growth constant C₄ = lim r(n)^(1/n) is the constant 4a of [Tao's table of optimization constants](https://teorth.github.io/optimizationproblems/constants/4a.html), where the largest recorded lower bound was 2.22967738323; version 4 of [deletfsi/cap-set-growth-constant](https://github.com/deletfsi/cap-set-growth-constant/tree/39a732e2b70092dc748e480d9ffdb79ef74fb9a7) gives 2.22969266. We prove C₄ > 2.229710563. In each block of the recursive construction, words with no zero are admitted together with words with exactly one zero. On a line mixing the two kinds, the two words with one zero are edges of the Boolean lattice with a common endpoint; each such word is coloured by the XOR of a bit read at its lower end and a bit read at its upper end, both defined locally even when an endpoint has two allowed extensions, so the two edges receive opposite colours. This gives the weighted recursion F(x)^b ≥ (C₄/3)·η·b·x·F(B/(ηbx)) with η = 10661655/33554432 and B = 0.320731, which closes after two applications; fed into Lu's seven-dimensional alphabets and Wu's 28-step closed walks, it yields three exact 2×2 spectral certificates that take the bound from 2 to 2.229710563.

- Proof: [cap-set-constant/PROOF.md](cap-set-constant/PROOF.md). The exact checker `verify.py` (Python standard library) is alongside.

## Real Grothendieck constant

The real Grothendieck constant K_G^ℝ is the smallest constant K such that Σ a_ij⟨u_i, v_j⟩ ≤ K · max Σ a_ij ε_i δ_j for every real matrix (a_ij) and all unit vectors u_i, v_j of a real Hilbert space, the maximum being over signs ε_i, δ_j = ±1; see [Wikipedia](https://en.wikipedia.org/wiki/Grothendieck_inequality). It is the constant 10a of [Tao's table of optimization constants](https://teorth.github.io/optimizationproblems/constants/10a.html), where the recorded bounds were 1.773 < K_G^ℝ < 1.77966891; [A. Uyar](https://github.com/aliuyar1234/verified-math-bounds/tree/fdac19b5a0b88162229bec97a29f58040c76c9d6/145-real-grothendieck) gives the lower bound 10¹⁴/56394851756937 ≈ 1.773212. We prove 10¹⁵/563936180230925 < K_G^ℝ < 1.77966856, so 1.77325029862512 < K_G^ℝ < 1.77966856.

Upper bound. A randomized sign rounding whose correlation kernel is an odd power series F gives K_G^ℝ ≤ π/(2W(F)), where W(F) is the linear coefficient of F minus the absolute values of all higher coefficients. Starting from the kernel D of the previous record (G. Du), each round, with probability p = 834·10⁻⁹, projects every remaining input onto a fresh common Gaussian vector; an input with projection X outputs sgn(X) with probability |2Φ(3X) − 1| and otherwise continues to the next round, and with probability 1 − p the remaining inputs are rounded by a fresh copy of D. The new kernel satisfies R = (1−p)D + p(arcsin(0.9t) + C·R), where C is the probability that both inputs continue. The even coefficients of C spread the linear correlation of the next round over degrees 3 to 13, where they cancel negative coefficients of D, and W(R) > 0.8826341959.

Lower bound. Any odd sign game bounded uniformly in the dimension gives a lower bound. We use the operator Σ q_m Π_m + βΠ₁ − αΠ₃ + ξΠ₇ on Hermite projections of odd degree up to 21, with the one-variable fibre inequalities of Heilman, Jones and Malavolta and Uyar's refined integer bounds. Writing h = (f+g)/2 and k = (f−g)/2 for the two signs, two new constraints tie all fibres to one partition: running the transverse coordinates along a Brownian motion, the concavity of erf(√(−log x))² + (2/(3π))x² bounds the transverse degree-three part of E_S k and the degree-seven component S·A₆(Y) of h, where A = E_S[S h], together; and the odd Hermite coefficients of E_Y h are common to all rows, so changing them between adjacent rows costs an explicit square. A second proof replaces the Brownian motion by four-point moments of intersecting rotation planes and gives K_G^ℝ > 10¹⁵/563937180486648 > 1.77324715340998.

- Upper bound: [real-grothendieck-constant/PROOF.md](real-grothendieck-constant/PROOF.md). The exact checker `verify.py` (Python standard library) and `verify_tail.py` (python-flint), which bisects each of the 2048 tail panels of Du's certificate, are alongside.
- Lower bounds: [real-grothendieck-constant/PROOF_lower.md](real-grothendieck-constant/PROOF_lower.md). The checkers `verify_lower.py` and `verify_fibres.py` (python-flint) are alongside.

## Leinster groups

A finite group is a Leinster group if the orders of its normal subgroups sum to twice the order of the group. Leinster asked whether there are infinitely many. We construct Leinster groups of unbounded order, so there are infinitely many; all of them are nonabelian, which also confirms Leinster's conjecture that there are infinitely many nonabelian perfect groups in his original sense.

- Paper: [leinster-groups/paper/leinster.pdf](leinster-groups/paper/leinster.pdf) (LaTeX source alongside).
- Zenodo: [doi:10.5281/zenodo.25152350](https://doi.org/10.5281/zenodo.25152350)

## Local reversibility of reversible cellular automata

Toffoli and Margolus conjectured in 1990 that every reversible cellular automaton is locally reversible: after grouping cells into blocks, one step is a finite composition of block permutations and partial shifts. Wikipedia's list of unsolved problems asks whether this holds in three or more dimensions. We construct a three-dimensional counterexample: a bijective cellular automaton whose inverse is a cellular automaton, but which under no grouping of cells is a finite composition of block permutations and partial shifts.

- Paper: [reversible-cellular-automata/paper/revca.pdf](reversible-cellular-automata/paper/revca.pdf) (LaTeX source alongside; `anc/verify_revca.py` checks the explicit matrices and the local rule).
- Zenodo: [doi:10.5281/zenodo.25153565](https://doi.org/10.5281/zenodo.25153565)
- Lean 4 formalization: [reversible-cellular-automata/lean](reversible-cellular-automata/lean) — there is a reversible cellular automaton on a finite alphabet over ℤ³ that is not locally reversible; no `sorry`, axioms propext, Classical.choice, Quot.sound.

## Ultimate periodicity of finite octal games

Are the nim-sequences of all finite octal games ultimately periodic? The question goes back to Guy and is Problem A2 in the list of unsolved problems in combinatorial games; see [Wikipedia](https://en.wikipedia.org/wiki/Octal_game). We answer it in the negative: we give an explicit finite octal code and determine the nim-value of every heap. Along the arithmetic progression of heap sizes 1 + 2²⁴·10³ + n·2²⁴·10¹²⁰ the nim-value equals 2²⁴(n+1), so the nim-sequence is unbounded.

- Paper: [octal-games/paper/octal_nonperiodic.pdf](octal-games/paper/octal_nonperiodic.pdf) (LaTeX source alongside).
- Zenodo: [doi:10.5281/zenodo.25185173](https://doi.org/10.5281/zenodo.25185173)
- Lean 4 formalization: [octal-games/lean](octal-games/lean) — not every finite octal game has an eventually periodic nim-sequence, via the explicit game and the nim-values along the arithmetic progression; no `sorry`, axioms propext, Classical.choice, Quot.sound.

## Lander's conjecture

If an abelian group G of order v contains a difference set of order n, and a prime p divides both v and n, then the Sylow p-subgroup of G is not cyclic. Posed by Lander (1983); see [Wikipedia](https://en.wikipedia.org/wiki/Difference_set#Ryser_and_Lander_conjectures). We disprove the conjecture: we construct a (147456, 73536, 36672) Hadamard difference set in the abelian group C₉ × C₈³ × C₂⁵. Here 3 divides both v and n = 36864, while the Sylow 3-subgroup C₉ is cyclic. This also answers a question of Feng, Leung, Schmidt and Smith (2014) on Hadamard difference sets in C₉ × H.

- Paper: [lander-conjecture/paper/lander_counterexample.pdf](lander-conjecture/paper/lander_counterexample.pdf) (LaTeX source alongside). The list of elements and two checking scripts are in [lander-conjecture/paper/anc](lander-conjecture/paper/anc).
- Zenodo: [doi:10.5281/zenodo.25184585](https://doi.org/10.5281/zenodo.25184585)
- Lean 4 formalization: [lander-conjecture/lean](lander-conjecture/lean) — Lander's conjecture is false, via the explicit difference set in C₉ × C₈³ × C₂⁵, and Question 6.8 of Feng, Leung, Schmidt and Smith has a positive answer; no `sorry`, axioms propext, Classical.choice, Quot.sound.

## Universal graphs with forbidden subgraphs

For which finite sets C of graphs does the class of countable C-free graphs (no member of C as a subgraph) have a member that contains every countable C-free graph as an induced subgraph? See [Wikipedia](https://en.wikipedia.org/wiki/List_of_unsolved_problems_in_mathematics#Model_theory_and_formal_languages). We give an exact criterion: from C one effectively constructs a tree of finite sequences that has no infinite branch exactly when a strongly universal C-free graph exists. Conversely, every recursive tree is realised by a finite set of finite connected forbidden graphs, so the existence of a strongly universal C-free graph is a Π¹₁-complete property of C and in particular undecidable, answering a question of Cherlin and Shelah. Finite sets containing countably infinite graphs are treated as well.

- Paper: [cfree-universality/paper/cfree-universal.pdf](cfree-universality/paper/cfree-universal.pdf) (LaTeX source alongside).
- Zenodo: [doi:10.5281/zenodo.25185070](https://doi.org/10.5281/zenodo.25185070)
- Lean 4 formalization: [cfree-universality/lean](cfree-universality/lean) — the criterion (a strongly universal C-free graph exists iff the computable tree `criterionTree C` is well-founded), the realisation of every computable tree by a finite set of finite connected forbidden graphs with the resulting Π¹₁-completeness and undecidability, and the case of forbidden sets containing countably infinite graphs; no `sorry`, axioms propext, Classical.choice, Quot.sound.

## Jacobson's conjecture

The intersection of all powers of the Jacobson radical of a left and right Noetherian ring is zero. Posed by Jacobson (1956); Herstein (1965) showed that it fails for rings that are Noetherian on one side only. See [Wikipedia](https://en.wikipedia.org/wiki/Jacobson%27s_conjecture). We disprove the conjecture: over an algebraically closed field of characteristic 5 we construct a local algebra that is left and right Noetherian and in which a nonzero element lies in every power of the Jacobson radical.

- Paper: [jacobson-conjecture/paper/jacobson-counterexample.pdf](jacobson-conjecture/paper/jacobson-counterexample.pdf) (LaTeX source alongside).
- Zenodo: [doi:10.5281/zenodo.25165511](https://doi.org/10.5281/zenodo.25165511)

## Monotonicity of the graph colouring game

In the graph colouring game, Alice and Bob alternately colour vertices of a graph with k colours so that adjacent vertices get different colours; Alice wins if every vertex gets coloured. Zhu asked in 1999 whether Alice, if she wins with k colours, also wins with k+1 colours. We answer this in the negative: we construct a graph on which Alice wins with 101 colours and Bob wins with 102 colours.

- Paper: [colouring-game/paper/colouring-game-monotonicity.pdf](colouring-game/paper/colouring-game-monotonicity.pdf) (LaTeX source alongside).
- Zenodo: [doi:10.5281/zenodo.25153843](https://doi.org/10.5281/zenodo.25153843)
- Lean 4 formalization: [colouring-game/lean](colouring-game/lean) — there is a finite simple graph on which Alice wins the colouring game with 101 colours and Bob wins with 102 colours; no `sorry`, axioms propext, Classical.choice, Quot.sound.
