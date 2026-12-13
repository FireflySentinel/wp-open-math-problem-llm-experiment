# The graph colouring game is not monotone in the number of colours

Lean 4 formalization answering Zhu's Question 1 (1999) in the negative: there is a finite simple graph on which Alice wins the vertex colouring game with 101 colours and Bob wins with 102 colours.

## The result

In the *graph colouring game* on a finite simple graph $G$ with $k$ colours, Alice and Bob alternately colour an uncoloured vertex with a colour not yet used on any of its neighbours; Alice moves first. Alice wins if every vertex is eventually coloured, and Bob wins if some uncoloured vertex ends up with no available colour. Zhu (*The game coloring number of planar graphs*, J. Combin. Theory Ser. B 75 (1999), 245–258, Question 1) asked whether Alice, if she has a winning strategy on $G$ with $k$ colours, also has a winning strategy on $G$ with $k + 1$ colours.

This repository proves that the answer is no: it constructs an explicit finite simple graph `G₀ = GameColor.graph 50 100000 1000` on which Alice has a winning strategy with 101 colours and Bob has a winning strategy with 102 colours.

The paper is Alex Gu, *The graph colouring game is not monotone in the number of colours*, Zenodo record [10.5281/zenodo.25152417](https://doi.org/10.5281/zenodo.25152417) (also in [`../paper/`](../paper)).

## Statements

[`Challenge.lean`](Challenge.lean) imports only Mathlib (`Mathlib.Combinatorics.SimpleGraph.Basic`, `Mathlib.Data.Fintype.Basic`, and `Mathlib.Logic.Function.Basic`). It defines the vertex colouring game (`Player`, `Legal`, `AliceWins`, `BobWins`, `empty`, `AliceWinsGame`, `BobWinsGame`), the monotonicity property `MonotoneInColours`, and two theorems:

| Declaration | Statement |
|---|---|
| `GameColor.not_monotoneInColours` | `¬ MonotoneInColours`: having a winning strategy for Alice with $k$ colours does not imply having one with $k + 1$ colours |
| `GameColor.counterexample` | there exists a finite simple graph $G$ on which Alice wins with 101 colours, while Bob wins (and Alice does not win) with 102 colours |

Conventions in [`Challenge.lean`](Challenge.lean):

* Positions are partial colourings `f : V → Option (Fin n)` (`none` = uncoloured).
* `Legal G n f v c`: `v` is uncoloured in `f` and no neighbour of `v` has colour `c`.
* `AliceWins G n t f` / `BobWins G n t f`: inductive winning-strategy predicates from position `f` with player `t` to move; play stops when no legal move exists, with Alice winning iff every vertex is coloured and Bob winning iff some uncoloured vertex remains. (As proved in `GameColor.bobWins_of_dead`, as soon as an uncoloured vertex has no legal colour, Bob wins.)
* `AliceWinsGame G n` / `BobWinsGame G n`: winning from the empty position with Alice moving first.

[`Solution.lean`](Solution.lean) proves both statements from `GameColor.alice_wins_101` ([`GameColor/Sec2.lean`](GameColor/Sec2.lean)) and `GameColor.bob_wins_102` ([`GameColor/Bob102.lean`](GameColor/Bob102.lean)). [`comparator.json`](comparator.json) lists both theorems for `lake comparator` with the axioms `propext`, `Quot.sound`, and `Classical.choice`.

## The counterexample graph

With parameters $s = 50$, $q = 2s + 1 = 101$, $M = 10^5$, and $h = 10^3$, the graph `G₀ = GameColor.graph 50 100000 1000` (defined in [`GameColor/Graph.lean`](GameColor/Graph.lean)) consists of a centre vertex $p$, $M$ independent pairs $B_i = \{b_i, b_i'\}$, and pairwise disjoint gadgets all joined to $p$ and attached to at most $s - 1$ pairs each:

* $h$ gadgets of type I for each $q$-subset $I \subseteq [M]$: a $K_{N,N} - M$ bipartite graph with $h$ index pairs for every $S \subseteq I$ of size at most $s - 1$, attached to the pairs in $S$;
* $h$ gadgets of type II for each $(D, e)$ with $|D| = s - 1$ and $e \notin D$: a special pair $\{\ell_0, r_0\}$, $10$ zones of $h$ ordinary pairs attached to $B_e$, and $5$ links $\{x, y\}$ between each pair of distinct zones, with the special and link vertices attached to the pairs in $D$.

## Proof outline

The Lean files follow the structure of the paper:

| Step | Paper section | Lean source |
|---|---|---|
| Vertex colouring game, mutual exclusion of wins, dead-vertex criterion, determinacy | §2 | [`GameColor/Game.lean`](GameColor/Game.lean) |
| Counterexample graph `graph s M h`, finiteness, decidable adjacency, statement reductions | §1, §3 | [`GameColor/Graph.lean`](GameColor/Graph.lean), [`GameColor/Statement.lean`](GameColor/Statement.lean) |
| Involution pairing strategy and proof that Alice wins with $2s + 1$ colours ($s \ge 47$, in particular 101 colours) | §4 | [`GameColor/Sec2Abstract.lean`](GameColor/Sec2Abstract.lean), [`GameColor/Sec2.lean`](GameColor/Sec2.lean) |
| Bob's first stage with 102 colours (colouring $p$ and $q$ pairs in at most $4q + 3$ moves) and matching dichotomy | §5.1 | [`GameColor/PostSetup.lean`](GameColor/PostSetup.lean), [`GameColor/Sec3Setup.lean`](GameColor/Sec3Setup.lean), [`GameColor/Matching.lean`](GameColor/Matching.lean) |
| List-colouring block game (`BWin`), lifting to the full game, and gadget embeddings | §5.1–§5.3 | [`GameColor/BlockGame.lean`](GameColor/BlockGame.lean), [`GameColor/Transfer.lean`](GameColor/Transfer.lean), [`GameColor/Block2.lean`](GameColor/Block2.lean), [`GameColor/Embed.lean`](GameColor/Embed.lean) |
| Second stage when the colour-pair matching has size $\ge s - 1$ (Bob wins in a type-II gadget) | §5.2 | [`GameColor/Sec4.lean`](GameColor/Sec4.lean) |
| Second stage when the colour-pair matching has size $\le s - 2$ (Bob wins in a type-I gadget) | §5.3 | [`GameColor/Sec5.lean`](GameColor/Sec5.lean), [`GameColor/Sec5Global.lean`](GameColor/Sec5Global.lean) |
| Selecting an untouched gadget and top-level assembly (`alice_wins_101`, `bob_wins_102`, `not_monotoneInColours`, `counterexample`) | §1, §5 | [`GameColor/Sec3End.lean`](GameColor/Sec3End.lean), [`GameColor/Bob102.lean`](GameColor/Bob102.lean), [`GameColor/Main.lean`](GameColor/Main.lean), [`GameColor.lean`](GameColor.lean), [`Solution.lean`](Solution.lean) |

## Building and verifying

The project uses Lean `v4.35.0-rc4` and Mathlib `v4.35.0-rc4`, and every Lean source file uses the module system.

```sh
lake exe cache get
lake build
lake comparator --config comparator.json
```

## AI use

The result and the Lean development were obtained with an internal agent harness using GPT-6.3 Astra, Claude Fable 5.2, and Claude Opus 5.5.

## Licence

Apache-2.0 (see [`LICENSE`](LICENSE)).
