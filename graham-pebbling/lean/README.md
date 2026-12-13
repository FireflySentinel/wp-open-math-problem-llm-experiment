# A counterexample to Graham's pebbling conjecture

Lean 4 formalization showing that Graham's pebbling conjecture is false.

## The result

A *pebbling move* on a graph removes two pebbles from a vertex and places one pebble on an
adjacent vertex. The *pebbling number* $\pi(G)$ of a connected finite graph $G$ is the least $n$
such that from every distribution of $n$ pebbles, for every target vertex $r$, some sequence of
moves puts a pebble on $r$. Graham's conjecture, recorded by Chung (*Pebbling in hypercubes*,
SIAM J. Discrete Math. 2 (1989), 467–472), asserts that $\pi(G \square H) \le \pi(G)\,\pi(H)$ for the
Cartesian product of any two connected finite graphs.

This repository proves that the conjecture fails already for $G = K_2$: there are a connected finite
graph $H$ and an integer $D$ with $\pi(K_2) = 2$, $\pi(H) = 2^D$ and
$\pi(K_2 \square H) > 2^{D+1} = \pi(K_2)\,\pi(H)$.

## Statements

[`Challenge.lean`](Challenge.lean) imports only Mathlib. It contains the pebbling definitions of
[Formal Conjectures](https://github.com/google-deepmind/formal-conjectures/blob/6fbb54f24ccc2e64dcfaffc28c58950e377110d2/FormalConjectures/Wikipedia/PebblingNumberConjecture.lean),
copied verbatim, and two theorems:

| Declaration | Statement |
|---|---|
| `PebblingNumberConjecture.not_pebbling_number_conjecture` | the negation of the Formal Conjectures statement `pebbling_number_conjecture`: it is not true that $\pi(G \square H) \le \pi(G)\pi(H)$ for all connected finite $G, H$ |
| `PebblingNumberConjecture.exists_counterexample_K2` | there are a connected finite graph $H$ and $D$ with $\pi(K_2) = 2$, $\pi(H) = 2^D$ and $2^{D+1} < \pi(K_2 \square H)$ |

As in Formal Conjectures, `PebblingNumber G` is the infimum of the set of $n$ such that every
distribution of exactly $n$ pebbles reaches every vertex, `G □ H` is Mathlib's
`SimpleGraph.boxProd`, and $K_2$ is `(⊤ : SimpleGraph (Fin 2))`.
[`Solution.lean`](Solution.lean) proves both from `PebblingLean.main_theorem` in
[`GrahamPebbling/Final.lean`](GrahamPebbling/Final.lean). [`comparator.json`](comparator.json) lists them with the
axioms `propext`, `Quot.sound` and `Classical.choice`.

## The graph H

Fix $m = 20$, $t = 10$, $y = 10^{20}$, $n = 10^9 y$, $z = n - 2m$, $b = y - m$, $r = n + b$,
$c = 0.36\,y$, $c' = b - 1 - c$, $L = 100\,n$, $D = 10\,L$ and $Q = 2^D$. Let $P, R, Z$ be disjoint sets
of sizes $n, y, z$ and fix $p_* \in P$. A *gate* is a triple $(A, I, B)$ with $A \subseteq P$,
$I \subseteq R$, $B \subseteq Z$, $p_* \in A$ and $|A| + 3|I| + 2|B| \le r - 1$ which is of type 1
($|I| \le c$ and $|A| + |I| + t \le n$) or of type 2 ($2|A| \le n - m - 1$, and $|I| \le c'$ or
$|A| + |I| \le b + t$). The graph $H$ ([`GrahamPebbling/Graph.lean`](GrahamPebbling/Graph.lean)) has levels $0, \dots, D$:

* level 0 is a vertex $x$, joined to all of level 1, which is $P \cup R \cup Z$; inside level 1 only
  $P \cup Z$ is a clique;
* levels $2, \dots, L-1$ consist of vertical lines $u_v$ ($v \in P \cup Z$) and $k_{qp}$ ($q \in R$,
  $p \in P$); the level-2 vertex of $u_v$ is joined to $v$, that of $k_{qp}$ to $q$ and $p$;
* levels $L, \dots, D-1$ consist of one vertical line for each gate; the level-$L$ vertex of the gate
  $(A, I, B)$ is joined to the level-$(L-1)$ vertices of $u_v$ for $v \in A \cup B$ and of $k_{qp}$ for
  $q \in I$, $p \in A$;
* level $D$ is a vertex $s$ joined to all of level $D - 1$; each of the levels $2, \dots, D-1$ is a
  clique, and consecutive vertices of a line are joined.

## Proof outline

* **Lower bound** ([`Tokens.lean`](GrahamPebbling/Tokens.lean), [`Sec2.lean`](GrahamPebbling/Sec2.lean),
  [`Generic.lean`](GrahamPebbling/Generic.lean), [`Main.lean`](GrahamPebbling/Main.lean)). On $K_2 \square H$ put
  $2Q - 2r$ pebbles on $(0, x)$ and one pebble on each vertex of $\{0\} \times (P \cup R)$ and
  $\{1\} \times (R \cup Z)$, $2Q$ pebbles in all. Every pebble of a distribution reachable from it is
  traced back to the multiset of initial pebbles merged into it. Vertex $(\varepsilon, v)$ gets the
  price $2^{\varepsilon + \ell(v)}$, and its cone is the set of initial non-source positions from which a
  path that raises the price at every step reaches it. For every traced pebble on a vertex other
  than $(0,s)$ and $(1,s)$, the total price of its initial pebbles is at least the price of the vertex
  plus the price of its initial pebbles outside the cone; on $(0, s)$ the same holds with the cone of
  the top vertex of some gate. This holds for single pebbles and is preserved by every move: a move
  that doubles the price enlarges the cone, and along any other edge the initial pebbles of the cone
  have total price at most $2\,\mathrm{price}(u) - \mathrm{price}(v)$. A pebble on $(1, s)$ would come
  from one gate line in column 1, or from two gate lines in column 0, and the gate conditions give
  a contradiction. Hence $\pi(K_2 \square H) > 2Q$. `Generic.lean` also proves $\pi(K_2) = 2$ and
  the general facts used about the Formal Conjectures definitions.
* **$\pi(H) = 2^D$** ([`Sec3/`](GrahamPebbling/Sec3)). From structural properties of $H$ (levels, cliques,
  layered $x$–$s$ paths, a common vertex $u_{p_*}$ at level $L-1$ of all gate lines, and
  $3|V(H)|^2 < 2^{L-1}$): $Q - 1$ pebbles on $x$ do not reach $s$; $Q$ pebbles reach every vertex of
  levels $1, \dots, D-1$ and the vertex $x$; and an unsolvable distribution of $Q$ pebbles for the
  target $s$ has fewer than $3|V(H)|^2$ pebbles outside $x$, all at levels at most $L - 2$.
* **Target $s$** ([`Sec4/`](GrahamPebbling/Sec4), [`Sec56/`](GrahamPebbling/Sec56)). For such a distribution a gate
  is chosen and the non-source pebbles are grouped so that each group, together with pebbles from
  $x$, delivers one pebble into the chosen gate line more cheaply than $x$ alone; when the total
  saving is at least the number of non-source pebbles, $Q$ pebbles suffice. After the grouping of
  pebbles on the same line or vertex, the case of few active positions is handled by averaging over
  gates, and otherwise the required saving reduces to one linear inequality in the chosen sets. A gate
  satisfying it is constructed from a row-selection lemma; in its last case the rows are chosen by
  averaging over choices that take $\lfloor 0.35 \cdot |S| \rfloor$ rows from each class $S$ of rows
  with the same number of markers (classes below a fixed size are skipped), so that only the number
  of newly used empty columns varies.
* **Assembly** ([`Final.lean`](GrahamPebbling/Final.lean)).

## Building

The project uses Lean v4.35.0 and Mathlib v4.35.0, and every Lean file uses the module system.

```sh
lake exe cache get
lake build
```

## Production

The result and the Lean development were obtained with an internal agent harness using Claude
Opus 5.5. Alex Gu is responsible for the content.

## Licence

Apache-2.0 (see [`LICENSE`](LICENSE)). The pebbling definitions in `Challenge.lean` and
`GrahamPebbling/FC.lean` are copied from Formal Conjectures (Apache-2.0, Copyright 2025 The Formal
Conjectures Authors).
