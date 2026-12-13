# A counterexample to the Scholz conjecture on addition chains

Lean 4 formalization disproving the Scholz conjecture (also known as the Scholz–Brauer conjecture) on addition chains.

## The result

An *addition chain* for a positive integer $n$ is a strictly increasing sequence $1 = a_0 < a_1 < \cdots < a_r = n$ in which every term after the first is the sum of two (not necessarily distinct) earlier terms. Its *length* is $r$, and $\ell(n)$ denotes the smallest length of an addition chain ending at $n$. Scholz (*Aufgabe 253*, Jahresber. Deutsch. Math.-Verein. 47 (1937), 2. Abteilung, 41–42) conjectured that
$$\ell(2^n - 1) \le n - 1 + \ell(n)$$
for every positive integer $n$.

This repository proves that the conjecture is false: there is an explicit positive integer $n$, together with integers $c$ and $K$, such that $\ell(n) \le c + K$ and $\ell(2^n - 1) > n - 1 + c + K$, hence $\ell(2^n - 1) > n - 1 + \ell(n)$.

The paper is Alex Gu, *A counterexample to the Scholz conjecture on addition chains*, Zenodo record [10.5281/zenodo.25145212](https://doi.org/10.5281/zenodo.25145212) (also in [`../paper/`](../paper)).

## Statements

[`Challenge.lean`](Challenge.lean) imports only Mathlib (`Mathlib.Data.List.Sort` and `Mathlib.Order.Lattice.Nat`). It contains the addition-chain definitions of [Formal Conjectures](https://github.com/google-deepmind/formal-conjectures/blob/8d74a57aadafa82413b97f04af34c2b363427eef/FormalConjecturesForMathlib/NumberTheory/AdditionChain.lean) (`IsAdditionChain` and `additionChainLength`), copied verbatim, and two theorems:

| Declaration | Statement |
|---|---|
| `ScholzConjecture.not_scholz_conjecture` | the negation of the Formal Conjectures statement `ScholzConjecture.scholz_conjecture`: it is not true that $\ell(2^n - 1) \le n - 1 + \ell(n)$ for all positive $n$ |
| `ScholzConjecture.exists_counterexample` | there is a positive integer $n$ with $n - 1 + \ell(n) < \ell(2^n - 1)$ |

[`Solution.lean`](Solution.lean) proves both statements from `Scholz.not_scholz`, `Scholz.n_pos`, and `Scholz.counterexample` in [`Scholz/Main.lean`](Scholz/Main.lean). [`comparator.json`](comparator.json) lists them for Comparator (`lake comparator`) with the axioms `propext`, `Quot.sound`, and `Classical.choice`.

## The counterexample $n$

Set $C = 2^{10^6}$, let $q$ be the smallest prime factor of $(2^{C^2})! + 1$, and define
$$D_0 = 2^{2^{q^{10}}}, \qquad E(x) = 2^{x^{20}}, \qquad D_{i+1} = E^{\circ 20}(D_i), \qquad T = D_{D_0 + 20}.$$
In the finite projective plane $\mathrm{PG}(2, q)$ over $\mathbb{F}_q$ ($v = q^2 + q + 1$ points and $v$ lines), attach $q^2$ tags to each point and each line, giving $m = v q^2$ point letters and $m$ line letters. Ordering each side lexicographically by normalized homogeneous vectors and tag, assign $\alpha_i = T^i$ ($1 \le i \le m$), $\beta_j = T^{m+j}$ ($1 \le j \le m$), and $c = T^{2m+1}$. Writing $i \sim j$ when the underlying point and line are incident, put
$$n = 2^c + \sum_{i \sim j} 2^{\alpha_i + \beta_j}, \qquad K = v(q^2 - 1) + v q + m = 2m + v(q - 1).$$
All definitions appear in [`Scholz/Defs.lean`](Scholz/Defs.lean).

## Proof outline

The development follows the paper section by section (with paper Sections 2–13 organized into `Scholz/S1/`, `Scholz/S2_4/`, `Scholz/S5_8/`, and `Scholz/S9_12/`):

| Step | Paper section | Lean source |
|---|---|---|
| Shared definitions (`IsAdditionChain`, `additionChainLength`, constants, $\mathrm{PG}(2, q)$, $n$, $c$, $K$) and fixed-decomposition chain model | §2 | `Scholz/Defs.lean`, `Scholz/Chain.lean` |
| Finite projective plane $\mathrm{PG}(2, q)$, addition-program upper bound $\ell(n) \le c + K$, and conversion from list chains to `Chain` | §2 | `Scholz/S1/Plane.lean`, `Scholz/S1/AddProg.lean`, `Scholz/S1/Upper.lean`, `Scholz/S1/Facts.lean`, `Scholz/S1/ToChain.lean` |
| Standing assumption $N \le n - 1 + c + K$; $\mathsf{F}/\mathsf{B}/\mathsf{G}$ gate classification, level heights, path selections, and exceptional-gate bounds | §3 | `Scholz/S2_4/Setting.lean`, `Scholz/S2_4/Nu.lean`, `Scholz/S2_4/Layers.lean`, `Scholz/S2_4/Exact.lean`, `Scholz/S2_4/Clean.lean`, `Scholz/S2_4/Upper.lean`, `Scholz/S2_4/Group.lean`, `Scholz/S2_4/Count*.lean`, `Scholz/S2_4/Heights.lean`, `Scholz/S2_4/Order.lean`, `Scholz/S2_4/Recover*.lean`, `Scholz/S2_4/Except.lean`, `Scholz/S2_4/Weighted.lean` |
| Exact binomial multipliers $1 + 2^{-w}$ for almost all small slots | §4 | `Scholz/S2_4/Sec3a.lean`–`Sec3z.lean`, `Scholz/S2_4/Sec33a.lean`–`Sec33c.lean` |
| Grouping interleaved ordinary segments, skeleton paths, scale separation, and chain-side bridge to `TruncData` and `PathData` | §5, §7, §9 | `Scholz/S2_4/Alt13*.lean`, `Scholz/S2_4/Avoid.lean`, `Scholz/S2_4/Sec4a.lean`–`Sec4f.lean`, `Scholz/S2_4/Sec6Chain.lean`, `Scholz/S2_4/Sec4Path*.lean` |
| Coordinate system with bounded heights, formal spaces, monomial independence, positivity, and low/high split | §6 | `Scholz/S5_8/Grouping.lean`, `Scholz/S5_8/FormalSpace.lean`, `Scholz/S5_8/Fractions.lean`, `Scholz/S5_8/Coords*.lean`, `Scholz/S5_8/Independence.lean`, `Scholz/S5_8/Space2.lean`, `Scholz/S5_8/MonomialIndep.lean`, `Scholz/S5_8/OneVar.lean`, `Scholz/S5_8/Pair.lean`, `Scholz/S5_8/Positivity.lean`, `Scholz/S5_8/Expansion.lean`, `Scholz/S5_8/Eq18*.lean`, `Scholz/S5_8/Vec18.lean`, `Scholz/S5_8/Sec52*.lean`, `Scholz/S5_8/Sec53*.lean` |
| Paid slots, column flows via $M \to \infty$ limits, excursions and actual reading positions, and bridge to Sections 10–13 | §7–§9 | `Scholz/S5_8/PathIface.lean`, `Scholz/S5_8/Sec6a.lean`–`Sec6c.lean`, `Scholz/S5_8/Limits.lean`, `Scholz/S5_8/Balanced25.lean`, `Scholz/S5_8/Flow.lean`, `Scholz/S5_8/Sec7a.lean`–`Sec7d.lean`, `Scholz/S5_8/Sec8a.lean`, `Scholz/S5_8/Sec8b.lean`, `Scholz/S5_8/Sec1011.lean`, `Scholz/S5_8/ToInput912.lean` |
| Recovering $\mathrm{PG}(2, q)$ letters, dimension comparison for central vs. non-central excursions, low-coordinate residues, excluding 4- and 6-cycles, and final Moore-bound contradiction | §10–§13 | `Scholz/S9_12/*.lean` |
| Top-level assembly (`Scholz.lowerBound`, `Scholz.counterexample`, `Scholz.not_scholz`) | §1–§2 | `Scholz/Main.lean`, `Scholz.lean`, `Solution.lean` |

## Building and verifying

The project uses Lean `v4.35.0-rc4` and Mathlib `v4.35.0-rc4`, and every Lean source file uses the module system.

```sh
lake exe cache get
lake build
lake comparator --config comparator.json
```

## AI use

The result and the Lean development were obtained with an internal agent harness using GPT-6.3 Astra, Claude Fable 5.2, Claude Opus 5.5, and Gemini 4 Neon.

## Licence

Apache-2.0 (see [`LICENSE`](LICENSE)). The definitions `IsAdditionChain` and `additionChainLength` in `Challenge.lean` and `Scholz/Defs.lean` are copied from Formal Conjectures (Apache-2.0, Copyright 2026 The Formal Conjectures Authors).
