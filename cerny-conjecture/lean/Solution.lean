import Cerny

/-!
# Main results

An automaton is `δ : Q → α → Q` with a finite set of states `Q` and an arbitrary alphabet `α`;
words act on the right (`run δ q w = w.foldl δ q`), and `w` is a reset word if
`run δ p w = run δ q w` for all states `p`, `q` (`Cerny/Basic.lean`).

* `Cerny.cerny_main`: there are `ρ < 1/8` and `N` such that every synchronizing automaton with
  `n ≥ N` states has a reset word of length at most `ρ n³`.
* `Cerny.cerny_sc`: the same statement for strongly connected synchronizing automata.
* `Cerny.Rmax_bound`: with `R_n = Cerny.Rmax n` the largest reset threshold of a synchronizing
  automaton with `n` states, there is `δ > 0` such that `R_n ≤ (1/8 - δ) n³` for all large `n`.
* `Cerny.limsup_Rmax_lt`: `limsup R_n / n³ < 1/8`.

The statements are in `Cerny/Main18.lean`.
-/
