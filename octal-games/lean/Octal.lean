import Octal.Bitwise
import Octal.Game
import Octal.Params
import Octal.Residues
import Octal.NoTarget
import Octal.AllSmaller
import Octal.Main

/-!
# A Finite Octal Game with an Unbounded Nim-Sequence

This project formalizes the counterexample to the open question
"Are the nim-sequences of all finite octal games eventually periodic?"
(Guy–Smith 1956; Nowakowski 2025, GONC6 Problem A2(2); Wikipedia List of unsolved problems in
mathematics, Combinatorial games).

## Module Architecture

1. `Octal.Bitwise`: Elementary bitwise XOR and AND lemmas on `Nat`, including the
   Sprague–Grundy XOR descent lemma (`xor_descent`).
2. `Octal.Game`: First-principles definition of finite octal games under normal play,
   multi-heap legal moves (`OctalStep`), computable `mex`, multi-heap Sprague–Grundy
   function `grundy`, proof of the Sprague–Grundy theorem (`grundy_append`), the
   `(E, U, S)` certificate verification principle (`nimValue_eq_of_cert`), and the
   boundedness of eventually periodic sequences (`not_eventuallyPeriodic_of_unbounded`).
3. `Octal.Params`: Numerical parameters, the 37 columns `Col`, finite sets `E`, `U`, `S`,
   `counterexampleGame`, the certificate function `g`, unified `HighSpec`, and spacing lemmas.
4. `Octal.Residues`: Interval characterization of `F` and `F'`, unique column-pair
   characterization for `B, -V, W, V`, complete classification of `s ∈ S`, and the Section 4.3
   earlier-layer coverage theorem (`exists_col_for_earlier_layer`).
5. `Octal.NoTarget`: Proof that no legal move reaches the target value `g j` (Section 3).
6. `Octal.AllSmaller`: Proof that every value `t < g j` is reached by a legal move (Section 4).
7. `Octal.Main`: Assembly of the main theorems (`counterexample_nimValue_eq_g`,
   `counterexample_P0_nimValue`, `exists_finite_octal_game_not_eventually_periodic`,
   `exists_finite_octal_code_not_eventually_periodic`,
   `not_all_finite_octal_games_eventually_periodic`).
-/
