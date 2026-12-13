module

public import RevCA.Quat
public import RevCA.Positivity
public import RevCA.Shifts2D
public import RevCA.Factors2D
public import RevCA.LinearObstruction
public import RevCA.StripCount
public import RevCA.CA3D

/-!
# A 3D Reversible Cellular Automaton That Is Not Locally Reversible

This project formalizes the counterexample to the open question
"Is every reversible cellular automaton in three or more dimensions locally reversible?"
(Toffoli–Margolus 1990, Conjecture 8.1; Kari 2018, Theorem 6 / Problem 3).

Main results (in `RevCA.CA3D`):
* `RevCA.counterexampleCA`: an explicit 3D reversible cellular automaton over the finite nonempty
  alphabet `RevCA.AlphaT`.
* `RevCA.counterexample_not_locally_reversible_blocked`: under ANY periodic blocking `a × b × c₀`
  (`a, b, c₀ ≥ 1`), the blocked automaton cannot be decomposed into a finite composition of cell
  permutations and generalized partial shifts.
* `RevCA.counterexample_not_locally_reversible`: on `ℤ³`, the automaton cannot be written as a
  finite composition of arbitrary periodic block permutations (arbitrary periods, arbitrary
  Margolus/residue-class offsets) and generalized partial shifts.
* `RevCA.exists_non_locally_reversible_3D_CA`: existential summary combining both statements.
-/
