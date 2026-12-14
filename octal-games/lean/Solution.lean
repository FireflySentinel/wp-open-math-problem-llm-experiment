import Octal

/-!
# Main results

* `Octal.not_all_finite_octal_games_eventually_periodic`: not every finite octal game has an
  eventually periodic nim-sequence.
* `Octal.counterexample_P0_nimValue`: in the explicit finite octal game `counterexampleGame`, the
  heap of size `1 + 2^24 * 1000 + n * (2^24 * 1000^40)` has nim-value `2^24 * (n + 1)`.
* `Octal.counterexample_not_eventuallyPeriodic`: the nim-sequence of `counterexampleGame` is not
  eventually periodic.

The statements and proofs are in `Octal/Main.lean`.
-/
