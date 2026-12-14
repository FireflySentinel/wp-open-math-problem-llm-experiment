import Octal.AllSmaller

/-!
# Main Theorems: A Finite Octal Game with an Unbounded, Non-Eventually-Periodic Nim-Sequence

This module assembles the full proof disproving the open question
"Are the nim-sequences of all finite octal games eventually periodic?"

Main results:
* `counterexample_nimValue_eq_g`: `nimValue counterexampleGame.digit (j + 1) = g j` for all `j`
* `counterexample_P0_nimValue`:
  `nimValue counterexampleGame.digit (1 + 2^24 * 1000 + n * (2^24 * 1000^40)) = 2^24 * (n + 1)`
* `counterexample_nimValue_unbounded`: the nim-sequence of `counterexampleGame` is unbounded
* `exists_finite_octal_game_not_eventually_periodic`: existential disproof via `FiniteOctalGame`
* `exists_finite_octal_code_not_eventually_periodic`: existential disproof via `code : List (Fin 8)`
* `not_all_finite_octal_games_eventually_periodic`: negated universal statement
-/

namespace Octal

open Octal.Game
open Octal.Params
open Octal.NoTarget
open Octal.AllSmaller

/-- **Certificate Theorem**: for every `j : Nat`, the single-heap nim-value of a heap of size
`j + 1` in `counterexampleGame` equals `g j`. -/
theorem counterexample_nimValue_eq_g (j : Nat) :
    nimValue counterexampleGame.digit (j + 1) = g j :=
  nimValue_eq_of_cert
    no_takeAll_target
    no_sub_target
    no_split_target
    all_smaller_have_option
    inU_zero
    inS_zero
    inS_one
    j

/-- **Arithmetic Subsequence Formula**: along the `P_0` column, the heap of actual size
`1 + 2^24 * 1000 + n * (2^24 * 1000^40)` has nim-value `2^24 * (n + 1)`. -/
theorem counterexample_P0_nimValue (n : Nat) :
    nimValue counterexampleGame.digit (1 + 2 ^ 24 * 1000 + n * (2 ^ 24 * 1000 ^ 40)) =
      2 ^ 24 * (n + 1) := by
  have hP0 : (Col.P 0).c = 2 ^ 24 * 1000 := by
    rw [Col.c_P0_eq, h_eq_pow, Nat.mul_comm]
  have hp : p = 2 ^ 24 * 1000 ^ 40 := by
    unfold p; rw [h_eq_pow]
  have hidx : 1 + 2 ^ 24 * 1000 + n * (2 ^ 24 * 1000 ^ 40) = ((Col.P 0).c + n * p) + 1 := by
    rw [hP0, hp]; omega
  rw [hidx, counterexample_nimValue_eq_g, g_col]
  simp only [Col.sigma, Fin.val_zero, Nat.add_zero, h_eq_pow]

/-- The nim-sequence of `counterexampleGame` is unbounded. -/
theorem counterexample_nimValue_unbounded :
    ∀ B : Nat, ∃ m : Nat, B < nimValue counterexampleGame.digit m := by
  intro B
  refine ⟨1 + 2 ^ 24 * 1000 + B * (2 ^ 24 * 1000 ^ 40), ?_⟩
  rw [counterexample_P0_nimValue B]
  have h1 : 1 ≤ 2 ^ 24 := by decide
  have h2 : 1 * (B + 1) ≤ 2 ^ 24 * (B + 1) := Nat.mul_le_mul_right (B + 1) h1
  omega

/-- The nim-sequence of `counterexampleGame` is not eventually periodic. -/
theorem counterexample_not_eventuallyPeriodic :
    ¬ EventuallyPeriodic (nimValue counterexampleGame.digit) :=
  not_eventuallyPeriodic_of_unbounded counterexample_nimValue_unbounded

/-- **Main Theorem (Function-with-Finite-Support Form)**:
There exists a finite octal game whose nim-sequence is not eventually periodic. -/
theorem exists_finite_octal_game_not_eventually_periodic :
    ∃ G : FiniteOctalGame, ¬ EventuallyPeriodic (nimValue G.digit) :=
  ⟨counterexampleGame, counterexample_not_eventuallyPeriodic⟩

/-- Extensionally equal octal digit functions have identical `nimValue` sequences. -/
theorem nimValue_congr {d₁ d₂ : Nat → Fin 8} (heq : ∀ k, d₁ k = d₂ k) :
    ∀ m, nimValue d₁ m = nimValue d₂ m := by
  have hd : d₁ = d₂ := funext heq
  intro m
  rw [hd]

/-- **Main Theorem (Finite Octal Code `List (Fin 8)` Form)**:
There exists a finite list of octal digits `code : List (Fin 8)` representing `0.d_1 d_2 … d_K`
whose single-heap nim-sequence is not eventually periodic. -/
theorem exists_finite_octal_code_not_eventually_periodic :
    ∃ code : List (Fin 8), ¬ EventuallyPeriodic (nimValue (digitOfList code)) := by
  obtain ⟨code, hcode⟩ := exists_list_of_finiteOctalGame counterexampleGame
  refine ⟨code, ?_⟩
  have hseq : nimValue (digitOfList code) = nimValue counterexampleGame.digit :=
    funext (nimValue_congr hcode)
  rw [hseq]
  exact counterexample_not_eventuallyPeriodic

/-- **Disproof of the Open Question**:
Not all finite octal games have eventually periodic nim-sequences. -/
theorem not_all_finite_octal_games_eventually_periodic :
    ¬ ∀ code : List (Fin 8), EventuallyPeriodic (nimValue (digitOfList code)) := by
  intro hall
  obtain ⟨code, hnot⟩ := exists_finite_octal_code_not_eventually_periodic
  exact hnot (hall code)

end Octal
