module

public import Mathlib.Data.List.Sort
public import Mathlib.Order.Lattice.Nat

/-!
# A counterexample to the Scholz conjecture on addition chains

An *addition chain* for a positive integer `n` is a strictly increasing sequence
`1 = a₀ < a₁ < ⋯ < aᵣ = n` in which every term after the first is the sum of two (not necessarily
distinct) earlier terms. Its *length* is `r`, the number of addition steps, and `ℓ(n)` denotes the
smallest length of an addition chain ending at `n`. Scholz (*Aufgabe 253*, Jahresber. Deutsch.
Math.-Verein. 47 (1937), 2. Abteilung, 41–42) conjectured that `ℓ(2^n - 1) ≤ n - 1 + ℓ(n)` for
every positive integer `n`.

This file states that the conjecture is false.

The definitions below (`IsAdditionChain`, `additionChainLength`) are copied verbatim from the
Formal Conjectures project (`google-deepmind/formal-conjectures`, file
`FormalConjecturesForMathlib/NumberTheory/AdditionChain.lean`, Apache-2.0).

* `ScholzConjecture.not_scholz_conjecture`: the negation of the Formal Conjectures statement
  `ScholzConjecture.scholz_conjecture`.
* `ScholzConjecture.exists_counterexample`: there is a positive integer `n` with
  `n - 1 + ℓ(n) < ℓ(2^n - 1)`.
-/

@[expose] public section

/-- An *addition chain* is a strictly increasing sequence
`1 = a₀ < a₁ < ⋯ < aᵣ` in which every entry after the first is the sum of two
(not necessarily distinct) earlier entries.

`IsAdditionChain c` asserts that the list `c` is such a chain: it starts at `1`, is
strictly increasing, and every entry other than `1` is a sum of two entries of `c`. -/
def IsAdditionChain (c : List ℕ) : Prop :=
  c.head? = some 1 ∧
  c.Pairwise (· < ·) ∧
  ∀ x ∈ c, x ≠ 1 → ∃ y ∈ c, ∃ z ∈ c, x = y + z

/-- The *length* `ℓ(n)` of `n`: the minimal number of addition steps (the number of
entries minus one) over all addition chains ending at `n`. -/
noncomputable def additionChainLength (n : ℕ) : ℕ :=
  sInf { r | ∃ c : List ℕ, IsAdditionChain c ∧ c.getLast? = some n ∧ c.length = r + 1 }

namespace ScholzConjecture

/-- **The Scholz conjecture is false.** It is not true that
`ℓ(2^n - 1) ≤ n - 1 + ℓ(n)` for every positive integer `n`. The statement under the negation is
the Formal Conjectures theorem `ScholzConjecture.scholz_conjecture`. -/
theorem not_scholz_conjecture :
    ¬ ∀ (n : ℕ), 0 < n → additionChainLength (2 ^ n - 1) ≤ n - 1 + additionChainLength n := by
  sorry

/-- **A counterexample to the Scholz conjecture.** There is a positive integer `n` such that
`ℓ(2^n - 1) > n - 1 + ℓ(n)`. -/
theorem exists_counterexample :
    ∃ n : ℕ, 0 < n ∧ n - 1 + additionChainLength n < additionChainLength (2 ^ n - 1) := by
  sorry

end ScholzConjecture
