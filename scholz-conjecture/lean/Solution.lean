module

public import Scholz

/-!
# Proofs of the statements in `Challenge.lean`

Both statements follow from the explicit counterexample `Scholz.n` constructed in `Scholz/Defs.lean`:
`Scholz.additionChainLength_n_le` (`Scholz/S1/Upper.lean`) proves `ℓ(n) ≤ c + K`, and
`Scholz.lowerBound` (`Scholz/Main.lean`) proves `ℓ(2^n - 1) > n - 1 + c + K`, yielding
`Scholz.counterexample` and `Scholz.not_scholz`. The definitions `IsAdditionChain` and
`additionChainLength` in `Scholz/Defs.lean` have the same text as in `Challenge.lean`.
-/

@[expose] public section

namespace ScholzConjecture

theorem not_scholz_conjecture :
    ¬ ∀ (n : ℕ), 0 < n → additionChainLength (2 ^ n - 1) ≤ n - 1 + additionChainLength n :=
  Scholz.not_scholz

theorem exists_counterexample :
    ∃ n : ℕ, 0 < n ∧ n - 1 + additionChainLength n < additionChainLength (2 ^ n - 1) :=
  ⟨Scholz.n, Scholz.n_pos, Scholz.counterexample⟩

end ScholzConjecture
