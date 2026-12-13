module

public import GrahamPebbling

/-!
# Proofs of the statements in `Challenge.lean`

Both statements follow from `PebblingLean.main_theorem` in `GrahamPebbling/Final.lean`. The
definitions of Formal Conjectures used by the statements are in `GrahamPebbling/FC.lean`, with the
same text as in `Challenge.lean`.
-/

@[expose] public section

namespace PebblingNumberConjecture

theorem not_pebbling_number_conjecture :
    ¬ ∀ {V W : Type} [DecidableEq V] [Fintype V] [Fintype W] [DecidableEq W]
      (G : SimpleGraph V) (H : SimpleGraph W), G.Connected → H.Connected →
      PebblingNumber (G □ H) ≤ PebblingNumber G * PebblingNumber H :=
  PebblingLean.main_theorem.1

theorem exists_counterexample_K2 :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (H : SimpleGraph W) (D : ℕ), H.Connected ∧
      PebblingNumber (⊤ : SimpleGraph (Fin 2)) = 2 ∧ PebblingNumber H = 2 ^ D ∧
      2 ^ (D + 1) < PebblingNumber ((⊤ : SimpleGraph (Fin 2)) □ H) :=
  PebblingLean.main_theorem.2

end PebblingNumberConjecture
