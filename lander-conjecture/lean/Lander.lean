import Lander.Statement
import Lander.Group
import Lander.Fourier
import Lander.Construction
import Lander.CellTable
import Lander.MainProof

/-!
# Counterexample to Lander's Conjecture and Affirmative Answer to FLSS Question 6.8

This root module assembles the complete machine-checked proof that **Lander's conjecture is false**:

- In the finite abelian group `G = C₉ × C₈³ × C₂⁵` of order `v = 147456 = 3² · 2¹⁴`,
  there exists a `(147456, 73536, 36672)` Hadamard difference set `D` of order
  `n = 73536 - 36672 = 36864 = 3² · 2¹²`.
- The prime `p = 3` divides both `v` and `n`, while every Sylow `3`-subgroup of `G`
  is cyclic (isomorphic to `C₉`).
- This simultaneously gives an affirmative answer to Question 6.8 of
  Feng–Leung–Schmidt–Smith (2014), with `a = 7` and `|H| = 2¹⁴`.

## Module Architecture

1. `Lander.Statement`: Definitions of `IsDifferenceSet`, `IsHadamardDifferenceSet`,
   `LanderConjecture`, `LanderConjectureNontrivial`, `LanderConjectureUniv`, and `FLSSQuestion6_8`.
2. `Lander.Group`: The group `G = C₉ × C₈³ × C₂⁵`, `sylow3_cyclic`, coset decomposition
   `Cell × Offset ≃ GAdd`, character algebra on `A = 4C₈³ × C₂⁵`, and bit identities for `Q`-shifts.
3. `Lander.Fourier`: Explicit characters on `GAdd`, orthogonality, Formula (1),
   the `L`/`N`/`Q` spectral norm lemmas, and the Section 5 Fourier difference-set criterion.
4. `Lander.Construction`: Closed-form 256-packet construction (`pktFormula`) over `𝔽₈` and row 2.
5. `Lander.CellTable`: Radix-indexed cell grouping (504 single `±2` cells, 72 four-term `±1` cells)
   and the 792-atom bijection verified in Lean's kernel via `decide`.
6. `Lander.MainProof`: Pointwise `±2` theorem (`F_pm2`), flat spectrum (`fourier_F_norm`,
   `fourier_F_zero`), and the resulting difference set `D`.
-/

namespace Lander

/-- **Main Counterexample Theorem.**
In the finite abelian group `G = C₉ × C₈³ × C₂⁵`, the subset `D` is a
`(147456, 73536, 36672)` Hadamard difference set of order `n = 36864 = 3² · 2¹²`,
`3` divides both `|G|` and `n`, and every Sylow `3`-subgroup of `G` is cyclic. -/
theorem lander_counterexample :
    Fintype.card G = 147456 ∧
    IsDifferenceSet D 73536 36672 ∧
    IsHadamardDifferenceSet D 192 ∧
    Nat.Prime 3 ∧
    3 ∣ Fintype.card G ∧
    3 ∣ (73536 - 36672) ∧
    (∀ P : Sylow 3 G, IsCyclic P) := by
  refine ⟨card_G, D_isDifferenceSet, ?_, by decide, ?_, by decide, sylow3_cyclic⟩
  · refine ⟨by rw [card_G]; decide, ?_⟩
    simpa using D_isDifferenceSet
  · rw [card_G]; decide

/-- **Disproof of Lander's Conjecture (nontrivial form with `1 < k < |G|/2` and `0 < λ < k`).** -/
theorem not_lander_conjecture_nontrivial : ¬ LanderConjectureNontrivial := by
  intro hLander
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  obtain ⟨P⟩ := (inferInstance : Nonempty (Sylow 3 G))
  have hnot := hLander G D 73536 36672 3 D_isDifferenceSet
    (by decide)
    (by rw [card_G]; decide)
    (by decide)
    (by decide)
    (by decide)
    (by rw [card_G]; decide)
    (by decide)
    P
  exact hnot (sylow3_cyclic P)

/-- **Disproof of Lander's Conjecture** (Lander 1983, *Symmetric Designs*, p. 224). -/
theorem not_lander_conjecture : ¬ LanderConjecture := by
  intro hLander
  apply not_lander_conjecture_nontrivial
  intro G' _ _ _ D' k lam p hD _ _ _ hlt hp hdv hdn P
  exact hLander G' D' k lam p hD hlt hp hdv hdn P

/-- **Universe-polymorphic disproof of Lander's Conjecture.** -/
theorem not_lander_conjecture_univ.{u} : ¬ LanderConjectureUniv.{u} := by
  intro hLander
  let e : G ≃* ULift.{u} G :=
    { toFun := ULift.up
      invFun := ULift.down
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl }
  have hcard : Fintype.card (ULift.{u} G) = 147456 := by
    rw [Fintype.card_ulift, card_G]
  have hD : IsDifferenceSet (D.map e.toEquiv.toEmbedding) 73536 36672 :=
    isDifferenceSet_map_mulEquiv e D_isDifferenceSet
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  obtain ⟨P⟩ := (inferInstance : Nonempty (Sylow 3 (ULift.{u} G)))
  have hcyc : IsCyclic P := by
    let Q : Subgroup G := P.toSubgroup.map e.symm.toMonoidHom
    have hQ : IsPGroup 3 Q := P.isPGroup'.map e.symm.toMonoidHom
    obtain ⟨S, hQS⟩ := hQ.exists_le_sylow
    have hS : IsCyclic S := sylow3_cyclic S
    let f : P →* S :=
      { toFun := fun g => ⟨e.symm g.1, hQS ⟨g.1, g.2, rfl⟩⟩
        map_one' := Subtype.ext (map_one e.symm)
        map_mul' := fun a b => Subtype.ext (map_mul e.symm a.1 b.1) }
    have hf : Function.Injective f := by
      intro a b hab
      apply Subtype.ext
      exact e.symm.injective (congrArg Subtype.val hab)
    exact isCyclic_of_injective f hf
  exact hLander (ULift.{u} G) (D.map e.toEquiv.toEmbedding) 73536 36672 3 hD
    (by decide) (by decide) (by rw [hcard]; decide) (by decide) P hcyc

/-- **Affirmative Answer to Feng–Leung–Schmidt–Smith (2014), Question 6.8.**
There exists a Hadamard difference set in `C₉ × H` where `H = C₈³ × C₂⁵` is an abelian group
of order `2^(2·7)` (`a = 7 ≥ 4`). -/
theorem flss_question_6_8 : FLSSQuestion6_8 := by
  refine ⟨7, H, inferInstance, inferInstance, inferInstance,
    D.map G_mulEquiv_prod.toEquiv.toEmbedding, by decide, ?_, ?_⟩
  · rw [card_H]; decide
  · refine ⟨?_, ?_⟩
    · rw [Fintype.card_prod, Fintype.card_multiplicative, ZMod.card, card_H]; decide
    · simpa using isDifferenceSet_map_mulEquiv G_mulEquiv_prod D_isDifferenceSet

end Lander
