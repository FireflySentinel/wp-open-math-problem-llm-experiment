import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic
import Mathlib.GroupTheory.Sylow

/-!
# Statements: Difference Sets, Lander's Conjecture, and FLSS Question 6.8

This module gives the standalone mathematical definitions and theorem statements:
- `IsDifferenceSet` (multiplicative groups) and `IsAddDifferenceSet` (additive groups);
- `IsHadamardDifferenceSet`;
- `LanderConjecture` (and its stronger nontrivial and universe-polymorphic variants);
- `FLSSQuestion6_8` (Feng–Leung–Schmidt–Smith 2014, Question 6.8).
-/

namespace Lander

/-- A subset `D` of a finite group `G` is a `(v, k, λ)`-difference set (where `v = |G|`) if
`|D| = k` and every non-identity element `g ∈ G` has exactly `λ` representations `x * y⁻¹ = g`
with `x, y ∈ D`. -/
def IsDifferenceSet {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (D : Finset G) (k lam : ℕ) : Prop :=
  D.card = k ∧ ∀ g : G, g ≠ 1 → ((D ×ˢ D).filter (fun p => p.1 * p.2⁻¹ = g)).card = lam

/-- Additive version of `IsDifferenceSet`: `|D| = k` and every nonzero `g ∈ G` has exactly `λ`
representations `x - y = g` with `x, y ∈ D`. -/
def IsAddDifferenceSet {G : Type*} [AddGroup G] [Fintype G] [DecidableEq G]
    (D : Finset G) (k lam : ℕ) : Prop :=
  D.card = k ∧ ∀ g : G, g ≠ 0 → ((D ×ˢ D).filter (fun p => p.1 - p.2 = g)).card = lam

/-- A Hadamard (Menon) difference set with parameter `u` has parameters
`(4u², 2u² - u, u² - u)` and order `n = u²`. -/
def IsHadamardDifferenceSet {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (D : Finset G) (u : ℕ) : Prop :=
  Fintype.card G = 4 * u ^ 2 ∧ IsDifferenceSet D (2 * u ^ 2 - u) (u ^ 2 - u)

/-- Transport an additive difference set on `G` to a multiplicative difference set on
`Multiplicative G`. -/
theorem isDifferenceSet_map_ofAdd {G : Type*} [AddGroup G] [Fintype G] [DecidableEq G]
    {D : Finset G} {k lam : ℕ} (hD : IsAddDifferenceSet D k lam) :
    IsDifferenceSet (D.map Multiplicative.ofAdd.toEmbedding) k lam := by
  classical
  refine ⟨by simpa using hD.1, ?_⟩
  intro g hg
  have hne : Multiplicative.toAdd g ≠ 0 := by
    intro h0
    apply hg
    simpa using congrArg Multiplicative.ofAdd h0
  have hcard := hD.2 (Multiplicative.toAdd g) hne
  rw [← hcard]
  refine Finset.card_bij (fun p _ => (Multiplicative.toAdd p.1, Multiplicative.toAdd p.2)) ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_map,
      Equiv.coe_toEmbedding] at hp ⊢
    rcases hp with ⟨⟨⟨a, ha, rfl⟩, ⟨b, hb, rfl⟩⟩, hmul⟩
    refine ⟨⟨ha, hb⟩, ?_⟩
    have hmul' := congrArg Multiplicative.toAdd hmul
    simpa [sub_eq_add_neg] using hmul'
  · intro p₁ _ p₂ _ h
    ext
    · exact Multiplicative.toAdd.injective (congrArg Prod.fst h)
    · exact Multiplicative.toAdd.injective (congrArg Prod.snd h)
  · intro q hq
    simp only [Finset.mem_filter, Finset.mem_product] at hq
    refine ⟨(Multiplicative.ofAdd q.1, Multiplicative.ofAdd q.2), ?_, by simp⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_map, Equiv.coe_toEmbedding]
    refine ⟨⟨⟨q.1, hq.1.1, rfl⟩, ⟨q.2, hq.1.2, rfl⟩⟩, ?_⟩
    apply Multiplicative.toAdd.injective
    simpa [sub_eq_add_neg] using hq.2

/-- Transport a difference set along a group isomorphism `e : G₁ ≃* G₂`. -/
theorem isDifferenceSet_map_mulEquiv {G₁ G₂ : Type*}
    [Group G₁] [Fintype G₁] [DecidableEq G₁]
    [Group G₂] [Fintype G₂] [DecidableEq G₂]
    (e : G₁ ≃* G₂) {D : Finset G₁} {k lam : ℕ} (hD : IsDifferenceSet D k lam) :
    IsDifferenceSet (D.map e.toEquiv.toEmbedding) k lam := by
  classical
  refine ⟨by simpa using hD.1, ?_⟩
  intro g hg
  have hne : e.symm g ≠ 1 := by
    intro h1
    apply hg
    simpa using congrArg e h1
  have hcard := hD.2 (e.symm g) hne
  rw [← hcard]
  refine Finset.card_bij (fun p _ => (e.symm p.1, e.symm p.2)) ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_map,
      Equiv.coe_toEmbedding] at hp ⊢
    rcases hp with ⟨⟨⟨a, ha, ha'⟩, ⟨b, hb, hb'⟩⟩, hmul⟩
    have ha'' : e.symm p.1 = a := by rw [← ha']; exact e.symm_apply_apply a
    have hb'' : e.symm p.2 = b := by rw [← hb']; exact e.symm_apply_apply b
    refine ⟨⟨ha'' ▸ ha, hb'' ▸ hb⟩, ?_⟩
    have hmul' := congrArg e.symm hmul
    simpa [map_mul, map_inv] using hmul'
  · intro p₁ _ p₂ _ h
    ext
    · exact e.symm.injective (congrArg Prod.fst h)
    · exact e.symm.injective (congrArg Prod.snd h)
  · intro q hq
    simp only [Finset.mem_filter, Finset.mem_product] at hq
    refine ⟨(e q.1, e q.2), ?_, by simp⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_map,
      Equiv.coe_toEmbedding]
    refine ⟨⟨⟨q.1, hq.1.1, rfl⟩, ⟨q.2, hq.1.2, rfl⟩⟩, ?_⟩
    rw [← map_inv, ← map_mul, hq.2, e.apply_symm_apply]

/-- **Lander's Conjecture** (Lander 1983, *Symmetric Designs*, p. 224):
if a finite abelian group `G` of order `v` contains a difference set of positive order
`n = k - λ`, and a prime `p` divides both `v` and `n`, then the Sylow `p`-subgroup of `G`
is not cyclic. -/
def LanderConjecture : Prop :=
  ∀ (G : Type) [CommGroup G] [Fintype G] [DecidableEq G]
    (D : Finset G) (k lam p : ℕ),
    IsDifferenceSet D k lam →
    lam < k →
    Nat.Prime p →
    p ∣ Fintype.card G →
    p ∣ (k - lam) →
    ∀ P : Sylow p G, ¬ IsCyclic P

/-- Stronger-hypothesis form of Lander's conjecture additionally requiring `1 < k < |G| / 2`
and `0 < lam`. Refuting this form immediately refutes `LanderConjecture`. -/
def LanderConjectureNontrivial : Prop :=
  ∀ (G : Type) [CommGroup G] [Fintype G] [DecidableEq G]
    (D : Finset G) (k lam p : ℕ),
    IsDifferenceSet D k lam →
    1 < k →
    k < Fintype.card G / 2 →
    0 < lam →
    lam < k →
    Nat.Prime p →
    p ∣ Fintype.card G →
    p ∣ (k - lam) →
    ∀ P : Sylow p G, ¬ IsCyclic P

/-- Universe-polymorphic form of Lander's conjecture. -/
def LanderConjectureUniv.{u} : Prop :=
  ∀ (G : Type u) [CommGroup G] [Fintype G] [DecidableEq G]
    (D : Finset G) (k lam p : ℕ),
    IsDifferenceSet D k lam →
    lam < k →
    Nat.Prime p →
    p ∣ Fintype.card G →
    p ∣ (k - lam) →
    ∀ P : Sylow p G, ¬ IsCyclic P

/-- **Feng–Leung–Schmidt–Smith (2014), Question 6.8**:
Does there exist a Hadamard difference set in any group `C₉ × H`, where `H` is an abelian
group of order `2^(2a)` with `a ≥ 4`? -/
def FLSSQuestion6_8 : Prop :=
  ∃ (a : ℕ) (H : Type) (_ : CommGroup H) (_ : Fintype H) (_ : DecidableEq H)
    (D : Finset (Multiplicative (ZMod 9) × H)),
    4 ≤ a ∧
    Fintype.card H = 2 ^ (2 * a) ∧
    IsHadamardDifferenceSet D (3 * 2 ^ (a - 1))

end Lander
