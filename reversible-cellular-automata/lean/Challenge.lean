module

public import Mathlib.Algebra.Group.Pi.Basic
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Logic.Equiv.Defs

@[expose] public section

/-!
# A three-dimensional reversible cellular automaton that is not locally reversible

Toffoli and Margolus (1990, Conjecture 8.1) conjectured that every reversible cellular automaton
is structurally reversible, i.e., can be expressed as a uniform composition of invertible finite
primitives without auxiliary state variables. Kari (1996) formalized this via block permutations
and partial shifts after grouping cells into rectangular blocks, proved it in dimensions one and
two, and asked whether it holds in dimension three or higher (Kari 1996, Conjecture 5.3; Kari
2018, Problem 3).

Conventions. A 3D configuration over an alphabet `A` is a function `(Fin 3 → ℤ) → A`.
* `IsCellularAutomaton F`: there exist a finite neighbourhood `N : Finset (Fin 3 → ℤ)` and a local
  rule `f : (N → A) → A` such that `F c ξ = f (fun ν => c (ξ + ν.1))` for all `c` and `ξ`.
* `IsReversibleCA F`: `F` is a cellular automaton with a two-sided inverse `G` that is also a
  cellular automaton.
* `groupConfig n`: groups cells of `ℤ³` into rectangular blocks of size `n 0 × n 1 × n 2` via
  `groupConfig n c ζ ρ = c (fun i => (n i : ℤ) * ζ i + (ρ i : ℤ))`.
* `IsBlockPermutation G`: given positive periods `m : Fin 3 → ℕ`, a finite set
  `D : Finset (Fin 3 → ℤ)` whose translates `D + m ⊙ κ` (`κ ∈ ℤ³`) partition `ℤ³`, and a
  permutation `π` of `B^D`, `G` applies `π` independently to every block `D + m ⊙ κ`.
* `IsPartialShift G`: given a finite track index `ι`, track alphabets `T : ι → Type`, a bijection
  `χ : B ≃ ∀ i, T i`, and shift vectors `v : ι → Fin 3 → ℤ`, `G` shifts each track `i`
  independently by `v i`.
* `IsLocallyReversible F`: there exist positive block sizes `n : Fin 3 → ℕ` and a finite list of
  maps on the grouped configuration space, each a block permutation or a partial shift, whose
  composition equals `F` conjugated by `groupConfig n`.

* `ReversibleCellularAutomata.exists_non_locally_reversible_3d_ca`: there exist a finite nonempty
  alphabet `A` and a reversible 3D cellular automaton `F` on `A^{ℤ³}` that is not locally
  reversible.
-/

namespace ReversibleCellularAutomata

/-- A 3D cellular automaton on an alphabet `A`: a map on `A^{ℤ³}` given by a finite neighbourhood
`N ⊂ ℤ³` and a local rule `f : (N → A) → A`. -/
def IsCellularAutomaton {A : Type*} (F : ((Fin 3 → ℤ) → A) → ((Fin 3 → ℤ) → A)) : Prop :=
  ∃ (N : Finset (Fin 3 → ℤ)) (f : (N → A) → A),
    ∀ (c : (Fin 3 → ℤ) → A) (ξ : Fin 3 → ℤ),
      F c ξ = f (fun ν => c (ξ + ν.1))

/-- A 3D cellular automaton is reversible if it has a two-sided inverse that is also a 3D cellular
automaton. -/
def IsReversibleCA {A : Type*} (F : ((Fin 3 → ℤ) → A) → ((Fin 3 → ℤ) → A)) : Prop :=
  IsCellularAutomaton F ∧
  ∃ G : ((Fin 3 → ℤ) → A) → ((Fin 3 → ℤ) → A),
    IsCellularAutomaton G ∧ Function.LeftInverse G F ∧ Function.RightInverse G F

/-- Grouping cells of `ℤ³` into rectangular blocks of size `n 0 × n 1 × n 2`:
`groupConfig n c ζ ρ = c (i ↦ n i * ζ i + ρ i)`. -/
def groupConfig {A : Type*} (n : Fin 3 → ℕ) (c : (Fin 3 → ℤ) → A) :
    (Fin 3 → ℤ) → ((∀ i : Fin 3, Fin (n i)) → A) :=
  fun ζ ρ => c (fun i => (n i : ℤ) * ζ i + (ρ i : ℤ))

/-- A block permutation of `B^{ℤ³}`: given positive periods `m : Fin 3 → ℕ`, a finite set
`D ⊂ ℤ³` whose translates `D + m ⊙ κ` (`κ ∈ ℤ³`) partition `ℤ³`, and a permutation `π` of `B^D`,
`G` applies `π` independently to every block `D + m ⊙ κ`. -/
def IsBlockPermutation {B : Type*}
    (G : ((Fin 3 → ℤ) → B) → ((Fin 3 → ℤ) → B)) : Prop :=
  ∃ (m : Fin 3 → ℕ) (_ : ∀ i, 0 < m i) (D : Finset (Fin 3 → ℤ))
    (_ : Function.Bijective (fun p : (Fin 3 → ℤ) × D =>
      fun i : Fin 3 => (m i : ℤ) * p.1 i + p.2.1 i))
    (π : (D → B) ≃ (D → B)),
    ∀ (c : (Fin 3 → ℤ) → B) (κ : Fin 3 → ℤ) (ρ : D),
      G c (fun i => (m i : ℤ) * κ i + ρ.1 i) =
        π (fun ρ' => c (fun i => (m i : ℤ) * κ i + ρ'.1 i)) ρ

/-- A partial shift of `B^{ℤ³}`: given a finite track index `ι`, track alphabets `T : ι → Type`,
a bijection `χ : B ≃ ∀ i, T i`, and shift vectors `v : ι → ℤ³`, `G` shifts each track `i`
independently by `v i`. -/
def IsPartialShift {B : Type}
    (G : ((Fin 3 → ℤ) → B) → ((Fin 3 → ℤ) → B)) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (T : ι → Type) (χ : B ≃ ∀ i, T i) (v : ι → Fin 3 → ℤ),
    ∀ (c : (Fin 3 → ℤ) → B) (ξ : Fin 3 → ℤ) (i : ι),
      χ (G c ξ) i = χ (c (ξ + v i)) i

/-- A map `F` on `A^{ℤ³}` is locally reversible if, after grouping cells into rectangular blocks
of some size `n 0 × n 1 × n 2` (`n i ≥ 1`), the grouped map `F^{[n]}` is a finite composition of
block permutations and partial shifts. -/
def IsLocallyReversible {A : Type}
    (F : ((Fin 3 → ℤ) → A) → ((Fin 3 → ℤ) → A)) : Prop :=
  ∃ (n : Fin 3 → ℕ) (_ : ∀ i, 0 < n i)
    (Gs : List (((Fin 3 → ℤ) → (∀ i : Fin 3, Fin (n i)) → A) →
                ((Fin 3 → ℤ) → (∀ i : Fin 3, Fin (n i)) → A))),
    (∀ G ∈ Gs, IsBlockPermutation G ∨ IsPartialShift G) ∧
    ∀ c, groupConfig n (F c) = Gs.foldr (fun G acc => G ∘ acc) id (groupConfig n c)

/-- **Counterexample to local reversibility in dimension three.** There exist a finite nonempty
alphabet `A` and a reversible 3D cellular automaton `F` on `A^{ℤ³}` that is not locally
reversible. -/
theorem exists_non_locally_reversible_3d_ca :
    ∃ (A : Type) (_ : Fintype A) (_ : Nonempty A)
      (F : ((Fin 3 → ℤ) → A) → ((Fin 3 → ℤ) → A)),
      IsReversibleCA F ∧ ¬ IsLocallyReversible F := by
  sorry

end ReversibleCellularAutomata
