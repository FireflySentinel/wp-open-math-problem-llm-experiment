import Mathlib

/-!
# Finite strict posets and uniform random linear extensions

A finite strict partial order is a ground set `S : Finset α` with a strict order `lt`.
A linear extension is a duplicate-free list of the elements of `S` in which no element
appears after one of its strict successors.  Ranks are 1-based.
-/

open Finset

namespace OneThird

open scoped Classical

/-- A finite strict partial order on a ground set `S ⊆ α`. -/
structure FP (α : Type*) where
  S : Finset α
  lt : α → α → Prop
  irrefl : ∀ a, ¬ lt a a
  trans : ∀ {a b c}, lt a b → lt b c → lt a c

variable {α : Type*} [DecidableEq α]

/-- 1-based rank of `a` in the list `l`. -/
def rk (l : List α) (a : α) : ℕ := l.idxOf a + 1

namespace FP

variable (P : FP α)

/-- `l` lists the elements of `P` once each, compatibly with the order. -/
def IsExt (l : List α) : Prop :=
  l.Nodup ∧ (∀ x, x ∈ l ↔ x ∈ P.S) ∧ l.Pairwise (fun a b => ¬ P.lt b a)

/-- The finite set of linear extensions. -/
noncomputable def ext : Finset (List α) :=
  P.S.toList.permutations.toFinset.filter P.IsExt

/-- Number of linear extensions `e(P)`. -/
noncomputable def e : ℕ := P.ext.card

/-- Number of linear extensions satisfying `E`. -/
noncomputable def cnt (E : List α → Prop) : ℕ := (P.ext.filter E).card

/-- Probability of `E` for a uniform linear extension. -/
noncomputable def Pr (E : List α → Prop) : ℝ := (P.cnt E : ℝ) / P.e

/-- Expectation of `X` for a uniform linear extension. -/
noncomputable def Ex (X : List α → ℝ) : ℝ := (∑ l ∈ P.ext, X l) / P.e

/-- Induced order on a ground set `T` (normally `T ⊆ P.S`). -/
def restrict (T : Finset α) : FP α := ⟨T, P.lt, P.irrefl, P.trans⟩

/-- The dual (reversed) order. -/
def dual : FP α := ⟨P.S, fun a b => P.lt b a, fun a => P.irrefl a, fun h1 h2 => P.trans h2 h1⟩

/-- Two distinct incomparable elements of `P`. -/
def Incomp (a b : α) : Prop := a ∈ P.S ∧ b ∈ P.S ∧ a ≠ b ∧ ¬ P.lt a b ∧ ¬ P.lt b a

/-- Strict predecessors `D_a`. -/
noncomputable def below (a : α) : Finset α := P.S.filter (fun z => P.lt z a)

/-- Strict successors `U_a`. -/
noncomputable def above (a : α) : Finset α := P.S.filter (fun z => P.lt a z)

/-- Rank of the last predecessor of `a` in `l` (`0` if there is none). -/
noncomputable def T (a : α) (l : List α) : ℕ := (P.below a).sup (rk l)

/-- Rank of the first successor of `a` in `l` (`n+1` if there is none). -/
noncomputable def Su (a : α) (l : List α) : ℕ :=
  (insert (P.S.card + 1) ((P.above a).image (rk l))).min' (insert_nonempty _ _)

/-- Height (expected rank) `h_a`. -/
noncomputable def h (a : α) : ℝ := P.Ex (fun l => (rk l a : ℝ))

/-- Vanguard probability `p_a = Pr(f(a) = T_a + 1)`. -/
noncomputable def pf (a : α) : ℝ := P.Pr (fun l => rk l a = P.T a l + 1)

/-- Expected waiting time `w_a = E(f(a) - T_a)`. -/
noncomputable def w (a : α) : ℝ := P.Ex (fun l => (rk l a : ℝ) - P.T a l)

/-- `Pr(a ◁ b)`: `a` comes before `b`. -/
noncomputable def prec (a b : α) : ℝ := P.Pr (fun l => rk l a < rk l b)

/-- Down-closed subsets of `P.S`. -/
def IsIdeal (J : Finset α) : Prop := J ⊆ P.S ∧ ∀ a ∈ J, ∀ z ∈ P.S, P.lt z a → z ∈ J

/-- Minimal elements. -/
def IsMin (a : α) : Prop := a ∈ P.S ∧ ∀ z ∈ P.S, ¬ P.lt z a

/-- `π_a(J)`: probability that `a` comes first in a uniform extension of `P \ J`. -/
noncomputable def pi (a : α) (J : Finset α) : ℝ :=
  (P.restrict (P.S \ J)).Pr (fun l => l.head? = some a)

/-- `ρ_J(T)`: probability that a uniform extension of the subposet `J` ends in `T`. -/
noncomputable def rho (J T : Finset α) : ℝ :=
  (P.restrict J).Pr (fun l => ∃ x ∈ T, l.getLast? = some x)

end FP

/-- The rank difference `D = f(b) - f(a)`. -/
def dif (a b : α) (l : List α) : ℤ := (rk l b : ℤ) - rk l a

/-- The strict order of a finite partial order, on the whole type. -/
def ofPO (β : Type*) [PartialOrder β] [Fintype β] : FP β :=
  ⟨Finset.univ, (· < ·), lt_irrefl, lt_trans⟩

end OneThird
