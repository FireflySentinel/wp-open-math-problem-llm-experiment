module

public import Mathlib

@[expose] public section

/-!
# The vertex colouring game

Alice and Bob alternately colour uncoloured vertices of a graph `G` with colours from `Fin n`.
A move colours an uncoloured vertex `v` with a colour `c` that no neighbour of `v` already has.
The game ends when the player to move has no legal move; Alice wins iff at that moment every
vertex is coloured, otherwise Bob wins.

A position is a partial colouring `f : V → Option (Fin n)` (`none` = uncoloured) together with
the player to move. `AliceWins G n t f` / `BobWins G n t f` say that Alice / Bob has a winning
strategy from position `f` with `t` to move (game trees are finite, so these are inductive).
-/

namespace GameColor

/-- The two players. -/
inductive Player
  | alice
  | bob
  deriving DecidableEq

section Game

variable {V : Type*} [DecidableEq V] (G : SimpleGraph V) (n : ℕ)

/-- In position `f`, colouring `v` with `c` is a legal move. -/
def Legal (f : V → Option (Fin n)) (v : V) (c : Fin n) : Prop :=
  f v = none ∧ ∀ w, G.Adj v w → f w ≠ some c

/-- Alice has a winning strategy from position `f`, player `t` to move. -/
inductive AliceWins : Player → (V → Option (Fin n)) → Prop
  /-- every vertex is coloured: the game is over and Alice has won -/
  | done {t : Player} {f : V → Option (Fin n)} :
      (∀ v, f v ≠ none) → AliceWins t f
  /-- Alice to move: she has a move after which she wins -/
  | alice {f : V → Option (Fin n)} (v : V) (c : Fin n) :
      Legal G n f v c → AliceWins .bob (Function.update f v (some c)) → AliceWins .alice f
  /-- Bob to move: he has a legal move, and after each of them Alice wins -/
  | bob {f : V → Option (Fin n)} :
      (∃ v c, Legal G n f v c) →
      (∀ v c, Legal G n f v c → AliceWins .alice (Function.update f v (some c))) →
      AliceWins .bob f

/-- Bob has a winning strategy from position `f`, player `t` to move. -/
inductive BobWins : Player → (V → Option (Fin n)) → Prop
  /-- some vertex is uncoloured and nobody can move: the game is over and Bob has won -/
  | stuck {t : Player} {f : V → Option (Fin n)} :
      (∃ v, f v = none) → (∀ v c, ¬ Legal G n f v c) → BobWins t f
  /-- Bob to move: he has a move after which he wins -/
  | bob {f : V → Option (Fin n)} (v : V) (c : Fin n) :
      Legal G n f v c → BobWins .alice (Function.update f v (some c)) → BobWins .bob f
  /-- Alice to move: she has a legal move, and after each of them Bob wins -/
  | alice {f : V → Option (Fin n)} :
      (∃ v c, Legal G n f v c) →
      (∀ v c, Legal G n f v c → BobWins .bob (Function.update f v (some c))) →
      BobWins .alice f

/-- The empty position. -/
def empty : V → Option (Fin n) := fun _ => none

/-- With `n` colours, starting from the uncoloured graph with Alice to move, Alice wins. -/
def AliceWinsGame : Prop := AliceWins G n .alice (empty n)

/-- With `n` colours, starting from the uncoloured graph with Alice to move, Bob wins. -/
def BobWinsGame : Prop := BobWins G n .alice (empty n)

/-- `v` is dead in `f`: uncoloured, and no colour is legal for it. -/
def Dead (f : V → Option (Fin n)) (v : V) : Prop :=
  f v = none ∧ ∀ c, ¬ Legal G n f v c

variable {G n}

/-- The two outcomes exclude each other. -/
theorem AliceWins.not_bobWins {t : Player} {f : V → Option (Fin n)}
    (hA : AliceWins G n t f) (hB : BobWins G n t f) : False := by
  induction hA with
  | done hf =>
    cases hB with
    | stuck hu _ => obtain ⟨v, hv⟩ := hu; exact hf v hv
    | bob v c hl _ => exact hf v hl.1
    | alice hex _ => obtain ⟨v, c, hl⟩ := hex; exact hf v hl.1
  | alice v c hl _ ih =>
    cases hB with
    | stuck _ hno => exact hno v c hl
    | alice _ hall => exact ih (hall v c hl)
  | bob hex _ ih =>
    cases hB with
    | stuck _ hno => obtain ⟨v, c, hl⟩ := hex; exact hno v c hl
    | bob v c hl hB' => exact ih v c hl hB'

theorem BobWinsGame.not_aliceWinsGame (h : BobWinsGame G n) : ¬ AliceWinsGame G n :=
  fun hA => hA.not_bobWins h

/-- The uncoloured vertices. -/
def uncol [Fintype V] (f : V → Option (Fin n)) : Finset V :=
  Finset.univ.filter (fun u => f u = none)

theorem card_uncol_update_lt [Fintype V] {f : V → Option (Fin n)} {w : V} (c : Fin n)
    (hw : f w = none) :
    (uncol (Function.update f w (some c))).card < (uncol f).card := by
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · exact ⟨w, by simp [uncol, hw], by simp [uncol]⟩
  · intro u
    simp only [uncol, Finset.mem_filter, Finset.mem_univ, true_and]
    intro hu
    by_cases h : u = w
    · subst h; simp at hu
    · rwa [Function.update_of_ne h] at hu

/-- A dead vertex stays dead after any legal move. -/
theorem Dead.update {f : V → Option (Fin n)} {v w : V} {c : Fin n}
    (hd : Dead G n f v) (hl : Legal G n f w c) :
    Dead G n (Function.update f w (some c)) v := by
  have hwv : v ≠ w := by
    rintro rfl
    exact hd.2 c hl
  refine ⟨by rw [Function.update_of_ne hwv]; exact hd.1, fun c' hl' => hd.2 c' ⟨hd.1, ?_⟩⟩
  intro u hu hfu
  have huw : u ≠ w := by
    rintro rfl
    simp [hl.1] at hfu
  exact hl'.2 u hu (by rw [Function.update_of_ne huw]; exact hfu)

/-- As soon as some vertex is dead, Bob wins (whoever is to move). -/
theorem bobWins_of_dead [Fintype V] {f : V → Option (Fin n)} {v : V}
    (hd : Dead G n f v) (t : Player) : BobWins G n t f := by
  suffices H : ∀ N, ∀ (f : V → Option (Fin n)) (t : Player),
      (uncol f).card ≤ N → Dead G n f v → BobWins G n t f from H _ f t le_rfl hd
  intro N
  induction N with
  | zero =>
    intro f t hN hd
    exfalso
    have hv : v ∈ uncol f := by simp [uncol, hd.1]
    have := Finset.card_pos.mpr ⟨v, hv⟩
    omega
  | succ N ih =>
    intro f t hN hd
    by_cases hmv : ∃ w c, Legal G n f w c
    · have key : ∀ t' w c, Legal G n f w c → BobWins G n t' (Function.update f w (some c)) :=
        fun t' w c hl => ih _ t'
          (by have := card_uncol_update_lt c hl.1; omega) (hd.update hl)
      cases t with
      | alice => exact BobWins.alice hmv (fun w c hl => key _ w c hl)
      | bob =>
        obtain ⟨w, c, hl⟩ := hmv
        exact BobWins.bob w c hl (key _ w c hl)
    · push Not at hmv
      exact BobWins.stuck ⟨v, hd.1⟩ hmv

/-- The game is determined. -/
theorem aliceWins_or_bobWins [Fintype V] (t : Player) (f : V → Option (Fin n)) :
    AliceWins G n t f ∨ BobWins G n t f := by
  classical
  suffices H : ∀ N, ∀ (f : V → Option (Fin n)) (t : Player),
      (uncol f).card ≤ N → AliceWins G n t f ∨ BobWins G n t f from H _ f t le_rfl
  intro N
  induction N with
  | zero =>
    intro f t hN
    left
    refine AliceWins.done (fun v hv => ?_)
    have hv' : v ∈ uncol f := by simp [uncol, hv]
    have := Finset.card_pos.mpr ⟨v, hv'⟩
    omega
  | succ N ih =>
    intro f t hN
    have ih' : ∀ t' w c, Legal G n f w c →
        AliceWins G n t' (Function.update f w (some c)) ∨
          BobWins G n t' (Function.update f w (some c)) :=
      fun t' w c hl => ih _ t' (by have := card_uncol_update_lt c hl.1; omega)
    by_cases hfull : ∀ v, f v ≠ none
    · exact Or.inl (AliceWins.done hfull)
    push Not at hfull
    by_cases hmv : ∃ w c, Legal G n f w c
    · cases t with
      | alice =>
        by_cases hgood : ∃ w c, Legal G n f w c ∧ AliceWins G n .bob (Function.update f w (some c))
        · obtain ⟨w, c, hl, hw⟩ := hgood
          exact Or.inl (AliceWins.alice w c hl hw)
        · push Not at hgood
          refine Or.inr (BobWins.alice hmv (fun w c hl => ?_))
          exact (ih' .bob w c hl).resolve_left (hgood w c hl)
      | bob =>
        by_cases hgood : ∃ w c, Legal G n f w c ∧ BobWins G n .alice (Function.update f w (some c))
        · obtain ⟨w, c, hl, hw⟩ := hgood
          exact Or.inr (BobWins.bob w c hl hw)
        · push Not at hgood
          refine Or.inl (AliceWins.bob hmv (fun w c hl => ?_))
          exact (ih' .alice w c hl).resolve_right (hgood w c hl)
    · push Not at hmv
      exact Or.inr (BobWins.stuck hfull hmv)

end Game

end GameColor
