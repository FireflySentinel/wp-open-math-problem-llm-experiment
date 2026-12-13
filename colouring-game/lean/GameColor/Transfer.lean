module

public import GameColor.Game
public import GameColor.BlockGame

@[expose] public section

/-!
# From a block game to the whole game

A block is the image of an injective map `ι : W → V`. If every neighbour of a block vertex outside
the block is already coloured, the colours available to a block vertex from outside never change
again; `Λ a` records them. A winning strategy for Bob in the block game `BWin` (where Alice may
also move outside the block, i.e. pass) then gives a winning strategy in the whole game.
-/

namespace GameColor

open Function

/-- `true` (Bob to move in `BWin`) ↦ Bob, `false` ↦ Alice. -/
def turnOf : Bool → Player
  | true => .bob
  | false => .alice

section Transfer

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {n : ℕ}
variable {W : Type*} [DecidableEq W]

/-- The global position `F` restricts to the block position `g` through `ι`; every neighbour
outside the block of a block vertex is coloured; `Λ a` is exactly the set of colours not used on
the outside neighbours of `ι a`. -/
structure Matches (G : SimpleGraph V) (ι : W → V) (Λ : W → Finset (Fin n))
    (g : W → Option (Fin n)) (F : V → Option (Fin n)) : Prop where
  agree : ∀ a, F (ι a) = g a
  outside_col : ∀ a u, u ∉ Set.range ι → G.Adj (ι a) u → F u ≠ none
  lam : ∀ a c, c ∈ Λ a ↔ ∀ u, u ∉ Set.range ι → G.Adj (ι a) u → F u ≠ some c

theorem Matches.update_in {ι : W → V} (hι : Injective ι) {Λ : W → Finset (Fin n)}
    {g : W → Option (Fin n)} {F : V → Option (Fin n)} (hm : Matches G ι Λ g F) (v : W)
    (c : Fin n) : Matches G ι Λ (update g v (some c)) (update F (ι v) (some c)) where
  agree a := by
    by_cases h : a = v
    · subst h; simp
    · rw [update_of_ne h, update_of_ne (hι.ne h)]; exact hm.agree a
  outside_col a u hu hadj := by
    have : u ≠ ι v := fun h => hu ⟨v, h.symm⟩
    rw [update_of_ne this]; exact hm.outside_col a u hu hadj
  lam a c' := by
    rw [hm.lam a c']
    refine forall_congr' fun u => imp_congr_right fun hu => imp_congr_right fun _ => ?_
    have : u ≠ ι v := fun h => hu ⟨v, h.symm⟩
    rw [update_of_ne this]

omit [DecidableEq W] in
theorem Matches.update_out {ι : W → V} {Λ : W → Finset (Fin n)}
    {g : W → Option (Fin n)} {F : V → Option (Fin n)} (hm : Matches G ι Λ g F) {w : V}
    (hw : w ∉ Set.range ι) (hFw : F w = none) (c : Fin n) :
    Matches G ι Λ g (update F w (some c)) where
  agree a := by
    have : ι a ≠ w := fun h => hw ⟨a, h⟩
    rw [update_of_ne this]; exact hm.agree a
  outside_col a u hu hadj := by
    by_cases h : u = w
    · subst h; simp
    · rw [update_of_ne h]; exact hm.outside_col a u hu hadj
  lam a c' := by
    rw [hm.lam a c']
    refine forall_congr' fun u => imp_congr_right fun hu => forall_congr' fun hadj => ?_
    have : u ≠ w := by
      rintro rfl
      exact hm.outside_col a u hu hadj hFw
    rw [update_of_ne this]

theorem BWin.exists_none {Adj : W → W → Prop} {Λ : W → Finset (Fin n)}
    {g : W → Option (Fin n)} {b : Bool} (hw : BWin Adj Λ g b) : ∃ a, g a = none := by
  induction hw with
  | dead v hv _ => exact ⟨v, hv⟩
  | bob v _ hv _ _ _ _ => exact ⟨v, hv⟩
  | alice _ _ ih _ => exact ih

/-- Bob's block strategy is a strategy in the whole game. -/
theorem bobWins_of_bwin [Fintype V] {ι : W → V} (hι : Injective ι) {Adj : W → W → Prop}
    (hAdj : ∀ a b, Adj a b ↔ G.Adj (ι a) (ι b)) {Λ : W → Finset (Fin n)}
    {g : W → Option (Fin n)} {b : Bool} (hw : BWin Adj Λ g b) :
    ∀ F, Matches G ι Λ g F → BobWins G n (turnOf b) F := by
  induction hw with
  | dead v hv hdead =>
    intro F hm
    refine bobWins_of_dead (v := ι v) ⟨by rw [hm.agree]; exact hv, fun c hl => ?_⟩ _
    by_cases hc : c ∈ Λ v
    · obtain ⟨w, hvw, hw⟩ := hdead c hc
      exact hl.2 (ι w) ((hAdj v w).1 hvw) (by rw [hm.agree]; exact hw)
    · rw [hm.lam] at hc
      push Not at hc
      obtain ⟨u, hu, hadj, hFu⟩ := hc
      exact hl.2 u hadj hFu
  | bob v c hv hc hfree _ ih =>
    intro F hm
    have hl : Legal G n F (ι v) c := by
      refine ⟨by rw [hm.agree]; exact hv, fun w hw => ?_⟩
      by_cases hr : w ∈ Set.range ι
      · obtain ⟨a, rfl⟩ := hr
        rw [hm.agree]; exact hfree a ((hAdj v a).2 hw)
      · exact (hm.lam v c).1 hc w hr hw
    exact BobWins.bob (ι v) c hl (ih _ (hm.update_in hι v c))
  | @alice f hpass _ ihpass ihmoves =>
    intro F hm
    obtain ⟨a, ha⟩ := hpass.exists_none
    by_cases hmv : ∃ w c, Legal G n F w c
    · refine BobWins.alice hmv (fun w c hl => ?_)
      by_cases hr : w ∈ Set.range ι
      · obtain ⟨a', rfl⟩ := hr
        have h1 : f a' = none := by rw [← hm.agree]; exact hl.1
        have h2 : c ∈ Λ a' := (hm.lam a' c).2 fun u _ hadj => hl.2 u hadj
        have h3 : ∀ b, Adj a' b → f b ≠ some c := fun b hab => by
          rw [← hm.agree]; exact hl.2 (ι b) ((hAdj a' b).1 hab)
        exact ihmoves a' c h1 h2 h3 _ (hm.update_in hι a' c)
      · exact ihpass _ (hm.update_out hr hl.1 c)
    · push Not at hmv
      exact BobWins.stuck ⟨ι a, by rw [hm.agree]; exact ha⟩ hmv

end Transfer

end GameColor
