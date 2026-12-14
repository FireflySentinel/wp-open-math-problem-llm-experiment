import OneThird.Gap

/-!
# The contradiction hypothesis and the labelling by height

`HQ`: in every pair of distinct elements one of the two orders has probability at most
`q = 6141/20000`.  Under `HQ` the heights are distinct and their order is a linear extension.
-/

open Finset

namespace OneThird

open scoped Classical

variable {α : Type} [DecidableEq α]

namespace FP

variable (P : FP α)

/-- The contradiction hypothesis with `q = 6141/20000`. -/
def HQ : Prop :=
  ∀ a ∈ P.S, ∀ b ∈ P.S, a ≠ b → P.prec a b ≤ 6141/20000 ∨ P.prec b a ≤ 6141/20000

theorem h_lt_of_lt {x y : α} (hx : x ∈ P.S) (hy : y ∈ P.S) (hxy : P.lt x y) : P.h x < P.h y := by
  unfold h Ex
  apply div_lt_div_of_pos_right _ P.e_pos_real
  apply Finset.sum_lt_sum_of_nonempty P.ext_nonempty
  intro l hl
  exact_mod_cast P.rk_lt_rk hl hx hy hxy

theorem lab_incomp_symm {x y : α} (h : P.Incomp x y) : P.Incomp y x :=
  ⟨h.2.1, h.1, h.2.2.1.symm, h.2.2.2.2, h.2.2.2.1⟩

/-- The minority order of an incomparable pair is the one against the heights. -/
theorem orient (I : Inputs) (hHQ : P.HQ) {x y : α} (h : P.Incomp x y) (hh : P.h x < P.h y) :
    P.pn x y ≤ 6141/20000 := by
  rcases hHQ x h.1 y h.2.1 h.2.2.1 with h1 | h1
  · have h2 : P.pn y x ≤ 6141/20000 := by rw [P.pn_eq_prec]; exact h1
    have := (P.gap_incomp I (P.lab_incomp_symm h) h2).1
    linarith
  · rw [P.pn_eq_prec]; exact h1

theorem h_ne (I : Inputs) (hHQ : P.HQ) {x y : α} (hx : x ∈ P.S) (hy : y ∈ P.S) (hxy : x ≠ y) :
    P.h x ≠ P.h y := by
  by_cases h1 : P.lt x y
  · exact ne_of_lt (P.h_lt_of_lt hx hy h1)
  by_cases h2 : P.lt y x
  · exact ne_of_gt (P.h_lt_of_lt hy hx h2)
  have hinc : P.Incomp x y := ⟨hx, hy, hxy, h1, h2⟩
  rcases hHQ x hx y hy hxy with h3 | h3
  · have h4 : P.pn y x ≤ 6141/20000 := by rw [P.pn_eq_prec]; exact h3
    have := (P.gap_incomp I (P.lab_incomp_symm hinc) h4).1
    intro he; linarith
  · have h4 : P.pn x y ≤ 6141/20000 := by rw [P.pn_eq_prec]; exact h3
    have := (P.gap_incomp I hinc h4).1
    intro he; linarith

/-- A labelling `v 1, …, v n` of the elements by strictly increasing height. -/
structure Lab where
  v : ℕ → α
  mem : ∀ i, 1 ≤ i → i ≤ P.S.card → v i ∈ P.S
  surj : ∀ a ∈ P.S, ∃ i, 1 ≤ i ∧ i ≤ P.S.card ∧ v i = a
  mono : ∀ i j, 1 ≤ i → i < j → j ≤ P.S.card → P.h (v i) < P.h (v j)

/-- The labelling exists as soon as the ambient type has an element. -/
theorem Lab.exists_of_elem (I : Inputs) (hHQ : P.HQ) (a0 : α) : Nonempty P.Lab := by
  have hinj : Set.InjOn P.h P.S := fun x hx y hy hxy => by
    by_contra hne
    exact P.h_ne I hHQ hx hy hne hxy
  have hcard : (P.S.image P.h).card = P.S.card := Finset.card_image_of_injOn hinj
  set e := (P.S.image P.h).orderEmbOfFin hcard with he
  have hmemT : ∀ k : Fin P.S.card, ∃ a ∈ P.S, P.h a = e k := fun k => by
    have := (P.S.image P.h).orderEmbOfFin_mem hcard k
    rw [Finset.mem_image] at this
    exact this
  let v : ℕ → α := fun i => if hi : 1 ≤ i ∧ i ≤ P.S.card then
      Classical.choose (hmemT ⟨i - 1, by omega⟩) else a0
  have hv : ∀ i (hi1 : 1 ≤ i) (hi2 : i ≤ P.S.card),
      v i ∈ P.S ∧ P.h (v i) = e ⟨i - 1, by omega⟩ := by
    intro i hi1 hi2
    have hi : 1 ≤ i ∧ i ≤ P.S.card := ⟨hi1, hi2⟩
    simp only [v, dif_pos hi]
    exact Classical.choose_spec (hmemT ⟨i - 1, by omega⟩)
  refine ⟨⟨v, fun i h1 h2 => (hv i h1 h2).1, ?_, ?_⟩⟩
  · intro a ha
    have hT : P.h a ∈ Set.range e := by
      rw [he, Finset.range_orderEmbOfFin]
      exact Finset.mem_coe.2 (Finset.mem_image_of_mem _ ha)
    obtain ⟨k, hk⟩ := hT
    refine ⟨k.1 + 1, by omega, by omega, ?_⟩
    obtain ⟨hv1, hv2⟩ := hv (k.1 + 1) (by omega) (by omega)
    apply hinj hv1 ha
    rw [hv2, ← hk]
    congr 1
  · intro i j hi hij hj
    rw [(hv i hi (by omega)).2, (hv j (by omega) hj).2]
    apply e.strictMono
    show i - 1 < j - 1
    omega

theorem Lab.exists_of (I : Inputs) (hHQ : P.HQ) (hne : P.S.Nonempty) : Nonempty P.Lab :=
  Lab.exists_of_elem P I hHQ hne.choose

namespace Lab

variable {P} (L : P.Lab)

/-- Heights by label, with `h₀ = 0` and `h_{n+1} = n + 1`. -/
noncomputable def H (i : ℕ) : ℝ :=
  if i = 0 then 0 else if i ≤ P.S.card then P.h (L.v i) else P.S.card + 1

theorem H_zero : L.H 0 = 0 := by simp [H]

theorem H_of_le {i : ℕ} (h1 : 1 ≤ i) (h2 : i ≤ P.S.card) : L.H i = P.h (L.v i) := by
  unfold H; rw [if_neg (by omega), if_pos h2]

theorem H_top : L.H (P.S.card + 1) = P.S.card + 1 := by
  simp [H]

theorem inj {i j : ℕ} (hi : 1 ≤ i) (hi' : i ≤ P.S.card) (hj : 1 ≤ j) (hj' : j ≤ P.S.card)
    (h : L.v i = L.v j) : i = j := by
  rcases Nat.lt_trichotomy i j with hij | hij | hij
  · have := L.mono i j hi hij hj'
    rw [h] at this
    exact absurd this (lt_irrefl _)
  · exact hij
  · have := L.mono j i hj hij hi'
    rw [h] at this
    exact absurd this (lt_irrefl _)

theorem lt_of_lt {i j : ℕ} (hi : 1 ≤ i) (hi' : i ≤ P.S.card) (hj : 1 ≤ j) (hj' : j ≤ P.S.card)
    (h : P.lt (L.v i) (L.v j)) : i < j := by
  have h1 := P.h_lt_of_lt (L.mem i hi hi') (L.mem j hj hj') h
  by_contra hji
  push_neg at hji
  rcases lt_or_eq_of_le hji with hji | hji
  · have := L.mono j i hj hji hi'
    linarith
  · subst hji
    exact lt_irrefl _ h1

theorem minority (I : Inputs) (hHQ : P.HQ) {i j : ℕ} (hi : 1 ≤ i) (hij : i < j)
    (hj : j ≤ P.S.card) : P.prec (L.v j) (L.v i) ≤ 6141/20000 := by
  have hvi := L.mem i hi (by omega)
  have hvj := L.mem j (by omega) hj
  have hm := L.mono i j hi hij hj
  by_cases h1 : P.lt (L.v i) (L.v j)
  · rw [P.prec_eq_zero_of_lt hvj hvi h1]
    norm_num
  by_cases h2 : P.lt (L.v j) (L.v i)
  · have := P.h_lt_of_lt hvj hvi h2
    linarith
  have hne : L.v i ≠ L.v j := fun he => by
    rw [he] at hm
    exact lt_irrefl _ hm
  rw [← P.pn_eq_prec]
  exact P.orient I hHQ ⟨hvi, hvj, hne, h1, h2⟩ hm

theorem v_one_min (hn : 1 ≤ P.S.card) : P.IsMin (L.v 1) := by
  refine ⟨L.mem 1 le_rfl hn, fun z hz hlt => ?_⟩
  obtain ⟨k, hk1, hk2, rfl⟩ := L.surj z hz
  have := L.lt_of_lt hk1 hk2 le_rfl hn hlt
  omega

theorem v_last_max (hn : 1 ≤ P.S.card) : ∀ z ∈ P.S, ¬ P.lt (L.v P.S.card) z := by
  intro z hz hlt
  obtain ⟨k, hk1, hk2, rfl⟩ := L.surj z hz
  have := L.lt_of_lt hn le_rfl hk1 hk2 hlt
  omega

/-- The gap bounds (3), (5) between consecutive labels, including the artificial endpoints. -/
theorem gap (I : Inputs) (hHQ : P.HQ) (i : ℕ) (hi : i ≤ P.S.card) :
    8112/10000 ≤ L.H (i + 1) - L.H i ∧
    (1 ≤ i → GapFor (L.H (i + 1) - L.H i) (P.w (L.v i)) (1 / P.pf (L.v i))) ∧
    (i + 1 ≤ P.S.card →
      GapFor (L.H (i + 1) - L.H i) (P.w (L.v (i + 1))) (1 / P.pf (L.v (i + 1)))) := by
  have gf : ∀ a ∈ P.S, ∀ d : ℝ, P.w a ≤ d → 8112/10000 ≤ d ∧ GapFor d (P.w a) (1 / P.pf a) :=
    fun a ha d hd => ⟨by linarith [P.w_ge_one ha], GapFor_of_ge (P.w_ge_one ha) (P.w_ge ha) hd⟩
  rcases Nat.eq_zero_or_pos i with hi0 | hi0
  · subst hi0
    rcases Nat.eq_zero_or_pos P.S.card with hn | hn
    · have hH1 : L.H (0 + 1) = 1 := by
        unfold H
        rw [if_neg (by omega), if_neg (by omega), hn]
        norm_num
      refine ⟨?_, fun h => absurd h (by omega), fun h => absurd h (by omega)⟩
      rw [hH1, L.H_zero]
      norm_num
    · have hmin := L.v_one_min hn
      have hH1 : L.H (0 + 1) = P.w (L.v 1) := by
        rw [L.H_of_le le_rfl hn, P.h_eq_w_of_min hmin]
      rw [hH1, L.H_zero, sub_zero]
      obtain ⟨g1, g2⟩ := gf _ hmin.1 _ le_rfl
      exact ⟨g1, fun h => absurd h (by omega), fun _ => g2⟩
  · rcases lt_or_eq_of_le hi with hlt | hieq
    · have hvi := L.mem i hi0 (by omega)
      have hvj := L.mem (i + 1) (by omega) hlt
      rw [L.H_of_le hi0 hi, L.H_of_le (by omega) hlt]
      have hm := L.mono i (i + 1) hi0 (by omega) hlt
      by_cases h1 : P.lt (L.v i) (L.v (i + 1))
      · obtain ⟨g1, g2⟩ := P.gap_lt hvi hvj h1
        obtain ⟨a1, a2⟩ := gf _ hvi _ g1
        exact ⟨a1, fun _ => a2, fun _ => (gf _ hvj _ g2).2⟩
      by_cases h2 : P.lt (L.v (i + 1)) (L.v i)
      · have := P.h_lt_of_lt hvj hvi h2
        linarith
      have hne : L.v i ≠ L.v (i + 1) := fun he => by
        rw [he] at hm
        exact lt_irrefl _ hm
      have hinc : P.Incomp (L.v i) (L.v (i + 1)) := ⟨hvi, hvj, hne, h1, h2⟩
      obtain ⟨g1, -, g3, g4⟩ := P.gap_incomp I hinc (P.orient I hHQ hinc hm)
      exact ⟨g1, fun _ => g3, fun _ => g4⟩
    · subst hieq
      have hvn := L.mem _ hi0 le_rfl
      have hmax := L.v_last_max hi0
      rw [L.H_of_le hi0 le_rfl, L.H_top, P.w_eq_of_max hvn hmax]
      obtain ⟨a1, a2⟩ := gf _ hvn _ le_rfl
      exact ⟨a1, fun _ => a2, fun h => absurd h (by omega)⟩

/-- The third inequality of (3) between consecutive labels when they are incomparable. -/
theorem gap_ell (I : Inputs) (hHQ : P.HQ) {i : ℕ} (hi : 1 ≤ i) (hi' : i + 1 ≤ P.S.card)
    (hinc : P.Incomp (L.v i) (L.v (i + 1))) :
    48/100 + 1807/10000 * P.ell (L.v i) (L.v (i + 1)) ≤ L.H (i + 1) - L.H i := by
  rw [L.H_of_le hi (by omega), L.H_of_le (by omega) hi']
  have hm := L.mono i (i + 1) hi (by omega) hi'
  exact (P.gap_incomp I hinc (P.orient I hHQ hinc hm)).2.1

theorem H_sub_ge (I : Inputs) (hHQ : P.HQ) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ P.S.card + 1) :
    8112/10000 * ((j : ℝ) - i) ≤ L.H j - L.H i := by
  induction j, hij using Nat.le_induction with
  | base => simp
  | succ k hik ih =>
    have h1 := ih (by omega)
    have h2 := (L.gap I hHQ k (by omega)).1
    push_cast
    linarith

end Lab

end FP

end OneThird
