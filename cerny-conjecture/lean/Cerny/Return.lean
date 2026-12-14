import Cerny.Basic
import Cerny.ShortWord

/-!
# Section 2: return maps on the image of a short word
-/

open Finset

namespace Cerny

variable {Q α : Type*} [Fintype Q] [DecidableEq Q]

/-- Data of Section 2.2: a word v of length at most L whose image R has maximal size up to e
among words of length at most 2L + P; return words are u v with |u| ≤ P. -/
structure Setup (δ : Q → α → Q) where
  L : ℕ
  P : ℕ
  v : List α
  e : ℕ
  hP : Fintype.card Q - 1 ≤ P
  hv : v.length ≤ L
  hdef : ∀ y : List α, y.length ≤ 2 * L + P →
    (img δ univ v).card ≤ (img δ univ y).card + e
  hopt : ∀ y : List α, y.length ≤ L → (img δ univ v).card ≤ (img δ univ y).card

namespace Setup

variable {δ : Q → α → Q} (Su : Setup δ)

/-- The image R = Qv. -/
def R : Finset Q := img δ univ Su.v

/-- m = |R|. -/
def m : ℕ := Su.R.card

/-- B = L + P. -/
def B : ℕ := Su.L + Su.P

lemma run_v_mem (p : Q) : run δ p Su.v ∈ Su.R := run_mem_img (mem_univ p) _

lemma run_ret_mem (p : Q) (u : List α) : run δ p (u ++ Su.v) ∈ Su.R := by
  rw [run_append]; exact Su.run_v_mem _

lemma m_le_card : Su.m ≤ Fintype.card Q := card_le_univ _

lemma img_R (w : List α) : img δ Su.R w = img δ univ (Su.v ++ w) := by
  rw [img_append]; rfl

/-- One return map loses at most e points. -/
lemma ret_loss (u : List α) (hu : u.length ≤ Su.P) :
    Su.m ≤ (img δ Su.R (u ++ Su.v)).card + Su.e := by
  rw [img_R]
  apply Su.hdef
  simp only [List.length_append]
  have := Su.hv
  omega

/-- The image of R under a word of length ≤ h loses at most e points. -/
lemma Ru_loss (u : List α) (hu : u.length ≤ Su.P) :
    Su.m ≤ (img δ Su.R u).card + Su.e := by
  rw [img_R]
  apply Su.hdef
  simp only [List.length_append]
  have := Su.hv
  omega

lemma img_R_subset_R (u : List α) : img δ Su.R (u ++ Su.v) ⊆ Su.R := by
  intro x hx
  obtain ⟨q, -, rfl⟩ := mem_img.1 hx
  exact Su.run_ret_mem q u

lemma R_nonempty [Nonempty Q] : Su.R.Nonempty := img_nonempty univ_nonempty _

/-- Return maps act transitively on R. -/
lemma ret_trans (hsc : StronglyConnected δ) (p q : Q) (hq : q ∈ Su.R) :
    ∃ u : List α, u.length ≤ Su.P ∧ run δ p (u ++ Su.v) = q := by
  obtain ⟨q', -, rfl⟩ := mem_img.1 hq
  obtain ⟨u, hu, hpu⟩ := hsc.short p q'
  exact ⟨u, hu.trans Su.hP, by rw [run_append, hpu]⟩

/-- Every state lies in some image R u with |u| ≤ h. -/
lemma cover (hsc : StronglyConnected δ) [Nonempty Q] (q : Q) :
    ∃ u : List α, u.length ≤ Su.P ∧ q ∈ img δ Su.R u := by
  obtain ⟨p, hp⟩ := Su.R_nonempty
  obtain ⟨u, hu, hpu⟩ := hsc.short p q
  exact ⟨u, hu.trans Su.hP, mem_img.2 ⟨p, hp, hpu⟩⟩

/-- The return maps cannot all permute the blocks of a partition of R with at least two blocks. -/
theorem no_perm_partition (hsc : StronglyConnected δ) (hsync : Synchronizing δ)
    (rel : Q → Q → Prop)
    (hrefl : ∀ x ∈ Su.R, rel x x)
    (hsymm : ∀ x ∈ Su.R, ∀ y ∈ Su.R, rel x y → rel y x)
    (htrans : ∀ x ∈ Su.R, ∀ y ∈ Su.R, ∀ z ∈ Su.R, rel x y → rel y z → rel x z)
    (htwo : ∃ x ∈ Su.R, ∃ y ∈ Su.R, ¬ rel x y)
    (hperm : ∀ u : List α, u.length ≤ Su.P → ∀ x ∈ Su.R, ∀ y ∈ Su.R,
      (rel x y ↔ rel (run δ x (u ++ Su.v)) (run δ y (u ++ Su.v)))) : False := by
  classical
  obtain ⟨x1, hx1, y1, hy1, hxy1⟩ := htwo
  haveI : Nonempty Q := ⟨x1⟩
  let P : Q → Q → Prop := fun x z => z ∈ Su.R ∧ rel x z
  let rep : Q → Q := fun x => Classical.epsilon (P x)
  have rep_spec : ∀ x ∈ Su.R, rep x ∈ Su.R ∧ rel x (rep x) := by
    intro x hx
    have := Classical.epsilon_spec (p := P x) ⟨x, hx, hrefl x hx⟩
    exact this
  have rep_eq : ∀ x ∈ Su.R, ∀ y ∈ Su.R, rel x y → rep x = rep y := by
    intro x hx y hy hxy
    have : P x = P y := by
      funext z
      apply propext
      constructor
      · rintro ⟨hz, hxz⟩; exact ⟨hz, htrans y hy x hx z hz (hsymm x hx y hy hxy) hxz⟩
      · rintro ⟨hz, hyz⟩; exact ⟨hz, htrans x hx y hy z hz hxy hyz⟩
    simp only [rep, this]
  have rel_of_rep : ∀ x ∈ Su.R, ∀ y ∈ Su.R, rep x = rep y → rel x y := by
    intro x hx y hy h
    have h1 := (rep_spec x hx).2
    have h2 := (rep_spec y hy).2
    rw [h] at h1
    exact htrans x hx _ (rep_spec y hy).1 y hy h1 (hsymm y hy _ (rep_spec y hy).1 h2)
  let A : Finset Q := Su.R.image rep
  have hA_sub : ∀ a ∈ A, a ∈ Su.R ∧ rep a = a := by
    intro a ha
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 ha
    exact ⟨(rep_spec x hx).1, (rep_eq x hx _ (rep_spec x hx).1 (rep_spec x hx).2).symm⟩
  have hA2 : 2 ≤ A.card := by
    have hne : rep x1 ≠ rep y1 := fun h => hxy1 (rel_of_rep x1 hx1 y1 hy1 h)
    have : ({rep x1, rep y1} : Finset Q) ⊆ A := by
      intro z hz
      simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact Finset.mem_image_of_mem _ hx1
      · exact Finset.mem_image_of_mem _ hy1
    calc 2 = ({rep x1, rep y1} : Finset Q).card := (card_pair hne).symm
      _ ≤ A.card := card_le_card this
  let W : Finset Q := univ.filter (fun q => run δ q Su.v ∈ Su.R ∧ rel (run δ q Su.v) x1)
  obtain ⟨u, hu0, hcard⟩ := short_word δ hsync A W hA2
  have hu : u.length ≤ Su.P := hu0.trans Su.hP
  apply hcard
  rw [Finset.card_eq_one]
  -- the induced map on representatives
  let φ : Q → Q := fun a => rep (run δ a (u ++ Su.v))
  have hφA : ∀ a ∈ A, φ a ∈ A := fun a _ => Finset.mem_image_of_mem _ (Su.run_ret_mem a u)
  have hφinj : Set.InjOn φ A := by
    intro a ha a' ha' h
    have hr := rel_of_rep _ (Su.run_ret_mem a u) _ (Su.run_ret_mem a' u) h
    have := (hperm u hu a (hA_sub a ha).1 a' (hA_sub a' ha').1).2 hr
    calc a = rep a := (hA_sub a ha).2.symm
      _ = rep a' := rep_eq a (hA_sub a ha).1 a' (hA_sub a' ha').1 this
      _ = a' := (hA_sub a' ha').2
  have hsurj := Finset.surj_on_of_inj_on_of_card_le (s := A) (t := A) (fun a ha => φ a)
    (fun a ha => hφA a ha) (fun a a' ha ha' h => hφinj ha ha' h) le_rfl
  obtain ⟨a0, ha0, hφa0⟩ := hsurj (rep x1) (Finset.mem_image_of_mem _ hx1)
  refine ⟨a0, ?_⟩
  ext a
  simp only [mem_filter, mem_singleton, W, mem_univ, true_and, ← run_append]
  constructor
  · rintro ⟨ha, -, hrel⟩
    have h0 : rel (run δ a0 (u ++ Su.v)) x1 :=
      rel_of_rep _ (Su.run_ret_mem a0 u) _ hx1 hφa0.symm
    have hr : rel (run δ a (u ++ Su.v)) (run δ a0 (u ++ Su.v)) :=
      htrans _ (Su.run_ret_mem a u) _ hx1 _ (Su.run_ret_mem a0 u) hrel
        (hsymm _ (Su.run_ret_mem a0 u) _ hx1 h0)
    have := (hperm u hu a (hA_sub a ha).1 a0 (hA_sub a0 ha0).1).2 hr
    calc a = rep a := (hA_sub a ha).2.symm
      _ = rep a0 := rep_eq a (hA_sub a ha).1 a0 (hA_sub a0 ha0).1 this
      _ = a0 := (hA_sub a0 ha0).2
  · rintro rfl
    exact ⟨ha0, Su.run_ret_mem a u, rel_of_rep _ (Su.run_ret_mem a u) _ hx1 hφa0.symm⟩

end Setup

/-- Images of a subset lose at most the points outside it. -/
lemma card_img_le_add_sdiff {δ : Q → α → Q} {X R : Finset Q} (hXR : X ⊆ R) (w : List α) :
    (img δ R w).card ≤ (img δ X w).card + (R \ X).card := by
  have : R = X ∪ (R \ X) := (union_sdiff_of_subset hXR).symm
  calc (img δ R w).card = (img δ X w ∪ img δ (R \ X) w).card := by
        conv_lhs => rw [this]
        rw [img_union]
    _ ≤ (img δ X w).card + (img δ (R \ X) w).card := card_union_le _ _
    _ ≤ (img δ X w).card + (R \ X).card := by
        have := card_img_le (δ := δ) (R \ X) w; omega

/-- Points with at least two preimages are few. -/
lemma card_multi_le {δ : Q → α → Q} (R : Finset Q) (w : List α) (M : Finset Q)
    (hM : ∀ y ∈ M, ∃ x ∈ R, ∃ x' ∈ R, x ≠ x' ∧ run δ x w = y ∧ run δ x' w = y) :
    M.card + (img δ R w).card ≤ R.card := by
  classical
  -- choose for each y in M a second preimage different from a fixed section
  have hsec : ∀ y ∈ img δ R w, ∃ x ∈ R, run δ x w = y := fun y hy => mem_img.1 hy
  choose! s hsR hsy using hsec
  have hMimg : M ⊆ img δ R w := by
    intro y hy
    obtain ⟨x, hx, -, -, -, hxy, -⟩ := hM y hy
    exact mem_img.2 ⟨x, hx, hxy⟩
  have hM2 : ∀ y ∈ M, ∃ x ∈ R, x ≠ s y ∧ run δ x w = y := by
    intro y hy
    obtain ⟨x, hx, x', hx', hne, hxy, hx'y⟩ := hM y hy
    by_cases h : x = s y
    · exact ⟨x', hx', fun h' => hne (h.trans h'.symm), hx'y⟩
    · exact ⟨x, hx, h, hxy⟩
  choose! t htR hts hty using hM2
  have hdisj : Disjoint ((img δ R w).image s) (M.image t) := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨y', hy', hty'⟩ := Finset.mem_image.1 hx'
    have e1 : run δ (s y) w = y := hsy y hy
    have e2 : run δ (t y') w = y' := hty y' hy'
    rw [hty'] at e2
    have : y = y' := e1.symm.trans e2
    subst this
    exact hts y hy' hty'
  have hinj_s : Set.InjOn s (img δ R w) := by
    intro y hy y' hy' h
    rw [← hsy y hy, ← hsy y' hy', h]
  have hinj_t : Set.InjOn t M := by
    intro y hy y' hy' h
    rw [← hty y hy, ← hty y' hy', h]
  have hsub : (img δ R w).image s ∪ M.image t ⊆ R := by
    intro x hx
    rcases Finset.mem_union.1 hx with hx | hx
    · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx; exact hsR y hy
    · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx; exact htR y hy
  have := card_le_card hsub
  rw [card_union_of_disjoint hdisj, card_image_of_injOn hinj_s, card_image_of_injOn hinj_t] at this
  omega

/-- Images of two disjoint subsets intersect in few points. -/
lemma card_inter_img_disjoint {δ : Q → α → Q} {R X1 X2 : Finset Q} (h1 : X1 ⊆ R) (h2 : X2 ⊆ R)
    (hd : Disjoint X1 X2) (w : List α) :
    (img δ X1 w ∩ img δ X2 w).card + (img δ R w).card ≤ R.card := by
  apply card_multi_le R w
  intro y hy
  obtain ⟨x, hx, hxy⟩ := mem_img.1 (mem_inter.1 hy).1
  obtain ⟨x', hx', hx'y⟩ := mem_img.1 (mem_inter.1 hy).2
  refine ⟨x, h1 hx, x', h2 hx', ?_, hxy, hx'y⟩
  rintro rfl
  exact Finset.disjoint_left.1 hd hx hx'

end Cerny
