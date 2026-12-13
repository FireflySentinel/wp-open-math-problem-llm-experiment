module

public import Mathlib
public import GrahamPebbling.Sec56.Defs

@[expose] public section

/-! 关于 Data 的基本量：选中行的标记数 T、所占空列 W0、引理 (6) 的左端。 -/

open Finset

namespace Pebbling.Sec56
namespace Data

set_option linter.unusedSectionVars false

variable {α β : Type*} [DecidableEq α] [DecidableEq β] (D : Data α β)

/-- 行在 I 中的标记 -/
def marksIn (I : Finset β) : Finset (β × α) := D.Mk.filter (fun x => x.1 ∈ I)

/-- T = Σ_{q∈I} k_q -/
def T (I : Finset β) : ℕ := (D.marksIn I).card

/-- I 中各行的标记所占的空列 -/
def W0 (I : Finset β) : Finset α := D.Us.filter (fun p => ∃ q ∈ I, (q, p) ∈ D.Mk)

def w0 (I : Finset β) : ℕ := (D.W0 I).card

/-- (6) 的左端：3.999T − 3i − w₀ − (i − |U| + w₀)₊ -/
def lhs6 (I : Finset β) : ℚ :=
  3999 / 1000 * (D.T I : ℚ) - 3 * I.card - D.w0 I - max 0 ((I.card : ℚ) - D.Us.card + D.w0 I)

lemma T_eq_sum (I : Finset β) : D.T I = ∑ q ∈ I, D.kq q := by
  unfold T marksIn kq
  rw [card_eq_sum_card_fiberwise (f := Prod.fst) (s := D.Mk.filter (fun x => x.1 ∈ I)) (t := I)
    (by intro x hx; simp only [mem_coe, coe_filter, mem_filter, Set.mem_setOf_eq] at hx ⊢; exact hx.2)]
  refine sum_congr rfl fun q hq => ?_
  congr 1
  ext x; simp only [mem_filter]
  constructor
  · rintro ⟨⟨h1, _⟩, h2⟩; exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨⟨h1, h2 ▸ hq⟩, h2⟩

lemma T_J : D.T D.J = D.Mk.card := by
  unfold T marksIn
  rw [filter_true_of_mem]
  intro x hx
  exact (mem_product.1 (D.Mk_sub hx)).1

lemma Mk_card_eq_sum : D.Mk.card = ∑ q ∈ D.J, D.kq q := by
  rw [← D.T_J, D.T_eq_sum]

lemma kq_two {q : β} (hq : q ∈ D.J) : 2 ≤ D.kq q := by
  obtain ⟨p1, p2, hne, h1, h2⟩ := D.J_two q hq
  unfold kq
  have hsub : ({(q, p1), (q, p2)} : Finset (β × α)) ⊆ D.Mk.filter (fun x => x.1 = q) := by
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl <;> simp [*]
  have hc : ({(q, p1), (q, p2)} : Finset (β × α)).card = 2 := by
    rw [card_pair]
    intro h; exact hne (Prod.ext_iff.1 h).2
  exact hc ▸ card_le_card hsub

lemma card_J_le : D.J.card ≤ y := (card_le_card D.J_sub).trans_eq D.card_R

lemma W0_sub_image (I : Finset β) : D.W0 I ⊆ (D.marksIn I).image Prod.snd := by
  intro p hp
  obtain ⟨-, q, hq, hm⟩ := mem_filter.1 hp
  exact mem_image.2 ⟨(q, p), mem_filter.2 ⟨hm, hq⟩, rfl⟩

lemma w0_le_T (I : Finset β) : D.w0 I ≤ D.T I :=
  (card_le_card (D.W0_sub_image I)).trans card_image_le

lemma W0_sub_Us (I : Finset β) : D.W0 I ⊆ D.Us := filter_subset _ _

lemma w0_le_U (I : Finset β) : D.w0 I ≤ D.Us.card := card_le_card (D.W0_sub_Us I)

lemma W0_mono {I I' : Finset β} (h : I ⊆ I') : D.W0 I ⊆ D.W0 I' := by
  intro p hp
  obtain ⟨hpU, q, hq, hm⟩ := mem_filter.1 hp
  exact mem_filter.2 ⟨hpU, q, h hq, hm⟩

lemma w0_mono {I I' : Finset β} (h : I ⊆ I') : D.w0 I ≤ D.w0 I' := card_le_card (D.W0_mono h)

lemma w0_insert (q : β) (I : Finset β) : D.w0 (insert q I) ≤ D.w0 I + D.kq q := by
  have hsub : D.W0 (insert q I) ⊆ D.W0 I ∪ (D.Mk.filter (fun x => x.1 = q)).image Prod.snd := by
    intro p hp
    obtain ⟨hpU, q', hq', hm⟩ := mem_filter.1 hp
    rcases mem_insert.1 hq' with rfl | hq'
    · exact mem_union_right _ (mem_image.2 ⟨(q', p), mem_filter.2 ⟨hm, rfl⟩, rfl⟩)
    · exact mem_union_left _ (mem_filter.2 ⟨hpU, q', hq', hm⟩)
  calc D.w0 (insert q I) ≤ (D.W0 I ∪ (D.Mk.filter (fun x => x.1 = q)).image Prod.snd).card :=
        card_le_card hsub
    _ ≤ D.w0 I + ((D.Mk.filter (fun x => x.1 = q)).image Prod.snd).card := card_union_le _ _
    _ ≤ D.w0 I + D.kq q := by unfold kq; gcongr; exact card_image_le

lemma T_insert {q : β} {I : Finset β} (h : q ∉ I) : D.T (insert q I) = D.T I + D.kq q := by
  rw [D.T_eq_sum, D.T_eq_sum, sum_insert h, add_comm]

lemma lhs6_insert {q : β} {I : Finset β} (h : q ∉ I) :
    D.lhs6 I + 1999 / 1000 * (D.kq q : ℚ) - 4 ≤ D.lhs6 (insert q I) := by
  have h1 := D.w0_insert q I
  have h2 := D.w0_mono (subset_insert q I)
  have h1q : (D.w0 (insert q I) : ℚ) ≤ D.w0 I + D.kq q := by exact_mod_cast h1
  have h2q : (D.w0 I : ℚ) ≤ D.w0 (insert q I) := by exact_mod_cast h2
  unfold lhs6
  rw [D.T_insert h, card_insert_of_notMem h]
  push_cast
  have hk : (0 : ℚ) ≤ D.kq q := by positivity
  have hmax : max 0 ((I.card : ℚ) + 1 - D.Us.card + D.w0 (insert q I)) ≤
      max 0 ((I.card : ℚ) - D.Us.card + D.w0 I) + 1 + D.kq q := by
    apply max_le
    · have := le_max_left (0 : ℚ) ((I.card : ℚ) - D.Us.card + D.w0 I); linarith
    · have := le_max_right (0 : ℚ) ((I.card : ℚ) - D.Us.card + D.w0 I); linarith
  linarith

lemma lhs6_union {I : Finset β} (B : Finset β) (hd : Disjoint I B) :
    D.lhs6 I + ∑ q ∈ B, (1999 / 1000 * (D.kq q : ℚ) - 4) ≤ D.lhs6 (I ∪ B) := by
  induction B using Finset.induction_on with
  | empty => simp
  | @insert q B hqB ih =>
    have hd' : Disjoint I B := disjoint_of_subset_right (subset_insert _ _) hd
    have hqI : q ∉ I ∪ B := by
      rw [mem_union, not_or]
      exact ⟨fun h => (disjoint_left.1 hd) h (mem_insert_self _ _), hqB⟩
    have := D.lhs6_insert hqI
    rw [union_insert, sum_insert hqB]
    linarith [ih hd']

lemma lhs6_ge (I : Finset β) : 2999 / 1000 * (D.T I : ℚ) - 4 * I.card ≤ D.lhs6 I := by
  have h1 : (D.w0 I : ℚ) ≤ D.T I := by exact_mod_cast D.w0_le_T I
  have h2 : (D.w0 I : ℚ) ≤ D.Us.card := by exact_mod_cast D.w0_le_U I
  have h0 : (0 : ℚ) ≤ I.card := by positivity
  have hmax : max 0 ((I.card : ℚ) - D.Us.card + D.w0 I) ≤ I.card :=
    max_le h0 (by linarith)
  unfold lhs6; linarith

lemma E_q : (D.E : ℚ) = (D.Mk.card : ℚ) - D.J.card := by
  unfold E; push_cast; ring

end Data
end Pebbling.Sec56
