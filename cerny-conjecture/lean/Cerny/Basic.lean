import Mathlib

/-!
# Basic definitions: deterministic automata acting on the right
-/

open Finset

namespace Cerny

variable {Q α : Type*}

/-- The state reached from q after reading the word w (words act on the right). -/
def run (δ : Q → α → Q) (q : Q) (w : List α) : Q := w.foldl δ q

@[simp] lemma run_nil (δ : Q → α → Q) (q : Q) : run δ q [] = q := rfl

@[simp] lemma run_cons (δ : Q → α → Q) (q : Q) (a : α) (w : List α) :
    run δ q (a :: w) = run δ (δ q a) w := rfl

lemma run_append (δ : Q → α → Q) (q : Q) (u w : List α) :
    run δ q (u ++ w) = run δ (run δ q u) w := by
  simp [run, List.foldl_append]

@[simp] lemma run_singleton (δ : Q → α → Q) (q : Q) (a : α) : run δ q [a] = δ q a := rfl

lemma run_concat (δ : Q → α → Q) (q : Q) (u : List α) (a : α) :
    run δ q (u ++ [a]) = δ (run δ q u) a := by
  rw [run_append]; rfl

/-- w is a reset word: it sends all states to one state. -/
def IsReset (δ : Q → α → Q) (w : List α) : Prop := ∀ p q, run δ p w = run δ q w

/-- The automaton is synchronizing. -/
def Synchronizing (δ : Q → α → Q) : Prop := ∃ w, IsReset δ w

/-- The automaton is strongly connected. -/
def StronglyConnected (δ : Q → α → Q) : Prop := ∀ p q : Q, ∃ w : List α, run δ p w = q

lemma IsReset.append_left {δ : Q → α → Q} {w : List α} (h : IsReset δ w) (u : List α) :
    IsReset δ (u ++ w) := by
  intro p q; rw [run_append, run_append]; exact h _ _

lemma IsReset.append_right {δ : Q → α → Q} {w : List α} (h : IsReset δ w) (u : List α) :
    IsReset δ (w ++ u) := by
  intro p q; rw [run_append, run_append, h p q]

section Fintype

variable [Fintype Q]

/-- Any reachable state is reachable by a word of length at most |Q| - 1. -/
lemma reach_short (δ : Q → α → Q) (p q : Q) (w : List α) (hw : run δ p w = q) :
    ∃ w' : List α, w'.length ≤ Fintype.card Q - 1 ∧ run δ p w' = q := by
  induction' hlen : w.length using Nat.strong_induction_on with N ih generalizing w
  by_cases hN : N ≤ Fintype.card Q - 1
  · exact ⟨w, hlen ▸ hN, hw⟩
  · push_neg at hN
    have hcard : Fintype.card Q < Fintype.card (Fin (w.length + 1)) := by
      simp only [Fintype.card_fin]; omega
    obtain ⟨i, j, hij, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt
      (fun i : Fin (w.length + 1) => run δ p (w.take i)) hcard
    have key : ∀ i j : Fin (w.length + 1), i < j → run δ p (w.take i) = run δ p (w.take j) →
        ∃ w' : List α, w'.length ≤ Fintype.card Q - 1 ∧ run δ p w' = q := by
      intro i j hij heq
      have hj : (j : ℕ) ≤ w.length := Nat.lt_succ_iff.mp j.isLt
      refine ih (w.take i ++ w.drop j).length ?_ (w.take i ++ w.drop j) ?_ rfl
      · simp only [List.length_append, List.length_take, List.length_drop]
        have : (i : ℕ) < j := hij
        omega
      · rw [run_append, heq, ← run_append, List.take_append_drop, hw]
    rcases lt_or_gt_of_ne hij with h | h
    · exact key i j h heq
    · exact key j i h heq.symm

lemma StronglyConnected.short {δ : Q → α → Q} (h : StronglyConnected δ) (p q : Q) :
    ∃ w : List α, w.length ≤ Fintype.card Q - 1 ∧ run δ p w = q := by
  obtain ⟨w, hw⟩ := h p q
  exact reach_short δ p q w hw

end Fintype

section Img

variable [DecidableEq Q]

/-- The image of a set of states under a word. -/
def img (δ : Q → α → Q) (S : Finset Q) (w : List α) : Finset Q := S.image (fun q => run δ q w)

variable {δ : Q → α → Q}

lemma mem_img {S : Finset Q} {w : List α} {x : Q} :
    x ∈ img δ S w ↔ ∃ q ∈ S, run δ q w = x := by
  simp [img]

lemma run_mem_img {S : Finset Q} {q : Q} (hq : q ∈ S) (w : List α) : run δ q w ∈ img δ S w :=
  mem_img.2 ⟨q, hq, rfl⟩

@[simp] lemma img_nil (S : Finset Q) : img δ S [] = S := by simp [img]

lemma img_append (S : Finset Q) (u w : List α) : img δ S (u ++ w) = img δ (img δ S u) w := by
  ext x; simp only [mem_img, run_append]
  constructor
  · rintro ⟨q, hq, rfl⟩; exact ⟨run δ q u, ⟨q, hq, rfl⟩, rfl⟩
  · rintro ⟨y, ⟨q, hq, rfl⟩, rfl⟩; exact ⟨q, hq, rfl⟩

lemma card_img_le (S : Finset Q) (w : List α) : (img δ S w).card ≤ S.card :=
  Finset.card_image_le

lemma img_mono {S T : Finset Q} (h : S ⊆ T) (w : List α) : img δ S w ⊆ img δ T w :=
  Finset.image_subset_image h

lemma img_nonempty {S : Finset Q} (h : S.Nonempty) (w : List α) : (img δ S w).Nonempty :=
  h.image _

lemma img_insert (S : Finset Q) (q : Q) (w : List α) :
    img δ (insert q S) w = insert (run δ q w) (img δ S w) := by
  simp [img, Finset.image_insert]

lemma img_union (S T : Finset Q) (w : List α) : img δ (S ∪ T) w = img δ S w ∪ img δ T w := by
  simp [img, Finset.image_union]

/-- A word keeps the cardinality of S iff it is injective on S. -/
lemma card_img_eq_iff {S : Finset Q} {w : List α} :
    (img δ S w).card = S.card ↔ ∀ p ∈ S, ∀ q ∈ S, run δ p w = run δ q w → p = q := by
  unfold img
  rw [Finset.card_image_iff]
  constructor
  · intro h p hp q hq e; exact h hp hq e
  · intro h p hp q hq e; exact h p hp q hq e

/-- If a word is not injective on S, the image is strictly smaller. -/
lemma card_img_lt_of_ne {S : Finset Q} {w : List α} {p q : Q} (hp : p ∈ S) (hq : q ∈ S)
    (hpq : p ≠ q) (h : run δ p w = run δ q w) : (img δ S w).card < S.card := by
  have hle := card_img_le (δ := δ) S w
  have hne : (img δ S w).card ≠ S.card := by
    rw [Ne, card_img_eq_iff]; intro h'; exact hpq (h' p hp q hq h)
  omega

end Img

end Cerny
