import Cerny.Basic
import Cerny.Chain
import Cerny.Return

/-!
# Section 3: the clique intersection argument

All statements here are finitary: the asymptotic bookkeeping is done later.
-/

open Finset

namespace Cerny

variable {Q α : Type*} [Fintype Q] [DecidableEq Q]

/-! ### Degrees and closed neighbourhoods -/

/-- Number of points of X, other than x, mergeable with x within a steps. -/
noncomputable def degE (δ : Q → α → Q) (a : ℕ) (X : Finset Q) (x : Q) : ℕ := by
  classical
  exact (X.filter (fun y => y ≠ x ∧ Mergeable δ a x y)).card

/-- Closed neighbourhood of x in the slow graph F_a restricted to X. -/
noncomputable def NF (δ : Q → α → Q) (a : ℕ) (X : Finset Q) (x : Q) : Finset Q := by
  classical
  exact X.filter (fun y => y = x ∨ ¬ Mergeable δ a x y)

/-- X is a clique of the slow graph F_a. -/
def IsFClique (δ : Q → α → Q) (a : ℕ) (X : Finset Q) : Prop :=
  ∀ x ∈ X, ∀ y ∈ X, x ≠ y → ¬ Mergeable δ a x y

variable {δ : Q → α → Q}

lemma mem_NF {a : ℕ} {X : Finset Q} {x y : Q} :
    y ∈ NF δ a X x ↔ y ∈ X ∧ (y = x ∨ ¬ Mergeable δ a x y) := by
  classical
  unfold NF; simp [mem_filter]

lemma card_NF_add_degE (a : ℕ) (X : Finset Q) (x : Q) :
    (NF δ a X x).card + degE δ a X x = X.card := by
  classical
  unfold NF degE
  rw [← card_union_of_disjoint]
  · congr 1
    ext y; simp only [mem_union, mem_filter]; tauto
  · rw [disjoint_filter]; intro y _ h1 h2; tauto

lemma degE_mono {a b : ℕ} (hab : a ≤ b) (X : Finset Q) (x : Q) :
    degE δ a X x ≤ degE δ b X x := by
  classical
  unfold degE
  apply card_le_card
  intro y; simp only [mem_filter]
  rintro ⟨hy, hne, hm⟩; exact ⟨hy, hne, hm.mono hab⟩

lemma IsFClique.anti {a b : ℕ} {X : Finset Q} (h : IsFClique δ b X) (hab : a ≤ b) :
    IsFClique δ a X := fun x hx y hy hxy hm => h x hx y hy hxy (hm.mono hab)

lemma IsFClique.subset {a : ℕ} {X Y : Finset Q} (h : IsFClique δ a X) (hYX : Y ⊆ X) :
    IsFClique δ a Y := fun x hx y hy hxy => h x (hYX hx) y (hYX hy) hxy

/-- A clique containing x lies in the closed neighbourhood of x. -/
lemma IsFClique.subset_NF {a : ℕ} {X Y : Finset Q} (h : IsFClique δ a Y) (hYX : Y ⊆ X) {x : Q}
    (hx : x ∈ Y) : Y ⊆ NF δ a X x := by
  intro y hy
  rw [mem_NF]
  refine ⟨hYX hy, ?_⟩
  by_cases hxy : y = x
  · exact Or.inl hxy
  · exact Or.inr (h x hx y hy (Ne.symm hxy))

/-- Pull back mergeable neighbours along a word. -/
lemma pullback (R : Finset Q) (g : List α) (a : ℕ) (x : Q) (N : Finset Q)
    (hN : ∀ y ∈ N, y ∈ img δ R g ∧ y ≠ run δ x g ∧ Mergeable δ a (run δ x g) y) :
    N.card ≤ degE δ (g.length + a) R x := by
  classical
  have hpre : ∀ y ∈ N, ∃ z ∈ R, run δ z g = y := fun y hy => mem_img.1 (hN y hy).1
  choose! s hsR hsy using hpre
  unfold degE
  rw [← card_image_of_injOn (f := s)]
  · apply card_le_card
    intro z hz
    obtain ⟨y, hy, rfl⟩ := mem_image.1 hz
    simp only [mem_filter]
    refine ⟨hsR y hy, ?_, ?_⟩
    · intro h
      apply (hN y hy).2.1
      rw [← hsy y hy, h]
    · obtain ⟨w, hw, he⟩ := (hN y hy).2.2
      refine ⟨g ++ w, by simp only [List.length_append]; omega, ?_⟩
      rw [run_append, run_append, he, hsy y hy]
  · intro y hy y' hy' h
    simp only [mem_coe] at hy hy'
    rw [← hsy y hy, ← hsy y' hy', h]

/-! ### Hajnal's clique intersection inequality -/

lemma hajnal (adj : Q → Q → Prop) (hsymm : ∀ x y, adj x y → adj y x) (R : Finset Q) (l d : ℕ)
    (hω : ∀ X : Finset Q, X ⊆ R → (∀ x ∈ X, ∀ y ∈ X, x ≠ y → adj x y) → X.card ≤ l + d)
    (𝒜 : Finset (Finset Q)) (hne : 𝒜.Nonempty)
    (hcl : ∀ A ∈ 𝒜, A ⊆ R ∧ (∀ x ∈ A, ∀ y ∈ A, x ≠ y → adj x y) ∧ A.card = l) :
    2 * l ≤ (𝒜.inf' hne id).card + (𝒜.sup id).card + (𝒜.card - 1) * d := by
  classical
  induction hne using Finset.Nonempty.cons_induction with
  | singleton A =>
    simp only [inf'_singleton, id, sup_singleton, card_singleton, Nat.sub_self, zero_mul,
      add_zero]
    have := (hcl A (mem_singleton_self A)).2.2
    omega
  | cons A 𝒜' hA hne' ih =>
    have ih' := ih (fun B hB => hcl B (mem_cons_of_mem hB))
    set I := 𝒜'.inf' hne' id with hI
    set U := 𝒜'.sup id with hU
    obtain ⟨hAR, hAcl, hAl⟩ := hcl A (mem_cons_self A 𝒜')
    have hinf : (cons A 𝒜' hA).inf' ⟨A, mem_cons_self A 𝒜'⟩ id = A ∩ I := by
      rw [inf'_cons hne']; rfl
    have hsup : (cons A 𝒜' hA).sup id = A ∪ U := by
      rw [sup_cons]; rfl
    rw [hinf, hsup, card_cons]
    -- the clique (I \ A) ∪ (A ∩ U)
    have hIsub : ∀ x ∈ I, ∀ B ∈ 𝒜', x ∈ B := by
      intro x hx B hB
      exact (Finset.inf'_le id hB) hx
    have hUmem : ∀ y ∈ U, ∃ B ∈ 𝒜', y ∈ B := by
      intro y hy
      rw [hU, Finset.mem_sup] at hy
      exact hy
    obtain ⟨B0, hB0⟩ := hne'
    have hclq : (I \ A ∪ A ∩ U).card ≤ l + d := by
      apply hω
      · intro x hx
        rcases mem_union.1 hx with hx | hx
        · exact (hcl B0 (mem_cons_of_mem hB0)).1 (hIsub x (mem_sdiff.1 hx).1 B0 hB0)
        · exact hAR (mem_inter.1 hx).1
      · intro x hx y hy hxy
        have key : ∀ x ∈ I \ A, ∀ y ∈ I \ A ∪ A ∩ U, x ≠ y → adj x y := by
          intro x hx y hy hxy
          rcases mem_union.1 hy with hy | hy
          · exact (hcl B0 (mem_cons_of_mem hB0)).2.1 x (hIsub x (mem_sdiff.1 hx).1 B0 hB0) y
              (hIsub y (mem_sdiff.1 hy).1 B0 hB0) hxy
          · obtain ⟨B, hB, hyB⟩ := hUmem y (mem_inter.1 hy).2
            exact (hcl B (mem_cons_of_mem hB)).2.1 x (hIsub x (mem_sdiff.1 hx).1 B hB) y hyB hxy
        rcases mem_union.1 hx with hx' | hx'
        · exact key x hx' y hy hxy
        · rcases mem_union.1 hy with hy' | hy'
          · exact hsymm _ _ (key y hy' x hx (Ne.symm hxy))
          · exact hAcl x (mem_inter.1 hx').1 y (mem_inter.1 hy').1 hxy
    have hdisj : Disjoint (I \ A) (A ∩ U) := by
      rw [disjoint_left]; intro x hx hx'
      exact (mem_sdiff.1 hx).2 (mem_inter.1 hx').1
    rw [card_union_of_disjoint hdisj] at hclq
    have e1 : (A ∩ I).card + (I \ A).card = I.card := by
      rw [inter_comm]; exact card_inter_add_card_sdiff I A
    have e2 : (A ∪ U).card + (A ∩ U).card = A.card + U.card := card_union_add_card_inter A U
    have hcard' : 1 ≤ 𝒜'.card := card_pos.2 ⟨B0, hB0⟩
    have : (𝒜'.card + 1 - 1) * d = (𝒜'.card - 1) * d + d := by
      rw [Nat.add_sub_cancel]
      obtain ⟨c, hc⟩ : ∃ c, 𝒜'.card = c + 1 := ⟨𝒜'.card - 1, by omega⟩
      rw [hc]; simp; ring
    rw [this]
    nlinarith

/-! ### Pigeonhole lemmas -/

/-- An antitone sequence with total drop at most D has a step of drop at most D / N. -/
lemma exists_small_drop (f : ℕ → ℕ) (hf : ∀ i, f (i + 1) ≤ f i) (N D : ℕ) (hN : 1 ≤ N)
    (hD : f 0 ≤ f N + D) : ∃ i < N, N * (f i - f (i + 1)) ≤ D := by
  by_contra hno
  push Not at hno
  have hanti : ∀ M, f M ≤ f 0 := by
    intro M
    induction M with
    | zero => exact le_refl _
    | succ M ihM => exact (hf M).trans ihM
  have key : ∀ M ≤ N, M * (D + 1) ≤ N * (f 0 - f M) := by
    intro M hM
    induction M with
    | zero => simp
    | succ M ih =>
      have h1 := ih (by omega)
      have h2 := hno M (by omega)
      have h3 := hf M
      have h4 := hanti M
      have e : N * (f 0 - f (M + 1)) = N * (f 0 - f M) + N * (f M - f (M + 1)) := by
        rw [← Nat.mul_add]; congr 1; omega
      rw [e]
      nlinarith
  have h := key N le_rfl
  have h2 : N * (f 0 - f N) ≤ N * D := Nat.mul_le_mul_left _ (by omega)
  nlinarith


/-! ### Products of return maps -/

namespace Setup

variable (Su : Setup δ)

/-- A return word u v with |u| ≤ P. -/
def IsRetWord (x : List α) : Prop := ∃ u : List α, u.length ≤ Su.P ∧ x = u ++ Su.v

/-- Words that are products of at most j return words. -/
def RetSeq (j : ℕ) : Set (List α) :=
  {g | ∃ l : List (List α), l.length ≤ j ∧ (∀ x ∈ l, Su.IsRetWord x) ∧ g = l.flatten}

lemma nil_mem_RetSeq (j : ℕ) : ([] : List α) ∈ Su.RetSeq j :=
  ⟨[], by simp, by simp, by simp⟩

lemma ret_mem_RetSeq {u : List α} (hu : u.length ≤ Su.P) : u ++ Su.v ∈ Su.RetSeq 1 := by
  refine ⟨[u ++ Su.v], by simp, ?_, by simp⟩
  intro x hx
  simp only [List.mem_singleton] at hx
  exact ⟨u, hu, hx⟩

lemma RetSeq_mono {i j : ℕ} (h : i ≤ j) : Su.RetSeq i ⊆ Su.RetSeq j :=
  fun _ ⟨l, hl, hx, hg⟩ => ⟨l, hl.trans h, hx, hg⟩

lemma RetSeq_append {i j : ℕ} {g g' : List α} (hg : g ∈ Su.RetSeq i) (hg' : g' ∈ Su.RetSeq j) :
    g ++ g' ∈ Su.RetSeq (i + j) := by
  obtain ⟨l, hl, hx, rfl⟩ := hg
  obtain ⟨l', hl', hx', rfl⟩ := hg'
  refine ⟨l ++ l', by simp only [List.length_append]; omega, ?_, by simp⟩
  intro x hx''
  rcases List.mem_append.1 hx'' with h | h
  · exact hx x h
  · exact hx' x h

lemma RetSeq_length {j : ℕ} {g : List α} (hg : g ∈ Su.RetSeq j) : g.length ≤ j * Su.B := by
  obtain ⟨l, hl, hx, rfl⟩ := hg
  induction l generalizing j with
  | nil => simp
  | cons x l ih =>
    simp only [List.flatten_cons, List.length_append]
    obtain ⟨u, hu, rfl⟩ := hx x (by simp)
    simp only [List.length_cons] at hl
    obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    have h1 := ih (j := j') (by omega) (fun y hy => hx y (List.mem_cons_of_mem _ hy))
    have hB : (u ++ Su.v).length ≤ Su.B := by
      simp only [List.length_append, B]; have := Su.hv; omega
    calc (u ++ Su.v).length + l.flatten.length ≤ Su.B + j' * Su.B := add_le_add hB h1
      _ = (j' + 1) * Su.B := by ring

lemma RetSeq_maps {j : ℕ} {g : List α} (hg : g ∈ Su.RetSeq j) {p : Q} (hp : p ∈ Su.R) :
    run δ p g ∈ Su.R := by
  obtain ⟨l, hl, hx, rfl⟩ := hg
  induction l generalizing p with
  | nil => simpa using hp
  | cons x l ih =>
    rw [List.flatten_cons, run_append]
    obtain ⟨u, hu, rfl⟩ := hx x (by simp)
    simp only [List.length_cons] at hl
    exact ih (Su.run_ret_mem p u) (by omega) (fun y hy => hx y (List.mem_cons_of_mem _ hy))

lemma RetSeq_img_sub {j : ℕ} {g : List α} (hg : g ∈ Su.RetSeq j) {X : Finset Q}
    (hX : X ⊆ Su.R) : img δ X g ⊆ Su.R := by
  intro y hy
  obtain ⟨p, hp, rfl⟩ := mem_img.1 hy
  exact Su.RetSeq_maps hg (hX hp)

lemma RetSeq_loss {j : ℕ} {g : List α} (hg : g ∈ Su.RetSeq j) :
    Su.m ≤ (img δ Su.R g).card + j * Su.e := by
  obtain ⟨l, hl, hx, rfl⟩ := hg
  induction l generalizing j with
  | nil => simp [m]
  | cons x l ih =>
    rw [List.flatten_cons, img_append]
    obtain ⟨u, hu, rfl⟩ := hx x (by simp)
    simp only [List.length_cons] at hl
    obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    have h1 := ih (j := j') (by omega) (fun y hy => hx y (List.mem_cons_of_mem _ hy))
    have hXR := Su.img_R_subset_R u
    have h2 := card_img_le_add_sdiff (δ := δ) hXR l.flatten
    have h3 := Su.ret_loss u hu
    have h4 : (Su.R \ img δ Su.R (u ++ Su.v)).card + (img δ Su.R (u ++ Su.v)).card = Su.m := by
      rw [card_sdiff_add_card_eq_card hXR]; rfl
    nlinarith

/-- Points with two preimages under a product of j return maps are at most j e. -/
lemma RetSeq_multi {j : ℕ} {g : List α} (hg : g ∈ Su.RetSeq j) (M : Finset Q)
    (hM : ∀ y ∈ M, ∃ x ∈ Su.R, ∃ x' ∈ Su.R, x ≠ x' ∧ run δ x g = y ∧ run δ x' g = y) :
    M.card ≤ j * Su.e := by
  have h1 := card_multi_le Su.R g M hM
  have h2 := Su.RetSeq_loss hg
  simp only [m] at h2
  omega

end Setup

end Cerny
