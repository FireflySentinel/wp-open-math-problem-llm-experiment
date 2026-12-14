import Cerny.Basic

/-!
# Section 1: compression chains and edge counts
-/

open Finset

namespace Cerny

variable {Q α : Type*} [Fintype Q] [DecidableEq Q]

/-- p and q are merged by some word of length at most t. -/
def Mergeable (δ : Q → α → Q) (t : ℕ) (p q : Q) : Prop :=
  ∃ w : List α, w.length ≤ t ∧ run δ p w = run δ q w

lemma Mergeable.symm {δ : Q → α → Q} {t : ℕ} {p q : Q} (h : Mergeable δ t p q) :
    Mergeable δ t q p := by
  obtain ⟨w, hw, e⟩ := h; exact ⟨w, hw, e.symm⟩

lemma Mergeable.mono {δ : Q → α → Q} {t t' : ℕ} {p q : Q} (h : Mergeable δ t p q) (htt : t ≤ t') :
    Mergeable δ t' p q := by
  obtain ⟨w, hw, e⟩ := h; exact ⟨w, hw.trans htt, e⟩

/-- Ordered pairs of distinct points of X merged within t steps. -/
noncomputable def pairsE (δ : Q → α → Q) (t : ℕ) (X : Finset Q) : Finset (Q × Q) := by
  classical
  exact (X ×ˢ X).filter (fun pq => pq.1 ≠ pq.2 ∧ Mergeable δ t pq.1 pq.2)

lemma mem_pairsE {δ : Q → α → Q} {t : ℕ} {X : Finset Q} {pq : Q × Q} :
    pq ∈ pairsE δ t X ↔ (pq.1 ∈ X ∧ pq.2 ∈ X) ∧ pq.1 ≠ pq.2 ∧ Mergeable δ t pq.1 pq.2 := by
  classical
  unfold pairsE
  simp [Finset.mem_filter, Finset.mem_product]

/-- A compression chain for S of length τ (data extracted from a shortest compressing word). -/
structure CompChain (δ : Q → α → Q) (S : Finset Q) (τ : ℕ) where
  sets : ℕ → Finset Q
  word : ℕ → List α
  sets_eq : ∀ i, sets i = img δ S (word i)
  e1 : ℕ → Q
  e2 : ℕ → Q
  card_sets : ∀ i < τ, (sets i).card = S.card
  mem1 : ∀ i < τ, e1 i ∈ sets i
  mem2 : ∀ i < τ, e2 i ∈ sets i
  ne : ∀ i < τ, e1 i ≠ e2 i
  merge : ∀ i < τ, Mergeable δ (τ - i) (e1 i) (e2 i)
  nomerge : ∀ i < τ, ¬ Mergeable δ (τ - i - 1) (e1 i) (e2 i)
  tri : ∀ i < τ, ∀ j < i, ¬ (e1 i ∈ sets j ∧ e2 i ∈ sets j)

lemma exists_chain (δ : Q → α → Q) (S : Finset Q)
    (hS : ∃ w : List α, (img δ S w).card < S.card) :
    ∃ τ : ℕ, (∀ w : List α, w.length < τ → (img δ S w).card = S.card) ∧
      (∃ w : List α, w.length = τ ∧ (img δ S w).card < S.card) ∧
      Nonempty (CompChain δ S τ) := by
  classical
  have hP : ∃ n : ℕ, ∃ w : List α, w.length = n ∧ (img δ S w).card < S.card := by
    obtain ⟨w, hw⟩ := hS; exact ⟨w.length, w, rfl, hw⟩
  set τ := Nat.find hP with hτ
  obtain ⟨w, hwlen, hw⟩ := Nat.find_spec hP
  have hmin : ∀ w' : List α, w'.length < τ → (img δ S w').card = S.card := by
    intro w' hw'
    by_contra hne
    have hlt : (img δ S w').card < S.card := lt_of_le_of_ne (card_img_le S w') hne
    exact Nat.find_min hP hw' ⟨w', rfl, hlt⟩
  refine ⟨τ, hmin, ⟨w, hwlen, hw⟩, ?_⟩
  have hni : ¬ ∀ p ∈ S, ∀ q ∈ S, run δ p w = run δ q w → p = q := by
    rw [← card_img_eq_iff]; exact ne_of_lt hw
  push_neg at hni
  obtain ⟨p, hp, q, hq, hpqw, hpq⟩ := hni
  have hwlen' : w.length = τ := hwlen
  -- prefix facts
  have take_len : ∀ i, i ≤ τ → (w.take i).length = i := by
    intro i hi; simp [List.length_take, hwlen']; omega
  have key : ∀ i < τ, ∀ u : List α, ∀ x y : Q, x ∈ S → y ∈ S → x ≠ y →
      run δ x (w.take i ++ u) = run δ y (w.take i ++ u) → τ ≤ i + u.length := by
    intro i hi u x y hx hy hxy he
    by_contra hlt
    push_neg at hlt
    have hc := card_img_lt_of_ne (δ := δ) hx hy hxy he
    have := hmin (w.take i ++ u) (by simp [List.length_append, take_len i hi.le]; omega)
    omega
  have hne_i : ∀ i < τ, run δ p (w.take i) ≠ run δ q (w.take i) := by
    intro i hi he
    have := key i hi [] p q hp hq hpq (by simpa using he)
    simp at this; omega
  refine ⟨{ sets := fun i => img δ S (w.take i)
            word := fun i => w.take i
            sets_eq := fun i => rfl
            e1 := fun i => run δ p (w.take i)
            e2 := fun i => run δ q (w.take i)
            card_sets := ?_, mem1 := ?_, mem2 := ?_, ne := ?_, merge := ?_, nomerge := ?_,
            tri := ?_ }⟩
  · intro i hi; exact hmin _ (by rw [take_len i hi.le]; exact hi)
  · intro i _; exact run_mem_img hp _
  · intro i _; exact run_mem_img hq _
  · exact hne_i
  · intro i hi
    refine ⟨w.drop i, by simp [List.length_drop, hwlen'], ?_⟩
    rw [← run_append, ← run_append, List.take_append_drop, hpqw]
  · intro i hi ⟨u, hu, he⟩
    have := key i hi u p q hp hq hpq (by rw [run_append, run_append]; exact he)
    omega
  · intro i hi j hji ⟨h1, h2⟩
    obtain ⟨x, hx, hxe⟩ := mem_img.1 h1
    obtain ⟨y, hy, hye⟩ := mem_img.1 h2
    have hxy : x ≠ y := by
      rintro rfl
      exact hne_i i hi (hxe.symm.trans hye)
    have hm := key j (hji.trans hi) (w.drop i) x y hx hy hxy (by
      rw [run_append, run_append, hxe, hye, ← run_append, ← run_append, List.take_append_drop,
        hpqw])
    simp [List.length_drop, hwlen'] at hm
    omega

namespace CompChain

variable {δ : Q → α → Q} {S : Finset Q} {τ : ℕ}

/-- Two chain pairs with the same merging behaviour have the same index. -/
lemma idx_eq (C : CompChain δ S τ) {i i' : ℕ} (hi : i < τ) (hi' : i' < τ)
    (h : ∀ s, Mergeable δ s (C.e1 i) (C.e2 i) ↔ Mergeable δ s (C.e1 i') (C.e2 i')) : i = i' := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact C.nomerge i hi ((h _).2 ((C.merge i' hi').mono (by omega)))
  · exact C.nomerge i' hi' ((h _).1 ((C.merge i hi).mono (by omega)))

lemma idx_eq_of_pair (C : CompChain δ S τ) {i i' : ℕ} (hi : i < τ) (hi' : i' < τ)
    (h : (C.e1 i = C.e1 i' ∧ C.e2 i = C.e2 i') ∨ (C.e1 i = C.e2 i' ∧ C.e2 i = C.e1 i')) :
    i = i' := by
  apply C.idx_eq hi hi'
  intro s
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2]
  · rw [h1, h2]; exact ⟨Mergeable.symm, Mergeable.symm⟩

/-- The last t chain pairs give 2t ordered merged pairs. -/
lemma two_mul_le_pairsE (C : CompChain δ S τ) (t : ℕ) (ht : t ≤ τ) :
    2 * t ≤ (pairsE δ t univ).card := by
  classical
  let f : ℕ × Bool → Q × Q := fun jb =>
    if jb.2 then (C.e1 (τ - t + jb.1), C.e2 (τ - t + jb.1))
    else (C.e2 (τ - t + jb.1), C.e1 (τ - t + jb.1))
  have hcard : ((Finset.range t) ×ˢ (univ : Finset Bool)).card = 2 * t := by
    simp [card_product]; ring
  rw [← hcard]
  apply Finset.card_le_card_of_injOn f
  · intro jb hjb
    simp only [coe_product, Set.mem_prod, mem_coe, mem_range] at hjb
    have hi : τ - t + jb.1 < τ := by omega
    have hm : Mergeable δ t (C.e1 (τ - t + jb.1)) (C.e2 (τ - t + jb.1)) :=
      (C.merge _ hi).mono (by omega)
    simp only [f, mem_coe, mem_pairsE]
    split_ifs
    · exact ⟨⟨mem_univ _, mem_univ _⟩, C.ne _ hi, hm⟩
    · exact ⟨⟨mem_univ _, mem_univ _⟩, (C.ne _ hi).symm, hm.symm⟩
  · rintro ⟨j, b⟩ hjb ⟨j', b'⟩ hjb' heq
    simp only [coe_product, Set.mem_prod, mem_coe, mem_range] at hjb hjb'
    have hi : τ - t + j < τ := by omega
    have hi' : τ - t + j' < τ := by omega
    have key : τ - t + j = τ - t + j' := by
      apply C.idx_eq_of_pair hi hi'
      cases b <;> cases b' <;> simp only [f, Prod.mk.injEq] at heq <;> simp_all
    have hjj : j = j' := by omega
    subst hjj
    cases b <;> cases b' <;> simp only [f, Prod.mk.injEq, Bool.false_eq_true, ite_false,
      ite_true] at heq ⊢
    · exact (C.ne _ hi heq.2).elim
    · exact (C.ne _ hi heq.1).elim

/-- General counting: the last t chain pairs, in both orders, give 2t elements of any set W of
ordered pairs that contains them. -/
lemma two_mul_le_of_mem (C : CompChain δ S τ) (t : ℕ) (ht : t ≤ τ) (W : Finset (Q × Q))
    (hW : ∀ k, k < τ → τ - t ≤ k → (C.e1 k, C.e2 k) ∈ W ∧ (C.e2 k, C.e1 k) ∈ W) :
    2 * t ≤ W.card := by
  classical
  let f : ℕ × Bool → Q × Q := fun jb =>
    if jb.2 then (C.e1 (τ - t + jb.1), C.e2 (τ - t + jb.1))
    else (C.e2 (τ - t + jb.1), C.e1 (τ - t + jb.1))
  have hcard : ((Finset.range t) ×ˢ (univ : Finset Bool)).card = 2 * t := by
    simp [card_product]; ring
  rw [← hcard]
  apply Finset.card_le_card_of_injOn f
  · intro jb hjb
    simp only [coe_product, Set.mem_prod, mem_coe, mem_range] at hjb
    have hi : τ - t + jb.1 < τ := by omega
    have hm := hW _ hi (by omega)
    simp only [f, mem_coe]
    split_ifs
    · exact hm.1
    · exact hm.2
  · rintro ⟨j, b⟩ hjb ⟨j', b'⟩ hjb' heq
    simp only [coe_product, Set.mem_prod, mem_coe, mem_range] at hjb hjb'
    have hi : τ - t + j < τ := by omega
    have hi' : τ - t + j' < τ := by omega
    have key : τ - t + j = τ - t + j' := by
      apply C.idx_eq_of_pair hi hi'
      cases b <;> cases b' <;> simp only [f, Prod.mk.injEq] at heq <;> simp_all
    have hjj : j = j' := by omega
    subst hjj
    cases b <;> cases b' <;> simp only [f, Prod.mk.injEq, Bool.false_eq_true, ite_false,
      ite_true] at heq ⊢
    · exact (C.ne _ hi heq.2).elim
    · exact (C.ne _ hi heq.1).elim

/-- The chain length is at most the number of unordered pairs. -/
lemma two_mul_le_card (C : CompChain δ S τ) : 2 * τ ≤ Fintype.card Q * (Fintype.card Q - 1) := by
  classical
  have h := C.two_mul_le_pairsE τ le_rfl
  have hsub : pairsE δ τ univ ⊆ (univ : Finset Q).offDiag := by
    intro pq hpq
    rw [mem_pairsE] at hpq
    simp only [mem_offDiag, mem_univ, true_and]
    exact hpq.2.1
  have := card_le_card hsub
  rw [offDiag_card, card_univ] at this
  have e : Fintype.card Q * Fintype.card Q - Fintype.card Q = Fintype.card Q * (Fintype.card Q - 1) := by
    rw [Nat.mul_sub_one]
  omega

end CompChain

/-- Any set of at least two states of a synchronizing automaton is compressed by a word of
length at most C(n,2). -/
theorem compress_le_choose (δ : Q → α → Q) (hsync : Synchronizing δ) (S : Finset Q)
    (hk : 2 ≤ S.card) :
    ∃ w : List α, 2 * w.length ≤ Fintype.card Q * (Fintype.card Q - 1) ∧
      (img δ S w).card < S.card := by
  obtain ⟨w0, hw0⟩ := hsync
  have hS : ∃ w : List α, (img δ S w).card < S.card := by
    obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.1 (by omega : 1 < S.card)
    exact ⟨w0, card_img_lt_of_ne hp hq hpq (hw0 p q)⟩
  obtain ⟨τ, -, ⟨w, hwl, hw⟩, ⟨C⟩⟩ := exists_chain δ S hS
  exact ⟨w, hwl ▸ C.two_mul_le_card, hw⟩

end Cerny
