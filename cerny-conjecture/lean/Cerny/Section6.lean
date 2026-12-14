import Cerny.Degree

/-!
# Section 6: the edge count when 2s < 1 - c
-/

open Finset

namespace Cerny

variable {Q α : Type*} [Fintype Q] [DecidableEq Q]

/-- Double counting for a symmetric relation. -/
lemma sum_card_filter_symm (r : Q → Q → Prop) [DecidableRel r] (hr : ∀ a b, r a b → r b a)
    (A B : Finset Q) :
    ∑ a ∈ A, (B.filter (r a)).card = ∑ b ∈ B, (A.filter (r b)).card := by
  simp_rw [card_filter]
  rw [sum_comm]
  refine sum_congr rfl (fun b _ => sum_congr rfl (fun a _ => ?_))
  by_cases h : r a b
  · rw [if_pos h, if_pos (hr _ _ h)]
  · rw [if_neg h, if_neg (fun h' => h (hr _ _ h'))]

variable {δ : Q → α → Q}

open Classical in
/-- Section 6: if every point of every short-word image has at least Dlow slow neighbours
(threshold t + P) inside that image, and E_t has at least t edges, then
2t + n Dlow + C (Dlow + 1 - C) ≤ n (n - 1). -/
theorem Setup.sec6_edges (Su : Setup δ) (hsc : StronglyConnected δ) [Nonempty Q] (t Dlow : ℕ)
    (hslow : ∀ u : List α, u.length ≤ Su.P → ∀ y ∈ img δ Su.R u,
      Dlow ≤ ((img δ Su.R u).filter (fun z => z ≠ y ∧ ¬ Mergeable δ (t + Su.P) y z)).card)
    (hE : 2 * t ≤ (pairsE δ t univ).card) :
    2 * t + (Fintype.card Q * Dlow + (Fintype.card Q - Su.m) * (Dlow + 1 - (Fintype.card Q - Su.m)))
      ≤ Fintype.card Q * (Fintype.card Q - 1) := by
  classical
  set n := Fintype.card Q
  let Fq : Q → Finset Q := fun q => univ.filter (fun z => z ≠ q ∧ ¬ Mergeable δ t q z)
  let Eq : Q → Finset Q := fun q => univ.filter (fun z => z ≠ q ∧ Mergeable δ t q z)
  have hEF : ∀ q, (Eq q).card + (Fq q).card = n - 1 := by
    intro q
    have h1 := card_filter_add_card_filter_not (s := univ.filter (fun z => z ≠ q))
      (fun z => Mergeable δ t q z)
    have e1 : (univ.filter (fun z => z ≠ q)).filter (fun z => Mergeable δ t q z) = Eq q := by
      ext z; simp [Eq]
    have e2 : (univ.filter (fun z => z ≠ q)).filter (fun z => ¬ Mergeable δ t q z) = Fq q := by
      ext z; simp [Fq]
    have e3 : (univ.filter (fun z => z ≠ q)).card = n - 1 := by
      rw [filter_ne' univ q, card_erase_of_mem (mem_univ q), card_univ]
    rw [e1, e2, e3] at h1
    exact h1
  -- the fast pairs
  have hEsum : (pairsE δ t univ).card ≤ ∑ q, (Eq q).card := by
    have hsub : pairsE δ t univ ⊆ univ.biUnion (fun q => (Eq q).image (Prod.mk q)) := by
      intro pq hpq
      rw [mem_pairsE] at hpq
      rw [mem_biUnion]
      exact ⟨pq.1, mem_univ _, mem_image.2 ⟨pq.2, by simp [Eq, Ne.symm hpq.2.1, hpq.2.2],
        Prod.mk.eta⟩⟩
    exact (card_le_card hsub).trans (card_biUnion_le.trans (sum_le_sum (fun q _ => card_image_le)))
  -- slow degrees are large
  have hFq : ∀ q, Dlow ≤ (Fq q).card := by
    intro q
    obtain ⟨u, hu, hq⟩ := Su.cover hsc q
    refine (hslow u hu q hq).trans (card_le_card ?_)
    intro z hz
    rw [mem_filter] at hz
    simp only [Fq, mem_filter, mem_univ, true_and]
    exact ⟨hz.2.1, fun hm => hz.2.2 (hm.mono (by omega))⟩
  have hFqR : ∀ x ∈ Su.R, Dlow ≤ (Su.R.filter (fun z => z ≠ x ∧ ¬ Mergeable δ t x z)).card := by
    intro x hx
    have := hslow [] (by simp) x (by simpa using hx)
    rw [img_nil] at this
    refine this.trans (card_le_card ?_)
    intro z hz
    rw [mem_filter] at hz ⊢
    exact ⟨hz.1, hz.2.1, fun hm => hz.2.2 (hm.mono (by omega))⟩
  have hFqOut : ∀ q ∉ Su.R, Dlow + 1 - (n - Su.m) ≤
      (Su.R.filter (fun z => z ≠ q ∧ ¬ Mergeable δ t q z)).card := by
    intro q hq
    have h1 := hFq q
    have hsub : Fq q ⊆ Su.R.filter (fun z => z ≠ q ∧ ¬ Mergeable δ t q z) ∪ (univ \ Su.R).erase q := by
      intro z hz
      simp only [Fq, mem_filter, mem_univ, true_and] at hz
      by_cases hzR : z ∈ Su.R
      · exact mem_union_left _ (mem_filter.2 ⟨hzR, hz⟩)
      · exact mem_union_right _ (mem_erase.2 ⟨hz.1, mem_sdiff.2 ⟨mem_univ _, hzR⟩⟩)
    have h2 := card_le_card hsub
    have h3 := card_union_le (Su.R.filter (fun z => z ≠ q ∧ ¬ Mergeable δ t q z))
      ((univ \ Su.R).erase q)
    have h4 : ((univ \ Su.R).erase q).card = n - Su.m - 1 := by
      rw [card_erase_of_mem (mem_sdiff.2 ⟨mem_univ _, hq⟩), card_univ_diff]; rfl
    have h5 : Su.m < n := by
      have : Su.R ⊂ univ := Finset.ssubset_iff_subset_ne.2 ⟨subset_univ _, fun h => hq (h ▸ mem_univ q)⟩
      exact card_lt_card this |>.trans_le (by simp [n])
    omega
  -- split the slow degrees
  have hsplit : ∀ q, (Fq q).card = (Su.R.filter (fun z => z ≠ q ∧ ¬ Mergeable δ t q z)).card +
      ((univ \ Su.R).filter (fun z => z ≠ q ∧ ¬ Mergeable δ t q z)).card := by
    intro q
    rw [← card_union_of_disjoint]
    · congr 1; ext z; by_cases hz : z ∈ Su.R <;> simp [Fq, hz]
    · rw [disjoint_left]; intro z h1 h2; simp at h1 h2; exact h2.1 h1.1
  have hsym : ∀ a b, (fun x z => z ≠ x ∧ ¬ Mergeable δ t x z) a b →
      (fun x z => z ≠ x ∧ ¬ Mergeable δ t x z) b a := by
    intro a b ⟨h1, h2⟩; exact ⟨Ne.symm h1, fun hm => h2 hm.symm⟩
  have hdc := sum_card_filter_symm (fun x z => z ≠ x ∧ ¬ Mergeable δ t x z) hsym Su.R (univ \ Su.R)
  have htot : ∑ q, (Fq q).card = ∑ x ∈ Su.R, (Fq x).card + ∑ q ∈ univ \ Su.R, (Fq q).card := by
    rw [← sum_union (disjoint_sdiff), union_sdiff_of_subset (subset_univ _)]
  have hR1 : ∑ x ∈ Su.R, (Fq x).card ≥ Su.m * Dlow +
      ∑ q ∈ univ \ Su.R, (Su.R.filter (fun z => z ≠ q ∧ ¬ Mergeable δ t q z)).card := by
    have : ∑ x ∈ Su.R, (Fq x).card = ∑ x ∈ Su.R, (Su.R.filter (fun z => z ≠ x ∧ ¬ Mergeable δ t x z)).card +
        ∑ x ∈ Su.R, ((univ \ Su.R).filter (fun z => z ≠ x ∧ ¬ Mergeable δ t x z)).card := by
      rw [← sum_add_distrib]; exact sum_congr rfl (fun x _ => hsplit x)
    rw [this]
    have h1 : Su.m * Dlow ≤ ∑ x ∈ Su.R, (Su.R.filter (fun z => z ≠ x ∧ ¬ Mergeable δ t x z)).card := by
      calc Su.m * Dlow = ∑ x ∈ Su.R, Dlow := by simp [Setup.m]
        _ ≤ _ := sum_le_sum hFqR
    have h2 := hdc
    omega
  have hR2 : ∑ q ∈ univ \ Su.R, (Fq q).card ≥ (n - Su.m) * Dlow := by
    calc (n - Su.m) * Dlow = ∑ q ∈ univ \ Su.R, Dlow := by
          simp [card_univ_diff, n, Setup.m]
      _ ≤ _ := sum_le_sum (fun q _ => hFq q)
  have hR3 : ∑ q ∈ univ \ Su.R, (Su.R.filter (fun z => z ≠ q ∧ ¬ Mergeable δ t q z)).card ≥
      (n - Su.m) * (Dlow + 1 - (n - Su.m)) := by
    calc (n - Su.m) * (Dlow + 1 - (n - Su.m)) = ∑ q ∈ univ \ Su.R, (Dlow + 1 - (n - Su.m)) := by
          simp [card_univ_diff, n, Setup.m]
      _ ≤ _ := sum_le_sum (fun q hq => hFqOut q (mem_sdiff.1 hq).2)
  have hall : ∑ q, ((Eq q).card + (Fq q).card) = n * (n - 1) := by
    simp_rw [hEF]; simp [n]
  rw [sum_add_distrib] at hall
  have hmn : Su.m ≤ n := Su.m_le_card
  have e4 : n * Dlow = Su.m * Dlow + (n - Su.m) * Dlow := by
    rw [← Nat.add_mul]; congr 1; omega
  omega

end Cerny
