module

public import Mathlib

@[expose] public section

/-!
# The matching dichotomy at the end of Section 3

`Q` has `2s + 1` colours; each `E i` is a set of one or two colours of `Q`, and the `E i` cover
`Q`. Either every matching (family of pairwise disjoint two-element `E i`) has at most `s - 2`
members, or there are `D` with `|D| = s - 1` and `e ∉ D` such that the colours of `Q` outside
`⋃_{i ∈ D} E i` are exactly three colours `F, a, b`, with `E e ∩ {F, a, b} = {F}`.
-/

namespace GameColor

section Matching

variable {C ι : Type*} [DecidableEq C] [DecidableEq ι]

/-- `K` is a matching: its sets have two elements and are pairwise disjoint. -/
def IsMatching (E : ι → Finset C) (K : Finset ι) : Prop :=
  (∀ i ∈ K, (E i).card = 2) ∧ (∀ i ∈ K, ∀ j ∈ K, i ≠ j → Disjoint (E i) (E j))

omit [DecidableEq ι] in
theorem IsMatching.card_biUnion {E : ι → Finset C} {K : Finset ι} (hK : IsMatching E K) :
    (K.biUnion E).card = 2 * K.card := by
  rw [Finset.card_biUnion (fun i hi j hj hij => hK.2 i hi j hj hij),
    Finset.sum_const_nat (fun i hi => hK.1 i hi)]
  ring

theorem matching_split [Fintype ι] (s : ℕ) (hs : 2 ≤ s) (Q : Finset C) (hQ : Q.card = 2 * s + 1)
    (E : ι → Finset C) (hEQ : ∀ i, E i ⊆ Q) (hE2 : ∀ i, (E i).card ≤ 2)
    (hcov : ∀ c ∈ Q, ∃ i, c ∈ E i) :
    (∀ K : Finset ι, (∀ i ∈ K, (E i).card = 2) →
        (∀ i ∈ K, ∀ j ∈ K, i ≠ j → Disjoint (E i) (E j)) → K.card ≤ s - 2) ∨
    (∃ (D : Finset ι) (e : ι) (F a b : C), D.card = s - 1 ∧ e ∉ D ∧
        Q \ D.biUnion E = {F, a, b} ∧ F ≠ a ∧ F ≠ b ∧ a ≠ b ∧ F ∈ E e ∧ a ∉ E e ∧ b ∉ E e) := by
  classical
  by_cases hsmall : ∀ K : Finset ι, IsMatching E K → K.card ≤ s - 2
  · exact Or.inl fun K h1 h2 => hsmall K ⟨h1, h2⟩
  right
  push Not at hsmall
  -- a maximum matching `P`
  have hne : ((Finset.univ : Finset (Finset ι)).filter (IsMatching E)).Nonempty := by
    obtain ⟨K, hK, _⟩ := hsmall
    exact ⟨K, by simp [hK]⟩
  obtain ⟨P, hPmem, hPmax⟩ := Finset.exists_max_image _ Finset.card hne
  have hP : IsMatching E P := (Finset.mem_filter.1 hPmem).2
  have hmax : ∀ K, IsMatching E K → K.card ≤ P.card := fun K hK => hPmax K (by simp [hK])
  have hPbig : s - 1 ≤ P.card := by
    obtain ⟨K, hK, hKc⟩ := hsmall
    have := hmax K hK
    omega
  have hcovsub : P.biUnion E ⊆ Q := Finset.biUnion_subset.2 fun i _ => hEQ i
  have hcovcard : (P.biUnion E).card = 2 * P.card := hP.card_biUnion
  have hPle : P.card ≤ s := by
    have := Finset.card_le_card hcovsub
    omega
  -- an unmatched colour `F`
  obtain ⟨F, hFQ, hFnc⟩ : ∃ F ∈ Q, F ∉ P.biUnion E := by
    have hc : (Q \ P.biUnion E).card = 2 * s + 1 - 2 * P.card := by
      rw [Finset.card_sdiff_of_subset hcovsub, hQ, hcovcard]
    obtain ⟨F, hF⟩ : (Q \ P.biUnion E).Nonempty := by
      rw [← Finset.card_pos, hc]
      omega
    exact ⟨F, (Finset.mem_sdiff.1 hF).1, (Finset.mem_sdiff.1 hF).2⟩
  obtain ⟨e, hFe⟩ := hcov F hFQ
  have heP : e ∉ P := fun he => hFnc (Finset.mem_biUnion.2 ⟨e, he, hFe⟩)
  -- the other colour of `E e`, if any, is matched
  have hother : ∀ x ∈ E e, x ≠ F → x ∈ P.biUnion E := by
    intro x hx hxF
    by_contra hxnc
    have hEe : E e = {F, x} := by
      symm
      apply Finset.eq_of_subset_of_card_le
      · intro y hy
        simp only [Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with rfl | rfl <;> assumption
      · rw [Finset.card_pair (Ne.symm hxF)]
        exact hE2 e
    have key : ∀ j ∈ P, Disjoint (E e) (E j) := by
      intro j hj
      rw [hEe, Finset.disjoint_left]
      intro y hy hyj
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl
      · exact hFnc (Finset.mem_biUnion.2 ⟨j, hj, hyj⟩)
      · exact hxnc (Finset.mem_biUnion.2 ⟨j, hj, hyj⟩)
    have hins : IsMatching E (insert e P) := by
      refine ⟨fun i hi => ?_, fun i hi j hj hij => ?_⟩
      · rcases Finset.mem_insert.1 hi with rfl | hi
        · rw [hEe, Finset.card_pair (Ne.symm hxF)]
        · exact hP.1 i hi
      · rcases Finset.mem_insert.1 hi with rfl | hi' <;>
          rcases Finset.mem_insert.1 hj with rfl | hj'
        · exact absurd rfl hij
        · exact key j hj'
        · exact (key i hi').symm
        · exact hP.2 i hi' j hj' hij
    have := hmax _ hins
    rw [Finset.card_insert_of_notMem heP] at this
    omega
  -- choose `D ⊆ P` of size `s - 1` containing the edge that covers the other colour of `E e`
  obtain ⟨D, hDP, hDcard, hDx⟩ :
      ∃ D ⊆ P, D.card = s - 1 ∧ ∀ x ∈ E e, x ≠ F → x ∈ D.biUnion E := by
    by_cases hx : ∃ x ∈ E e, x ≠ F
    · obtain ⟨x, hxe, hxF⟩ := hx
      obtain ⟨j₀, hj₀P, hxj₀⟩ := Finset.mem_biUnion.1 (hother x hxe hxF)
      obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq (s := P.erase j₀) (n := s - 2)
        (by rw [Finset.card_erase_of_mem hj₀P]; omega)
      have hj₀T : j₀ ∉ T := fun h => by simpa using hTsub h
      refine ⟨insert j₀ T, ?_, ?_, ?_⟩
      · intro i hi
        rcases Finset.mem_insert.1 hi with rfl | hi
        · exact hj₀P
        · exact Finset.mem_of_mem_erase (hTsub hi)
      · rw [Finset.card_insert_of_notMem hj₀T, hTcard]
        omega
      · intro y hye hyF
        have hyx : y = x := by
          by_contra hyx
          have hsub : ({F, x, y} : Finset C) ⊆ E e := by
            intro z hz
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl | rfl <;> assumption
          have h3 : ({F, x, y} : Finset C).card = 3 := by
            rw [Finset.card_eq_three]
            exact ⟨F, x, y, Ne.symm hxF, Ne.symm hyF, fun h => hyx h.symm, rfl⟩
          have := Finset.card_le_card hsub
          have := hE2 e
          omega
        subst hyx
        exact Finset.mem_biUnion.2 ⟨j₀, Finset.mem_insert_self _ _, hxj₀⟩
    · push Not at hx
      obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq (s := P) (n := s - 1) hPbig
      exact ⟨T, hTsub, hTcard, fun y hye hyF => absurd (hx y hye) hyF⟩
  have hDm : IsMatching E D :=
    ⟨fun i hi => hP.1 i (hDP hi), fun i hi j hj => hP.2 i (hDP hi) j (hDP hj)⟩
  have hDsub : D.biUnion E ⊆ Q := Finset.biUnion_subset.2 fun i _ => hEQ i
  have hDsubP : D.biUnion E ⊆ P.biUnion E := Finset.biUnion_subset_biUnion_of_subset_left _ hDP
  have h3 : (Q \ D.biUnion E).card = 3 := by
    rw [Finset.card_sdiff_of_subset hDsub, hQ, hDm.card_biUnion, hDcard]
    omega
  have hFin : F ∈ Q \ D.biUnion E := Finset.mem_sdiff.2 ⟨hFQ, fun h => hFnc (hDsubP h)⟩
  have h2 : ((Q \ D.biUnion E).erase F).card = 2 := by
    rw [Finset.card_erase_of_mem hFin, h3]
  obtain ⟨a, b, hab, hEab⟩ := Finset.card_eq_two.1 h2
  have haR : a ∈ (Q \ D.biUnion E).erase F := by rw [hEab]; simp
  have hbR : b ∈ (Q \ D.biUnion E).erase F := by rw [hEab]; simp
  rw [Finset.mem_erase, Finset.mem_sdiff] at haR hbR
  refine ⟨D, e, F, a, b, hDcard, fun he => heP (hDP he), ?_, Ne.symm haR.1, Ne.symm hbR.1, hab,
    hFe, fun ha => haR.2.2 (hDx a ha haR.1), fun hb => hbR.2.2 (hDx b hb hbR.1)⟩
  rw [← Finset.insert_erase hFin, hEab]

end Matching

end GameColor
