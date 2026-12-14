import OneThird.Dual
import OneThird.Prefix
import OneThird.NumC

/-!
# Section 2: the displacement bound (11), `|h_i - i| < 0.814`

Weighted count on an ideal (Bai–Chan Lemma 8.2, from Lemma 8.1), the stopping count (8)
and the estimate (9); the numerical part is `displacement_numeric`.
-/

open Finset

namespace OneThird

open scoped Classical

variable {α : Type} [DecidableEq α]

namespace FP

variable (P : FP α)

/-- `λ_a`: probability that a uniform extension of the ideal `I` ends at `a`. -/
noncomputable def lam (Iset : Finset α) (a : α) : ℝ := P.rho Iset {a}

/-- `Γ_a = Σ_{k=1}^n E min(λ_a, ρ_{J_k}(a))`, `J_k` the set of the first `k` entries. -/
noncomputable def Gam (Iset : Finset α) (a : α) : ℝ :=
  ∑ k ∈ Finset.range P.S.card,
    P.Ex (fun l => min (P.lam Iset a) (P.rho (l.take (k + 1)).toFinset {a}))

/-! ### Auxiliary lemmas -/

private theorem exists_of_Pr_pos {E : List α → Prop} (h : 0 < P.Pr E) : ∃ l ∈ P.ext, E l := by
  by_contra hc
  push_neg at hc
  have h1 := P.Pr_mono (E := E) (F := fun _ => False) (fun l hl hE => hc l hl hE)
  rw [P.Pr_false] at h1
  linarith

private theorem mem_restrict_ext {K : Finset α} {l : List α} :
    l ∈ (P.restrict K).ext ↔
      l.Nodup ∧ (∀ x, x ∈ l ↔ x ∈ K) ∧ l.Pairwise (fun a b => ¬ P.lt b a) := by
  rw [mem_ext]
  rfl

private theorem rho_nonneg (J T : Finset α) : 0 ≤ P.rho J T := (P.restrict J).Pr_nonneg _

private theorem getLast_mem_of_ext {K : Finset α} (hK : K.Nonempty) {l : List α}
    (hl : l ∈ (P.restrict K).ext) : ∃ y ∈ K, l.getLast? = some y := by
  obtain ⟨x, hx⟩ := hK
  have h := (P.mem_restrict_ext).1 hl
  have hxl : x ∈ l := (h.2.1 x).2 hx
  have hne : l ≠ [] := List.ne_nil_of_mem hxl
  obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.1 (mt List.getLast?_eq_none_iff.1 hne)
  exact ⟨y, (h.2.1 y).1 (List.mem_of_getLast? hy), hy⟩

private theorem rho_eq_sum (J T : Finset α) : P.rho J T = ∑ x ∈ T, P.rho J {x} := by
  unfold rho
  simp only [Pr_eq_sum]
  rw [← Finset.sum_div, Finset.sum_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro l _
  rcases hl : l.getLast? with _ | y
  · simp
  · simp [Finset.sum_ite_eq']

private theorem rho_self {J : Finset α} (hJ : J.Nonempty) : P.rho J J = 1 := by
  unfold rho
  rw [← (P.restrict J).Pr_true]
  apply Pr_congr
  intro l hl
  simp only [iff_true]
  obtain ⟨y, hy, h⟩ := P.getLast_mem_of_ext hJ hl
  exact ⟨y, hy, h⟩

private theorem rho_add_compl {J : Finset α} (hJ : J.Nonempty) (T : Finset α) :
    P.rho J T + P.rho J (J \ T) = 1 := by
  unfold rho
  rw [← (P.restrict J).Pr_or]
  · rw [← (P.restrict J).Pr_true]
    apply Pr_congr
    intro l hl
    simp only [iff_true]
    obtain ⟨y, hy, h⟩ := P.getLast_mem_of_ext hJ hl
    by_cases hyT : y ∈ T
    · exact Or.inl ⟨y, hyT, h⟩
    · exact Or.inr ⟨y, Finset.mem_sdiff.2 ⟨hy, hyT⟩, h⟩
  · rintro l _ ⟨⟨x, hx, h1⟩, ⟨y, hy, h2⟩⟩
    rw [h1] at h2
    obtain rfl : x = y := Option.some.inj h2
    exact (Finset.mem_sdiff.1 hy).2 hx

private theorem rho_mono (J : Finset α) {T T' : Finset α} (h : T ⊆ T') : P.rho J T ≤ P.rho J T' := by
  unfold rho
  apply Pr_mono
  rintro l _ ⟨x, hx, h1⟩
  exact ⟨x, h hx, h1⟩

private theorem max_of_rho_pos {J : Finset α} {a : α} (h : 0 < P.rho J {a}) :
    a ∈ J ∧ ∀ z ∈ J, ¬ P.lt a z := by
  unfold rho at h
  obtain ⟨l, hl, x, hx, hlast⟩ := (P.restrict J).exists_of_Pr_pos h
  rw [Finset.mem_singleton] at hx
  rw [hx] at hlast
  have hm := (P.mem_restrict_ext).1 hl
  refine ⟨(hm.2.1 a).1 (List.mem_of_getLast? hlast), ?_⟩
  intro z hz haz
  obtain ⟨ys, rfl⟩ := List.getLast?_eq_some_iff.1 hlast
  have hzl : z ∈ ys ++ [a] := (hm.2.1 z).2 hz
  have hza : z ≠ a := fun h => P.irrefl a (h ▸ haz)
  have hzys : z ∈ ys := by
    rcases List.mem_append.1 hzl with h | h
    · exact h
    · exact absurd (List.mem_singleton.1 h) hza
  have hpw := hm.2.2
  rw [List.pairwise_append] at hpw
  exact hpw.2.2 z hzys a (List.mem_singleton_self a) haz

private theorem rho_zero_of_not_mem {J : Finset α} {a : α} (ha : a ∉ J) : P.rho J {a} = 0 :=
  le_antisymm (not_lt.1 fun h => ha (P.max_of_rho_pos h).1) (P.rho_nonneg _ _)

private theorem bc81' (I : Inputs) {J T : Finset α} {c : α} (hJ : P.IsIdeal J) (hc : c ∈ J)
    (hmax : ∀ z ∈ J, ¬ P.lt c z) (hT : T ⊆ J.erase c) :
    P.rho J T ≤ P.rho (J.erase c) T :=
  I.bc81 P J T c hJ hc hmax hT

private theorem exists_max_in {X : Finset α} (hX : X.Nonempty) : ∃ c ∈ X, ∀ z ∈ X, ¬ P.lt c z := by
  obtain ⟨c, hc, hmin⟩ := X.exists_min_image (fun x => (X.filter (fun z => P.lt x z)).card) hX
  refine ⟨c, hc, fun z hz hcz => ?_⟩
  have h1 := hmin z hz
  have hsub : X.filter (fun y => P.lt z y) ⊂ X.filter (fun y => P.lt c y) := by
    rw [Finset.ssubset_iff_of_subset]
    · exact ⟨z, by simp [hz, hcz], by simp [P.irrefl]⟩
    · intro y hy
      simp only [Finset.mem_filter] at hy ⊢
      exact ⟨hy.1, P.trans hcz hy.2⟩
  have h2 := Finset.card_lt_card hsub
  omega

private theorem ideal_erase_max {J : Finset α} (hJ : P.IsIdeal J) {c : α} (hmax : ∀ z ∈ J, ¬ P.lt c z) :
    P.IsIdeal (J.erase c) := by
  refine ⟨(Finset.erase_subset c J).trans hJ.1, ?_⟩
  intro a ha z hz hza
  have ha' := Finset.mem_erase.1 ha
  have hzJ := hJ.2 a ha'.2 z hz hza
  refine Finset.mem_erase.2 ⟨?_, hzJ⟩
  rintro rfl
  exact hmax a ha'.2 hza

private theorem ideal_inter {J K : Finset α} (hJ : P.IsIdeal J) (hK : P.IsIdeal K) :
    P.IsIdeal (J ∩ K) :=
  ⟨Finset.inter_subset_left.trans hJ.1, fun a ha z hz hza =>
    Finset.mem_inter.2 ⟨hJ.2 a (Finset.mem_inter.1 ha).1 z hz hza,
      hK.2 a (Finset.mem_inter.1 ha).2 z hz hza⟩⟩

private theorem rho_delete_chain (I : Inputs) {J : Finset α} (hJ : P.IsIdeal J) :
    ∀ (n : ℕ) (K : Finset α), (K \ J).card = n → P.IsIdeal K → ∀ T ⊆ K ∩ J,
      P.rho K T ≤ P.rho (K ∩ J) T := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro K hn hK T hT
    rcases (K \ J).eq_empty_or_nonempty with he | hne
    · have : K ∩ J = K := by
        ext x
        simp only [Finset.mem_inter]
        constructor
        · exact fun h => h.1
        · intro hx
          refine ⟨hx, ?_⟩
          by_contra hxJ
          have : x ∈ K \ J := Finset.mem_sdiff.2 ⟨hx, hxJ⟩
          rw [he] at this
          simp at this
      rw [this]
    · obtain ⟨c, hc, hcmax⟩ := P.exists_max_in hne
      have hc' := Finset.mem_sdiff.1 hc
      have hcK : ∀ z ∈ K, ¬ P.lt c z := by
        intro z hz hcz
        by_cases hzJ : z ∈ J
        · exact hc'.2 (hJ.2 z hzJ c (hK.1 hc'.1) hcz)
        · exact hcmax z (Finset.mem_sdiff.2 ⟨hz, hzJ⟩) hcz
      have hK' := P.ideal_erase_max hK hcK
      have hcard : ((K.erase c) \ J).card < n := by
        rw [← hn]
        apply Finset.card_lt_card
        rw [Finset.ssubset_iff_of_subset]
        · exact ⟨c, hc, by simp⟩
        · intro x hx
          simp only [Finset.mem_sdiff, Finset.mem_erase] at hx ⊢
          exact ⟨hx.1.2, hx.2⟩
      have hint : (K.erase c) ∩ J = K ∩ J := by
        ext x
        simp only [Finset.mem_inter, Finset.mem_erase]
        constructor
        · exact fun h => ⟨h.1.2, h.2⟩
        · intro h
          refine ⟨⟨?_, h.1⟩, h.2⟩
          rintro rfl
          exact hc'.2 h.2
      have hTK : T ⊆ K.erase c := by
        intro x hx
        have hx' := Finset.mem_inter.1 (hT hx)
        refine Finset.mem_erase.2 ⟨?_, hx'.1⟩
        rintro rfl
        exact hc'.2 hx'.2
      calc P.rho K T ≤ P.rho (K.erase c) T := P.bc81' I hK hc'.1 hcK hTK
        _ ≤ P.rho ((K.erase c) ∩ J) T := ih _ hcard (K.erase c) rfl hK' T (hint ▸ hT)
        _ = P.rho (K ∩ J) T := by rw [hint]

private theorem rho_add_one (I : Inputs) {K : Finset α} (hK : P.IsIdeal K) {c : α} (hc : c ∈ K)
    (hmax : ∀ z ∈ K, ¬ P.lt c z) (hne : (K.erase c).Nonempty) {Y : Finset α}
    (hY : Y ⊆ K.erase c) : P.rho (K.erase c) Y ≤ P.rho K (insert c Y) := by
  have h1 := P.rho_add_compl hne Y
  have h2 := P.rho_add_compl ⟨c, hc⟩ (insert c Y)
  have hZ : K \ insert c Y = (K.erase c) \ Y := by
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
    tauto
  have h3 := P.bc81' I hK hc hmax (show (K.erase c) \ Y ⊆ K.erase c from Finset.sdiff_subset)
  rw [hZ] at h2
  linarith

private theorem rho_add_chain (I : Inputs) {K0 : Finset α} (hK0 : P.IsIdeal K0) (hne : K0.Nonempty)
    {T : Finset α} (hT : T ⊆ K0) :
    ∀ (n : ℕ) (K : Finset α), (K \ K0).card = n → P.IsIdeal K → K0 ⊆ K →
      P.rho K0 T ≤ P.rho K (T ∪ (K \ K0)) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro K hn hK hsub
    rcases (K \ K0).eq_empty_or_nonempty with he | hne'
    · rw [he, Finset.union_empty]
      have : K = K0 := by
        apply Finset.Subset.antisymm _ hsub
        intro x hx
        by_contra hx0
        have : x ∈ K \ K0 := Finset.mem_sdiff.2 ⟨hx, hx0⟩
        rw [he] at this
        simp at this
      rw [this]
    · obtain ⟨c, hc, hcmax⟩ := P.exists_max_in hne'
      have hc' := Finset.mem_sdiff.1 hc
      have hcK : ∀ z ∈ K, ¬ P.lt c z := by
        intro z hz hcz
        by_cases hz0 : z ∈ K0
        · exact hc'.2 (hK0.2 z hz0 c (hK.1 hc'.1) hcz)
        · exact hcmax z (Finset.mem_sdiff.2 ⟨hz, hz0⟩) hcz
      have hK' := P.ideal_erase_max hK hcK
      have hsub' : K0 ⊆ K.erase c := by
        intro x hx
        refine Finset.mem_erase.2 ⟨?_, hsub hx⟩
        rintro rfl
        exact hc'.2 hx
      have hcard : ((K.erase c) \ K0).card < n := by
        rw [← hn]
        apply Finset.card_lt_card
        rw [Finset.ssubset_iff_of_subset]
        · exact ⟨c, hc, by simp⟩
        · intro x hx
          simp only [Finset.mem_sdiff, Finset.mem_erase] at hx ⊢
          exact ⟨hx.1.2, hx.2⟩
      have ih' := ih _ hcard (K.erase c) rfl hK' hsub'
      have hY : T ∪ ((K.erase c) \ K0) ⊆ K.erase c :=
        Finset.union_subset (hT.trans hsub') Finset.sdiff_subset
      have hne2 : (K.erase c).Nonempty := hne.mono hsub'
      have hadd := P.rho_add_one I hK hc'.1 hcK hne2 hY
      have heq : insert c (T ∪ ((K.erase c) \ K0)) = T ∪ (K \ K0) := by
        ext x
        simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_sdiff, Finset.mem_erase]
        by_cases hx : x = c
        · subst hx
          simp [hc'.1, hc'.2]
        · simp [hx]
      rw [heq] at hadd
      exact ih'.trans hadd

private theorem eq81 (I : Inputs) {Iset J : Finset α} (hI : P.IsIdeal Iset) (hJ : P.IsIdeal J)
    {T : Finset α} (hT : T ⊆ Iset ∩ J) :
    ∑ a ∈ T, P.rho Iset {a} - ∑ a ∈ T, P.rho J {a} ≤ P.rho J (J \ Iset) := by
  rw [← P.rho_eq_sum, ← P.rho_eq_sum]
  rcases (Iset ∩ J).eq_empty_or_nonempty with he | hne
  · have hT0 : T = ∅ := Finset.subset_empty.1 (he ▸ hT)
    rw [hT0]
    have h0 : P.rho Iset ∅ = 0 := by rw [P.rho_eq_sum]; simp
    have h1 : P.rho J ∅ = 0 := by rw [P.rho_eq_sum]; simp
    rw [h0, h1, sub_zero]
    exact P.rho_nonneg _ _
  · have hIJ : P.IsIdeal (Iset ∩ J) := P.ideal_inter hI hJ
    have h1 := P.rho_delete_chain I hJ _ Iset rfl hI T hT
    have h2 := P.rho_add_chain I hIJ hne hT _ J rfl hJ Finset.inter_subset_right
    have hsd : J \ (Iset ∩ J) = J \ Iset := by
      ext x
      simp only [Finset.mem_sdiff, Finset.mem_inter]
      tauto
    have h3 : P.rho J (T ∪ (J \ (Iset ∩ J))) = P.rho J T + P.rho J (J \ Iset) := by
      rw [hsd, P.rho_eq_sum J (T ∪ _), Finset.sum_union, ← P.rho_eq_sum, ← P.rho_eq_sum]
      rw [Finset.disjoint_left]
      intro x hxT hx
      exact (Finset.mem_sdiff.1 hx).2 (Finset.mem_inter.1 (hT hxT)).1
    linarith

private theorem weighted_ineq (I : Inputs) {Iset J : Finset α} (hI : P.IsIdeal Iset)
    (hJ : P.IsIdeal J) :
    ∑ a ∈ Iset, P.lam Iset a * (if a ∈ J then 1 else 0) -
        ∑ a ∈ Iset, min (P.lam Iset a) (P.rho J {a}) ≤ P.rho J (P.S \ Iset) := by
  set T := (Iset ∩ J).filter (fun a => P.rho J {a} < P.lam Iset a) with hTdef
  have hT : T ⊆ Iset ∩ J := Finset.filter_subset _ _
  have h81 := P.eq81 I hI hJ hT
  have hmono : P.rho J (J \ Iset) ≤ P.rho J (P.S \ Iset) :=
    P.rho_mono J (Finset.sdiff_subset_sdiff hJ.1 (le_refl _))
  have hterm : ∀ a ∈ Iset, P.lam Iset a * (if a ∈ J then 1 else 0) -
      min (P.lam Iset a) (P.rho J {a}) ≤
      if a ∈ T then P.rho Iset {a} - P.rho J {a} else 0 := by
    intro a haI
    have hr := P.rho_nonneg J {a}
    have hl : 0 ≤ P.lam Iset a := P.rho_nonneg _ _
    by_cases haJ : a ∈ J
    · rw [if_pos haJ, mul_one]
      by_cases hlt : P.rho J {a} < P.lam Iset a
      · have : a ∈ T := Finset.mem_filter.2 ⟨Finset.mem_inter.2 ⟨haI, haJ⟩, hlt⟩
        rw [if_pos this, min_eq_right hlt.le]
        exact le_rfl
      · have : a ∉ T := fun h => hlt (Finset.mem_filter.1 h).2
        rw [if_neg this, min_eq_left (not_lt.1 hlt)]
        simp
    · rw [if_neg haJ, mul_zero, P.rho_zero_of_not_mem haJ, min_eq_right hl]
      have : a ∉ T := fun h => haJ (Finset.mem_inter.1 (Finset.mem_filter.1 h).1).2
      rw [if_neg this]
      simp
  have hsum : ∑ a ∈ Iset, (if a ∈ T then P.rho Iset {a} - P.rho J {a} else 0) =
      ∑ a ∈ T, P.rho Iset {a} - ∑ a ∈ T, P.rho J {a} := by
    rw [Finset.sum_ite_mem, ← Finset.sum_sub_distrib]
    congr 1
    exact Finset.inter_eq_right.2 (hT.trans Finset.inter_subset_left)
  rw [← Finset.sum_sub_distrib]
  calc _ ≤ ∑ a ∈ Iset, (if a ∈ T then P.rho Iset {a} - P.rho J {a} else 0) :=
        Finset.sum_le_sum hterm
    _ = _ := hsum
    _ ≤ _ := h81
    _ ≤ _ := hmono

private theorem getLast_take_iff {l : List α} (hl : l ∈ P.ext) {k : ℕ} (hk : k < P.S.card) {a : α}
    (ha : a ∈ P.S) : (l.take (k + 1)).getLast? = some a ↔ rk l a = k + 1 := by
  have hm := P.mem_ext.1 hl
  have hkl : k < l.length := by rw [hm.length]; exact hk
  have hal : a ∈ l := (hm.2.1 a).2 ha
  rw [List.getLast?_take]
  simp only [Nat.add_one_ne_zero, if_false, Nat.add_sub_cancel, List.getElem?_eq_getElem hkl,
    Option.some_or, Option.some.injEq]
  unfold rk
  constructor
  · intro h
    rw [← h, hm.1.idxOf_getElem k hkl]
  · intro h
    have h' : l.idxOf a = k := by omega
    subst h'
    exact List.getElem_idxOf _

private theorem mem_take_iff_rk {l : List α} (hl : l ∈ P.ext) {a : α} (ha : a ∈ P.S) (m : ℕ) :
    a ∈ (l.take m).toFinset ↔ rk l a ≤ m := by
  have hm := P.mem_ext.1 hl
  have hal : a ∈ l := (hm.2.1 a).2 ha
  rw [List.mem_toFinset, List.mem_take_iff_getElem]
  unfold rk
  constructor
  · rintro ⟨j, hj, rfl⟩
    rw [lt_min_iff] at hj
    rw [hm.1.idxOf_getElem j hj.2]
    omega
  · intro h
    have hlt := List.idxOf_lt_length_of_mem hal
    exact ⟨l.idxOf a, lt_min_iff.2 ⟨by omega, hlt⟩, List.getElem_idxOf hlt⟩

private theorem take_ideal {l : List α} (hl : l ∈ P.ext) (m : ℕ) : P.IsIdeal (l.take m).toFinset := by
  have hm := P.mem_ext.1 hl
  refine ⟨fun x hx => (hm.2.1 x).1 (List.mem_of_mem_take (List.mem_toFinset.1 hx)), ?_⟩
  intro a ha z hz hza
  have haS : a ∈ P.S := (hm.2.1 a).1 (List.mem_of_mem_take (List.mem_toFinset.1 ha))
  rw [P.mem_take_iff_rk hl haS] at ha
  rw [P.mem_take_iff_rk hl hz]
  have := P.rk_lt_rk hl hz haS hza
  omega

private theorem count_last {l : List α} (hl : l ∈ P.ext) {u : α} (hu : u ∈ P.S) :
    ∑ k ∈ range P.S.card, (if (l.take (k + 1)).getLast? = some u then (1:ℝ) else 0) = 1 := by
  have h1 := rk_pos l u
  have h2 := P.rk_le hl hu
  rw [Finset.sum_eq_single (rk l u - 1)]
  · rw [if_pos ((P.getLast_take_iff hl (by omega) hu).2 (by omega))]
  · intro k hk hne
    rw [if_neg]
    rw [P.getLast_take_iff hl (Finset.mem_range.1 hk) hu]
    omega
  · intro h
    exact absurd (Finset.mem_range.2 (by omega)) h

private theorem count_mem_take {l : List α} (hl : l ∈ P.ext) {a : α} (ha : a ∈ P.S) :
    ∑ k ∈ range P.S.card, (if a ∈ (l.take (k + 1)).toFinset then (1:ℝ) else 0) =
      P.S.card + 1 - rk l a := by
  have h1 := rk_pos l a
  have h2 := P.rk_le hl ha
  rw [Finset.sum_congr rfl (g := fun k => if rk l a ≤ k + 1 then (1:ℝ) else 0) (fun k _ => by
    by_cases h : rk l a ≤ k + 1
    · rw [if_pos ((P.mem_take_iff_rk hl ha _).2 h), if_pos h]
    · rw [if_neg (fun h' => h ((P.mem_take_iff_rk hl ha _).1 h')), if_neg h])]
  rw [Finset.sum_boole]
  have : (range P.S.card).filter (fun k => rk l a ≤ k + 1) =
      Finset.Ico (rk l a - 1) P.S.card := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    omega
  rw [this, Nat.card_Ico]
  have h3 : P.S.card - (rk l a - 1) + rk l a = P.S.card + 1 := by omega
  have h4 : ((P.S.card - (rk l a - 1) : ℕ) : ℝ) + rk l a = P.S.card + 1 := by exact_mod_cast h3
  linarith

private theorem rk_lt_Su {l : List α} (hl : l ∈ P.ext) {a : α} (ha : a ∈ P.S) : rk l a < P.Su a l := by
  unfold Su
  rw [Finset.lt_min'_iff]
  intro y hy
  rcases Finset.mem_insert.1 hy with rfl | hy
  · have := P.rk_le hl ha
    omega
  · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hy
    have hz' := Finset.mem_filter.1 hz
    exact P.rk_lt_rk hl ha hz'.1 hz'.2

private theorem Su_succ {l : List α} {a : α} (hle : P.Su a l ≤ P.S.card) :
    ∃ z ∈ P.S, P.lt a z ∧ rk l z = P.Su a l := by
  have hmem := Finset.min'_mem (insert (P.S.card + 1) ((P.above a).image (rk l)))
    (insert_nonempty _ _)
  have hS : P.Su a l = (insert (P.S.card + 1) ((P.above a).image (rk l))).min'
    (insert_nonempty _ _) := rfl
  rw [← hS] at hmem
  rcases Finset.mem_insert.1 hmem with h | h
  · omega
  · obtain ⟨z, hz, hzr⟩ := Finset.mem_image.1 h
    have hz' := Finset.mem_filter.1 hz
    exact ⟨z, hz'.1, hz'.2, hzr⟩

private theorem rho_take_pos {l : List α} (hl : l ∈ P.ext) {a : α} (ha : a ∈ P.S) {m : ℕ}
    (hm : m ≤ P.S.card) (h : 0 < P.rho (l.take m).toFinset {a}) :
    rk l a ≤ m ∧ m < P.Su a l := by
  obtain ⟨h1, h2⟩ := P.max_of_rho_pos h
  refine ⟨(P.mem_take_iff_rk hl ha m).1 h1, ?_⟩
  by_contra hc
  push_neg at hc
  obtain ⟨z, hz, haz, hzr⟩ := P.Su_succ (le_trans hc hm)
  exact h2 z ((P.mem_take_iff_rk hl hz m).2 (by omega)) haz

private theorem count_window (n lo hi : ℕ) :
    ∑ k ∈ range n, (if lo ≤ k + 1 ∧ k + 1 < hi then (1:ℝ) else 0) ≤ max ((hi : ℝ) - lo) 0 := by
  rw [Finset.sum_boole]
  have hsub : (range n).filter (fun k => lo ≤ k + 1 ∧ k + 1 < hi) ⊆
      Finset.Ico (lo - 1) (hi - 1) := by
    intro k hk
    simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_range] at hk ⊢
    omega
  have h1 := Finset.card_le_card hsub
  rw [Nat.card_Ico] at h1
  rcases le_total lo hi with h | h
  · have h2 : ((range n).filter (fun k => lo ≤ k + 1 ∧ k + 1 < hi)).card ≤ hi - lo := by omega
    have h3 : ((hi - lo : ℕ) : ℝ) = (hi : ℝ) - lo := Nat.cast_sub h
    have h4 : (((range n).filter (fun k => lo ≤ k + 1 ∧ k + 1 < hi)).card : ℝ) ≤
        ((hi - lo : ℕ) : ℝ) := by exact_mod_cast h2
    rw [h3] at h4
    exact h4.trans (le_max_left _ _)
  · have h2 : ((range n).filter (fun k => lo ≤ k + 1 ∧ k + 1 < hi)).card = 0 := by omega
    rw [h2, Nat.cast_zero]
    exact le_max_right _ _

private theorem count_slots (lo hi x k : ℕ) :
    ∑ s ∈ Icc lo hi, (if s ≤ x ∧ x + 1 ≤ s + k ∧ x ≤ hi then (1:ℝ) else 0) ≤
      k * ∑ s ∈ Icc lo hi, (if s = x then (1:ℝ) else 0) := by
  rw [Finset.sum_ite_eq', Finset.sum_boole]
  by_cases hx : x ∈ Icc lo hi
  · rw [if_pos hx, mul_one]
    have hsub : (Icc lo hi).filter (fun s => s ≤ x ∧ x + 1 ≤ s + k ∧ x ≤ hi) ⊆
        Icc (x + 1 - k) x := by
      intro s hs
      simp only [Finset.mem_filter, Finset.mem_Icc] at hs ⊢
      omega
    have h1 := Finset.card_le_card hsub
    rw [Nat.card_Icc] at h1
    have h2 : ((Icc lo hi).filter (fun s => s ≤ x ∧ x + 1 ≤ s + k ∧ x ≤ hi)).card ≤ k := by
      omega
    exact_mod_cast h2
  · rw [if_neg hx, mul_zero]
    have : (Icc lo hi).filter (fun s => s ≤ x ∧ x + 1 ≤ s + k ∧ x ≤ hi) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro s hs h
      apply hx
      rw [Finset.mem_Icc] at hs ⊢
      omega
    rw [this]
    simp

private theorem Ex_rho (k : ℕ) (a : α) : P.Ex (fun l => P.rho (l.take k).toFinset {a}) =
    P.Ex (fun l => if (l.take k).getLast? = some a then 1 else 0) := by
  have h := P.sum_rho k a (fun _ _ => 1)
  simp only [one_mul] at h
  unfold Ex
  rw [h]

private theorem Ex_rho_mul (k : ℕ) (a : α) (G : Finset α → ℝ) :
    P.Ex (fun l => G (l.take k).toFinset * P.rho (l.take k).toFinset {a}) =
      P.Ex (fun l => G (l.take k).toFinset * if (l.take k).getLast? = some a then 1 else 0) := by
  have h := P.sum_rho k a (fun s _ => G s)
  unfold Ex
  rw [h]

private theorem aux_real (s x y : ℝ) (h : x < s) :
    max (min s y - x) 0 ≤ (y - x) - max (y - s) 0 + max (-(y - x)) 0 := by
  rcases le_total y s with h2 | h2
  · rw [min_eq_right h2, max_eq_right (by linarith : y - s ≤ 0)]
    rcases le_total y x with h1 | h1
    · rw [max_eq_right (by linarith : y - x ≤ 0), max_eq_left (by linarith : (0:ℝ) ≤ -(y - x))]
      linarith
    · rw [max_eq_left (by linarith : 0 ≤ y - x), max_eq_right (by linarith : -(y - x) ≤ 0)]
      linarith
  · rw [min_eq_left h2, max_eq_left (by linarith : 0 ≤ y - s), max_eq_left (by linarith : 0 ≤ s - x),
      max_eq_right (by linarith : -(y - x) ≤ 0)]
    linarith

private theorem aux_b1 {p q ℓ b1 k : ℝ} (hℓ : 1 ≤ ℓ) (hk : 0 ≤ k) (hp : p ≤ q) (hb1 : ℓ * b1 = p) :
    k * b1 ≤ k * q / ℓ := by
  have hℓ0 : 0 < ℓ := by linarith
  rw [le_div_iff₀ hℓ0]
  have : k * b1 * ℓ = k * p := by rw [← hb1]; ring
  rw [this]
  exact mul_le_mul_of_nonneg_left hp hk

private theorem aux_b12 {p q ℓ b1 b2 k : ℝ} (hℓ : 1 ≤ ℓ) (hk : 1 ≤ k) (hp : p ≤ q) (hb1 : ℓ * b1 = p)
    (hb2 : b2 ≤ p * (1 + 1 / ℓ) ^ 1 / ℓ) :
    b1 + (k - 1) * b2 ≤ k * q / ℓ + (k - 1) * q / ℓ ^ 2 := by
  have hℓ0 : 0 < ℓ := by linarith
  have hℓne : ℓ ≠ 0 := hℓ0.ne'
  have e1 : b1 = p / ℓ := (eq_div_iff hℓne).2 (by rw [mul_comm]; exact hb1)
  have e2 : p * (1 + 1 / ℓ) ^ 1 / ℓ = p / ℓ + p / ℓ ^ 2 := by
    field_simp
  rw [e2] at hb2
  have h3 : (k - 1) * b2 ≤ (k - 1) * (p / ℓ + p / ℓ ^ 2) :=
    mul_le_mul_of_nonneg_left hb2 (by linarith)
  have h4 : p / ℓ ≤ q / ℓ := div_le_div_of_nonneg_right hp hℓ0.le
  have h5 : p / ℓ ^ 2 ≤ q / ℓ ^ 2 := div_le_div_of_nonneg_right hp (by positivity)
  have h6 : k * (p / ℓ) ≤ k * (q / ℓ) := mul_le_mul_of_nonneg_left h4 (by linarith)
  have h7 : (k - 1) * (p / ℓ ^ 2) ≤ (k - 1) * (q / ℓ ^ 2) :=
    mul_le_mul_of_nonneg_left h5 (by linarith)
  have e3 : b1 + (k - 1) * (p / ℓ + p / ℓ ^ 2) = k * (p / ℓ) + (k - 1) * (p / ℓ ^ 2) := by
    rw [e1]; ring
  have e4 : k * q / ℓ + (k - 1) * q / ℓ ^ 2 = k * (q / ℓ) + (k - 1) * (q / ℓ ^ 2) := by ring
  linarith

private theorem aux_R {p q ℓ : ℝ} (k : ℕ) (hℓ : 1 ≤ ℓ) (hp : p ≤ q) :
    p * ℓ * (1 + 1 / ℓ) ^ k ≤ q * ℓ * (1 + 1 / ℓ) ^ k := by
  have h1 : (0:ℝ) ≤ 1 / ℓ := div_nonneg zero_le_one (by linarith)
  have hR : (0:ℝ) ≤ (1 + 1 / ℓ) ^ k := pow_nonneg (by linarith) k
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hp (by linarith)) hR

private theorem Pr_dif_gt {a b : α} (ha : a ∈ P.S) (hb : b ∈ P.S) (k : ℕ) :
    P.Pr (fun l => (k : ℤ) < dif a b l) ≤
      (P.h b - P.h a) - k + P.Ex (fun l => max ((k : ℝ) - dif a b l) 0) := by
  have e : P.Ex (fun l => max ((dif a b l : ℝ) - k) 0) =
      P.Ex (fun l => ((dif a b l : ℝ) - k) + max ((k : ℝ) - dif a b l) 0) := by
    apply P.Ex_congr
    intro l _
    rcases le_total ((dif a b l : ℝ)) k with hc | hc
    · rw [max_eq_right (by linarith), max_eq_left (by linarith)]
      ring
    · rw [max_eq_left (by linarith), max_eq_right (by linarith)]
      ring
  rw [P.Ex_add, P.Ex_sub, P.Ex_const, ← P.h_sub_h ha hb] at e
  rw [← e, ← P.Ex_indicator]
  apply P.Ex_mono
  intro l _
  split_ifs with hc
  · have : (k : ℝ) + 1 ≤ (dif a b l : ℝ) := by
      exact_mod_cast (show (k : ℤ) + 1 ≤ dif a b l from hc)
    exact le_max_of_le_left (by linarith)
  · exact le_max_right _ _

theorem lam_nonneg (Iset : Finset α) (a : α) : 0 ≤ P.lam Iset a := P.rho_nonneg _ _

theorem lam_sum {Iset : Finset α} (hI : P.IsIdeal Iset) (hne : Iset.Nonempty) :
    ∑ a ∈ Iset, P.lam Iset a = 1 := by
  unfold lam
  rw [← P.rho_eq_sum, P.rho_self hne]

theorem max_of_lam_pos {Iset : Finset α} (hI : P.IsIdeal Iset) {a : α}
    (hpos : 0 < P.lam Iset a) : a ∈ Iset ∧ ∀ z ∈ Iset, ¬ P.lt a z :=
  P.max_of_rho_pos hpos

theorem Gam_zero {Iset : Finset α} {a : α} (h : P.lam Iset a = 0) : P.Gam Iset a = 0 := by
  unfold Gam
  apply Finset.sum_eq_zero
  intro k _
  rw [h]
  calc P.Ex (fun l => min 0 (P.rho (l.take (k + 1)).toFinset {a})) = P.Ex (fun _ => 0) :=
        P.Ex_congr (fun l _ => min_eq_left (P.rho_nonneg _ _))
    _ = 0 := P.Ex_const 0

theorem Gam_le_one {Iset : Finset α} {a : α} (ha : a ∈ P.S) : P.Gam Iset a ≤ 1 := by
  unfold Gam
  calc ∑ k ∈ range P.S.card,
          P.Ex (fun l => min (P.lam Iset a) (P.rho (l.take (k + 1)).toFinset {a}))
      ≤ ∑ k ∈ range P.S.card, P.Ex (fun l => P.rho (l.take (k + 1)).toFinset {a}) := by
        apply Finset.sum_le_sum
        intro k _
        apply P.Ex_mono
        intro l _
        exact min_le_right _ _
    _ = ∑ k ∈ range P.S.card,
          P.Ex (fun l => if (l.take (k + 1)).getLast? = some a then 1 else 0) :=
        Finset.sum_congr rfl (fun k _ => P.Ex_rho (k + 1) a)
    _ = P.Ex (fun l => ∑ k ∈ range P.S.card,
          if (l.take (k + 1)).getLast? = some a then 1 else 0) := (P.Ex_sum _ _).symm
    _ = P.Ex (fun _ => 1) := P.Ex_congr (fun l hl => P.count_last hl ha)
    _ = 1 := P.Ex_const 1

theorem Gam_le_lam_w {Iset : Finset α} {a : α} (ha : a ∈ P.S) :
    P.Gam Iset a ≤ P.lam Iset a * P.w a := by
  have hla : 0 ≤ P.lam Iset a := P.lam_nonneg Iset a
  unfold Gam
  calc ∑ k ∈ range P.S.card,
          P.Ex (fun l => min (P.lam Iset a) (P.rho (l.take (k + 1)).toFinset {a}))
      ≤ ∑ k ∈ range P.S.card, P.lam Iset a *
          P.Ex (fun l => if rk l a ≤ k + 1 ∧ k + 1 < P.Su a l then 1 else 0) := by
        apply Finset.sum_le_sum
        intro k hk
        rw [← P.Ex_const_mul]
        apply P.Ex_mono
        intro l hl
        have hkn : k + 1 ≤ P.S.card := Finset.mem_range.1 hk
        rcases lt_or_ge 0 (P.rho (l.take (k + 1)).toFinset {a}) with hpos | hnp
        · rw [if_pos (P.rho_take_pos hl ha hkn hpos), mul_one]
          exact min_le_left _ _
        · have : 0 ≤ P.lam Iset a *
              (if rk l a ≤ k + 1 ∧ k + 1 < P.Su a l then (1:ℝ) else 0) :=
            mul_nonneg hla (by split_ifs <;> norm_num)
          linarith [min_le_right (P.lam Iset a) (P.rho (l.take (k + 1)).toFinset {a})]
    _ = P.lam Iset a * P.Ex (fun l => ∑ k ∈ range P.S.card,
          if rk l a ≤ k + 1 ∧ k + 1 < P.Su a l then 1 else 0) := by
        rw [← Finset.mul_sum, P.Ex_sum]
    _ ≤ P.lam Iset a * P.Ex (fun l => (P.Su a l : ℝ) - rk l a) := by
        apply mul_le_mul_of_nonneg_left _ hla
        apply P.Ex_mono
        intro l hl
        have h1 := count_window P.S.card (rk l a) (P.Su a l)
        have h2 := P.rk_lt_Su hl ha
        have h3 : (0:ℝ) ≤ (P.Su a l : ℝ) - rk l a := by
          have : (rk l a : ℝ) < P.Su a l := by exact_mod_cast h2
          linarith
        rw [max_eq_left h3] at h1
        exact h1
    _ = P.lam Iset a * P.w a := by rw [P.w_eq_Su ha]

/-- Bai–Chan Lemma 8.2. -/
theorem bc82 (I : Inputs) {Iset : Finset α} (hI : P.IsIdeal Iset) (hne : Iset.Nonempty) :
    (Iset.card + 1 : ℝ) - ∑ a ∈ Iset, P.lam Iset a * P.h a ≤ ∑ a ∈ Iset, P.Gam Iset a := by
  have hpt : ∀ l ∈ P.ext,
      ∑ a ∈ Iset, P.lam Iset a * ∑ k ∈ range P.S.card,
          (if a ∈ (l.take (k + 1)).toFinset then (1:ℝ) else 0) -
        ∑ u ∈ P.S \ Iset, ∑ k ∈ range P.S.card, P.rho (l.take (k + 1)).toFinset {u} ≤
      ∑ a ∈ Iset, ∑ k ∈ range P.S.card,
          min (P.lam Iset a) (P.rho (l.take (k + 1)).toFinset {a}) := by
    intro l hl
    have hk : ∀ k ∈ range P.S.card,
        ∑ a ∈ Iset, P.lam Iset a * (if a ∈ (l.take (k + 1)).toFinset then (1:ℝ) else 0) ≤
          ∑ a ∈ Iset, min (P.lam Iset a) (P.rho (l.take (k + 1)).toFinset {a}) +
          ∑ u ∈ P.S \ Iset, P.rho (l.take (k + 1)).toFinset {u} := by
      intro k _
      have := P.weighted_ineq I hI (P.take_ideal hl (k + 1))
      rw [P.rho_eq_sum] at this
      linarith
    have hs := Finset.sum_le_sum hk
    rw [Finset.sum_add_distrib] at hs
    have eA : ∑ a ∈ Iset, P.lam Iset a * ∑ k ∈ range P.S.card,
          (if a ∈ (l.take (k + 1)).toFinset then (1:ℝ) else 0) =
        ∑ k ∈ range P.S.card, ∑ a ∈ Iset,
          P.lam Iset a * (if a ∈ (l.take (k + 1)).toFinset then (1:ℝ) else 0) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.mul_sum]
    have eB : ∑ a ∈ Iset, ∑ k ∈ range P.S.card,
          min (P.lam Iset a) (P.rho (l.take (k + 1)).toFinset {a}) =
        ∑ k ∈ range P.S.card, ∑ a ∈ Iset,
          min (P.lam Iset a) (P.rho (l.take (k + 1)).toFinset {a}) := Finset.sum_comm
    have eC : ∑ u ∈ P.S \ Iset, ∑ k ∈ range P.S.card, P.rho (l.take (k + 1)).toFinset {u} =
        ∑ k ∈ range P.S.card, ∑ u ∈ P.S \ Iset, P.rho (l.take (k + 1)).toFinset {u} :=
      Finset.sum_comm
    rw [eA, eB, eC]
    linarith
  have hmain := P.Ex_mono hpt
  rw [P.Ex_sub] at hmain
  have eA : P.Ex (fun l => ∑ a ∈ Iset, P.lam Iset a * ∑ k ∈ range P.S.card,
      (if a ∈ (l.take (k + 1)).toFinset then (1:ℝ) else 0)) =
      ∑ a ∈ Iset, P.lam Iset a * (P.S.card + 1 - P.h a) := by
    rw [P.Ex_sum]
    apply Finset.sum_congr rfl
    intro a ha
    rw [P.Ex_const_mul]
    congr 1
    have haS := hI.1 ha
    have : P.Ex (fun l => (P.S.card : ℝ) + 1 - rk l a) = P.S.card + 1 - P.h a := by
      rw [P.Ex_sub, P.Ex_const]
      rfl
    rw [← this]
    exact P.Ex_congr (fun l hl => P.count_mem_take hl haS)
  have eC : P.Ex (fun l => ∑ u ∈ P.S \ Iset, ∑ k ∈ range P.S.card,
      P.rho (l.take (k + 1)).toFinset {u}) = ((P.S \ Iset).card : ℝ) := by
    rw [P.Ex_sum]
    rw [Finset.sum_congr rfl (g := fun _ => (1:ℝ))]
    · simp
    intro u hu
    have huS := (Finset.mem_sdiff.1 hu).1
    rw [P.Ex_sum, Finset.sum_congr rfl (fun k _ => P.Ex_rho (k + 1) u), ← P.Ex_sum]
    exact (P.Ex_congr (fun l hl => P.count_last hl huS)).trans (P.Ex_const 1)
  have eB : P.Ex (fun l => ∑ a ∈ Iset, ∑ k ∈ range P.S.card,
      min (P.lam Iset a) (P.rho (l.take (k + 1)).toFinset {a})) =
      ∑ a ∈ Iset, P.Gam Iset a := by
    rw [P.Ex_sum]
    apply Finset.sum_congr rfl
    intro a _
    rw [P.Ex_sum]
    rfl
  rw [eA, eB, eC] at hmain
  have hsum := P.lam_sum hI hne
  have e1 : ∑ a ∈ Iset, P.lam Iset a * (P.S.card + 1 - P.h a) =
      (P.S.card + 1) * ∑ a ∈ Iset, P.lam Iset a - ∑ a ∈ Iset, P.lam Iset a * P.h a := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro a _
    ring
  have hcard : (((P.S \ Iset).card : ℕ) : ℝ) = P.S.card - Iset.card := by
    rw [Finset.card_sdiff_of_subset hI.1, Nat.cast_sub (Finset.card_le_card hI.1)]
  rw [e1, hsum, hcard] at hmain
  linarith

/-- The slack `s_J` of Bai–Chan (8.1) at a cut `J`, for the ideal `I`:
`ρ_J(P \ I) - Σ_{a ∈ I} (λ_a 1_{a ∈ J} - ρ_J(a))_+`. -/
noncomputable def slack (Iset J : Finset α) : ℝ :=
  P.rho J (P.S \ Iset) -
    ∑ a ∈ Iset, max ((if a ∈ J then P.lam Iset a else 0) - P.rho J {a}) 0

/-- `𝒮 = Σ_{k=1}^n E s_{J_k}`. -/
noncomputable def Slk (Iset : Finset α) : ℝ :=
  ∑ k ∈ Finset.range P.S.card, P.Ex (fun l => P.slack Iset (l.take (k + 1)).toFinset)

/-- One term of the slack, rewritten. -/
private theorem slack_term (Iset J : Finset α) (a : α) :
    max ((if a ∈ J then P.lam Iset a else 0) - P.rho J {a}) 0 =
      P.lam Iset a * (if a ∈ J then 1 else 0) - min (P.lam Iset a) (P.rho J {a}) := by
  have hla := P.lam_nonneg Iset a
  have hr := P.rho_nonneg J {a}
  by_cases haJ : a ∈ J
  · simp only [haJ, if_true, mul_one]
    rcases le_total (P.lam Iset a) (P.rho J {a}) with h | h
    · rw [min_eq_left h, max_eq_right (by linarith)]
      ring
    · rw [min_eq_right h, max_eq_left (by linarith)]
  · have h0 : P.rho J {a} = 0 := by
      rcases lt_or_eq_of_le hr with hpos | h0
      · exact absurd (P.max_of_rho_pos hpos).1 haJ
      · exact h0.symm
    simp only [haJ, if_false, h0, mul_zero, min_eq_right hla]
    norm_num

private theorem slack_eq (Iset J : Finset α) :
    P.slack Iset J = P.rho J (P.S \ Iset) -
      (∑ a ∈ Iset, P.lam Iset a * (if a ∈ J then 1 else 0) -
        ∑ a ∈ Iset, min (P.lam Iset a) (P.rho J {a})) := by
  unfold slack
  rw [Finset.sum_congr rfl (fun a _ => P.slack_term Iset J a), Finset.sum_sub_distrib]

/-- Bai–Chan (8.1): the slack is nonnegative at every ideal. -/
theorem slack_nonneg (I : Inputs) {Iset J : Finset α} (hI : P.IsIdeal Iset)
    (hne : Iset.Nonempty) (hJ : P.IsIdeal J) : 0 ≤ P.slack Iset J := by
  rw [P.slack_eq]
  have := P.weighted_ineq I hI hJ
  linarith

theorem Slk_nonneg (I : Inputs) {Iset : Finset α} (hI : P.IsIdeal Iset) (hne : Iset.Nonempty) :
    0 ≤ P.Slk Iset := by
  unfold Slk
  apply Finset.sum_nonneg
  intro k _
  apply P.Ex_nonneg
  intro l hl
  exact P.slack_nonneg I hI hne (P.take_ideal hl (k + 1))

/-- Bai–Chan Lemma 8.2 with the slack kept: an identity. -/
theorem bc82_eq {Iset : Finset α} (hI : P.IsIdeal Iset) (hne : Iset.Nonempty) :
    (Iset.card + 1 : ℝ) - ∑ a ∈ Iset, P.lam Iset a * P.h a + P.Slk Iset =
      ∑ a ∈ Iset, P.Gam Iset a := by
  have hpt : ∀ l ∈ P.ext,
      ∑ a ∈ Iset, P.lam Iset a * ∑ k ∈ range P.S.card,
          (if a ∈ (l.take (k + 1)).toFinset then (1:ℝ) else 0) -
        ∑ u ∈ P.S \ Iset, ∑ k ∈ range P.S.card, P.rho (l.take (k + 1)).toFinset {u} +
        ∑ k ∈ range P.S.card, P.slack Iset (l.take (k + 1)).toFinset =
      ∑ a ∈ Iset, ∑ k ∈ range P.S.card,
          min (P.lam Iset a) (P.rho (l.take (k + 1)).toFinset {a}) := by
    intro l hl
    have hk : ∀ k ∈ range P.S.card,
        ∑ a ∈ Iset, P.lam Iset a * (if a ∈ (l.take (k + 1)).toFinset then (1:ℝ) else 0) -
          ∑ u ∈ P.S \ Iset, P.rho (l.take (k + 1)).toFinset {u} +
          P.slack Iset (l.take (k + 1)).toFinset =
        ∑ a ∈ Iset, min (P.lam Iset a) (P.rho (l.take (k + 1)).toFinset {a}) := by
      intro k _
      rw [P.slack_eq, P.rho_eq_sum (l.take (k + 1)).toFinset (P.S \ Iset)]
      ring
    have hs := Finset.sum_congr rfl hk
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib] at hs
    have eA : ∑ a ∈ Iset, P.lam Iset a * ∑ k ∈ range P.S.card,
          (if a ∈ (l.take (k + 1)).toFinset then (1:ℝ) else 0) =
        ∑ k ∈ range P.S.card, ∑ a ∈ Iset,
          P.lam Iset a * (if a ∈ (l.take (k + 1)).toFinset then (1:ℝ) else 0) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.mul_sum]
    have eB : ∑ a ∈ Iset, ∑ k ∈ range P.S.card,
          min (P.lam Iset a) (P.rho (l.take (k + 1)).toFinset {a}) =
        ∑ k ∈ range P.S.card, ∑ a ∈ Iset,
          min (P.lam Iset a) (P.rho (l.take (k + 1)).toFinset {a}) := Finset.sum_comm
    have eC : ∑ u ∈ P.S \ Iset, ∑ k ∈ range P.S.card, P.rho (l.take (k + 1)).toFinset {u} =
        ∑ k ∈ range P.S.card, ∑ u ∈ P.S \ Iset, P.rho (l.take (k + 1)).toFinset {u} :=
      Finset.sum_comm
    rw [eA, eB, eC]
    linarith
  have hmain := P.Ex_congr hpt
  rw [P.Ex_add, P.Ex_sub] at hmain
  have eA : P.Ex (fun l => ∑ a ∈ Iset, P.lam Iset a * ∑ k ∈ range P.S.card,
      (if a ∈ (l.take (k + 1)).toFinset then (1:ℝ) else 0)) =
      ∑ a ∈ Iset, P.lam Iset a * (P.S.card + 1 - P.h a) := by
    rw [P.Ex_sum]
    apply Finset.sum_congr rfl
    intro a ha
    rw [P.Ex_const_mul]
    congr 1
    have haS := hI.1 ha
    have : P.Ex (fun l => (P.S.card : ℝ) + 1 - rk l a) = P.S.card + 1 - P.h a := by
      rw [P.Ex_sub, P.Ex_const]
      rfl
    rw [← this]
    exact P.Ex_congr (fun l hl => P.count_mem_take hl haS)
  have eC : P.Ex (fun l => ∑ u ∈ P.S \ Iset, ∑ k ∈ range P.S.card,
      P.rho (l.take (k + 1)).toFinset {u}) = ((P.S \ Iset).card : ℝ) := by
    rw [P.Ex_sum]
    rw [Finset.sum_congr rfl (g := fun _ => (1:ℝ))]
    · simp
    intro u hu
    have huS := (Finset.mem_sdiff.1 hu).1
    rw [P.Ex_sum, Finset.sum_congr rfl (fun k _ => P.Ex_rho (k + 1) u), ← P.Ex_sum]
    exact (P.Ex_congr (fun l hl => P.count_last hl huS)).trans (P.Ex_const 1)
  have eB : P.Ex (fun l => ∑ a ∈ Iset, ∑ k ∈ range P.S.card,
      min (P.lam Iset a) (P.rho (l.take (k + 1)).toFinset {a})) =
      ∑ a ∈ Iset, P.Gam Iset a := by
    rw [P.Ex_sum]
    apply Finset.sum_congr rfl
    intro a _
    rw [P.Ex_sum]
    rfl
  have eD : P.Ex (fun l => ∑ k ∈ range P.S.card, P.slack Iset (l.take (k + 1)).toFinset) =
      P.Slk Iset := by
    rw [P.Ex_sum]
    rfl
  rw [eA, eB, eC, eD] at hmain
  have hsum := P.lam_sum hI hne
  have e1 : ∑ a ∈ Iset, P.lam Iset a * (P.S.card + 1 - P.h a) =
      (P.S.card + 1) * ∑ a ∈ Iset, P.lam Iset a - ∑ a ∈ Iset, P.lam Iset a * P.h a := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro a _
    ring
  have hcard : (((P.S \ Iset).card : ℕ) : ℝ) = P.S.card - Iset.card := by
    rw [Finset.card_sdiff_of_subset hI.1, Nat.cast_sub (Finset.card_le_card hI.1)]
  rw [e1, hsum, hcard] at hmain
  linarith

/-- The stopping count: Bai–Chan (9.1) with `i = 0`. -/
theorem stop_count {Iset : Finset α} {a b : α} (ha : a ∈ P.S) (hb : b ∈ P.S) (hab : a ≠ b) :
    P.Gam Iset a ≤ P.prec b a +
      P.lam Iset a * P.Ex (fun l => max (((min (P.Su a l) (rk l b) : ℕ) : ℝ) - rk l a) 0) := by
  have hla : 0 ≤ P.lam Iset a := P.lam_nonneg Iset a
  unfold Gam
  have key : ∀ k ∈ range P.S.card,
      P.Ex (fun l => min (P.lam Iset a) (P.rho (l.take (k + 1)).toFinset {a})) ≤
        P.Ex (fun l => (if b ∈ (l.take (k + 1)).toFinset then (1:ℝ) else 0) *
          P.rho (l.take (k + 1)).toFinset {a}) +
        P.lam Iset a * P.Ex (fun l =>
          if rk l a ≤ k + 1 ∧ k + 1 < min (P.Su a l) (rk l b) then (1:ℝ) else 0) := by
    intro k hk
    have hkn : k + 1 ≤ P.S.card := Finset.mem_range.1 hk
    rw [← P.Ex_const_mul, ← P.Ex_add]
    apply P.Ex_mono
    intro l hl
    have hρ := P.rho_nonneg (l.take (k + 1)).toFinset {a}
    have hind : 0 ≤ P.lam Iset a *
        (if rk l a ≤ k + 1 ∧ k + 1 < min (P.Su a l) (rk l b) then (1:ℝ) else 0) :=
      mul_nonneg hla (by split_ifs <;> norm_num)
    by_cases hbJ : b ∈ (l.take (k + 1)).toFinset
    · rw [if_pos hbJ, one_mul]
      linarith [min_le_right (P.lam Iset a) (P.rho (l.take (k + 1)).toFinset {a})]
    · rw [if_neg hbJ, zero_mul, zero_add]
      rcases lt_or_ge 0 (P.rho (l.take (k + 1)).toFinset {a}) with hpos | hnp
      · obtain ⟨h1, h2⟩ := P.rho_take_pos hl ha hkn hpos
        rw [P.mem_take_iff_rk hl hb] at hbJ
        rw [if_pos ⟨h1, lt_min h2 (by omega)⟩, mul_one]
        exact min_le_left _ _
      · linarith [min_le_right (P.lam Iset a) (P.rho (l.take (k + 1)).toFinset {a})]
  have hA : ∑ k ∈ range P.S.card,
      P.Ex (fun l => (if b ∈ (l.take (k + 1)).toFinset then (1:ℝ) else 0) *
        P.rho (l.take (k + 1)).toFinset {a}) = P.prec b a := by
    rw [Finset.sum_congr rfl
      (fun k _ => P.Ex_rho_mul (k + 1) a (fun s => if b ∈ s then (1:ℝ) else 0)), ← P.Ex_sum]
    unfold prec
    rw [← P.Ex_indicator]
    apply P.Ex_congr
    intro l hl
    have h1 := rk_pos l a
    have h2 := P.rk_le hl ha
    rw [Finset.sum_eq_single (rk l a - 1)]
    · rw [if_pos ((P.getLast_take_iff hl (by omega) ha).2 (by omega)), mul_one,
        show rk l a - 1 + 1 = rk l a by omega]
      by_cases hlt : rk l b < rk l a
      · rw [if_pos ((P.mem_take_iff_rk hl hb _).2 hlt.le), if_pos hlt]
      · rw [if_neg hlt, if_neg]
        rw [P.mem_take_iff_rk hl hb]
        intro hle
        have : rk l b ≠ rk l a := fun h => hab (P.rk_inj hl ha hb h.symm)
        omega
    · intro k hk hne
      apply mul_eq_zero_of_right
      rw [if_neg]
      rw [P.getLast_take_iff hl (Finset.mem_range.1 hk) ha]
      omega
    · intro h
      exact absurd (Finset.mem_range.2 (by omega)) h
  have hB : ∑ k ∈ range P.S.card, P.Ex (fun l =>
        if rk l a ≤ k + 1 ∧ k + 1 < min (P.Su a l) (rk l b) then (1:ℝ) else 0) ≤
      P.Ex (fun l => max (((min (P.Su a l) (rk l b) : ℕ) : ℝ) - rk l a) 0) := by
    rw [← P.Ex_sum]
    apply P.Ex_mono
    intro l _
    exact count_window _ _ _
  refine (Finset.sum_le_sum key).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, hA]
  linarith [mul_le_mul_of_nonneg_left hB hla]

/-- If `b` is not after the first successor of `a`, positive values of `D` take one slot
each and start at `1`. -/
theorem B_count {a b : α} (h : P.Incomp a b) (k : ℕ) :
    P.Pr (fun l => 0 < dif a b l ∧ dif a b l ≤ k ∧ rk l b ≤ P.Su a l) ≤ k * P.bj a b 1 := by
  have ha := h.1
  have hb := h.2.1
  have hab := h.2.2.1
  unfold bj
  rw [P.Pr_eq_sum, P.Pr_eq_sum, ← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (le_of_lt P.e_pos_real)
  rw [P.sum_ext_insert ha, P.sum_ext_insert ha, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro l' hl'
  have hm := (P.er a).mem_ext.1 hl'
  have hal' : a ∉ l' := fun h' => by
    have := (hm.2.1 a).1 h'
    simp [er, restrict] at this
  have hbl' : b ∈ l' := (hm.2.1 b).2 (by simp [er, restrict, hb, Ne.symm hab])
  have hhi := P.hi_le_length (a := a) l'
  calc _ ≤ ∑ s ∈ Icc (P.lo a l') (P.hi a l'),
        (if s ≤ l'.idxOf b ∧ l'.idxOf b + 1 ≤ s + k ∧ l'.idxOf b ≤ P.hi a l' then (1:ℝ)
          else 0) := by
        apply Finset.sum_le_sum
        intro s hs
        have hs' := Finset.mem_Icc.1 hs
        have hsl : s ≤ l'.length := le_trans hs'.2 hhi
        rw [P.Su_insertIdx ha hl' hs'.1 hs'.2]
        unfold dif
        rw [rk_insertIdx_self hal' hsl, rk_insertIdx_of_mem hal' hbl' hsl]
        unfold rk
        split_ifs <;> first | (exfalso; omega) | norm_num
    _ ≤ k * ∑ s ∈ Icc (P.lo a l') (P.hi a l'), (if s = l'.idxOf b then (1:ℝ) else 0) :=
        count_slots _ _ _ _
    _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg k)
        apply Finset.sum_le_sum
        intro s hs
        have hs' := Finset.mem_Icc.1 hs
        have hsl : s ≤ l'.length := le_trans hs'.2 hhi
        unfold dif
        rw [rk_insertIdx_self hal' hsl, rk_insertIdx_of_mem hal' hbl' hsl]
        unfold rk
        split_ifs <;> first | (exfalso; omega) | norm_num

/-- (8). -/
theorem eq8 (I : Inputs) {Iset : Finset α} {a b : α} (h : P.Incomp a b)
    (hp : P.pn a b ≤ 6141/20000) :
    P.Gam Iset a - P.lam Iset a * (P.h b - P.h a) ≤
      6141/20000 + P.lam Iset a *
        (6141/20000 * P.ell a b - P.Ex (fun l => max ((rk l b : ℝ) - P.Su a l) 0)) := by
  have ha := h.1
  have hb := h.2.1
  have hab := h.2.2.1
  have hla : 0 ≤ P.lam Iset a := P.lam_nonneg Iset a
  have hsc := P.stop_count (Iset := Iset) ha hb hab
  have hpt : P.Ex (fun l => max (((min (P.Su a l) (rk l b) : ℕ) : ℝ) - rk l a) 0) ≤
      (P.h b - P.h a) - P.Ex (fun l => max ((rk l b : ℝ) - P.Su a l) 0) +
        P.Ex (fun l => max (-(dif a b l : ℝ)) 0) := by
    rw [P.h_sub_h ha hb, ← P.Ex_sub, ← P.Ex_add]
    apply P.Ex_mono
    intro l hl
    have h1 := P.rk_lt_Su hl ha
    have h1' : (rk l a : ℝ) < P.Su a l := by exact_mod_cast h1
    have := aux_real (P.Su a l) (rk l a) (rk l b) h1'
    simp only [dif, Nat.cast_min]
    push_cast
    exact this
  have hN := P.negpart_bound I h
  have hell := P.one_le_ell h
  rw [← P.pn_eq_prec] at hsc
  have h2 : P.lam Iset a * P.Ex (fun l => max (((min (P.Su a l) (rk l b) : ℕ) : ℝ) - rk l a) 0)
      ≤ P.lam Iset a * ((P.h b - P.h a) - P.Ex (fun l => max ((rk l b : ℝ) - P.Su a l) 0) +
        6141/20000 * P.ell a b) := by
    apply mul_le_mul_of_nonneg_left _ hla
    have : P.pn a b * P.ell a b ≤ 6141/20000 * P.ell a b :=
      mul_le_mul_of_nonneg_right hp (by linarith)
    linarith
  have key : P.lam Iset a * ((P.h b - P.h a) - P.Ex (fun l => max ((rk l b : ℝ) - P.Su a l) 0) +
        6141/20000 * P.ell a b) = P.lam Iset a * (P.h b - P.h a) + P.lam Iset a *
        (6141/20000 * P.ell a b - P.Ex (fun l => max ((rk l b : ℝ) - P.Su a l) 0)) := by ring
  linarith

/-- (8) with `p = Pr(b ◁ a)` kept in the first term. -/
theorem eq8p (I : Inputs) {Iset : Finset α} {a b : α} (h : P.Incomp a b)
    (hp : P.pn a b ≤ 6141/20000) :
    P.Gam Iset a - P.lam Iset a * (P.h b - P.h a) ≤
      P.pn a b + P.lam Iset a *
        (6141/20000 * P.ell a b - P.Ex (fun l => max ((rk l b : ℝ) - P.Su a l) 0)) := by
  have ha := h.1
  have hb := h.2.1
  have hab := h.2.2.1
  have hla : 0 ≤ P.lam Iset a := P.lam_nonneg Iset a
  have hsc := P.stop_count (Iset := Iset) ha hb hab
  have hpt : P.Ex (fun l => max (((min (P.Su a l) (rk l b) : ℕ) : ℝ) - rk l a) 0) ≤
      (P.h b - P.h a) - P.Ex (fun l => max ((rk l b : ℝ) - P.Su a l) 0) +
        P.Ex (fun l => max (-(dif a b l : ℝ)) 0) := by
    rw [P.h_sub_h ha hb, ← P.Ex_sub, ← P.Ex_add]
    apply P.Ex_mono
    intro l hl
    have h1 := P.rk_lt_Su hl ha
    have h1' : (rk l a : ℝ) < P.Su a l := by exact_mod_cast h1
    have := aux_real (P.Su a l) (rk l a) (rk l b) h1'
    simp only [dif, Nat.cast_min]
    push_cast
    exact this
  have hN := P.negpart_bound I h
  have hell := P.one_le_ell h
  rw [← P.pn_eq_prec] at hsc
  have h2 : P.lam Iset a * P.Ex (fun l => max (((min (P.Su a l) (rk l b) : ℕ) : ℝ) - rk l a) 0)
      ≤ P.lam Iset a * ((P.h b - P.h a) - P.Ex (fun l => max ((rk l b : ℝ) - P.Su a l) 0) +
        6141/20000 * P.ell a b) := by
    apply mul_le_mul_of_nonneg_left _ hla
    have : P.pn a b * P.ell a b ≤ 6141/20000 * P.ell a b :=
      mul_le_mul_of_nonneg_right hp (by linarith)
    linarith
  have key : P.lam Iset a * ((P.h b - P.h a) - P.Ex (fun l => max ((rk l b : ℝ) - P.Su a l) 0) +
        6141/20000 * P.ell a b) = P.lam Iset a * (P.h b - P.h a) + P.lam Iset a *
        (6141/20000 * P.ell a b - P.Ex (fun l => max ((rk l b : ℝ) - P.Su a l) 0)) := by ring
  linarith

/-- `b` is the entry right after the first `n` entries iff `f(b) = n + 1`. -/
private theorem head_drop_iff {l : List α} (hl : l ∈ P.ext) {b : α} (hb : b ∈ P.S) (n : ℕ) :
    (l.drop n).head? = some b ↔ rk l b = n + 1 := by
  have hm := P.mem_ext.1 hl
  have hbl : b ∈ l := (hm.2.1 b).2 hb
  rw [List.head?_drop]
  constructor
  · intro h
    obtain ⟨hn, hget⟩ := List.getElem?_eq_some_iff.1 h
    unfold rk
    rw [← hget, List.Nodup.idxOf_getElem hm.1 n hn]
  · intro h
    have hi : l.idxOf b = n := by unfold rk at h; omega
    have hlt : l.idxOf b < l.length := List.idxOf_lt_length_of_mem hbl
    rw [← hi]
    exact List.getElem?_eq_some_iff.2 ⟨hlt, List.getElem_idxOf hlt⟩

/-- The cut count of (9c): `#{k : f(a) ≤ k < min(S_a, f(b) - 1)} ≤ D + (-D)₊ - 1[D>0] - 1[B>1]`. -/
private theorem count_c (x y s : ℕ) (hxs : x < s) (hy : 1 ≤ y) (hxy : y ≠ x) :
    max (((min s (y - 1) : ℕ) : ℝ) - x) 0 ≤ ((y : ℝ) - x) + max (-((y : ℝ) - x)) 0 -
      (if x < y then 1 else 0) - (if s + 1 < y then 1 else 0) := by
  rcases lt_or_gt_of_ne hxy with h | h
  · have hmin : min s (y - 1) ≤ x := by omega
    have h1 : ((min s (y - 1) : ℕ) : ℝ) ≤ x := by exact_mod_cast hmin
    have h2 : (y : ℝ) < x := by exact_mod_cast h
    rw [if_neg (by omega), if_neg (by omega),
      max_eq_right (show ((min s (y - 1) : ℕ) : ℝ) - x ≤ 0 by linarith),
      max_eq_left (show (0 : ℝ) ≤ -((y : ℝ) - x) by linarith)]
    linarith
  · have h2 : (x : ℝ) < y := by exact_mod_cast h
    rw [if_pos h, max_eq_right (show -((y : ℝ) - x) ≤ 0 by linarith)]
    by_cases hs : s + 1 < y
    · rw [if_pos hs]
      have hmin : min s (y - 1) = s := by omega
      have h3 : (x : ℝ) < s := by exact_mod_cast hxs
      have h4 : (s : ℝ) + 2 ≤ y := by exact_mod_cast (show s + 2 ≤ y by omega)
      rw [hmin, max_eq_left (show (0 : ℝ) ≤ (s : ℝ) - x by linarith)]
      linarith
    · rw [if_neg hs]
      have hmin : min s (y - 1) = y - 1 := by omega
      have h4 : (x : ℝ) + 1 ≤ y := by exact_mod_cast (show x + 1 ≤ y by omega)
      rw [hmin, Nat.cast_sub hy, Nat.cast_one,
        max_eq_left (show (0 : ℝ) ≤ (y : ℝ) - 1 - x by linarith)]
      linarith

/-- (9c) of the proof: (8) with the cut `k = f(b) - 1` counted separately
(at most `b₁`), the remaining cuts counted by `(D - 1)₊ - (B - 1)₊`. -/
theorem eq8c (I : Inputs) {Iset : Finset α} {a b : α} (h : P.Incomp a b)
    (hp : P.pn a b ≤ 6141/20000) :
    P.Gam Iset a - P.lam Iset a * (P.h b - P.h a) ≤
      P.pn a b + P.bj a b 1 + P.lam Iset a *
        (P.pn a b * P.ell a b - (1 - P.pn a b) - P.Pr (fun l => P.Su a l + 1 < rk l b)) := by
  have ha := h.1
  have hb := h.2.1
  have hab := h.2.2.1
  have hla : 0 ≤ P.lam Iset a := P.lam_nonneg Iset a
  -- the stopping count with the cut `k = f(b) - 1` separated
  have hstop : P.Gam Iset a ≤ P.prec b a + P.bj a b 1 +
      P.lam Iset a * P.Ex (fun l => max (((min (P.Su a l) (rk l b - 1) : ℕ) : ℝ) - rk l a) 0) := by
    unfold Gam
    have key : ∀ k ∈ range P.S.card,
        P.Ex (fun l => min (P.lam Iset a) (P.rho (l.take (k + 1)).toFinset {a})) ≤
          P.Ex (fun l => (if b ∈ (l.take (k + 1)).toFinset then (1:ℝ) else 0) *
            P.rho (l.take (k + 1)).toFinset {a}) +
          P.Ex (fun l => (if (l.drop (k + 1)).head? = some b then (1:ℝ) else 0) *
            P.rho (l.take (k + 1)).toFinset {a}) +
          P.lam Iset a * P.Ex (fun l =>
            if rk l a ≤ k + 1 ∧ k + 1 < min (P.Su a l) (rk l b - 1) then (1:ℝ) else 0) := by
      intro k hk
      have hkn : k + 1 ≤ P.S.card := Finset.mem_range.1 hk
      rw [← P.Ex_const_mul, ← P.Ex_add, ← P.Ex_add]
      apply P.Ex_mono
      intro l hl
      have hρ := P.rho_nonneg (l.take (k + 1)).toFinset {a}
      have hmin := min_le_right (P.lam Iset a) (P.rho (l.take (k + 1)).toFinset {a})
      have hind : 0 ≤ P.lam Iset a *
          (if rk l a ≤ k + 1 ∧ k + 1 < min (P.Su a l) (rk l b - 1) then (1:ℝ) else 0) :=
        mul_nonneg hla (by split_ifs <;> norm_num)
      have hnext : 0 ≤ (if (l.drop (k + 1)).head? = some b then (1:ℝ) else 0) *
          P.rho (l.take (k + 1)).toFinset {a} := mul_nonneg (by split_ifs <;> norm_num) hρ
      by_cases hbJ : b ∈ (l.take (k + 1)).toFinset
      · rw [if_pos hbJ, one_mul]
        linarith
      · by_cases hbn : (l.drop (k + 1)).head? = some b
        · rw [if_pos hbn, one_mul]
          have hfirst : 0 ≤ (if b ∈ (l.take (k + 1)).toFinset then (1:ℝ) else 0) *
              P.rho (l.take (k + 1)).toFinset {a} := mul_nonneg (by split_ifs <;> norm_num) hρ
          linarith
        · rw [if_neg hbJ, zero_mul, if_neg hbn, zero_mul, zero_add, zero_add]
          rcases lt_or_ge 0 (P.rho (l.take (k + 1)).toFinset {a}) with hpos | hnp
          · obtain ⟨h1, h2⟩ := P.rho_take_pos hl ha hkn hpos
            rw [P.mem_take_iff_rk hl hb] at hbJ
            have hb2 : rk l b ≠ k + 2 := fun hr =>
              hbn ((P.head_drop_iff hl hb (k + 1)).2 (by omega))
            rw [if_pos ⟨h1, lt_min h2 (by omega)⟩, mul_one]
            exact min_le_left _ _
          · linarith
    have hA : ∑ k ∈ range P.S.card,
        P.Ex (fun l => (if b ∈ (l.take (k + 1)).toFinset then (1:ℝ) else 0) *
          P.rho (l.take (k + 1)).toFinset {a}) = P.prec b a := by
      rw [Finset.sum_congr rfl
        (fun k _ => P.Ex_rho_mul (k + 1) a (fun s => if b ∈ s then (1:ℝ) else 0)), ← P.Ex_sum]
      unfold prec
      rw [← P.Ex_indicator]
      apply P.Ex_congr
      intro l hl
      have h1 := rk_pos l a
      have h2 := P.rk_le hl ha
      rw [Finset.sum_eq_single (rk l a - 1)]
      · rw [if_pos ((P.getLast_take_iff hl (by omega) ha).2 (by omega)), mul_one,
          show rk l a - 1 + 1 = rk l a by omega]
        by_cases hlt : rk l b < rk l a
        · rw [if_pos ((P.mem_take_iff_rk hl hb _).2 hlt.le), if_pos hlt]
        · rw [if_neg hlt, if_neg]
          rw [P.mem_take_iff_rk hl hb]
          intro hle
          have : rk l b ≠ rk l a := fun h => hab (P.rk_inj hl ha hb h.symm)
          omega
      · intro k hk hne
        apply mul_eq_zero_of_right
        rw [if_neg]
        rw [P.getLast_take_iff hl (Finset.mem_range.1 hk) ha]
        omega
      · intro h
        exact absurd (Finset.mem_range.2 (by omega)) h
    have hC : ∑ k ∈ range P.S.card,
        P.Ex (fun l => (if (l.drop (k + 1)).head? = some b then (1:ℝ) else 0) *
          P.rho (l.take (k + 1)).toFinset {a}) = P.bj a b 1 := by
      have e : ∀ k : ℕ, P.Ex (fun l => (if (l.drop (k + 1)).head? = some b then (1:ℝ) else 0) *
          P.rho (l.take (k + 1)).toFinset {a}) =
          P.Ex (fun l => (if (l.drop (k + 1)).head? = some b then (1:ℝ) else 0) *
            if (l.take (k + 1)).getLast? = some a then 1 else 0) := by
        intro k
        have hs := P.sum_rho (k + 1) a (fun _ suf => if suf.head? = some b then (1:ℝ) else 0)
        unfold Ex
        rw [hs]
      rw [Finset.sum_congr rfl (fun k _ => e k), ← P.Ex_sum]
      unfold bj
      rw [← P.Ex_indicator]
      apply P.Ex_congr
      intro l hl
      have h1 := rk_pos l a
      have h2 := P.rk_le hl ha
      rw [Finset.sum_eq_single (rk l a - 1)]
      · rw [if_pos ((P.getLast_take_iff hl (by omega) ha).2 (by omega)), mul_one]
        have hiff : (l.drop (rk l a - 1 + 1)).head? = some b ↔ dif a b l = 1 := by
          rw [P.head_drop_iff hl hb, show rk l a - 1 + 1 = rk l a by omega]
          unfold dif
          omega
        by_cases hd : dif a b l = 1
        · rw [if_pos (hiff.2 hd), if_pos hd]
        · rw [if_neg (fun h' => hd (hiff.1 h')), if_neg hd]
      · intro k hk hne
        apply mul_eq_zero_of_right
        rw [if_neg]
        rw [P.getLast_take_iff hl (Finset.mem_range.1 hk) ha]
        omega
      · intro h
        exact absurd (Finset.mem_range.2 (by omega)) h
    have hB : ∑ k ∈ range P.S.card, P.Ex (fun l =>
          if rk l a ≤ k + 1 ∧ k + 1 < min (P.Su a l) (rk l b - 1) then (1:ℝ) else 0) ≤
        P.Ex (fun l => max (((min (P.Su a l) (rk l b - 1) : ℕ) : ℝ) - rk l a) 0) := by
      rw [← P.Ex_sum]
      apply P.Ex_mono
      intro l _
      exact count_window _ _ _
    refine (Finset.sum_le_sum key).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hA, hC]
    linarith [mul_le_mul_of_nonneg_left hB hla]
  -- the cut count in terms of `D` and `B`
  have hpt : P.Ex (fun l => max (((min (P.Su a l) (rk l b - 1) : ℕ) : ℝ) - rk l a) 0) ≤
      (P.h b - P.h a) + P.Ex (fun l => max (-(dif a b l : ℝ)) 0) -
        P.Pr (fun l => 0 < dif a b l) - P.Pr (fun l => P.Su a l + 1 < rk l b) := by
    rw [P.h_sub_h ha hb, ← P.Ex_indicator, ← P.Ex_indicator, ← P.Ex_add, ← P.Ex_sub,
      ← P.Ex_sub]
    apply P.Ex_mono
    intro l hl
    have h1 := P.rk_lt_Su hl ha
    have hne : rk l b ≠ rk l a := fun h' => hab (P.rk_inj hl ha hb h'.symm)
    have hc := count_c (rk l a) (rk l b) (P.Su a l) h1 (rk_pos l b) hne
    have e1 : ((dif a b l : ℤ) : ℝ) = (rk l b : ℝ) - rk l a := by
      unfold dif
      push_cast
      ring
    have e2 : (0 < dif a b l) ↔ rk l a < rk l b := by
      unfold dif
      omega
    rw [e1]
    by_cases c : rk l a < rk l b <;> by_cases c2 : P.Su a l + 1 < rk l b <;>
      simp only [e2, c, c2, ↓reduceIte] at hc ⊢ <;> linarith
  have hN := P.negpart_bound I h
  have hpos : P.Pr (fun l => 0 < dif a b l) = 1 - P.pn a b := by
    unfold pn
    rw [← P.Pr_compl]
    apply P.Pr_congr
    intro l hl
    have := P.dif_ne_zero hl ha hb hab
    constructor
    · intro h1
      omega
    · intro h1
      omega
  rw [← P.pn_eq_prec] at hstop
  have h2 : P.lam Iset a *
      P.Ex (fun l => max (((min (P.Su a l) (rk l b - 1) : ℕ) : ℝ) - rk l a) 0) ≤
      P.lam Iset a * ((P.h b - P.h a) + (P.pn a b * P.ell a b - (1 - P.pn a b) -
        P.Pr (fun l => P.Su a l + 1 < rk l b))) := by
    apply mul_le_mul_of_nonneg_left _ hla
    linarith
  have key : P.lam Iset a * ((P.h b - P.h a) + (P.pn a b * P.ell a b - (1 - P.pn a b) -
        P.Pr (fun l => P.Su a l + 1 < rk l b))) = P.lam Iset a * (P.h b - P.h a) +
      P.lam Iset a * (P.pn a b * P.ell a b - (1 - P.pn a b) -
        P.Pr (fun l => P.Su a l + 1 < rk l b)) := by ring
  linarith

/-- If `b` is at most one place after the first successor of `a`, the positive values of
`D` larger than `1` take one slot each and start at `2`. -/
theorem B_count2 {a b : α} (h : P.Incomp a b) (k : ℕ) (hk : 1 ≤ k) :
    P.Pr (fun l => 1 < dif a b l ∧ dif a b l ≤ k ∧ rk l b ≤ P.Su a l + 1) ≤
      ((k : ℝ) - 1) * P.bj a b 2 := by
  have ha := h.1
  have hb := h.2.1
  have hab := h.2.2.1
  have hk' : ((k : ℝ) - 1) = ((k - 1 : ℕ) : ℝ) := by rw [Nat.cast_sub hk, Nat.cast_one]
  have hk0 : (0:ℝ) ≤ (k : ℝ) - 1 := by rw [hk']; exact Nat.cast_nonneg _
  unfold bj
  rw [P.Pr_eq_sum, P.Pr_eq_sum, ← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (le_of_lt P.e_pos_real)
  rw [P.sum_ext_insert ha, P.sum_ext_insert ha, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro l' hl'
  have hm := (P.er a).mem_ext.1 hl'
  have hal' : a ∉ l' := fun h' => by
    have := (hm.2.1 a).1 h'
    simp [er, restrict] at this
  have hbl' : b ∈ l' := (hm.2.1 b).2 (by simp [er, restrict, hb, Ne.symm hab])
  have hhi := P.hi_le_length (a := a) l'
  by_cases hx0 : l'.idxOf b = 0
  · refine le_trans (le_of_eq (Finset.sum_eq_zero ?_))
      (mul_nonneg hk0 (Finset.sum_nonneg (fun s _ => by split_ifs <;> norm_num)))
    intro s hs
    have hs' := Finset.mem_Icc.1 hs
    have hsl : s ≤ l'.length := le_trans hs'.2 hhi
    unfold dif
    rw [rk_insertIdx_self hal' hsl, rk_insertIdx_of_mem hal' hbl' hsl]
    unfold rk
    split_ifs <;> first | (exfalso; omega) | rfl
  calc _ ≤ ∑ s ∈ Icc (P.lo a l') (P.hi a l'),
        (if s ≤ l'.idxOf b - 1 ∧ l'.idxOf b - 1 + 1 ≤ s + (k - 1) ∧
          l'.idxOf b - 1 ≤ P.hi a l' then (1:ℝ) else 0) := by
        apply Finset.sum_le_sum
        intro s hs
        have hs' := Finset.mem_Icc.1 hs
        have hsl : s ≤ l'.length := le_trans hs'.2 hhi
        rw [P.Su_insertIdx ha hl' hs'.1 hs'.2]
        unfold dif
        rw [rk_insertIdx_self hal' hsl, rk_insertIdx_of_mem hal' hbl' hsl]
        unfold rk
        split_ifs <;> first | (exfalso; omega) | norm_num
    _ ≤ ((k - 1 : ℕ) : ℝ) * ∑ s ∈ Icc (P.lo a l') (P.hi a l'),
          (if s = l'.idxOf b - 1 then (1:ℝ) else 0) := count_slots _ _ _ _
    _ ≤ ((k : ℝ) - 1) * ∑ s ∈ Icc (P.lo a l') (P.hi a l'),
          (if dif a b (l'.insertIdx s a) = 2 then (1:ℝ) else 0) := by
        rw [← hk']
        apply mul_le_mul_of_nonneg_left _ hk0
        apply Finset.sum_le_sum
        intro s hs
        have hs' := Finset.mem_Icc.1 hs
        have hsl : s ≤ l'.length := le_trans hs'.2 hhi
        unfold dif
        rw [rk_insertIdx_self hal' hsl, rk_insertIdx_of_mem hal' hbl' hsl]
        unfold rk
        split_ifs <;> first | (exfalso; omega) | norm_num
    _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ hk0
        apply Finset.sum_le_sum
        intro s _
        split_ifs <;> first | (exfalso; tauto) | norm_num

/-- `E B ≥ Pr(B > 0) + Pr(B > 1)` for `B = (f(b) - S_a)_+`. -/
theorem EB_ge (a b : α) :
    P.Pr (fun l => P.Su a l < rk l b) + P.Pr (fun l => P.Su a l + 1 < rk l b) ≤
      P.Ex (fun l => max ((rk l b : ℝ) - P.Su a l) 0) := by
  rw [← P.Ex_indicator, ← P.Ex_indicator, ← P.Ex_add]
  apply P.Ex_mono
  intro l _
  by_cases h1 : P.Su a l < rk l b
  · by_cases h2 : P.Su a l + 1 < rk l b
    · rw [if_pos h1, if_pos h2]
      have : ((P.Su a l : ℕ) : ℝ) + 2 ≤ (rk l b : ℝ) := by
        exact_mod_cast (show P.Su a l + 2 ≤ rk l b by omega)
      exact le_max_of_le_left (by linarith)
    · rw [if_pos h1, if_neg h2]
      have : ((P.Su a l : ℕ) : ℝ) + 1 ≤ (rk l b : ℝ) := by
        exact_mod_cast (show P.Su a l + 1 ≤ rk l b by omega)
      exact le_max_of_le_left (by linarith)
  · have h2 : ¬ (P.Su a l + 1 < rk l b) := by omega
    rw [if_neg h1, if_neg h2, add_zero]
    exact le_max_right _ _

/-- (9), with `Pr(B > 0)`. -/
theorem eq9 (I : Inputs) {a b : α} (h : P.Incomp a b) (hp : P.pn a b ≤ 6141/20000) (k : ℕ) :
    6141/20000 * P.ell a b - P.Pr (fun l => P.Su a l < rk l b) ≤
      (P.h b - P.h a) + Ck k (P.ell a b) := by
  have ha := h.1
  have hb := h.2.1
  have hab := h.2.2.1
  have h2 : P.Pr (fun l => 0 < dif a b l) ≤ P.Pr (fun l => P.Su a l < rk l b) +
      P.Pr (fun l => 0 < dif a b l ∧ dif a b l ≤ k ∧ rk l b ≤ P.Su a l) +
      P.Pr (fun l => (k : ℤ) < dif a b l) := by
    have h0 := P.Pr_or_le (fun l => P.Su a l < rk l b ∨
      (0 < dif a b l ∧ dif a b l ≤ k ∧ rk l b ≤ P.Su a l)) (fun l => (k : ℤ) < dif a b l)
    have h1 := P.Pr_or_le (fun l => P.Su a l < rk l b)
      (fun l => 0 < dif a b l ∧ dif a b l ≤ k ∧ rk l b ≤ P.Su a l)
    have hm : P.Pr (fun l => 0 < dif a b l) ≤ P.Pr (fun l => (P.Su a l < rk l b ∨
        (0 < dif a b l ∧ dif a b l ≤ k ∧ rk l b ≤ P.Su a l)) ∨ (k : ℤ) < dif a b l) := by
      apply P.Pr_mono
      intro l _ hpos
      by_cases hc : P.Su a l < rk l b
      · exact Or.inl (Or.inl hc)
      · by_cases hd : dif a b l ≤ k
        · exact Or.inl (Or.inr ⟨hpos, hd, by omega⟩)
        · exact Or.inr (by omega)
    linarith
  have h3 : P.Pr (fun l => 0 < dif a b l) = 1 - P.pn a b := by
    unfold pn
    rw [← P.Pr_compl]
    apply P.Pr_congr
    intro l hl
    have := P.dif_ne_zero hl ha hb hab
    constructor <;> intro hc <;> omega
  have h4 := P.Pr_dif_gt ha hb k
  have h6 := P.lowpart_bound I h k
  have h7 := P.B_count h k
  have hell := P.one_le_ell h
  have hb1 : P.ell a b * P.bj a b 1 = P.pn a b := by
    unfold ell
    exact div_mul_cancel₀ _ (P.bj_one_pos h).ne'
  have hk1 := aux_b1 (k := (k : ℝ)) hell (Nat.cast_nonneg k) hp hb1
  have hk2 := aux_R k hell hp
  unfold Ck
  linarith

/-- (9'), the contribution of `B > 1`. -/
theorem eq9' (I : Inputs) {a b : α} (h : P.Incomp a b) (hp : P.pn a b ≤ 6141/20000) (k : ℕ)
    (hk : 1 ≤ k) :
    -P.Pr (fun l => P.Su a l + 1 < rk l b) ≤ (P.h b - P.h a) + Hk k (P.ell a b) := by
  have ha := h.1
  have hb := h.2.1
  have hab := h.2.2.1
  have h2 : P.Pr (fun l => 1 < dif a b l) ≤ P.Pr (fun l => P.Su a l + 1 < rk l b) +
      P.Pr (fun l => 1 < dif a b l ∧ dif a b l ≤ k ∧ rk l b ≤ P.Su a l + 1) +
      P.Pr (fun l => (k : ℤ) < dif a b l) := by
    have h0 := P.Pr_or_le (fun l => P.Su a l + 1 < rk l b ∨
      (1 < dif a b l ∧ dif a b l ≤ k ∧ rk l b ≤ P.Su a l + 1)) (fun l => (k : ℤ) < dif a b l)
    have h1 := P.Pr_or_le (fun l => P.Su a l + 1 < rk l b)
      (fun l => 1 < dif a b l ∧ dif a b l ≤ k ∧ rk l b ≤ P.Su a l + 1)
    have hm : P.Pr (fun l => 1 < dif a b l) ≤ P.Pr (fun l => (P.Su a l + 1 < rk l b ∨
        (1 < dif a b l ∧ dif a b l ≤ k ∧ rk l b ≤ P.Su a l + 1)) ∨ (k : ℤ) < dif a b l) := by
      apply P.Pr_mono
      intro l _ hpos
      by_cases hc : P.Su a l + 1 < rk l b
      · exact Or.inl (Or.inl hc)
      · by_cases hd : dif a b l ≤ k
        · exact Or.inl (Or.inr ⟨hpos, hd, by omega⟩)
        · exact Or.inr (by omega)
    linarith
  have h3 : P.Pr (fun l => 1 < dif a b l) = 1 - P.pn a b - P.bj a b 1 := by
    have e1 : P.Pr (fun l => ¬ (1 < dif a b l)) =
        P.Pr (fun l => dif a b l < 0 ∨ dif a b l = 1) := by
      apply P.Pr_congr
      intro l hl
      have := P.dif_ne_zero hl ha hb hab
      constructor <;> intro hc <;> omega
    have hdisj : ∀ l ∈ P.ext, ¬ (dif a b l < 0 ∧ dif a b l = 1) := fun l _ hc => by omega
    rw [P.Pr_or hdisj, P.Pr_compl] at e1
    unfold pn bj
    linarith
  have h4 := P.Pr_dif_gt ha hb k
  have h6 := P.lowpart_bound I h k
  have h7 := P.B_count2 h k hk
  have htb := P.tail_bound I h 1
  have htb' : P.bj a b 2 ≤ P.pn a b * (1 + 1 / P.ell a b) ^ 1 / P.ell a b := by
    have e : ((1 : ℕ) : ℤ) + 1 = 2 := by norm_num
    rw [e] at htb
    exact htb
  have hell := P.one_le_ell h
  have hb1 : P.ell a b * P.bj a b 1 = P.pn a b := by
    unfold ell
    exact div_mul_cancel₀ _ (P.bj_one_pos h).ne'
  have hk12 := aux_b12 (k := (k : ℝ)) hell (by exact_mod_cast hk) hp hb1 htb'
  have hk2 := aux_R k hell hp
  unfold Hk Ck
  linarith

end FP

end OneThird
