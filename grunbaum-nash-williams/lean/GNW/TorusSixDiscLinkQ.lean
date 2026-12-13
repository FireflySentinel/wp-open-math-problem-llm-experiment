module

public import GNW.TorusSixDiscDefs

@[expose] public section

/-!
# 第 6 节：`Q` 在盘里给出接线（`CylDisc.exists_qLinkage'`）

`F = Q ∪ α Q` 放进加了中心点的盘里。端点 `j` 那份里 `Q` 的出边沿 `famNext` 走到第一个被切开的头，
落在另一个端点那份里（`qlk_rel`）；这个关系单值、单射、起点不是终点，由它得到配对。
-/

open Equiv Function Fin.NatCast

set_option linter.unusedSectionVars false

namespace GNW.CMap

variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D} {n : ℕ} {S : M.VFCurve n}

/-- 对 `α` 封闭的半边集上，可达关系对称。 -/
lemma qlk_freach_symm {E : Type*} [Fintype E] [DecidableEq E] {N : CMap E} {F : Finset E}
    (hF : ∀ x ∈ F, N.α x ∈ F) {u v : N.Vertex} (h : N.FReach F u v) : N.FReach F v u := by
  unfold CMap.FReach at h ⊢
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hab ih =>
    obtain ⟨x, hx, h1, h2⟩ := hab
    refine Relation.ReflTransGen.head ⟨N.α x, hF x hx, h2, ?_⟩ ih
    show N.vert (N.α (N.α x)) = _
    rw [N.α_α]
    exact h1

/-- 由一个单值、单射、起点不是终点的关系得到配对。 -/
lemma qlk_pairing_of_rel {m : ℕ} (W : Fin m → Fin m → Prop)
    (h2 : ∀ j a b, W j a → W j b → a = b) (h3 : ∀ a b j, W a j → W b j → a = b)
    (hno : ∀ a b c, W a b → W c a → False) :
    ∃ P : Pairing m, (∀ j j', W j j' → P.π j = j') ∧ (∀ j j0, W j0 j → P.π j = j0) ∧
      ∀ j, (∀ j', ¬ W j j') → (∀ j0, ¬ W j0 j) → P.π j = j := by
  classical
  let π : Fin m → Fin m := fun j =>
    if h : ∃ j', W j j' then h.choose else if h' : ∃ j0, W j0 j then h'.choose else j
  have hA : ∀ j j', W j j' → π j = j' := by
    intro j j' hw
    have h : ∃ j', W j j' := ⟨j', hw⟩
    have e : π j = h.choose := dif_pos h
    rw [e]
    exact h2 j _ _ h.choose_spec hw
  have hB : ∀ j j0, W j0 j → π j = j0 := by
    intro j j0 hw
    have hn : ¬ ∃ j', W j j' := fun ⟨x, hx⟩ => hno j x j0 hx hw
    have h : ∃ j0, W j0 j := ⟨j0, hw⟩
    have e1 : π j = (if h' : ∃ j0, W j0 j then h'.choose else j) := dif_neg hn
    have e2 : (if h' : ∃ j0, W j0 j then h'.choose else j) = h.choose := dif_pos h
    rw [e1, e2]
    exact h3 _ _ j h.choose_spec hw
  have hC : ∀ j, (∀ j', ¬ W j j') → (∀ j0, ¬ W j0 j) → π j = j := by
    intro j h1 h1'
    have hn : ¬ ∃ j', W j j' := fun ⟨x, hx⟩ => h1 x hx
    have hn' : ¬ ∃ j0, W j0 j := fun ⟨x, hx⟩ => h1' x hx
    have e1 : π j = (if h' : ∃ j0, W j0 j then h'.choose else j) := dif_neg hn
    have e2 : (if h' : ∃ j0, W j0 j then h'.choose else j) = j := dif_neg hn'
    rw [e1, e2]
  have hinv : ∀ j, π (π j) = j := by
    intro j
    by_cases h : ∃ j', W j j'
    · obtain ⟨j', hj'⟩ := h
      rw [hA j j' hj', hB j' j hj']
    · by_cases h' : ∃ j0, W j0 j
      · obtain ⟨j0, hj0⟩ := h'
        rw [hB j j0 hj0, hA j0 j hj0]
      · push_neg at h h'
        rw [hC j h h', hC j h h']
  exact ⟨⟨π, hinv⟩, hA, hB, hC⟩

/-- 过滤后至多一个元素时，元素个数与存在性。 -/
lemma qlk_card_iff {Q : Finset D} {p : D → Prop} [DecidablePred p] (hle : (Q.filter p).card ≤ 1) :
    ((Q.filter p).card = 1 ↔ ∃ x ∈ Q, p x) ∧ ((Q.filter p).card = 0 ↔ ¬ ∃ x ∈ Q, p x) := by
  have h : 0 < (Q.filter p).card ↔ ∃ x ∈ Q, p x :=
    Finset.card_pos.trans Finset.filter_nonempty_iff
  refine ⟨⟨fun h1 => h.1 (by omega), fun h1 => ?_⟩, ⟨fun h0 h1 => ?_, fun h1 => ?_⟩⟩
  · have := h.2 h1; omega
  · have := h.2 h1; omega
  · by_contra h0; exact h1 (h.1 (by omega))

namespace CylDisc

variable {CA : CylArc S} (CD : CylDisc CA)

/-- 走法关系：端点 `j` 那份里 `Q` 的出边沿 `famNext` 走到第一个被切开的头，落在端点 `j'` 那份里。 -/
def qlk_rel (Q : Finset D) (j j' : Fin (CD.m' + 1)) : Prop :=
  ∃ d ∈ Q, CA.disc.vert d = CA.disc.vert (CD.c (-j)) ∧
    ∃ ℓ : ℕ, (∀ i < ℓ, ¬ CA.Split (M.α ((M.famNext Q)^[i] d))) ∧
      CA.Split (M.α ((M.famNext Q)^[ℓ] d)) ∧
      CA.disc.vert (M.α ((M.famNext Q)^[ℓ] d)) = CA.disc.vert (CD.c (-j'))

lemma qlk_split_of_term {x : D} {j : Fin (CD.m' + 1)}
    (h : CA.disc.vert x = CA.disc.vert (CD.c (-j))) : CA.Split x :=
  (CA.split_iff_of_vert_eq (CA.vert_eq_of_disc_vert_eq h)).2 (CD.term_split _)

lemma qlk_term_inj {j j' : Fin (CD.m' + 1)}
    (h : CA.disc.vert (CD.c (-j)) = CA.disc.vert (CD.c (-j'))) : j = j' :=
  neg_injective (CD.hcv h)

/-- `hcross` 的用法：被切开的点的同一份里不会既有 `Q` 的出边又有 `Q` 的反向入边。 -/
lemma qlk_excl {Q : Finset D}
    (hcross : ∀ d ∈ Q, ∀ e ∈ Q, M.head e = M.vert d → CA.Split d →
      CA.disc.vert d ≠ CA.disc.vert (M.α e))
    {d e : D} (hd : d ∈ Q) (he : e ∈ Q) (hs : CA.Split d)
    (h : CA.disc.vert d = CA.disc.vert (M.α e)) : False :=
  hcross d hd e he (CA.vert_eq_of_disc_vert_eq h).symm hs h

lemma qlk_vert_α_eq {Q : Finset D} (hQ : M.IsFamily Q) {x : D} (hx : x ∈ Q) :
    M.vert (M.α x) = M.vert (M.famNext Q x) :=
  (hQ.vert_famNext hx).symm

lemma qlk_disc_step {Q : Finset D} (hQ : M.IsFamily Q) {x : D} (hx : x ∈ Q)
    (hns : ¬ CA.Split (M.α x)) : CA.disc.vert (M.α x) = CA.disc.vert (M.famNext Q x) :=
  CA.disc_vert_eq_of_not_split hns (qlk_vert_α_eq hQ hx)

lemma qlk_iter_inj {Q : Finset D} (hQ : M.IsFamily Q) (k : ℕ) {x y : D} (hx : x ∈ Q) (hy : y ∈ Q)
    (h : (M.famNext Q)^[k] x = (M.famNext Q)^[k] y) : x = y := by
  induction k generalizing x y with
  | zero => exact h
  | succ k ih =>
    have h' : (M.famNext Q)^[k] (M.famNext Q x) = (M.famNext Q)^[k] (M.famNext Q y) := h
    exact hQ.famNext_inj hx hy (ih (hQ.famNext_mem hx) (hQ.famNext_mem hy) h')

/-- 沿 `famNext` 走总会走到被切开的头。 -/
lemma qlk_exists_hit {Q : Finset D} (hQ : M.IsFamily Q) (hQ1 : M.famCycles Q = {Q})
    (hsplit : ∃ d ∈ Q, CA.Split d) {d : D} (hd : d ∈ Q) :
    ∃ ℓ : ℕ, CA.Split (M.α ((M.famNext Q)^[ℓ] d)) := by
  obtain ⟨d0, hd0, hs0⟩ := hsplit
  have hcyc : M.IsCyc Q := ⟨hQ, ⟨d, hd⟩, hQ1⟩
  obtain ⟨k, hk⟩ := hcyc.exists_iterate hd hd0
  obtain ⟨N, hN, hper⟩ := hQ.famNext_exists_period
  refine ⟨N + k - 1, ?_⟩
  have h1 : M.famNext Q ((M.famNext Q)^[N + k - 1] d) = d0 := by
    rw [← Function.iterate_succ_apply' (M.famNext Q), Nat.succ_eq_add_one,
      Nat.sub_add_cancel (by omega : 1 ≤ N + k), Function.iterate_add_apply, hk, hper d0 hd0]
  have hv : M.vert (M.α ((M.famNext Q)^[N + k - 1] d)) = M.vert d0 :=
    (qlk_vert_α_eq hQ (hQ.famNext_iterate_mem hd _)).trans (congrArg M.vert h1)
  exact (CA.split_iff_of_vert_eq hv).2 hs0

lemma qlk_card_out_le {Q : Finset D} (hQ : M.IsFamily Q) (w : CA.disc.Vertex) :
    (Q.filter fun d => CA.disc.vert d = w).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro a ha b hb
  rw [Finset.mem_filter] at ha hb
  exact hQ.out_unique ha.1 hb.1 (CA.vert_eq_of_disc_vert_eq (ha.2.trans hb.2.symm))

lemma qlk_card_in_le {Q : Finset D} (hQ : M.IsFamily Q) (w : CA.disc.Vertex) :
    (Q.filter fun e => CA.disc.vert (M.α e) = w).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro a ha b hb
  rw [Finset.mem_filter] at ha hb
  exact hQ.in_unique ha.1 hb.1 (CA.vert_eq_of_disc_vert_eq (ha.2.trans hb.2.symm))

/-- `F = Q ∪ α Q` 在盘顶点处的度：`Q` 的出边数加 `Q` 的反向入边数。 -/
lemma qlk_deg {Q : Finset D} (hQ : M.IsFamily Q) (w : CA.disc.Vertex) :
    (CA.disc.addApex CD.m' CD.c).degIn ((Q ∪ Q.image M.α).image Sum.inl)
        (CA.disc.apexIncl CD.c w) =
      (Q.filter fun d => CA.disc.vert d = w).card +
        (Q.filter fun e => CA.disc.vert (M.α e) = w).card := by
  have hc : Injective CD.c := CA.disc.injective_of_vert_comp CD.hcv
  have e1 : (((Q ∪ Q.image M.α).image Sum.inl).filter fun x =>
      (CA.disc.addApex CD.m' CD.c).vert x = CA.disc.apexIncl CD.c w) =
      ((Q.filter fun d => CA.disc.vert d = w) ∪
        (Q.filter fun e => CA.disc.vert (M.α e) = w).image M.α).image Sum.inl := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_image]
    constructor
    · rintro ⟨⟨y, hy, rfl⟩, hv⟩
      rw [CA.disc.addApex_vert_inl hc, (CA.disc.apexIncl_injective hc).eq_iff] at hv
      rcases hy with hy | ⟨e, he, rfl⟩
      · exact ⟨y, Or.inl ⟨hy, hv⟩, rfl⟩
      · exact ⟨M.α e, Or.inr ⟨e, ⟨he, hv⟩, rfl⟩, rfl⟩
    · rintro ⟨y, hy, rfl⟩
      rw [CA.disc.addApex_vert_inl hc, (CA.disc.apexIncl_injective hc).eq_iff]
      rcases hy with ⟨hy, hv⟩ | ⟨e, ⟨he, hv⟩, rfl⟩
      · exact ⟨⟨y, Or.inl hy, rfl⟩, hv⟩
      · exact ⟨⟨M.α e, Or.inr ⟨e, he, rfl⟩, rfl⟩, hv⟩
  have hdisj : Disjoint (Q.filter fun d => CA.disc.vert d = w)
      ((Q.filter fun e => CA.disc.vert (M.α e) = w).image M.α) := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 hx'
    exact hQ.α_not_mem e (Finset.mem_filter.1 he).1 (Finset.mem_filter.1 hx).1
  unfold CMap.degIn
  rw [e1, Finset.card_image_of_injective _ Sum.inl_injective, Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective _ M.α.injective]

/-- `Q` 的出边沿 `famNext` 走、中间的头都不被切开时，沿 `F` 可达。 -/
lemma qlk_reach {Q : Finset D} (hQ : M.IsFamily Q) {d : D} (hd : d ∈ Q) (ℓ : ℕ)
    (hℓ : ∀ i < ℓ, ¬ CA.Split (M.α ((M.famNext Q)^[i] d))) :
    (CA.disc.addApex CD.m' CD.c).FReach ((Q ∪ Q.image M.α).image Sum.inl)
      (CA.disc.apexIncl CD.c (CA.disc.vert d))
      (CA.disc.apexIncl CD.c (CA.disc.vert (M.α ((M.famNext Q)^[ℓ] d)))) := by
  have hc : Injective CD.c := CA.disc.injective_of_vert_comp CD.hcv
  have hstep : ∀ x ∈ Q, (CA.disc.addApex CD.m' CD.c).FReach ((Q ∪ Q.image M.α).image Sum.inl)
      (CA.disc.apexIncl CD.c (CA.disc.vert x)) (CA.disc.apexIncl CD.c (CA.disc.vert (M.α x))) :=
    fun x hx => Relation.ReflTransGen.single ⟨Sum.inl x,
      Finset.mem_image_of_mem _ (Finset.mem_union_left _ hx),
      CA.disc.addApex_vert_inl hc x, CA.disc.addApex_head_inl hc x⟩
  induction ℓ with
  | zero => exact hstep d hd
  | succ ℓ ih =>
    have h1 := ih (fun i hi => hℓ i (by omega))
    have hmem := hQ.famNext_iterate_mem hd ℓ
    have h2 : CA.disc.vert (M.α ((M.famNext Q)^[ℓ] d)) =
        CA.disc.vert ((M.famNext Q)^[ℓ + 1] d) := by
      rw [Function.iterate_succ_apply']
      exact qlk_disc_step hQ hmem (hℓ ℓ (by omega))
    rw [h2] at h1
    exact Relation.ReflTransGen.trans h1 (hstep _ (hQ.famNext_iterate_mem hd (ℓ + 1)))

lemma qlk_qSign {Q : Finset D} (j : Fin (CD.m' + 1)) :
    (CD.qSign Q j = 1 ↔ (∃ d ∈ Q, CA.disc.vert d = CA.disc.vert (CD.c (-j))) ∧
        ¬ ∃ e ∈ Q, CA.disc.vert (M.α e) = CA.disc.vert (CD.c (-j))) ∧
      (CD.qSign Q j = -1 ↔ (¬ ∃ d ∈ Q, CA.disc.vert d = CA.disc.vert (CD.c (-j))) ∧
        ∃ e ∈ Q, CA.disc.vert (M.α e) = CA.disc.vert (CD.c (-j))) ∧
      (CD.qSign Q j = 0 ↔ ((∃ d ∈ Q, CA.disc.vert d = CA.disc.vert (CD.c (-j))) ↔
        ∃ e ∈ Q, CA.disc.vert (M.α e) = CA.disc.vert (CD.c (-j)))) := by
  unfold qSign
  by_cases h1 : ∃ d ∈ Q, CA.disc.vert d = CA.disc.vert (CD.c (-j)) <;>
    by_cases h2 : ∃ e ∈ Q, CA.disc.vert (M.α e) = CA.disc.vert (CD.c (-j))
  · rw [if_pos h1, if_pos h2]; simp [h1, h2]
  · rw [if_pos h1, if_neg h2]; simp [h1, h2]
  · rw [if_neg h1, if_pos h2]; simp [h1, h2]
  · rw [if_neg h1, if_neg h2]; simp [h1, h2]

lemma qlk_rel_exists {Q : Finset D} (hQ : M.IsFamily Q) (hQ1 : M.famCycles Q = {Q})
    (hsplit : ∃ d ∈ Q, CA.Split d) {j : Fin (CD.m' + 1)}
    (hout : ∃ d ∈ Q, CA.disc.vert d = CA.disc.vert (CD.c (-j))) : ∃ j', CD.qlk_rel Q j j' := by
  classical
  obtain ⟨d, hd, hdv⟩ := hout
  have hex := qlk_exists_hit hQ hQ1 hsplit hd
  obtain ⟨j', hj'⟩ := CD.split _ (Nat.find_spec hex)
  exact ⟨j', d, hd, hdv, Nat.find hex, fun i hi => Nat.find_min hex hi, Nat.find_spec hex, hj'⟩

lemma qlk_rel_func {Q : Finset D} (hQ : M.IsFamily Q) {j a b : Fin (CD.m' + 1)}
    (ha : CD.qlk_rel Q j a) (hb : CD.qlk_rel Q j b) : a = b := by
  obtain ⟨d1, hd1, hv1, ℓ1, hmin1, hs1, he1⟩ := ha
  obtain ⟨d2, hd2, hv2, ℓ2, hmin2, hs2, he2⟩ := hb
  have hd : d1 = d2 := hQ.out_unique hd1 hd2 (CA.vert_eq_of_disc_vert_eq (hv1.trans hv2.symm))
  subst hd
  have hℓ : ℓ1 = ℓ2 := by
    rcases lt_trichotomy ℓ1 ℓ2 with h | h | h
    · exact absurd hs1 (hmin2 ℓ1 h)
    · exact h
    · exact absurd hs2 (hmin1 ℓ2 h)
  subst hℓ
  exact CD.qlk_term_inj (he1.symm.trans he2)

lemma qlk_rel_inj {Q : Finset D} (hQ : M.IsFamily Q) {a b j : Fin (CD.m' + 1)}
    (ha : CD.qlk_rel Q a j) (hb : CD.qlk_rel Q b j) : a = b := by
  -- 两条走法终点相同，则起点相同
  have key : ∀ {d1 d2 : D} {ℓ1 ℓ2 : ℕ}, d1 ∈ Q → d2 ∈ Q → CA.Split d1 →
      (∀ i < ℓ2, ¬ CA.Split (M.α ((M.famNext Q)^[i] d2))) → ℓ1 ≤ ℓ2 →
      (M.famNext Q)^[ℓ1] d1 = (M.famNext Q)^[ℓ2] d2 → d1 = d2 := by
    intro d1 d2 ℓ1 ℓ2 hd1 hd2 hs1 hmin2 hle heq
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hle
    rw [Function.iterate_add_apply] at heq
    have h1 : d1 = (M.famNext Q)^[t] d2 :=
      qlk_iter_inj hQ ℓ1 hd1 (hQ.famNext_iterate_mem hd2 t) heq
    rcases t with _ | t
    · exact h1
    · exfalso
      rw [Function.iterate_succ_apply'] at h1
      rw [h1] at hs1
      have hs : CA.Split (M.α ((M.famNext Q)^[t] d2)) :=
        (CA.split_iff_of_vert_eq (qlk_vert_α_eq hQ (hQ.famNext_iterate_mem hd2 t))).2 hs1
      exact hmin2 t (by omega) hs
  obtain ⟨d1, hd1, hv1, ℓ1, hmin1, hs1, he1⟩ := ha
  obtain ⟨d2, hd2, hv2, ℓ2, hmin2, hs2, he2⟩ := hb
  have hsp1 : CA.Split d1 := CD.qlk_split_of_term hv1
  have hsp2 : CA.Split d2 := CD.qlk_split_of_term hv2
  have hend : (M.famNext Q)^[ℓ1] d1 = (M.famNext Q)^[ℓ2] d2 :=
    hQ.in_unique (hQ.famNext_iterate_mem hd1 ℓ1) (hQ.famNext_iterate_mem hd2 ℓ2)
      (CA.vert_eq_of_disc_vert_eq (he1.trans he2.symm))
  have hd : d1 = d2 := by
    rcases le_total ℓ1 ℓ2 with h | h
    · exact key hd1 hd2 hsp1 hmin2 h hend
    · exact (key hd2 hd1 hsp2 hmin1 h hend.symm).symm
  subst hd
  exact CD.qlk_term_inj (hv1.symm.trans hv2)

lemma qlk_rel_sign {Q : Finset D} (hQ : M.IsFamily Q)
    (hcross : ∀ d ∈ Q, ∀ e ∈ Q, M.head e = M.vert d → CA.Split d →
      CA.disc.vert d ≠ CA.disc.vert (M.α e))
    {j j' : Fin (CD.m' + 1)} (h : CD.qlk_rel Q j j') :
    CD.qSign Q j = 1 ∧ CD.qSign Q j' = -1 := by
  obtain ⟨d, hd, hdv, ℓ, -, -, he⟩ := h
  refine ⟨(CD.qlk_qSign (Q := Q) j).1.2 ⟨⟨d, hd, hdv⟩, ?_⟩,
    (CD.qlk_qSign (Q := Q) j').2.1.2 ⟨?_, _, hQ.famNext_iterate_mem hd ℓ, he⟩⟩
  · rintro ⟨e, he', hev⟩
    exact qlk_excl hcross hd he' (CD.qlk_split_of_term hdv) (hdv.trans hev.symm)
  · rintro ⟨d', hd', hd'v⟩
    exact qlk_excl hcross hd' (hQ.famNext_iterate_mem hd ℓ) (CD.qlk_split_of_term hd'v)
      (hd'v.trans he.symm)

lemma qlk_rel_back {Q : Finset D} (hQ : M.IsFamily Q) {j' : Fin (CD.m' + 1)}
    (hin : ∃ e ∈ Q, CA.disc.vert (M.α e) = CA.disc.vert (CD.c (-j'))) :
    ∃ j, CD.qlk_rel Q j j' := by
  classical
  obtain ⟨e, he, hev⟩ := hin
  obtain ⟨N, hN, hper⟩ := hQ.famNext_exists_period
  have hsα : CA.Split (M.α e) := CD.qlk_split_of_term hev
  have hP1 : CA.Split ((M.famNext Q)^[1] e) :=
    (CA.split_iff_of_vert_eq (qlk_vert_α_eq hQ he)).1 hsα
  have hr1 : 1 ≤ Nat.findGreatest (fun r => CA.Split ((M.famNext Q)^[r] e)) N :=
    Nat.le_findGreatest (by omega) hP1
  have hrN : Nat.findGreatest (fun r => CA.Split ((M.famNext Q)^[r] e)) N ≤ N :=
    Nat.findGreatest_le N
  have hsr : CA.Split ((M.famNext Q)^[Nat.findGreatest (fun r => CA.Split ((M.famNext Q)^[r] e)) N] e) :=
    Nat.findGreatest_spec (P := fun r => CA.Split ((M.famNext Q)^[r] e)) (by omega : 1 ≤ N) hP1
  have hgt : ∀ k, Nat.findGreatest (fun r => CA.Split ((M.famNext Q)^[r] e)) N < k → k ≤ N →
      ¬ CA.Split ((M.famNext Q)^[k] e) := fun k h1 h2 => Nat.findGreatest_is_greatest h1 h2
  generalize Nat.findGreatest (fun r => CA.Split ((M.famNext Q)^[r] e)) N = r at hr1 hrN hsr hgt
  have hrmem : (M.famNext Q)^[r] e ∈ Q := hQ.famNext_iterate_mem he r
  obtain ⟨j, hj⟩ := CD.split _ hsr
  have hback : (M.famNext Q)^[N - r] ((M.famNext Q)^[r] e) = e := by
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel hrN, hper e he]
  refine ⟨j, (M.famNext Q)^[r] e, hrmem, hj, N - r, fun i hi => ?_, ?_, ?_⟩
  · have hmem : (M.famNext Q)^[i] ((M.famNext Q)^[r] e) ∈ Q := hQ.famNext_iterate_mem hrmem i
    rw [CA.split_iff_of_vert_eq (qlk_vert_α_eq hQ hmem),
      ← Function.iterate_succ_apply' (M.famNext Q), ← Function.iterate_add_apply]
    exact hgt _ (by omega) (by omega)
  · rw [hback]; exact hsα
  · rw [hback]; exact hev

/-- **`Q` 在盘里给出接线**。 -/
theorem exists_qLinkage' (hMs : M.IsSimple) (hZ : S.cut.IsSphere) {Q : Finset D}
    (hQ : M.IsFamily Q) (hQ1 : M.famCycles Q = {Q}) (hsplit : ∃ d ∈ Q, CA.Split d)
    (hcross : ∀ d ∈ Q, ∀ e ∈ Q, M.head e = M.vert d → CA.Split d →
      CA.disc.vert d ≠ CA.disc.vert (M.α e)) :
    ∃ P : Pairing (CD.m' + 1),
      (CD.K hMs hZ).IsLinkage P ((Q ∪ Q.image M.α).image Sum.inl) ∧
      (∀ j, P.π j = j ↔ CD.qSign Q j = 0) ∧
      (∀ j, P.π j ≠ j → CD.qSign Q j + CD.qSign Q (P.π j) = 0) ∧
      ∀ j, CD.qSign Q j = 1 → ∃ d ∈ Q, CA.disc.vert d = CA.disc.vert (CD.c (-j)) ∧
        ∃ ℓ : ℕ, (∀ i < ℓ, ¬ CA.Split (M.α ((M.famNext Q)^[i] d))) ∧
          CA.Split (M.α ((M.famNext Q)^[ℓ] d)) ∧
          CA.disc.vert (M.α ((M.famNext Q)^[ℓ] d)) = CA.disc.vert (CD.c (-(P.π j))) := by
  have hc : Injective CD.c := CA.disc.injective_of_vert_comp CD.hcv
  -- 配对
  obtain ⟨P, hPA, hPB, hPC⟩ := qlk_pairing_of_rel (CD.qlk_rel Q)
    (fun j a b ha hb => CD.qlk_rel_func hQ ha hb) (fun a b j ha hb => CD.qlk_rel_inj hQ ha hb)
    (fun a b c hab hca => by
      have h1 := (CD.qlk_rel_sign hQ hcross hab).1
      have h2 := (CD.qlk_rel_sign hQ hcross hca).2
      omega)
  have hpos : ∀ j, CD.qSign Q j = 1 → ∃ j', CD.qlk_rel Q j j' := fun j hj =>
    CD.qlk_rel_exists hQ hQ1 hsplit ((CD.qlk_qSign (Q := Q) j).1.1 hj).1
  have hneg : ∀ j, CD.qSign Q j = -1 → ∃ j0, CD.qlk_rel Q j0 j := fun j hj =>
    CD.qlk_rel_back hQ ((CD.qlk_qSign (Q := Q) j).2.1.1 hj).2
  have hcases : ∀ j, CD.qSign Q j = 1 ∨ CD.qSign Q j = -1 ∨ CD.qSign Q j = 0 := by
    intro j
    have h := CD.qlk_qSign (Q := Q) j
    by_cases h1 : ∃ d ∈ Q, CA.disc.vert d = CA.disc.vert (CD.c (-j)) <;>
      by_cases h2 : ∃ e ∈ Q, CA.disc.vert (M.α e) = CA.disc.vert (CD.c (-j))
    · exact Or.inr (Or.inr (h.2.2.2 ⟨fun _ => h2, fun _ => h1⟩))
    · exact Or.inl (h.1.2 ⟨h1, h2⟩)
    · exact Or.inr (Or.inl (h.2.1.2 ⟨h1, h2⟩))
    · exact Or.inr (Or.inr (h.2.2.2 ⟨fun h' => absurd h' h1, fun h' => absurd h' h2⟩))
  have hfix : ∀ j, P.π j = j ↔ CD.qSign Q j = 0 := by
    intro j
    constructor
    · intro hj
      rcases hcases j with h | h | h
      · obtain ⟨j', hj'⟩ := hpos j h
        have e := hPA j j' hj'
        rw [hj] at e
        subst e
        have := (CD.qlk_rel_sign hQ hcross hj').2
        omega
      · obtain ⟨j0, hj0⟩ := hneg j h
        have e := hPB j j0 hj0
        rw [hj] at e
        subst e
        have := (CD.qlk_rel_sign hQ hcross hj0).1
        omega
      · exact h
    · intro h
      refine hPC j (fun j' hj' => ?_) (fun j0 hj0 => ?_)
      · have := (CD.qlk_rel_sign hQ hcross hj').1; omega
      · have := (CD.qlk_rel_sign hQ hcross hj0).2; omega
  have hsum : ∀ j, P.π j ≠ j → CD.qSign Q j + CD.qSign Q (P.π j) = 0 := by
    intro j hj
    rcases hcases j with h | h | h
    · obtain ⟨j', hj'⟩ := hpos j h
      have := (CD.qlk_rel_sign hQ hcross hj').2
      rw [hPA j j' hj']
      omega
    · obtain ⟨j0, hj0⟩ := hneg j h
      have := (CD.qlk_rel_sign hQ hcross hj0).1
      rw [hPB j j0 hj0]
      omega
    · exact absurd ((hfix j).2 h) hj
  have hwalk : ∀ j, CD.qSign Q j = 1 → CD.qlk_rel Q j (P.π j) := fun j hj => by
    obtain ⟨j', hj'⟩ := hpos j hj
    rw [hPA j j' hj']
    exact hj'
  -- 端点处不会既有出边又有反向入边
  have hterm : ∀ j : Fin (CD.m' + 1), ¬ ((∃ d ∈ Q, CA.disc.vert d = CA.disc.vert (CD.c (-j))) ∧
      ∃ e ∈ Q, CA.disc.vert (M.α e) = CA.disc.vert (CD.c (-j))) := by
    rintro j ⟨⟨d, hd, hdv⟩, ⟨e, he, hev⟩⟩
    exact qlk_excl hcross hd he (CD.qlk_split_of_term hdv) (hdv.trans hev.symm)
  -- 盘的记号
  have ht : ∀ j : Fin (CD.m' + 1), (CD.K hMs hZ).t j =
      CA.disc.apexIncl CD.c (CA.disc.vert (CD.c (-j))) := fun j =>
    CA.disc.apexDisc_t (CA.disc_isSimple hMs) (CA.disc_isSphere hZ) CD.hcv CD.hB CD.hseg j
  have hω : (CD.K hMs hZ).ω = CA.disc.apexVertex CD.m' CD.c := rfl
  have hvl : ∀ d : D, (CA.disc.addApex CD.m' CD.c).vert (Sum.inl d) =
      CA.disc.apexIncl CD.c (CA.disc.vert d) := fun d => CA.disc.addApex_vert_inl hc d
  have hFα : ∀ x ∈ (Q ∪ Q.image M.α).image Sum.inl,
      (CA.disc.addApex CD.m' CD.c).α x ∈ (Q ∪ Q.image M.α).image Sum.inl := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
    refine Finset.mem_image.2 ⟨M.α y, ?_, rfl⟩
    rcases Finset.mem_union.1 hy with hy | hy
    · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hy)
    · obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 hy
      rw [M.α_α]
      exact Finset.mem_union_left _ he
  have hdegω : (CA.disc.addApex CD.m' CD.c).degIn ((Q ∪ Q.image M.α).image Sum.inl)
      (CA.disc.apexVertex CD.m' CD.c) = 0 := by
    unfold CMap.degIn
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro x hx
    obtain ⟨y, -, rfl⟩ := Finset.mem_image.1 hx
    rw [hvl]
    exact CA.disc.apexIncl_ne_apexVertex hc _
  refine ⟨P, ⟨hFα, ?_, ?_, ?_, ?_, ?_, ?_⟩, hfix, hsum, fun j hj => hwalk j hj⟩
  · -- avoid
    intro x hx
    obtain ⟨y, -, rfl⟩ := Finset.mem_image.1 hx
    rw [hvl, hω]
    exact CA.disc.apexIncl_ne_apexVertex hc _
  · -- deg_le
    intro v
    rcases CA.disc.eq_apexVertex_or_apexIncl hc v with rfl | ⟨w, rfl⟩
    · rw [hdegω]; omega
    · rw [CD.qlk_deg hQ w]
      have h1 := qlk_card_out_le (CA := CA) hQ w
      have h2 := qlk_card_in_le (CA := CA) hQ w
      omega
  · -- deg_t
    show ∀ i : Fin (CD.m' + 1), _
    intro i
    rw [ht i, CD.qlk_deg hQ]
    have hle1 := qlk_card_out_le (CA := CA) hQ (CA.disc.vert (CD.c (-i)))
    have hle2 := qlk_card_in_le (CA := CA) hQ (CA.disc.vert (CD.c (-i)))
    split_ifs with hπ
    · have h := (hfix i).1 hπ
      have hx := (CD.qlk_qSign (Q := Q) i).2.2.1 h
      have := (qlk_card_iff hle1).2.2 (fun ho => hterm i ⟨ho, hx.1 ho⟩)
      have := (qlk_card_iff hle2).2.2 (fun hi => hterm i ⟨hx.2 hi, hi⟩)
      omega
    · rcases hcases i with h | h | h
      · have hx := (CD.qlk_qSign (Q := Q) i).1.1 h
        have := (qlk_card_iff hle1).1.2 hx.1
        have := (qlk_card_iff hle2).2.2 hx.2
        omega
      · have hx := (CD.qlk_qSign (Q := Q) i).2.1.1 h
        have := (qlk_card_iff hle1).2.2 hx.1
        have := (qlk_card_iff hle2).1.2 hx.2
        omega
      · exact absurd ((hfix i).2 h) hπ
  · -- deg_ne_one
    intro v hv
    rcases CA.disc.eq_apexVertex_or_apexIncl hc v with rfl | ⟨w, rfl⟩
    · rw [hdegω]; omega
    · rw [CD.qlk_deg hQ w]
      obtain ⟨x, rfl⟩ := CA.disc.vert_surjective w
      have hns : ¬ CA.Split x := by
        intro hs
        obtain ⟨j, hj⟩ := CD.split x hs
        exact hv j (by rw [ht j, hj])
      have hiff : (∃ d ∈ Q, CA.disc.vert d = CA.disc.vert x) ↔
          ∃ e ∈ Q, CA.disc.vert (M.α e) = CA.disc.vert x := by
        have hconv : ∀ y, CA.disc.vert y = CA.disc.vert x ↔ M.vert y = M.vert x := fun y =>
          ⟨CA.vert_eq_of_disc_vert_eq, fun h => (CA.disc_vert_eq_of_not_split hns h.symm).symm⟩
        simp only [hconv]
        exact (hQ.exists_head_iff (M.vert x)).symm
      have hle1 := qlk_card_out_le (CA := CA) hQ (CA.disc.vert x)
      have hle2 := qlk_card_in_le (CA := CA) hQ (CA.disc.vert x)
      by_cases ho : ∃ d ∈ Q, CA.disc.vert d = CA.disc.vert x
      · have := (qlk_card_iff hle1).1.2 ho
        have := (qlk_card_iff hle2).1.2 (hiff.1 ho)
        omega
      · have := (qlk_card_iff hle1).2.2 ho
        have := (qlk_card_iff hle2).2.2 (fun hi => ho (hiff.2 hi))
        omega
  · -- conn
    intro i
    rcases hcases i with h | h | h
    · obtain ⟨d, hd, hdv, ℓ, hmin, -, hend⟩ := hwalk i h
      rw [ht i, ht (P.π i), ← hdv, ← hend]
      exact CD.qlk_reach hQ hd ℓ hmin
    · obtain ⟨j0, hj0⟩ := hneg i h
      rw [hPB i j0 hj0]
      obtain ⟨d, hd, hdv, ℓ, hmin, -, hend⟩ := hj0
      have := CD.qlk_reach hQ hd ℓ hmin
      rw [hdv, hend] at this
      rw [ht i, ht j0]
      exact qlk_freach_symm hFα this
    · rw [(hfix i).2 h]
      exact Relation.ReflTransGen.refl
  · -- noCycle
    intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
    rw [hvl]
    have hQcase : ∀ d ∈ Q, ∃ i, (CA.disc.addApex CD.m' CD.c).FReach
        ((Q ∪ Q.image M.α).image Sum.inl) (CA.disc.apexIncl CD.c (CA.disc.vert d))
        ((CD.K hMs hZ).t i) := by
      intro d hd
      obtain ⟨ℓ, hmin, hs⟩ : ∃ ℓ : ℕ, (∀ i < ℓ, ¬ CA.Split (M.α ((M.famNext Q)^[i] d))) ∧
          CA.Split (M.α ((M.famNext Q)^[ℓ] d)) := by
        classical
        have hex := qlk_exists_hit hQ hQ1 hsplit hd
        exact ⟨Nat.find hex, fun i hi => Nat.find_min hex hi, Nat.find_spec hex⟩
      obtain ⟨j, hj⟩ := CD.split _ hs
      refine ⟨j, ?_⟩
      rw [ht j, ← hj]
      exact CD.qlk_reach hQ hd ℓ hmin
    rcases Finset.mem_union.1 hy with hy | hy
    · exact hQcase y hy
    · obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 hy
      by_cases hs : CA.Split (M.α e)
      · obtain ⟨j, hj⟩ := CD.split _ hs
        refine ⟨j, ?_⟩
        rw [ht j, ← hj]
        exact Relation.ReflTransGen.refl
      · rw [qlk_disc_step hQ he hs]
        exact hQcase _ (hQ.famNext_mem he)

end CylDisc

end GNW.CMap
