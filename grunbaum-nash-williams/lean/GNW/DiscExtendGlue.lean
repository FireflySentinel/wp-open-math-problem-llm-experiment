module

public import GNW.DiscExtendPiece

@[expose] public section

/-!
# 2.2：拼接与主定理的证明

* `Hyp`：主定理的全部假设打包。
* 局部结论在换成全局路时不变（`lgood_congr`、`lseg_congr`）。
* 每段选用哪条局部引理（`piece_exists`）；沿分点从后往前拼出新路（`build`）。
* 新接线、Tutte、控制第 `m` 段、起点侧、终点侧、保留一点（`main`）。
-/

open Classical

namespace GNW

namespace ExtData

variable {V : Type*} {m : ℕ} (E : ExtData V m) {π' : Pairing m} (P' : E.old.Linkage π')

/-! ### 局部结论随 `T` 的变化 -/

section congr

variable {E}

lemma lcomp_congr {R : Finset V} {T T' : List V} (hR : ∀ x ∈ R, (x ∈ T ↔ x ∈ T')) (u : V) :
    E.LComp R T u = E.LComp R T' u := by
  have hset : {x | x ∈ R ∧ x ∉ T} = {x | x ∈ R ∧ x ∉ T'} := by
    ext x
    simp only [Set.mem_setOf_eq]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h1, fun h => h2 ((hR x h1).2 h)⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1, fun h => h2 ((hR x h1).1 h)⟩
  ext z
  simp only [LComp, Set.mem_setOf_eq, hset]
  constructor
  · rintro ⟨h1, h2, h3⟩; exact ⟨h1, fun h => h2 ((hR z h1).2 h), h3⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨h1, fun h => h2 ((hR z h1).1 h), h3⟩

lemma latt_congr {R A : Finset V} {T T' : List V} (hR : ∀ x ∈ R, (x ∈ T ↔ x ∈ T'))
    (hN : ∀ z ∈ R, ∀ p, E.D.Γ.adj z p → p ∉ R → (p ∈ T ↔ p ∈ T')) (u : V) :
    E.LAtt R A T u = E.LAtt R A T' u := by
  ext p
  simp only [LAtt, Finset.mem_filter, Finset.mem_union, List.mem_toFinset, lcomp_congr hR u]
  constructor
  · rintro ⟨h1, z, hz, hzp⟩
    refine ⟨?_, z, hz, hzp⟩
    rcases h1 with h1 | h1
    · left
      by_cases hpR : p ∈ R
      · exact (hR p hpR).1 h1
      · exact (hN z hz.1 p hzp hpR).1 h1
    · exact Or.inr h1
  · rintro ⟨h1, z, hz, hzp⟩
    refine ⟨?_, z, hz, hzp⟩
    rcases h1 with h1 | h1
    · left
      by_cases hpR : p ∈ R
      · exact (hR p hpR).2 h1
      · exact (hN z hz.1 p hzp hpR).2 h1
    · exact Or.inr h1

lemma latt_filter_congr {R A : Finset V} {T T' : List V} (hR : ∀ x ∈ R, (x ∈ T ↔ x ∈ T'))
    (hN : ∀ z ∈ R, ∀ p, E.D.Γ.adj z p → p ∉ R → (p ∈ T ↔ p ∈ T')) (u : V) :
    (E.LAtt R A T u).filter (· ∈ T) = (E.LAtt R A T' u).filter (· ∈ T') := by
  rw [latt_congr hR hN u]
  ext p
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    obtain ⟨-, z, hz, hzp⟩ := Finset.mem_filter.1 h1
    by_cases hpR : p ∈ R
    · exact (hR p hpR).1 h2
    · exact (hN z hz.1 p hzp hpR).1 h2
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    obtain ⟨-, z, hz, hzp⟩ := Finset.mem_filter.1 h1
    by_cases hpR : p ∈ R
    · exact (hR p hpR).2 h2
    · exact (hN z hz.1 p hzp hpR).2 h2

lemma lgood_congr {R A : Finset V} {T T' : List V} (hR : ∀ x ∈ R, (x ∈ T ↔ x ∈ T'))
    (hN : ∀ z ∈ R, ∀ p, E.D.Γ.adj z p → p ∉ R → (p ∈ T ↔ p ∈ T')) (h : E.LGood R A T) :
    E.LGood R A T' := by
  intro u hu huT
  have huT' : u ∉ T := fun h' => huT ((hR u hu).1 h')
  obtain ⟨h1, h2⟩ := h u hu huT'
  refine ⟨by rw [← latt_congr hR hN u]; exact h1, fun hz => ?_⟩
  rw [← latt_filter_congr hR hN u]
  exact h2 (by rw [lcomp_congr hR u]; exact hz)

lemma lseg_congr {R A : Finset V} {T T' : List V} (hR : ∀ x ∈ R, (x ∈ T ↔ x ∈ T'))
    (hN : ∀ z ∈ R, ∀ p, E.D.Γ.adj z p → p ∉ R → (p ∈ T ↔ p ∈ T')) {i : Fin (m + 2)}
    (h : E.LSeg R A T i) : E.LSeg R A T' i := by
  intro u hu huT hz
  have huT' : u ∉ T := fun h' => huT ((hR u hu).1 h')
  rw [← latt_congr hR hN u]
  exact h u hu huT' (by rw [lcomp_congr hR u]; exact hz)

end congr

/-! ### 第一条、最后一条接边 -/

lemma exists_first {k0 : ℕ} (h : ∃ k w, E.AttEdge k w ∧ k0 ≤ k) : ∃ k w, E.First k0 k w := by
  classical
  set S : Finset (ℕ × V) := ((Finset.range E.Q.length) ×ˢ E.Lset).filter
    (fun p => E.AttEdge p.1 p.2 ∧ k0 ≤ p.1) with hS
  obtain ⟨k, w, hkw, hk0⟩ := h
  have hne : S.Nonempty := ⟨(k, w), by
    simp only [hS, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    exact ⟨⟨hkw.1, hkw.2.1⟩, hkw, hk0⟩⟩
  obtain ⟨p, hp, hmin⟩ := S.exists_min_image (fun p => toLex (p.1, E.aIdx p.1 p.2)) hne
  simp only [hS, Finset.mem_filter] at hp
  refine ⟨p.1, p.2, hp.2.1, hp.2.2, fun k' w' h' hk' hlt => ?_⟩
  have hmem : (k', w') ∈ S := by
    simp only [hS, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    exact ⟨⟨h'.1, h'.2.1⟩, h', hk'⟩
  have := hmin _ hmem
  rcases hlt with hlt | ⟨heq, hlt⟩
  · exact absurd this (not_le.2 (Prod.Lex.toLex_lt_toLex.2 (Or.inl hlt)))
  · subst heq
    exact absurd this (not_le.2 (Prod.Lex.toLex_lt_toLex.2 (Or.inr ⟨rfl, hlt⟩)))

lemma exists_last (h : ∃ k w, E.AttEdge k w) : ∃ k w, E.Last k w := by
  classical
  set S : Finset (ℕ × V) := ((Finset.range E.Q.length) ×ˢ E.Lset).filter
    (fun p => E.AttEdge p.1 p.2) with hS
  obtain ⟨k, w, hkw⟩ := h
  have hne : S.Nonempty := ⟨(k, w), by
    simp only [hS, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    exact ⟨⟨hkw.1, hkw.2.1⟩, hkw⟩⟩
  obtain ⟨p, hp, hmax⟩ := S.exists_max_image (fun p => toLex (p.1, E.aIdx p.1 p.2)) hne
  simp only [hS, Finset.mem_filter] at hp
  refine ⟨p.1, p.2, hp.2, fun k' w' h' hlt => ?_⟩
  have hmem : (k', w') ∈ S := by
    simp only [hS, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    exact ⟨⟨h'.1, h'.2.1⟩, h'⟩
  have := hmax _ hmem
  rcases hlt with hlt | ⟨heq, hlt⟩
  · exact absurd this (not_le.2 (Prod.Lex.toLex_lt_toLex.2 (Or.inl hlt)))
  · subst heq
    exact absurd this (not_le.2 (Prod.Lex.toLex_lt_toLex.2 (Or.inr ⟨rfl, hlt⟩)))

/-- **保留一点的判据**（PROOF.md 2.2“保留一个点”）。 -/
theorem keepOK_of_first' (k0 : ℕ) (h : ∀ k w, E.First k0 k w → ¬ E.TwoAnchor P' w) :
    E.KeepOK P' k0 := by
  intro k w hkw htw hsi
  obtain ⟨⟨k1, w1, h1, hg1, hk1⟩, ⟨k2, w2, h2, hg2, hk2⟩⟩ := hsi
  obtain ⟨kf, wf, hf⟩ := E.exists_first (k0 := k0) ⟨k2, w2, h2, hk2.le⟩
  have hl : E.AttLe k1 w1 kf wf := Or.inl (Or.inl (by have := hf.2.1; omega))
  have hr : E.AttLe kf wf k2 w2 := by
    rcases E.attLt_trichotomy hf.1 h2 with h' | h' | h'
    · exact Or.inl h'
    · exact Or.inr h'
    · exact absurd h' (hf.2.2 k2 w2 h2 hk2.le)
  have hg12 : E.SameGroup P' w1 w2 :=
    E.sameGroup_trans P' (E.sameGroup_symm P' hg1) hg2
  have hgf := E.contiguous P' h1 h2 hg12 hf.1 hl hr
  have hwf : E.SameGroup P' w wf := E.sameGroup_trans P' hg1 hgf
  apply h kf wf hf
  have hw : w ∈ E.Lset := hkw.2.1
  have hwfL : wf ∈ E.Lset := hf.1.2.1
  rw [E.twoAnchor_iff P' hwfL, ← E.sameGroup_anchors P' hwf, ← E.twoAnchor_iff P' hw]
  exact htw

/-! ### 假设与每段的局部结论 -/

/-- 主定理的假设。 -/
structure Hyp where
  hT : P'.IsTutte
  hC : P'.Ctrl ⟨m - 1, by have := E.hm; omega⟩
  keep : Option ℕ
  hkeep : ∀ k0 ∈ keep, k0 < E.Q.length ∧ E.KeepOK P' k0
  wantS : Prop
  wantE : Prop
  hS : wantS → E.StartOK P'
  hE : wantE → E.EndOK P'
  hcS : wantS → ∀ k0 ∈ keep, ∀ k w, E.First 0 k w → ¬ E.StrictIn P' w k0
  hcE : wantE → ∀ k0 ∈ keep, ∀ k w, E.Last k w → ¬ E.StrictIn P' w k0
  hcSE : wantS → wantE → ∀ k w k' w', E.First 0 k w → E.Last k' w' → ¬ E.SameGroup P' w w'

variable {E P'}

/-- 段 `σ` 的局部结论。 -/
def PieceOK (H : E.Hyp P') (σ : ℕ) (T : List V) : Prop :=
  E.D.Γ.IsPathFT T (E.qi σ) (E.qi (E.nextSplit P' σ)) ∧
  (∀ x ∈ T, x ∈ E.Reg P' σ ∨ x = E.qi σ ∨ x = E.qi (E.nextSplit P' σ)) ∧
  (∀ k0 ∈ H.keep, σ < k0 → k0 < E.nextSplit P' σ → E.qi k0 ∈ T) ∧
  E.LGood (E.Reg P' σ) (E.Anc P' σ) T ∧
  (H.wantS → (E.Anc P' σ = ∅ ∨ ∃ s1 w1, E.First 0 s1 w1 ∧ E.GroupPiece P' σ w1) →
    E.LSeg (E.Reg P' σ) (E.Anc P' σ) T ⟨m - 1, by have := E.hm; omega⟩) ∧
  (H.wantE → (E.Anc P' σ = ∅ ∨ ∃ t1 w1, E.Last t1 w1 ∧ E.GroupPiece P' σ w1) →
    E.LSeg (E.Reg P' σ) (E.Anc P' σ) T ⟨m + 1, by omega⟩)

/-- 覆盖段 `σ` 的组若是某个旧端 `w` 的组，则段的锚点都是 `w` 的锚点。 -/
lemma anc_sub_anchors {σ : ℕ} (hσ : E.Split P' σ) (hlt : σ < E.Q.length - 1) {w : V}
    (hw : E.GroupPiece P' σ w) : E.Anc P' σ ⊆ E.anchors P' w := by
  intro p hp
  obtain ⟨k, w', hkw', hg', hp'⟩ := E.anc_groupPiece P' hσ hlt hp
  rw [E.sameGroup_anchors P' (E.groupPiece_unique P' hσ hlt hw hg')]
  exact hp'

lemma piece_exists (H : E.Hyp P') {σ : ℕ} (hσ : E.Split P' σ) (hlt : σ < E.Q.length - 1) :
    ∃ T, PieceOK H σ T := by
  have S := E.setup P' H.hC hσ hlt
  have hcard := E.anc_card P' H.hC hσ hlt
  -- 第一组且只有一个锚点
  by_cases c1 : H.wantS ∧ (∃ s1 w1, E.First 0 s1 w1 ∧ E.GroupPiece P' σ w1) ∧
      (E.Anc P' σ).card = 1
  · obtain ⟨hwS, ⟨s1, w1, hf, hg⟩, h1⟩ := c1
    obtain ⟨r, hr⟩ := Finset.card_eq_one.1 h1
    rw [hr] at S
    obtain ⟨T, hT, hTm, hTg, hTs⟩ := E.local_start S
    refine ⟨T, hT, hTm, ?_, by rw [hr]; exact hTg, fun _ _ => by rw [hr]; exact hTs, ?_⟩
    · intro k0 hk0 h1' h2'
      exact absurd (E.strictIn_of_groupPiece P' hσ hlt hg ⟨h1', h2'⟩) (H.hcS hwS k0 hk0 s1 w1 hf)
    · intro hwE hc
      exfalso
      rcases hc with hc | ⟨t1, w2, hl, hg2⟩
      · rw [hc] at h1; simp at h1
      · exact H.hcSE hwS hwE s1 w1 t1 w2 hf hl (E.groupPiece_unique P' hσ hlt hg hg2)
  by_cases c2 : H.wantE ∧ (∃ t1 w1, E.Last t1 w1 ∧ E.GroupPiece P' σ w1) ∧
      (E.Anc P' σ).card = 1
  · obtain ⟨hwE, ⟨t1, w1, hl, hg⟩, h1⟩ := c2
    obtain ⟨r, hr⟩ := Finset.card_eq_one.1 h1
    rw [hr] at S
    obtain ⟨T, hT, hTm, hTg, hTs⟩ := E.local_end S
    refine ⟨T, hT, hTm, ?_, by rw [hr]; exact hTg, ?_, fun _ _ => by rw [hr]; exact hTs⟩
    · intro k0 hk0 h1' h2'
      exact absurd (E.strictIn_of_groupPiece P' hσ hlt hg ⟨h1', h2'⟩) (H.hcE hwE k0 hk0 t1 w1 hl)
    · intro hwS hc
      exfalso
      rcases hc with hc | hc
      · rw [hc] at h1; simp at h1
      · exact c1 ⟨hwS, hc, h1⟩
  -- 一般情形
  set kp : Option ℕ := if ∃ k0 ∈ H.keep, σ < k0 ∧ k0 < E.nextSplit P' σ then H.keep else none
    with hkp
  have hkp' : ∀ k ∈ kp, σ < k ∧ k < E.nextSplit P' σ ∧ (E.Anc P' σ).card ≤ 1 := by
    intro k hk
    rw [hkp] at hk
    split_ifs at hk with hc
    · obtain ⟨k0, hk0, hb⟩ := hc
      have hkk : k = k0 := by
        rw [hk] at hk0; exact (Option.some_injective _ hk0).symm ▸ rfl
      subst hkk
      refine ⟨hb.1, hb.2, ?_⟩
      by_contra h2
      exact E.anc_two_not_keep P' hσ hlt (by omega) hb (H.hkeep k hk0).2
    · simp at hk
  obtain ⟨T, hT, hTm, hTk, hTg, hTs⟩ := E.local_main S kp hkp'
  refine ⟨T, hT, hTm, ?_, hTg, ?_, ?_⟩
  · intro k0 hk0 h1 h2
    apply hTk k0
    rw [hkp, if_pos ⟨k0, hk0, h1, h2⟩]
    exact hk0
  · intro hwS hc
    rcases hc with hc | ⟨s1, w1, hf, hg⟩
    · exact (hTs hc).1
    · by_cases h0 : E.Anc P' σ = ∅
      · exact (hTs h0).1
      exfalso
      have hpos : 0 < (E.Anc P' σ).card := Finset.card_pos.2 (Finset.nonempty_iff_ne_empty.2 h0)
      rcases (show (E.Anc P' σ).card = 1 ∨ (E.Anc P' σ).card = 2 by omega) with h1 | h2
      · exact c1 ⟨hwS, ⟨s1, w1, hf, hg⟩, h1⟩
      · have hsub := anc_sub_anchors hσ hlt hg
        have h2' : 2 ≤ (E.anchors P' w1).card := h2 ▸ Finset.card_le_card hsub
        exact (H.hS hwS).2 s1 w1 hf ((E.twoAnchor_iff P' hf.1.2.1).2 h2')
  · intro hwE hc
    rcases hc with hc | ⟨t1, w1, hl, hg⟩
    · exact (hTs hc).2
    · by_cases h0 : E.Anc P' σ = ∅
      · exact (hTs h0).2
      exfalso
      have hpos : 0 < (E.Anc P' σ).card := Finset.card_pos.2 (Finset.nonempty_iff_ne_empty.2 h0)
      rcases (show (E.Anc P' σ).card = 1 ∨ (E.Anc P' σ).card = 2 by omega) with h1 | h2
      · exact c2 ⟨hwE, ⟨t1, w1, hl, hg⟩, h1⟩
      · have hsub := anc_sub_anchors hσ hlt hg
        have h2' : 2 ≤ (E.anchors P' w1).card := h2 ▸ Finset.card_le_card hsub
        exact (H.hE hwE).2 t1 w1 hl ((E.twoAnchor_iff P' hl.1.2.1).2 h2')


/-! ### 沿分点拼出新路 -/

/-- 从分点 `p` 到 `Q` 末端拼出的路 `R`。 -/
def Built (H : E.Hyp P') (p : ℕ) (R : List V) : Prop :=
  E.D.Γ.IsPathFT R (E.qi p) (E.qi (E.Q.length - 1)) ∧
  (∀ x ∈ R, (∃ j, p ≤ j ∧ E.Split P' j ∧ x = E.qi j) ∨
    (∃ σ, p ≤ σ ∧ E.Split P' σ ∧ σ < E.Q.length - 1 ∧ x ∈ E.Reg P' σ)) ∧
  (∀ j, p ≤ j → E.Split P' j → E.qi j ∈ R) ∧
  (∀ σ, p ≤ σ → E.Split P' σ → σ < E.Q.length - 1 →
    ∃ T, PieceOK H σ T ∧ ∀ x ∈ E.Reg P' σ, (x ∈ T ↔ x ∈ R))

lemma bd_qi {j : ℕ} (hj : E.Split P' j) : E.Bd P' (E.qi j) := Or.inr ⟨j, hj, rfl⟩

lemma mem_tail_of_head {l : List V} {a x : V} (hh : l.head? = some a) (hx : x ∈ l) (hne : x ≠ a) :
    x ∈ l.tail := by
  cases l with
  | nil => simp at hx
  | cons b t =>
    simp only [List.head?_cons, Option.some.injEq] at hh
    subst hh
    rcases List.mem_cons.1 hx with h | h
    · exact absurd h hne
    · exact h

lemma build (H : E.Hyp P') :
    ∀ d p, E.Q.length - 1 - p = d → E.Split P' p → ∃ R, Built H p R := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
  intro p hd hp
  have hpl : p < E.Q.length := hp.1
  by_cases hpe : p = E.Q.length - 1
  · subst hpe
    refine ⟨[E.qi (E.Q.length - 1)], E.D.Γ.isPathFT_singleton (E.qi_verts (by omega)), ?_, ?_, ?_⟩
    · intro x hx
      rw [List.mem_singleton] at hx
      exact Or.inl ⟨_, le_rfl, E.split_last P', hx⟩
    · intro j hj hjs
      have := hjs.1
      have hje : j = E.Q.length - 1 := by omega
      subst hje; simp
    · intro σ hσ _ hσl
      omega
  have hplt : p < E.Q.length - 1 := by omega
  obtain ⟨hpp', hsp', hbetween⟩ := E.nextSplit_spec P' hplt
  set p' := E.nextSplit P' p with hp'
  have hp'l : p' < E.Q.length := hsp'.1
  obtain ⟨R', hR'p, hR'm, hR's, hR'c⟩ := ih (E.Q.length - 1 - p') (by omega) p' rfl hsp'
  obtain ⟨T, hT⟩ := piece_exists H hp hplt
  have hT0 := hT
  obtain ⟨hTp, hTm, -, -, -, -⟩ := hT0
  -- `T` 与 `R'` 只在 `qi p'` 相交
  have hTR' : ∀ z, z ∈ T → z ∈ R' → z = E.qi p' := by
    intro z hzT hzR
    rcases hTm z hzT with hz | hz | hz
    · exfalso
      rcases hR'm z hzR with ⟨j, -, hj, rfl⟩ | ⟨σ, hσ, hσs, hσl, hzσ⟩
      · exact E.reg_not_bd P' hz (bd_qi hj)
      · exact E.reg_disjoint P' hp hσs hplt hσl (by omega) hz hzσ
    · exfalso
      subst hz
      rcases hR'm _ hzR with ⟨j, hj1, hj, hj2⟩ | ⟨σ, hσ, hσs, hσl, hzσ⟩
      · have := E.qi_inj hpl hj.1 hj2
        omega
      · exact E.reg_not_bd P' hzσ (bd_qi hp)
    · exact hz
  have hR'head : R'.head? = some (E.qi p') := hR'p.2.1
  have hmemR : ∀ x, x ∈ T ++ R'.tail ↔ x ∈ T ∨ x ∈ R'.tail := fun x => List.mem_append
  refine ⟨T ++ R'.tail, E.D.Γ.isPathFT_append hTp hR'p hTR', ?_, ?_, ?_⟩
  · intro x hx
    rcases (hmemR x).1 hx with hx | hx
    · rcases hTm x hx with h | h | h
      · exact Or.inr ⟨p, le_rfl, hp, hplt, h⟩
      · exact Or.inl ⟨p, le_rfl, hp, h⟩
      · exact Or.inl ⟨p', hpp'.le, hsp', h⟩
    · rcases hR'm x (List.mem_of_mem_tail hx) with ⟨j, hj1, hj2, hj3⟩ | ⟨σ, hσ1, hσ2, hσ3, hσ4⟩
      · exact Or.inl ⟨j, by omega, hj2, hj3⟩
      · exact Or.inr ⟨σ, by omega, hσ2, hσ3, hσ4⟩
  · intro j hj hjs
    rcases Nat.eq_or_lt_of_le hj with hj | hj
    · subst hj
      exact (hmemR _).2 (Or.inl hTp.first_mem)
    · have hpj : p' ≤ j := E.nextSplit_le P' hj hjs
      rcases Nat.eq_or_lt_of_le hpj with hpj | hpj
      · rw [← hpj]
        exact (hmemR _).2 (Or.inl hTp.last_mem)
      · refine (hmemR _).2 (Or.inr (mem_tail_of_head hR'head (hR's j hpj.le hjs) ?_))
        intro h
        have := E.qi_inj hjs.1 hp'l h
        omega
  · intro σ hσ hσs hσl
    rcases Nat.eq_or_lt_of_le hσ with hσ | hσ
    · subst hσ
      refine ⟨T, hT, fun x hx => ⟨fun h => (hmemR x).2 (Or.inl h), fun h => ?_⟩⟩
      rcases (hmemR x).1 h with h | h
      · exact h
      · exfalso
        rcases hR'm x (List.mem_of_mem_tail h) with ⟨j, -, hj, rfl⟩ | ⟨σ', hσ', hσs', hσl', hxσ'⟩
        · exact E.reg_not_bd P' hx (bd_qi hj)
        · exact E.reg_disjoint P' hσs hσs' hσl hσl' (by omega) hx hxσ'
    · have hpσ : p' ≤ σ := E.nextSplit_le P' hσ hσs
      obtain ⟨T', hT', hT'R⟩ := hR'c σ hpσ hσs hσl
      refine ⟨T', hT', fun x hx => ?_⟩
      rw [hT'R x hx]
      constructor
      · intro h
        refine (hmemR x).2 (Or.inr (mem_tail_of_head hR'head h ?_))
        rintro rfl
        exact E.reg_not_bd P' hx (bd_qi hsp')
      · intro h
        rcases (hmemR x).1 h with h | h
        · exfalso
          rcases hTm x h with h' | h' | h'
          · exact E.reg_disjoint P' hp hσs hplt hσl (by omega) h' hx
          · subst h'; exact E.reg_not_bd P' hx (bd_qi hp)
          · subst h'; exact E.reg_not_bd P' hx (bd_qi hsp')
        · exact List.mem_of_mem_tail h


/-! ### 新接线 -/

variable (P')

/-- 新接线的路：前 `m` 条照旧，第 `m` 条是 `Q'`。 -/
def newPath (Q' : List V) (i : Fin (m + 2)) : List V :=
  if h : (i : ℕ) < m then P'.path ⟨i, h⟩ else if (i : ℕ) = m then Q' else Q'.reverse

lemma newPath_lt (Q' : List V) (i : Fin m) :
    newPath (E := E) P' Q' (Fin.castLE (by omega) i) = P'.path i := by
  simp [newPath, i.isLt]

lemma newPath_m (Q' : List V) : newPath (E := E) P' Q' ⟨m, by omega⟩ = Q' := by
  simp [newPath]

lemma newPath_m1 (Q' : List V) : newPath (E := E) P' Q' ⟨m + 1, by omega⟩ = Q'.reverse := by
  simp [newPath]

lemma mem_path_sel {i : Fin m} {x : V} (hx : x ∈ P'.path i) : x ∈ P'.sel :=
  (E.mem_sel P').2 ⟨i, hx⟩

/-- 新接线。 -/
def newLink (Q' : List V)
    (hQ' : E.D.Γ.IsPathFT Q' (E.D.t ⟨m, by omega⟩) (E.D.t ⟨m + 1, by omega⟩))
    (hω : E.D.ω ∉ Q') (hsel : ∀ x ∈ Q', x ∉ P'.sel) : E.D.Linkage π'.extendLast where
  path := newPath (E := E) P' Q'
  isPath i := by
    obtain ⟨i, hi⟩ := i
    by_cases h : i < m
    · have e1 : (⟨i, hi⟩ : Fin (m + 2)) = Fin.castLE (by omega) (⟨i, h⟩ : Fin m) := Fin.ext rfl
      rw [e1, newPath_lt, Pairing.extendLast_lt]
      exact E.path_isPathFT P' ⟨i, h⟩
    · by_cases h' : i = m
      · subst h'
        rw [newPath_m, Pairing.extendLast_m]
        exact hQ'
      · have e : i = m + 1 := by omega
        subst e
        rw [newPath_m1, Pairing.extendLast_m1]
        exact hQ'.reverse
  symm i := by
    obtain ⟨i, hi⟩ := i
    by_cases h : i < m
    · have e1 : (⟨i, hi⟩ : Fin (m + 2)) = Fin.castLE (by omega) (⟨i, h⟩ : Fin m) := Fin.ext rfl
      rw [e1, Pairing.extendLast_lt, newPath_lt, newPath_lt]
      exact P'.symm _
    · by_cases h' : i = m
      · subst h'
        rw [Pairing.extendLast_m, newPath_m, newPath_m1]
      · have e : i = m + 1 := by omega
        subst e
        rw [Pairing.extendLast_m1, newPath_m, newPath_m1, List.reverse_reverse]
  avoid i := by
    obtain ⟨i, hi⟩ := i
    by_cases h : i < m
    · have e1 : (⟨i, hi⟩ : Fin (m + 2)) = Fin.castLE (by omega) (⟨i, h⟩ : Fin m) := Fin.ext rfl
      rw [e1, newPath_lt]
      exact P'.avoid _
    · by_cases h' : i = m
      · subst h'; rw [newPath_m]; exact hω
      · have e : i = m + 1 := by omega
        subst e; rw [newPath_m1]; simpa using hω
  disj i j h1 h2 := by
    obtain ⟨i, hi⟩ := i
    obtain ⟨j, hj⟩ := j
    -- 旧路与 `Q'` 不交
    have hdisjQ : ∀ (a : Fin m) (l : List V), (∀ x ∈ l, x ∈ Q') → List.Disjoint (P'.path a) l := by
      intro a l hl x hx1 hx2
      exact hsel x (hl x hx2) (mem_path_sel P' hx1)
    by_cases hi' : i < m
    · have e1 : (⟨i, hi⟩ : Fin (m + 2)) = Fin.castLE (by omega) (⟨i, hi'⟩ : Fin m) := Fin.ext rfl
      by_cases hj' : j < m
      · have e2 : (⟨j, hj⟩ : Fin (m + 2)) = Fin.castLE (by omega) (⟨j, hj'⟩ : Fin m) := Fin.ext rfl
        rw [e1, e2, newPath_lt, newPath_lt]
        apply P'.disj
        · intro h; apply h1; rw [e1, e2, h]
        · intro h; apply h2; rw [e1, Pairing.extendLast_lt, e2, h]
      · rw [e1, newPath_lt]
        apply hdisjQ
        intro x hx
        by_cases hjm : j = m
        · subst hjm; rw [newPath_m] at hx; exact hx
        · have e : j = m + 1 := by omega
          subst e; rw [newPath_m1] at hx; exact List.mem_reverse.1 hx
    · by_cases hj' : j < m
      · have e2 : (⟨j, hj⟩ : Fin (m + 2)) = Fin.castLE (by omega) (⟨j, hj'⟩ : Fin m) := Fin.ext rfl
        rw [e2, newPath_lt]
        apply List.Disjoint.symm
        apply hdisjQ
        intro x hx
        by_cases him : i = m
        · subst him; rw [newPath_m] at hx; exact hx
        · have e : i = m + 1 := by omega
          subst e; rw [newPath_m1] at hx; exact List.mem_reverse.1 hx
      · exfalso
        have hji : j ≠ i := fun h => h1 (Fin.ext h)
        by_cases him : i = m
        · have e1 : (⟨i, hi⟩ : Fin (m + 2)) = ⟨m, by omega⟩ := Fin.ext him
          rw [e1, Pairing.extendLast_m] at h2
          have hj2 : j ≠ m + 1 := fun h => h2 (Fin.ext h)
          omega
        · have e1 : (⟨i, hi⟩ : Fin (m + 2)) = ⟨m + 1, by omega⟩ :=
            Fin.ext (show i = m + 1 by omega)
          rw [e1, Pairing.extendLast_m1] at h2
          have hj2 : j ≠ m := fun h => h2 (Fin.ext h)
          omega

lemma newLink_path (Q' : List V) hQ' hω hsel (i : Fin (m + 2)) :
    (newLink (E := E) P' Q' hQ' hω hsel).path i = newPath (E := E) P' Q' i := rfl

lemma mem_newLink_sel (Q' : List V) hQ' hω hsel {x : V} :
    x ∈ (newLink (E := E) P' Q' hQ' hω hsel).sel ↔ x ∈ P'.sel ∨ x ∈ Q' := by
  simp only [PDisc.Linkage.sel, Finset.mem_biUnion, Finset.mem_univ, true_and, List.mem_toFinset,
    newLink_path]
  constructor
  · rintro ⟨⟨i, hi⟩, hx⟩
    by_cases h : i < m
    · have e1 : (⟨i, hi⟩ : Fin (m + 2)) = Fin.castLE (by omega) (⟨i, h⟩ : Fin m) := Fin.ext rfl
      rw [e1, newPath_lt] at hx
      exact Or.inl ⟨⟨i, h⟩, hx⟩
    · by_cases h' : i = m
      · subst h'; rw [newPath_m] at hx; exact Or.inr hx
      · have e : i = m + 1 := by omega
        subst e; rw [newPath_m1] at hx; exact Or.inr (List.mem_reverse.1 hx)
  · rintro (hx | hx)
    · obtain ⟨i, hi⟩ := hx
      exact ⟨Fin.castLE (by omega) i, by rw [newPath_lt]; exact hi⟩
    · exact ⟨⟨m, by omega⟩, by rw [newPath_m]; exact hx⟩

lemma mem_newLink_S (Q' : List V) hQ' hω hsel {x : V} :
    x ∈ (newLink (E := E) P' Q' hQ' hω hsel).S ↔ x = E.D.ω ∨ x ∈ P'.sel ∨ x ∈ Q' := by
  simp only [PDisc.Linkage.S, Finset.mem_insert, mem_newLink_sel]


/-! ### 全局：新接线选中点集下的分支 -/

section global

/-- 新接线的选中点集。 -/
noncomputable def gS (Q' : List V) : Finset V := insert E.D.ω (P'.sel ∪ Q'.toFinset)

variable {P'} {H : E.Hyp P'} {Q' : List V}

lemma mem_gS {x : V} : x ∈ gS P' Q' ↔ x = E.D.ω ∨ x ∈ P'.sel ∨ x ∈ Q' := by
  simp [gS]

lemma built_mem (hB : Built H 0 Q') {x : V} (hx : x ∈ Q') :
    (∃ j, E.Split P' j ∧ x = E.qi j) ∨
      (∃ σ, E.Split P' σ ∧ σ < E.Q.length - 1 ∧ x ∈ E.Reg P' σ) := by
  rcases hB.2.1 x hx with ⟨j, -, hj, h⟩ | ⟨σ, -, h1, h2, h3⟩
  · exact Or.inl ⟨j, hj, h⟩
  · exact Or.inr ⟨σ, h1, h2, h3⟩

lemma built_split (hB : Built H 0 Q') {j : ℕ} (hj : E.Split P' j) : E.qi j ∈ Q' :=
  hB.2.2.1 j (Nat.zero_le _) hj

lemma built_not_bd_sel (hB : Built H 0 Q') {x : V} (hx : x ∈ Q') : x ∉ P'.S := by
  rcases built_mem hB hx with ⟨j, hj, rfl⟩ | ⟨σ, -, -, h⟩
  · intro h
    rw [E.S_eq P', Finset.mem_insert] at h
    rcases h with h | h
    · exact E.qi_ne_ω hj.1 h
    · exact E.Lset_not_Q (E.sel_sub_Lset P' h) (E.qi_mem hj.1)
  · exact E.reg_not_S P' h

lemma built_not_sel (hB : Built H 0 Q') {x : V} (hx : x ∈ Q') : x ∉ P'.sel := fun h =>
  built_not_bd_sel hB hx (by rw [E.S_eq P']; exact Finset.mem_insert_of_mem h)

lemma built_not_ω (hB : Built H 0 Q') : E.D.ω ∉ Q' := fun h =>
  built_not_bd_sel hB h (by rw [E.S_eq P']; exact Finset.mem_insert_self _ _)

lemma built_path (hB : Built H 0 Q') :
    E.D.Γ.IsPathFT Q' (E.D.t ⟨m, by omega⟩) (E.D.t ⟨m + 1, by omega⟩) := by
  have h := hB.1
  rw [E.qi_zero, E.qi_last] at h
  exact h

lemma bd_gS (hB : Built H 0 Q') {x : V} (hx : E.Bd P' x) : x ∈ gS P' Q' := by
  rw [mem_gS]
  rcases hx with hx | ⟨j, hj, rfl⟩
  · rw [E.S_eq P', Finset.mem_insert] at hx
    rcases hx with hx | hx
    · exact Or.inl hx
    · exact Or.inr (Or.inl hx)
  · exact Or.inr (Or.inr (built_split hB hj))

lemma reg_gS {σ : ℕ} {x : V} (hx : x ∈ E.Reg P' σ) : x ∈ gS P' Q' ↔ x ∈ Q' := by
  rw [mem_gS]
  constructor
  · rintro (h | h | h)
    · exact absurd (by rw [E.S_eq P', h]; exact Finset.mem_insert_self _ _) (E.reg_not_S P' hx)
    · exact absurd (by rw [E.S_eq P']; exact Finset.mem_insert_of_mem h) (E.reg_not_S P' hx)
    · exact h
  · exact fun h => Or.inr (Or.inr h)

/-- 全局路上的段结论。 -/
lemma built_piece (hB : Built H 0 Q') {σ : ℕ} (hσ : E.Split P' σ) (hlt : σ < E.Q.length - 1) :
    (∀ k0 ∈ H.keep, σ < k0 → k0 < E.nextSplit P' σ → E.qi k0 ∈ Q') ∧
    E.LGood (E.Reg P' σ) (E.Anc P' σ) Q' ∧
    (H.wantS → (E.Anc P' σ = ∅ ∨ ∃ s1 w1, E.First 0 s1 w1 ∧ E.GroupPiece P' σ w1) →
      E.LSeg (E.Reg P' σ) (E.Anc P' σ) Q' ⟨m - 1, by have := E.hm; omega⟩) ∧
    (H.wantE → (E.Anc P' σ = ∅ ∨ ∃ t1 w1, E.Last t1 w1 ∧ E.GroupPiece P' σ w1) →
      E.LSeg (E.Reg P' σ) (E.Anc P' σ) Q' ⟨m + 1, by omega⟩) := by
  obtain ⟨T, ⟨hTp, hTm, hTk, hTg, hTS, hTE⟩, hTR⟩ := hB.2.2.2 σ (Nat.zero_le _) hσ hlt
  have hσ' := (E.nextSplit_spec P' hlt).2.1
  have hN : ∀ z ∈ E.Reg P' σ, ∀ p, E.D.Γ.adj z p → p ∉ E.Reg P' σ → (p ∈ T ↔ p ∈ Q') := by
    intro z hz p hzp hpR
    rcases E.reg_closed P' hσ hlt hz hzp with h | h | h | h
    · exact absurd h hpR
    · subst h; exact ⟨fun _ => built_split hB hσ, fun _ => hTp.first_mem⟩
    · subst h; exact ⟨fun _ => built_split hB hσ', fun _ => hTp.last_mem⟩
    · have hps : p ∈ P'.sel := (Finset.mem_filter.1 h).1
      constructor
      · intro hp
        exfalso
        rcases hTm p hp with h' | h' | h'
        · exact hpR h'
        · exact E.Lset_not_Q (E.sel_sub_Lset P' hps) (h' ▸ E.qi_mem hσ.1)
        · exact E.Lset_not_Q (E.sel_sub_Lset P' hps) (h' ▸ E.qi_mem hσ'.1)
      · intro hp; exact absurd hps (built_not_sel hB hp)
  refine ⟨fun k0 hk0 h1 h2 => (hTR _ (E.Q_reg P' hσ hlt ⟨h1, h2⟩)).1 (hTk k0 hk0 h1 h2),
    lgood_congr hTR hN hTg, fun a b => lseg_congr hTR hN (hTS a b),
    fun a b => lseg_congr hTR hN (hTE a b)⟩

/-- 区域中的点所在的全局分支就是局部分支。 -/
lemma reg_comp (hB : Built H 0 Q') {σ : ℕ} (hσ : E.Split P' σ) (hlt : σ < E.Q.length - 1)
    {u : V} (hu : u ∈ E.Reg P' σ) (huS : u ∉ gS P' Q') {z : V} :
    z ∈ E.D.Γ.comp (gS P' Q') u ↔ z ∈ E.LComp (E.Reg P' σ) Q' u := by
  have huQ : u ∉ Q' := fun h => huS ((reg_gS hu).2 h)
  rw [PGraph.mem_comp]
  constructor
  · rintro ⟨hz, hr⟩
    have key : ∀ y, E.D.Γ.ReachIn ↑(E.D.Γ.verts \ gS P' Q') u y →
        y ∈ E.Reg P' σ ∧ y ∉ Q' ∧ E.D.Γ.ReachIn {x | x ∈ E.Reg P' σ ∧ x ∉ Q'} u y := by
      intro y hy
      induction hy with
      | refl => exact ⟨hu, huQ, Relation.ReflTransGen.refl⟩
      | @tail b c _ hbc ih =>
        obtain ⟨hb1, hb2, hb3⟩ := ih
        have hcS : c ∉ gS P' Q' := (Finset.mem_sdiff.1 hbc.2.2).2
        have hcR : c ∈ E.Reg P' σ := by
          rcases E.reg_closed P' hσ hlt hb1 hbc.1 with h | h | h | h
          · exact h
          · exact absurd (h ▸ bd_gS hB (bd_qi hσ)) hcS
          · exact absurd (h ▸ bd_gS hB (bd_qi (E.nextSplit_spec P' hlt).2.1)) hcS
          · exact absurd (mem_gS.2 (Or.inr (Or.inl (Finset.mem_filter.1 h).1))) hcS
        have hcQ : c ∉ Q' := fun h => hcS ((reg_gS hcR).2 h)
        exact ⟨hcR, hcQ, hb3.tail ⟨hbc.1, ⟨hb1, hb2⟩, ⟨hcR, hcQ⟩⟩⟩
    obtain ⟨h1, h2, h3⟩ := key z hr
    exact ⟨h1, h2, h3⟩
  · rintro ⟨hz1, hz2, hz3⟩
    refine ⟨Finset.mem_sdiff.2 ⟨E.mem_reg_verts P' hz1, fun h => hz2 ((reg_gS hz1).1 h)⟩, ?_⟩
    refine E.D.Γ.reachIn_mono ?_ hz3
    rintro x ⟨hx1, hx2⟩
    exact Finset.mem_sdiff.2 ⟨E.mem_reg_verts P' hx1, fun h => hx2 ((reg_gS hx1).1 h)⟩

lemma reg_att (hB : Built H 0 Q') {σ : ℕ} (hσ : E.Split P' σ) (hlt : σ < E.Q.length - 1)
    {u : V} (hu : u ∈ E.Reg P' σ) (huS : u ∉ gS P' Q') :
    E.D.Γ.att (gS P' Q') u = E.LAtt (E.Reg P' σ) (E.Anc P' σ) Q' u := by
  ext p
  rw [PGraph.mem_att]
  simp only [LAtt, Finset.mem_filter, Finset.mem_union, List.mem_toFinset]
  constructor
  · rintro ⟨hpS, w, hw, hwp⟩
    have hw' := (reg_comp hB hσ hlt hu huS).1 hw
    refine ⟨?_, w, hw', hwp⟩
    rcases E.reg_closed P' hσ hlt hw'.1 hwp with h | h | h | h
    · exact Or.inl ((reg_gS h).1 hpS)
    · exact Or.inl (h ▸ built_split hB hσ)
    · exact Or.inl (h ▸ built_split hB (E.nextSplit_spec P' hlt).2.1)
    · exact Or.inr h
  · rintro ⟨hp, z, hz, hzp⟩
    refine ⟨?_, z, (reg_comp hB hσ hlt hu huS).2 hz, hzp⟩
    rcases hp with hp | hp
    · exact mem_gS.2 (Or.inr (Or.inr hp))
    · exact mem_gS.2 (Or.inr (Or.inl (Finset.mem_filter.1 hp).1))

/-- 不在任何区域中的点，其全局分支也不碰任何区域。 -/
lemma comp_no_reg (hB : Built H 0 Q') {u : V}
    (hu : ∀ σ, E.Split P' σ → σ < E.Q.length - 1 → u ∉ E.Reg P' σ) {z : V}
    (hz : z ∈ E.D.Γ.comp (gS P' Q') u) :
    ∀ σ, E.Split P' σ → σ < E.Q.length - 1 → z ∉ E.Reg P' σ := by
  intro σ hσ hlt hzσ
  have hr := (PGraph.mem_comp _).1 (E.D.Γ.mem_comp_symm hz)
  apply hu σ hσ hlt
  refine E.reg_reach P' hzσ (E.D.Γ.reachIn_mono ?_ hr.2)
  intro x hx hbd
  exact (Finset.mem_sdiff.1 hx).2 (bd_gS hB hbd)

/-- 含 `Q` 的点的全局分支不接旧接线（盘边段分隔）。 -/
lemma qcomp_no_sel (hB : Built H 0 Q') {u z p : V} (hz : z ∈ E.D.Γ.comp (gS P' Q') u)
    (hzQ : z ∈ E.Q) (hp : p ∈ E.D.Γ.att (gS P' Q') u) : p ∉ P'.sel := by
  intro hps
  obtain ⟨-, w, hw, hwp⟩ := (PGraph.mem_att _).1 hp
  obtain ⟨i, l, hl, hlsel, -⟩ := E.exists_route P' hps E.D.ω (fun h => E.ω_not_mem_sel P' (h ▸ hps))
  have hsep := E.D.seg_separate (a := ⟨m, by omega⟩) (c := ⟨m + 1, by omega⟩)
    (by simp [Fin.lt_def]) (built_path hB) (built_not_ω hB)
    (j := ⟨m, by omega⟩) (j' := Fin.castLE (by omega) i) ⟨le_rfl, by simp [Fin.lt_def]⟩
    (Or.inr (by simp [Fin.lt_def])) ((E.mem_seg_m).2 hzQ) (E.D.t_mem_seg _)
    (fun h => (Finset.mem_sdiff.1 ((PGraph.mem_comp _).1 hz).1).2
      (mem_gS.2 (Or.inr (Or.inr h))))
    (fun h => built_not_sel hB h (E.t_mem_sel P' i))
  apply hsep
  -- 从 `z` 经分支到 `w`，再到 `p`，再沿旧接线到端点
  have hA : ∀ x, x ∈ E.D.Γ.verts \ gS P' Q' → x ∈ E.D.Γ.verts ∧ x ≠ E.D.ω ∧ x ∉ Q' := by
    intro x hx
    obtain ⟨hx1, hx2⟩ := Finset.mem_sdiff.1 hx
    refine ⟨hx1, fun h => hx2 (mem_gS.2 (Or.inl h)), fun h => hx2 (mem_gS.2 (Or.inr (Or.inr h)))⟩
  have hsel' : ∀ x ∈ P'.sel, x ∈ E.D.Γ.verts ∧ x ≠ E.D.ω ∧ x ∉ Q' := fun x hx =>
    ⟨E.Lset_verts (E.sel_sub_Lset P' hx), E.Lset_ne_ω (E.sel_sub_Lset P' hx), fun h => built_not_sel hB h hx⟩
  have h1 : E.D.Γ.ReachIn {x | x ∈ E.D.Γ.verts ∧ x ≠ E.D.ω ∧ x ∉ Q'} z w := by
    have := E.D.Γ.reachIn_of_mem_comp hz hw
    refine E.D.Γ.reachIn_mono ?_ this
    intro x hx
    exact hA x ((PGraph.mem_comp _).1 hx).1
  have h2 : E.D.Γ.ReachIn {x | x ∈ E.D.Γ.verts ∧ x ≠ E.D.ω ∧ x ∉ Q'} p
      (E.D.t (Fin.castLE (by omega) i)) :=
    hl.reachIn (fun x hx => hsel' x (hlsel x hx))
  have hwA := hA w ((PGraph.mem_comp _).1 hw).1
  exact (h1.tail ⟨hwp, hwA, hsel' p hps⟩).trans h2

end global


/-! ### 区域外的分支 -/

section outside

variable {P'} {H : E.Hyp P'} {Q' : List V}

lemma seed_mem_reg {σ : ℕ} {x : V} (hs : E.Seed P' σ x) (hx : x ∈ E.D.Γ.verts)
    (hbd : ¬ E.Bd P' x) : x ∈ E.Reg P' σ :=
  Finset.mem_filter.2 ⟨hx, hbd, x, hs, Relation.ReflTransGen.refl⟩

lemma groupPiece_of_sameGroup {σ : ℕ} {w w' : V} (h : E.GroupPiece P' σ w)
    (hg : E.SameGroup P' w w') : E.GroupPiece P' σ w' := by
  obtain ⟨⟨k1, w1, h1, g1, hk1⟩, ⟨k2, w2, h2, g2, hk2⟩⟩ := h
  exact ⟨⟨k1, w1, h1, E.sameGroup_trans P' (E.sameGroup_symm P' hg) g1, hk1⟩,
    ⟨k2, w2, h2, E.sameGroup_trans P' (E.sameGroup_symm P' hg) g2, hk2⟩⟩

/-- 旧遗漏分支内从 `u` 到其中每点的可达。 -/
lemma OComp_reach {u x : V} (hx : x ∈ E.OComp P' u) :
    E.D.Γ.ReachIn {z | z ∈ E.OComp P' u} u x := by
  obtain ⟨-, -, hr⟩ := hx
  induction hr with
  | refl => exact Relation.ReflTransGen.refl
  | @tail b c hab hbc ih =>
    refine ih.tail ⟨hbc.1, ?_, ?_⟩
    · exact ⟨hbc.2.1.1, hbc.2.1.2, hab⟩
    · exact ⟨hbc.2.2.1, hbc.2.2.2, hab.tail hbc⟩

lemma OComp_not_bd {u x : V} (hx : x ∈ E.OComp P' u) : ¬ E.Bd P' x := by
  rintro (h | ⟨j, hj, rfl⟩)
  · rw [E.S_eq P', Finset.mem_insert] at h
    rcases h with h | h
    · exact E.Lset_ne_ω hx.1 h
    · exact hx.2.1 h
  · exact E.Lset_not_Q hx.1 (E.qi_mem hj.1)

lemma OComp_sameGroup {u x y : V} (hx : x ∈ E.OComp P' u) (hy : y ∈ E.OComp P' u) :
    E.SameGroup P' x y := by
  have hu : u ∈ E.Lset := by
    by_contra h
    obtain ⟨hxL, -, hr⟩ := id hx
    rcases Relation.ReflTransGen.cases_head hr with h' | ⟨c, hc, -⟩
    · exact h (h' ▸ hxL)
    · exact h hc.2.1.1
  have hus : u ∉ P'.sel := by
    by_contra h
    obtain ⟨-, hxs, hr⟩ := id hx
    rcases Relation.ReflTransGen.cases_head hr with h' | ⟨c, hc, -⟩
    · exact hxs (h' ▸ h)
    · exact hc.2.1.2 h
  exact E.sameGroup_trans P' (E.sameGroup_symm P' (E.sameGroup_of_OComp P' hu hus hx))
    (E.sameGroup_of_OComp P' hu hus hy)

/-- 区域外的只接 `Q` 的点：全局分支只含只接 `Q` 的点。 -/
lemma X_comp (hB : Built H 0 Q') {u : V} (hu : E.IsX u)
    (hnr : ∀ σ, E.Split P' σ → σ < E.Q.length - 1 → u ∉ E.Reg P' σ) {z : V}
    (hz : z ∈ E.D.Γ.comp (gS P' Q') u) : E.IsX z := by
  have hr := ((PGraph.mem_comp _).1 hz).2
  have key : ∀ y, E.D.Γ.ReachIn ↑(E.D.Γ.verts \ gS P' Q') u y → E.IsX y := by
    intro y hy
    induction hy with
    | refl => exact hu
    | @tail b c hab hbc ih =>
      rcases E.IsX_adj ih hbc.1 with h | h
      · exact h
      · exfalso
        obtain ⟨j, hj, rfl⟩ := (E.mem_Q).1 h
        have hcS := (Finset.mem_sdiff.1 hbc.2.2).2
        by_cases hs : E.Split P' j
        · exact hcS (mem_gS.2 (Or.inr (Or.inr (built_split hB hs))))
        · obtain ⟨σ, hσ, hlt, hmem⟩ := E.Q_mem_some_reg P' hj hs
          have hc : E.qi j ∈ E.D.Γ.comp (gS P' Q') u :=
            (PGraph.mem_comp _).2 ⟨hbc.2.2, hab.tail hbc⟩
          exact comp_no_reg hB hnr hc σ hσ hlt hmem
  exact key z hr

/-- 区域外的只接 `Q` 的点：附着点都是分点处的 `Q` 点。 -/
lemma X_att (hB : Built H 0 Q') {u : V} (hu : E.IsX u)
    (hnr : ∀ σ, E.Split P' σ → σ < E.Q.length - 1 → u ∉ E.Reg P' σ) {p : V}
    (hp : p ∈ E.D.Γ.att (gS P' Q') u) :
    ∃ j w, E.Split P' j ∧ p = E.qi j ∧ w ∈ E.D.Γ.comp (gS P' Q') u ∧ E.D.Γ.adj w (E.qi j) := by
  obtain ⟨hpS, w, hw, hwp⟩ := (PGraph.mem_att _).1 hp
  have hwX := X_comp hB hu hnr hw
  have hwS : w ∉ gS P' Q' := (Finset.mem_sdiff.1 ((PGraph.mem_comp _).1 hw).1).2
  -- 与区域相邻会把 `w` 带进区域
  have hnreg : ∀ σ, E.Split P' σ → σ < E.Q.length - 1 → p ∉ E.Reg P' σ := by
    intro σ hσ hlt hpσ
    have hwσ : w ∈ E.Reg P' σ :=
      E.reg_step P' hpσ (E.D.Γ.adj_symm hwp) (fun hb => hwS (bd_gS hB hb))
    exact comp_no_reg hB hnr hw σ hσ hlt hwσ
  rcases E.IsX_adj hwX hwp with h | h
  · exfalso
    rcases mem_gS.1 hpS with h' | h' | h'
    · exact h.2.1 h'
    · exact h.2.2.2 (E.sel_sub_Lset P' h')
    · rcases built_mem hB h' with ⟨j, hj, rfl⟩ | ⟨σ, hσ, hlt, hσm⟩
      · exact h.2.2.1 (E.qi_mem hj.1)
      · exact hnreg σ hσ hlt hσm
  · obtain ⟨j, hj, rfl⟩ := (E.mem_Q).1 h
    by_cases hs : E.Split P' j
    · exact ⟨j, w, hs, rfl, hw, hwp⟩
    · exfalso
      obtain ⟨σ, hσ, hlt, hmem⟩ := E.Q_mem_some_reg P' hj hs
      exact hnreg σ hσ hlt hmem

/-- 只接 `Q` 的部分不在两个分点之外再接第三个分点。 -/
lemma X_no_three (hB : Built H 0 Q') {u : V} (hu : E.IsX u)
    (hnr : ∀ σ, E.Split P' σ → σ < E.Q.length - 1 → u ∉ E.Reg P' σ) {j1 j2 j3 : ℕ} {w1 w3 : V}
    (h12 : j1 < j2) (h23 : j2 < j3) (hj3 : j3 < E.Q.length) (hs2 : E.Split P' j2)
    (hw1 : w1 ∈ E.D.Γ.comp (gS P' Q') u) (hw3 : w3 ∈ E.D.Γ.comp (gS P' Q') u)
    (a1 : E.D.Γ.adj w1 (E.qi j1)) (a3 : E.D.Γ.adj w3 (E.qi j3)) : False := by
  obtain ⟨-, h2⟩ := hs2
  rcases h2 with h2 | h2 | ⟨w, hw, -⟩
  · omega
  · omega
  · have hr : E.D.Γ.ReachIn {x | E.IsX x} w1 w3 := by
      refine E.D.Γ.reachIn_mono ?_ (E.D.Γ.reachIn_of_mem_comp hw1 hw3)
      intro x hx
      exact X_comp hB hu hnr hx
    exact E.noStraddleX ⟨h12, h23⟩ hj3 (X_comp hB hu hnr hw1) (X_comp hB hu hnr hw3)
      (E.D.Γ.adj_symm a1) (E.D.Γ.adj_symm a3) hr hw

lemma X_att_card (hB : Built H 0 Q') {u : V} (hu : E.IsX u)
    (hnr : ∀ σ, E.Split P' σ → σ < E.Q.length - 1 → u ∉ E.Reg P' σ) :
    (E.D.Γ.att (gS P' Q') u).card ≤ 2 := by
  by_contra hc
  obtain ⟨a, ha, b, hb, c, hc', hab, hac, hbc⟩ :=
    Finset.two_lt_card.1 (show 2 < (E.D.Γ.att (gS P' Q') u).card by omega)
  obtain ⟨ja, wa, hsa, rfl, hwa, aa⟩ := X_att hB hu hnr ha
  obtain ⟨jb, wb, hsb, rfl, hwb, ab⟩ := X_att hB hu hnr hb
  obtain ⟨jc, wc, hsc, rfl, hwc, ac⟩ := X_att hB hu hnr hc'
  have hna : ja ≠ jb := fun h => hab (h ▸ rfl)
  have hnb : ja ≠ jc := fun h => hac (h ▸ rfl)
  have hnc : jb ≠ jc := fun h => hbc (h ▸ rfl)
  have la := hsa.1
  have lb := hsb.1
  have lc := hsc.1
  rcases lt_trichotomy ja jb with h1 | h1 | h1 <;> rcases lt_trichotomy jb jc with h2 | h2 | h2 <;>
    rcases lt_trichotomy ja jc with h3 | h3 | h3
  all_goals first
    | omega
    | exact X_no_three hB hu hnr h1 h2 lc hsb hwa hwc aa ac
    | exact X_no_three hB hu hnr h2 h1 la hsb hwc hwa ac aa
    | exact X_no_three hB hu hnr h3 (show jc < jb by omega) lb hsc hwa hwb aa ab
    | exact X_no_three hB hu hnr (show jb < jc by omega) (show jc < ja by omega) la hsc hwb hwa ab aa
    | exact X_no_three hB hu hnr (show jb < ja by omega) h3 lc hsa hwb hwc ab ac
    | exact X_no_three hB hu hnr (show jc < ja by omega) (show ja < jb by omega) lb hsa hwc hwb ac ab

/-- 区域外的旧图点：全局分支在它的旧遗漏分支中。 -/
lemma L_comp (hB : Built H 0 Q') {u : V} (hu : u ∈ E.Lset) (huS : u ∉ gS P' Q')
    (hnr : ∀ σ, E.Split P' σ → σ < E.Q.length - 1 → u ∉ E.Reg P' σ) {z : V}
    (hz : z ∈ E.D.Γ.comp (gS P' Q') u) : z ∈ E.OComp P' u := by
  have hus : u ∉ P'.sel := fun h => huS (mem_gS.2 (Or.inr (Or.inl h)))
  have hr := ((PGraph.mem_comp _).1 hz).2
  have key : ∀ y, E.D.Γ.ReachIn ↑(E.D.Γ.verts \ gS P' Q') u y → y ∈ E.OComp P' u := by
    intro y hy
    induction hy with
    | refl => exact E.self_mem_OComp P' hu hus
    | @tail b c hab hbc ih =>
      have hcS := (Finset.mem_sdiff.1 hbc.2.2).2
      rcases E.OComp_adj P' ih hbc.1 with h | h | h
      · exact h
      · exact absurd (mem_gS.2 (Or.inr (Or.inl h))) hcS
      · exfalso
        obtain ⟨j, hj, rfl⟩ := (E.mem_Q).1 h
        by_cases hs : E.Split P' j
        · exact hcS (mem_gS.2 (Or.inr (Or.inr (built_split hB hs))))
        · obtain ⟨σ, hσ, hlt, hmem⟩ := E.Q_mem_some_reg P' hj hs
          have hc : E.qi j ∈ E.D.Γ.comp (gS P' Q') u :=
            (PGraph.mem_comp _).2 ⟨hbc.2.2, hab.tail hbc⟩
          exact comp_no_reg hB hnr hc σ hσ hlt hmem
  exact key z hr

lemma L_reg_contra {u y : V} (hy : y ∈ E.OComp P' u) {σ : ℕ} (hyσ : y ∈ E.Reg P' σ)
    (hnr : u ∉ E.Reg P' σ) : False := by
  apply hnr
  have h1 := OComp_reach hy
  have h2 : E.D.Γ.ReachIn {z | ¬ E.Bd P' z} y u := by
    refine E.D.Γ.reachIn_mono ?_ (E.D.Γ.reachIn_symm h1)
    intro x hx
    exact OComp_not_bd hx
  exact E.reg_reach P' hyσ h2

/-- 区域外的旧图点：附着点是锚点或 `Q` 上的点。 -/
lemma L_att (hB : Built H 0 Q') {u : V} (hu : u ∈ E.Lset) (huS : u ∉ gS P' Q')
    (hnr : ∀ σ, E.Split P' σ → σ < E.Q.length - 1 → u ∉ E.Reg P' σ) {p : V}
    (hp : p ∈ E.D.Γ.att (gS P' Q') u) :
    p ∈ E.anchors P' u ∨ ∃ k w, E.AttEdge k w ∧ w ∈ E.OComp P' u ∧ p = E.qi k := by
  have hus : u ∉ P'.sel := fun h => huS (mem_gS.2 (Or.inr (Or.inl h)))
  obtain ⟨hpS, w, hw, hwp⟩ := (PGraph.mem_att _).1 hp
  have hwO := L_comp hB hu huS hnr hw
  rcases E.OComp_adj P' hwO hwp with h | h | h
  · exfalso
    rcases mem_gS.1 hpS with h' | h' | h'
    · exact E.Lset_ne_ω h.1 h'
    · exact h.2.1 h'
    · rcases built_mem hB h' with ⟨j, hj, rfl⟩ | ⟨σ, hσ, hlt, hσm⟩
      · exact E.Lset_not_Q h.1 (E.qi_mem hj.1)
      · exact L_reg_contra h hσm (hnr σ hσ hlt)
  · left
    exact (E.mem_anchors P' hu hus).2 ⟨h, w, hwO, hwp⟩
  · right
    obtain ⟨k, hk, rfl⟩ := (E.mem_Q).1 h
    exact ⟨k, w, ⟨hk, hwO.1, E.D.Γ.adj_symm hwp⟩, hwO, rfl⟩

/-- 区域外的旧遗漏分支若接 `Q`，它的组的接边都在同一点。 -/
lemma L_degenerate {u : V} (hnr : ∀ σ, E.Split P' σ → σ < E.Q.length - 1 → u ∉ E.Reg P' σ)
    {k : ℕ} {y : V} (hk : E.AttEdge k y) (hy : y ∈ E.OComp P' u) {k' : ℕ} {w' : V}
    (hk' : E.AttEdge k' w') (hg : E.SameGroup P' y w') : k' = k := by
  by_contra hne
  have hys : y ∉ P'.sel := hy.2.1
  obtain ⟨σ, hσ, hlt, hgp⟩ : ∃ σ, E.Split P' σ ∧ σ < E.Q.length - 1 ∧ E.GroupPiece P' σ y := by
    rcases lt_or_gt_of_ne hne with h | h
    · obtain ⟨σ, hσ, hlt, hgp⟩ := E.exists_groupPiece P' hk' hk (E.sameGroup_symm P' hg) h
      exact ⟨σ, hσ, hlt, groupPiece_of_sameGroup hgp (E.sameGroup_symm P' hg)⟩
    · exact E.exists_groupPiece P' hk hk' hg h
  have hyσ : y ∈ E.Reg P' σ :=
    seed_mem_reg (Or.inr ⟨hys, ⟨k, hk⟩, hgp⟩) (E.Lset_verts hy.1) (OComp_not_bd hy)
  exact L_reg_contra hy hyσ (hnr σ hσ hlt)

lemma L_att_card (hB : Built H 0 Q') {u : V} (hu : u ∈ E.Lset) (huS : u ∉ gS P' Q')
    (hnr : ∀ σ, E.Split P' σ → σ < E.Q.length - 1 → u ∉ E.Reg P' σ) :
    (E.D.Γ.att (gS P' Q') u).card ≤ (E.anchors P' u).card ∨
    ∃ k y, E.AttEdge k y ∧ y ∈ E.OComp P' u ∧
      (E.D.Γ.att (gS P' Q') u).card ≤ (E.anchors P' u).card + 1 := by
  by_cases hex : ∃ k y, E.AttEdge k y ∧ y ∈ E.OComp P' u
  · obtain ⟨k, y, hk, hy⟩ := hex
    right
    refine ⟨k, y, hk, hy, ?_⟩
    have hsub : E.D.Γ.att (gS P' Q') u ⊆ insert (E.qi k) (E.anchors P' u) := by
      intro p hp
      rcases L_att hB hu huS hnr hp with h | ⟨k', w', hk', hw', rfl⟩
      · exact Finset.mem_insert_of_mem h
      · have := L_degenerate hnr hk hy hk' (OComp_sameGroup hy hw')
        subst this
        exact Finset.mem_insert_self _ _
    exact (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
  · left
    apply Finset.card_le_card
    intro p hp
    rcases L_att hB hu huS hnr hp with h | ⟨k', w', hk', hw', rfl⟩
    · exact h
    · exact absurd ⟨k', w', hk', hw'⟩ hex

end outside


/-! ### 主定理 -/

section mainProof

variable {P'}

lemma gS_eq (Q' : List V) hQ' hω hsel : (newLink P' Q' hQ' hω hsel).S = gS P' Q' := by
  ext x
  rw [mem_newLink_S, mem_gS]

/-- 不在 `Q'` 上的 `Q` 点在某段的区域中。 -/
lemma Q_not_gS_reg {H : E.Hyp P'} {Q' : List V} (hB : Built H 0 Q') {u : V} (hu : u ∈ E.Q)
    (huS : u ∉ gS P' Q') : ∃ σ, E.Split P' σ ∧ σ < E.Q.length - 1 ∧ u ∈ E.Reg P' σ := by
  obtain ⟨j, hj, rfl⟩ := (E.mem_Q).1 hu
  by_cases hs : E.Split P' j
  · exact absurd (mem_gS.2 (Or.inr (Or.inr (built_split hB hs)))) huS
  · exact E.Q_mem_some_reg P' hj hs

/-- 有接边时有第一条接边。 -/
lemma exists_first0 {k : ℕ} {w : V} (h : E.AttEdge k w) : ∃ s1 w1, E.First 0 s1 w1 :=
  E.exists_first ⟨k, w, h, Nat.zero_le _⟩

theorem main (H : E.Hyp P') :
    ∃ L : E.D.Linkage π'.extendLast,
      (∀ i : Fin m, L.path (Fin.castLE (by omega) i) = P'.path i) ∧
      (∀ x ∈ L.path ⟨m, by omega⟩, x ∈ E.Q ∨ x ∉ E.Lset ∨
        (x ∉ P'.sel ∧ ∃ w ∈ E.old.Γ.comp P'.S x, ∃ q ∈ E.Q, E.D.Γ.adj w q)) ∧
      L.IsTutte ∧ L.Ctrl ⟨m, by omega⟩ ∧
      (∀ k0 ∈ H.keep, E.qi k0 ∈ L.path ⟨m, by omega⟩) ∧
      (H.wantS → L.Ctrl ⟨m - 1, by have := E.hm; omega⟩) ∧
      (H.wantE → L.Ctrl ⟨m + 1, by omega⟩) := by
  obtain ⟨Q', hB⟩ := E.build H (E.Q.length - 1 - 0) 0 rfl (E.split_zero P')
  set L := newLink P' Q' (built_path hB) (built_not_ω hB) (fun x hx => built_not_sel hB hx)
    with hL
  have hS : L.S = gS P' Q' := gS_eq _ _ _ _
  have hpm : L.path ⟨m, by omega⟩ = Q' := newPath_m P' Q'
  -- 区域中点的附着点
  have hregatt : ∀ σ, E.Split P' σ → σ < E.Q.length - 1 → ∀ u ∈ E.Reg P' σ,
      u ∉ gS P' Q' → E.D.Γ.att (gS P' Q') u = E.LAtt (E.Reg P' σ) (E.Anc P' σ) Q' u :=
    fun σ hσ hlt u hu huS => reg_att hB hσ hlt hu huS
  -- 区域外：不在任何区域
  have hnreg_cases : ∀ u ∈ E.D.Γ.verts \ gS P' Q',
      (∀ σ, E.Split P' σ → σ < E.Q.length - 1 → u ∉ E.Reg P' σ) →
      (u ∈ E.Lset ∧ u ∉ P'.sel) ∨ E.IsX u := by
    intro u hu hnr
    obtain ⟨hu1, hu2⟩ := Finset.mem_sdiff.1 hu
    rcases E.vert_cases hu1 with h | h | h | h
    · exact absurd (mem_gS.2 (Or.inl h)) hu2
    · obtain ⟨σ, hσ, hlt, hm⟩ := Q_not_gS_reg hB h hu2
      exact absurd hm (hnr σ hσ hlt)
    · exact Or.inl ⟨h, fun h' => hu2 (mem_gS.2 (Or.inr (Or.inl h')))⟩
    · exact Or.inr h
  refine ⟨L, fun i => newPath_lt P' Q' i, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- 新路上的点
    intro x hx
    rw [hpm] at hx
    rcases built_mem hB hx with ⟨j, hj, rfl⟩ | ⟨σ, hσ, hlt, hxσ⟩
    · exact Or.inl (E.qi_mem hj.1)
    · by_cases hL' : x ∈ E.Lset
      · obtain ⟨hxs, -, k, y, hky, hy⟩ := E.reg_L P' hσ hlt hxσ hL'
        refine Or.inr (Or.inr ⟨hxs, y, (E.mem_old_comp P' hL' hxs).2 hy, E.qi k,
          E.qi_mem hky.1, E.D.Γ.adj_symm hky.2.2⟩)
      · exact Or.inr (Or.inl hL')
  · -- Tutte
    show E.D.Γ.IsTutte L.S
    rw [hS]
    intro u hu
    by_cases hr : ∃ σ, E.Split P' σ ∧ σ < E.Q.length - 1 ∧ u ∈ E.Reg P' σ
    · obtain ⟨σ, hσ, hlt, huσ⟩ := hr
      have huS := (Finset.mem_sdiff.1 hu).2
      rw [hregatt σ hσ hlt u huσ huS]
      exact ((built_piece hB hσ hlt).2.1 u huσ (fun h => huS ((reg_gS huσ).2 h))).1
    · push_neg at hr
      have hnr : ∀ σ, E.Split P' σ → σ < E.Q.length - 1 → u ∉ E.Reg P' σ := hr
      rcases hnreg_cases u hu hnr with ⟨hL', hus⟩ | hX
      · rcases L_att_card hB hL' (Finset.mem_sdiff.1 hu).2 hnr with h | ⟨k, y, hky, hy, h⟩
        · exact h.trans (E.anchors_card_le_three P' H.hT hL')
        · have h2 := E.anchors_card_le_two P' H.hC hky
          rw [← E.anchors_eq_of_mem P' hy] at h
          omega
      · exact (X_att_card hB hX hnr).trans (by norm_num)
  · -- 控制第 `m` 段
    show E.D.Γ.Controls L.S (E.D.seg ⟨m, by omega⟩)
    rw [hS]
    rintro u hu ⟨w, hw, hwseg⟩
    have hwQ := (E.mem_seg_m).1 hwseg
    have hwS : w ∉ gS P' Q' := (Finset.mem_sdiff.1 ((PGraph.mem_comp _).1 hw).1).2
    obtain ⟨σ, hσ, hlt, hwσ⟩ := Q_not_gS_reg hB hwQ hwS
    rw [← E.D.Γ.att_eq_of_mem hw]
    have hw' : w ∈ E.D.Γ.comp (gS P' Q') w :=
      E.D.Γ.mem_comp_self ((PGraph.mem_comp _).1 hw).1
    rw [hregatt σ hσ hlt w hwσ hwS]
    have hwQ' : w ∉ Q' := fun h => hwS ((reg_gS hwσ).2 h)
    have hg := ((built_piece hB hσ hlt).2.1 w hwσ hwQ').2
      ⟨w, (reg_comp hB hσ hlt hwσ hwS).1 hw', hwQ⟩
    have heq : (E.LAtt (E.Reg P' σ) (E.Anc P' σ) Q' w).filter (· ∈ Q') =
        E.LAtt (E.Reg P' σ) (E.Anc P' σ) Q' w := by
      apply Finset.filter_true_of_mem
      intro p hp
      have hp' : p ∈ E.D.Γ.att (gS P' Q') w := by rw [hregatt σ hσ hlt w hwσ hwS]; exact hp
      have hns := qcomp_no_sel hB hw' hwQ hp'
      rcases Finset.mem_union.1 (Finset.mem_filter.1 hp).1 with h | h
      · exact List.mem_toFinset.1 h
      · exact absurd (Finset.mem_filter.1 h).1 hns
    rw [heq] at hg
    exact hg
  · -- 保留一点
    intro k0 hk0
    rw [hpm]
    have hk0l := (H.hkeep k0 hk0).1
    by_cases hs : E.Split P' k0
    · exact built_split hB hs
    · obtain ⟨σ, hσ, hlt, hm⟩ := E.Q_mem_some_reg P' hk0l hs
      obtain ⟨j, hj1, hj2, hj3⟩ := E.reg_Q P' hσ hlt hm (E.qi_mem hk0l)
      have := E.qi_inj (by have := (E.nextSplit_spec P' hlt).2.1.1; omega) hk0l hj3
      subst this
      exact (built_piece hB hσ hlt).1 j hk0 hj1 hj2
  · -- 起点侧
    intro hwS
    show E.D.Γ.Controls L.S (E.D.seg ⟨m - 1, by have := E.hm; omega⟩)
    rw [hS]
    rintro u hu ⟨z, hz, hzseg⟩
    have huS := (Finset.mem_sdiff.1 hu).2
    by_cases hr : ∃ σ, E.Split P' σ ∧ σ < E.Q.length - 1 ∧ u ∈ E.Reg P' σ
    · obtain ⟨σ, hσ, hlt, huσ⟩ := hr
      rw [hregatt σ hσ hlt u huσ huS]
      have huQ : u ∉ Q' := fun h => huS ((reg_gS huσ).2 h)
      have hzL := (reg_comp hB hσ hlt huσ huS).1 hz
      by_cases hc : E.Anc P' σ = ∅ ∨ ∃ s1 w1, E.First 0 s1 w1 ∧ E.GroupPiece P' σ w1
      · exact (built_piece hB hσ hlt).2.2.1 hwS hc u huσ huQ ⟨z, hzL, hzseg⟩
      · exfalso
        push_neg at hc
        obtain ⟨⟨p, hp⟩, hng⟩ := hc
        obtain ⟨k, w, hkw, -, -⟩ := E.anc_groupPiece P' hσ hlt hp
        obtain ⟨s1, w1, hf⟩ := exists_first0 hkw
        have hge := E.first_le_of_anc P' hf hσ hlt ⟨p, hp⟩
        obtain ⟨z0, hz0, hr0⟩ := E.reg_late P' hf hσ hlt hge (hng s1 w1 hf) hzL.1
        exact E.startSide P' hf ((H.hS hwS).2 s1 w1 hf) hzseg hz0 hr0
    · push_neg at hr
      have hnr : ∀ σ, E.Split P' σ → σ < E.Q.length - 1 → u ∉ E.Reg P' σ := hr
      rcases hnreg_cases u hu hnr with ⟨hL', hus⟩ | hX
      · have hzO := L_comp hB hL' huS hnr hz
        rcases L_att_card hB hL' huS hnr with h | ⟨k, y, hky, hy, h⟩
        · -- 不接 `Q` 的旧遗漏分支：用旧接线的控制
          refine h.trans ?_
          have hzs : z ∉ P'.sel := hzO.2.1
          have hzold := E.mem_old_seg_of_seg hzO.1 hzseg
          have hctl := H.hC z (by
            rw [E.old_verts]
            exact Finset.mem_sdiff.2 ⟨Finset.mem_insert_of_mem hzO.1,
              by rw [E.S_eq P', Finset.mem_insert]; push_neg; exact ⟨E.Lset_ne_ω hzO.1, hzs⟩⟩)
            ⟨z, E.old.Γ.mem_comp_self (by
              rw [E.old_verts]
              exact Finset.mem_sdiff.2 ⟨Finset.mem_insert_of_mem hzO.1,
                by rw [E.S_eq P', Finset.mem_insert]; push_neg; exact ⟨E.Lset_ne_ω hzO.1, hzs⟩⟩),
              hzold⟩
          have ha : E.anchors P' z = E.old.Γ.att P'.S z := by
            simp only [anchors, if_neg hzs]
          rw [← E.anchors_eq_of_mem P' hzO, ha]
          exact hctl
        · obtain ⟨s1, w1, hf⟩ := exists_first0 hky
          by_cases hg : E.SameGroup P' w1 y
          · have h1 : ¬ 2 ≤ (E.anchors P' w1).card := fun h2 =>
              (H.hS hwS).2 s1 w1 hf ((E.twoAnchor_iff P' hf.1.2.1).2 h2)
            rw [← E.anchors_eq_of_mem P' hy, ← E.sameGroup_anchors P' hg] at h
            omega
          · exfalso
            refine E.startSide P' hf ((H.hS hwS).2 s1 w1 hf) hzseg (z := y)
              (Or.inr ⟨k, hky, hy.2.1, hg⟩) ?_
            have h1 : E.D.Γ.ReachIn {x | x ∈ E.OComp P' u} y z :=
              (E.D.Γ.reachIn_symm (OComp_reach hy)).trans (OComp_reach hzO)
            refine E.D.Γ.reachIn_mono ?_ h1
            intro x hx
            refine ⟨fun j _ h => E.Lset_not_Q hx.1 (h ▸ E.qi_mem ?_), hx.2.1, E.Lset_ne_ω hx.1,
              fun h => hg (E.sameGroup_trans P' h (OComp_sameGroup hx hy))⟩
            by_contra hj
            have : E.qi j = E.D.ω := by
              unfold ExtData.qi; exact List.getD_eq_default _ _ (by omega)
            exact E.Lset_ne_ω hx.1 (h.trans this)
      · exact X_att_card hB hX hnr
  · -- 终点侧
    intro hwE
    show E.D.Γ.Controls L.S (E.D.seg ⟨m + 1, by omega⟩)
    rw [hS]
    rintro u hu ⟨z, hz, hzseg⟩
    have huS := (Finset.mem_sdiff.1 hu).2
    by_cases hr : ∃ σ, E.Split P' σ ∧ σ < E.Q.length - 1 ∧ u ∈ E.Reg P' σ
    · obtain ⟨σ, hσ, hlt, huσ⟩ := hr
      rw [hregatt σ hσ hlt u huσ huS]
      have huQ : u ∉ Q' := fun h => huS ((reg_gS huσ).2 h)
      have hzL := (reg_comp hB hσ hlt huσ huS).1 hz
      by_cases hc : E.Anc P' σ = ∅ ∨ ∃ t1 w1, E.Last t1 w1 ∧ E.GroupPiece P' σ w1
      · exact (built_piece hB hσ hlt).2.2.2 hwE hc u huσ huQ ⟨z, hzL, hzseg⟩
      · exfalso
        push_neg at hc
        obtain ⟨⟨p, hp⟩, hng⟩ := hc
        obtain ⟨k, w, hkw, -, -⟩ := E.anc_groupPiece P' hσ hlt hp
        obtain ⟨t1, w1, hl⟩ := E.exists_last ⟨k, w, hkw⟩
        have hle := E.le_last_of_anc P' hl hσ hlt ⟨p, hp⟩
        obtain ⟨z0, hz0, hr0⟩ := E.reg_early P' hl hσ hlt hle (hng t1 w1 hl) hzL.1
        exact E.endSide P' hl ((H.hE hwE).2 t1 w1 hl) hzseg hz0 hr0
    · push_neg at hr
      have hnr : ∀ σ, E.Split P' σ → σ < E.Q.length - 1 → u ∉ E.Reg P' σ := hr
      rcases hnreg_cases u hu hnr with ⟨hL', hus⟩ | hX
      · have hzO := L_comp hB hL' huS hnr hz
        rcases L_att_card hB hL' huS hnr with h | ⟨k, y, hky, hy, h⟩
        · refine h.trans ?_
          have hzs : z ∉ P'.sel := hzO.2.1
          have hzold := E.mem_old_seg_of_seg' hzO.1 hzseg
          have hctl := H.hC z (by
            rw [E.old_verts]
            exact Finset.mem_sdiff.2 ⟨Finset.mem_insert_of_mem hzO.1,
              by rw [E.S_eq P', Finset.mem_insert]; push_neg; exact ⟨E.Lset_ne_ω hzO.1, hzs⟩⟩)
            ⟨z, E.old.Γ.mem_comp_self (by
              rw [E.old_verts]
              exact Finset.mem_sdiff.2 ⟨Finset.mem_insert_of_mem hzO.1,
                by rw [E.S_eq P', Finset.mem_insert]; push_neg; exact ⟨E.Lset_ne_ω hzO.1, hzs⟩⟩),
              hzold⟩
          have ha : E.anchors P' z = E.old.Γ.att P'.S z := by
            simp only [anchors, if_neg hzs]
          rw [← E.anchors_eq_of_mem P' hzO, ha]
          exact hctl
        · obtain ⟨t1, w1, hl⟩ := E.exists_last ⟨k, y, hky⟩
          by_cases hg : E.SameGroup P' w1 y
          · have h1 : ¬ 2 ≤ (E.anchors P' w1).card := fun h2 =>
              (H.hE hwE).2 t1 w1 hl ((E.twoAnchor_iff P' hl.1.2.1).2 h2)
            rw [← E.anchors_eq_of_mem P' hy, ← E.sameGroup_anchors P' hg] at h
            omega
          · exfalso
            refine E.endSide P' hl ((H.hE hwE).2 t1 w1 hl) hzseg (z := y)
              (Or.inr ⟨k, hky, hy.2.1, hg⟩) ?_
            have h1 : E.D.Γ.ReachIn {x | x ∈ E.OComp P' u} y z :=
              (E.D.Γ.reachIn_symm (OComp_reach hy)).trans (OComp_reach hzO)
            refine E.D.Γ.reachIn_mono ?_ h1
            intro x hx
            refine ⟨fun j _ hj h => E.Lset_not_Q hx.1 (h ▸ E.qi_mem hj), hx.2.1, E.Lset_ne_ω hx.1,
              fun h => hg (E.sameGroup_trans P' h (OComp_sameGroup hx hy))⟩
      · exact X_att_card hB hX hnr

end mainProof

end ExtData

end GNW
