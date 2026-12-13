module

public import GNW.TorusSixDiscDefs
public import GNW.TorusCylSpans
public import GNW.Statement

@[expose] public section

/-!
# 第 6 节：引理 1、2.5 与粘回

`M = ρ.toCMap`，盘 `CD.K`，投影 `p = CD.spnProj`（盘顶点 ↦ 半边的起点）。

* 被切开的原顶点 `v` 在 `Q` 上（`hQsplit`），`Q` 在 `v` 处恰有一条出边 `d` 与一条入边 `e`，`d` 与 `α e` 在不同的
  份里（`hcross`）。于是 `d` 那份的符号是 `1`（`six_qSign_out`），`α e` 那份是 `-1`（`six_qSign_in`），其余份是 `0`
  （`six_qSign_ne_zero`）；由 `hfix`，`v` 恰有两个非不动的副本端点。
* 引理 1（`Disc.lemma1`）给出同配对的 Tutte 接线 `F'`；2.5（`Disc.spans_of_fourConn_nonplanar`）给出覆盖全盘：
  三个投影互异的选中点取某个 `v` 的两个非不动副本处 `F'` 的两条边（简单图中两边的另一端不同）。
* 粘回（`Disc.isHamiltonian_of_glue`）：端点连通沿 `Q` 走，从每个被切开顶点的出边那份经 `hP` 配到下一个被切开
  顶点，同一原顶点的各份由投影相同相连；`Q` 是单个圈，经过全部被切开的顶点。
-/

open Equiv Function Fin.NatCast

set_option linter.unusedSectionVars false

namespace GNW.CMap

variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D} {n : ℕ} {S : M.VFCurve n}

namespace CylDisc

variable {CA : CylArc S} (CD : CylDisc CA)

/-- 符号非零的端点那份里有 `Q` 的出边或入边（反向）。 -/
lemma six_qSign_ne_zero {Q : Finset D} {j : Fin (CD.m' + 1)} (h : CD.qSign Q j ≠ 0) :
    (∃ d ∈ Q, CA.disc.vert d = CA.disc.vert (CD.c (-j))) ∨
      ∃ e ∈ Q, CA.disc.vert (M.α e) = CA.disc.vert (CD.c (-j)) := by
  classical
  by_cases h1 : ∃ d ∈ Q, CA.disc.vert d = CA.disc.vert (CD.c (-j))
  · exact Or.inl h1
  by_cases h2 : ∃ e ∈ Q, CA.disc.vert (M.α e) = CA.disc.vert (CD.c (-j))
  · exact Or.inr h2
  exfalso
  apply h
  unfold qSign
  rw [if_neg h1, if_neg h2]
  norm_num

/-- `Q` 在被切开顶点处的出边 `d` 那份，符号为 `1`。 -/
lemma six_qSign_out {Q : Finset D} (hQ : M.IsFamily Q) {d e : D} (hd : d ∈ Q) (he : e ∈ Q)
    (hde : M.head e = M.vert d) (hne : CA.disc.vert d ≠ CA.disc.vert (M.α e))
    {j : Fin (CD.m' + 1)} (hj : CA.disc.vert d = CA.disc.vert (CD.c (-j))) : CD.qSign Q j = 1 := by
  classical
  have h2 : ¬ ∃ e' ∈ Q, CA.disc.vert (M.α e') = CA.disc.vert (CD.c (-j)) := by
    rintro ⟨e', he', h⟩
    have hv : M.vert (M.α e') = M.vert d := CA.vert_eq_of_disc_vert_eq (h.trans hj.symm)
    have hee : e' = e := hQ.in_unique he' he (hv.trans hde.symm)
    rw [hee] at h
    exact hne (hj.trans h.symm)
  unfold qSign
  rw [if_pos ⟨d, hd, hj⟩, if_neg h2]
  norm_num

/-- `Q` 在被切开顶点处的入边 `e` 反向那份，符号为 `-1`。 -/
lemma six_qSign_in {Q : Finset D} (hQ : M.IsFamily Q) {d e : D} (hd : d ∈ Q) (he : e ∈ Q)
    (hde : M.head e = M.vert d) (hne : CA.disc.vert d ≠ CA.disc.vert (M.α e))
    {j : Fin (CD.m' + 1)} (hj : CA.disc.vert (M.α e) = CA.disc.vert (CD.c (-j))) :
    CD.qSign Q j = -1 := by
  classical
  have h1 : ¬ ∃ d' ∈ Q, CA.disc.vert d' = CA.disc.vert (CD.c (-j)) := by
    rintro ⟨d', hd', h⟩
    have hv : M.vert d' = M.vert (M.α e) := CA.vert_eq_of_disc_vert_eq (h.trans hj.symm)
    have hdd : d' = d := hQ.out_unique hd' hd (hv.trans hde)
    rw [hdd] at h
    exact hne (h.trans hj.symm)
  unfold qSign
  rw [if_neg h1, if_pos ⟨e, he, hj⟩]
  norm_num

open SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- **引理 1、2.5 与粘回**：`Q` 的半边是盘中配对 `P` 的接线（不动点恰是 `qSign = 0` 的端点，从出边那端沿 `Q`
走到下一个被切开的顶点就是配对的那端），`P` 不交叉、至多三个叶；`Q` 是经过 `S` 全部顶点的单个圈，在每个被切开的
顶点处出边与入边落在不同份里。则 `G` 有 Hamilton 圈。 -/
theorem six_hamiltonian_of_disc (h4 : G.IsKVertexConnected 4) (hnp : ¬ G.IsPlanar)
    (ρ : G.RotationSystem) {n : ℕ} {S : ρ.toCMap.VFCurve n} (hS : S.IsSimple)
    (hZ : S.cut.IsSphere) {CA : CylArc S} (CD : CylDisc CA) {Q : Finset G.Dart}
    (hQ : ρ.toCMap.IsFamily Q) (hQ1 : ρ.toCMap.famCycles Q = {Q})
    (hQS : ∀ i, ∃ d ∈ Q, ρ.toCMap.vert d = S.vertex i)
    (hQsplit : ∀ d, CA.Split d → ∃ q ∈ Q, ρ.toCMap.vert q = ρ.toCMap.vert d)
    (hcross : ∀ d ∈ Q, ∀ e ∈ Q, ρ.toCMap.head e = ρ.toCMap.vert d → CA.Split d →
      CA.disc.vert d ≠ CA.disc.vert (ρ.toCMap.α e))
    {P : Pairing (CD.m' + 1)}
    (hlink : (CD.K ρ.toCMap_isSimple hZ).IsLinkage P ((Q ∪ Q.image ρ.toCMap.α).image Sum.inl))
    (hfix : ∀ j, P.π j = j ↔ CD.qSign Q j = 0)
    (hP : ∀ j, CD.qSign Q j = 1 → ∃ d ∈ Q, CA.disc.vert d = CA.disc.vert (CD.c (-j)) ∧
        ∃ ℓ : ℕ, (∀ i < ℓ, ¬ CA.Split (ρ.toCMap.α ((ρ.toCMap.famNext Q)^[i] d))) ∧
          CA.Split (ρ.toCMap.α ((ρ.toCMap.famNext Q)^[ℓ] d)) ∧
          CA.disc.vert (ρ.toCMap.α ((ρ.toCMap.famNext Q)^[ℓ] d)) = CA.disc.vert (CD.c (-(P.π j))))
    (hnc : P.NonCrossing) (hl : P.leaves.card ≤ 3) : G.IsHamiltonian := by
  classical
  have hc : Injective CD.c := CD.spn_hc
  have hω : (CD.K ρ.toCMap_isSimple hZ).ω = CA.disc.apexVertex CD.m' CD.c := rfl
  have ht : ∀ j : Fin (CD.m' + 1), (CD.K ρ.toCMap_isSimple hZ).t j =
      CA.disc.apexIncl CD.c (CA.disc.vert (CD.c (-j))) := fun j =>
    CA.disc.apexDisc_t (CA.disc_isSimple ρ.toCMap_isSimple) (CA.disc_isSphere hZ) CD.hcv CD.hB
      CD.hseg j
  have hvl : ∀ d : G.Dart, (CA.disc.addApex CD.m' CD.c).vert (Sum.inl d) =
      CA.disc.apexIncl CD.c (CA.disc.vert d) := fun d => CA.disc.addApex_vert_inl hc d
  have hhl : ∀ d : G.Dart, (CA.disc.addApex CD.m' CD.c).head (Sum.inl d) =
      CA.disc.apexIncl CD.c (CA.disc.head d) := fun d => CA.disc.addApex_head_inl hc d
  have hneω : ∀ u, CA.disc.apexIncl CD.c u ≠ (CD.K ρ.toCMap_isSimple hZ).ω := fun u => by
    rw [hω]; exact CA.disc.apexIncl_ne_apexVertex hc u
  -- 不是中心点的盘点都是某个 `inl e` 的尾
  have hinl : ∀ w, w ≠ (CD.K ρ.toCMap_isSimple hZ).ω →
      ∃ e : G.Dart, w = (CA.disc.addApex CD.m' CD.c).vert (Sum.inl e) := by
    intro w hw
    rcases CA.disc.eq_apexVertex_or_apexIncl hc w with h | ⟨u, rfl⟩
    · exact absurd (h.trans hω.symm) hw
    · obtain ⟨e, rfl⟩ := CA.disc.vert_surjective u
      exact ⟨e, (hvl e).symm⟩
  have hdisc : ∀ e : G.Dart, (CD.K ρ.toCMap_isSimple hZ).IsDiscDart (Sum.inl e) := fun e => by
    show _ ∧ _
    exact ⟨by rw [hvl]; exact hneω _, by rw [hhl]; exact hneω _⟩
  -- 盘内半边都是 `inl`
  have hdd : ∀ x, (CD.K ρ.toCMap_isSimple hZ).IsDiscDart x → ∃ e : G.Dart, x = Sum.inl e := by
    rintro (d | ⟨i, _ | _⟩) ⟨h1, h2⟩
    · exact ⟨d, rfl⟩
    · exact absurd (CA.disc.addApex_head_inr_false i) h2
    · exact absurd (CA.disc.addApex_vert_inr_true i) h1
  -- 端点的投影
  have hpt : ∀ j : Fin (CD.m' + 1),
      CD.spnProj ((CD.K ρ.toCMap_isSimple hZ).t j) = (CD.c (-j)).fst := by
    intro j
    rw [ht j, ← hvl]
    exact CD.spnProj_vert_inl _
  have hpv : ∀ i j : Fin (CD.m' + 1), CD.spnProj ((CD.K ρ.toCMap_isSimple hZ).t i) =
      CD.spnProj ((CD.K ρ.toCMap_isSimple hZ).t j) ↔
      ρ.toCMap.vert (CD.c (-i)) = ρ.toCMap.vert (CD.c (-j)) := by
    intro i j
    rw [hpt, hpt, ρ.vert_eq_vert_iff]
  -- 盘内半边投影成图的边
  have hedge : ∀ d, (CD.K ρ.toCMap_isSimple hZ).IsDiscDart d →
      G.Adj (CD.spnProj ((CA.disc.addApex CD.m' CD.c).vert d))
        (CD.spnProj ((CA.disc.addApex CD.m' CD.c).head d)) := by
    intro d hd
    obtain ⟨e, rfl⟩ := hdd d hd
    rw [CD.spnProj_vert_inl, CD.spnProj_head_inl]
    exact e.adj
  -- 被切开的 `Q` 半边处的入边
  have hin : ∀ x ∈ Q, CA.Split x → ∃ e ∈ Q, ρ.toCMap.head e = ρ.toCMap.vert x ∧
      CA.disc.vert x ≠ CA.disc.vert (ρ.toCMap.α e) := by
    intro x hx hsx
    obtain ⟨e, he, hde⟩ := (hQ.exists_head_iff (ρ.toCMap.vert x)).2 ⟨x, hx, rfl⟩
    exact ⟨e, he, hde, hcross x hx e he hde hsx⟩
  -- 端点所在的原顶点恰有两个非不动的副本端点：`Q` 出边那份与入边反向那份
  have hdeg : ∀ i : Fin (CD.m' + 1), (Finset.univ.filter fun j : Fin (CD.m' + 1) =>
      CD.spnProj ((CD.K ρ.toCMap_isSimple hZ).t j) =
        CD.spnProj ((CD.K ρ.toCMap_isSimple hZ).t i) ∧ P.π j ≠ j).card = 2 := by
    intro i
    obtain ⟨d, hd, hdx⟩ := hQsplit _ (CD.term_split (-i))
    have hsd : CA.Split d := (CA.split_iff_of_vert_eq hdx).2 (CD.term_split (-i))
    obtain ⟨e, he, hde, hne⟩ := hin d hd hsd
    have hse : CA.Split (ρ.toCMap.α e) :=
      (CA.split_iff_of_vert_eq (d := ρ.toCMap.α e) (d' := d) hde).2 hsd
    obtain ⟨jd, hjd⟩ := CD.split d hsd
    obtain ⟨je, hje⟩ := CD.split _ hse
    have hqd : CD.qSign Q jd = 1 := CD.six_qSign_out hQ hd he hde hne hjd
    have hqe : CD.qSign Q je = -1 := CD.six_qSign_in hQ hd he hde hne hje
    have hvd : ρ.toCMap.vert (CD.c (-jd)) = ρ.toCMap.vert (CD.c (-i)) :=
      (CA.vert_eq_of_disc_vert_eq hjd.symm).trans hdx
    have hve0 : ρ.toCMap.vert (CD.c (-je)) = ρ.toCMap.vert (ρ.toCMap.α e) :=
      CA.vert_eq_of_disc_vert_eq hje.symm
    have hve : ρ.toCMap.vert (CD.c (-je)) = ρ.toCMap.vert (CD.c (-i)) :=
      (hve0.trans hde).trans hdx
    have hne' : jd ≠ je := by
      rintro rfl
      exact hne (hjd.trans hje.symm)
    rw [Finset.card_eq_two]
    refine ⟨jd, je, hne', Finset.ext fun j => ⟨fun hj => ?_, fun hj => ?_⟩⟩
    · obtain ⟨-, hp, hπ⟩ := Finset.mem_filter.1 hj
      have hv : ρ.toCMap.vert (CD.c (-j)) = ρ.toCMap.vert d := ((hpv j i).1 hp).trans hdx.symm
      have hq : CD.qSign Q j ≠ 0 := fun h0 => hπ ((hfix j).2 h0)
      rcases CD.six_qSign_ne_zero hq with ⟨d', hd', h⟩ | ⟨e', he', h⟩
      · have hdd' : d' = d := hQ.out_unique hd' hd ((CA.vert_eq_of_disc_vert_eq h).trans hv)
        rw [hdd'] at h
        have : j = jd := neg_injective (CD.hcv (h.symm.trans hjd))
        rw [this]
        exact Finset.mem_insert_self _ _
      · have hv0 : ρ.toCMap.vert (ρ.toCMap.α e') = ρ.toCMap.vert d :=
          (CA.vert_eq_of_disc_vert_eq h).trans hv
        have hee : e' = e := hQ.in_unique he' he (hv0.trans hde.symm)
        rw [hee] at h
        have : j = je := neg_injective (CD.hcv (h.symm.trans hje))
        rw [this]
        exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    · refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
      rcases Finset.mem_insert.1 hj with hj | hj
      · rw [hj]
        refine ⟨(hpv _ _).2 hvd, fun h => ?_⟩
        rw [(hfix _).1 h] at hqd
        norm_num at hqd
      · rw [Finset.mem_singleton.1 hj]
        refine ⟨(hpv _ _).2 hve, fun h => ?_⟩
        rw [(hfix _).1 h] at hqe
        norm_num at hqe
  -- 引理 1：同配对的 Tutte 接线
  obtain ⟨F', hF', hT'⟩ := (CD.K ρ.toCMap_isSimple hZ).lemma1 P hnc hl _ hlink
  -- 2.5：覆盖全盘
  have hspan : (CD.K ρ.toCMap_isSimple hZ).Spans F' := by
    refine Disc.spans_of_fourConn_nonplanar (CD.K ρ.toCMap_isSimple hZ) G h4 hnp P F' hF' hT'
      CD.spnProj hedge ?_ ?_
    · -- 未选的盘点：没被切开的原顶点，唯一的一份
      intro v hv hsel
      obtain ⟨d, rfl⟩ := hinl v hv
      have hns : ¬ CA.Split d := by
        intro hd
        obtain ⟨j, hj⟩ := CD.split d hd
        exact hsel (Or.inr ⟨j, by rw [ht j, hvl, hj]⟩)
      refine ⟨fun w hw hp => ?_, fun u hu => ?_⟩
      · obtain ⟨e, rfl⟩ := hinl w hw
        rw [CD.spnProj_vert_inl, CD.spnProj_vert_inl] at hp
        have h1 : ρ.toCMap.vert d = ρ.toCMap.vert e := (ρ.vert_eq_vert_iff d e).2 hp.symm
        rw [hvl, hvl, CA.disc_vert_eq_of_not_split hns h1]
      · rw [CD.spnProj_vert_inl] at hu
        let e : G.Dart := ⟨(d.fst, u), hu⟩
        have h1 : ρ.toCMap.vert d = ρ.toCMap.vert e := (ρ.vert_eq_vert_iff d e).2 rfl
        refine ⟨Sum.inl e, ?_, hdisc e, CD.spnProj_head_inl e⟩
        rw [hvl, hvl, CA.disc_vert_eq_of_not_split hns h1]
    · -- 三个投影互异的选中点：某个原顶点的两个非不动副本处接线的两条边
      obtain ⟨j1, j2, hj12, hj⟩ := Finset.card_eq_two.1 (hdeg (0 : Fin (CD.m' + 1)))
      have hm1 : j1 ∈ (Finset.univ.filter fun j : Fin (CD.m' + 1) =>
          CD.spnProj ((CD.K ρ.toCMap_isSimple hZ).t j) =
            CD.spnProj ((CD.K ρ.toCMap_isSimple hZ).t (0 : Fin (CD.m' + 1))) ∧ P.π j ≠ j) := by
        rw [hj]; exact Finset.mem_insert_self _ _
      have hm2 : j2 ∈ (Finset.univ.filter fun j : Fin (CD.m' + 1) =>
          CD.spnProj ((CD.K ρ.toCMap_isSimple hZ).t j) =
            CD.spnProj ((CD.K ρ.toCMap_isSimple hZ).t (0 : Fin (CD.m' + 1))) ∧ P.π j ≠ j) := by
        rw [hj]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      obtain ⟨-, hp1, hπ1⟩ := Finset.mem_filter.1 hm1
      obtain ⟨-, hp2, hπ2⟩ := Finset.mem_filter.1 hm2
      -- 度为一的端点处有一条接线边 `inl e`
      have hdegF : ∀ i, P.π i ≠ i → ∃ e : G.Dart, Sum.inl e ∈ F' ∧
          CA.disc.vert e = CA.disc.vert (CD.c (-i)) := by
        intro i hi
        have h1 : (CA.disc.addApex CD.m' CD.c).degIn F' ((CD.K ρ.toCMap_isSimple hZ).t i) = 1 := by
          have h0 := hF'.deg_t i
          split_ifs at h0 with h
          · exact absurd h hi
          · exact h0
        have h2 : 0 < (CA.disc.addApex CD.m' CD.c).degIn F' ((CD.K ρ.toCMap_isSimple hZ).t i) := by
          rw [h1]; exact one_pos
        unfold CMap.degIn at h2
        obtain ⟨x, hx⟩ := Finset.card_pos.1 h2
        rw [Finset.mem_filter] at hx
        obtain ⟨hxF, hxv⟩ := hx
        rcases x with e | ⟨k, _ | _⟩
        · refine ⟨e, hxF, ?_⟩
          rw [ht i, hvl] at hxv
          exact CA.disc.apexIncl_injective hc hxv
        · exact absurd (CA.disc.addApex_head_inr_false k) (hF'.avoid _ (hF'.α_mem _ hxF))
        · exact absurd (CA.disc.addApex_vert_inr_true k) (hF'.avoid _ hxF)
      obtain ⟨e1, he1F, he1⟩ := hdegF j1 hπ1
      obtain ⟨e2, he2F, he2⟩ := hdegF j2 hπ2
      have hv12 : ρ.toCMap.vert (CD.c (-j1)) = ρ.toCMap.vert (CD.c (-j2)) :=
        ((hpv j1 _).1 hp1).trans ((hpv j2 _).1 hp2).symm
      have hfst : e1.fst = e2.fst := (ρ.vert_eq_vert_iff e1 e2).1
        ((CA.vert_eq_of_disc_vert_eq he1).trans (hv12.trans (CA.vert_eq_of_disc_vert_eq he2).symm))
      have hne : e1 ≠ e2 := by
        rintro rfl
        exact hj12 (neg_injective (CD.hcv (he1.symm.trans he2)))
      have hsnd : e1.snd ≠ e2.snd := fun h => hne (SimpleGraph.Dart.ext _ _ (Prod.ext hfst h))
      have hselh : ∀ e : G.Dart, Sum.inl e ∈ F' →
          (CD.K ρ.toCMap_isSimple hZ).Sel F' ((CA.disc.addApex CD.m' CD.c).head (Sum.inl e)) := by
        intro e he
        refine Or.inl ?_
        unfold CMap.degIn
        rw [← Nat.pos_iff_ne_zero, Finset.card_pos]
        exact ⟨_, Finset.mem_filter.2 ⟨hF'.α_mem _ he, rfl⟩⟩
      refine ⟨(CA.disc.addApex CD.m' CD.c).vert (Sum.inl e1),
        (CA.disc.addApex CD.m' CD.c).head (Sum.inl e1),
        (CA.disc.addApex CD.m' CD.c).head (Sum.inl e2), (hdisc e1).1, (hdisc e1).2, (hdisc e2).2,
        Or.inr ⟨j1, by rw [ht j1, hvl, he1]⟩, hselh e1 he1F, hselh e2 he2F, ?_, ?_, ?_⟩
      · rw [CD.spnProj_vert_inl, CD.spnProj_head_inl]
        exact e1.adj.ne
      · rw [CD.spnProj_head_inl, CD.spnProj_head_inl]
        exact hsnd
      · rw [CD.spnProj_vert_inl, CD.spnProj_head_inl, hfst]
        exact e2.adj.ne
  -- 端点在配对与同一原顶点下连通：沿 `Q` 走
  have hconn' : ∀ a b : Fin (CD.m' + 1), Relation.ReflTransGen
      (fun a b => P.π a = b ∨ ρ.toCMap.vert (CD.c (-a)) = ρ.toCMap.vert (CD.c (-b))) a b := by
    set R : Fin (CD.m' + 1) → Fin (CD.m' + 1) → Prop :=
      fun a b => P.π a = b ∨ ρ.toCMap.vert (CD.c (-a)) = ρ.toCMap.vert (CD.c (-b)) with hR
    have hRs : ∀ a b, R a b → R b a := by
      rintro a b (h | h)
      · left; rw [← h, P.invol]
      · right; exact h.symm
    have hsym : ∀ a b, Relation.ReflTransGen R a b → Relation.ReflTransGen R b a := by
      intro a b h
      induction h with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ hst ih => exact Relation.ReflTransGen.head (hRs _ _ hst) ih
    obtain ⟨d0, hd0Q, hd0v⟩ := hQS 0
    have hs0 : CA.Split d0 := Or.inl ⟨0, hd0v⟩
    obtain ⟨a0, ha0⟩ := CD.split d0 hs0
    -- 一个原顶点的全部副本端点都连到 `a0`
    have hgood : ∀ (x : G.Dart) (j : Fin (CD.m' + 1)),
        ρ.toCMap.vert (CD.c (-j)) = ρ.toCMap.vert x → Relation.ReflTransGen R j a0 →
        ∀ j', ρ.toCMap.vert (CD.c (-j')) = ρ.toCMap.vert x → Relation.ReflTransGen R j' a0 := by
      intro x j hj hr j' hj'
      exact Relation.ReflTransGen.head (Or.inr (hj'.trans hj.symm)) hr
    have hg0 : ∀ j', ρ.toCMap.vert (CD.c (-j')) = ρ.toCMap.vert d0 →
        Relation.ReflTransGen R j' a0 :=
      hgood d0 a0 (CA.vert_eq_of_disc_vert_eq ha0.symm) Relation.ReflTransGen.refl
    -- 从一个被切开的 `Q` 半边走到下一个
    have hstep : ∀ x ∈ Q, CA.Split x → ∃ ℓ : ℕ,
        (∀ i < ℓ, ¬ CA.Split ((ρ.toCMap.famNext Q)^[i + 1] x)) ∧
        CA.Split ((ρ.toCMap.famNext Q)^[ℓ + 1] x) ∧
        ((∀ j', ρ.toCMap.vert (CD.c (-j')) = ρ.toCMap.vert x → Relation.ReflTransGen R j' a0) →
          ∀ j', ρ.toCMap.vert (CD.c (-j')) = ρ.toCMap.vert ((ρ.toCMap.famNext Q)^[ℓ + 1] x) →
            Relation.ReflTransGen R j' a0) := by
      intro x hx hsx
      obtain ⟨e, he, hde, hne⟩ := hin x hx hsx
      obtain ⟨j, hj⟩ := CD.split x hsx
      have hq : CD.qSign Q j = 1 := CD.six_qSign_out hQ hx he hde hne hj
      obtain ⟨d', hd', hd'j, ℓ, h1, h2, h3⟩ := hP j hq
      have hd'x : d' = x :=
        hQ.out_unique hd' hx (CA.vert_eq_of_disc_vert_eq (hd'j.trans hj.symm))
      rw [hd'x] at h1 h2 h3
      have hit : ∀ i, ρ.toCMap.vert ((ρ.toCMap.famNext Q)^[i + 1] x) =
          ρ.toCMap.vert (ρ.toCMap.α ((ρ.toCMap.famNext Q)^[i] x)) := by
        intro i
        rw [Function.iterate_succ_apply']
        exact hQ.vert_famNext (hQ.famNext_iterate_mem hx i)
      refine ⟨ℓ, fun i hi => ?_, ?_, fun hg => ?_⟩
      · rw [CA.split_iff_of_vert_eq (hit i)]; exact h1 i hi
      · rw [CA.split_iff_of_vert_eq (hit ℓ)]; exact h2
      · refine hgood _ (P.π j) ?_ ?_
        · exact (CA.vert_eq_of_disc_vert_eq h3.symm).trans (hit ℓ).symm
        · exact Relation.ReflTransGen.head (Or.inl (P.invol j))
            (hg j (CA.vert_eq_of_disc_vert_eq hj.symm))
    -- 到第 `k` 步为止最后一个被切开的位置连到 `a0`
    have hT : ∀ k : ℕ, ∃ k' ≤ k, CA.Split ((ρ.toCMap.famNext Q)^[k'] d0) ∧
        (∀ j', ρ.toCMap.vert (CD.c (-j')) = ρ.toCMap.vert ((ρ.toCMap.famNext Q)^[k'] d0) →
          Relation.ReflTransGen R j' a0) ∧
        ∀ i, k' < i → i ≤ k → ¬ CA.Split ((ρ.toCMap.famNext Q)^[i] d0) := by
      intro k
      induction k with
      | zero => exact ⟨0, le_rfl, hs0, hg0, fun i h1 h2 => absurd h2 (by omega)⟩
      | succ k ih =>
        obtain ⟨k', hk', hs', hg', hns⟩ := ih
        by_cases hsk : CA.Split ((ρ.toCMap.famNext Q)^[k + 1] d0)
        · obtain ⟨ℓ, h1, h2, h3⟩ := hstep _ (hQ.famNext_iterate_mem hd0Q k') hs'
          have hadd : ∀ i, (ρ.toCMap.famNext Q)^[i] ((ρ.toCMap.famNext Q)^[k'] d0) =
              (ρ.toCMap.famNext Q)^[i + k'] d0 := fun i =>
            (Function.iterate_add_apply (ρ.toCMap.famNext Q) i k' d0).symm
          have hℓ : ℓ + 1 + k' = k + 1 := by
            rcases lt_trichotomy (ℓ + 1 + k') (k + 1) with h | h | h
            · exfalso
              have := hns (ℓ + 1 + k') (by omega) (by omega)
              rw [← hadd] at this
              exact this h2
            · exact h
            · exfalso
              have := h1 (k - k') (by omega)
              rw [hadd, show k - k' + 1 + k' = k + 1 by omega] at this
              exact this hsk
          refine ⟨k + 1, le_rfl, hsk, ?_, fun i h1 h2 => absurd h2 (by omega)⟩
          have := h3 hg'
          rwa [hadd, hℓ] at this
        · refine ⟨k', by omega, hs', hg', fun i hi1 hi2 => ?_⟩
          rcases Nat.lt_or_ge i (k + 1) with h | h
          · exact hns i hi1 (by omega)
          · rw [show i = k + 1 by omega]; exact hsk
    have hcyc : ρ.toCMap.IsCyc Q := ⟨hQ, ⟨d0, hd0Q⟩, hQ1⟩
    have hall : ∀ a, Relation.ReflTransGen R a a0 := by
      intro a
      obtain ⟨q, hq, hqv⟩ := hQsplit _ (CD.term_split (-a))
      obtain ⟨k, hk⟩ := hcyc.exists_iterate hd0Q hq
      obtain ⟨k', hk', -, hg', hns⟩ := hT k
      have hsq : CA.Split q := (CA.split_iff_of_vert_eq hqv).2 (CD.term_split (-a))
      have hkk : k' = k := by
        by_contra hne
        exact hns k (by omega) le_rfl (by rw [hk]; exact hsq)
      rw [hkk, hk] at hg'
      exact hg' a hqv.symm
    intro a b
    exact (hall a).trans (hsym _ _ (hall b))
  -- 粘回
  have hconnG : G.Connected := h4.connected (by norm_num)
  have hcard : 2 ≤ Nat.card V := by
    have h1 := h4.one_lt_card (by norm_num)
    rw [ENat.card_eq_coe_natCard V] at h1
    exact_mod_cast h1
  refine Disc.isHamiltonian_of_glue (CD.K ρ.toCMap_isSimple hZ) G CD.spnProj P F' hF' hspan
    hedge ?_ ?_ ?_ hdeg ?_
  · -- 同两端的盘内半边只有一条
    intro d d' hd hd' h1 h2
    obtain ⟨e, rfl⟩ := hdd d hd
    obtain ⟨e', rfl⟩ := hdd d' hd'
    rw [CD.spnProj_vert_inl, CD.spnProj_vert_inl] at h1
    rw [CD.spnProj_head_inl, CD.spnProj_head_inl] at h2
    exact congrArg Sum.inl (SimpleGraph.Dart.ext _ _ (Prod.ext h1 h2))
  · -- 每个图顶点都有盘内副本
    intro x
    obtain ⟨w, hw⟩ := hconnG.exists_adj_of_two_le_card hcard x
    refine ⟨(CA.disc.addApex CD.m' CD.c).vert (Sum.inl ⟨(x, w), hw⟩), ?_, rfl⟩
    rw [hvl]
    exact hneω _
  · -- 两个不同副本都是端点
    intro v w hv hw hvw hp
    obtain ⟨d, rfl⟩ := hinl v hv
    obtain ⟨e, rfl⟩ := hinl w hw
    rw [CD.spnProj_vert_inl, CD.spnProj_vert_inl] at hp
    have h1 : ρ.toCMap.vert d = ρ.toCMap.vert e := (ρ.vert_eq_vert_iff d e).2 hp
    by_cases hs : CA.Split d
    · obtain ⟨j, hj⟩ := CD.split d hs
      exact ⟨j, (hvl d).trans ((congrArg (CA.disc.apexIncl CD.c) hj).trans (ht j).symm)⟩
    · exact (hvw (by rw [hvl, hvl, CA.disc_vert_eq_of_not_split hs h1])).elim
  · -- 端点连通
    intro a b
    have hab := hconn' a b
    induction hab with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hst ih =>
      rename_i y z _
      refine ih.tail ?_
      rcases hst with h | h
      · exact Or.inl h
      · exact Or.inr ((hpv y z).2 h)

end CylDisc

end GNW.CMap
