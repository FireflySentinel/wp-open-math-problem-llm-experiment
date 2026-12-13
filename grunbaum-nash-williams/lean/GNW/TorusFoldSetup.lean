module

public import GNW.TorusSpan
public import GNW.TorusFoldOrder
public import GNW.TorusFoldArc
public import GNW.TorusFoldDisc
public import GNW.TorusFoldGlue
public import GNW.TorusFoldCyc
public import GNW.TorusFoldCut
public import GNW.TorusFoldHA
public import GNW.TorusFoldHam

@[expose] public section

/-!
# 4.1 在圆柱、截弧、盘（GNW/TorusCyl*.lean）上要用的结构（PROOF.md 3.2、3.3、4.1）

记 `N = n + 1`，`a0` 为截弧上不在 `S` 上的顶点数（PROOF.md 的 `a₀`），`Kk = N + a0`。盘 `CD.K` 的端点按
平行列次序编号：`p_i = t (i-1)`（扇区内，`A` 从这里出）、`q_i = t (2Kk+e1-i)`（扇区外，`A` 到这里）。
`a0 < i ≤ N` 的槽（真区）里，`p_i` 是 `S` 的 `outC` 那一份、`q_i` 是 `inC` 那一份，即 PROOF.md 的 `L_i`、`R_i`。

* `CylDisc.Kk_eq`：`Kk = N + a0`。
* `CylDisc.exists_heightA`：`A` 在盘上的面高（段值 `c0 + stripVal`），`A` 的像就是平行配对的接线。
* `CylDisc.spans'`：2.5 对任意配对。
* `CylDisc.isHamiltonian_of_spanning`：覆盖全盘的接线粘回成 Hamilton 圈。
-/

open Equiv Function SimpleGraph

set_option linter.unusedSectionVars false

namespace GNW.CMap

variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D}



namespace CylDisc

variable {n : ℕ} {S : M.VFCurve n} {CA : CylArc S} (CD : CylDisc CA)

/-- 端点数：`Kk = N + a0`。 -/
theorem Kk_eq (hS : S.IsSimple) : CD.Kk = n + 1 + CA.a0 := by
  classical
  have hn := CD.hn
  have hHL : ∀ d, CA.Split d → CA.High d → CA.Low d → False := by
    intro d hd hH hL
    rcases hd with ⟨i, hi⟩ | ⟨k, hk⟩
    · exact hL.1 i hi (hH.1 i hi)
    · exact hL.2 k hk (hH.2 k hk)
  -- 前 `Kk` 个端点（高份）与被切开的原顶点一一对应
  have hTcard : (Finset.univ.filter (fun j : Fin (CD.m' + 1) => j.val < CD.Kk)).card = CD.Kk := by
    have h1 : (Finset.univ.filter (fun j : Fin (CD.m' + 1) => j.val < CD.Kk)).map Fin.valEmbedding =
        Finset.range CD.Kk := by
      ext x
      simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Fin.valEmbedding_apply,
        Finset.mem_range]
      constructor
      · rintro ⟨j, hj, rfl⟩; exact hj
      · intro hx; exact ⟨⟨x, by omega⟩, hx, rfl⟩
    rw [← Finset.card_map Fin.valEmbedding, h1, Finset.card_range]
  have hgX : (Finset.univ.filter (fun j : Fin (CD.m' + 1) => j.val < CD.Kk)).image
      (fun j => M.vert (CD.c (-j))) = (Finset.univ.filter (fun d => CA.Split d)).image M.vert := by
    ext v
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨j, -, rfl⟩; exact ⟨CD.c (-j), CD.term_split _, rfl⟩
    · rintro ⟨d, hd, rfl⟩
      obtain ⟨d', hd'v, hH⟩ := CD.high_ex d hd
      have hd's : CA.Split d' := (CA.split_iff_of_vert_eq hd'v).2 hd
      obtain ⟨j, hj⟩ := CD.split d' hd's
      refine ⟨j, ?_, ?_⟩
      · by_contra hcon
        push_neg at hcon
        by_cases hlow : CD.Kk + CD.e1 ≤ j.val ∧ j.val < 2 * CD.Kk + CD.e1
        · exact hHL d' hd's hH (CD.low j hlow.1 hlow.2 d' hj)
        · exact (CD.mixed j (by omega) d' hj).1 hH
      · rw [← hd'v]; exact (CA.vert_eq_of_disc_vert_eq hj).symm
  have hginj : Set.InjOn (fun j => M.vert (CD.c (-j)))
      ↑(Finset.univ.filter (fun j : Fin (CD.m' + 1) => j.val < CD.Kk)) := by
    intro j hj j' hj' h
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hj hj'
    have hH : CA.High (CD.c (-j)) := CD.high j hj _ rfl
    have h2 := CD.high_all j' hj' (CD.c (-j)) h hH
    exact neg_injective (CD.hcv h2)
  have hKX : CD.Kk = ((Finset.univ.filter (fun d => CA.Split d)).image M.vert).card := by
    rw [← hTcard, ← hgX, Finset.card_image_of_injOn hginj]
  -- 被切开的原顶点：`S` 的顶点与弧上不在 `S` 上的顶点
  have hX : (Finset.univ.filter (fun d => CA.Split d)).image M.vert =
      Finset.univ.image S.vertex ∪
        (Finset.univ.filter fun k : Fin (CA.m + 1) => ∀ i, M.vert (CA.arc.inC k) ≠ S.vertex i).image
          (fun k => M.vert (CA.arc.inC k)) := by
    ext v
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨d, hd, rfl⟩
      by_cases hon : ∃ i, M.vert d = S.vertex i
      · obtain ⟨i, hi⟩ := hon; exact Or.inl ⟨i, hi.symm⟩
      · push_neg at hon
        rcases hd with ⟨i, hi⟩ | ⟨k, hk⟩
        · exact absurd hi (hon i)
        · have hv : M.vert (CA.arc.inC k) = M.vert d :=
            VFCurve.vert_eq_of_cut_vert_eq (S := S) hk.symm
          exact Or.inr ⟨k, fun i h => hon i (hv.symm.trans h), hv⟩
    · rintro (⟨i, rfl⟩ | ⟨k, -, rfl⟩)
      · obtain ⟨d, hd⟩ := M.vert_surjective (S.vertex i)
        exact ⟨d, Or.inl ⟨i, hd⟩, hd⟩
      · exact ⟨CA.arc.inC k, Or.inr ⟨k, rfl⟩, rfl⟩
  have hdisj : Disjoint (Finset.univ.image S.vertex)
      ((Finset.univ.filter fun k : Fin (CA.m + 1) => ∀ i, M.vert (CA.arc.inC k) ≠ S.vertex i).image
        (fun k => M.vert (CA.arc.inC k))) := by
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hv1 hv2
    obtain ⟨i, rfl⟩ := hv1
    obtain ⟨k, hk, hkv⟩ := hv2
    exact hk i hkv
  have hY1 : (Finset.univ.image S.vertex).card = n + 1 := by
    rw [Finset.card_image_of_injective _ hS.1, Finset.card_univ, Fintype.card_fin]
  have hY2 : ((Finset.univ.filter fun k : Fin (CA.m + 1) => ∀ i, M.vert (CA.arc.inC k) ≠ S.vertex i).image
      (fun k => M.vert (CA.arc.inC k))).card = CA.a0 := by
    rw [Finset.card_image_of_injOn]
    · unfold CylArc.a0
      congr 1
    · intro k hk k' hk' h
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hk hk'
      have h1 : S.cut.vert (CA.arc.inC k) = S.cut.vert (CA.arc.inC k') :=
        (VFCurve.cut_vert_eq_iff_of_not hk _).2 h
      exact CA.simple.1 h1
  rw [hKX, hX, Finset.card_union_of_disjoint hdisj, hY1, hY2]

/-- **`A` 在盘上的面高**：`IsLip`，段值 `c0 + stripVal`，盘内半边属于 `A` 的像当且仅当两侧值不同，
且 `A` 的像是平行配对的接线。 -/
theorem exists_heightA {τ : M.TorusCoords} (hMs : M.IsSimple) (hZ : S.cut.IsSphere)
    (hτ : τ.IsGood) {A : Finset D} (hA : M.IsFamily A) {a : ℤ × ℤ}
    (hcyc : ∀ C ∈ M.famCycles A, τ.cls C = a)
    (hSN : ((n + 1 : ℕ) : ℤ) = det (τ.cls A) (τ.curveCls S)) (hpos : CA.APos A) :
    ∃ (f : (CA.disc.addApex CD.m' CD.c).Face → ℤ) (c0 : ℤ), (CD.K hMs hZ).IsLip f ∧
      (∀ z : D, f ((CA.disc.addApex CD.m' CD.c).face (Sum.inl (M.α z))) =
        f ((CA.disc.addApex CD.m' CD.c).face (Sum.inl z)) + M.flow A z) ∧
      (∀ j, f ((CD.K hMs hZ).gap j) = c0 + stripVal CD.Kk CD.e1 j) ∧
      (∀ x, (CA.disc.addApex CD.m' CD.c).vert x ≠ (CD.K hMs hZ).ω →
        (CA.disc.addApex CD.m' CD.c).head x ≠ (CD.K hMs hZ).ω →
        (x ∈ CD.AK A ↔ f ((CA.disc.addApex CD.m' CD.c).face x) ≠
          f ((CA.disc.addApex CD.m' CD.c).face ((CA.disc.addApex CD.m' CD.c).α x)))) ∧
      (CD.K hMs hZ).IsLinkage CD.pairing (CD.AK A) :=
  CD.ha_main hMs hZ hτ hA hSN hpos (CylDisc.ha_meet_of_cyc hτ hA hcyc hSN CA)

end CylDisc

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- **2.5 对任意配对**。 -/
theorem CylDisc.spans' (h4 : G.IsKVertexConnected 4) (hnp : ¬ G.IsPlanar) (ρ : G.RotationSystem)
    {n : ℕ} {S : ρ.toCMap.VFCurve n} {CA : CylArc S} (CD : CylDisc CA) (hZ : S.cut.IsSphere)
    (P : Pairing (CD.m' + 1)) (hfix : ∀ j, P.π j = j ↔ CD.pairing.π j = j)
    (F : Finset (G.Dart ⊕ (Fin (CD.m' + 1) × Bool)))
    (hF : (CD.K ρ.toCMap_isSimple hZ).IsLinkage P F)
    (hT : (CD.K ρ.toCMap_isSimple hZ).IsTutte F) : (CD.K ρ.toCMap_isSimple hZ).Spans F := by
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
  refine Disc.spans_of_fourConn_nonplanar (CD.K ρ.toCMap_isSimple hZ) G h4 hnp P F hF hT
    CD.spnProj ?_ ?_ ?_
  · -- 盘边投影成图的边
    rintro (d | ⟨i, _ | _⟩) ⟨h1, h2⟩
    · rw [CD.spnProj_vert_inl, CD.spnProj_head_inl]
      exact d.adj
    · exact absurd (CA.disc.addApex_head_inr_false i) h2
    · exact absurd (CA.disc.addApex_vert_inr_true i) h1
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
  · -- 三个投影互异的选中点
    obtain ⟨d0, hd0⟩ := ρ.toCMap.vert_surjective (S.vertex 0)
    have hs0 : CA.Split d0 := Or.inl ⟨0, hd0⟩
    obtain ⟨dh, hdh, hH⟩ := CD.high_ex d0 hs0
    obtain ⟨dl, hdl, hL⟩ := CD.low_ex d0 hs0
    have hdh0 : ρ.toCMap.vert dh = S.vertex 0 := hdh.trans hd0
    have hdl0 : ρ.toCMap.vert dl = S.vertex 0 := hdl.trans hd0
    obtain ⟨j, hj⟩ := CD.split dh ((CA.split_iff_of_vert_eq hdh).2 hs0)
    obtain ⟨j', hj'⟩ := CD.split dl ((CA.split_iff_of_vert_eq hdl).2 hs0)
    have hjK : j.val < CD.Kk := by
      by_contra hcon
      by_cases hlow : CD.Kk + CD.e1 ≤ j.val ∧ j.val < 2 * CD.Kk + CD.e1
      · exact (CD.low j hlow.1 hlow.2 dh hj).1 0 hdh0 (hH.1 0 hdh0)
      · exact (CD.mixed j (by omega) dh hj).1 hH
    have hj'K : CD.Kk + CD.e1 ≤ j'.val ∧ j'.val < 2 * CD.Kk + CD.e1 := by
      by_contra hcon
      by_cases hhigh : j'.val < CD.Kk
      · exact hL.1 0 hdl0 ((CD.high j' hhigh dl hj').1 0 hdl0)
      · exact (CD.mixed j' (by omega) dl hj').2 hL
    -- 度为一的端点处有一条接线边 `inl e`
    have hdeg : ∀ i, P.π i ≠ i → ∃ e : G.Dart, Sum.inl e ∈ F ∧
        CA.disc.vert e = CA.disc.vert (CD.c (-i)) := by
      intro i hi
      have h1 : (CA.disc.addApex CD.m' CD.c).degIn F ((CD.K ρ.toCMap_isSimple hZ).t i) = 1 := by
        have h0 := hF.deg_t i
        split_ifs at h0 with h
        · exact absurd h hi
        · exact h0
      have h2 : 0 < (CA.disc.addApex CD.m' CD.c).degIn F ((CD.K ρ.toCMap_isSimple hZ).t i) := by
        rw [h1]; exact one_pos
      unfold CMap.degIn at h2
      obtain ⟨x, hx⟩ := Finset.card_pos.1 h2
      rw [Finset.mem_filter] at hx
      obtain ⟨hxF, hxv⟩ := hx
      rcases x with e | ⟨k, _ | _⟩
      · refine ⟨e, hxF, ?_⟩
        rw [ht i, hvl] at hxv
        exact CA.disc.apexIncl_injective hc hxv
      · exact absurd (CA.disc.addApex_head_inr_false k) (hF.avoid _ (hF.α_mem _ hxF))
      · exact absurd (CA.disc.addApex_vert_inr_true k) (hF.avoid _ hxF)
    have hπj : P.π j ≠ j := fun h => by
      have := (CD.pairing_fix_iff j).1 ((hfix j).1 h)
      omega
    have hπj' : P.π j' ≠ j' := fun h => by
      have := (CD.pairing_fix_iff j').1 ((hfix j').1 h)
      omega
    obtain ⟨e1, he1F, he1⟩ := hdeg j hπj
    obtain ⟨e2, he2F, he2⟩ := hdeg j' hπj'
    have hv1 : ρ.toCMap.vert e1 = S.vertex 0 :=
      (CA.vert_eq_of_disc_vert_eq (he1.trans hj.symm)).trans hdh0
    have hv2 : ρ.toCMap.vert e2 = S.vertex 0 :=
      (CA.vert_eq_of_disc_vert_eq (he2.trans hj'.symm)).trans hdl0
    have hfst : e1.fst = e2.fst := (ρ.vert_eq_vert_iff e1 e2).1 (hv1.trans hv2.symm)
    have hne : e1 ≠ e2 := by
      rintro rfl
      have h1 : -j = -j' := CD.hcv (he1.symm.trans he2)
      have h2 : j = j' := neg_injective h1
      subst h2
      omega
    have hsnd : e1.snd ≠ e2.snd := fun h => hne (SimpleGraph.Dart.ext _ _ (Prod.ext hfst h))
    have hselh : ∀ e : G.Dart, Sum.inl e ∈ F →
        (CD.K ρ.toCMap_isSimple hZ).Sel F ((CA.disc.addApex CD.m' CD.c).head (Sum.inl e)) := by
      intro e he
      refine Or.inl ?_
      unfold CMap.degIn
      rw [← Nat.pos_iff_ne_zero, Finset.card_pos]
      exact ⟨_, Finset.mem_filter.2 ⟨hF.α_mem _ he, rfl⟩⟩
    refine ⟨(CA.disc.addApex CD.m' CD.c).vert (Sum.inl e1),
      (CA.disc.addApex CD.m' CD.c).head (Sum.inl e1),
      (CA.disc.addApex CD.m' CD.c).head (Sum.inl e2), (hdisc e1).1, (hdisc e1).2, (hdisc e2).2,
      Or.inr ⟨j, by rw [ht j, hvl, he1]⟩, hselh e1 he1F, hselh e2 he2F, ?_, ?_, ?_⟩
    · rw [CD.spnProj_vert_inl, CD.spnProj_head_inl]
      exact e1.adj.ne
    · rw [CD.spnProj_head_inl, CD.spnProj_head_inl]
      exact hsnd
    · rw [CD.spnProj_vert_inl, CD.spnProj_head_inl, hfst]
      exact e2.adj.ne

/-- **粘回成 Hamilton 圈**：配对与平行配对有相同的不动点（两个略过点），覆盖全盘的接线、端点在
配对与同一原顶点下连通，则 `G` 有 Hamilton 圈。 -/
theorem CylDisc.isHamiltonian_of_spanning (h4 : G.IsKVertexConnected 4) (ρ : G.RotationSystem)
    {n : ℕ} {S : ρ.toCMap.VFCurve n} {CA : CylArc S} (CD : CylDisc CA) (hZ : S.cut.IsSphere)
    (P : Pairing (CD.m' + 1)) (hfix : ∀ j, P.π j = j ↔ CD.pairing.π j = j)
    (F : Finset (G.Dart ⊕ (Fin (CD.m' + 1) × Bool)))
    (hF : (CD.K ρ.toCMap_isSimple hZ).IsLinkage P F)
    (hspan : (CD.K ρ.toCMap_isSimple hZ).Spans F)
    (hconn : ∀ a b : Fin (CD.m' + 1), Relation.ReflTransGen
      (fun a b => P.π a = b ∨ ρ.toCMap.vert (CD.c (-a)) = ρ.toCMap.vert (CD.c (-b))) a b) :
    G.IsHamiltonian :=
  CylDisc.isHamiltonian_of_spanning_fold h4 ρ CD hZ P hfix F hF hspan hconn

end GNW.CMap
