module

public import GNW.DiscFourEuler
public import GNW.DiscFourMap
public import GNW.DiscFourTri
public import GNW.DiscFourFace
public import GNW.DiscFourLink

@[expose] public section

/-!
# 2.5 最后一段：遗漏分支之外至多三个原顶点时 `G` 是平面图

记 `C` 为未选点 `v0` 所在的遗漏分支，`X` 为它的附着点，`O` 为 `C` 的投影之外的原顶点。
`O` 含三个选中点的投影，故 `|O| = 3`；四连通迫使 `O` 的每个点都是 `p(C)` 的邻点，于是 `X` 恰有三个点、
投影成 `O`，`p` 在 `C ∪ X` 上单射且像为全体。盘的平面图中 `C ∪ X`（边至少一端在 `C` 中）的子图里
三个附着点同在一面（`PGraph.attach_sameFace`，用接线边集 `linkE`），在这一面里补上三点间的三角形
（`PGraph.exists_addTriangle`），再沿 `p` 搬到 `V0` 上（`PGraph.mapOn`），得到含 `G` 的平面图。
-/

open Classical

namespace GNW

/-- 在 `G.induce Sᶜ` 中从 `x` 可达 `y`，而性质 `Q` 沿 `Sᶜ` 内的边保持，则 `Q x → Q y`。 -/
lemma induceCompl_reach_of_step {V0 : Type*} (G : SimpleGraph V0) (S : Set V0) (Q : V0 → Prop)
    {x y : V0} (hx : x ∈ Sᶜ) (hy : y ∈ Sᶜ) (hQx : Q x)
    (hstep : ∀ u v, Q u → u ∉ S → v ∉ S → G.Adj u v → Q v)
    (hr : (G.induce Sᶜ).Reachable ⟨x, hx⟩ ⟨y, hy⟩) : Q y := by
  rw [SimpleGraph.reachable_iff_reflTransGen] at hr
  have key : ∀ z : ↥Sᶜ, Relation.ReflTransGen (G.induce Sᶜ).Adj ⟨x, hx⟩ z → Q z.1 := by
    intro z hz
    induction hz with
    | refl => exact hQx
    | @tail b c _ hbc ih => exact hstep b.1 c.1 ih b.2 c.2 hbc
  exact key _ hr

/-- 经典判定实例下 `Finset` 并集的成员关系（与在一般顶点类型上陈述的 `PGraph.attData` 等用同一个实例）。 -/
lemma mem_union_classical {V : Type*} {C X : Finset V} {w : V} : w ∈ C ∪ X ↔ w ∈ C ∨ w ∈ X :=
  Finset.mem_union

namespace Disc

variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D} (K : Disc M)

/-- 未选的非 `ω` 点所在遗漏分支里的点都不是 `ω`，也不是选中点。 -/
lemma sameComp_ne_ω_not_sel {F : Finset D} {v w : M.Vertex} (hv : v ≠ K.ω) (hs : ¬ K.Sel F v)
    (h : K.SameComp F v w) : w ≠ K.ω ∧ ¬ K.Sel F w := by
  change Relation.ReflTransGen _ v w at h
  induction h with
  | refl => exact ⟨hv, hs⟩
  | tail _ hbc _ =>
    obtain ⟨d, hd, -, rfl, -, hc⟩ := hbc
    exact ⟨hd.2, hc⟩

/-- 某个遗漏分支的投影之外至多三个原顶点时，`G` 是平面图。 -/
theorem planar_of_small_outside {V0 : Type*} [Fintype V0] [DecidableEq V0] (G : SimpleGraph V0)
    [DecidableRel G.Adj] (hG : G.IsKVertexConnected 4) (P : Pairing K.n)
    (F : Finset D) (hF : K.IsLinkage P F) (hT : K.IsTutte F) (p : M.Vertex → V0)
    (hcopy : ∀ v, v ≠ K.ω → ¬ K.Sel F v →
      (∀ w, w ≠ K.ω → p w = p v → w = v) ∧
      ∀ u, G.Adj (p v) u → ∃ d, M.vert d = v ∧ K.IsDiscDart d ∧ p (M.head d) = u)
    (h3 : ∃ a b c, a ≠ K.ω ∧ b ≠ K.ω ∧ c ≠ K.ω ∧ K.Sel F a ∧ K.Sel F b ∧ K.Sel F c ∧
      p a ≠ p b ∧ p b ≠ p c ∧ p a ≠ p c)
    {v0 : M.Vertex} (hv0 : v0 ≠ K.ω) (hs0 : ¬ K.Sel F v0)
    (hsmall : ((Finset.univ : Finset V0).filter fun u => ∀ w, K.SameComp F v0 w → p w ≠ u).card
      < 4) :
    G.IsPlanar := by
  /- 1. 分支里的点：不是 `ω`、未选。 -/
  have hunsel : ∀ w, K.SameComp F v0 w → w ≠ K.ω ∧ ¬ K.Sel F w := fun w hw =>
    K.sameComp_ne_ω_not_sel hv0 hs0 hw
  have hv0C : K.SameComp F v0 v0 := Relation.ReflTransGen.refl
  obtain ⟨O, hOcard, hmemO⟩ : ∃ O : Finset V0, O.card < 4 ∧
      ∀ u, u ∈ O ↔ ∀ w, K.SameComp F v0 w → p w ≠ u :=
    ⟨_, hsmall, fun u => by simp⟩
  have hCO : ∀ w, K.SameComp F v0 w → p w ∉ O := fun w hw h => (hmemO _).1 h w hw rfl
  /- 2. 选中点的投影都在 `O` 中，`|O| = 3`。 -/
  have hselO : ∀ a, a ≠ K.ω → K.Sel F a → p a ∈ O := by
    intro a ha hsa
    rw [hmemO]
    intro w hw heq
    obtain ⟨hwω, hws⟩ := hunsel w hw
    have := (hcopy w hwω hws).1 a ha heq.symm
    exact hws (this ▸ hsa)
  obtain ⟨a, b, c, haω, hbω, hcω, hsa, hsb, hsc, hab, hbc, hac⟩ := h3
  have hO3 : O.card = 3 := by
    have hsub : ({p a, p b, p c} : Finset V0) ⊆ O := by
      intro y hy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl | rfl
      exacts [hselO a haω hsa, hselO b hbω hsb, hselO c hcω hsc]
    have h3' : ({p a, p b, p c} : Finset V0).card = 3 :=
      Finset.card_eq_three.2 ⟨p a, p b, p c, hab, hac, hbc, rfl⟩
    have := Finset.card_le_card hsub
    omega
  /- 3. `O` 的每个点都是 `p(C)` 的邻点（四连通）。 -/
  have hadjO : ∀ o ∈ O, ∃ w, K.SameComp F v0 w ∧ G.Adj (p w) o := by
    intro o ho
    by_contra hno
    push Not at hno
    have hS := hG.2 (↑(O.erase o) : Set V0) (by
      rw [Set.encard_coe_eq_coe_finsetCard, Finset.card_erase_of_mem ho, hO3]
      exact ENat.natCast_lt_natCast.2 (by norm_num))
    have hv0S : p v0 ∈ (↑(O.erase o) : Set V0)ᶜ := fun h =>
      hCO v0 hv0C (Finset.mem_of_mem_erase h)
    have hoS : o ∈ (↑(O.erase o) : Set V0)ᶜ := fun h => (Finset.mem_erase.1 h).1 rfl
    have hstep : ∀ u v, u ∉ O → u ∉ (↑(O.erase o) : Set V0) → v ∉ (↑(O.erase o) : Set V0) →
        G.Adj u v → v ∉ O := by
      intro u v hu _ hvS huv hvO
      rw [hmemO] at hu
      push Not at hu
      obtain ⟨w, hw, rfl⟩ := hu
      have hvo : v = o := by
        by_contra hne
        exact hvS (Finset.mem_coe.2 (Finset.mem_erase.2 ⟨hne, hvO⟩))
      subst hvo
      exact hno w hw huv
    exact induceCompl_reach_of_step G _ (fun y => y ∉ O) hv0S hoS (hCO v0 hv0C) hstep
      (hS.preconnected _ _) ho
  /- 4. 附着点 `X`：恰三点，投影成 `O`。 -/
  obtain ⟨X, hXcard, hmemX⟩ : ∃ X : Finset M.Vertex, X.card ≤ 3 ∧
      ∀ x, x ∈ X ↔ x ∈ K.attach F v0 := by
    refine ⟨Finset.univ.filter (· ∈ K.attach F v0), ?_, fun x => by simp⟩
    rw [← Set.ncard_coe_finset]
    convert hT v0 hv0 hs0 using 2
    ext x
    simp
  have hXsel : ∀ x ∈ X, K.Sel F x ∧ x ≠ K.ω := by
    intro x hx
    obtain ⟨hs, w, d, -, hd, -, rfl⟩ := (hmemX x).1 hx
    exact ⟨hs, hd.2⟩
  have hXO : ∀ x ∈ X, p x ∈ O := fun x hx => hselO x (hXsel x hx).2 (hXsel x hx).1
  have hOX : ∀ o ∈ O, ∃ x ∈ X, p x = o := by
    intro o ho
    obtain ⟨w, hw, hadj⟩ := hadjO o ho
    obtain ⟨hwω, hws⟩ := hunsel w hw
    obtain ⟨d, hdv, hdd, hdo⟩ := (hcopy w hwω hws).2 o hadj
    refine ⟨M.head d, ?_, hdo⟩
    rw [hmemX]
    by_cases hsel : K.Sel F (M.head d)
    · exact ⟨hsel, w, d, hw, hdd, hdv, rfl⟩
    · exfalso
      have hh : K.SameComp F v0 (M.head d) :=
        Relation.ReflTransGen.tail hw ⟨d, hdd, hdv, rfl, hws, hsel⟩
      exact (hmemO o).1 ho _ hh hdo
  have hXimg : X.image p = O := by
    ext o
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact hXO x hx
    · intro ho
      exact hOX o ho
  have hXinj : Set.InjOn p ↑X := by
    rw [← Finset.card_image_iff, hXimg]
    have h1 := Finset.card_image_le (s := X) (f := p)
    rw [hXimg] at h1
    omega
  have hX3 : X.card = 3 := by
    rw [← Finset.card_image_of_injOn hXinj, hXimg, hO3]
  /- 5. `p` 在 `C ∪ X` 上单射，像为全体。 -/
  obtain ⟨C, hmemC⟩ : ∃ C : Finset M.Vertex, ∀ w, w ∈ C ↔ K.SameComp F v0 w :=
    ⟨Finset.univ.filter (K.SameComp F v0), fun w => by simp⟩
  have hCunsel : ∀ w ∈ C, w ≠ K.ω ∧ ¬ K.Sel F w := fun w hw => hunsel w ((hmemC w).1 hw)
  have hCX : Disjoint C X := by
    rw [Finset.disjoint_left]
    intro w hwC hwX
    exact (hCunsel w hwC).2 (hXsel w hwX).1
  have hXnC : ∀ x ∈ X, x ∉ C := fun x hx hxC => Finset.disjoint_left.1 hCX hxC hx
  have hinj : ∀ u w, (u ∈ C ∨ u ∈ X) → (w ∈ C ∨ w ∈ X) → p u = p w → u = w := by
    intro u w hu' hw' huw
    rcases hu' with hu | hu <;> rcases hw' with hw | hw
    · exact ((hcopy u (hCunsel u hu).1 (hCunsel u hu).2).1 w (hCunsel w hw).1 huw.symm).symm
    · exact absurd (hXO w hw) (by rw [← huw]; exact hCO u ((hmemC u).1 hu))
    · exact absurd (hXO u hu) (by rw [huw]; exact hCO w ((hmemC w).1 hw))
    · exact hXinj hu hw huw
  have hsurj : ∀ y : V0, ∃ u, (u ∈ C ∨ u ∈ X) ∧ p u = y := by
    intro y
    by_cases hy : y ∈ O
    · obtain ⟨x, hx, rfl⟩ := hOX y hy
      exact ⟨x, Or.inr hx, rfl⟩
    · rw [hmemO] at hy
      push Not at hy
      obtain ⟨w, hw, rfl⟩ := hy
      exact ⟨w, Or.inl ((hmemC w).2 hw), rfl⟩
  /- 6. 盘的平面图里，附着点同在 `C ∪ X` 子图的一面。 -/
  set Γ : PGraph M.Vertex := M.toPGraph K.mapSimple K.sphere with hΓ
  have hωC : ∀ w, M.Adj K.ω w → w ∉ C := by
    intro w hw hwC
    obtain ⟨i, rfl⟩ := K.adj_ω_eq_t hw
    exact (hCunsel _ hwC).2 (Or.inr ⟨i, rfl⟩)
  have hCv : C ⊆ Γ.verts := fun x _ => Finset.mem_univ x
  have hXv : X ⊆ Γ.verts := fun x _ => Finset.mem_univ x
  have hN0 : ∀ c ∈ C, ∀ w, Γ.adj c w → w ∈ C ∨ w ∈ X := by
    intro c' hc w hcw
    obtain ⟨d, rfl, rfl⟩ := hcw
    obtain ⟨hcω, hcs⟩ := hCunsel _ hc
    have hhω : M.head d ≠ K.ω := by
      intro h
      apply hωC (M.vert d) _ hc
      rw [← h]
      exact CMap.adj_symm (M.adj_vert_head d)
    have hdd : K.IsDiscDart d := ⟨hcω, hhω⟩
    by_cases hs : K.Sel F (M.head d)
    · exact Or.inr ((hmemX _).2 ⟨hs, M.vert d, d, (hmemC _).1 hc, hdd, rfl, rfl⟩)
    · exact Or.inl ((hmemC _).2
        (Relation.ReflTransGen.tail ((hmemC _).1 hc) ⟨d, hdd, rfl, rfl, hcs, hs⟩))
  -- 并集用经典判定实例（与 `PGraph.attData` 一致），所以不写类型
  have hN := fun c (hc : c ∈ C) w (hcw : Γ.adj c w) => mem_union_classical.2 (hN0 c hc w hcw)
  have hreachC : ∀ w, K.SameComp F v0 w → Γ.ReachIn ↑C v0 w := by
    intro w hw
    have hw' : Relation.ReflTransGen _ v0 w := hw
    induction hw' with
    | refl => exact Γ.reachIn_refl _ _
    | @tail y z hy hyz ih =>
      have hz : K.SameComp F v0 z := Relation.ReflTransGen.tail hy hyz
      obtain ⟨d, -, rfl, rfl, -, -⟩ := hyz
      exact Γ.reachIn_trans (ih hy) (Γ.reachIn_of_adj (M.adj_vert_head d)
        (Finset.mem_coe.2 ((hmemC _).2 hy)) (Finset.mem_coe.2 ((hmemC _).2 hz)))
  have hCconn : ∀ c ∈ C, ∀ c' ∈ C, Γ.ReachIn ↑C c c' := fun c1 h1 c2 h2 =>
    Γ.reachIn_trans (Γ.reachIn_symm (hreachC c1 ((hmemC c1).1 h1))) (hreachC c2 ((hmemC c2).1 h2))
  have hXC : ∀ x ∈ X, ∃ c ∈ C, Γ.adj x c := by
    intro x hx
    obtain ⟨-, w, d, hw, -, rfl, rfl⟩ := (hmemX x).1 hx
    exact ⟨M.vert d, (hmemC _).2 hw, CMap.adj_symm (M.adj_vert_head d)⟩
  have hXne : X.Nonempty := Finset.card_pos.1 (by omega)
  have hEv : ∀ v, Even (Γ.verts.filter (fun u => K.linkE P F v u)).card := fun v => by
    have hv : Γ.verts = Finset.univ := rfl
    rw [hv]
    convert linkE_even hF v
  have hEC : ∀ {u v : M.Vertex}, K.linkE P F u v → u ∉ C := by
    intro u v h huC
    rcases linkE_sel hF h with hs | rfl
    · exact (hCunsel u huC).2 hs
    · exact (hCunsel _ huC).1 rfl
  have hrC : K.ω ∉ C := fun h => (hCunsel _ h).1 rfl
  have hdeg : ∀ z, Relation.ReflTransGen (K.linkE P F) K.ω z → z ≠ K.ω →
      (∃ w ∈ C, Γ.adj z w) → ∃ y1 y2, y1 ≠ y2 ∧ ∀ w, K.linkE P F z w ↔ (w = y1 ∨ w = y2) := by
    intro z hz hzω _
    apply linkE_deg2 hF hzω
    rcases Relation.ReflTransGen.cases_tail hz with h | ⟨y, -, hyz⟩
    · exact absurd h hzω
    · exact ⟨y, linkE_symm hF hyz⟩
  have hXr : ∀ x ∈ X, Relation.ReflTransGen (K.linkE P F) K.ω x ∨ Γ.adj K.ω x :=
    fun x hx => linkE_reach hF (hXsel x hx).1
  -- 端点存在
  obtain ⟨i0⟩ : Nonempty (Fin K.n) := by
    rcases hsa with hdeg' | ⟨i, -⟩
    · obtain ⟨d, hd⟩ := Finset.card_ne_zero.1 hdeg'
      obtain ⟨i, -⟩ := hF.noCycle d (Finset.mem_filter.1 hd).1
      exact ⟨i⟩
    · exact ⟨i⟩
  obtain ⟨a0, b0, hab0, hface⟩ := Γ.attach_sameFace C X hCv hXv hN hCX hCconn hXC hXne
    (K.linkE P F) (linkE_symm hF) linkE_adj hEv hEC K.ω (K.t i0) (K.adj_ω_t i0) hrC hωC hdeg hXr
  /- 7. 在这一面里补上三个附着点之间的三角形。 -/
  set H := Γ.restrict (Γ.attData C X hCv hXv hN) with hH
  have hHadj : ∀ u v, H.adj u v ↔ Γ.adj u v ∧ (u ∈ C ∨ v ∈ C) := fun _ _ => Iff.rfl
  have hnX : ∀ u ∈ X, ∀ v ∈ X, ¬ H.adj u v := by
    intro u hu v hv h
    rcases ((hHadj u v).1 h).2 with h' | h'
    exacts [hXnC u hu h', hXnC v hv h']
  obtain ⟨x1, x2, x3, h12, h13, h23, hXeq⟩ := Finset.card_eq_three.1 hX3
  have hx1 : x1 ∈ X := by rw [hXeq]; simp
  have hx2 : x2 ∈ X := by rw [hXeq]; simp
  have hx3 : x3 ∈ X := by rw [hXeq]; simp
  obtain ⟨H', hH'v, hH'adj⟩ := H.exists_addTriangle hab0 (hface x1 hx1) (hface x2 hx2)
    (hface x3 hx3) h12 h13 h23 (hnX _ hx1 _ hx2) (hnX _ hx1 _ hx3) (hnX _ hx2 _ hx3)
  /- 8. 沿 `p` 搬到 `V0` 上，得到含 `G` 的平面图。 -/
  have hHv : ∀ u, u ∈ H.verts ↔ u ∈ C ∨ u ∈ X := fun u => mem_union_classical (C := C) (X := X)
  have hinj' : Set.InjOn p ↑H'.verts := by
    intro u hu w hw huw
    rw [Finset.mem_coe, hH'v, hHv] at hu hw
    exact hinj u w hu hw huw
  have hP'v : (H'.mapOn p hinj').verts = Finset.univ := by
    rw [PGraph.mapOn_verts]
    refine Finset.eq_univ_of_forall fun y => ?_
    obtain ⟨u, hu, rfl⟩ := hsurj y
    exact Finset.mem_image.2 ⟨u, by rw [hH'v, hHv]; exact hu, rfl⟩
  let Gp : SimpleGraph V0 :=
    { Adj := (H'.mapOn p hinj').adj
      symm := ⟨fun _ _ h => (H'.mapOn p hinj').adj_symm h⟩
      loopless := ⟨fun v h => (H'.mapOn p hinj').adj_irrefl v h⟩ }
  have hCedge : ∀ u ∈ C, ∀ w, (w ∈ C ∨ w ∈ X) → G.Adj (p u) (p w) → H.adj u w := by
    intro u hu w hw h
    obtain ⟨huω, hus⟩ := hCunsel u hu
    obtain ⟨d, rfl, -, hdw⟩ := (hcopy u huω hus).2 (p w) h
    have hdC : M.head d ∈ C ∨ M.head d ∈ X := hN0 _ hu _ (M.adj_vert_head d)
    have : M.head d = w := hinj _ _ hdC hw hdw
    subst this
    exact (hHadj _ _).2 ⟨M.adj_vert_head d, Or.inl hu⟩
  have hle : G ≤ Gp := by
    intro y y' hyy'
    show (H'.mapOn p hinj').adj y y'
    rw [PGraph.mapOn_adj]
    obtain ⟨u, hu, rfl⟩ := hsurj y
    obtain ⟨w, hw, rfl⟩ := hsurj y'
    refine ⟨u, w, rfl, rfl, (hH'adj u w).2 ?_⟩
    have hpuw : p u ≠ p w := hyy'.ne
    rcases hu with huC | huX
    · exact Or.inl (hCedge u huC w hw hyy')
    · rcases hw with hwC | hwX
      · exact Or.inl (H.adj_symm (hCedge w hwC u (Or.inr huX) hyy'.symm))
      · refine Or.inr ⟨fun h => hpuw (congrArg p h), ?_, ?_⟩
        · rw [hXeq] at huX
          simpa using huX
        · rw [hXeq] at hwX
          simpa using hwX
  have hGconn : G.Connected := by
    have h0 := hG.2 ∅ (by simp)
    have hsurj0 : Function.Surjective
        (SimpleGraph.Embedding.induce (G := G) (∅ : Set V0)ᶜ).toHom := by
      intro v
      exact ⟨⟨v, by simp⟩, rfl⟩
    exact h0.map _ hsurj0
  have hcard : 2 ≤ Fintype.card V0 := by
    have h := hG.1
    rw [ENat.card_eq_coe_fintype_card] at h
    have : 4 < Fintype.card V0 := by exact_mod_cast h
    omega
  obtain ⟨Hp, hGpH, hHc, ρ, hρ⟩ := planar_of_pgraph Gp (hGconn.mono hle) hcard
    (H'.mapOn p hinj') hP'v (fun _ _ => Iff.rfl)
  exact ⟨Hp, le_trans hle hGpH, hHc, ρ, hρ⟩

end Disc

end GNW
