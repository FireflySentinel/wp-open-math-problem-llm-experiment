module

public import GNW.DiscOuter
public import GNW.PlanarGlue

@[expose] public section

/-!
# 剥叶与引理 1 用到的通用工具

* `PGraph.InducedIn H G`：`H` 是 `G` 的诱导子图（只看顶点集与相邻关系）。分支、附着点、路在两者之间的搬运。
* `PGraph.HangsOn G X rt`：`X` 中每点所在的 `X` 内部分只经一个根 `rt y`（不在 `X` 中）接到其余部分。
  去掉这些悬挂部分不改变其余分支的附着点。
* 接线的基本事实与在盘之间的搬运。
-/

open Classical

namespace GNW

namespace PGraph

variable {V : Type*}

/-! ## 诱导子图 -/

/-- `H` 是 `G` 的诱导子图：顶点集包含于 `G`，相邻恰为 `G` 中两端都在 `H` 的相邻。 -/
def InducedIn (H G : PGraph V) : Prop :=
  H.verts ⊆ G.verts ∧ ∀ u v, H.adj u v ↔ (G.adj u v ∧ u ∈ H.verts ∧ v ∈ H.verts)

lemma inducedIn_refl (G : PGraph V) : G.InducedIn G := by
  exact ⟨subset_rfl, fun u v => ⟨fun h => ⟨h, G.adj_mem h, G.adj_mem' h⟩, fun h => h.1⟩⟩

lemma InducedIn.trans {H G K : PGraph V} (h1 : H.InducedIn G) (h2 : G.InducedIn K) :
    H.InducedIn K := by
  refine ⟨h1.1.trans h2.1, fun u v => ?_⟩
  rw [h1.2, h2.2]
  constructor
  · rintro ⟨⟨h, -, -⟩, hu, hv⟩; exact ⟨h, hu, hv⟩
  · rintro ⟨h, hu, hv⟩; exact ⟨⟨h, h1.1 hu, h1.1 hv⟩, hu, hv⟩

lemma inducedIn_restrict (G : PGraph V) (D : G.SubData)
    (hK : ∀ u v, G.adj u v → u ∈ D.W → v ∈ D.W → D.K u v) : (G.restrict D).InducedIn G := by
  exact ⟨D.W_sub, fun u v => ⟨fun h => ⟨D.K_adj h, D.K_mem h, D.K_mem (D.K_symm h)⟩,
    fun ⟨h, hu, hv⟩ => hK u v h hu hv⟩⟩

lemma inducedIn_deleteVerts (G : PGraph V) (Z : Finset V) : (G.deleteVerts Z).InducedIn G := by
  unfold deleteVerts
  exact G.inducedIn_restrict _ fun u v h hu hv =>
    ⟨h, (Finset.mem_sdiff.1 hu).2, (Finset.mem_sdiff.1 hv).2⟩

lemma InducedIn.adj {H G : PGraph V} (h : H.InducedIn G) {u v : V} (huv : H.adj u v) :
    G.adj u v := by
  exact ((h.2 u v).1 huv).1

lemma InducedIn.isPathFT {H G : PGraph V} (h : H.InducedIn G) {l : List V} {x y : V}
    (hl : H.IsPathFT l x y) : G.IsPathFT l x y := by
  exact ⟨⟨hl.1.1, hl.1.2.1.imp fun _ _ e => h.adj e, hl.1.2.2.1, fun z hz => h.1 (hl.1.2.2.2 z hz)⟩,
    hl.2.1, hl.2.2⟩

lemma InducedIn.isPathFT_of {H G : PGraph V} (h : H.InducedIn G) {l : List V} {x y : V}
    (hl : G.IsPathFT l x y) (hW : ∀ z ∈ l, z ∈ H.verts) : H.IsPathFT l x y := by
  refine ⟨⟨hl.1.1, ?_, hl.1.2.2.1, hW⟩, hl.2.1, hl.2.2⟩
  exact (List.isChain_isInfix l).imp fun a b hab =>
    (h.2 a b).2 ⟨List.isChain_pair.1 (hl.1.2.1.infix hab), hW a (hab.subset (by simp)),
      hW b (hab.subset (by simp))⟩

lemma InducedIn.reachIn {H G : PGraph V} (h : H.InducedIn G) {A : Set V} {x y : V}
    (hr : H.ReachIn A x y) : G.ReachIn A x y := by
  unfold ReachIn at hr ⊢
  induction hr with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih => exact ih.tail ⟨h.adj hbc.1, hbc.2.1, hbc.2.2⟩

lemma InducedIn.reachIn_of {H G : PGraph V} (h : H.InducedIn G) {A : Set V} {x y : V}
    (hr : G.ReachIn A x y) (hA : A ⊆ ↑H.verts) : H.ReachIn A x y := by
  unfold ReachIn at hr ⊢
  induction hr with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih => exact ih.tail ⟨(h.2 _ _).2 ⟨hbc.1, hA hbc.2.1, hA hbc.2.2⟩, hbc.2.1, hbc.2.2⟩

lemma InducedIn.comp_subset {H G : PGraph V} (h : H.InducedIn G) (S : Finset V) (u : V) :
    H.comp S u ⊆ G.comp S u := by
  intro w hw
  rw [H.mem_comp] at hw
  rw [G.mem_comp]
  have hsub : H.verts \ S ⊆ G.verts \ S := Finset.sdiff_subset_sdiff h.1 (subset_refl _)
  exact ⟨hsub hw.1, G.reachIn_mono (Finset.coe_subset.2 hsub) (h.reachIn hw.2)⟩

lemma InducedIn.att_subset {H G : PGraph V} (h : H.InducedIn G) (S : Finset V) (u : V) :
    H.att S u ⊆ G.att S u := by
  intro p hp
  obtain ⟨hpS, w, hw, hwp⟩ := H.mem_att.1 hp
  exact G.mem_att.2 ⟨hpS, w, h.comp_subset S u hw, h.adj hwp⟩

/-- `u` 在 `G - S` 中的分支全在 `H` 中时，分支相同，附着点为原附着点中在 `H` 里的部分。 -/
lemma InducedIn.comp_att_eq {H G : PGraph V} (h : H.InducedIn G) {S : Finset V} {u : V}
    (hu : u ∈ H.verts) (hcomp : ∀ w ∈ G.comp S u, w ∈ H.verts) :
    H.comp S u = G.comp S u ∧ H.att S u = (G.att S u).filter (· ∈ H.verts) := by
  have hc : H.comp S u = G.comp S u := by
    refine Finset.Subset.antisymm (h.comp_subset S u) ?_
    intro w hw
    have hsub : (↑(G.comp S u) : Set V) ⊆ ↑(H.verts \ S) := by
      intro z hz
      exact Finset.mem_sdiff.2 ⟨hcomp z hz, G.not_mem_of_mem_comp hz⟩
    have hr : G.ReachIn ↑(G.comp S u) u w := G.reachIn_comp (G.mem_comp.1 hw).2
    exact H.mem_comp.2 ⟨hsub hw, H.reachIn_mono hsub (h.reachIn_of hr fun z hz => hcomp z hz)⟩
  refine ⟨hc, ?_⟩
  ext p
  rw [Finset.mem_filter, H.mem_att, G.mem_att, hc]
  constructor
  · rintro ⟨hpS, w, hw, hwp⟩
    exact ⟨⟨hpS, w, hw, h.adj hwp⟩, H.adj_mem' hwp⟩
  · rintro ⟨⟨hpS, w, hw, hwp⟩, hpH⟩
    exact ⟨hpS, w, hw, (h.2 w p).2 ⟨hwp, hcomp w hw, hpH⟩⟩

/-- 往 `S` 里加一个不在图中的点，不改变分支与附着点。 -/
lemma comp_att_insert_of_not_mem (G : PGraph V) {S : Finset V} {z : V} (hz : z ∉ G.verts)
    (u : V) : G.comp (insert z S) u = G.comp S u ∧ G.att (insert z S) u = G.att S u := by
  have hv : G.verts \ insert z S = G.verts \ S := by
    ext x; simp only [Finset.mem_sdiff, Finset.mem_insert]
    constructor
    · rintro ⟨hx, hn⟩; exact ⟨hx, fun h => hn (Or.inr h)⟩
    · rintro ⟨hx, hn⟩
      refine ⟨hx, fun h => h.elim (fun e => hz ?_) hn⟩
      rw [← e]; exact hx
  have hc : G.comp (insert z S) u = G.comp S u := by
    unfold comp; rw [hv]
  refine ⟨hc, ?_⟩
  ext p
  rw [G.mem_att, G.mem_att, hc, Finset.mem_insert]
  constructor
  · rintro ⟨hp | hp, w, hw, hwp⟩
    · subst hp; exact absurd (G.adj_mem' hwp) hz
    · exact ⟨hp, w, hw, hwp⟩
  · rintro ⟨hp, h⟩; exact ⟨Or.inr hp, h⟩

/-- 只依赖顶点集与相邻关系。 -/
lemma comp_att_congr {G H : PGraph V} (hv : H.verts = G.verts)
    (ha : ∀ u v, H.adj u v ↔ G.adj u v) (S : Finset V) (u : V) :
    H.comp S u = G.comp S u ∧ H.att S u = G.att S u := by
  have hadj : ∀ A : Set V, H.adjIn A = G.adjIn A := by
    intro A; funext a b; unfold adjIn; rw [ha]
  have hr : ∀ A : Set V, H.ReachIn A = G.ReachIn A := by
    intro A; unfold ReachIn; rw [hadj]
  have hc : H.comp S u = G.comp S u := by
    unfold comp; rw [hv, hr]
  refine ⟨hc, ?_⟩
  ext p
  rw [H.mem_att, G.mem_att, hc]
  simp only [ha]

/-- 顶点集相同、`H` 的边是 `G` 的边：`H` 的分支、附着点含于 `G` 的。 -/
lemma comp_att_subset_of_le {G H : PGraph V} (hv : H.verts = G.verts)
    (ha : ∀ u v, H.adj u v → G.adj u v) (S : Finset V) (u : V) :
    H.comp S u ⊆ G.comp S u ∧ H.att S u ⊆ G.att S u := by
  have hr : ∀ {A : Set V} {x y : V}, H.ReachIn A x y → G.ReachIn A x y := by
    intro A x y h
    unfold ReachIn at h ⊢
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hbc ih => exact ih.tail ⟨ha _ _ hbc.1, hbc.2.1, hbc.2.2⟩
  have hc : H.comp S u ⊆ G.comp S u := by
    intro w hw
    rw [H.mem_comp, hv] at hw
    exact G.mem_comp.2 ⟨hw.1, hr hw.2⟩
  refine ⟨hc, ?_⟩
  intro p hp
  obtain ⟨hpS, w, hw, hwp⟩ := H.mem_att.1 hp
  exact G.mem_att.2 ⟨hpS, w, hc hw, ha _ _ hwp⟩

/-! ## 悬挂部分 -/

/-- `X` 中每点 `y` 在 `X` 内能到的部分只经根 `rt y`（不在 `X` 中）接到 `X` 外。 -/
def HangsOn (G : PGraph V) (X : Set V) (rt : V → V) : Prop :=
  ∀ y ∈ X, rt y ∉ X ∧ ∀ y', G.ReachIn X y y' → ∀ z, G.adj y' z → z ∈ X ∨ z = rt y

/-- 从悬挂部分走出去必经过根。 -/
lemma HangsOn.exit {G : PGraph V} {X : Set V} {rt : V → V} (hX : G.HangsOn X rt) {A : Set V}
    {y v : V} (hy : y ∈ X) (hr : G.ReachIn A y v) (hv : v ∉ X) : G.ReachIn A y (rt y) := by
  have key : ∀ w, G.ReachIn A y w → (w ∈ X ∧ G.ReachIn X y w) ∨ G.ReachIn A y (rt y) := by
    intro w hw
    unfold ReachIn at hw
    induction hw with
    | refl => exact Or.inl ⟨hy, G.reachIn_refl X y⟩
    | @tail b c hyb hbc ih =>
      rcases ih with ⟨hbX, hXb⟩ | h
      · rcases (hX y hy).2 b hXb c hbc.1 with hcX | hc
        · exact Or.inl ⟨hcX, Relation.ReflTransGen.tail hXb ⟨hbc.1, hbX, hcX⟩⟩
        · subst hc; exact Or.inr (Relation.ReflTransGen.tail hyb hbc)
      · exact Or.inr h
  rcases key v hr with ⟨hvX, -⟩ | h
  · exact absurd hvX hv
  · exact h

/-- 去掉悬挂部分：`H` 是 `G` 去掉 `X` 的诱导子图，`S` 与 `X` 不交。`X` 外的点的附着点不变。 -/
theorem HangsOn.att_eq {G H : PGraph V} {X : Set V} {rt : V → V} (hX : G.HangsOn X rt)
    (hH : H.InducedIn G) (hHv : ∀ x ∈ G.verts, x ∈ H.verts ↔ x ∉ X) {S : Finset V}
    (hS : ∀ s ∈ S, s ∉ X) {u : V} (hu : u ∈ H.verts) : G.att S u = H.att S u := by
  have huG : u ∈ G.verts := hH.1 hu
  have huX : u ∉ X := (hHv u huG).1 hu
  -- 沿 `G - S` 的可达做归纳：`X` 外的点在 `H - S` 中可达；`X` 中的点挂在某个可达的 `X` 外的点上
  have key : ∀ y, G.ReachIn ↑(G.verts \ S) u y →
      (y ∉ X ∧ H.ReachIn ↑(H.verts \ S) u y) ∨
      (y ∈ X ∧ ∃ r, r ∉ X ∧ H.ReachIn ↑(H.verts \ S) u r ∧
        ∀ y', G.ReachIn X y y' → ∀ z, G.adj y' z → z ∈ X ∨ z = r) := by
    intro y hy
    unfold ReachIn at hy
    induction hy with
    | refl => exact Or.inl ⟨huX, H.reachIn_refl _ u⟩
    | @tail b c _ hbc ih =>
      have hbG : b ∈ G.verts := (Finset.mem_sdiff.1 hbc.2.1).1
      have hbS : b ∉ S := (Finset.mem_sdiff.1 hbc.2.1).2
      have hcG : c ∈ G.verts := (Finset.mem_sdiff.1 hbc.2.2).1
      have hcS : c ∉ S := (Finset.mem_sdiff.1 hbc.2.2).2
      rcases ih with ⟨hbX, hb⟩ | ⟨hbX, r, hrX, hr, hhang⟩
      · by_cases hcX : c ∈ X
        · right
          refine ⟨hcX, b, hbX, hb, ?_⟩
          obtain ⟨-, hc⟩ := hX c hcX
          have hbrt : b = rt c := by
            rcases hc c (G.reachIn_refl X c) b (G.adj_symm hbc.1) with h | h
            · exact absurd h hbX
            · exact h
          rw [hbrt]; exact hc
        · left
          refine ⟨hcX, ?_⟩
          have hbH : b ∈ H.verts := (hHv b hbG).2 hbX
          have hcH : c ∈ H.verts := (hHv c hcG).2 hcX
          exact Relation.ReflTransGen.tail hb ⟨(hH.2 b c).2 ⟨hbc.1, hbH, hcH⟩,
            Finset.mem_sdiff.2 ⟨hbH, hbS⟩, Finset.mem_sdiff.2 ⟨hcH, hcS⟩⟩
      · rcases hhang b (G.reachIn_refl X b) c hbc.1 with hcX | hcr
        · right
          refine ⟨hcX, r, hrX, hr, ?_⟩
          intro y' hy' z hz
          exact hhang y' (Relation.ReflTransGen.head (show G.adjIn X b c from ⟨hbc.1, hbX, hcX⟩) hy')
            z hz
        · left
          subst hcr
          exact ⟨hrX, hr⟩
  have hA : ∀ w ∈ G.comp S u, w ∉ X → w ∈ H.comp S u := by
    intro w hw hwX
    have hwG := G.mem_verts_of_mem_comp hw
    rcases key w (G.mem_comp.1 hw).2 with ⟨-, h⟩ | ⟨h, -⟩
    · exact H.mem_comp.2 ⟨Finset.mem_sdiff.2 ⟨(hHv w hwG).2 hwX, G.not_mem_of_mem_comp hw⟩, h⟩
    · exact absurd h hwX
  have hBr : ∀ w ∈ G.comp S u, w ∈ X → rt w ∈ G.comp S u := by
    intro w hw hwX
    have hr := hX.exit hwX (G.reachIn_symm (G.mem_comp.1 hw).2) huX
    have hne : w ≠ rt w := fun e => (hX w hwX).1 (by rw [← e]; exact hwX)
    exact G.mem_comp.2 ⟨(G.reachIn_mem_right hr hne).1, G.reachIn_trans (G.mem_comp.1 hw).2 hr⟩
  ext p
  constructor
  · intro hp
    obtain ⟨hpS, w, hw, hwp⟩ := G.mem_att.1 hp
    by_cases hwX : w ∈ X
    · exfalso
      rcases (hX w hwX).2 w (G.reachIn_refl X w) p hwp with h | h
      · exact hS p hpS h
      · subst h; exact G.not_mem_of_mem_comp (hBr w hw hwX) hpS
    · have hwH := hA w hw hwX
      have hpH : p ∈ H.verts := (hHv p (G.adj_mem' hwp)).2 (hS p hpS)
      exact H.mem_att.2 ⟨hpS, w, hwH, (hH.2 w p).2 ⟨hwp, H.mem_verts_of_mem_comp hwH, hpH⟩⟩
  · intro hp; exact hH.att_subset S u hp

/-- `X` 中的点：其分支或只附着于根，或包含根。 -/
theorem HangsOn.att_of_mem {G : PGraph V} {X : Set V} {rt : V → V} (hX : G.HangsOn X rt)
    {S : Finset V} (hS : ∀ s ∈ S, s ∉ X) {u : V} (hu : u ∈ X) :
    G.att S u ⊆ {rt u} ∨ rt u ∈ G.comp S u := by
  by_cases hex : ∃ w ∈ G.comp S u, w ∉ X
  · right
    obtain ⟨w, hw, hwX⟩ := hex
    have hr := hX.exit hu (G.mem_comp.1 hw).2 hwX
    have hne : u ≠ rt u := fun e => (hX u hu).1 (by rw [← e]; exact hu)
    exact G.mem_comp.2 ⟨(G.reachIn_mem_right hr hne).1, hr⟩
  · left
    have hex : ∀ w ∈ G.comp S u, w ∈ X := fun w hw => by_contra fun h => hex ⟨w, hw, h⟩
    intro p hp
    obtain ⟨hpS, w, hw, hwp⟩ := G.mem_att.1 hp
    have hsub : (↑(G.comp S u) : Set V) ⊆ X := fun z hz => hex z hz
    have hr : G.ReachIn X u w := G.reachIn_mono hsub (G.reachIn_comp (G.mem_comp.1 hw).2)
    rcases (hX u hu).2 w hr p hwp with h | h
    · exact absurd h (hS p hpS)
    · exact Finset.mem_singleton.2 h

theorem HangsOn.isTutte {G H : PGraph V} {X : Set V} {rt : V → V} (hX : G.HangsOn X rt)
    (hH : H.InducedIn G) (hHv : ∀ x ∈ G.verts, x ∈ H.verts ↔ x ∉ X) {S : Finset V}
    (hS : ∀ s ∈ S, s ∉ X) (hT : H.IsTutte S) : G.IsTutte S := by
  intro u hu
  have huG := (Finset.mem_sdiff.1 hu).1
  have huS := (Finset.mem_sdiff.1 hu).2
  by_cases huX : u ∈ X
  · rcases hX.att_of_mem hS huX with h | h
    · exact le_trans (Finset.card_le_card h) (by simp)
    · have hrX : rt u ∉ X := (hX u huX).1
      have hrG := G.mem_verts_of_mem_comp h
      have hrH : rt u ∈ H.verts := (hHv _ hrG).2 hrX
      rw [← G.att_eq_of_mem h, hX.att_eq hH hHv hS hrH]
      exact hT _ (Finset.mem_sdiff.2 ⟨hrH, G.not_mem_of_mem_comp h⟩)
  · have huH : u ∈ H.verts := (hHv u huG).2 huX
    rw [hX.att_eq hH hHv hS huH]
    exact hT u (Finset.mem_sdiff.2 ⟨huH, huS⟩)

theorem HangsOn.controls {G H : PGraph V} {X : Set V} {rt : V → V} (hX : G.HangsOn X rt)
    (hH : H.InducedIn G) (hHv : ∀ x ∈ G.verts, x ∈ H.verts ↔ x ∉ X) {S : Finset V}
    (hS : ∀ s ∈ S, s ∉ X) {Y Y' : Set V} (hC : H.Controls S Y')
    (hY : ∀ y ∈ Y, y ∉ X → y ∈ Y' ∨ y ∈ S) (hYr : ∀ y ∈ Y, y ∈ X → rt y ∈ Y' ∨ rt y ∈ S) :
    G.Controls S Y := by
  rw [G.controls_iff]
  rw [H.controls_iff] at hC
  intro x hxY hx
  have hxG := (Finset.mem_sdiff.1 hx).1
  have hxS := (Finset.mem_sdiff.1 hx).2
  by_cases hxX : x ∈ X
  · rcases hX.att_of_mem hS hxX with h | h
    · exact le_trans (Finset.card_le_card h) (by simp)
    · have hrX : rt x ∉ X := (hX x hxX).1
      have hrG := G.mem_verts_of_mem_comp h
      have hrS := G.not_mem_of_mem_comp h
      have hrH : rt x ∈ H.verts := (hHv _ hrG).2 hrX
      have hrY : rt x ∈ Y' := (hYr x hxY hxX).resolve_right hrS
      rw [← G.att_eq_of_mem h, hX.att_eq hH hHv hS hrH]
      exact hC _ hrY (Finset.mem_sdiff.2 ⟨hrH, hrS⟩)
  · have hxH : x ∈ H.verts := (hHv x hxG).2 hxX
    have hxY' : x ∈ Y' := (hY x hxY hxX).resolve_right hxS
    rw [hX.att_eq hH hHv hS hxH]
    exact hC x hxY' (Finset.mem_sdiff.2 ⟨hxH, hxS⟩)

/-! ## 面的合并 -/

/-- `Merged` 可以换起点。 -/
lemma merged_trans {G : PGraph V} (D : G.SubData) {u0 v0 a b c d : V}
    (h1 : G.Merged D u0 v0 a b) (h2 : G.Merged D a b c d) : G.Merged D u0 v0 c d := by
  induction h2 with
  | base => exact h1
  | step _ ih => exact Merged.step ih
  | cross _ hK ih => exact Merged.cross ih hK

/-- `ReachIn` 的最后一步：`x ≠ y` 时 `y` 有一个在 `A` 中、与之相邻的点。 -/
lemma reachIn_last_adj {G : PGraph V} {A : Set V} {x y : V} (h : G.ReachIn A x y) (hxy : x ≠ y) :
    ∃ w, G.adj w y ∧ w ∈ A ∧ y ∈ A := by
  unfold ReachIn at h
  cases h with
  | refl => exact absurd rfl hxy
  | tail _ hbc => exact ⟨_, hbc.1, hbc.2.1, hbc.2.2⟩

end PGraph

namespace PDisc

variable {V : Type*} {n : ℕ}

/-! ## 接线的基本事实 -/

section

variable {D : PDisc V n} {P : Pairing n} (L : D.Linkage P)

lemma Linkage.t_mem_path (i : Fin n) : D.t i ∈ L.path i := by
  exact (L.isPath i).first_mem

lemma Linkage.mem_sel {x : V} : x ∈ L.sel ↔ ∃ i, x ∈ L.path i := by
  unfold Linkage.sel; simp

lemma Linkage.t_mem_sel (i : Fin n) : D.t i ∈ L.sel := by
  exact L.mem_sel.2 ⟨i, L.t_mem_path i⟩

lemma Linkage.t_mem_S (i : Fin n) : D.t i ∈ L.S := by
  exact Finset.mem_insert_of_mem (L.t_mem_sel i)

lemma Linkage.ω_mem_S : D.ω ∈ L.S := by
  exact Finset.mem_insert_self _ _

lemma Linkage.ω_not_mem_sel : D.ω ∉ L.sel := by
  intro h
  obtain ⟨i, hi⟩ := L.mem_sel.1 h
  exact L.avoid i hi

lemma Linkage.mem_S {x : V} : x ∈ L.S ↔ x = D.ω ∨ x ∈ L.sel := by
  exact Finset.mem_insert

lemma Linkage.sel_verts {x : V} (hx : x ∈ L.sel) : x ∈ D.Γ.verts := by
  obtain ⟨i, hi⟩ := L.mem_sel.1 hx
  exact (L.isPath i).mem_verts hi

lemma Linkage.S_verts {x : V} (hx : x ∈ L.S) : x ∈ D.Γ.verts := by
  rcases L.mem_S.1 hx with rfl | h
  · exact D.ω_mem
  · exact L.sel_verts h

/-- `ω` 的邻点都已选中，所以 `ω` 不是任何分支的附着点。 -/
lemma Linkage.ω_not_mem_att (u : V) : D.ω ∉ D.Γ.att L.S u := by
  intro h
  obtain ⟨-, w, hw, hwω⟩ := D.Γ.mem_att.1 h
  obtain ⟨i, rfl⟩ := D.t_all w (D.Γ.adj_symm hwω)
  exact D.Γ.not_mem_of_mem_comp hw (L.t_mem_S i)

lemma Linkage.path_fixed {i : Fin n} (h : P.π i = i) : L.path i = [D.t i] := by
  have h' := L.isPath i
  rw [h] at h'
  exact h'.eq_singleton

/-- 不同对的路不交（取 `Disjoint` 的点形式）。 -/
lemma Linkage.not_mem_of_mem {i j : Fin n} (hji : j ≠ i) (hjπ : j ≠ P.π i) {x : V}
    (hx : x ∈ L.path i) : x ∉ L.path j := by
  exact fun hj => L.disj i j hji hjπ hx hj

end

/-- 接线照搬到同 `ω`、同端点、图更大的盘上。 -/
def Linkage.transfer {D₁ D₂ : PDisc V n} {P : Pairing n} (L : D₁.Linkage P) (hω : D₁.ω = D₂.ω)
    (ht : ∀ i, D₁.t i = D₂.t i) (hΓ : D₁.Γ.InducedIn D₂.Γ) : D₂.Linkage P where
  path := L.path
  isPath i := by
    have h := hΓ.isPathFT (L.isPath i)
    simpa only [ht] using h
  symm := L.symm
  avoid i := by rw [← hω]; exact L.avoid i
  disj := L.disj

lemma Linkage.transfer_sel {D₁ D₂ : PDisc V n} {P : Pairing n} (L : D₁.Linkage P)
    (hω : D₁.ω = D₂.ω) (ht : ∀ i, D₁.t i = D₂.t i) (hΓ : D₁.Γ.InducedIn D₂.Γ) :
    (L.transfer hω ht hΓ).sel = L.sel := rfl

lemma Linkage.transfer_S {D₁ D₂ : PDisc V n} {P : Pairing n} (L : D₁.Linkage P)
    (hω : D₁.ω = D₂.ω) (ht : ∀ i, D₁.t i = D₂.t i) (hΓ : D₁.Γ.InducedIn D₂.Γ) :
    (L.transfer hω ht hΓ).S = L.S := by
  unfold Linkage.S
  rw [Linkage.transfer_sel, hω]

/-- 接线限制到包含其全部点的诱导子盘上。 -/
def Linkage.restrictTo {D₁ D₂ : PDisc V n} {P : Pairing n} (L : D₂.Linkage P) (hω : D₁.ω = D₂.ω)
    (ht : ∀ i, D₁.t i = D₂.t i) (hΓ : D₁.Γ.InducedIn D₂.Γ)
    (hW : ∀ i, ∀ x ∈ L.path i, x ∈ D₁.Γ.verts) : D₁.Linkage P where
  path := L.path
  isPath i := by
    have h := hΓ.isPathFT_of (L.isPath i) (hW i)
    simpa only [ht] using h
  symm := L.symm
  avoid i := by rw [hω]; exact L.avoid i
  disj := L.disj

lemma Linkage.restrictTo_S {D₁ D₂ : PDisc V n} {P : Pairing n} (L : D₂.Linkage P)
    (hω : D₁.ω = D₂.ω) (ht : ∀ i, D₁.t i = D₂.t i) (hΓ : D₁.Γ.InducedIn D₂.Γ)
    (hW : ∀ i, ∀ x ∈ L.path i, x ∈ D₁.Γ.verts) : (L.restrictTo hω ht hΓ hW).S = L.S := by
  have hs : (L.restrictTo hω ht hΓ hW).sel = L.sel := rfl
  unfold Linkage.S
  rw [hs, hω]

/-- 子盘的图是诱导子图。 -/
lemma sub_inducedIn (D : PDisc V n) (W : Finset V) (hW : W ⊆ D.Γ.verts) (hω : D.ω ∈ W) {m : ℕ}
    (hm : 0 < m) (hmn : m ≤ n) (ht : ∀ i : Fin n, D.t i ∈ W ↔ (i : ℕ) < m) :
    (D.sub W hW hω hm hmn ht).Γ.InducedIn D.Γ := by
  exact D.Γ.inducedIn_restrict (D.subData W hW) fun _ _ h hu hv => ⟨h, hu, hv⟩

@[simp] lemma sub_verts (D : PDisc V n) (W : Finset V) (hW : W ⊆ D.Γ.verts) (hω : D.ω ∈ W) {m : ℕ}
    (hm : 0 < m) (hmn : m ≤ n) (ht : ∀ i : Fin n, D.t i ∈ W ↔ (i : ℕ) < m) :
    (D.sub W hW hω hm hmn ht).Γ.verts = W := rfl

@[simp] lemma sub_ω (D : PDisc V n) (W : Finset V) (hW : W ⊆ D.Γ.verts) (hω : D.ω ∈ W) {m : ℕ}
    (hm : 0 < m) (hmn : m ≤ n) (ht : ∀ i : Fin n, D.t i ∈ W ↔ (i : ℕ) < m) :
    (D.sub W hW hω hm hmn ht).ω = D.ω := rfl

@[simp] lemma sub_t (D : PDisc V n) (W : Finset V) (hW : W ⊆ D.Γ.verts) (hω : D.ω ∈ W) {m : ℕ}
    (hm : 0 < m) (hmn : m ≤ n) (ht : ∀ i : Fin n, D.t i ∈ W ↔ (i : ℕ) < m) (j : Fin m) :
    (D.sub W hW hω hm hmn ht).t j = D.t (Fin.castLE hmn j) := rfl

end PDisc

end GNW
