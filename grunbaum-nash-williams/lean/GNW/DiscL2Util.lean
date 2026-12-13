module

public import GNW.DiscL2Core
public import GNW.DiscLemma1Base

@[expose] public section

/-!
# 引理 2 的组合工具（陈述；证明见本文件）

* `outerPath'`：把 `outerPath` 的结论打包成 `OuterSpec` 与 `OuterSide`。
* `OuterSpec.restrictOld`：叶以外的见证路避开 `Q` 与 `Pd`，限制到旧盘 `E.old` 上。
* `ExtData.noFree_old`：旧盘没有游离分支（旋转保持没有游离分支用 `GNW.DiscLemma1Base` 的 `noFree_rotate D k h`）。
* `OuterSpec.lift`：`E.D`（去掉悬挂部分的盘）上的接线搬回原盘 `D`：Tutte、受控、标记都保留。
* `ExtData.first_unique`、`ExtData.last_unique`：第一条、最后一条接边唯一。
* `ExtData.connOn_of_reach`：旧端点在避开 `Q` 的旧图中两两连通时，旧图连通。
* `Linkage.leaf_avoid_t`：叶路不经过其余端点。
-/

open Classical

namespace GNW

namespace PGraph

variable {V : Type*}

/-! ## 悬挂部分的辅助事实 -/

/-- 悬挂部分中的点 `y` 与外面的点 `z` 相邻时，`y` 那一块只经 `z` 接出去。 -/
lemma HangsOn.l2u_hang_of_adj {G : PGraph V} {X : Set V} {rt : V → V} (hX : G.HangsOn X rt) {y z : V}
    (hy : y ∈ X) (hz : z ∉ X) (hadj : G.adj y z) :
    ∀ y', G.ReachIn X y y' → ∀ w, G.adj y' w → w ∈ X ∨ w = z := by
  obtain ⟨-, h⟩ := hX y hy
  have e : z = rt y := (h y (G.reachIn_refl X y) z hadj).resolve_left hz
  rw [e]; exact h

/-- 沿悬挂部分内的相邻传过去。 -/
lemma l2u_hang_prop {G : PGraph V} {X : Set V} {b c r : V} (hc : c ∈ X) (hb : b ∈ X)
    (hadj : G.adj b c) (hH : ∀ y', G.ReachIn X b y' → ∀ w, G.adj y' w → w ∈ X ∨ w = r) :
    ∀ y', G.ReachIn X c y' → ∀ w, G.adj y' w → w ∈ X ∨ w = r := by
  intro y' hy' w hw
  exact hH y' (Relation.ReflTransGen.head (show G.adjIn X b c from ⟨hadj, hb, hc⟩) hy') w hw

/-- 根唯一：悬挂部分真的接到外面时，满足悬挂条件的点就是 `rt y`。 -/
lemma HangsOn.l2u_root_eq {G : PGraph V} {X : Set V} {rt : V → V} (hX : G.HangsOn X rt) {y y' z r : V}
    (hy : y ∈ X) (hH : ∀ y', G.ReachIn X y y' → ∀ w, G.adj y' w → w ∈ X ∨ w = r)
    (hyy' : G.ReachIn X y y') (hz : G.adj y' z) (hzX : z ∉ X) : r = rt y := by
  have h1 := (hH y' hyy' z hz).resolve_left hzX
  have h2 := ((hX y hy).2 y' hyy' z hz).resolve_left hzX
  exact h1.symm.trans h2

/-- 从 `X` 中的点能走到 `X` 外时，`X` 内能到的部分有一条连到 `X` 外的边。 -/
lemma l2u_exit {G : PGraph V} {X A : Set V} {y v : V} (hy : y ∈ X) (hr : G.ReachIn A y v)
    (hv : v ∉ X) : ∃ y' z, G.ReachIn X y y' ∧ G.adj y' z ∧ z ∉ X := by
  have key : ∀ w, G.ReachIn A y w → (w ∈ X ∧ G.ReachIn X y w) ∨
      ∃ y' z, G.ReachIn X y y' ∧ G.adj y' z ∧ z ∉ X := by
    intro w hw
    unfold ReachIn at hw
    induction hw with
    | refl => exact Or.inl ⟨hy, G.reachIn_refl X y⟩
    | @tail b c _ hbc ih =>
      rcases ih with ⟨hbX, hb⟩ | h
      · by_cases hcX : c ∈ X
        · exact Or.inl ⟨hcX, Relation.ReflTransGen.tail hb ⟨hbc.1, hbX, hcX⟩⟩
        · exact Or.inr ⟨b, c, hb, hbc.1, hcX⟩
      · exact Or.inr h
  rcases key v hr with ⟨hvX, -⟩ | h
  · exact absurd hvX hv
  · exact h

/-- 去掉悬挂部分后，`X` 外两点间的可达仍在（绕过悬挂部分）。 -/
lemma HangsOn.l2u_reach_out {G H : PGraph V} {X : Set V} {rt : V → V} (hX : G.HangsOn X rt)
    (hH : H.InducedIn G) (hHv : ∀ x ∈ G.verts, x ∈ H.verts ↔ x ∉ X) {A : Set V} {u y : V}
    (hu : u ∉ X) (hr : G.ReachIn A u y) (hy : y ∉ X) : H.ReachIn {z | z ∈ A ∧ z ∉ X} u y := by
  have key : ∀ w, G.ReachIn A u w → (w ∉ X ∧ H.ReachIn {z | z ∈ A ∧ z ∉ X} u w) ∨
      (w ∈ X ∧ ∃ r, r ∉ X ∧ H.ReachIn {z | z ∈ A ∧ z ∉ X} u r ∧
        ∀ y', G.ReachIn X w y' → ∀ z, G.adj y' z → z ∈ X ∨ z = r) := by
    intro w hw
    unfold ReachIn at hw
    induction hw with
    | refl => exact Or.inl ⟨hu, H.reachIn_refl _ u⟩
    | @tail b c _ hbc ih =>
      obtain ⟨hbcadj, hbA, hcA⟩ := hbc
      rcases ih with ⟨hbX, hb⟩ | ⟨hbX, r, hrX, hr, hH'⟩
      · by_cases hcX : c ∈ X
        · exact Or.inr ⟨hcX, b, hbX, hb, hX.l2u_hang_of_adj hcX hbX (G.adj_symm hbcadj)⟩
        · left
          have hbH : b ∈ H.verts := (hHv b (G.adj_mem hbcadj)).2 hbX
          have hcH : c ∈ H.verts := (hHv c (G.adj_mem' hbcadj)).2 hcX
          exact ⟨hcX, Relation.ReflTransGen.tail hb
            ⟨(hH.2 b c).2 ⟨hbcadj, hbH, hcH⟩, ⟨hbA, hbX⟩, ⟨hcA, hcX⟩⟩⟩
      · rcases hH' b (G.reachIn_refl X b) c hbcadj with hcX | hcr
        · exact Or.inr ⟨hcX, r, hrX, hr, l2u_hang_prop hcX hbX hbcadj hH'⟩
        · left
          rw [hcr]
          exact ⟨hrX, hr⟩
  rcases key y hr with ⟨-, h⟩ | ⟨h, -⟩
  · exact h
  · exact absurd h hy

/-- 合并面上走到悬挂部分时，先经过它的根：根是某个 `Merged` 半边的头。 -/
lemma HangsOn.l2u_merged_root {G : PGraph V} {X : Set V} {rt : V → V} (hX : G.HangsOn X rt)
    (SD : G.SubData) {u0 v0 : V} (h0 : G.adj u0 v0) (hv0 : v0 ∉ X) {a b : V}
    (h : G.Merged SD u0 v0 a b) (hb : b ∈ X) :
    ∃ r u', r ∉ X ∧ G.Merged SD u0 v0 u' r ∧
      ∀ y', G.ReachIn X b y' → ∀ z, G.adj y' z → z ∈ X ∨ z = r := by
  revert hb
  induction h with
  | base => intro hb; exact absurd hb hv0
  | @step a b h ih =>
    intro hc
    have hab : G.adj a b := G.merged_adj SD h0 h
    have hbc : G.adj b (G.rot b a) := G.rot_adj (G.adj_symm hab)
    by_cases hb : b ∈ X
    · obtain ⟨r, u', hr, hM, hH⟩ := ih hb
      exact ⟨r, u', hr, hM, l2u_hang_prop hc hb hbc hH⟩
    · exact ⟨b, a, hb, h, hX.l2u_hang_of_adj hc hb (G.adj_symm hbc)⟩
  | @cross a b h _ ih =>
    intro ha
    have hab : G.adj a b := G.merged_adj SD h0 h
    by_cases hb : b ∈ X
    · obtain ⟨r, u', hr, hM, hH⟩ := ih hb
      exact ⟨r, u', hr, hM, l2u_hang_prop ha hb (G.adj_symm hab) hH⟩
    · exact ⟨b, a, hb, h, hX.l2u_hang_of_adj ha hb hab⟩

end PGraph

namespace PDisc

variable {V : Type*}

theorem outerPath' {m : ℕ} (hm : 1 ≤ m) (D : PDisc V (m + 2)) (hfree : D.NoFree) {Wp : List V}
    (hW : D.Γ.IsPathFT Wp (D.t ⟨m, by omega⟩) (D.t ⟨m + 1, by omega⟩)) (hWω : D.ω ∉ Wp)
    (hWt : ∀ i : Fin (m + 2), (i : ℕ) < m → D.t i ∉ Wp) :
    ∃ (Pd : Finset V) (E : ExtData V m), OuterSpec D Pd E ∧ OuterSide D Pd E Wp := by
  obtain ⟨Pd, E, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := outerPath hm D hfree hW hWω hWt
  exact ⟨Pd, E, ⟨h1, h2, h3, h4, h5, h6, h8, h9⟩, h7⟩

private lemma l2u_extendLast_val {m : ℕ} (P : Pairing m) (i : Fin (m + 2)) (hi : (i : ℕ) < m) :
    ((P.extendLast.π i : Fin (m + 2)) : ℕ) < m := by
  have e : i = Fin.castLE (by omega) (⟨i, hi⟩ : Fin m) := Fin.ext rfl
  rw [e, Pairing.extendLast_lt]
  simp

private lemma l2u_hmi {m : ℕ} (P : Pairing m) (i : Fin (m + 2)) (hi : (i : ℕ) < m) :
    (⟨m, by omega⟩ : Fin (m + 2)) ≠ i ∧ (⟨m, by omega⟩ : Fin (m + 2)) ≠ P.extendLast.π i := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have h1 : m = (i : ℕ) := congrArg Fin.val h
    omega
  · have h1 : m = ((P.extendLast.π i : Fin (m + 2)) : ℕ) := congrArg Fin.val h
    have h2 := l2u_extendLast_val P i hi
    omega

/-- 叶路不经过其余端点。 -/
lemma Linkage.leaf_avoid_t {m : ℕ} {D : PDisc V (m + 2)} {π' : Pairing m}
    (L : D.Linkage π'.extendLast) (i : Fin (m + 2)) (hi : (i : ℕ) < m) :
    D.t i ∉ L.path ⟨m, by omega⟩ :=
  L.not_mem_of_mem (l2u_hmi π' i hi).1 (l2u_hmi π' i hi).2 (L.t_mem_path i)

section outer

variable {m : ℕ} {D : PDisc V (m + 2)} {Pd : Finset V} {E : ExtData V m}

lemma OuterSpec.l2u_verts (hO : OuterSpec D Pd E) (x : V) :
    x ∈ E.D.Γ.verts ↔ x ∈ D.Γ.verts ∧ x ∉ Pd := by
  rw [hO.hΓ]; exact Finset.mem_sdiff

lemma OuterSpec.l2u_adj (hO : OuterSpec D Pd E) (u v : V) :
    E.D.Γ.adj u v ↔ D.Γ.adj u v ∧ u ∉ Pd ∧ v ∉ Pd := by
  rw [hO.hΓ]
  show D.Γ.adj u v ∧ u ∈ D.Γ.verts \ Pd ∧ v ∈ D.Γ.verts \ Pd ↔ _
  constructor
  · rintro ⟨h, hu, hv⟩; exact ⟨h, (Finset.mem_sdiff.1 hu).2, (Finset.mem_sdiff.1 hv).2⟩
  · rintro ⟨h, hu, hv⟩
    exact ⟨h, Finset.mem_sdiff.2 ⟨D.Γ.adj_mem h, hu⟩, Finset.mem_sdiff.2 ⟨D.Γ.adj_mem' h, hv⟩⟩

lemma OuterSpec.l2u_induced (hO : OuterSpec D Pd E) : E.D.Γ.InducedIn D.Γ := by
  refine ⟨fun x hx => ((hO.l2u_verts x).1 hx).1, fun u v => ?_⟩
  rw [hO.l2u_adj, hO.l2u_verts, hO.l2u_verts]
  constructor
  · rintro ⟨h, hu, hv⟩; exact ⟨h, ⟨D.Γ.adj_mem h, hu⟩, ⟨D.Γ.adj_mem' h, hv⟩⟩
  · rintro ⟨h, ⟨-, hu⟩, ⟨-, hv⟩⟩; exact ⟨h, hu, hv⟩

lemma OuterSpec.l2u_hHv (hO : OuterSpec D Pd E) :
    ∀ x ∈ D.Γ.verts, x ∈ E.D.Γ.verts ↔ x ∉ (↑Pd : Set V) := fun x hx =>
  ⟨fun h => ((hO.l2u_verts x).1 h).2, fun h => (hO.l2u_verts x).2 ⟨hx, h⟩⟩

/-- 悬挂部分挂在 `Q` 上。 -/
lemma OuterSpec.l2u_hangs (hO : OuterSpec D Pd E) :
    ∃ rt : V → V, D.Γ.HangsOn (↑Pd : Set V) rt ∧ ∀ y ∈ Pd, rt y ∈ E.Q := by
  obtain ⟨rt, hrt⟩ : ∃ rt : V → V, ∀ y ∈ Pd, rt y ∈ E.Q ∧ ∀ y', D.ReachOff {z | z ∈ E.Q} y y' →
      y' ∈ Pd ∧ ∀ z, D.Γ.adj y' z → z ∈ Pd ∨ z = rt y := by
    refine ⟨fun y => if h : y ∈ Pd then Classical.choose (hO.hroot y h) else y, fun y hy => ?_⟩
    dsimp only
    simp only [hy, ↓reduceDIte]
    exact Classical.choose_spec (hO.hroot y hy)
  refine ⟨rt, ?_, fun y hy => (hrt y hy).1⟩
  intro y hy
  obtain ⟨hq, hP⟩ := hrt y hy
  refine ⟨fun h => (hO.hPd _ h).2.2 hq, fun y' hr z hz => (hP y' ?_).2 z hz⟩
  refine D.Γ.reachIn_mono ?_ hr
  intro w hw
  exact ⟨(hO.hPd w hw).1, (hO.hPd w hw).2.1, (hO.hPd w hw).2.2⟩

/-- `E.D` 也没有游离分支（在 `E.D` 中避开 `ω` 连到某个端点）。 -/
lemma OuterSpec.l2u_reach (hO : OuterSpec D Pd E) (hfree : D.NoFree) {x : V}
    (hx : x ∈ D.Γ.verts) (hxP : x ∉ Pd) (hxω : x ≠ D.ω) :
    ∃ i, E.D.Γ.ReachIn {z | z ∈ E.D.Γ.verts ∧ z ≠ D.ω} (D.t i) x := by
  obtain ⟨rt, hhang, -⟩ := hO.l2u_hangs
  obtain ⟨i, hi⟩ := hfree x hx hxω
  refine ⟨i, ?_⟩
  have hi' : D.Γ.ReachIn {z | z ∈ D.Γ.verts ∧ z ≠ D.ω ∧ z ∉ (∅ : Set V)} (D.t i) x := hi
  have h := hhang.l2u_reach_out hO.l2u_induced hO.l2u_hHv (hO.hPdt i) hi' hxP
  refine E.D.Γ.reachIn_mono ?_ h
  rintro z ⟨⟨hz1, hz2, -⟩, hz3⟩
  exact ⟨(hO.l2u_verts z).2 ⟨hz1, hz3⟩, hz2⟩

/-- 原盘第 `c` 段合并面上、不在悬挂部分中的点，在 `E.D` 的第 `c` 段上露出。 -/
lemma OuterSpec.l2u_seg_of_merged (hO : OuterSpec D Pd E) (hfree : D.NoFree) (c : Fin (m + 2))
    {u x : V}
    (hM : D.Γ.Merged (D.subData (D.Γ.verts \ Pd) Finset.sdiff_subset) (D.t c) D.ω u x)
    (hxP : x ∉ Pd) (hxω : x ≠ D.ω) : x ∈ E.D.seg c := by
  have h0 : D.Γ.adj (D.t c) D.ω := D.Γ.adj_symm (D.t_adj c)
  have hxv : x ∈ D.Γ.verts := D.Γ.adj_mem' (D.Γ.merged_adj _ h0 hM)
  have hωP : D.ω ∉ Pd := fun h => (hO.hPd _ h).2.1 rfl
  obtain ⟨i, hi⟩ := hO.l2u_reach hfree hxv hxP hxω
  have hti := E.D.t_adj i
  have htc := E.D.t_adj c
  rw [hO.hω, hO.ht] at hti htc
  have hxdeg : ∃ w, E.D.Γ.adj x w := by
    by_cases hxi : D.t i = x
    · rw [hxi] at hti
      exact ⟨D.ω, E.D.Γ.adj_symm hti⟩
    · obtain ⟨w, hw, -, -⟩ := PGraph.reachIn_last_adj hi hxi
      exact ⟨w, E.D.Γ.adj_symm hw⟩
  have hconn : E.D.Γ.ReachIn ↑E.D.Γ.verts (D.t c) x := by
    refine E.D.Γ.reachIn_trans
      (E.D.Γ.reachIn_of_adj (E.D.Γ.adj_symm htc) (E.D.Γ.adj_mem' htc) (E.D.Γ.adj_mem htc)) ?_
    refine E.D.Γ.reachIn_trans
      (E.D.Γ.reachIn_of_adj hti (E.D.Γ.adj_mem hti) (E.D.Γ.adj_mem' hti)) ?_
    exact E.D.Γ.reachIn_mono (fun z hz => hz.1) hi
  refine ⟨by rw [hO.hω]; exact hxω, ?_⟩
  show E.D.Γ.OnFace (E.D.t c) E.D.ω x
  rw [hO.ht, hO.hω]
  rw [hO.hΓ] at hconn hxdeg ⊢
  exact D.Γ.merged_onFace _ h0
    ⟨h0, Finset.mem_sdiff.2 ⟨D.Γ.adj_mem h0, hO.hPdt _⟩, Finset.mem_sdiff.2 ⟨D.ω_mem, hωP⟩⟩
    PGraph.Merged.base hM (Finset.mem_sdiff.2 ⟨hxv, hxP⟩) hxdeg hconn

end outer

/-- 叶以外的见证路避开 `Q` 与 `Pd`，限制成旧盘上的接线。 -/
theorem OuterSpec.restrictOld {m : ℕ} {D : PDisc V (m + 2)} {Pd : Finset V} {E : ExtData V m}
    (hO : OuterSpec D Pd E) {π' : Pairing m} (L : D.Linkage π'.extendLast)
    (hS : OuterSide D Pd E (L.path ⟨m, by omega⟩)) :
    ∃ P : E.old.Linkage π', ∀ i : Fin m, P.path i = L.path (Fin.castLE (by omega) i) := by
  have hEv := hO.l2u_verts
  have hEind := hO.l2u_induced
  /- 旧路都在旧图中 -/
  have hold : ∀ i : Fin m, ∀ x ∈ L.path (Fin.castLE (by omega) i), x ∈ E.Lset := by
    intro i
    have hiim : ((Fin.castLE (by omega) i : Fin (m + 2)) : ℕ) < m := i.isLt
    have hA0 : ∀ y ∈ L.path (Fin.castLE (by omega) i),
        y ∈ {z | z ∈ D.Γ.verts ∧ z ≠ D.ω ∧ z ∉ {z | z ∈ L.path ⟨m, by omega⟩}} := by
      intro y hy
      refine ⟨(L.isPath _).mem_verts hy, fun h => L.avoid _ (h ▸ hy), ?_⟩
      exact L.not_mem_of_mem (l2u_hmi π' _ hiim).1 (l2u_hmi π' _ hiim).2 hy
    have hnQP : ∀ y ∈ L.path (Fin.castLE (by omega) i), y ∉ E.Q ∧ y ∉ Pd := by
      intro y hy
      have hr : D.ReachOff {z | z ∈ L.path ⟨m, by omega⟩} (D.t (Fin.castLE (by omega) i)) y :=
        PGraph.peel_reach_prefix (L.isPath _) hy hA0
      have hyW : y ∉ L.path ⟨m, by omega⟩ := (hA0 y hy).2.2
      refine ⟨fun hq => ?_, fun hp => ?_⟩
      · rcases hS y (Or.inl hq) with h | h
        · exact hyW h
        · exact h _ hiim hr
      · rcases hS y (Or.inr hp) with h | h
        · exact hyW h
        · exact h _ hiim hr
    intro x hx
    have hr : D.Γ.ReachIn {z | z ∈ E.D.Γ.verts ∧ z ≠ E.D.ω ∧ z ∉ {z | z ∈ E.Q}}
        (D.t (Fin.castLE (by omega) i)) x :=
      PGraph.peel_reach_prefix (L.isPath _) hx fun y hy =>
        ⟨(hEv y).2 ⟨(L.isPath _).mem_verts hy, (hnQP y hy).2⟩,
          by rw [hO.hω]; exact fun h => L.avoid _ (h ▸ hy), (hnQP y hy).1⟩
    have hr' := hEind.reachIn_of hr (fun z hz => hz.1)
    rw [← hO.ht] at hr'
    exact E.peel_mem_Lset.2 ⟨(hEv x).2 ⟨(L.isPath _).mem_verts hx, (hnQP x hx).2⟩,
      by rw [hO.hω]; exact fun h => L.avoid _ (h ▸ hx), (hnQP x hx).1, _, hiim, hr'⟩
  /- 限制到旧盘 -/
  have hOD : E.old.Γ.InducedIn D.Γ := E.peel_old_inducedIn.trans hEind
  have hot : ∀ i : Fin m, E.old.t i = D.t (Fin.castLE (by omega) i) := by
    intro i; show E.D.t _ = _; rw [hO.ht]
  exact ⟨{ path := fun i => L.path (Fin.castLE (by omega) i)
           isPath := fun i => by
             rw [hot, hot]
             have h := L.isPath (Fin.castLE (by omega) i)
             rw [Pairing.extendLast_lt] at h
             exact hOD.isPathFT_of h fun z hz => E.peel_mem_W.2 (Or.inr (hold i z hz))
           symm := fun i => by
             have h := L.symm (Fin.castLE (by omega) i)
             rw [Pairing.extendLast_lt] at h
             exact h
           avoid := fun i => by
             show E.D.ω ∉ _
             rw [hO.hω]; exact L.avoid _
           disj := fun i j hji hjπ => by
             refine L.disj (Fin.castLE (by omega) i) (Fin.castLE (by omega) j) ?_ ?_
             · exact fun h => hji (Fin.castLE_injective _ h)
             · rw [Pairing.extendLast_lt]; exact fun h => hjπ (Fin.castLE_injective _ h) },
    fun i => rfl⟩

/-- 旧盘没有游离分支。 -/
theorem _root_.GNW.ExtData.noFree_old {m : ℕ} (E : ExtData V m) : E.old.NoFree :=
  E.peel_old_noFree

/-- `E.D` 上的接线搬回原盘：Tutte、各段受控、以及“位置的点已选则该标记已选或只有一个附着点”。 -/
theorem OuterSpec.lift {m : ℕ} {D : PDisc V (m + 2)} {Pd : Finset V} {E : ExtData V m}
    (hO : OuterSpec D Pd E) (hfree : D.NoFree) {π : Pairing (m + 2)} (L : E.D.Linkage π) :
    ∃ L' : D.Linkage π, (∀ i, L'.path i = L.path i) ∧ L'.sel = L.sel ∧
      (L.IsTutte → L'.IsTutte) ∧ (∀ c, L.Ctrl c → L'.Ctrl c) ∧
      (∀ x k, PosOf D Pd E x k → E.qi k ∈ L.sel → x ∈ L'.sel ∨ (D.Γ.att L'.S x).card ≤ 1) := by
  have hEv := hO.l2u_verts
  have hEind := hO.l2u_induced
  have hHv := hO.l2u_hHv
  obtain ⟨rt, hhang, hrtQ⟩ := hO.l2u_hangs
  let L' : D.Linkage π := L.transfer hO.hω (fun i => by rw [hO.ht]) hEind
  have hL'S : L'.S = L.S := Linkage.transfer_S L hO.hω _ hEind
  have hSPd : ∀ s ∈ L.S, s ∉ (↑Pd : Set V) := fun s hs => ((hEv s).1 (L.S_verts hs)).2
  have hωP : D.ω ∉ Pd := fun h => (hO.hPd _ h).2.1 rfl
  refine ⟨L', fun i => rfl, rfl, ?_, ?_, ?_⟩
  · intro hT
    have hT' : E.D.Γ.IsTutte L.S := hT
    show D.Γ.IsTutte L'.S
    rw [hL'S]
    exact hhang.isTutte hEind hHv hSPd hT'
  · intro c hC
    have hC' : E.D.Γ.Controls L.S (E.D.seg c) := hC
    show D.Γ.Controls L'.S (D.seg c)
    rw [hL'S]
    have h0 : D.Γ.adj (D.t c) D.ω := D.Γ.adj_symm (D.t_adj c)
    refine hhang.controls hEind hHv hSPd hC' ?_ ?_
    · intro y hy hyP
      obtain ⟨hyω, hyf⟩ := hy
      obtain ⟨u, hu⟩ :=
        D.Γ.onFace_merged (D.subData (D.Γ.verts \ Pd) Finset.sdiff_subset) h0 hyf
      exact Or.inl (hO.l2u_seg_of_merged hfree c hu hyP hyω)
    · intro y hy hyP
      obtain ⟨hyω, hyf⟩ := hy
      have hyP' : y ∈ Pd := hyP
      obtain ⟨u, hu⟩ :=
        D.Γ.onFace_merged (D.subData (D.Γ.verts \ Pd) Finset.sdiff_subset) h0 hyf
      obtain ⟨r, u', hrP, hM, hH⟩ := hhang.l2u_merged_root _ h0 (fun h => hωP h) hu hyP
      obtain ⟨i, hi⟩ := hfree y (hO.hPd y hyP').1 hyω
      obtain ⟨y', z, hyy', hy'z, hzP⟩ :=
        PGraph.l2u_exit hyP (D.Γ.reachIn_symm hi) (fun h => hO.hPdt i h)
      have hr : r = rt y := hhang.l2u_root_eq hyP hH hyy' hy'z hzP
      have hrω : r ≠ D.ω := by
        intro h
        apply E.hQω
        rw [hO.hω, ← h, hr]
        exact hrtQ y hyP'
      left
      rw [← hr]
      exact hO.l2u_seg_of_merged hfree c hM hrP hrω
  · intro x k hx hk
    rcases hx.2 with hq | ⟨hxP, hroot'⟩
    · left; rw [← hq]; exact hk
    · right
      have hqS : E.qi k ∈ L'.S := L'.mem_S.2 (Or.inr hk)
      have hR : ∀ w, D.Γ.ReachIn ↑(D.Γ.verts \ L'.S) x w → D.ReachOff {z | z ∈ E.Q} x w := by
        intro w hw
        unfold PGraph.ReachIn at hw
        induction hw with
        | refl => exact D.Γ.reachIn_refl _ _
        | @tail b c _ hbc ih =>
          obtain ⟨hbP, hbadj⟩ := hroot' b ih
          have hcS : c ∉ L'.S := (Finset.mem_sdiff.1 hbc.2.2).2
          rcases hbadj c hbc.1 with hcP | hcq
          · have hbA := hO.hPd b hbP
            have hcA := hO.hPd c hcP
            exact D.Γ.reachIn_trans ih (D.Γ.reachIn_of_adj hbc.1
              (show b ∈ {z | z ∈ D.Γ.verts ∧ z ≠ D.ω ∧ z ∉ {z | z ∈ E.Q}} from hbA)
              (show c ∈ {z | z ∈ D.Γ.verts ∧ z ≠ D.ω ∧ z ∉ {z | z ∈ E.Q}} from hcA))
          · exact (hcS (by rw [hcq]; exact hqS)).elim
      have hsub : D.Γ.att L'.S x ⊆ {E.qi k} := by
        intro p hp
        obtain ⟨hpS, w, hw, hwp⟩ := D.Γ.mem_att.1 hp
        obtain ⟨-, hwadj⟩ := hroot' w (hR w (D.Γ.mem_comp.1 hw).2)
        rcases hwadj p hwp with hpP | hpq
        · rw [hL'S] at hpS
          exact absurd hpP (hSPd p hpS)
        · exact Finset.mem_singleton.2 hpq
      exact (Finset.card_le_card hsub).trans (by simp)

end PDisc

namespace ExtData

variable {V : Type*} {m : ℕ} (E : ExtData V m)

/-- 第一条接边唯一。 -/
theorem first_unique' {k0 k k' : ℕ} {w w' : V} (h : E.First k0 k w) (h' : E.First k0 k' w') :
    k = k' ∧ w = w' := by
  rcases E.attLt_trichotomy h.1 h'.1 with h1 | h2 | h3
  · exact absurd h1 (h'.2.2 k w h.1 h.2.1)
  · exact h2
  · exact absurd h3 (h.2.2 k' w' h'.1 h'.2.1)

/-- 最后一条接边唯一。 -/
theorem last_unique {k k' : ℕ} {w w' : V} (h : E.Last k w) (h' : E.Last k' w') :
    k = k' ∧ w = w' := by
  rcases E.attLt_trichotomy h.1 h'.1 with h1 | h2 | h3
  · exact absurd h1 (h.2 k' w' h'.1)
  · exact h2
  · exact absurd h3 (h'.2 k w h.1)

/-- 旧端点在避开 `Q` 与 `ω` 的盘图中都连到第 `0` 个端点时，旧图连通。 -/
theorem connOn_of_reach (h : ∀ s : Fin (m + 2), (s : ℕ) < m →
    E.D.ReachOff {z | z ∈ E.Q} (E.D.t ⟨0, by omega⟩) (E.D.t s)) :
    E.D.Γ.ConnOn (E.Lset : Set V) := by
  have hm := E.hm
  have key : ∀ i : Fin (m + 2), (i : ℕ) < m → ∀ x, E.D.ReachOff {z | z ∈ E.Q} (E.D.t i) x →
      E.D.Γ.ReachIn (E.Lset : Set V) (E.D.t i) x := by
    intro i hi x hx
    refine PGraph.peel_reachIn_of_forall hx fun w hw => ?_
    have hti : E.D.t i ∈ {z | z ∈ E.D.Γ.verts ∧ z ≠ E.D.ω ∧ z ∉ {z | z ∈ E.Q}} :=
      ⟨E.D.Γ.adj_mem' (E.D.t_adj i), (E.D.Γ.adj_ne (E.D.t_adj i)).symm, E.hQt i hi⟩
    have hwA := E.D.Γ.reachIn_mem_of_mem hw hti
    exact E.peel_mem_Lset.2 ⟨hwA.1, hwA.2.1, hwA.2.2, i, hi, hw⟩
  intro x hx y hy
  obtain ⟨-, -, -, i, hi, hxi⟩ := E.peel_mem_Lset.1 hx
  obtain ⟨-, -, -, j, hj, hyj⟩ := E.peel_mem_Lset.1 hy
  have h0 : ((⟨0, by omega⟩ : Fin (m + 2)) : ℕ) < m := by show 0 < m; omega
  have hi0 := key _ h0 _ (h i hi)
  have hj0 := key _ h0 _ (h j hj)
  exact E.D.Γ.reachIn_trans (E.D.Γ.reachIn_symm (key i hi x hxi))
    (E.D.Γ.reachIn_trans (E.D.Γ.reachIn_symm hi0) (E.D.Γ.reachIn_trans hj0 (key j hj y hyj)))

end ExtData

end GNW
