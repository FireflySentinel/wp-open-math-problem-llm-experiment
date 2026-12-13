module

public import GNW.DiscPG

@[expose] public section

/-!
# 2.5 的覆盖（PDisc 版）

* `GNW.dspans_fourConn_core`（纯图论）：四连通图 `G` 中，非空点集 `Z` 在 `Z` 之外的邻点都落在至多三点的
  集合 `N` 中，则 `Z` 之外不可能有 4 个不同的顶点。
* `GNW.PGraph.dspans_cover`：平面图 `Γ` 中的 Tutte 集 `S`（`Γ - S` 的每个分支至多三个附着点），投影
  `p : V → V0` 到四连通图 `G`。若每个未选点 `v` 在 `G` 中的每个邻点都是 `v` 在 `Γ` 中某个邻点的投影，且每个
  分支的投影之外至少有 4 个原顶点，则 `Γ` 的顶点全在 `S` 中。分支 `C` 的投影记 `Z`：`Z` 之外的邻点都是附着点
  的投影（至多三个），四连通给出矛盾。
* `GNW.PDisc.Linkage.spans_of_fourConn`：盘的 Tutte 接线版（`S = L.S`）；
  `spans_of_fourConn'`：分支外的 4 个原顶点统一给出（没有未选点投影到它们）；
  `mem_path_of_spans`：覆盖后每个非 `ω` 的盘点都在某条接线路上。
-/

open Classical

namespace GNW

/-- 在 `G.induce Nᶜ` 中可达，而性质 `Q` 沿 `Nᶜ` 内的边保持，则 `Q` 从起点传到终点。 -/
lemma dspans_reach_closed {V0 : Type*} (G : SimpleGraph V0) (N : Set V0) (Q : V0 → Prop)
    (hstep : ∀ x y, x ∉ N → y ∉ N → G.Adj x y → Q x → Q y)
    {a b : ↥Nᶜ} (h : (G.induce Nᶜ).Reachable a b) (ha : Q a.1) : Q b.1 := by
  rw [SimpleGraph.reachable_iff_reflTransGen] at h
  induction h with
  | refl => exact ha
  | @tail b c _ hbc ih => exact hstep b.1 c.1 b.2 c.2 hbc ih

/-- 四连通图中，非空点集 `Z` 在 `Z` 之外的邻点都落在至多三点的集合 `N` 中，则 `Z` 之外不可能有
4 个不同的顶点。 -/
theorem dspans_fourConn_core {V0 : Type*} (G : SimpleGraph V0) (hG : G.IsKVertexConnected 4)
    (Z N : Set V0) (hN : N.encard ≤ 3) (hZN : ∀ z ∈ Z, ∀ u, G.Adj z u → u ∈ Z ∨ u ∈ N)
    {z0 : V0} (hz0 : z0 ∈ Z) (T : Finset V0) (hT4 : 4 ≤ T.card) (hTZ : ∀ u ∈ T, u ∉ Z) :
    False := by
  have hN' : (N \ Z).encard ≤ 3 := (Set.encard_le_encard Set.sdiff_subset).trans hN
  have h34 : (3 : ℕ∞) < ((4 : ℕ) : ℕ∞) := by
    exact_mod_cast (show (3 : ℕ) < 4 by norm_num)
  have hconn := hG.2 (N \ Z) (lt_of_le_of_lt hN' h34)
  obtain ⟨u0, hu0T, hu0N⟩ : ∃ u0 ∈ T, u0 ∉ N \ Z := by
    by_contra hcon
    push Not at hcon
    have hsub : (↑T : Set V0) ⊆ N \ Z := fun u hu => hcon u (Finset.mem_coe.1 hu)
    have h1 : (T.card : ℕ∞) ≤ 3 := by
      rw [← Set.encard_coe_eq_coe_finsetCard]
      exact (Set.encard_le_encard hsub).trans hN'
    have h3 : T.card ≤ 3 := by exact_mod_cast h1
    omega
  have hz0N : z0 ∉ N \ Z := fun h => h.2 hz0
  have hreach := hconn.preconnected (⟨z0, hz0N⟩ : ↥(N \ Z)ᶜ) ⟨u0, hu0N⟩
  refine hTZ u0 hu0T (dspans_reach_closed G (N \ Z) (· ∈ Z) ?_ hreach hz0)
  intro x y _ hy hxy hx
  rcases hZN x hx y hxy with h | h
  · exact h
  · by_contra hyZ
    exact hy ⟨h, hyZ⟩

namespace PGraph

variable {V : Type*} (Γ : PGraph V)

lemma dspans_mem_comp_self {S : Finset V} {v : V} (hv : v ∈ Γ.verts) (hvS : v ∉ S) :
    v ∈ Γ.comp S v :=
  Finset.mem_filter.2 ⟨Finset.mem_sdiff.2 ⟨hv, hvS⟩, Relation.ReflTransGen.refl⟩

lemma dspans_comp_verts {S : Finset V} {v w : V} (hw : w ∈ Γ.comp S v) :
    w ∈ Γ.verts ∧ w ∉ S :=
  Finset.mem_sdiff.1 (Finset.mem_filter.1 hw).1

lemma dspans_comp_step {S : Finset V} {v w x : V} (hw : w ∈ Γ.comp S v) (hx : x ∈ Γ.verts)
    (hxS : x ∉ S) (hadj : Γ.adj w x) : x ∈ Γ.comp S v := by
  have hx' : x ∈ Γ.verts \ S := Finset.mem_sdiff.2 ⟨hx, hxS⟩
  obtain ⟨hw', hreach⟩ := Finset.mem_filter.1 hw
  exact Finset.mem_filter.2 ⟨hx', Relation.ReflTransGen.tail hreach
    ⟨hadj, Finset.mem_coe.2 hw', Finset.mem_coe.2 hx'⟩⟩

/-- **2.5 的覆盖（PGraph 版）**。`S` 是 Tutte 集，`p : V → V0` 投影到四连通图 `G`。每个未选点 `v` 在 `G`
中的每个邻点都是 `v` 在 `Γ` 中某个邻点的投影；每个 `Γ - S` 分支的投影之外至少有 4 个原顶点。
则 `Γ` 的顶点全在 `S` 中。 -/
theorem dspans_cover {V0 : Type*} (G : SimpleGraph V0) (hG : G.IsKVertexConnected 4)
    (S : Finset V) (hT : Γ.IsTutte S) (p : V → V0)
    (hlift : ∀ v ∈ Γ.verts, v ∉ S → ∀ u, G.Adj (p v) u → ∃ w, Γ.adj v w ∧ p w = u)
    (hbig : ∀ v ∈ Γ.verts, v ∉ S →
      ∃ T : Finset V0, 4 ≤ T.card ∧ ∀ u ∈ T, ∀ w ∈ Γ.comp S v, p w ≠ u) :
    ∀ v ∈ Γ.verts, v ∈ S := by
  intro v hv
  by_contra hvS
  obtain ⟨T, hT4, hTZ⟩ := hbig v hv hvS
  have hA : (Γ.att S v).card ≤ 3 := hT v (Finset.mem_sdiff.2 ⟨hv, hvS⟩)
  refine dspans_fourConn_core G hG (p '' ↑(Γ.comp S v)) (p '' ↑(Γ.att S v)) ?_ ?_
    ⟨v, Finset.mem_coe.2 (Γ.dspans_mem_comp_self hv hvS), rfl⟩ T hT4 ?_
  · calc (p '' ↑(Γ.att S v)).encard ≤ (↑(Γ.att S v) : Set V).encard := Set.encard_image_le p _
      _ = ((Γ.att S v).card : ℕ∞) := Set.encard_coe_eq_coe_finsetCard _
      _ ≤ 3 := by exact_mod_cast hA
  · rintro z ⟨w, hwC, rfl⟩ u hadj
    have hwC' : w ∈ Γ.comp S v := Finset.mem_coe.1 hwC
    obtain ⟨hwv, hwS⟩ := Γ.dspans_comp_verts hwC'
    obtain ⟨x, hwx, rfl⟩ := hlift w hwv hwS u hadj
    by_cases hxS : x ∈ S
    · exact Or.inr ⟨x, Finset.mem_coe.2 (Finset.mem_filter.2 ⟨hxS, w, hwC', hwx⟩), rfl⟩
    · exact Or.inl ⟨x, Finset.mem_coe.2 (Γ.dspans_comp_step hwC' (Γ.adj_mem' hwx) hxS hwx), rfl⟩
  · rintro u hu ⟨w, hwC, hpw⟩
    exact hTZ u hu w (Finset.mem_coe.1 hwC) hpw

end PGraph

namespace PDisc

variable {V : Type*} {n : ℕ} {D : PDisc V n}

/-- **2.5 的覆盖（PDisc 版）**。`L` 是 Tutte 接线，`p : V → V0` 把盘点投影到四连通图 `G`。每个未选盘点 `v`
（`v ∈ D.Γ.verts`、`v ∉ L.S`）在 `G` 中的每个邻点都是 `v` 在 `D.Γ` 中某个邻点的投影；每个遗漏分支
`D.Γ.comp L.S v` 的投影之外至少有 4 个原顶点。则 `L` 覆盖全盘：盘的每个点都在 `L.S` 中。 -/
theorem Linkage.spans_of_fourConn {P : Pairing n} (L : D.Linkage P) (hT : L.IsTutte)
    {V0 : Type*} (G : SimpleGraph V0) (hG : G.IsKVertexConnected 4) (p : V → V0)
    (hlift : ∀ v ∈ D.Γ.verts, v ∉ L.S → ∀ u, G.Adj (p v) u → ∃ w, D.Γ.adj v w ∧ p w = u)
    (hbig : ∀ v ∈ D.Γ.verts, v ∉ L.S →
      ∃ T : Finset V0, 4 ≤ T.card ∧ ∀ u ∈ T, ∀ w ∈ D.Γ.comp L.S v, p w ≠ u) :
    ∀ v ∈ D.Γ.verts, v ∈ L.S :=
  D.Γ.dspans_cover G hG L.S hT p hlift hbig

/-- **2.5 的覆盖**，分支外的 4 个原顶点统一给出：`T` 中至少 4 个原顶点，没有未选盘点投影到 `T` 中。 -/
theorem Linkage.spans_of_fourConn' {P : Pairing n} (L : D.Linkage P) (hT : L.IsTutte)
    {V0 : Type*} (G : SimpleGraph V0) (hG : G.IsKVertexConnected 4) (p : V → V0)
    (hlift : ∀ v ∈ D.Γ.verts, v ∉ L.S → ∀ u, G.Adj (p v) u → ∃ w, D.Γ.adj v w ∧ p w = u)
    (T : Finset V0) (hT4 : 4 ≤ T.card) (hTout : ∀ w ∈ D.Γ.verts, w ∉ L.S → p w ∉ T) :
    ∀ v ∈ D.Γ.verts, v ∈ L.S :=
  L.spans_of_fourConn hT G hG p hlift fun _ _ _ => ⟨T, hT4, fun u hu w hw h => by
    obtain ⟨hwv, hwS⟩ := D.Γ.dspans_comp_verts hw
    exact hTout w hwv hwS (h ▸ hu)⟩

/-- 覆盖全盘以后，每个非 `ω` 的盘点都在某条接线路上。 -/
theorem Linkage.mem_path_of_spans {P : Pairing n} (L : D.Linkage P)
    (h : ∀ v ∈ D.Γ.verts, v ∈ L.S) : ∀ v ∈ D.Γ.verts, v ≠ D.ω → ∃ i, v ∈ L.path i := by
  intro v hv hvω
  have hS := h v hv
  unfold Linkage.S at hS
  rcases Finset.mem_insert.1 hS with h1 | h1
  · exact absurd h1 hvω
  · unfold Linkage.sel at h1
    obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.1 h1
    exact ⟨i, List.mem_toFinset.1 hi⟩

end PDisc

end GNW
