module

public import GNW.Embedding

@[expose] public section

/-!
# 行上的有向图与改接（PROOF.md 5.1）

直接在环面地图（任意 `CMap`）上写，不用普覆。电压 `ω : D → ℤ × ℤ`，一组半边的类就是 `∑ ω`。

* `IsFamily A`：两两不交的有向圈组（每个顶点处尾为它的 `A` 半边至多一条，头为它的与尾为它的
  一样多，`d ∈ A` 时 `α d ∉ A`）。圈组可以不覆盖全部顶点。
* 节点 `M.Node = D ⊕ M.Vertex`：`inl d`（`d ∈ A`）是间隙，`inr v`（`v` 不在 `A` 上）是占位节点。
  `vIn A v`（`v⁻`）与 `vOut A v`（`v⁺`）。
* 弧 `M.Arc`：起点、标号、终点。`IsArc A`：无标号弧 `v⁻ → v⁺`，或标号为 `e` 的弧
  `(vert e)⁻ → (head e)⁺`。一步的类 `arcCls ω a` = 起点电压 + 标号电压。
* 闭途径 `IsClosedWalk`（弧的列表，首尾相接），节点两两不同的闭途径 `IsSimpleClosedWalk`。
* 改接 `rewire A L`；两个圈组之间的弧 `arcAB A B v`；闭途径分解。
-/

open Equiv Function

namespace GNW

namespace CMap

section Defs

variable {D : Type*} (M : CMap D)

/-- 节点：`inl d` 是间隙，`inr v` 是占位节点。 -/
abbrev Node := D ⊕ M.Vertex

/-- 有向图 `D` 的一步：起点、标号（无标号为 `none`）、终点。 -/
structure Arc where
  src : M.Node
  lab : Option D
  tgt : M.Node

end Defs

variable {D : Type*} [Fintype D] [DecidableEq D] (M : CMap D)

instance : DecidableEq M.Arc := fun a b =>
  decidable_of_iff (a.src = b.src ∧ a.lab = b.lab ∧ a.tgt = b.tgt) (by
    cases a; cases b; simp)

/-! ## 圈组 -/

/-- 两两不交的有向圈组：每个顶点处尾为它的半边至多一条，头为它的半边数等于尾为它的半边数，
且 `d ∈ A` 时 `α d ∉ A`。 -/
structure IsFamily (A : Finset D) : Prop where
  out_le : ∀ v, (A.filter fun d => M.vert d = v).card ≤ 1
  in_eq_out : ∀ v, (A.filter fun d => M.head d = v).card = (A.filter fun d => M.vert d = v).card
  α_not_mem : ∀ d ∈ A, M.α d ∉ A

/-- 节点：间隙 `inl d` 要求 `d ∈ A`，占位节点 `inr v` 要求 `v` 不在 `A` 上。 -/
def IsNode (A : Finset D) : M.Node → Prop
  | Sum.inl d => d ∈ A
  | Sum.inr v => ∀ d ∈ A, M.vert d ≠ v

open Classical in
/-- `v⁻`：`A` 中头为 `v` 的半边；`v` 不在 `A` 上时为 `v` 的占位节点。 -/
noncomputable def vIn (A : Finset D) (v : M.Vertex) : M.Node :=
  if h : ∃ d ∈ A, M.head d = v then Sum.inl (Classical.choose h) else Sum.inr v

open Classical in
/-- `v⁺`：`A` 中尾为 `v` 的半边；`v` 不在 `A` 上时为 `v` 的占位节点。 -/
noncomputable def vOut (A : Finset D) (v : M.Vertex) : M.Node :=
  if h : ∃ d ∈ A, M.vert d = v then Sum.inl (Classical.choose h) else Sum.inr v

/-- 有向图 `D` 的弧：每个顶点 `v` 的无标号弧 `v⁻ → v⁺`，每个半边 `e` 的标号弧
`(vert e)⁻ → (head e)⁺`。 -/
def IsArc (A : Finset D) (a : M.Arc) : Prop :=
  (∃ v, a = ⟨M.vIn A v, none, M.vOut A v⟩) ∨
    (∃ e, a = ⟨M.vIn A (M.vert e), some e, M.vOut A (M.head e)⟩)

/-- 节点的电压：间隙 `d` 为 `ω d`，占位节点为 `0`。 -/
def nodeVolt (ω : D → ℤ × ℤ) : M.Node → ℤ × ℤ
  | Sum.inl d => ω d
  | Sum.inr _ => 0

/-- 标号的电压：标号 `e` 为 `ω e`，无标号为 `0`。 -/
def labVolt (ω : D → ℤ × ℤ) : Option D → ℤ × ℤ
  | none => 0
  | some e => ω e

/-- 一步的类：起点节点的电压加上标号的电压。 -/
def arcCls (ω : D → ℤ × ℤ) (a : M.Arc) : ℤ × ℤ := M.nodeVolt ω a.src + labVolt ω a.lab

/-- 一串弧的类之和。 -/
def walkCls (ω : D → ℤ × ℤ) (W : List M.Arc) : ℤ × ℤ := (W.map (M.arcCls ω)).sum

/-- 有向闭途径：非空、每步是弧、第 `i` 步的终点是第 `i+1` 步（循环）的起点。 -/
structure IsClosedWalk (A : Finset D) (W : List M.Arc) : Prop where
  ne_nil : W ≠ []
  arc : ∀ a ∈ W, M.IsArc A a
  chain : W.map Arc.tgt = (W.rotate 1).map Arc.src

/-- 节点两两不同的有向闭途径。 -/
structure IsSimpleClosedWalk (A : Finset D) (W : List M.Arc) : Prop extends M.IsClosedWalk A W where
  nodup : (W.map Arc.src).Nodup

/-! ## 圈组的基本性质 -/

namespace IsFamily

variable {M} {A : Finset D} (hA : M.IsFamily A)
include hA

lemma out_unique {d d' : D} (hd : d ∈ A) (hd' : d' ∈ A) (h : M.vert d = M.vert d') : d = d' :=
  Finset.card_le_one.1 (hA.out_le (M.vert d)) d (by simp [hd]) d' (by simp [hd', h])

lemma in_le (v : M.Vertex) : (A.filter fun d => M.head d = v).card ≤ 1 :=
  (hA.in_eq_out v).trans_le (hA.out_le v)

lemma in_unique {d d' : D} (hd : d ∈ A) (hd' : d' ∈ A) (h : M.head d = M.head d') : d = d' :=
  Finset.card_le_one.1 (hA.in_le (M.head d)) d (by simp [hd]) d' (by simp [hd', h])

/-- 在 `A` 上：有头为 `v` 的半边当且仅当有尾为 `v` 的半边。 -/
lemma exists_head_iff (v : M.Vertex) : (∃ d ∈ A, M.head d = v) ↔ (∃ d ∈ A, M.vert d = v) := by
  have h := hA.in_eq_out v
  constructor
  · rintro ⟨d, hd, rfl⟩
    have : 0 < (A.filter fun d' => M.head d' = M.head d).card :=
      Finset.card_pos.2 ⟨d, by simp [hd]⟩
    rw [h] at this
    obtain ⟨d', hd'⟩ := Finset.card_pos.1 this
    exact ⟨d', (Finset.mem_filter.1 hd').1, (Finset.mem_filter.1 hd').2⟩
  · rintro ⟨d, hd, rfl⟩
    have : 0 < (A.filter fun d' => M.vert d' = M.vert d).card :=
      Finset.card_pos.2 ⟨d, by simp [hd]⟩
    rw [← h] at this
    obtain ⟨d', hd'⟩ := Finset.card_pos.1 this
    exact ⟨d', (Finset.mem_filter.1 hd').1, (Finset.mem_filter.1 hd').2⟩

end IsFamily

variable {M}

lemma vIn_spec {A : Finset D} {v : M.Vertex} {d : D} (h : M.vIn A v = Sum.inl d) :
    d ∈ A ∧ M.head d = v := by
  unfold vIn at h
  by_cases h1 : ∃ d ∈ A, M.head d = v
  · simp only [h1, ↓reduceDIte, Sum.inl.injEq] at h
    subst h
    exact Classical.choose_spec h1
  · simp only [h1, ↓reduceDIte, reduceCtorEq] at h

lemma vOut_spec {A : Finset D} {v : M.Vertex} {d : D} (h : M.vOut A v = Sum.inl d) :
    d ∈ A ∧ M.vert d = v := by
  unfold vOut at h
  by_cases h1 : ∃ d ∈ A, M.vert d = v
  · simp only [h1, ↓reduceDIte, Sum.inl.injEq] at h
    subst h
    exact Classical.choose_spec h1
  · simp only [h1, ↓reduceDIte, reduceCtorEq] at h

lemma vIn_eq_inr {A : Finset D} {v u : M.Vertex} (h : M.vIn A v = Sum.inr u) :
    u = v ∧ ∀ d ∈ A, M.head d ≠ v := by
  unfold vIn at h
  by_cases h1 : ∃ d ∈ A, M.head d = v
  · simp only [h1, ↓reduceDIte, reduceCtorEq] at h
  · simp only [h1, ↓reduceDIte, Sum.inr.injEq] at h
    subst h
    exact ⟨rfl, fun d hd hdv => h1 ⟨d, hd, hdv⟩⟩

lemma vOut_eq_inr {A : Finset D} {v u : M.Vertex} (h : M.vOut A v = Sum.inr u) :
    u = v ∧ ∀ d ∈ A, M.vert d ≠ v := by
  unfold vOut at h
  by_cases h1 : ∃ d ∈ A, M.vert d = v
  · simp only [h1, ↓reduceDIte, reduceCtorEq] at h
  · simp only [h1, ↓reduceDIte, Sum.inr.injEq] at h
    subst h
    exact ⟨rfl, fun d hd hdv => h1 ⟨d, hd, hdv⟩⟩

lemma vIn_injective (A : Finset D) : Injective (M.vIn A) := by
  intro v v' h
  rcases hv : M.vIn A v with d | u
  · rw [hv] at h
    rw [← (vIn_spec hv).2, ← (vIn_spec h.symm).2]
  · rw [hv] at h
    rw [← (vIn_eq_inr hv).1, (vIn_eq_inr h.symm).1]

lemma vOut_injective (A : Finset D) : Injective (M.vOut A) := by
  intro v v' h
  rcases hv : M.vOut A v with d | u
  · rw [hv] at h
    rw [← (vOut_spec hv).2, ← (vOut_spec h.symm).2]
  · rw [hv] at h
    rw [← (vOut_eq_inr hv).1, (vOut_eq_inr h.symm).1]

lemma vIn_of_not {A : Finset D} {v : M.Vertex} (h : ∀ d ∈ A, M.head d ≠ v) :
    M.vIn A v = Sum.inr v := by
  unfold vIn
  have h1 : ¬ ∃ d ∈ A, M.head d = v := fun ⟨d, hd, hdv⟩ => h d hd hdv
  simp only [h1, ↓reduceDIte]

lemma vOut_of_not {A : Finset D} {v : M.Vertex} (h : ∀ d ∈ A, M.vert d ≠ v) :
    M.vOut A v = Sum.inr v := by
  unfold vOut
  have h1 : ¬ ∃ d ∈ A, M.vert d = v := fun ⟨d, hd, hdv⟩ => h d hd hdv
  simp only [h1, ↓reduceDIte]

namespace IsFamily

variable {A : Finset D} (hA : M.IsFamily A)
include hA

lemma vIn_head {d : D} (hd : d ∈ A) : M.vIn A (M.head d) = Sum.inl d := by
  have h : ∃ d' ∈ A, M.head d' = M.head d := ⟨d, hd, rfl⟩
  unfold vIn
  simp only [h, ↓reduceDIte, Sum.inl.injEq]
  exact hA.in_unique (Classical.choose_spec h).1 hd (Classical.choose_spec h).2

lemma vOut_vert {d : D} (hd : d ∈ A) : M.vOut A (M.vert d) = Sum.inl d := by
  have h : ∃ d' ∈ A, M.vert d' = M.vert d := ⟨d, hd, rfl⟩
  unfold vOut
  simp only [h, ↓reduceDIte, Sum.inl.injEq]
  exact hA.out_unique (Classical.choose_spec h).1 hd (Classical.choose_spec h).2

lemma vIn_eq_inl_iff {v : M.Vertex} {d : D} : M.vIn A v = Sum.inl d ↔ d ∈ A ∧ M.head d = v := by
  constructor
  · exact vIn_spec
  · rintro ⟨hd, rfl⟩; exact hA.vIn_head hd

lemma vOut_eq_inl_iff {v : M.Vertex} {d : D} : M.vOut A v = Sum.inl d ↔ d ∈ A ∧ M.vert d = v := by
  constructor
  · exact vOut_spec
  · rintro ⟨hd, rfl⟩; exact hA.vOut_vert hd

/-- `v` 不在 `A` 上时 `v⁻ = v⁺ = ` 占位节点。 -/
lemma vIn_eq_inr_iff {v : M.Vertex} : M.vIn A v = Sum.inr v ↔ ∀ d ∈ A, M.vert d ≠ v := by
  constructor
  · intro h d hd hdv
    have := (vIn_eq_inr h).2
    obtain ⟨d', hd', h'⟩ := (hA.exists_head_iff v).2 ⟨d, hd, hdv⟩
    exact this d' hd' h'
  · intro h
    apply vIn_of_not
    intro d hd hdv
    obtain ⟨d', hd', h'⟩ := (hA.exists_head_iff v).1 ⟨d, hd, hdv⟩
    exact h d' hd' h'

omit hA in
lemma vOut_eq_inr_iff {v : M.Vertex} : M.vOut A v = Sum.inr v ↔ ∀ d ∈ A, M.vert d ≠ v := by
  constructor
  · exact fun h => (vOut_eq_inr h).2
  · exact vOut_of_not

lemma vIn_eq_inr_iff_vOut {v : M.Vertex} : M.vIn A v = Sum.inr v ↔ M.vOut A v = Sum.inr v := by
  rw [hA.vIn_eq_inr_iff, vOut_eq_inr_iff]

lemma isNode_vIn (v : M.Vertex) : M.IsNode A (M.vIn A v) := by
  rcases h : M.vIn A v with d | u
  · exact (vIn_spec h).1
  · obtain ⟨rfl, -⟩ := vIn_eq_inr h
    exact (hA.vIn_eq_inr_iff).1 h

omit hA in
lemma isNode_vOut (v : M.Vertex) : M.IsNode A (M.vOut A v) := by
  rcases h : M.vOut A v with d | u
  · exact (vOut_spec h).1
  · obtain ⟨rfl, h2⟩ := vOut_eq_inr h
    exact h2

/-- 每个节点都是某个 `v⁻`。 -/
lemma exists_vIn {x : M.Node} (hx : M.IsNode A x) : ∃ v, M.vIn A v = x := by
  rcases x with d | v
  · exact ⟨M.head d, hA.vIn_head hx⟩
  · exact ⟨v, (hA.vIn_eq_inr_iff).2 hx⟩

/-- 每个节点都是某个 `v⁺`。 -/
lemma exists_vOut {x : M.Node} (hx : M.IsNode A x) : ∃ v, M.vOut A v = x := by
  rcases x with d | v
  · exact ⟨M.vert d, hA.vOut_vert hx⟩
  · exact ⟨v, vOut_eq_inr_iff.2 hx⟩

end IsFamily

/-! ## 闭途径的基本性质 -/

omit [Fintype D] [DecidableEq D] in
lemma walkCls_append (ω : D → ℤ × ℤ) (W W' : List M.Arc) :
    M.walkCls ω (W ++ W') = M.walkCls ω W + M.walkCls ω W' := by
  simp [walkCls]

omit [Fintype D] [DecidableEq D] in
lemma walkCls_perm (ω : D → ℤ × ℤ) {W W' : List M.Arc} (h : W.Perm W') :
    M.walkCls ω W = M.walkCls ω W' :=
  (h.map _).sum_eq

omit [Fintype D] [DecidableEq D] in
lemma walkCls_flatten (ω : D → ℤ × ℤ) (Ws : List (List M.Arc)) :
    M.walkCls ω Ws.flatten = (Ws.map (M.walkCls ω)).sum := by
  induction Ws with
  | nil => simp [walkCls]
  | cons W Ws ih => simp [walkCls_append, ih]

/-- 闭途径的终点序列是起点序列的一个排列。 -/
lemma IsClosedWalk.tgt_perm {A : Finset D} {W : List M.Arc} (hW : M.IsClosedWalk A W) :
    (W.map Arc.tgt).Perm (W.map Arc.src) := by
  rw [hW.chain, List.map_rotate]
  exact List.rotate_perm _ _

/-! ## 改接（第 3 项） -/

variable (M)

/-- 沿弧组 `L` 改接：去掉 `L` 经过的间隙，插入各标号 `e` 的反向 `α e`（还没去掉二圈）。 -/
def rewire0 (A : Finset D) (L : List M.Arc) : Finset D :=
  Finset.univ.filter fun d =>
    (d ∈ A ∧ Sum.inl d ∉ L.map Arc.src) ∨ some (M.α d) ∈ L.map Arc.lab

/-- 改接后再去掉所有同时含 `d` 与 `α d` 的对。 -/
def rewire (A : Finset D) (L : List M.Arc) : Finset D :=
  (M.rewire0 A L).filter fun d => M.α d ∉ M.rewire0 A L

variable {M}

/-! ### 改接的辅助引理（命名空间 `DigraphAux`） -/

namespace DigraphAux

/-- 由“出边唯一、入边唯一、有出边当且仅当有入边、不含反向对”得到圈组。 -/
lemma isFamily_of {X : Finset D}
    (hout : ∀ d ∈ X, ∀ d' ∈ X, M.vert d = M.vert d' → d = d')
    (hin : ∀ d ∈ X, ∀ d' ∈ X, M.head d = M.head d' → d = d')
    (hex : ∀ v, (∃ d ∈ X, M.vert d = v) ↔ (∃ d ∈ X, M.head d = v))
    (hα : ∀ d ∈ X, M.α d ∉ X) : M.IsFamily X := by
  have h2 : ∀ v, (X.filter fun d => M.vert d = v).card ≤ 1 := by
    intro v
    rw [Finset.card_le_one]
    intro d hd d' hd'
    rw [Finset.mem_filter] at hd hd'
    exact hout d hd.1 d' hd'.1 (hd.2.trans hd'.2.symm)
  refine ⟨h2, ?_, hα⟩
  intro v
  have h1 : (X.filter fun d => M.head d = v).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro d hd d' hd'
    rw [Finset.mem_filter] at hd hd'
    exact hin d hd.1 d' hd'.1 (hd.2.trans hd'.2.symm)
  have h3 : (X.filter fun d => M.head d = v).Nonempty ↔
      (X.filter fun d => M.vert d = v).Nonempty := by
    rw [Finset.filter_nonempty_iff, Finset.filter_nonempty_iff]
    exact (hex v).symm
  rw [← Finset.card_pos, ← Finset.card_pos] at h3
  have := h2 v
  omega

/-- 去掉同时含 `d` 与 `α d` 的对以后仍满足上面的条件，从而是圈组。 -/
lemma isFamily_filter_α {X : Finset D}
    (hout : ∀ d ∈ X, ∀ d' ∈ X, M.vert d = M.vert d' → d = d')
    (hin : ∀ d ∈ X, ∀ d' ∈ X, M.head d = M.head d' → d = d')
    (hex : ∀ v, (∃ d ∈ X, M.vert d = v) ↔ (∃ d ∈ X, M.head d = v)) :
    M.IsFamily (X.filter fun d => M.α d ∉ X) := by
  apply isFamily_of
  · intro d hd d' hd' h
    exact hout d (Finset.mem_filter.1 hd).1 d' (Finset.mem_filter.1 hd').1 h
  · intro d hd d' hd' h
    exact hin d (Finset.mem_filter.1 hd).1 d' (Finset.mem_filter.1 hd').1 h
  · intro v
    constructor
    · rintro ⟨d, hd, rfl⟩
      rw [Finset.mem_filter] at hd
      obtain ⟨d', hd', h'⟩ := (hex (M.vert d)).1 ⟨d, hd.1, rfl⟩
      by_cases hα : M.α d' ∈ X
      · exfalso
        have h1 : M.α d' = d := hout _ hα _ hd.1 h'
        apply hd.2
        rw [← h1, M.α_α']
        exact hd'
      · exact ⟨d', Finset.mem_filter.2 ⟨hd', hα⟩, h'⟩
    · rintro ⟨d, hd, rfl⟩
      rw [Finset.mem_filter] at hd
      obtain ⟨d', hd', h'⟩ := (hex (M.head d)).2 ⟨d, hd.1, rfl⟩
      by_cases hα : M.α d' ∈ X
      · exfalso
        have h1 : M.α d' = d := hin _ hα _ hd.1 (by simp only [head, M.α_α']; exact h')
        apply hd.2
        rw [← h1, M.α_α']
        exact hd'
      · exact ⟨d', Finset.mem_filter.2 ⟨hd', hα⟩, h'⟩
  · intro d hd h
    exact (Finset.mem_filter.1 hd).2 (Finset.mem_filter.1 h).1

section RewireAux

variable {A : Finset D} {L : List M.Arc}

lemma mem_rewire0 {d : D} : d ∈ M.rewire0 A L ↔
    (d ∈ A ∧ Sum.inl d ∉ L.map Arc.src) ∨ some (M.α d) ∈ L.map Arc.lab := by
  unfold rewire0
  rw [Finset.mem_filter]
  simp only [Finset.mem_univ, true_and]

/-- 标号为 `e` 的弧起点是 `(vert e)⁻`。 -/
lemma src_of_lab (hL : ∀ a ∈ L, M.IsArc A a) {a : M.Arc} (ha : a ∈ L) {e : D}
    (h : a.lab = some e) : a.src = M.vIn A (M.vert e) := by
  rcases hL a ha with ⟨v, rfl⟩ | ⟨e', rfl⟩
  · simp at h
  · simp only [Option.some.injEq] at h
    subst h
    rfl

/-- 弧的起点若是间隙 `d`，则 `d ∈ A`。 -/
lemma mem_of_src (hL : ∀ a ∈ L, M.IsArc A a) {a : M.Arc} (ha : a ∈ L) {d : D}
    (h : a.src = Sum.inl d) : d ∈ A := by
  rcases hL a ha with ⟨v, rfl⟩ | ⟨e, rfl⟩ <;> exact (vIn_spec h).1

/-- 起点两两不同时，同标号的两条弧相同。 -/
lemma lab_unique (hL : ∀ a ∈ L, M.IsArc A a) (hnd : (L.map Arc.src).Nodup) :
    ∀ a ∈ L, ∀ a' ∈ L, ∀ e, a.lab = some e → a'.lab = some e → a = a' := by
  intro a ha a' ha' e h h'
  exact List.inj_on_of_nodup_map hnd ha ha' ((src_of_lab hL ha h).trans (src_of_lab hL ha' h').symm)

/-- `rewire0` 的元素：或是没被经过的 `A` 的半边，或是某个标号的反向。 -/
lemma rewire0_cases (hL : ∀ a ∈ L, M.IsArc A a) {d : D} (hd : d ∈ M.rewire0 A L) :
    (d ∈ A ∧ Sum.inl d ∉ L.map Arc.src) ∨
      ∃ a ∈ L, a.lab = some (M.α d) ∧ a.src = M.vIn A (M.head d) ∧
        a.tgt = M.vOut A (M.vert d) := by
  rcases mem_rewire0.1 hd with h | h
  · exact Or.inl h
  · right
    obtain ⟨a, ha, hlab⟩ := List.mem_map.1 h
    refine ⟨a, ha, hlab, ?_⟩
    rcases hL a ha with ⟨v, rfl⟩ | ⟨e, rfl⟩
    · simp at hlab
    · simp only [Option.some.injEq] at hlab
      subst hlab
      simp [head]

variable (hA : M.IsFamily A) (hL : ∀ a ∈ L, M.IsArc A a) (hnd : (L.map Arc.src).Nodup)
  (hbal : (L.map Arc.tgt).Perm (L.map Arc.src))

include hA hL hnd hbal in
lemma rewire0_out_unique {d d' : D} (hd : d ∈ M.rewire0 A L) (hd' : d' ∈ M.rewire0 A L)
    (h : M.vert d = M.vert d') : d = d' := by
  have hT : (L.map Arc.tgt).Nodup := hbal.nodup_iff.2 hnd
  rcases rewire0_cases hL hd with ⟨hdA, hdS⟩ | ⟨a, ha, hla, -, hta⟩ <;>
    rcases rewire0_cases hL hd' with ⟨hdA', hdS'⟩ | ⟨a', ha', hla', -, hta'⟩
  · exact hA.out_unique hdA hdA' h
  · exfalso
    apply hdS
    rw [← hbal.mem_iff, List.mem_map]
    exact ⟨a', ha', by rw [hta', ← h, hA.vOut_vert hdA]⟩
  · exfalso
    apply hdS'
    rw [← hbal.mem_iff, List.mem_map]
    exact ⟨a, ha, by rw [hta, h, hA.vOut_vert hdA']⟩
  · have : a = a' := List.inj_on_of_nodup_map hT ha ha' (by rw [hta, hta', h])
    subst this
    rw [hla] at hla'
    exact M.α.injective (Option.some.inj hla')

include hA hL hnd in
lemma rewire0_in_unique {d d' : D} (hd : d ∈ M.rewire0 A L) (hd' : d' ∈ M.rewire0 A L)
    (h : M.head d = M.head d') : d = d' := by
  rcases rewire0_cases hL hd with ⟨hdA, hdS⟩ | ⟨a, ha, hla, hsa, -⟩ <;>
    rcases rewire0_cases hL hd' with ⟨hdA', hdS'⟩ | ⟨a', ha', hla', hsa', -⟩
  · exact hA.in_unique hdA hdA' h
  · exfalso
    apply hdS
    rw [List.mem_map]
    exact ⟨a', ha', by rw [hsa', ← h, hA.vIn_head hdA]⟩
  · exfalso
    apply hdS'
    rw [List.mem_map]
    exact ⟨a, ha, by rw [hsa, h, hA.vIn_head hdA']⟩
  · have : a = a' := List.inj_on_of_nodup_map hnd ha ha' (by rw [hsa, hsa', h])
    subst this
    rw [hla] at hla'
    exact M.α.injective (Option.some.inj hla')

include hA hL in
/-- 若 `v` 处的无标号弧不在 `L` 中，且 `v⁻` 被经过或 `v` 在 `A` 上，则 `rewire0` 在 `v` 处有入边。 -/
lemma rewire0_exists_in {v : M.Vertex}
    (hU : (⟨M.vIn A v, none, M.vOut A v⟩ : M.Arc) ∉ L)
    (hv : M.vIn A v ∈ L.map Arc.src ∨ ∃ d ∈ A, M.vert d = v) :
    ∃ d ∈ M.rewire0 A L, M.head d = v := by
  by_cases hx : M.vIn A v ∈ L.map Arc.src
  · obtain ⟨a, ha, hsa⟩ := List.mem_map.1 hx
    rcases hL a ha with ⟨w, rfl⟩ | ⟨e, rfl⟩
    · dsimp only at hsa
      have : w = v := vIn_injective A hsa
      subst this
      exact absurd ha hU
    · dsimp only at hsa
      have he : M.vert e = v := vIn_injective A hsa
      refine ⟨M.α e, mem_rewire0.2 (Or.inr ?_), ?_⟩
      · rw [List.mem_map]
        exact ⟨_, ha, by simp⟩
      · simp [head, he]
  · obtain ⟨d0, hd0, hv0⟩ := hv.resolve_left hx
    obtain ⟨d1, hd1, hv1⟩ := (hA.exists_head_iff v).2 ⟨d0, hd0, hv0⟩
    refine ⟨d1, mem_rewire0.2 (Or.inl ⟨hd1, ?_⟩), hv1⟩
    have : M.vIn A v = Sum.inl d1 := by rw [← hv1]; exact hA.vIn_head hd1
    rw [← this]
    exact hx

include hA hL hbal in
/-- 若 `v` 处的无标号弧不在 `L` 中，且 `v⁺` 被经过或 `v` 在 `A` 上，则 `rewire0` 在 `v` 处有出边。 -/
lemma rewire0_exists_out {v : M.Vertex}
    (hU : (⟨M.vIn A v, none, M.vOut A v⟩ : M.Arc) ∉ L)
    (hv : M.vOut A v ∈ L.map Arc.src ∨ ∃ d ∈ A, M.vert d = v) :
    ∃ d ∈ M.rewire0 A L, M.vert d = v := by
  by_cases hx : M.vOut A v ∈ L.map Arc.src
  · obtain ⟨a, ha, hta⟩ := List.mem_map.1 (hbal.mem_iff.2 hx)
    rcases hL a ha with ⟨w, rfl⟩ | ⟨e, rfl⟩
    · dsimp only at hta
      have : w = v := vOut_injective A hta
      subst this
      exact absurd ha hU
    · dsimp only at hta
      have he : M.head e = v := vOut_injective A hta
      refine ⟨M.α e, mem_rewire0.2 (Or.inr ?_), he⟩
      rw [List.mem_map]
      exact ⟨_, ha, by simp⟩
  · obtain ⟨d0, hd0, hv0⟩ := hv.resolve_left hx
    refine ⟨d0, mem_rewire0.2 (Or.inl ⟨hd0, ?_⟩), hv0⟩
    rw [← hA.vOut_vert hd0, hv0]
    exact hx

include hA hL hnd hbal in
lemma rewire0_in_of_out {d : D} (hd : d ∈ M.rewire0 A L) :
    ∃ d' ∈ M.rewire0 A L, M.head d' = M.vert d := by
  have hT : (L.map Arc.tgt).Nodup := hbal.nodup_iff.2 hnd
  apply rewire0_exists_in hA hL
  · intro hU
    rcases rewire0_cases hL hd with ⟨hdA, hdS⟩ | ⟨a, ha, hla, -, hta⟩
    · apply hdS
      rw [← hbal.mem_iff, List.mem_map]
      exact ⟨_, hU, hA.vOut_vert hdA⟩
    · have := List.inj_on_of_nodup_map hT hU ha hta.symm
      rw [← this] at hla
      simp at hla
  · rcases rewire0_cases hL hd with ⟨hdA, -⟩ | ⟨a, ha, -, -, hta⟩
    · exact Or.inr ⟨d, hdA, rfl⟩
    · by_cases hon : ∃ d0 ∈ A, M.vert d0 = M.vert d
      · exact Or.inr hon
      · left
        push Not at hon
        rw [(hA.vIn_eq_inr_iff).2 hon, ← IsFamily.vOut_eq_inr_iff.2 hon, ← hbal.mem_iff,
          List.mem_map]
        exact ⟨a, ha, hta⟩

include hA hL hnd hbal in
lemma rewire0_out_of_in {d : D} (hd : d ∈ M.rewire0 A L) :
    ∃ d' ∈ M.rewire0 A L, M.vert d' = M.head d := by
  apply rewire0_exists_out hA hL hbal
  · intro hU
    rcases rewire0_cases hL hd with ⟨hdA, hdS⟩ | ⟨a, ha, hla, hsa, -⟩
    · apply hdS
      rw [List.mem_map]
      exact ⟨_, hU, hA.vIn_head hdA⟩
    · have := List.inj_on_of_nodup_map hnd hU ha hsa.symm
      rw [← this] at hla
      simp at hla
  · rcases rewire0_cases hL hd with ⟨hdA, -⟩ | ⟨a, ha, -, hsa, -⟩
    · exact Or.inr ((hA.exists_head_iff _).1 ⟨d, hdA, rfl⟩)
    · by_cases hon : ∃ d0 ∈ A, M.vert d0 = M.head d
      · exact Or.inr hon
      · left
        push Not at hon
        rw [IsFamily.vOut_eq_inr_iff.2 hon, ← (hA.vIn_eq_inr_iff).2 hon, List.mem_map]
        exact ⟨a, ha, hsa⟩

end RewireAux

/-- 起点两两不同的一串弧，起点电压之和等于起点间隙的 `ω` 之和。 -/
lemma sum_nodeVolt_src (ω : D → ℤ × ℤ) : ∀ {L : List M.Arc}, (L.map Arc.src).Nodup →
    (L.map fun a => M.nodeVolt ω a.src).sum =
      ∑ d ∈ Finset.univ.filter (fun d => Sum.inl d ∈ L.map Arc.src), ω d
  | [], _ => by simp
  | a :: L, hnd => by
    rw [List.map_cons, List.nodup_cons] at hnd
    rw [List.map_cons, List.sum_cons, sum_nodeVolt_src ω hnd.2]
    rcases hsrc : a.src with d0 | v
    · have hnot : d0 ∉ Finset.univ.filter (fun d => Sum.inl d ∈ L.map Arc.src) := by
        rw [Finset.mem_filter]
        rintro ⟨-, h⟩
        rw [← hsrc] at h
        exact hnd.1 h
      have hset : Finset.univ.filter (fun d => Sum.inl d ∈ (a :: L).map Arc.src) =
          insert d0 (Finset.univ.filter (fun d => Sum.inl d ∈ L.map Arc.src)) := by
        ext d
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, List.map_cons,
          List.mem_cons, hsrc, Sum.inl.injEq]
      simp only [hset, Finset.sum_insert hnot, nodeVolt]
    · have hset : Finset.univ.filter (fun d => Sum.inl d ∈ (a :: L).map Arc.src) =
          Finset.univ.filter (fun d => Sum.inl d ∈ L.map Arc.src) := by
        ext d
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.map_cons, List.mem_cons, hsrc,
          reduceCtorEq, false_or]
      simp only [hset, nodeVolt, zero_add]

/-- 标号两两不同的一串弧，标号电压之和等于所有标号的 `ω` 之和。 -/
lemma sum_labVolt (ω : D → ℤ × ℤ) : ∀ {L : List M.Arc}, L.Nodup →
    (∀ a ∈ L, ∀ a' ∈ L, ∀ e, a.lab = some e → a'.lab = some e → a = a') →
    (L.map fun a => labVolt ω a.lab).sum =
      ∑ e ∈ Finset.univ.filter (fun e => some e ∈ L.map Arc.lab), ω e
  | [], _, _ => by simp
  | a :: L, hnd, hlab => by
    rw [List.nodup_cons] at hnd
    rw [List.map_cons, List.sum_cons, sum_labVolt ω hnd.2 (fun b hb b' hb' =>
      hlab b (List.mem_cons_of_mem _ hb) b' (List.mem_cons_of_mem _ hb'))]
    rcases hl : a.lab with _ | e0
    · have hset : Finset.univ.filter (fun e => some e ∈ (a :: L).map Arc.lab) =
          Finset.univ.filter (fun e => some e ∈ L.map Arc.lab) := by
        ext e
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.map_cons, List.mem_cons, hl,
          reduceCtorEq, false_or]
      simp only [hset, labVolt, zero_add]
    · have hnot : e0 ∉ Finset.univ.filter (fun e => some e ∈ L.map Arc.lab) := by
        rw [Finset.mem_filter]
        rintro ⟨-, h⟩
        obtain ⟨b, hb, hbl⟩ := List.mem_map.1 h
        have : b = a := hlab b (List.mem_cons_of_mem _ hb) a List.mem_cons_self e0 hbl hl
        subst this
        exact hnd.1 hb
      have hset : Finset.univ.filter (fun e => some e ∈ (a :: L).map Arc.lab) =
          insert e0 (Finset.univ.filter (fun e => some e ∈ L.map Arc.lab)) := by
        ext e
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, List.map_cons,
          List.mem_cons, hl, Option.some.injEq]
      simp only [hset, Finset.sum_insert hnot, labVolt]

end DigraphAux

open DigraphAux

/-- **第 3 项**：沿起点两两不同、终点是起点的一个排列的一组弧改接，得到的仍是圈组。 -/
theorem rewire_isFamily {A : Finset D} (hA : M.IsFamily A) {L : List M.Arc}
    (hL : ∀ a ∈ L, M.IsArc A a) (hnd : (L.map Arc.src).Nodup)
    (hbal : (L.map Arc.tgt).Perm (L.map Arc.src)) : M.IsFamily (M.rewire A L) := by
  unfold rewire
  apply isFamily_filter_α
  · intro d hd d' hd' h
    exact rewire0_out_unique hA hL hnd hbal hd hd' h
  · intro d hd d' hd' h
    exact rewire0_in_unique hA hL hnd hd hd' h
  · intro v
    constructor
    · rintro ⟨d, hd, rfl⟩
      exact rewire0_in_of_out hA hL hnd hbal hd
    · rintro ⟨d, hd, rfl⟩
      exact rewire0_out_of_in hA hL hnd hbal hd

/-- **第 3 项**：改接后的类等于原类减去各步类之和（电压反对称）。 -/
theorem rewire_sum (ω : D → ℤ × ℤ) (hω : ∀ d, ω (M.α d) = -ω d) {A : Finset D}
    (hA : M.IsFamily A) {L : List M.Arc}
    (hL : ∀ a ∈ L, M.IsArc A a) (hnd : (L.map Arc.src).Nodup)
    (hbal : (L.map Arc.tgt).Perm (L.map Arc.src)) :
    ∑ d ∈ M.rewire A L, ω d = ∑ d ∈ A, ω d - M.walkCls ω L := by
  -- 去掉二圈不改变和
  have h0 : ∑ d ∈ (M.rewire0 A L).filter (fun d => M.α d ∈ M.rewire0 A L), ω d = 0 := by
    apply Finset.sum_involution (fun d _ => M.α d)
    · intro d _
      rw [hω]
      simp
    · intro d _ _
      exact M.α_ne d
    · intro d hd
      rw [Finset.mem_filter] at hd ⊢
      exact ⟨hd.2, by rw [M.α_α']; exact hd.1⟩
    · intro d _
      exact M.α_α' d
  have hsplit := Finset.sum_filter_add_sum_filter_not (M.rewire0 A L)
    (fun d => M.α d ∈ M.rewire0 A L) ω
  rw [h0, zero_add] at hsplit
  have hR : ∑ d ∈ M.rewire A L, ω d = ∑ d ∈ M.rewire0 A L, ω d := hsplit
  rw [hR]
  have hdisj : Disjoint (Finset.univ.filter fun d => d ∈ A ∧ Sum.inl d ∉ L.map Arc.src)
      (Finset.univ.filter fun d => some (M.α d) ∈ L.map Arc.lab) := by
    rw [Finset.disjoint_filter]
    rintro d - ⟨hdA, hdS⟩ hd2
    apply hdS
    obtain ⟨a, ha, hla⟩ := List.mem_map.1 hd2
    rw [List.mem_map]
    refine ⟨a, ha, ?_⟩
    rw [src_of_lab hL ha hla]
    exact hA.vIn_head hdA
  have hR0 : M.rewire0 A L = (Finset.univ.filter fun d => d ∈ A ∧ Sum.inl d ∉ L.map Arc.src) ∪
      (Finset.univ.filter fun d => some (M.α d) ∈ L.map Arc.lab) := by
    ext d
    rw [mem_rewire0, Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and]
  rw [hR0, Finset.sum_union hdisj]
  have hP1 : (Finset.univ.filter fun d => d ∈ A ∧ Sum.inl d ∉ L.map Arc.src) =
      A.filter (fun d => Sum.inl d ∉ L.map Arc.src) := by
    ext d
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have hP1' : (Finset.univ.filter fun d => Sum.inl d ∈ L.map Arc.src) =
      A.filter (fun d => Sum.inl d ∈ L.map Arc.src) := by
    ext d
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h
      refine ⟨?_, h⟩
      obtain ⟨a, ha, hsa⟩ := List.mem_map.1 h
      exact mem_of_src hL ha hsa
    · exact fun h => h.2
  have hX := sum_nodeVolt_src (M := M) ω hnd
  have hY := sum_labVolt (M := M) ω (List.Nodup.of_map _ hnd) (lab_unique hL hnd)
  have hAsplit := Finset.sum_filter_add_sum_filter_not A (fun d => Sum.inl d ∈ L.map Arc.src) ω
  have hneg : ∑ d ∈ Finset.univ.filter (fun d => some (M.α d) ∈ L.map Arc.lab), ω d =
      -∑ e ∈ Finset.univ.filter (fun e => some e ∈ L.map Arc.lab), ω e := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_nbij' (fun d => M.α d) (fun e => M.α e)
    · intro d hd
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd ⊢
      exact hd
    · intro e he
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, M.α_α'] at he ⊢
      exact he
    · intro d _
      exact M.α_α' d
    · intro e _
      exact M.α_α' e
    · intro d _
      simp [hω]
  have hW : M.walkCls ω L = (L.map fun a => M.nodeVolt ω a.src).sum +
      (L.map fun a => labVolt ω a.lab).sum := by
    unfold walkCls arcCls
    rw [List.sum_map_add]
  rw [hP1, hneg, hW, hX, hY, hP1', ← hAsplit]
  abel

theorem IsSimpleClosedWalk.rewire_isFamily {A : Finset D} (hA : M.IsFamily A) {W : List M.Arc}
    (hW : M.IsSimpleClosedWalk A W) : M.IsFamily (M.rewire A W) :=
  CMap.rewire_isFamily hA hW.arc hW.nodup hW.tgt_perm

theorem IsSimpleClosedWalk.rewire_sum (ω : D → ℤ × ℤ) (hω : ∀ d, ω (M.α d) = -ω d)
    {A : Finset D} (hA : M.IsFamily A) {W : List M.Arc} (hW : M.IsSimpleClosedWalk A W) :
    ∑ d ∈ M.rewire A W, ω d = ∑ d ∈ A, ω d - M.walkCls ω W :=
  CMap.rewire_sum ω hω hA hW.arc hW.nodup hW.tgt_perm

/-! ## 闭途径的分解（第 5 项） -/

namespace DigraphAux

open Classical in
/-- 在 `L` 中取一条起点为 `x` 的弧（没有时取 `a0`）。 -/
noncomputable def pickArc (L : List M.Arc) (a0 : M.Arc) (x : M.Node) : M.Arc :=
  if h : ∃ a ∈ L, a.src = x then Classical.choose h else a0

lemma pickArc_mem {L : List M.Arc} {a0 : M.Arc} (ha0 : a0 ∈ L) (x : M.Node) :
    pickArc L a0 x ∈ L := by
  unfold pickArc
  split_ifs with h
  · exact (Classical.choose_spec h).1
  · exact ha0

lemma pickArc_src {L : List M.Arc} {a0 : M.Arc} {x : M.Node} (hx : x ∈ L.map Arc.src) :
    (pickArc L a0 x).src = x := by
  have h : ∃ a ∈ L, a.src = x := List.mem_map.1 hx
  unfold pickArc
  rw [dite_eq_left h]
  exact (Classical.choose_spec h).2

/-- 终点序列是起点序列的排列的非空弧组中，有一个节点两两不同的闭途径。 -/
lemma exists_simple_sub {L : List M.Arc} (hne : L ≠ [])
    (hbal : (L.map Arc.tgt).Perm (L.map Arc.src)) :
    ∃ W : List M.Arc, W ≠ [] ∧ (∀ a ∈ W, a ∈ L) ∧ (W.map Arc.src).Nodup ∧
      W.map Arc.tgt = (W.rotate 1).map Arc.src := by
  obtain ⟨a0, ha0⟩ := List.exists_mem_of_ne_nil L hne
  obtain ⟨f, hf⟩ : ∃ f : M.Node → M.Node, ∀ x, f x = (pickArc L a0 x).tgt := ⟨_, fun _ => rfl⟩
  have f_mem : ∀ x, f x ∈ L.map Arc.src := fun x => by
    rw [hf]
    exact hbal.mem_iff.1 (List.mem_map.2 ⟨pickArc L a0 x, pickArc_mem ha0 x, rfl⟩)
  have hS : ∀ k, f^[k] a0.src ∈ L.map Arc.src := by
    intro k
    cases k with
    | zero => exact List.mem_map.2 ⟨a0, ha0, rfl⟩
    | succ k =>
      rw [Function.iterate_succ_apply']
      exact f_mem _
  obtain ⟨m, n, hmn, heq⟩ : ∃ m n, m < n ∧ f^[m] a0.src = f^[n] a0.src := by
    obtain ⟨m, n, hmn, heq⟩ := Finite.exists_ne_map_eq_of_infinite (fun k : ℕ => f^[k] a0.src)
    rcases lt_or_gt_of_ne hmn with h | h
    · exact ⟨m, n, h, heq⟩
    · exact ⟨n, m, h, heq.symm⟩
  have hper : Function.IsPeriodicPt f (n - m) (f^[m] a0.src) := by
    show f^[n - m] (f^[m] a0.src) = f^[m] a0.src
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel hmn.le]
    exact heq.symm
  generalize hy : f^[m] a0.src = y at hper
  have hyS : ∀ k, f^[k] y ∈ L.map Arc.src := by
    intro k
    rw [← hy, ← Function.iterate_add_apply]
    exact hS _
  have hp := hper.minimalPeriod_pos (Nat.sub_pos_of_lt hmn)
  have hpy := Function.isPeriodicPt_minimalPeriod f y
  have hinj := Function.iterate_injOn_Iio_minimalPeriod (f := f) (x := y)
  generalize Function.minimalPeriod f y = p at hp hpy hinj
  refine ⟨(List.range p).map (fun k => pickArc L a0 (f^[k] y)), ?_, ?_, ?_, ?_⟩
  · simp only [ne_eq, List.map_eq_nil_iff, List.range_eq_nil]
    omega
  · intro a ha
    obtain ⟨k, -, rfl⟩ := List.mem_map.1 ha
    exact pickArc_mem ha0 _
  · rw [List.map_map]
    have : (Arc.src ∘ fun k => pickArc L a0 (f^[k] y)) = fun k => f^[k] y := by
      funext k
      exact pickArc_src (hyS k)
    rw [this]
    refine List.Nodup.map_on ?_ List.nodup_range
    intro i hi j hj hij
    exact hinj (List.mem_range.1 hi) (List.mem_range.1 hj) hij
  · apply List.ext_getElem
    · simp
    · intro i h1 h2
      simp only [List.getElem_map, List.getElem_rotate, List.getElem_range, List.length_map,
        List.length_range]
      rw [pickArc_src (hyS _), hpy.iterate_mod_apply, Function.iterate_succ_apply', hf]

end DigraphAux

open DigraphAux

/-- 一组弧，若终点序列是起点序列的排列，则可分解成若干节点两两不同的闭途径（作为多重集）。 -/
theorem exists_simpleDecomp {A : Finset D} {L : List M.Arc} (hL : ∀ a ∈ L, M.IsArc A a)
    (hbal : (L.map Arc.tgt).Perm (L.map Arc.src)) :
    ∃ Ws : List (List M.Arc), (∀ W ∈ Ws, M.IsSimpleClosedWalk A W) ∧ Ws.flatten.Perm L := by
  obtain ⟨n, hn⟩ : ∃ n, L.length = n := ⟨_, rfl⟩
  induction n using Nat.strong_induction_on generalizing L with
  | _ n ih =>
    by_cases hne : L = []
    · subst hne
      exact ⟨[], by simp, by simp⟩
    obtain ⟨W, hWne, hWL, hWnd, hWch⟩ := exists_simple_sub hne hbal
    have hWnodup : W.Nodup := List.Nodup.of_map _ hWnd
    obtain ⟨W', hW'W, hW'L⟩ := hWnodup.subperm (fun a ha => hWL a ha)
    obtain ⟨L', hL'0⟩ := hW'L.exists_perm_append
    have hL' : L.Perm (W ++ L') := hL'0.trans (hW'W.append_right L')
    have hW : M.IsSimpleClosedWalk A W :=
      { ne_nil := hWne, arc := fun a ha => hL a (hWL a ha), chain := hWch, nodup := hWnd }
    have hL'arc : ∀ a ∈ L', M.IsArc A a := fun a ha =>
      hL a (hL'.mem_iff.2 (List.mem_append_right _ ha))
    have hbal' : (L'.map Arc.tgt).Perm (L'.map Arc.src) := by
      have h1 : (W.map Arc.tgt ++ L'.map Arc.tgt).Perm (W.map Arc.src ++ L'.map Arc.src) := by
        rw [← List.map_append, ← List.map_append]
        exact ((hL'.map _).symm.trans hbal).trans (hL'.map _)
      have h2 : (W.map Arc.tgt).Perm (W.map Arc.src) := hW.toIsClosedWalk.tgt_perm
      exact (List.perm_append_left_iff _).1 ((h2.symm.append_right _).trans h1)
    have hlen : L'.length < n := by
      have h1 := hL'.length_eq
      rw [List.length_append] at h1
      have h2 : 0 < W.length := List.length_pos_of_ne_nil hWne
      omega
    obtain ⟨Ws', h1, h2⟩ := ih _ hlen hL'arc hbal' rfl
    refine ⟨W :: Ws', List.forall_mem_cons.2 ⟨hW, h1⟩, ?_⟩
    rw [List.flatten_cons]
    exact (h2.append_left W).trans hL'.symm

/-- **第 5 项**：有向闭途径可以分解成若干节点两两不同的闭途径，类相加。 -/
theorem IsClosedWalk.exists_simpleDecomp (ω : D → ℤ × ℤ) {A : Finset D} {W : List M.Arc}
    (hW : M.IsClosedWalk A W) :
    ∃ Ws : List (List M.Arc), (∀ W' ∈ Ws, M.IsSimpleClosedWalk A W') ∧ Ws.flatten.Perm W ∧
      (Ws.map (M.walkCls ω)).sum = M.walkCls ω W := by
  obtain ⟨Ws, h1, h2⟩ := CMap.exists_simpleDecomp hW.arc hW.tgt_perm
  exact ⟨Ws, h1, h2, by rw [← walkCls_flatten, walkCls_perm ω h2]⟩

/-! ## 两个圈组之间的置换（第 4 项） -/

variable (M)

open Classical in
/-- 由两个圈组 `A`、`B` 给出的弧：若 `B` 中有头为 `v` 的半边 `b`，取标号为 `α b` 的弧
`v⁻ → (vert b)⁺`，否则取无标号弧 `v⁻ → v⁺`。 -/
noncomputable def arcAB (A B : Finset D) (v : M.Vertex) : M.Arc :=
  if h : ∃ b ∈ B, M.head b = v then
    ⟨M.vIn A v, some (M.α (Classical.choose h)), M.vOut A (M.vert (Classical.choose h))⟩
  else ⟨M.vIn A v, none, M.vOut A v⟩

/-- 全部顶点上的弧 `arcAB A B v`。 -/
noncomputable def arcsAB (A B : Finset D) : List M.Arc :=
  (Finset.univ : Finset M.Vertex).toList.map (M.arcAB A B)

variable {M}

namespace DigraphAux

open Classical in
variable (M) in
/-- `B` 给出的顶点置换：`v` 是 `B` 中半边 `b` 的头时取 `vert b`，否则取 `v`。 -/
noncomputable def tauB (B : Finset D) (v : M.Vertex) : M.Vertex :=
  if h : ∃ b ∈ B, M.head b = v then M.vert (Classical.choose h) else v

lemma arcAB_src (A B : Finset D) (v : M.Vertex) : (M.arcAB A B v).src = M.vIn A v := by
  unfold arcAB
  split_ifs <;> rfl

lemma arcAB_tgt (A B : Finset D) (v : M.Vertex) :
    (M.arcAB A B v).tgt = M.vOut A (tauB M B v) := by
  unfold arcAB tauB
  split_ifs <;> rfl

lemma arcAB_of_mem {A B : Finset D} (hB : M.IsFamily B) {b : D} (hb : b ∈ B) :
    M.arcAB A B (M.head b) = ⟨M.vIn A (M.head b), some (M.α b), M.vOut A (M.vert b)⟩ := by
  have h : ∃ b' ∈ B, M.head b' = M.head b := ⟨b, hb, rfl⟩
  have hc : Classical.choose h = b :=
    hB.in_unique (Classical.choose_spec h).1 hb (Classical.choose_spec h).2
  unfold arcAB
  rw [dite_eq_left h, hc]

lemma arcAB_of_not {A B : Finset D} {v : M.Vertex} (h : ¬ ∃ b ∈ B, M.head b = v) :
    M.arcAB A B v = ⟨M.vIn A v, none, M.vOut A v⟩ := by
  unfold arcAB
  rw [dite_eq_right h]

lemma tauB_of_mem {B : Finset D} (hB : M.IsFamily B) {b : D} (hb : b ∈ B) :
    tauB M B (M.head b) = M.vert b := by
  have h : ∃ b' ∈ B, M.head b' = M.head b := ⟨b, hb, rfl⟩
  have hc : Classical.choose h = b :=
    hB.in_unique (Classical.choose_spec h).1 hb (Classical.choose_spec h).2
  unfold tauB
  rw [dite_eq_left h, hc]

lemma tauB_of_not {B : Finset D} {v : M.Vertex} (h : ¬ ∃ b ∈ B, M.head b = v) :
    tauB M B v = v := by
  unfold tauB
  rw [dite_eq_right h]

lemma tauB_injective {B : Finset D} (hB : M.IsFamily B) : Injective (tauB M B) := by
  intro v w hvw
  by_cases hv : ∃ b ∈ B, M.head b = v <;> by_cases hw : ∃ b ∈ B, M.head b = w
  · obtain ⟨b, hb, rfl⟩ := hv
    obtain ⟨b', hb', rfl⟩ := hw
    rw [tauB_of_mem hB hb, tauB_of_mem hB hb'] at hvw
    rw [hB.out_unique hb hb' hvw]
  · obtain ⟨b, hb, rfl⟩ := hv
    rw [tauB_of_mem hB hb, tauB_of_not hw] at hvw
    exact absurd ((hB.exists_head_iff w).2 ⟨b, hb, hvw⟩) hw
  · obtain ⟨b', hb', rfl⟩ := hw
    rw [tauB_of_not hv, tauB_of_mem hB hb'] at hvw
    exact absurd ((hB.exists_head_iff v).2 ⟨b', hb', hvw.symm⟩) hv
  · rwa [tauB_of_not hv, tauB_of_not hw] at hvw

end DigraphAux

open DigraphAux

theorem arcAB_isArc {A B : Finset D} (hA : M.IsFamily A) (hB : M.IsFamily B) (v : M.Vertex) :
    M.IsArc A (M.arcAB A B v) := by
  by_cases h : ∃ b ∈ B, M.head b = v
  · obtain ⟨b, hb, rfl⟩ := h
    rw [arcAB_of_mem hB hb]
    right
    refine ⟨M.α b, ?_⟩
    simp [head]
  · rw [arcAB_of_not h]
    exact Or.inl ⟨v, rfl⟩

/-- **第 4 项**（置换）：每个节点恰是一条 `arcAB` 弧的起点。 -/
theorem arcAB_src_bij {A B : Finset D} (hA : M.IsFamily A) (hB : M.IsFamily B) :
    (∀ v, M.IsNode A (M.arcAB A B v).src) ∧
      ∀ x, M.IsNode A x → ∃! v, (M.arcAB A B v).src = x := by
  refine ⟨fun v => by rw [arcAB_src]; exact hA.isNode_vIn v, fun x hx => ?_⟩
  obtain ⟨v, hv⟩ := hA.exists_vIn hx
  refine ⟨v, ?_, fun w hw => ?_⟩
  · show (M.arcAB A B v).src = x
    rw [arcAB_src]
    exact hv
  · have hw' : (M.arcAB A B w).src = x := hw
    rw [arcAB_src] at hw'
    exact vIn_injective A (hw'.trans hv.symm)

/-- **第 4 项**（置换）：每个节点恰是一条 `arcAB` 弧的终点。 -/
theorem arcAB_tgt_bij {A B : Finset D} (hA : M.IsFamily A) (hB : M.IsFamily B) :
    (∀ v, M.IsNode A (M.arcAB A B v).tgt) ∧
      ∀ x, M.IsNode A x → ∃! v, (M.arcAB A B v).tgt = x := by
  refine ⟨fun v => by rw [arcAB_tgt]; exact IsFamily.isNode_vOut _, fun x hx => ?_⟩
  obtain ⟨w, hw⟩ := hA.exists_vOut hx
  obtain ⟨v, hv⟩ := Finite.surjective_of_injective (tauB_injective hB) w
  refine ⟨v, ?_, fun u hu => ?_⟩
  · show (M.arcAB A B v).tgt = x
    rw [arcAB_tgt, hv]
    exact hw
  · have hu' : (M.arcAB A B u).tgt = x := hu
    rw [arcAB_tgt, ← hw, ← hv] at hu'
    exact tauB_injective hB (vOut_injective A hu')

theorem arcsAB_src_nodup {A B : Finset D} (hA : M.IsFamily A) (hB : M.IsFamily B) :
    ((M.arcsAB A B).map Arc.src).Nodup := by
  unfold arcsAB
  rw [List.map_map]
  refine List.Nodup.map ?_ (Finset.nodup_toList _)
  intro v w h
  simp only [Function.comp_apply, arcAB_src] at h
  exact vIn_injective A h

theorem arcsAB_tgt_perm {A B : Finset D} (hA : M.IsFamily A) (hB : M.IsFamily B) :
    ((M.arcsAB A B).map Arc.tgt).Perm ((M.arcsAB A B).map Arc.src) := by
  have hsrc := arcsAB_src_nodup hA hB
  have htgt : ((M.arcsAB A B).map Arc.tgt).Nodup := by
    unfold arcsAB
    rw [List.map_map]
    refine List.Nodup.map ?_ (Finset.nodup_toList _)
    intro v w h
    simp only [Function.comp_apply, arcAB_tgt] at h
    exact tauB_injective hB (vOut_injective A h)
  rw [List.perm_ext_iff_of_nodup htgt hsrc]
  intro x
  simp only [arcsAB, List.map_map, List.mem_map, Finset.mem_toList, Finset.mem_univ, true_and,
    Function.comp_apply]
  constructor
  · rintro ⟨v, rfl⟩
    obtain ⟨w, hw, -⟩ := (arcAB_src_bij hA hB).2 _ ((arcAB_tgt_bij hA hB).1 v)
    exact ⟨w, hw⟩
  · rintro ⟨v, rfl⟩
    obtain ⟨w, hw, -⟩ := (arcAB_tgt_bij hA hB).2 _ ((arcAB_src_bij hA hB).1 v)
    exact ⟨w, hw⟩

namespace DigraphAux

lemma sum_nodeVolt_vIn (ω : D → ℤ × ℤ) {A : Finset D} (hA : M.IsFamily A) :
    ∑ v, M.nodeVolt ω (M.vIn A v) = ∑ d ∈ A, ω d := by
  have h1 : ∑ d ∈ A, ω d = ∑ v ∈ A.image M.head, M.nodeVolt ω (M.vIn A v) := by
    rw [Finset.sum_image (fun d hd d' hd' h => hA.in_unique hd hd' h)]
    apply Finset.sum_congr rfl
    intro d hd
    simp only [hA.vIn_head hd, nodeVolt]
  rw [h1]
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro v _ hv
  have : ∀ d ∈ A, M.head d ≠ v := fun d hd h => hv (Finset.mem_image.2 ⟨d, hd, h⟩)
  simp only [vIn_of_not this, nodeVolt]

lemma sum_labVolt_arcAB (ω : D → ℤ × ℤ) (hω : ∀ d, ω (M.α d) = -ω d) {A B : Finset D}
    (hB : M.IsFamily B) :
    ∑ v, labVolt ω (M.arcAB A B v).lab = -∑ b ∈ B, ω b := by
  have h1 : ∑ v ∈ B.image M.head, labVolt ω (M.arcAB A B v).lab = ∑ b ∈ B, ω (M.α b) := by
    rw [Finset.sum_image (fun d hd d' hd' h => hB.in_unique hd hd' h)]
    apply Finset.sum_congr rfl
    intro b hb
    simp only [arcAB_of_mem hB hb, labVolt]
  have h2 : ∑ v, labVolt ω (M.arcAB A B v).lab =
      ∑ v ∈ B.image M.head, labVolt ω (M.arcAB A B v).lab := by
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro v _ hv
    have : ¬ ∃ b ∈ B, M.head b = v := fun ⟨b, hb, h⟩ => hv (Finset.mem_image.2 ⟨b, hb, h⟩)
    simp only [arcAB_of_not this, labVolt]
  rw [h2, h1, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl (fun b _ => hω b)

end DigraphAux

open DigraphAux

/-- **第 4 项**（类）：所有 `arcAB` 弧的类之和是 `∑_A ω - ∑_B ω`（电压反对称）。 -/
theorem arcsAB_cls (ω : D → ℤ × ℤ) (hω : ∀ d, ω (M.α d) = -ω d) {A B : Finset D}
    (hA : M.IsFamily A) (hB : M.IsFamily B) :
    M.walkCls ω (M.arcsAB A B) = ∑ d ∈ A, ω d - ∑ d ∈ B, ω d := by
  unfold walkCls arcsAB
  rw [List.map_map, Finset.sum_map_toList]
  simp only [Function.comp_def, arcCls, arcAB_src, Finset.sum_add_distrib]
  rw [sum_nodeVolt_vIn ω hA, sum_labVolt_arcAB ω hω hB, sub_eq_add_neg]

/-- **第 4 项**：这个置换的各个圈都是节点两两不同的闭途径，各圈类之和是 `∑_A ω - ∑_B ω`。 -/
theorem arcsAB_decomp (ω : D → ℤ × ℤ) (hω : ∀ d, ω (M.α d) = -ω d) {A B : Finset D}
    (hA : M.IsFamily A) (hB : M.IsFamily B) :
    ∃ Ws : List (List M.Arc), (∀ W ∈ Ws, M.IsSimpleClosedWalk A W) ∧
      Ws.flatten.Perm (M.arcsAB A B) ∧
      (Ws.map (M.walkCls ω)).sum = ∑ d ∈ A, ω d - ∑ d ∈ B, ω d := by
  obtain ⟨Ws, h1, h2⟩ := exists_simpleDecomp (fun a ha => by
    obtain ⟨v, -, rfl⟩ := List.mem_map.1 ha
    exact arcAB_isArc hA hB v) (arcsAB_tgt_perm hA hB)
  refine ⟨Ws, h1, h2, ?_⟩
  rw [← walkCls_flatten, walkCls_perm ω h2, arcsAB_cls ω hω hA hB]

end CMap

end GNW
