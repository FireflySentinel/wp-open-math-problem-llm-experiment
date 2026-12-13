module

public import GNW.Embedding
public import GNW.EmbeddingEuler
public import GNW.EmbeddingRotation
public import GNW.EmbeddingRestrict

@[expose] public section

/-!
# 定理陈述

**定理（Grünbaum–Nash-Williams 猜想，环面情形）。** 有限四顶点连通、能无交叉地画在环面上的简单图
有 Hamilton 圈。

* 四顶点连通：`SimpleGraph.IsKVertexConnected 4`（顶点数大于 4，删去任意少于 4 个顶点后仍连通）。
* 能画在环面上：`SimpleGraph.IsToroidal`（是某个连通图的子图，而该连通图有 Euler 示性数
  `V - E + F ≥ 0` 的旋转系统，即可定向亏格至多 1）。
* Hamilton 圈：Mathlib 的 `SimpleGraph.IsHamiltonian`。

证明分成两种情形：

* 平面情形（Tutte 定理），终点写成 `GNW.PlanarCase`；
* 非平面情形：`G` 本身有一个环面地图（`ρ.toCMap.IsTorus`），终点写成 `GNW.TorusCase`。

`grunbaumNashWilliams_of_cases` 把两者合成整条定理。
-/

namespace GNW

open SimpleGraph

universe u

/-- 整条定理。 -/
def GrunbaumNashWilliams : Prop :=
  ∀ (V : Type u) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.IsKVertexConnected 4 → G.IsToroidal → G.IsHamiltonian

/-- 平面情形（Tutte 定理）：四连通平面图有 Hamilton 圈。 -/
def PlanarCase : Prop :=
  ∀ (V : Type u) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.IsKVertexConnected 4 → G.IsPlanar → G.IsHamiltonian

/-- 环面情形：`G` 本身有一个环面地图且不是平面图。 -/
def TorusCase : Prop :=
  ∀ (V : Type u) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.IsKVertexConnected 4 → ∀ ρ : G.RotationSystem, ρ.toCMap.IsTorus → ¬ G.IsPlanar →
      G.IsHamiltonian

/-! ## 拓扑画法

`IsToroidal` 是拓扑图论里“能画在环面上”的标准组合定义（旋转系统，可定向亏格至多 1）。
下面给出字面意义的拓扑画法：顶点是环面 `ℝ²/ℤ²` 上互不相同的点，边是两两内部不交、
内部不碰顶点的简单弧。`TorusDrawingBridge` 是“拓扑画法 ⇒ 组合定义”这一经典事实
（Heffter–Edmonds–Ringel 旋转原理加上最小亏格嵌入是胞腔嵌入）；有了它，整条定理就推出
拓扑版本 `GrunbaumNashWilliamsTop`。 -/

/-- 环面 `ℝ²/ℤ²`。 -/
abbrev Torus : Type := UnitAddTorus (Fin 2)

/-- 简单图在环面上的无交叉画法。 -/
structure TorusDrawing {V : Type*} (G : SimpleGraph V) where
  /-- 顶点的位置。 -/
  pos : V → Torus
  pos_injective : Function.Injective pos
  /-- 每个半边对应一条从尾到头的弧。 -/
  arc : ∀ d : G.Dart, Path (pos d.fst) (pos d.snd)
  arc_symm : ∀ d : G.Dart, arc d.symm = (arc d).symm
  /-- 弧是简单弧。 -/
  arc_injective : ∀ d : G.Dart, Function.Injective (arc d)
  /-- 弧的内部不碰任何顶点。 -/
  arc_avoid : ∀ (d : G.Dart) (t : unitInterval), 0 < t → t < 1 → ∀ v, arc d t ≠ pos v
  /-- 不同边的弧内部不交。 -/
  arc_disjoint : ∀ (d e : G.Dart), d.edge ≠ e.edge → ∀ s t : unitInterval, 0 < s → s < 1 →
    arc d s ≠ arc e t

/-- 有环面上的无交叉画法。 -/
def HasTorusDrawing {V : Type*} (G : SimpleGraph V) : Prop := Nonempty (TorusDrawing G)

/-- 拓扑画法 ⇒ 组合定义。 -/
def TorusDrawingBridge : Prop :=
  ∀ (V : Type u) [Fintype V] (G : SimpleGraph V), HasTorusDrawing G → G.IsToroidal

/-- 整条定理的拓扑版本。 -/
def GrunbaumNashWilliamsTop : Prop :=
  ∀ (V : Type u) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.IsKVertexConnected 4 → HasTorusDrawing G → G.IsHamiltonian

theorem grunbaumNashWilliamsTop_of (h : GrunbaumNashWilliams.{u})
    (hb : TorusDrawingBridge.{u}) : GrunbaumNashWilliamsTop.{u} := by
  intro V _ _ G _ h4 hd
  exact h V G h4 (hb V G hd)

end GNW

/-! ## 四连通图的基本性质 -/

namespace SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

lemma IsKVertexConnected.connected {k : ℕ} (h : G.IsKVertexConnected k) (hk : 0 < k) :
    G.Connected := by
  have h0 := h.2 ∅ (by simpa using hk)
  have hsurj : Function.Surjective (Embedding.induce (G := G) (∅ : Set V)ᶜ).toHom := by
    intro v
    exact ⟨⟨v, by simp⟩, rfl⟩
  exact h0.map _ hsurj

lemma IsKVertexConnected.one_lt_card {k : ℕ} (h : G.IsKVertexConnected k) (hk : 0 < k) :
    1 < ENat.card V := by
  have := h.1
  calc (1 : ℕ∞) ≤ k := by exact_mod_cast hk
    _ < ENat.card V := this

lemma IsKVertexConnected.exists_ne {k : ℕ} (h : G.IsKVertexConnected k) (hk : 0 < k) (v : V) :
    ∃ w, w ≠ v := by
  by_contra hcon
  push Not at hcon
  have hsub : Subsingleton V := ⟨fun a b => (hcon a).trans (hcon b).symm⟩
  have := h.one_lt_card hk
  have h1 : ENat.card V ≤ 1 := (ENat.card_le_one_iff_subsingleton V).2 hsub
  exact absurd (lt_of_lt_of_le this h1) (lt_irrefl _)

/-- 连通且至少两个顶点的图没有孤立点。 -/
lemma Connected.exists_adj_of_exists_ne (hG : G.Connected) {v : V} (hv : ∃ w, w ≠ v) :
    ∃ w, G.Adj v w := by
  obtain ⟨w, hw⟩ := hv
  obtain ⟨p⟩ := hG.preconnected v w
  cases p with
  | nil => exact absurd rfl hw
  | cons hadj _ => exact ⟨_, hadj⟩

end SimpleGraph

/-! ## 化归：整条定理由平面情形与环面情形合成 -/

namespace GNW

open SimpleGraph

lemma two_le_natCard_of_four_connected {V : Type*} [Fintype V] {G : SimpleGraph V}
    (h4 : G.IsKVertexConnected 4) : 2 ≤ Nat.card V := by
  have h := h4.1
  rw [ENat.card_eq_coe_fintype_card] at h
  have : 4 < Fintype.card V := by exact_mod_cast h
  rw [Nat.card_eq_fintype_card]
  omega

/-- 平面情形与环面情形合成整条定理。 -/
theorem grunbaumNashWilliams_of_cases (hP : PlanarCase.{u}) (hT : TorusCase.{u}) :
    GrunbaumNashWilliams.{u} := by
  intro V _ _ G _ h4 hTor
  by_cases hpl : G.IsPlanar
  · exact hP V G h4 hpl
  classical
  obtain ⟨H, hGH, -, ρ, hρ⟩ := hTor
  have hGc : G.Connected := h4.connected (by norm_num)
  obtain ⟨ρ', hρ'⟩ := RotationSystem.exists_restrict hGH hGc ρ
  have hV : 2 ≤ Nat.card V := two_le_natCard_of_four_connected h4
  have he : ρ'.euler = ρ'.toCMap.euler := ρ'.euler_eq_toCMap_euler_of_connected hGc hV
  have hc : ρ'.toCMap.Connected := ρ'.toCMap_connected_of_connected hGc
  rcases hc.euler_eq_two_or_le_zero with h2 | h0
  · exact absurd ⟨G, le_rfl, hGc, ρ', by rw [he]; exact h2⟩ hpl
  · exact hT V G h4 ρ' ⟨hc, by linarith⟩ hpl

end GNW
