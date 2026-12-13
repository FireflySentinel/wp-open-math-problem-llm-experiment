module

public import GNW.EmbeddingBridgeModel

@[expose] public section

/-!
# 拓扑画法 ⇒ 组合定义（`TorusDrawingBridge`）

* `isToroidal_of_hasTorusDrawing`：顶点集非空的有限简单图若有环面 `UnitAddTorus (Fin 2)` 上的无交叉
  画法，则 `G.IsToroidal`。
  - 只有一个顶点：`Bridge.isToroidal_of_subsingleton`；
  - 至少两个顶点：`Bridge.isToroidal_of_drawing`（画法离散成环面网格的收缩子式
    `EmbeddingBridgeModel.lean`，网格子式能画在环面上 `EmbeddingBridgeContract.lean`）。
* `torusDrawingBridgeNonempty`：`TorusDrawingBridge` 加上 `[Nonempty V]` 的版本。
* `torusDrawingBridge`：`Statement.lean` 的 `TorusDrawingBridge`（空顶点集由 `isToroidal_of_isEmpty`）。
* `grunbaumNashWilliamsTop_of'`：整条定理推出拓扑版本，不再需要额外假设
  （四连通图顶点集非空，用的是 `torusDrawingBridgeNonempty`）。
-/

namespace GNW

open SimpleGraph

universe u

/-- 拓扑画法 ⇒ 能画在环面上（组合定义），顶点集非空。 -/
theorem isToroidal_of_hasTorusDrawing {V : Type*} [Fintype V] [Nonempty V] {G : SimpleGraph V}
    (h : HasTorusDrawing G) : G.IsToroidal := by
  obtain ⟨Dr⟩ := h
  rcases subsingleton_or_nontrivial V with hV | hV
  · exact Bridge.isToroidal_of_subsingleton G
  · exact Bridge.isToroidal_of_drawing Dr

/-- 顶点集非空时的 `TorusDrawingBridge`。 -/
def TorusDrawingBridgeNonempty : Prop :=
  ∀ (V : Type u) [Fintype V] [Nonempty V] (G : SimpleGraph V), HasTorusDrawing G → G.IsToroidal

theorem torusDrawingBridgeNonempty : TorusDrawingBridgeNonempty.{u} :=
  fun _ _ _ _ h => isToroidal_of_hasTorusDrawing h

/-- 空顶点集：空图能画在环面上（组合定义）。 -/
theorem isToroidal_of_isEmpty {V : Type*} [IsEmpty V] (G : SimpleGraph V) : G.IsToroidal := by
  refine ⟨G, le_rfl, fun u => isEmptyElim u, ?_⟩
  refine ⟨{ σ := 1, fst_σ := fun d => isEmptyElim d.fst, sameCycle := fun d => isEmptyElim d.fst },
    ?_⟩
  unfold SimpleGraph.RotationSystem.euler
  have h1 : Nat.card V = 0 := Nat.card_of_isEmpty
  have h2 : Nat.card G.edgeSet = 0 := by
    rw [Nat.card_eq_zero]
    left
    constructor
    rintro ⟨e, he⟩
    induction e using Sym2.ind with
    | h u _ => exact isEmptyElim u
  rw [h1, h2]
  positivity

/-- `TorusDrawingBridge`：有限简单图的拓扑画法 ⇒ 能画在环面上（组合定义）。 -/
theorem torusDrawingBridge : TorusDrawingBridge.{u} := by
  intro V _ G h
  rcases isEmpty_or_nonempty V with hV | hV
  · exact isToroidal_of_isEmpty G
  · exact isToroidal_of_hasTorusDrawing h

/-- 整条定理推出拓扑版本。 -/
theorem grunbaumNashWilliamsTop_of' (h : GrunbaumNashWilliams.{u}) :
    GrunbaumNashWilliamsTop.{u} := by
  intro V _ _ G _ h4 hd
  have h2 := two_le_natCard_of_four_connected h4
  haveI : Nonempty V := (Nat.card_pos_iff.1 (by omega)).1
  exact h V G h4 (isToroidal_of_hasTorusDrawing hd)

end GNW
