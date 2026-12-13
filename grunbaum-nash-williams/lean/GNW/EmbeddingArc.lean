module

public import GNW.Embedding

@[expose] public section

/-!
# 只在顶点处碰图的弧

圆柱（两个指定边界面 `bL`、`bR` 的球面地图）上从一侧边界到另一侧边界的弧：从面 `bL` 出发，
依次穿过 `m + 1` 个顶点（第 `i` 个顶点处从角 `inC i` 进、从角 `outC i` 出），在面 `bR` 结束。
端点落在边界顶点上的弧，就是第一个（或最后一个）角对的进角（出角）落在边界面里。
沿弧切开（`VFArc.cut`，即 `splitCorners`）把两个边界面连成一个，得到盘。
-/

open Equiv Function

namespace GNW.CMap

variable {D : Type*} (M : CMap D)

/-- 从面 `bL` 到面 `bR`、穿过 `m + 1` 个顶点的弧。 -/
structure VFArc (bL bR : M.Face) (m : ℕ) where
  /-- 进入第 `i` 个顶点时经过的角。 -/
  inC : Fin (m + 1) → D
  /-- 离开第 `i` 个顶点时经过的角。 -/
  outC : Fin (m + 1) → D
  same_vertex : ∀ i, M.σ.SameCycle (inC i) (outC i)
  ne : ∀ i, inC i ≠ outC i
  start : M.cornerFace (inC 0) = bL
  stop : M.cornerFace (outC (Fin.last m)) = bR
  same_face : ∀ i : Fin m, M.cornerFace (outC i.castSucc) = M.cornerFace (inC i.succ)

namespace VFArc

variable {M} {bL bR : M.Face} {m : ℕ} (A : M.VFArc bL bR m)

/-- 弧经过的第 `i` 个顶点。 -/
def vertex (i : Fin (m + 1)) : M.Vertex := M.vert (A.inC i)

/-- 弧从第 `i` 个顶点走到第 `i+1` 个顶点时所在的面。 -/
def innerFace (i : Fin m) : M.Face := M.cornerFace (A.outC i.castSucc)

/-- 简单弧：顶点两两不同，内部经过的面两两不同且都不是两个边界面，两个边界面不同。 -/
def IsSimple : Prop :=
  Injective A.vertex ∧ Injective A.innerFace ∧ (∀ i, A.innerFace i ≠ bL ∧ A.innerFace i ≠ bR) ∧
    bL ≠ bR

/-- 弧的角对列表。 -/
def pairs : List (D × D) := (List.finRange (m + 1)).map fun i => (A.inC i, A.outC i)

/-- 沿弧切开。 -/
def cut [DecidableEq D] : CMap D := M.splitCorners A.pairs

end VFArc

end GNW.CMap
