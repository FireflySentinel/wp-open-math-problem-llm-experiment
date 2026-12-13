module

public import GNW.Embedding

@[expose] public section

/-!
# 盘与接线（PROOF.md 第 2 节的公共定义）

盘的表示：球面地图 `M`（`M.IsSphere`）上取一个中心点 `ω = M.vert x0`，它在盘外，
按盘边的次序连到各个端点。端点 `i : Fin n` 是 `ω` 处的第 `i` 个半边 `(σ^i) x0` 的头，
`n` 是 `ω` 的度。盘图就是去掉 `ω` 以后的部分。相邻两端点之间的盘边段，就是 `ω` 处相应的角。

接线用边集表示：`F : Finset D` 是一组对 `α` 封闭、不碰 `ω` 的半边。
-/

open Equiv Function

namespace GNW

namespace CMap

variable {D : Type*} [Fintype D] [DecidableEq D] (M : CMap D)

/-- 半边集 `F` 在顶点 `v` 处的度（`F` 中以 `v` 为尾的半边数）。 -/
def degIn (F : Finset D) (v : M.Vertex) : ℕ := (F.filter fun d => M.vert d = v).card

/-- 沿半边集 `F` 可以从 `v` 走到 `w`。 -/
def FReach (F : Finset D) : M.Vertex → M.Vertex → Prop :=
  Relation.ReflTransGen fun v w => ∃ d ∈ F, M.vert d = v ∧ M.head d = w

end CMap

/-- 端点上的配对：`Fin n` 上的对合，不动点是略过点（单点路）。 -/
structure Pairing (n : ℕ) where
  π : Fin n → Fin n
  invol : ∀ i, π (π i) = i

namespace Pairing

variable {n : ℕ} (P : Pairing n)

/-- 配对画成弦时互不交叉。 -/
def NonCrossing : Prop := ∀ i j : Fin n, i < j → j < P.π i → P.π i < P.π j → False

/-- 叶区：在盘边上相邻的一对（或一个略过点）。 -/
def leaves : Finset (Fin n) :=
  Finset.univ.filter fun i => P.π i = i ∨ (P.π i).val = (i.val + 1) % n

end Pairing

/-- 盘：球面地图 `M` 与中心点 `ω = M.vert x0`，`ω` 的度为 `n`；
端点（`ω` 处各半边的头）两两不同且都不是 `ω`；地图没有自环和重边。 -/
structure Disc {D : Type*} [Fintype D] [DecidableEq D] (M : CMap D) where
  x0 : D
  n : ℕ
  sphere : M.IsSphere
  deg_ω : (Finset.univ.filter fun d => M.vert d = M.vert x0).card = n
  head_ne : ∀ d, M.vert d = M.vert x0 → M.head d ≠ M.vert x0
  term_inj : ∀ i j : Fin n, M.head ((M.σ ^ (i : ℕ)) x0) = M.head ((M.σ ^ (j : ℕ)) x0) → i = j
  /-- 没有自环。 -/
  noLoop : ∀ d, M.head d ≠ M.vert d
  /-- 没有重边。 -/
  noMulti : ∀ d e, M.vert d = M.vert e → M.head d = M.head e → d = e

namespace Disc

variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D} (K : Disc M)

/-- 中心点。 -/
def ω : M.Vertex := M.vert K.x0

/-- 第 `i` 个端点所在的 `ω` 处半边。 -/
def tDart (i : Fin K.n) : D := (M.σ ^ (i : ℕ)) K.x0

/-- 第 `i` 个端点。 -/
def t (i : Fin K.n) : M.Vertex := M.head (K.tDart i)

/-- 配对 `P` 的接线：`F` 是盘图中的一组边，各顶点度至多二，端点度为一（略过点为零），
其余顶点度不为一；每个端点沿 `F` 连到配对的端点；`F` 中没有不含端点的分支（没有多余的圈）。 -/
structure IsLinkage (P : Pairing K.n) (F : Finset D) : Prop where
  α_mem : ∀ d ∈ F, M.α d ∈ F
  avoid : ∀ d ∈ F, M.vert d ≠ K.ω
  deg_le : ∀ v, M.degIn F v ≤ 2
  deg_t : ∀ i, M.degIn F (K.t i) = if P.π i = i then 0 else 1
  deg_ne_one : ∀ v, (∀ i, v ≠ K.t i) → M.degIn F v ≠ 1
  conn : ∀ i, M.FReach F (K.t i) (K.t (P.π i))
  noCycle : ∀ d ∈ F, ∃ i, M.FReach F (M.vert d) (K.t i)

/-- 接线选中的顶点：`F` 经过的顶点和全部端点。 -/
def Sel (F : Finset D) (v : M.Vertex) : Prop := M.degIn F v ≠ 0 ∨ ∃ i, v = K.t i

/-- 盘图中不碰 `ω` 的半边。 -/
def IsDiscDart (d : D) : Prop := M.vert d ≠ K.ω ∧ M.head d ≠ K.ω

/-- 在盘图删去选中点以后的同一分支中。 -/
def SameComp (F : Finset D) : M.Vertex → M.Vertex → Prop :=
  Relation.ReflTransGen fun v w => ∃ d, K.IsDiscDart d ∧ M.vert d = v ∧ M.head d = w ∧
    ¬ K.Sel F v ∧ ¬ K.Sel F w

/-- 未选点 `v` 所在遗漏分支的附着点。 -/
def attach (F : Finset D) (v : M.Vertex) : Set M.Vertex :=
  {u | K.Sel F u ∧ ∃ w d, K.SameComp F v w ∧ K.IsDiscDart d ∧ M.vert d = w ∧ M.head d = u}

/-- Tutte 接线：每个遗漏分支至多三个附着点。 -/
def IsTutte (F : Finset D) : Prop :=
  ∀ v, v ≠ K.ω → ¬ K.Sel F v → (K.attach F v).ncard ≤ 3

/-- 接线覆盖盘图的全部顶点。 -/
def Spans (F : Finset D) : Prop := ∀ v, v ≠ K.ω → K.Sel F v

end Disc

end GNW
