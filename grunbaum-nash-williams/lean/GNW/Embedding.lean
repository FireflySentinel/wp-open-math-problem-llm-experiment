module

public import Mathlib

@[expose] public section

/-!
# 组合嵌入（定义层）

本文件给出整个形式化共用的定义层：

* 组合地图 `GNW.CMap D`：有限半边集合 `D` 上的两个置换，`σ`（绕顶点的旋转）与
  `α`（无不动点的对合，把半边翻成同一条边的另一半）。顶点、边、面分别是
  `σ`、`α`、`φ = σ * α` 的轨道。这是可定向闭曲面上胞腔嵌入的标准组合描述，允许重边和自环，
  所以切开以后出现的多重图也直接是 `CMap`。
* 角：半边 `c` 同时代表顶点 `vert c` 处从 `c` 转到 `σ c` 的那个角。角 `c` 所在的面是
  `face (σ c) = face (α c)`（见 `CMap.cornerFace`）。
* 球面地图（连通且 `V - E + F = 2`）与环面地图（连通且 `V - E + F = 0`）。
* 简单图上的旋转系统 `SimpleGraph.RotationSystem`，它给出 `CMap G.Dart`。
* 图能画在球面上、能画在环面上（`SimpleGraph.IsPlanar`、`SimpleGraph.IsToroidal`）。
* 有限 `k` 顶点连通（`SimpleGraph.IsKVertexConnected`）。
* 沿只在顶点处碰图的闭曲线切开：曲线在第 `i` 个顶点处从角 `c i` 进来、从角 `e i` 出去，
  切开就是把每个这样的顶点按这两个角劈成两份，即 `σ' = σ * ∏ swap (c i) (e i)`；
  半边和边都不变，所以盘中的路径和粘回后的路径是同一批半边。粘回是再乘一次同一组对换。

切开后的圆柱或盘仍是一个 `CMap`：曲线经过的那些面被劈开，曲线两侧的半面并入
新出现的边界面（洞）。圆柱是有两个指定边界面的球面地图，盘是有一个指定边界面的球面地图。
-/

open Equiv Function

namespace GNW

/-! ## 组合地图 -/

/-- 有向组合地图。`σ` 是绕顶点的旋转，`α` 是边对合（无不动点）。 -/
structure CMap (D : Type*) where
  /-- 绕顶点的旋转（顶点 = `σ` 的轨道）。 -/
  σ : Perm D
  /-- 边对合（边 = `α` 的轨道）。 -/
  α : Perm D
  α_α : ∀ d, α (α d) = d
  α_ne : ∀ d, α d ≠ d

namespace CMap

variable {D : Type*} (M : CMap D)

/-- 面置换：沿半边 `d` 走到它的头，再在头处按 `σ` 转一格。面 = `φ` 的轨道。 -/
def φ : Perm D := M.σ * M.α

@[simp] lemma φ_apply (d : D) : M.φ d = M.σ (M.α d) := rfl

@[simp] lemma α_α' (d : D) : M.α (M.α d) = d := M.α_α d

lemma α_symm_apply (d : D) : M.α.symm d = M.α d := by
  apply M.α.injective; simp

/-- 半边的“同顶点”等价关系。 -/
def vertexSetoid : Setoid D := Perm.SameCycle.setoid M.σ
/-- 半边的“同边”等价关系。 -/
def edgeSetoid : Setoid D := Perm.SameCycle.setoid M.α
/-- 半边的“同面”等价关系。 -/
def faceSetoid : Setoid D := Perm.SameCycle.setoid M.φ

/-- 顶点。 -/
def Vertex : Type _ := Quotient M.vertexSetoid
/-- 边。 -/
def Edge : Type _ := Quotient M.edgeSetoid
/-- 面。 -/
def Face : Type _ := Quotient M.faceSetoid

/-- 半边 `d` 的尾（出发的顶点）。 -/
def vert (d : D) : M.Vertex := Quotient.mk M.vertexSetoid d
/-- 半边 `d` 的头。 -/
def head (d : D) : M.Vertex := M.vert (M.α d)
/-- 半边所在的边。 -/
def edge (d : D) : M.Edge := Quotient.mk M.edgeSetoid d
/-- 半边所在的面（面在半边 `d` 的“左/右”取决于约定；固定为 `φ` 的轨道）。 -/
def face (d : D) : M.Face := Quotient.mk M.faceSetoid d

/-- 角 `c`（顶点 `vert c` 处从 `c` 转到 `σ c`）所在的面。 -/
def cornerFace (c : D) : M.Face := M.face (M.σ c)

lemma vert_eq_iff (d e : D) : M.vert d = M.vert e ↔ M.σ.SameCycle d e := Quotient.eq
lemma edge_eq_iff (d e : D) : M.edge d = M.edge e ↔ M.α.SameCycle d e := Quotient.eq
lemma face_eq_iff (d e : D) : M.face d = M.face e ↔ M.φ.SameCycle d e := Quotient.eq

@[simp] lemma vert_σ (d : D) : M.vert (M.σ d) = M.vert d :=
  (M.vert_eq_iff _ _).2 (Perm.SameCycle.refl _ _ |>.apply_left)

@[simp] lemma face_φ (d : D) : M.face (M.φ d) = M.face d :=
  (M.face_eq_iff _ _).2 (Perm.SameCycle.refl _ _ |>.apply_left)

@[simp] lemma edge_α (d : D) : M.edge (M.α d) = M.edge d :=
  (M.edge_eq_iff _ _).2 (Perm.SameCycle.refl _ _ |>.apply_left)

lemma face_α_eq_face_σ (c : D) : M.face (M.α c) = M.face (M.σ c) := by
  rw [← M.face_φ (M.α c)]; simp

lemma cornerFace_eq (c : D) : M.cornerFace c = M.face (M.α c) :=
  (M.face_α_eq_face_σ c).symm

lemma vert_surjective : Surjective M.vert := Quotient.mk_surjective
lemma face_surjective : Surjective M.face := Quotient.mk_surjective
lemma edge_surjective : Surjective M.edge := Quotient.mk_surjective

section Finite

variable [Fintype D] [DecidableEq D]

instance : DecidableRel M.vertexSetoid.r := Perm.instDecidableRelSameCycle M.σ
instance : DecidableRel M.edgeSetoid.r := Perm.instDecidableRelSameCycle M.α
instance : DecidableRel M.faceSetoid.r := Perm.instDecidableRelSameCycle M.φ

instance : Fintype M.Vertex := Quotient.fintype _
instance : Fintype M.Edge := Quotient.fintype _
instance : Fintype M.Face := Quotient.fintype _
instance : DecidableEq M.Vertex := Quotient.decidableEq
instance : DecidableEq M.Edge := Quotient.decidableEq
instance : DecidableEq M.Face := Quotient.decidableEq

end Finite

/-- 顶点数（`Nat.card`，不依赖实例）。 -/
noncomputable def numV : ℕ := Nat.card M.Vertex
/-- 边数。 -/
noncomputable def numE : ℕ := Nat.card M.Edge
/-- 面数。 -/
noncomputable def numF : ℕ := Nat.card M.Face

/-- Euler 示性数 `V - E + F`。 -/
noncomputable def euler : ℤ := (M.numV : ℤ) - M.numE + M.numF

/-- 地图连通：任意两个半边可以用 `σ` 与 `α` 互相到达。 -/
def Connected : Prop :=
  ∀ d e : D, Relation.ReflTransGen (fun x y => y = M.σ x ∨ y = M.α x) d e

/-- 球面地图：连通且 Euler 示性数为 2。 -/
def IsSphere : Prop := M.Connected ∧ M.euler = 2

/-- 环面地图：连通且 Euler 示性数为 0。 -/
def IsTorus : Prop := M.Connected ∧ M.euler = 0

/-- 地图的底图：两个顶点相邻当且仅当有一条半边从前者走到后者（允许自环、重边被合并）。 -/
def Adj (v w : M.Vertex) : Prop := ∃ d : D, M.vert d = v ∧ M.head d = w

/-! ## 切开与粘回 -/

section Split

variable [DecidableEq D]

/-- 按一组角对把顶点劈开：`σ' = σ * ∏ swap (c i) (e i)`。
在顶点 `v` 处的角对 `(c, e)`（`c ≠ e` 同在 `v` 处）把 `v` 的旋转圈劈成两段：
从 `σ e` 到 `c` 的一段和从 `σ c` 到 `e` 的一段。半边与 `α` 不变。 -/
def splitCorners (cs : List (D × D)) : CMap D where
  σ := M.σ * (cs.map fun p => swap p.1 p.2).prod
  α := M.α
  α_α := M.α_α
  α_ne := M.α_ne

@[simp] lemma splitCorners_α (cs : List (D × D)) : (M.splitCorners cs).α = M.α := rfl
@[simp] lemma splitCorners_nil : M.splitCorners [] = M := by
  cases M; simp [splitCorners]

end Split

/-- 只在顶点处碰图的闭曲线（组合描述）。曲线依次经过顶点；在第 `i` 个顶点处从角 `inC i`
进来、从角 `outC i` 出去（两者同在这个顶点，且不同，即真正穿过），然后在面
`cornerFace (outC i) = cornerFace (inC (i+1))` 内走到下一个顶点。 -/
structure VFCurve (n : ℕ) where
  /-- 进入第 `i` 个顶点时经过的角。 -/
  inC : Fin (n + 1) → D
  /-- 离开第 `i` 个顶点时经过的角。 -/
  outC : Fin (n + 1) → D
  same_vertex : ∀ i, M.σ.SameCycle (inC i) (outC i)
  ne : ∀ i, inC i ≠ outC i
  same_face : ∀ i, M.cornerFace (outC i) = M.cornerFace (inC (i + 1))

namespace VFCurve

variable {M} {n : ℕ} (S : M.VFCurve n)

/-- 曲线经过的第 `i` 个顶点。 -/
def vertex (i : Fin (n + 1)) : M.Vertex := M.vert (S.inC i)

/-- 曲线从第 `i` 个顶点走到第 `i+1` 个顶点时所在的面。 -/
def face (i : Fin (n + 1)) : M.Face := M.cornerFace (S.outC i)

/-- 简单闭曲线：经过的顶点两两不同，经过的面两两不同（每个面只穿过一次）。 -/
def IsSimple : Prop := Injective S.vertex ∧ Injective S.face

/-- 曲线的角对列表。 -/
def pairs : List (D × D) := (List.finRange (n + 1)).map fun i => (S.inC i, S.outC i)

/-- 沿曲线切开。 -/
def cut [DecidableEq D] : CMap D := M.splitCorners S.pairs

end VFCurve

end CMap

end GNW

/-! ## 简单图上的旋转系统、可画性与连通度 -/

namespace SimpleGraph

open GNW

variable {V : Type*} (G : SimpleGraph V)

/-- 半边翻转作为置换。 -/
def dartSymmPerm : Perm G.Dart where
  toFun := Dart.symm
  invFun := Dart.symm
  left_inv := Dart.symm_symm
  right_inv := Dart.symm_symm

/-- 简单图上的旋转系统：在每个顶点处把以它为尾的半边排成一个圈。 -/
structure RotationSystem where
  /-- 旋转。 -/
  σ : Perm G.Dart
  fst_σ : ∀ d, (σ d).fst = d.fst
  sameCycle : ∀ d e : G.Dart, d.fst = e.fst → σ.SameCycle d e

namespace RotationSystem

variable {G} (ρ : G.RotationSystem)

/-- 旋转系统给出的组合地图（半边集合就是 `G.Dart`）。 -/
def toCMap : CMap G.Dart where
  σ := ρ.σ
  α := G.dartSymmPerm
  α_α := Dart.symm_symm
  α_ne := fun d => Dart.symm_ne d

/-- 面数。 -/
noncomputable def numFaces : ℕ := ρ.toCMap.numF

/-- 嵌入的 Euler 示性数 `|V| - |E| + F`（顶点数含孤立点；本项目只在连通图上用）。 -/
noncomputable def euler : ℤ :=
  (Nat.card V : ℤ) - Nat.card G.edgeSet + ρ.numFaces

end RotationSystem

/-- 能无交叉地画在球面上：有旋转系统使 `V - E + F = 2`（连通图）。为了对不连通图也成立，
采用“是某个连通图的子图，而该连通图有 Euler 示性数为 2 的旋转系统”。 -/
def IsPlanar : Prop :=
  ∃ H : SimpleGraph V, G ≤ H ∧ H.Connected ∧ ∃ ρ : H.RotationSystem, ρ.euler = 2

/-- 能无交叉地画在环面上：是某个连通图（顶点集为空时允许空图）的子图，而该图有 Euler 示性数
`≥ 0` 的旋转系统（连通图的可定向亏格 `≤ 1`）。 -/
def IsToroidal : Prop :=
  ∃ H : SimpleGraph V, G ≤ H ∧ H.Preconnected ∧ ∃ ρ : H.RotationSystem, 0 ≤ ρ.euler

/-- 有限 `k` 顶点连通：顶点数大于 `k`，删去任意少于 `k` 个顶点后仍连通。 -/
def IsKVertexConnected (k : ℕ) : Prop :=
  (k : ℕ∞) < ENat.card V ∧ ∀ S : Set V, S.encard < k → (G.induce Sᶜ).Connected

end SimpleGraph
