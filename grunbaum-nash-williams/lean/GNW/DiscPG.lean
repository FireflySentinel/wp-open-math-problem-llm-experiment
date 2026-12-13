module

public import GNW.PlanarBasic
public import GNW.DiscBasic

@[expose] public section

/-!
# 盘（PGraph 版）

盘内的全部论证都在 b 的 `GNW.PGraph` 上做。盘 `D : PDisc V n`：

* `D.Γ` 是平面图，`D.ω` 是盘外的中心点；
* 端点 `D.t i`（`i : Fin n`）恰是 `ω` 的全部邻点，两两不同，按 `ω` 处的旋转次序排列：
  `rot ω (t i) = t (i+1)`；
* 第 `i` 段盘边（从 `t i` 到 `t (i+1)`）就是 `ω` 处这个角所在的面，即半边 `(t i, ω)` 所在的面；
  在这段盘边“露出”的点就是这个面上除 `ω` 以外的点（`D.seg i`）。

接线 `D.Linkage P`：对每个端点 `i` 给一条从 `t i` 到 `t (π i)` 的简单路，配对的两端给互逆的路，
不同对的路不交，都不经过 `ω`。选中点集 `L.S` 是 `ω` 加上各路的点。遗漏分支、附着点、
Tutte、受控都直接用 `PGraph.comp/att/IsTutte/Controls`（在 `Γ` 里删去 `L.S`）：
`ω` 的邻点都是端点，都已选中，所以这与在盘图 `Γ - ω` 里计算相同。
-/

open Classical

namespace GNW

/-- 盘（PGraph 版），`n` 个端点。 -/
structure PDisc (V : Type*) (n : ℕ) where
  Γ : PGraph V
  ω : V
  t : Fin n → V
  ω_mem : ω ∈ Γ.verts
  t_adj : ∀ i, Γ.adj ω (t i)
  t_all : ∀ v, Γ.adj ω v → ∃ i, t i = v
  t_inj : Function.Injective t
  t_rot : ∀ i, Γ.rot ω (t i) = t (finRotate n i)

namespace PDisc

variable {V : Type*} {n : ℕ} (D : PDisc V n)

/-- 第 `i` 段盘边（从 `t i` 到 `t (i+1)`）上露出的点。 -/
def seg (i : Fin n) : Set V := {x | x ≠ D.ω ∧ D.Γ.OnFace (D.t i) D.ω x}

/-- 盘图（去掉 `ω`）中、避开点集 `A` 的部分里的可达。 -/
def ReachOff (A : Set V) : V → V → Prop :=
  D.Γ.ReachIn {z | z ∈ D.Γ.verts ∧ z ≠ D.ω ∧ z ∉ A}

/-- 配对 `P` 的接线。 -/
structure Linkage (P : Pairing n) where
  path : Fin n → List V
  isPath : ∀ i, D.Γ.IsPathFT (path i) (D.t i) (D.t (P.π i))
  symm : ∀ i, path (P.π i) = (path i).reverse
  avoid : ∀ i, D.ω ∉ path i
  disj : ∀ i j, j ≠ i → j ≠ P.π i → List.Disjoint (path i) (path j)

variable {D}

/-- 接线经过的点。 -/
noncomputable def Linkage.sel {P : Pairing n} (L : D.Linkage P) : Finset V :=
  Finset.univ.biUnion fun i => (L.path i).toFinset

/-- 选中点集：`ω` 与接线经过的点。 -/
noncomputable def Linkage.S {P : Pairing n} (L : D.Linkage P) : Finset V := insert D.ω L.sel

/-- Tutte 接线：每个遗漏分支至多三个附着点。 -/
def Linkage.IsTutte {P : Pairing n} (L : D.Linkage P) : Prop := D.Γ.IsTutte L.S

/-- 接线控制第 `i` 段盘边：在这段露出的遗漏分支至多两个附着点。 -/
def Linkage.Ctrl {P : Pairing n} (L : D.Linkage P) (i : Fin n) : Prop :=
  D.Γ.Controls L.S (D.seg i)

/-- 叶区所对的盘边段都受控：配对 `π i = i+1` 时第 `i` 段受控。略过点（`π i = i`）不要求。 -/
def Linkage.CtrlLeaves {P : Pairing n} (L : D.Linkage P) : Prop :=
  ∀ i, P.π i = finRotate n i → L.Ctrl i

end PDisc

end GNW
