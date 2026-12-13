module

public import GNW.PlanarOzekiII
public import GNW.PlanarOzekiMainF

@[expose] public section

/-!
# Ozeki 定理 2 (I) 的 2 连通情形（Claim 1 之后的主体）

`ozeki_I_twoConnected` 由 GNW/PlanarOzekiMainF.lean 的 `ozeki_I_twoConnected_F` 给出（G2 的 `ozStep1_reduce` 加 F2 的 `OzStep1.ozeki_fin`，后者把外圈起点挪到 y、套 Thomas–Yu (2.6) 的分组拼接）。另一条路线：GNW/PlanarOzMSetup.lean 的 `ozekiM_twoConnected`：先用 G2 的
`ozStep1_reduce`（交换 `x`、`y`，镜像，换起点，在 `H` 中取 `T_H`）得到 `OzStep1` 数据；外圈长 `j+3`、`y = c (j+2)`
时用 y 剥离，否则造出 `OzS`，用 `OzS.main`（GNW/PlanarOzMAsm.lean）：`G - (C[x,u1] ∪ T_H)` 的分支按在
`C[x,u1]` 上的附着区间分组（GNW/PlanarOzMBridge.lean、PlanarOzMClaim.lean），每个极大区间上用 (I)/(II-a)/(II-b)
（GNW/PlanarOzMFace.lean），拼成 `T` 并核对。设计说明 /Users/firef1y/grunbaumnw-lean/OZMAIN_b.md。
GNW/PlanarOzeki.lean 的同时归纳调用本文件的 `ozeki_I_twoConnected`。所有者：b 组 O2。
-/

open Classical

namespace GNW

namespace PGraph

variable {V : Type*} (P : PGraph V)

/-- Ozeki 定理 2 (I) 的 2 连通情形：对顶点数更少的图 (I)(II) 都成立时，2 连通的 \`P\` 满足 (I)。 -/
theorem ozeki_I_twoConnected
    (hIH : ∀ Q : PGraph V, Q.verts.card < P.verts.card →
      OzekiIProp Q ∧ OzekiIIaProp Q ∧ OzekiIIbProp Q)
    (h2 : P.TwoConnected) {u0 v0 x y a b : V} (h0 : P.adj u0 v0) (hx : P.OnFace u0 v0 x)
    (hy : y ∈ P.verts) (hyf : P.OnFace u0 v0 y) (hxy : x ≠ y) (hab : P.DartOnFace u0 v0 a b)
    (hpath : ∃ l, P.IsPathFT l x y ∧ UsesEdge l a b) :
    ∃ l, P.IsPathFT l x y ∧ UsesEdge l a b ∧ P.IsTutte l.toFinset ∧
      P.Controls l.toFinset {z | P.OnFace u0 v0 z} :=
  P.ozeki_I_twoConnected_F hIH h2 h0 hx hy hyf hxy hab hpath

end PGraph

end GNW
