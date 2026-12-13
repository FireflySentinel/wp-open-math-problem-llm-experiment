module

public import GNW.PlanarBasic
public import GNW.PlanarFaceDelete
public import GNW.PlanarGlue
public import GNW.PlanarJordanFacts
public import GNW.PlanarOzekiII
public import GNW.PlanarOzekiSplit
public import GNW.PlanarOzekiGen
public import GNW.PlanarOzekiExpose
public import GNW.PlanarBridgeCross

@[expose] public section

/-!
# Ozeki (i) 2 连通情形：共享定义

`ozeki_I_twoConnected`（GNW/PlanarOzekiMain.lean）的证明拆成若干文件（GNW/PlanarOzM*.lean），
这里放它们共用的定义：外圈编号 `OCyc`、基本设置 `OzB`（外圈、`A = C[x,u1]`、`T_H`）、
`OzS`（再加上 `w` 的位置与 `T_H` 在 `H` 中的 Tutte 性质）、附着区间、`W_I`、`S_I`、归纳假设 `IHyp`。
设计说明见 /Users/firef1y/grunbaumnw-lean/OZMAIN_b.md。所有者：b 组 O2。
-/

open Classical

namespace GNW

namespace PGraph

variable {V : Type*} (P : PGraph V)

/-- Ozeki 定理 2 (II-a) 的陈述（命题形式）。 -/
def OzekiIIaProp (Q : PGraph V) : Prop :=
  ∀ ⦃u0 v0 : V⦄ ⦃i k j : ℕ⦄, Q.adj u0 v0 → i < k → k < j → Q.SegInj u0 v0 i j →
    ∃ l, Q.IsPathFT l (Q.faceSeq u0 v0 k) (Q.faceSeq u0 v0 j) ∧ Q.faceSeq u0 v0 i ∉ l ∧
      Q.IsTutte (insert (Q.faceSeq u0 v0 i) l.toFinset) ∧
      Q.Controls (insert (Q.faceSeq u0 v0 i) l.toFinset) (Q.faceSeg u0 v0 i j)

/-- Ozeki 定理 2 (II-b) 的陈述（命题形式）。 -/
def OzekiIIbProp (Q : PGraph V) : Prop :=
  ∀ ⦃u0 v0 z₁ z₂ : V⦄ ⦃i j : ℕ⦄, Q.adj u0 v0 → i < j → Q.SegInj u0 v0 i j →
    Q.OnFace u0 v0 z₁ → Q.OnFace u0 v0 z₂ → z₁ ∉ Q.faceSeg u0 v0 i j → z₂ ∉ Q.faceSeg u0 v0 i j →
    ∃ l, Q.IsPathFT l (Q.faceSeq u0 v0 i) (Q.faceSeq u0 v0 j) ∧ z₁ ∉ l ∧ z₂ ∉ l ∧
      Q.IsTutte (l.toFinset ∪ {z₁, z₂}) ∧
      Q.Controls (l.toFinset ∪ {z₁, z₂}) (Q.faceSeg u0 v0 i j)

/-- 归纳假设：对点数更少的图，(I) 的一般形式与 (II-a)、(II-b) 都成立。 -/
def IHyp : Prop :=
  ∀ Q : PGraph V, Q.verts.card < P.verts.card → OzekiGProp Q ∧ OzekiIIaProp Q ∧ OzekiIIbProp Q

/-- 基本设置（方向已规范化）：外面是长 `n` 的圈，`c t = faceSeq u0 v0 t`，`c 0 = x`，`c m = u1`，
`c (m+1) = u2`，`y = c ty`；`A = C[x, u1] = outerSeg u0 v0 m`；`T_H` 是 `G - A` 中从 `u2` 到 `y` 的路。 -/
structure OzB where
  u0 : V
  v0 : V
  n : ℕ
  hC : P.IsFaceCycle u0 v0 n
  m : ℕ
  ty : ℕ
  hty : m + 2 ≤ ty
  htyn : ty < n
  TH : List V
  hTH : P.IsPathFT TH (P.faceSeq u0 v0 (m + 1)) (P.faceSeq u0 v0 ty)
  hTHA : ∀ z ∈ TH, z ∉ P.outerSeg u0 v0 m
  h2 : P.TwoConnected
  hyx : ¬ (n = m + 3 ∧ ty = m + 2)

namespace OzB

variable {P} (B : P.OzB)

/-- 外圈编号 `c t = faceSeq u0 v0 t`。 -/
noncomputable def c (t : ℕ) : V := P.faceSeq B.u0 B.v0 t

/-- `y = c ty`。 -/
noncomputable def y : V := B.c B.ty

/-- `A = C[x, u1] = {c 0, …, c m}`。 -/
noncomputable def A : Finset V := P.outerSeg B.u0 B.v0 B.m

/-- `T_H` 的点集。 -/
noncomputable def Tset : Finset V := B.TH.toFinset

/-- `S0 = V(C[x,u1]) ∪ V(T_H)`。 -/
noncomputable def S0 : Finset V := B.A ∪ B.Tset

/-- 点在外圈上。 -/
def OnC (z : V) : Prop := P.OnFace B.u0 B.v0 z

/-- 外圈上第 `p` 到第 `q` 个点。 -/
noncomputable def Cseg (p q : ℕ) : Finset V := (Finset.Icc p q).image B.c

/-- `G - S0` 中 `u` 所在分支在 `A` 上的附着点恰好落在 `[p, q]` 中，且两端都是附着点（`p < q ≤ m`）。 -/
def IvOf (u : V) (p q : ℕ) : Prop :=
  p < q ∧ q ≤ B.m ∧ B.c p ∈ P.att B.S0 u ∧ B.c q ∈ P.att B.S0 u ∧
    ∀ t ≤ B.m, B.c t ∈ P.att B.S0 u → p ≤ t ∧ t ≤ q

/-- 区间 `[p, q]` 上的 `B*` 的点集 `W_I`：`C[p, q]`，以及附着区间含于 `[p, q]` 的分支（连同附着点）。 -/
noncomputable def W (p q : ℕ) : Finset V :=
  B.Cseg p q ∪ P.verts.filter (fun v => ∃ u ∈ P.verts \ B.S0, ∃ p' q', B.IvOf u p' q' ∧
    p ≤ p' ∧ q' ≤ q ∧ (v ∈ P.comp B.S0 u ∨ v ∈ P.att B.S0 u))

/-- `[p, q]` 是极大附着区间。 -/
def MaxIv (p q : ℕ) : Prop :=
  (∃ u ∈ P.verts \ B.S0, B.IvOf u p q) ∧
    ∀ u ∈ P.verts \ B.S0, ∀ p' q', B.IvOf u p' q' → p' ≤ p → q ≤ q' → p' = p ∧ q' = q

/-- `S_I = W_I ∩ V(T_H)`。 -/
noncomputable def SI (p q : ℕ) : Finset V := B.W p q ∩ B.Tset

/-- `W_I` 上的诱导子图 `B*`（`W ⊆ verts` 由 `PlanarOzMBridge.W_subset` 给出）。 -/
noncomputable def Bstar (p q : ℕ) (hW : B.W p q ⊆ P.verts) : PGraph V :=
  P.restrict (P.indData (B.W p q) hW)

end OzB

/-- 完整设置：再加上 `w = c tw`（`T_H` 经过它，且 `H` 中从 `u2` 到 `y` 的路不经过外圈上更靠近 `x` 的点），
以及 `T_H` 在 `H` 中的 Tutte 性质（用 `G` 中 `S0` 的分支写出：分支在 `T_H` 上至多 3 个附着点；
分支含外面上的点或与 `A` 相邻时至多 2 个）。 -/
structure OzS where
  B : P.OzB
  tw : ℕ
  htw1 : B.m + 1 ≤ tw
  htw2 : tw < B.n
  htw3 : B.c tw ∈ B.TH
  hmax : ∀ t, tw < t → t < B.n → ∀ l : List V, P.IsPathFT l (B.c (B.m + 1)) B.y →
    (∀ z ∈ l, z ∉ B.A) → B.c t ∉ l
  hT3 : ∀ u ∈ P.verts \ B.S0, (P.att B.S0 u ∩ B.Tset).card ≤ 3
  hT2 : ∀ u ∈ P.verts \ B.S0,
    (∃ v ∈ P.comp B.S0 u, B.OnC v ∨ ∃ a ∈ B.A, P.adj v a) → (P.att B.S0 u ∩ B.Tset).card ≤ 2

end PGraph

end GNW
