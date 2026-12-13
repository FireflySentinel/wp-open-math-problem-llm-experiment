module

public import GNW.DiscLemma1
public import GNW.DiscLemma2
public import GNW.EmbeddingPGraph
public import GNW.DiscBridgeA
public import GNW.DiscBridgeB
public import GNW.DiscBridgeSpans
public import GNW.DiscBridgePDisc
public import GNW.DiscBridgeRev

@[expose] public section

/-!
# 盘部分的对外结论（CMap 版，给第 3–6 节用）

盘 `K : Disc M`、接线（边集）`K.IsLinkage P F`、`K.IsTutte`、`K.Spans` 定义在 GNW/DiscBasic.lean。
内部证明在 PGraph 上做（GNW/DiscLemma1.lean、GNW/DiscLemma2.lean），这里转换过来：
简单球面地图 `M` 经 `CMap.toPGraph`（GNW/EmbeddingPGraph.lean）变成 `PGraph M.Vertex`，
盘变成 `K.toPDisc : PDisc M.Vertex K.n`（`K.compat_toPDisc`），边集接线与路族接线互相转换
（GNW/DiscBridgeA.lean 的 `linkageOf`、GNW/DiscBridgeB.lean 的 `edgesOf`）。

* `Disc.lemma1`：引理 1。
* `Disc.cor3`：推论 3（平行列与其中一段改成折返；配对用 `stripNat`/`stripFoldNat` 公式给出）。
* `Disc.cor3_rev`：推论 3 的另一方向折返（`stripFoldRevNat`），在 GNW/DiscBridgeRev.lean。
* `Disc.spans_of_fourConn`：2.5 的一般部分：遗漏分支内点在 `G` 中只有一个副本且全部关联边都在盘中，
  分支之外至少有 4 个原顶点，则四连通排除遗漏分支，接线覆盖全盘。
-/

open Classical

namespace GNW

namespace Disc

variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D} (K : Disc M)

/-- **引理 1**（对外）。 -/
theorem lemma1 (P : Pairing K.n) (hnc : P.NonCrossing) (hl : P.leaves.card ≤ 3) (F : Finset D)
    (hF : K.IsLinkage P F) : ∃ F', K.IsLinkage P F' ∧ K.IsTutte F' := by
  obtain ⟨L', hT, -⟩ := PDisc.lemma1 K.toPDisc P hnc hl (linkageOf K.compat_toPDisc hF)
  exact ⟨edgesOf L', isLinkage_edgesOf K.compat_toPDisc L', isTutte_edgesOf K.compat_toPDisc L' hT⟩

/-- **推论 3**（对外）。端点 `K.n = 2Kk + e1 + e2` 个，按 GNW/DiscLemma2.lean 文件头的次序编号。 -/
theorem cor3 {Kk e1 e2 s e : ℕ} (he1 : e1 ≤ 1) (he2 : e2 ≤ 1) (hs : 1 ≤ s) (hse : s < e)
    (heK : e ≤ Kk) (hn : K.n = 2 * Kk + e1 + e2) (P P' : Pairing K.n)
    (hP : ∀ j : Fin K.n, (P.π j : ℕ) = stripNat Kk e1 j)
    (hP' : ∀ j : Fin K.n, (P'.π j : ℕ) = stripFoldNat Kk e1 s e j)
    (F F' : Finset D) (hF : K.IsLinkage P F) (hF' : K.IsLinkage P' F')
    (hsame : ∀ j : Fin K.n, ¬ InBlock Kk e1 s e j → ∀ d,
      (d ∈ F ∧ M.FReach F (K.t j) (M.vert d)) ↔ (d ∈ F' ∧ M.FReach F' (K.t j) (M.vert d))) :
    ∃ F'', K.IsLinkage P' F'' ∧ K.IsTutte F'' := by
  have hc := K.compat_toPDisc
  have hπ : ∀ j : Fin K.n, ¬ InBlock Kk e1 s e j → P.π j = P'.π j := by
    intro j hj
    apply Fin.ext
    rw [hP, hP']
    unfold InBlock at hj
    unfold stripFoldNat
    split_ifs <;> omega
  have hsame' : ∀ j : Fin K.n, ¬ InBlock Kk e1 s e j →
      (linkageOf hc hF).path j = (linkageOf hc hF').path j :=
    fun j hj => Bridge.lpath_congr (hπ j hj) (hsame j hj)
  obtain ⟨x0, n, hsph, hdeg, hhead, hterm, hloop, hmulti⟩ := K
  change n = 2 * Kk + e1 + e2 at hn
  subst hn
  obtain rfl : P = Pairing.strip Kk e1 e2 he1 he2 := Bridge.pairing_eq fun j => hP j
  obtain rfl : P' = Pairing.stripFold Kk e1 e2 he1 he2 s e hs hse heK :=
    Bridge.pairing_eq fun j => hP' j
  obtain ⟨L, hT⟩ := PDisc.cor3 he1 he2 hs hse heK _ (linkageOf hc hF) (linkageOf hc hF') hsame'
  exact ⟨edgesOf L, isLinkage_edgesOf hc L, isTutte_edgesOf hc L hT⟩

/-- **2.5（一般部分）**。`p` 是盘顶点到 `G` 顶点的投影。未选的盘点 `v` 是 `p v` 唯一的副本，
且 `p v` 在 `G` 中的每个邻点都由 `v` 出发的一条盘边投影得到；每个遗漏分支的投影之外至少有 4 个顶点。
则 Tutte 接线覆盖全盘。 -/
theorem spans_of_fourConn {V0 : Type*} [Fintype V0] [DecidableEq V0] (G : SimpleGraph V0)
    (hG : G.IsKVertexConnected 4) (P : Pairing K.n) (F : Finset D) (hF : K.IsLinkage P F)
    (hT : K.IsTutte F) (p : M.Vertex → V0)
    (hcopy : ∀ v, v ≠ K.ω → ¬ K.Sel F v →
      (∀ w, w ≠ K.ω → p w = p v → w = v) ∧
      ∀ u, G.Adj (p v) u → ∃ d, M.vert d = v ∧ K.IsDiscDart d ∧ p (M.head d) = u)
    (hbig : ∀ v, v ≠ K.ω → ¬ K.Sel F v →
      4 ≤ ((Finset.univ : Finset V0).filter fun u => ∀ w, K.SameComp F v w → p w ≠ u).card) :
    K.Spans F :=
  K.spans_of_fourConn_core G hG P F hF hT p hcopy hbig

end Disc

end GNW
