module

public import GNW.TorusFamily
public import GNW.Statement
public import GNW.TorusCylArc
public import GNW.TorusCylLink
public import GNW.TorusCylGlue
public import GNW.TorusCylSpans

@[expose] public section

/-!
# 生成圈组（PROOF.md 3.3）

接口由 br-gnw-lean-d 定下。沿紧围线 `S` 切成圆柱，用另一条紧围线 `S'` 在圆柱里的一段作截弧，
切成盘；圈组 `A` 在盘里给出平行配对的接线；引理 1 与 2.5 给出同配对、覆盖全盘的接线；粘回得到同类的
生成圈组。

* GNW/TorusCylBasic.lean：圆柱、截弧 `CylArc`、紧围线的局部结构。
* GNW/TorusCylArc.lean：截弧的存在。
* GNW/TorusCylDisc.lean：盘与端点 `CylDisc`。
* GNW/TorusCylLink.lean：平行配对的接线。
* GNW/TorusCylGlue.lean：粘回。
* GNW/TorusCylSpans.lean：`CylDisc.spans`（2.5 的条件：投影、唯一副本、三个不同的原顶点）。
* 本文件：总装。
-/


namespace GNW.CMap.TorusCoords

open SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- **PROOF.md 3.3**：生成圈组。 -/
theorem exists_spanning_family (h4 : G.IsKVertexConnected 4) (hnp : ¬ G.IsPlanar)
    (ρ : G.RotationSystem) (hT : ρ.toCMap.IsTorus) {τ : ρ.toCMap.TorusCoords} (hτ : τ.IsGood)
    {A : Finset G.Dart} (hA : ρ.toCMap.IsFamily A) {a : ℤ × ℤ} (ha : a ≠ 0)
    (hcyc : ∀ C ∈ ρ.toCMap.famCycles A, τ.cls C = a)
    {n : ℕ} (S : ρ.toCMap.VFCurve n) (hS : S.IsSimple)
    (hSN : ((n + 1 : ℕ) : ℤ) = det (τ.cls A) (τ.curveCls S))
    {n' : ℕ} (S' : ρ.toCMap.VFCurve n') (hS' : S'.IsSimple)
    (hS'N : ((n' + 1 : ℕ) : ℤ) = det (τ.cls A) (τ.curveCls S'))
    (hcross : det (τ.curveCls S') (τ.curveCls S) ≠ 0) :
    ∃ A' : Finset G.Dart, ρ.toCMap.IsFamily A' ∧ (∀ v : ρ.toCMap.Vertex, ∃ d ∈ A', ρ.toCMap.vert d = v) ∧
      τ.cls A' = τ.cls A ∧ (ρ.toCMap.famCycles A').card = (ρ.toCMap.famCycles A).card ∧
      ∀ C ∈ ρ.toCMap.famCycles A', τ.cls C = a := by
  obtain ⟨CA, hpos⟩ := exists_cylArc hT hτ hA S hS hSN S' hS' hS'N hcross
  have hZ : S.cut.IsSphere := cut_isSphere_of_tight hT hτ hA hS hSN
  obtain ⟨CD⟩ := CA.exists_cylDisc hS
  have hMs := ρ.toCMap_isSimple
  obtain ⟨F0, hF0⟩ := CD.exists_linkage hMs hZ hτ hA hSN hpos
  obtain ⟨F, hF, hTu⟩ := (CD.K hMs hZ).lemma1 CD.pairing CD.pairing_noncrossing CD.pairing_leaves F0 hF0
  have hspan := CD.spans h4 hnp ρ hZ F hF hTu
  exact CD.glue hT hMs hS hZ hτ hA ha hcyc hSN hpos F hF hspan

end GNW.CMap.TorusCoords
