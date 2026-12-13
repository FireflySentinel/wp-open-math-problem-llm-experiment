module

public import GNW.TorusSpan
public import GNW.TorusSixMain

@[expose] public section

/-!
# 两端的重数都等于 N 时（PROOF.md 第 6 节）

接口由 br-gnw-lean-d 定下。证明：GNW/TorusSixData.lean（设定）、GNW/TorusSixLevel.lean（层圈 `Q`）、
GNW/TorusSixArc.lean（先升后降的截弧）、GNW/TorusSixDisc.lean（盘中接线、叶数、引理 1、2.5、粘回）、
GNW/TorusSixLayout.lean（端点排列），合成在 GNW/TorusSixMain.lean。条带模块见 GNW/TorusStrip.lean。
-/

namespace GNW.CMap.TorusCoords

open SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- **PROOF.md 第 6 节**：紧围线 `S` 经过 `N = n + 1 ≥ 2` 个顶点；两端圈组 `A`、`B` 都恰有 `N` 个圈，每个圈与 `S`
的交数为 1，且 `cls A ≠ cls B`。则 `G` 有 Hamilton 圈。 -/
theorem six_hamiltonian (h4 : G.IsKVertexConnected 4) (hnp : ¬ G.IsPlanar)
    (ρ : G.RotationSystem) (hT : ρ.toCMap.IsTorus) {τ : ρ.toCMap.TorusCoords} (hτ : τ.IsGood)
    (hZ : τ.ZeroClassBd)
    {n : ℕ} (S : ρ.toCMap.VFCurve n) (hS : S.IsSimple) (hN : 1 ≤ n)
    {A B : Finset G.Dart} (hA : ρ.toCMap.IsFamily A) (hB : ρ.toCMap.IsFamily B)
    (hAk : (ρ.toCMap.famCycles A).card = n + 1) (hBk : (ρ.toCMap.famCycles B).card = n + 1)
    (hAc : ∀ C ∈ ρ.toCMap.famCycles A, det (τ.cls C) (τ.curveCls S) = 1)
    (hBc : ∀ C ∈ ρ.toCMap.famCycles B, det (τ.cls C) (τ.curveCls S) = 1)
    (hne : τ.cls A ≠ τ.cls B) :
    G.IsHamiltonian := by
  obtain ⟨E⟩ := SixData.exists_of hτ S hS hN hA hB hAk hBk hAc hBc hne
  refine six_hamiltonian_core h4 hnp ρ hT hτ hZ E fun CA hbL _ => ?_
  obtain ⟨CD⟩ := CA.exists_cylDisc E.hS
  exact ⟨CD, CD.layout_of_ee hbL CD.hN CD.c_eq⟩

end GNW.CMap.TorusCoords
