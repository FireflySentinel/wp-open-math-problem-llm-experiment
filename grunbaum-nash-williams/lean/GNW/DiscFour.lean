module

public import GNW.DiscPublic
public import GNW.DiscFourMain

@[expose] public section

/-!
# 2.5 回到四连通图（含“分支之外恰有三个顶点”的平面化论证）

`Disc.spans_of_fourConn`（GNW/DiscPublic.lean）处理每个遗漏分支之外至少 4 个原顶点的情形；
某个遗漏分支之外至多三个原顶点时，`Disc.planar_of_small_outside`（GNW/DiscFourMain.lean）说明 `G` 是平面图，
与假设矛盾。一般工具：`planar_of_pgraph`（GNW/DiscFourEuler.lean）、`PGraph.mapOn`（GNW/DiscFourMap.lean）、
`PGraph.exists_addTriangle`（GNW/DiscFourTri.lean）、`PGraph.attach_sameFace`（GNW/DiscFourFace.lean）、
`Disc.linkE`（GNW/DiscFourLink.lean）。
-/

open Classical

namespace GNW

namespace Disc

variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D} (K : Disc M)

/-- **2.5**：`G` 四连通且不是平面图；盘边投影成 `G` 的边；未选盘点是唯一副本且全部关联边都在盘中；
选中点至少投影成三个不同的原顶点。则 Tutte 接线覆盖全盘。 -/
theorem spans_of_fourConn_nonplanar {V0 : Type*} [Fintype V0] [DecidableEq V0] (G : SimpleGraph V0)
    [DecidableRel G.Adj] (hG : G.IsKVertexConnected 4) (hnp : ¬ G.IsPlanar) (P : Pairing K.n)
    (F : Finset D) (hF : K.IsLinkage P F) (hT : K.IsTutte F) (p : M.Vertex → V0)
    (hedge : ∀ d, K.IsDiscDart d → G.Adj (p (M.vert d)) (p (M.head d)))
    (hcopy : ∀ v, v ≠ K.ω → ¬ K.Sel F v →
      (∀ w, w ≠ K.ω → p w = p v → w = v) ∧
      ∀ u, G.Adj (p v) u → ∃ d, M.vert d = v ∧ K.IsDiscDart d ∧ p (M.head d) = u)
    (h3 : ∃ a b c, a ≠ K.ω ∧ b ≠ K.ω ∧ c ≠ K.ω ∧ K.Sel F a ∧ K.Sel F b ∧ K.Sel F c ∧
      p a ≠ p b ∧ p b ≠ p c ∧ p a ≠ p c) :
    K.Spans F := by
  by_cases hbig : ∀ v, v ≠ K.ω → ¬ K.Sel F v →
      4 ≤ ((Finset.univ : Finset V0).filter fun u => ∀ w, K.SameComp F v w → p w ≠ u).card
  · exact K.spans_of_fourConn G hG P F hF hT p hcopy hbig
  · push_neg at hbig
    obtain ⟨v0, hv0, hs0, hlt⟩ := hbig
    exact absurd (K.planar_of_small_outside G hG P F hF hT p hcopy h3 hv0 hs0 hlt) hnp

end Disc

end GNW
