module

public import GNW.DiscPublic
public import GNW.DiscCycle

@[expose] public section

/-!
# 盘中接线的配对不交叉

`Disc.IsLinkage.nonCrossing`：盘中任一接线的配对不交叉（交错四端点的两条不交路不存在，
`PDisc.crossing`）。
-/

namespace GNW

namespace Disc

variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D} {K : Disc M}

/-- 盘中接线的配对不交叉。 -/
theorem IsLinkage.nonCrossing {P : Pairing K.n} {F : Finset D} (hF : K.IsLinkage P F) :
    P.NonCrossing := by
  intro i j hij hjπ hπ
  set L := linkageOf K.compat_toPDisc hF
  have hd := L.disj i j (ne_of_gt hij) (ne_of_lt hjπ)
  exact K.toPDisc.crossing hij hjπ hπ (L.isPath i) (L.isPath j) (L.avoid i) (L.avoid j) hd

end Disc

end GNW
