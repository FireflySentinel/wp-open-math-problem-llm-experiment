module

public import GNW.DiscCycle

@[expose] public section

/-!
# PDisc 中接线的配对不交叉

`PDisc.Linkage.nonCrossing`：`L : D.Linkage P` 时 `P.NonCrossing`。
交错四端点 `i < j < π i < π j` 的两条路不交（`Linkage.disj`），与 `PDisc.crossing` 矛盾。
-/

namespace GNW

namespace PDisc

variable {V : Type*} {n : ℕ} {D : PDisc V n}

/-- PDisc 中接线的配对不交叉。 -/
theorem Linkage.nonCrossing {P : Pairing n} (L : D.Linkage P) : P.NonCrossing := by
  intro i j hij hjπ hπ
  exact D.crossing hij hjπ hπ (L.isPath i) (L.isPath j) (L.avoid i) (L.avoid j)
    (L.disj i j (ne_of_gt hij) (ne_of_lt hjπ))

end PDisc

end GNW

