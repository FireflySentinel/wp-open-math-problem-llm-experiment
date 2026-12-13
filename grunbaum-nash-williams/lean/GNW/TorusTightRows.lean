module

public import GNW.TorusTightRowsPf

@[expose] public section

/-!
# 紧围线：每层恰有一个分界点（证明在 `GNW/TorusTightRowsPf.lean`）
-/

open Equiv Function

namespace GNW.CMap.TorusCoords.TightSetup

variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D} {τ : M.TorusCoords}
  (T : τ.TightSetup)

/-- 每层恰有一个分界点。 -/
theorem existsUnique_X (v : ℤ) : ∃! q : D × ℤ × ℤ, T.IsX q.1 q.2 ∧ T.lev q.1 q.2 = v :=
  T.existsUnique_X_pf v

end GNW.CMap.TorusCoords.TightSetup
