module

public import GNW.TorusTightLiftPf

@[expose] public section

/-!
# 紧围线：每个整数都是某行的层号（证明在 `GNW/TorusTightLiftPf.lean`）
-/

open Equiv Function

namespace GNW.CMap.TorusCoords.TightSetup

variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D} {τ : M.TorusCoords}
  (T : τ.TightSetup)

/-- 每个整数都是某个 `A` 半边（某位置）的层号。 -/
theorem exists_lev (v : ℤ) : ∃ o ∈ T.A, ∃ z : ℤ × ℤ, T.lev o z = v :=
  T.exists_lev_pf v

end GNW.CMap.TorusCoords.TightSetup
