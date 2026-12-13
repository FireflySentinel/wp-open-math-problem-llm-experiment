module

public import GNW.TorusTightStripPf

@[expose] public section

/-!
# 紧围线：带上的握手（证明在 `GNW/TorusTightStripPf.lean`）
-/

open Equiv Function

namespace GNW.CMap.TorusCoords.TightSetup

variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D} {τ : M.TorusCoords}
  (T : τ.TightSetup)

/-- 第 `v` 层分界点 `(o, z)` 的一个高侧角 `c`（高 `v+1`）与第 `v+1` 层分界点 `(o', z')` 的一个
低侧角 `c'`（高 `v+1`）在同一个普覆面里。 -/
theorem exists_strip {v : ℤ} {o o' : D} {z z' : ℤ × ℤ} (hx : T.IsX o z) (hl : T.lev o z = v)
    (hx' : T.IsX o' z') (hl' : T.lev o' z' = v + 1) :
    ∃ c c' : D, M.vert c = M.vert o ∧ T.H (c, z) = v + 1 ∧ M.vert c' = M.vert o' ∧
      T.H (c', z') = v + 1 ∧ M.face (M.σ c) = M.face (M.σ c') ∧
      z - T.G (M.σ c) = z' - T.G (M.σ c') :=
  T.exists_strip_pf hx hl hx' hl'

end GNW.CMap.TorusCoords.TightSetup
