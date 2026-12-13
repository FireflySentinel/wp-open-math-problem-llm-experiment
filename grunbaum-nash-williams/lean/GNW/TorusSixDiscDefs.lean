module

public import GNW.TorusSixArcBase
public import GNW.TorusCylDisc
public import GNW.TorusSixNC
public import GNW.DiscFour
public import GNW.TorusFoldGlue

@[expose] public section

/-!
# 第 6 节的盘：端点排列与 `Q` 的符号（定义）

见 GNW/TorusSixDisc.lean 的说明。
-/

open Equiv Function Fin.NatCast

set_option linter.unusedSectionVars false

namespace GNW.CMap

variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D} {n : ℕ} {S : M.VFCurve n}

namespace CylDisc

variable {CA : CylArc S} (CD : CylDisc CA)

/-- 端点沿盘边的排列。 -/
structure Layout where
  j₀ : Fin (CD.m' + 1)
  dir : Fin (CD.m' + 1)
  dir_pm : dir = 1 ∨ dir = -1
  nR : ℕ
  arc_hi : ∀ t : ℕ, t ≤ CA.m → CD.c (-(j₀ + (t : Fin (CD.m' + 1)) * dir)) = CA.arc.outC t
  arc_lo : ∀ t : ℕ, t ≤ CA.m →
    CD.c (-(j₀ + ((CA.m + 1 + nR + t : ℕ) : Fin (CD.m' + 1)) * dir)) = CA.arc.inC ((CA.m - t : ℕ) : Fin (CA.m + 1))
  side_R : ∀ t : ℕ, CA.m < t → t ≤ CA.m + nR →
    ∃ i, CD.c (-(j₀ + (t : Fin (CD.m' + 1)) * dir)) = S.inC i
  side_L : ∀ t : ℕ, 2 * CA.m + 1 + nR < t → t < CD.m' + 1 →
    ∃ i, CD.c (-(j₀ + (t : Fin (CD.m' + 1)) * dir)) = S.outC i
  size : 2 * CA.m + 2 + nR ≤ CD.m' + 1

/-- 端点 `j` 那份里 `Q` 的出边数减入边（反向）数。 -/
noncomputable def qSign (Q : Finset D) (j : Fin (CD.m' + 1)) : ℤ := by
  classical
  exact (if ∃ d ∈ Q, CA.disc.vert d = CA.disc.vert (CD.c (-j)) then 1 else 0) -
    (if ∃ e ∈ Q, CA.disc.vert (M.α e) = CA.disc.vert (CD.c (-j)) then 1 else 0)

end CylDisc

end GNW.CMap
