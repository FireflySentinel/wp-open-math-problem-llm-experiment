import Mathlib

/-!
# The constant `C_*`

The definitions have the same text, in the same order, as the first two definitions of
`SpherePack/ParamsX.lean`.
-/

open Module Real
noncomputable section
namespace SpherePack
namespace X

/-- `x_* = (2π/91)^{1/3}` -/
def xstar : ℝ := (2 * π / 91) ^ ((1 : ℝ) / 3)

/-- `C_* = 3 (169π/336)^{1/3}` -/
def Cstar : ℝ := 3 * (169 * π / 336) ^ ((1 : ℝ) / 3)

end X
end SpherePack
