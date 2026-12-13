module

public import Mathlib

@[expose] public section

/-!
# Constants of the construction (COUNTEREXAMPLE.md §1)

Names use doubled letters so that they do not clash with binders.
-/

namespace Sec4

def mm : ℕ := 20
def tt : ℕ := 10
irreducible_def yy : ℕ := 10 ^ 20
irreducible_def nn : ℕ := 10 ^ 9 * yy
irreducible_def zz : ℕ := nn - 2 * mm
def bb : ℕ := yy - mm
def rr : ℕ := nn + bb
/-- `c = 0.36 y` -/
def cc : ℕ := 36 * 10 ^ 18
/-- `c' = b - 1 - c` -/
def cc' : ℕ := bb - 1 - cc
irreducible_def LL : ℕ := 100 * nn
irreducible_def DD : ℕ := 10 * LL

theorem nn_pos : 0 < nn := by rw [nn_def, yy_def]; norm_num
theorem yy_pos : 0 < yy := by rw [yy_def]; norm_num
theorem zz_pos : 0 < zz := by rw [zz_def, nn_def, yy_def]; norm_num [mm]

instance : NeZero nn := ⟨nn_pos.ne'⟩
instance : NeZero yy := ⟨yy_pos.ne'⟩
instance : NeZero zz := ⟨zz_pos.ne'⟩

/-- the fixed element `p_* ∈ P` -/
def pstar : Fin nn := ⟨0, nn_pos⟩

/-- the two classes of gates (with `a ≥ 1`, `a + i + t ≤ n` is `a ≤ n - i - t`) -/
def GateClass (a i : ℕ) : Prop :=
  (i ≤ cc ∧ a + i + tt ≤ nn) ∨ (a ≤ (nn - mm - 1) / 2 ∧ (i ≤ cc' ∨ a + i ≤ bb + tt))

/-- a gate `(A, I, B)`: condition (1) and one of the two classes -/
def ValidGate (A : Finset (Fin nn)) (I : Finset (Fin yy)) (B : Finset (Fin zz)) : Prop :=
  pstar ∈ A ∧ A.card + 3 * I.card + 2 * B.card ≤ rr - 1 ∧ GateClass A.card I.card

end Sec4
