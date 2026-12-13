module

public import Mathlib
public import Scholz.S9_12.Sec11
public import Scholz.S9_12.PathModel

@[expose] public section

/-!
# 第 11.1 节：由 𝓛 子路径模型得到 `Sec11Data` 的 (35)

行标签部分用全局的 `RowModel`，列标签部分用每列每段的 `ColModel`。
-/

open Finset

namespace Scholz.S9_12

open Scholz.S58

/-- 由模型得到 (35)（`Sec11Data.h35` 的形状）。 -/
theorem h35_of_models {d : ℕ} {ι Node Ω RL CL : Type*} [DecidableEq ι] [DecidableEq RL]
    [DecidableEq CL] (R : RowModel d Node Ω RL) (C : ℕ → ℕ → ColModel R ι CL)
    (F : ℕ → ℕ → FlowData d ι) (P : Finset (Fin d × ℕ)) (fo : Fin d × ℕ → ℕ)
    (rlab : ℕ → ℕ → ι → RL) (clab : ℕ → ℕ → ι → CL) (k : Fin d → ℕ)
    (hf : ∀ i j, (C i j).f = (F i j).f) (hk : ∀ i j, (C i j).k = k)
    (hQ : ∀ i j a γ, (C i j).Q a γ = labTerms (F i j) P fo (rlab i j) (clab i j) i j a γ)
    (hCmp : ∀ i j s, ((∃ e ∈ P, e.2 = i ∧ fo e = j ∧ e.1 = s) ∨ (F i j).h s = 0) →
      (C i j).Cmp s) :
    ∀ i j a γ, (labTerms (F i j) P fo (rlab i j) (clab i j) i j a γ).Nonempty → ∀ s,
      ((∃ e ∈ P, e.2 = i ∧ fo e = j ∧ e.1 = s) ∨ (F i j).h s = 0) →
      lmin (F i j) (labTerms (F i j) P fo (rlab i j) (clab i j) i j a γ) s =
          R.Am a s + (C i j).Dm γ s ∧
      lmax (F i j) (labTerms (F i j) P fo (rlab i j) (clab i j) i j a γ) s =
          R.Ap a s + (C i j).Dp γ s ∧
      lmax (F i j) (labTerms (F i j) P fo (rlab i j) (clab i j) i j a γ) s ≤
        lmin (F i j) (labTerms (F i j) P fo (rlab i j) (clab i j) i j a γ) s + ((k s : ℝ) - 1) := by
  intro i j a γ hne s hs
  have hne' : ((C i j).Q a γ).Nonempty := by rw [hQ]; exact hne
  have h := (C i j).eq35 a γ hne' s (hCmp i j s hs)
  rw [hQ, hf, hk] at h
  exact h

end Scholz.S9_12
