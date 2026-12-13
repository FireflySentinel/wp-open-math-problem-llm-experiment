module

public import GNW.TorusFiveRedBlueFact2
public import GNW.TorusFiveRedBlueFact1

@[expose] public section

/-!
# PROOF.md 4.2 的组装：红、蓝区间处处都有

`FiveData.redBlue_main`：反设没有 Hamilton 圈，对每条紧围线 `S0`（简单、类 `Γ`、过 `N` 个顶点），每个长 `k − 1` 的窗口
内有红区间，每个长 `ℓ − 1` 的窗口内有蓝区间。由 `redBlue_of_facts`：

* 事实 1：通用的 `fact1_general`（GNW/TorusFiveRedBlueFact1.lean）用在 `A = F.A`、`T = F.T` 上；
* 事实 2：`fact2_of_mirror`，即 `fact1_general` 用在镜像地图上（前提由 `mirror_hyps` 给出）；
* `R₀`：`red0`。
-/

namespace GNW.CMap.TorusCoords

open SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

namespace FiveData

variable {ρ : G.RotationSystem} {τ : ρ.toCMap.TorusCoords} (F : FiveData ρ τ)

/-- **PROOF.md 4.2**：反设没有 Hamilton 圈，则对每条紧围线 `S0`，红、蓝区间处处都有。 -/
theorem redBlue_main (hH : ¬ G.IsHamiltonian) {n0 : ℕ} (S0 : ρ.toCMap.VFCurve n0)
    (hS0 : S0.IsSimple) (hS0N : ((n0 + 1 : ℕ) : ℤ) = det (τ.cls F.A) (τ.curveCls F.S))
    (hS0Γ : τ.curveCls S0 = τ.curveCls F.S) :
    (∀ x : ℤ, ∃ u v, F.IsRed S0 u v ∧ x ≤ u ∧ v ≤ x + ((F.k : ℤ) - 1) - 1) ∧
    (∀ y : ℤ, ∃ a b, F.IsBlue S0 a b ∧ y ≤ a ∧ b ≤ y + ((F.ℓ : ℤ) - 1) - 1) := by
  have hSN : ((n0 + 1 : ℕ) : ℤ) = det (τ.cls F.A) (τ.curveCls S0) := by rw [hS0Γ]; exact hS0N
  have hSB0 : det (τ.cls F.B) (τ.curveCls S0) = det (τ.cls F.A) (τ.curveCls S0) := by
    rw [hS0Γ]; exact F.hSB
  have hd0 : τ.cls F.A - τ.cls F.B = τ.curveCls S0 := by rw [hS0Γ]; exact F.hd
  have hT0 : det F.T (τ.curveCls S0) = 1 := by rw [hS0Γ]; exact F.hTΓ
  have h1 := fact1_general F.h4 F.hnp hH ρ F.hT F.hτ F.hZ F.hA F.hB F.hcA F.hk F.hk2 S0 hS0 hSN
    hSB0 hd0 hT0
  obtain ⟨hT', hτ', hZ', hB', hA', hcyc', hk', hSr, hSA', hSB', hd', hTΓ'⟩ :=
    F.mirror_hyps S0 hS0 hS0N hS0Γ
  have h1' := fact1_general F.h4 F.hnp hH ρ.reverse hT' (τ := τ.mirror) hτ' hZ' hB' hA' hcyc' hk'
    F.hℓ2 S0.reverse hSr hSA' hSB' hd' hTΓ'
  refine F.redBlue_of_facts S0 hS0N ?_ (F.fact2_of_mirror S0 hS0 hS0Γ h1')
    (F.red0 hH S0 hS0 hS0N hS0Γ)
  intro x a b hb hx hb'
  obtain ⟨u, v, hr, hin⟩ := h1 x a b ((F.isBlue_iff S0 a b).1 hb) hx hb'
  exact ⟨u, v, (F.isRed_iff S0 u v).2 hr, hin⟩

end FiveData

end GNW.CMap.TorusCoords
