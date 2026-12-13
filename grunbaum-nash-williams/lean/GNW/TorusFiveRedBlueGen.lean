module

public import GNW.TorusFiveRedBlue

@[expose] public section

/-!
# 红、蓝区间与 4.2 事实 1 的一般陈述（不依赖 `FiveData`）

`IsRedG τ A T S u v`、`IsBlueG τ A T S a b`：对任意地图、坐标、圈组 `A`、横向平移 `T`、曲线 `S` 定义的红、蓝区间；
`R` 侧编号同 GNW/TorusFiveRedBlue.lean（`R[j] = rGap T (j − σ)`，`σ = [cls A, T]`）。`FiveData` 的
`IsRed`、`IsBlue` 就是 `A = F.A`、`T = F.T` 的情形（`FiveData.isRed_iff`、`isBlue_iff`）。

`Fact1 τ A T S k`：PROOF.md 4.2 的事实 1（长 `k − 1` 的窗口 `X`，蓝区间避开 `X` 及其右邻一格，则 `X` 内有红区间）。
事实 2 由镜像地图上的事实 1 得到（GNW/TorusFiveRedBlueFact2.lean）：镜像地图 `ρ.reverse`、坐标 `τ.mirror` 上，
以 `B` 的反向 `B.image α` 为基准、曲线 `S.reverse`、平移 `mirror (−T)`，`k` 换成 `ℓ`。
-/

namespace GNW.CMap.TorusCoords

variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D}

/-- 红区间 `[u, v]`：`L[u]` 到 `R[v]` 有长至多 `v − u + 1` 的条带面步行。 -/
def IsRedG (τ : M.TorusCoords) (A : Finset D) (T : ℤ × ℤ) {n : ℕ} (S : M.VFCurve n) (u v : ℤ) :
    Prop :=
  u ≤ v ∧ v - u + 1 < (n + 1 : ℤ) ∧
    ∃ p : (τ.stripGraph S).Walk (τ.lGap S u) (τ.rGap S T (v - det (τ.cls A) T)),
      (p.length : ℤ) ≤ v - u + 1

/-- 蓝区间 `[a, b]`：`L[b]` 到 `R[a − 1]` 有长至多 `b − a + 1` 的条带面步行。 -/
def IsBlueG (τ : M.TorusCoords) (A : Finset D) (T : ℤ × ℤ) {n : ℕ} (S : M.VFCurve n) (a b : ℤ) :
    Prop :=
  a ≤ b ∧ b - a + 1 < (n + 1 : ℤ) ∧
    ∃ p : (τ.stripGraph S).Walk (τ.lGap S b) (τ.rGap S T (a - 1 - det (τ.cls A) T)),
      (p.length : ℤ) ≤ b - a + 1

/-- **PROOF.md 4.2 事实 1**（`k` 是 `A` 的圈数，窗口长 `k − 1`）。 -/
def Fact1 (τ : M.TorusCoords) (A : Finset D) (T : ℤ × ℤ) {n : ℕ} (S : M.VFCurve n) (k : ℕ) :
    Prop :=
  ∀ x a b, τ.IsBlueG A T S a b → x + ((k : ℤ) - 1) < a → b < x + (n + 1) →
    ∃ u v, τ.IsRedG A T S u v ∧ TorusInterval.InMod (n + 1) u v x (x + ((k : ℤ) - 1) - 1)

namespace FiveData

open SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {ρ : G.RotationSystem} {τ : ρ.toCMap.TorusCoords} (F : FiveData ρ τ)

lemma isRed_iff {n0 : ℕ} (S0 : ρ.toCMap.VFCurve n0) (u v : ℤ) :
    F.IsRed S0 u v ↔ τ.IsRedG F.A F.T S0 u v := Iff.rfl

lemma isBlue_iff {n0 : ℕ} (S0 : ρ.toCMap.VFCurve n0) (a b : ℤ) :
    F.IsBlue S0 a b ↔ τ.IsBlueG F.A F.T S0 a b := by
  unfold IsBlue IsBlueG StripWalkLe RGap
  rw [show a - 1 - det (τ.cls F.A) F.T = a - 1 - det (τ.cls F.A) F.T from rfl]

end FiveData

end GNW.CMap.TorusCoords
