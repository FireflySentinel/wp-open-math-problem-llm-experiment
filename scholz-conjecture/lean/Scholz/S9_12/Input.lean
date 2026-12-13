module

public import Mathlib
public import Scholz.S9_12.Letters
public import Scholz.S9_12.Sec10
public import Scholz.S9_12.Sec10b
public import Scholz.S9_12.Sec11Model

@[expose] public section

/-!
# 第 9–12 节的输入

`Input912` 汇总第 9–12 节用到的、由第 5–8 节（及第 7 节的流、11.1 节的 𝓛 子路径模型）给出的事实：

* `D9`：第 9 节的输入（(18)、行列计数、8.2 节略去的行与对）。
* 第 8 节：每个"好"对（`Good9`）的中央段远端 `fe e` 及其向量 `P_p + Q_b` 落在 `Ψ` 的像中。
* 10.1 节的坏列 `Bad1`（有非中央段向量 `N_i`），10.2 节的坏列 `Bad2`（末槽为交叠例外，
  或末槽以前经过例外的头；末槽小父层高两两相差至少 `δ`，头离末槽小父不足 `δ/2`）。
* 11 节开头：各列非普通 F 的个数 `dp`（`Σ ≤ 2^{300} K`，即 (27)），按空档略去的行
  `GapRows i`（每个非中央段端点至多涉及一行，`≤ 2 dp i`）。
* 第 7 节：每列每段截断的流 `F i j`；每对首次出现的段 `fo`；截断中活跃的行有 `h_{si} > 0`。
* 11.1 节：项的标签，标签类型的大小，𝓛 子路径模型 `RM`、`CM`（其中对应项指定义域内的对）。
-/

open Finset

namespace Scholz.S9_12

open Scholz.S58

/-- 第 9 节的"好"对：不是常数行、不是 `i_0-1` 行、不在 8.2 节略去的行与对中、列无常数项。 -/
def Good9 {κ : Type*} [DecidableEq κ] (D9 : Sec9Data κ) (e : ℕ × ℕ) : Prop :=
  e ∈ D9.H ∧ e.1 ≠ 0 ∧ e.1 + 1 ≠ D9.i0 ∧ e.1 ∉ D9.ExRows ∧ e ∉ D9.ExPairs ∧ (0, e.2) ∉ D9.H

/-- 第 11 节用到的对的定义域。 -/
def Dom9 {κ : Type*} [DecidableEq κ] (D9 : Sec9Data κ) (Bad1 Bad2 : Finset ℕ)
    (GapRows : ℕ → Finset ℕ) (dp : ℕ → ℕ) (e : ℕ × ℕ) : Prop :=
  Good9 D9 e ∧ e.2 ∉ Bad1 ∧ e.2 ∉ Bad2 ∧ e.1 ∉ GapRows e.2 ∧ (dp e.2 : ℝ) ≤ lam q / 1000

open Classical in
/-- 第 9–12 节的输入。 -/
structure Input912 (κ Bnd ι Node Ω RL CL Slot Head : Type*) [DecidableEq κ] [Fintype Bnd]
    [DecidableEq ι] [Fintype RL] [Fintype CL] where
  D9 : Sec9Data κ
  hrowLow : ∀ e ∈ D9.H, e.1 < D9.i0
  hcolHigh : ∀ e ∈ D9.H, D9.i0 ≤ e.2
  -- 第 8 节：中央段的远端与 Ψ
  fe : ℕ × ℕ → Bnd
  colOfB : Bnd → ℕ
  hBnd : (Fintype.card Bnd : ℝ) ≤ 2 ^ 1000 * (q : ℝ) ^ 4
  Img : Submodule ℚ ((ℕ → ℚ) × (ℕ → ℚ))
  hImgFin : FiniteDimensional ℚ Img
  hImg : Module.finrank ℚ Img ≤ 2 * m + 2 ^ 30 * q ^ 3
  Qv : Bnd → (ℕ → ℚ) × (ℕ → ℚ)
  hQ1 : ∀ b, (Qv b).1 (colOfB b) = 1
  hQz : ∀ b j, colOfB b < j → (Qv b).1 j = 0 ∧ (Qv b).2 j = 0
  hcentral : ∀ e, Good9 D9 e → colOfB (fe e) = e.2 ∧ Pvec D9.i0 e.1 + Qv (fe e) ∈ Img
  -- 10.1 节的坏列
  Bad1 : Finset ℕ
  Nv : ℕ → (ℕ → ℚ) × (ℕ → ℚ)
  hBad1High : ∀ i ∈ Bad1, D9.i0 ≤ i
  hN1 : ∀ i ∈ Bad1, (Nv i).1 i = 0
  hN2 : ∀ i ∈ Bad1, (Nv i).2 i ≠ 0
  hNz : ∀ i ∈ Bad1, ∀ j, i < j → (Nv i).1 j = 0 ∧ (Nv i).2 j = 0
  hNimg : ∀ i ∈ Bad1, Nv i ∈ Img
  -- 10.2 节的坏列
  Bad2 : Finset ℕ
  Sl : Finset Slot
  colOfSlot : Slot → ℕ
  hs : Slot → ℝ
  δ : ℝ
  hsep : ∀ t ∈ Sl, ∀ t' ∈ Sl, t ≠ t' → δ ≤ |hs t - hs t'|
  Exc : Finset Slot
  hExc : (Exc.card : ℝ) ≤ 2 ^ 20 * (q : ℝ) ^ 3
  Xh : Finset Head
  ht : Head → ℝ
  hXh : (Xh.card : ℝ) ≤ 2 ^ 29 * (q : ℝ) ^ 3
  hBad2 : ∀ i ∈ Bad2, (∃ t ∈ Exc, colOfSlot t = i) ∨
    (∃ t ∈ Sl, colOfSlot t = i ∧ ∃ x ∈ Xh, |ht x - hs t| < δ / 2)
  -- 11 节开头
  dp : ℕ → ℕ
  hdp : ∑ i ∈ D9.H.image Prod.snd, dp i ≤ 2 ^ 300 * K
  GapRows : ℕ → Finset ℕ
  hGap : ∀ i, (GapRows i).card ≤ 2 * dp i
  -- 第 7 节：流（行 `s : Fin (i0-1)` 对应低端行 `s+1`）
  F : ℕ → ℕ → FlowData (D9.i0 - 1) ι
  k : Fin (D9.i0 - 1) → ℕ
  hFk : ∀ i j, (F i j).k = k
  hFpos : ∀ i j, (F i j).Pos
  hFbal : ∀ i j, (F i j).Balanced
  fo : ℕ × ℕ → ℕ
  hfo : ∀ e, Dom9 D9 Bad1 Bad2 GapRows dp e → fo e < dp e.2
  hfoAct : ∀ (s : Fin (D9.i0 - 1)) i, Dom9 D9 Bad1 Bad2 GapRows dp ((s : ℕ) + 1, i) →
    0 < (F i (fo ((s : ℕ) + 1, i))).h s
  hHpos : ∀ i j (s : Fin (D9.i0 - 1)), 0 < (F i j).h s → ((s : ℕ) + 1, i) ∈ D9.H
  -- 11.1 节：标签
  rlab : ℕ → ℕ → ι → RL
  clab : ℕ → ℕ → ι → CL
  rowOf : RL → Fin (D9.i0 - 1)
  colOf : CL → ℕ
  hrlab : ∀ i j, ∀ π ∈ (F i j).T, Dom9 D9 Bad1 Bad2 GapRows dp (((F i j).p π : ℕ) + 1, i) →
    fo (((F i j).p π : ℕ) + 1, i) = j → rowOf (rlab i j π) = (F i j).p π
  hclab : ∀ i j, ∀ π ∈ (F i j).T, Dom9 D9 Bad1 Bad2 GapRows dp (((F i j).p π : ℕ) + 1, i) →
    fo (((F i j).p π : ℕ) + 1, i) = j → colOf (clab i j π) = i
  hRL : (Fintype.card RL : ℝ) ≤ 2 ^ 1000 * (q : ℝ) ^ 4
  hCL : (Fintype.card CL : ℝ) ≤ 2 ^ 1000 * (q : ℝ) ^ ((400100 : ℝ) / 100000)
  -- 11.1 节：𝓛 子路径模型（对应项：对在定义域内、属于本段的项）
  RM : RowModel (D9.i0 - 1) Node Ω RL
  CM : ℕ → ℕ → ColModel RM ι CL
  hCMf : ∀ i j, (CM i j).f = (F i j).f
  hCMk : ∀ i j, (CM i j).k = k
  hCMQ : ∀ i j a γ, (CM i j).Q a γ = (F i j).T.filter fun π =>
    Dom9 D9 Bad1 Bad2 GapRows dp (((F i j).p π : ℕ) + 1, i) ∧ fo (((F i j).p π : ℕ) + 1, i) = j ∧
      rlab i j π = a ∧ clab i j π = γ
  hCMCmp : ∀ i j (s : Fin (D9.i0 - 1)),
    ((∃ e, Dom9 D9 Bad1 Bad2 GapRows dp e ∧ e.2 = i ∧ fo e = j ∧ e.1 = (s : ℕ) + 1) ∨
      (F i j).h s = 0) → (CM i j).Cmp s

end Scholz.S9_12
