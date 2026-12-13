module

public import GNW.TorusSixArcFace
public import GNW.TorusSixArcStripFace
public import GNW.TorusSixArcStripVert
public import GNW.TorusSixArcStripOnS

@[expose] public section

/-!
# 第 6.2 节：条带中的先升后降截弧（GNW/TorusSixArc.lean 用）

`Cfg C`：可用面 `F`（`f F = g F = hQ F`）、从 `F` 按 `f` 降到 `L` 间隙的左臂 `L`（长 `≥ 1`）、按 `g` 降到 `R`
间隙的右臂 `R`，且左臂第一步的顶点 `L.v 0` 处所有面的 `g ≥ f F`（`free`）。由 `exists_avail`、`exists_fArm`、
`exists_gArm`、`Arm.cons` 得到（`exists_cfg`）。

取 `L.len + R.len` 最小的构形。由 `free` 与 Lipschitz：左臂上 `i ≥ 1` 处 `g ≥ f + 1`，右臂上 `f ≥ g`，
两臂上 `h = hQ`（左臂 `= f`，右臂 `= g`），`f - g` 按 `Γ` 平移不变。于是
* 左臂内部面不是 `L` 间隙（否则 `trunc` 更短）也不是 `R` 间隙（`f ≤ g`）；右臂同理。由 `lGap_of_hOut`、
  `rGap_of_hIn`，内部面都不在洞里。
* 同一臂上投影相同的面、顶点：`sface_eq_shift`、`vert_shift` 给出平移，`cut_face`、`cut_vert` 更短（左臂的面重复
  只会在 `i ≥ 1` 处，因为 `F` 上 `f = g` 而 `i ≥ 1` 处 `f < g`；截短保留 `L.v 0`）。右臂上 `R.P j` 与 `F`
  投影相同时同样截短右臂。
* 两臂之间：面（`i, j ≥ 1`）由 `f - g` 的符号排除；顶点 `L.v i` 与 `R.v j` 投影相同时把它们对齐，`h` 的两个值相同，
  于是平移后的 `R.P (j+1)` 在 `L.v i` 处 `g = f F - i - 1`：`i ≥ 1` 时与 `g (L.P i) ≥ f F - i + 1` 矛盾，
  `i = 0` 时与 `free` 矛盾。
* 左臂第 `i < len - 1` 步的顶点不在 `S` 上：`R` 份由取值（`rcopy_vals`）排除，`L` 份时用 `lcopy_vals` 的低间隙
  `replace` 更短；右臂同理。左臂末步若在 `S` 上则是 `L` 份，右臂末步若在 `S` 上则是 `R` 份。

拼成 `StripArc`：`m = L.len + R.len - 1`，`p = L.len - 1`，`Z k = L.P (L.len - k)`（`k ≤ L.len`）、
`Z k = R.P (k - L.len)`（`k ≥ L.len`），`V k = L.v (L.len - 1 - k)`（`k < L.len`）、`V k = R.v (k - L.len)`。

文件分工：`Cfg`、`IsMin` 与两臂上的取值在 GNW/TorusSixArcStripCfg.lean；洞与面的简单性在
GNW/TorusSixArcStripFace.lean；顶点的简单性在 GNW/TorusSixArcStripVert.lean；顶点与 `S` 在
GNW/TorusSixArcStripOnS.lean；这里拼接（`Cfg.toStripArc`）并取最小构形（`Nat.find`）。
-/

open Equiv Function

set_option linter.unusedSectionVars false

namespace GNW.CMap.TorusCoords

variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D} {τ : M.TorusCoords}

namespace SixData

variable {E : SixData τ}

namespace ArcCtx

namespace Cfg

variable {C : E.ArcCtx} (X : C.Cfg)

/-- 拼接后的面：`k ≤ L.len` 时 `L.P (L.len - k)`，否则 `R.P (k - L.len)`。 -/
def zF (k : ℕ) : τ.SFace E.S := if k ≤ X.L.len then X.L.P (X.L.len - k) else X.R.P (k - X.L.len)

/-- 拼接后的顶点：`k < L.len` 时 `L.v (L.len - 1 - k)`，否则 `R.v (k - L.len)`。 -/
def zV (k : ℕ) : D × ℤ × ℤ := if k < X.L.len then X.L.v (X.L.len - 1 - k) else X.R.v (k - X.L.len)

lemma zF_le {k : ℕ} (hk : k ≤ X.L.len) : X.zF k = X.L.P (X.L.len - k) := by
  simp [zF, hk]

lemma zF_ge {k : ℕ} (hk : X.L.len ≤ k) : X.zF k = X.R.P (k - X.L.len) := by
  unfold zF
  split_ifs with h
  · have e : k = X.L.len := le_antisymm h hk
    rw [e, Nat.sub_self, X.L.P0, X.R.P0]
  · rfl

lemma zV_lt {k : ℕ} (hk : k < X.L.len) : X.zV k = X.L.v (X.L.len - 1 - k) := by
  simp [zV, hk]

lemma zV_ge {k : ℕ} (hk : X.L.len ≤ k) : X.zV k = X.R.v (k - X.L.len) := by
  simp [zV, show ¬ k < X.L.len by omega]

variable {X}

/-- 最小构形拼成条带中的截弧。 -/
def toStripArc (hX : X.IsMin) : E.StripArc C where
  m := X.L.len + X.R.len - 1
  p := X.L.len - 1
  hp := by have := X.hL; have := X.R_len_pos; omega
  Z := X.zF
  V := X.zV
  inStrip := by
    intro k hk
    have := X.R_len_pos
    by_cases h : k ≤ X.L.len
    · rw [X.zF_le h]; exact X.L_inStrip (by omega)
    · rw [X.zF_ge (by omega)]; exact X.R_inStrip (by omega)
  atL := by
    intro k hk
    have := X.R_len_pos
    by_cases h : k < X.L.len
    · rw [X.zF_le h.le, X.zV_lt h]
      have h' := X.L.atR (X.L.len - 1 - k) (by omega)
      rwa [show X.L.len - 1 - k + 1 = X.L.len - k by omega] at h'
    · rw [X.zF_ge (by omega), X.zV_ge (by omega)]
      exact X.R.atL _ (by omega)
  atR := by
    intro k hk
    have := X.R_len_pos
    by_cases h : k < X.L.len
    · rw [X.zF_le (by omega), X.zV_lt h]
      rw [show X.L.len - (k + 1) = X.L.len - 1 - k by omega]
      exact X.L.atL _ (by omega)
    · rw [X.zF_ge (by omega), X.zV_ge (by omega)]
      have h' := X.R.atR (k - X.L.len) (by omega)
      rwa [show k - X.L.len + 1 = k + 1 - X.L.len by omega] at h'
  up := by
    intro k hk
    have := X.hL
    rw [X.zF_le (by omega), X.zF_le (by omega), X.L_q (by omega), X.L_q (by omega)]
    omega
  down := by
    intro k hk1 hk2
    have := X.hL
    rw [X.zF_ge (by omega), X.zF_ge (by omega), X.R_q (by omega), X.R_q (by omega)]
    omega
  start := by
    rw [X.zF_le (Nat.zero_le _), Nat.sub_zero]
    exact X.L.last
  stop := by
    have := X.R_len_pos
    have := X.hL
    rw [X.zF_ge (by omega), show X.L.len + X.R.len - 1 + 1 - X.L.len = X.R.len by omega]
    exact X.R.last
  hole := by
    intro k hk1 hk2
    by_cases h : k ≤ X.L.len
    · rw [X.zF_le h]; exact hX.L_hole (by omega)
    · rw [X.zF_ge (by omega)]; exact hX.R_hole (by omega)
  face_inj := by
    intro k k' hk1 hk2 hk1' hk2' h
    by_cases h1 : k ≤ X.L.len <;> by_cases h2 : k' ≤ X.L.len
    · rw [X.zF_le h1, X.zF_le h2] at h
      have := hX.L_face_inj (by omega) (by omega) h
      omega
    · rw [X.zF_le h1, X.zF_ge (by omega)] at h
      exact absurd h (hX.LR_face (by omega) (by omega) (by omega))
    · rw [X.zF_ge (by omega), X.zF_le h2] at h
      exact absurd h.symm (hX.LR_face (by omega) (by omega) (by omega))
    · rw [X.zF_ge (by omega), X.zF_ge (by omega)] at h
      have := hX.R_face_inj (by omega) (by omega) h
      omega
  vert_inj := by
    intro k k' hk hk' h
    by_cases h1 : k < X.L.len <;> by_cases h2 : k' < X.L.len
    · rw [X.zV_lt h1, X.zV_lt h2] at h
      have := hX.L_vert_inj (i := X.L.len - 1 - k) (i' := X.L.len - 1 - k') (by omega) (by omega) h
      omega
    · rw [X.zV_lt h1, X.zV_ge (by omega)] at h
      exact absurd h (X.LR_vert (by omega) (by omega))
    · rw [X.zV_ge (by omega), X.zV_lt h2] at h
      exact absurd h.symm (X.LR_vert (by omega) (by omega))
    · have := X.R_len_pos
      have e1 : k - X.L.len < X.R.len := by omega
      have e2 : k' - X.L.len < X.R.len := by omega
      rw [X.zV_ge (by omega), X.zV_ge (by omega)] at h
      have := hX.R_vert_inj e1 e2 h
      omega
  inner := by
    intro k hk1 hk2 i
    by_cases h : k < X.L.len
    · rw [X.zV_lt h]; exact hX.L_inner (by omega) i
    · rw [X.zV_ge (by omega)]; exact hX.R_inner (by omega) i
  startS := by
    intro i hi
    have := X.hL
    rw [X.zV_lt (by omega)] at hi ⊢
    exact X.L_sector (by omega) hi
  stopS := by
    intro i hi
    have := X.R_len_pos
    have := X.hL
    rw [X.zV_ge (by omega)] at hi ⊢
    exact X.R_sector (by omega) hi

end Cfg

variable (C : E.ArcCtx)
include C

theorem exists_cfg : Nonempty C.Cfg := by
  obtain ⟨F, X₁, u, hF, hFg, hFq, hFu, hXu, hX₁, hfree⟩ := C.exists_avail
  have hu : τ.InStripD E.S u := AtV.inStripD E.hS hF hFu
  have hX₁s : τ.InStrip E.S X₁ := AtV.inStrip E.hS hu hXu
  obtain ⟨A⟩ := C.exists_fArm hX₁s
  obtain ⟨L, hLlen, hLv, -⟩ := A.cons hFu hXu hX₁
  obtain ⟨R⟩ := C.exists_gArm hF
  refine ⟨⟨F, hF, hFg, hFq, L, R, ?_, ?_⟩⟩
  · omega
  · rw [hLv]
    exact hfree

/-- **条带中的先升后降截弧**。 -/
theorem exists_stripArc : Nonempty (E.StripArc C) := by
  classical
  have hex : ∃ N, ∃ X : C.Cfg, X.L.len + X.R.len = N := by
    obtain ⟨X⟩ := C.exists_cfg
    exact ⟨_, X, rfl⟩
  obtain ⟨X, hX⟩ := Nat.find_spec hex
  have hmin : X.IsMin := fun Y => by
    rw [hX]
    exact Nat.find_min' hex ⟨Y, rfl⟩
  exact ⟨Cfg.toStripArc hmin⟩

end ArcCtx

end SixData

end GNW.CMap.TorusCoords
