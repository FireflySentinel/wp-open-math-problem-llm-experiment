module

public import GNW.TorusSixLeavesAux

@[expose] public section

/-!
# 第 6 节：按端点排列数叶（纯组合）
-/

open Equiv Function Fin.NatCast

namespace GNW.CMap

/-- **按排列数叶**（纯组合）。`sgn` 是端点的符号；排列给出各段的符号：弧扇区内 `0..p` 为 `1`、`p+1..m` 为 `-1`；
`R` 侧为 `-1`；弧扇区外 `m..p+1` 为 `1`（`m` 处若是 `S` 的顶点则为 `0`），`p..0` 为 `-1`（`0` 处若是 `S` 的顶点
则为 `0`）；`L` 侧为 `1`。两个峰不同时相配。 -/
theorem leaves_le_three_of_layout {nK : ℕ} [NeZero nK] (P : Pairing nK) (sgn : Fin nK → ℤ)
    (hfix : ∀ j, P.π j = j ↔ sgn j = 0) (hopp : ∀ j, P.π j ≠ j → sgn j + sgn (P.π j) = 0)
    (j₀ dir : Fin nK) (hdir : dir = 1 ∨ dir = -1) (m p nR : ℕ) (hpm : p < m)
    (hsize : 2 * m + 2 + nR ≤ nK)
    (hi_up : ∀ t : ℕ, t ≤ p → sgn (j₀ + (t : Fin nK) * dir) = 1)
    (hi_down : ∀ t : ℕ, p < t → t ≤ m → sgn (j₀ + (t : Fin nK) * dir) = -1)
    (sR : ∀ t : ℕ, m < t → t ≤ m + nR → sgn (j₀ + (t : Fin nK) * dir) = -1)
    (lo_last : sgn (j₀ + ((m + 1 + nR : ℕ) : Fin nK) * dir) = 1 ∨
      sgn (j₀ + ((m + 1 + nR : ℕ) : Fin nK) * dir) = 0)
    (lo_up : ∀ t : ℕ, 0 < t → t < m - p → sgn (j₀ + ((m + 1 + nR + t : ℕ) : Fin nK) * dir) = 1)
    (lo_down : ∀ t : ℕ, m - p ≤ t → t < m → sgn (j₀ + ((m + 1 + nR + t : ℕ) : Fin nK) * dir) = -1)
    (lo_first : sgn (j₀ + ((2 * m + 1 + nR : ℕ) : Fin nK) * dir) = -1 ∨
      sgn (j₀ + ((2 * m + 1 + nR : ℕ) : Fin nK) * dir) = 0)
    (sL : ∀ t : ℕ, 2 * m + 1 + nR < t → t < nK → sgn (j₀ + (t : Fin nK) * dir) = 1)
    (hpeak : ¬ (P.π (j₀ + (p : Fin nK) * dir) = j₀ + ((p + 1 : ℕ) : Fin nK) * dir ∧
      P.π (j₀ + ((m + 1 + nR + (m - p - 1) : ℕ) : Fin nK) * dir) =
        j₀ + ((m + 1 + nR + (m - p) : ℕ) : Fin nK) * dir)) :
    P.leaves.card ≤ 3 :=
  leaves_le_three_core P sgn hfix hopp (fun t => j₀ + (t : Fin nK) * dir)
    (fun b => if dir = 1 then j₀ + (b : Fin nK) * dir
      else j₀ + (((b + 1) % nK : ℕ) : Fin nK) * dir)
    m p nR hpm hsize (layout_inj j₀ dir hdir) (layout_surj j₀ dir hdir)
    (fun i _ hl => layout_leaf P j₀ dir hdir i hl)
    hi_up hi_down sR lo_last lo_up lo_down lo_first sL hpeak

end GNW.CMap
