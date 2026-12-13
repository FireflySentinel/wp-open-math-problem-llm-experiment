module

public import GNW.TorusSixArcStrip
public import GNW.TorusSixArcProj

@[expose] public section

/-!
# 第 6 节：先升后降的截弧（PROOF.md 6.2）

输入：层圈 `Q` 与它的面高 `h_Q`（GNW/TorusSixLevel.lean 的 `exists_levelCycle` 的结论），打包成 `SixData.ArcCtx`。

1. **可用面**（GNW/TorusSixArcFace.lean，`exists_avail`）：沿 `Q` 在条带 0 中从 `S` 的一个顶点的 `L` 份走到下一个
   `S` 顶点（`R` 份）。高侧面 `H k`、低侧面 `Low k` 上 `h = h_Q`，且 `h_Q (H k) = h_Q (Low k) + 1`。终点处
   `g (H) = h (H)`；取第一个这样的 `k`，`F = H k` 有 `f = g = h_Q`，并且 `F` 在 `Q` 上的起点 `u` 处所有面的
   `g ≥ f F`（`u` 处有 `f = f F - 1` 的面）。
2. **两臂**（GNW/TorusSixArcArms.lean、GNW/TorusSixArcStrip.lean）：从 `F` 经 `u` 按 `f` 严格降到 `L` 间隙，按 `g`
   严格降到 `R` 间隙。由 `u` 处 `g ≥ f F`，左臂上 `F` 之后 `g ≥ f + 1`；右臂上 `f ≥ g`；沿两臂 `h_Q = h`，每过一个
   顶点 `h_Q` 变一。取两臂总长最小者：同一臂在投影下重复面、顶点时平移后段截短；两臂之间的公共面由 `f - g`（按
   `Γ` 平移不变）的符号排除，公共顶点对齐后 `g` 差二（`u` 处由 `g ≥ f F` 排除）。臂的内部顶点不在 `S` 上
   （`L` 份处换成低间隙截短，`R` 份由取值排除）。得到 `StripArc`。
3. **投影**（GNW/TorusSixArcProj.lean）：各顶点取 `scf`、`ccf` 的角（起点是 `L` 份时用洞角 `S.outC i`，终点是
   `R` 份时用洞角 `S.inC i`），得到圆柱中的简单截弧（`CylArc`，`bL = hOut`、`bR = hIn`）；扇区上 `Q` 的流量和是
   `h_Q` 之差，故第 `0..p` 个顶点处升，第 `p+1..m` 个顶点处降。
-/

open Equiv Function

set_option linter.unusedSectionVars false

namespace GNW.CMap

variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D} {n : ℕ} {S : M.VFCurve n}

namespace TorusCoords

variable {τ : M.TorusCoords}

namespace SixData

variable (E : SixData τ)

/-- **先升后降的截弧**。 -/
theorem exists_peakArc (hτ : τ.IsGood) (hZ : τ.ZeroClassBd) (hM : M.IsTorus)
    {Q : Finset D} {hQ : τ.cover.Face → ℤ} (hQf : M.IsFamily Q) (hQ1 : M.famCycles Q = {Q})
    (hQpos : PosCross E.S Q) (hQh : τ.IsHeight Q hQ) (hQL : ∀ k, hQ (τ.lGap E.S k).1 = k)
    (hQR : ∀ k, hQ (τ.rGap E.S E.a k).1 = k + 1)
    (hQlev : ∀ p : D × ℤ × ℤ, p.1 ∈ Q → τ.InStrip E.S (τ.sface E.S p) →
      τ.hR E.S E.a (τ.sface E.S p) = hQ (τ.sface E.S p).1 ∧
      τ.hR E.S E.a (τ.sface E.S (τ.cover.α p)) = hQ (τ.sface E.S (τ.cover.α p)).1) :
    ∃ CA : CylArc E.S, CA.bL = E.S.hOut ∧ CA.bR = E.S.hIn ∧
      ∃ p : ℕ, p < CA.m ∧ (∀ k : Fin (CA.m + 1), k.val ≤ p → CA.QUp Q k) ∧
        ∀ k : Fin (CA.m + 1), p < k.val → CA.QDown Q k := by
  let C : E.ArcCtx := ⟨hτ, hZ, Q, hQ, hQf, hQ1, hQpos, hQh, hQL, hQR, hQlev⟩
  obtain ⟨A⟩ := C.exists_stripArc
  exact A.exists_cylArc

end SixData

end TorusCoords

end GNW.CMap
