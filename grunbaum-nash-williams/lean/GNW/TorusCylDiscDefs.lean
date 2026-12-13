module

public import GNW.TorusCylBasic

@[expose] public section

/-!
# 盘的端点数据：定义（`CylArc.exists_cylDisc` 的准备）

记 `Z = S.cut`，`Δ = CA.disc`，`a = CA.arc`。

* 切口角 `IsCutC x`：`S.inC i`、`S.outC i`、`a.inC k`、`a.outC k`。弧端角若是 `S` 的切口角，只算一次。
* `eS = [a.inC 0 是 S 的切口角]`，`eE = [a.outC last 是 S 的切口角]`。
* `oL = [bL = hOut]`。`pL`、`pR`：`M.cornerFace (a.inC 0) = S.face pL`，
  `M.cornerFace (a.outC last) = S.face pR`。
* `S.holeC o p t`：`o = true` 时是 `hOut` 上的 `outC (p - t)`，否则是 `hIn` 上的 `inC (p + 1 + t)`。
  沿 `B`（`Δ.φ` 方向）在洞里，`holeC o p t` 之后是 `holeC o p (t + 1)`。
* 左洞 `bL` 上（`a.inC 0` 之后）的切口角：`holeC oL pL t`，`eS ≤ t ≤ n`；
  右洞 `bR` 上（`a.outC last` 之后）的切口角：`holeC (!oL) pR t`，`eE ≤ t ≤ n`。
* 沿 `B` 的次序：`a.inC 0, …, a.inC m, holeC (!oL) pR (eE..n), a.outC m, …, a.outC 0,
  holeC oL pL (eS..n)`，再回到 `a.inC 0`。`w` 把它倒过来排：
  `w = a.outC 0..m, holeC (!oL) pR (n..eE), a.inC m..0, holeC oL pL (n..eS)`，长 `N`。
  于是 `Δ` 中 `w (s + 1)` 沿 `B` 的下一个切口角是 `w s`（`Next`）。
* `ee j = w ((r0 + j) % N)`：端点 `j`（`Pairing.strip` 的次序）。`j < Kk` 的在扇区内，等等。
-/

open Equiv Function Fin.NatCast

set_option linter.unusedSectionVars false

namespace GNW.CMap

variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D} {n : ℕ}

namespace VFCurve

variable (S : M.VFCurve n)

/-- 洞上的切口角：`o = true` 时是 `hOut` 上的 `outC (p - t)`，否则是 `hIn` 上的 `inC (p + 1 + t)`。 -/
def holeC (o : Bool) (p : Fin (n + 1)) (t : ℕ) : D :=
  if o then S.outC (p - (t : Fin (n + 1))) else S.inC (p + 1 + (t : Fin (n + 1)))

/-- 洞：`o = true` 时是 `hOut`，否则是 `hIn`。 -/
def hole (o : Bool) : S.cut.Face := if o then S.hOut else S.hIn

end VFCurve

namespace CylArc

variable {S : M.VFCurve n} (CA : CylArc S)

/-- 切口角。 -/
def IsCutC (x : D) : Prop :=
  (∃ i, x = S.inC i ∨ x = S.outC i) ∨ ∃ k, x = CA.arc.inC k ∨ x = CA.arc.outC k

/-- 弧的角。 -/
def IsArcC (x : D) : Prop := ∃ k, x = CA.arc.inC k ∨ x = CA.arc.outC k

open Classical in
/-- 弧的起角是 `S` 的切口角。 -/
noncomputable def eS : ℕ := if ∃ i, CA.arc.inC 0 = S.inC i ∨ CA.arc.inC 0 = S.outC i then 1 else 0

open Classical in
/-- 弧的终角是 `S` 的切口角。 -/
noncomputable def eE : ℕ :=
  if ∃ i, CA.arc.outC (Fin.last CA.m) = S.inC i ∨ CA.arc.outC (Fin.last CA.m) = S.outC i then 1
  else 0

open Classical in
/-- 左洞是 `hOut`。 -/
noncomputable def oL : Bool := decide (CA.bL = S.hOut)

open Classical in
/-- 弧的起角所在的 `S` 的面。 -/
noncomputable def pL : Fin (n + 1) :=
  if h : ∃ p, M.cornerFace (CA.arc.inC 0) = S.face p then Classical.choose h else 0

open Classical in
/-- 弧的终角所在的 `S` 的面。 -/
noncomputable def pR : Fin (n + 1) :=
  if h : ∃ p, M.cornerFace (CA.arc.outC (Fin.last CA.m)) = S.face p then Classical.choose h else 0

/-- 左洞上（不算弧端）的切口角个数。 -/
noncomputable def lenL : ℕ := n + 1 - CA.eS

/-- 右洞上（不算弧端）的切口角个数。 -/
noncomputable def lenR : ℕ := n + 1 - CA.eE

/-- 切口角总数。 -/
noncomputable def N : ℕ := 2 * (CA.m + 1) + CA.lenL + CA.lenR

/-- 切口角的循环序列（逆着 `B` 的 `φ` 方向）：
`a.outC 0..m, holeC (!oL) pR (n..eE), a.inC m..0, holeC oL pL (n..eS)`。 -/
noncomputable def w (s : ℕ) : D :=
  if s ≤ CA.m then CA.arc.outC (s : Fin (CA.m + 1))
  else if s ≤ CA.m + CA.lenR then S.holeC (!CA.oL) CA.pR (CA.m + CA.lenR - s + CA.eE)
  else if s ≤ 2 * CA.m + 1 + CA.lenR then
    CA.arc.inC ((2 * CA.m + 1 + CA.lenR - s : ℕ) : Fin (CA.m + 1))
  else S.holeC CA.oL CA.pL (CA.N - 1 - s + CA.eS)

/-- 扇区内端点的个数。 -/
noncomputable def Kk : ℕ := CA.lenL + (CA.m + 1 - CA.eE)

/-- 端点 `0` 在 `w` 中的位置。 -/
noncomputable def r0 : ℕ := if CA.oL then CA.N - CA.lenL else CA.eS

/-- 端点 `j`（`Pairing.strip` 的次序）。 -/
noncomputable def ee (j : ℕ) : D := CA.w ((CA.r0 + j) % CA.N)

/-- 沿 `Δ.φ` 从 `d` 出发，第一个碰到的切口角（的 `α`）是 `α y`。 -/
def WalkTo (d y : D) : Prop :=
  ∃ t : ℕ, (CA.disc.φ ^ t) d = M.α y ∧ ∀ k < t, ¬ CA.IsCutC (M.α ((CA.disc.φ ^ k) d))

/-- 沿 `B`，切口角 `x` 之后的下一个切口角是 `y`。 -/
def Next (x y : D) : Prop := CA.WalkTo (CA.disc.σ x) y

/-- 弧的第 `k` 个顶点（在 `Z` 中）是 `S` 的某个顶点的 `outC` 那一份。 -/
def UO (k : Fin (CA.m + 1)) : Prop := ∃ i, S.cut.vert (CA.arc.inC k) = S.cut.vert (S.outC i)

/-- 弧的第 `k` 个顶点（在 `Z` 中）是 `S` 的某个顶点的 `inC` 那一份。 -/
def UI (k : Fin (CA.m + 1)) : Prop := ∃ i, S.cut.vert (CA.arc.inC k) = S.cut.vert (S.inC i)

/-- `x` 所在的盘顶点整份在扇区内，且同一原顶点处在扇区内的半边都在这一份。 -/
def HighPart (x : D) : Prop :=
  (∀ d, CA.disc.vert d = CA.disc.vert x → CA.High d) ∧
    ∀ d, M.vert d = M.vert x → CA.High d → CA.disc.vert d = CA.disc.vert x

/-- `x` 所在的盘顶点整份在扇区外，且同一原顶点处在扇区外的半边都在这一份。 -/
def LowPart (x : D) : Prop :=
  (∀ d, CA.disc.vert d = CA.disc.vert x → CA.Low d) ∧
    ∀ d, M.vert d = M.vert x → CA.Low d → CA.disc.vert d = CA.disc.vert x

/-- `x` 所在的盘顶点是混合份。 -/
def MixedPart (x : D) : Prop :=
  ∀ d, CA.disc.vert d = CA.disc.vert x → ¬ CA.High d ∧ ¬ CA.Low d

end CylArc

end GNW.CMap
