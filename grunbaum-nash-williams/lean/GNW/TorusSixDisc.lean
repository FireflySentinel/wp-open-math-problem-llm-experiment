module

public import GNW.TorusSixDiscLink
public import GNW.TorusSixLeaves
public import GNW.TorusSixGlue

@[expose] public section

/-!
# 第 6 节：切盘、见证接线、叶数、填满与粘回（PROOF.md 6.3）

`CA : CylArc S`（`bL = hOut`、`bR = hIn`，先升后降，峰下标 `p`），`CD : CylDisc CA`，盘 `K = CD.K`。
端点 `j` 是 `CD.c (-j)` 所在的盘顶点。

* `CylDisc.Layout CD`：端点沿盘边的排列（从弧第 0 个顶点扇区内那份起按 `dir` 走一圈：弧扇区内各份（顶点
  `0..m`，角 `arc.outC`），`R` 洞那侧的 `S` 份（角 `S.inC`），弧扇区外各份（顶点 `m..0`，角 `arc.inC`），
  `L` 洞那侧的 `S` 份（角 `S.outC`））。
* `CylDisc.qSign Q j`：端点 `j` 那份里 `Q` 的出边数减入边（反向）数（`1`、`-1` 或 `0`）。
* `CylDisc.exists_qLinkage`：`Q` 的半边在盘里是接线；不动点恰是 `qSign = 0` 的端点；每对一个出一个入；
  从出边那端沿 `Q` 走到第一个被切开的顶点，就是配对的那端。
* `leaves_le_three_of_layout`：按排列与符号数叶（纯组合）：叶只能在弧的两个峰（弧扇区内的 `p, p+1`、
  扇区外的 `p+1, p`）与两端的谷（或那里的不动点）；两个峰不能都相配（否则 `Q` 有一个不经过 `S` 的圈）。
* `CylDisc.six_hamiltonian_of_disc`：引理 1、2.5、粘回（`Disc.isHamiltonian_of_glue`）。
-/

open Equiv Function

set_option linter.unusedSectionVars false

