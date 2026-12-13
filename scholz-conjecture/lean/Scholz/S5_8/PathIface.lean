module

public import Mathlib
public import Scholz.S5_8.Eq18Data
public import Scholz.Defs

@[expose] public section

/-!
# 第 6–8 节与第 10–11 节的链上对象：接口 PathData

由链上构造（`Scholz/S2_4/Sec4Path.lean`），供第 6、8、10、11 节使用并组装第 9–12 节的输入 `Input912`。
`i0` 是低端与高端的分界（第 `i0` 次转移起为高端）；`𝓛` 和 `𝒟` 都相对于它定义，故接口带参数 `i0`。

记号对照正文第 4、6、8、10、11 节：
* 压缩图的节点 `Node`，链下标 `pos`，层高 `ht`，层高在第一份形式空间中的向量 `hZ`；
* 标记 `j` 的普通段（长串 `j` 在宽度次序中的最后一段）占链下标区间 `[mkL j, mkR j]`，
  入口、出口节点 `mkIn j`、`mkOut j`；中点 `midPos`（层高 `midHt`）在标记 `i0` 的段内；
* 门 `Gate`（非普通 F 门），头 `head`、小父 `sparent`、小槽跨度 `span`、所属转移 `gateCol`、
  小槽跨越整段的标记集合 `μ`，付费门 `𝒫 = P`，`𝒟 = D`（含 `𝒫`、交叠例外与头不在 `𝓛` 的自由门）；
* `𝓛` 子路径 `Ω`（连同低端短串的展开），两端 `os`、`ot`，归一化指数 `dl`，必经点 `Mand`；
* 外出段 `Ξ`，首端 `xs`、末端 `xt`，归一化指数 `dx`，所取小槽 `slots`，末槽 `last`，
  最晚激活转移 `excCol`，末槽之前经过的内部节点 `intNodes`；
* 每一项分解为 `𝓛` 子路径与外出段交替：`lp0 π`，然后 `seg π = [(ξ₁, o₁), …, (ξₖ, oₖ)]`；
  所取高端短串小项记在 `shT π` 中，每个小项的宽度是 `2^k·U(t')`（`t'` 为某个截断）；
* 每次高端转移 `i` 中极大连续非普通 F 的段：共 `nrun i` 段，第 `j` 段结束时的截断 `run i j`。
-/

open Finset

namespace Scholz.S58

/-- 高投影构造中整数矩阵的元素上界。 -/
def hiMatBound (T : TruncData) (Rr Rc : ℕ) : ℤ :=
  (Fintype.card (Option T.σ) : ℤ) * T.Hc Rr * max 1 (max (Rr : ℤ) (4 * (Rc : ℤ)))

/-- 高投影构造中整数矩阵的行列式（及 Cramer 分子）上界。 -/
def hiDetBound (T : TruncData) (Rr Rc : ℕ) : ℤ :=
  ((Fintype.card (Option T.σ)).factorial : ℤ) *
    (hiMatBound T Rr Rc) ^ Fintype.card (Option T.σ)

/-- 第 6–8 节与第 10–11 节的链上对象。 -/
structure PathData (T : TruncData) (i0 : ℕ) where
  -- 零、尺度参数与量级分离（对应正文 R*_1..R*_12, G_*）
  /-- 形式空间中关系的系数界（R*_3）。 -/
  Rr : ℕ
  /-- 所用量的系数界（R*_1）。 -/
  Rc : ℕ
  /-- `𝓛` 子路径指数的实际值界（R*_2）：`|dl o| ≤ R2 · A_{i0}`。 -/
  R2 : ℕ
  /-- (28) 的界（R*_6）。 -/
  R6 : ℕ
  /-- (29) 的界（R*_7）。 -/
  R7 : ℕ
  /-- 8.2 节远端界（R*_9）。 -/
  R9 : ℕ
  /-- (28)、(33) 的分母界（R*_12）。 -/
  R12 : ℕ
  /-- `Lpath_far` 所需的层距界（R*_4）。 -/
  Rfar : ℕ
  /-- 长串增长下界 `G_*`。 -/
  Gstar : ℕ
  hRr_pos : 1 ≤ Rr
  hRc_pos : 1 ≤ Rc
  hR2_pos : 1 ≤ R2
  hR6_pos : 1 ≤ R6
  hR7_pos : 1 ≤ R7
  hR9_pos : 1 ≤ R9
  hR12_pos : 16 ≤ R12
  hHi_R6 : ((Fintype.card (Option T.σ) : ℤ) + 1) * hiDetBound T Rr Rc * (R2 : ℤ) < (R6 : ℤ)
  hHi_R7 : 10 * hiDetBound T Rr Rc < (R7 : ℤ)
  hHi_G : 4 * ((Fintype.card (Option T.σ) : ℤ) + 1) * hiDetBound T Rr Rc *
    (hiDetBound T Rr Rc + (R6 : ℤ)) < (2 : ℤ) ^ Gstar
  hR7_R9 : 10 * R7 < R9
  hR7_R12 : 4 * R7 ≤ R12
  hR6_G : R6 * R12 < 2 ^ Gstar
  hR7_G : 10 * R7 * R9 < 2 ^ Gstar
  hRfar_G : Rfar * R7 < 2 ^ Gstar
  hAi0_pos : 1 ≤ T.val (T.A i0)
  hBs_le_Ai0 : ∀ s, 1 ≤ s → s < i0 → T.val (T.B s) ≤ T.val (T.A i0)
  hBi0_ge : (2 : ℤ) ^ Gstar * T.val (T.A i0) ≤ T.val (T.B i0)
  hB_step : ∀ j, i0 ≤ j → j < T.r → (2 : ℤ) ^ Gstar * T.val (T.B j) ≤ T.val (T.B (j + 1))
  -- 一、压缩图的节点、链序与层高
  Node : Type
  [instNF : Fintype Node]
  [instND : DecidableEq Node]
  pos : Node → ℕ
  pos_inj : Function.Injective pos
  src : Node
  snk : Node
  pos_src : ∀ x, pos src ≤ pos x
  pos_snk : ∀ x, pos x ≤ pos snk
  ht : Node → ℤ
  ht_mono : ∀ x y, pos x ≤ pos y → ht x ≤ ht y
  hZ : Node → ZV T.σ
  hZ_val : ∀ x, evZ T.val (hZ x) = ht x
  hZ_coef : ∀ x o, |hZ x o| ≤ Rc
  -- 二、标记与中点
  mkL : ℕ → ℕ
  mkR : ℕ → ℕ
  mk_lt : ∀ j, mkL j < mkR j
  mkIn : ℕ → Node
  mkOut : ℕ → Node
  pos_mkIn : ∀ j, pos (mkIn j) = mkL j
  pos_mkOut : ∀ j, pos (mkOut j) = mkR j
  /-- 不同标记的段互不相交。 -/
  mk_disj : ∀ j j', 1 ≤ j → j ≤ T.r → 1 ≤ j' → j' ≤ T.r → j ≠ j' →
    mkR j ≤ mkL j' ∨ mkR j' ≤ mkL j
  /-- 高端标记段的层高跨度至少 `B_{i0}/2 − 1`（越过它的两节点层高差）。 -/
  hiMk_span : ∀ j, i0 < j → j ≤ T.r → ∀ x y : Node, pos x ≤ mkL j → mkR j ≤ pos y →
    T.val (T.B i0) ≤ 2 * (ht y - ht x) + 2
  midPos : ℕ
  midHt : ℤ
  mid_in : mkL i0 < midPos ∧ midPos < mkR i0
  midHt_between : ∀ x y : Node, pos x ≤ midPos → midPos ≤ pos y → ht x ≤ midHt ∧ midHt ≤ ht y
  -- 三、门、小槽、`𝒫`、`𝒟`、`Xh`
  Gate : Type
  [instGF : Fintype Gate]
  [instGD : DecidableEq Gate]
  head : Gate → Node
  head_inj : Function.Injective head
  sparent : Gate → Node
  sparent_lt : ∀ g, pos (sparent g) < pos (head g)
  span : Gate → ZV T.σ
  span_val : ∀ g, evZ T.val (span g) = ht (head g) - ht (sparent g)
  span_coef : ∀ g o, |span g o| ≤ Rc
  /-- 门所在转移（恢复时的列号）。 -/
  gateCol : Gate → ℕ
  gateCol_le : ∀ g, gateCol g ≤ T.r
  μ : Gate → Finset ℕ
  μ_iff : ∀ g j, j ∈ μ g ↔ 1 ≤ j ∧ j ≤ T.r ∧ pos (sparent g) ≤ mkL j ∧ mkR j ≤ pos (head g)
  P : Finset Gate
  D : Finset Gate
  P_sub_D : P ⊆ D
  /-- 跨越整段标记的小槽都属于 `𝒫`。 -/
  μ_P : ∀ g, (μ g).Nonempty → g ∈ P
  /-- 不在 `𝒟` 中的门（剩余自由门）链区间内部互不相交。 -/
  head_inj_notD : ∀ g₁ g₂, g₁ ∉ D → g₂ ∉ D → g₁ ≠ g₂ →
    pos (head g₁) ≤ pos (sparent g₂) ∨ pos (head g₂) ≤ pos (sparent g₁)
  /-- 一项所取的 `𝒫` 小槽。 -/
  selP : T.Term → Finset Gate
  selP_sub : ∀ π, selP π ⊆ P
  /-- 标记是否漏掉是已选 `𝒫` 小槽的线性函数：漏掉的标记恰被所取 `𝒫` 小槽中的一个跨越。 -/
  hmiss : ∀ π j, 1 ≤ j → j ≤ T.r →
    (if j ∈ T.I π then (0 : ℕ) else 1) = ∑ g ∈ selP π, if j ∈ μ g then 1 else 0
  /-- (23)、(24)：给定 (22) 的下界，`𝒟` 的大小。 -/
  hD : 2 * m - 1 ≤ P.card → (D.card : ℝ) ≤ 2 * m + 2 ^ 30 * (q : ℝ) ^ 3
  /-- 10.2 节的例外头集合（不在 `𝓛` 上的自由门头、交叠例外头、B、不在 `𝓛` 的 G）。 -/
  Xh : Finset Node
  hXh_card : 2 * m - 1 ≤ P.card → (Xh.card : ℝ) ≤ 2 ^ 29 * (q : ℝ) ^ 3
  -- 四、`𝓛` 子路径
  Ω : Type
  [instOF : Fintype Ω]
  [instOD : DecidableEq Ω]
  os : Ω → Node
  ot : Ω → Node
  dl : Ω → ZV T.σ
  os_le_ot : ∀ o, pos (os o) ≤ pos (ot o)
  dl_self : ∀ o, os o = ot o → dl o = 0
  dl_coef : ∀ o o', |dl o o'| ≤ Rc
  dl_val : ∀ o, |evZ T.val (dl o)| ≤ R2 * T.val (T.A i0)
  /-- `𝓛` 子路径不使用 `𝒫` 的小槽，经过两端之间的所有标记：两端不在标记段内部。 -/
  os_out : ∀ o j, ¬ (mkL j < pos (os o) ∧ pos (os o) < mkR j)
  ot_out : ∀ o j, ¬ (mkL j < pos (ot o) ∧ pos (ot o) < mkR j)
  /-- 拼接：`u→w` 与 `w→v` 的 `𝓛` 路径接成 `u→v` 的 `𝓛` 路径。 -/
  concat : ∀ o₁ o₂, ot o₁ = os o₂ → ∃ o, os o = os o₁ ∧ ot o = ot o₂ ∧ dl o = dl o₁ + dl o₂
  /-- 必经点处分开。 -/
  Mand : Node → Node → Node → Prop
  split : ∀ u w v, Mand u w v → ∀ o, os o = u → ot o = v →
    ∃ o₁ o₂, os o₁ = u ∧ ot o₁ = w ∧ os o₂ = w ∧ ot o₂ = v ∧ dl o = dl o₁ + dl o₂
  /-- 各标记在 `𝓛` 上是必经通路。 -/
  mand_mk : ∀ j, 1 ≤ j → j ≤ T.r → ∀ o, pos (os o) ≤ mkL j → mkR j ≤ pos (ot o) →
    Mand (os o) (mkIn j) (ot o) ∧ Mand (os o) (mkOut j) (ot o)
  /-- `𝓛` 节点。 -/
  Lconn : Node → Prop
  Lconn_src : Lconn src
  Lconn_snk : Lconn snk
  Lsrc : ∀ u, Lconn u → ∃ o, os o = src ∧ ot o = u
  Lsnk : ∀ u, Lconn u → ∃ o, os o = u ∧ ot o = snk
  /-- 相距超过 `Rfar · A_{i0}` 的两个 `𝓛` 节点之间存在 `𝓛` 路径（11.1 节）。 -/
  Lpath_far : ∀ u v, Lconn u → Lconn v → pos u ≤ pos v →
    (Rfar : ℤ) * T.val (T.A i0) < ht v - ht u → ∃ o, os o = u ∧ ot o = v
  os_L : ∀ o, Lconn (os o)
  ot_L : ∀ o, Lconn (ot o)
  /-- 全 `𝓛` 路径是第一条高端长串开始前的截断中的项。 -/
  dc : ZV T.σ
  Lfull : ∀ o, os o = src → ot o = snk →
    ∃ π ∈ T.pres (T.en (i0 - 1)), toQ (T.d π - (dc + dl o)) ∈ relSpace T.val Rr
  -- 五、外出段
  Ξ : Type
  [instXF : Fintype Ξ]
  [instXD : DecidableEq Ξ]
  xs : Ξ → Node
  xt : Ξ → Node
  xs_lt : ∀ ξ, pos (xs ξ) < pos (xt ξ)
  xs_L : ∀ ξ, Lconn (xs ξ)
  xt_L : ∀ ξ, Lconn (xt ξ)
  xs_out : ∀ ξ j, ¬ (mkL j < pos (xs ξ) ∧ pos (xs ξ) < mkR j)
  xt_out : ∀ ξ j, ¬ (mkL j < pos (xt ξ) ∧ pos (xt ξ) < mkR j)
  dx : Ξ → ZV T.σ
  dx_coef : ∀ ξ o, |dx ξ o| ≤ Rc
  slots : Ξ → Finset Gate
  last : Ξ → Gate
  last_mem : ∀ ξ, last ξ ∈ slots ξ
  head_last : ∀ ξ, head (last ξ) = xt ξ
  /-- 外出段最晚恢复的门所在转移。 -/
  excCol : Ξ → ℕ
  excCol_ge : ∀ ξ, i0 ≤ excCol ξ
  excCol_le_r : ∀ ξ, excCol ξ ≤ T.r
  gateCol_last_ge : ∀ ξ, i0 ≤ gateCol (last ξ)
  gateCol_last_le : ∀ ξ, gateCol (last ξ) ≤ excCol ξ
  /-- 段内小槽的链区间互不重叠。 -/
  slots_disj : ∀ ξ, ∀ g ∈ slots ξ, ∀ g' ∈ slots ξ, g ≠ g' →
    pos (head g) ≤ pos (sparent g') ∨ pos (head g') ≤ pos (sparent g)
  slots_in : ∀ ξ, ∀ g ∈ slots ξ, pos (xs ξ) ≤ pos (sparent g) ∧ pos (head g) ≤ pos (xt ξ)
  /-- 除末槽以外，段内所取小槽都在 `𝒟` 中。 -/
  slots_D : ∀ ξ, ∀ g ∈ slots ξ, g ≠ last ξ → g ∈ D
  /-- 不跳过任何标记的外出段不取 `𝒫` 中的任何小槽（10.2 节）。 -/
  slots_no_skip_not_P : ∀ ξ, (∀ j, 1 ≤ j → j ≤ T.r → ∀ g ∈ slots ξ, j ∉ μ g) →
    ∀ g ∈ slots ξ, g ∉ P
  /-- 末槽之前经过的内部节点，及其层高范围与无例外头时的唯一性（10.2 节）。 -/
  intNodes : Ξ → Finset Node
  intNodes_ht : ∀ ξ, ∀ u ∈ intNodes ξ, ht (xs ξ) ≤ ht u ∧ ht u ≤ ht (sparent (last ξ))
  unique_of_no_Xh : ∀ ξ₁ ξ₂, last ξ₁ = last ξ₂ → last ξ₁ ∉ D →
    (∀ g ∈ slots ξ₁, g ∉ P) → (∀ g ∈ slots ξ₂, g ∉ P) →
    Disjoint (intNodes ξ₁) Xh → Disjoint (intNodes ξ₂) Xh → ξ₁ = ξ₂
  /-- 外出段的归一化指数与层距只差有界常数。 -/
  dx_Δ : ∀ ξ, ∃ κ : ℤ, toQ (dx ξ - (hZ (xt ξ) - hZ (xs ξ)) - κ • oneZ) ∈ relSpace T.val Rr
  /-- 层距与所取小槽跨度之和只差有界常数。 -/
  Δ_slots : ∀ ξ, ∃ κ : ℤ,
    toQ (hZ (xt ξ) - hZ (xs ξ) - ∑ g ∈ slots ξ, span g - κ • oneZ) ∈ relSpace T.val Rr
  /-- 外出段跳过的标记：段在其首末端之间（由小槽跨越）。 -/
  skip_iff : ∀ ξ j, 1 ≤ j → j ≤ T.r →
    ((pos (xs ξ) ≤ mkL j ∧ mkR j ≤ pos (xt ξ)) ↔ ∃ g ∈ slots ξ, j ∈ μ g)
  /-- 外出段的端点集合。 -/
  Ends : Finset Node
  ends_card : (Ends.card : ℝ) < 2 ^ 340 * K
  xs_mem : ∀ ξ, xs ξ ∈ Ends
  xt_mem : ∀ ξ, xt ξ ∈ Ends
  -- 六、项的分解
  lp0 : T.Term → Ω
  seg : T.Term → List (Ξ × Ω)
  /-- 高端短串小项：`(t', k)` 表示宽度 `2^k · U(t')`。 -/
  shT : T.Term → Multiset (T.Tr × ℕ)
  os_lp0 : ∀ π, os (lp0 π) = src
  /-- 各段首尾相接，最后到 `snk`。 -/
  seg_head : ∀ π (h : 0 < (seg π).length), xs ((seg π)[0]'h).1 = ot (lp0 π)
  seg_in : ∀ π, ∀ b ∈ seg π, xt b.1 = os b.2
  seg_next : ∀ π k (h : k + 1 < (seg π).length),
    ot ((seg π)[k]'(by omega)).2 = xs ((seg π)[k + 1]'h).1
  seg_last : ∀ π, ((seg π).getLast?.map (fun b => ot b.2)).getD (ot (lp0 π)) = snk
  /-- 指数的分解。 -/
  d_eq : ∀ π, toQ (T.d π - (dc + dl (lp0 π) + ((seg π).map (fun b => dx b.1 + dl b.2)).sum +
    ((shT π).map (fun x => (2 ^ x.2 : ℤ) • T.e (T.U x.1))).sum)) ∈ relSpace T.val Rr
  /-- 经过的标记：没被任何外出段跳过。 -/
  I_eq : ∀ π j, 1 ≤ j → j ≤ T.r → (j ∈ T.I π ↔ ∀ b ∈ seg π, ¬ ∃ g ∈ slots b.1, j ∈ μ g)
  /-- 含外出段的项用到高端小槽，不在第一条高端长串前的截断中。 -/
  exc_high : ∀ π, seg π ≠ [] → π ∉ T.pres (T.en (i0 - 1))
  /-- 截断中每段外出段的激活列不超过截断列。 -/
  excCol_le_col : ∀ t, ∀ π ∈ T.pres t, ∀ b ∈ seg π, excCol b.1 ≤ T.col t
  /-- 高端短串小项只来自高端转移，且在项所在的截断之前恢复。 -/
  sh_high : ∀ π, ∀ x ∈ shT π, i0 ≤ T.col x.1
  sh_before : ∀ t, ∀ π ∈ T.pres t, ∀ x ∈ shT π, T.col x.1 ≤ T.col t
  -- 七、单独接回、替换 `𝓛` 子路径、末槽单独接回
  reattach : ∀ t, i0 ≤ T.col t → ∀ π ∈ T.pres t, ∀ b ∈ seg π, ∀ o₁ o₂,
    os o₁ = src → ot o₁ = xs b.1 → os o₂ = xt b.1 → ot o₂ = snk →
    ∃ π' ∈ T.pres t, lp0 π' = o₁ ∧ seg π' = [(b.1, o₂)] ∧ shT π' = 0
  /-- 在截断中接回本列激活的外出段，所得项落在 `newTerms t` 中。 -/
  reattach_new : ∀ t, i0 ≤ T.col t → ∀ π ∈ T.pres t, ∀ b ∈ seg π, excCol b.1 = T.col t →
    ∀ o₁ o₂, os o₁ = src → ot o₁ = xs b.1 → os o₂ = xt b.1 → ot o₂ = snk →
    ∃ π' ∈ T.newTerms t, lp0 π' = o₁ ∧ seg π' = [(b.1, o₂)] ∧ shT π' = 0
  /-- 在外出段最晚激活转移的终点单独接回，落在 `newTerms (en (excCol ξ))` 中。 -/
  reattach_excCol : ∀ ξ o₁ o₂, os o₁ = src → ot o₁ = xs ξ → os o₂ = xt ξ → ot o₂ = snk →
    ∃ π' ∈ T.newTerms (T.en (excCol ξ)), lp0 π' = o₁ ∧ seg π' = [(ξ, o₂)] ∧ shT π' = 0
  /-- 替换 `𝓛` 子路径，保持 `newTerms t` 归属。 -/
  replace : ∀ t, i0 ≤ T.col t → ∀ π ∈ T.newTerms t, ∀ o₀ (l : List Ω)
    (hl : l.length = (seg π).length),
    os o₀ = src → ot o₀ = ot (lp0 π) →
    (∀ k (h : k < l.length), os (l[k]'h) = os ((seg π)[k]'(by rw [← hl]; exact h)).2 ∧
      ot (l[k]'h) = ot ((seg π)[k]'(by rw [← hl]; exact h)).2) →
    ∃ π' ∈ T.newTerms t, lp0 π' = o₀ ∧ seg π' = ((seg π).map Prod.fst).zip l ∧ shT π' = shT π
  /-- 末槽单独接回，落在 `newTerms (en (gateCol (last ξ)))` 中（8.1 节）。 -/
  endObs : ∀ ξ o, os o = xt ξ → ot o = snk →
    ∃ π'' ∈ T.newTerms (T.en (gateCol (last ξ))), ∃ κ : ℤ,
      toQ (T.d π'' - (dc + span (last ξ) + dl o) - κ • oneZ) ∈ relSpace T.val Rr
  -- 八、各次转移中的段（第 7 节）
  dp : ℕ → ℕ
  hdp : ∑ i ∈ Icc 1 T.r, dp i ≤ 2 ^ 300 * K
  card_gateCol_le : ∀ i, (Finset.univ.filter fun g : Gate => gateCol g = i).card ≤ dp i
  nrun : ℕ → ℕ
  nrun_le : ∀ i, nrun i ≤ dp i
  run : ℕ → ℕ → T.Tr
  run_col : ∀ i j, j < nrun i → T.col (run i j) = i
  run_mono : ∀ i j j', j ≤ j' → j' < nrun i → T.pres (run i j) ⊆ T.pres (run i j')
  run_st : ∀ i j, j < nrun i → T.pres (T.st i) ⊆ T.pres (run i j)
  run_en : ∀ i j, j < nrun i → T.pres (run i j) ⊆ T.pres (T.en i)
  /-- 转移终点与最后一段结束处之间只有普通段：`U` 只翻倍。 -/
  en_rel : ∀ i, i0 ≤ i → i ≤ T.r → ∃ k : ℕ,
    toQ (T.e (T.U (T.en i)) - (2 ^ k : ℤ) • T.e (T.U (if nrun i = 0 then T.st i
      else run i (nrun i - 1)))) ∈ relSpace T.val Rr
  /-- 第 `i` 次转移的高端短串小项，其宽度是 `st i` 或此前某段结束处的 `U` 的 `2^k` 倍。 -/
  sh_run : ∀ i j, j < nrun i → ∀ π ∈ T.pres (run i j), ∀ x ∈ shT π, T.col x.1 = i →
    x.1 = T.st i ∨ ∃ j' < j, x.1 = run i j'
  sh_en : ∀ i, ∀ π ∈ T.pres (T.en i), ∀ x ∈ shT π, T.col x.1 = i →
    x.1 = T.st i ∨ ∃ j' < nrun i, x.1 = run i j'

attribute [instance] PathData.instNF PathData.instND PathData.instGF PathData.instGD
  PathData.instOF PathData.instOD PathData.instXF PathData.instXD

end Scholz.S58
