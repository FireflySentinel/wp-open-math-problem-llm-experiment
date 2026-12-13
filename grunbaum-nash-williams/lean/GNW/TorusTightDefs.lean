module

public import GNW.TorusHomologyBasic
public import GNW.TorusDigraph
public import GNW.TorusLattice

@[expose] public section

/-!
# 紧围线的构造：共用数据与定义（br-gnw-lean-d）

`GNW/TorusTight.lean` 的 `exists_tightCurve` 分两步：

1. 存在类为 `Y`、恰好经过 `N = det (cls A) Y` 个顶点的曲线（本文件的 `TightSetup` 及
   `GNW/TorusTightCurve.lean` 的 `TightSetup.exists_curve`）。
2. 在类为 `Y` 的曲线中取顶点最少的，它是简单的（`GNW/TorusTightSimple.lean`）。

第 1 步的数据 `TightSetup`：圈组 `A`（各圈类同为本原的 `p`，`det p Y > 0`）、`A` 上有向图
`D`（GNW/TorusDigraph.lean）的势 `P`（每条弧 `a`：`P src ≤ P tgt + det (arcCls a) Y`）、
面势 `G`（`G (φ d) = G d + ω d`）、普覆角高 `H : D × ℤ² → ℤ`（`(d, z)` 是普覆中位置 `z` 处
半边 `d` 起的角，`H` 是 `A` 的面高在该角所在面上的值）。

普覆中的点用半边加位置 `(d, z)` 表示（普覆半边，`σ (d, z) = (σ d, z)`，
`α (d, z) = (α d, z + ω d)`）。在阈值 `0` 处：

* `lo q`、`hi q`：`q` 所在普覆顶点的入间隙、出间隙（或占位节点）的势
  `f (节点, 位置) = P 节点 + det 位置 Y`；`lo ≤ hi`，且相邻顶点的区间相交。
* `IsX o z`：`o ∈ A`，`lo (o, z) ≤ 0 < hi (o, z)`（分界点，用它的 `A` 出半边表示）。
* `lev o z = H (σ⁻¹ o, z)`：`A` 出半边 `o` 所在行的层号（该点低侧角的高）。
* `g q`：边 `q` 碰到右侧点（`lo > 0`）。
-/

open Equiv Function

set_option linter.unusedSectionVars false

namespace GNW

namespace CMap

variable {D : Type*} [Fintype D] [DecidableEq D]

lemma tdet_sub_left (x y z : ℤ × ℤ) : det (x - y) z = det x z - det y z := by
  simp only [det, Prod.fst_sub, Prod.snd_sub]; ring

/-! ## 圈组里的后继与前驱 -/

section RowNext

variable (M : CMap D)

/-- 圈组 `A` 中的后继：`A` 中尾为 `head d` 的半边（不存在时取 `d`）。与 `famNext` 同一公式。 -/
noncomputable def rowNext (A : Finset D) (d : D) : D :=
  open Classical in
  if h : ∃ e ∈ A, M.vert e = M.head d then Classical.choose h else d

/-- 圈组 `A` 中的前驱：`A` 中头为 `vert d` 的半边（不存在时取 `d`）。 -/
noncomputable def rowPrev (A : Finset D) (d : D) : D :=
  open Classical in
  if h : ∃ e ∈ A, M.head e = M.vert d then Classical.choose h else d

/-- `A` 中与 `d` 在同一个圈上的半边。与 `famCycle` 同一公式。 -/
noncomputable def orb (A : Finset D) (d : D) : Finset D :=
  open Classical in
  A.filter fun e => ∃ k : ℕ, (M.rowNext A)^[k] d = e

end RowNext

namespace IsFamily

variable {M : CMap D} {A : Finset D} (hA : M.IsFamily A)
include hA

lemma rowNext_spec {d : D} (hd : d ∈ A) : M.rowNext A d ∈ A ∧ M.vert (M.rowNext A d) = M.head d := by
  have h : ∃ e ∈ A, M.vert e = M.head d := (hA.exists_head_iff (M.head d)).1 ⟨d, hd, rfl⟩
  unfold rowNext
  simp only [h, ↓reduceDIte]
  exact Classical.choose_spec h

lemma rowPrev_spec {d : D} (hd : d ∈ A) : M.rowPrev A d ∈ A ∧ M.head (M.rowPrev A d) = M.vert d := by
  have h : ∃ e ∈ A, M.head e = M.vert d := (hA.exists_head_iff (M.vert d)).2 ⟨d, hd, rfl⟩
  unfold rowPrev
  simp only [h, ↓reduceDIte]
  exact Classical.choose_spec h

lemma rowNext_mem {d : D} (hd : d ∈ A) : M.rowNext A d ∈ A := (hA.rowNext_spec hd).1
lemma vert_rowNext {d : D} (hd : d ∈ A) : M.vert (M.rowNext A d) = M.head d :=
  (hA.rowNext_spec hd).2
lemma rowPrev_mem {d : D} (hd : d ∈ A) : M.rowPrev A d ∈ A := (hA.rowPrev_spec hd).1
lemma head_rowPrev {d : D} (hd : d ∈ A) : M.head (M.rowPrev A d) = M.vert d :=
  (hA.rowPrev_spec hd).2

lemma rowNext_rowPrev {d : D} (hd : d ∈ A) : M.rowNext A (M.rowPrev A d) = d :=
  hA.out_unique (hA.rowNext_mem (hA.rowPrev_mem hd)) hd
    (by rw [hA.vert_rowNext (hA.rowPrev_mem hd), hA.head_rowPrev hd])

lemma rowPrev_rowNext {d : D} (hd : d ∈ A) : M.rowPrev A (M.rowNext A d) = d :=
  hA.in_unique (hA.rowPrev_mem (hA.rowNext_mem hd)) hd
    (by rw [hA.head_rowPrev (hA.rowNext_mem hd), hA.vert_rowNext hd])

/-- `A` 中尾为 `vert d` 的半边就是 `d` 本身（`d ∈ A`）；头为 `vert d` 的是 `rowPrev d`。 -/
lemma eq_rowPrev {d e : D} (hd : d ∈ A) (he : e ∈ A) (h : M.head e = M.vert d) :
    e = M.rowPrev A d :=
  hA.in_unique he (hA.rowPrev_mem hd) (by rw [h, hA.head_rowPrev hd])

lemma eq_rowNext {d e : D} (hd : d ∈ A) (he : e ∈ A) (h : M.vert e = M.head d) :
    e = M.rowNext A d :=
  hA.out_unique he (hA.rowNext_mem hd) (by rw [h, hA.vert_rowNext hd])

lemma vIn_vert {d : D} (hd : d ∈ A) : M.vIn A (M.vert d) = Sum.inl (M.rowPrev A d) := by
  rw [← hA.head_rowPrev hd]
  exact hA.vIn_head (hA.rowPrev_mem hd)

end IsFamily

/-! ## 曲线的类用面势写出 -/

namespace VFCurve

variable {M : CMap D} {n : ℕ} (S : M.VFCurve n)

lemma tsum_inC_succ {A : Type*} [AddCommMonoid A] (g : D → A) :
    ∑ i, g (S.inC (i + 1)) = ∑ i, g (S.inC i) :=
  Equiv.sum_comp (Equiv.addRight (1 : Fin (n + 1))) (fun i => g (S.inC i))

end VFCurve

namespace TorusCoords

variable {M : CMap D} (τ : M.TorusCoords) {n : ℕ}

/-- 曲线的类：各段在面内的位移 `G (σ (inC (i+1))) - G (σ (outC i))` 之和（`G` 为面势）。 -/
theorem curveCls_eq_sumG (S : M.VFCurve n) {G : D → ℤ × ℤ}
    (hG : ∀ d, G (M.φ d) = G d + τ.ω d) :
    τ.curveCls S = ∑ i, (G (M.σ (S.inC (i + 1))) - G (M.σ (S.outC i))) := by
  unfold curveCls segDisp
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← S.pow_segLen i, potential_pow hG]
  abel

/-- 曲线的类：各顶点处 `G (σ (inC i)) - G (σ (outC i))` 之和。 -/
theorem curveCls_eq_sumG' (S : M.VFCurve n) {G : D → ℤ × ℤ}
    (hG : ∀ d, G (M.φ d) = G d + τ.ω d) :
    τ.curveCls S = ∑ i, (G (M.σ (S.inC i)) - G (M.σ (S.outC i))) := by
  rw [τ.curveCls_eq_sumG S hG, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
    S.tsum_inC_succ (fun d => G (M.σ d))]

/-! ## 数据 -/

/-- 第 1 步的全部数据。 -/
structure TightSetup (τ : M.TorusCoords) where
  /-- 圈组。 -/
  A : Finset D
  hA : M.IsFamily A
  /-- 方向。 -/
  Y : ℤ × ℤ
  /-- 各圈的共同类。 -/
  p : ℤ × ℤ
  hp : Lattice.Primitive p
  hpY : 0 < det p Y
  /-- 每个圈的类都是 `p`。 -/
  hcyc : ∀ d ∈ A, ∑ e ∈ M.orb A d, τ.ω e = p
  hN : 0 < det (τ.cls A) Y
  /-- 面势。 -/
  G : D → ℤ × ℤ
  hG : ∀ d, G (M.φ d) = G d + τ.ω d
  /-- 有向图 `D` 上的势。 -/
  P : M.Node → ℤ
  hP : ∀ a : M.Arc, M.IsArc A a → P a.src ≤ P a.tgt + det (M.arcCls τ.ω a) Y
  /-- 普覆角高：`H (d, z)` 是位置 `z` 处角 `d` 所在普覆面的 `A` 面高。 -/
  H : D × ℤ × ℤ → ℤ
  H_σ : ∀ (d : D) (z : ℤ × ℤ), H (M.σ d, z) = H (d, z) + M.flow A (M.σ d)
  H_face : ∀ (d : D) (z : ℤ × ℤ) (d' : D) (z' : ℤ × ℤ), M.face (M.σ d) = M.face (M.σ d') →
    z - G (M.σ d) = z' - G (M.σ d') → H (d, z) = H (d', z')
  H_shift : ∀ (d : D) (z w : ℤ × ℤ), H (d, z + w) = H (d, z) + det (τ.cls A) w
  /-- 有类为 `Y` 的曲线。 -/
  hsurj : ∃ n, ∃ S : M.VFCurve n, τ.curveCls S = Y

namespace TightSetup

variable {τ : M.TorusCoords} (T : τ.TightSetup)

/-- 普覆顶点的低值：入间隙（或占位节点）的 `f`。 -/
noncomputable def lo (q : D × ℤ × ℤ) : ℤ :=
  T.P (M.vIn T.A (M.vert q.1)) + det (q.2 - M.nodeVolt τ.ω (M.vIn T.A (M.vert q.1))) T.Y

/-- 普覆顶点的高值：出间隙（或占位节点）的 `f`。 -/
noncomputable def hi (q : D × ℤ × ℤ) : ℤ := T.P (M.vOut T.A (M.vert q.1)) + det q.2 T.Y

/-- `A` 出半边 `o`（位置 `z`）所在行的层号：该点低侧角的高。 -/
def lev (o : D) (z : ℤ × ℤ) : ℤ := T.H (M.σ.symm o, z)

/-- 分界点：`o ∈ A`，入间隙在左（`≤ 0`）、出间隙在右（`> 0`）。 -/
def IsX (o : D) (z : ℤ × ℤ) : Prop := o ∈ T.A ∧ T.lo (o, z) ≤ 0 ∧ 0 < T.hi (o, z)

/-- 边 `q` 碰到右侧点。 -/
def g (q : D × ℤ × ℤ) : Prop := 0 < T.lo q ∨ 0 < T.lo (τ.cover.α q)

/-! ### 基本性质 -/

lemma lo_σ (d : D) (z : ℤ × ℤ) : T.lo (M.σ d, z) = T.lo (d, z) := by
  simp [lo]

lemma hi_σ (d : D) (z : ℤ × ℤ) : T.hi (M.σ d, z) = T.hi (d, z) := by
  simp [hi]

lemma lo_of_vert {d d' : D} (h : M.vert d = M.vert d') (z : ℤ × ℤ) :
    T.lo (d, z) = T.lo (d', z) := by
  simp [lo, h]

lemma hi_of_vert {d d' : D} (h : M.vert d = M.vert d') (z : ℤ × ℤ) :
    T.hi (d, z) = T.hi (d', z) := by
  simp [hi, h]

lemma lo_shift (d : D) (z w : ℤ × ℤ) : T.lo (d, z + w) = T.lo (d, z) + det w T.Y := by
  simp only [lo]
  rw [show z + w - M.nodeVolt τ.ω (M.vIn T.A (M.vert d)) =
    (z - M.nodeVolt τ.ω (M.vIn T.A (M.vert d))) + w by abel, det_add_left]
  ring

lemma hi_shift (d : D) (z w : ℤ × ℤ) : T.hi (d, z + w) = T.hi (d, z) + det w T.Y := by
  simp only [hi, det_add_left]
  ring

lemma lo_shiftY (d : D) (z : ℤ × ℤ) : T.lo (d, z + T.Y) = T.lo (d, z) := by
  rw [lo_shift, det_self, add_zero]

lemma hi_shiftY (d : D) (z : ℤ × ℤ) : T.hi (d, z + T.Y) = T.hi (d, z) := by
  rw [hi_shift, det_self, add_zero]

/-- 同一顶点的入出：`lo ≤ hi`（无标号弧 `v⁻ → v⁺`）。 -/
lemma lo_le_hi (q : D × ℤ × ℤ) : T.lo q ≤ T.hi q := by
  have h := T.hP ⟨M.vIn T.A (M.vert q.1), none, M.vOut T.A (M.vert q.1)⟩
    (Or.inl ⟨M.vert q.1, rfl⟩)
  simp only [arcCls, labVolt, add_zero] at h
  simp only [lo, hi]
  rw [tdet_sub_left]
  linarith

/-- 相邻顶点：`lo q ≤ hi (α q)`（标号弧 `(vert e)⁻ → (head e)⁺`）。 -/
lemma lo_le_hi_α (q : D × ℤ × ℤ) : T.lo q ≤ T.hi (τ.cover.α q) := by
  have h := T.hP ⟨M.vIn T.A (M.vert q.1), some q.1, M.vOut T.A (M.head q.1)⟩
    (Or.inr ⟨q.1, rfl⟩)
  simp only [arcCls, labVolt] at h
  simp only [lo, hi, cover_α_apply]
  have e : M.vert (M.α q.1) = M.head q.1 := rfl
  rw [e, tdet_sub_left, det_add_left]
  rw [det_add_left] at h
  linarith

lemma lo_le_hi_α' (q : D × ℤ × ℤ) : T.lo (τ.cover.α q) ≤ T.hi q := by
  have h := T.lo_le_hi_α (τ.cover.α q)
  rwa [τ.cover.α_α] at h

lemma lev_shift (o : D) (z w : ℤ × ℤ) : T.lev o (z + w) = T.lev o z + det (τ.cls T.A) w :=
  T.H_shift _ _ _

/-- `A` 出半边处 `hi` 就是该间隙的 `f`。 -/
lemma hi_of_mem {o : D} (ho : o ∈ T.A) (z : ℤ × ℤ) :
    T.hi (o, z) = T.P (Sum.inl o) + det z T.Y := by
  simp only [hi]
  rw [T.hA.vOut_vert ho]

/-- `A` 出半边处 `lo` 是前一个间隙的 `f`。 -/
lemma lo_of_mem {o : D} (ho : o ∈ T.A) (z : ℤ × ℤ) :
    T.lo (o, z) = T.P (Sum.inl (M.rowPrev T.A o)) + det (z - τ.ω (M.rowPrev T.A o)) T.Y := by
  simp only [lo]
  rw [T.hA.vIn_vert ho]
  rfl

lemma isX_shiftY {o : D} {z : ℤ × ℤ} : T.IsX o (z + T.Y) ↔ T.IsX o z := by
  simp only [IsX, lo_shiftY, hi_shiftY]

end TightSetup

end TorusCoords

end CMap

end GNW
