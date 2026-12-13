module

public import GNW.DiscLemma2Defs
public import GNW.DiscPeel
public import GNW.DiscRotate

@[expose] public section

/-!
# 引理 2 的归纳：公共定义与工具陈述（PROOF.md 2.4）

第 `j` 层（`i = j + 2` 对）的盘 `K : PDisc V (2 * j + 2 + 2)`，端点次序（“延伸友好”次序）为
`b_{i-1}, …, b_1, a_1, …, a_i, b_i`：`b_l = t (j + 1 - l)`（`1 ≤ l ≤ j + 1`）、`a_l = t (j + l)`（`1 ≤ l ≤ j + 2`）、
`b_i = t (2 j + 3)`。平行配对 `a_l b_l` 就是 `parP j = (direct (j+1)).extendLast`：`x ↔ 2 j + 1 - x`（`x ≤ 2 j + 1`）、
`2 j + 2 ↔ 2 j + 3`。叶 `(a_i, b_i)` 在最后两位，第 `m = 2 j + 2` 段（`D`）朝它。`T`（`b_2, b_1` 之间）是 `tIdx j` 段。

辅助路（直连见证）：`A l`（`1 ≤ l ≤ j + 1`）从 `t (aSrc j l)` 到 `t (aTgt j l)`，即
`A_1 = b_1 ⋯ b_2`、`A_l = a_{l-1} ⋯ b_{l+1}`；最后一条 `A (j+2)` 从 `a_{i-1} = t (2 j + 1)` 到第 `m` 段上的点 `z`，
除 `z` 外不碰第 `m` 段（“紧”）。各条两两不交，都不经过 `ω`。

`OuterSpec`：`outerPath` 的结论（简单外边界路 `Q`、悬挂部分 `Pd`、去掉悬挂部分的盘 `E.D`）。
`PosOf D Pd E x k`：`x` 是 `Q` 的第 `k` 点，或在悬挂部分中、根为 `Q` 的第 `k` 点。
`Marker`：标记 `x` 在 `Q` 上的位置不晚于紧辅助路的终点 `z`。
-/

open Classical

namespace GNW

namespace PDisc

variable {V : Type*}

/-! ## 定义 -/

/-- `outerPath` 的结论（不含与见证路有关的一条）。 -/
structure OuterSpec {m : ℕ} (D : PDisc V (m + 2)) (Pd : Finset V) (E : ExtData V m) : Prop where
  hΓ : E.D.Γ = D.Γ.restrict (D.subData (D.Γ.verts \ Pd) Finset.sdiff_subset)
  hω : E.D.ω = D.ω
  ht : E.D.t = D.t
  hPd : ∀ x ∈ Pd, x ∈ D.Γ.verts ∧ x ≠ D.ω ∧ x ∉ E.Q
  hPdt : ∀ i, D.t i ∉ Pd
  hroot : ∀ x ∈ Pd, ∃ r ∈ E.Q, ∀ y, D.ReachOff {z | z ∈ E.Q} x y →
    y ∈ Pd ∧ ∀ z, D.Γ.adj y z → z ∈ Pd ∨ z = r
  hQ : ∀ x ∈ E.Q, x ∈ D.seg ⟨m, by omega⟩
  hseg : ∀ x ∈ D.seg ⟨m, by omega⟩, x ∈ E.Q ∨ x ∈ Pd

/-- `outerPath` 结论中与见证路 `Wp` 有关的一条：`Q` 与 `Pd` 在 `Wp` 朝第 `m` 段的一侧。 -/
def OuterSide {m : ℕ} (D : PDisc V (m + 2)) (Pd : Finset V) (E : ExtData V m) (Wp : List V) :
    Prop :=
  ∀ x, (x ∈ E.Q ∨ x ∈ Pd) → x ∈ Wp ∨
    ∀ i : Fin (m + 2), (i : ℕ) < m → ¬ D.ReachOff {z | z ∈ Wp} (D.t i) x

/-- `x` 在外边界路上的位置 `k`：`x` 是 `Q` 的第 `k` 点，或 `x` 在悬挂部分中、根为 `Q` 的第 `k` 点。 -/
def PosOf {m : ℕ} (D : PDisc V (m + 2)) (Pd : Finset V) (E : ExtData V m) (x : V) (k : ℕ) :
    Prop :=
  k < E.Q.length ∧ (E.qi k = x ∨ (x ∈ Pd ∧ ∀ y, D.ReachOff {z | z ∈ E.Q} x y →
    y ∈ Pd ∧ ∀ z, D.Γ.adj y z → z ∈ Pd ∨ z = E.qi k))

/-- 标记 `x` 的位置不晚于 `z`（`z` 是 `Q` 的第 `iz` 点）。 -/
def Marker {m : ℕ} (D : PDisc V (m + 2)) (Pd : Finset V) (E : ExtData V m) (z x : V) : Prop :=
  ∃ k0 iz, iz < E.Q.length ∧ E.qi iz = z ∧ k0 ≤ iz ∧ PosOf D Pd E x k0

/-- 第 `l` 条辅助路的起点下标。 -/
def aSrc (j l : ℕ) : ℕ := j + l - 1

/-- 第 `l` 条辅助路的终点下标。 -/
def aTgt (j l : ℕ) : ℕ := if l ≤ j then j - l else 2 * j + 3

lemma aSrc_lt {j l : ℕ} (h2 : l ≤ j + 1) : aSrc j l < 2 * j + 2 + 2 := by unfold aSrc; omega

lemma aTgt_lt (j l : ℕ) : aTgt j l < 2 * j + 2 + 2 := by unfold aTgt; split_ifs <;> omega

/-- 第 `j` 层的辅助路族。 -/
structure AFam (j : ℕ) (K : PDisc V (2 * j + 2 + 2)) (A : ℕ → List V) (z : V) : Prop where
  full : ∀ l (h1 : 1 ≤ l) (h2 : l ≤ j + 1),
    K.Γ.IsPathFT (A l) (K.t ⟨aSrc j l, aSrc_lt h2⟩) (K.t ⟨aTgt j l, aTgt_lt j l⟩)
  tight : K.Γ.IsPathFT (A (j + 2)) (K.t ⟨2 * j + 1, by omega⟩) z
  zseg : z ∈ K.seg ⟨2 * j + 2, by omega⟩
  tight' : ∀ x ∈ A (j + 2), x ∈ K.seg ⟨2 * j + 2, by omega⟩ → x = z
  avoid : ∀ l, 1 ≤ l → l ≤ j + 2 → K.ω ∉ A l
  disj : ∀ l l', 1 ≤ l → l ≤ j + 2 → 1 ≤ l' → l' ≤ j + 2 → l ≠ l' → List.Disjoint (A l) (A l')

/-- `T`（`b_2, b_1` 之间）的段号。 -/
def tIdx (j : ℕ) : Fin (2 * j + 2 + 2) := if j = 0 then ⟨3, by omega⟩ else ⟨j - 1, by omega⟩

end PDisc

/-- 第 `j` 层的平行配对。 -/
def parP (j : ℕ) : Pairing (2 * j + 2 + 2) := (Pairing.direct (j + 1)).extendLast

namespace PDisc

variable {V : Type*}

/-! ## 换端点编号 -/

/-- 同图、同 `ω`，端点按置换 `e` 重排（`D₂.t = D₁.t ∘ e`），接线搬过去。 -/
def Linkage.relabel {n : ℕ} {D₁ D₂ : PDisc V n} {P₁ P₂ : Pairing n} (L : D₁.Linkage P₁)
    (hΓ : D₂.Γ = D₁.Γ) (hω : D₂.ω = D₁.ω) (e : Fin n ≃ Fin n) (ht : ∀ i, D₂.t i = D₁.t (e i))
    (hP : ∀ i, e (P₂.π i) = P₁.π (e i)) : D₂.Linkage P₂ where
  path i := L.path (e i)
  isPath i := by
    rw [hΓ, ht, ht, hP]
    exact L.isPath (e i)
  symm i := by
    show L.path (e (P₂.π i)) = (L.path (e i)).reverse
    rw [hP]; exact L.symm (e i)
  avoid i := by rw [hω]; exact L.avoid (e i)
  disj i j h1 h2 := L.disj (e i) (e j) (fun h => h1 (e.injective h))
    (fun h => h2 (e.injective (h.trans (hP i).symm)))

section relabel

variable {n : ℕ} {D₁ D₂ : PDisc V n} {P₁ P₂ : Pairing n} (L : D₁.Linkage P₁)
    (hΓ : D₂.Γ = D₁.Γ) (hω : D₂.ω = D₁.ω) (e : Fin n ≃ Fin n) (ht : ∀ i, D₂.t i = D₁.t (e i))
    (hP : ∀ i, e (P₂.π i) = P₁.π (e i))

lemma Linkage.relabel_path (i : Fin n) : (L.relabel hΓ hω e ht hP).path i = L.path (e i) := rfl

lemma Linkage.relabel_sel : (L.relabel hΓ hω e ht hP).sel = L.sel := by
  ext x
  simp only [Linkage.sel, Finset.mem_biUnion, Finset.mem_univ, true_and, List.mem_toFinset,
    Linkage.relabel_path]
  constructor
  · rintro ⟨i, hi⟩; exact ⟨e i, hi⟩
  · rintro ⟨i, hi⟩; exact ⟨e.symm i, by simpa using hi⟩

lemma Linkage.relabel_S : (L.relabel hΓ hω e ht hP).S = L.S := by
  unfold Linkage.S
  rw [L.relabel_sel hΓ hω e ht hP, hω]

include hΓ hω ht in
lemma seg_relabel (i : Fin n) : D₂.seg i = D₁.seg (e i) := by
  unfold seg; rw [hΓ, hω, ht]

lemma Linkage.relabel_isTutte : (L.relabel hΓ hω e ht hP).IsTutte ↔ L.IsTutte := by
  unfold Linkage.IsTutte
  rw [L.relabel_S hΓ hω e ht hP, hΓ]

lemma Linkage.relabel_ctrl (i : Fin n) : (L.relabel hΓ hω e ht hP).Ctrl i ↔ L.Ctrl (e i) := by
  unfold Linkage.Ctrl
  rw [L.relabel_S hΓ hω e ht hP, seg_relabel hΓ hω e ht, hΓ]

end relabel

end PDisc

end GNW
