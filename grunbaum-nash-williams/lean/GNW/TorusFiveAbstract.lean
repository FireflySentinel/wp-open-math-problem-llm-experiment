module

public import GNW.TorusLattice
public import GNW.TorusHomologyBasic

@[expose] public section

/-!
# 第 5 节的有向图组合（PROOF.md 5.2–5.4）：抽象框架

把普覆中的间隙、行、行内次序、有向图 `D` 的弧、`ℤ²` 平移抽象成 `RowGraph`。具体的环面地图
（生成圈组 `A`、坐标 `τ`）满足这些公理（另文件证明），其中两条是从前面各节得到的事实：

* `seven`：PROOF.md (7)；
* `shortArc`、`shortArc2`：PROOF.md 5.2「短弧的作用」，对每个分界集 `R`（`IsSep`，即一条紧围线的右方）成立。

本文件的目标 `exists_rewiring_points`：PROOF.md 5.3–5.4 的结论，即改接点 `P₋, P = next P₋`、
`Q₋, Q = next Q₋` 满足 (9)、(10)、(11)，两个改接区域 `J₊ = {g | P ⇝ g ⇝ Q}`、
`J₋ = {g | P₋ ⇝ g ⇝ Q₋}` 不交，且它们的并与任何非零平移都不交。
-/

namespace GNW.Five

open GNW

universe u

/-- 普覆中间隙上的行结构与有向图。 -/
structure RowGraph : Type (u + 1) where
  /-- 间隙。 -/
  X : Type u
  /-- `ℤ²` 平移（自由作用）。 -/
  add : X → ℤ × ℤ → X
  add_zero : ∀ g, add g 0 = g
  add_add : ∀ g v w, add (add g v) w = add g (v + w)
  add_inj : ∀ g v w, add g v = add g w → v = w
  /-- 行号。 -/
  row : X → ℤ
  /-- 圈组 `A` 的总类。 -/
  Acls : ℤ × ℤ
  row_add : ∀ g w, row (add g w) = row g + det Acls w
  /-- 行内向右的下一个间隙（`z⁻ → z⁺`）。 -/
  next : Equiv.Perm X
  row_next : ∀ g, row (next g) = row g
  next_add : ∀ g w, next (add g w) = add (next g) w
  /-- 同一行的间隙由 `next` 的整数次幂相连，且行是直线（不是圈）。 -/
  same_row : ∀ g h, row g = row h → ∃ k : ℤ, (next ^ k) g = h
  next_pow_ne : ∀ g (k : ℤ), k ≠ 0 → (next ^ k) g ≠ g
  /-- 有向图 `D` 的弧（普覆中）。 -/
  arc : X → X → Prop
  arc_next : ∀ g, arc g (next g)
  arc_row : ∀ g h, arc g h → row h ≤ row g + 1 ∧ row g ≤ row h + 1
  arc_add : ∀ g h w, arc g h → arc (add g w) (add h w)
  /-- 紧围线的类 `Γ` 与横向平移 `T`。 -/
  Γ : ℤ × ℤ
  T : ℤ × ℤ
  hTΓ : det T Γ = 1
  /-- 两端圈组的圈数。 -/
  k : ℕ
  ℓ : ℕ
  hk2 : 2 ≤ k
  hℓ2 : 2 ≤ ℓ
  /-- PROOF.md (6)：`k ≤ σ`，`k + ℓ − 1 ≤ N − σ`，其中 `N = det Acls Γ`，`σ = det Acls T`。 -/
  hσk : (k : ℤ) ≤ det Acls T
  hβ : (k : ℤ) + ℓ - 1 ≤ det Acls Γ - det Acls T
  /-- `N ≥ kℓ`（`d = 1` 时 `k`、`ℓ` 互素且 `kℓ ∣ N`）。 -/
  hNkℓ : (k : ℤ) * ℓ ≤ det Acls Γ
  /-- PROOF.md (7)。 -/
  seven : ∀ g w, Relation.ReflTransGen arc g (add g w) →
    0 ≤ det w Γ ∧ (det w Γ = 0 → ∃ j : ℕ, w = (j : ℤ) • Γ)
  /-- 有类为 `Γ` 的闭途径（由 `A − B = Γ` 的改接分解得到）。 -/
  cycΓ : ∃ g, Relation.ReflTransGen arc g (add g Γ)

namespace RowGraph

variable (Rg : RowGraph)

/-- 可达（允许零步）。 -/
def Reach : Rg.X → Rg.X → Prop := Relation.ReflTransGen Rg.arc

/-- 分界集：一条紧围线的右方。对弧后继封闭，`Γ` 周期，`T` 平移后严格变小（每行都严格），
每行既有在内的也有在外的间隙。 -/
structure IsSep (R : Set Rg.X) : Prop where
  closed : ∀ g h, g ∈ R → Rg.arc g h → h ∈ R
  periodic : ∀ g, g ∈ R ↔ Rg.add g Rg.Γ ∈ R
  shiftT : ∀ g, g ∈ R → Rg.add g Rg.T ∈ R
  strictT : ∀ g, ∃ k : ℤ, (Rg.next ^ k) g ∈ R ∧ Rg.add ((Rg.next ^ k) g) (-Rg.T) ∉ R
  row_in : ∀ g, ∃ k : ℤ, (Rg.next ^ k) g ∈ R
  row_out : ∀ g, ∃ k : ℤ, (Rg.next ^ k) g ∉ R

/-- PROOF.md 5.2「短弧的作用」（对每个分界集成立；由 4.2 得到，另文件证明）。 -/
def ShortArc : Prop :=
  ∀ R : Set Rg.X, Rg.IsSep R → ∀ g h, g ∈ R → Rg.Reach g h →
    ((Rg.ℓ : ℤ) ≤ Rg.row g - Rg.row h → Rg.add h (-Rg.T) ∈ R) ∧
    (2 * ((Rg.ℓ : ℤ) - 1) ≤ Rg.row g - Rg.row h - 1 → Rg.add h (-(2 • Rg.T)) ∈ R)

/-- PROOF.md 5.3–5.4 的结论。 -/
def RewiringPoints (Pm Qm : Rg.X) : Prop :=
  let P := Rg.next Pm
  let Q := Rg.next Qm
  Rg.row Qm = Rg.row Pm + ((Rg.k : ℤ) - 1) ∧
  -- (9)
  Rg.Reach Pm Qm ∧ Rg.Reach P Q ∧ ¬ Rg.Reach P Qm ∧
  -- (10)
  (∀ h : ℤ, ¬ Rg.Reach P (Rg.add Qm (h • Rg.Γ))) ∧
  -- (11)
  (∀ h : ℤ, h ≤ -1 → ¬ Rg.Reach P (Rg.add Qm (Rg.T + h • Rg.Γ))) ∧
  -- 5.4：两个区域与任何非零平移都没有公共间隙
  (∀ w : ℤ × ℤ, w ≠ 0 → ∀ g,
    ((Rg.Reach P g ∧ Rg.Reach g Q) ∨ (Rg.Reach Pm g ∧ Rg.Reach g Qm)) →
    ¬ ((Rg.Reach P (Rg.add g w) ∧ Rg.Reach (Rg.add g w) Q) ∨
       (Rg.Reach Pm (Rg.add g w) ∧ Rg.Reach (Rg.add g w) Qm))) ∧
  -- 5.3：新紧围线（模 Γ 从 P 可达的间隙作右方）经过 x、y：P、Q 在右方，P₋、Q₋ 不在
  (∃ R : Set Rg.X, Rg.IsSep R ∧ P ∈ R ∧ Pm ∉ R ∧ Q ∈ R ∧ Qm ∉ R)

end RowGraph

/-! ## 证明（PROOF.md 5.2–5.4）

辅助概念与引理放在 `GNW.Five.Rew`：

* `RG x y`：模 `Γ` 可达；`InC g₀ x`：`x` 在含 `g₀` 的强连通类 `C₀`（模 `Γ`）里；
  `C1 g₀ y`：`y ∈ C₁ = C₀ + T`；`IsLeft g₀ y`：`y` 是所在行 `C₁` 的最左间隙（即 `d_i`）。
* `class_order`：`C₀ + v` 能到 `C₀ + v'` 则 `det v Γ ≤ det v' Γ`（类的次序，由 (7)）。
* `exists_InC_row`：`C₀` 每行都出现；`exists_left`：每行有 `d_i`；`left_mono`：(8) 中的 `d_i ⇝ d_j`。
* `isSep_of`：右段对弧后继封闭、`Γ` 周期、含 `C₀ + u + T`、不含 `C₀ + u` 时是分界集。
* `exists_row0`：5.3 第一段（第零行）；`Choice`：5.3 选出的数据；`Choice.rewiring`：(9)(10)(11) 与 5.4。
-/

/-- 二维整向量等式：逐分量展开后用 `ring`。 -/
macro "rew_vec" : tactic =>
  `(tactic| (ext <;> (try simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul, two_nsmul, Prod.fst_neg, Prod.snd_neg, Prod.fst_sub,
      Prod.snd_sub, Prod.fst_zero, Prod.snd_zero]) <;> ring))

/-- 两个间隙相等：把平移合并成一个向量后比较。 -/
macro "rew_pt" : tactic =>
  `(tactic| ((try simp only [GNW.Five.RowGraph.add_add]) <;> congr 1 <;> rew_vec))

namespace Rew

variable {Rg : RowGraph}

/-! ### 行列式与常数 -/

lemma det_zsmul_r (x y : ℤ × ℤ) (a : ℤ) : det x (a • y) = a * det x y := by
  simp only [det, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring

lemma det_zsmul_l (x y : ℤ × ℤ) (a : ℤ) : det (a • x) y = a * det x y := by
  simp only [det, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring

variable (Rg) in
lemma k_ge : (2 : ℤ) ≤ Rg.k := by exact_mod_cast Rg.hk2

variable (Rg) in
lemma l_ge : (2 : ℤ) ≤ Rg.ℓ := by exact_mod_cast Rg.hℓ2

variable (Rg) in
lemma N_pos : 0 < det Rg.Acls Rg.Γ := by
  nlinarith [Rg.hNkℓ, k_ge Rg, l_ge Rg]

variable (Rg) in
/-- `det T Γ = 1` 时 `X = det X Γ • T + det T X • Γ`。 -/
lemma decompTΓ (X : ℤ × ℤ) : X = det X Rg.Γ • Rg.T + det Rg.T X • Rg.Γ := by
  have h := Rg.hTΓ
  unfold det at h ⊢
  ext
  · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]; linear_combination (-X.1) * h
  · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]; linear_combination (-X.2) * h

lemma eq_of_det_one {w : ℤ × ℤ} (hw : det w Rg.Γ = 1) : w = Rg.T + det Rg.T w • Rg.Γ := by
  conv_lhs => rw [decompTΓ Rg w]
  rw [hw, one_smul]

lemma eq_of_det_zero {w : ℤ × ℤ} (hw : det w Rg.Γ = 0) : w = det Rg.T w • Rg.Γ := by
  conv_lhs => rw [decompTΓ Rg w]
  rw [hw, zero_smul, zero_add]

/-! ### 可达与平移 -/

lemma reach_refl (g : Rg.X) : Rg.Reach g g := Relation.ReflTransGen.refl

lemma reach_trans {a b c : Rg.X} (h1 : Rg.Reach a b) (h2 : Rg.Reach b c) : Rg.Reach a c :=
  Relation.ReflTransGen.trans h1 h2

lemma reach_arc {a b : Rg.X} (h : Rg.arc a b) : Rg.Reach a b := Relation.ReflTransGen.single h

lemma reach_next (g : Rg.X) : Rg.Reach g (Rg.next g) := reach_arc (Rg.arc_next g)

lemma reach_congr {a b a' b' : Rg.X} (h : Rg.Reach a b) (ha : a = a') (hb : b = b') :
    Rg.Reach a' b' := by
  subst ha; subst hb; exact h

lemma reach_shift {a b : Rg.X} (h : Rg.Reach a b) (v : ℤ × ℤ) :
    Rg.Reach (Rg.add a v) (Rg.add b v) := by
  unfold RowGraph.Reach at h ⊢
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih => exact Relation.ReflTransGen.tail ih (Rg.arc_add _ _ _ hbc)

lemma shift_cancel (g : Rg.X) (v : ℤ × ℤ) : Rg.add (Rg.add g v) (-v) = g := by
  rw [Rg.add_add, add_neg_cancel, Rg.add_zero]

lemma shift_cancel' (g : Rg.X) (v : ℤ × ℤ) : Rg.add (Rg.add g (-v)) v = g := by
  rw [Rg.add_add, neg_add_cancel, Rg.add_zero]

lemma shift_comm (g : Rg.X) (v w : ℤ × ℤ) :
    Rg.add (Rg.add g v) w = Rg.add (Rg.add g w) v := by
  rw [Rg.add_add, Rg.add_add, add_comm]

lemma reach_mem {R : Set Rg.X} (hcl : ∀ g h, g ∈ R → Rg.arc g h → h ∈ R) {g h : Rg.X}
    (hr : Rg.Reach g h) (hg : g ∈ R) : h ∈ R := by
  unfold RowGraph.Reach at hr
  induction hr with
  | refl => exact hg
  | tail _ hbc ih => exact hcl _ _ ih hbc

/-- 闭途径可以重复。 -/
lemma reach_iter {g : Rg.X} {v : ℤ × ℤ} (h : Rg.Reach g (Rg.add g v)) (n : ℕ) :
    Rg.Reach g (Rg.add g ((n : ℤ) • v)) := by
  induction n with
  | zero => simpa [Rg.add_zero] using reach_refl g
  | succ n ih =>
    have h2 := reach_shift ih v
    rw [Rg.add_add] at h2
    have e : ((n + 1 : ℕ) : ℤ) • v = (n : ℤ) • v + v := by push_cast; rw [add_smul, one_smul]
    rw [e]
    exact reach_trans h h2

/-- 弧不跳行：途径经过中间每一行。 -/
lemma reach_cross {x y : Rg.X} (h : Rg.Reach x y) :
    ∀ r : ℤ, Rg.row x ≤ r → r ≤ Rg.row y → ∃ z, Rg.Reach x z ∧ Rg.Reach z y ∧ Rg.row z = r := by
  unfold RowGraph.Reach at h
  induction h with
  | refl => intro r h1 h2; exact ⟨x, reach_refl x, reach_refl x, le_antisymm h1 h2⟩
  | @tail b c hxb hbc ih =>
    intro r h1 h2
    by_cases hr : r ≤ Rg.row b
    · obtain ⟨z, hxz, hzb, hz⟩ := ih r h1 hr
      exact ⟨z, hxz, reach_trans hzb (reach_arc hbc), hz⟩
    · have := (Rg.arc_row b c hbc).1
      exact ⟨c, Relation.ReflTransGen.tail hxb hbc, reach_refl c, by omega⟩

/-! ### 行内次序 -/

lemma reach_pow (g : Rg.X) (n : ℕ) : Rg.Reach g ((Rg.next ^ n) g) := by
  induction n with
  | zero => simpa using reach_refl g
  | succ n ih =>
    rw [pow_succ', Equiv.Perm.mul_apply]
    exact reach_trans ih (reach_next _)

lemma reach_of_pow {z y : Rg.X} {n : ℕ} (h : (Rg.next ^ n) z = y) : Rg.Reach z y := by
  subst h; exact reach_pow z n

lemma row_pow (n : ℕ) (g : Rg.X) : Rg.row ((Rg.next ^ n) g) = Rg.row g := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', Equiv.Perm.mul_apply, Rg.row_next, ih]

lemma pow_shift (n : ℕ) (g : Rg.X) (v : ℤ × ℤ) :
    (Rg.next ^ n) (Rg.add g v) = Rg.add ((Rg.next ^ n) g) v := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', Equiv.Perm.mul_apply, ih, Equiv.Perm.mul_apply, Rg.next_add]

lemma row_zpow (j : ℤ) (g : Rg.X) : Rg.row ((Rg.next ^ j) g) = Rg.row g := by
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg j
  · rw [zpow_natCast, row_pow]
  · have h := row_pow n ((Rg.next ^ (-(n : ℤ))) g)
    rw [← zpow_natCast, ← Equiv.Perm.mul_apply, ← zpow_add, add_neg_cancel, zpow_zero,
      Equiv.Perm.one_apply] at h
    exact h.symm

/-- 同一行的两个间隙：`z` 不晚于 `y`，或 `y` 严格早于 `z`。 -/
lemma row_cases {z y : Rg.X} (h : Rg.row z = Rg.row y) :
    (∃ n : ℕ, (Rg.next ^ n) z = y) ∨ (∃ n : ℕ, (Rg.next ^ n) (Rg.next y) = z) := by
  obtain ⟨j, hj⟩ := Rg.same_row z y h
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg j
  · left; exact ⟨n, by rwa [zpow_natCast] at hj⟩
  · have hz : (Rg.next ^ n) y = z := by
      rw [← hj, ← zpow_natCast, ← Equiv.Perm.mul_apply, ← zpow_add, add_neg_cancel, zpow_zero,
        Equiv.Perm.one_apply]
    rcases n with _ | n
    · left; exact ⟨0, by simpa using hz.symm⟩
    · right; refine ⟨n, ?_⟩
      rw [← Equiv.Perm.mul_apply, ← pow_succ]; exact hz

/-! ### 模 `Γ` 可达与强连通类 `C₀` -/

/-- 模 `Γ` 可达。 -/
def RG (x y : Rg.X) : Prop := ∃ a : ℤ, Rg.Reach x (Rg.add y (a • Rg.Γ))

/-- `x` 在含 `g₀` 的强连通类 `C₀`（模 `Γ`）里。 -/
def InC (g₀ x : Rg.X) : Prop := RG x g₀ ∧ RG g₀ x

/-- `y ∈ C₁ = C₀ + T`。 -/
def C1 (g₀ y : Rg.X) : Prop := InC g₀ (Rg.add y (-Rg.T))

/-- `y` 是所在行 `C₁` 的最左间隙（PROOF.md 的 `d_i`）。 -/
def IsLeft (g₀ y : Rg.X) : Prop :=
  C1 g₀ y ∧ ∀ z, C1 g₀ z → Rg.row z = Rg.row y → ∃ n : ℕ, (Rg.next ^ n) y = z

lemma RG_refl (x : Rg.X) : RG x x := ⟨0, by rw [zero_smul, Rg.add_zero]; exact reach_refl x⟩

lemma RG_of_reach {x y : Rg.X} (h : Rg.Reach x y) : RG x y :=
  ⟨0, by rw [zero_smul, Rg.add_zero]; exact h⟩

lemma RG_trans {x y z : Rg.X} (h1 : RG x y) (h2 : RG y z) : RG x z := by
  obtain ⟨a, ha⟩ := h1
  obtain ⟨b, hb⟩ := h2
  refine ⟨b + a, ?_⟩
  have h := reach_shift hb (a • Rg.Γ)
  rw [Rg.add_add, ← add_smul] at h
  exact reach_trans ha h

lemma RG_shift {x y : Rg.X} (h : RG x y) (v : ℤ × ℤ) : RG (Rg.add x v) (Rg.add y v) := by
  obtain ⟨a, ha⟩ := h
  exact ⟨a, by rw [shift_comm]; exact reach_shift ha v⟩

lemma RG_addΓ_right {x y : Rg.X} (a : ℤ) : RG x (Rg.add y (a • Rg.Γ)) ↔ RG x y := by
  constructor
  · rintro ⟨b, hb⟩
    exact ⟨a + b, by rwa [Rg.add_add, ← add_smul] at hb⟩
  · rintro ⟨b, hb⟩
    refine ⟨b - a, ?_⟩
    rw [Rg.add_add, ← add_smul, show a + (b - a) = b by ring]; exact hb

lemma RG_addΓ_left {x y : Rg.X} (a : ℤ) : RG (Rg.add x (a • Rg.Γ)) y ↔ RG x y := by
  constructor
  · intro h
    have h2 := RG_shift h (-(a • Rg.Γ))
    rw [shift_cancel, ← neg_smul, RG_addΓ_right] at h2
    exact h2
  · intro h
    have h2 := RG_shift h (a • Rg.Γ)
    rwa [RG_addΓ_right] at h2

lemma InC_of {g₀ u u' x : Rg.X} (hu : InC g₀ u) (hu' : InC g₀ u') (h1 : RG u x) (h2 : RG x u') :
    InC g₀ x :=
  ⟨RG_trans h2 hu'.1, RG_trans hu.2 h1⟩

lemma InC_addΓ {g₀ x : Rg.X} (a : ℤ) : InC g₀ (Rg.add x (a • Rg.Γ)) ↔ InC g₀ x := by
  unfold InC; rw [RG_addΓ_left, RG_addΓ_right]

lemma C1_shiftT {g₀ x : Rg.X} : C1 g₀ (Rg.add x Rg.T) ↔ InC g₀ x := by
  unfold C1; rw [shift_cancel]

lemma C1_addΓ {g₀ y : Rg.X} {a : ℤ} : C1 g₀ (Rg.add y (a • Rg.Γ)) ↔ C1 g₀ y := by
  unfold C1; rw [shift_comm, InC_addΓ]

section Cycle

variable {g₀ : Rg.X} (hg₀ : Rg.Reach g₀ (Rg.add g₀ Rg.Γ))
include hg₀

/-- 类内两个间隙：模 `Γ` 后可以互达，且 `Γ` 的倍数可任意大。 -/
lemma InC_large {x y : Rg.X} (hx : InC g₀ x) (hy : InC g₀ y) :
    ∃ t₀ : ℤ, ∀ t, t₀ ≤ t → Rg.Reach x (Rg.add y (t • Rg.Γ)) := by
  obtain ⟨a, ha⟩ := hx.1
  obtain ⟨b, hb⟩ := hy.2
  refine ⟨a + b, fun t ht => ?_⟩
  obtain ⟨n, hn⟩ : ∃ n : ℕ, (n : ℤ) = t - a - b :=
    ⟨(t - a - b).toNat, Int.toNat_of_nonneg (by omega)⟩
  have h1 := reach_shift (reach_iter hg₀ n) (a • Rg.Γ)
  have h2 := reach_shift hb ((n : ℤ) • Rg.Γ + a • Rg.Γ)
  rw [Rg.add_add] at h1 h2
  refine reach_trans ha (reach_trans h1 ?_)
  have e : t • Rg.Γ = b • Rg.Γ + ((n : ℤ) • Rg.Γ + a • Rg.Γ) := by
    rw [← add_smul, ← add_smul, hn]; congr 1; ring
  rw [e]; exact h2

/-- 类的次序：`C₀ + v` 能到 `C₀ + v'` 则 `det v Γ ≤ det v' Γ`（由 (7)）。 -/
lemma class_order {c c' : Rg.X} (hc : InC g₀ c) (hc' : InC g₀ c') {v v' : ℤ × ℤ}
    (h : Rg.Reach (Rg.add c v) (Rg.add c' v')) : det v Rg.Γ ≤ det v' Rg.Γ := by
  obtain ⟨t₀, ht⟩ := InC_large hg₀ hc' hc
  have h1 := reach_trans h (reach_shift (ht t₀ le_rfl) v')
  have e : Rg.add (Rg.add c (t₀ • Rg.Γ)) v' = Rg.add (Rg.add c v) (t₀ • Rg.Γ + v' - v) := by
    rew_pt
  rw [e] at h1
  have h2 := (Rg.seven _ _ h1).1
  simp only [sub_eq_add_neg, GNW.det_add_left, GNW.det_neg_left, det_zsmul_l, GNW.det_self,
    mul_zero, zero_add] at h2
  linarith

lemma C1_not_reach {z x : Rg.X} (hz : C1 g₀ z) (hx : InC g₀ x) : ¬ Rg.Reach z x := by
  intro h
  have h' : Rg.Reach (Rg.add (Rg.add z (-Rg.T)) Rg.T) (Rg.add x 0) := by
    rw [shift_cancel', Rg.add_zero]; exact h
  have := class_order hg₀ hz hx h'
  rw [Rg.hTΓ, GNW.det_zero_left] at this
  omega

/-- `C₀` 每行都出现。 -/
lemma exists_InC_row (r : ℤ) : ∃ x, InC g₀ x ∧ Rg.row x = r := by
  have hN := N_pos Rg
  obtain ⟨z, hz1, hz2, hz⟩ := reach_cross hg₀ (Rg.row g₀ + (r - Rg.row g₀) % det Rg.Acls Rg.Γ)
    (by have := Int.emod_nonneg (r - Rg.row g₀) hN.ne'; linarith)
    (by have := Int.emod_lt_of_pos (r - Rg.row g₀) hN; rw [Rg.row_add]; linarith)
  refine ⟨Rg.add z (((r - Rg.row g₀) / det Rg.Acls Rg.Γ) • Rg.Γ), ?_, ?_⟩
  · rw [InC_addΓ]
    exact ⟨⟨1, by rw [one_smul]; exact hz2⟩, RG_of_reach hz1⟩
  · rw [Rg.row_add, det_zsmul_r, hz]
    have := Int.emod_add_ediv_mul (r - Rg.row g₀) (det Rg.Acls Rg.Γ)
    linarith

/-- 每行有 `C₁` 的最左间隙 `d_i`。 -/
lemma exists_left (r : ℤ) : ∃ y, IsLeft g₀ y ∧ Rg.row y = r := by
  obtain ⟨x₀, hx₀, hr₀⟩ := exists_InC_row hg₀ r
  obtain ⟨x₁, hx₁, hr₁⟩ := exists_InC_row hg₀ (r - det Rg.Acls Rg.T)
  obtain ⟨j₁, hj₁⟩ := Rg.same_row x₀ (Rg.add x₁ Rg.T) (by rw [Rg.row_add, hr₀, hr₁]; ring)
  have hbdd : ∃ b : ℤ, ∀ j : ℤ, C1 g₀ ((Rg.next ^ j) x₀) → b ≤ j := by
    refine ⟨0, fun j hj => ?_⟩
    by_contra hneg
    obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (show (0 : ℤ) ≤ -j by omega)
    apply C1_not_reach hg₀ hj hx₀
    refine reach_of_pow (n := n) ?_
    rw [← zpow_natCast, ← hn, ← Equiv.Perm.mul_apply, ← zpow_add, neg_add_cancel, zpow_zero,
      Equiv.Perm.one_apply]
  obtain ⟨lb, hlb, hmin⟩ := Int.exists_least_of_bdd hbdd
    ⟨j₁, show C1 g₀ ((Rg.next ^ j₁) x₀) by rw [hj₁, C1_shiftT]; exact hx₁⟩
  refine ⟨(Rg.next ^ lb) x₀, ⟨hlb, fun z hz hzr => ?_⟩, ?_⟩
  · rw [row_zpow] at hzr
    obtain ⟨j, hj⟩ := Rg.same_row x₀ z hzr.symm
    have hle := hmin j (show C1 g₀ ((Rg.next ^ j) x₀) by rw [hj]; exact hz)
    obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (show (0 : ℤ) ≤ j - lb by omega)
    refine ⟨n, ?_⟩
    rw [← zpow_natCast, ← hn, ← Equiv.Perm.mul_apply, ← zpow_add, sub_add_cancel, hj]
  · rw [row_zpow, hr₀]

end Cycle

lemma IsLeft.reach {g₀ y z : Rg.X} (hy : IsLeft g₀ y) (hz : C1 g₀ z) (hr : Rg.row z = Rg.row y) :
    Rg.Reach y z := by
  obtain ⟨n, hn⟩ := hy.2 z hz hr; exact reach_of_pow hn

lemma IsLeft.addΓ {g₀ y : Rg.X} (hy : IsLeft g₀ y) (a : ℤ) : IsLeft g₀ (Rg.add y (a • Rg.Γ)) := by
  refine ⟨C1_addΓ.2 hy.1, fun z hz hzr => ?_⟩
  have hz' : C1 g₀ (Rg.add z ((-a) • Rg.Γ)) := C1_addΓ.2 hz
  obtain ⟨n, hn⟩ := hy.2 _ hz' (by rw [Rg.row_add, hzr, Rg.row_add, det_zsmul_r, det_zsmul_r]; ring)
  refine ⟨n, ?_⟩
  rw [pow_shift, hn, Rg.add_add, ← add_smul, neg_add_cancel, zero_smul, Rg.add_zero]

/-- (8) 的一步：`d_i ⇝ d_{i+1}`。 -/
lemma left_step {g₀ : Rg.X} (hg₀ : Rg.Reach g₀ (Rg.add g₀ Rg.Γ)) {y y' : Rg.X}
    (hy : IsLeft g₀ y) (hy' : IsLeft g₀ y') (hr : Rg.row y' = Rg.row y + 1) : Rg.Reach y y' := by
  have hN := N_pos Rg
  obtain ⟨t₀, ht⟩ := InC_large hg₀ hy'.1 hy'.1
  obtain ⟨t, ht1, htt⟩ : ∃ t : ℤ, 1 ≤ t ∧ t₀ ≤ t := ⟨max t₀ 1, le_max_right _ _, le_max_left _ _⟩
  have e0 : -Rg.T + (t • Rg.Γ + (Rg.T + (-t) • Rg.Γ)) = 0 := by rew_vec
  have h1 : Rg.Reach (Rg.add y' ((-t) • Rg.Γ)) y' := by
    refine reach_congr (reach_shift (ht t htt) (Rg.T + (-t) • Rg.Γ)) ?_ ?_
    · rew_pt
    · rw [Rg.add_add, Rg.add_add, e0, Rg.add_zero]
  obtain ⟨z, hz1, hz2, hz⟩ := reach_cross h1 (Rg.row y)
    (by rw [Rg.row_add, det_zsmul_r]; nlinarith [mul_le_mul_of_nonneg_right ht1 hN.le])
    (by omega)
  have hzC : C1 g₀ z := by
    refine InC_of hy'.1 hy'.1 ((RG_addΓ_left (-t)).1 ?_) (RG_of_reach (reach_shift hz2 (-Rg.T)))
    rw [shift_comm]
    exact RG_of_reach (reach_shift hz1 (-Rg.T))
  exact reach_trans (hy.reach hzC hz) hz2

lemma left_mono_nat {g₀ : Rg.X} (hg₀ : Rg.Reach g₀ (Rg.add g₀ Rg.Γ)) (n : ℕ) :
    ∀ {y y' : Rg.X}, IsLeft g₀ y → IsLeft g₀ y' → Rg.row y' = Rg.row y + n → Rg.Reach y y' := by
  induction n with
  | zero => intro y y' hy hy' hr; exact hy.reach hy'.1 (by simpa using hr)
  | succ n ih =>
    intro y y' hy hy' hr
    obtain ⟨y'', hy'', hr''⟩ := exists_left hg₀ (Rg.row y + n)
    exact reach_trans (ih hy hy'' hr'') (left_step hg₀ hy'' hy' (by rw [hr, hr'']; push_cast; ring))

/-- (8)：`d_i ⇝ d_j`（`i ≤ j`）。 -/
lemma left_mono {g₀ : Rg.X} (hg₀ : Rg.Reach g₀ (Rg.add g₀ Rg.Γ)) {y y' : Rg.X}
    (hy : IsLeft g₀ y) (hy' : IsLeft g₀ y') (h : Rg.row y ≤ Rg.row y') : Rg.Reach y y' := by
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ Rg.row y' - Rg.row y by omega)
  exact left_mono_nat hg₀ n hy hy' (by omega)

/-- PROOF.md 5.3 第一段：有一行 `i₀`，`C₀` 在该行的间隙平移 `T` 后都到不了 `d_{i₀+m}`。 -/
lemma exists_row0 {g₀ : Rg.X} (hg₀ : Rg.Reach g₀ (Rg.add g₀ Rg.Γ)) :
    ∃ i₀ : ℤ, ∀ x, InC g₀ x → Rg.row x = i₀ → ∀ y, IsLeft g₀ y →
      Rg.row y = i₀ + ((Rg.k : ℤ) - 1) → ¬ Rg.Reach (Rg.add x Rg.T) y := by
  by_contra hcon
  push Not at hcon
  have hN := N_pos Rg
  have hα : 1 ≤ det Rg.Acls Rg.T - ((Rg.k : ℤ) - 1) := by linarith [Rg.hσk]
  have step : ∀ y y', IsLeft g₀ y → IsLeft g₀ y' →
      Rg.row y' = Rg.row y + (det Rg.Acls Rg.T - ((Rg.k : ℤ) - 1)) → Rg.Reach y' y := by
    intro y y' hy hy' hr
    obtain ⟨x, hx, hxr, y₁, hy₁, hy₁r, hreach⟩ := hcon (Rg.row y - ((Rg.k : ℤ) - 1))
    have h1 : Rg.Reach y₁ y := left_mono hg₀ hy₁ hy (by rw [hy₁r]; linarith)
    have h2 : Rg.Reach y' (Rg.add x Rg.T) :=
      hy'.reach (C1_shiftT.2 hx) (by rw [Rg.row_add, hxr, hr]; ring)
    exact reach_trans h2 (reach_trans hreach h1)
  have iter : ∀ n : ℕ, ∀ y y', IsLeft g₀ y → IsLeft g₀ y' →
      Rg.row y' = Rg.row y + n * (det Rg.Acls Rg.T - ((Rg.k : ℤ) - 1)) → Rg.Reach y' y := by
    intro n
    induction n with
    | zero => intro y y' hy hy' hr; exact left_mono hg₀ hy' hy (by simp at hr; omega)
    | succ n ih =>
      intro y y' hy hy' hr
      obtain ⟨y'', hy'', hr''⟩ :=
        exists_left hg₀ (Rg.row y + n * (det Rg.Acls Rg.T - ((Rg.k : ℤ) - 1)))
      exact reach_trans (step y'' y' hy'' hy' (by rw [hr, hr'']; push_cast; ring))
        (ih y y'' hy hy'' hr'')
  obtain ⟨y, hy, -⟩ := exists_left hg₀ 0
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le hN.le
  obtain ⟨y'', hy'', hr''⟩ :=
    exists_left hg₀ (Rg.row y + n * (det Rg.Acls Rg.T - ((Rg.k : ℤ) - 1)))
  have h1 : Rg.Reach (Rg.add y Rg.Γ) y'' := by
    have := left_mono hg₀ (hy.addΓ 1) hy'' (by
      rw [Rg.row_add, hr'', det_zsmul_r, ← hn]
      nlinarith [mul_le_mul_of_nonneg_left hα hN.le])
    rwa [one_smul] at this
  have h2 := reach_trans h1 (iter n y y'' hy hy'' hr'')
  have h3 : Rg.Reach (Rg.add y Rg.Γ) (Rg.add (Rg.add y Rg.Γ) (-Rg.Γ)) := by
    rw [shift_cancel]; exact h2
  obtain ⟨j, hj⟩ := (Rg.seven _ _ h3).2 (by rw [GNW.det_neg_left, GNW.det_self, neg_zero])
  have := congrArg (det Rg.T) hj
  rw [GNW.det_neg_right, det_zsmul_r, Rg.hTΓ] at this
  omega

lemma not_C1_of_left_next {g₀ Qm : Rg.X} (hQ : IsLeft g₀ (Rg.next Qm)) : ¬ C1 g₀ Qm := by
  intro h
  obtain ⟨n, hn⟩ := hQ.2 Qm h (Rg.row_next Qm).symm
  apply Rg.next_pow_ne Qm ((n + 1 : ℕ) : ℤ) (by omega)
  rw [zpow_natCast, pow_succ, Equiv.Perm.mul_apply, hn]

/-- `C₀` 的间隙能到 `m` 行之上 `C₁` 最左间隙的前一个间隙。 -/
lemma reach_Qm {g₀ : Rg.X} (hg₀ : Rg.Reach g₀ (Rg.add g₀ Rg.Γ)) {c Qm : Rg.X} (hc : InC g₀ c)
    (hQ : IsLeft g₀ (Rg.next Qm)) (hr : Rg.row Qm = Rg.row c + ((Rg.k : ℤ) - 1)) :
    Rg.Reach c Qm := by
  have hN := N_pos Rg
  have hk := k_ge Rg
  obtain ⟨t₀, ht⟩ := InC_large hg₀ hc hc
  obtain ⟨t, ht1, htt⟩ : ∃ t : ℤ, 1 ≤ t ∧ t₀ ≤ t := ⟨max t₀ 1, le_max_right _ _, le_max_left _ _⟩
  have hNk : (Rg.k : ℤ) - 1 < det Rg.Acls Rg.Γ := by nlinarith [Rg.hNkℓ, l_ge Rg]
  obtain ⟨z, hz1, hz2, hz⟩ := reach_cross (ht t htt) (Rg.row Qm) (by omega)
    (by rw [Rg.row_add, det_zsmul_r]; nlinarith [mul_le_mul_of_nonneg_right ht1 hN.le])
  have hzC : InC g₀ z := InC_of hc hc (RG_of_reach hz1) ⟨t, hz2⟩
  rcases row_cases hz with ⟨n, hn⟩ | ⟨n, hn⟩
  · exact reach_trans hz1 (reach_of_pow hn)
  · exact absurd (reach_of_pow hn) (C1_not_reach hg₀ hQ.1 hzC)

/-! ### 分界集 -/

/-- `C₀ + u` 模 `Γ` 到不了的间隙。 -/
def SepOf (g₀ : Rg.X) (u : ℤ × ℤ) : Set Rg.X := {g | ∀ x, InC g₀ x → ¬ Rg.Reach g (Rg.add x u)}

lemma mem_SepOf {g₀ g : Rg.X} {u : ℤ × ℤ} :
    g ∈ SepOf g₀ u ↔ ∀ x, InC g₀ x → ¬ Rg.Reach g (Rg.add x u) := Iff.rfl

/-- PROOF.md 5.2：右段对弧后继封闭、`Γ` 周期、含 `C₀ + u + T`、不含 `C₀ + u`，则是一条紧围线的右方。 -/
lemma isSep_of {g₀ : Rg.X} (hg₀ : Rg.Reach g₀ (Rg.add g₀ Rg.Γ)) {R : Set Rg.X} (u : ℤ × ℤ)
    (hcl : ∀ g h, g ∈ R → Rg.arc g h → h ∈ R) (hper : ∀ g, g ∈ R ↔ Rg.add g Rg.Γ ∈ R)
    (hin : ∀ x, InC g₀ x → Rg.add x (u + Rg.T) ∈ R)
    (hout : ∀ x, InC g₀ x → Rg.add x u ∉ R) : Rg.IsSep R where
  closed := hcl
  periodic := hper
  shiftT := by
    intro g hg
    obtain ⟨x, hx, hxr⟩ := exists_InC_row hg₀ (Rg.row g - det Rg.Acls u)
    rcases row_cases (z := g) (y := Rg.add x u) (by rw [Rg.row_add, hxr]; ring) with
      ⟨n, hn⟩ | ⟨n, hn⟩
    · exact absurd (reach_mem hcl (reach_of_pow hn) hg) (hout x hx)
    · have h1 := reach_shift (reach_trans (reach_next _) (reach_of_pow hn)) Rg.T
      rw [Rg.add_add] at h1
      exact reach_mem hcl h1 (hin x hx)
  strictT := by
    intro g
    obtain ⟨x, hx, hxr⟩ := exists_InC_row hg₀ (Rg.row g - det Rg.Acls (u + Rg.T))
    obtain ⟨j, hj⟩ := Rg.same_row g (Rg.add x (u + Rg.T)) (by rw [Rg.row_add, hxr]; ring)
    refine ⟨j, ?_, ?_⟩
    · rw [hj]; exact hin x hx
    · rw [hj, Rg.add_add, add_neg_cancel_right]; exact hout x hx
  row_in := by
    intro g
    obtain ⟨x, hx, hxr⟩ := exists_InC_row hg₀ (Rg.row g - det Rg.Acls (u + Rg.T))
    obtain ⟨j, hj⟩ := Rg.same_row g (Rg.add x (u + Rg.T)) (by rw [Rg.row_add, hxr]; ring)
    exact ⟨j, by rw [hj]; exact hin x hx⟩
  row_out := by
    intro g
    obtain ⟨x, hx, hxr⟩ := exists_InC_row hg₀ (Rg.row g - det Rg.Acls u)
    obtain ⟨j, hj⟩ := Rg.same_row g (Rg.add x u) (by rw [Rg.row_add, hxr]; ring)
    exact ⟨j, by rw [hj]; exact hout x hx⟩

lemma isSep_SepOf {g₀ : Rg.X} (hg₀ : Rg.Reach g₀ (Rg.add g₀ Rg.Γ)) (u : ℤ × ℤ) :
    Rg.IsSep (SepOf g₀ u) := by
  refine isSep_of hg₀ u ?_ ?_ ?_ ?_
  · intro g h hg hgh
    rw [mem_SepOf] at hg ⊢
    intro x hx hr
    exact hg x hx (reach_trans (reach_arc hgh) hr)
  · intro g
    simp only [mem_SepOf]
    constructor
    · intro hg x hx hr
      apply hg (Rg.add x ((-1 : ℤ) • Rg.Γ)) ((InC_addΓ _).2 hx)
      have := reach_shift hr (-Rg.Γ)
      rw [shift_cancel] at this
      rw [shift_comm, neg_one_smul]; exact this
    · intro hg x hx hr
      apply hg (Rg.add x ((1 : ℤ) • Rg.Γ)) ((InC_addΓ _).2 hx)
      have := reach_shift hr Rg.Γ
      rw [shift_comm, one_smul]; exact this
  · intro x hx
    rw [mem_SepOf]
    intro x' hx' hr
    have := class_order hg₀ hx hx' hr
    rw [GNW.det_add_left, Rg.hTΓ] at this
    omega
  · intro x hx h
    rw [mem_SepOf] at h
    exact h x hx (reach_refl _)

/-! ### 5.3 选出的数据 -/

/-- PROOF.md 5.3 选出的数据：`c` 是第零行 `C₀` 的一个间隙，`P = next Pm`，`Q = next Qm = d_m`。 -/
structure Choice (Rg : RowGraph) where
  g₀ : Rg.X
  hg₀ : Rg.Reach g₀ (Rg.add g₀ Rg.Γ)
  c : Rg.X
  Pm : Rg.X
  Qm : Rg.X
  hc : InC g₀ c
  hcPm : Rg.Reach c Pm
  hPmrow : Rg.row Pm = Rg.row c
  hQ : IsLeft g₀ (Rg.next Qm)
  hQrow : Rg.row Qm = Rg.row c + ((Rg.k : ℤ) - 1)
  hPmQm : Rg.Reach Pm Qm
  hPQ : Rg.Reach (Rg.next Pm) (Rg.next Qm)
  hPQm : ¬ Rg.Reach (Rg.next Pm) Qm
  hrow0 : ∀ x, InC g₀ x → Rg.row x = Rg.row c → ∀ y, IsLeft g₀ y →
    Rg.row y = Rg.row c + ((Rg.k : ℤ) - 1) → ¬ Rg.Reach (Rg.add x Rg.T) y

namespace Choice

variable (D : Choice Rg)

lemma reach_cP : Rg.Reach D.c (Rg.next D.Pm) := reach_trans D.hcPm (reach_next _)

lemma reach_cQm : Rg.Reach D.c D.Qm := reach_trans D.hcPm D.hPmQm

lemma row_P : Rg.row (Rg.next D.Pm) = Rg.row D.c := by rw [Rg.row_next, D.hPmrow]

/-- `C₁` 模 `Γ` 到不了 `Q₋`（`Q₋` 严格在 `C₁` 之前）。 -/
lemma C1_not_reach_Qm {x : Rg.X} (hx : C1 D.g₀ x) (a : ℤ) :
    ¬ Rg.Reach x (Rg.add D.Qm (a • Rg.Γ)) := by
  intro h
  apply not_C1_of_left_next D.hQ
  refine InC_of hx D.hQ.1 ⟨a, ?_⟩ (RG_of_reach (reach_shift (reach_next D.Qm) (-Rg.T)))
  rw [shift_comm]; exact reach_shift h (-Rg.T)

/-- (10) 中 `h > 0` 的情形。 -/
lemma ten_pos {h : ℤ} (hh : 0 < h) : ¬ Rg.Reach (Rg.next D.Pm) (Rg.add D.Qm (h • Rg.Γ)) := by
  intro hr
  have hN := N_pos Rg
  have hk := k_ge Rg
  have hhN : 0 < h * det Rg.Acls Rg.Γ := mul_pos hh hN
  obtain ⟨z, hz1, hz2, hz⟩ := reach_cross hr (Rg.row D.Qm) (by rw [D.row_P, D.hQrow]; linarith)
    (by rw [Rg.row_add, det_zsmul_r]; linarith)
  rcases row_cases hz with ⟨n, hn⟩ | ⟨n, hn⟩
  · exact D.hPQm (reach_trans hz1 (reach_of_pow hn))
  · exact D.C1_not_reach_Qm D.hQ.1 h (reach_trans (reach_of_pow hn) hz2)

/-- `P` 模 `Γ` 到不了 `C₀`（`P` 在 `S₀` 右方）。 -/
lemma P_not_C0 {x : Rg.X} (hx : InC D.g₀ x) : ¬ Rg.Reach (Rg.next D.Pm) x := by
  intro hr
  obtain ⟨t₀, ht⟩ := InC_large D.hg₀ hx D.hc
  obtain ⟨t, ht1, htt⟩ : ∃ t : ℤ, 1 ≤ t ∧ t₀ ≤ t := ⟨max t₀ 1, le_max_right _ _, le_max_left _ _⟩
  exact D.ten_pos (h := t) (by omega)
    (reach_trans hr (reach_trans (ht t htt) (reach_shift D.reach_cQm _)))

/-- 模 `Γ` 后从 `P` 可达的全体间隙（过 `x`、`y` 的新围线的右方）是分界集。 -/
lemma isSep_PR : Rg.IsSep {g | RG (Rg.next D.Pm) g} := by
  refine isSep_of D.hg₀ 0 ?_ ?_ ?_ ?_
  · intro g h hg hgh
    exact RG_trans hg (RG_of_reach (reach_arc hgh))
  · intro g
    show RG _ g ↔ RG _ (Rg.add g Rg.Γ)
    have := RG_addΓ_right (x := Rg.next D.Pm) (y := g) 1
    rw [one_smul] at this
    exact this.symm
  · intro x hx
    show RG _ _
    rw [zero_add]
    obtain ⟨t₀, ht⟩ := InC_large D.hg₀ D.hQ.1 hx
    refine RG_trans (RG_of_reach D.hPQ) ⟨t₀, ?_⟩
    have := reach_shift (ht t₀ le_rfl) Rg.T
    rwa [shift_cancel', shift_comm] at this
  · intro x hx hmem
    obtain ⟨a, ha⟩ := (show RG _ _ from hmem)
    exact D.P_not_C0 ((InC_addΓ a).2 (by rwa [Rg.add_zero])) ha

/-- (10)。 -/
lemma ten (hS : Rg.ShortArc) (h : ℤ) : ¬ Rg.Reach (Rg.next D.Pm) (Rg.add D.Qm (h • Rg.Γ)) := by
  rcases lt_trichotomy h 0 with hh | rfl | hh
  · intro hr
    have hN := N_pos Rg
    have hP : Rg.next D.Pm ∈ SepOf D.g₀ 0 := by
      rw [mem_SepOf]; intro x hx; rw [Rg.add_zero]; exact D.P_not_C0 hx
    have hrow : (Rg.ℓ : ℤ) ≤ Rg.row (Rg.next D.Pm) - Rg.row (Rg.add D.Qm (h • Rg.Γ)) := by
      rw [D.row_P, Rg.row_add, D.hQrow, det_zsmul_r]
      nlinarith [Rg.hβ, Rg.hσk, mul_le_mul_of_nonneg_right (show (1 : ℤ) ≤ -h by omega) hN.le]
    have hmem := (hS _ (isSep_SepOf D.hg₀ 0) _ _ hP hr).1 hrow
    rw [mem_SepOf] at hmem
    refine hmem (Rg.add (Rg.add (Rg.next D.Qm) (-Rg.T)) (h • Rg.Γ)) ((InC_addΓ h).2 D.hQ.1) ?_
    refine reach_congr (reach_shift (reach_next D.Qm) (h • Rg.Γ + -Rg.T)) ?_ ?_ <;> rew_pt
  · rw [zero_smul, Rg.add_zero]; exact D.hPQm
  · exact D.ten_pos hh

/-- (11)。 -/
lemma eleven (hS : Rg.ShortArc) (h : ℤ) (hh : h ≤ -1) :
    ¬ Rg.Reach (Rg.next D.Pm) (Rg.add D.Qm (Rg.T + h • Rg.Γ)) := by
  intro hr
  have hN := N_pos Rg
  have hrow : (Rg.ℓ : ℤ) ≤ Rg.row (Rg.next D.Pm) - Rg.row (Rg.add D.Qm (Rg.T + h • Rg.Γ)) := by
    rw [D.row_P, Rg.row_add, D.hQrow, GNW.det_add_right, det_zsmul_r]
    nlinarith [Rg.hβ, mul_le_mul_of_nonneg_right (show (1 : ℤ) ≤ -h by omega) hN.le]
  have hmem := (hS _ D.isSep_PR _ _ (RG_refl _) hr).1 hrow
  obtain ⟨a, ha⟩ := (show RG _ _ from hmem)
  apply D.ten hS (h + a)
  refine reach_congr ha rfl ?_
  rew_pt

/-! ### 5.4 -/

/-- `J₊ ∪ J₋`。 -/
def J (g : Rg.X) : Prop :=
  (Rg.Reach (Rg.next D.Pm) g ∧ Rg.Reach g (Rg.next D.Qm)) ∨ (Rg.Reach D.Pm g ∧ Rg.Reach g D.Qm)

lemma det_le_one {s e : Rg.X} {w : ℤ × ℤ} (hs : Rg.Reach D.c s) (he : Rg.Reach e (Rg.next D.Qm))
    (h : Rg.Reach (Rg.add s w) e) : det w Rg.Γ ≤ 1 := by
  have h1 := reach_trans (reach_shift hs w) (reach_trans h he)
  have h2 : Rg.Reach (Rg.add D.c w) (Rg.add (Rg.add (Rg.next D.Qm) (-Rg.T)) Rg.T) := by
    rwa [shift_cancel']
  have := class_order D.hg₀ D.hc D.hQ.1 h2
  rwa [Rg.hTΓ] at this

lemma C1_cw {w : ℤ × ℤ} (hw : det w Rg.Γ = 1) : C1 D.g₀ (Rg.add D.c w) := by
  unfold C1
  rw [Rg.add_add, eq_of_det_one hw,
    show Rg.T + det Rg.T w • Rg.Γ + -Rg.T = det Rg.T w • Rg.Γ by abel]
  exact (InC_addΓ _).2 D.hc

lemma n1_e {s : Rg.X} {w : ℤ × ℤ} (hw : det w Rg.Γ = 1) (hs : Rg.Reach D.c s) :
    ¬ Rg.Reach (Rg.add s w) D.Qm := by
  intro h
  apply D.C1_not_reach_Qm (D.C1_cw hw) 0
  rw [zero_smul, Rg.add_zero]
  exact reach_trans (reach_shift hs w) h

lemma n1_s {e : Rg.X} {w : ℤ × ℤ} (hw : det w Rg.Γ = 1)
    (h : Rg.Reach (Rg.add (Rg.next D.Pm) w) e) (he : Rg.Reach e (Rg.next D.Qm)) : False := by
  have hC : InC D.g₀ (Rg.add (Rg.add (Rg.next D.Pm) w) (-Rg.T)) :=
    InC_of (D.C1_cw hw) D.hQ.1 (RG_of_reach (reach_shift (reach_shift D.reach_cP w) (-Rg.T)))
      (RG_of_reach (reach_shift (reach_trans h he) (-Rg.T)))
  rw [Rg.add_add, eq_of_det_one hw,
    show Rg.T + det Rg.T w • Rg.Γ + -Rg.T = det Rg.T w • Rg.Γ by abel, InC_addΓ] at hC
  exact D.P_not_C0 hC (reach_refl _)

lemma n1_main (hS : Rg.ShortArc) {w : ℤ × ℤ} (hw : det w Rg.Γ = 1)
    (hB : Rg.Reach (Rg.add D.Pm w) (Rg.next D.Qm))
    (hA : Rg.Reach (Rg.next D.Pm) (Rg.add D.Qm w)) : False := by
  rw [eq_of_det_one hw] at hA hB
  by_cases hh : 0 ≤ det Rg.T w
  · have hN := N_pos Rg
    have h1 : Rg.Reach (Rg.add (Rg.next D.Qm) ((-(det Rg.T w)) • Rg.Γ)) (Rg.next D.Qm) :=
      left_mono D.hg₀ (D.hQ.addΓ _) D.hQ
        (by rw [Rg.row_add, det_zsmul_r]; nlinarith [mul_nonneg hh hN.le])
    have h2 : Rg.Reach (Rg.add D.Pm Rg.T) (Rg.add (Rg.next D.Qm) ((-(det Rg.T w)) • Rg.Γ)) := by
      refine reach_congr (reach_shift hB ((-(det Rg.T w)) • Rg.Γ)) ?_ rfl
      rew_pt
    exact D.hrow0 D.c D.hc rfl (Rg.next D.Qm) D.hQ (by rw [Rg.row_next, D.hQrow])
      (reach_trans (reach_shift D.hcPm Rg.T) (reach_trans h2 h1))
  · exact D.eleven hS (det Rg.T w) (by omega) hA

lemma n0 (hS : Rg.ShortArc) {s e : Rg.X} {w : ℤ × ℤ} (hw : det w Rg.Γ = 0)
    (hpos : 0 < det Rg.T w) (hs : Rg.Reach D.Pm s) (he : Rg.Reach e (Rg.next D.Qm))
    (h : Rg.Reach (Rg.add s w) e) : False := by
  have hN := N_pos Rg
  have hk := k_ge Rg
  have hl := l_ge Rg
  have hr := reach_trans (reach_shift hs w) (reach_trans h he)
  have hmemP : Rg.add D.Pm w ∈ SepOf D.g₀ (-Rg.T) := by
    rw [mem_SepOf]
    intro x hx hx'
    have := class_order D.hg₀ D.hc hx (reach_trans (reach_shift D.hcPm w) hx')
    rw [hw, GNW.det_neg_left, Rg.hTΓ] at this
    omega
  have hrow : 2 * ((Rg.ℓ : ℤ) - 1) ≤ Rg.row (Rg.add D.Pm w) - Rg.row (Rg.next D.Qm) - 1 := by
    rw [eq_of_det_zero hw, Rg.row_add, Rg.row_next, D.hQrow, D.hPmrow, det_zsmul_r]
    nlinarith [Rg.hNkℓ, mul_le_mul_of_nonneg_right (show (1 : ℤ) ≤ det Rg.T w by omega) hN.le,
      mul_nonneg (show (0 : ℤ) ≤ Rg.k - 2 by omega) (show (0 : ℤ) ≤ Rg.ℓ - 1 by omega)]
  have hmem := (hS _ (isSep_SepOf D.hg₀ (-Rg.T)) _ _ hmemP hr).2 hrow
  rw [mem_SepOf] at hmem
  apply hmem (Rg.add (Rg.next D.Qm) (-Rg.T)) D.hQ.1
  refine reach_congr (reach_refl (Rg.add (Rg.next D.Qm) (-(2 • Rg.T)))) rfl ?_
  rew_pt

/-- 5.4，`w` 在字典序下为正（`det w Γ > 0`，或 `det w Γ = 0` 且 `det T w > 0`）。 -/
lemma no_overlap_pos (hS : Rg.ShortArc) {w : ℤ × ℤ}
    (hw : 0 < det w Rg.Γ ∨ (det w Rg.Γ = 0 ∧ 0 < det Rg.T w)) {g : Rg.X}
    (hg : D.J g) (hgw : D.J (Rg.add g w)) : False := by
  have cP : Rg.Reach D.c (Rg.next D.Pm) := D.reach_cP
  have cPm : Rg.Reach D.c D.Pm := D.hcPm
  have PmP : Rg.Reach D.Pm (Rg.next D.Pm) := reach_next _
  have PmPm : Rg.Reach D.Pm D.Pm := reach_refl _
  have QmQ : Rg.Reach D.Qm (Rg.next D.Qm) := reach_next _
  have QQ : Rg.Reach (Rg.next D.Qm) (Rg.next D.Qm) := reach_refl _
  rcases hw with hpos | ⟨h0, hT⟩
  · have hone : ∀ {s e : Rg.X}, Rg.Reach D.c s → Rg.Reach e (Rg.next D.Qm) →
        Rg.Reach (Rg.add s w) e → det w Rg.Γ = 1 := by
      intro s e hs he h; have := D.det_le_one hs he h; omega
    rcases hg with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hgw with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · have hB := reach_trans (reach_shift h1 w) h4
      exact D.n1_s (hone cP QQ hB) hB QQ
    · have hB := reach_trans (reach_shift h1 w) h4
      exact D.n1_e (hone cP QmQ hB) cP hB
    · have hB := reach_trans (reach_shift h1 w) h4
      exact D.n1_main hS (hone cPm QQ hB) hB (reach_trans h3 (reach_shift h2 w))
    · have hB := reach_trans (reach_shift h1 w) h4
      exact D.n1_e (hone cPm QmQ hB) cPm hB
  · rcases hg with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hgw with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · exact D.n0 hS h0 hT PmP QQ (reach_trans (reach_shift h1 w) h4)
    · exact D.n0 hS h0 hT PmP QmQ (reach_trans (reach_shift h1 w) h4)
    · exact D.n0 hS h0 hT PmPm QQ (reach_trans (reach_shift h1 w) h4)
    · exact D.n0 hS h0 hT PmPm QmQ (reach_trans (reach_shift h1 w) h4)

/-- 选出的数据满足 `RewiringPoints`。 -/
lemma rewiring (hS : Rg.ShortArc) : Rg.RewiringPoints D.Pm D.Qm := by
  refine ⟨by rw [D.hQrow, D.hPmrow], D.hPmQm, D.hPQ, D.hPQm, D.ten hS,
    fun h hh => D.eleven hS h hh, ?_, ⟨{g | RG (Rg.next D.Pm) g}, D.isSep_PR, RG_refl _, ?_,
      RG_of_reach D.hPQ, ?_⟩⟩
  rotate_left
  · rintro ⟨a, ha⟩
    exact D.ten hS a (reach_trans ha (reach_shift D.hPmQm _))
  · rintro ⟨a, ha⟩
    exact D.ten hS a ha
  intro w hw0 g hg hgw
  by_cases hlex : 0 < det w Rg.Γ ∨ (det w Rg.Γ = 0 ∧ 0 < det Rg.T w)
  · exact D.no_overlap_pos hS hlex hg hgw
  · refine D.no_overlap_pos hS (w := -w) (g := Rg.add g w) ?_ hgw ?_
    · rw [GNW.det_neg_left, GNW.det_neg_right]
      by_contra hcon
      apply hw0
      push Not at hlex hcon
      obtain ⟨h1, h2⟩ := hlex
      obtain ⟨h3, h4⟩ := hcon
      have ha : det w Rg.Γ = 0 := by omega
      have hb1 := h2 ha
      have hb2 := h4 (by omega)
      rw [decompTΓ Rg w, ha, show det Rg.T w = 0 by omega, zero_smul, zero_smul, add_zero]
    · show D.J (Rg.add (Rg.add g w) (-w))
      rw [shift_cancel]; exact hg

end Choice

end Rew

namespace RowGraph

variable (Rg : RowGraph)

/-- **PROOF.md 5.2–5.4**：在短弧性质下有改接点。 -/
theorem exists_rewiring_points (hS : Rg.ShortArc) : ∃ Pm Qm, Rg.RewiringPoints Pm Qm := by
  classical
  obtain ⟨g₀, hg₀⟩ := Rg.cycΓ
  obtain ⟨i₀, hi₀⟩ := Rew.exists_row0 hg₀
  obtain ⟨c, hc, hcr⟩ := Rew.exists_InC_row hg₀ i₀
  obtain ⟨d₀, hd₀, hd₀r⟩ := Rew.exists_left hg₀ i₀
  obtain ⟨Q, hQ, hQr⟩ := Rew.exists_left hg₀ (i₀ + ((Rg.k : ℤ) - 1))
  have hQQ : Rg.next (Rg.next.symm Q) = Q := Equiv.apply_symm_apply Rg.next Q
  have hQ' : Rew.IsLeft g₀ (Rg.next (Rg.next.symm Q)) := by rw [hQQ]; exact hQ
  have hQmr : Rg.row (Rg.next.symm Q) = Rg.row c + ((Rg.k : ℤ) - 1) := by
    have := Rg.row_next (Rg.next.symm Q)
    rw [hQQ] at this
    rw [← this, hQr, hcr]
  have hcQm : Rg.Reach c (Rg.next.symm Q) := Rew.reach_Qm hg₀ hc hQ' hQmr
  obtain ⟨nd, hnd⟩ : ∃ n : ℕ, (Rg.next ^ n) c = d₀ := by
    rcases Rew.row_cases (z := d₀) (y := c) (by rw [hd₀r, hcr]) with ⟨n, hn⟩ | ⟨n, hn⟩
    · exact absurd (Rew.reach_of_pow hn) (Rew.C1_not_reach hg₀ hd₀.1 hc)
    · exact ⟨n + 1, by rw [pow_succ, Equiv.Perm.mul_apply, hn]⟩
  have hd₀Qm : ¬ Rg.Reach d₀ (Rg.next.symm Q) := by
    intro h
    apply Rew.not_C1_of_left_next hQ'
    exact Rew.InC_of hd₀.1 hQ'.1 (Rew.RG_of_reach (Rew.reach_shift h (-Rg.T)))
      (Rew.RG_of_reach (Rew.reach_shift (Rew.reach_next _) (-Rg.T)))
  have hex : ∃ n : ℕ, ¬ Rg.Reach ((Rg.next ^ n) c) (Rg.next.symm Q) :=
    ⟨nd, by rw [hnd]; exact hd₀Qm⟩
  have hspec := Nat.find_spec hex
  have hle : Nat.find hex ≤ nd := Nat.find_min' hex (by rw [hnd]; exact hd₀Qm)
  obtain ⟨n', hn'⟩ : ∃ n', Nat.find hex = n' + 1 := by
    rcases hfind : Nat.find hex with _ | n'
    · exact absurd hcQm (by rw [hfind] at hspec; simpa using hspec)
    · exact ⟨n', rfl⟩
  have hPP : Rg.next ((Rg.next ^ n') c) = (Rg.next ^ (Nat.find hex)) c := by
    rw [hn', pow_succ', Equiv.Perm.mul_apply]
  have hPmQm : Rg.Reach ((Rg.next ^ n') c) (Rg.next.symm Q) := by
    by_contra h
    exact Nat.find_min hex (show n' < Nat.find hex by omega) h
  have hPd₀ : Rg.Reach (Rg.next ((Rg.next ^ n') c)) d₀ := by
    rw [hPP]
    refine Rew.reach_of_pow (n := nd - Nat.find hex) ?_
    rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.sub_add_cancel hle, hnd]
  have hd₀Q : Rg.Reach d₀ Q :=
    Rew.left_mono hg₀ hd₀ hQ (by rw [hd₀r, hQr]; linarith [Rew.k_ge Rg])
  let D : Rew.Choice Rg :=
    { g₀ := g₀, hg₀ := hg₀, c := c, Pm := (Rg.next ^ n') c, Qm := Rg.next.symm Q,
      hc := hc, hcPm := Rew.reach_pow c n', hPmrow := Rew.row_pow n' c, hQ := hQ',
      hQrow := hQmr, hPmQm := hPmQm,
      hPQ := by rw [hQQ]; exact Rew.reach_trans hPd₀ hd₀Q,
      hPQm := by rw [hPP]; exact hspec,
      hrow0 := by rw [hcr]; exact hi₀ }
  exact ⟨D.Pm, D.Qm, D.rewiring hS⟩

end RowGraph

end GNW.Five
