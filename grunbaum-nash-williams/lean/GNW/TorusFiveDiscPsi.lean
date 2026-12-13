module

public import GNW.EmbeddingEuler
public import GNW.EmbeddingRestrict

@[expose] public section

/-!
# 删边时 `χ − 2·(分支数)` 不降（置换形式）

对有限集 `X` 上的两个置换 `f, g`，记
`ψ f g = c(f) + c(f g) + c(g) − 2 k(f, g) − |X|`（`c` 为圈数，`k` 为 `⟨f, g⟩` 的轨道数）。
组合地图 `(σ, α)` 上它就是 `V − E + F − 2·(分支数)`。

`psi_le_delete`：`g x = y`、`g y = x`、`x ≠ y`、`x, y` 不在 `f` 的同一个圈里时，把 `x, y` 从 `f` 的圈里摘下
（`removeFrom`）、把 `g` 改成 `g * swap x y`，`ψ` 不降。证明分两种情形：

* `x, y` 在 `f g` 的同一个圈里：面圈数加一再加上摘下的个数，轨道数至多加 `1 + [f x ≠ x] + [f y ≠ y]`；
* 不在同一个圈里：此时 `f x ≠ x`、`f y ≠ y`，面圈数加一，而沿 `f g` 从 `f y` 走回 `x` 的那一段
  说明 `f x`、`f y` 在新轨道里相连，轨道数至多加二。
-/

open Equiv Function

namespace GNW

namespace FiveDisc

open Equiv.Perm

set_option linter.unusedSectionVars false
set_option linter.deprecated false

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- `ψ f g = c(f) + c(f g) + c(g) − 2 k(f, g) − |X|`。 -/
noncomputable def psi (f g : Perm X) : ℤ :=
  (numCycles f : ℤ) + numCycles (f * g) + numCycles g - 2 * (numOrbits f g : ℤ) -
    Fintype.card X

/-! ## `removeFrom` 的取值 -/

lemma removeFrom_apply_of_ne {f : Perm X} {d z : X} (hz : z ≠ d) (hfz : f z ≠ d) :
    removeFrom f d z = f z := by
  have h1 : z ≠ f⁻¹ d := by
    intro h; apply hfz; rw [h]; simp
  simp only [removeFrom, Perm.mul_apply, swap_apply_of_ne_of_ne h1 hz]

lemma removeFrom_apply_inv (f : Perm X) (d : X) : removeFrom f d (f⁻¹ d) = f d := by
  simp only [removeFrom, Perm.mul_apply, swap_apply_left]

lemma numCycles_removeFrom (f : Perm X) (d : X) :
    (numCycles (removeFrom f d) : ℤ) = numCycles f + (if f d = d then 0 else 1) := by
  by_cases hd : f d = d
  · rw [removeFrom_eq_self hd, if_pos hd, add_zero]
  · rw [numCycles_removeFrom_of_ne hd, if_neg hd]; push_cast; ring

/-- 有限群元素：对 `f` 封闭的性质对 `f⁻¹` 也封闭。 -/
lemma closed_of_apply {f : Perm X} {P : X → Prop} (hP : ∀ w, P w → P (f w)) {w : X}
    (h : P (f w)) : P w := by
  have hpow : ∀ n : ℕ, ∀ u, P u → P ((f ^ n) u) := by
    intro n
    induction n with
    | zero => intro u hu; simpa using hu
    | succ n ih => intro u hu; rw [pow_succ', Perm.mul_apply]; exact hP _ (ih u hu)
  have hord := orderOf_pos f
  have h1 := hpow (orderOf f - 1) (f w) h
  rwa [← Perm.mul_apply, ← pow_succ, Nat.sub_add_cancel hord, pow_orderOf_eq_one,
    Perm.one_apply] at h1

/-- 四个元素的集合的元素个数。 -/
lemma card_four_le {α : Type*} [DecidableEq α] (a b c d : α) :
    ({a, b, c, d} : Finset α).card ≤
      2 + (if c = a then 0 else 1) + (if d = b ∨ d = c then 0 else 1) := by
  by_cases hca : c = a <;> by_cases hd : d = b ∨ d = c
  · rw [if_pos hca, if_pos hd]
    have : ({a, b, c, d} : Finset α) ⊆ {a, b} := by
      intro t ht
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht ⊢
      rcases ht with h | h | h | h
      · exact Or.inl h
      · exact Or.inr h
      · exact Or.inl (h.trans hca)
      · rcases hd with hd | hd
        · exact Or.inr (h.trans hd)
        · exact Or.inl ((h.trans hd).trans hca)
    exact (Finset.card_le_card this).trans Finset.card_le_two
  · rw [if_pos hca, if_neg hd]
    have : ({a, b, c, d} : Finset α) ⊆ {a, b, d} := by
      intro t ht
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht ⊢
      rcases ht with h | h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inl (h.trans hca)
      · exact Or.inr (Or.inr h)
    exact (Finset.card_le_card this).trans Finset.card_le_three
  · rw [if_neg hca, if_pos hd]
    have : ({a, b, c, d} : Finset α) ⊆ {a, b, c} := by
      intro t ht
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht ⊢
      rcases ht with h | h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
      · rcases hd with hd | hd
        · exact Or.inr (Or.inl (h.trans hd))
        · exact Or.inr (Or.inr (h.trans hd))
    exact (Finset.card_le_card this).trans Finset.card_le_three
  · rw [if_neg hca, if_neg hd]
    exact Finset.card_le_four

/-! ## 删一条边 -/

section Step

variable {f g : Perm X} {x y : X}

/-- 删边后的旋转。 -/
noncomputable abbrev fDel (f : Perm X) (x y : X) : Perm X := removeFrom (removeFrom f x) y

/-- 删边后的边对合。 -/
abbrev gDel (g : Perm X) (x y : X) : Perm X := g * swap x y

variable (hxy : x ≠ y) (hgx : g x = y) (hgy : g y = x) (hloop : ¬ f.SameCycle x y)
include hxy hgx hgy hloop

lemma fy_ne_x : f y ≠ x := fun h =>
  hloop (Perm.SameCycle.symm (show f.SameCycle y x from ⟨1, by simpa using h⟩))

lemma fx_ne_y : f x ≠ y := fun h => hloop ⟨1, by simpa using h⟩

lemma fDel_x : fDel f x y x = x := by
  have h1 : removeFrom f x x = x := removeFrom_apply_self f x
  rw [fDel, removeFrom_apply_of_ne hxy (by rw [h1]; exact hxy), h1]

lemma fDel_y : fDel f x y y = y := removeFrom_apply_self _ _

lemma gDel_x : gDel g x y x = x := by simp [gDel, hgy]

lemma gDel_y : gDel g x y y = y := by simp [gDel, hgx]

lemma gDel_of_ne {a : X} (hax : a ≠ x) (hay : a ≠ y) : gDel g x y a = g a := by
  simp [gDel, swap_apply_of_ne_of_ne hax hay]

lemma fDel_of_ne {a : X} (hax : a ≠ x) (hay : a ≠ y) (hfax : f a ≠ x) (hfay : f a ≠ y) :
    fDel f x y a = f a := by
  have h1 : removeFrom f x a = f a := removeFrom_apply_of_ne hax hfax
  rw [fDel, removeFrom_apply_of_ne hay (by rw [h1]; exact hfay), h1]

lemma fDel_inv_x : fDel f x y (f⁻¹ x) = f x := by
  have h1 : removeFrom f x (f⁻¹ x) = f x := removeFrom_apply_inv f x
  have hne : f⁻¹ x ≠ y := by
    intro h; apply fy_ne_x hxy hgx hgy hloop; rw [← h]; simp
  rw [fDel, removeFrom_apply_of_ne hne (by rw [h1]; exact fx_ne_y hxy hgx hgy hloop), h1]

/-! ### 圈数 -/

lemma numCycles_gDel : (numCycles (gDel g x y) : ℤ) = numCycles g + 1 := by
  have hsc : g.SameCycle x y := ⟨1, by simpa using hgx⟩
  rw [gDel, numCycles_mul_swap_of_sameCycle hxy hsc]; push_cast; ring

lemma numCycles_fDel : (numCycles (fDel f x y) : ℤ) =
    numCycles f + (if f x = x then 0 else 1) + (if f y = y then 0 else 1) := by
  have h1 : removeFrom f x y = f y := removeFrom_apply_of_ne hxy.symm (fy_ne_x hxy hgx hgy hloop)
  rw [fDel, numCycles_removeFrom, numCycles_removeFrom, h1]

lemma fDel_mul_gDel : fDel f x y * gDel g x y = removeFrom (removeFrom (f * g * swap x y) x) y := by
  have hτx : gDel g x y x = x := gDel_x hxy hgx hgy hloop
  have hτy : gDel g x y y = y := gDel_y hxy hgx hgy hloop
  rw [fDel, removeFrom_mul hτy, removeFrom_mul hτx, gDel, mul_assoc]

lemma numCycles_fgDel : (numCycles (fDel f x y * gDel g x y) : ℤ) =
    numCycles (f * g * swap x y) + (if f x = x then 0 else 1) + (if f y = y then 0 else 1) := by
  rw [fDel_mul_gDel hxy hgx hgy hloop, numCycles_removeFrom, numCycles_removeFrom]
  have hψx : (f * g * swap x y) x = f x := by simp [hgy]
  have hψy : (f * g * swap x y) y = f y := by simp [hgx]
  have h1 : removeFrom (f * g * swap x y) x y = f y := by
    rw [removeFrom_apply_of_ne hxy.symm (by rw [hψy]; exact fy_ne_x hxy hgx hgy hloop), hψy]
  rw [hψx, h1]

/-! ### 轨道 -/

local notation "R" => orbRel f g
local notation "R'" => orbRel (fDel f x y) (gDel g x y)

lemma orbRel_xy : R x y := by
  have := orbRel_right (f := f) (g := g) x; rwa [hgx] at this

lemma orbRel_del_le {a b : X} (h : R' a b) : R a b := by
  refine eqvGen_le (orbRel_equivalence f g) (fun c d hcd => ?_) h
  rcases hcd with rfl | rfl
  · have : f.SameCycle c (fDel f x y c) :=
      sameCycle_of_removeFrom (sameCycle_of_removeFrom ((Perm.SameCycle.refl _ c).apply_right))
    exact orbRel_of_sameCycle (fun e => orbRel_left e) this
  · rcases eq_or_ne c x with rfl | hcx
    · rw [gDel_x hxy hgx hgy hloop]; exact (orbRel_equivalence f g).refl _
    rcases eq_or_ne c y with rfl | hcy
    · rw [gDel_y hxy hgx hgy hloop]; exact (orbRel_equivalence f g).refl _
    rw [gDel_of_ne hxy hgx hgy hloop hcx hcy]; exact orbRel_right c

lemma del_eq_of_not {a : X} (ha : ¬ R a x) :
    fDel f x y a = f a ∧ gDel g x y a = g a := by
  have hRe := orbRel_equivalence f g
  have hax : a ≠ x := fun h => ha (h ▸ hRe.refl _)
  have hay : a ≠ y := fun h => ha (h ▸ hRe.symm (orbRel_xy hxy hgx hgy hloop))
  have hfax : f a ≠ x := fun h => ha (h ▸ orbRel_left a)
  have hfay : f a ≠ y := fun h =>
    ha (hRe.trans (h ▸ orbRel_left a) (hRe.symm (orbRel_xy hxy hgx hgy hloop)))
  exact ⟨fDel_of_ne hxy hgx hgy hloop hax hay hfax hfay, gDel_of_ne hxy hgx hgy hloop hax hay⟩

lemma orbRel_del_of_not {a b : X} (hab : R a b) (ha : ¬ R a x) : R' a b := by
  have hRe := orbRel_equivalence f g
  have hRe' := orbRel_equivalence (fDel f x y) (gDel g x y)
  revert ha
  induction hab with
  | rel c d hcd =>
    intro ha
    obtain ⟨h1, h2⟩ := del_eq_of_not hxy hgx hgy hloop ha
    rcases hcd with rfl | rfl
    · rw [← h1]; exact orbRel_left c
    · rw [← h2]; exact orbRel_right c
  | refl c => intro _; exact hRe'.refl c
  | symm c d hcd ih =>
    intro hd
    have hc : ¬ R c x := fun h => hd (hRe.trans (hRe.symm hcd) h)
    exact hRe'.symm (ih hc)
  | trans c d e hcd _ ih1 ih2 =>
    intro hc
    have hd : ¬ R d x := fun h => hc (hRe.trans hcd h)
    exact hRe'.trans (ih1 hc) (ih2 hd)

lemma eq_x_of_orbRel_del {b : X} (h : R' x b) : b = x := by
  have hfx := fDel_x hxy hgx hgy hloop
  have hgx' := gDel_x hxy hgx hgy hloop
  have key : (x = x ↔ b = x) := by
    refine eqvGen_le (r := fun a b => b = fDel f x y a ∨ b = gDel g x y a)
      (S := fun a b => (a = x ↔ b = x)) ⟨fun _ => Iff.rfl, fun h => h.symm, fun h1 h2 => h1.trans h2⟩
      (fun c d hcd => ?_) h
    rcases hcd with rfl | rfl
    · constructor
      · rintro rfl; exact hfx
      · intro hc; apply (fDel f x y).injective; rw [hc, hfx]
    · constructor
      · rintro rfl; exact hgx'
      · intro hc; apply (gDel g x y).injective; rw [hc, hgx']
  exact key.1 rfl

lemma eq_y_of_orbRel_del {b : X} (h : R' y b) : b = y := by
  have hfy := fDel_y hxy hgx hgy hloop
  have hgy' := gDel_y hxy hgx hgy hloop
  have key : (y = y ↔ b = y) := by
    refine eqvGen_le (r := fun a b => b = fDel f x y a ∨ b = gDel g x y a)
      (S := fun a b => (a = y ↔ b = y)) ⟨fun _ => Iff.rfl, fun h => h.symm, fun h1 h2 => h1.trans h2⟩
      (fun c d hcd => ?_) h
    rcases hcd with rfl | rfl
    · constructor
      · rintro rfl; exact hfy
      · intro hc; apply (fDel f x y).injective; rw [hc, hfy]
    · constructor
      · rintro rfl; exact hgy'
      · intro hc; apply (gDel g x y).injective; rw [hc, hgy']
  exact key.1 rfl

/-- 旧轨道里 `x` 的类：除 `x, y` 外的点都在新轨道里连到 `f x` 或 `f y`。 -/
lemma orbRel_del_fx_or_fy {z : X} (hz : R x z) (hzx : z ≠ x) (hzy : z ≠ y) :
    R' z (f x) ∨ R' z (f y) := by
  have hRe' := orbRel_equivalence (fDel f x y) (gDel g x y)
  let A : X → Prop := fun w => R' w (f x) ∨ R' w (f y) ∨ w = x ∨ w = y
  have hfA : ∀ w, A w → A (f w) := by
    intro w hw
    rcases eq_or_ne w x with rfl | hwx
    · exact Or.inl (hRe'.refl _)
    rcases eq_or_ne w y with rfl | hwy
    · exact Or.inr (Or.inl (hRe'.refl _))
    by_cases h1 : f w = x
    · exact Or.inr (Or.inr (Or.inl h1))
    by_cases h2 : f w = y
    · exact Or.inr (Or.inr (Or.inr h2))
    have hfw : fDel f x y w = f w := fDel_of_ne hxy hgx hgy hloop hwx hwy h1 h2
    have hstep : R' w (f w) := by rw [← hfw]; exact orbRel_left w
    rcases hw with hw | hw | hw | hw
    · exact Or.inl (hRe'.trans (hRe'.symm hstep) hw)
    · exact Or.inr (Or.inl (hRe'.trans (hRe'.symm hstep) hw))
    · exact absurd hw hwx
    · exact absurd hw hwy
  have hgA : ∀ w, A w → A (g w) := by
    intro w hw
    rcases eq_or_ne w x with rfl | hwx
    · rw [hgx]; exact Or.inr (Or.inr (Or.inr rfl))
    rcases eq_or_ne w y with rfl | hwy
    · rw [hgy]; exact Or.inr (Or.inr (Or.inl rfl))
    have hgw : gDel g x y w = g w := gDel_of_ne hxy hgx hgy hloop hwx hwy
    have hstep : R' w (g w) := by rw [← hgw]; exact orbRel_right w
    rcases hw with hw | hw | hw | hw
    · exact Or.inl (hRe'.trans (hRe'.symm hstep) hw)
    · exact Or.inr (Or.inl (hRe'.trans (hRe'.symm hstep) hw))
    · exact absurd hw hwx
    · exact absurd hw hwy
  have key : A x ↔ A z := by
    refine eqvGen_le (r := fun a b => b = f a ∨ b = g a) (S := fun a b => (A a ↔ A b))
      ⟨fun _ => Iff.rfl, fun h => h.symm, fun h1 h2 => h1.trans h2⟩ (fun c d hcd => ?_) hz
    rcases hcd with rfl | rfl
    · exact ⟨hfA c, fun h => closed_of_apply hfA h⟩
    · exact ⟨hgA c, fun h => closed_of_apply hgA h⟩
  rcases key.1 (Or.inr (Or.inr (Or.inl rfl))) with h | h | h | h
  · exact Or.inl h
  · exact Or.inr h
  · exact absurd h hzx
  · exact absurd h hzy

/-- `x, y` 不在 `f g` 的同一个圈里时，`f x` 与 `f y` 在新轨道里相连。 -/
lemma orbRel_del_fy_fx (hφ : ¬ (f * g).SameCycle x y) : R' (f y) (f x) := by
  have hRe' := orbRel_equivalence (fDel f x y) (gDel g x y)
  set φ := f * g with hφdef
  have hex : ∃ n, 0 < n ∧ (φ ^ n) x = x :=
    ⟨orderOf φ, orderOf_pos φ, by rw [pow_orderOf_eq_one, Perm.one_apply]⟩
  set p := Nat.find hex with hp
  have hp0 : 0 < p := (Nat.find_spec hex).1
  have hpx : (φ ^ p) x = x := (Nat.find_spec hex).2
  have hmin : ∀ n, 0 < n → n < p → (φ ^ n) x ≠ x := fun n hn hnp h => Nat.find_min hex hnp ⟨hn, h⟩
  have hφ1 : φ x = f y := by simp [hφdef, hgx]
  have hp2 : 2 ≤ p := by
    by_contra h
    have hp1 : p = 1 := by omega
    rw [hp1, pow_one, hφ1] at hpx
    exact fy_ne_x hxy hgx hgy hloop hpx
  have hney : ∀ n : ℕ, (φ ^ n) x ≠ y := fun n h => hφ ⟨n, by simpa using h⟩
  -- 一般的一步
  have hstep : ∀ w, w ≠ x → w ≠ y → φ w ≠ x → φ w ≠ y → R' w (φ w) := by
    intro w hwx hwy h1 h2
    have hgw : gDel g x y w = g w := gDel_of_ne hxy hgx hgy hloop hwx hwy
    have hgwx : g w ≠ x := fun h => hwy (by rw [← hgy] at h; exact g.injective h)
    have hgwy : g w ≠ y := fun h => hwx (by rw [← hgx] at h; exact g.injective h)
    have hfgw : fDel f x y (g w) = f (g w) := fDel_of_ne hxy hgx hgy hloop hgwx hgwy h1 h2
    have e1 : R' w (g w) := by rw [← hgw]; exact orbRel_right w
    have e2 : R' (g w) (f (g w)) := by rw [← hfgw]; exact orbRel_left (g w)
    exact hRe'.trans e1 e2
  have hchain : ∀ n, 1 ≤ n → n < p → R' (f y) ((φ ^ n) x) := by
    intro n hn hnp
    induction n with
    | zero => omega
    | succ n ih =>
      rcases Nat.eq_zero_or_pos n with rfl | hpos
      · rw [zero_add, pow_one, hφ1]; exact hRe'.refl _
      · have ih' := ih hpos (by omega)
        have hw1 : (φ ^ n) x ≠ x := hmin n hpos (by omega)
        have hw2 := hney n
        have hw3 : φ ((φ ^ n) x) ≠ x := by
          rw [← Perm.mul_apply, ← pow_succ']; exact hmin (n + 1) (by omega) hnp
        have hw4 : φ ((φ ^ n) x) ≠ y := by rw [← Perm.mul_apply, ← pow_succ']; exact hney _
        have := hstep _ hw1 hw2 hw3 hw4
        rw [pow_succ', Perm.mul_apply]
        exact hRe'.trans ih' this
  -- 最后一步回到 `x`
  set w := (φ ^ (p - 1)) x with hw
  have hw1 : w ≠ x := hmin (p - 1) (by omega) (by omega)
  have hw2 : w ≠ y := hney _
  have hφw : φ w = x := by
    rw [hw, ← Perm.mul_apply, ← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ p), hpx]
  have hgw : gDel g x y w = g w := gDel_of_ne hxy hgx hgy hloop hw1 hw2
  have hgwinv : g w = f⁻¹ x := by rw [← hφw]; simp [hφdef]
  have e1 : R' w (g w) := by rw [← hgw]; exact orbRel_right w
  have e2 : R' (g w) (f x) := by
    rw [hgwinv, ← fDel_inv_x hxy hgx hgy hloop]; exact orbRel_left _
  exact hRe'.trans (hchain (p - 1) (by omega) (by omega)) (hRe'.trans e1 e2)

open Classical in
lemma numOrbits_del_le :
    numOrbits (fDel f x y) (gDel g x y) ≤ numOrbits f g + 1 + (if f x = x then 0 else 1) +
      (if f y = y ∨ ¬ (f * g).SameCycle x y then 0 else 1) := by
  have hRe := orbRel_equivalence f g
  have hRe' := orbRel_equivalence (fDel f x y) (gDel g x y)
  unfold numOrbits
  rw [show orbSetoid f g = ⟨orbRel f g, hRe⟩ from rfl,
    show orbSetoid (fDel f x y) (gDel g x y) = ⟨orbRel (fDel f x y) (gDel g x y), hRe'⟩ from rfl,
    natCard_quotient hRe, natCard_quotient hRe']
  set four : Finset (Finset X) :=
    {cls R' x, cls R' y, cls R' (f x), cls R' (f y)} with hfour
  have hsub : classes R' ⊆ ((classes R).erase (cls R x)) ∪ four := by
    intro c hc
    simp only [classes, Finset.mem_image, Finset.mem_univ, true_and] at hc
    obtain ⟨z, rfl⟩ := hc
    by_cases hzx : R z x
    · apply Finset.mem_union_right
      rcases eq_or_ne z x with rfl | hzx'
      · simp [hfour]
      rcases eq_or_ne z y with rfl | hzy'
      · simp [hfour]
      rcases orbRel_del_fx_or_fy hxy hgx hgy hloop (hRe.symm hzx) hzx' hzy' with h | h
      · rw [(cls_eq_iff hRe').2 h]; simp [hfour]
      · rw [(cls_eq_iff hRe').2 h]; simp [hfour]
    · apply Finset.mem_union_left
      have heq : cls R' z = cls R z := by
        ext w
        simp only [mem_cls]
        exact ⟨orbRel_del_le hxy hgx hgy hloop, fun h => orbRel_del_of_not hxy hgx hgy hloop h hzx⟩
      rw [heq, Finset.mem_erase]
      refine ⟨fun h => hzx ((cls_eq_iff hRe).1 h), ?_⟩
      simp only [classes, Finset.mem_image, Finset.mem_univ, true_and]
      exact ⟨z, rfl⟩
  have hxmem : cls R x ∈ classes R := by
    simp only [classes, Finset.mem_image, Finset.mem_univ, true_and]; exact ⟨x, rfl⟩
  have hcard := Finset.card_le_card hsub
  have h1 := Finset.card_union_le ((classes R).erase (cls R x)) four
  have h2 := Finset.card_erase_of_mem hxmem
  have hpos : 0 < (classes R).card := Finset.card_pos.2 ⟨_, hxmem⟩
  have hfour_le := card_four_le (cls R' x) (cls R' y) (cls R' (f x)) (cls R' (f y))
  rw [← hfour] at hfour_le
  have i1 : (if cls R' (f x) = cls R' x then 0 else 1) ≤ (if f x = x then 0 else 1) := by
    by_cases hc2 : f x = x
    · have : cls R' (f x) = cls R' x := by rw [hc2]
      rw [if_pos hc2, if_pos this]
    · rw [if_neg hc2]; split_ifs <;> omega
  have i2 : (if cls R' (f y) = cls R' y ∨ cls R' (f y) = cls R' (f x) then 0 else 1) ≤
      (if f y = y ∨ ¬ (f * g).SameCycle x y then 0 else 1) := by
    by_cases hc2 : f y = y ∨ ¬ (f * g).SameCycle x y
    · have : cls R' (f y) = cls R' y ∨ cls R' (f y) = cls R' (f x) := by
        rcases hc2 with hc2 | hc2
        · left; rw [hc2]
        · right; exact (cls_eq_iff hRe').2 (orbRel_del_fy_fx hxy hgx hgy hloop hc2)
      rw [if_pos hc2, if_pos this]
    · rw [if_neg hc2]; split_ifs <;> omega
  generalize (if cls R' (f x) = cls R' x then 0 else 1) = A' at hfour_le i1
  generalize (if cls R' (f y) = cls R' y ∨ cls R' (f y) = cls R' (f x) then 0 else 1) = B'
    at hfour_le i2
  generalize (if f x = x then 0 else 1) = A at i1 ⊢
  generalize (if f y = y ∨ ¬ (f * g).SameCycle x y then 0 else 1) = B at i2 ⊢
  omega

/-- **删一条边**：`ψ` 不降。 -/
theorem psi_le_delete : psi f g ≤ psi (fDel f x y) (gDel g x y) := by
  have hg := numCycles_gDel hxy hgx hgy hloop
  have hf := numCycles_fDel hxy hgx hgy hloop
  have hfg := numCycles_fgDel hxy hgx hgy hloop
  have ho := numOrbits_del_le hxy hgx hgy hloop
  unfold psi
  by_cases hsc : (f * g).SameCycle x y
  · have hψ : numCycles (f * g * swap x y) = numCycles (f * g) + 1 :=
      numCycles_mul_swap_of_sameCycle hxy hsc
    have hB : (if f y = y ∨ ¬ (f * g).SameCycle x y then 0 else 1) =
        (if f y = y then 0 else 1) := by
      by_cases h : f y = y
      · rw [if_pos (Or.inl h), if_pos h]
      · rw [if_neg (by tauto), if_neg h]
    rw [hB] at ho
    split_ifs at hf hfg ho <;> omega
  · have hψ : numCycles (f * g * swap x y) + 1 = numCycles (f * g) :=
      numCycles_mul_swap_of_not_sameCycle hsc
    have hfx : f x ≠ x := fun h =>
      hsc (Perm.SameCycle.symm (show (f * g).SameCycle y x from ⟨1, by simp [hgy, h]⟩))
    have hfy : f y ≠ y := fun h => hsc ⟨1, by simp [hgx, h]⟩
    rw [if_neg hfx, if_neg hfy] at hf hfg
    rw [if_neg hfx, if_pos (Or.inr hsc)] at ho
    omega

end Step

/-! ## 删去一个 `α` 封闭的集合 -/

/-- 删去 `α` 封闭的集合 `T` 后的置换对：`T` 上都是恒等，`T` 外 `g = α`，`f` 的圈恰是 `σ` 的圈
去掉 `T`，且 `ψ` 不降。 -/
structure IsDel (σ α : Perm X) (T : Finset X) (f g : Perm X) : Prop where
  f_fix : ∀ z ∈ T, f z = z
  g_apply : ∀ z, g z = if z ∈ T then z else α z
  sc_le : ∀ a b, f.SameCycle a b → σ.SameCycle a b
  sc_ge : ∀ a b, a ∉ T → b ∉ T → σ.SameCycle a b → f.SameCycle a b
  psi_le : psi σ α ≤ psi f g

lemma isDel_empty (σ α : Perm X) : IsDel σ α ∅ σ α where
  f_fix := by simp
  g_apply := by simp
  sc_le := fun _ _ h => h
  sc_ge := fun _ _ _ _ h => h
  psi_le := le_rfl

lemma isDel_insert {σ α : Perm X} (hαα : ∀ z, α (α z) = z) (hαne : ∀ z, α z ≠ z)
    (hloop : ∀ z, ¬ σ.SameCycle z (α z)) {T : Finset X} {f g : Perm X} (h : IsDel σ α T f g)
    {d : X} (hd : d ∉ T) (hd' : α d ∉ T) :
    IsDel σ α (insert d (insert (α d) T)) (fDel f d (α d)) (gDel g d (α d)) := by
  have hdd' : d ≠ α d := (hαne d).symm
  have hgd : g d = α d := by rw [h.g_apply, if_neg hd]
  have hgd' : g (α d) = d := by rw [h.g_apply, if_neg hd', hαα]
  have hnl : ¬ f.SameCycle d (α d) := fun hs => hloop d (h.sc_le _ _ hs)
  have mem : ∀ z, z ∈ insert d (insert (α d) T) ↔ z = d ∨ z = α d ∨ z ∈ T := by simp
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro z hz
    rcases (mem z).1 hz with rfl | rfl | hz
    · exact fDel_x hdd' hgd hgd' hnl
    · exact fDel_y hdd' hgd hgd' hnl
    · exact removeFrom_apply_of_fixed (removeFrom_apply_of_fixed (h.f_fix z hz))
  · intro z
    rcases eq_or_ne z d with rfl | hzd
    · rw [gDel_x hdd' hgd hgd' hnl, if_pos ((mem _).2 (Or.inl rfl))]
    rcases eq_or_ne z (α d) with rfl | hzd'
    · rw [gDel_y hdd' hgd hgd' hnl, if_pos ((mem _).2 (Or.inr (Or.inl rfl)))]
    rw [gDel_of_ne hdd' hgd hgd' hnl hzd hzd', h.g_apply]
    by_cases hzT : z ∈ T
    · rw [if_pos hzT, if_pos ((mem _).2 (Or.inr (Or.inr hzT)))]
    · rw [if_neg hzT, if_neg (by rw [mem]; tauto)]
  · intro a b hab
    exact h.sc_le _ _ (sameCycle_of_removeFrom (sameCycle_of_removeFrom hab))
  · intro a b ha hb hab
    rw [mem] at ha hb
    push Not at ha hb
    rw [fDel, sameCycle_removeFrom_iff ha.2.1 hb.2.1, sameCycle_removeFrom_iff ha.1 hb.1]
    exact h.sc_ge a b ha.2.2 hb.2.2 hab
  · exact h.psi_le.trans (psi_le_delete hdd' hgd hgd' hnl)

/-- 任意 `α` 封闭的集合都能删去，且 `ψ` 不降。 -/
theorem exists_isDel (σ α : Perm X) (hαα : ∀ z, α (α z) = z) (hαne : ∀ z, α z ≠ z)
    (hloop : ∀ z, ¬ σ.SameCycle z (α z)) (T : Finset X) (hT : ∀ z ∈ T, α z ∈ T) :
    ∃ f g, IsDel σ α T f g := by
  induction T using Finset.strongInduction with
  | H T ih =>
    rcases T.eq_empty_or_nonempty with rfl | ⟨d, hd⟩
    · exact ⟨_, _, isDel_empty σ α⟩
    set T₀ := (T.erase d).erase (α d) with hT₀
    have hmem : ∀ z, z ∈ T₀ ↔ z ≠ α d ∧ z ≠ d ∧ z ∈ T := by
      intro z; simp [hT₀]
    have hdT₀ : d ∉ T₀ := by rw [hmem]; tauto
    have hd'T₀ : α d ∉ T₀ := by rw [hmem]; tauto
    have hsub : T₀ ⊂ T := by
      rw [Finset.ssubset_iff_of_subset]
      · exact ⟨d, hd, hdT₀⟩
      · intro z hz; exact ((hmem z).1 hz).2.2
    have hT₀cl : ∀ z ∈ T₀, α z ∈ T₀ := by
      intro z hz
      rw [hmem] at hz ⊢
      refine ⟨fun e => hz.2.1 (α.injective e), fun e => hz.1 ?_, hT z hz.2.2⟩
      rw [← e, hαα]
    obtain ⟨f₀, g₀, h₀⟩ := ih T₀ hsub hT₀cl
    have hTeq : insert d (insert (α d) T₀) = T := by
      ext z
      rw [Finset.mem_insert, Finset.mem_insert, hmem]
      constructor
      · rintro (rfl | rfl | ⟨-, -, hz⟩)
        · exact hd
        · exact hT _ hd
        · exact hz
      · intro hz
        by_cases h1 : z = d
        · exact Or.inl h1
        by_cases h2 : z = α d
        · exact Or.inr (Or.inl h2)
        exact Or.inr (Or.inr ⟨h2, h1, hz⟩)
    exact ⟨_, _, hTeq ▸ isDel_insert hαα hαne hloop h₀ hdT₀ hd'T₀⟩

end FiveDisc

end GNW
