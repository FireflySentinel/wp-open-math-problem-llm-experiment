module

public import Mathlib

@[expose] public section

/-!
# 置换乘一个对换后圈数的变化

`numCycles f` 是置换 `f` 的轨道个数（含不动点）。对 `x ≠ y`：

* 若 `x, y` 在 `f` 的同一个圈里，`f * swap x y` 把这个圈劈成两个，圈数加一；
* 否则把两个圈并成一个，圈数减一，且新的轨道关系就是把这两个圈合并。

组合地图里顶点、面都是置换的轨道，切开（`σ * swap c e`）、删边、Euler 示性数的估计都归结到这里。
-/

open Equiv Function

namespace GNW

variable {α : Type*}

set_option linter.unusedSectionVars false

/-! ## 等价类计数 -/

section Classes

variable [Fintype α] [DecidableEq α] (R : α → α → Prop) [DecidableRel R]

/-- `z` 的等价类（作为有限集）。 -/
def cls (z : α) : Finset α := Finset.univ.filter (R z)

variable {R}

lemma mem_cls {z w : α} : w ∈ cls R z ↔ R z w := by simp [cls]

lemma cls_eq_iff (hR : Equivalence R) {z w : α} : cls R z = cls R w ↔ R z w := by
  constructor
  · intro h
    have : w ∈ cls R w := mem_cls.2 (hR.refl w)
    rw [← h] at this
    exact mem_cls.1 this
  · intro h
    ext u
    simp only [mem_cls]
    exact ⟨fun h' => hR.trans (hR.symm h) h', fun h' => hR.trans h h'⟩

variable (R)

/-- 全部等价类。 -/
def classes : Finset (Finset α) := Finset.univ.image (cls R)

/-- 不含 `x`、`y` 的那些等价类。 -/
def avoidClasses (x y : α) : Finset (Finset α) :=
  (Finset.univ.filter fun z => ¬ R z x ∧ ¬ R z y).image (cls R)

variable {R}

lemma natCard_quotient (hR : Equivalence R) :
    Nat.card (Quotient (⟨R, hR⟩ : Setoid α)) = (classes R).card := by
  let f : Quotient (⟨R, hR⟩ : Setoid α) → {s // s ∈ classes R} :=
    Quotient.lift (fun z => ⟨cls R z, Finset.mem_image_of_mem _ (Finset.mem_univ z)⟩)
      (fun a b h => Subtype.ext ((cls_eq_iff hR).2 h))
  have hf : Bijective f := by
    constructor
    · intro a b h
      induction a using Quotient.inductionOn
      induction b using Quotient.inductionOn
      exact Quotient.sound ((cls_eq_iff hR).1 (congrArg Subtype.val h))
    · rintro ⟨s, hs⟩
      obtain ⟨z, -, rfl⟩ := Finset.mem_image.1 hs
      exact ⟨Quotient.mk _ z, rfl⟩
  rw [Nat.card_eq_of_bijective f hf, Nat.card_eq_fintype_card, Fintype.card_coe]

lemma card_classes (hR : Equivalence R) (x y : α) :
    (classes R).card = (avoidClasses R x y).card + (if R x y then 1 else 2) := by
  have hsplit : classes R = avoidClasses R x y ∪ {cls R x, cls R y} := by
    ext s
    simp only [classes, avoidClasses, Finset.mem_image, Finset.mem_univ, true_and,
      Finset.mem_union, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨z, rfl⟩
      by_cases hx : R z x
      · exact Or.inr (Or.inl ((cls_eq_iff hR).2 hx))
      by_cases hy : R z y
      · exact Or.inr (Or.inr ((cls_eq_iff hR).2 hy))
      exact Or.inl ⟨z, ⟨hx, hy⟩, rfl⟩
    · rintro (⟨z, -, rfl⟩ | rfl | rfl)
      · exact ⟨z, rfl⟩
      · exact ⟨x, rfl⟩
      · exact ⟨y, rfl⟩
  have hdisj : Disjoint (avoidClasses R x y) {cls R x, cls R y} := by
    rw [Finset.disjoint_left]
    intro s hs hs'
    simp only [avoidClasses, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
      true_and] at hs
    obtain ⟨z, ⟨hx, hy⟩, rfl⟩ := hs
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs'
    rcases hs' with h | h
    · exact hx ((cls_eq_iff hR).1 h)
    · exact hy ((cls_eq_iff hR).1 h)
  rw [hsplit, Finset.card_union_of_disjoint hdisj]
  congr 1
  split_ifs with h
  · rw [(cls_eq_iff hR).2 h]; simp
  · rw [Finset.card_pair]
    intro h'; exact h ((cls_eq_iff hR).1 h')

lemma avoidClasses_congr {S : α → α → Prop} [DecidableRel S] (x y : α)
    (hav : ∀ z, (¬ R z x ∧ ¬ R z y) ↔ (¬ S z x ∧ ¬ S z y))
    (hcls : ∀ z, ¬ R z x → ¬ R z y → ∀ w, R z w ↔ S z w) :
    avoidClasses R x y = avoidClasses S x y := by
  unfold avoidClasses
  rw [Finset.filter_congr (fun z _ => hav z)]
  apply Finset.image_congr
  intro z hz
  simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hz
  have hz' := (hav z).2 hz
  ext w
  simp only [mem_cls]
  exact hcls z hz'.1 hz'.2 w

end Classes

/-! ## 置换的圈 -/

section Perm

open Equiv.Perm

variable [Fintype α] [DecidableEq α]

/-- 置换的轨道个数（含不动点）。 -/
noncomputable def numCycles (f : Perm α) : ℕ := Nat.card (Quotient (SameCycle.setoid f))

lemma sameCycle_iff_nat {f : Perm α} {a b : α} : f.SameCycle a b ↔ ∃ n : ℕ, (f ^ n) a = b := by
  constructor
  · intro h
    obtain ⟨i, -, hi⟩ := h.exists_pow_eq'
    exact ⟨i, hi⟩
  · rintro ⟨n, hn⟩
    exact ⟨n, by simpa [zpow_natCast] using hn⟩

lemma sameCycle_equivalence (f : Perm α) : Equivalence f.SameCycle :=
  ⟨SameCycle.refl f, SameCycle.symm, SameCycle.trans⟩

lemma numCycles_eq_card (f : Perm α) :
    numCycles f = (classes f.SameCycle).card :=
  natCard_quotient (R := f.SameCycle) (sameCycle_equivalence f)

variable {f : Perm α} {x y : α}

lemma mul_swap_apply_of_ne {z : α} (hx : z ≠ x) (hy : z ≠ y) : (f * swap x y) z = f z := by
  simp [swap_apply_of_ne_of_ne hx hy]

lemma mul_swap_mul_swap (f : Perm α) (x y : α) : f * swap x y * swap x y = f := by
  rw [mul_assoc, swap_mul_self, mul_one]

/-- 不碰 `x, y` 所在圈的轨道不变。 -/
lemma sameCycle_mul_swap_iff_of_avoid {z : α} (hzx : ¬ f.SameCycle z x) (hzy : ¬ f.SameCycle z y)
    (w : α) : (f * swap x y).SameCycle z w ↔ f.SameCycle z w := by
  have key : ∀ n : ℕ, ((f * swap x y) ^ n) z = (f ^ n) z := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', mul_apply, ih, pow_succ', mul_apply]
      apply mul_swap_apply_of_ne
      · intro h; exact hzx ⟨n, by simpa [zpow_natCast] using h⟩
      · intro h; exact hzy ⟨n, by simpa [zpow_natCast] using h⟩
  rw [sameCycle_iff_nat, sameCycle_iff_nat]
  simp only [key]

lemma avoid_mul_swap_iff (z : α) :
    (¬ (f * swap x y).SameCycle z x ∧ ¬ (f * swap x y).SameCycle z y) ↔
      (¬ f.SameCycle z x ∧ ¬ f.SameCycle z y) := by
  constructor
  · rintro ⟨h1, h2⟩
    have e := sameCycle_mul_swap_iff_of_avoid (f := f * swap x y) (x := x) (y := y) h1 h2
    rw [mul_swap_mul_swap] at e
    exact ⟨fun h => h1 ((e x).1 h), fun h => h2 ((e y).1 h)⟩
  · rintro ⟨h1, h2⟩
    exact ⟨fun h => h1 ((sameCycle_mul_swap_iff_of_avoid h1 h2 x).1 h),
      fun h => h2 ((sameCycle_mul_swap_iff_of_avoid h1 h2 y).1 h)⟩

/-- `x` 的最小正周期（用 `Nat.find`）。 -/
lemma exists_period (f : Perm α) (x : α) : ∃ n : ℕ, 0 < n ∧ (f ^ n) x = x :=
  ⟨orderOf f, orderOf_pos f, by rw [pow_orderOf_eq_one]; rfl⟩

lemma pow_sub_apply_eq {f : Perm α} {x : α} {i k : ℕ} (hki : k ≤ i) (h : (f ^ i) x = (f ^ k) x) :
    (f ^ (i - k)) x = x := by
  have : (f ^ k) ((f ^ (i - k)) x) = (f ^ k) x := by
    rw [← mul_apply, ← pow_add, Nat.add_sub_cancel' hki, h]
  exact (f ^ k).injective this

/-- 不同圈时，乘对换后 `y` 与 `x` 同圈。 -/
lemma sameCycle_mul_swap_of_not (hxy : ¬ f.SameCycle x y) : (f * swap x y).SameCycle y x := by
  classical
  have hP := exists_period f x
  set L := Nat.find hP with hL
  have hLpos : 0 < L := (Nat.find_spec hP).1
  have hLx : (f ^ L) x = x := (Nat.find_spec hP).2
  have hmin : ∀ i, 0 < i → i < L → (f ^ i) x ≠ x := by
    intro i hi hiL h
    exact Nat.find_min hP hiL ⟨hi, h⟩
  have claim : ∀ i, 1 ≤ i → i ≤ L → ((f * swap x y) ^ i) y = (f ^ i) x := by
    intro i hi hiL
    induction i with
    | zero => omega
    | succ i ih =>
      rcases Nat.eq_zero_or_pos i with rfl | hi0
      · simp
      · rw [pow_succ', mul_apply, ih hi0 (by omega), pow_succ', mul_apply (f := f)]
        apply mul_swap_apply_of_ne
        · exact hmin i hi0 (by omega)
        · intro h; exact hxy ⟨i, by simpa [zpow_natCast] using h⟩
  exact sameCycle_iff_nat.2 ⟨L, by rw [claim L hLpos le_rfl, hLx]⟩

/-- 同圈时，乘对换后 `x` 与 `y` 不再同圈。 -/
lemma not_sameCycle_mul_swap_of_sameCycle (hne : x ≠ y) (hxy : f.SameCycle x y) :
    ¬ (f * swap x y).SameCycle x y := by
  classical
  have hP := exists_period f x
  set L := Nat.find hP with hL
  have hLpos : 0 < L := (Nat.find_spec hP).1
  have hLx : (f ^ L) x = x := (Nat.find_spec hP).2
  have hmin : ∀ i, 0 < i → i < L → (f ^ i) x ≠ x := by
    intro i hi hiL h
    exact Nat.find_min hP hiL ⟨hi, h⟩
  have hperiod : ∀ q r : ℕ, (f ^ (L * q + r)) x = (f ^ r) x := by
    intro q r
    induction q with
    | zero => simp
    | succ q ih =>
      rw [show L * (q + 1) + r = L + (L * q + r) by ring, pow_add, mul_apply, ih]
      rw [← mul_apply, ← pow_add, add_comm, pow_add, mul_apply, hLx]
  obtain ⟨k0, hk0⟩ := sameCycle_iff_nat.1 hxy
  set k := k0 % L with hk
  have hky : (f ^ k) x = y := by
    rw [← hk0, ← hperiod (k0 / L) k, hk, Nat.div_add_mod]
  have hkL : k < L := Nat.mod_lt _ hLpos
  have hk0' : 0 < k := by
    rcases Nat.eq_zero_or_pos k with h | h
    · rw [h] at hky; simp at hky; exact absurd hky hne
    · exact h
  -- T = { f^i x | k < i ≤ L }
  have inv : ∀ n : ℕ, ∃ i, k < i ∧ i ≤ L ∧ ((f * swap x y) ^ n) x = (f ^ i) x := by
    intro n
    induction n with
    | zero => exact ⟨L, hkL, le_rfl, by simp [hLx]⟩
    | succ n ih =>
      obtain ⟨i, hki, hiL, hi⟩ := ih
      rw [pow_succ', mul_apply, hi]
      rcases lt_or_eq_of_le hiL with hiL' | rfl
      · refine ⟨i + 1, by omega, by omega, ?_⟩
        rw [mul_swap_apply_of_ne, pow_succ', mul_apply]
        · exact hmin i (by omega) hiL'
        · intro h
          rw [← hky] at h
          exact hmin (i - k) (by omega) (by omega) (pow_sub_apply_eq hki.le h)
      · refine ⟨k + 1, by omega, by omega, ?_⟩
        rw [hLx, mul_apply, swap_apply_left, ← hky, pow_succ', mul_apply]
  intro h
  obtain ⟨n, hn⟩ := sameCycle_iff_nat.1 h
  obtain ⟨i, hki, hiL, hi⟩ := inv n
  rw [hn, ← hky] at hi
  have := pow_sub_apply_eq hki.le hi.symm
  exact hmin (i - k) (by omega) (by omega) this

theorem numCycles_mul_swap_of_sameCycle (hne : x ≠ y) (h : f.SameCycle x y) :
    numCycles (f * swap x y) = numCycles f + 1 := by
  rw [numCycles_eq_card, numCycles_eq_card,
    card_classes (sameCycle_equivalence (f * swap x y)) x y,
    card_classes (sameCycle_equivalence f) x y,
    avoidClasses_congr (S := f.SameCycle) x y avoid_mul_swap_iff
      (fun z h1 h2 w => by
        have h1' := ((avoid_mul_swap_iff z).1 ⟨h1, h2⟩)
        exact sameCycle_mul_swap_iff_of_avoid h1'.1 h1'.2 w)]
  simp only [not_sameCycle_mul_swap_of_sameCycle hne h, h, ite_true, ite_false]

theorem numCycles_mul_swap_of_not_sameCycle (h : ¬ f.SameCycle x y) :
    numCycles (f * swap x y) + 1 = numCycles f := by
  rw [numCycles_eq_card, numCycles_eq_card,
    card_classes (sameCycle_equivalence (f * swap x y)) x y,
    card_classes (sameCycle_equivalence f) x y,
    avoidClasses_congr (S := f.SameCycle) x y avoid_mul_swap_iff
      (fun z h1 h2 w => by
        have h1' := ((avoid_mul_swap_iff z).1 ⟨h1, h2⟩)
        exact sameCycle_mul_swap_iff_of_avoid h1'.1 h1'.2 w)]
  simp only [(sameCycle_mul_swap_of_not h).symm, h, ite_true, ite_false]

/-- 不同圈时乘对换：新轨道关系 = 旧关系把 `x`、`y` 两圈合并。 -/
theorem sameCycle_mul_swap_iff_of_not (h : ¬ f.SameCycle x y) (z w : α) :
    (f * swap x y).SameCycle z w ↔
      f.SameCycle z w ∨ ((f.SameCycle z x ∨ f.SameCycle z y) ∧
        (f.SameCycle w x ∨ f.SameCycle w y)) := by
  have hxy' : (f * swap x y).SameCycle x y := (sameCycle_mul_swap_of_not h).symm
  -- 一个元素若在 f 下属于 x 或 y 的圈，则在 g 下与 x 同圈
  have toX : ∀ u, (f.SameCycle u x ∨ f.SameCycle u y) → (f * swap x y).SameCycle u x := by
    intro u hu
    by_contra hcon
    have hcy : ¬ (f * swap x y).SameCycle u y := fun h' => hcon (h'.trans hxy'.symm)
    have := (avoid_mul_swap_iff u).1 ⟨hcon, hcy⟩
    rcases hu with hu | hu
    · exact this.1 hu
    · exact this.2 hu
  constructor
  · intro hzw
    by_cases hz : f.SameCycle z x ∨ f.SameCycle z y
    · right
      refine ⟨hz, ?_⟩
      by_contra hw
      push Not at hw
      have hw' := (avoid_mul_swap_iff w).2 hw
      exact hw'.1 (hzw.symm.trans (toX z hz))
    · left
      push Not at hz
      exact (sameCycle_mul_swap_iff_of_avoid hz.1 hz.2 w).1 hzw
  · rintro (hzw | ⟨hz, hw⟩)
    · by_cases hz : f.SameCycle z x ∨ f.SameCycle z y
      · have hw : f.SameCycle w x ∨ f.SameCycle w y := by
          rcases hz with hz | hz
          · exact Or.inl (hzw.symm.trans hz)
          · exact Or.inr (hzw.symm.trans hz)
        exact (toX z hz).trans (toX w hw).symm
      · push Not at hz
        exact (sameCycle_mul_swap_iff_of_avoid hz.1 hz.2 w).2 hzw
    · exact (toX z hz).trans (toX w hw).symm

end Perm

end GNW
