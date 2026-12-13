module

public import GNW.TorusFamilyDefs

@[expose] public section

/-!
# 圈组分解成圈（GNW/TorusFamily.lean 第一部分的证明）

`famNext` 在圈组 `A` 上是置换（有公共周期 `N`），圈 = 轨道。本文件证明：

* 圈两两不交、点不交、并为 `A`；若干个圈的并仍是圈组，且它的圈恰是这些圈（`famCycles_sup`）。
* 每个圈是单个圈（`IsCyc`）；反向圈组的圈是各圈的反向（`famCycles_reverse`）。
* 类按圈相加（`cls_sup_famCycles`、`cls_eq_sum_famCycles_aux`）。
* `IsCyc` 的圈上任两半边可由 `famNext` 互达；单个圈的类属于 `famW`；
  圈组的类属于 `famW` 生成的加法子群。
-/

open Equiv Function

set_option linter.unusedSectionVars false

namespace GNW

namespace CMap

variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D}

namespace IsFamily

variable {A : Finset D} (hA : M.IsFamily A)
include hA

lemma famNext_exists {d : D} (hd : d ∈ A) : ∃ e ∈ A, M.vert e = M.head d :=
  (hA.exists_head_iff (M.head d)).1 ⟨d, hd, rfl⟩

lemma famNext_spec {d : D} (hd : d ∈ A) :
    M.famNext A d ∈ A ∧ M.vert (M.famNext A d) = M.head d := by
  have h := hA.famNext_exists hd
  unfold famNext
  rw [dif_pos h]
  exact Classical.choose_spec h

lemma famNext_mem {d : D} (hd : d ∈ A) : M.famNext A d ∈ A := (hA.famNext_spec hd).1

lemma vert_famNext {d : D} (hd : d ∈ A) : M.vert (M.famNext A d) = M.head d :=
  (hA.famNext_spec hd).2

lemma famNext_eq_of {d e : D} (hd : d ∈ A) (he : e ∈ A) (h : M.vert e = M.head d) :
    M.famNext A d = e :=
  hA.out_unique (hA.famNext_mem hd) he ((hA.vert_famNext hd).trans h.symm)

lemma famNext_inj {d d' : D} (hd : d ∈ A) (hd' : d' ∈ A)
    (h : M.famNext A d = M.famNext A d') : d = d' :=
  hA.in_unique hd hd' (by rw [← hA.vert_famNext hd, ← hA.vert_famNext hd', h])

lemma famNext_iterate_mem {d : D} (hd : d ∈ A) (k : ℕ) : (M.famNext A)^[k] d ∈ A := by
  induction k with
  | zero => simpa using hd
  | succ k ih => rw [Function.iterate_succ_apply']; exact hA.famNext_mem ih

/-- `famNext` 在 `A` 上有公共周期。 -/
lemma famNext_exists_period : ∃ N, 0 < N ∧ ∀ d ∈ A, (M.famNext A)^[N] d = d := by
  classical
  let g : D → D := fun d => if d ∈ A then M.famNext A d else d
  have hg : Injective g := by
    intro x y hxy
    by_cases hx : x ∈ A <;> by_cases hy : y ∈ A
    · simp only [g, if_pos hx, if_pos hy] at hxy
      exact hA.famNext_inj hx hy hxy
    · simp only [g, if_pos hx, if_neg hy] at hxy
      exact absurd (hxy ▸ hA.famNext_mem hx) hy
    · simp only [g, if_neg hx, if_pos hy] at hxy
      exact absurd (hxy.symm ▸ hA.famNext_mem hy) hx
    · simpa only [g, if_neg hx, if_neg hy] using hxy
  let π : Perm D := Equiv.ofBijective g (Finite.injective_iff_bijective.mp hg)
  have hπ : ∀ d ∈ A, ∀ k : ℕ, (π ^ k) d = (M.famNext A)^[k] d := by
    intro d hd k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', Perm.mul_apply, ih, Function.iterate_succ_apply']
      show g _ = _
      simp only [g, if_pos (hA.famNext_iterate_mem hd k)]
  refine ⟨orderOf π, orderOf_pos π, fun d hd => ?_⟩
  rw [← hπ d hd, pow_orderOf_eq_one, Perm.one_apply]

lemma famNext_iterate_mul_period {N : ℕ} (hN : ∀ d ∈ A, (M.famNext A)^[N] d = d) {d : D} (hd : d ∈ A)
    (k : ℕ) : (M.famNext A)^[N * k] d = d := by
  have : IsPeriodicPt (M.famNext A) N d := hN d hd
  exact (this.mul_const k).eq

/-- 可达关系对称。 -/
lemma famNext_iterate_symm {d e : D} (hd : d ∈ A) {k : ℕ} (h : (M.famNext A)^[k] d = e) :
    ∃ j : ℕ, (M.famNext A)^[j] e = d := by
  obtain ⟨N, hN, hper⟩ := hA.famNext_exists_period
  refine ⟨N * k - k, ?_⟩
  rw [← h, ← Function.iterate_add_apply, Nat.sub_add_cancel (Nat.le_mul_of_pos_left k hN)]
  exact hA.famNext_iterate_mul_period hper hd k

omit hA in
lemma mem_famCycle {d e : D} :
    e ∈ M.famCycle A d ↔ e ∈ A ∧ ∃ k : ℕ, (M.famNext A)^[k] d = e := by
  classical
  simp only [famCycle, Finset.mem_filter]

omit hA in
lemma famCycle_subset (d : D) : M.famCycle A d ⊆ A := by
  intro e he
  exact (mem_famCycle.1 he).1

omit hA in
lemma self_mem_famCycle {d : D} (hd : d ∈ A) : d ∈ M.famCycle A d :=
  mem_famCycle.2 ⟨hd, 0, rfl⟩

lemma famNext_mem_famCycle {d e : D} (he : e ∈ M.famCycle A d) :
    M.famNext A e ∈ M.famCycle A d := by
  obtain ⟨heA, k, hk⟩ := mem_famCycle.1 he
  refine mem_famCycle.2 ⟨hA.famNext_mem heA, k + 1, ?_⟩
  rw [Function.iterate_succ_apply', hk]

lemma famCycle_eq_of_mem {d e : D} (hd : d ∈ A) (he : e ∈ M.famCycle A d) :
    M.famCycle A e = M.famCycle A d := by
  obtain ⟨heA, k, hk⟩ := mem_famCycle.1 he
  obtain ⟨j, hj⟩ := hA.famNext_iterate_symm hd hk
  ext x
  simp only [mem_famCycle]
  constructor
  · rintro ⟨hx, i, hi⟩
    exact ⟨hx, i + k, by rw [Function.iterate_add_apply, hk, hi]⟩
  · rintro ⟨hx, i, hi⟩
    exact ⟨hx, i + j, by rw [Function.iterate_add_apply, hj, hi]⟩

omit hA in
lemma mem_famCycles_iff {C : Finset D} : C ∈ M.famCycles A ↔ ∃ d ∈ A, M.famCycle A d = C := by
  unfold famCycles
  exact Finset.mem_image

lemma famCycles_disjoint_aux {C C' : Finset D} (hC : C ∈ M.famCycles A)
    (hC' : C' ∈ M.famCycles A) (hne : C ≠ C') : Disjoint C C' := by
  obtain ⟨d, hd, rfl⟩ := mem_famCycles_iff.1 hC
  obtain ⟨d', hd', rfl⟩ := mem_famCycles_iff.1 hC'
  rw [Finset.disjoint_left]
  intro x hx hx'
  apply hne
  rw [← hA.famCycle_eq_of_mem hd hx, hA.famCycle_eq_of_mem hd' hx']

lemma famCycles_vertex_disjoint_aux {C C' : Finset D} (hC : C ∈ M.famCycles A)
    (hC' : C' ∈ M.famCycles A) (hne : C ≠ C') :
    ∀ d ∈ C, ∀ d' ∈ C', M.vert d ≠ M.vert d' := by
  intro d hd d' hd' hv
  obtain ⟨c, -, rfl⟩ := mem_famCycles_iff.1 hC
  obtain ⟨c', -, rfl⟩ := mem_famCycles_iff.1 hC'
  have e : d = d' := hA.out_unique (famCycle_subset c hd) (famCycle_subset c' hd') hv
  subst e
  exact Finset.disjoint_left.1 (hA.famCycles_disjoint_aux hC hC' hne) hd hd'

lemma famCycles_mem_sup {s : Finset (Finset D)} {x : D} :
    x ∈ s.sup id ↔ ∃ C ∈ s, x ∈ C := by
  simp [Finset.mem_sup]

omit hA in
lemma famCycles_sup_subset {s : Finset (Finset D)} (hs : s ⊆ M.famCycles A) : s.sup id ⊆ A := by
  intro x hx
  simp only [Finset.mem_sup, id] at hx
  obtain ⟨C, hC, hxC⟩ := hx
  obtain ⟨d, -, rfl⟩ := mem_famCycles_iff.1 (hs hC)
  exact famCycle_subset d hxC

lemma sup_famCycles_aux : (M.famCycles A).sup id = A := by
  apply Finset.Subset.antisymm (famCycles_sup_subset (Finset.Subset.refl _))
  intro d hd
  simp only [Finset.mem_sup, id]
  exact ⟨M.famCycle A d, mem_famCycles_iff.2 ⟨d, hd, rfl⟩, self_mem_famCycle hd⟩

/-- `A` 中对 `famNext` 封闭的子集仍是圈组。 -/
lemma famNext_closed_isFamily {B : Finset D} (hBA : B ⊆ A) (hcl : ∀ x ∈ B, M.famNext A x ∈ B) :
    M.IsFamily B := by
  have hout : ∀ v, (B.filter fun d => M.vert d = v).card ≤ 1 := fun v =>
    (Finset.card_le_card (Finset.filter_subset_filter _ hBA)).trans (hA.out_le v)
  have hle : ∀ v, (B.filter fun d => M.head d = v).card ≤ (B.filter fun d => M.vert d = v).card := by
    intro v
    apply Finset.card_le_card_of_injOn (M.famNext A)
    · intro x hx
      have hx' := Finset.mem_filter.1 hx
      exact Finset.mem_filter.2 ⟨hcl x hx'.1, (hA.vert_famNext (hBA hx'.1)).trans hx'.2⟩
    · intro x hx y hy hxy
      exact hA.famNext_inj (hBA (Finset.mem_filter.1 hx).1) (hBA (Finset.mem_filter.1 hy).1) hxy
  have hsum : ∑ v, (B.filter fun d => M.head d = v).card =
      ∑ v, (B.filter fun d => M.vert d = v).card := by
    rw [← Finset.card_eq_sum_card_fiberwise (fun x _ => Finset.mem_univ (M.head x)),
      ← Finset.card_eq_sum_card_fiberwise (fun x _ => Finset.mem_univ (M.vert x))]
  have heq := (Finset.sum_eq_sum_iff_of_le (fun v _ => hle v)).1 hsum
  exact ⟨hout, fun v => heq v (Finset.mem_univ v), fun d hd hαd => hA.α_not_mem d (hBA hd) (hBA hαd)⟩

lemma famNext_sup_closed {s : Finset (Finset D)} (hs : s ⊆ M.famCycles A) :
    ∀ x ∈ s.sup id, M.famNext A x ∈ s.sup id := by
  intro x hx
  simp only [Finset.mem_sup, id] at hx ⊢
  obtain ⟨C, hC, hxC⟩ := hx
  obtain ⟨d, -, rfl⟩ := mem_famCycles_iff.1 (hs hC)
  exact ⟨_, hC, hA.famNext_mem_famCycle hxC⟩

lemma sup_subset_aux (s : Finset (Finset D)) (hs : s ⊆ M.famCycles A) :
    M.IsFamily (s.sup id) :=
  hA.famNext_closed_isFamily (famCycles_sup_subset hs) (hA.famNext_sup_closed hs)

/-- 子圈组上的 `famNext` 与 `A` 上的相同。 -/
lemma famNext_of_subset {B : Finset D} (hB : M.IsFamily B) (hBA : B ⊆ A) {x : D} (hx : x ∈ B) :
    M.famNext B x = M.famNext A x :=
  hA.out_unique (hBA (hB.famNext_mem hx)) (hA.famNext_mem (hBA hx))
    ((hB.vert_famNext hx).trans (hA.vert_famNext (hBA hx)).symm)

lemma famNext_iterate_of_subset {B : Finset D} (hB : M.IsFamily B) (hBA : B ⊆ A) {x : D} (hx : x ∈ B)
    (k : ℕ) : (M.famNext B)^[k] x = (M.famNext A)^[k] x := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih,
      hA.famNext_of_subset hB hBA (ih ▸ hB.famNext_iterate_mem hx k)]

/-- 若干个圈之并的圈恰是这些圈。 -/
lemma famCycles_sup {s : Finset (Finset D)} (hs : s ⊆ M.famCycles A) :
    M.famCycles (s.sup id) = s := by
  set B := s.sup id with hBdef
  have hB : M.IsFamily B := hA.sup_subset_aux s hs
  have hBA : B ⊆ A := famCycles_sup_subset hs
  -- `B` 中半边所在的圈
  have hcyc : ∀ x ∈ B, M.famCycle B x = M.famCycle A x := by
    intro x hx
    have hsub : M.famCycle A x ⊆ B := by
      simp only [hBdef, Finset.mem_sup, id] at hx
      obtain ⟨C, hC, hxC⟩ := hx
      obtain ⟨d, hd, rfl⟩ := mem_famCycles_iff.1 (hs hC)
      rw [hA.famCycle_eq_of_mem hd hxC]
      intro y hy
      simp only [hBdef, Finset.mem_sup, id]
      exact ⟨_, hC, hy⟩
    ext e
    simp only [mem_famCycle, hA.famNext_iterate_of_subset hB hBA hx]
    constructor
    · rintro ⟨he, k, hk⟩; exact ⟨hBA he, k, hk⟩
    · rintro ⟨he, k, hk⟩; exact ⟨hsub (mem_famCycle.2 ⟨he, k, hk⟩), k, hk⟩
  ext C
  rw [mem_famCycles_iff]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [hcyc x hx]
    simp only [hBdef, Finset.mem_sup, id] at hx
    obtain ⟨C', hC', hxC'⟩ := hx
    obtain ⟨d, hd, rfl⟩ := mem_famCycles_iff.1 (hs hC')
    rw [hA.famCycle_eq_of_mem hd hxC']
    exact hC'
  · intro hC
    obtain ⟨d, hd, rfl⟩ := mem_famCycles_iff.1 (hs hC)
    have hdB : d ∈ B := by
      simp only [hBdef, Finset.mem_sup, id]
      exact ⟨_, hC, self_mem_famCycle hd⟩
    exact ⟨d, hdB, hcyc d hdB⟩

lemma mem_famCycles_aux {C : Finset D} (hC : C ∈ M.famCycles A) : M.IsCyc C ∧ C ⊆ A := by
  have hs : ({C} : Finset (Finset D)) ⊆ M.famCycles A := Finset.singleton_subset_iff.2 hC
  have h1 := hA.sup_subset_aux _ hs
  have h2 := hA.famCycles_sup hs
  simp only [Finset.sup_singleton, id] at h1 h2
  obtain ⟨d, hd, rfl⟩ := mem_famCycles_iff.1 hC
  exact ⟨⟨h1, ⟨d, self_mem_famCycle hd⟩, h2⟩, famCycle_subset d⟩

/-! ### 反向 -/

lemma famImageα_aux : M.IsFamily (A.image M.α) := by
  have hαinj : Injective M.α := M.α.injective
  have hcard : ∀ (p : D → Prop) [DecidablePred p],
      ((A.image M.α).filter p).card = (A.filter fun d => p (M.α d)).card := by
    intro p _
    rw [Finset.filter_image, Finset.card_image_of_injective _ hαinj]
  refine ⟨fun v => ?_, fun v => ?_, fun d hd hαd => ?_⟩
  · rw [hcard]
    have : (A.filter fun d => M.vert (M.α d) = v) = A.filter fun d => M.head d = v := rfl
    rw [this]
    exact hA.in_le v
  · rw [hcard, hcard]
    have e1 : (A.filter fun d => M.head (M.α d) = v) = A.filter fun d => M.vert d = v := by
      simp [head]
    have e2 : (A.filter fun d => M.vert (M.α d) = v) = A.filter fun d => M.head d = v := rfl
    rw [e1, e2, hA.in_eq_out v]
  · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hd
    obtain ⟨y, hy, hyx⟩ := Finset.mem_image.1 hαd
    rw [M.α_α'] at hyx
    -- `α y = x`
    exact hA.α_not_mem y hy (hyx ▸ hx)

lemma famBalanced_aux : M.Balanced A := fun v => (hA.in_eq_out v).symm

/-- 反向圈组的后继。 -/
lemma famNext_reverse {N : ℕ} (hN0 : 0 < N) (hN : ∀ d ∈ A, (M.famNext A)^[N] d = d) {x : D}
    (hx : x ∈ A) :
    M.famNext (A.image M.α) (M.α x) = M.α ((M.famNext A)^[N - 1] x) := by
  apply hA.famImageα_aux.famNext_eq_of (Finset.mem_image_of_mem _ hx)
    (Finset.mem_image_of_mem _ (hA.famNext_iterate_mem hx _))
  -- `vert (α y) = head y = vert (famNext y) = vert x`
  show M.vert (M.α ((M.famNext A)^[N - 1] x)) = M.vert (M.α (M.α x))
  rw [M.α_α']
  show M.head ((M.famNext A)^[N - 1] x) = M.vert x
  rw [← hA.vert_famNext (hA.famNext_iterate_mem hx _), ← Function.iterate_succ_apply' (M.famNext A),
    Nat.succ_eq_add_one, Nat.sub_add_cancel hN0, hN x hx]

lemma famNext_iterate_reverse {N : ℕ} (hN0 : 0 < N) (hN : ∀ d ∈ A, (M.famNext A)^[N] d = d) {x : D}
    (hx : x ∈ A) (k : ℕ) :
    (M.famNext (A.image M.α))^[k] (M.α x) = M.α ((M.famNext A)^[(N - 1) * k] x) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, hA.famNext_reverse hN0 hN (hA.famNext_iterate_mem hx _),
      ← Function.iterate_add_apply, Nat.mul_succ, Nat.add_comm]

lemma famCycle_reverse {x : D} (hx : x ∈ A) :
    M.famCycle (A.image M.α) (M.α x) = (M.famCycle A x).image M.α := by
  obtain ⟨N, hN0, hN⟩ := hA.famNext_exists_period
  have hA' := hA.famImageα_aux
  ext e
  constructor
  · intro he
    obtain ⟨-, k, rfl⟩ := mem_famCycle.1 he
    rw [hA.famNext_iterate_reverse hN0 hN hx]
    exact Finset.mem_image_of_mem _ (mem_famCycle.2 ⟨hA.famNext_iterate_mem hx _, _, rfl⟩)
  · intro he
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 he
    obtain ⟨hyA, k, rfl⟩ := mem_famCycle.1 hy
    have hyA' : M.α ((M.famNext A)^[k] x) ∈ A.image M.α := Finset.mem_image_of_mem _ hyA
    have hxy : M.α x ∈ M.famCycle (A.image M.α) (M.α ((M.famNext A)^[k] x)) := by
      refine mem_famCycle.2 ⟨Finset.mem_image_of_mem _ hx, k, ?_⟩
      rw [hA.famNext_iterate_reverse hN0 hN hyA, ← Function.iterate_add_apply]
      congr 1
      have : (N - 1) * k + k = N * k := by
        rcases N with _ | N
        · omega
        · simp only [Nat.add_sub_cancel]; ring
      rw [this, hA.famNext_iterate_mul_period hN hx k]
    rw [hA'.famCycle_eq_of_mem hyA' hxy]
    exact self_mem_famCycle hyA'

lemma famCycles_reverse :
    M.famCycles (A.image M.α) = (M.famCycles A).image (Finset.image M.α) := by
  unfold famCycles
  rw [Finset.image_image, Finset.image_image]
  apply Finset.image_congr
  intro x hx
  exact hA.famCycle_reverse hx

end IsFamily

/-! ## 类 -/

namespace TorusCoords

variable {τ : M.TorusCoords}

lemma cls_sup_famCycles {A : Finset D} (hA : M.IsFamily A) {s : Finset (Finset D)}
    (hs : s ⊆ M.famCycles A) : τ.cls (s.sup id) = ∑ C ∈ s, τ.cls C := by
  unfold cls
  rw [Finset.sup_eq_biUnion, Finset.sum_biUnion]
  · rfl
  · intro C hC C' hC' hne
    exact hA.famCycles_disjoint_aux (hs hC) (hs hC') hne

lemma cls_eq_sum_famCycles_aux {A : Finset D} (hA : M.IsFamily A) :
    τ.cls A = ∑ C ∈ M.famCycles A, τ.cls C := by
  conv_lhs => rw [← hA.sup_famCycles_aux]
  exact cls_sup_famCycles hA (Finset.Subset.refl _)

lemma cls_famImageα_aux (A : Finset D) : τ.cls (A.image M.α) = - τ.cls A := by
  unfold cls
  rw [Finset.sum_image (fun x _ y _ h => M.α.injective h), ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun d _ => τ.ω_α d

lemma mem_famW_aux {X : ℤ × ℤ} : X ∈ famW τ ↔ ∃ A, IsParFamily τ A ∧ τ.cls A = X := by
  unfold famW
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]

end TorusCoords

/-! ## 单个圈 -/

namespace IsCyc

variable {C : Finset D} (hC : M.IsCyc C)
include hC

lemma isFamily : M.IsFamily C := hC.1

lemma nonempty : C.Nonempty := hC.2.1

lemma famCycles_eq : M.famCycles C = {C} := hC.2.2

lemma famCycle_eq {d : D} (hd : d ∈ C) : M.famCycle C d = C := by
  have : M.famCycle C d ∈ M.famCycles C := IsFamily.mem_famCycles_iff.2 ⟨d, hd, rfl⟩
  rw [hC.famCycles_eq] at this
  exact Finset.mem_singleton.1 this

/-- 圈上任两半边可由 `famNext` 互达。 -/
lemma exists_iterate {d e : D} (hd : d ∈ C) (he : e ∈ C) : ∃ k : ℕ, (M.famNext C)^[k] d = e := by
  rw [← hC.famCycle_eq hd] at he
  exact (IsFamily.mem_famCycle.1 he).2

lemma isParFamily (τ : M.TorusCoords) : τ.IsParFamily C := by
  refine ⟨hC.isFamily, fun C₁ h₁ C₂ h₂ => ?_⟩
  rw [hC.famCycles_eq, Finset.mem_singleton] at h₁ h₂
  rw [h₁, h₂]

lemma cls_mem_famW (τ : M.TorusCoords) : τ.cls C ∈ τ.famW :=
  TorusCoords.mem_famW_aux.2 ⟨C, hC.isParFamily τ, rfl⟩

end IsCyc

/-- 圈组的类属于 `famW` 生成的加法子群。 -/
lemma IsFamily.cls_mem_closure_famW {A : Finset D} (hA : M.IsFamily A) (τ : M.TorusCoords) :
    τ.cls A ∈ AddSubgroup.closure (τ.famW : Set (ℤ × ℤ)) := by
  rw [TorusCoords.cls_eq_sum_famCycles_aux hA]
  refine AddSubgroup.sum_mem _ fun C hC => AddSubgroup.subset_closure ?_
  exact (hA.mem_famCycles_aux hC).1.cls_mem_famW τ

end CMap

end GNW
