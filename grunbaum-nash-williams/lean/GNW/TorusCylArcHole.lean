module

public import GNW.TorusCylBasic

@[expose] public section

/-!
# 截弧：洞的边界闭链与按顶点展开的交数（GNW/TorusCylArc.lean 用）

`Z = S.cut`，`S.holeSet`：`Z` 中洞 `S.hIn` 的全部半边。

* `holeSet_balanced`：它在 `M` 中平衡（`Z` 的面在 `M` 中是闭途径）。
* `cls_holeSet`：它的类就是 `curveCls S`。
* `flow_holeSet_σ`：`flow holeSet (σ x) = W x - W (σ x)`，`W = holeInd + inSec`。
* `crossing_holeSet`：任何曲线 `S'` 与它的交数按 `S'` 的顶点展开。
-/

open Equiv Function

set_option linter.unusedSectionVars false

namespace GNW.CMap

variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D}

namespace VFCurve

variable {n : ℕ} (S : M.VFCurve n)

/-- `Z = S.cut` 中洞 `hIn` 的全部半边。 -/
noncomputable def holeSet : Finset D := Finset.univ.filter fun d => S.cut.face d = S.hIn

open Classical in
/-- 半边在 `S` 的某个扇区里时为 `1`，否则为 `0`。 -/
noncomputable def inSec (x : D) : ℤ := if ∃ i, x ∈ S.sector i then 1 else 0

/-- 角 `x`（在 `Z` 中所在的面是 `Z.face (α x)`）挨着洞 `hIn` 时为 `1`，否则为 `0`。 -/
noncomputable def holeInd (x : D) : ℤ := if S.cut.face (M.α x) = S.hIn then 1 else 0

variable {S}

/-! ### 辅助引理 -/

lemma mem_holeSet {d : D} : d ∈ S.holeSet ↔ S.cut.face d = S.hIn := by
  unfold holeSet
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

lemma ind_holeSet (d : D) :
    (if d ∈ S.holeSet then (1 : ℤ) else 0) = if S.cut.face d = S.hIn then 1 else 0 := by
  by_cases h : S.cut.face d = S.hIn
  · rw [if_pos (mem_holeSet.2 h), if_pos h]
  · rw [if_neg (fun h' => h (mem_holeSet.1 h')), if_neg h]

lemma inSec_eq_one {x : D} (h : ∃ i, x ∈ S.sector i) : S.inSec x = 1 := by
  rw [inSec, if_pos h]

lemma inSec_eq_zero {x : D} (h : ¬ ∃ i, x ∈ S.sector i) : S.inSec x = 0 := by
  rw [inSec, if_neg h]

/-- `Z.φ d` 的原顶点是 `d` 的头。 -/
lemma vert_cut_φ (d : D) : M.vert (S.cut.φ d) = M.head d :=
  vert_eq_of_cut_vert_eq (S.cut.vert_σ (M.α d))

lemma face_α_inC_eq_hIn (hS : S.IsSimple) (i : Fin (n + 1)) :
    S.cut.face (M.α (S.inC i)) = S.hIn :=
  (S.cut.cornerFace_eq (S.inC i)).symm.trans (cut_cornerFace_inC hS i 0)

lemma face_α_outC_ne_hIn (hS : S.IsSimple) (i : Fin (n + 1)) :
    S.cut.face (M.α (S.outC i)) ≠ S.hIn := fun h =>
  cut_cornerFace_inC_ne_outC hS 0 i (h.symm.trans (S.cut.cornerFace_eq (S.outC i)).symm)

lemma face_σ_outC_eq_hIn (hS : S.IsSimple) (i : Fin (n + 1)) :
    S.cut.face (M.σ (S.outC i)) = S.hIn :=
  (cut_cornerFace_inC_eq_face hS i).symm.trans (cut_cornerFace_inC hS i 0)

lemma face_σ_inC_ne_hIn (hS : S.IsSimple) (i : Fin (n + 1)) :
    S.cut.face (M.σ (S.inC i)) ≠ S.hIn := fun h =>
  cut_cornerFace_inC_ne_outC hS 0 i ((cut_cornerFace_outC_eq_face hS i).trans h).symm

lemma inC_not_mem_sector' (hS : S.IsSimple) (i j : Fin (n + 1)) : S.inC i ∉ S.sector j := by
  intro h
  have hv : S.vertex i = S.vertex j := mem_sector_vert h
  have hij : i = j := hS.1 hv
  subst hij
  exact inC_not_mem_sector i h

lemma σ_inC_mem_sector (i : Fin (n + 1)) : M.σ (S.inC i) ∈ S.sector i := by
  simpa using pow_mem_sector (S := S) (i := i) (t := 1) one_pos (S.sectorLen_pos i)

lemma σ_outC_not_mem_sector (hS : S.IsSimple) (i j : Fin (n + 1)) :
    M.σ (S.outC i) ∉ S.sector j := by
  intro h
  have hv := mem_sector_vert h
  rw [M.vert_σ, vert_outC] at hv
  have hij : i = j := hS.1 hv
  subst hij
  unfold VFCurve.sector at h
  obtain ⟨t, ht, hteq⟩ := Finset.mem_image.1 h
  rw [Finset.mem_range] at ht
  have h2 : (M.σ ^ (S.sectorLen i - t)) (S.inC i) = S.inC i := by
    apply (M.σ ^ (t + 1)).injective
    rw [hteq, ← Perm.mul_apply, ← pow_add,
      show t + 1 + (S.sectorLen i - t) = S.sectorLen i + 1 by omega,
      pow_succ' M.σ (S.sectorLen i), Perm.mul_apply, S.pow_sectorLen i]
  exact pow_inC_ne_inC (S := S) (by omega) (by omega) h2

lemma mem_sector_of_σ_mem {i : Fin (n + 1)} {x : D} (h : M.σ x ∈ S.sector i)
    (hx : x ≠ S.inC i) : x ∈ S.sector i := by
  unfold VFCurve.sector at h
  obtain ⟨t, ht, hteq⟩ := Finset.mem_image.1 h
  rw [Finset.mem_range] at ht
  rcases Nat.eq_zero_or_pos t with rfl | htpos
  · have h1 : S.inC i = x := by simpa using hteq
    exact absurd h1.symm hx
  · have h1 : (M.σ ^ t) (S.inC i) = x := by
      apply M.σ.injective
      rw [← hteq, pow_succ', Perm.mul_apply]
    rw [← h1]
    exact pow_mem_sector htpos (by omega)

lemma inSec_σ_of_ne (hS : S.IsSimple) {x : D} (hx : ∀ i, x ≠ S.inC i ∧ x ≠ S.outC i) :
    S.inSec (M.σ x) = S.inSec x := by
  have key : (∃ i, M.σ x ∈ S.sector i) ↔ ∃ i, x ∈ S.sector i := by
    constructor
    · rintro ⟨i, hi⟩
      exact ⟨i, mem_sector_of_σ_mem hi (hx i).1⟩
    · rintro ⟨i, hi⟩
      refine ⟨i, ?_⟩
      have h1 := cut_σ_mem_sector hS hi
      rwa [cut_σ_of_ne hx] at h1
  by_cases h : ∃ i, x ∈ S.sector i
  · rw [inSec_eq_one h, inSec_eq_one (key.2 h)]
  · rw [inSec_eq_zero h, inSec_eq_zero (fun h' => h (key.1 h'))]

/-! ### 四条结论 -/

/-- 洞的半边在 `M` 中平衡。 -/
theorem holeSet_balanced (hS : S.IsSimple) : M.Balanced S.holeSet := by
  intro v
  symm
  apply Finset.card_nbij' S.cut.φ S.cut.φ.symm
  · intro d hd
    simp only [Finset.coe_filter, Set.mem_setOf_eq, mem_holeSet] at hd ⊢
    exact ⟨by rw [S.cut.face_φ]; exact hd.1, by rw [vert_cut_φ]; exact hd.2⟩
  · intro e he
    simp only [Finset.coe_filter, Set.mem_setOf_eq, mem_holeSet] at he ⊢
    have h1 : S.cut.φ (S.cut.φ.symm e) = e := S.cut.φ.apply_symm_apply e
    refine ⟨?_, ?_⟩
    · rw [← S.cut.face_φ (S.cut.φ.symm e), h1]; exact he.1
    · rw [← vert_cut_φ (S := S), h1]; exact he.2
  · intro d _
    exact S.cut.φ.symm_apply_apply d
  · intro e _
    exact S.cut.φ.apply_symm_apply e

/-- 洞的半边的类是 `curveCls S`。 -/
theorem cls_holeSet (hS : S.IsSimple) (τ : M.TorusCoords) : τ.cls S.holeSet = τ.curveCls S := by
  obtain ⟨G, hG⟩ := τ.exists_facePotential
  rw [τ.curveCls_eq_radSum S hG]
  have hperm : ∑ d ∈ S.holeSet, G (S.cut.φ d) = ∑ d ∈ S.holeSet, G d :=
    Finset.sum_equiv S.cut.φ (fun d => by simp only [mem_holeSet, S.cut.face_φ])
      (fun d _ => rfl)
  have hω : τ.cls S.holeSet = ∑ d ∈ S.holeSet, (G (M.φ d) - G (S.cut.φ d)) := by
    unfold TorusCoords.cls
    rw [Finset.sum_sub_distrib, hperm, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [hG]
    abel
  rw [hω]
  have hsub : (Finset.univ.image fun i => M.α (S.inC i)) ⊆ S.holeSet := by
    intro d hd
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hd
    exact mem_holeSet.2 (face_α_inC_eq_hIn hS i)
  have hzero : ∀ d ∈ S.holeSet, d ∉ (Finset.univ.image fun i => M.α (S.inC i)) →
      G (M.φ d) - G (S.cut.φ d) = 0 := by
    intro d hd hnot
    have hne : ∀ i, M.α d ≠ S.inC i ∧ M.α d ≠ S.outC i := by
      intro i
      refine ⟨fun h => hnot (Finset.mem_image.2 ⟨i, Finset.mem_univ _, ?_⟩), fun h => ?_⟩
      · show M.α (S.inC i) = d
        rw [← h, α_α']
      · apply face_α_outC_ne_hIn hS i
        rw [← h, α_α']
        exact mem_holeSet.1 hd
    rw [cut_φ_of_ne hne, sub_self]
  have hinj : Set.InjOn (fun i => M.α (S.inC i)) (Finset.univ : Finset (Fin (n + 1))) :=
    fun i _ j _ h => inC_injective hS (M.α.injective h)
  rw [← Finset.sum_subset hsub hzero, Finset.sum_image hinj]
  unfold VFCurve.radSum
  refine Finset.sum_congr rfl fun i _ => ?_
  dsimp only
  rw [cut_φ_α_inC hS i]
  simp only [φ_apply, α_α']
  abel

/-- 绕顶点转过 `σ x` 时洞闭链的流量。 -/
theorem flow_holeSet_σ (hS : S.IsSimple) (x : D) :
    M.flow S.holeSet (M.σ x) = (S.holeInd x + S.inSec x) - (S.holeInd (M.σ x) + S.inSec (M.σ x)) := by
  have hflow : M.flow S.holeSet (M.σ x) =
      (if S.cut.face (M.σ x) = S.hIn then 1 else 0) - S.holeInd (M.σ x) := by
    show (if M.σ x ∈ S.holeSet then (1 : ℤ) else 0) - (if M.α (M.σ x) ∈ S.holeSet then 1 else 0) =
      (if S.cut.face (M.σ x) = S.hIn then 1 else 0) -
        (if S.cut.face (M.α (M.σ x)) = S.hIn then 1 else 0)
    rw [ind_holeSet, ind_holeSet]
  have hI : ∀ y, S.holeInd y = if S.cut.face (M.α y) = S.hIn then 1 else 0 := fun y => rfl
  have key : (if S.cut.face (M.σ x) = S.hIn then (1 : ℤ) else 0) =
      S.holeInd x + S.inSec x - S.inSec (M.σ x) := by
    by_cases hin : ∃ i, x = S.inC i
    · obtain ⟨i, rfl⟩ := hin
      rw [if_neg (face_σ_inC_ne_hIn hS i), hI, if_pos (face_α_inC_eq_hIn hS i),
        inSec_eq_zero (fun ⟨j, hj⟩ => inC_not_mem_sector' hS i j hj),
        inSec_eq_one ⟨i, σ_inC_mem_sector i⟩] <;> norm_num
    by_cases hout : ∃ i, x = S.outC i
    · obtain ⟨i, rfl⟩ := hout
      rw [if_pos (face_σ_outC_eq_hIn hS i), hI, if_neg (face_α_outC_ne_hIn hS i),
        inSec_eq_one ⟨i, outC_mem_sector (S := S) i⟩,
        inSec_eq_zero (fun ⟨j, hj⟩ => σ_outC_not_mem_sector hS i j hj)] <;> norm_num
    push_neg at hin hout
    have hx : ∀ i, x ≠ S.inC i ∧ x ≠ S.outC i := fun i => ⟨hin i, hout i⟩
    have hf : S.cut.face (M.σ x) = S.cut.face (M.α x) := by
      rw [← cut_σ_of_ne hx]
      exact S.cut.cornerFace_eq x
    rw [inSec_σ_of_ne hS hx, hf, hI]
    ring
  rw [hflow, key]
  ring

/-- 任何曲线与洞闭链的交数按曲线的顶点展开。 -/
theorem crossing_holeSet (hS : S.IsSimple) {n' : ℕ} (S' : M.VFCurve n') :
    S'.crossing S.holeSet = ∑ j, ((S.holeInd (S'.inC j) + S.inSec (S'.inC j)) -
      (S.holeInd (S'.outC j) + S.inSec (S'.outC j))) := by
  have hQ : ∀ c, (-(S.holeInd (M.σ c) + S.inSec (M.σ c))) =
      (-(S.holeInd c + S.inSec c)) + M.flow S.holeSet (M.σ c) := by
    intro c
    rw [flow_holeSet_σ hS c]
    ring
  rw [S'.crossing_eq_crossingN, S'.crossingN_eq_radSum (f := M.flow S.holeSet)
    (Q := fun y => -(S.holeInd y + S.inSec y)) hQ]
  unfold VFCurve.radSum
  refine Finset.sum_congr rfl fun j _ => ?_
  dsimp only
  ring

end VFCurve

end GNW.CMap
