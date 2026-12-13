module

public import GNW.TorusFamilyDefs
public import GNW.TorusFamilyCycles
public import GNW.TorusFamilyHeight
public import GNW.TorusFamilySpans

@[expose] public section

/-!
# 圈组的圈、平行圈组与类集 W（PROOF.md 3.1 的组合部分）

本文件是 br-gnw-lean-d 定下的接口（陈述）。定义 `famNext`、`famCycle`、`famCycles`、`IsCyc`、
`IsParFamily`、`famW` 原样放在 GNW/TorusFamilyDefs.lean（名字、签名不变）；证明用到的辅助引理在
GNW/TorusFamilyCycles.lean（圈分解）、GNW/TorusFamilyHeight.lean（普覆面高）、
GNW/TorusFamilySpans.lean（曲线给出闭途径）。

* `famCycles A`：圈组 `A`（`IsFamily`，见 GNW/TorusDigraph.lean）分解成的各个圈。
* `IsCyc C`：单个圈（只有一个圈的圈组）。
* 简单圈的类本原或为零；两个点不交的圈组的类平行（`det = 0`）。
* `IsParFamily τ A`：各圈同类的圈组；`famW τ`：这类圈组的类之集，即 PROOF.md 3.1 的格点集合。
* 弱对偶：圈组与只在顶点处碰图的闭曲线 `S` 的交数至多是 `S` 经过的顶点数。
* `det_cls_le_sMax`：任何圈组的类在方向 `Y` 上不超过 `W` 的最大值；取到最大值时类属于 `W`。
-/

open Equiv Function

namespace GNW

/-- 两种 `det` 的写法相同。 -/
lemma lattice_det_eq (x y : ℤ × ℤ) : Lattice.det x y = det x y := rfl

namespace CMap

variable {D : Type*} [Fintype D] [DecidableEq D]

variable {M : CMap D}

theorem IsFamily.mem_famCycles {A C : Finset D} (hA : M.IsFamily A) (hC : C ∈ M.famCycles A) :
    M.IsCyc C ∧ C ⊆ A :=
  hA.mem_famCycles_aux hC

theorem IsFamily.famCycles_disjoint {A C C' : Finset D} (hA : M.IsFamily A)
    (hC : C ∈ M.famCycles A) (hC' : C' ∈ M.famCycles A) (hne : C ≠ C') : Disjoint C C' :=
  hA.famCycles_disjoint_aux hC hC' hne

/-- 不同的圈点不交。 -/
theorem IsFamily.famCycles_vertex_disjoint {A C C' : Finset D} (hA : M.IsFamily A)
    (hC : C ∈ M.famCycles A) (hC' : C' ∈ M.famCycles A) (hne : C ≠ C') :
    ∀ d ∈ C, ∀ d' ∈ C', M.vert d ≠ M.vert d' :=
  hA.famCycles_vertex_disjoint_aux hC hC' hne

theorem IsFamily.sup_famCycles {A : Finset D} (hA : M.IsFamily A) :
    (M.famCycles A).sup id = A :=
  hA.sup_famCycles_aux

/-- 圈组的子集若是若干个圈的并，仍是圈组。 -/
theorem IsFamily.sup_subset {A : Finset D} (hA : M.IsFamily A) (s : Finset (Finset D))
    (hs : s ⊆ M.famCycles A) : M.IsFamily (s.sup id) :=
  hA.sup_subset_aux s hs

/-- 反向的圈组。 -/
theorem IsFamily.reverse {A : Finset D} (hA : M.IsFamily A) : M.IsFamily (A.image M.α) :=
  hA.famImageα_aux

theorem IsFamily.balanced {A : Finset D} (hA : M.IsFamily A) : M.Balanced A :=
  hA.famBalanced_aux

namespace TorusCoords

variable {τ : M.TorusCoords}

theorem cls_eq_sum_famCycles {A : Finset D} (hA : M.IsFamily A) :
    τ.cls A = ∑ C ∈ M.famCycles A, τ.cls C :=
  cls_eq_sum_famCycles_aux hA

theorem cls_reverse {A : Finset D} (hA : M.IsFamily A) : τ.cls (A.image M.α) = - τ.cls A :=
  cls_famImageα_aux A

/-- **简单圈的类本原或为零**（普覆面高：各提升的层号模 `m` 同余，而层号必须取遍相邻整数）。 -/
theorem cls_cyc_primitive (hτ : τ.IsGood) {C : Finset D} (hC : M.IsCyc C) :
    τ.cls C = 0 ∨ Lattice.Primitive (τ.cls C) :=
  cls_cyc_primitive_aux hτ hC

/-- **点不交的圈组类平行**（沿 `C` 的左侧绕行，不跨过 `C'` 的半边，面高不变）。 -/
theorem det_cls_eq_zero_of_disjoint (hτ : τ.IsGood) {C C' : Finset D} (hC : M.IsFamily C)
    (hC' : M.IsFamily C') (hdisj : ∀ d ∈ C, ∀ d' ∈ C', M.vert d ≠ M.vert d') :
    det (τ.cls C) (τ.cls C') = 0 :=
  det_cls_eq_zero_of_disjoint_aux hτ hC hC' hdisj

/-- **弱对偶**：圈组与闭曲线的交数至多是曲线经过的顶点数（每个顶点处局部交数在 `-1, 0, 1` 中）。 -/
theorem det_cls_curveCls_le (hτ : τ.IsGood) {A : Finset D} (hA : M.IsFamily A) {n : ℕ}
    (S : M.VFCurve n) : det (τ.cls A) (τ.curveCls S) ≤ n + 1 :=
  det_cls_curveCls_le_aux hτ hA S

theorem mem_famW {X : ℤ × ℤ} : X ∈ famW τ ↔ ∃ A, IsParFamily τ A ∧ τ.cls A = X :=
  mem_famW_aux

theorem zero_mem_famW : (0 : ℤ × ℤ) ∈ famW τ := by
  rw [mem_famW]
  refine ⟨∅, ⟨⟨fun v => by simp, fun v => by simp, fun d hd => by simp at hd⟩, ?_⟩, ?_⟩
  · intro C hC
    simp [famCycles] at hC
  · simp [cls]

theorem famW_negClosed : Lattice.NegClosed (famW τ) := by
  intro X hX
  obtain ⟨A, ⟨hA, hpar⟩, rfl⟩ := mem_famW.1 hX
  refine mem_famW.2 ⟨A.image M.α, ⟨hA.reverse, ?_⟩, cls_reverse hA⟩
  intro C hC C' hC'
  rw [hA.famCycles_reverse, Finset.mem_image] at hC hC'
  obtain ⟨C₀, hC₀, rfl⟩ := hC
  obtain ⟨C₀', hC₀', rfl⟩ := hC'
  rw [cls_famImageα_aux, cls_famImageα_aux, hpar C₀ hC₀ C₀' hC₀']

theorem famW_spans (hτ : τ.IsGood) (hM : M.IsTorus) : Lattice.Spans (famW τ) :=
  famW_spans_aux hτ

/-- `W` 中的 `k • a`（`a` 本原，`k > 0`）由恰好 `k` 个类为 `a` 的圈组成的圈组实现。 -/
theorem famW_realize (hτ : τ.IsGood) {X a : ℤ × ℤ} {k : ℤ} (hX : X ∈ famW τ) (hk : 0 < k)
    (ha : Lattice.Primitive a) (hXa : X = k • a) :
    ∃ A, IsParFamily τ A ∧ τ.cls A = X ∧ ((M.famCycles A).card : ℤ) = k ∧
      ∀ C ∈ M.famCycles A, τ.cls C = a := by
  obtain ⟨A, ⟨hA, hsame⟩, rfl⟩ := mem_famW.1 hX
  have ha0 : a ≠ 0 := ha.ne_zero
  have hX0 : τ.cls A ≠ 0 := by
    intro h0
    rw [h0] at hXa
    exact hk.ne' (Lattice.eq_zero_of_smul_eq_zero ha0 hXa.symm)
  have hne : (M.famCycles A).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    exact hX0 (by rw [cls_eq_sum_famCycles hA, h, Finset.sum_empty])
  obtain ⟨C₀, hC₀⟩ := hne
  set c := τ.cls C₀ with hcdef
  have hsum : τ.cls A = ((M.famCycles A).card : ℤ) • c := by
    rw [cls_eq_sum_famCycles hA, Finset.sum_congr rfl (fun C hC => hsame C hC C₀ hC₀),
      Finset.sum_const, Nat.cast_smul_eq_nsmul]
  have hc0 : c ≠ 0 := by
    intro h0
    apply hX0
    rw [hsum, h0, smul_zero]
  have hcp : Lattice.Primitive c :=
    (cls_cyc_primitive hτ (hA.mem_famCycles hC₀).1).resolve_left hc0
  have hg1 := Lattice.gcd_smul_primitive (Nat.cast_nonneg (M.famCycles A).card) hcp
  have hg2 := Lattice.gcd_smul_primitive hk.le ha
  rw [← hsum, hXa, hg2] at hg1
  have hkk : k • c = k • a := by rw [← hXa, hsum, hg1]
  have hca : c = a := by
    have h1 := congrArg Prod.fst hkk
    have h2 := congrArg Prod.snd hkk
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at h1 h2
    exact Prod.ext (mul_left_cancel₀ hk.ne' h1) (mul_left_cancel₀ hk.ne' h2)
  exact ⟨A, ⟨hA, hsame⟩, rfl, hg1.symm, fun C hC => (hsame C hC C₀ hC₀).trans hca⟩

private lemma det_sum_left' {ι : Type*} (s : Finset ι) (f : ι → ℤ × ℤ) (Y : ℤ × ℤ) :
    det (∑ i ∈ s, f i) Y = ∑ i ∈ s, det (f i) Y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [det_zero_left]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, det_add_left, ih]

/-- 圈组各圈的类都是 `0`、`p` 或 `-p`（各圈点不交，类两两平行，非零类本原）。 -/
private lemma exists_cycle_dir (hτ : τ.IsGood) {A : Finset D} (hA : M.IsFamily A) :
    ∃ p : ℤ × ℤ, ∀ C ∈ M.famCycles A, τ.cls C = 0 ∨ τ.cls C = p ∨ τ.cls C = -p := by
  by_cases h : ∃ C₀ ∈ M.famCycles A, τ.cls C₀ ≠ 0
  · obtain ⟨C₀, hC₀, hne⟩ := h
    have hp : Lattice.Primitive (τ.cls C₀) :=
      (cls_cyc_primitive hτ (hA.mem_famCycles hC₀).1).resolve_left hne
    refine ⟨τ.cls C₀, fun C hC => ?_⟩
    by_cases hCC : C = C₀
    · subst hCC
      exact Or.inr (Or.inl rfl)
    rcases cls_cyc_primitive hτ (hA.mem_famCycles hC).1 with h0 | hCp
    · exact Or.inl h0
    have hdet : Lattice.det (τ.cls C) (τ.cls C₀) = 0 :=
      det_cls_eq_zero_of_disjoint hτ (hA.mem_famCycles hC).1.isFamily
        (hA.mem_famCycles hC₀).1.isFamily (hA.famCycles_vertex_disjoint hC hC₀ hCC)
    obtain ⟨t, ht⟩ := Lattice.eq_smul_of_det_eq_zero hp hdet
    have ht1 : Int.natAbs t = 1 := by
      have h1 := hCp
      rw [ht] at h1
      have hp' : Int.gcd (τ.cls C₀).1 (τ.cls C₀).2 = 1 := hp
      unfold Lattice.Primitive at h1
      simpa only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Int.gcd_mul_left, hp', mul_one]
        using h1
    rcases Int.natAbs_eq_iff.1 ht1 with h1 | h1
    · right; left
      rw [ht, h1]
      simp
    · right; right
      rw [ht, h1]
      simp
  · push Not at h
    exact ⟨0, fun C hC => Or.inl (h C hC)⟩

/-- 圈组里 `det (·, Y)` 为正的那些圈之并：各圈同类，`det` 不减；相等且为正时类也相等。 -/
private lemma exists_posPart (hτ : τ.IsGood) {A : Finset D} (hA : M.IsFamily A) (Y : ℤ × ℤ) :
    ∃ B, IsParFamily τ B ∧ det (τ.cls A) Y ≤ det (τ.cls B) Y ∧
      (det (τ.cls A) Y = det (τ.cls B) Y → 0 < det (τ.cls A) Y → τ.cls A = τ.cls B) := by
  obtain ⟨p, hp⟩ := exists_cycle_dir hτ hA
  have hs : (M.famCycles A).filter (fun C => 0 < det (τ.cls C) Y) ⊆ M.famCycles A :=
    Finset.filter_subset _ _
  have key : ∀ C ∈ (M.famCycles A).filter (fun C => 0 < det (τ.cls C) Y),
      (τ.cls C = p ∧ 0 < det p Y) ∨ (τ.cls C = -p ∧ det p Y < 0) := by
    intro C hC
    obtain ⟨hC1, hC2⟩ := Finset.mem_filter.1 hC
    rcases hp C hC1 with h0 | h0 | h0
    · rw [h0, det_zero_left] at hC2
      exact absurd hC2 (lt_irrefl 0)
    · left
      rw [h0] at hC2
      exact ⟨h0, hC2⟩
    · right
      rw [h0, det_neg_left] at hC2
      exact ⟨h0, by linarith⟩
  have hsplit : det (τ.cls A) Y =
      ∑ C ∈ (M.famCycles A).filter (fun C => 0 < det (τ.cls C) Y), det (τ.cls C) Y +
      ∑ C ∈ (M.famCycles A).filter (fun C => ¬ 0 < det (τ.cls C) Y), det (τ.cls C) Y := by
    rw [cls_eq_sum_famCycles hA, det_sum_left', Finset.sum_filter_add_sum_filter_not]
  have hB : det (τ.cls (((M.famCycles A).filter (fun C => 0 < det (τ.cls C) Y)).sup id)) Y =
      ∑ C ∈ (M.famCycles A).filter (fun C => 0 < det (τ.cls C) Y), det (τ.cls C) Y := by
    rw [cls_sup_famCycles hA hs, det_sum_left']
  have hneg : ∑ C ∈ (M.famCycles A).filter (fun C => ¬ 0 < det (τ.cls C) Y), det (τ.cls C) Y ≤ 0 :=
    Finset.sum_nonpos (fun C hC => not_lt.1 (Finset.mem_filter.1 hC).2)
  refine ⟨((M.famCycles A).filter (fun C => 0 < det (τ.cls C) Y)).sup id,
    ⟨hA.sup_subset _ hs, ?_⟩, ?_, ?_⟩
  · rw [hA.famCycles_sup hs]
    intro C hC C' hC'
    rcases key C hC with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases key C' hC' with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
    · rw [h1, h1']
    · linarith
    · linarith
    · rw [h1, h1']
  · rw [hsplit, hB]
    linarith
  · intro heq hpos
    rw [hB] at heq
    have hz : ∑ C ∈ (M.famCycles A).filter (fun C => ¬ 0 < det (τ.cls C) Y), det (τ.cls C) Y = 0 := by
      linarith
    have hz' := (Finset.sum_eq_zero_iff_of_nonpos
      (fun C hC => not_lt.1 (Finset.mem_filter.1 hC).2)).1 hz
    -- `det p Y ≠ 0`
    have hpY : det p Y ≠ 0 := by
      intro hpY
      have : det (τ.cls A) Y = 0 := by
        rw [cls_eq_sum_famCycles hA, det_sum_left']
        refine Finset.sum_eq_zero fun C hC => ?_
        rcases hp C hC with h0 | h0 | h0
        · rw [h0, det_zero_left]
        · rw [h0, hpY]
        · rw [h0, det_neg_left, hpY, neg_zero]
      linarith
    have hzero : ∀ C ∈ (M.famCycles A).filter (fun C => ¬ 0 < det (τ.cls C) Y), τ.cls C = 0 := by
      intro C hC
      have hd := hz' C hC
      rcases hp C (Finset.mem_filter.1 hC).1 with h0 | h0 | h0
      · exact h0
      · rw [h0] at hd
        exact absurd hd hpY
      · rw [h0, det_neg_left, neg_eq_zero] at hd
        exact absurd hd hpY
    rw [cls_sup_famCycles hA hs, cls_eq_sum_famCycles hA,
      ← Finset.sum_filter_add_sum_filter_not (M.famCycles A) (fun C => 0 < det (τ.cls C) Y),
      Finset.sum_eq_zero hzero, add_zero]

/-- 任何圈组的类在方向 `Y` 上不超过 `W` 的最大值。 -/
theorem det_cls_le_sMax (hτ : τ.IsGood) {A : Finset D} (hA : M.IsFamily A) (Y : ℤ × ℤ) :
    det (τ.cls A) Y ≤ Lattice.sMax (famW τ) Y := by
  obtain ⟨B, hB, hle, -⟩ := exists_posPart hτ hA Y
  exact le_trans hle (Lattice.le_sMax (mem_famW.2 ⟨B, hB, rfl⟩) Y)

/-- 取到最大值（且最大值为正）时类属于 `W`。 -/
theorem cls_mem_famW_of_eq_sMax (hτ : τ.IsGood) {A : Finset D} (hA : M.IsFamily A)
    {Y : ℤ × ℤ} (hpos : 0 < Lattice.sMax (famW τ) Y)
    (h : det (τ.cls A) Y = Lattice.sMax (famW τ) Y) : τ.cls A ∈ famW τ := by
  obtain ⟨B, hB, hle, heq⟩ := exists_posPart hτ hA Y
  have hBW : τ.cls B ∈ famW τ := mem_famW.2 ⟨B, hB, rfl⟩
  have h2 : det (τ.cls B) Y ≤ Lattice.sMax (famW τ) Y := Lattice.le_sMax hBW Y
  rw [heq (by linarith) (by linarith)]
  exact hBW

end TorusCoords

end CMap

end GNW
