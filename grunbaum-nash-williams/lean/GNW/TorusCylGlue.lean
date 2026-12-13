module

public import GNW.TorusCylLink
public import GNW.SphereHomology
public import GNW.DiscOrient
public import GNW.TorusCylGlueFam
public import GNW.TorusCylGluePot
public import GNW.TorusCylGlueDelta
public import GNW.TorusCylGlueCross

@[expose] public section

/-!
# 粘回：盘里覆盖全盘的平行接线给出同类的生成圈组（PROOF.md 3.3 末段）

接口由 br-gnw-lean-d 定下。`F` 是盘 `CD.K` 中平行配对 `CD.pairing` 的接线，且覆盖全盘。

1. 定向（`exists_orientation`，标记 = 前 `Kk` 个端点）：每条路从 `High` 端走到 `Low` 端。
   定向后的半边（去掉中心点处的边）`A'` 在每个原顶点处出入各一：没被切开的顶点在盘中只有一份，
   被切开的顶点恰有一个 `High` 份（出一）和一个 `Low` 份（入一），其余份是略过点。
   所以 `A'` 是覆盖全部顶点的圈组。
2. 类：盘是球面，`ω` 在盘上是上闭链（边界面以外的面都是原来的面，`CD.face`），有势
   `ω d = P (head d) - P (vert d)`（`IsSphere.exists_vertexPotential₂`）；`A'` 与 `A` 在盘的每个顶点处
   出入数相同，故 `cls A' = cls A`。
3. 各圈：`A'` 在每个 `S` 的顶点处正向穿过 `S`，交数公式给出每个圈与 `S` 的交数是它经过的 `S` 的顶点数。
   不经过 `S` 的圈只经过弧上不在 `S` 上的顶点（至少一个），其类是 `P` 在这些顶点两份上的差之和；
   这个差沿弧不变（弧经过的每个面被弧分成两半，各是盘中的路），且不为零（否则 `P` 降到圆柱上，
   `S` 的各段在圆柱中是路，`curveCls S = 0`）。各圈两两点不交故类平行（`det_cls_eq_zero_of_disjoint`），
   简单圈的类本原（`cls_cyc_primitive`），与 `cls A' = cls A = k • a` 合起来，每个圈的类都是 `a`，
   圈数为 `k`。
-/

open Equiv Function

set_option linter.unusedSectionVars false

namespace GNW.CMap

variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D} {n : ℕ} {S : M.VFCurve n}

namespace CylDisc

variable {CA : CylArc S} (CD : CylDisc CA)

/-- **粘回**。 -/
theorem glue {τ : M.TorusCoords} (hM : M.IsTorus) (hMs : M.IsSimple) (hS : S.IsSimple)
    (hZ : S.cut.IsSphere) (hτ : τ.IsGood) {A : Finset D} (hA : M.IsFamily A)
    {a : ℤ × ℤ} (ha : a ≠ 0) (hcyc : ∀ C ∈ M.famCycles A, τ.cls C = a)
    (hSN : ((n + 1 : ℕ) : ℤ) = det (τ.cls A) (τ.curveCls S)) (hpos : CA.APos A)
    (F : Finset (D ⊕ (Fin (CD.m' + 1) × Bool))) (hF : (CD.K hMs hZ).IsLinkage CD.pairing F)
    (hspan : (CD.K hMs hZ).Spans F) :
    ∃ A' : Finset D, M.IsFamily A' ∧ (∀ v : M.Vertex, ∃ d ∈ A', M.vert d = v) ∧
      τ.cls A' = τ.cls A ∧ (M.famCycles A').card = (M.famCycles A).card ∧
      ∀ C ∈ M.famCycles A', τ.cls C = a := by
  classical
  -- 1–2. 圈组
  obtain ⟨A', hA', hcov, hA'p, hA'split⟩ := CD.exists_family hMs hS hZ F hF hspan
  -- 3. 势与类
  obtain ⟨P, hP⟩ := CD.exists_potential hZ τ
  have hApos := CA.locPos_of_tight hτ hA hSN hpos
  have hAs := CA.covers_split_of_tight hτ hA hSN hpos
  have hcls : τ.cls A' = τ.cls A :=
    CD.cls_eq_of_locPos hP hA' hA hA'p hApos (fun d _ => hcov (M.vert d)) hAs
  -- 4. 各圈
  have hdetA : det (τ.cls A') (τ.curveCls S) = (n : ℤ) + 1 := by
    rw [hcls, ← hSN]
    push_cast
    ring
  have hY : τ.curveCls S ≠ 0 := by
    intro h
    rw [h, det_zero_right] at hdetA
    omega
  have hcyc' : ∀ C ∈ M.famCycles A', M.IsCyc C ∧ M.IsFamily C ∧ CA.LocPos C := fun C hC =>
    ⟨(hA'.mem_famCycles hC).1, (hA'.mem_famCycles hC).1.1, hA'p.mono (hA'.mem_famCycles hC).2⟩
  have hsum : det (τ.cls A') (τ.curveCls S) =
      ∑ C ∈ M.famCycles A', det (τ.cls C) (τ.curveCls S) := by
    rw [TorusCoords.cls_eq_sum_famCycles hA', det_sum_left]
  obtain ⟨C0, hC0, hC0pos⟩ : ∃ C0 ∈ M.famCycles A', 0 < det (τ.cls C0) (τ.curveCls S) := by
    by_contra h
    push Not at h
    have : ∑ C ∈ M.famCycles A', det (τ.cls C) (τ.curveCls S) ≤ 0 := Finset.sum_nonpos h
    omega
  have hposC : ∀ C ∈ M.famCycles A', 0 < det (τ.cls C) (τ.curveCls S) := by
    intro C hC
    obtain ⟨-, hCF, hCp⟩ := hcyc' C hC
    obtain ⟨h0, hav⟩ := CA.det_cls_curveCls_of_locPos hτ hCF hCp
    rcases h0.lt_or_eq with h | h
    · exact h
    exfalso
    have hne := CD.cls_ne_zero_of_avoid hS hY hP hCF hCp (hav h.symm) (hA'split C hC)
    have hCC0 : C ≠ C0 := by
      rintro rfl
      omega
    have hdisj := TorusCoords.det_cls_eq_zero_of_disjoint hτ hCF (hcyc' C0 hC0).2.1
      (hA'.famCycles_vertex_disjoint hC hC0 hCC0)
    have h3 := det_eq_zero_of_ne_zero hne h.symm hdisj
    have h4 : det (τ.cls C0) (τ.curveCls S) = 0 := by
      unfold det at h3 ⊢
      linear_combination -h3
    omega
  have hprim : ∀ C ∈ M.famCycles A', Lattice.Primitive (τ.cls C) := by
    intro C hC
    rcases TorusCoords.cls_cyc_primitive hτ (hcyc' C hC).1 with h | h
    · have := hposC C hC
      rw [h, det_zero_left] at this
      omega
    · exact h
  have hall : ∀ C ∈ M.famCycles A', τ.cls C = τ.cls C0 := by
    intro C hC
    have hdet : det (τ.cls C) (τ.cls C0) = 0 := by
      by_cases hCC0 : C = C0
      · rw [hCC0, det_self]
      · exact TorusCoords.det_cls_eq_zero_of_disjoint hτ (hcyc' C hC).2.1 (hcyc' C0 hC0).2.1
          (hA'.famCycles_vertex_disjoint hC hC0 hCC0)
    rcases eq_or_eq_neg_of_det_eq_zero (hprim C hC) (hprim C0 hC0) hdet with h | h
    · exact h
    · exfalso
      have := hposC C hC
      rw [h, det_neg_left] at this
      omega
  have hA'sum : τ.cls A' = (M.famCycles A').card • τ.cls C0 := by
    rw [TorusCoords.cls_eq_sum_famCycles hA', Finset.sum_congr rfl hall, Finset.sum_const]
  have hAsum : τ.cls A = (M.famCycles A).card • a := by
    rw [TorusCoords.cls_eq_sum_famCycles hA, Finset.sum_congr rfl hcyc, Finset.sum_const]
  have hAne : (M.famCycles A).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h
    rw [h, Finset.card_empty, zero_smul] at hAsum
    rw [hcls, hAsum, det_zero_left] at hdetA
    omega
  obtain ⟨C1, hC1⟩ := hAne
  have haprim : Lattice.Primitive a := by
    rcases TorusCoords.cls_cyc_primitive hτ (hA.mem_famCycles hC1).1 with h | h
    · exact absurd ((hcyc C1 hC1).symm.trans h) ha
    · rwa [hcyc C1 hC1] at h
  have hcard0 : 0 < (M.famCycles A').card := Finset.card_pos.2 ⟨C0, hC0⟩
  have hcard1 : 0 < (M.famCycles A).card := Finset.card_pos.2 ⟨C1, hC1⟩
  obtain ⟨hrk, hba⟩ := eq_of_nsmul_eq_nsmul (hprim C0 hC0) haprim hcard0 hcard1
    (hA'sum.symm.trans (hcls.trans hAsum))
  exact ⟨A', hA', hcov, hcls, hrk, fun C hC => (hall C hC).trans hba⟩

end CylDisc

end GNW.CMap
