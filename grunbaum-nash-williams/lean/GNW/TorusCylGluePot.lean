module

public import GNW.TorusCylGlueBase

@[expose] public section

/-!
# 粘回第 3 步：盘上的势与类（PROOF.md 3.3 末段）

盘 `Δ = CA.disc` 是球面地图；`ω` 在 `Δ` 上是上闭链（反对称；边界面 `B` 以外的面都是原面，面和为零；
所有半边的 `ω` 之和为零，故 `B` 上也为零），于是有势 `P`：`ω d = P (head d) - P (vert d)`
（`IsSphere.exists_vertexPotential₂`）。

两个圈组 `X`、`Y` 都满足 `LocPos` 且都经过每个被切开的顶点时，它们在盘的每个顶点处的
（入 - 出）相同：没被切开的顶点处平衡；被切开的顶点处，扇区内那一份出一、扇区外那一份入一、其余为零。
于是 `cls X = cls Y`。
-/

open Equiv Function

set_option linter.unusedSectionVars false

namespace GNW.CMap

variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D} {n : ℕ} {S : M.VFCurve n}

/-- 按纤维求和：`∑_{d ∈ X} P (g d) = ∑_x #{d ∈ X | g d = x} • P x`。 -/
private lemma sum_comp_eq_card_smul {V : Type*} [Fintype V] [DecidableEq V] (X : Finset D)
    (g : D → V) (P : V → ℤ × ℤ) :
    ∑ d ∈ X, P (g d) = ∑ x, ((X.filter fun d => g d = x).card : ℤ) • P x := by
  rw [← Finset.sum_fiberwise' X g P]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_const, natCast_zsmul]

/-- 只有一个元素可能满足条件时的计数。 -/
private lemma card_filter_eq_ite {β : Type*} [DecidableEq β] {X : Finset D} (g : D → β) (x : β)
    {e : D} (he : e ∈ X) (hu : ∀ d ∈ X, g d = x → d = e) :
    (X.filter fun d => g d = x).card = if g e = x then 1 else 0 := by
  split_ifs with h
  · rw [Finset.card_eq_one]
    refine ⟨e, ?_⟩
    ext d
    simp only [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨hd, hgd⟩
      exact hu d hd hgd
    · rintro rfl
      exact ⟨he, h⟩
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro d hd hgd
    rw [hu d hd hgd] at hgd
    exact h hgd

namespace CylDisc

variable {CA : CylArc S} (CD : CylDisc CA)

include CD in
/-- **盘上的势**。 -/
theorem exists_potential (hZ : S.cut.IsSphere) (τ : M.TorusCoords) :
    ∃ P : CA.disc.Vertex → ℤ × ℤ, ∀ d, τ.ω d = P (CA.disc.head d) - P (CA.disc.vert d) := by
  have hsph := CA.disc_isSphere hZ
  -- 全部半边的 `ω` 之和为零（按 `M` 的面分组）
  have htot : ∑ d, τ.ω d = 0 := by
    rw [← Finset.sum_fiberwise Finset.univ M.face τ.ω]
    exact Finset.sum_eq_zero fun F _ => τ.ω_face F
  -- 边界面以外的面都是原面
  have hne : ∀ F : CA.disc.Face, F ≠ CD.B →
      ∑ d ∈ Finset.univ.filter (fun d => CA.disc.face d = F), τ.ω d = 0 := by
    intro F hFB
    obtain ⟨z, rfl⟩ := CA.disc.face_surjective F
    have hfil : Finset.univ.filter (fun d => CA.disc.face d = CA.disc.face z) =
        Finset.univ.filter (fun d => M.face d = M.face z) := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact CD.face z hFB w
    rw [hfil]
    exact τ.ω_face (M.face z)
  have hF : ∀ F : CA.disc.Face,
      ∑ d ∈ Finset.univ.filter (fun d => CA.disc.face d = F), τ.ω d = 0 := by
    intro F
    by_cases hFB : F = CD.B
    · subst hFB
      calc ∑ d ∈ Finset.univ.filter (fun d => CA.disc.face d = CD.B), τ.ω d
          = ∑ F, ∑ d ∈ Finset.univ.filter (fun d => CA.disc.face d = F), τ.ω d :=
            (Finset.sum_eq_single CD.B (fun F _ hF => hne F hF)
              (fun h => absurd (Finset.mem_univ _) h)).symm
        _ = ∑ d, τ.ω d := Finset.sum_fiberwise _ _ _
        _ = 0 := htot
    · exact hne F hFB
  exact hsph.exists_vertexPotential₂ τ.ω (fun d => τ.ω_α d) hF

include CD in
/-- **局部结构相同的两个圈组同类**。 -/
theorem cls_eq_of_locPos {τ : M.TorusCoords} {P : CA.disc.Vertex → ℤ × ℤ}
    (hP : ∀ d, τ.ω d = P (CA.disc.head d) - P (CA.disc.vert d)) {X Y : Finset D}
    (hX : M.IsFamily X) (hY : M.IsFamily Y) (hXp : CA.LocPos X) (hYp : CA.LocPos Y)
    (hXs : ∀ d, CA.Split d → ∃ e ∈ X, M.vert e = M.vert d)
    (hYs : ∀ d, CA.Split d → ∃ e ∈ Y, M.vert e = M.vert d) : τ.cls X = τ.cls Y := by
  -- 类写成盘顶点上的组合：`cls Z = ∑_x (入 - 出) • P x`
  have hcls : ∀ Z : Finset D, τ.cls Z = ∑ x, (((Z.filter fun d => CA.disc.head d = x).card : ℤ) -
      (Z.filter fun d => CA.disc.vert d = x).card) • P x := by
    intro Z
    unfold TorusCoords.cls
    rw [Finset.sum_congr rfl fun d _ => hP d, Finset.sum_sub_distrib,
      sum_comp_eq_card_smul Z CA.disc.head P, sum_comp_eq_card_smul Z CA.disc.vert P,
      ← Finset.sum_sub_distrib]
    simp only [sub_smul]
  rw [hcls X, hcls Y]
  refine Finset.sum_congr rfl fun x _ => ?_
  congr 1
  obtain ⟨d0, rfl⟩ := CA.disc.vert_surjective x
  by_cases hs : CA.Split d0
  · -- 被切开：出边在扇区内那一份，入边在扇区外那一份
    obtain ⟨e, he, hev⟩ := hXs d0 hs
    obtain ⟨e', he', he'v⟩ := hYs d0 hs
    have hes : CA.Split e := (CA.split_iff_of_vert_eq hev).2 hs
    have he's : CA.Split e' := (CA.split_iff_of_vert_eq he'v).2 hs
    have hee' : CA.disc.vert e = CA.disc.vert e' :=
      CD.high_eq hes (hXp.1 e he hes) (hYp.1 e' he' he's) (hev.trans he'v.symm)
    obtain ⟨f, hf, hfv⟩ := (hX.exists_head_iff (M.vert d0)).2 ⟨e, he, hev⟩
    obtain ⟨f', hf', hf'v⟩ := (hY.exists_head_iff (M.vert d0)).2 ⟨e', he', he'v⟩
    have hfv' : M.vert (M.α f) = M.vert d0 := hfv
    have hf'v' : M.vert (M.α f') = M.vert d0 := hf'v
    have hfs : CA.Split (M.α f) := (CA.split_iff_of_vert_eq hfv').2 hs
    have hf's : CA.Split (M.α f') := (CA.split_iff_of_vert_eq hf'v').2 hs
    have hff' : CA.disc.head f = CA.disc.head f' :=
      CD.low_eq hfs (hXp.2 f hf hfs) (hYp.2 f' hf' hf's) (hfv'.trans hf'v'.symm)
    have cX1 := card_filter_eq_ite CA.disc.vert (CA.disc.vert d0) he
      (fun d hd hgd => hX.out_unique hd he ((CA.vert_eq_of_disc_vert_eq hgd).trans hev.symm))
    have cY1 := card_filter_eq_ite CA.disc.vert (CA.disc.vert d0) he'
      (fun d hd hgd => hY.out_unique hd he' ((CA.vert_eq_of_disc_vert_eq hgd).trans he'v.symm))
    have cX2 := card_filter_eq_ite CA.disc.head (CA.disc.vert d0) hf
      (fun d hd hgd => hX.in_unique hd hf
        ((CA.vert_eq_of_disc_vert_eq (d := M.α d) hgd).trans hfv.symm))
    have cY2 := card_filter_eq_ite CA.disc.head (CA.disc.vert d0) hf'
      (fun d hd hgd => hY.in_unique hd hf'
        ((CA.vert_eq_of_disc_vert_eq (d := M.α d) hgd).trans hf'v.symm))
    rw [cX1, cY1, cX2, cY2, hee', hff']
  · -- 没被切开：盘顶点就是原顶点，圈组在此平衡
    have hiff : ∀ d, CA.disc.vert d = CA.disc.vert d0 ↔ M.vert d = M.vert d0 := fun d =>
      ⟨CA.vert_eq_of_disc_vert_eq, fun h => (CA.disc_vert_eq_of_not_split hs h.symm).symm⟩
    have hbal : ∀ Z : Finset D, M.IsFamily Z →
        ((Z.filter fun d => CA.disc.head d = CA.disc.vert d0).card : ℤ) -
          (Z.filter fun d => CA.disc.vert d = CA.disc.vert d0).card = 0 := by
      intro Z hZ
      have h1 : (Z.filter fun d => CA.disc.vert d = CA.disc.vert d0) =
          Z.filter fun d => M.vert d = M.vert d0 := Finset.filter_congr fun d _ => hiff d
      have h2 : (Z.filter fun d => CA.disc.head d = CA.disc.vert d0) =
          Z.filter fun d => M.head d = M.vert d0 := Finset.filter_congr fun d _ => hiff (M.α d)
      rw [h1, h2, hZ.in_eq_out, sub_self]
    rw [hbal X hX, hbal Y hY]

end CylDisc

end GNW.CMap
