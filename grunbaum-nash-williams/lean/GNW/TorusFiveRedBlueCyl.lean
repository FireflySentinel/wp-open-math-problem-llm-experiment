module

public import GNW.TorusFold
public import GNW.TorusStripReach

@[expose] public section

/-!
# `A − B` 在圆柱上的面势与条带 0 的右边界（PROOF.md 3.1：从 `S` 到右侧下一份围线是平移 `T`）

`A`、`B` 都是 `S` 的紧圈组，`cls A − cls B = d • cls S`。

* `rbc_cylPot`：`A − B` 在圆柱 `S.cut` 上平衡，有面势 `g`，`g hOut − g hIn = d`
  （GNW/TorusFoldHB.lean 的 `heightB_core` 证明开头的做法）。
* `rbc_bL`：`d > 0` 时带 `APos A` 的截弧从 `hIn` 出发（同上）。
* `rbc_const`：`ψ_A`、`ψ_B` 是 `A`、`B` 的普覆面高时，`ψ_A − ψ_B − g ∘ (圆柱面)` 沿条带中的每一步不变，
  所以在条带 0 上是常数。
-/

open Equiv Function

set_option linter.unusedSectionVars false

namespace GNW.CMap

variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D} {n : ℕ} {S : M.VFCurve n}

section CylPot

variable {τ : M.TorusCoords}

/-- `A − B` 在圆柱上的面势，洞差为 `d`。 -/
theorem rbc_cylPot (hZ : S.cut.IsSphere) (hτ : τ.IsGood) (hS : S.IsSimple)
    {A B : Finset D} (hA : M.IsFamily A) (hB : M.IsFamily B)
    (hSN : ((n + 1 : ℕ) : ℤ) = det (τ.cls A) (τ.curveCls S))
    (hSB : det (τ.cls B) (τ.curveCls S) = det (τ.cls A) (τ.curveCls S))
    {d : ℤ} (hd : τ.cls A - τ.cls B = d • τ.curveCls S) :
    ∃ g : S.cut.Face → ℤ,
      (∀ x, g (S.cut.cornerFace (S.cut.σ x)) =
        g (S.cut.cornerFace x) + (M.flow A (S.cut.σ x) - M.flow B (S.cut.σ x))) ∧
      g S.hOut - g S.hIn = d := by
  classical
  have hSNB : ((n + 1 : ℕ) : ℤ) = det (τ.cls B) (τ.curveCls S) := hSN.trans hSB.symm
  obtain ⟨nAB, hnAB⟩ : ∃ nAB : D → ℤ, ∀ x, nAB x = ind A x - ind B x := ⟨_, fun _ => rfl⟩
  have hflowAB : ∀ x, M.flowN nAB x = M.flow A x - M.flow B x := by
    intro x
    simp only [CMap.flowN, hnAB, CMap.flow, CMap.ind]
    ring
  have hbal : S.cut.BalancedN nAB := by
    intro v
    obtain ⟨d0, rfl⟩ := S.cut.vert_surjective v
    have hF : ∀ x, S.cut.flowN nAB x = M.flow A x - M.flow B x := fun x => hflowAB x
    simp only [hF, Finset.sum_sub_distrib]
    by_cases hv : ∃ i, M.vert d0 = S.vertex i
    · obtain ⟨i, hi⟩ := hv
      have hsA := hb_sum_sector hτ hA hSN i
      have hsB := hb_sum_sector hτ hB hSNB i
      have hvA := hb_sum_vertex hA (S.vertex i)
      have hvB := hb_sum_vertex hB (S.vertex i)
      by_cases hs : d0 ∈ S.sector i
      · have e : Finset.univ.filter (fun x => S.cut.vert x = S.cut.vert d0) = S.sector i := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          rw [(VFCurve.cut_vert_eq_outC_iff hS i d0).2 hs]
          exact VFCurve.cut_vert_eq_outC_iff hS i x
        rw [e, hsA, hsB, sub_self]
      · have e : Finset.univ.filter (fun x => S.cut.vert x = S.cut.vert d0) =
            (Finset.univ.filter fun x => M.vert x = S.vertex i).filter
              (fun x => x ∉ S.sector i) := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          rw [(VFCurve.cut_vert_eq_inC_iff hS i d0).2 ⟨hi, hs⟩]
          exact VFCurve.cut_vert_eq_inC_iff hS i x
        have hsec : (Finset.univ.filter fun x => M.vert x = S.vertex i).filter
            (fun x => x ∈ S.sector i) = S.sector i := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun h => h.2, fun h => ⟨VFCurve.mem_sector_vert h, h⟩⟩
        have hsplit : ∀ C : Finset D,
            ∑ x ∈ (Finset.univ.filter fun x => M.vert x = S.vertex i).filter
              (fun x => x ∉ S.sector i), M.flow C x =
            ∑ x ∈ Finset.univ.filter (fun x => M.vert x = S.vertex i), M.flow C x -
              ∑ x ∈ S.sector i, M.flow C x := by
          intro C
          rw [← Finset.sum_filter_add_sum_filter_not
            (Finset.univ.filter fun x => M.vert x = S.vertex i) (fun x => x ∈ S.sector i), hsec]
          ring
        rw [e, hsplit, hsplit, hvA, hvB, hsA, hsB]
        ring
    · push Not at hv
      have e : Finset.univ.filter (fun x => S.cut.vert x = S.cut.vert d0) =
          Finset.univ.filter (fun x => M.vert x = M.vert d0) := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [eq_comm, VFCurve.cut_vert_eq_iff_of_not hv x, eq_comm]
      rw [e, hb_sum_vertex hA, hb_sum_vertex hB, sub_self]
  obtain ⟨g, hg⟩ := S.cut.exists_facePot_of_sphere hZ hbal
  have hg2 : ∀ x, g (S.cut.face (M.α x)) = g (S.cut.face x) + M.flowN nAB x :=
    (facePot_iff g (S.cut.flowN nAB)).1 hg
  refine ⟨g, fun x => (hg x).trans (congrArg (g (S.cut.cornerFace x) + ·) (hflowAB (S.cut.σ x))), ?_⟩
  have hpair := VFCurve.pairN_eq_of_cut_pot S τ hS nAB g hg2
  have hpAB : τ.pairN nAB = τ.cls A - τ.cls B := by
    rw [τ.cls_eq_pairN, τ.cls_eq_pairN]
    unfold TorusCoords.pairN
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun x _ => by rw [hnAB, sub_smul]
  rw [hpAB, hd] at hpair
  have hC : τ.curveCls S ≠ 0 := by
    intro h
    rw [h] at hSN
    simp only [det, Prod.snd_zero, Prod.fst_zero, mul_zero, sub_zero] at hSN
    omega
  have h0 : (d - (g (S.cut.cornerFace (S.outC 0)) - g (S.cut.cornerFace (S.inC 0)))) •
      τ.curveCls S = 0 := by
    rw [sub_smul, hpair, sub_self]
  rcases smul_eq_zero.1 h0 with h | h
  · show g (S.cut.cornerFace (S.outC 0)) - g (S.cut.cornerFace (S.inC 0)) = d
    linarith
  · exact absurd h hC

/-- `d > 0` 时，带 `APos A` 的截弧从 `hIn` 出发。 -/
theorem rbc_bL (hZ : S.cut.IsSphere) (hτ : τ.IsGood) (hS : S.IsSimple)
    {A B : Finset D} (hA : M.IsFamily A) (hB : M.IsFamily B)
    (hSN : ((n + 1 : ℕ) : ℤ) = det (τ.cls A) (τ.curveCls S))
    (hSB : det (τ.cls B) (τ.curveCls S) = det (τ.cls A) (τ.curveCls S))
    {d : ℤ} (hd : τ.cls A - τ.cls B = d • τ.curveCls S) (hd0 : 0 < d)
    (CA : CylArc S) (hpos : CA.APos A) : CA.bL = S.hIn := by
  have hSNB : ((n + 1 : ℕ) : ℤ) = det (τ.cls B) (τ.curveCls S) := hSN.trans hSB.symm
  obtain ⟨g, hgc, hgd⟩ := rbc_cylPot hZ hτ hS hA hB hSN hSB hd
  have hmono : ∀ k : Fin (CA.m + 1),
      g (S.cut.cornerFace (CA.arc.inC 0)) ≤ g (S.cut.cornerFace (CA.arc.outC k)) := by
    intro k
    induction k using Fin.induction with
    | zero => exact hb_arc_step hτ hS CA hA hB hSN hSNB hpos g hgc 0
    | succ i ih =>
      have h2 := hb_arc_step hτ hS CA hA hB hSN hSNB hpos g hgc i.succ
      rw [← CA.arc.same_face i] at h2
      linarith
  have hLR : g CA.bL ≤ g CA.bR := by
    have h := hmono (Fin.last CA.m)
    rwa [CA.arc.start, CA.arc.stop] at h
  rcases CA.holes with ⟨hL, hR⟩ | ⟨hL, -⟩
  · exfalso
    rw [hL, hR] at hLR
    linarith
  · exact hL

end CylPot

/-! ## 条带 0 上 `ψ_A − ψ_B − g` 为常数 -/

namespace TorusCoords

variable {τ : M.TorusCoords}

/-- 普覆面高绕顶点转一格。 -/
lemma rbc_face_σ {C : Finset D} {ψ : τ.cover.Face → ℤ} (hC : τ.IsHeight C ψ) (w : D) (z : ℤ × ℤ) :
    ψ (τ.cover.face (M.σ w, z)) = ψ (τ.cover.face (w, z)) + M.flow C w := by
  have h := hC.rot (M.σ.symm w, z)
  simp only [Equiv.apply_symm_apply] at h
  have e1 : τ.cover.cornerFace (w, z) = τ.cover.face (M.σ w, z) := rfl
  have e2 : τ.cover.cornerFace (M.σ.symm w, z) = τ.cover.face (w, z) := by
    show τ.cover.face (τ.cover.σ (M.σ.symm w, z)) = _
    rw [cover_σ_apply, Equiv.apply_symm_apply]
  rw [e1, e2] at h
  exact h

/-- 普覆面高跨过一条边。 -/
lemma rbc_face_α {C : Finset D} {ψ : τ.cover.Face → ℤ} (hC : τ.IsHeight C ψ) (p : D × ℤ × ℤ) :
    ψ (τ.cover.face (τ.cover.α p)) = ψ (τ.cover.face p) + M.flow C p.1 := by
  rw [← τ.cover.cornerFace_eq]
  show ψ (τ.cover.face (τ.cover.σ p)) = _
  rw [cover_σ_apply]
  exact rbc_face_σ hC p.1 p.2

/-- 沿扇区：`ψ (face (σ (outC i), z)) = ψ (face (σ (inC i), z)) + 1`。 -/
lemma rbc_sector {C : Finset D} {ψ : τ.cover.Face → ℤ} (hC : τ.IsHeight C ψ)
    (hpos : PosCross S C) (i : Fin (n + 1)) (z : ℤ × ℤ) :
    ψ (τ.cover.face (M.σ (S.outC i), z)) = ψ (τ.cover.face (M.σ (S.inC i), z)) + 1 := by
  rw [← S.pow_sectorLen i]
  have hP : ψ (τ.cover.cornerFace ((M.σ ^ S.sectorLen i) (S.inC i), z)) =
      ψ (τ.cover.cornerFace (S.inC i, z)) +
      ∑ j ∈ Finset.range (S.sectorLen i), M.flow C ((M.σ ^ (j + 1)) (S.inC i)) :=
    potential_pow' (π := M.σ) (G := fun c => ψ (τ.cover.cornerFace (c, z)))
      (h := M.flow C) (fun c => hC.rot (c, z)) _ _
  rw [← S.sum_sector (M.flow C) i, hpos i] at hP
  exact hP

variable {A B : Finset D} {ψA ψB : τ.cover.Face → ℤ} {g : S.cut.Face → ℤ}

/-- 条带中的不变量 `ψ_A − ψ_B − g`。 -/
def rbcG (ψA ψB : τ.cover.Face → ℤ) (g : S.cut.Face → ℤ) (p : D × ℤ × ℤ) : ℤ :=
  ψA (τ.cover.face p) - ψB (τ.cover.face p) - g (S.cut.face p.1)

lemma rbcG_α (hA : τ.IsHeight A ψA) (hB : τ.IsHeight B ψB)
    (hg : ∀ x, g (S.cut.cornerFace (S.cut.σ x)) =
      g (S.cut.cornerFace x) + (M.flow A (S.cut.σ x) - M.flow B (S.cut.σ x)))
    (p : D × ℤ × ℤ) : rbcG (S := S) ψA ψB g (τ.cover.α p) = rbcG (S := S) ψA ψB g p := by
  have hg2 : ∀ x, g (S.cut.face (M.α x)) = g (S.cut.face x) + (M.flow A x - M.flow B x) :=
    (facePot_iff g (fun x => M.flow A x - M.flow B x)).1 hg
  unfold rbcG
  rw [rbc_face_α hA, rbc_face_α hB, cover_α_apply, hg2]
  ring

lemma rbcG_σ (hS : S.IsSimple) (hA : τ.IsHeight A ψA) (hB : τ.IsHeight B ψB)
    (hpA : PosCross S A) (hpB : PosCross S B)
    (hg : ∀ x, g (S.cut.cornerFace (S.cut.σ x)) =
      g (S.cut.cornerFace x) + (M.flow A (S.cut.σ x) - M.flow B (S.cut.σ x)))
    (x : D) (z : ℤ × ℤ) :
    rbcG (S := S) ψA ψB g (S.cut.σ x, z) = rbcG (S := S) ψA ψB g (x, z) := by
  have hg' : ∀ w, g (S.cut.face (S.cut.σ w)) = g (S.cut.face w) + (M.flow A w - M.flow B w) := by
    intro w
    have h := hg (S.cut.σ.symm w)
    rw [Equiv.apply_symm_apply] at h
    have e1 : S.cut.cornerFace w = S.cut.face (S.cut.σ w) := rfl
    have e2 : S.cut.cornerFace (S.cut.σ.symm w) = S.cut.face w := by
      show S.cut.face (S.cut.σ (S.cut.σ.symm w)) = _
      rw [Equiv.apply_symm_apply]
    rw [e1, e2] at h
    exact h
  unfold rbcG
  rw [hg']
  by_cases hx : ∃ i, x = S.inC i ∨ x = S.outC i
  · obtain ⟨i, rfl | rfl⟩ := hx
    · rw [VFCurve.cut_σ_inC hS]
      have hAs := rbc_sector hA hpA i z
      have hBs := rbc_sector hB hpB i z
      have hA1 := rbc_face_σ hA (S.inC i) z
      have hB1 := rbc_face_σ hB (S.inC i) z
      show ψA (τ.cover.face (M.σ (S.outC i), z)) - ψB (τ.cover.face (M.σ (S.outC i), z)) -
        (g (S.cut.face (S.inC i)) + (M.flow A (S.inC i) - M.flow B (S.inC i))) =
        ψA (τ.cover.face (S.inC i, z)) - ψB (τ.cover.face (S.inC i, z)) - g (S.cut.face (S.inC i))
      linarith
    · rw [VFCurve.cut_σ_outC hS]
      have hAs := rbc_sector hA hpA i z
      have hBs := rbc_sector hB hpB i z
      have hA1 := rbc_face_σ hA (S.outC i) z
      have hB1 := rbc_face_σ hB (S.outC i) z
      show ψA (τ.cover.face (M.σ (S.inC i), z)) - ψB (τ.cover.face (M.σ (S.inC i), z)) -
        (g (S.cut.face (S.outC i)) + (M.flow A (S.outC i) - M.flow B (S.outC i))) =
        ψA (τ.cover.face (S.outC i, z)) - ψB (τ.cover.face (S.outC i, z)) - g (S.cut.face (S.outC i))
      linarith
  · push Not at hx
    rw [VFCurve.cut_σ_of_ne (fun i => hx i)]
    have hA1 := rbc_face_σ hA x z
    have hB1 := rbc_face_σ hB x z
    show ψA (τ.cover.face (M.σ x, z)) - ψB (τ.cover.face (M.σ x, z)) -
      (g (S.cut.face x) + (M.flow A x - M.flow B x)) =
      ψA (τ.cover.face (x, z)) - ψB (τ.cover.face (x, z)) - g (S.cut.face x)
    linarith

/-- **条带中 `ψ_A − ψ_B − g` 不变**。 -/
theorem rbcG_cylReach (hS : S.IsSimple) (hA : τ.IsHeight A ψA) (hB : τ.IsHeight B ψB)
    (hpA : PosCross S A) (hpB : PosCross S B)
    (hg : ∀ x, g (S.cut.cornerFace (S.cut.σ x)) =
      g (S.cut.cornerFace x) + (M.flow A (S.cut.σ x) - M.flow B (S.cut.σ x)))
    {p q : D × ℤ × ℤ} (h : τ.CylReach S p q) :
    rbcG (S := S) ψA ψB g q = rbcG (S := S) ψA ψB g p := by
  induction h with
  | refl => rfl
  | tail _ hst ih =>
    rename_i y w _
    rcases hst with rfl | rfl
    · rw [rbcG_σ hS hA hB hpA hpB hg]; exact ih
    · rw [rbcG_α hA hB hg]; exact ih

end TorusCoords

end GNW.CMap
