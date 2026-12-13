module

public import GNW.TorusTightDefs
public import GNW.EmbeddingCut

@[expose] public section

/-!
# 沿紧围线切开后的分部求和（PROOF.md 3.2 表中 `L`、`R` 两侧的相对偏移）

`Z = S.cut` 是沿简单闭曲线 `S` 切开的地图，两个新面（洞）分别含全部新角 `inC i` 与全部新角 `outC i`。
若链 `c` 在 `Z` 上有面势 `g`（`g (face (α e)) = g (face e) + flowN c e`），则

  `pairN c = (g 洞_out − g 洞_in) • curveCls S`。

证明：分部求和 `∑ c d • ω d = −∑ g (face d) • ω d`；用 `M` 的面势 `G`（`G (φ d) = G d + ω d`）把
`ω d` 写成 `G (φ_Z d) − G d` 减去修正项，前者沿 `Z` 的面轨道求和抵消，修正项只在 `α (inC i)`、
`α (outC i)` 处非零，合起来是 `(g 洞_in − g 洞_out) • curveCls S`。
-/

open Equiv Function

namespace GNW

namespace CMap

variable {D : Type*} [Fintype D] [DecidableEq D]

/-- 分部求和：链 `c` 有面势 `g` 时，`∑ c d • ω d = −∑ g (face d) • ω d`（`ω` 反对称）。 -/
theorem sum_smul_eq_neg_sum_pot (M' : CMap D) (ω : D → ℤ × ℤ) (hω : ∀ d, ω (M'.α d) = -ω d)
    (c : D → ℤ) (g : M'.Face → ℤ)
    (hg : ∀ e, g (M'.face (M'.α e)) = g (M'.face e) + (c e - c (M'.α e))) :
    ∑ d, c d • ω d = -∑ d, g (M'.face d) • ω d := by
  set X := ∑ d, c d • ω d with hX
  set Y := ∑ d, g (M'.face d) • ω d with hY
  have hcα : ∑ d, c (M'.α d) • ω d = -X := by
    rw [← Equiv.sum_comp M'.α (fun d => c (M'.α d) • ω d)]
    simp only [M'.α_α', hω, smul_neg, Finset.sum_neg_distrib, hX]
  have hgα : ∑ d, g (M'.face (M'.α d)) • ω d = -Y := by
    rw [← Equiv.sum_comp M'.α (fun d => g (M'.face (M'.α d)) • ω d)]
    simp only [M'.α_α', hω, smul_neg, Finset.sum_neg_distrib, hY]
  have h1 : ∑ d, (c d - c (M'.α d)) • ω d = X + X := by
    simp only [sub_smul, Finset.sum_sub_distrib, hcα, ← hX, sub_neg_eq_add]
  have h2 : ∑ d, (c d - c (M'.α d)) • ω d = -Y - Y := by
    have e : ∀ d, (c d - c (M'.α d)) = g (M'.face (M'.α d)) - g (M'.face d) := fun d => by
      rw [hg]; ring
    simp only [e, sub_smul, Finset.sum_sub_distrib, hgα, ← hY]
  have h3 : X + X = -Y - Y := h1.symm.trans h2
  have h4 := congrArg Prod.fst h3
  have h5 := congrArg Prod.snd h3
  simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub, Prod.fst_neg,
    Prod.snd_neg] at h4 h5
  exact Prod.ext (by simp only [Prod.fst_neg]; linarith) (by simp only [Prod.snd_neg]; linarith)

namespace VFCurve

variable {M : CMap D} {n : ℕ} (S : M.VFCurve n)

/-- 切开后，面上的值乘 `ω` 求和只剩两个洞的贡献。 -/
theorem sum_pot_smul_ω_cut (τ : M.TorusCoords) (hS : S.IsSimple) (g : S.cut.Face → ℤ) :
    ∑ d, g (S.cut.face d) • τ.ω d =
      (g (S.cut.cornerFace (S.inC 0)) - g (S.cut.cornerFace (S.outC 0))) • τ.curveCls S := by
  obtain ⟨G, hG⟩ := τ.exists_facePotential
  set Hin := S.cut.cornerFace (S.inC 0) with hHin
  set Hout := S.cut.cornerFace (S.outC 0) with hHout
  have hsplit : ∀ d, τ.ω d = (G (S.cut.φ d) - G d) - (G (S.cut.φ d) - G (M.φ d)) := by
    intro d; rw [hG]; abel
  -- 沿 `Z` 的面轨道求和抵消
  have htel : ∑ d, g (S.cut.face d) • (G (S.cut.φ d) - G d) = 0 := by
    simp only [smul_sub, Finset.sum_sub_distrib]
    have : ∑ d, g (S.cut.face d) • G (S.cut.φ d) = ∑ d, g (S.cut.face d) • G d := by
      rw [← Equiv.sum_comp S.cut.φ (fun d => g (S.cut.face d) • G d)]
      simp only [S.cut.face_φ]
    rw [this, sub_self]
  -- 修正项
  set T1 : Finset D := Finset.univ.image fun i => M.α (S.inC i) with hT1
  set T2 : Finset D := Finset.univ.image fun i => M.α (S.outC i) with hT2
  have hinj1 : Injective fun i => M.α (S.inC i) :=
    fun i j h => inC_injective hS (M.α.injective h)
  have hinj2 : Injective fun i => M.α (S.outC i) :=
    fun i j h => outC_injective hS (M.α.injective h)
  have hdisj : Disjoint T1 T2 := by
    rw [Finset.disjoint_left]
    intro d h1 h2
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 h1
    obtain ⟨j, -, hj⟩ := Finset.mem_image.1 h2
    exact inC_ne_outC hS i j (M.α.injective hj).symm
  have hzero : ∀ d ∉ T1 ∪ T2, g (S.cut.face d) • (G (S.cut.φ d) - G (M.φ d)) = 0 := by
    intro d hd
    have hne : ∀ i, M.α d ≠ S.inC i ∧ M.α d ≠ S.outC i := by
      intro i
      constructor
      · intro h
        apply hd
        refine Finset.mem_union_left _ (Finset.mem_image.2 ⟨i, Finset.mem_univ _, ?_⟩)
        rw [← h, M.α_α']
      · intro h
        apply hd
        refine Finset.mem_union_right _ (Finset.mem_image.2 ⟨i, Finset.mem_univ _, ?_⟩)
        rw [← h, M.α_α']
    rw [cut_φ_of_ne hne, sub_self, smul_zero]
  have hface_in : ∀ i, S.cut.face (M.α (S.inC i)) = Hin := by
    intro i
    rw [hHin, ← cut_α S, ← cornerFace_eq, cut_cornerFace_inC hS i 0]
  have hface_out : ∀ i, S.cut.face (M.α (S.outC i)) = Hout := by
    intro i
    rw [hHout, ← cut_α S, ← cornerFace_eq, cut_cornerFace_outC hS i 0]
  have hcorr : ∑ d, g (S.cut.face d) • (G (S.cut.φ d) - G (M.φ d)) =
      (g Hin - g Hout) • ∑ i, (G (M.σ (S.outC i)) - G (M.σ (S.inC i))) := by
    rw [← Finset.sum_subset (Finset.subset_univ (T1 ∪ T2)) (fun d _ hd => hzero d hd),
      Finset.sum_union hdisj, hT1, hT2, Finset.sum_image (fun i _ j _ h => hinj1 h),
      Finset.sum_image (fun i _ j _ h => hinj2 h)]
    simp only [hface_in, hface_out, cut_φ_α_inC hS, cut_φ_α_outC hS, M.φ_apply, M.α_α']
    try rw [Finset.smul_sum]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [sub_smul, ← neg_sub (G (M.σ (S.outC i))) (G (M.σ (S.inC i))), smul_neg]
    abel
  have hcls := τ.curveCls_eq_sumG' S hG
  calc ∑ d, g (S.cut.face d) • τ.ω d
      = ∑ d, g (S.cut.face d) • (G (S.cut.φ d) - G d) -
          ∑ d, g (S.cut.face d) • (G (S.cut.φ d) - G (M.φ d)) := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun d _ => by rw [← smul_sub, ← hsplit]
    _ = (g Hin - g Hout) • τ.curveCls S := by
        rw [htel, hcorr, zero_sub, hcls, ← smul_neg, ← Finset.sum_neg_distrib]
        congr 1
        exact Finset.sum_congr rfl fun i _ => by rw [neg_sub]

/-- **切开后的分部求和**：链 `c` 在 `S.cut` 上有面势 `g`，则
`pairN c = (g 洞_out − g 洞_in) • curveCls S`。 -/
theorem pairN_eq_of_cut_pot (τ : M.TorusCoords) (hS : S.IsSimple) (c : D → ℤ)
    (g : S.cut.Face → ℤ) (hg : ∀ e, g (S.cut.face (M.α e)) = g (S.cut.face e) + M.flowN c e) :
    τ.pairN c =
      (g (S.cut.cornerFace (S.outC 0)) - g (S.cut.cornerFace (S.inC 0))) • τ.curveCls S := by
  unfold TorusCoords.pairN
  rw [sum_smul_eq_neg_sum_pot S.cut τ.ω (fun d => τ.ω_α d) c g (fun e => hg e),
    sum_pot_smul_ω_cut S τ hS g, ← neg_smul, neg_sub]

end VFCurve

end CMap

end GNW
