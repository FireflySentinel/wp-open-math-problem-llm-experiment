module

public import GNW.TorusCylGlueFamSetup

@[expose] public section

/-!
# 粘回第 3 步：圈组的每个圈都经过被切开的顶点（GNW/TorusCylGlueFam.lean 用）

反设圈 `C` 的半边都没被切开。`R := {N.vert (inl e) | e ∈ C}` 对 `F` 的一步封闭：从 `N.vert (inl e)`
出发的 `F` 半边 `inl f`，或 `inl f ∈ O`，则 `f` 是 `A'` 在该原顶点的唯一出边 `e`，头与 `famNext C e` 的
尾是同一盘顶点（该原顶点没被切开）；或 `α (inl f) ∈ O`，则 `α f` 是 `A'` 在该原顶点的唯一入边，它在 `C` 中。
`noCycle` 给出从 `N.vert (inl e)` 沿 `F` 走到某个端点，于是端点在 `R` 中，但端点在被切开的原顶点上，矛盾。
-/

open Equiv Function

set_option linter.unusedSectionVars false

namespace GNW.CMap

variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D} {n : ℕ} {S : M.VFCurve n}

namespace CylDisc

variable {CA : CylArc S} (CD : CylDisc CA)

/-- **每个圈都经过被切开的顶点**。 -/
theorem fam_cycles (hMs : M.IsSimple) (hZ : S.cut.IsSphere)
    {F O : Finset (D ⊕ (Fin (CD.m' + 1) × Bool))} (hF : (CD.K hMs hZ).IsLinkage CD.pairing F)
    (hO : CD.FamOrient hMs hZ F O) {A' : Finset D} (hA'O : ∀ d, d ∈ A' ↔ Sum.inl d ∈ O)
    (hA' : M.IsFamily A') : ∀ C ∈ M.famCycles A', ∃ d ∈ C, CA.Split d := by
  intro C hC
  by_contra hns
  push Not at hns
  obtain ⟨hCyc, hCA'⟩ := hA'.mem_famCycles hC
  have hCF : M.IsFamily C := hCyc.1
  obtain ⟨e0, he0⟩ := hCyc.2.1
  have he0O : Sum.inl e0 ∈ O := (hA'O e0).1 (hCA' he0)
  obtain ⟨i, hi⟩ := hF.noCycle _ (hO.sub he0O)
  -- `R y := ∃ e ∈ C, N.vert (inl e) = y` 对 `F` 的一步封闭
  have step : ∀ (e : D) (f : D ⊕ (Fin (CD.m' + 1) × Bool)), e ∈ C → f ∈ F →
      (CA.disc.addApex CD.m' CD.c).vert f = (CA.disc.addApex CD.m' CD.c).vert (Sum.inl e) →
      ∃ e' ∈ C, (CA.disc.addApex CD.m' CD.c).vert (Sum.inl e') =
        (CA.disc.addApex CD.m' CD.c).head f := by
    intro e f heC hfF hfv
    obtain ⟨f', rfl⟩ := CD.fam_inl hMs hZ hF hfF
    rw [CD.fam_vl, CD.fam_vl] at hfv
    have hdv : CA.disc.vert f' = CA.disc.vert e := CA.disc.apexIncl_injective CD.fam_hc hfv
    have hv : M.vert f' = M.vert e := CA.vert_eq_of_disc_vert_eq hdv
    by_cases hfO : Sum.inl f' ∈ O
    · have hf'A : f' ∈ A' := (hA'O f').2 hfO
      have hfe : f' = e := hA'.out_unique hf'A (hCA' heC) hv
      subst hfe
      refine ⟨M.famNext C f', hCF.famNext_mem heC, ?_⟩
      rw [CD.fam_vl, CD.fam_hl]
      congr 1
      exact CA.disc_vert_eq_of_not_split (hns _ (hCF.famNext_mem heC)) (hCF.vert_famNext heC)
    · have hαO : Sum.inl (M.α f') ∈ O := not_not.1 (mt (hO.α_iff _ hfF).2 hfO)
      have hαA : M.α f' ∈ A' := (hA'O _).2 hαO
      obtain ⟨h, hhC, hh⟩ := (hCF.exists_head_iff (M.vert e)).2 ⟨e, heC, rfl⟩
      have hhα : h = M.α f' := hA'.in_unique (hCA' hhC) hαA (by
        rw [hh, ← hv]
        show M.vert f' = M.vert (M.α (M.α f'))
        rw [M.α_α'])
      exact ⟨M.α f', hhα ▸ hhC, rfl⟩
  have key : ∀ w, (CA.disc.addApex CD.m' CD.c).FReach F
      ((CA.disc.addApex CD.m' CD.c).vert (Sum.inl e0)) w →
      ∃ e ∈ C, (CA.disc.addApex CD.m' CD.c).vert (Sum.inl e) = w := by
    intro w hw
    unfold CMap.FReach at hw
    induction hw with
    | refl => exact ⟨e0, he0, rfl⟩
    | tail _ hst ih =>
      obtain ⟨e, heC, he⟩ := ih
      obtain ⟨f, hfF, hfv, hfh⟩ := hst
      obtain ⟨e', he'C, he'⟩ := step e f heC hfF (hfv.trans he.symm)
      exact ⟨e', he'C, he'.trans hfh⟩
  obtain ⟨e, heC, he⟩ := key _ hi
  rw [CD.fam_vl] at he
  exact CD.fam_not_t hMs hZ (hns e heC) i he

end CylDisc

end GNW.CMap
