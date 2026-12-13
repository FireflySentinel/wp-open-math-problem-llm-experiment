module

public import GNW.TorusCylGlueFamSetup

@[expose] public section

/-!
# 粘回第 2 步：定向接线给出覆盖全部顶点的圈组（GNW/TorusCylGlueFam.lean 用）

`A' = {d | inl d ∈ O}`。盘顶点 `x` 处 `A'` 的出（入）数等于 `N` 的顶点 `apexIncl x` 处 `O` 的出（入）数。
没被切开的原顶点在盘中只有一份，不是端点，出入各一。被切开的原顶点：`A'` 的出边落在某个出数为一的端点，
即前 `Kk` 个端点之一，整份在扇区内（`High`），而扇区内的半边都在同一份（`high_eq`），故出边至多一条；
`high_ex`、`high_part` 给出一条。入边同理用 `Low`。于是 `A'` 是圈组，经过每个原顶点，且满足 `LocPos`。
-/

open Equiv Function

set_option linter.unusedSectionVars false

namespace GNW.CMap

variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D} {n : ℕ} {S : M.VFCurve n}

namespace CylDisc

variable {CA : CylArc S} (CD : CylDisc CA)

/-- **定向接线给出圈组**。 -/
theorem fam_count (hMs : M.IsSimple) (hZ : S.cut.IsSphere)
    {F O : Finset (D ⊕ (Fin (CD.m' + 1) × Bool))} (hF : (CD.K hMs hZ).IsLinkage CD.pairing F)
    (hO : CD.FamOrient hMs hZ F O) {A' : Finset D} (hA'O : ∀ d, d ∈ A' ↔ Sum.inl d ∈ O) :
    M.IsFamily A' ∧ (∀ v : M.Vertex, ∃ d ∈ A', M.vert d = v) ∧ CA.LocPos A' := by
  -- 盘顶点处 `A'` 的出入数等于 `O` 的出入数
  have hout : ∀ x : CA.disc.Vertex, (A'.filter fun d => CA.disc.vert d = x).card =
      (O.filter fun z => (CA.disc.addApex CD.m' CD.c).vert z = CA.disc.apexIncl CD.c x).card := by
    intro x
    refine Finset.card_bij (fun d _ => Sum.inl d) ?_ ?_ ?_
    · intro d hd
      rw [Finset.mem_filter] at hd ⊢
      exact ⟨(hA'O d).1 hd.1, by rw [CD.fam_vl, hd.2]⟩
    · intro d _ d' _ h
      exact Sum.inl_injective h
    · intro z hz
      rw [Finset.mem_filter] at hz
      obtain ⟨d, rfl⟩ := CD.fam_inl hMs hZ hF (hO.sub hz.1)
      rw [CD.fam_vl] at hz
      exact ⟨d, Finset.mem_filter.2 ⟨(hA'O d).2 hz.1, CA.disc.apexIncl_injective CD.fam_hc hz.2⟩,
        rfl⟩
  have hin : ∀ x : CA.disc.Vertex, (A'.filter fun d => CA.disc.head d = x).card =
      (O.filter fun z => (CA.disc.addApex CD.m' CD.c).head z = CA.disc.apexIncl CD.c x).card := by
    intro x
    refine Finset.card_bij (fun d _ => Sum.inl d) ?_ ?_ ?_
    · intro d hd
      rw [Finset.mem_filter] at hd ⊢
      exact ⟨(hA'O d).1 hd.1, by rw [CD.fam_hl, hd.2]⟩
    · intro d _ d' _ h
      exact Sum.inl_injective h
    · intro z hz
      rw [Finset.mem_filter] at hz
      obtain ⟨d, rfl⟩ := CD.fam_inl hMs hZ hF (hO.sub hz.1)
      rw [CD.fam_hl] at hz
      exact ⟨d, Finset.mem_filter.2 ⟨(hA'O d).2 hz.1, CA.disc.apexIncl_injective CD.fam_hc hz.2⟩,
        rfl⟩
  -- 每个盘顶点处出入数至多一
  have hle : ∀ x : CA.disc.Vertex, (A'.filter fun d => CA.disc.vert d = x).card ≤ 1 ∧
      (A'.filter fun d => CA.disc.head d = x).card ≤ 1 := by
    intro x
    rw [hout, hin]
    by_cases ht : ∃ j, CA.disc.apexIncl CD.c x = (CD.K hMs hZ).t j
    · obtain ⟨j, hj⟩ := ht
      rw [hj, hO.term_out j, hO.term_in j]
      constructor <;> split_ifs <;> omega
    · push Not at ht
      have := hO.inner _ (CD.fam_ne_ω hMs hZ x) ht
      omega
  -- 被切开的顶点处 `A'` 的出边在扇区内
  have hhigh : ∀ d ∈ A', CA.Split d → CA.High d := by
    intro d hd hs
    obtain ⟨j, hj⟩ := CD.split d hs
    have hmem : Sum.inl d ∈
        O.filter fun z => (CA.disc.addApex CD.m' CD.c).vert z = (CD.K hMs hZ).t j := by
      rw [Finset.mem_filter, CD.fam_vl, CD.fam_apexIncl_eq_t_iff hMs hZ]
      exact ⟨(hA'O d).1 hd, hj⟩
    have hpos := Finset.card_pos.2 ⟨_, hmem⟩
    rw [hO.term_out j] at hpos
    split_ifs at hpos with hjK
    · exact CD.high j hjK d hj
    · omega
  -- 被切开的顶点处 `A'` 的入边反向后在扇区外
  have hlow : ∀ e ∈ A', CA.Split (M.α e) → CA.Low (M.α e) := by
    intro e he hs
    obtain ⟨j, hj⟩ := CD.split (M.α e) hs
    have hmem : Sum.inl e ∈
        O.filter fun z => (CA.disc.addApex CD.m' CD.c).head z = (CD.K hMs hZ).t j := by
      rw [Finset.mem_filter, CD.fam_hl, CD.fam_apexIncl_eq_t_iff hMs hZ]
      exact ⟨(hA'O e).1 he, hj⟩
    have hpos := Finset.card_pos.2 ⟨_, hmem⟩
    rw [hO.term_in j] at hpos
    split_ifs at hpos with hjK
    · exact CD.low j hjK.1 hjK.2 (M.α e) hj
    · omega
  -- 每个原顶点处 `A'` 出入各一
  have hcnt : ∀ v : M.Vertex, (A'.filter fun d => M.vert d = v).card = 1 ∧
      (A'.filter fun d => M.head d = v).card = 1 := by
    intro v
    obtain ⟨d0, rfl⟩ := M.vert_surjective v
    by_cases hs0 : CA.Split d0
    · constructor
      · apply le_antisymm
        · apply Finset.card_le_one.2
          intro e he e' he'
          rw [Finset.mem_filter] at he he'
          have hse : CA.Split e := (CA.split_iff_of_vert_eq he.2).2 hs0
          have hse' : CA.Split e' := (CA.split_iff_of_vert_eq he'.2).2 hs0
          have hv : CA.disc.vert e = CA.disc.vert e' :=
            CD.high_eq hse (hhigh e he.1 hse) (hhigh e' he'.1 hse') (he.2.trans he'.2.symm)
          exact Finset.card_le_one.1 (hle (CA.disc.vert e)).1 e
            (Finset.mem_filter.2 ⟨he.1, rfl⟩) e' (Finset.mem_filter.2 ⟨he'.1, hv.symm⟩)
        · obtain ⟨d', hd'v, hH⟩ := CD.high_ex d0 hs0
          obtain ⟨j, hjK, hj⟩ := CD.high_part ((CA.split_iff_of_vert_eq hd'v).2 hs0) hH
          have h1 := hO.term_out j
          rw [ite_eq_left hjK] at h1
          obtain ⟨z, hz⟩ := Finset.card_pos.1 (Nat.one_pos.trans_eq h1.symm)
          rw [Finset.mem_filter] at hz
          obtain ⟨e, rfl⟩ := CD.fam_inl hMs hZ hF (hO.sub hz.1)
          rw [CD.fam_vl, CD.fam_apexIncl_eq_t_iff hMs hZ] at hz
          refine Finset.card_pos.2 ⟨e, Finset.mem_filter.2 ⟨(hA'O e).2 hz.1, ?_⟩⟩
          exact (CA.vert_eq_of_disc_vert_eq (hz.2.trans hj.symm)).trans hd'v
      · apply le_antisymm
        · apply Finset.card_le_one.2
          intro e he e' he'
          rw [Finset.mem_filter] at he he'
          have he2 : M.vert (M.α e) = M.vert d0 := he.2
          have he2' : M.vert (M.α e') = M.vert d0 := he'.2
          have hse : CA.Split (M.α e) := (CA.split_iff_of_vert_eq he2).2 hs0
          have hse' : CA.Split (M.α e') := (CA.split_iff_of_vert_eq he2').2 hs0
          have hv : CA.disc.vert (M.α e) = CA.disc.vert (M.α e') :=
            CD.low_eq hse (hlow e he.1 hse) (hlow e' he'.1 hse') (he2.trans he2'.symm)
          have hv' : CA.disc.head e' = CA.disc.head e := hv.symm
          exact Finset.card_le_one.1 (hle (CA.disc.head e)).2 e
            (Finset.mem_filter.2 ⟨he.1, rfl⟩) e' (Finset.mem_filter.2 ⟨he'.1, hv'⟩)
        · obtain ⟨d', hd'v, hL⟩ := CD.low_ex d0 hs0
          obtain ⟨j, hj1, hj2, hj⟩ := CD.low_part ((CA.split_iff_of_vert_eq hd'v).2 hs0) hL
          have h1 := hO.term_in j
          rw [ite_eq_left ⟨hj1, hj2⟩] at h1
          obtain ⟨z, hz⟩ := Finset.card_pos.1 (Nat.one_pos.trans_eq h1.symm)
          rw [Finset.mem_filter] at hz
          obtain ⟨e, rfl⟩ := CD.fam_inl hMs hZ hF (hO.sub hz.1)
          rw [CD.fam_hl, CD.fam_apexIncl_eq_t_iff hMs hZ] at hz
          refine Finset.card_pos.2 ⟨e, Finset.mem_filter.2 ⟨(hA'O e).2 hz.1, ?_⟩⟩
          have h2 : CA.disc.vert (M.α e) = CA.disc.vert d' := hz.2.trans hj.symm
          exact (CA.vert_eq_of_disc_vert_eq h2).trans hd'v
    · have hiff : ∀ e, M.vert e = M.vert d0 ↔ CA.disc.vert e = CA.disc.vert d0 := fun e =>
        ⟨fun h => (CA.disc_vert_eq_of_not_split hs0 h.symm).symm, CA.vert_eq_of_disc_vert_eq⟩
      have hiff' : ∀ e, M.head e = M.vert d0 ↔ CA.disc.head e = CA.disc.vert d0 := fun e =>
        hiff (M.α e)
      have hinner := hO.inner _ (CD.fam_ne_ω hMs hZ (CA.disc.vert d0)) (CD.fam_not_t hMs hZ hs0)
      constructor
      · rw [Finset.filter_congr (fun e _ => hiff e), hout]
        exact hinner.1
      · rw [Finset.filter_congr (fun e _ => hiff' e), hin]
        exact hinner.2
  refine ⟨⟨fun v => (hcnt v).1.le, fun v => (hcnt v).2.trans (hcnt v).1.symm,
    fun d hd hαd => ?_⟩, fun v => ?_, ⟨hhigh, hlow⟩⟩
  · have h1 := (hO.α_iff _ (hO.sub ((hA'O d).1 hd))).1 ((hA'O d).1 hd)
    rw [CMap.addApex_α_inl] at h1
    exact h1 ((hA'O (M.α d)).1 hαd)
  · obtain ⟨d, hd⟩ := Finset.card_pos.1 (Nat.one_pos.trans_eq (hcnt v).1.symm)
    rw [Finset.mem_filter] at hd
    exact ⟨d, hd.1, hd.2⟩

end CylDisc

end GNW.CMap
