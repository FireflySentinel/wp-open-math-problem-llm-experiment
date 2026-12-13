module

public import GNW.TorusCylGlueFamSetup

@[expose] public section

/-!
# 粘回第 1 步：接线定向（GNW/TorusCylGlueFam.lean 用）

在 `K = CD.K hMs hZ` 上用 `exists_orientation`，标记 `st v := ∃ j, j.val < Kk ∧ v = K.t j`：
度一的点是非略过端点 `t i`，`t (π i)` 与它可达、度一，且 `i`、`π i` 一个在前 `Kk` 个、另一个在
第 `Kk + e1` 到 `2 Kk + e1 - 1` 个（`pairing_fix_iff`、`pairing_high_low`、`pairing_low_high`）；
`noCycle` 给出每条半边走得到某个端点，它的度不是零，故为一。覆盖全盘（`Spans`）给出端点与中心点
以外的盘点度为二。
-/

open Equiv Function

set_option linter.unusedSectionVars false

namespace GNW.CMap

variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D} {n : ℕ} {S : M.VFCurve n}

namespace CylDisc

variable {CA : CylArc S} (CD : CylDisc CA)

/-- **接线定向**。 -/
theorem fam_orient (hMs : M.IsSimple) (hZ : S.cut.IsSphere)
    (F : Finset (D ⊕ (Fin (CD.m' + 1) × Bool))) (hF : (CD.K hMs hZ).IsLinkage CD.pairing F)
    (hspan : (CD.K hMs hZ).Spans F) : ∃ O, CD.FamOrient hMs hZ F O := by
  classical
  -- 标记：前 `Kk` 个端点
  let st : (CA.disc.addApex CD.m' CD.c).Vertex → Prop :=
    fun v => ∃ j : Fin (CD.m' + 1), j.val < CD.Kk ∧ v = (CD.K hMs hZ).t j
  have hst_t : ∀ j : Fin (CD.m' + 1), st ((CD.K hMs hZ).t j) ↔ j.val < CD.Kk := by
    intro j
    constructor
    · rintro ⟨j', hj', h⟩
      obtain rfl := CD.fam_t_inj hMs hZ h
      exact hj'
    · intro h
      exact ⟨j, h, rfl⟩
  -- 端点的度
  have hdeg1 : ∀ j : Fin (CD.m' + 1), CD.pairing.π j ≠ j →
      (CA.disc.addApex CD.m' CD.c).degIn F ((CD.K hMs hZ).t j) = 1 := by
    intro j hj
    have h := hF.deg_t j
    split_ifs at h with h'
    · exact absurd h' hj
    · exact h
  have hdeg0 : ∀ j : Fin (CD.m' + 1), CD.pairing.π j = j →
      (CA.disc.addApex CD.m' CD.c).degIn F ((CD.K hMs hZ).t j) = 0 := by
    intro j hj
    have h := hF.deg_t j
    split_ifs at h with h'
    · exact h
    · exact absurd hj h'
  have hdeg01 : ∀ j : Fin (CD.m' + 1),
      (CA.disc.addApex CD.m' CD.c).degIn F ((CD.K hMs hZ).t j) ≤ 1 := by
    intro j
    have h := hF.deg_t j
    split_ifs at h <;> omega
  -- 度一的点：配对的另一端
  have hst : ∀ v, (CA.disc.addApex CD.m' CD.c).degIn F v = 1 →
      ∃ w, w ≠ v ∧ (CA.disc.addApex CD.m' CD.c).degIn F w = 1 ∧
        (CA.disc.addApex CD.m' CD.c).FReach F v w ∧ (st v ↔ ¬ st w) := by
    intro v hv
    have hex : ∃ i : Fin (CD.m' + 1), v = (CD.K hMs hZ).t i := by
      by_contra hcon
      exact hF.deg_ne_one v (fun i hi => hcon ⟨i, hi⟩) hv
    obtain ⟨i, rfl⟩ := hex
    have hπi : CD.pairing.π i ≠ i := by
      intro h
      rw [hdeg0 i h] at hv
      omega
    refine ⟨(CD.K hMs hZ).t (CD.pairing.π i), fun h => hπi (CD.fam_t_inj hMs hZ h), ?_,
      hF.conn i, ?_⟩
    · apply hdeg1
      rw [CD.pairing.invol]
      exact Ne.symm hπi
    · rw [hst_t, hst_t]
      rcases Nat.lt_or_ge i.val CD.Kk with hi | hi
      · have := CD.pairing_high_low i hi
        constructor
        · intro _ h
          omega
        · intro _
          exact hi
      · have hi2 : CD.Kk + CD.e1 ≤ i.val ∧ i.val < 2 * CD.Kk + CD.e1 := by
          by_contra hc
          exact hπi ((CD.pairing_fix_iff i).2 (by omega))
        have := CD.pairing_low_high i hi2.1 hi2.2
        constructor
        · intro h
          omega
        · intro h
          exact absurd this h
  -- 每条半边走得到度一的点
  have hacyc : ∀ d ∈ F, ∃ w, (CA.disc.addApex CD.m' CD.c).degIn F w = 1 ∧
      (CA.disc.addApex CD.m' CD.c).FReach F ((CA.disc.addApex CD.m' CD.c).vert d) w := by
    intro d hd
    obtain ⟨i, hi⟩ := hF.noCycle d hd
    refine ⟨_, ?_, hi⟩
    have hpos : 0 < (CA.disc.addApex CD.m' CD.c).degIn F ((CD.K hMs hZ).t i) := by
      unfold CMap.degIn
      rw [Finset.card_pos]
      rcases Relation.ReflTransGen.cases_tail hi with h | ⟨c, _, e, he, _, hec⟩
      · exact ⟨d, Finset.mem_filter.2 ⟨hd, h.symm⟩⟩
      · exact ⟨_, Finset.mem_filter.2 ⟨hF.α_mem e he, hec⟩⟩
    have h := hF.deg_t i
    split_ifs at h <;> omega
  obtain ⟨O, hOF, hOα, hOcnt⟩ :=
    (CA.disc.addApex CD.m' CD.c).exists_orientation F hF.α_mem hF.deg_le st hst hacyc
  refine ⟨O, ⟨hOF, hOα, ?_, ?_, ?_⟩⟩
  · -- 端点与中心点以外的盘点：度二
    intro v hv hvt
    have h0 : (CA.disc.addApex CD.m' CD.c).degIn F v ≠ 0 := by
      have hs : (CA.disc.addApex CD.m' CD.c).degIn F v ≠ 0 ∨
          ∃ i : Fin (CD.m' + 1), v = (CD.K hMs hZ).t i := hspan v hv
      rcases hs with h | ⟨i, hi⟩
      · exact h
      · exact absurd hi (hvt i)
    have h2 : (CA.disc.addApex CD.m' CD.c).degIn F v = 2 := by
      have h1 := hF.deg_ne_one v hvt
      have := hF.deg_le v
      omega
    rw [(hOcnt v).1, (hOcnt v).2, ite_eq_left (Or.inl h2), ite_eq_left (Or.inl h2)]
    exact ⟨rfl, rfl⟩
  · -- 端点的出度
    intro j
    rw [(hOcnt ((CD.K hMs hZ).t j)).1]
    by_cases hj : j.val < CD.Kk
    · have hπ : CD.pairing.π j ≠ j := fun h => by
        have := (CD.pairing_fix_iff j).1 h
        omega
      rw [ite_eq_left hj, ite_eq_left (Or.inr ⟨hdeg1 j hπ, (hst_t j).2 hj⟩)]
    · rw [ite_eq_right hj, ite_eq_right]
      rintro (h | ⟨_, h⟩)
      · have := hdeg01 j
        omega
      · exact hj ((hst_t j).1 h)
  · -- 端点的入度
    intro j
    rw [(hOcnt ((CD.K hMs hZ).t j)).2]
    by_cases hj : CD.Kk + CD.e1 ≤ j.val ∧ j.val < 2 * CD.Kk + CD.e1
    · have hπ : CD.pairing.π j ≠ j := fun h => by
        have := (CD.pairing_fix_iff j).1 h
        omega
      rw [ite_eq_left hj, ite_eq_left (Or.inr ⟨hdeg1 j hπ, fun h => by
        have := (hst_t j).1 h
        omega⟩)]
    · rw [ite_eq_right hj, ite_eq_right]
      rintro (h | ⟨h1, h⟩)
      · have := hdeg01 j
        omega
      · refine h ((hst_t j).2 ?_)
        by_contra hk
        have hπ : CD.pairing.π j = j := (CD.pairing_fix_iff j).2 (by omega)
        rw [hdeg0 j hπ] at h1
        omega

end CylDisc

end GNW.CMap
