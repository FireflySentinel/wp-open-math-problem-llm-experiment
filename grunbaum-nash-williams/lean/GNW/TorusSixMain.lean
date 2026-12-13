module

public import GNW.TorusSixDisc
public import GNW.TorusSixArc
public import GNW.TorusSixLayout

@[expose] public section

/-!
# 第 6 节的合成

`six_hamiltonian_core`：由 `SixData`、层圈（GNW/TorusSixLevel.lean）、先升后降的截弧（GNW/TorusSixArc.lean）、
盘与端点排列（GNW/TorusCylDisc.lean 的 `CylDisc` 与 `CylDisc.Layout`）、`Q` 的接线与叶数
（GNW/TorusSixDisc.lean）得到 Hamilton 圈。
-/

open Equiv Function Fin.NatCast

set_option linter.unusedSectionVars false

namespace GNW.CMap.TorusCoords

open SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- `PosCross` 的圈组经过 `S` 的每个顶点。 -/
theorem exists_mem_of_posCross {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D} {n : ℕ}
    {S : M.VFCurve n} {Q : Finset D} (h : PosCross S Q) (i : Fin (n + 1)) :
    ∃ d ∈ Q, M.vert d = S.vertex i := by
  classical
  by_contra hcon
  push Not at hcon
  have h1 := h i
  have hle : ∑ d ∈ S.sector i, M.flow Q d ≤ 0 := by
    apply Finset.sum_nonpos
    intro d hd
    have hdQ : d ∉ Q := fun hdQ => hcon d hdQ (VFCurve.mem_sector_vert hd)
    unfold CMap.flow
    rw [if_neg hdQ]
    split_ifs <;> norm_num
  omega

/-- **第 6 节**（给定设定与端点排列的存在）。 -/
theorem six_hamiltonian_core (h4 : G.IsKVertexConnected 4) (hnp : ¬ G.IsPlanar)
    (ρ : G.RotationSystem) (hT : ρ.toCMap.IsTorus) {τ : ρ.toCMap.TorusCoords} (hτ : τ.IsGood)
    (hZ : τ.ZeroClassBd) (E : SixData τ)
    (hlay : ∀ CA : CylArc E.S, CA.bL = E.S.hOut → CA.bR = E.S.hIn →
      ∃ CD : CylDisc CA, Nonempty CD.Layout) :
    G.IsHamiltonian := by
  obtain ⟨Q, hQh, hQf, hQ1, hQpos, hIsH, hQL, hQR, hQlev⟩ := E.exists_levelCycle hτ hZ hT
  obtain ⟨CA, hbL, hbR, p, hpm, hup, hdown⟩ :=
    E.exists_peakArc hτ hZ hT hQf hQ1 hQpos hIsH hQL hQR hQlev
  have hZcyl : E.S.cut.IsSphere := cut_isSphere_of_tight hT hτ E.hA E.hS E.tight_A
  obtain ⟨CD, ⟨L⟩⟩ := hlay CA hbL hbR
  have hprof : ∀ k, CA.QUp Q k ∨ CA.QDown Q k := by
    intro k
    by_cases hk : k.val ≤ p
    · exact Or.inl (hup k hk)
    · exact Or.inr (hdown k (by omega))
  have hcross := CA.cross_of_profile E.hS hQf hQpos hprof
  have hQS : ∀ i, ∃ d ∈ Q, ρ.toCMap.vert d = E.S.vertex i := exists_mem_of_posCross hQpos
  have hsplit : ∃ d ∈ Q, CA.Split d := by
    obtain ⟨d, hd, hdv⟩ := hQS 0
    exact ⟨d, hd, Or.inl ⟨0, hdv⟩⟩
  obtain ⟨P, hlink, hfix, hsym, hP⟩ :=
    CD.exists_qLinkage ρ.toCMap_isSimple hZcyl hQf hQ1 hsplit hcross
  have hnc : P.NonCrossing := hlink.nonCrossing
  obtain ⟨s1, s2, s3, s4, s5, s6, s7, s8⟩ := CD.qSign_layout E.hS hbL hQf hQpos hpm hup hdown L
  have hpeak := CD.peak_not_both E.hS hQf hQ1 ⟨_, (hQS 0).choose_spec.1, 0,
    (hQS 0).choose_spec.2⟩ hQpos hfix hP hsym hpm L
  have hl : P.leaves.card ≤ 3 :=
    leaves_le_three_of_layout P (CD.qSign Q) hfix hsym L.j₀ L.dir L.dir_pm CA.m p L.nR hpm L.size
      s1 s2 s3 s4 s5 s6 s7 s8 hpeak
  exact CylDisc.six_hamiltonian_of_disc h4 hnp ρ E.hS hZcyl CD hQf hQ1 hQS
    (CA.onQ_of_profile E.hS hQf hQpos hprof) hcross hlink hfix hP hnc hl

end GNW.CMap.TorusCoords
