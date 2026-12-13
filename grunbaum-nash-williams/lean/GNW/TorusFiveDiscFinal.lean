module

public import GNW.TorusFiveDiscWLinks
public import GNW.TorusFiveDiscConcrete
public import GNW.TorusFiveDiscGlueCover

@[expose] public section

/-!
# PROOF.md 5.5：两个改接点给出 Hamilton 圈

`FiveData.hamiltonian_of_rewiring_final`：普覆接口（`F.exists_coverFrame`）→ `J₊`、`J₋` 的行段与盘
（`RowGraph.exists_discs_of_rewiring`）→ 两盘翻转后的 Tutte 接线写成普覆中的盘路
（`JDisc.dlinks_plus`、`JDisc.dlinks_minus`）→ 粘回（`GlueCover.isHamiltonian_of_links`）。
-/

namespace GNW.CMap.TorusCoords.FiveData

open SimpleGraph GNW.Five

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {ρ : G.RotationSystem} {τ : ρ.toCMap.TorusCoords} (F : FiveData ρ τ)

/-- **PROOF.md 5.5**：两个改接点给出 Hamilton 圈。 -/
theorem hamiltonian_of_rewiring_final {Pm Qm : F.coverRowGraph.X}
    (h : F.coverRowGraph.RewiringPoints Pm Qm) : G.IsHamiltonian := by
  classical
  obtain ⟨Fr⟩ := F.exists_coverFrame
  obtain ⟨JRp, JRm, JDp, JDm, hxp, hyp, hxm, hym, hlop, hhip, hlom, hhim, -, -, -⟩ :=
    RowGraph.exists_discs_of_rewiring Fr h
  obtain ⟨aP, DLp, haP, hplusP, hstrP⟩ := JDp.dlinks_plus h F.h4 hxp hyp hlop hhip
  obtain ⟨bM, DLm, hbM, hminusM, hzeroM, hstrM⟩ := JDm.dlinks_minus h F.h4 hxm hym hlom hhim
  refine GlueCover.isHamiltonian_of_links JRp JRm Fr h ⟨hlop, hhip⟩ ⟨hlom, hhim⟩ DLp DLm
    (GNW.fg_two_lt_card F.h4) ?_ ?_ hplusP hminusM hzeroM hstrP hstrM
  · show JRm.q (JRm.r₁ + ((bM : ℕ) : ℤ)) = _
    rw [hbM, hym]
  · show JRp.p (JRp.r₁ + ((aP : ℕ) : ℤ)) = _
    rw [haP, hxp]

end GNW.CMap.TorusCoords.FiveData
