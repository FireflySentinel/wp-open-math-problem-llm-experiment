module

public import GNW.TorusFiveRows
public import GNW.TorusFiveAbstract
public import GNW.TorusFiveDiscFinal

@[expose] public section

/-!
# PROOF.md 5.5：由两个改接点得到 Hamilton 圈

`FiveData.hamiltonian_of_rewiring`：普覆行图 `F.coverRowGraph` 上有满足 `RewiringPoints` 的两个改接点时，
`G` 有 Hamilton 圈（两个盘的翻转与填满，再粘回）。
-/

namespace GNW.CMap.TorusCoords.FiveData

open SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {ρ : G.RotationSystem} {τ : ρ.toCMap.TorusCoords} (F : FiveData ρ τ)

/-- **PROOF.md 5.5**：两个改接点给出 Hamilton 圈。 -/
theorem hamiltonian_of_rewiring {Pm Qm : F.coverRowGraph.X}
    (h : F.coverRowGraph.RewiringPoints Pm Qm) : G.IsHamiltonian :=
  F.hamiltonian_of_rewiring_final h

end GNW.CMap.TorusCoords.FiveData
