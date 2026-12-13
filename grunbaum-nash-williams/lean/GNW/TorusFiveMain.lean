module

public import GNW.TorusFiveRows
public import GNW.TorusFiveAbstract

@[expose] public section

/-!
# `five_hamiltonian` 的合成（PROOF.md 第 5 节）

反设没有 Hamilton 圈：短弧性质成立（`hShort`，PROOF.md 5.2，由 4.2 得到），于是有改接点
（`RowGraph.exists_rewiring_points`，PROOF.md 5.3–5.4），再由 5.5（`hDisc`）得到 Hamilton 圈，矛盾。
-/

namespace GNW.CMap.TorusCoords.FiveData

open SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {ρ : G.RotationSystem} {τ : ρ.toCMap.TorusCoords} (F : FiveData ρ τ)

/-- 第 5 节的合成：短弧（5.2）与翻转填满（5.5）两块给出 Hamilton 圈。 -/
theorem hamiltonian_of_parts (hShort : ¬ G.IsHamiltonian → F.coverRowGraph.ShortArc)
    (hDisc : ∀ {Pm Qm : F.coverRowGraph.X}, F.coverRowGraph.RewiringPoints Pm Qm →
      G.IsHamiltonian) :
    G.IsHamiltonian := by
  by_contra hH
  obtain ⟨Pm, Qm, hPQ⟩ := F.coverRowGraph.exists_rewiring_points (hShort hH)
  exact hH (hDisc hPQ)

end GNW.CMap.TorusCoords.FiveData
