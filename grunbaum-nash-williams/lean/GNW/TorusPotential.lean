module

public import GNW.TorusPotentialPf

@[expose] public section

/-!
# 有向图 `D` 上没有负圈时的势（证明在 `GNW/TorusPotentialPf.lean`）
-/

open Equiv Function

namespace GNW.CMap

variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D}

/-- 每个节点两两不同的有向闭途径权和非负，则有势 `P`：每条弧 `P src ≤ P tgt + w`。 -/
theorem exists_arcPotential {A : Finset D} (w : M.Arc → ℤ)
    (hw : ∀ W : List M.Arc, M.IsSimpleClosedWalk A W → 0 ≤ (W.map w).sum) :
    ∃ P : M.Node → ℤ, ∀ a : M.Arc, M.IsArc A a → P a.src ≤ P a.tgt + w a :=
  exists_arcPotential_pf w hw

end GNW.CMap
