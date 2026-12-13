module

public import GNW.TorusHomology
public import GNW.TorusDigraph
public import GNW.TorusLattice

@[expose] public section

/-!
# 圈组的圈与类集 `W`：定义（接口见 GNW/TorusFamily.lean）

定义原样从 `GNW/TorusFamily.lean` 移到这里，名字与签名不变，以便 `TorusFamily*.lean` 的辅助文件
能用这些定义，而 `GNW/TorusFamily.lean` 再 import 它们。
-/

open Equiv Function

namespace GNW

namespace CMap

variable {D : Type*} [Fintype D] [DecidableEq D]

section Cycles

variable (M : CMap D)

/-- 圈组 `A` 中的后继：`A` 中尾为 `head d` 的半边（不存在时取 `d` 本身）。 -/
noncomputable def famNext (A : Finset D) (d : D) : D :=
  open Classical in
  if h : ∃ e ∈ A, M.vert e = M.head d then Classical.choose h else d

/-- `A` 中与 `d` 在同一个圈上的半边。 -/
noncomputable def famCycle (A : Finset D) (d : D) : Finset D :=
  open Classical in
  A.filter fun e => ∃ k : ℕ, (M.famNext A)^[k] d = e

/-- 圈组 `A` 的各个圈。 -/
noncomputable def famCycles (A : Finset D) : Finset (Finset D) :=
  A.image (M.famCycle A)

/-- 单个圈：非空、是圈组、且只有一个圈。 -/
def IsCyc (C : Finset D) : Prop :=
  M.IsFamily C ∧ C.Nonempty ∧ M.famCycles C = {C}

end Cycles

variable {M : CMap D}

namespace TorusCoords

/-- 各圈同类的圈组。 -/
def IsParFamily (τ : M.TorusCoords) (A : Finset D) : Prop :=
  M.IsFamily A ∧ ∀ C ∈ M.famCycles A, ∀ C' ∈ M.famCycles A, τ.cls C = τ.cls C'

open Classical in
/-- PROOF.md 3.1 的格点集合：各圈同类的圈组的类。 -/
noncomputable def famW (τ : M.TorusCoords) : Finset (ℤ × ℤ) :=
  (Finset.univ.filter (IsParFamily τ)).image τ.cls

end TorusCoords

end CMap

end GNW
