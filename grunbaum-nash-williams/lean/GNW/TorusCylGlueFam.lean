module

public import GNW.TorusCylGlueBase
public import GNW.TorusCylGlueFamSetup
public import GNW.TorusCylGlueFamOrient
public import GNW.TorusCylGlueFamCount
public import GNW.TorusCylGlueFamCyc

@[expose] public section

/-!
# 粘回第 1–2 步：接线定向成覆盖全部顶点的圈组（PROOF.md 3.3 末段）

`F` 是盘 `CD.K` 中平行配对 `CD.pairing` 的接线，覆盖全盘。用 `exists_orientation`（标记 = 前 `Kk` 个端点）
把每条路从 `High` 端定向到 `Low` 端，取 `A' := {d | inl d ∈ O}`：

* `A'` 是圈组，经过每个原顶点；
* 在被切开的顶点处出边在扇区内、入边反向后在扇区外（`CA.LocPos A'`）；
* `A'` 的每个圈都经过某个被切开的顶点（否则它是 `F` 中不含端点的圈，违反 `noCycle`）。
-/

open Equiv Function

set_option linter.unusedSectionVars false

namespace GNW.CMap

variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D} {n : ℕ} {S : M.VFCurve n}

namespace CylDisc

variable {CA : CylArc S} (CD : CylDisc CA)

/-- **接线给出圈组**。 -/
theorem exists_family (hMs : M.IsSimple) (hS : S.IsSimple) (hZ : S.cut.IsSphere)
    (F : Finset (D ⊕ (Fin (CD.m' + 1) × Bool))) (hF : (CD.K hMs hZ).IsLinkage CD.pairing F)
    (hspan : (CD.K hMs hZ).Spans F) :
    ∃ A' : Finset D, M.IsFamily A' ∧ (∀ v : M.Vertex, ∃ d ∈ A', M.vert d = v) ∧ CA.LocPos A' ∧
      ∀ C ∈ M.famCycles A', ∃ d ∈ C, CA.Split d := by
  obtain ⟨O, hO⟩ := CD.fam_orient hMs hZ F hF hspan
  have hmem : ∀ d, d ∈ Finset.univ.filter (fun d => Sum.inl d ∈ O) ↔ Sum.inl d ∈ O := fun d => by
    simp
  obtain ⟨hA', hcov, hpos⟩ := CD.fam_count hMs hZ hF hO hmem
  exact ⟨_, hA', hcov, hpos, CD.fam_cycles hMs hZ hF hO hmem hA'⟩

end CylDisc

end GNW.CMap
