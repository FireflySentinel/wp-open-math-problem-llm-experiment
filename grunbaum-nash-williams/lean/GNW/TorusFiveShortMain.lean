module

public import GNW.TorusFiveShortWalk
public import GNW.TorusFiveRows
public import GNW.TorusFiveRedBlueMain
public import GNW.TorusStripWalk

@[expose] public section

/-!
# 短弧（PROOF.md 5.2「短弧的作用」）：`FiveData` 上的组装

* `fs_reach_row`：沿弧走时行号每步至多变一，所以途中每个中间行号都会经过。
* `FiveData.fs_sep`：行图的分界集就是 `FsSep`。
* `FiveData.fs_cross`：类为零的整系数闭链与任一闭曲线交数为零（`crossingN_balancedN`）。
* `FiveData.fs_shortT`：反设没有 Hamilton 圈，从分界集 `R` 中的间隙沿弧向上走至少 `ℓ` 行，必落在
  `R + T` 中（PROOF.md 5.2 的第一条）。
-/

open Equiv Function

set_option linter.unusedSectionVars false

namespace GNW.CMap.TorusCoords

namespace TightSetup

variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D} {τ : M.TorusCoords}
  (St : τ.TightSetup)

/-- 沿弧走时每个中间行号都会经过。 -/
lemma fs_reach_row {g h : St.Gap} (hgh : Relation.ReflTransGen St.gArc g h) :
    ∀ t, St.gRow h ≤ t → t ≤ St.gRow g → ∃ g', Relation.ReflTransGen St.gArc g g' ∧
      Relation.ReflTransGen St.gArc g' h ∧ St.gRow g' = t := by
  induction hgh using Relation.ReflTransGen.head_induction_on with
  | refl =>
    intro t h1 h2
    exact ⟨h, Relation.ReflTransGen.refl, Relation.ReflTransGen.refl, by omega⟩
  | head hab hbc ih =>
    rename_i a b
    intro t h1 h2
    by_cases ht : t ≤ St.gRow b
    · obtain ⟨g', h3, h4, h5⟩ := ih t h1 ht
      exact ⟨g', h3.head hab, h4, h5⟩
    · have := (St.gArc_row hab).2
      exact ⟨a, Relation.ReflTransGen.refl, hbc.head hab, by omega⟩

end TightSetup

namespace FiveData

open SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {ρ : G.RotationSystem} {τ : ρ.toCMap.TorusCoords} (F : FiveData ρ τ)

/-- 行图的分界集就是 `FsSep`。 -/
lemma fs_sep {R : Set F.coverRowGraph.X} (hR : F.coverRowGraph.IsSep R) :
    F.setup.FsSep F.T R :=
  ⟨hR.closed, hR.periodic, hR.shiftT, hR.strictT, hR.row_in, hR.row_out⟩

lemma fs_det_AB : det (τ.cls F.A) (τ.cls F.B) ≠ 0 := by
  have hB : τ.cls F.B = τ.cls F.A - τ.curveCls F.S := by rw [← F.hd]; abel
  rw [hB, det_sub_right, det_self, zero_sub, neg_ne_zero]
  have := F.N_pos
  omega

/-- 类为零的整系数闭链与任一闭曲线交数为零。 -/
lemma fs_cross (F : FiveData ρ τ) : ∀ (m : ℕ) (S' : ρ.toCMap.VFCurve m) (c : G.Dart → ℤ), ρ.toCMap.BalancedN c →
    τ.pairN c = 0 → S'.crossingN (ρ.toCMap.flowN c) = 0 := by
  intro m S' c hc h0
  rw [crossingN_balancedN (S := S') F.hτ F.hZ F.hA.balanced F.hB.balanced F.fs_det_AB hc, h0,
    det_zero_left]

lemma fs_hne : τ.cls F.B ≠ τ.cls F.A := by
  intro h
  have h1 := F.hd
  rw [h, sub_self] at h1
  have := F.N_pos
  rw [← h1, det_zero_right] at this
  exact lt_irrefl 0 this

lemma fs_hσ : 0 ≤ det (τ.cls F.A) F.T := by
  have := F.hσk; have := F.hk2; omega

lemma fs_β : (F.k : ℤ) + F.ℓ - 1 ≤ det (τ.cls F.A) (τ.curveCls F.S - F.T) := by
  rw [det_sub_right]; exact F.hβ'

/-- **PROOF.md 5.2 第一条**：反设没有 Hamilton 圈。分界集 `R` 中第 `i` 行的间隙沿弧走到第 `j` 行，
`i - j ≥ ℓ`，则落在 `R + T` 中。 -/
theorem fs_shortT (hH : ¬ G.IsHamiltonian) {R : Set F.coverRowGraph.X}
    (hR : F.coverRowGraph.IsSep R) {g h : F.coverRowGraph.X} (hg : g ∈ R)
    (hgh : F.coverRowGraph.Reach g h)
    (hl : (F.ℓ : ℤ) ≤ F.coverRowGraph.row g - F.coverRowGraph.row h) :
    F.coverRowGraph.add h (-F.coverRowGraph.T) ∈ R := by
  have hS := F.fs_sep hR
  obtain ⟨n, S, Λ, hSs, htr, hcS, hnS, hRight, hidx, hHo⟩ :=
    hS.exists_curve F.hτ F.hAspan F.hB F.hSB F.fs_hne F.hTΓ
  have hgh' : Relation.ReflTransGen F.setup.gArc g h := hgh
  -- 取途中第 `row h + ℓ` 行的点
  have hl0 : (F.ℓ : ℤ) ≤ F.setup.gRow g - F.setup.gRow h := hl
  obtain ⟨g', hgg', hg'h, hg'row⟩ := F.setup.fs_reach_row hgh' (F.setup.gRow h + F.ℓ)
    (by omega) (by omega)
  have hg' : g' ∈ R := by
    clear hg'h hg'row
    induction hgg' with
    | refl => exact hg
    | tail _ hbc ih => exact hS.closed _ _ ih hbc
  -- 第 `row h + 1 … row h + ℓ − 1` 行里的蓝区间
  obtain ⟨-, hblue⟩ := F.redBlue_main hH S hSs hnS hcS
  obtain ⟨a, b, ⟨hab, -, p, hp⟩, ha, hb⟩ := hblue (F.setup.gRow h + 1)
  have hk2 : (2 : ℤ) ≤ F.k := by exact_mod_cast F.hk2
  have hβ : (F.k : ℤ) + F.ℓ - 1 ≤ det (τ.cls F.setup.A) (F.setup.Y - F.T) := F.fs_β
  have hl' : (F.ℓ : ℤ) ≤ F.setup.gRow g - F.setup.gRow h := hl
  obtain ⟨Br, hBu, hBv⟩ := F.setup.fs_barrier_of_walk F.hAspan Λ hidx hHo F.T
    (u := b) (v := a - 1) (by omega) (by omega) p (le_trans hp (le_of_eq (by ring)))
  have hres := Br.reach_shift F.hτ hcS hnS F.hB F.hd F.hTΓ F.fs_hσ F.fs_cross
    ((hRight g').2 hg') (by rw [hBu, hg'row]; omega) (by rw [hBv, hg'row]; omega) hg'h
    (by rw [hBu]; omega) (by rw [hBv]; omega)
  exact (hRight _).1 hres

end FiveData

end GNW.CMap.TorusCoords
