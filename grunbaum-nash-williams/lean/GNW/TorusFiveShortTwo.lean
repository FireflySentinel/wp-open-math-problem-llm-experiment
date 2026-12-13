module

public import GNW.TorusFiveShortMain
public import GNW.TorusFiveShortJunction

@[expose] public section

/-!
# 短弧（PROOF.md 5.2「短弧的作用」）第二条与 `ShortArc`

`FiveData.fs_short2T`：反设没有 Hamilton 圈。分界集 `R` 中第 `i` 行的间隙沿弧走到第 `j` 行，
`i − j − 1 ≥ 2(ℓ − 1)`，则落在 `R + 2T` 中。在第 `j+ℓ … j+2ℓ−2` 行取 `S` 的蓝区间、在第 `j+1 … j+ℓ−1` 行取
`S + T` 的蓝区间（`S` 的蓝区间平移 `σ` 行）。两段不紧邻时连用两次 `FsBarrier.reach_shift`；紧邻时用
`FsLift.junction` 把两道栅栏的闭曲线在同一个切口面里接上。

`FiveData.shortArc`：`F.coverRowGraph.ShortArc`。
-/

open Equiv Function

set_option linter.unusedSectionVars false

namespace GNW.CMap.TorusCoords

namespace TightSetup

variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D} {τ : M.TorusCoords}
  {St : τ.TightSetup}

lemma fs_reach_add {x y : St.Gap} (h : Relation.ReflTransGen St.gArc x y) (w : ℤ × ℤ) :
    Relation.ReflTransGen St.gArc (St.gAdd x w) (St.gAdd y w) := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih => exact ih.tail (St.gArc_add _ _ w hbc)

namespace FsLift

variable {n : ℕ} {S : M.VFCurve n}

lemma right_reach (Λ : St.FsLift S) (hS : S.IsSimple) (htr : St.FsTransverse S)
    (hcross : ∀ c : D → ℤ, M.BalancedN c → τ.pairN c = 0 → S.crossingN (M.flowN c) = 0)
    {x y : St.Gap} (hx : Λ.Right x) (h : Relation.ReflTransGen St.gArc x y) : Λ.Right y := by
  induction h with
  | refl => exact hx
  | tail _ hbc ih => exact Λ.right_closed hS htr hcross ih hbc

lemma right_of_sep_eq {n₂ : ℕ} {S₂ : M.VFCurve n₂} (Λ₂ : St.FsLift S₂) (Λ : St.FsLift S)
    {x : St.Gap} (hx : Λ₂.Right x) (hsep : Λ₂.sep (St.gRow x) = Λ.sep (St.gRow x)) : Λ.Right x := by
  obtain ⟨k, hk⟩ := hx
  exact ⟨k, by rw [← hsep]; exact hk⟩

lemma right_of_sep_shift {n₂ : ℕ} {S₂ : M.VFCurve n₂} (Λ₂ : St.FsLift S₂) (Λ : St.FsLift S)
    (w : ℤ × ℤ) {x : St.Gap} (hx : Λ₂.Right x)
    (hsep : Λ₂.sep (St.gRow x) = St.gAdd (Λ.sep (St.gRow x - det (τ.cls St.A) w)) w) :
    Λ.Right (St.gAdd x (-w)) := by
  obtain ⟨k, hk⟩ := hx
  rw [hsep] at hk
  refine ⟨k, ?_⟩
  have hrow : St.gRow (St.gAdd x (-w)) = St.gRow x - det (τ.cls St.A) w := by
    rw [St.gRow_add, det_neg_right]; ring
  rw [hrow]
  conv_rhs => rw [← hk]
  rw [gNext_pow_gAdd, St.gAdd_add, add_neg_cancel, St.gAdd_zero]

end FsLift

end TightSetup

namespace FiveData

open SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {ρ : G.RotationSystem} {τ : ρ.toCMap.TorusCoords} (F : FiveData ρ τ)

/-- **PROOF.md 5.2 第二条**。 -/
theorem fs_short2T (hH : ¬ G.IsHamiltonian) {R : Set F.coverRowGraph.X}
    (hR : F.coverRowGraph.IsSep R) {g h : F.coverRowGraph.X} (hg : g ∈ R)
    (hgh : F.coverRowGraph.Reach g h)
    (hl : 2 * ((F.ℓ : ℤ) - 1) ≤ F.coverRowGraph.row g - F.coverRowGraph.row h - 1) :
    F.coverRowGraph.add h (-(2 • F.coverRowGraph.T)) ∈ R := by
  have hS := F.fs_sep hR
  obtain ⟨n, S, Λ, hSs, htr, hcS, hnS, hRight, hidx, hHo⟩ :=
    hS.exists_curve F.hτ F.hAspan F.hB F.hSB F.fs_hne F.hTΓ
  have hcrossS := F.fs_cross n S
  have hgh' : Relation.ReflTransGen F.setup.gArc g h := hgh
  set j := F.setup.gRow h with hj
  have hl0 : 2 * ((F.ℓ : ℤ) - 1) ≤ F.setup.gRow g - j - 1 := hl
  have hk2 : (2 : ℤ) ≤ F.k := by exact_mod_cast F.hk2
  have hl2 : (2 : ℤ) ≤ F.ℓ := by exact_mod_cast F.hℓ2
  have hβ : (F.k : ℤ) + F.ℓ - 1 ≤ det (τ.cls F.setup.A) (F.setup.Y - F.T) := F.fs_β
  have hσ : 0 ≤ det (τ.cls F.setup.A) F.T := F.fs_hσ
  set σ := det (τ.cls F.setup.A) F.T with hσdef
  set β := det (τ.cls F.setup.A) (F.setup.Y - F.T) with hβdef
  -- 途中第 `j + 2ℓ − 1` 行的点
  obtain ⟨g', hgg', hg'h, hg'row⟩ := F.setup.fs_reach_row hgh' (j + 2 * F.ℓ - 1)
    (by omega) (by omega)
  have hg' : g' ∈ R := by
    clear hg'h hg'row
    induction hgg' with
    | refl => exact hg
    | tail _ hbc ih => exact hS.closed _ _ ih hbc
  have hg'Λ : Λ.Right g' := (hRight g').2 hg'
  -- 两个蓝区间
  obtain ⟨-, hblue⟩ := F.redBlue_main hH S hSs hnS hcS
  obtain ⟨a₁, b₁, ⟨hab₁, -, p₁, hp₁⟩, ha₁, hb₁⟩ := hblue (j + F.ℓ)
  obtain ⟨a₂, b₂, ⟨hab₂, -, p₂, hp₂⟩, ha₂, hb₂⟩ := hblue (j + 1 - σ)
  obtain ⟨Br₁, hBu₁, hBv₁⟩ := F.setup.fs_barrier_of_walk F.hAspan Λ hidx hHo F.T
    (u := b₁) (v := a₁ - 1) (by omega) (by omega) p₁ (le_trans hp₁ (le_of_eq (by ring)))
  obtain ⟨Br₂, hBu₂, hBv₂⟩ := F.setup.fs_barrier_of_walk F.hAspan Λ hidx hHo F.T
    (u := b₂) (v := a₂ - 1) (by omega) (by omega) p₂ (le_trans hp₂ (le_of_eq (by ring)))
  have hrowT : ∀ x : F.setup.Gap, F.setup.gRow (F.setup.gAdd x (-F.T)) = F.setup.gRow x - σ := by
    intro x; rw [F.setup.gRow_add, det_neg_right]; ring
  have hfin : Λ.Right (F.setup.gAdd (F.setup.gAdd h (-F.T)) (-F.T)) →
      F.coverRowGraph.add h (-(2 • F.coverRowGraph.T)) ∈ R := by
    intro hx
    have e : F.coverRowGraph.add h (-(2 • F.coverRowGraph.T)) =
        F.setup.gAdd (F.setup.gAdd h (-F.T)) (-F.T) := by
      apply Subtype.ext
      show (h.1.1, h.1.2 + -(2 • F.T)) = (h.1.1, h.1.2 + -F.T + -F.T)
      rw [two_smul, neg_add, add_assoc]
    rw [e]
    exact (hRight _).1 hx
  rcases (show b₂ + σ + 1 ≤ a₁ - 1 ∨ b₂ + σ = a₁ - 1 by omega) with hna | hadj
  · -- 两段不紧邻：连用两次
    obtain ⟨g₁, hg'g₁, hg₁h, hg₁row⟩ := F.setup.fs_reach_row hg'h (a₁ - 1) (by omega)
      (by omega)
    have h1 := Br₁.reach_shift F.hτ hcS hnS F.hB F.hd F.hTΓ F.fs_hσ F.fs_cross hg'Λ
      (by rw [hBu₁, hg'row]; omega) (by rw [hBv₁, hg'row]; omega) hg'g₁
      (by rw [hBu₁, hg₁row]; omega) (by rw [hBv₁, hg₁row])
    obtain ⟨g₂, hg₁g₂, hg₂h, hg₂row⟩ := F.setup.fs_reach_row hg₁h (b₂ + σ + 1) (by omega)
      (by omega)
    have h2 : Λ.Right (F.setup.gAdd g₂ (-F.T)) :=
      Λ.right_reach hSs htr hcrossS h1 (TightSetup.fs_reach_add hg₁g₂ _)
    have h3 := Br₂.reach_shift F.hτ hcS hnS F.hB F.hd F.hTΓ F.fs_hσ F.fs_cross h2
      (by rw [hBu₂, hrowT g₂, hg₂row]; omega) (by rw [hBv₂, hrowT g₂, hg₂row]; omega)
      (TightSetup.fs_reach_add hg₂h _) (by rw [hBu₂, hrowT h]; omega)
      (by rw [hBv₂, hrowT h]; omega)
    exact hfin h3
  · -- 两段紧邻：在同一个切口面里接上
    set t := a₁ - 1 with ht
    obtain ⟨m₁, S₁, Λ₁, hS₁, htr₁, hsame₁, hshift₁, -, hcT₁⟩ :=
      Br₁.exists_curve F.hτ hcS hnS F.hB F.hd F.hTΓ F.fs_hσ
    obtain ⟨m₂, S₂, Λ₂', hS₂, htr₂, hsame₂, hshift₂, hcS₂, -⟩ :=
      Br₂.exists_curve F.hτ hcS hnS F.hB F.hd F.hTΓ F.fs_hσ
    have hac : Λ₁.sep t = (Λ.shift F.T).sep t := by
      rw [hshift₁ t (by rw [hBu₁]; omega) (by rw [hBv₁])]; rfl
    have hac' := hcT₁ t (by rw [hBu₁]; omega) (by rw [hBv₁])
    have hbc : (Λ₂'.shift F.T).sep (t + 1) = (Λ.shift F.T).sep (t + 1) := by
      show F.setup.gAdd (Λ₂'.sep (t + 1 - σ)) F.T = F.setup.gAdd (Λ.sep (t + 1 - σ)) F.T
      rw [hsame₂ (t + 1 - σ) (by rw [hBu₂]; omega) (by rw [hBv₂]; omega)]
    have hbc' := hcS₂ (t + 1 - σ) (by rw [hBu₂]; omega) (by rw [hBv₂]; omega)
    -- 合成的集合
    have hP : ∀ x, Relation.ReflTransGen F.setup.gArc g' x →
        Λ₁.Right x ∧ (F.setup.gRow x ≤ t → (Λ₂'.shift F.T).Right x) := by
      intro x hx
      induction hx with
      | refl =>
        refine ⟨TightSetup.FsLift.right_of_sep_eq Λ Λ₁ hg'Λ ?_, fun h' => by omega⟩
        rw [hsame₁ _ (by rw [hBu₁, hg'row]; omega) (by rw [hBv₁, hg'row]; omega)]
      | @tail x y _ hxy ih =>
        refine ⟨Λ₁.right_closed hS₁ htr₁ (F.fs_cross m₁ S₁) ih.1 hxy, fun hy => ?_⟩
        by_cases hxr : F.setup.gRow x ≤ t
        · exact (Λ₂'.shift F.T).right_closed hS₂ htr₂ (F.fs_cross m₂ S₂) (ih.2 hxr) hxy
        · have hr := F.setup.gArc_row hxy
          exact TightSetup.FsLift.junction Λ₁ (Λ₂'.shift F.T) (Λ.shift F.T) hS₁ hS₂ hSs htr₁ htr₂ htr F.fs_cross t hac
            hac'.1 hac'.2 hbc hbc'.1 hbc'.2 ih.1 (by omega) (by omega) hxy
    have hh₂' : (Λ₂'.shift F.T).Right h := (hP h hg'h).2 (by omega)
    have hh₂ := (TightSetup.FsLift.right_shift Λ₂' F.T h).1 hh₂'
    refine hfin (TightSetup.FsLift.right_of_sep_shift Λ₂' Λ F.T hh₂ ?_)
    rw [hrowT h]
    exact hshift₂ (j - σ) (by rw [hBu₂]; omega) (by rw [hBv₂]; omega)

/-- **PROOF.md 5.2「短弧的作用」**：反设没有 Hamilton 圈，行图有短弧性质。 -/
theorem shortArc (hH : ¬ G.IsHamiltonian) : F.coverRowGraph.ShortArc :=
  fun _ hR _ _ hg hgh => ⟨fun hl => F.fs_shortT hH hR hg hgh hl,
    fun hl => F.fs_short2T hH hR hg hgh hl⟩

end FiveData

end GNW.CMap.TorusCoords
