module

public import GNW.TorusCylGlueBase

@[expose] public section

/-!
# 粘回第 1–2 步的公共记号（GNW/TorusCylGlueFam.lean 用）

记 `Δ = CA.disc`，`N = Δ.addApex CD.m' CD.c`，`K = CD.K hMs hZ : Disc N`。

* `fam_t`：`K.t j = apexIncl (Δ.vert (c (-j)))`；`fam_ω`；`fam_vl`、`fam_hl`：`inl d` 的尾、头。
* `fam_t_inj`：端点两两不同。`fam_inl`：接线里的半边都是 `inl d`。
* `fam_not_t`：没被切开的原顶点在盘中的那一份不是端点。
* `FamOrient F O`：接线 `F` 定向（每条路从前 `Kk` 个端点走向第 `Kk + e1` 到 `2 Kk + e1 - 1` 个端点）
  得到的 `O` 的性质。
-/

open Equiv Function

set_option linter.unusedSectionVars false

namespace GNW.CMap

variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D} {n : ℕ} {S : M.VFCurve n}

namespace CylDisc

variable {CA : CylArc S} (CD : CylDisc CA)

lemma fam_hc : Injective CD.c := CA.disc.injective_of_vert_comp CD.hcv

lemma fam_vl (d : D) : (CA.disc.addApex CD.m' CD.c).vert (Sum.inl d) =
    CA.disc.apexIncl CD.c (CA.disc.vert d) :=
  CA.disc.addApex_vert_inl CD.fam_hc d

lemma fam_hl (d : D) : (CA.disc.addApex CD.m' CD.c).head (Sum.inl d) =
    CA.disc.apexIncl CD.c (CA.disc.head d) :=
  CA.disc.addApex_head_inl CD.fam_hc d

section

variable (hMs : M.IsSimple) (hZ : S.cut.IsSphere)

lemma fam_t (j : Fin (CD.m' + 1)) :
    (CD.K hMs hZ).t j = CA.disc.apexIncl CD.c (CA.disc.vert (CD.c (-j))) :=
  CA.disc.apexDisc_t (CA.disc_isSimple hMs) (CA.disc_isSphere hZ) CD.hcv CD.hB CD.hseg j

lemma fam_ω : (CD.K hMs hZ).ω = CA.disc.apexVertex CD.m' CD.c := rfl

lemma fam_t_inj {i j : Fin (CD.m' + 1)} (h : (CD.K hMs hZ).t i = (CD.K hMs hZ).t j) : i = j := by
  rw [CD.fam_t hMs hZ, CD.fam_t hMs hZ] at h
  exact neg_injective (CD.hcv (CA.disc.apexIncl_injective CD.fam_hc h))

/-- 端点 `j` 是 `apexIncl x` 当且仅当 `x` 是 `c (-j)` 所在的盘顶点。 -/
lemma fam_apexIncl_eq_t_iff (x : CA.disc.Vertex) (j : Fin (CD.m' + 1)) :
    CA.disc.apexIncl CD.c x = (CD.K hMs hZ).t j ↔ x = CA.disc.vert (CD.c (-j)) := by
  rw [CD.fam_t hMs hZ]
  exact (CA.disc.apexIncl_injective CD.fam_hc).eq_iff

/-- 接线里的半边都是 `inl d`。 -/
lemma fam_inl {F : Finset (D ⊕ (Fin (CD.m' + 1) × Bool))}
    (hF : (CD.K hMs hZ).IsLinkage CD.pairing F) {x : D ⊕ (Fin (CD.m' + 1) × Bool)} (hx : x ∈ F) :
    ∃ d, x = Sum.inl d := by
  rcases x with d | ⟨i, _ | _⟩
  · exact ⟨d, rfl⟩
  · exact absurd (CA.disc.addApex_head_inr_false i) (hF.avoid _ (hF.α_mem _ hx))
  · exact absurd (CA.disc.addApex_vert_inr_true i) (hF.avoid _ hx)

/-- 没被切开的原顶点在盘中的那一份不是端点。 -/
lemma fam_not_t {d : D} (hd : ¬ CA.Split d) (j : Fin (CD.m' + 1)) :
    CA.disc.apexIncl CD.c (CA.disc.vert d) ≠ (CD.K hMs hZ).t j := by
  intro h
  rw [CD.fam_apexIncl_eq_t_iff hMs hZ] at h
  exact hd ((CA.split_iff_of_vert_eq (CA.vert_eq_of_disc_vert_eq h)).2 (CD.term_split (-j)))

lemma fam_ne_ω (x : CA.disc.Vertex) : CA.disc.apexIncl CD.c x ≠ (CD.K hMs hZ).ω := by
  rw [CD.fam_ω hMs hZ]
  exact CA.disc.apexIncl_ne_apexVertex CD.fam_hc x

/-- 接线 `F` 定向后的 `O`：`O ⊆ F`，每条边恰取一个方向；端点与中心点以外的盘点出入各一；
前 `Kk` 个端点出一入零；第 `Kk + e1` 到 `2 Kk + e1 - 1` 个端点出零入一；略过点出入都是零。 -/
structure FamOrient (F O : Finset (D ⊕ (Fin (CD.m' + 1) × Bool))) : Prop where
  sub : O ⊆ F
  α_iff : ∀ d ∈ F, d ∈ O ↔ (CA.disc.addApex CD.m' CD.c).α d ∉ O
  inner : ∀ v, v ≠ (CD.K hMs hZ).ω → (∀ j, v ≠ (CD.K hMs hZ).t j) →
    (O.filter fun z => (CA.disc.addApex CD.m' CD.c).vert z = v).card = 1 ∧
      (O.filter fun z => (CA.disc.addApex CD.m' CD.c).head z = v).card = 1
  term_out : ∀ j : Fin (CD.m' + 1),
    (O.filter fun z => (CA.disc.addApex CD.m' CD.c).vert z = (CD.K hMs hZ).t j).card =
      if j.val < CD.Kk then 1 else 0
  term_in : ∀ j : Fin (CD.m' + 1),
    (O.filter fun z => (CA.disc.addApex CD.m' CD.c).head z = (CD.K hMs hZ).t j).card =
      if CD.Kk + CD.e1 ≤ j.val ∧ j.val < 2 * CD.Kk + CD.e1 then 1 else 0

end

end CylDisc

end GNW.CMap
