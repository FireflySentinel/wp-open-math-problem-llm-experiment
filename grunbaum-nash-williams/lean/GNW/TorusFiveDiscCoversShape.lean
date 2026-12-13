module

public import GNW.TorusFiveDiscCovers
public import GNW.TorusFiveDiscJShape
public import GNW.TorusFiveDiscPDisc
public import GNW.TorusFiveDiscJDisc

@[expose] public section

/-!
# PROOF.md 5.5：两盘行段内点全被覆盖（`Shape` 盘上的直接版本）

`shape_spans`：`J₊`（或 `J₋`）的行段 `JR`、由它得到的形状 `Sh`（`JRows.exists_shape` 的输出：`r₁ h p q` 与 `JR`
相同，内点的普覆邻点都在 `R` 里）、由形状造的盘 `D`（`Shape.exists_pdisc` 的输出：点集 `R ∪ {ω}`，`R` 上相邻即普覆
相邻，端点依次是 `Sh.term j`）。则盘上任一 Tutte 接线 `L` 覆盖全盘。

证法：`L.S` 含全部端点（各接线路从端点出发），端点恰有 `eb`（存在时）、各行的 `p i`、`et`（存在时）、各行的 `q i`
（`term_eb`、`term_p`、`term_et`、`term_q`），所以不在 `L.S` 里的盘点是行段内点（`hin`）；内点的普覆邻点都在 `R` 里，
在盘中也相邻（`hadj`）。再用 GNW/TorusFiveDiscCovers.lean 的 `covers_spans`。

`JDisc.spans_plus`、`JDisc.spans_minus`：同一结论，直接用 GNW/TorusFiveDiscJDisc.lean 的 `JDisc`（`J₊`、`J₋` 的盘）。
-/

open Classical

namespace GNW.Five

open GNW

universe u

variable {Rg : RowGraph.{u}} {V0 : Type*} {G : SimpleGraph V0}

namespace Shape

variable {Fr : CoverFrame Rg G} (Sh : Shape Fr)

lemma term_p {i : ℤ} (h1 : Sh.r₁ ≤ i) (h2 : i < Sh.r₁ + Sh.h) :
    ∃ j < Sh.nT, Sh.term j = Sh.p i := by
  obtain ⟨d, hd⟩ : ∃ d : ℕ, (d : ℤ) = i - Sh.r₁ := ⟨(i - Sh.r₁).toNat, Int.toNat_of_nonneg (by omega)⟩
  have hb := Sh.bN_le
  have ht := Sh.tN_le
  have hj : d + Sh.bN < Sh.nL := by unfold nL; omega
  refine ⟨d + Sh.bN, by unfold nT; omega, ?_⟩
  have he := (Sh.eIdx_left hj).1
  unfold term
  rw [if_pos hj, he, show d + Sh.bN + 1 - Sh.bN = d + 1 by omega]
  unfold mid
  rw [show Sh.r₁ - 1 + ((d + 1 : ℕ) : ℤ) = i by push_cast; omega]
  exact Sh.refL_p h1 h2

lemma term_q {i : ℤ} (h1 : Sh.r₁ ≤ i) (h2 : i < Sh.r₁ + Sh.h) :
    ∃ j < Sh.nT, Sh.term j = Sh.q i := by
  obtain ⟨d, hd⟩ : ∃ d : ℕ, (d : ℤ) = i - Sh.r₁ := ⟨(i - Sh.r₁).toNat, Int.toNat_of_nonneg (by omega)⟩
  have hdh : d < Sh.h := by omega
  have hnT : Sh.nT = Sh.nL + Sh.h := rfl
  have hj1 : Sh.nL ≤ Sh.nT - (d + 1) := by unfold nT; omega
  have hj2 : Sh.nT - (d + 1) < Sh.nT := by unfold nT; have := Sh.hh; omega
  refine ⟨Sh.nT - (d + 1), hj2, ?_⟩
  have he := (Sh.eIdx_right hj1 hj2).1
  unfold term
  rw [if_neg (by omega), he, show Sh.nT - (Sh.nT - (d + 1)) = d + 1 by omega]
  unfold mid
  rw [show Sh.r₁ - 1 + ((d + 1 : ℕ) : ℤ) = i by push_cast; omega]
  exact Sh.refR_q h1 h2

lemma term_eb (hbe : Sh.be = true) : ∃ j < Sh.nT, Sh.term j = Sh.eb := by
  have hb : Sh.bN = 1 := by unfold bN; rw [hbe]; rfl
  have hj : 0 < Sh.nL := by unfold nL; omega
  refine ⟨0, by unfold nT; omega, ?_⟩
  have he := (Sh.eIdx_left hj).1
  unfold term
  rw [if_pos hj, he, hb]
  unfold mid
  rw [show Sh.r₁ - 1 + ((0 + 1 - 1 : ℕ) : ℤ) = Sh.r₁ - 1 by simp]
  exact Sh.refL_eb

lemma term_et (hte : Sh.te = true) : ∃ j < Sh.nT, Sh.term j = Sh.et := by
  have ht : Sh.tN = 1 := by unfold tN; rw [hte]; rfl
  have hb := Sh.bN_le
  have hj : Sh.bN + Sh.h < Sh.nL := by unfold nL; omega
  refine ⟨Sh.bN + Sh.h, by unfold nT; omega, ?_⟩
  have he := (Sh.eIdx_left hj).1
  unfold term
  rw [if_pos hj, he, show Sh.bN + Sh.h + 1 - Sh.bN = Sh.h + 1 by omega]
  unfold mid
  rw [show Sh.r₁ - 1 + ((Sh.h + 1 : ℕ) : ℤ) = Sh.r₁ + Sh.h by push_cast; ring]
  exact Sh.refL_et

end Shape

/-- 接线经过每个端点。 -/
lemma linkage_t_mem_S {V : Type*} {n : ℕ} {D : PDisc V n} {π : Pairing n} (L : D.Linkage π)
    (j : Fin n) : D.t j ∈ L.S := by
  have hh := (L.isPath j).2.1
  have hm : D.t j ∈ L.path j := List.mem_of_mem_head? hh
  unfold PDisc.Linkage.S PDisc.Linkage.sel
  exact Finset.mem_insert_of_mem (Finset.mem_biUnion.2 ⟨j, Finset.mem_univ _, List.mem_toFinset.2 hm⟩)

namespace CoverFrame

variable (Fr : CoverFrame Rg G)

/-- **5.5：两盘行段内点全被覆盖（`Shape` 盘上）**。`JR` 是 `J₊`（`gs = P`、`ge = Q`）或 `J₋`（`gs = P₋`、`ge = Q₋`）
的行段，`Sh` 是由它得到的形状，`D` 是由形状造的盘；盘上任一 Tutte 接线覆盖全盘。 -/
theorem shape_spans {Pm Qm : Rg.X} (hRP : Rg.RewiringPoints Pm Qm) (hG : G.IsKVertexConnected 4)
    {gs ge : Rg.X} (hgs : (gs = Rg.next Pm ∧ ge = Rg.next Qm) ∨ (gs = Pm ∧ ge = Qm))
    (JR : Rg.JRows gs ge) (Sh : Shape Fr) (hr₁ : Sh.r₁ = JR.r₁) (hh : Sh.h = JR.h)
    (hp : Sh.p = JR.p) (hq : Sh.q = JR.q) (hall : ∀ z w, JR.Inner z → Fr.adj z w → w ∈ Sh.R)
    (D : PDisc Rg.X Sh.nT) (hDv : D.Γ.verts = insert D.ω Sh.R)
    (hDadj : ∀ u w, u ∈ Sh.R → w ∈ Sh.R → (D.Γ.adj u w ↔ Fr.adj u w))
    (hDt : ∀ j : Fin Sh.nT, D.t j = Sh.term j) {π : Pairing Sh.nT} (L : D.Linkage π)
    (hT : L.IsTutte) : ∀ v ∈ D.Γ.verts, v ∈ L.S := by
  -- 端点都在 `L.S` 中
  have hterm : ∀ x, (∃ j < Sh.nT, Sh.term j = x) → x ∈ L.S := by
    rintro x ⟨j, hj, rfl⟩
    have := linkage_t_mem_S L ⟨j, hj⟩
    rwa [hDt] at this
  -- 不在 `L.S` 里的盘点在 `R` 中且是行段内点
  have hR : ∀ v ∈ D.Γ.verts, v ∉ L.S → v ∈ Sh.R := by
    intro v hv hvS
    rw [hDv, Finset.mem_insert] at hv
    rcases hv with rfl | hv
    · exact absurd (Finset.mem_insert_self _ _) hvS
    · exact hv
  have hinner : ∀ v ∈ D.Γ.verts, v ∉ L.S → JR.Inner v := by
    intro v hv hvS
    rcases (Sh.hR v).1 (hR v hv hvS) with ⟨hbe, rfl⟩ | ⟨hte, rfl⟩ | ⟨h1, h2, h3, h4⟩
    · exact absurd (hterm _ (Sh.term_eb hbe)) hvS
    · exact absurd (hterm _ (Sh.term_et hte)) hvS
    · have hpr := Sh.hp _ h1 h2
      have hqr := Sh.hq _ h1 h2
      have e3 : Rg.dist (Sh.p (Rg.row v)) v ≠ 0 := by
        intro h0
        have := RowGraph.eq_of_dist hpr h0
        exact hvS (hterm _ ⟨_, (Sh.term_p h1 h2).choose_spec.1,
          (Sh.term_p h1 h2).choose_spec.2.trans this⟩)
      have e4 : Rg.dist v (Sh.q (Rg.row v)) ≠ 0 := by
        intro h0
        have := RowGraph.eq_of_dist hqr.symm h0
        exact hvS (hterm _ ⟨_, (Sh.term_q h1 h2).choose_spec.1,
          (Sh.term_q h1 h2).choose_spec.2.trans this.symm⟩)
      rw [hr₁] at h1
      rw [hr₁, hh] at h2
      rw [hp] at h3 e3
      rw [hq] at h4 e4
      exact ⟨h1, h2, by omega, by omega⟩
  have hin : ∀ v ∈ D.Γ.verts, v ∉ L.S → Rg.Inner Pm Qm v := by
    intro v hv hvS
    obtain ⟨h1, h2⟩ := JR.inner_mem (hinner v hv hvS)
    rcases hgs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr ⟨h1, h2⟩
  refine Fr.covers_spans hRP hG L hT hin (fun v hv hvS w hvw => ?_)
  exact (hDadj v w (hR v hv hvS) (hall v w (hinner v hv hvS) hvw)).2 hvw

end CoverFrame

namespace RowGraph.JDisc

variable {Fr : CoverFrame Rg G} {Pm Qm : Rg.X}

/-- **`J₊` 的盘全被覆盖**：盘上任一 Tutte 接线覆盖全盘。 -/
theorem spans_plus (hRP : Rg.RewiringPoints Pm Qm) (hG : G.IsKVertexConnected 4)
    {JR : Rg.JRows (Rg.next Pm) (Rg.next Qm)} (JD : JDisc Fr JR) {π : Pairing JD.Sh.nT}
    (L : JD.D.Linkage π) (hT : L.IsTutte) : ∀ v ∈ JD.D.Γ.verts, v ∈ L.S :=
  Fr.shape_spans hRP hG (Or.inl ⟨rfl, rfl⟩) JR JD.Sh JD.r₁_eq JD.h_eq JD.p_eq JD.q_eq
    JD.inner_adj JD.D JD.verts JD.adj JD.t_eq L hT

/-- **`J₋` 的盘全被覆盖**：盘上任一 Tutte 接线覆盖全盘。 -/
theorem spans_minus (hRP : Rg.RewiringPoints Pm Qm) (hG : G.IsKVertexConnected 4)
    {JR : Rg.JRows Pm Qm} (JD : JDisc Fr JR) {π : Pairing JD.Sh.nT}
    (L : JD.D.Linkage π) (hT : L.IsTutte) : ∀ v ∈ JD.D.Γ.verts, v ∈ L.S :=
  Fr.shape_spans hRP hG (Or.inr ⟨rfl, rfl⟩) JR JD.Sh JD.r₁_eq JD.h_eq JD.p_eq JD.q_eq
    JD.inner_adj JD.D JD.verts JD.adj JD.t_eq L hT

end RowGraph.JDisc

end GNW.Five
