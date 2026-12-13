module

public import GNW.TorusFiveDiscPDisc
public import GNW.TorusFiveDiscJShape

@[expose] public section

/-!
# PROOF.md 5.5：由 `J₊`、`J₋` 得到两个盘

`RowGraph.exists_discs_of_rewiring`：两个改接点给出 `J₊ = {g | P ⇝ g ⇝ Q}`、`J₋ = {g | P₋ ⇝ g ⇝ Q₋}` 的行段
（GNW/TorusFiveDiscJ.lean 的 `JRows`）、各自的形状 `Shape Fr`（GNW/TorusFiveDiscJShape.lean 的 `exists_shape`）
与盘 `PDisc`（GNW/TorusFiveDiscPDisc.lean 的 `Shape.exists_pdisc`）。
-/

open Classical

namespace GNW.Five

open GNW GNW.FiveDisc

universe u

namespace RowGraph

variable {Rg : RowGraph.{u}} {V0 : Type*} {G : SimpleGraph V0}

/-- 一个 `J` 的形状与盘（`exists_shape` 与 `exists_pdisc` 的合并）。 -/
structure JDisc (Fr : CoverFrame Rg G) {gs ge : Rg.X} (JR : Rg.JRows gs ge) where
  Sh : Shape Fr
  r₁_eq : Sh.r₁ = JR.r₁
  h_eq : Sh.h = JR.h
  p_eq : Sh.p = JR.p
  q_eq : Sh.q = JR.q
  mem_R : ∀ u, u ∈ Sh.R ↔ (Sh.be = true ∧ u = Sh.eb) ∨ (Sh.te = true ∧ u = Sh.et) ∨ JR.Seg u
  be_iff : Sh.be = true ↔ ∃ z, JR.Inner z ∧ Fr.adj z Sh.eb
  te_iff : Sh.te = true ↔ ∃ z, JR.Inner z ∧ Fr.adj z Sh.et
  inner_adj : ∀ z w, JR.Inner z → Fr.adj z w → w ∈ Sh.R
  D : PDisc Rg.X Sh.nT
  verts : D.Γ.verts = insert D.ω Sh.R
  ω_not : D.ω ∉ Sh.R
  adj : ∀ u w, u ∈ Sh.R → w ∈ Sh.R → (D.Γ.adj u w ↔ Fr.adj u w)
  t_eq : ∀ j : Fin Sh.nT, D.t j = Sh.term j

/-- 由行段得到形状与盘。 -/
theorem JRows.exists_jdisc (Fr : CoverFrame Rg G) {gs ge : Rg.X} (JR : Rg.JRows gs ge)
    (hfin : (Rg.Jset gs ge).Finite) : Nonempty (JDisc Fr JR) := by
  obtain ⟨Sh, h1, h2, h3, h4, h5, h6, h7, h8⟩ := JR.exists_shape Fr hfin
  obtain ⟨D, hv, hω, hadj, ht⟩ := Sh.exists_pdisc
  exact ⟨⟨Sh, h1, h2, h3, h4, h5, h6, h7, h8, D, hv, hω, hadj, ht⟩⟩

/-- **PROOF.md 5.5 的两个盘**：`J₊`、`J₋` 有限，有行段（`J₊` 中 `x = p₀`、`y = p_m`；`J₋` 中 `x = q₀`、
`y = q_m`；两者都占第 `row P … row Q` 行），各有形状与盘；内点不与两盘的其他行段点投影重合。 -/
theorem exists_discs_of_rewiring [Finite V0] (Fr : CoverFrame Rg G) {Pm Qm : Rg.X}
    (hRP : Rg.RewiringPoints Pm Qm) :
    ∃ (JRp : Rg.JRows (Rg.next Pm) (Rg.next Qm)) (JRm : Rg.JRows Pm Qm)
      (_ : JDisc Fr JRp) (_ : JDisc Fr JRm),
      JRp.p (Rg.row Pm) = Rg.next Pm ∧ JRp.p (Rg.row Qm) = Rg.next Qm ∧
      JRm.q (Rg.row Pm) = Rg.next Pm ∧ JRm.q (Rg.row Qm) = Rg.next Qm ∧
      JRp.r₁ ≤ Rg.row Pm ∧ Rg.row Qm < JRp.r₁ + JRp.h ∧
      JRm.r₁ ≤ Rg.row Pm ∧ Rg.row Qm < JRm.r₁ + JRm.h ∧
      (∀ z u, (JRp.Inner z ∨ JRm.Inner z) → (JRp.Seg u ∨ JRm.Seg u) →
        Fr.proj u = Fr.proj z → u = z) ∧
      (∀ z u, JRp.Inner z → JRm.Seg u → Fr.proj u ≠ Fr.proj z) ∧
      (∀ z u, JRm.Inner z → JRp.Seg u → Fr.proj u ≠ Fr.proj z) := by
  obtain ⟨hfp, hfm, JRp, JRm, h1, h2, h3, h4, h5, h6, h7, h8⟩ := exists_JRows_rewiring Fr hRP
  obtain ⟨Dp⟩ := JRp.exists_jdisc Fr hfp
  obtain ⟨Dm⟩ := JRm.exists_jdisc Fr hfm
  exact ⟨JRp, JRm, Dp, Dm, h1, h2, h3, h4, h5, h6, h7, h8,
    fun z u => (proj_inner_seg Fr hRP JRp JRm (z := z) (u := u)).1,
    fun z u => (proj_inner_seg Fr hRP JRp JRm (z := z) (u := u)).2.1,
    fun z u => (proj_inner_seg Fr hRP JRp JRm (z := z) (u := u)).2.2⟩

end RowGraph

end GNW.Five
