module

public import GNW.TorusFiveDiscShape
public import GNW.TorusFiveDiscJ

@[expose] public section

/-!
# PROOF.md 5.5 前两段：由 `J` 得盘的形状

`JRows.toShape`：`J` 的行段（GNW/TorusFiveDiscJ.lean 的 `JRows`）加上第 `r₁ - 1` 行一点 `eb`、第 `r₁ + h` 行
一点 `et`（各与某个行段点相邻）给出 `Shape Fr`；`R` 恰是行段点与 `eb`、`et`，在 `Fr.adj` 下连通。
-/

open Classical

namespace GNW.Five

open GNW

universe u

namespace RowGraph.JRows

variable {Rg : RowGraph.{u}} {V0 : Type*} {G : SimpleGraph V0} (Fr : CoverFrame Rg G)
  {gs ge : Rg.X} (JR : Rg.JRows gs ge)

/-- 行段点都是成员或成员的下一个。 -/
lemma seg_mem_fin (hfin : (Rg.Jset gs ge).Finite) {u : Rg.X} (hu : JR.Seg u) :
    u ∈ hfin.toFinset ∪ hfin.toFinset.image Rg.next := by
  obtain ⟨h1, h2, h3, h4⟩ := hu
  rw [Finset.mem_union, Finset.mem_image, Set.Finite.mem_toFinset]
  rcases lt_or_eq_of_le h4 with h | h
  · exact Or.inl ((JR.mem u).2 ⟨h1, h2, h3, h⟩)
  · right
    refine ⟨Rg.prv u, ?_, next_prv u⟩
    rw [Set.Finite.mem_toFinset, JR.mem, row_prv]
    have hp := JR.hp _ h1 h2
    have hq := JR.hq _ h1 h2
    have hpq := JR.hpq _ h1 h2
    have e1 := dist_add (g := JR.p (Rg.row u)) (h := u) (h' := Rg.prv u) hp (row_prv u).symm
    have e2 := dist_add (g := JR.p (Rg.row u)) (h := u) (h' := JR.q (Rg.row u)) hp hq.symm
    have e3 := dist_add (g := Rg.prv u) (h := u) (h' := JR.q (Rg.row u)) (row_prv u) hq.symm
    have e4 := dist_antisymm (g := u) (h := Rg.prv u) (row_prv u).symm
    rw [dist_prv] at e1 e4
    exact ⟨h1, h2, by omega, by omega⟩

/-- 行段点 `u`：`u⁺ = u` 或 `u⁻ = prv u` 是成员。 -/
lemma seg_mem_or {u : Rg.X} (hu : JR.Seg u) : u ∈ Rg.Jset gs ge ∨ Rg.prv u ∈ Rg.Jset gs ge := by
  obtain ⟨h1, h2, h3, h4⟩ := hu
  rcases lt_or_eq_of_le h4 with h | h
  · exact Or.inl ((JR.mem u).2 ⟨h1, h2, h3, h⟩)
  · right
    rw [JR.mem, row_prv]
    have hp := JR.hp _ h1 h2
    have hq := JR.hq _ h1 h2
    have hpq := JR.hpq _ h1 h2
    have e1 := dist_add (g := JR.p (Rg.row u)) (h := u) (h' := Rg.prv u) hp (row_prv u).symm
    have e2 := dist_add (g := JR.p (Rg.row u)) (h := u) (h' := JR.q (Rg.row u)) hp hq.symm
    have e3 := dist_add (g := Rg.prv u) (h := u) (h' := JR.q (Rg.row u)) (row_prv u) hq.symm
    have e4 := dist_antisymm (g := u) (h := Rg.prv u) (row_prv u).symm
    rw [dist_prv] at e1 e4
    exact ⟨h1, h2, by omega, by omega⟩

/-- 盘内点：行段点与（存在时的）`eb`、`et`。 -/
noncomputable def segR (hfin : (Rg.Jset gs ge).Finite) (eb et : Rg.X) (be te : Bool) :
    Finset Rg.X :=
  (if be then {eb} else ∅) ∪ (if te then {et} else ∅) ∪
    ((hfin.toFinset ∪ hfin.toFinset.image Rg.next).filter JR.Seg)

lemma mem_segR (hfin : (Rg.Jset gs ge).Finite) (eb et : Rg.X) (be te : Bool) (u : Rg.X) :
    u ∈ JR.segR hfin eb et be te ↔ (be = true ∧ u = eb) ∨ (te = true ∧ u = et) ∨ JR.Seg u := by
  unfold segR
  simp only [Finset.mem_union, Finset.mem_filter]
  constructor
  · rintro ((h | h) | ⟨-, h⟩)
    · cases be
      · simp at h
      · exact Or.inl ⟨rfl, by simpa using h⟩
    · cases te
      · simp at h
      · exact Or.inr (Or.inl ⟨rfl, by simpa using h⟩)
    · exact Or.inr (Or.inr h)
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | h)
    · exact Or.inl (Or.inl (by simp))
    · exact Or.inl (Or.inr (by simp))
    · exact Or.inr ⟨Finset.mem_union.1 (JR.seg_mem_fin hfin h), h⟩

lemma conn_segR (hfin : (Rg.Jset gs ge).Finite) {eb et : Rg.X} {be te : Bool}
    (heb : be = true → ∃ s, JR.Seg s ∧ Fr.adj eb s) (het : te = true → ∃ s, JR.Seg s ∧ Fr.adj et s) :
    ∀ u ∈ JR.segR hfin eb et be te, ∀ w ∈ JR.segR hfin eb et be te,
      Relation.ReflTransGen (fun a b => a ∈ JR.segR hfin eb et be te ∧
        b ∈ JR.segR hfin eb et be te ∧ Fr.adj a b) u w := by
  set Rs := JR.segR hfin eb et be te with hRs
  have hseg : ∀ {a}, JR.Seg a → a ∈ Rs := fun h =>
    (JR.mem_segR hfin eb et be te _).2 (Or.inr (Or.inr h))
  have hmono : ∀ a b, Relation.ReflTransGen (JR.SAdj Fr) a b →
      Relation.ReflTransGen (fun a b => a ∈ Rs ∧ b ∈ Rs ∧ Fr.adj a b) a b := by
    intro a b h
    induction h with
    | refl => exact .refl
    | tail _ hbc ih => exact ih.tail ⟨hseg hbc.1, hseg hbc.2.1, hbc.2.2⟩
  have hsymm : ∀ {a b}, Relation.ReflTransGen (fun a b => a ∈ Rs ∧ b ∈ Rs ∧ Fr.adj a b) a b →
      Relation.ReflTransGen (fun a b => a ∈ Rs ∧ b ∈ Rs ∧ Fr.adj a b) b a := by
    intro a b h
    induction h with
    | refl => exact .refl
    | tail _ hbc ih =>
      exact Relation.ReflTransGen.head ⟨hbc.2.1, hbc.1, Fr.adj_symm _ _ hbc.2.2⟩ ih
  have hp0 : JR.Seg (JR.p JR.r₁) := JR.seg_p le_rfl (by have := JR.hh; omega)
  have hto : ∀ u ∈ Rs, Relation.ReflTransGen (fun a b => a ∈ Rs ∧ b ∈ Rs ∧ Fr.adj a b)
      (JR.p JR.r₁) u := by
    intro u hu
    rcases (JR.mem_segR hfin eb et be te u).1 hu with ⟨hb, rfl⟩ | ⟨ht, rfl⟩ | h
    · obtain ⟨s, hs, hadj⟩ := heb hb
      exact (hmono _ _ (JR.conn Fr hp0 hs)).tail ⟨hseg hs, hu, Fr.adj_symm _ _ hadj⟩
    · obtain ⟨s, hs, hadj⟩ := het ht
      exact (hmono _ _ (JR.conn Fr hp0 hs)).tail ⟨hseg hs, hu, Fr.adj_symm _ _ hadj⟩
    · exact hmono _ _ (JR.conn Fr hp0 h)
  intro u hu w hw
  exact (hsymm (hto u hu)).trans (hto w hw)

/-- **由行段与上下两点造形状**（`be`、`te` 标明 `eb`、`et` 是否算盘内点）。 -/
noncomputable def toShape (hfin : (Rg.Jset gs ge).Finite) (eb et : Rg.X) (be te : Bool)
    (heb : Rg.row eb = JR.r₁ - 1) (het : Rg.row et = JR.r₁ + JR.h)
    (heb' : be = true → ∃ s, JR.Seg s ∧ Fr.adj eb s)
    (het' : te = true → ∃ s, JR.Seg s ∧ Fr.adj et s) : Shape Fr where
  r₁ := JR.r₁
  h := JR.h
  hh := JR.hh
  p := JR.p
  q := JR.q
  eb := eb
  et := et
  be := be
  te := te
  R := JR.segR hfin eb et be te
  hp := JR.hp
  hq := JR.hq
  hpq := JR.hpq
  heb := heb
  het := het
  hR := fun u => JR.mem_segR hfin eb et be te u
  conn := JR.conn_segR Fr hfin heb' het'

/-- 内点是行段点。 -/
lemma seg_of_inner {z : Rg.X} (hz : JR.Inner z) : JR.Seg z :=
  ⟨hz.1, hz.2.1, hz.2.2.1.le, hz.2.2.2.le⟩

/-- **下方附着点**：有内点在第 `r₁ - 1` 行有邻点时，这个邻点唯一；否则没有内点在该行有邻点。 -/
lemma bot_cases :
    (∃ eb, Rg.row eb = JR.r₁ - 1 ∧ (∃ z, JR.Inner z ∧ Fr.adj z eb) ∧
      ∀ z w, JR.Inner z → Fr.adj z w → Rg.row w = JR.r₁ - 1 → w = eb) ∨
    (∀ z w, JR.Inner z → Fr.adj z w → Rg.row w ≠ JR.r₁ - 1) := by
  by_cases hex : ∃ z w, JR.Inner z ∧ Fr.adj z w ∧ Rg.row w = JR.r₁ - 1
  · obtain ⟨z, w, hz, hzw, hw⟩ := hex
    left
    have ht := Fr.Jset_touch (JR.inner_mem hz).1 (JR.inner_mem hz).2 hzw
    refine ⟨w, hw, ⟨z, hz, hzw⟩, fun z' w' hz' hzw' hw' => ?_⟩
    have ht' := Fr.Jset_touch (JR.inner_mem hz').1 (JR.inner_mem hz').2 hzw'
    exact JR.touch_unique_bot ht' ht hw' hw
  · right
    intro z w hz hzw hw
    exact hex ⟨z, w, hz, hzw, hw⟩

/-- **上方附着点**（同 `bot_cases`，第 `r₁ + h` 行）。 -/
lemma top_cases :
    (∃ et, Rg.row et = JR.r₁ + JR.h ∧ (∃ z, JR.Inner z ∧ Fr.adj z et) ∧
      ∀ z w, JR.Inner z → Fr.adj z w → Rg.row w = JR.r₁ + JR.h → w = et) ∨
    (∀ z w, JR.Inner z → Fr.adj z w → Rg.row w ≠ JR.r₁ + JR.h) := by
  by_cases hex : ∃ z w, JR.Inner z ∧ Fr.adj z w ∧ Rg.row w = JR.r₁ + JR.h
  · obtain ⟨z, w, hz, hzw, hw⟩ := hex
    left
    have ht := Fr.Jset_touch (JR.inner_mem hz).1 (JR.inner_mem hz).2 hzw
    refine ⟨w, hw, ⟨z, hz, hzw⟩, fun z' w' hz' hzw' hw' => ?_⟩
    have ht' := Fr.Jset_touch (JR.inner_mem hz').1 (JR.inner_mem hz').2 hzw'
    exact JR.touch_unique_top ht' ht hw' hw
  · right
    intro z w hz hzw hw
    exact hex ⟨z, w, hz, hzw, hw⟩

/-- **由 `J` 得形状**：`r₁ h p q` 取 `JR` 的；`eb`（`et`）算盘内点（`be`、`te`）当且仅当有内点在第 `r₁ - 1`
（`r₁ + h`）行有邻点，此时就是那个（唯一的）邻点；内点的全部邻点都在 `R` 中。 -/
theorem exists_shape (hfin : (Rg.Jset gs ge).Finite) :
    ∃ Sh : Shape Fr, Sh.r₁ = JR.r₁ ∧ Sh.h = JR.h ∧ Sh.p = JR.p ∧ Sh.q = JR.q ∧
      (∀ u, u ∈ Sh.R ↔ (Sh.be = true ∧ u = Sh.eb) ∨ (Sh.te = true ∧ u = Sh.et) ∨ JR.Seg u) ∧
      (Sh.be = true ↔ ∃ z, JR.Inner z ∧ Fr.adj z Sh.eb) ∧
      (Sh.te = true ↔ ∃ z, JR.Inner z ∧ Fr.adj z Sh.et) ∧
      (∀ z w, JR.Inner z → Fr.adj z w → w ∈ Sh.R) := by
  obtain ⟨eb, be, heb, hbe', hbw⟩ : ∃ (eb : Rg.X) (be : Bool), Rg.row eb = JR.r₁ - 1 ∧
      (be = true ↔ ∃ z, JR.Inner z ∧ Fr.adj z eb) ∧
      ∀ z w, JR.Inner z → Fr.adj z w → Rg.row w = JR.r₁ - 1 → be = true ∧ w = eb := by
    rcases JR.bot_cases Fr with ⟨eb, hr, hs, hu⟩ | hno
    · exact ⟨eb, true, hr, ⟨fun _ => hs, fun _ => rfl⟩,
        fun z w hz hzw hw => ⟨rfl, hu z w hz hzw hw⟩⟩
    · refine ⟨Fr.base (JR.r₁ - 1), false, Fr.row_base _,
        ⟨fun h => absurd h (by simp), fun ⟨z, hz, hzw⟩ => absurd (Fr.row_base _) (hno z _ hz hzw)⟩,
        fun z w hz hzw hw => absurd hw (hno z w hz hzw)⟩
  obtain ⟨et, te, het, hte', htw⟩ : ∃ (et : Rg.X) (te : Bool), Rg.row et = JR.r₁ + JR.h ∧
      (te = true ↔ ∃ z, JR.Inner z ∧ Fr.adj z et) ∧
      ∀ z w, JR.Inner z → Fr.adj z w → Rg.row w = JR.r₁ + JR.h → te = true ∧ w = et := by
    rcases JR.top_cases Fr with ⟨et, hr, hs, hu⟩ | hno
    · exact ⟨et, true, hr, ⟨fun _ => hs, fun _ => rfl⟩,
        fun z w hz hzw hw => ⟨rfl, hu z w hz hzw hw⟩⟩
    · refine ⟨Fr.base (JR.r₁ + JR.h), false, Fr.row_base _,
        ⟨fun h => absurd h (by simp), fun ⟨z, hz, hzw⟩ => absurd (Fr.row_base _) (hno z _ hz hzw)⟩,
        fun z w hz hzw hw => absurd hw (hno z w hz hzw)⟩
  have hbe : be = true → ∃ s, JR.Seg s ∧ Fr.adj eb s := fun h => by
    obtain ⟨z, hz, hzw⟩ := hbe'.1 h
    exact ⟨z, JR.seg_of_inner hz, Fr.adj_symm _ _ hzw⟩
  have hte : te = true → ∃ s, JR.Seg s ∧ Fr.adj et s := fun h => by
    obtain ⟨z, hz, hzw⟩ := hte'.1 h
    exact ⟨z, JR.seg_of_inner hz, Fr.adj_symm _ _ hzw⟩
  refine ⟨JR.toShape Fr hfin eb et be te heb het hbe hte, rfl, rfl, rfl, rfl,
    JR.mem_segR hfin eb et be te, hbe', hte', fun z w hz hzw => ?_⟩
  show w ∈ JR.segR hfin eb et be te
  rw [JR.mem_segR]
  rcases JR.inner_adj Fr hz hzw with h | ⟨h, -⟩ | ⟨h, -⟩
  · exact Or.inr (Or.inr h)
  · exact Or.inl (hbw z w hz hzw h)
  · exact Or.inr (Or.inl (htw z w hz hzw h))

end RowGraph.JRows

/-! ## 两个改接区域 `J₊`、`J₋` -/

namespace RowGraph

variable {Rg : RowGraph.{u}} {V0 : Type*} {G : SimpleGraph V0}

/-- **`J₊`、`J₋` 的行段**：有限，`J₊` 在第 `row P` 行从 `P = x` 开始、在第 `row Q` 行从 `Q = y` 开始；
`J₋` 在第 `row P` 行到 `P = x` 为止、在第 `row Q` 行到 `Q = y` 为止；两者都占第 `row P … row Q` 行。 -/
theorem exists_JRows_rewiring [Finite V0] (Fr : CoverFrame Rg G) {Pm Qm : Rg.X}
    (hRP : Rg.RewiringPoints Pm Qm) :
    ∃ (hfp : (Rg.Jset (Rg.next Pm) (Rg.next Qm)).Finite) (hfm : (Rg.Jset Pm Qm).Finite)
      (JRp : Rg.JRows (Rg.next Pm) (Rg.next Qm)) (JRm : Rg.JRows Pm Qm),
      JRp.p (Rg.row Pm) = Rg.next Pm ∧ JRp.p (Rg.row Qm) = Rg.next Qm ∧
      JRm.q (Rg.row Pm) = Rg.next Pm ∧ JRm.q (Rg.row Qm) = Rg.next Qm ∧
      JRp.r₁ ≤ Rg.row Pm ∧ Rg.row Qm < JRp.r₁ + JRp.h ∧
      JRm.r₁ ≤ Rg.row Pm ∧ Rg.row Qm < JRm.r₁ + JRm.h := by
  obtain ⟨hrow, hPQm, hPQ, hPQm', -, -, hdisj, -⟩ := hRP
  set P := Rg.next Pm with hP
  set Q := Rg.next Qm with hQ
  have hfp : (Rg.Jset P Q).Finite := Fr.Jset_finite fun w hw g hg hg' =>
    hdisj w hw g (Or.inl hg) (Or.inl hg')
  have hfm : (Rg.Jset Pm Qm).Finite := Fr.Jset_finite fun w hw g hg hg' =>
    hdisj w hw g (Or.inr hg) (Or.inr hg')
  obtain ⟨JRp⟩ := exists_JRows hPQ hfp
  obtain ⟨JRm⟩ := exists_JRows hPQm hfm
  have hPmem : P ∈ Rg.Jset P Q := gs_mem_Jset hPQ
  have hQmem : Q ∈ Rg.Jset P Q := ⟨hPQ, Rew.reach_refl _⟩
  have hPmm : Pm ∈ Rg.Jset Pm Qm := gs_mem_Jset hPQm
  have hQmm : Qm ∈ Rg.Jset Pm Qm := ⟨hPQm, Rew.reach_refl _⟩
  have hrP : Rg.row P = Rg.row Pm := Rg.row_next _
  have hrQ : Rg.row Q = Rg.row Qm := Rg.row_next _
  refine ⟨hfp, hfm, JRp, JRm, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← hrP]
    refine JRp.p_eq hPmem fun h => hPQm' ?_
    rw [hP, prv_next] at h
    exact Rew.reach_trans h hPQm
  · rw [← hrQ]
    refine JRp.p_eq hQmem fun h => hPQm' ?_
    rwa [hQ, prv_next] at h
  · rw [← hrP]
    refine JRm.q_eq (by rw [hP, prv_next]; exact hPmm) fun h => hPQm' h
  · rw [← hrQ]
    refine JRm.q_eq (by rw [hQ, prv_next]; exact hQmm) fun h => hPQm' (Rew.reach_trans hPQ h)
  · rw [← hrP]; exact (JRp.row_mem hPmem).1
  · rw [← hrQ]; exact (JRp.row_mem hQmem).2
  · exact (JRm.row_mem hPmm).1
  · exact (JRm.row_mem hQmm).2

/-- `J₊`、`J₋` 不交（由 (9)）。 -/
lemma Jset_pm_disj {Pm Qm : Rg.X} (hRP : Rg.RewiringPoints Pm Qm) {g : Rg.X}
    (hp : g ∈ Rg.Jset (Rg.next Pm) (Rg.next Qm)) (hm : g ∈ Rg.Jset Pm Qm) : False :=
  hRP.2.2.2.1 (Rew.reach_trans hp.1 hm.2)

/-- **内点不与别的行段点投影重合**（PROOF.md 5.5「各行段内点没有投影重合，也不能投影到另一行段的端点」）：
`z` 的两个间隙都在 `J₊`（或都在 `J₋`），`u` 的某个间隙在 `J₊ ∪ J₋`，两者投影相同，则 `u = z`。 -/
theorem proj_inner_eq (Fr : CoverFrame Rg G) {Pm Qm : Rg.X} (hRP : Rg.RewiringPoints Pm Qm)
    {z u : Rg.X}
    (hz : (z ∈ Rg.Jset (Rg.next Pm) (Rg.next Qm) ∧ Rg.prv z ∈ Rg.Jset (Rg.next Pm) (Rg.next Qm)) ∨
      (z ∈ Rg.Jset Pm Qm ∧ Rg.prv z ∈ Rg.Jset Pm Qm))
    (hu : u ∈ Rg.Jset (Rg.next Pm) (Rg.next Qm) ∨ Rg.prv u ∈ Rg.Jset (Rg.next Pm) (Rg.next Qm) ∨
      u ∈ Rg.Jset Pm Qm ∨ Rg.prv u ∈ Rg.Jset Pm Qm)
    (h : Fr.proj u = Fr.proj z) : u = z := by
  obtain ⟨w, rfl⟩ := Fr.proj_eq z u h.symm
  by_contra hne
  have hw : w ≠ 0 := by
    rintro rfl
    exact hne (Rg.add_zero z)
  have hdisj := hRP.2.2.2.2.2.2.1 w hw
  have hpa : Rg.prv (Rg.add z w) = Rg.add (Rg.prv z) w := CoverFrame.prv_add z w
  have hU : ∀ g, (g ∈ Rg.Jset (Rg.next Pm) (Rg.next Qm) ∨ g ∈ Rg.Jset Pm Qm) →
      Rg.add g w ∉ Rg.Jset (Rg.next Pm) (Rg.next Qm) ∧ Rg.add g w ∉ Rg.Jset Pm Qm := by
    intro g hg
    have := hdisj g (by rcases hg with hg | hg; exact Or.inl ⟨hg.1, hg.2⟩; exact Or.inr ⟨hg.1, hg.2⟩)
    exact ⟨fun h' => this (Or.inl ⟨h'.1, h'.2⟩), fun h' => this (Or.inr ⟨h'.1, h'.2⟩)⟩
  have hz1 : z ∈ Rg.Jset (Rg.next Pm) (Rg.next Qm) ∨ z ∈ Rg.Jset Pm Qm := by
    rcases hz with ⟨h1, -⟩ | ⟨h1, -⟩
    · exact Or.inl h1
    · exact Or.inr h1
  have hz2 : Rg.prv z ∈ Rg.Jset (Rg.next Pm) (Rg.next Qm) ∨ Rg.prv z ∈ Rg.Jset Pm Qm := by
    rcases hz with ⟨-, h1⟩ | ⟨-, h1⟩
    · exact Or.inl h1
    · exact Or.inr h1
  rw [hpa] at hu
  rcases hu with h' | h' | h' | h'
  · exact (hU z hz1).1 h'
  · exact (hU _ hz2).1 h'
  · exact (hU z hz1).2 h'
  · exact (hU _ hz2).2 h'

/-- 行段点版本：`J₊`（或 `J₋`）的内点 `z`、两盘任一行段点 `u`，投影相同则 `u = z`；
`u` 若是另一盘的行段点则投影不同。 -/
theorem proj_inner_seg (Fr : CoverFrame Rg G) {Pm Qm : Rg.X} (hRP : Rg.RewiringPoints Pm Qm)
    (JRp : Rg.JRows (Rg.next Pm) (Rg.next Qm)) (JRm : Rg.JRows Pm Qm) {z u : Rg.X} :
    ((JRp.Inner z ∨ JRm.Inner z) → (JRp.Seg u ∨ JRm.Seg u) → Fr.proj u = Fr.proj z → u = z) ∧
    (JRp.Inner z → JRm.Seg u → Fr.proj u ≠ Fr.proj z) ∧
    (JRm.Inner z → JRp.Seg u → Fr.proj u ≠ Fr.proj z) := by
  have key : (JRp.Inner z ∨ JRm.Inner z) → (JRp.Seg u ∨ JRm.Seg u) → Fr.proj u = Fr.proj z →
      u = z := by
    intro hz hu h
    refine proj_inner_eq Fr hRP ?_ ?_ h
    · rcases hz with hz | hz
      · exact Or.inl (JRp.inner_mem hz)
      · exact Or.inr (JRm.inner_mem hz)
    · rcases hu with hu | hu
      · rcases JRp.seg_mem_or hu with h' | h'
        · exact Or.inl h'
        · exact Or.inr (Or.inl h')
      · rcases JRm.seg_mem_or hu with h' | h'
        · exact Or.inr (Or.inr (Or.inl h'))
        · exact Or.inr (Or.inr (Or.inr h'))
  refine ⟨key, fun hz hu h => ?_, fun hz hu h => ?_⟩
  · obtain rfl := key (Or.inl hz) (Or.inr hu) h
    obtain ⟨h1, h2⟩ := JRp.inner_mem hz
    rcases JRm.seg_mem_or hu with h' | h'
    · exact Jset_pm_disj hRP h1 h'
    · exact Jset_pm_disj hRP h2 h'
  · obtain rfl := key (Or.inr hz) (Or.inl hu) h
    obtain ⟨h1, h2⟩ := JRm.inner_mem hz
    rcases JRp.seg_mem_or hu with h' | h'
    · exact Jset_pm_disj hRP h' h1
    · exact Jset_pm_disj hRP h' h2

end RowGraph

end GNW.Five
