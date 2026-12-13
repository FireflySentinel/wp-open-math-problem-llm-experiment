module

public import GNW.TorusFiveDiscFrame
public import GNW.TorusFiveRows
public import GNW.TorusFiveDiscCover
public import GNW.TorusFiveDiscConcreteBase
public import GNW.TorusFiveDiscConcretePlanar

@[expose] public section

/-!
# 普覆接口的具体实例（PROOF.md 5.5）

`FiveData.exists_coverFrame`：`F.coverRowGraph`（普覆中 `A` 的间隙按行排成的 `RowGraph`，
GNW/TorusFiveRows.lean）带有 GNW/TorusFiveDiscFrame.lean 的 `CoverFrame` 结构：
顶点用它的出间隙表示，投影到 `G` 是取尾点；有限连通子图的平面性来自
GNW/TorusFiveDiscCover.lean 的 `GNW.FiveDisc.exists_coverPGraph`。

* 相邻：`adj u w ↔ u ≠ w ∧ arc u⁻ w`，即 `u` 处某个半边 `e` 的另一端 `(cfOut (head e), z + ω e)`
  （`cf_adj_iff`）。
* 行内平移 `w₀ = a`：沿 `A` 的圈走一个最小周期（`rowsPf_nx_period`）。
* 平面性：`cf_planar`，所需普覆中两条类不平行的闭途径取 `A` 的行（类 `a`）与 `cycΓ`（类 `Γ`），
  `det a Γ ≠ 0` 由 `N > 0` 与 `cls A = k • a` 得到。
* 投影 `(o, z) ↦ o.fst`；`cls A = k • a`。
-/

open Equiv Function

set_option linter.unusedSectionVars false

namespace GNW.CMap.TorusCoords.FiveData

open SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {ρ : G.RotationSystem} {τ : ρ.toCMap.TorusCoords} (F : FiveData ρ τ)

/-- `cls A = k • a`。 -/
lemma cf_Acls : τ.cls F.A = (F.k : ℤ) • F.a := by
  rw [cls_eq_card_smul F.hA F.hcA, F.hk]

lemma cf_det_smul (t : ℤ) (x y : ℤ × ℤ) : det (t • x) y = t * det x y := by
  simp only [det, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring

/-- 间隙 `(o, z)` 沿行走若干步到达 `(o, z)` 的 `n` 步后继。 -/
lemma cf_reach_next_pow (g : F.coverRowGraph.X) (n : ℕ) :
    Relation.ReflTransGen F.coverRowGraph.arc g ((F.coverRowGraph.next ^ n) g) := by
  induction n with
  | zero => rw [pow_zero, Perm.one_apply]
  | succ n ih =>
    refine ih.tail ?_
    rw [pow_succ', Perm.mul_apply]
    exact F.coverRowGraph.arc_next _

/-- 行内向右走一个最小周期就是平移 `a`。 -/
lemma cf_shift (g : F.coverRowGraph.X) :
    ∃ L : ℕ, 0 < L ∧ (F.coverRowGraph.next ^ L) g = F.coverRowGraph.add g F.a := by
  obtain ⟨⟨o, z⟩, ho⟩ := (g : F.setup.Gap)
  refine ⟨Function.minimalPeriod (ρ.toCMap.rowNext F.A) o, F.setup.rowsPf_L_pos ho, ?_⟩
  apply Subtype.ext
  show ((F.setup.gNext ^ Function.minimalPeriod (ρ.toCMap.rowNext F.A) o) ⟨(o, z), ho⟩).1 =
    (o, z + F.a)
  rw [TightSetup.gNext_pow_val]
  exact F.setup.rowsPf_nx_period ho z

/-- `A` 非空：取一个间隙。 -/
lemma cf_exists_mem : ∃ o, o ∈ F.A := by
  have hk : 0 < (ρ.toCMap.famCycles F.A).card := by rw [F.hk]; have := F.hk2; omega
  obtain ⟨C, hC⟩ := Finset.card_pos.1 hk
  unfold famCycles at hC
  obtain ⟨o, ho, -⟩ := Finset.mem_image.1 hC
  exact ⟨o, ho⟩

/-- 普覆中类为 `a` 的闭途径。 -/
lemma cf_walk_a : ∃ d : G.Dart, Relation.ReflTransGen (FiveDisc.cstep τ) (d, 0) (d, F.a) := by
  obtain ⟨o, ho⟩ := F.cf_exists_mem
  let g : F.setup.Gap := ⟨(o, 0), ho⟩
  obtain ⟨L, -, hL⟩ := F.cf_shift g
  have h := F.cf_reach_cstep (F.cf_reach_next_pow g L)
  rw [hL] at h
  refine ⟨o, ?_⟩
  have e : (F.coverRowGraph.add g F.a : F.setup.Gap).1 = (o, F.a) := by
    show (o, (0 : ℤ × ℤ) + F.a) = (o, F.a)
    rw [zero_add]
  rw [e] at h
  exact h

/-- 普覆中类为 `Γ` 的闭途径。 -/
lemma cf_walk_Γ :
    ∃ d : G.Dart, Relation.ReflTransGen (FiveDisc.cstep τ) (d, 0) (d, τ.curveCls F.S) := by
  obtain ⟨g, hg⟩ := F.coverRowGraph.cycΓ
  have h := F.cf_reach_cstep (g := (g : F.setup.Gap)) hg
  have h' := cf_reach_shift (-(g : F.setup.Gap).1.2) h
  refine ⟨(g : F.setup.Gap).1.1, ?_⟩
  have e1 : FiveDisc.cshift (-(g : F.setup.Gap).1.2) (g : F.setup.Gap).1 =
      ((g : F.setup.Gap).1.1, 0) := by
    simp only [FiveDisc.cshift, add_neg_cancel]
  have e2 : FiveDisc.cshift (-(g : F.setup.Gap).1.2)
      (F.coverRowGraph.add g F.coverRowGraph.Γ : F.setup.Gap).1 =
      ((g : F.setup.Gap).1.1, τ.curveCls F.S) := by
    show ((g : F.setup.Gap).1.1, (g : F.setup.Gap).1.2 + τ.curveCls F.S +
      -(g : F.setup.Gap).1.2) = _
    refine Prod.ext rfl ?_
    show (g : F.setup.Gap).1.2 + τ.curveCls F.S + -(g : F.setup.Gap).1.2 = τ.curveCls F.S
    abel
  rw [e1, e2] at h'
  exact h'

lemma cf_det_a_Γ : det F.a (τ.curveCls F.S) ≠ 0 := by
  intro h
  have h1 := F.N_pos
  rw [F.cf_Acls, cf_det_smul, h, mul_zero] at h1
  exact lt_irrefl 0 h1

/-- 间隙的尾点。 -/
lemma cf_fst_cfOut (v : ρ.toCMap.Vertex) (d : G.Dart) (hv : ρ.toCMap.vert d = v) :
    (F.cfOut v).fst = d.fst :=
  (ρ.vert_eq_vert_iff _ _).1 ((F.vert_cfOut v).trans hv.symm)

/-- **普覆接口的具体实例**。 -/
theorem exists_coverFrame : Nonempty (GNW.Five.CoverFrame F.coverRowGraph G) := by
  classical
  obtain ⟨d₁, h₁⟩ := F.cf_walk_a
  obtain ⟨d₂, h₂⟩ := F.cf_walk_Γ
  have hiso : ∀ y : V, ∃ y', G.Adj y y' := fun y =>
    (F.h4.connected (by norm_num)).exists_adj_of_exists_ne (F.h4.exists_ne (by norm_num) y)
  refine ⟨{
    adj := fun u w => u ≠ w ∧ F.coverRowGraph.arc (F.coverRowGraph.prv u) w
    adj_iff := fun u w => Iff.rfl
    adj_symm := ?_
    adj_next := ?_
    planar := fun S E hEadj hEs hES hconn hne =>
      F.cf_planar F.cf_det_a_Γ h₁ h₂ S E hEadj hEs hES hconn hne
    w₀ := F.a
    shift := F.cf_shift
    proj := fun g => (g : F.setup.Gap).1.1.fst
    proj_add := fun g w => rfl
    proj_eq := ?_
    proj_adj := ?_
    lift_adj := ?_
    lift_inj := ?_
    proj_surj := ?_
    Acls_dvd := ?_
    shiftk := ?_ }⟩
  · -- adj_symm
    intro u w h
    obtain ⟨e, he, hw⟩ := (F.cf_adj_iff u w).1 h
    refine (F.cf_adj_iff w u).2 ⟨ρ.toCMap.α e, ?_, ?_⟩
    · have hw1 : (w : F.setup.Gap).1.1 = F.cfOut (ρ.toCMap.head e) := congrArg Prod.fst hw
      show ρ.toCMap.head e = ρ.toCMap.vert (w : F.setup.Gap).1.1
      rw [hw1, F.vert_cfOut]
    · have hw2 : (w : F.setup.Gap).1.2 = (u : F.setup.Gap).1.2 + τ.ω e := congrArg Prod.snd hw
      have hh : ρ.toCMap.head (ρ.toCMap.α e) = ρ.toCMap.vert (u : F.setup.Gap).1.1 := by
        rw [← he]; simp [CMap.head]
      refine Prod.ext ?_ ?_
      · show (u : F.setup.Gap).1.1 = F.cfOut (ρ.toCMap.head (ρ.toCMap.α e))
        rw [hh, F.cfOut_eq (u : F.setup.Gap).2]
      · show (u : F.setup.Gap).1.2 = (w : F.setup.Gap).1.2 + τ.ω (ρ.toCMap.α e)
        rw [hw2, τ.ω_α]
        abel
  · -- adj_next
    intro u
    refine (F.cf_adj_iff u (F.coverRowGraph.next u)).2 ⟨(u : F.setup.Gap).1.1, rfl, ?_⟩
    refine Prod.ext ?_ rfl
    show ρ.toCMap.rowNext F.A (u : F.setup.Gap).1.1 = F.cfOut (ρ.toCMap.head (u : F.setup.Gap).1.1)
    exact F.cfOut_eq_of (F.hA.rowNext_mem (u : F.setup.Gap).2)
      (F.hA.vert_rowNext (u : F.setup.Gap).2)
  · -- proj_eq
    intro g h hgh
    have hv : ρ.toCMap.vert (g : F.setup.Gap).1.1 = ρ.toCMap.vert (h : F.setup.Gap).1.1 :=
      (ρ.vert_eq_vert_iff _ _).2 hgh
    have ho : (g : F.setup.Gap).1.1 = (h : F.setup.Gap).1.1 :=
      F.hA.out_unique (g : F.setup.Gap).2 (h : F.setup.Gap).2 hv
    refine ⟨(h : F.setup.Gap).1.2 - (g : F.setup.Gap).1.2, ?_⟩
    apply Subtype.ext
    show (h : F.setup.Gap).1 = ((g : F.setup.Gap).1.1,
      (g : F.setup.Gap).1.2 + ((h : F.setup.Gap).1.2 - (g : F.setup.Gap).1.2))
    refine Prod.ext ho.symm ?_
    show (h : F.setup.Gap).1.2 = (g : F.setup.Gap).1.2 + ((h : F.setup.Gap).1.2 - (g : F.setup.Gap).1.2)
    abel
  · -- proj_adj
    intro u w h
    obtain ⟨e, he, hw⟩ := (F.cf_adj_iff u w).1 h
    have hw1 : (w : F.setup.Gap).1.1 = F.cfOut (ρ.toCMap.head e) := congrArg Prod.fst hw
    have h1 : (u : F.setup.Gap).1.1.fst = e.fst := ((ρ.vert_eq_vert_iff _ _).1 he).symm
    have h2 : (w : F.setup.Gap).1.1.fst = e.snd := by
      rw [hw1]; exact F.cf_fst_cfOut _ e.symm rfl
    show G.Adj (u : F.setup.Gap).1.1.fst (w : F.setup.Gap).1.1.fst
    rw [h1, h2]
    exact e.adj
  · -- lift_adj
    intro u y hy
    let e : G.Dart := ⟨((u : F.setup.Gap).1.1.fst, y), hy⟩
    refine ⟨F.cfGap (ρ.toCMap.head e) ((u : F.setup.Gap).1.2 + τ.ω e), ?_, ?_⟩
    · refine (F.cf_adj_iff u _).2 ⟨e, ?_, rfl⟩
      exact (ρ.vert_eq_vert_iff _ _).2 rfl
    · show (F.cfOut (ρ.toCMap.head e)).fst = y
      exact F.cf_fst_cfOut _ e.symm rfl
  · -- lift_inj
    intro u w w' h h' hp
    obtain ⟨e, he, hw⟩ := (F.cf_adj_iff u w).1 h
    obtain ⟨e', he', hw'⟩ := (F.cf_adj_iff u w').1 h'
    have hw1 : (w : F.setup.Gap).1.1 = F.cfOut (ρ.toCMap.head e) := congrArg Prod.fst hw
    have hw1' : (w' : F.setup.Gap).1.1 = F.cfOut (ρ.toCMap.head e') := congrArg Prod.fst hw'
    have hs : e.snd = e'.snd := by
      have a1 : (w : F.setup.Gap).1.1.fst = e.snd := by
        rw [hw1]; exact F.cf_fst_cfOut _ e.symm rfl
      have a2 : (w' : F.setup.Gap).1.1.fst = e'.snd := by
        rw [hw1']; exact F.cf_fst_cfOut _ e'.symm rfl
      rw [← a1, ← a2]
      exact hp
    have hf : e.fst = e'.fst :=
      ((ρ.vert_eq_vert_iff _ _).1 he).trans ((ρ.vert_eq_vert_iff _ _).1 he').symm
    have hee : e = e' := SimpleGraph.Dart.ext e e' (Prod.ext hf hs)
    subst hee
    exact Subtype.ext (hw.trans hw'.symm)
  · -- proj_surj
    intro y
    obtain ⟨y', hy'⟩ := hiso y
    let e : G.Dart := ⟨(y, y'), hy'⟩
    refine ⟨F.cfGap (ρ.toCMap.vert e) 0, ?_⟩
    show (F.cfOut (ρ.toCMap.vert e)).fst = y
    exact F.cf_fst_cfOut _ e rfl
  · -- Acls_dvd
    intro w
    refine ⟨det F.a w, ?_⟩
    show det (τ.cls F.A) w = (F.k : ℤ) * det F.a w
    rw [F.cf_Acls, cf_det_smul]
  · -- shiftk
    obtain ⟨E, hE⟩ := Lattice.exists_det_eq_one F.ha
    refine ⟨E, ?_⟩
    have hE' : det F.a E = 1 := hE
    show det (τ.cls F.A) E = (F.k : ℤ)
    rw [F.cf_Acls, cf_det_smul, hE', mul_one]

end GNW.CMap.TorusCoords.FiveData
