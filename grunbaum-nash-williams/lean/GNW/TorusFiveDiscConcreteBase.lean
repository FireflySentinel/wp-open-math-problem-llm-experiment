module

public import GNW.TorusFiveDiscFrame
public import GNW.TorusFiveRows
public import GNW.TorusFiveDiscCover

@[expose] public section

/-!
# 普覆接口具体实例的基本引理（GNW/TorusFiveDiscConcrete.lean 用）

记号：`M = ρ.toCMap`，间隙 `g = ⟨(o, z), _⟩ : F.setup.Gap`（`o ∈ A`，普覆顶点 `(vert o, z)`）。

* `cfOut v`：顶点 `v` 处的 `A` 出半边（`hAspan` 与 `out_unique`）；`cfGap v z`：普覆顶点 `(v, z)` 的间隙。
* `cf_arc_prv_iff`：`arc (prv u) w` 当且仅当 `w = u`，或有 `u` 所在顶点的半边 `e` 使
  `w = (cfOut (head e), z + ω e)`（普覆边 `(e, z)` 的另一端）。
* `cf_adj_iff`：`u ≠ w ∧ arc (prv u) w` 当且仅当后一种情形。
* `cf_reach_cstep`：弧的可达给出普覆中 `cstep` 的可达；`cf_cstep_shift`：`cstep` 平移不变。
-/

open Equiv Function

set_option linter.unusedSectionVars false

namespace GNW.CMap.TorusCoords.FiveData

open SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {ρ : G.RotationSystem} {τ : ρ.toCMap.TorusCoords} (F : FiveData ρ τ)

/-! ## 顶点处的 `A` 出半边 -/

/-- 顶点 `v` 处的 `A` 出半边。 -/
noncomputable def cfOut (v : ρ.toCMap.Vertex) : G.Dart := Classical.choose (F.hAspan v)

lemma cfOut_mem (v : ρ.toCMap.Vertex) : F.cfOut v ∈ F.A := (Classical.choose_spec (F.hAspan v)).1

lemma vert_cfOut (v : ρ.toCMap.Vertex) : ρ.toCMap.vert (F.cfOut v) = v :=
  (Classical.choose_spec (F.hAspan v)).2

lemma cfOut_eq {d : G.Dart} (hd : d ∈ F.A) : F.cfOut (ρ.toCMap.vert d) = d :=
  F.hA.out_unique (F.cfOut_mem _) hd (F.vert_cfOut _)

lemma cfOut_eq_of {d : G.Dart} {v : ρ.toCMap.Vertex} (hd : d ∈ F.A) (hv : ρ.toCMap.vert d = v) :
    d = F.cfOut v := by
  rw [← hv, F.cfOut_eq hd]

/-- 普覆顶点 `(v, z)` 的间隙。 -/
noncomputable def cfGap (v : ρ.toCMap.Vertex) (z : ℤ × ℤ) : F.setup.Gap :=
  ⟨(F.cfOut v, z), F.cfOut_mem v⟩

lemma cfGap_val (v : ρ.toCMap.Vertex) (z : ℤ × ℤ) : (F.cfGap v z).1 = (F.cfOut v, z) := rfl

lemma cfGap_eq (g : F.setup.Gap) : F.cfGap (ρ.toCMap.vert g.1.1) g.1.2 = g := by
  apply Subtype.ext
  show (F.cfOut (ρ.toCMap.vert g.1.1), g.1.2) = g.1
  rw [F.cfOut_eq g.2]

/-- 地图没有自环：半边的头不是尾。 -/
lemma cf_head_ne (e : G.Dart) : ρ.toCMap.head e ≠ ρ.toCMap.vert e := by
  intro h
  have := (ρ.head_eq_vert_iff e e).1 h
  exact e.adj.ne this.symm

/-- `ρ.toCMap` 是简单地图（无自环、无重边）。 -/
lemma cf_isSimple : ρ.toCMap.IsSimple where
  head_ne e := cf_head_ne (ρ := ρ) e
  eq_of_vert_head d e h1 h2 := by
    have a1 : d.fst = e.fst := (ρ.vert_eq_vert_iff d e).1 h1
    have a2 : d.snd = e.snd := (ρ.vert_eq_vert_iff d.symm e.symm).1 h2
    exact SimpleGraph.Dart.ext d e (Prod.ext a1 a2)

/-! ## 弧 -/

lemma cf_prv_val (u : F.setup.Gap) :
    (F.coverRowGraph.prv u : F.setup.Gap).1 =
      (ρ.toCMap.rowPrev F.A u.1.1, u.1.2 - τ.ω (ρ.toCMap.rowPrev F.A u.1.1)) := rfl

/-- `u⁻` 出发的弧：要么是行上那条（回到 `u`），要么是 `u` 处某个半边 `e` 的标号弧。 -/
theorem cf_arc_prv_iff (u w : F.setup.Gap) :
    F.coverRowGraph.arc (F.coverRowGraph.prv u) w ↔
      w = u ∨ ∃ e : G.Dart, ρ.toCMap.vert e = ρ.toCMap.vert u.1.1 ∧
        w.1 = (F.cfOut (ρ.toCMap.head e), u.1.2 + τ.ω e) := by
  obtain ⟨⟨o, z⟩, ho⟩ := u
  have ho' : o ∈ F.A := ho
  set r := ρ.toCMap.rowPrev F.A o with hr
  have hrA : r ∈ F.A := F.hA.rowPrev_mem ho'
  have hhr : ρ.toCMap.head r = ρ.toCMap.vert o := F.hA.head_rowPrev ho'
  constructor
  · intro harc
    obtain ⟨x, hx, hsrc, htgt, hz⟩ := (F.arc_iff _ _).1 harc
    have hsrc' : x.src = Sum.inl r := hsrc
    have hz' : w.1.2 = z - τ.ω r + ρ.toCMap.arcCls τ.ω x := hz
    clear hsrc hz
    rcases hx with ⟨v, rfl⟩ | ⟨e, rfl⟩
    · -- 行上的弧
      dsimp only at hsrc' htgt hz'
      left
      have h1 := (vIn_spec hsrc').2
      have h2 := vOut_spec htgt
      have hv : v = ρ.toCMap.vert o := h1.symm.trans hhr
      have hw : w.1.1 = o := F.hA.out_unique h2.1 ho' (h2.2.trans hv)
      apply Subtype.ext
      refine Prod.ext hw ?_
      rw [hz']
      simp only [arcCls, hsrc', nodeVolt, labVolt, add_zero]
      show z - τ.ω r + τ.ω r = z
      abel
    · right
      dsimp only at hsrc' htgt hz'
      have h1 := (vIn_spec hsrc').2
      have h2 := vOut_spec htgt
      refine ⟨e, h1.symm.trans hhr, ?_⟩
      refine Prod.ext (F.cfOut_eq_of h2.1 h2.2) ?_
      rw [hz']
      simp only [arcCls, hsrc', nodeVolt, labVolt]
      show z - τ.ω r + (τ.ω r + τ.ω e) = z + τ.ω e
      abel
  · rintro (rfl | ⟨e, he, hw⟩)
    · have hs : ρ.toCMap.vIn F.A (ρ.toCMap.vert o) = Sum.inl r := by
        rw [← hhr]; exact F.hA.vIn_head hrA
      refine (F.arc_iff _ _).2
        ⟨⟨ρ.toCMap.vIn F.A (ρ.toCMap.vert o), none, ρ.toCMap.vOut F.A (ρ.toCMap.vert o)⟩,
        Or.inl ⟨_, rfl⟩, hs, F.hA.vOut_vert ho', ?_⟩
      show z = z - τ.ω r + ρ.toCMap.arcCls τ.ω ⟨_, none, _⟩
      simp only [arcCls, hs, nodeVolt, labVolt, add_zero]
      show z = z - τ.ω r + τ.ω r
      abel
    · have hs : ρ.toCMap.vIn F.A (ρ.toCMap.vert e) = Sum.inl r := by
        rw [he, ← hhr]; exact F.hA.vIn_head hrA
      have hw1 : w.1.1 = F.cfOut (ρ.toCMap.head e) := congrArg Prod.fst hw
      have ht : ρ.toCMap.vOut F.A (ρ.toCMap.head e) = Sum.inl w.1.1 := by
        rw [hw1]
        have := F.hA.vOut_vert (F.cfOut_mem (ρ.toCMap.head e))
        rwa [F.vert_cfOut] at this
      refine (F.arc_iff _ _).2
        ⟨⟨ρ.toCMap.vIn F.A (ρ.toCMap.vert e), some e, ρ.toCMap.vOut F.A (ρ.toCMap.head e)⟩,
        Or.inr ⟨e, rfl⟩, hs, ht, ?_⟩
      have hw2 : w.1.2 = z + τ.ω e := congrArg Prod.snd hw
      show w.1.2 = z - τ.ω r + ρ.toCMap.arcCls τ.ω ⟨_, some e, _⟩
      rw [hw2]
      simp only [arcCls, hs, nodeVolt, labVolt]
      show z + τ.ω e = z - τ.ω r + (τ.ω r + τ.ω e)
      abel

/-- 相邻：`u` 处某个半边 `e` 的另一端。 -/
theorem cf_adj_iff (u w : F.setup.Gap) :
    (u ≠ w ∧ F.coverRowGraph.arc (F.coverRowGraph.prv u) w) ↔
      ∃ e : G.Dart, ρ.toCMap.vert e = ρ.toCMap.vert u.1.1 ∧
        w.1 = (F.cfOut (ρ.toCMap.head e), u.1.2 + τ.ω e) := by
  rw [F.cf_arc_prv_iff]
  constructor
  · rintro ⟨hne, rfl | h⟩
    · exact absurd rfl hne
    · exact h
  · rintro ⟨e, he, hw⟩
    refine ⟨fun h => ?_, Or.inr ⟨e, he, hw⟩⟩
    subst h
    have h1 : u.1.1 = F.cfOut (ρ.toCMap.head e) := congrArg Prod.fst hw
    have h2 : ρ.toCMap.vert u.1.1 = ρ.toCMap.head e := by rw [h1, F.vert_cfOut]
    exact cf_head_ne (ρ := ρ) e (h2.symm.trans he.symm)

/-! ## 普覆中的 `cstep` 可达 -/

lemma cf_cstep_shift (w : ℤ × ℤ) {p q : G.Dart × ℤ × ℤ} (h : FiveDisc.cstep τ p q) :
    FiveDisc.cstep τ (FiveDisc.cshift w p) (FiveDisc.cshift w q) := by
  rcases h with rfl | rfl
  · left; rfl
  · right
    simp only [FiveDisc.cshift, FiveDisc.cα]
    refine Prod.ext rfl ?_
    show p.2 + τ.ω p.1 + w = p.2 + w + τ.ω p.1
    abel

lemma cf_reach_shift (w : ℤ × ℤ) {p q : G.Dart × ℤ × ℤ}
    (h : Relation.ReflTransGen (FiveDisc.cstep τ) p q) :
    Relation.ReflTransGen (FiveDisc.cstep τ) (FiveDisc.cshift w p) (FiveDisc.cshift w q) := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hst ih => exact ih.tail (cf_cstep_shift w hst)

lemma cf_reach_σ {x y : G.Dart} (h : ρ.toCMap.σ.SameCycle x y) (z : ℤ × ℤ) :
    Relation.ReflTransGen (FiveDisc.cstep τ) (x, z) (y, z) := by
  obtain ⟨n, hn⟩ := h.exists_nat_pow_eq
  subst hn
  clear h
  induction n with
  | zero => exact Relation.ReflTransGen.refl
  | succ n ih =>
    refine ih.tail (Or.inl ?_)
    rw [pow_succ', Perm.mul_apply]

lemma cf_reach_cα (p : G.Dart × ℤ × ℤ) :
    Relation.ReflTransGen (FiveDisc.cstep τ) p (FiveDisc.cα τ p) :=
  Relation.ReflTransGen.single (Or.inr rfl)

/-- 一条弧给出普覆中的 `cstep` 可达。 -/
theorem cf_arc_cstep {g h : F.setup.Gap} (hgh : F.coverRowGraph.arc g h) :
    Relation.ReflTransGen (FiveDisc.cstep τ) g.1 h.1 := by
  obtain ⟨⟨d, z⟩, hd⟩ := g
  obtain ⟨⟨d', z'⟩, hd'⟩ := h
  obtain ⟨x, hx, hsrc, htgt, hz⟩ := hgh
  have hsrc' : x.src = Sum.inl d := hsrc
  have htgt' : x.tgt = Sum.inl d' := htgt
  have hz' : z' = z + ρ.toCMap.arcCls τ.ω x := hz
  clear hsrc htgt hz
  rcases hx with ⟨v, rfl⟩ | ⟨e, rfl⟩
  · dsimp only at hsrc' htgt' hz'
    have h1 := (vIn_spec hsrc').2
    have h2 := (vOut_spec htgt').2
    have hzz : z' = z + τ.ω d := by
      rw [hz']; simp only [arcCls, hsrc', nodeVolt, labVolt, add_zero]
    subst hzz
    refine (cf_reach_cα (d, z)).trans (cf_reach_σ ?_ _)
    exact (ρ.toCMap.vert_eq_iff _ _).1 (h1.trans h2.symm)
  · dsimp only at hsrc' htgt' hz'
    have h1 := (vIn_spec hsrc').2
    have h2 := (vOut_spec htgt').2
    have hzz : z' = z + τ.ω d + τ.ω e := by
      rw [hz']; simp only [arcCls, hsrc', nodeVolt, labVolt, add_assoc]
    subst hzz
    refine (cf_reach_cα (d, z)).trans ((cf_reach_σ ?_ (z + τ.ω d)).trans
      ((cf_reach_cα (e, z + τ.ω d)).trans (cf_reach_σ ?_ _)))
    · exact (ρ.toCMap.vert_eq_iff _ _).1 h1
    · exact (ρ.toCMap.vert_eq_iff _ _).1 h2.symm

theorem cf_reach_cstep {g h : F.setup.Gap}
    (hgh : Relation.ReflTransGen F.coverRowGraph.arc g h) :
    Relation.ReflTransGen (FiveDisc.cstep τ) g.1 h.1 := by
  induction hgh with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih => exact ih.trans (F.cf_arc_cstep hbc)

end GNW.CMap.TorusCoords.FiveData
