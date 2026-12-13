module

public import GNW.PlanarInsert
public import GNW.PlanarFaceDelete

@[expose] public section

/-!
# 在一个面里补上三点间的三角形

`H` 的同一个面（半边 `(a, b)` 所在的面）上有三个两两不同、两两不相邻的点 `x1, x2, x3`，
则可依次在面内加三条边 `x1x2`、`x1x3`、`x2x3`（用 GNW/PlanarInsert.lean 的 `insAdj`、`insRot`、
`insertEdge_jordan`、`insFaceA` 一组），得到顶点集不变、相邻关系多出这三条边的平面图。

另给出：加边后的平面图 `PGraph.dftIns`（`verts` 不变，`adj = insAdj a b`，`rot = insRot a b a' b'`），
以及加边后新半边 `(a, b)` 的面游走（`PGraph.dft_insSeq`）。
-/

open Classical

namespace GNW

namespace PGraph

variable {V : Type*}

/-! ## 加边后的平面图 -/

/-- 在面内加边 `ab`：`a` 处的角在 `a'` 之后，`b` 处的角在 `b'` 之后，两角同在一面。 -/
noncomputable def dftIns (P : PGraph V) (a b a' b' : V) (hab : a ≠ b) (hnadj : ¬ P.adj a b)
    (ha : P.adj a a') (hb : P.adj b b') (hface : P.DartOnFace a' a b' b) : PGraph V where
  verts := P.verts
  adj := P.insAdj a b
  adj_symm := fun h => insAdj_symm h
  adj_irrefl := insAdj_irrefl hab
  adj_mem := fun {u v} h => by
    rcases h with h | ⟨h1, -⟩ | ⟨h1, -⟩
    · exact P.adj_mem h
    · exact h1 ▸ P.adj_mem ha
    · exact h1 ▸ P.adj_mem hb
  rot := P.insRot a b a' b'
  rot_adj := fun h => insRot_adj hab ha hb h
  rot_inj := fun hu hw h => insRot_inj hab hnadj ha hb hu hw h
  rot_orbit := fun hu hw => insRot_orbit hab hnadj ha hb hu hw
  jordan := fun E hEs hEa hEv => insertEdge_jordan hab hnadj ha hb hface E hEs hEa hEv

section dftIns

variable (P : PGraph V) {a b a' b' : V} (hab : a ≠ b) (hnadj : ¬ P.adj a b)
    (ha : P.adj a a') (hb : P.adj b b') (hface : P.DartOnFace a' a b' b)
include hab hnadj ha hb hface

@[simp] lemma dftIns_verts : (P.dftIns a b a' b' hab hnadj ha hb hface).verts = P.verts := rfl
@[simp] lemma dftIns_adj : (P.dftIns a b a' b' hab hnadj ha hb hface).adj = P.insAdj a b := rfl
@[simp] lemma dftIns_rot :
    (P.dftIns a b a' b' hab hnadj ha hb hface).rot = P.insRot a b a' b' := rfl

/-- 加边后的平面图存在（只记顶点、相邻、旋转）。 -/
lemma dft_exists_ins : ∃ Q : PGraph V, Q.verts = P.verts ∧ Q.adj = P.insAdj a b ∧
    Q.rot = P.insRot a b a' b' :=
  ⟨P.dftIns a b a' b' hab hnadj ha hb hface, rfl, rfl, rfl⟩

end dftIns

/-- 加边后新半边 `(a, b)` 的面游走：第 `t` 步（`1 ≤ t ≤ m`）就是旧面从 `(b', b)` 走 `t` 步，
`m` 是第一次走到 `(a', a)` 的步数。只用到新图的旋转是 `insRot a b a' b'`。 -/
lemma dft_insSeq {P Q : PGraph V} {a b a' b' : V} (hQ : Q.rot = P.insRot a b a' b')
    (hab : a ≠ b) (hnadj : ¬ P.adj a b) (hb : P.adj b b') {m : ℕ}
    (hm : P.dartSeq b' b m = (a', a))
    (hmin : ∀ t, 0 < t → t < m → P.dartSeq b' b t ≠ (a', a)) :
    ∀ t, 1 ≤ t → t ≤ m → Q.dartSeq a b t = P.dartSeq b' b t := by
  have hab' : a ≠ b' := by rintro rfl; exact hnadj (P.adj_symm hb)
  intro t
  induction t with
  | zero => intro h; omega
  | succ t ih =>
    intro _ htm
    rcases Nat.eq_zero_or_pos t with h0 | hpos
    · subst h0
      show (b, Q.rot b a) = (b, P.rot b b')
      rw [hQ, insRot_b_a hab hab']
    · rw [Q.ins_dartSeq_succ, P.ins_dartSeq_succ, ih (by omega) (by omega), hQ,
        insSeg_rot hab hnadj hb hm hmin hpos (by omega)]

/-- 面上的点有进入它的面上半边。 -/
lemma dft_onFace_enter (H : PGraph V) {a b x : V} (hab : H.adj a b) (h : H.OnFace a b x) :
    ∃ w, H.adj w x ∧ H.DartOnFace a b w x := by
  obtain ⟨n, hn⟩ := h
  have key : ∃ k, (H.dartSeq a b k).2 = x := by
    rcases n with _ | n
    · obtain ⟨q, hq0, hq⟩ := H.ins_dartSeq_period hab
      obtain ⟨q', rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
      refine ⟨q', ?_⟩
      have : (H.dartSeq a b (q' + 1)).1 = a := by rw [hq]
      rw [← hn]; exact this
    · exact ⟨n, hn⟩
  obtain ⟨k, hk⟩ := key
  refine ⟨(H.dartSeq a b k).1, ?_, k, Prod.ext rfl hk⟩
  have := H.ins_dartSeq_adj hab k
  rw [hk] at this
  exact this

lemma dft_tri_iff {R : V → V → Prop} {x1 x2 x3 u v : V} (h12 : x1 ≠ x2) (h13 : x1 ≠ x3)
    (h23 : x2 ≠ x3) :
    (((R u v ∨ (u = x1 ∧ v = x2) ∨ (u = x2 ∧ v = x1)) ∨ (u = x3 ∧ v = x1) ∨ (u = x1 ∧ v = x3)) ∨
      (u = x2 ∧ v = x3) ∨ (u = x3 ∧ v = x2)) ↔
      (R u v ∨ (u ≠ v ∧ (u = x1 ∨ u = x2 ∨ u = x3) ∧ (v = x1 ∨ v = x2 ∨ v = x3))) := by
  constructor
  · rintro (((h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact Or.inl h
    all_goals
      right
      refine ⟨?_, by simp, by simp⟩
      first
        | exact h12 | exact h12.symm | exact h13 | exact h13.symm | exact h23 | exact h23.symm
  · rintro (h | ⟨hne, hu, hv⟩)
    · exact Or.inl (Or.inl (Or.inl h))
    · rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
        first | exact absurd rfl hne | simp

/-- 三个面上半边 `(w1,x1)`、`(w2,x2)`、`(w3,x3)` 沿面依次出现（从第一条走 `j`、`k` 步，
`0 < j < k < p`，`p` 是最小周期）时，依次加 `x1x2`、`x1x3`、`x2x3`。 -/
theorem dft_core (H : PGraph V) {w1 x1 w2 x2 w3 x3 : V} (hw1 : H.adj w1 x1) {p j k : ℕ}
    (hp : H.dartSeq w1 x1 p = (w1, x1))
    (hpmin : ∀ t, 0 < t → t < p → H.dartSeq w1 x1 t ≠ (w1, x1))
    (hj0 : 0 < j) (hjk : j < k) (hkp : k < p)
    (hj : H.dartSeq w1 x1 j = (w2, x2)) (hk : H.dartSeq w1 x1 k = (w3, x3))
    (h12 : x1 ≠ x2) (h13 : x1 ≠ x3) (h23 : x2 ≠ x3)
    (n12 : ¬ H.adj x1 x2) (n13 : ¬ H.adj x1 x3) (n23 : ¬ H.adj x2 x3) :
    ∃ H' : PGraph V, H'.verts = H.verts ∧ ∀ u v, H'.adj u v ↔
      (H.adj u v ∨ (u ≠ v ∧ (u = x1 ∨ u = x2 ∨ u = x3) ∧ (v = x1 ∨ v = x2 ∨ v = x3))) := by
  have hw2 : H.adj w2 x2 := by
    have := H.ins_dartSeq_adj hw1 j; rw [hj] at this; exact this
  have hw3 : H.adj w3 x3 := by
    have := H.ins_dartSeq_adj hw1 k; rw [hk] at this; exact this
  -- 第一次：加 `x1x2`（`x1` 处在 `w1` 之后，`x2` 处在 `w2` 之后）
  have hf1 : H.DartOnFace w1 x1 w2 x2 := ⟨j, hj⟩
  obtain ⟨H1, hv1, ha1, hr1⟩ :=
    H.dft_exists_ins h12 n12 (H.adj_symm hw1) (H.adj_symm hw2) hf1
  have hA1 : ∀ u v, H1.adj u v ↔ H.adj u v ∨ (u = x1 ∧ v = x2) ∨ (u = x2 ∧ v = x1) :=
    fun u v => Iff.of_eq (congrFun (congrFun ha1 u) v)
  have hm1 : H.dartSeq w2 x2 (p - j) = (w1, x1) := by
    have := H.ins_dartSeq_add w1 x1 j (p - j)
    rw [hj, Nat.add_sub_cancel' (by omega : j ≤ p), hp] at this
    exact this.symm
  have hmin1 : ∀ t, 0 < t → t < p - j → H.dartSeq w2 x2 t ≠ (w1, x1) := by
    intro t ht0 htp e
    apply hpmin (j + t) (by omega) (by omega)
    rw [H.ins_dartSeq_add, hj]; exact e
  have hseq1 := dft_insSeq hr1 h12 n12 (H.adj_symm hw2) hm1 hmin1
  have hd3 : H1.dartSeq x1 x2 (k - j) = (w3, x3) := by
    rw [hseq1 (k - j) (by omega) (by omega)]
    have := H.ins_dartSeq_add w1 x1 j (k - j)
    rw [hj, Nat.add_sub_cancel' hjk.le, hk] at this
    exact this.symm
  have hd1 : H1.dartSeq x1 x2 (p - j) = (w1, x1) := by
    rw [hseq1 (p - j) (by omega) le_rfl, hm1]
  have hf2 : H1.DartOnFace w3 x3 w1 x1 := by
    refine ⟨p - k, ?_⟩
    have := H1.ins_dartSeq_add x1 x2 (k - j) (p - k)
    rw [hd3, show k - j + (p - k) = p - j by omega, hd1] at this
    exact this.symm
  -- 第二次：加 `x3x1`（`x3` 处在 `w3` 之后，`x1` 处在 `w1` 之后）
  have n31 : ¬ H1.adj x3 x1 := by
    rw [hA1]
    rintro (h | ⟨h, -⟩ | ⟨h, -⟩)
    · exact n13 (H.adj_symm h)
    · exact h13 h.symm
    · exact h23 h.symm
  have hx1w1 : H1.adj x1 w1 := (hA1 _ _).2 (Or.inl (H.adj_symm hw1))
  have hx3w3 : H1.adj x3 w3 := (hA1 _ _).2 (Or.inl (H.adj_symm hw3))
  obtain ⟨H2, hv2, ha2, hr2⟩ := H1.dft_exists_ins (Ne.symm h13) n31 hx3w3 hx1w1 hf2
  have hA2 : ∀ u v, H2.adj u v ↔ H1.adj u v ∨ (u = x3 ∧ v = x1) ∨ (u = x1 ∧ v = x3) :=
    fun u v => Iff.of_eq (congrFun (congrFun ha2 u) v)
  have hstep : H1.dartSeq w1 x1 1 = (x1, x2) := by
    show (x1, H1.rot x1 w1) = (x1, x2)
    rw [hr1, insRot_a_a']
  have hex2 : ∃ m, 0 < m ∧ H1.dartSeq w1 x1 m = (w3, x3) := by
    refine ⟨1 + (k - j), by omega, ?_⟩
    rw [H1.ins_dartSeq_add, hstep]; exact hd3
  obtain ⟨m2, ⟨hm20, hm2⟩, hmin2⟩ : ∃ m, (0 < m ∧ H1.dartSeq w1 x1 m = (w3, x3)) ∧
      ∀ t, 0 < t → t < m → H1.dartSeq w1 x1 t ≠ (w3, x3) :=
    ⟨Nat.find hex2, Nat.find_spec hex2, fun t ht0 htm e => Nat.find_min hex2 htm ⟨ht0, e⟩⟩
  have hseq2 := dft_insSeq hr2 (Ne.symm h13) n31 hx1w1 hm2 hmin2
  have hf3 : H2.DartOnFace x1 x2 w3 x3 := by
    refine ⟨m2 - 1, ?_⟩
    have := H2.ins_dartSeq_add x3 x1 1 (m2 - 1)
    rw [hseq2 1 le_rfl (by omega), hstep, show 1 + (m2 - 1) = m2 by omega,
      hseq2 m2 (by omega) le_rfl, hm2] at this
    exact this.symm
  -- 第三次：加 `x2x3`（`x2` 处在 `x1` 之后，`x3` 处在 `w3` 之后）
  have n23' : ¬ H2.adj x2 x3 := by
    rw [hA2, hA1]
    rintro ((h | ⟨h, -⟩ | ⟨-, h⟩) | ⟨h, -⟩ | ⟨h, -⟩)
    · exact n23 h
    · exact h12 h.symm
    · exact h13 h.symm
    · exact h23 h
    · exact h12 h.symm
  have hx2x1 : H2.adj x2 x1 := (hA2 _ _).2 (Or.inl ((hA1 _ _).2 (Or.inr (Or.inr ⟨rfl, rfl⟩))))
  have hx3w3' : H2.adj x3 w3 := (hA2 _ _).2 (Or.inl hx3w3)
  obtain ⟨H3, hv3, ha3, -⟩ := H2.dft_exists_ins h23 n23' hx2x1 hx3w3' hf3
  refine ⟨H3, hv3.trans (hv2.trans hv1), fun u v => ?_⟩
  refine (Iff.of_eq (congrFun (congrFun ha3 u) v)).trans ?_
  show H2.adj u v ∨ (u = x2 ∧ v = x3) ∨ (u = x3 ∧ v = x2) ↔ _
  rw [hA2, hA1]
  exact dft_tri_iff h12 h13 h23

/-- 面内补三角形。 -/
theorem exists_addTriangle (H : PGraph V) {a b x1 x2 x3 : V} (hab : H.adj a b)
    (h1 : H.OnFace a b x1) (h2 : H.OnFace a b x2) (h3 : H.OnFace a b x3)
    (h12 : x1 ≠ x2) (h13 : x1 ≠ x3) (h23 : x2 ≠ x3)
    (n12 : ¬ H.adj x1 x2) (n13 : ¬ H.adj x1 x3) (n23 : ¬ H.adj x2 x3) :
    ∃ H' : PGraph V, H'.verts = H.verts ∧ ∀ u v, H'.adj u v ↔
      (H.adj u v ∨ (u ≠ v ∧ (u = x1 ∨ u = x2 ∨ u = x3) ∧ (v = x1 ∨ v = x2 ∨ v = x3))) := by
  obtain ⟨w1, hw1, f1⟩ := dft_onFace_enter H hab h1
  obtain ⟨w2, -, f2⟩ := dft_onFace_enter H hab h2
  obtain ⟨w3, -, f3⟩ := dft_onFace_enter H hab h3
  obtain ⟨j0, hj0⟩ := H.ins_dartOnFace_trans (H.ins_dartOnFace_symm hab f1) f2
  obtain ⟨k0, hk0⟩ := H.ins_dartOnFace_trans (H.ins_dartOnFace_symm hab f1) f3
  have hex := H.ins_dartSeq_period hw1
  obtain ⟨p, ⟨hp0, hp⟩, hpmin⟩ : ∃ p, (0 < p ∧ H.dartSeq w1 x1 p = (w1, x1)) ∧
      ∀ t, 0 < t → t < p → H.dartSeq w1 x1 t ≠ (w1, x1) :=
    ⟨Nat.find hex, Nat.find_spec hex, fun t ht0 htp e => Nat.find_min hex htp ⟨ht0, e⟩⟩
  have hj : H.dartSeq w1 x1 (j0 % p) = (w2, x2) := (H.ins_dartSeq_mod hp j0).symm.trans hj0
  have hk : H.dartSeq w1 x1 (k0 % p) = (w3, x3) := (H.ins_dartSeq_mod hp k0).symm.trans hk0
  have hjp : j0 % p < p := Nat.mod_lt _ hp0
  have hkp : k0 % p < p := Nat.mod_lt _ hp0
  have hjne : j0 % p ≠ 0 := by
    intro e
    rw [e] at hj
    exact h12 (Prod.mk.inj (show (w1, x1) = (w2, x2) from hj)).2
  have hkne : k0 % p ≠ 0 := by
    intro e
    rw [e] at hk
    exact h13 (Prod.mk.inj (show (w1, x1) = (w3, x3) from hk)).2
  have hjk : j0 % p ≠ k0 % p := by
    intro e
    rw [e, hk] at hj
    exact h23 (Prod.mk.inj hj).2.symm
  rcases lt_or_gt_of_ne hjk with hlt | hlt
  · exact dft_core H hw1 hp hpmin (Nat.pos_of_ne_zero hjne) hlt hkp hj hk h12 h13 h23 n12 n13 n23
  · obtain ⟨H', hv, hadj⟩ := dft_core H hw1 hp hpmin (Nat.pos_of_ne_zero hkne) hlt hjp hk hj
      h13 h12 h23.symm n13 n12 (fun h => n23 (H.adj_symm h))
    exact ⟨H', hv, fun u v => (hadj u v).trans (by tauto)⟩

end PGraph

end GNW
