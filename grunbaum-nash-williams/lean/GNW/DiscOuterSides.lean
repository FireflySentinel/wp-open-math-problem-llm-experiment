module

public import GNW.DiscOuterRot
public import GNW.DiscOuterList

@[expose] public section

/-!
# 外边界路的辅助引理（三）：路加 `ω` 所成圈的两侧

`Q` 是从 `a` 到 `b` 的简单路，不过 `ω`，`ω` 与 `a`、`b` 相邻。`ω` 加 `Q` 成圈。
`IsSide G ω a b Q s`：`s` 是这个圈的侧函数，`s` 为真的一侧远离半边 `(a, ω)` 所在的面
（由 `PGraph.cycle_sides` 取圈 `ω :: Q.reverse` 得到）。

`inSet G ω Q s`：圈朝 `(a, ω)` 所在面一侧的严格内部点（`s` 为假、不在圈上）。
-/

open Classical

namespace GNW

namespace OuterP

variable {V : Type*} (G : PGraph V) (ω a b : V)

/-- 每个不是 `ω` 的点都在避开 `ω` 的图中连到 `ω` 的某个邻点。 -/
def Free : Prop :=
  ∀ x ∈ G.verts, x ≠ ω → ∃ w, G.adj ω w ∧ G.ReachIn {z | z ∈ G.verts ∧ z ≠ ω} w x

/-- 圈 `ω + Q` 的侧函数（`s` 为真：远离半边 `(a, ω)` 所在面的一侧）。 -/
structure IsSide (Q : List V) (s : V → Prop) : Prop where
  adj_iff : ∀ u w, G.adj u w → u ∉ Q → u ≠ ω → w ∉ Q → w ≠ ω → (s u ↔ s w)
  arc : ∀ p v n, Tri Q ω p v n → ∀ w, G.adj v w → w ∉ Q → w ≠ ω →
    (G.InArc v p n w → s w) ∧ (G.InArc v n p w → ¬ s w)
  at_ω : ∀ w, G.adj ω w → w ∉ Q → (G.InArc ω b a w → s w) ∧ (G.InArc ω a b w → ¬ s w)
  face : ∀ x, G.OnFace a ω x → x ∉ Q → x ≠ ω → ¬ s x

section idx

/-- 圈的第 `k` 项就是按模圈长取的 `getD`。 -/
private lemma cycAt_eq_getD (C : List V) (h : C ≠ []) (k : ℕ) (d : V) :
    PGraph.cycAt C h k = C.getD (k % C.length) d := by
  unfold PGraph.cycAt
  rw [List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (Nat.mod_lt _ (List.length_pos_of_ne_nil h)), Option.getD_some]
  rfl

private lemma rev_getD (Q : List V) (ω : V) {i : ℕ} (hi : i < Q.length) :
    (ω :: Q.reverse).getD (i + 1) ω = Q.getD (Q.length - 1 - i) ω := by
  rw [List.getD_cons_succ, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_reverse hi]

/-- 圈 `ω :: Q.reverse` 中下标模 `Q.length + 1` 为 `Q.length - j` 的项是 `Q` 的第 `j` 点。 -/
private lemma cyc_Q (Q : List V) (ω : V) (h : ω :: Q.reverse ≠ []) {k j : ℕ} (hj : j < Q.length)
    (hk : k % (Q.length + 1) = Q.length - j) : PGraph.cycAt (ω :: Q.reverse) h k = Q.getD j ω := by
  rw [cycAt_eq_getD _ h k ω, List.length_cons, List.length_reverse, hk]
  obtain ⟨i, hi⟩ : ∃ i, Q.length - j = i + 1 := ⟨Q.length - j - 1, by omega⟩
  rw [hi, rev_getD Q ω (by omega)]
  congr 1
  omega

/-- 圈 `ω :: Q.reverse` 中下标模 `Q.length + 1` 为 `0` 的项是 `ω`。 -/
private lemma cyc_ω (Q : List V) (ω : V) (h : ω :: Q.reverse ≠ []) {k : ℕ}
    (hk : k % (Q.length + 1) = 0) : PGraph.cycAt (ω :: Q.reverse) h k = ω := by
  rw [cycAt_eq_getD _ h k ω, List.length_cons, List.length_reverse, hk, List.getD_cons_zero]

end idx

/-- 侧函数存在（`PGraph.cycle_sides` 用于圈 `ω :: Q.reverse`）。 -/
theorem exists_isSide {Q : List V} (hQ : G.IsPathFT Q a b) (hQω : ω ∉ Q) (hωa : G.adj ω a)
    (hωb : G.adj ω b) (hab : a ≠ b) : ∃ s, IsSide G ω a b Q s := by
  have hL : 2 ≤ Q.length := hQ.two_le_length hab
  have hlen : (ω :: Q.reverse).length = Q.length + 1 := by simp
  have hωr : ω ∉ Q.reverse := by rwa [List.mem_reverse]
  have hP : G.IsPathFT (ω :: Q.reverse) ω a := hQ.reverse.cons hωb hωr
  have hC : G.IsCycle (ω :: Q.reverse) :=
    ⟨hP.1, by rw [hlen]; omega, ω, a, hP.2.1, hP.2.2, G.adj_symm hωa⟩
  obtain ⟨side, h1, h2, -, h4⟩ := G.cycle_sides hC
  have notC : ∀ u, u ∉ Q → u ≠ ω → u ∉ ω :: Q.reverse := by
    intro u hu hu' hmem
    rcases List.mem_cons.1 hmem with h | h
    · exact hu' h
    · exact hu (List.mem_reverse.1 h)
  have hb1 : Q.getD (Q.length - 1) ω = b := getD_last_of_pathFT G hQ
  have ha0 : Q.getD 0 ω = a := getD_zero_of_pathFT G hQ
  refine ⟨side, ⟨?_, ?_, ?_, ?_⟩⟩
  · intro u w huw hu hu' hw hw'
    exact h1 u w huw (notC u hu hu') (notC w hw hw')
  · rintro p v n ⟨j, hj, hp, hv, hn⟩ w hvw hwQ hwω
    have ek : PGraph.cycAt (ω :: Q.reverse) hC.1.1 (Q.length - j) = v := by
      rw [cyc_Q Q ω hC.1.1 hj (Nat.mod_eq_of_lt (by omega)), hv]
    have ek1 : PGraph.cycAt (ω :: Q.reverse) hC.1.1 (Q.length - j + 1) = p := by
      rcases j with _ | j
      · rw [cyc_ω Q ω hC.1.1 (by rw [Nat.sub_zero]; exact Nat.mod_self _), ← hp,
          List.getD_cons_zero]
      · rw [cyc_Q Q ω hC.1.1 (j := j) (by omega) ((Nat.mod_eq_of_lt (by omega)).trans (by omega)),
          ← hp, List.getD_cons_succ]
    have ek2 : PGraph.cycAt (ω :: Q.reverse) hC.1.1
        (Q.length - j + (ω :: Q.reverse).length - 1) = n := by
      by_cases hjL : j + 1 = Q.length
      · rw [cyc_ω Q ω hC.1.1 (by
            rw [hlen, show Q.length - j + (Q.length + 1) - 1 = Q.length + 1 by omega]
            exact Nat.mod_self _), ← hn, hjL, List.getD_eq_getElem?_getD,
          List.getElem?_eq_none (le_refl _), Option.getD_none]
      · rw [cyc_Q Q ω hC.1.1 (j := j + 1) (by omega) (by
            rw [hlen, show Q.length - j + (Q.length + 1) - 1 = (Q.length - (j + 1)) + (Q.length + 1) by
                omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]), hn]
    have := h2 (Q.length - j) w (by rw [ek]; exact hvw) (notC w hwQ hwω)
    rw [ek, ek1, ek2] at this
    exact this
  · intro w hw hwQ
    have hwC : w ∉ ω :: Q.reverse := notC w hwQ (G.adj_ne hw).symm
    have e0 : PGraph.cycAt (ω :: Q.reverse) hC.1.1 0 = ω := cyc_ω Q ω hC.1.1 (Nat.zero_mod _)
    have e1 : PGraph.cycAt (ω :: Q.reverse) hC.1.1 (0 + 1) = b := by
      rw [cyc_Q Q ω hC.1.1 (j := Q.length - 1) (by omega)
        ((Nat.mod_eq_of_lt (by omega)).trans (by omega)), hb1]
    have e2 : PGraph.cycAt (ω :: Q.reverse) hC.1.1 (0 + (ω :: Q.reverse).length - 1) = a := by
      rw [cyc_Q Q ω hC.1.1 (j := 0) (by omega)
        (by rw [hlen]; exact (Nat.mod_eq_of_lt (by omega)).trans (by omega)), ha0]
    have := h2 0 w (by rw [e0]; exact hw) hwC
    rw [e0, e1, e2] at this
    exact this
  · intro x hx hxQ hxω
    have eL : PGraph.cycAt (ω :: Q.reverse) hC.1.1 Q.length = a := by
      rw [cyc_Q Q ω hC.1.1 (j := 0) (by omega) ((Nat.mod_eq_of_lt (by omega)).trans (by omega)),
        ha0]
    have eL1 : PGraph.cycAt (ω :: Q.reverse) hC.1.1 (Q.length + 1) = ω :=
      cyc_ω Q ω hC.1.1 (Nat.mod_self _)
    exact h4 Q.length x (by rw [eL, eL1]; exact hx) (notC x hxQ hxω)

/-- 取定的侧函数。 -/
noncomputable def sideOf (Q : List V) : V → Prop :=
  if h : ∃ s, IsSide G ω a b Q s then Classical.choose h else fun _ => True

lemma sideOf_spec {Q : List V} (h : ∃ s, IsSide G ω a b Q s) :
    IsSide G ω a b Q (sideOf G ω a b Q) := by
  unfold sideOf
  rw [dif_pos h]
  exact Classical.choose_spec h

/-- 圈朝半边 `(a, ω)` 所在面一侧的严格内部点。 -/
noncomputable def inSet (Q : List V) (s : V → Prop) : Finset V :=
  G.verts.filter fun x => x ≠ ω ∧ x ∉ Q ∧ ¬ s x

lemma mem_inSet {Q : List V} {s : V → Prop} {x : V} :
    x ∈ inSet G ω Q s ↔ x ∈ G.verts ∧ x ≠ ω ∧ x ∉ Q ∧ ¬ s x := by
  unfold inSet
  rw [Finset.mem_filter]

section derived

variable {G ω a b} {Q : List V} {s : V → Prop}

/-- `ω` 的不在 `Q` 上的邻点在 `s` 一侧（`a`、`b` 在 `ω` 处相继）。 -/
lemma IsSide.omega_nbr (hs : IsSide G ω a b Q s) (hωa : G.adj ω a) (hωb : G.adj ω b)
    (hab : a ≠ b) (hrot : G.rot ω a = b) (ha : a ∈ Q) (hb : b ∈ Q) {w : V} (hw : G.adj ω w)
    (hwQ : w ∉ Q) : s w := by
  have hwa : w ≠ a := fun h => hwQ (by rw [h]; exact ha)
  have hwb : w ≠ b := fun h => hwQ (by rw [h]; exact hb)
  rcases inArc_dich hωb hωa hw (Ne.symm hab) hwb hwa with h | h
  · exact (hs.at_ω w hw hwQ).1 h
  · exact absurd h (not_inArc_of_rot_eq hrot)

/-- 不在 `s` 一侧的邻点在朝面的那段弧中。 -/
lemma IsSide.inArc_of_not (hs : IsSide G ω a b Q s) (hQ : G.IsPathFT Q a b) (hQω : ω ∉ Q)
    (hωa : G.adj ω a) (hωb : G.adj ω b) (hab : a ≠ b) {p v n w : V} (ht : Tri Q ω p v n)
    (hw : G.adj v w) (hwQ : w ∉ Q) (hwω : w ≠ ω) (hns : ¬ s w) : G.InArc v n p w := by
  obtain ⟨hvp, hvn, hpn, -, hp, hn⟩ := tri_props G hQ hQω hωa hωb hab ht
  have hwp : w ≠ p := by
    rintro rfl
    rcases hp with h | h
    · exact hwω h
    · exact hwQ h
  have hwn : w ≠ n := by
    rintro rfl
    rcases hn with h | h
    · exact hwω h
    · exact hwQ h
  rcases inArc_dich hvn hvp hw (Ne.symm hpn) hwn hwp with h | h
  · exact h
  · exact absurd ((hs.arc p v n ht w hw hwQ hwω).1 h) hns

/-- 避开圈的可达保持侧。 -/
lemma IsSide.iff_of_reachIn (hs : IsSide G ω a b Q s) {A : Set V} (hA : ∀ z ∈ A, z ∉ Q ∧ z ≠ ω)
    {x y : V} (h : G.ReachIn A x y) : s x ↔ s y :=
  _root_.GNW.OuterP.iff_of_reachIn G s
    (fun u w huw hu hw => hs.adj_iff u w huw (hA u hu).1 (hA u hu).2 (hA w hw).1 (hA w hw).2) h

end derived

end OuterP

end GNW
