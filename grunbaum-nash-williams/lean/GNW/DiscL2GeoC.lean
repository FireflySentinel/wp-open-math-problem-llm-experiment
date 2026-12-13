module

public import GNW.DiscL2Core

@[expose] public section

/-!
# 引理 2 的平面工具（三）：`i = 2` 时首末两组分开

PROOF.md 2.4「加回外路」：`i = 2` 时最末组（单锚点 `r`）的区间不可能严格跨过保留点 `k0 ≤ iz`；
`k = 2` 时首末两组不同。理由：若最末组从 `iz` 之前一直伸到最后一条接边（`≥ it0 > iz`），则 `A_2` 的前缀
（到 `z`）与 `A_1` 的前缀（到第一次进入 `Q` 的点 `t_0`）都要经过 `r`，与两条辅助路不交矛盾。

第 0 层：端点 `b_1 = t 0`、`a_1 = t 1`、`a_2 = t 2`、`b_2 = t 3`；`A 1` 从 `t 0` 到 `t 3`，`A 2` 从 `t 1` 到 `z`（紧）。

证明：取组内经过 `r` 的路 `γ`（两端是组内两条接边的旧端），与 `Q` 的两段及 `ω` 围成圈
`ω, t 3, …, qi kL, γ, qi k1, …, t 2`。`t 0, t 1` 在圈的一侧，`Q` 上两接点之间的点（第 `m` 段的面上）
在另一侧；两条辅助路的前缀要过去只能碰 `γ`，碰到组内的点就经过锚点 `r`（`gc_thru`）。
接点与组的端点重合时按旋转次序（`aIdx`）判断所在一侧。`it0 > iz` 用圈 `ω, t 3, …, z, A_2 的倒序` 得到。
-/

open Classical

namespace GNW

namespace PDisc

variable {V : Type*}

/-! ## 通用工具 -/

/-- 在第一次满足 `p` 的位置切开。 -/
lemma gc_first_split (p : V → Prop) : ∀ (l : List V), (∃ x ∈ l, p x) →
    ∃ l1 a l2, l = l1 ++ a :: l2 ∧ p a ∧ ∀ x ∈ l1, ¬ p x
  | [], h => by simp at h
  | b :: t, h => by
    by_cases hb : p b
    · exact ⟨[], b, t, rfl, hb, by simp⟩
    · obtain ⟨x, hx, hpx⟩ := h
      rcases List.mem_cons.1 hx with rfl | hx
      · exact absurd hpx hb
      · obtain ⟨l1, a, l2, rfl, ha, h1⟩ := gc_first_split p t ⟨x, hx, hpx⟩
        refine ⟨b :: l1, a, l2, rfl, ha, ?_⟩
        intro y hy
        rcases List.mem_cons.1 hy with rfl | hy
        · exact hb
        · exact h1 y hy

/-- 沿一条链，不碰 `C` 时两侧不变。 -/
lemma gc_chain_side (G : PGraph V) (Cm : V → Prop) (side : V → Prop)
    (h1 : ∀ u v, G.adj u v → ¬ Cm u → ¬ Cm v → (side u ↔ side v)) :
    ∀ (l : List V) (x y : V), (x :: l).IsChain G.adj → (x :: l).getLast? = some y →
      (∀ z ∈ x :: l, ¬ Cm z) → (side x ↔ side y)
  | [], x, y, _, hy, _ => by
    simp only [List.getLast?_singleton, Option.some.injEq] at hy; subst hy; rfl
  | b :: t, x, y, hc, hy, hC => by
    rw [List.isChain_cons_cons] at hc
    rw [List.getLast?_cons_cons] at hy
    have := gc_chain_side G Cm side h1 t b y hc.2 hy (fun z hz => hC z (List.mem_cons_of_mem _ hz))
    exact (h1 x b hc.1 (hC x (by simp)) (hC b (by simp))).trans this

/-- 路的两端两侧不同时，路碰到 `C`。 -/
lemma gc_path_hit (G : PGraph V) (Cm : V → Prop) (side : V → Prop)
    (h1 : ∀ u v, G.adj u v → ¬ Cm u → ¬ Cm v → (side u ↔ side v)) {l : List V} {x y : V}
    (hl : G.IsPathFT l x y) (hx : side x) (hy : ¬ side y) : ∃ z ∈ l, Cm z := by
  by_contra hno
  push_neg at hno
  obtain ⟨t, rfl⟩ := List.head?_eq_some_iff.1 hl.2.1
  exact hy ((gc_chain_side G Cm side h1 t x y hl.1.isChain hl.2.2 hno).1 hx)

/-! ## `Q` 的基本事实 -/

section Qfacts

variable {m : ℕ} (E : ExtData V m)

lemma gc_qi {k : ℕ} (hk : k < E.Q.length) : E.qi k = E.Q[k] :=
  List.getD_eq_getElem E.Q E.D.ω hk

lemma gc_qi_mem {k : ℕ} (hk : k < E.Q.length) : E.qi k ∈ E.Q := by
  rw [gc_qi E hk]; exact List.getElem_mem hk

lemma gc_qi_inj {j k : ℕ} (hj : j < E.Q.length) (hk : k < E.Q.length) (h : E.qi j = E.qi k) :
    j = k := by
  rw [gc_qi E hj, gc_qi E hk] at h
  exact (E.hQ.1.2.2.1.getElem_inj_iff).1 h

lemma gc_mem_Q {x : V} (hx : x ∈ E.Q) : ∃ k < E.Q.length, E.qi k = x := by
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 hx
  exact ⟨k, hk, gc_qi E hk⟩

lemma gc_qi_ne_ω {k : ℕ} (hk : k < E.Q.length) : E.qi k ≠ E.D.ω :=
  fun h => E.hQω (h ▸ gc_qi_mem E hk)

lemma gc_Q_split {k : ℕ} (hk : k < E.Q.length) :
    E.Q = E.Q.take k ++ E.qi k :: E.Q.drop (k + 1) := by
  rw [gc_qi E hk, ← List.drop_eq_getElem_cons hk, List.take_append_drop]

lemma gc_pre {k : ℕ} (hk : k < E.Q.length) :
    E.D.Γ.IsPathFT (E.Q.take k ++ [E.qi k]) (E.D.t ⟨m, by omega⟩) (E.qi k) := by
  have h := E.hQ
  rw [gc_Q_split E hk] at h
  exact h.split.1

lemma gc_suf {k : ℕ} (hk : k < E.Q.length) :
    E.D.Γ.IsPathFT (E.qi k :: E.Q.drop (k + 1)) (E.qi k) (E.D.t ⟨m + 1, by omega⟩) := by
  have h := E.hQ
  rw [gc_Q_split E hk] at h
  exact h.split.2

lemma gc_mem_pre {k : ℕ} (hk : k < E.Q.length) {x : V} (hx : x ∈ E.Q.take k ++ [E.qi k]) :
    ∃ j, j ≤ k ∧ j < E.Q.length ∧ E.qi j = x := by
  rcases List.mem_append.1 hx with hx | hx
  · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hx
    rw [List.length_take] at hj
    refine ⟨j, by omega, by omega, ?_⟩
    rw [gc_qi E (by omega), List.getElem_take]
  · exact ⟨k, le_rfl, hk, (List.mem_singleton.1 hx).symm⟩

lemma gc_mem_suf {k : ℕ} (hk : k < E.Q.length) {x : V} (hx : x ∈ E.qi k :: E.Q.drop (k + 1)) :
    ∃ j, k ≤ j ∧ j < E.Q.length ∧ E.qi j = x := by
  rcases List.mem_cons.1 hx with rfl | hx
  · exact ⟨k, le_rfl, hk, rfl⟩
  · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hx
    rw [List.length_drop] at hj
    refine ⟨k + 1 + j, by omega, by omega, ?_⟩
    rw [gc_qi E (by omega), List.getElem_drop]

lemma gc_Lset_not_Q {x : V} (hx : x ∈ E.Lset) : x ∉ E.Q := (Finset.mem_filter.1 hx).2.2.1

lemma gc_Lset_ne_ω {x : V} (hx : x ∈ E.Lset) : x ≠ E.D.ω := (Finset.mem_filter.1 hx).2.1

lemma gc_Lset_verts {x : V} (hx : x ∈ E.Lset) : x ∈ E.D.Γ.verts := (Finset.mem_filter.1 hx).1

lemma gc_rot_ω_tm : E.D.Γ.rot E.D.ω (E.D.t ⟨m, by omega⟩) = E.D.t ⟨m + 1, by omega⟩ := by
  have hn : 0 < m + 2 := by omega
  rw [← E.D.tN_of_lt hn (j := m) (by omega), E.D.rot_tN hn, E.D.tN_of_lt hn (by omega)]

/-- 从 `t (m+1)` 起绕 `ω` 转 `j + 1` 步是 `t j`。 -/
lemma gc_rot_iter_last {j : ℕ} (hj : j < m + 1) :
    (E.D.Γ.rot E.D.ω)^[j + 1] (E.D.t ⟨m + 1, by omega⟩) = E.D.t ⟨j, by omega⟩ := by
  have hn : 0 < m + 2 := by omega
  rw [← E.D.tN_of_lt hn (j := m + 1) (by omega), E.D.rot_iterate_tN hn,
    E.D.tN_eq_of_mod hn (j := j) (by rw [show m + 1 + (j + 1) = j + (m + 2) by omega,
      Nat.add_mod_right]), E.D.tN_of_lt hn]

/-- `Q` 的点在第 `m` 段的面上（以半边 `(ω, t (m+1))` 为基）。 -/
lemma gc_onFace_qi {k : ℕ} (hk : k < E.Q.length) :
    E.D.Γ.OnFace E.D.ω (E.D.t ⟨m + 1, by omega⟩) (E.qi k) := by
  refine ⟨E.Q.length - 1 - k + 1, ?_⟩
  have h := E.facial.1 (E.Q.length - 1 - k) (by omega)
  rw [List.getD_reverse (l := E.Q) (E.Q.length - 1 - k) (by omega),
    show E.Q.length - 1 - (E.Q.length - 1 - k) = k by omega] at h
  have hs := E.D.Γ.dartSeq_shift (E.D.t ⟨m, by omega⟩) E.D.ω 1 (E.Q.length - 1 - k + 1)
  have h1 : E.D.Γ.dartSeq (E.D.t ⟨m, by omega⟩) E.D.ω 1 = (E.D.ω, E.D.t ⟨m + 1, by omega⟩) := by
    show (E.D.ω, E.D.Γ.rot E.D.ω (E.D.t ⟨m, by omega⟩)) = _
    rw [gc_rot_ω_tm]
  rw [h1] at hs
  unfold PGraph.faceSeq
  rw [← hs, show 1 + (E.Q.length - 1 - k + 1) = E.Q.length - 1 - k + 2 by omega]
  exact h

/-- `Q` 上第 `k` 点的后一点（最后一点时为 `ω`）。 -/
def gcNxt (k : ℕ) : V := if k + 1 < E.Q.length then E.qi (k + 1) else E.D.ω

lemma gc_faceSeq_qi {j : ℕ} (hj : j < E.Q.length) :
    E.D.Γ.faceSeq (E.D.t ⟨m, by omega⟩) E.D.ω (E.Q.length + 1 - j) = E.qi j := by
  have h := E.facial.1 (E.Q.length - 1 - j) (by omega)
  rw [show E.Q.length - 1 - j + 2 = E.Q.length + 1 - j by omega,
    List.getD_reverse (l := E.Q) (E.Q.length - 1 - j) (by omega),
    show E.Q.length - 1 - (E.Q.length - 1 - j) = j by omega] at h
  exact h

/-- 第 `m` 段的面沿 `Q` 倒走：在 `qi k` 处 `nxt k` 之后紧接着 `prev k`。 -/
lemma gc_rot_nxt {k : ℕ} (hk : k < E.Q.length) : E.D.Γ.rot (E.qi k) (gcNxt E k) = E.prev k := by
  have key : E.D.Γ.rot (E.D.Γ.faceSeq (E.D.t ⟨m, by omega⟩) E.D.ω (E.Q.length - k + 1))
      (E.D.Γ.faceSeq (E.D.t ⟨m, by omega⟩) E.D.ω (E.Q.length - k)) =
      E.D.Γ.faceSeq (E.D.t ⟨m, by omega⟩) E.D.ω (E.Q.length - k + 2) := rfl
  have h1 : E.D.Γ.faceSeq (E.D.t ⟨m, by omega⟩) E.D.ω (E.Q.length - k + 1) = E.qi k := by
    rw [show E.Q.length - k + 1 = E.Q.length + 1 - k by omega]; exact gc_faceSeq_qi E hk
  have h2 : E.D.Γ.faceSeq (E.D.t ⟨m, by omega⟩) E.D.ω (E.Q.length - k) = gcNxt E k := by
    unfold gcNxt
    split_ifs with h
    · rw [show E.Q.length - k = E.Q.length + 1 - (k + 1) by omega]; exact gc_faceSeq_qi E h
    · rw [show E.Q.length - k = 1 by omega]; rfl
  have h3 : E.D.Γ.faceSeq (E.D.t ⟨m, by omega⟩) E.D.ω (E.Q.length - k + 2) = E.prev k := by
    unfold ExtData.prev
    split_ifs with h
    · subst h
      rw [Nat.sub_zero]
      show (E.D.Γ.dartSeq (E.D.t ⟨m, by omega⟩) E.D.ω (E.Q.length + 1)).2 = E.D.ω
      rw [E.facial.2]
    · rw [show E.Q.length - k + 2 = E.Q.length + 1 - (k - 1) by omega]
      exact gc_faceSeq_qi E (by omega)
  rw [h1, h2, h3] at key
  exact key

lemma gc_qi_zero : E.qi 0 = E.D.t ⟨m, by omega⟩ := by
  have h := E.hQ.2.1
  rw [List.head?_eq_getElem?] at h
  unfold ExtData.qi
  rw [List.getD_eq_getElem?_getD, h]
  rfl

lemma gc_adj_prev {k : ℕ} (hk : k < E.Q.length) : E.D.Γ.adj (E.qi k) (E.prev k) := by
  unfold ExtData.prev
  split_ifs with h
  · subst h; rw [gc_qi_zero]; exact E.D.Γ.adj_symm (E.D.t_adj _)
  · have hc := List.isChain_iff_getElem.mp E.hQ.1.2.1 (k - 1) (by omega)
    rw [← gc_qi E (by omega), ← gc_qi E (by omega), show k - 1 + 1 = k by omega] at hc
    exact E.D.Γ.adj_symm hc

lemma gc_prev_not_Lset (k : ℕ) : E.prev k ∉ E.Lset := by
  intro h
  unfold ExtData.prev at h
  split_ifs at h with h0
  · exact gc_Lset_ne_ω E h rfl
  · by_cases hk : k - 1 < E.Q.length
    · exact gc_Lset_not_Q E h (gc_qi_mem E hk)
    · have : E.qi (k - 1) = E.D.ω := List.getD_eq_default _ _ (by omega)
      exact gc_Lset_ne_ω E h this

lemma gc_nxt_not_Lset (k : ℕ) : gcNxt E k ∉ E.Lset := by
  intro h
  unfold gcNxt at h
  split_ifs at h with h0
  · exact gc_Lset_not_Q E h (gc_qi_mem E h0)
  · exact gc_Lset_ne_ω E h rfl

end Qfacts

/-! ## 圈的两侧（圈经过 `ω` 与 `t (m+1)`） -/

section Sides

variable {m : ℕ} (E : ExtData V m)

/-- 从 `t (m+1)` 到 `t e`（`e ≤ m`）、不经过 `ω` 的路 `P` 与 `ω` 围成的圈的两侧：
(1) 不在圈上的相邻两点同侧；(2) `Q` 上不在圈上的点不在 `side` 一侧；
(3) 绕 `ω` 在 `t (m+1)` 与 `t e` 之间的端点 `t i`（`i < e`）在 `side` 一侧；
(4)(5) 圈上连续三点 `p, v, n` 处，从 `p` 转向 `n` 之间的邻点不在 `side` 一侧（(5) 是 `n = ω` 绕回的情形）。 -/
theorem gc_sides {e : Fin (m + 2)} (he : (e : ℕ) < m + 1) {P : List V}
    (hP : E.D.Γ.IsPathFT P (E.D.t ⟨m + 1, by omega⟩) (E.D.t e)) (hPω : E.D.ω ∉ P) :
    ∃ side : V → Prop,
      (∀ u v, E.D.Γ.adj u v → u ∉ E.D.ω :: P → v ∉ E.D.ω :: P → (side u ↔ side v)) ∧
      (∀ k < E.Q.length, E.qi k ∉ E.D.ω :: P → ¬ side (E.qi k)) ∧
      (∀ i : Fin (m + 2), (i : ℕ) < e → E.D.t i ∉ E.D.ω :: P → side (E.D.t i)) ∧
      (∀ l1 l2 p v n x, E.D.ω :: P = l1 ++ p :: v :: n :: l2 → E.D.Γ.adj v x →
        x ∉ E.D.ω :: P → E.D.Γ.InArc v p n x → ¬ side x) ∧
      (∀ l1 p x, E.D.ω :: P = l1 ++ [p, E.D.t e] → E.D.Γ.adj (E.D.t e) x →
        x ∉ E.D.ω :: P → E.D.Γ.InArc (E.D.t e) p E.D.ω x → ¬ side x) := by
  have hne : E.D.t ⟨m + 1, by omega⟩ ≠ E.D.t e := by
    intro h; have := congrArg Fin.val (E.D.t_inj h); simp at this; omega
  have hlen := hP.two_le_length hne
  have hC : E.D.Γ.IsCycle (E.D.ω :: P) := by
    obtain ⟨t, rfl⟩ := List.head?_eq_some_iff.1 hP.2.1
    refine ⟨⟨List.cons_ne_nil _ _, ?_, List.nodup_cons.2 ⟨hPω, hP.1.nodup⟩, ?_⟩, ?_,
      E.D.ω, E.D.t e, rfl, ?_, E.D.Γ.adj_symm (E.D.t_adj e)⟩
    · exact List.isChain_cons_cons.2 ⟨E.D.t_adj _, hP.1.isChain⟩
    · intro x hx
      rcases List.mem_cons.1 hx with rfl | hx
      · exact E.D.ω_mem
      · exact hP.mem_verts hx
    · simp only [List.length_cons] at hlen ⊢; omega
    · rw [List.getLast?_cons_cons]; exact hP.2.2
  obtain ⟨side, h1, h2, -, h4⟩ := E.D.Γ.cycle_sides hC
  set C := E.D.ω :: P with hCdef
  have hCne : C ≠ [] := hC.1.1
  have hL : C.length = P.length + 1 := rfl
  have c0 : PGraph.cycAt C hC.1.1 0 = E.D.ω := by
    rw [PGraph.cycAt_of_lt _ (by rw [hL]; omega)]; rfl
  have c1 : PGraph.cycAt C hC.1.1 (0 + 1) = E.D.t ⟨m + 1, by omega⟩ := by
    obtain ⟨t, ht⟩ := List.head?_eq_some_iff.1 hP.2.1
    rw [PGraph.cycAt_of_lt _ (by rw [hL]; omega)]
    simp only [hCdef, ht, Nat.zero_add, List.getElem_cons_succ, List.getElem_cons_zero]
  have cl : PGraph.cycAt C hC.1.1 (0 + C.length - 1) = E.D.t e := by
    rw [Nat.zero_add, PGraph.cycAt_of_lt _ (by omega)]
    have h2' : C[C.length - 1]? = some (E.D.t e) := by
      rw [← List.getLast?_eq_getElem?]
      obtain ⟨t, ht⟩ := List.head?_eq_some_iff.1 hP.2.1
      rw [hCdef, ht, List.getLast?_cons_cons, ← ht]; exact hP.2.2
    rw [List.getElem?_eq_getElem (by omega)] at h2'
    exact Option.some.inj h2'
  refine ⟨side, fun u v huv hu hv => h1 u v huv hu hv, ?_, ?_, ?_, ?_⟩
  · intro k hk hkC
    have := h4 0 (E.qi k)
    rw [c0, c1] at this
    exact this (gc_onFace_qi E hk) hkC
  · intro i hi hiC
    have hadj : E.D.Γ.adj (PGraph.cycAt C hC.1.1 0) (E.D.t i) := by rw [c0]; exact E.D.t_adj i
    have := (h2 0 (E.D.t i) hadj hiC).1
    rw [c0, c1, cl] at this
    apply this
    refine ⟨(i : ℕ) + 1, by omega, ?_, ?_⟩
    · rw [gc_rot_iter_last E (by omega)]
    · intro j' hj' heq
      rcases Nat.eq_zero_or_pos j' with h0 | h0
      · subst h0
        have := congrArg Fin.val (E.D.t_inj heq); simp at this; omega
      · obtain ⟨j, rfl⟩ : ∃ j, j' = j + 1 := ⟨j' - 1, by omega⟩
        rw [gc_rot_iter_last E (by omega)] at heq
        have := congrArg Fin.val (E.D.t_inj heq); simp at this; omega
  · intro l1 l2 p v n x hdec hvx hxC harc
    have hlen' : C.length = l1.length + 3 + l2.length := by
      have := congrArg List.length hdec
      simp only [List.length_append, List.length_cons] at this; omega
    have hget : ∀ i (hi : i < C.length), C[i] = (l1 ++ p :: v :: n :: l2)[i]'(by
        rw [← hdec]; exact hi) := fun i hi => List.getElem_of_eq hdec hi
    have cv : PGraph.cycAt C hC.1.1 (l1.length + 1) = v := by
      rw [PGraph.cycAt_of_lt _ (by omega), hget _ (by omega)]
      simp [List.getElem_append_right]
    have cn : PGraph.cycAt C hC.1.1 (l1.length + 1 + 1) = n := by
      rw [PGraph.cycAt_of_lt _ (by omega), hget _ (by omega), List.getElem_append_right (by omega)]
      simp only [show l1.length + 1 + 1 - l1.length = 2 by omega]
      rfl
    have cp : PGraph.cycAt C hC.1.1 (l1.length + 1 + C.length - 1) = p := by
      rw [PGraph.cycAt_congr _ (k' := l1.length) (by
          rw [show l1.length + 1 + C.length - 1 = l1.length + C.length by omega,
            Nat.add_mod_right]),
        PGraph.cycAt_of_lt _ (by omega), hget _ (by omega)]
      simp [List.getElem_append_right]
    have hadj : E.D.Γ.adj (PGraph.cycAt C hC.1.1 (l1.length + 1)) x := by rw [cv]; exact hvx
    have := (h2 (l1.length + 1) x hadj hxC).2
    rw [cv, cn, cp] at this
    exact this harc
  · intro l1 p x hdec hvx hxC harc
    have hlen' : C.length = l1.length + 2 := by
      have := congrArg List.length hdec
      simp only [List.length_append, List.length_cons, List.length_nil] at this; omega
    have hget : ∀ i (hi : i < C.length), C[i] = (l1 ++ [p, E.D.t e])[i]'(by
        rw [← hdec]; exact hi) := fun i hi => List.getElem_of_eq hdec hi
    have cv : PGraph.cycAt C hC.1.1 (l1.length + 1) = E.D.t e := by
      rw [PGraph.cycAt_of_lt _ (by omega), hget _ (by omega)]
      simp [List.getElem_append_right]
    have cn : PGraph.cycAt C hC.1.1 (l1.length + 1 + 1) = E.D.ω := by
      rw [PGraph.cycAt_congr _ (k' := 0) (by rw [show l1.length + 1 + 1 = C.length by omega,
        Nat.mod_self, Nat.zero_mod]), c0]
    have cp : PGraph.cycAt C hC.1.1 (l1.length + 1 + C.length - 1) = p := by
      rw [PGraph.cycAt_congr _ (k' := l1.length) (by
          rw [show l1.length + 1 + C.length - 1 = l1.length + C.length by omega,
            Nat.add_mod_right]),
        PGraph.cycAt_of_lt _ (by omega), hget _ (by omega)]
      simp [List.getElem_append_right]
    have hadj : E.D.Γ.adj (PGraph.cycAt C hC.1.1 (l1.length + 1)) x := by rw [cv]; exact hvx
    have := (h2 (l1.length + 1) x hadj hxC).2
    rw [cv, cn, cp] at this
    exact this harc

end Sides

/-! ## 锚点与组内的路 -/

section Anchor

variable {m : ℕ} (E : ExtData V m) {π' : Pairing m} (P' : E.old.Linkage π')

lemma gc_old_inducedIn : E.old.Γ.InducedIn E.D.Γ :=
  PDisc.sub_inducedIn _ _ _ _ _ _ _

lemma gc_anchors_sel {w : V} (h : w ∈ P'.sel) : E.anchors P' w = {w} := by
  unfold ExtData.anchors; rw [if_pos h]

lemma gc_anchors_nsel {w : V} (h : w ∉ P'.sel) : E.anchors P' w = E.old.Γ.att P'.S w := by
  unfold ExtData.anchors; rw [if_neg h]

lemma gc_W_Lset {y : V} (hy : y ∈ E.old.Γ.verts) (hyω : y ≠ E.D.ω) : y ∈ E.Lset := by
  have hy' : y ∈ insert E.D.ω E.Lset := hy
  rcases Finset.mem_insert.1 hy' with h | h
  · exact absurd h hyω
  · exact h

lemma gc_not_S {y : V} (hys : y ∉ P'.sel) (hyω : y ≠ E.D.ω) : y ∉ P'.S := by
  intro h
  rcases Finset.mem_insert.1 h with h | h
  · exact hyω h
  · exact hys h

/-- 锚点集为 `{r}` 的点在旧图中、不是 `ω`。 -/
lemma gc_anchor_mem {y r : V} (hy : E.anchors P' y = {r}) : y ∈ E.old.Γ.verts ∧ y ≠ E.D.ω := by
  by_cases hys : y ∈ P'.sel
  · exact ⟨P'.sel_verts hys, fun h => P'.ω_not_mem_sel (show E.D.ω ∈ P'.sel by rw [← h]; exact hys)⟩
  · rw [gc_anchors_nsel E P' hys] at hy
    have hr : r ∈ E.old.Γ.att P'.S y := by rw [hy]; exact Finset.mem_singleton_self r
    obtain ⟨-, w, hw, -⟩ := E.old.Γ.mem_att.1 hr
    have hy' := E.old.Γ.mem_of_mem_comp hw
    refine ⟨(Finset.mem_sdiff.1 hy').1, fun h => (Finset.mem_sdiff.1 hy').2 ?_⟩
    rw [h]; exact P'.ω_mem_S

/-- 从已选点出发、终点的锚点集为 `{r}` 的旧图中的路经过 `r`。 -/
lemma gc_thru {y r s0 : V} (hy : E.anchors P' y = {r}) {c : List V}
    (hc : E.old.Γ.IsPathFT c s0 y) (hs0 : s0 ∈ P'.S) : r ∈ c := by
  by_cases hys : y ∈ P'.sel
  · rw [gc_anchors_sel E P' hys, Finset.singleton_inj] at hy
    rw [← hy]; exact hc.last_mem
  obtain ⟨hyv, hyω⟩ := gc_anchor_mem E P' hy
  rw [gc_anchors_nsel E P' hys] at hy
  have hyS := gc_not_S E P' hys hyω
  have key : ∀ (l : List V) (x : V), (x :: l).IsChain E.old.Γ.adj →
      (∀ z ∈ x :: l, z ∈ E.old.Γ.verts) → (x :: l).getLast? = some y →
      (∀ z ∈ x :: l, z ∈ E.old.Γ.comp P'.S y) ∨ ∃ p ∈ x :: l, p ∈ E.old.Γ.att P'.S y := by
    intro l
    induction l with
    | nil =>
      intro x _ _ hx
      simp only [List.getLast?_singleton, Option.some.injEq] at hx
      subst hx
      left; intro z hz
      rw [List.mem_singleton.1 hz]
      exact E.old.Γ.mem_comp_self (Finset.mem_sdiff.2 ⟨hyv, hyS⟩)
    | cons b t ih =>
      intro x hch hv hx
      rw [List.isChain_cons_cons] at hch
      rw [List.getLast?_cons_cons] at hx
      rcases ih b hch.2 (fun z hz => hv z (List.mem_cons_of_mem _ hz)) hx with hall | ⟨p, hp, hpa⟩
      · have hb := hall b (by simp)
        by_cases hxS : x ∈ P'.S
        · right
          exact ⟨x, by simp, E.old.Γ.mem_att_of_adj hb (E.old.Γ.adj_symm hch.1) hxS⟩
        · left
          intro z hz
          rcases List.mem_cons.1 hz with rfl | hz
          · exact E.old.Γ.mem_comp_of_adj hb (E.old.Γ.adj_symm hch.1) hxS
          · exact hall z hz
      · right; exact ⟨p, List.mem_cons_of_mem _ hp, hpa⟩
  obtain ⟨t, rfl⟩ := List.head?_eq_some_iff.1 hc.2.1
  rcases key t s0 hc.1.isChain (fun z hz => hc.mem_verts hz) hc.2.2 with hall | ⟨p, hp, hpa⟩
  · exact absurd (hall s0 (by simp)) (E.old.Γ.not_mem_comp_of_mem hs0)
  · rw [hy] at hpa; rw [← Finset.mem_singleton.1 hpa]; exact hp

/-- 锚点集为 `{r}` 的点在锚点集为 `{r}` 的旧图点之间连到 `r`。 -/
lemma gc_reach_anchor {w r : V} (hw : E.anchors P' w = {r}) :
    E.old.Γ.ReachIn {z | z ∈ E.old.Γ.verts ∧ E.anchors P' z = {r}} w r := by
  by_cases hws : w ∈ P'.sel
  · rw [gc_anchors_sel E P' hws, Finset.singleton_inj] at hw
    rw [hw]; exact Relation.ReflTransGen.refl
  obtain ⟨hwv, hwω⟩ := gc_anchor_mem E P' hw
  have hw' := hw
  rw [gc_anchors_nsel E P' hws] at hw'
  have hwS := gc_not_S E P' hws hwω
  have hr : r ∈ E.old.Γ.att P'.S w := by rw [hw']; exact Finset.mem_singleton_self r
  obtain ⟨hrS, u, hu, hur⟩ := E.old.Γ.mem_att.1 hr
  have hrsel : r ∈ P'.sel := by
    rcases Finset.mem_insert.1 hrS with h | h
    · exfalso; rw [h] at hr; exact P'.ω_not_mem_att w hr
    · exact h
  have hsub : (↑(E.old.Γ.comp P'.S w) : Set V) ⊆
      {z | z ∈ E.old.Γ.verts ∧ E.anchors P' z = {r}} := by
    intro z hz
    have hz' : z ∈ E.old.Γ.comp P'.S w := hz
    refine ⟨E.old.Γ.mem_verts_of_mem_comp hz', ?_⟩
    have hzs : z ∉ P'.sel := fun h =>
      E.old.Γ.not_mem_of_mem_comp hz' (Finset.mem_insert_of_mem h)
    rw [gc_anchors_nsel E P' hzs, E.old.Γ.att_eq_of_mem hz', hw']
  have hwc : w ∈ E.old.Γ.comp P'.S w := E.old.Γ.mem_comp_self (Finset.mem_sdiff.2 ⟨hwv, hwS⟩)
  refine Relation.ReflTransGen.tail (E.old.Γ.reachIn_mono hsub (E.old.Γ.reachIn_of_mem_comp hwc hu))
    ⟨hur, hsub hu, ?_⟩
  exact ⟨P'.sel_verts hrsel, gc_anchors_sel E P' hrsel⟩

/-- 同一单锚点组的两个旧端之间有组内的路。 -/
lemma gc_group_path {w1 wL r : V} (h1 : E.anchors P' w1 = {r}) (hL : E.anchors P' wL = {r}) :
    ∃ γ, E.D.Γ.IsPathFT γ wL w1 ∧ ∀ x ∈ γ, x ∈ E.Lset ∧ E.anchors P' x = {r} := by
  have hreach := E.old.Γ.reachIn_trans (gc_reach_anchor E P' hL)
    (E.old.Γ.reachIn_symm (gc_reach_anchor E P' h1))
  obtain ⟨hv, -⟩ := gc_anchor_mem E P' hL
  obtain ⟨γ, hγ, hγA⟩ := E.old.Γ.exists_isPathFT_of_reachIn hreach hv ⟨hv, hL⟩
  refine ⟨γ, (gc_old_inducedIn E).isPathFT hγ, fun x hx => ?_⟩
  obtain ⟨hxv, hxa⟩ := hγA x hx
  exact ⟨gc_W_Lset E hxv (gc_anchor_mem E P' hxa).2, hxa⟩

end Anchor

/-! ## 辅助路的前缀 -/

section Entry

variable {m : ℕ} {K : PDisc V (m + 2)} {Pd : Finset V} {E : ExtData V m}

lemma gc_DK (hO : OuterSpec K Pd E) : E.D.Γ.InducedIn K.Γ := by
  rw [hO.hΓ]; exact K.Γ.inducedIn_restrict _ (fun _ _ h hu hv => ⟨h, hu, hv⟩)

lemma gc_Dverts (hO : OuterSpec K Pd E) : E.D.Γ.verts = K.Γ.verts \ Pd := by
  rw [hO.hΓ]; rfl

/-- 从旧端点出发、不碰 `Q`、不经过 `ω` 的路在旧图中。 -/
lemma gc_old_path (hO : OuterSpec K Pd E) {s : Fin (m + 2)} (hs : (s : ℕ) < m) {l : List V}
    {y : V} (hl : K.Γ.IsPathFT l (K.t s) y) (hω : K.ω ∉ l) (hQ : ∀ x ∈ l, x ∉ E.Q) :
    (∀ x ∈ l, x ∈ E.Lset) ∧ E.D.Γ.IsPathFT l (K.t s) y := by
  have hnPd : ∀ x ∈ l, x ∉ Pd := by
    intro x hx hxPd
    obtain ⟨l1, l2, hl12, h1, -⟩ := hl.exists_split hx
    have hsub : ∀ z ∈ l1 ++ [x], z ∈ l := by
      intro z hz; rw [hl12]
      rcases List.mem_append.1 hz with hz | hz
      · exact List.mem_append_left _ hz
      · rw [List.mem_singleton.1 hz]; exact List.mem_append_right _ (by simp)
    have hr : K.ReachOff {z | z ∈ E.Q} (K.t s) x := by
      apply h1.reachIn
      intro z hz
      have hz' := hsub z hz
      exact ⟨hl.mem_verts hz', fun h => hω (h ▸ hz'), hQ z hz'⟩
    obtain ⟨r, -, hroot⟩ := hO.hroot x hxPd
    exact hO.hPdt s (hroot _ (K.Γ.reachIn_symm hr)).1
  have hD : E.D.Γ.IsPathFT l (K.t s) y := by
    refine (gc_DK hO).isPathFT_of hl (fun x hx => ?_)
    rw [gc_Dverts hO]
    exact Finset.mem_sdiff.2 ⟨hl.mem_verts hx, hnPd x hx⟩
  refine ⟨fun x hx => ?_, hD⟩
  obtain ⟨l1, l2, hl12, h1, -⟩ := hD.exists_split hx
  have hsub : ∀ z ∈ l1 ++ [x], z ∈ l := by
    intro z hz; rw [hl12]
    rcases List.mem_append.1 hz with hz | hz
    · exact List.mem_append_left _ hz
    · rw [List.mem_singleton.1 hz]; exact List.mem_append_right _ (by simp)
  have hωD : E.D.ω = K.ω := hO.hω
  refine Finset.mem_filter.2 ⟨hD.mem_verts hx, fun h => hω (by rw [← hωD, ← h]; exact hx),
    hQ x hx, s, hs, ?_⟩
  rw [congrFun hO.ht s]
  apply h1.reachIn
  intro z hz
  have hz' := hsub z hz
  exact ⟨hD.mem_verts hz', fun h => hω (by rw [← hωD, ← h]; exact hz'), hQ z hz'⟩

/-- 从旧端点出发、会碰到 `Q` 的路：取到第一次碰 `Q` 为止。前一段 `c`（到 `u`）在旧图中，
`u` 与碰到的点 `q` 相邻。 -/
lemma gc_entry (hO : OuterSpec K Pd E) {s : Fin (m + 2)} (hs : (s : ℕ) < m) {l : List V} {y : V}
    (hl : K.Γ.IsPathFT l (K.t s) y) (hω : K.ω ∉ l) (hhit : ∃ x ∈ l, x ∈ E.Q) :
    ∃ c q, c ++ [q] <+: l ∧ q ∈ E.Q ∧ (∀ x ∈ c, x ∈ E.Lset) ∧
      E.D.Γ.IsPathFT (c ++ [q]) (K.t s) q ∧
      ∃ u, E.old.Γ.IsPathFT c (K.t s) u ∧ E.D.Γ.adj u q := by
  obtain ⟨l1, a, l2, hl12, ha, h1⟩ := gc_first_split (· ∈ E.Q) l hhit
  subst hl12
  have hpre := hl.split.1
  have hl1ne : l1 ≠ [] := by
    rintro rfl
    have : a = K.t s := by simpa using hl.2.1
    exact E.hQt s hs (by rw [congrFun hO.ht s, ← this]; exact ha)
  obtain ⟨c, u, hcu0⟩ := (List.eq_nil_or_concat l1).resolve_left hl1ne
  rw [List.concat_eq_append] at hcu0
  subst hcu0
  have hcu : K.Γ.IsPathFT (c ++ [u]) (K.t s) u := by
    have h := hpre
    rw [List.append_assoc, List.singleton_append] at h
    exact h.split.1
  obtain ⟨hcL, hcD⟩ := gc_old_path hO hs hcu (fun h => hω (List.mem_append_left _ h))
    (fun x hx => h1 x hx)
  have hcO : E.old.Γ.IsPathFT (c ++ [u]) (K.t s) u :=
    (gc_old_inducedIn E).isPathFT_of hcD (fun x hx => Finset.mem_insert_of_mem (hcL x hx))
  have haD : a ∈ E.D.Γ.verts := E.hQ.mem_verts ha
  have hpreD : E.D.Γ.IsPathFT (c ++ [u] ++ [a]) (K.t s) a := by
    refine (gc_DK hO).isPathFT_of hpre (fun x hx => ?_)
    rcases List.mem_append.1 hx with hx | hx
    · exact gc_Lset_verts E (hcL x hx)
    · rw [List.mem_singleton.1 hx]; exact haD
  have hua : E.D.Γ.adj u a :=
    hpreD.1.adj_of_usesEdge (Or.inl ⟨c, [], by simp⟩)
  exact ⟨c ++ [u], a, ⟨l2, by simp⟩, ha, hcL, hpreD, u, hcO, hua⟩

end Entry

/-! ## 同一接点处的旋转次序 -/

section Rot

variable {m : ℕ} (E : ExtData V m)

lemma gc_aIdx_eq {k : ℕ} {w : V} (h : ∃ j, (E.D.Γ.rot (E.qi k))^[j] (E.prev k) = w) :
    E.aIdx k w = Nat.find h := by
  unfold ExtData.aIdx; rw [dif_pos h]

/-- 终点一侧：`qi k` 处 `u` 按 `aIdx` 在 `w` 之前，则 `u` 在从 `nxt` 转到 `w` 之间。 -/
lemma gc_arc_last {k : ℕ} (hk : k < E.Q.length) {u w : V} (hu : E.D.Γ.adj (E.qi k) u)
    (hw : E.D.Γ.adj (E.qi k) w) (hwL : w ∈ E.Lset) (huw : u ≠ w)
    (hle : E.aIdx k u ≤ E.aIdx k w) : E.D.Γ.InArc (E.qi k) (gcNxt E k) w u := by
  have hb := gc_adj_prev E hk
  have exu := E.D.Γ.rot_orbit hb hu
  have exw := E.D.Γ.rot_orbit hb hw
  rw [gc_aIdx_eq E exu, gc_aIdx_eq E exw] at hle
  set a := Nat.find exu with ha
  set c := Nat.find exw with hc
  have hau : (E.D.Γ.rot (E.qi k))^[a] (E.prev k) = u := Nat.find_spec exu
  have hcw : (E.D.Γ.rot (E.qi k))^[c] (E.prev k) = w := Nat.find_spec exw
  have hcmin : ∀ j, (E.D.Γ.rot (E.qi k))^[j] (E.prev k) = w → c ≤ j :=
    fun j h => Nat.find_min' exw h
  clear_value a c
  have hlt : a < c := by
    rcases Nat.lt_or_ge a c with h | h
    · exact h
    · exfalso; apply huw
      rw [← hau, ← hcw, show a = c by omega]
  refine ⟨a + 1, by omega, ?_, ?_⟩
  · rw [Function.iterate_succ_apply, gc_rot_nxt E hk]; exact hau
  · intro j' hj' heq
    rcases Nat.eq_zero_or_pos j' with h0 | h0
    · subst h0
      simp only [Function.iterate_zero, id_eq] at heq
      rw [← heq] at hwL
      exact gc_nxt_not_Lset E k hwL
    · obtain ⟨i, rfl⟩ : ∃ i, j' = i + 1 := ⟨j' - 1, by omega⟩
      rw [Function.iterate_succ_apply, gc_rot_nxt E hk] at heq
      have := hcmin i heq
      omega

/-- 起点一侧：`qi k` 处 `w` 按 `aIdx` 在 `u` 之前，则 `u` 在从 `w` 转到 `prev` 之间。 -/
lemma gc_arc_first {k : ℕ} (hk : k < E.Q.length) {u w : V} (hu : E.D.Γ.adj (E.qi k) u)
    (hw : E.D.Γ.adj (E.qi k) w) (hwL : w ∈ E.Lset) (huL : u ∈ E.Lset) (huw : u ≠ w)
    (hle : E.aIdx k w ≤ E.aIdx k u) : E.D.Γ.InArc (E.qi k) w (E.prev k) u := by
  have hb := gc_adj_prev E hk
  have exu := E.D.Γ.rot_orbit hb hu
  have exw := E.D.Γ.rot_orbit hb hw
  rw [gc_aIdx_eq E exu, gc_aIdx_eq E exw] at hle
  set a := Nat.find exu with ha
  set c := Nat.find exw with hc
  have hau : (E.D.Γ.rot (E.qi k))^[a] (E.prev k) = u := Nat.find_spec exu
  have hcw : (E.D.Γ.rot (E.qi k))^[c] (E.prev k) = w := Nat.find_spec exw
  have hamin : ∀ j, (E.D.Γ.rot (E.qi k))^[j] (E.prev k) = u → a ≤ j :=
    fun j h => Nat.find_min' exu h
  clear_value a c
  have hlt : c < a := by
    rcases Nat.lt_or_ge c a with h | h
    · exact h
    · exfalso; apply huw
      rw [← hau, ← hcw, show a = c by omega]
  refine ⟨a - c, by omega, ?_, ?_⟩
  · rw [← hcw, ← Function.iterate_add_apply, Nat.sub_add_cancel hlt.le]; exact hau
  · intro j' hj' heq
    rw [← hcw, ← Function.iterate_add_apply] at heq
    rcases Nat.eq_zero_or_pos (j' + c) with h0 | h0
    · have hc0 : c = 0 := by omega
      rw [hc0] at hcw
      simp only [Function.iterate_zero, id_eq] at hcw
      rw [← hcw] at hwL
      exact gc_prev_not_Lset E k hwL
    · have h2 : (E.D.Γ.rot (E.qi k))^[a - (j' + c)] (E.prev k) = u := by
        rw [← heq, ← Function.iterate_add_apply, Nat.sub_add_cancel (by omega)]; exact hau
      have := hamin _ h2
      omega

end Rot

/-! ## 主论证 -/

lemma gc_last_spec {m : ℕ} (E : ExtData V m) {kL : ℕ} {w : V} (hL : E.Last kL w) :
    ∀ k u, E.AttEdge k u → k ≤ kL ∧ (k = kL → E.aIdx kL u ≤ E.aIdx kL w) := by
  intro k u hku
  have h := hL.2 k u hku
  unfold ExtData.AttLt at h
  push_neg at h
  refine ⟨h.1, fun hk => ?_⟩
  have := h.2 hk.symm
  rwa [hk] at this

lemma gc_first_spec {m : ℕ} (E : ExtData V m) {k1 : ℕ} {u : V} (hF : E.First 0 k1 u) :
    ∀ k w, E.AttEdge k w → k1 ≤ k ∧ (k = k1 → E.aIdx k1 u ≤ E.aIdx k w) := by
  intro k w hkw
  have h := hF.2.2 k w hkw (Nat.zero_le _)
  unfold ExtData.AttLt at h
  push_neg at h
  exact h

/-- 主论证：单锚点 `r` 的组有接边 `(k1, w1)`（不晚于 `A_2` 的接点）与最后一条接边 `(kL, wL)`，
则 `A_1`、`A_2` 的前缀都经过 `r`，与两条辅助路不交矛盾。 -/
theorem gc_core (K : PDisc V (2 * 0 + 2 + 2)) (Pd : Finset V) (E : ExtData V (2 * 0 + 2))
    (hO : OuterSpec K Pd E) (A : ℕ → List V) (z : V) (hA : AFam 0 K A z)
    {π' : Pairing (2 * 0 + 2)} (P' : E.old.Linkage π') {r : V} {k1 kL : ℕ} {w1 wL : V}
    (h1 : E.AttEdge k1 w1) (hLe : E.AttEdge kL wL) (hr1 : E.anchors P' w1 = {r})
    (hrL : E.anchors P' wL = {r})
    (hlast : ∀ k u, E.AttEdge k u → k ≤ kL ∧ (k = kL → E.aIdx kL u ≤ E.aIdx kL wL))
    (hfirst : ∀ iz u, iz < E.Q.length → E.qi iz = z → E.AttEdge iz u →
      k1 < iz ∨ (k1 = iz ∧ E.aIdx k1 w1 ≤ E.aIdx iz u)) : False := by
  have ht : ∀ i, E.D.t i = K.t i := congrFun hO.ht
  -- 辅助路
  have hA1 : K.Γ.IsPathFT (A 1) (K.t ⟨0, by omega⟩) (K.t ⟨2 * 0 + 2 + 1, by omega⟩) :=
    hA.full 1 le_rfl le_rfl
  have hA2 : K.Γ.IsPathFT (A 2) (K.t ⟨1, by omega⟩) z := hA.tight
  have hω1 : K.ω ∉ A 1 := hA.avoid 1 le_rfl (by norm_num)
  have hω2 : K.ω ∉ A 2 := hA.avoid 2 (by norm_num) le_rfl
  have hdisj : List.Disjoint (A 1) (A 2) :=
    hA.disj 1 2 le_rfl (by norm_num) (by norm_num) le_rfl (by norm_num)
  have htight : ∀ x ∈ A 2, x ∈ E.Q → x = z := fun x hx hxQ => hA.tight' x hx (hO.hQ x hxQ)
  -- `A_2` 碰到 `Q`，第一次碰在 `z`
  have hhit2 : ∃ x ∈ A 2, x ∈ E.Q := by
    by_contra hno
    push_neg at hno
    obtain ⟨hL2, -⟩ := gc_old_path hO (s := ⟨1, by omega⟩) (by norm_num) hA2 hω2 hno
    have hzL := hL2 z hA2.last_mem
    rcases hO.hseg z hA.zseg with h | h
    · exact gc_Lset_not_Q E hzL h
    · have hzv := gc_Lset_verts E hzL
      rw [gc_Dverts hO] at hzv
      exact (Finset.mem_sdiff.1 hzv).2 h
  obtain ⟨c2, q2, hpre2, hq2, hc2L, hc2D, u2, hc2O, hu2⟩ :=
    gc_entry hO (s := ⟨1, by omega⟩) (by norm_num) hA2 hω2 hhit2
  have hq2z : q2 = z := htight q2 (hpre2.subset (by simp)) hq2
  obtain ⟨iz, hiz, hqiz⟩ := gc_mem_Q E hq2
  subst hqiz
  -- `A_1` 碰到 `Q`
  have hhit1 : ∃ x ∈ A 1, x ∈ E.Q :=
    ⟨_, hA1.last_mem, by rw [← ht]; exact E.hQ.last_mem⟩
  obtain ⟨c1, q1, hpre1, hq1, hc1L, hc1D, u1, hc1O, hu1⟩ :=
    gc_entry hO (s := ⟨0, by omega⟩) (by norm_num) hA1 hω1 hhit1
  obtain ⟨it0, hit0, hqit0⟩ := gc_mem_Q E hq1
  subst hqit0
  have hc1A : ∀ x ∈ c1, x ∈ A 1 := fun x hx => hpre1.subset (List.mem_append_left _ hx)
  have hc2A : ∀ x ∈ c2, x ∈ A 2 := fun x hx => hpre2.subset (List.mem_append_left _ hx)
  have hq1A : E.qi it0 ∈ A 1 := hpre1.subset (by simp)
  have hq2A : E.qi iz ∈ A 2 := hpre2.subset (by simp)
  have hc12 : ∀ x ∈ c1, x ∉ c2 := fun x h1 h2 => hdisj (hc1A x h1) (hc2A x h2)
  have hu1L : u1 ∈ E.Lset := hc1L u1 hc1O.last_mem
  have hu2L : u2 ∈ E.Lset := hc2L u2 hc2O.last_mem
  have hatt1 : E.AttEdge it0 u1 := ⟨hit0, hu1L, E.D.Γ.adj_symm hu1⟩
  have hatt2 : E.AttEdge iz u2 := ⟨hiz, hu2L, E.D.Γ.adj_symm hu2⟩
  have ht0S : K.t ⟨0, by omega⟩ ∈ P'.S := by rw [← ht]; exact P'.t_mem_S ⟨0, by norm_num⟩
  have ht1S : K.t ⟨1, by omega⟩ ∈ P'.S := by rw [← ht]; exact P'.t_mem_S ⟨1, by norm_num⟩
  -- `A_1` 第一次碰 `Q` 严格晚于 `z`
  have hizit : iz < it0 := by
    by_contra hge
    push_neg at hge
    rcases lt_or_eq_of_le hge with hlt | heq
    · have hsuf := gc_suf E hiz
      have hc2r := hc2D.reverse
      rw [← ht] at hc2r
      have hP2 := E.D.Γ.isPathFT_append hsuf.reverse hc2r (by
        intro x hx1 hx2
        rw [List.mem_reverse] at hx1 hx2
        rcases List.mem_append.1 hx2 with hx2 | hx2
        · obtain ⟨j, -, hj, rfl⟩ := gc_mem_suf E hiz hx1
          exact absurd (gc_qi_mem E hj) (gc_Lset_not_Q E (hc2L _ hx2))
        · exact List.mem_singleton.1 hx2)
      set P2 := (E.qi iz :: E.Q.drop (iz + 1)).reverse ++ ((c2 ++ [E.qi iz]).reverse).tail
        with hP2def
      have hmemP2 : ∀ x ∈ P2, (∃ j, iz ≤ j ∧ j < E.Q.length ∧ E.qi j = x) ∨ x ∈ c2 := by
        intro x hx
        rcases List.mem_append.1 hx with hx | hx
        · exact Or.inl (gc_mem_suf E hiz (List.mem_reverse.1 hx))
        · rcases List.mem_append.1 (List.mem_reverse.1 (List.mem_of_mem_tail hx)) with hx | hx
          · exact Or.inr hx
          · exact Or.inl ⟨iz, le_rfl, hiz, (List.mem_singleton.1 hx).symm⟩
      have hωP2 : E.D.ω ∉ P2 := by
        intro h
        rcases hmemP2 _ h with ⟨j, -, hj, hjq⟩ | h
        · exact gc_qi_ne_ω E hj hjq
        · exact gc_Lset_ne_ω E (hc2L _ h) rfl
      obtain ⟨side, s1, s2, s3, -, -⟩ := gc_sides E (e := ⟨1, by omega⟩) (by norm_num) hP2 hωP2
      have hoff : ∀ x ∈ c1, x ∉ E.D.ω :: P2 := by
        intro x hx hxC
        rcases List.mem_cons.1 hxC with h | h
        · exact gc_Lset_ne_ω E (hc1L x hx) h
        · rcases hmemP2 x h with ⟨j, -, hj, hjq⟩ | h
          · exact gc_Lset_not_Q E (hc1L _ hx) (hjq ▸ gc_qi_mem E hj)
          · exact hc12 x hx h
      have hq1off : E.qi it0 ∉ E.D.ω :: P2 := by
        intro hxC
        rcases List.mem_cons.1 hxC with h | h
        · exact gc_qi_ne_ω E hit0 h
        · rcases hmemP2 _ h with ⟨j, hj1, hj, hjq⟩ | h
          · have := gc_qi_inj E hj hit0 hjq; omega
          · exact gc_Lset_not_Q E (hc2L _ h) (gc_qi_mem E hit0)
      have hs0 : side (E.D.t ⟨0, by omega⟩) :=
        s3 ⟨0, by omega⟩ (by norm_num) (by rw [ht]; exact hoff _ hc1O.first_mem)
      have hsq : ¬ side (E.qi it0) := s2 it0 hit0 hq1off
      have hc1D' := hc1D
      rw [← ht] at hc1D'
      obtain ⟨x, hx, hxC⟩ := gc_path_hit E.D.Γ (· ∈ E.D.ω :: P2) side s1 hc1D' hs0 hsq
      rcases List.mem_append.1 hx with hx | hx
      · exact hoff x hx hxC
      · rw [List.mem_singleton.1 hx] at hxC; exact hq1off hxC
    · exact hdisj hq1A (by rw [heq]; exact hq2A)
  obtain ⟨hit0kL, hit0eq⟩ := hlast it0 u1 hatt1
  have hfz := hfirst iz u2 hiz hq2z hatt2
  have hk1iz : k1 ≤ iz := by rcases hfz with h | h <;> omega
  have hizL : iz < kL := by omega
  obtain ⟨hk1, hw1L, hadj1⟩ := h1
  obtain ⟨hkL, hwLL, hadjL⟩ := hLe
  -- 组内的路 `γ`（从 `wL` 到 `w1`）与圈 `ω, t 3, …, qi kL, γ, qi k1, …, t 2`
  obtain ⟨γ, hγ, hγA⟩ := gc_group_path E P' hr1 hrL
  have hγL : ∀ x ∈ γ, x ∈ E.Lset := fun x hx => (hγA x hx).1
  have hsufL := gc_suf E hkL
  have hpreK := gc_pre E hk1
  have hγ' : E.D.Γ.IsPathFT (E.qi kL :: γ) (E.qi kL) w1 :=
    hγ.cons hadjL (fun h => gc_Lset_not_Q E (hγL _ h) (gc_qi_mem E hkL))
  have hPa : E.D.Γ.IsPathFT ((E.qi kL :: E.Q.drop (kL + 1)).reverse ++ γ)
      (E.D.t ⟨2 * 0 + 2 + 1, by omega⟩) w1 :=
    E.D.Γ.isPathFT_append hsufL.reverse hγ' (by
      intro x hx1 hx2
      rw [List.mem_reverse] at hx1
      rcases List.mem_cons.1 hx2 with h | h
      · exact h
      · obtain ⟨j, -, hj, rfl⟩ := gc_mem_suf E hkL hx1
        exact absurd (gc_qi_mem E hj) (gc_Lset_not_Q E (hγL _ h)))
  have hpre' : E.D.Γ.IsPathFT (w1 :: (E.Q.take k1 ++ [E.qi k1]).reverse) w1
      (E.D.t ⟨2 * 0 + 2, by omega⟩) :=
    hpreK.reverse.cons (E.D.Γ.adj_symm hadj1) (fun h => gc_Lset_not_Q E hw1L (by
      obtain ⟨j, -, hj, hjq⟩ := gc_mem_pre E hk1 (List.mem_reverse.1 h)
      exact hjq ▸ gc_qi_mem E hj))
  set P1 := ((E.qi kL :: E.Q.drop (kL + 1)).reverse ++ γ) ++ (E.Q.take k1 ++ [E.qi k1]).reverse
    with hP1def
  have hP1 : E.D.Γ.IsPathFT P1 (E.D.t ⟨2 * 0 + 2 + 1, by omega⟩) (E.D.t ⟨2 * 0 + 2, by omega⟩) :=
    E.D.Γ.isPathFT_append hPa hpre' (by
      intro x hx1 hx2
      rcases List.mem_cons.1 hx2 with h | h
      · exact h
      · obtain ⟨j, hj1, hj, hjq⟩ := gc_mem_pre E hk1 (List.mem_reverse.1 h)
        rcases List.mem_append.1 hx1 with h' | h'
        · obtain ⟨j', hj'1, hj', hjj⟩ := gc_mem_suf E hkL (List.mem_reverse.1 h')
          have := gc_qi_inj E hj' hj (hjj.trans hjq.symm); omega
        · exact absurd (hjq ▸ gc_qi_mem E hj) (gc_Lset_not_Q E (hγL _ h')))
  have hmemP1 : ∀ x ∈ P1, (∃ j, kL ≤ j ∧ j < E.Q.length ∧ E.qi j = x) ∨ x ∈ γ ∨
      (∃ j, j ≤ k1 ∧ j < E.Q.length ∧ E.qi j = x) := by
    intro x hx
    rcases List.mem_append.1 hx with hx | hx
    · rcases List.mem_append.1 hx with hx | hx
      · exact Or.inl (gc_mem_suf E hkL (List.mem_reverse.1 hx))
      · exact Or.inr (Or.inl hx)
    · exact Or.inr (Or.inr (gc_mem_pre E hk1 (List.mem_reverse.1 hx)))
  have hLoff : ∀ x, x ∈ E.Lset → x ∉ γ → x ∉ E.D.ω :: P1 := by
    intro x hxL hxγ hxC
    rcases List.mem_cons.1 hxC with h | h
    · exact gc_Lset_ne_ω E hxL h
    · rcases hmemP1 x h with ⟨j, -, hj, hjq⟩ | h | ⟨j, -, hj, hjq⟩
      · exact gc_Lset_not_Q E hxL (hjq ▸ gc_qi_mem E hj)
      · exact hxγ h
      · exact gc_Lset_not_Q E hxL (hjq ▸ gc_qi_mem E hj)
  have hQoff : ∀ j, j < E.Q.length → k1 < j → j < kL → E.qi j ∉ E.D.ω :: P1 := by
    intro j hj h1j hjL hxC
    rcases List.mem_cons.1 hxC with h | h
    · exact gc_qi_ne_ω E hj h
    · rcases hmemP1 _ h with ⟨j', hj'1, hj', hjj⟩ | h | ⟨j', hj'1, hj', hjj⟩
      · have := gc_qi_inj E hj' hj hjj; omega
      · exact gc_Lset_not_Q E (hγL _ h) (gc_qi_mem E hj)
      · have := gc_qi_inj E hj' hj hjj; omega
  have hωP1 : E.D.ω ∉ P1 := by
    intro h
    rcases hmemP1 _ h with ⟨j, -, hj, hjq⟩ | h | ⟨j, -, hj, hjq⟩
    · exact gc_qi_ne_ω E hj hjq
    · exact gc_Lset_ne_ω E (hγL _ h) rfl
    · exact gc_qi_ne_ω E hj hjq
  obtain ⟨side, s1, s2, s3, s4, s5⟩ :=
    gc_sides E (e := ⟨2 * 0 + 2, by omega⟩) (by norm_num) hP1 hωP1
  -- `A_2` 的前缀碰到 `γ`
  have hit2 : ∃ x ∈ c2, x ∈ γ := by
    by_contra hno
    push_neg at hno
    have hc2off : ∀ x ∈ c2, x ∉ E.D.ω :: P1 := fun x hx => hLoff x (hc2L x hx) (hno x hx)
    have hst1 : side (E.D.t ⟨1, by omega⟩) :=
      s3 ⟨1, by omega⟩ (by norm_num) (by rw [ht]; exact hc2off _ hc2O.first_mem)
    rcases hfz with hlt | ⟨heq, hidx⟩
    · have hzoff := hQoff iz hiz hlt hizL
      have hc2D' := hc2D
      rw [← ht] at hc2D'
      obtain ⟨x, hx, hxC⟩ :=
        gc_path_hit E.D.Γ (· ∈ E.D.ω :: P1) side s1 hc2D' hst1 (s2 iz hiz hzoff)
      rcases List.mem_append.1 hx with hx | hx
      · exact hc2off x hx hxC
      · rw [List.mem_singleton.1 hx] at hxC; exact hzoff hxC
    · rw [← heq] at hidx
      have hu2' : E.D.Γ.adj (E.qi k1) u2 := by rw [heq]; exact E.D.Γ.adj_symm hu2
      have hu2w1 : u2 ≠ w1 := fun h => hno u2 hc2O.last_mem (h ▸ hγ.last_mem)
      have harc := gc_arc_first E hk1 hu2' hadj1 hw1L hu2L hu2w1 hidx
      obtain ⟨γi, hγi⟩ := List.getLast?_eq_some_iff.1 hγ.2.2
      have hnu2 : ¬ side u2 := by
        rcases Nat.eq_zero_or_pos k1 with hk0 | hk0
        · have hp0 : E.prev k1 = E.D.ω := by unfold ExtData.prev; rw [if_pos hk0]
          have hq0 : E.qi k1 = E.D.t ⟨2 * 0 + 2, by omega⟩ := by rw [hk0]; exact gc_qi_zero E
          rw [hp0, hq0] at harc
          rw [hq0] at hu2'
          refine s5 (E.D.ω :: ((E.qi kL :: E.Q.drop (kL + 1)).reverse ++ γi)) w1 u2 ?_ hu2'
            (hc2off _ hc2O.last_mem) harc
          rw [hP1def, hγi, hk0, gc_qi_zero E]
          simp
        · have hp : E.prev k1 = E.qi (k1 - 1) := by
            unfold ExtData.prev; rw [if_neg (by omega)]
          have htk : E.Q.take k1 = E.Q.take (k1 - 1) ++ [E.qi (k1 - 1)] := by
            rw [gc_qi E (by omega)]
            conv_lhs => rw [show k1 = k1 - 1 + 1 by omega]
            exact List.take_succ_eq_append_getElem (by omega)
          refine s4 (E.D.ω :: ((E.qi kL :: E.Q.drop (kL + 1)).reverse ++ γi))
            (E.Q.take (k1 - 1)).reverse w1 (E.qi k1) (E.prev k1) u2 ?_ hu2'
            (hc2off _ hc2O.last_mem) harc
          rw [hP1def, hγi, hp, htk]
          simp
      have hc2D'' := (gc_old_inducedIn E).isPathFT hc2O
      rw [← ht] at hc2D''
      obtain ⟨x, hx, hxC⟩ := gc_path_hit E.D.Γ (· ∈ E.D.ω :: P1) side s1 hc2D'' hst1 hnu2
      exact hc2off x hx hxC
  -- `A_1` 的前缀碰到 `γ`
  have hit1 : ∃ x ∈ c1, x ∈ γ := by
    by_contra hno
    push_neg at hno
    have hc1off : ∀ x ∈ c1, x ∉ E.D.ω :: P1 := fun x hx => hLoff x (hc1L x hx) (hno x hx)
    have hst0 : side (E.D.t ⟨0, by omega⟩) :=
      s3 ⟨0, by omega⟩ (by norm_num) (by rw [ht]; exact hc1off _ hc1O.first_mem)
    rcases lt_or_eq_of_le hit0kL with hlt | heq
    · have hqoff := hQoff it0 hit0 (by omega) hlt
      have hc1D' := hc1D
      rw [← ht] at hc1D'
      obtain ⟨x, hx, hxC⟩ :=
        gc_path_hit E.D.Γ (· ∈ E.D.ω :: P1) side s1 hc1D' hst0 (s2 it0 hit0 hqoff)
      rcases List.mem_append.1 hx with hx | hx
      · exact hc1off x hx hxC
      · rw [List.mem_singleton.1 hx] at hxC; exact hqoff hxC
    · have hidx := hit0eq heq
      have hu1' : E.D.Γ.adj (E.qi kL) u1 := by rw [← heq]; exact E.D.Γ.adj_symm hu1
      have hu1wL : u1 ≠ wL := fun h => hno u1 hc1O.last_mem (h ▸ hγ.first_mem)
      have harc := gc_arc_last E hkL hu1' hadjL hwLL hu1wL hidx
      obtain ⟨γt, hγt⟩ := List.head?_eq_some_iff.1 hγ.2.1
      have hnu1 : ¬ side u1 := by
        rcases Nat.lt_or_ge (kL + 1) E.Q.length with hlt | hge
        · have hn : gcNxt E kL = E.qi (kL + 1) := by unfold gcNxt; rw [if_pos hlt]
          have hd : E.Q.drop (kL + 1) = E.qi (kL + 1) :: E.Q.drop (kL + 1 + 1) := by
            rw [gc_qi E hlt]; exact List.drop_eq_getElem_cons hlt
          refine s4 (E.D.ω :: (E.Q.drop (kL + 1 + 1)).reverse)
            (γt ++ (E.Q.take k1 ++ [E.qi k1]).reverse) (gcNxt E kL) (E.qi kL) wL u1 ?_ hu1'
            (hc1off _ hc1O.last_mem) harc
          rw [hP1def, hγt, hn, hd]
          simp
        · have hn : gcNxt E kL = E.D.ω := by unfold gcNxt; rw [if_neg (by omega)]
          have hd : E.Q.drop (kL + 1) = [] := List.drop_eq_nil_of_le (by omega)
          refine s4 [] (γt ++ (E.Q.take k1 ++ [E.qi k1]).reverse) (gcNxt E kL) (E.qi kL) wL u1
            ?_ hu1' (hc1off _ hc1O.last_mem) harc
          rw [hP1def, hγt, hn, hd]
          simp
      have hc1D'' := (gc_old_inducedIn E).isPathFT hc1O
      rw [← ht] at hc1D''
      obtain ⟨x, hx, hxC⟩ := gc_path_hit E.D.Γ (· ∈ E.D.ω :: P1) side s1 hc1D'' hst0 hnu1
      exact hc1off x hx hxC
  -- 两条前缀都经过 `r`
  have hthru : ∀ {c : List V} {s0 u : V}, E.old.Γ.IsPathFT c s0 u → s0 ∈ P'.S →
      (∃ x ∈ c, x ∈ γ) → r ∈ c := by
    intro c s0 u hc hs0 ⟨x, hxc, hxγ⟩
    obtain ⟨la, lb, hlab, hpa, -⟩ := hc.exists_split hxc
    have := gc_thru E P' (hγA x hxγ).2 hpa hs0
    rw [hlab]
    rcases List.mem_append.1 this with h | h
    · exact List.mem_append_left _ h
    · rw [List.mem_singleton.1 h]; exact List.mem_append_right _ (by simp)
  exact hdisj (hc1A r (hthru hc1O ht0S hit1)) (hc2A r (hthru hc2O ht1S hit2))

/-- `i = 2`、要控制 `T` 并保留第 `k0 ≤ iz` 点时，最后一条接边所在组不严格跨过 `k0`。 -/
theorem core_hcE (K : PDisc V (2 * 0 + 2 + 2)) (Pd : Finset V) (E : ExtData V (2 * 0 + 2))
    (hfree : K.NoFree) (hO : OuterSpec K Pd E) (A : ℕ → List V) (z : V) (hA : AFam 0 K A z)
    {π' : Pairing (2 * 0 + 2)} (P' : E.old.Linkage π') {k0 iz : ℕ} (hiz : iz < E.Q.length)
    (hz : E.qi iz = z) (hk0 : k0 ≤ iz) {kL : ℕ} {w' : V} (hL : E.Last kL w')
    (hw' : w' ∈ P'.sel ∨ (E.old.Γ.att P'.S w').card ≤ 1) : ¬ E.StrictIn P' w' k0 := by
  rintro ⟨⟨k1, w1, hE1, hG1, hk1⟩, -⟩
  obtain ⟨r, hrL, hr1⟩ : ∃ r, E.anchors P' w' = {r} ∧ E.anchors P' w1 = {r} := by
    rcases hG1 with h | ⟨hns, -, h2, -⟩
    · exact h
    · exfalso
      rcases hw' with h | h
      · exact hns h
      · rw [gc_anchors_nsel E P' hns] at h2; omega
  refine gc_core K Pd E hO A z hA P' hE1 hL.1 hr1 hrL (gc_last_spec E hL) ?_
  intro iz' u' hiz' hz' _
  left
  have := gc_qi_inj E hiz' hiz (hz'.trans hz.symm)
  omega

/-- `k = 2` 时第一条与最后一条接边不同组。 -/
theorem core_hcSE (K : PDisc V (2 * 0 + 2 + 2)) (Pd : Finset V) (E : ExtData V (2 * 0 + 2))
    (hfree : K.NoFree) (hO : OuterSpec K Pd E) (A : ℕ → List V) (z : V) (hA : AFam 0 K A z)
    {π' : Pairing (2 * 0 + 2)} (P' : E.old.Linkage π') {k1 : ℕ} {u : V} (hF : E.First 0 k1 u)
    (hu : u ∈ P'.sel ∨ (E.old.Γ.att P'.S u).card ≤ 1) {kL : ℕ} {w' : V} (hL : E.Last kL w')
    (hw' : w' ∈ P'.sel ∨ (E.old.Γ.att P'.S w').card ≤ 1) : ¬ E.SameGroup P' u w' := by
  intro hSG
  obtain ⟨r, hr1, hrL⟩ : ∃ r, E.anchors P' u = {r} ∧ E.anchors P' w' = {r} := by
    rcases hSG with h | ⟨hns, -, h2, -⟩
    · exact h
    · exfalso
      rcases hu with h | h
      · exact hns h
      · rw [gc_anchors_nsel E P' hns] at h2; omega
  refine gc_core K Pd E hO A z hA P' hF.1 hL.1 hr1 hrL (gc_last_spec E hL) ?_
  intro iz' u' _ _ hatt
  obtain ⟨h1, h2⟩ := gc_first_spec E hF iz' u' hatt
  rcases lt_or_eq_of_le h1 with h | h
  · exact Or.inl h
  · exact Or.inr ⟨h, h2 h.symm⟩

end PDisc

end GNW
