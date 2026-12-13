module

public import GNW.DiscL2Core
public import GNW.DiscExtendSep

@[expose] public section

/-!
# 引理 2 的平面工具（二）：传递标记

PROOF.md 2.4「传递标记」：第 `j + 1` 层（`i = j + 3`）剥去外路 `Q` 后，标记 `v` 在 `Q` 上不晚于紧辅助路
`A_i` 的终点 `z`（`k0 ≤ iz`）。从 `k0` 起的第一条接边的旧端 `u`，在下一层（旧盘旋转一位后的盘 `K'`、它的
外边界路 `Q'`）中不晚于新的紧辅助路 `A''`（`A_{i-1}` 的前缀，到第一次碰 `K'` 朝 `Q` 一段为止）的终点 `z''`。

证明分两步，各用一个经过 `ω` 的圈 `ω, Q[0..n], M`（`ExtData.gb_sides` 给出它的两侧）：

* `gb_reach_pos`（下一层的盘中，圈 `ω, Q'[0..q], A''` 倒走）：从 `Q'` 的起点出发、避开 `A''` 与 `ω`
  能走到的点，位置不晚于 `q`（`z'' = Q'[q]`）。特别地 `A_i` 上（除 `z` 外）各点的位置都不晚于 `q`。
* `gb_order`（整盘中，圈 `ω, Q[0..iz], A_i` 倒走）：`u` 的接边不晚于 `A_i` 最后一条边 `u_0 z`，
  所以 `u` 在圈内一侧；位置晚于 `q` 的点沿 `Q'` 连到 `t 0`（圈外一侧）且避开圈，故 `u` 的位置不晚于 `q`。
-/

open Classical

namespace GNW

namespace ExtData

variable {V : Type*} {m : ℕ} (E : ExtData V m)

/-! ## 圈 `sepC1 n M = ω, Q[0..n], M` 的两侧 -/

lemma gb_mem_C {n : ℕ} {M : List V} {x : V} (h : x ∈ E.sepC1 n M) :
    x = E.D.ω ∨ (∃ j ≤ n, x = E.qi j) ∨ x ∈ M := by
  unfold sepC1 at h
  rcases List.mem_cons.1 h with rfl | h
  · exact Or.inl rfl
  rcases List.mem_append.1 h with h | h
  · obtain ⟨j, -, hj, rfl⟩ := E.mem_qseg.1 (List.mem_reverse.1 h)
    exact Or.inr (Or.inl ⟨j, hj, rfl⟩)
  · exact Or.inr (Or.inr h)

lemma gb_qi_mem_C {n j : ℕ} (hj : j ≤ n) (M : List V) : E.qi j ∈ E.sepC1 n M := by
  unfold sepC1
  exact List.mem_cons_of_mem _ (List.mem_append_left _
    (List.mem_reverse.2 (E.mem_qseg.2 ⟨j, Nat.zero_le _, hj, rfl⟩)))

lemma gb_ω_mem_C (n : ℕ) (M : List V) : E.D.ω ∈ E.sepC1 n M := by
  unfold sepC1
  exact List.mem_cons_self

lemma gb_prev_mem_C {n k : ℕ} (hk : k ≤ n) (M : List V) : E.prev k ∈ E.sepC1 n M := by
  rcases E.sep_prev_cases k with h | ⟨-, h⟩ <;> rw [h]
  · exact E.gb_ω_mem_C n M
  · exact E.gb_qi_mem_C (by omega) M

lemma gb_spos_prev {n : ℕ} {M : List V} (h : E.sepC1 n M ≠ []) {k : ℕ} (hk : k ≤ n) :
    PGraph.cycAt _ h (k + 1 + (E.sepC1 n M).length - 1) = E.prev k := by
  rw [sep_cycAt_back h (q := k + 1) (by omega) rfl, Nat.add_sub_cancel]
  rcases Nat.eq_zero_or_pos k with hk0 | hk0
  · subst hk0
    rw [E.sep_spos_ω' h]
    simp [ExtData.prev]
  · rw [E.sep_prev_eq hk0]
    exact E.sep_spos_qi h (by omega) (by omega)

lemma gb_spos_last {n : ℕ} {M : List V} (h : E.sepC1 n M ≠ []) {y b : V}
    (hM : E.D.Γ.IsPathFT M y b) : PGraph.cycAt _ h (0 + (E.sepC1 n M).length - 1) = b := by
  apply sep_cycAt_of_getElem?
  have hpos : 0 < (E.sepC1 n M).length := List.length_pos_of_ne_nil h
  rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega), ← List.getLast?_eq_getElem?]
  unfold sepC1
  rw [← List.cons_append, List.getLast?_append, hM.2.2]
  rfl

/-- 在 `ω` 处：从 `t m` 转到 `t (m-1)` 之间经过其余各端点。 -/
lemma gb_inArc_ω (i : Fin (m + 2)) (hi1 : (i : ℕ) ≠ m - 1) (hi2 : (i : ℕ) ≠ m) :
    E.D.Γ.InArc E.D.ω (E.D.t ⟨m, by omega⟩) (E.D.t ⟨m - 1, by omega⟩) (E.D.t i) := by
  have hm := E.hm
  have hn : 0 < m + 2 := by omega
  have hi := i.isLt
  have key : ∀ j, (E.D.Γ.rot E.D.ω)^[j] (E.D.t ⟨m, by omega⟩) = E.D.tN hn (m + j) := by
    intro j
    rw [← E.D.tN_of_lt hn (j := m) (by omega), E.D.rot_iterate_tN]
  obtain ⟨d, hd0, hdm, hdi⟩ : ∃ d, 0 < d ∧ d ≤ m ∧ (m + d) % (m + 2) = (i : ℕ) := by
    by_cases h : (i : ℕ) = m + 1
    · exact ⟨1, by omega, by omega, by rw [h]; exact Nat.mod_eq_of_lt (by omega)⟩
    · refine ⟨(i : ℕ) + 2, by omega, by omega, ?_⟩
      rw [show m + ((i : ℕ) + 2) = (i : ℕ) + (m + 2) by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt hi]
  refine ⟨d, hd0, ?_, ?_⟩
  · rw [key, ← E.D.tN_val hn i]
    exact E.D.tN_eq_of_mod hn (by rw [hdi, Nat.mod_eq_of_lt hi])
  · intro j' hj' he
    rw [key, ← E.D.tN_of_lt hn (j := m - 1) (by omega)] at he
    unfold PDisc.tN at he
    have h2 := congrArg Fin.val (E.D.t_inj he)
    simp only at h2
    rw [Nat.mod_eq_of_lt (show m - 1 < m + 2 by omega)] at h2
    rcases Nat.lt_or_ge j' 2 with h3 | h3
    · rw [Nat.mod_eq_of_lt (by omega)] at h2
      omega
    · rw [show m + j' = (j' - 2) + (m + 2) by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)] at h2
      omega

/-- **圈 `ω, Q[0..n], M` 的两侧**（`M` 从 `Q[n]` 的邻点 `y` 走到 `t (m-1)`，不碰 `Q` 与 `ω`）：
避开圈的相邻点同侧；其余端点在 `side` 一侧；`Q[k]`（`k < n`）的不在圈上的邻点在另一侧；
`Q[n]` 处按绕序先于 `y` 的不在圈上的邻点在另一侧。 -/
theorem gb_sides {n : ℕ} (hn : n < E.Q.length) {M : List V} {y : V}
    (hM : E.D.Γ.IsPathFT M y (E.D.t ⟨m - 1, by omega⟩)) (hMQ : ∀ x ∈ M, x ∉ E.Q)
    (hMω : E.D.ω ∉ M) (hy : E.D.Γ.adj (E.qi n) y) :
    ∃ side : V → Prop,
      (∀ u v, E.D.Γ.adj u v → u ∉ E.sepC1 n M → v ∉ E.sepC1 n M → (side u ↔ side v)) ∧
      (∀ i : Fin (m + 2), (i : ℕ) ≠ m - 1 → (i : ℕ) ≠ m → E.D.t i ∉ E.sepC1 n M →
        side (E.D.t i)) ∧
      (∀ k < n, ∀ w, E.D.Γ.adj (E.qi k) w → w ∉ E.sepC1 n M → ¬ side w) ∧
      (∀ w, E.D.Γ.adj (E.qi n) w → w ∉ E.sepC1 n M → E.aIdx n w < E.aIdx n y → ¬ side w) := by
  have hm := E.hm
  have hQ := (E.sep_qseg_isPathFT (Nat.zero_le n) hn).reverse
  have hN := sep_append_adj hQ hM hy (fun x hx hxM =>
    hMQ x hxM (E.sep_qseg_mem_Q hn (List.mem_reverse.1 hx)))
  have hωN : E.D.ω ∉ (E.qseg 0 n).reverse ++ M := by
    intro h
    rcases List.mem_append.1 h with h | h
    · exact E.hQω (E.sep_qseg_mem_Q hn (List.mem_reverse.1 h))
    · exact hMω h
  have hMlen : 0 < M.length := List.length_pos_of_ne_nil hM.1.ne_nil
  have hC : E.D.Γ.IsCycle (E.sepC1 n M) := by
    refine E.sep_ωcons_isCycle hN hωN (by rw [E.qi_zero]; exact E.D.t_adj _)
      (E.D.Γ.adj_symm (E.D.t_adj _)) ?_
    rw [List.length_append, List.length_reverse, E.sep_qseg_length]
    omega
  have hne := hC.1.1
  obtain ⟨side, hs1, hs2, -, -⟩ := E.D.Γ.cycle_sides hC
  refine ⟨side, hs1, ?_, ?_, ?_⟩
  · intro i hi1 hi2 hiC
    have hω0 : PGraph.cycAt _ hne 0 = E.D.ω := E.sep_spos_ω' hne
    have h1 : PGraph.cycAt _ hne (0 + 1) = E.D.t ⟨m, by omega⟩ := by
      rw [E.sep_spos_qi hne (p := 0 + 1) (j := 0) rfl (Nat.zero_le _), E.qi_zero]
    have hL : PGraph.cycAt _ hne (0 + (E.sepC1 n M).length - 1) = E.D.t ⟨m - 1, by omega⟩ :=
      E.gb_spos_last hne hM
    have hadj : E.D.Γ.adj (PGraph.cycAt _ hne 0) (E.D.t i) := by rw [hω0]; exact E.D.t_adj i
    have h := (hs2 0 (E.D.t i) hadj hiC).1
    rw [hω0, h1, hL] at h
    exact h (E.gb_inArc_ω i hi1 hi2)
  · intro k hk w hw hwC
    have hkq : k < E.Q.length := by omega
    have hpos := E.sep_spos_qi hne (p := k + 1) (j := k) rfl (by omega)
    have hadj : E.D.Γ.adj (PGraph.cycAt _ hne (k + 1)) w := by rw [hpos]; exact hw
    have h := (hs2 (k + 1) w hadj hwC).2
    rw [hpos, E.gb_spos_prev hne (k := k) (by omega),
      E.sep_spos_qi hne (p := k + 1 + 1) (j := k + 1) rfl (by omega),
      ← E.sep_nxt_eq (by omega)] at h
    apply h
    have hprevC := E.gb_prev_mem_C (n := n) (k := k) (by omega) M
    have hnxtC : E.nxt k ∈ E.sepC1 n M := by
      rw [E.sep_nxt_eq (by omega)]; exact E.gb_qi_mem_C (by omega) M
    have hO : E.OutEdge k w :=
      ⟨hkq, hw, fun e => hwC (by rw [e]; exact hprevC), fun e => hwC (by rw [e]; exact hnxtC)⟩
    exact ExtRot.inArc_of_idx (E.adj_prev hkq) (E.adj_prev hkq) (E.adj_nxt hkq) hw
      (by show E.aIdx k (E.prev k) < E.aIdx k w; rw [E.aIdx_prev]; exact E.aIdx_pos hO)
      (E.aIdx_lt_nxt hO)
  · intro w hw hwC hlt
    have hpos := E.sep_spos_qi hne (p := n + 1) (j := n) rfl le_rfl
    have hadj : E.D.Γ.adj (PGraph.cycAt _ hne (n + 1)) w := by rw [hpos]; exact hw
    have h := (hs2 (n + 1) w hadj hwC).2
    rw [hpos, E.gb_spos_prev hne (k := n) le_rfl, E.sep_spos_w hM.2.1 hne rfl] at h
    apply h
    have hb := E.adj_prev hn
    have hprevC := E.gb_prev_mem_C (n := n) (k := n) le_rfl M
    have h0 : 0 < E.aIdx n w := by
      rcases Nat.eq_zero_or_pos (E.aIdx n w) with h0 | h0
      · exfalso
        have hs := ExtRot.idx_spec hb hw
        rw [← E.sep_aIdx_eq, h0, Function.iterate_zero, id_eq] at hs
        exact hwC (by rw [← hs]; exact hprevC)
      · exact h0
    exact ExtRot.inArc_of_idx hb hb hy hw
      (by show E.aIdx n (E.prev n) < E.aIdx n w; rw [E.aIdx_prev]; exact h0) hlt

/-- **整盘中的次序**：`M` 是紧辅助路 `A_i` 倒走去掉 `z = Q[iz]` 后的部分（从 `u_0` 到 `t (m-1)`）。
从 `k0 ≤ iz` 起的第一条接边的旧端 `u` 不能在避开 `M` 的旧图点集 `T` 内走到 `t 0`。 -/
theorem gb_order (hm2 : 2 ≤ m) {iz : ℕ} (hiz : iz < E.Q.length) {M : List V} {u0 : V}
    (hM : E.D.Γ.IsPathFT M u0 (E.D.t ⟨m - 1, by omega⟩)) (hMQ : ∀ x ∈ M, x ∉ E.Q)
    (hMω : E.D.ω ∉ M) (hu0 : E.D.Γ.adj (E.qi iz) u0) (hu0L : u0 ∈ E.Lset)
    {k0 ku : ℕ} {u : V} (hF : E.First k0 ku u) (hk0 : k0 ≤ iz)
    {T : Set V} (hT : ∀ x ∈ T, x ∉ M ∧ x ∈ E.Lset) (hu : u ∈ T)
    (ht0 : E.D.t ⟨0, by omega⟩ ∈ T) (hr : E.D.Γ.ReachIn T u (E.D.t ⟨0, by omega⟩)) : False := by
  obtain ⟨side, hs1, hs2, hs3, hs4⟩ := E.gb_sides hiz hM hMQ hMω hu0
  have hTC : ∀ x ∈ T, x ∉ E.sepC1 iz M := by
    intro x hx hxC
    obtain ⟨hxM, hxL⟩ := hT x hx
    rcases E.gb_mem_C hxC with h | ⟨k, hk, h⟩ | h
    · exact E.Lset_ne_ω hxL h
    · exact E.Lset_not_Q hxL (by rw [h]; exact E.qi_mem (by omega))
    · exact hxM h
  have hst : side (E.D.t ⟨0, by omega⟩) :=
    hs2 ⟨0, by omega⟩ (by show 0 ≠ m - 1; omega) (by show 0 ≠ m; omega) (hTC _ ht0)
  have hsu : ¬ side u := by
    obtain ⟨⟨hku, huL, hadj⟩, -, hfirst⟩ := hF
    have hnot := hfirst iz u0 ⟨hiz, hu0L, hu0⟩ hk0
    have huC := hTC u hu
    rcases Nat.lt_or_ge ku iz with hlt | hge
    · exact hs3 ku hlt u hadj huC
    · have e : ku = iz := by
        by_contra hne
        exact hnot (Or.inl (by omega))
      rw [e] at hadj hku
      refine hs4 u hadj huC ?_
      rcases Nat.lt_trichotomy (E.aIdx iz u) (E.aIdx iz u0) with h | h | h
      · exact h
      · exact absurd (E.aIdx_inj hiz hadj hu0 h)
          (fun e' => (hT u hu).1 (by rw [e']; exact hM.first_mem))
      · exact (hnot (Or.inr ⟨e.symm, by rw [e]; exact h⟩)).elim
  exact hsu ((sep_side_iff hs1 hr hTC).2 hst)

end ExtData

namespace PDisc

variable {V : Type*}

/-! ## 一般事实 -/

lemma gb_tail {G : PGraph V} {l : List V} {a b : V} (h : G.IsPathFT l a b) (hab : a ≠ b) :
    ∃ y M, l = a :: M ∧ G.adj a y ∧ G.IsPathFT M y b := by
  obtain ⟨M, rfl⟩ := List.head?_eq_some_iff.1 h.2.1
  cases M with
  | nil => exact absurd (by simpa using h.2.2) hab
  | cons y M' =>
    refine ⟨y, y :: M', rfl, (List.isChain_cons_cons.1 h.1.isChain).1, ?_, rfl, ?_⟩
    · simpa using h.1.drop (n := 1) (by simp)
    · have h2 := h.2.2
      rwa [List.getLast?_cons_cons] at h2

/-- 第一次离开 `X`。 -/
lemma gb_exit {G : PGraph V} {X A : Set V} {x v : V} (hx : x ∈ X) (hr : G.ReachIn A x v)
    (hv : v ∉ X) : ∃ y w, G.ReachIn (A ∩ X) x y ∧ G.adj y w ∧ y ∈ X ∧ w ∉ X := by
  have key : ∀ c, G.ReachIn A x c → (c ∈ X ∧ G.ReachIn (A ∩ X) x c) ∨
      ∃ y w, G.ReachIn (A ∩ X) x y ∧ G.adj y w ∧ y ∈ X ∧ w ∉ X := by
    intro c hc
    unfold PGraph.ReachIn at hc
    induction hc with
    | refl => exact Or.inl ⟨hx, PGraph.reachIn_refl _ _ _⟩
    | @tail b c _ hbc ih =>
      rcases ih with ⟨hbX, hb⟩ | h
      · by_cases hcX : c ∈ X
        · exact Or.inl ⟨hcX, Relation.ReflTransGen.tail hb ⟨hbc.1, ⟨hbc.2.1, hbX⟩, ⟨hbc.2.2, hcX⟩⟩⟩
        · exact Or.inr ⟨b, c, hb, hbc.1, hbX, hcX⟩
      · exact Or.inr h
  rcases key v hr with ⟨hvX, -⟩ | h
  · exact absurd hvX hv
  · exact h

section outer

variable {m : ℕ} {D : PDisc V (m + 2)} {Pd : Finset V} {E : ExtData V m}

lemma gb_induced (hO : OuterSpec D Pd E) : E.D.Γ.InducedIn D.Γ := by
  rw [hO.hΓ]
  exact D.Γ.inducedIn_restrict _ (fun u v h hu hv => ⟨h, hu, hv⟩)

lemma gb_vert (hO : OuterSpec D Pd E) {x : V} : x ∈ E.D.Γ.verts ↔ x ∈ D.Γ.verts ∧ x ∉ Pd := by
  rw [hO.hΓ]
  exact Finset.mem_sdiff

/-- 从不在悬挂部分的点出发、不经 `ω`、只可能在终点碰 `Q` 的路避开悬挂部分。 -/
theorem gb_avoid_Pd (hO : OuterSpec D Pd E) {l : List V} {a b : V} (hl : D.Γ.IsPathFT l a b)
    (hlω : D.ω ∉ l) (ha : a ∉ Pd) (hlQ : ∀ x ∈ l, x ∈ E.Q → x = b) : ∀ x ∈ l, x ∉ Pd := by
  intro x hx hxP
  obtain ⟨l₁, l₂, rfl, h1, h2⟩ := hl.exists_split hx
  have hxQ : x ∉ E.Q := (hO.hPd x hxP).2.2
  have hbl : b ∈ x :: l₂ := h2.last_mem
  have hnd := hl.1.nodup
  have hpre : ∀ w ∈ l₁ ++ [x], w ∉ E.Q := by
    intro w hw hwQ
    have hwl : w ∈ l₁ ++ x :: l₂ := by
      rcases List.mem_append.1 hw with h | h
      · exact List.mem_append_left _ h
      · rw [List.mem_singleton.1 h]; exact List.mem_append_right _ List.mem_cons_self
    have hwb := hlQ w hwl hwQ
    rcases List.mem_append.1 hw with hw | hw
    · rw [hwb] at hw
      exact List.disjoint_of_nodup_append hnd hw hbl
    · rw [List.mem_singleton.1 hw] at hwQ
      exact hxQ hwQ
  have hr : D.ReachOff {z | z ∈ E.Q} x a := by
    refine D.Γ.reachIn_symm (h1.reachIn ?_)
    intro w hw
    refine ⟨h1.mem_verts hw, fun e => hlω ?_, hpre w hw⟩
    rw [← e]
    rcases List.mem_append.1 hw with h | h
    · exact List.mem_append_left _ h
    · rw [List.mem_singleton.1 h]; exact List.mem_append_right _ List.mem_cons_self
  obtain ⟨r, -, hroot⟩ := hO.hroot x hxP
  exact ha (hroot a hr).1

lemma gb_pos_of_seg (hO : OuterSpec D Pd E) {x : V} (hx : x ∈ D.seg ⟨m, by omega⟩) :
    ∃ p, PosOf D Pd E x p := by
  rcases hO.hseg x hx with h | h
  · obtain ⟨k, hk, rfl⟩ := E.mem_Q.1 h
    exact ⟨k, hk, Or.inl rfl⟩
  · obtain ⟨r, hr, hprop⟩ := hO.hroot x h
    obtain ⟨k, hk, rfl⟩ := E.mem_Q.1 hr
    exact ⟨k, hk, Or.inr ⟨h, hprop⟩⟩

lemma gb_pos_mem (hO : OuterSpec D Pd E) {y : V} {p : ℕ} (h : PosOf D Pd E y p) :
    y ∈ D.Γ.verts ∧ y ≠ D.ω := by
  obtain ⟨hp, h | ⟨hyP, -⟩⟩ := h
  · rw [← h]
    exact ⟨(gb_induced hO).1 (E.qi_verts hp), fun e => E.qi_ne_ω hp (e.trans hO.hω.symm)⟩
  · exact ⟨(hO.hPd y hyP).1, (hO.hPd y hyP).2.1⟩

/-- 位置 `p` 的点沿悬挂部分与 `Q` 走到 `Q` 的终点，途经的点位置都不早于 `p`。 -/
theorem gb_route (hO : OuterSpec D Pd E) (hfree : D.NoFree) {x : V} {p : ℕ}
    (hx : PosOf D Pd E x p) {T : Set V} (hT : ∀ y p', p ≤ p' → PosOf D Pd E y p' → y ∈ T) :
    D.Γ.ReachIn T x (E.qi (E.Q.length - 1)) := by
  have hind := gb_induced hO
  obtain ⟨hp, hx'⟩ := hx
  have hQr : D.Γ.ReachIn T (E.qi p) (E.qi (E.Q.length - 1)) :=
    hind.reachIn (E.sep_qi_reach (A := T) (a := p) (b := E.Q.length - 1) (by omega) (by omega)
      (fun j h1 h2 => hT _ j h1 ⟨by omega, Or.inl rfl⟩))
  rcases hx' with h | ⟨hxP, hprop⟩
  · rw [← h]; exact hQr
  · obtain ⟨hxv, hxω, -⟩ := hO.hPd x hxP
    obtain ⟨i, hi⟩ := hfree x hxv hxω
    obtain ⟨y, w, hry, hyw, hyP, hwP⟩ :=
      gb_exit (X := (Pd : Set V)) hxP (D.Γ.reachIn_symm hi) (hO.hPdt i)
    have hoff : ∀ y', D.Γ.ReachIn ({z | z ∈ D.Γ.verts ∧ z ≠ D.ω ∧ z ∉ (∅ : Set V)} ∩ ↑Pd) x y' →
        D.ReachOff {z | z ∈ E.Q} x y' := by
      intro y' h
      refine D.Γ.reachIn_mono ?_ h
      rintro v ⟨⟨hv, hvω, -⟩, hvP⟩
      exact ⟨hv, hvω, (hO.hPd v hvP).2.2⟩
    have hw : w = E.qi p := ((hprop y (hoff y hry)).2 w hyw).resolve_left hwP
    have hpos : ∀ y', D.Γ.ReachIn ({z | z ∈ D.Γ.verts ∧ z ≠ D.ω ∧ z ∉ (∅ : Set V)} ∩ ↑Pd) x y' →
        y' ∈ T := by
      intro y' hy'
      refine hT y' p le_rfl ⟨hp, Or.inr ⟨(hprop y' (hoff y' hy')).1, fun y'' h'' =>
        hprop y'' (D.Γ.reachIn_trans (hoff y' hy') h'')⟩⟩
    have h1 : D.Γ.ReachIn T x y := PGraph.peel_reachIn_of_forall hry hpos
    have hwT : E.qi p ∈ T := hT _ p le_rfl ⟨hp, Or.inl rfl⟩
    rw [hw] at hyw
    exact D.Γ.reachIn_trans h1
      (D.Γ.reachIn_trans (D.Γ.reachIn_of_adj hyw (hpos y hry) hwT) hQr)

/-- **位置不晚于 `q`**：`A` 从 `t (m-1)` 走到 `Q` 的第 `q ≥ 1` 点、只在终点碰 `Q`、避开 `ω` 与悬挂部分。
从 `Q` 的起点出发、在避开 `A` 与 `ω` 的盘图中能走到的点，位置不晚于 `q`。
（圈 `ω, Q[0..q], A` 倒走：`Q[0..q)` 朝里的邻点在圈内一侧，`Q` 上晚于 `q` 的点在圈外一侧。） -/
theorem gb_reach_pos (hO : OuterSpec D Pd E) {q : ℕ} (hq : q < E.Q.length) (hq1 : 1 ≤ q)
    {A : List V} (hA : D.Γ.IsPathFT A (D.t ⟨m - 1, by omega⟩) (E.qi q)) (hAω : D.ω ∉ A)
    (hAQ : ∀ x ∈ A, x ∈ E.Q → x = E.qi q) (hAPd : ∀ x ∈ A, x ∉ Pd) {x : V}
    (hx : D.Γ.ReachIn {w | w ∈ D.Γ.verts ∧ w ≠ D.ω ∧ w ∉ A} (E.qi 0) x) {p : ℕ}
    (hp : PosOf D Pd E x p) : p ≤ q := by
  have hm := E.hm
  have hind := gb_induced hO
  have hvert : ∀ v, v ∈ E.D.Γ.verts ↔ v ∈ D.Γ.verts ∧ v ∉ Pd := fun v => gb_vert hO
  have hω : E.D.ω = D.ω := hO.hω
  have hAE : E.D.Γ.IsPathFT A (E.D.t ⟨m - 1, by omega⟩) (E.qi q) := by
    rw [hO.ht]
    exact hind.isPathFT_of hA (fun z hz => (hvert z).2 ⟨hA.mem_verts hz, hAPd z hz⟩)
  have htq : E.qi q ≠ E.D.t ⟨m - 1, by omega⟩ := by
    intro h
    exact E.hQt ⟨m - 1, by omega⟩ (by show m - 1 < m; omega) (h ▸ E.qi_mem hq)
  obtain ⟨y, M, hAr, hy, hM⟩ := gb_tail hAE.reverse htq
  have hMA : ∀ v ∈ M, v ∈ A := fun v hv =>
    List.mem_reverse.1 (by rw [hAr]; exact List.mem_cons_of_mem _ hv)
  have hqM : E.qi q ∉ M := by
    have hnd := hAE.reverse.1.nodup
    rw [hAr] at hnd
    exact (List.nodup_cons.1 hnd).1
  have hMQ : ∀ v ∈ M, v ∉ E.Q := by
    intro v hv hvQ
    have := hAQ v (hMA v hv) hvQ
    exact hqM (by rw [← this]; exact hv)
  have hMω : E.D.ω ∉ M := fun h => hAω (hω ▸ hMA _ h)
  obtain ⟨side, hs1, hs2, hs3, -⟩ := E.gb_sides hq hM hMQ hMω hy
  -- 不在 `A` 上、不是 `ω` 的圈上的点只能是 `Q[k]`（`k < q`）
  have hcC : ∀ c, c ≠ D.ω → c ∉ A → c ∈ E.sepC1 q M → ∃ k < q, c = E.qi k := by
    intro c hcω hcA hc
    rcases E.gb_mem_C hc with h | ⟨k, hk, h⟩ | h
    · exact absurd (h.trans hω) hcω
    · rcases hk.lt_or_eq with hk | hk
      · exact ⟨k, hk, h⟩
      · exact absurd (by rw [h, hk]; exact hA.last_mem) hcA
    · exact absurd (hMA c h) hcA
  have hqC : ∀ p', q < p' → p' < E.Q.length → E.qi p' ∉ E.sepC1 q M := by
    intro p' h1 h2 hmem
    rcases E.gb_mem_C hmem with h | ⟨k, hk, h⟩ | h
    · exact E.qi_ne_ω h2 h
    · have := E.qi_inj h2 (by omega) h
      omega
    · have h3 := hAQ _ (hMA _ h) (E.qi_mem h2)
      have := E.qi_inj h2 hq h3
      omega
  -- `Q` 上晚于 `q` 的点在 `side` 一侧
  have hhigh : ∀ p', q < p' → p' < E.Q.length → side (E.qi p') := by
    intro p' h1 h2
    have hr := E.sep_qi_reach (A := {v | v ∉ E.sepC1 q M}) (a := p') (b := E.Q.length - 1)
      (by omega) (by omega) (fun j hj1 hj2 => hqC j (by omega) (by omega))
    have hlast := E.qi_last
    have hst : side (E.D.t ⟨m + 1, by omega⟩) :=
      hs2 ⟨m + 1, by omega⟩ (by show m + 1 ≠ m - 1; omega) (by show m + 1 ≠ m; omega)
        (by rw [← hlast]; exact hqC _ (by omega) (by omega))
    rw [← hlast] at hst
    exact (ExtData.sep_side_iff hs1 hr (fun v hv => hv)).2 hst
  have key : ∀ v, D.Γ.ReachIn {w | w ∈ D.Γ.verts ∧ w ≠ D.ω ∧ w ∉ A} (E.qi 0) v →
      (∃ k < q, v = E.qi k) ∨
      (v ∈ Pd ∧ ∃ k < q, ∃ y', D.ReachOff {z | z ∈ E.Q} v y' ∧ D.Γ.adj y' (E.qi k)) ∨
      (v ∈ E.D.Γ.verts ∧ v ∉ E.sepC1 q M ∧ ¬ side v) := by
    intro v hv
    unfold PGraph.ReachIn at hv
    induction hv with
    | refl => exact Or.inl ⟨0, by omega, rfl⟩
    | @tail b c _ hbc ih =>
      obtain ⟨hadj, ⟨hbv, hbω, hbA⟩, ⟨hcv, hcω, hcA⟩⟩ := hbc
      rcases ih with ⟨k, hk, rfl⟩ | ⟨hbP, k, hk, y', hry, hya⟩ | ⟨hbE, hbC, hbs⟩
      · by_cases hcP : c ∈ Pd
        · exact Or.inr (Or.inl ⟨hcP, k, hk, c, D.Γ.reachIn_refl _ _, D.Γ.adj_symm hadj⟩)
        · have hcE : c ∈ E.D.Γ.verts := (hvert c).2 ⟨hcv, hcP⟩
          by_cases hcC' : c ∈ E.sepC1 q M
          · exact Or.inl (hcC c hcω hcA hcC')
          · refine Or.inr (Or.inr ⟨hcE, hcC', hs3 k hk c ?_ hcC'⟩)
            exact (hind.2 _ _).2 ⟨hadj, E.qi_verts (by omega), hcE⟩
      · obtain ⟨r, -, hroot⟩ := hO.hroot b hbP
        have hr : E.qi k = r := ((hroot y' hry).2 _ hya).resolve_left
          (fun h => (hO.hPd _ h).2.2 (E.qi_mem (by omega)))
        rcases (hroot b (D.Γ.reachIn_refl _ _)).2 c hadj with hcP | hcr
        · refine Or.inr (Or.inl ⟨hcP, k, hk, y', ?_, hya⟩)
          have hbQ := (hO.hPd b hbP).2.2
          have hcQ := (hO.hPd c hcP).2.2
          exact D.Γ.reachIn_trans
            (D.Γ.reachIn_of_adj (D.Γ.adj_symm hadj) ⟨hcv, hcω, hcQ⟩ ⟨hbv, hbω, hbQ⟩) hry
        · exact Or.inl ⟨k, hk, by rw [hcr, ← hr]⟩
      · by_cases hcP : c ∈ Pd
        · exfalso
          obtain ⟨r, hrQ, hroot⟩ := hO.hroot c hcP
          have hbr : b = r := ((hroot c (D.Γ.reachIn_refl _ _)).2 b (D.Γ.adj_symm hadj)).resolve_left
            (fun h => ((hvert b).1 hbE).2 h)
          obtain ⟨p', hp', hrp⟩ := E.mem_Q.1 hrQ
          have hbq : b = E.qi p' := hbr.trans hrp.symm
          have hqp : q < p' := by
            by_contra hle
            exact hbC (by rw [hbq]; exact E.gb_qi_mem_C (by omega) M)
          exact hbs (by rw [hbq]; exact hhigh p' hqp hp')
        · have hcE : c ∈ E.D.Γ.verts := (hvert c).2 ⟨hcv, hcP⟩
          by_cases hcC' : c ∈ E.sepC1 q M
          · exact Or.inl (hcC c hcω hcA hcC')
          · refine Or.inr (Or.inr ⟨hcE, hcC', fun hsc => hbs ((hs1 b c ?_ hbC hcC').2 hsc)⟩)
            exact (hind.2 _ _).2 ⟨hadj, hbE, hcE⟩
  by_contra hpq
  push Not at hpq
  obtain ⟨hplt, hp'⟩ := hp
  rcases key x hx with ⟨k, hk, rfl⟩ | ⟨hxP, k, hk, y', hry, hya⟩ | ⟨hxE, hxC, hxs⟩
  · rcases hp' with h | ⟨hxP, -⟩
    · have := E.qi_inj hplt (by omega) h
      omega
    · exact (hO.hPd _ hxP).2.2 (E.qi_mem (by omega))
  · rcases hp' with h | ⟨-, hprop⟩
    · exact (hO.hPd _ hxP).2.2 (by rw [← h]; exact E.qi_mem hplt)
    · rcases (hprop y' hry).2 _ hya with h | h
      · exact (hO.hPd _ h).2.2 (E.qi_mem (by omega))
      · have := E.qi_inj (by omega) hplt h
        omega
  · rcases hp' with h | ⟨hxP, -⟩
    · exact hxs (by rw [← h]; exact hhigh p hpq hplt)
    · exact ((hvert x).1 hxE).2 hxP

end outer

lemma gb_noFree_rot {m : ℕ} (E : ExtData V m) (k : Fin m) : (E.old.rotate k).NoFree := by
  intro x hx hxω
  obtain ⟨i, hi⟩ := E.peel_old_noFree x hx hxω
  refine ⟨(finRotate m ^ (k : ℕ)).symm i, ?_⟩
  show E.old.ReachOff ∅ (E.old.t ((finRotate m ^ (k : ℕ)) ((finRotate m ^ (k : ℕ)).symm i))) x
  rw [Equiv.apply_symm_apply]
  exact hi

/-! ## 传递标记 -/

theorem marker_transfer (j : ℕ) (K : PDisc V (2 * (j + 1) + 2 + 2)) (Pd : Finset V)
    (E : ExtData V (2 * (j + 1) + 2)) (hfree : K.NoFree) (hO : OuterSpec K Pd E)
    (A : ℕ → List V) (z : V) (hA : AFam (j + 1) K A z)
    {k0 iz : ℕ} (hiz : iz < E.Q.length) (hz : E.qi iz = z) (hk0 : k0 ≤ iz)
    {ku : ℕ} {u : V} (hF : E.First k0 ku u)
    (Pd' : Finset V) (E' : ExtData V (2 * j + 2))
    (hO' : OuterSpec (E.old.rotate ⟨1, by omega⟩) Pd' E')
    (A'' : List V) (z'' : V) (hpre : A'' <+: A (j + 2))
    (hA'' : E.old.Γ.IsPathFT A'' (K.t ⟨2 * j + 2, by omega⟩) z'')
    (hz'' : z'' ∈ E.old.seg ⟨2 * j + 3, by omega⟩)
    (ht'' : ∀ x ∈ A'', x ∈ E.old.seg ⟨2 * j + 3, by omega⟩ → x = z'') :
    Marker (E.old.rotate ⟨1, by omega⟩) Pd' E' z'' u := by
  -- 旋转后的盘的端点与段
  have hD1t : ∀ (x : ℕ) (hx : x < 2 * (j + 1) + 2) (b : ℕ) (hb : b < 2 * (j + 1) + 2 + 2),
      (x + 1) % (2 * (j + 1) + 2) = b → (E.old.rotate ⟨1, by omega⟩).t ⟨x, hx⟩ = K.t ⟨b, hb⟩ := by
    intro x hx b hb e
    show E.D.t (Fin.castLE _ ((finRotate _ ^ ((⟨1, by omega⟩ : Fin (2 * (j + 1) + 2)) : ℕ))
      ⟨x, hx⟩)) = K.t ⟨b, hb⟩
    rw [hO.ht]
    congr 1
    apply Fin.ext
    simp only [Fin.val_castLE]
    rw [Pairing.val_rot]
    exact e
  have hD1seg : (E.old.rotate ⟨1, by omega⟩).seg ⟨2 * j + 2, by omega⟩ =
      E.old.seg ⟨2 * j + 3, by omega⟩ := by
    show E.old.seg ((finRotate _ ^ ((⟨1, by omega⟩ : Fin (2 * (j + 1) + 2)) : ℕ))
      ⟨2 * j + 2, by omega⟩) = _
    congr 1
    apply Fin.ext
    rw [Pairing.val_rot]
    show (2 * j + 2 + 1) % (2 * (j + 1) + 2) = 2 * j + 3
    rw [Nat.mod_eq_of_lt (by omega)]
  have hEt : ∀ (b : ℕ) (hb : b < 2 * (j + 1) + 2 + 2), E.D.t ⟨b, hb⟩ = K.t ⟨b, hb⟩ := by
    intro b hb; rw [hO.ht]
  -- 紧辅助路 `A_i = A (j + 3)`
  have hAi := hA.tight
  have hAiω : K.ω ∉ A (j + 1 + 2) := hA.avoid (j + 1 + 2) (by omega) (by omega)
  have hAiQ : ∀ x ∈ A (j + 1 + 2), x ∈ E.Q → x = z :=
    fun x hx hxQ => hA.tight' x hx (hO.hQ x hxQ)
  have hAiPd : ∀ x ∈ A (j + 1 + 2), x ∉ Pd := gb_avoid_Pd hO hAi hAiω (hO.hPdt _) hAiQ
  have hind := gb_induced hO
  have hvert : ∀ v, v ∈ E.D.Γ.verts ↔ v ∈ K.Γ.verts ∧ v ∉ Pd := fun v => gb_vert hO
  have htm1 : E.D.t ⟨2 * (j + 1) + 2 - 1, by omega⟩ = K.t ⟨2 * (j + 1) + 1, by omega⟩ := by
    rw [hO.ht]; exact congrArg K.t (Fin.ext (by show 2 * (j + 1) + 2 - 1 = 2 * (j + 1) + 1; omega))
  have hAiE : E.D.Γ.IsPathFT (A (j + 1 + 2)) (E.D.t ⟨2 * (j + 1) + 2 - 1, by omega⟩) (E.qi iz) := by
    rw [htm1, hz]
    exact hind.isPathFT_of hAi (fun x hx => (hvert x).2 ⟨hAi.mem_verts hx, hAiPd x hx⟩)
  have hzt : E.qi iz ≠ E.D.t ⟨2 * (j + 1) + 2 - 1, by omega⟩ := by
    intro h
    exact E.hQt ⟨2 * (j + 1) + 2 - 1, by omega⟩ (by show 2 * (j + 1) + 2 - 1 < 2 * (j + 1) + 2; omega)
      (h ▸ E.qi_mem hiz)
  obtain ⟨u0, M, hAr, hzu0, hM⟩ := gb_tail hAiE.reverse hzt
  have hMA : ∀ x ∈ M, x ∈ A (j + 1 + 2) := fun x hx =>
    List.mem_reverse.1 (by rw [hAr]; exact List.mem_cons_of_mem _ hx)
  have hzM : E.qi iz ∉ M := by
    have hnd := hAiE.reverse.1.nodup
    rw [hAr] at hnd
    exact (List.nodup_cons.1 hnd).1
  have hMQ : ∀ x ∈ M, x ∉ E.Q := by
    intro x hx hxQ
    have := hAiQ x (hMA x hx) hxQ
    exact hzM (by rw [hz, ← this]; exact hx)
  have hω : E.D.ω = K.ω := hO.hω
  have hMω : E.D.ω ∉ M := fun h => hAiω (hω ▸ hMA _ h)
  have hML : ∀ x ∈ M, x ∈ E.Lset := by
    intro x hx
    have hr : E.D.Γ.ReachIn {w | w ∈ E.D.Γ.verts ∧ w ≠ E.D.ω ∧ w ∉ {z | z ∈ E.Q}}
        (E.D.t ⟨2 * (j + 1) + 2 - 1, by omega⟩) x :=
      PGraph.peel_reach_prefix hM.reverse (List.mem_reverse.2 hx) (fun w hw =>
        ⟨hM.mem_verts (List.mem_reverse.1 hw),
          fun e => hMω (by rw [← e]; exact List.mem_reverse.1 hw),
          hMQ w (List.mem_reverse.1 hw)⟩)
    refine E.peel_mem_Lset.2 ⟨hM.mem_verts hx, fun e => hMω (by rw [← e]; exact hx), hMQ x hx,
      ⟨2 * (j + 1) + 2 - 1, by omega⟩, (by show 2 * (j + 1) + 2 - 1 < 2 * (j + 1) + 2; omega), hr⟩
  have hu0L : u0 ∈ E.Lset := hML u0 hM.first_mem
  -- `A''`
  have hA''A : ∀ x ∈ A'', x ∈ A (j + 2) := fun x hx => hpre.subset hx
  have hA''ω : E.D.ω ∉ A'' := fun h => hA.avoid (j + 2) (by omega) (by omega) (hω ▸ hA''A _ h)
  have hA''Ai : ∀ x ∈ A'', x ∉ A (j + 1 + 2) := fun x hx hx' =>
    hA.disj (j + 2) (j + 1 + 2) (by omega) (by omega) (by omega) (by omega) (by omega)
      (hA''A x hx) hx'
  have hA''Q : ∀ x ∈ A'', x ∈ E'.Q → x = z'' :=
    fun x hx hxQ => ht'' x hx (hD1seg ▸ hO'.hQ x hxQ)
  have ht1 : (E.old.rotate ⟨1, by omega⟩).t ⟨2 * j + 2 - 1, by omega⟩ = K.t ⟨2 * j + 2, by omega⟩ :=
    hD1t _ _ _ _ (by rw [Nat.mod_eq_of_lt (by omega)]; omega)
  have hA''D1 : (E.old.rotate ⟨1, by omega⟩).Γ.IsPathFT A''
      ((E.old.rotate ⟨1, by omega⟩).t ⟨2 * j + 2 - 1, by omega⟩) z'' := by
    rw [ht1]; exact hA''
  have hA''Pd : ∀ x ∈ A'', x ∉ Pd' :=
    gb_avoid_Pd hO' hA''D1 hA''ω (hO'.hPdt _) hA''Q
  have hz''1 : z'' ∈ (E.old.rotate ⟨1, by omega⟩).seg ⟨2 * j + 2, by omega⟩ := by
    rw [hD1seg]; exact hz''
  have hz''Q : z'' ∈ E'.Q :=
    ((hO'.hseg z'' hz''1).resolve_right (hA''Pd z'' hA''.last_mem))
  obtain ⟨q, hq, hqz⟩ := E'.mem_Q.1 hz''Q
  have hq0 : E'.qi 0 = E.D.t ⟨2 * (j + 1) + 2 - 1, by omega⟩ := by
    rw [E'.qi_zero, hO'.ht, htm1]
    exact hD1t _ _ _ _ (by rw [Nat.mod_eq_of_lt (by omega)]; omega)
  have hq1 : 1 ≤ q := by
    rcases Nat.eq_zero_or_pos q with h | h
    · exfalso
      rw [h, hq0] at hqz
      exact hA''Ai z'' hA''.last_mem (by rw [← hqz, htm1]; exact hAi.first_mem)
    · exact h
  -- (II)：`A_i` 上（除 `z` 外）的点位置不晚于 `q`
  have hII : ∀ x ∈ M, ∀ p, PosOf (E.old.rotate ⟨1, by omega⟩) Pd' E' x p → p ≤ q := by
    intro x hx p hp
    have hr : E.D.Γ.ReachIn {w | w ∈ E.old.Γ.verts ∧ w ≠ E.D.ω ∧ w ∉ A''}
        (E.D.t ⟨2 * (j + 1) + 2 - 1, by omega⟩) x :=
      PGraph.peel_reach_prefix hM.reverse (List.mem_reverse.2 hx) (fun w hw =>
        ⟨Finset.mem_insert_of_mem (hML w (List.mem_reverse.1 hw)),
          fun e => hMω (by rw [← e]; exact List.mem_reverse.1 hw),
          fun h => hA''Ai w h (hMA w (List.mem_reverse.1 hw))⟩)
    have hr' := E.peel_old_inducedIn.reachIn_of hr (fun w hw => hw.1)
    rw [← hq0] at hr'
    exact gb_reach_pos hO' hq hq1 (A := A'') (by rw [← hqz] at hA''D1; exact hA''D1) hA''ω
      (fun x hx hxQ => (hA''Q x hx hxQ).trans hqz.symm) hA''Pd hr' hp
  -- `u` 的位置
  obtain ⟨⟨hku, huL, hadj⟩, -, -⟩ := id hF
  have hu_seg := E.mem_old_seg_of_adj huL hku hadj
  have hidx : (⟨2 * (j + 1) + 2 - 1, by omega⟩ : Fin (2 * (j + 1) + 2)) = ⟨2 * j + 3, by omega⟩ :=
    Fin.ext (by show 2 * (j + 1) + 2 - 1 = 2 * j + 3; omega)
  rw [hidx, ← hD1seg] at hu_seg
  obtain ⟨p, hp⟩ := gb_pos_of_seg hO' hu_seg
  refine ⟨p, q, hq, hqz, ?_, hp⟩
  by_contra hpq
  push Not at hpq
  by_cases huM : u ∈ M
  · exact absurd (hII u huM p hp) (by omega)
  have hTmem : ∀ y p', PosOf (E.old.rotate ⟨1, by omega⟩) Pd' E' y p' → y ∈ E.Lset := by
    intro y p' h
    obtain ⟨hyv, hyω⟩ := gb_pos_mem hO' h
    exact (E.peel_mem_W.1 hyv).resolve_left hyω
  let T : Set V := {x | ∃ p', q < p' ∧ PosOf (E.old.rotate ⟨1, by omega⟩) Pd' E' x p'}
  have hT : ∀ x ∈ T, x ∉ M ∧ x ∈ E.Lset := by
    rintro x ⟨p', hp', hpos⟩
    exact ⟨fun hxM => absurd (hII x hxM p' hpos) (by omega), hTmem x p' hpos⟩
  have hlast : E'.qi (E'.Q.length - 1) = E.D.t ⟨0, by omega⟩ := by
    rw [E'.qi_last, hO'.ht, hEt]
    exact hD1t _ _ _ _ (by rw [show 2 * j + 2 + 1 + 1 = 2 * (j + 1) + 2 by omega, Nat.mod_self])
  have hplen := hp.1
  have ht0 : E.D.t ⟨0, by omega⟩ ∈ T :=
    ⟨E'.Q.length - 1, by omega, by omega, Or.inl hlast⟩
  have hroute := gb_route hO' (gb_noFree_rot E _) hp (T := T)
    (fun y p' hpp' hpos => ⟨p', by omega, hpos⟩)
  rw [hlast] at hroute
  exact E.gb_order (by omega) hiz hM hMQ hMω hzu0 hu0L hF hk0 hT ⟨p, hpq, hp⟩ ht0
    (E.peel_old_inducedIn.reachIn hroute)

end PDisc

end GNW
