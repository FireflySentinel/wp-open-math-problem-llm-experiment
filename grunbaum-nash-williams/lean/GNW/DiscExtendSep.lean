module

public import GNW.DiscExtendBasic

@[expose] public section

/-!
# 2.2：分隔（圈的两侧）

* 外边 `OutEdge k y`：`qi k` 的邻点中除 `prev k`、`nxt k` 外的点；次序 `OutLt`（先按 `Q` 的下标，同一点按 `aIdx`）。
* **分隔引理** `sep`：圈 `C = [qi k3, …, qi k1] ++ O`（`O` 不碰 `Q` 与 `ω`）；严格位于 `C` 在 `qi k1`、`qi k3`
  处两条外边之间的外边，其外端在避开 `C` 的图中连不到 `ω`。
* 推论：组内连续 `contiguous`；只接 `Q` 的部分与弦不跨过接边 `noStraddleX`、`noStraddleChord`；
  第一条（最后一条）接边之后（之前）的部分不在第 `m-1`（`m+1`）段上露出 `startSide`、`endSide`。
-/

open Classical

namespace GNW

namespace ExtData

variable {V : Type*} {m : ℕ} (E : ExtData V m)

/-- 外边。 -/
def OutEdge (k : ℕ) (y : V) : Prop :=
  k < E.Q.length ∧ E.D.Γ.adj (E.qi k) y ∧ y ≠ E.prev k ∧ y ≠ E.nxt k

/-- 外边的先后。 -/
def OutLt (k : ℕ) (y : V) (k' : ℕ) (y' : V) : Prop :=
  k < k' ∨ (k = k' ∧ E.aIdx k y < E.aIdx k' y')

/-- 接边的不严格先后。 -/
def AttLe (k : ℕ) (w : V) (k' : ℕ) (w' : V) : Prop :=
  E.AttLt k w k' w' ∨ (k = k' ∧ w = w')

/-! ### 一般的辅助引理 -/

section SepGen

variable {G : PGraph V}

/-- 可达的路可以只走在从起点可达的点上。 -/
lemma sep_reachIn_restrict {B : Set V} {u v : V} (h : G.ReachIn B u v) :
    G.ReachIn {y | y ∈ B ∧ G.ReachIn B u y} u v := by
  have key : ∀ y, G.ReachIn B u y → G.ReachIn {y | y ∈ B ∧ G.ReachIn B u y} u y := by
    intro y hy
    unfold PGraph.ReachIn at hy
    induction hy with
    | refl => exact Relation.ReflTransGen.refl
    | tail hab hbc ih =>
      exact Relation.ReflTransGen.tail ih
        ⟨hbc.1, ⟨hbc.2.1, hab⟩, ⟨hbc.2.2, Relation.ReflTransGen.tail hab hbc⟩⟩
  exact key v h

/-- 两侧函数沿避开圈的路不变。 -/
lemma sep_side_iff {C : List V} {side : V → Prop}
    (hs : ∀ u v, G.adj u v → u ∉ C → v ∉ C → (side u ↔ side v)) {A : Set V}
    {u v : V} (h : G.ReachIn A u v) (hA : ∀ y ∈ A, y ∉ C) : side u ↔ side v := by
  unfold PGraph.ReachIn at h
  induction h with
  | refl => exact Iff.rfl
  | tail _ hbc ih => exact ih.trans (hs _ _ hbc.1 (hA _ hbc.2.1) (hA _ hbc.2.2))

/-- 两条不交的路用一条边接起来。 -/
lemma sep_append_adj {l₁ l₂ : List V} {x u v y : V} (h₁ : G.IsPathFT l₁ x u)
    (h₂ : G.IsPathFT l₂ v y) (huv : G.adj u v) (hd : ∀ z ∈ l₁, z ∉ l₂) :
    G.IsPathFT (l₁ ++ l₂) x y := by
  obtain ⟨t, rfl⟩ := List.head?_eq_some_iff.1 h₂.2.1
  have hv : v ∉ l₁ := fun h => hd v h h₂.first_mem
  have h := G.isPathFT_append (h₁.concat huv hv) h₂ (by
    intro z hz1 hz2
    rcases List.mem_append.1 hz1 with hz | hz
    · exact absurd hz2 (hd z hz)
    · exact List.mem_singleton.1 hz)
  simpa using h

/-- 面上的点也在其后继半边所在的面上。 -/
lemma sep_onFace_shift {u v x : V} (h : G.adj u v) (hx : G.OnFace u v x) :
    G.OnFace v (G.rot v u) x := by
  obtain ⟨n, rfl⟩ := hx
  have h1 : G.DartOnFace u v (G.dartSeq u v n).1 (G.dartSeq u v n).2 := ⟨n, rfl⟩
  have h2 : G.DartOnFace v (G.rot v u) u v := G.dartOnFace_symm h (G.dartOnFace_one u v)
  obtain ⟨k, hk⟩ := G.dartOnFace_trans h2 h1
  exact ⟨k, by simp only [PGraph.faceSeq]; rw [hk]⟩

end SepGen

lemma sep_cycAt_of_getElem? {C : List V} (h : C ≠ []) {k : ℕ} {x : V}
    (hx : C[k % C.length]? = some x) : PGraph.cycAt C h k = x := by
  have hl : k % C.length < C.length := Nat.mod_lt _ (List.length_pos_of_ne_nil h)
  rw [List.getElem?_eq_getElem hl] at hx
  unfold PGraph.cycAt
  rw [List.get_eq_getElem]
  exact Option.some.inj hx

lemma sep_cycAt_len {C : List V} (h : C ≠ []) {p : ℕ} (hp : p = C.length) :
    PGraph.cycAt C h p = PGraph.cycAt C h 0 :=
  PGraph.cycAt_congr h (by rw [hp, Nat.mod_self, Nat.zero_mod])

lemma sep_cycAt_back {C : List V} (h : C ≠ []) {p q : ℕ} (hq : 1 ≤ q) (hp : p = q + C.length - 1) :
    PGraph.cycAt C h p = PGraph.cycAt C h (q - 1) :=
  PGraph.cycAt_congr h (by
    rw [hp, show q + C.length - 1 = q - 1 + C.length by omega, Nat.add_mod_right])

/-! ### 绕序 -/

lemma sep_aIdx_eq (k : ℕ) (y : V) :
    E.aIdx k y = ExtRot.idx E.D.Γ (E.qi k) (E.prev k) y := rfl

lemma attEdge_outEdge {k : ℕ} {w : V} (h : E.AttEdge k w) : E.OutEdge k w :=
  ⟨h.1, h.2.2, fun e => E.prev_not_mem_Lset k (e ▸ h.2.1),
    fun e => E.nxt_not_mem_Lset k (e ▸ h.2.1)⟩

lemma aIdx_prev {k : ℕ} : E.aIdx k (E.prev k) = 0 := by
  rw [E.sep_aIdx_eq]; exact ExtRot.idx_self

lemma aIdx_pos {k : ℕ} {y : V} (h : E.OutEdge k y) : 0 < E.aIdx k y := by
  rcases Nat.eq_zero_or_pos (E.aIdx k y) with h0 | h0
  · exfalso
    have hs := ExtRot.idx_spec (E.adj_prev h.1) h.2.1
    rw [← E.sep_aIdx_eq, h0, Function.iterate_zero, id_eq] at hs
    exact h.2.2.1 hs.symm
  · exact h0

lemma aIdx_lt_nxt {k : ℕ} {y : V} (h : E.OutEdge k y) : E.aIdx k y < E.aIdx k (E.nxt k) := by
  rw [E.sep_aIdx_eq, E.sep_aIdx_eq]
  have hb := E.adj_prev h.1
  have hn := E.adj_nxt h.1
  have h1 := (ExtRot.rot_eq_iff hb hn).1 (E.rot_nxt h.1)
  have h2 := ExtRot.idx_lt hb h.2.1
  have h3 : ExtRot.idx E.D.Γ (E.qi k) (E.prev k) y ≠
      ExtRot.idx E.D.Γ (E.qi k) (E.prev k) (E.nxt k) :=
    fun e => h.2.2.2 (ExtRot.idx_inj hb h.2.1 hn e)
  omega

lemma aIdx_inj {k : ℕ} {y y' : V} (hk : k < E.Q.length) (hy : E.D.Γ.adj (E.qi k) y)
    (hy' : E.D.Γ.adj (E.qi k) y') (h : E.aIdx k y = E.aIdx k y') : y = y' :=
  ExtRot.idx_inj (E.adj_prev hk) hy hy' h

/-- 接边的先后是全序：两条不同的接边必有先后。 -/
lemma attLt_trichotomy {k k' : ℕ} {w w' : V} (h : E.AttEdge k w) (h' : E.AttEdge k' w') :
    E.AttLt k w k' w' ∨ (k = k' ∧ w = w') ∨ E.AttLt k' w' k w := by
  rcases lt_trichotomy k k' with hlt | rfl | hgt
  · exact Or.inl (Or.inl hlt)
  · rcases lt_trichotomy (E.aIdx k w) (E.aIdx k w') with h1 | h2 | h3
    · exact Or.inl (Or.inr ⟨rfl, h1⟩)
    · exact Or.inr (Or.inl ⟨rfl, E.aIdx_inj h.1 h.2.2 h'.2.2 h2⟩)
    · exact Or.inr (Or.inr (Or.inr ⟨rfl, h3⟩))
  · exact Or.inr (Or.inr (Or.inl hgt))

/-! ### `prev`、`nxt` 与 `Q` 上的路 -/

lemma sep_prev_cases (k : ℕ) : E.prev k = E.D.ω ∨ (1 ≤ k ∧ E.prev k = E.qi (k - 1)) := by
  unfold prev
  split_ifs with h
  · exact Or.inl rfl
  · exact Or.inr ⟨by omega, rfl⟩

lemma sep_prev_eq {k : ℕ} (hk : 1 ≤ k) : E.prev k = E.qi (k - 1) := by
  unfold prev
  rw [ite_eq_right (by omega)]

lemma sep_nxt_cases (k : ℕ) :
    E.nxt k = E.D.ω ∨ (k + 1 < E.Q.length ∧ E.nxt k = E.qi (k + 1)) := by
  unfold nxt
  split_ifs with h
  · exact Or.inr ⟨h, rfl⟩
  · exact Or.inl rfl

lemma sep_nxt_eq {k : ℕ} (hk : k + 1 < E.Q.length) : E.nxt k = E.qi (k + 1) := by
  unfold nxt
  rw [ite_eq_left hk]

lemma sep_nxt_last {k : ℕ} (hk : ¬ k + 1 < E.Q.length) : E.nxt k = E.D.ω := by
  unfold nxt
  rw [ite_eq_right hk]

/-- 沿 `Q` 从 `qi a` 走到 `qi b`。 -/
lemma sep_qi_reach {A : Set V} {a b : ℕ} (hab : a ≤ b) (hb : b < E.Q.length)
    (hA : ∀ j, a ≤ j → j ≤ b → E.qi j ∈ A) : E.D.Γ.ReachIn A (E.qi a) (E.qi b) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  induction d with
  | zero => exact E.D.Γ.reachIn_refl A _
  | succ d ih =>
    have h1 := ih (by omega) (by omega) (fun j h1 h2 => hA j h1 (by omega))
    exact E.D.Γ.reachIn_trans h1 (E.D.Γ.reachIn_of_adj (E.qi_adj (by omega))
      (hA _ (by omega) (by omega)) (hA _ (by omega) (by omega)))

/-- 沿 `Q` 从 `qi b` 倒走到 `qi 0` 再到 `ω`。 -/
lemma sep_qi_reach_ω {A : Set V} {b : ℕ} (hb : b < E.Q.length)
    (hA : ∀ j ≤ b, E.qi j ∈ A) (hω : E.D.ω ∈ A) : E.D.Γ.ReachIn A (E.qi b) E.D.ω := by
  have h0 : E.D.Γ.adj (E.qi 0) E.D.ω := by
    rw [E.qi_zero]; exact E.D.Γ.adj_symm (E.D.t_adj _)
  exact E.D.Γ.reachIn_trans
    (E.D.Γ.reachIn_symm (E.sep_qi_reach (Nat.zero_le b) hb (fun j _ hj => hA j hj)))
    (E.D.Γ.reachIn_of_adj h0 (hA 0 (Nat.zero_le _)) hω)

/-! ### `qseg` -/

lemma sep_qseg_length (k1 k3 : ℕ) : (E.qseg k1 k3).length = k3 + 1 - k1 := by
  simp [qseg]

lemma sep_qseg_getElem? {k1 k3 i : ℕ} (hi : i < k3 + 1 - k1) :
    (E.qseg k1 k3)[i]? = some (E.qi (k3 - i)) := by
  rw [qseg, List.getElem?_map, List.getElem?_range hi]
  rfl

lemma sep_qseg_mem_Q {k1 k3 : ℕ} (hk3 : k3 < E.Q.length) {x : V} (hx : x ∈ E.qseg k1 k3) :
    x ∈ E.Q := by
  obtain ⟨j, -, hj, rfl⟩ := E.mem_qseg.1 hx
  exact E.qi_mem (by omega)

lemma sep_qseg_isPathFT {k1 k3 : ℕ} (hk : k1 ≤ k3) (hk3 : k3 < E.Q.length) :
    E.D.Γ.IsPathFT (E.qseg k1 k3) (E.qi k3) (E.qi k1) := by
  have hlen := E.sep_qseg_length k1 k3
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro h
    rw [h] at hlen
    simp at hlen
    omega
  · unfold qseg
    rw [List.isChain_map, List.isChain_range]
    intro i hi
    have h' := E.D.Γ.adj_symm (E.qi_adj (k := k3 - (i + 1)) (by omega))
    rw [show k3 - (i + 1) + 1 = k3 - i by omega] at h'
    exact h'
  · unfold qseg
    refine List.Nodup.map_on ?_ List.nodup_range
    intro a ha b hb hab
    simp only [List.mem_range] at ha hb
    have := E.qi_inj (by omega) (by omega) hab
    omega
  · intro x hx
    obtain ⟨j, -, hj, rfl⟩ := E.mem_qseg.1 hx
    exact E.qi_verts (by omega)
  · rw [List.head?_eq_getElem?, E.sep_qseg_getElem? (by omega), Nat.sub_zero]
  · rw [List.getLast?_eq_getElem?, hlen, E.sep_qseg_getElem? (by omega),
      show k3 - (k3 + 1 - k1 - 1) = k1 by omega]

lemma sep_qseg_append_isCycle {k1 k3 : ℕ} (hk : k1 ≤ k3) (hk3 : k3 < E.Q.length) {O : List V}
    {o1 o3 : V} (hO : E.D.Γ.IsPathFT O o1 o3) (hOQ : ∀ x ∈ O, x ∉ E.Q)
    (h1 : E.D.Γ.adj (E.qi k1) o1) (h3 : E.D.Γ.adj (E.qi k3) o3)
    (hlen : 3 ≤ k3 + 1 - k1 + O.length) : E.D.Γ.IsCycle (E.qseg k1 k3 ++ O) := by
  have hP := sep_append_adj (E.sep_qseg_isPathFT hk hk3) hO h1
    (fun z hz hzO => hOQ z hzO (E.sep_qseg_mem_Q hk3 hz))
  refine ⟨hP.1, ?_, E.qi k3, o3, hP.2.1, hP.2.2, E.D.Γ.adj_symm h3⟩
  rw [List.length_append, E.sep_qseg_length]
  exact hlen

lemma sep_qseg_isCycle_chord {k1 k3 : ℕ} (hk : k1 + 2 ≤ k3) (hk3 : k3 < E.Q.length)
    (ha : E.D.Γ.adj (E.qi k1) (E.qi k3)) : E.D.Γ.IsCycle (E.qseg k1 k3 ++ []) := by
  rw [List.append_nil]
  have hP := E.sep_qseg_isPathFT (k1 := k1) (k3 := k3) (by omega) hk3
  refine ⟨hP.1, ?_, E.qi k3, E.qi k1, hP.2.1, hP.2.2, ha⟩
  rw [E.sep_qseg_length]
  omega

/-! ### 圈 `qseg k1 k3 ++ O` 上的位置 -/

lemma sep_qpos_qi {k1 k3 : ℕ} {O : List V} (hne : E.qseg k1 k3 ++ O ≠ []) {q k : ℕ}
    (hq : q = k3 - k) (h1 : k1 ≤ k) (h3 : k ≤ k3) :
    PGraph.cycAt (E.qseg k1 k3 ++ O) hne q = E.qi k := by
  apply sep_cycAt_of_getElem?
  have hl : (E.qseg k1 k3 ++ O).length = k3 + 1 - k1 + O.length := by
    rw [List.length_append, E.sep_qseg_length]
  have hq1 : q < k3 + 1 - k1 + O.length := by omega
  have hq2 : q < (E.qseg k1 k3).length := by rw [E.sep_qseg_length]; omega
  rw [hl, Nat.mod_eq_of_lt hq1, List.getElem?_append_left hq2, E.sep_qseg_getElem? (by omega),
    show k3 - q = k by omega]

lemma sep_qpos_prev {k1 k3 : ℕ} {O : List V} (hne : E.qseg k1 k3 ++ O ≠ []) {q k : ℕ}
    (hq : q = k3 - k) (h1 : k1 < k) (h3 : k ≤ k3) :
    PGraph.cycAt (E.qseg k1 k3 ++ O) hne (q + 1) = E.prev k := by
  rw [E.sep_prev_eq (by omega)]
  exact E.sep_qpos_qi hne (by omega) (by omega) (by omega)

lemma sep_qpos_nxt {k1 k3 : ℕ} {O : List V} (hne : E.qseg k1 k3 ++ O ≠ []) {q k : ℕ}
    (hq : q = k3 - k) (h1 : k1 ≤ k) (h3 : k < k3) (hk3 : k3 < E.Q.length) :
    PGraph.cycAt (E.qseg k1 k3 ++ O) hne (q + (E.qseg k1 k3 ++ O).length - 1) = E.nxt k := by
  rw [E.sep_nxt_eq (by omega), sep_cycAt_back hne (q := q) (by omega) rfl]
  exact E.sep_qpos_qi hne (by omega) (by omega) (by omega)

lemma sep_qpos_o1 {k1 k3 : ℕ} {O : List V} (hne : E.qseg k1 k3 ++ O ≠ []) {q : ℕ}
    (hq : q = k3 - k1) (hk : k1 ≤ k3) :
    PGraph.cycAt (E.qseg k1 k3 ++ O) hne (q + 1) = (O ++ [E.qi k3]).headD E.D.ω := by
  apply sep_cycAt_of_getElem?
  rw [List.length_append, E.sep_qseg_length]
  cases O with
  | nil =>
    simp only [List.length_nil, Nat.add_zero, List.append_nil]
    rw [show q + 1 = k3 + 1 - k1 by omega, Nat.mod_self, E.sep_qseg_getElem? (by omega),
      Nat.sub_zero]
    rfl
  | cons a t =>
    have hq1 : q + 1 < k3 + 1 - k1 + (a :: t).length := by simp only [List.length_cons]; omega
    have hq2 : (E.qseg k1 k3).length ≤ q + 1 := by rw [E.sep_qseg_length]; omega
    rw [Nat.mod_eq_of_lt hq1, List.getElem?_append_right hq2, E.sep_qseg_length,
      show q + 1 - (k3 + 1 - k1) = 0 by omega]
    rfl

lemma sep_qpos_o3 {k1 k3 : ℕ} (hk : k1 ≤ k3) (hk3 : k3 < E.Q.length) {O : List V}
    (hne : E.qseg k1 k3 ++ O ≠ []) {q : ℕ} (hq : q = 0) :
    PGraph.cycAt (E.qseg k1 k3 ++ O) hne (q + (E.qseg k1 k3 ++ O).length - 1) =
      (E.qi k1 :: O).getLastD E.D.ω := by
  subst hq
  apply sep_cycAt_of_getElem?
  have hpos : 0 < (E.qseg k1 k3 ++ O).length := List.length_pos_of_ne_nil hne
  have hlt : (E.qseg k1 k3 ++ O).length - 1 < (E.qseg k1 k3 ++ O).length := by omega
  rw [Nat.zero_add, Nat.mod_eq_of_lt hlt, ← List.getLast?_eq_getElem?, List.getLast?_append,
    (E.sep_qseg_isPathFT hk hk3).2.2, List.getLastD_eq_getLast?, List.getLast?_cons]
  cases O.getLast? <;> rfl

lemma sep_o1_ne {k1 k3 : ℕ} (hk : k1 ≤ k3) (hk3 : k3 < E.Q.length) {O : List V}
    (hC : E.D.Γ.IsCycle (E.qseg k1 k3 ++ O)) (hO : ∀ x ∈ O, x ∉ E.Q ∧ x ≠ E.D.ω) :
    (O ++ [E.qi k3]).headD E.D.ω ≠ E.prev k1 ∧ (O ++ [E.qi k3]).headD E.D.ω ≠ E.nxt k1 := by
  have hlen := hC.2.1
  rw [List.length_append, E.sep_qseg_length] at hlen
  cases O with
  | nil =>
    simp only [List.length_nil] at hlen
    show E.qi k3 ≠ E.prev k1 ∧ E.qi k3 ≠ E.nxt k1
    constructor
    · rcases E.sep_prev_cases k1 with h | ⟨h1, h⟩ <;> rw [h]
      · exact E.qi_ne_ω hk3
      · intro e
        have := E.qi_inj hk3 (by omega) e
        omega
    · rw [E.sep_nxt_eq (by omega)]
      intro e
      have := E.qi_inj hk3 (by omega) e
      omega
  | cons a t =>
    show a ≠ E.prev k1 ∧ a ≠ E.nxt k1
    have ha := hO a (by simp)
    constructor
    · rcases E.sep_prev_cases k1 with h | ⟨h1, h⟩ <;> rw [h]
      · exact ha.2
      · intro e
        exact ha.1 (by rw [e]; exact E.qi_mem (by omega))
    · rcases E.sep_nxt_cases k1 with h | ⟨h1, h⟩ <;> rw [h]
      · exact ha.2
      · intro e
        exact ha.1 (by rw [e]; exact E.qi_mem h1)

/-- **分隔引理**。 -/
theorem sep {k1 k3 : ℕ} (hk : k1 ≤ k3) (hk3 : k3 < E.Q.length) {O : List V}
    (hC : E.D.Γ.IsCycle (E.qseg k1 k3 ++ O)) (hO : ∀ x ∈ O, x ∉ E.Q ∧ x ≠ E.D.ω)
    {k : ℕ} {w : V} (hw : E.OutEdge k w) (hwC : w ∉ E.qseg k1 k3 ++ O)
    (h1 : E.OutLt k1 ((O ++ [E.qi k3]).headD E.D.ω) k w)
    (h3 : E.OutLt k w k3 ((E.qi k1 :: O).getLastD E.D.ω)) :
    ¬ E.D.Γ.ReachIn {x | x ∉ E.qseg k1 k3 ++ O} w E.D.ω := by
  intro hreach
  have hne : E.qseg k1 k3 ++ O ≠ [] := hC.1.1
  obtain ⟨side, hs1, hs2, -, -⟩ := E.D.Γ.cycle_sides hC
  have hkk1 : k1 ≤ k := by rcases h1 with h | ⟨h, -⟩ <;> omega
  have hkk3 : k ≤ k3 := by rcases h3 with h | ⟨h, -⟩ <;> omega
  have hk1len : k1 < E.Q.length := by omega
  have hpos : 0 < (E.qseg k1 k3 ++ O).length := List.length_pos_of_ne_nil hne
  -- 圈在 `qi k1`、`qi k3` 处朝 `O` 一侧的邻点
  have hadj1 : E.D.Γ.adj (E.qi k1) ((O ++ [E.qi k3]).headD E.D.ω) := by
    have h := E.D.Γ.cycAt_adj hne hC (k3 - k1)
    rwa [E.sep_qpos_qi hne rfl le_rfl hk, E.sep_qpos_o1 hne rfl hk] at h
  have hadj3 : E.D.Γ.adj (E.qi k3) ((E.qi k1 :: O).getLastD E.D.ω) := by
    have h := E.D.Γ.cycAt_adj hne hC (0 + (E.qseg k1 k3 ++ O).length - 1)
    rw [E.sep_qpos_o3 hk hk3 hne rfl,
      sep_cycAt_len hne (p := 0 + (E.qseg k1 k3 ++ O).length - 1 + 1) (by omega),
      E.sep_qpos_qi hne (q := 0) (k := k3) (by omega) hk le_rfl] at h
    exact E.D.Γ.adj_symm h
  have hO1 : E.OutEdge k1 ((O ++ [E.qi k3]).headD E.D.ω) := by
    obtain ⟨hp, hn⟩ := E.sep_o1_ne hk hk3 hC hO
    exact ⟨hk1len, hadj1, hp, hn⟩
  have hb1 := E.adj_prev hk1len
  -- `ω` 与 `Q` 在 `k1` 之前的点不在圈上
  have hlow : ∀ y, (y = E.D.ω ∨ ∃ j < k1, y = E.qi j) → y ∉ E.qseg k1 k3 ++ O := by
    intro y hy hyC
    rcases List.mem_append.1 hyC with hq | ho
    · obtain ⟨j', hj1, hj3, rfl⟩ := E.mem_qseg.1 hq
      rcases hy with h | ⟨j, hj, h⟩
      · exact E.qi_ne_ω (by omega) h
      · have := E.qi_inj (by omega) (by omega) h
        omega
    · rcases hy with rfl | ⟨j, hj, rfl⟩
      · exact (hO _ ho).2 rfl
      · exact (hO _ ho).1 (E.qi_mem (by omega))
  have hpC : E.prev k1 ∉ E.qseg k1 k3 ++ O := by
    apply hlow
    rcases E.sep_prev_cases k1 with h | ⟨h1, h⟩
    · exact Or.inl h
    · exact Or.inr ⟨k1 - 1, by omega, h⟩
  have hpω : E.D.Γ.ReachIn {x | x ∉ E.qseg k1 k3 ++ O} (E.prev k1) E.D.ω := by
    rcases E.sep_prev_cases k1 with h | ⟨h1, h⟩
    · rw [h]; exact E.D.Γ.reachIn_refl _ _
    · rw [h]
      exact E.sep_qi_reach_ω (by omega) (fun j hj => hlow _ (Or.inr ⟨j, by omega, rfl⟩))
        (hlow _ (Or.inl rfl))
  -- `prev k1` 在另一侧
  have hsp : ¬ side (E.prev k1) := by
    have hpos1 := E.sep_qpos_qi hne (q := k3 - k1) (k := k1) rfl le_rfl hk
    have hpadj : E.D.Γ.adj (PGraph.cycAt _ hne (k3 - k1)) (E.prev k1) := by
      rw [hpos1]; exact hb1
    apply (hs2 (k3 - k1) (E.prev k1) hpadj hpC).2
    rw [hpos1, E.sep_qpos_o1 hne rfl hk]
    have hR : ∃ y, PGraph.cycAt _ hne (k3 - k1 + (E.qseg k1 k3 ++ O).length - 1) = y ∧
        E.D.Γ.adj (E.qi k1) y ∧ E.aIdx k1 ((O ++ [E.qi k3]).headD E.D.ω) < E.aIdx k1 y := by
      rcases hk.lt_or_eq with hlt | heq
      · exact ⟨_, E.sep_qpos_nxt hne rfl le_rfl hlt hk3, E.adj_nxt hk1len, E.aIdx_lt_nxt hO1⟩
      · rw [show k3 - k1 = 0 by omega]
        refine ⟨_, E.sep_qpos_o3 hk hk3 hne rfl, ?_, ?_⟩
        · have h := hadj3
          rw [← heq] at h
          exact h
        · rcases h1 with h1 | ⟨e1, h1⟩
          · omega
          rcases h3 with h3 | ⟨e3, h3⟩
          · omega
          rw [← e1] at h1 h3
          rw [← heq] at h3
          exact lt_trans h1 h3
    obtain ⟨y, hy, hya, hyi⟩ := hR
    rw [hy]
    exact ExtRot.inArc_of_idx_wrap hb1 hya hadj1 hb1 hyi
      (Or.inr (by show E.aIdx k1 (E.prev k1) < _; rw [E.aIdx_prev]; exact E.aIdx_pos hO1))
  -- `w` 在 `side` 一侧
  have hsw : side w := by
    have hposk := E.sep_qpos_qi hne (q := k3 - k) (k := k) rfl hkk1 hkk3
    have hwadj : E.D.Γ.adj (PGraph.cycAt _ hne (k3 - k)) w := by
      rw [hposk]; exact hw.2.1
    apply (hs2 (k3 - k) w hwadj hwC).1
    rw [hposk]
    have hb := E.adj_prev hw.1
    have hpw : E.aIdx k (E.prev k) < E.aIdx k w := by rw [E.aIdx_prev]; exact E.aIdx_pos hw
    have hL : ∃ x, PGraph.cycAt _ hne (k3 - k + 1) = x ∧ E.D.Γ.adj (E.qi k) x ∧
        E.aIdx k x < E.aIdx k w := by
      rcases Nat.lt_or_ge k1 k with hlt | hge
      · exact ⟨_, E.sep_qpos_prev hne rfl hlt hkk3, hb, hpw⟩
      · have e : k1 = k := by omega
        rw [show k3 - k = k3 - k1 by omega]
        refine ⟨_, E.sep_qpos_o1 hne rfl hk, ?_, ?_⟩
        · rw [← e]; exact hadj1
        · rcases h1 with h1 | ⟨-, h1⟩
          · omega
          · rw [← e] at h1 ⊢; exact h1
    have hR : ∃ y, PGraph.cycAt _ hne (k3 - k + (E.qseg k1 k3 ++ O).length - 1) = y ∧
        E.D.Γ.adj (E.qi k) y ∧ E.aIdx k w < E.aIdx k y := by
      rcases Nat.lt_or_ge k k3 with hlt | hge
      · exact ⟨_, E.sep_qpos_nxt hne rfl hkk1 hlt hk3, E.adj_nxt hw.1, E.aIdx_lt_nxt hw⟩
      · have e : k = k3 := by omega
        rw [show k3 - k = 0 by omega]
        refine ⟨_, E.sep_qpos_o3 hk hk3 hne rfl, ?_, ?_⟩
        · rw [e]; exact hadj3
        · rcases h3 with h3 | ⟨-, h3⟩
          · omega
          · rw [e] at h3 ⊢; exact h3
    obtain ⟨x, hx, hxa, hxi⟩ := hL
    obtain ⟨y, hy, hya, hyi⟩ := hR
    rw [hx, hy]
    exact ExtRot.inArc_of_idx hb hxa hya hw.2.1 hxi hyi
  have hsω : ¬ side E.D.ω := fun h => hsp ((sep_side_iff hs1 hpω (fun y hy => hy)).2 h)
  exact hsω ((sep_side_iff hs1 hreach (fun y hy => hy)).1 hsw)

/-! ### 旧图通往 `ω`；绕开一组 -/

/-- 旧图的点在旧图内连到 `ω`。 -/
lemma sep_Lset_reach_ω {x : V} (hx : x ∈ E.Lset) :
    E.D.Γ.ReachIn {y | y = E.D.ω ∨ y ∈ E.Lset} x E.D.ω := by
  obtain ⟨hxv, hxω, hxQ, i, hi, hr⟩ := Finset.mem_filter.1 hx
  unfold PDisc.ReachOff at hr
  have hr' := sep_reachIn_restrict hr
  have h1 : E.D.Γ.ReachIn {y | y = E.D.ω ∨ y ∈ E.Lset} (E.D.t i) x := by
    refine E.D.Γ.reachIn_mono ?_ hr'
    rintro y ⟨⟨hyv, hyω, hyQ⟩, hy⟩
    exact Or.inr (Finset.mem_filter.2 ⟨hyv, hyω, hyQ, i, hi, hy⟩)
  exact E.D.Γ.reachIn_trans (E.D.Γ.reachIn_symm h1)
    (E.D.Γ.reachIn_of_adj (E.D.Γ.adj_symm (E.D.t_adj i)) (Or.inr (E.t_lt_mem_Lset hi))
      (Or.inl rfl))

variable {π' : Pairing m} (P' : E.old.Linkage π')

lemma sep_sel_iff {w1 x : V} (hx : x ∈ P'.sel) :
    E.SameGroup P' w1 x ↔ E.anchors P' w1 = {x} :=
  ⟨fun h => E.sameGroup_sel P' h hx, fun h => Or.inl ⟨x, h, E.anchors_of_sel P' hx⟩⟩

/-- 已选点 `p` 不在 `w1` 的组中：沿旧接线避开这组走到旧端点，再到 `ω`。 -/
lemma sep_escape_sel {w1 p : V} (hp : p ∈ P'.sel) (hng : ¬ E.SameGroup P' w1 p) :
    E.D.Γ.ReachIn {x | x = E.D.ω ∨ (x ∈ E.Lset ∧ ¬ E.SameGroup P' w1 x)} p E.D.ω := by
  have key : ∀ r' : V, p ≠ r' → (∀ x ∈ P'.sel, E.SameGroup P' w1 x → x = r') →
      E.D.Γ.ReachIn {x | x = E.D.ω ∨ (x ∈ E.Lset ∧ ¬ E.SameGroup P' w1 x)} p E.D.ω := by
    intro r' hpr hr'
    obtain ⟨i, l, hl, hlsel, hrl⟩ := E.exists_route P' hp r' hpr
    have hA : ∀ x ∈ l, x ∈ {x | x = E.D.ω ∨ (x ∈ E.Lset ∧ ¬ E.SameGroup P' w1 x)} := by
      intro x hx
      refine Or.inr ⟨E.sel_sub_Lset P' (hlsel x hx), fun hg => hrl ?_⟩
      rw [← hr' x (hlsel x hx) hg]
      exact hx
    exact E.D.Γ.reachIn_trans (hl.reachIn hA)
      (E.D.Γ.reachIn_of_adj (E.D.Γ.adj_symm (E.D.t_adj _)) (hA _ hl.last_mem) (Or.inl rfl))
  by_cases hr : ∃ r, E.anchors P' w1 = {r}
  · obtain ⟨r, hr⟩ := hr
    refine key r (fun e => hng ((E.sep_sel_iff P' hp).2 (by rw [e]; exact hr))) ?_
    intro x hx hg
    have h := (E.sep_sel_iff P' hx).1 hg
    rw [hr] at h
    exact (Finset.singleton_inj.1 h).symm
  · refine key E.D.ω (fun e => E.ω_not_mem_sel P' (e ▸ hp)) ?_
    intro x hx hg
    exact absurd ⟨x, (E.sep_sel_iff P' hx).1 hg⟩ hr

/-- 不在 `w1` 组中的旧图点：先在自己的旧遗漏分支内走到一个不属于这组的锚点，再沿旧接线到 `ω`。 -/
lemma sep_escape {w1 w : V} (hw : w ∈ E.Lset) (hng : ¬ E.SameGroup P' w1 w) :
    E.D.Γ.ReachIn {x | x = E.D.ω ∨ (x ∈ E.Lset ∧ ¬ E.SameGroup P' w1 x)} w E.D.ω := by
  by_cases hws : w ∈ P'.sel
  · exact E.sep_escape_sel P' hws hng
  obtain ⟨p, hp, hpg⟩ : ∃ p ∈ E.anchors P' w, ¬ E.SameGroup P' w1 p := by
    by_contra hall
    push Not at hall
    obtain ⟨p, hp⟩ := E.anchors_nonempty P' hw
    have hp1 := (E.sep_sel_iff P' (E.anchors_sub_sel P' hw hp)).1 (hall p hp)
    apply hng
    refine Or.inl ⟨p, hp1, Finset.eq_singleton_iff_unique_mem.2 ⟨hp, fun q hq => ?_⟩⟩
    have hq1 := (E.sep_sel_iff P' (E.anchors_sub_sel P' hw hq)).1 (hall q hq)
    rw [hp1] at hq1
    exact (Finset.singleton_inj.1 hq1).symm
  obtain ⟨hpsel, z, hz, hzp⟩ := (E.mem_anchors P' hw hws).1 hp
  have hnot : ∀ y ∈ E.OComp P' w, ¬ E.SameGroup P' w1 y := fun y hy hg =>
    hng (E.sameGroup_trans P' hg (E.sameGroup_symm P' (E.sameGroup_of_OComp P' hw hws hy)))
  have hwz : E.D.Γ.ReachIn {x | x = E.D.ω ∨ (x ∈ E.Lset ∧ ¬ E.SameGroup P' w1 x)} w z := by
    have h := sep_reachIn_restrict hz.2.2
    refine E.D.Γ.reachIn_mono ?_ h
    rintro y ⟨⟨hyL, hys⟩, hy⟩
    exact Or.inr ⟨hyL, hnot y ⟨hyL, hys, hy⟩⟩
  exact E.D.Γ.reachIn_trans hwz (E.D.Γ.reachIn_trans
    (E.D.Γ.reachIn_of_adj hzp (Or.inr ⟨hz.1, hnot z hz⟩)
      (Or.inr ⟨E.sel_sub_Lset P' hpsel, hpg⟩))
    (E.sep_escape_sel P' hpsel hpg))

/-- **组内连续**：同组两条接边之间的接边也在这组。 -/
theorem contiguous {k1 k3 k : ℕ} {w1 w3 w : V} (h1 : E.AttEdge k1 w1) (h3 : E.AttEdge k3 w3)
    (hg : E.SameGroup P' w1 w3) (h : E.AttEdge k w) (hl : E.AttLe k1 w1 k w)
    (hr : E.AttLe k w k3 w3) : E.SameGroup P' w1 w := by
  by_contra hng
  have hl' : E.AttLt k1 w1 k w := by
    rcases hl with hl | ⟨rfl, rfl⟩
    · exact hl
    · exact absurd (E.sameGroup_refl P' h1.2.1) hng
  have hr' : E.AttLt k w k3 w3 := by
    rcases hr with hr | ⟨rfl, rfl⟩
    · exact hr
    · exact absurd hg hng
  obtain ⟨O, hO, hOg⟩ := E.D.Γ.exists_isPathFT_of_reachIn (E.sameGroup_reach P' hg)
    (E.Lset_verts h1.2.1) (E.sameGroup_refl P' h1.2.1)
  have hOg' : ∀ x ∈ O, E.SameGroup P' w1 x := hOg
  have hk13 : k1 ≤ k3 := by
    rcases hl' with h | ⟨h, -⟩ <;> rcases hr' with h' | ⟨h', -⟩ <;> omega
  have hOL : ∀ x ∈ O, x ∈ E.Lset := fun x hx => (E.sameGroup_mem_Lset P' (hOg' x hx)).2
  have hlen : 3 ≤ k3 + 1 - k1 + O.length := by
    rcases hk13.lt_or_eq with hlt | heq
    · have := List.length_pos_of_ne_nil hO.1.ne_nil
      omega
    · have hne : w1 ≠ w3 := by
        rintro rfl
        rcases hl' with h | ⟨e, h⟩ <;> rcases hr' with h' | ⟨e', h'⟩
        · omega
        · omega
        · omega
        · rw [← e] at h h'
          rw [← heq] at h'
          omega
      have := hO.two_le_length hne
      omega
  have hC := E.sep_qseg_append_isCycle hk13 h3.1 hO (fun x hx => E.Lset_not_Q (hOL x hx))
    h1.2.2 h3.2.2 hlen
  have hhead : (O ++ [E.qi k3]).headD E.D.ω = w1 := by
    obtain ⟨t, rfl⟩ := List.head?_eq_some_iff.1 hO.2.1
    rfl
  have hlast : (E.qi k1 :: O).getLastD E.D.ω = w3 := by
    rw [List.getLastD_eq_getLast?, List.getLast?_cons, hO.2.2]
    rfl
  refine E.sep hk13 h3.1 hC (fun x hx => ⟨E.Lset_not_Q (hOL x hx), E.Lset_ne_ω (hOL x hx)⟩)
    (E.attEdge_outEdge h) ?_ (by rw [hhead]; exact hl') (by rw [hlast]; exact hr') ?_
  · intro hwC
    rcases List.mem_append.1 hwC with hq | ho
    · exact E.Lset_not_Q h.2.1 (E.sep_qseg_mem_Q h3.1 hq)
    · exact hng (hOg' w ho)
  · refine E.D.Γ.reachIn_mono ?_ (E.sep_escape P' h.2.1 hng)
    intro x hx
    simp only [Set.mem_ofPred_eq]
    intro hxC
    rcases List.mem_append.1 hxC with hq | ho
    · have hxQ := E.sep_qseg_mem_Q h3.1 hq
      rcases hx with rfl | ⟨hxL, -⟩
      · exact E.hQω hxQ
      · exact E.Lset_not_Q hxL hxQ
    · rcases hx with rfl | ⟨-, hxg⟩
      · exact E.Lset_ne_ω (hOL _ ho) rfl
      · exact hxg (hOg' x ho)

/-- 只接 `Q` 的部分不跨过接边。 -/
theorem noStraddleX {j1 j3 k : ℕ} {y1 y3 w : V} (hk : j1 < k ∧ k < j3) (hj3 : j3 < E.Q.length)
    (hy1 : E.IsX y1) (hy3 : E.IsX y3) (a1 : E.D.Γ.adj (E.qi j1) y1) (a3 : E.D.Γ.adj (E.qi j3) y3)
    (hr : E.D.Γ.ReachIn {x | E.IsX x} y1 y3) (h : E.AttEdge k w) : False := by
  obtain ⟨O, hO, hOX⟩ := E.D.Γ.exists_isPathFT_of_reachIn hr hy1.1 hy1
  have hOX' : ∀ x ∈ O, E.IsX x := hOX
  have hOpos := List.length_pos_of_ne_nil hO.1.ne_nil
  have hC := E.sep_qseg_append_isCycle (k1 := j1) (k3 := j3) (by omega) hj3 hO
    (fun x hx => (hOX' x hx).2.2.1) a1 a3 (by omega)
  refine E.sep (by omega) hj3 hC (fun x hx => ⟨(hOX' x hx).2.2.1, (hOX' x hx).2.1⟩)
    (E.attEdge_outEdge h) ?_ (Or.inl hk.1) (Or.inl hk.2) ?_
  · intro hwC
    rcases List.mem_append.1 hwC with hq | ho
    · exact E.Lset_not_Q h.2.1 (E.sep_qseg_mem_Q hj3 hq)
    · exact (hOX' w ho).2.2.2 h.2.1
  · refine E.D.Γ.reachIn_mono ?_ (E.sep_Lset_reach_ω h.2.1)
    intro x hx
    simp only [Set.mem_ofPred_eq]
    intro hxC
    rcases List.mem_append.1 hxC with hq | ho
    · have hxQ := E.sep_qseg_mem_Q hj3 hq
      rcases hx with rfl | hxL
      · exact E.hQω hxQ
      · exact E.Lset_not_Q hxL hxQ
    · rcases hx with rfl | hxL
      · exact (hOX' _ ho).2.1 rfl
      · exact (hOX' x ho).2.2.2 hxL

/-- `Q` 的弦不跨过接边。 -/
theorem noStraddleChord {j1 j3 k : ℕ} {w : V} (hk : j1 < k ∧ k < j3) (hj3 : j3 < E.Q.length)
    (ha : E.D.Γ.adj (E.qi j1) (E.qi j3)) (h : E.AttEdge k w) : False := by
  have hC := E.sep_qseg_isCycle_chord (by omega) hj3 ha
  refine E.sep (O := []) (by omega) hj3 hC (by simp) (E.attEdge_outEdge h) ?_
    (Or.inl hk.1) (Or.inl hk.2) ?_
  · rw [List.append_nil]
    exact fun hq => E.Lset_not_Q h.2.1 (E.sep_qseg_mem_Q hj3 hq)
  · refine E.D.Γ.reachIn_mono ?_ (E.sep_Lset_reach_ω h.2.1)
    intro x hx
    simp only [Set.mem_ofPred_eq, List.append_nil]
    intro hq
    have hxQ := E.sep_qseg_mem_Q hj3 hq
    rcases hx with rfl | hxL
    · exact E.hQω hxQ
    · exact E.Lset_not_Q hxL hxQ

/-! ### 起点侧、终点侧 -/

/-- 单锚点组：从 `w1` 经组内走到锚点，再沿旧接线走到一个旧端点。 -/
lemma sep_groupPath {w1 : V} (hw1 : w1 ∈ E.Lset) (hone : ¬ E.TwoAnchor P' w1) :
    ∃ (M : List V) (i : Fin m), E.D.Γ.IsPathFT M w1 (E.D.t (Fin.castLE (by omega) i)) ∧
      ∀ y ∈ M, y ∈ E.Lset ∧ (E.SameGroup P' w1 y ∨ y ∈ P'.sel) := by
  obtain ⟨r1, hr1⟩ : ∃ r, E.anchors P' w1 = {r} := by
    by_cases hws : w1 ∈ P'.sel
    · exact ⟨w1, E.anchors_of_sel P' hws⟩
    · have he : E.anchors P' w1 = E.old.Γ.att P'.S w1 := by
        unfold anchors; rw [ite_eq_right hws]
      have hc : (E.anchors P' w1).card ≤ 1 := by
        rw [he]
        by_contra hc
        exact hone ⟨hws, by omega⟩
      obtain ⟨r, hr⟩ := E.anchors_nonempty P' hw1
      exact ⟨r, Finset.eq_singleton_iff_unique_mem.2
        ⟨hr, fun q hq => Finset.card_le_one.1 hc q hq r hr⟩⟩
  have hr1sel : r1 ∈ P'.sel :=
    E.anchors_sub_sel P' hw1 (by rw [hr1]; exact Finset.mem_singleton_self _)
  have hg : E.SameGroup P' w1 r1 := Or.inl ⟨r1, hr1, E.anchors_of_sel P' hr1sel⟩
  obtain ⟨L1, hL1, hL1g⟩ := E.D.Γ.exists_isPathFT_of_reachIn (E.sameGroup_reach P' hg)
    (E.Lset_verts hw1) (E.sameGroup_refl P' hw1)
  have hL1g' : ∀ z ∈ L1, E.SameGroup P' w1 z := hL1g
  obtain ⟨i, R, hR, hRsel, -⟩ := E.exists_route P' hr1sel E.D.ω
    (fun e => E.ω_not_mem_sel P' (e ▸ hr1sel))
  refine ⟨L1 ++ R.tail, i, E.D.Γ.isPathFT_append hL1 hR ?_, ?_⟩
  · intro z hz1 hz2
    have h := E.sameGroup_sel P' (hL1g' z hz1) (hRsel z hz2)
    rw [hr1] at h
    exact (Finset.singleton_inj.1 h).symm
  · intro y hy
    rcases List.mem_append.1 hy with hy | hy
    · exact ⟨(E.sameGroup_mem_Lset P' (hL1g' y hy)).2, Or.inl (hL1g' y hy)⟩
    · have h := hRsel y (List.mem_of_mem_tail hy)
      exact ⟨E.sel_sub_Lset P' h, Or.inr h⟩

lemma sep_ωcons_isCycle {N : List V} {a b : V} (hN : E.D.Γ.IsPathFT N a b) (hω : E.D.ω ∉ N)
    (ha : E.D.Γ.adj E.D.ω a) (hb : E.D.Γ.adj b E.D.ω) (hlen : 2 ≤ N.length) :
    E.D.Γ.IsCycle (E.D.ω :: N) := by
  have h := hN.cons ha hω
  refine ⟨h.1, ?_, E.D.ω, b, h.2.1, h.2.2, hb⟩
  simp only [List.length_cons]
  omega

lemma sep_finRotate :
    finRotate (m + 2) ⟨m - 1, by have := E.hm; omega⟩ = ⟨m, by omega⟩ := by
  have := E.hm
  apply Fin.ext
  rw [coe_finRotate_of_ne_last]
  · show m - 1 + 1 = m
    omega
  · intro h
    have h' := congrArg Fin.val h
    simp only [Fin.val_last] at h'
    omega

lemma sep_spos_ω {L : List V} (h : E.D.ω :: L ≠ []) : PGraph.cycAt _ h 0 = E.D.ω := by
  apply sep_cycAt_of_getElem?
  simp

/-- 起点侧的圈 `[ω, qi 0, …, qi s] ++ M`。 -/
def sepC1 (s : ℕ) (M : List V) : List V := E.D.ω :: ((E.qseg 0 s).reverse ++ M)

lemma sep_sC1_length (s : ℕ) (M : List V) : (E.sepC1 s M).length = s + 2 + M.length := by
  unfold sepC1
  rw [List.length_cons, List.length_append, List.length_reverse, E.sep_qseg_length]
  omega

lemma sep_spos_qi {s : ℕ} {M : List V} (h : E.sepC1 s M ≠ []) {p j : ℕ} (hp : p = j + 1)
    (hj : j ≤ s) : PGraph.cycAt _ h p = E.qi j := by
  apply sep_cycAt_of_getElem?
  subst hp
  have hl1 : j + 1 < s + 2 + M.length := by omega
  have hl2 : j < ((E.qseg 0 s).reverse).length := by
    rw [List.length_reverse, E.sep_qseg_length]; omega
  have hl3 : j < (E.qseg 0 s).length := by rw [E.sep_qseg_length]; omega
  rw [E.sep_sC1_length, Nat.mod_eq_of_lt hl1]
  unfold sepC1
  rw [List.getElem?_cons_succ, List.getElem?_append_left hl2, List.getElem?_reverse hl3,
    E.sep_qseg_length, E.sep_qseg_getElem? (by omega), show s - (s + 1 - 0 - 1 - j) = j by omega]

lemma sep_spos_w {s : ℕ} {M : List V} {w1 : V} (hM : M.head? = some w1)
    (h : E.sepC1 s M ≠ []) {p : ℕ} (hp : p = s + 1 + 1) : PGraph.cycAt _ h p = w1 := by
  apply sep_cycAt_of_getElem?
  subst hp
  obtain ⟨t, rfl⟩ := List.head?_eq_some_iff.1 hM
  have hl1 : s + 1 + 1 < s + 2 + (w1 :: t).length := by simp only [List.length_cons]; omega
  have hl2 : ((E.qseg 0 s).reverse).length ≤ s + 1 := by
    rw [List.length_reverse, E.sep_qseg_length]; omega
  rw [E.sep_sC1_length, Nat.mod_eq_of_lt hl1]
  unfold sepC1
  rw [List.getElem?_cons_succ, List.getElem?_append_right hl2, List.length_reverse,
    E.sep_qseg_length, show s + 1 - (s + 1 - 0) = 0 by omega, List.getElem?_cons_zero]

lemma sep_spos_ω' {s : ℕ} {M : List V} (h : E.sepC1 s M ≠ []) : PGraph.cycAt _ h 0 = E.D.ω := by
  apply sep_cycAt_of_getElem?
  unfold sepC1
  simp

lemma sep_spos_prev {s : ℕ} {M : List V} (h : E.sepC1 s M ≠ []) :
    PGraph.cycAt _ h (s + 1 + (E.sepC1 s M).length - 1) = E.prev s := by
  rw [sep_cycAt_back h (q := s + 1) (by omega) rfl, Nat.add_sub_cancel]
  rcases Nat.eq_zero_or_pos s with hs | hs
  · subst hs
    rw [E.sep_spos_ω' h]
    simp [ExtData.prev]
  · rw [E.sep_prev_eq hs]
    exact E.sep_spos_qi h (by omega) (by omega)

/-- 第一条接边 `(s1, w1)`（单锚点组）之后的部分不在第 `m - 1` 段上露出：
从 `Q` 上 `s1` 之后的点或别组的未选旧端出发、避开 `Q[0..s1]`、已选点、`ω` 与第一组的路
到不了第 `m - 1` 段上露出的点。 -/
theorem startSide {s1 : ℕ} {w1 : V} (hf : E.First 0 s1 w1) (hone : ¬ E.TwoAnchor P' w1)
    {x z : V} (hx : x ∈ E.D.seg ⟨m - 1, by have := E.hm; omega⟩)
    (hz : (∃ j, s1 < j ∧ j < E.Q.length ∧ E.qi j = z) ∨
      (∃ k, E.AttEdge k z ∧ z ∉ P'.sel ∧ ¬ E.SameGroup P' w1 z))
    (hr : E.D.Γ.ReachIn {y | (∀ j ≤ s1, y ≠ E.qi j) ∧ y ∉ P'.sel ∧ y ≠ E.D.ω ∧
      ¬ E.SameGroup P' w1 y} z x) : False := by
  obtain ⟨⟨hs1len, hw1L, hw1adj⟩, -, hfirst⟩ := hf
  obtain ⟨M, i, hM, hMm⟩ := E.sep_groupPath P' hw1L hone
  have hQ := (E.sep_qseg_isPathFT (Nat.zero_le s1) hs1len).reverse
  have hN := sep_append_adj hQ hM hw1adj (fun y hy hyM =>
    E.Lset_not_Q (hMm y hyM).1 (E.sep_qseg_mem_Q hs1len (List.mem_reverse.1 hy)))
  have hωN : E.D.ω ∉ (E.qseg 0 s1).reverse ++ M := by
    intro h
    rcases List.mem_append.1 h with h | h
    · exact E.hQω (E.sep_qseg_mem_Q hs1len (List.mem_reverse.1 h))
    · exact E.Lset_ne_ω (hMm _ h).1 rfl
  have hMlen : 0 < M.length := List.length_pos_of_ne_nil hM.1.ne_nil
  have hC : E.D.Γ.IsCycle (E.sepC1 s1 M) := by
    refine E.sep_ωcons_isCycle hN hωN (by rw [E.qi_zero]; exact E.D.t_adj _)
      (E.D.Γ.adj_symm (E.D.t_adj _)) ?_
    rw [List.length_append, List.length_reverse, E.sep_qseg_length]
    omega
  have hne := hC.1.1
  obtain ⟨side, hs1, hs2, -, hs4⟩ := E.D.Γ.cycle_sides hC
  have hmem : ∀ y ∈ E.sepC1 s1 M, y = E.D.ω ∨ (∃ j ≤ s1, y = E.qi j) ∨
      (y ∈ E.Lset ∧ (E.SameGroup P' w1 y ∨ y ∈ P'.sel)) := by
    intro y hy
    unfold sepC1 at hy
    rcases List.mem_cons.1 hy with rfl | hy
    · exact Or.inl rfl
    rcases List.mem_append.1 hy with hy | hy
    · obtain ⟨j, -, hj, rfl⟩ := E.mem_qseg.1 (List.mem_reverse.1 hy)
      exact Or.inr (Or.inl ⟨j, hj, rfl⟩)
    · exact Or.inr (Or.inr (hMm y hy))
  have hA : ∀ y ∈ {y | (∀ j ≤ s1, y ≠ E.qi j) ∧ y ∉ P'.sel ∧ y ≠ E.D.ω ∧
      ¬ E.SameGroup P' w1 y}, y ∉ E.sepC1 s1 M := by
    rintro y ⟨h1, h2, h3, h4⟩ hy
    rcases hmem y hy with h | ⟨j, hj, h⟩ | ⟨-, h | h⟩
    · exact h3 h
    · exact h1 j hj h
    · exact h4 h
    · exact h2 h
  have hQhigh : ∀ j, s1 < j → j < E.Q.length → E.qi j ∉ E.sepC1 s1 M := by
    intro j hj1 hj2 hy
    rcases hmem _ hy with h | ⟨j', hj', h⟩ | ⟨hL, -⟩
    · exact E.qi_ne_ω hj2 h
    · have := E.qi_inj hj2 (by omega) h
      omega
    · exact E.Lset_not_Q hL (E.qi_mem hj2)
  have hzC : z ∉ E.sepC1 s1 M := by
    rcases hz with ⟨j, hj1, hj2, rfl⟩ | ⟨k, hk, hzs, hzg⟩
    · exact hQhigh j hj1 hj2
    · intro hy
      rcases hmem z hy with h | ⟨j, hj, h⟩ | ⟨-, h | h⟩
      · exact E.Lset_ne_ω hk.2.1 h
      · exact E.Lset_not_Q hk.2.1 (by rw [h]; exact E.qi_mem (by omega))
      · exact hzg h
      · exact hzs h
  have hxC : x ∉ E.sepC1 s1 M := by
    by_cases hzx : z = x
    · rw [← hzx]; exact hzC
    · exact hA x (E.D.Γ.reachIn_mem_right hr hzx).1
  -- `x` 在第 `m-1` 段的面上，不在 `side` 一侧
  have hsx : ¬ side x := by
    refine hs4 0 x ?_ hxC
    rw [E.sep_spos_ω' hne, E.sep_spos_qi hne (p := 0 + 1) (j := 0) rfl (Nat.zero_le _), E.qi_zero]
    obtain ⟨-, hxf⟩ := hx
    have h := sep_onFace_shift (E.D.Γ.adj_symm (E.D.t_adj ⟨m - 1, by have := E.hm; omega⟩)) hxf
    rwa [E.D.t_rot, E.sep_finRotate] at h
  have hsz : ¬ side z := fun h => hsx ((sep_side_iff hs1 hr hA).1 h)
  -- `qi s1` 处从 `w1` 转到 `prev s1` 之间的邻点在 `side` 一侧
  have hO1 : E.OutEdge s1 w1 := E.attEdge_outEdge ⟨hs1len, hw1L, hw1adj⟩
  have hb := E.adj_prev hs1len
  have harc : ∀ y, E.D.Γ.adj (E.qi s1) y → y ∉ E.sepC1 s1 M →
      E.aIdx s1 w1 < E.aIdx s1 y → side y := by
    intro y hy hyC hlt
    have hposs := E.sep_spos_qi hne (p := s1 + 1) (j := s1) rfl le_rfl
    have hyadj : E.D.Γ.adj (PGraph.cycAt _ hne (s1 + 1)) y := by rw [hposs]; exact hy
    apply (hs2 (s1 + 1) y hyadj hyC).1
    rw [hposs, E.sep_spos_w hM.2.1 hne rfl, E.sep_spos_prev hne]
    exact ExtRot.inArc_of_idx_wrap hb hw1adj hb hy
      (by show E.aIdx s1 (E.prev s1) < E.aIdx s1 w1; rw [E.aIdx_prev]; exact E.aIdx_pos hO1)
      (Or.inl hlt)
  -- `Q` 上 `s1` 之后的点在 `side` 一侧
  have hhigh : ∀ j, s1 < j → j < E.Q.length → side (E.qi j) := by
    intro j hj1 hj2
    have hn := E.sep_nxt_eq (k := s1) (by omega)
    have hsn : side (E.qi (s1 + 1)) := by
      rw [← hn]
      exact harc _ (E.adj_nxt hs1len) (by rw [hn]; exact hQhigh _ (by omega) (by omega))
        (E.aIdx_lt_nxt hO1)
    exact (sep_side_iff hs1
      (E.sep_qi_reach (A := {y | y ∉ E.sepC1 s1 M}) (a := s1 + 1) (b := j) (by omega) hj2
        (fun j' h1 h2 => hQhigh j' (by omega) (by omega))) (fun y hy => hy)).1 hsn
  rcases hz with ⟨j, hj1, hj2, rfl⟩ | ⟨k, hk, hzs, hzg⟩
  · exact hsz (hhigh j hj1 hj2)
  · have hnot := hfirst k z hk (Nat.zero_le k)
    have hzw : z ≠ w1 := fun e => hzg (by rw [e]; exact E.sameGroup_refl P' hw1L)
    rcases Nat.lt_or_ge s1 k with hlt | hge
    · apply hsz
      exact (hs1 _ _ hk.2.2 (hQhigh k hlt hk.1) hzC).1 (hhigh k hlt hk.1)
    · have e : k = s1 := by
        by_contra hne'
        exact hnot (Or.inl (by omega))
      rw [e] at hk hnot
      apply hsz
      refine harc z hk.2.2 hzC ?_
      rcases Nat.lt_trichotomy (E.aIdx s1 w1) (E.aIdx s1 z) with h | h | h
      · exact h
      · exact absurd (E.aIdx_inj hk.1 hw1adj hk.2.2 h).symm hzw
      · exact (hnot (Or.inr ⟨rfl, h⟩)).elim

/-- 终点侧的圈 `[ω] ++ M2 ++ [qi t, …, qi (len - 1)]`。 -/
def sepC2 (t : ℕ) (M2 : List V) : List V :=
  E.D.ω :: (M2 ++ (E.qseg t (E.Q.length - 1)).reverse)

lemma sep_sC2_length {t : ℕ} (ht : t ≤ E.Q.length - 1) (M2 : List V) :
    (E.sepC2 t M2).length = M2.length + (E.Q.length - t) + 1 := by
  have := E.two_le_length
  unfold sepC2
  rw [List.length_cons, List.length_append, List.length_reverse, E.sep_qseg_length]
  omega

lemma sep_epos_w {t : ℕ} (ht : t ≤ E.Q.length - 1) {M2 : List V} {w1 : V}
    (hM : M2.getLast? = some w1) (h : E.sepC2 t M2 ≠ []) {p : ℕ} (hp : p = M2.length) :
    PGraph.cycAt _ h p = w1 := by
  apply sep_cycAt_of_getElem?
  subst hp
  have hpos : 0 < M2.length := by
    rcases M2 with _ | ⟨a, l⟩
    · simp at hM
    · simp
  have hl1 : M2.length < M2.length + (E.Q.length - t) + 1 := by omega
  have hl2 : M2.length - 1 < M2.length := by omega
  rw [E.sep_sC2_length ht, Nat.mod_eq_of_lt hl1]
  unfold sepC2
  rw [show M2.length = M2.length - 1 + 1 by omega, List.getElem?_cons_succ,
    List.getElem?_append_left hl2, ← List.getLast?_eq_getElem?, hM]

lemma sep_epos_qi {t : ℕ} (ht : t ≤ E.Q.length - 1) {M2 : List V} (h : E.sepC2 t M2 ≠ [])
    {p j : ℕ} (hp : p = M2.length + 1 + j) (hj : t + j ≤ E.Q.length - 1) :
    PGraph.cycAt _ h p = E.qi (t + j) := by
  apply sep_cycAt_of_getElem?
  subst hp
  have := E.two_le_length
  have hl1 : M2.length + 1 + j < M2.length + (E.Q.length - t) + 1 := by omega
  have hl2 : M2.length ≤ M2.length + j := by omega
  have hl3 : j < (E.qseg t (E.Q.length - 1)).length := by rw [E.sep_qseg_length]; omega
  rw [E.sep_sC2_length ht, Nat.mod_eq_of_lt hl1]
  unfold sepC2
  rw [show M2.length + 1 + j = M2.length + j + 1 by omega, List.getElem?_cons_succ,
    List.getElem?_append_right hl2, show M2.length + j - M2.length = j by omega,
    List.getElem?_reverse hl3, E.sep_qseg_length, E.sep_qseg_getElem? (by omega),
    show E.Q.length - 1 - (E.Q.length - 1 + 1 - t - 1 - j) = t + j by omega]

lemma sep_epos_ω {t : ℕ} {M2 : List V} (h : E.sepC2 t M2 ≠ []) {p : ℕ}
    (hp : p = (E.sepC2 t M2).length) : PGraph.cycAt _ h p = E.D.ω := by
  rw [sep_cycAt_len h hp]
  apply sep_cycAt_of_getElem?
  unfold sepC2
  simp

/-- 最后一条接边 `(t1, w1)`（单锚点组）之前的部分不在第 `m + 1` 段上露出。 -/
theorem endSide {t1 : ℕ} {w1 : V} (hl : E.Last t1 w1) (hone : ¬ E.TwoAnchor P' w1)
    {x z : V} (hx : x ∈ E.D.seg ⟨m + 1, by omega⟩)
    (hz : (∃ j, j < t1 ∧ E.qi j = z) ∨
      (∃ k, E.AttEdge k z ∧ z ∉ P'.sel ∧ ¬ E.SameGroup P' w1 z))
    (hr : E.D.Γ.ReachIn {y | (∀ j, t1 ≤ j → j < E.Q.length → y ≠ E.qi j) ∧ y ∉ P'.sel ∧
      y ≠ E.D.ω ∧ ¬ E.SameGroup P' w1 y} z x) : False := by
  obtain ⟨⟨ht1len, hw1L, hw1adj⟩, hlast⟩ := hl
  obtain ⟨M, i, hM, hMm⟩ := E.sep_groupPath P' hw1L hone
  have hn1 : E.Q.length - 1 < E.Q.length := by omega
  have ht1 : t1 ≤ E.Q.length - 1 := by omega
  have hQ := (E.sep_qseg_isPathFT ht1 hn1).reverse
  have hN := sep_append_adj hM.reverse hQ (E.D.Γ.adj_symm hw1adj) (fun y hyM hy =>
    E.Lset_not_Q (hMm y (List.mem_reverse.1 hyM)).1
      (E.sep_qseg_mem_Q hn1 (List.mem_reverse.1 hy)))
  have hωN : E.D.ω ∉ M.reverse ++ (E.qseg t1 (E.Q.length - 1)).reverse := by
    intro h
    rcases List.mem_append.1 h with h | h
    · exact E.Lset_ne_ω (hMm _ (List.mem_reverse.1 h)).1 rfl
    · exact E.hQω (E.sep_qseg_mem_Q hn1 (List.mem_reverse.1 h))
  have hMlen : 0 < M.length := List.length_pos_of_ne_nil hM.1.ne_nil
  have hC : E.D.Γ.IsCycle (E.sepC2 t1 M.reverse) := by
    refine E.sep_ωcons_isCycle hN hωN (E.D.t_adj _)
      (by rw [E.qi_last]; exact E.D.Γ.adj_symm (E.D.t_adj _)) ?_
    rw [List.length_append, List.length_reverse, List.length_reverse, E.sep_qseg_length]
    omega
  have hne := hC.1.1
  obtain ⟨side, hs1, hs2, -, hs4⟩ := E.D.Γ.cycle_sides hC
  have hMr : M.reverse.getLast? = some w1 := by rw [List.getLast?_reverse]; exact hM.2.1
  have hmem : ∀ y ∈ E.sepC2 t1 M.reverse, y = E.D.ω ∨
      (∃ j, t1 ≤ j ∧ j < E.Q.length ∧ y = E.qi j) ∨
      (y ∈ E.Lset ∧ (E.SameGroup P' w1 y ∨ y ∈ P'.sel)) := by
    intro y hy
    unfold sepC2 at hy
    rcases List.mem_cons.1 hy with rfl | hy
    · exact Or.inl rfl
    rcases List.mem_append.1 hy with hy | hy
    · exact Or.inr (Or.inr (hMm y (List.mem_reverse.1 hy)))
    · obtain ⟨j, hj1, hj, rfl⟩ := E.mem_qseg.1 (List.mem_reverse.1 hy)
      exact Or.inr (Or.inl ⟨j, hj1, by omega, rfl⟩)
  have hA : ∀ y ∈ {y | (∀ j, t1 ≤ j → j < E.Q.length → y ≠ E.qi j) ∧ y ∉ P'.sel ∧
      y ≠ E.D.ω ∧ ¬ E.SameGroup P' w1 y}, y ∉ E.sepC2 t1 M.reverse := by
    rintro y ⟨h1, h2, h3, h4⟩ hy
    rcases hmem y hy with h | ⟨j, hj1, hj2, h⟩ | ⟨-, h | h⟩
    · exact h3 h
    · exact h1 j hj1 hj2 h
    · exact h4 h
    · exact h2 h
  have hQlow : ∀ j, j < t1 → E.qi j ∉ E.sepC2 t1 M.reverse := by
    intro j hj hy
    rcases hmem _ hy with h | ⟨j', hj1, hj2, h⟩ | ⟨hL, -⟩
    · exact E.qi_ne_ω (by omega) h
    · have := E.qi_inj (by omega) hj2 h
      omega
    · exact E.Lset_not_Q hL (E.qi_mem (by omega))
  have hzC : z ∉ E.sepC2 t1 M.reverse := by
    rcases hz with ⟨j, hj, rfl⟩ | ⟨k, hk, hzs, hzg⟩
    · exact hQlow j hj
    · intro hy
      rcases hmem z hy with h | ⟨j, -, hj2, h⟩ | ⟨-, h | h⟩
      · exact E.Lset_ne_ω hk.2.1 h
      · exact E.Lset_not_Q hk.2.1 (by rw [h]; exact E.qi_mem hj2)
      · exact hzg h
      · exact hzs h
  have hxC : x ∉ E.sepC2 t1 M.reverse := by
    by_cases hzx : z = x
    · rw [← hzx]; exact hzC
    · exact hA x (E.D.Γ.reachIn_mem_right hr hzx).1
  have hL := E.sep_sC2_length ht1 M.reverse
  -- `x` 在第 `m+1` 段的面上，不在 `side` 一侧
  have hsx : ¬ side x := by
    refine hs4 ((E.sepC2 t1 M.reverse).length - 1) x ?_ hxC
    rw [E.sep_epos_qi ht1 hne (p := (E.sepC2 t1 M.reverse).length - 1) (j := E.Q.length - 1 - t1)
        (by omega) (by omega),
      E.sep_epos_ω hne (p := (E.sepC2 t1 M.reverse).length - 1 + 1) (by omega), show t1 + (E.Q.length - 1 - t1) = E.Q.length - 1 by omega,
      E.qi_last]
    obtain ⟨-, hxf⟩ := hx
    exact hxf
  have hsz : ¬ side z := fun h => hsx ((sep_side_iff hs1 hr hA).1 h)
  -- `qi t1` 处从 `nxt t1` 转到 `w1` 之间的邻点在 `side` 一侧
  have hO1 : E.OutEdge t1 w1 := E.attEdge_outEdge ⟨ht1len, hw1L, hw1adj⟩
  have hb := E.adj_prev ht1len
  have hpost := E.sep_epos_qi ht1 hne (p := M.reverse.length + 1) (j := 0) rfl (by omega)
  rw [Nat.add_zero] at hpost
  have harc : ∀ y, E.D.Γ.adj (E.qi t1) y → y ∉ E.sepC2 t1 M.reverse →
      E.aIdx t1 y < E.aIdx t1 w1 → side y := by
    intro y hy hyC hlt
    have hyadj : E.D.Γ.adj (PGraph.cycAt _ hne (M.reverse.length + 1)) y := by
      rw [hpost]; exact hy
    apply (hs2 (M.reverse.length + 1) y hyadj hyC).1
    have hnx : PGraph.cycAt _ hne (M.reverse.length + 1 + 1) = E.nxt t1 := by
      by_cases ht : t1 + 1 < E.Q.length
      · rw [E.sep_nxt_eq ht]
        exact E.sep_epos_qi ht1 hne (j := 1) rfl (by omega)
      · rw [E.sep_nxt_last ht]
        exact E.sep_epos_ω hne (by omega)
    rw [hpost, hnx, sep_cycAt_back hne (q := M.reverse.length + 1) (by omega) rfl,
      Nat.add_sub_cancel, E.sep_epos_w ht1 hMr hne rfl]
    exact ExtRot.inArc_of_idx_wrap hb (E.adj_nxt ht1len) hw1adj hy (E.aIdx_lt_nxt hO1)
      (Or.inr hlt)
  -- `Q` 上 `t1` 之前的点在 `side` 一侧
  have hlow : ∀ j, j < t1 → side (E.qi j) := by
    intro j hj
    have hp := E.sep_prev_eq (k := t1) (by omega)
    have hsp : side (E.qi (t1 - 1)) := by
      rw [← hp]
      refine harc _ hb (by rw [hp]; exact hQlow _ (by omega)) ?_
      rw [E.aIdx_prev]
      exact E.aIdx_pos hO1
    exact (sep_side_iff hs1
      (E.sep_qi_reach (A := {y | y ∉ E.sepC2 t1 M.reverse}) (a := j) (b := t1 - 1) (by omega)
        (by omega) (fun j' h1 h2 => hQlow j' (by omega))) (fun y hy => hy)).2 hsp
  rcases hz with ⟨j, hj, rfl⟩ | ⟨k, hk, hzs, hzg⟩
  · exact hsz (hlow j hj)
  · have hnot := hlast k z hk
    have hzw : z ≠ w1 := fun e => hzg (by rw [e]; exact E.sameGroup_refl P' hw1L)
    rcases Nat.lt_or_ge k t1 with hlt | hge
    · apply hsz
      exact (hs1 _ _ hk.2.2 (hQlow k hlt) hzC).1 (hlow k hlt)
    · have e : k = t1 := by
        by_contra hne'
        exact hnot (Or.inl (by omega))
      rw [e] at hk hnot
      apply hsz
      refine harc z hk.2.2 hzC ?_
      rcases Nat.lt_trichotomy (E.aIdx t1 z) (E.aIdx t1 w1) with h | h | h
      · exact h
      · exact absurd (E.aIdx_inj hk.1 hk.2.2 hw1adj h) hzw
      · exact (hnot (Or.inr ⟨rfl, h⟩)).elim

end ExtData

end GNW
