module

public import GNW.DiscExtendLocalList

@[expose] public section

/-!
# 2.2 局部问题：`Q` 的一段与两条链

* `lcQs k1 k2`：`Q` 的第 `k1` 到第 `k2` 点（正序）。
* `lcStart l0 σ'`：起点侧的链。`l0` 是从 `ω` 到锚点 `r` 的路，链是 `r` 沿 `l0` 倒走到 `ω`，
  再从 `Q` 的最后一点沿 `Q` 倒走到 `qi σ'`。
* `lcEnd l0 σ`：终点侧的链。`r` 沿 `l0` 倒走到 `ω`，再从 `qi 0` 沿 `Q` 走到 `qi σ`。
-/

open Classical

namespace GNW

namespace ExtData

variable {V : Type*} {m : ℕ} (E : ExtData V m)

/-! ### `Q` 的一段 -/

/-- `Q` 的第 `k1` 到第 `k2` 点。 -/
def lcQs (k1 k2 : ℕ) : List V := (E.Q.drop k1).take (k2 + 1 - k1)

lemma lcc_length {k1 k2 : ℕ} (hk : k2 < E.Q.length) : (E.lcQs k1 k2).length = k2 + 1 - k1 := by
  simp only [lcQs, List.length_take, List.length_drop]
  omega

lemma lcc_getElem {k1 k2 i : ℕ} (h : i < (E.lcQs k1 k2).length) :
    (E.lcQs k1 k2)[i] = E.qi (k1 + i) := by
  have h' : k1 + i < E.Q.length := by
    simp only [lcQs, List.length_take, List.length_drop] at h
    omega
  simp only [lcQs, List.getElem_take, List.getElem_drop]
  exact (E.qi_eq_getElem h').symm

lemma lcc_infix (k1 k2 : ℕ) : E.lcQs k1 k2 <:+: E.Q :=
  (List.take_prefix _ _).isInfix.trans (List.drop_suffix _ _).isInfix

lemma lcc_mem_Q {k1 k2 : ℕ} {x : V} (hx : x ∈ E.lcQs k1 k2) : x ∈ E.Q :=
  (E.lcc_infix k1 k2).subset hx

lemma lcQs_empty {k1 k2 : ℕ} (h : k2 < k1) : E.lcQs k1 k2 = [] := by
  unfold lcQs
  rw [show k2 + 1 - k1 = 0 by omega, List.take_zero]

lemma lcQs_cons {k1 k2 : ℕ} (h : k1 ≤ k2) (hk : k2 < E.Q.length) :
    E.lcQs k1 k2 = E.qi k1 :: E.lcQs (k1 + 1) k2 := by
  have hk1 : k1 < E.Q.length := by omega
  unfold lcQs
  rw [List.drop_eq_getElem_cons hk1, show k2 + 1 - k1 = (k2 + 1 - (k1 + 1)) + 1 by omega,
    List.take_succ_cons, E.qi_eq_getElem hk1]

lemma lcQs_concat {k1 k2 : ℕ} (h : k1 ≤ k2 + 1) (hk : k2 + 1 < E.Q.length) :
    E.lcQs k1 (k2 + 1) = E.lcQs k1 k2 ++ [E.qi (k2 + 1)] := by
  unfold lcQs
  rw [show k2 + 1 + 1 - k1 = (k2 + 1 - k1) + 1 by omega, List.take_add_one, List.getElem?_drop,
    show k1 + (k2 + 1 - k1) = k2 + 1 by omega, List.getElem?_eq_getElem hk, Option.toList_some,
    E.qi_eq_getElem hk]

lemma lcc_self {k : ℕ} (hk : k < E.Q.length) : E.lcQs k k = [E.qi k] := by
  rw [E.lcQs_cons le_rfl hk, E.lcQs_empty (show k < k + 1 by omega)]

lemma lcc_last {k1 k2 : ℕ} (h : k1 ≤ k2) (hk : k2 < E.Q.length) :
    ∃ L, E.lcQs k1 k2 = L ++ [E.qi k2] := by
  rcases k2 with _ | k2
  · obtain rfl : k1 = 0 := by omega
    exact ⟨[], by simp [E.lcc_self hk]⟩
  · exact ⟨E.lcQs k1 k2, E.lcQs_concat h hk⟩

lemma mem_lcQs {k1 k2 : ℕ} (hk : k2 < E.Q.length) {x : V} :
    x ∈ E.lcQs k1 k2 ↔ ∃ j, k1 ≤ j ∧ j ≤ k2 ∧ E.qi j = x := by
  have hlen := E.lcc_length (k1 := k1) hk
  rw [List.mem_iff_getElem]
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact ⟨k1 + i, by omega, by omega, (E.lcc_getElem hi).symm⟩
  · rintro ⟨j, h1, h2, rfl⟩
    have hj : j - k1 < (E.lcQs k1 k2).length := by omega
    refine ⟨j - k1, hj, ?_⟩
    rw [E.lcc_getElem, show k1 + (j - k1) = j by omega]

lemma lcQs_isPathFT {k1 k2 : ℕ} (h : k1 ≤ k2) (hk : k2 < E.Q.length) :
    E.D.Γ.IsPathFT (E.lcQs k1 k2) (E.qi k1) (E.qi k2) := by
  have hlen := E.lcc_length (k1 := k1) hk
  have h0 : 0 < (E.lcQs k1 k2).length := by omega
  have h1 : (E.lcQs k1 k2).length - 1 < (E.lcQs k1 k2).length := by omega
  refine ⟨E.hQ.1.infix (E.lcc_infix k1 k2) (List.ne_nil_of_length_pos h0), ?_, ?_⟩
  · rw [List.head?_eq_getElem?, List.getElem?_eq_getElem h0, E.lcc_getElem, Nat.add_zero]
  · rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem h1, E.lcc_getElem,
      show k1 + ((E.lcQs k1 k2).length - 1) = k2 by omega]

/-- `lcQs` 中相邻两点。 -/
lemma lcQs_pair {k1 k2 j : ℕ} (h1 : k1 ≤ j) (h2 : j < k2) (hk : k2 < E.Q.length) :
    [E.qi j, E.qi (j + 1)] <:+: E.lcQs k1 k2 := by
  have hlen := E.lcc_length (k1 := k1) hk
  have h := ELoc.pair_infix_getElem (E.lcQs k1 k2) (j - k1) (by omega)
  rwa [E.lcc_getElem, E.lcc_getElem, show k1 + (j - k1) = j by omega,
    show k1 + (j - k1 + 1) = j + 1 by omega] at h

/-! ### 两条链

以下 `l0` 是从 `ω` 到 `r` 的路，`r` 不在 `Q` 上，`r ≠ ω`，`l0` 中异于 `r` 的点都不在 `Q` 上。 -/

/-- 起点侧的链：`r, …, ω, qi (len-1), …, qi σ'`。 -/
def lcStart (l0 : List V) (σ' : ℕ) : List V :=
  l0.reverse ++ (E.lcQs σ' (E.Q.length - 1)).reverse

/-- 终点侧的链：`r, …, ω, qi 0, …, qi σ`。 -/
def lcEnd (l0 : List V) (σ : ℕ) : List V := l0.reverse ++ E.lcQs 0 σ

variable {l0 : List V} {r : V}

lemma mem_lcStart {σ' : ℕ} {x : V} :
    x ∈ E.lcStart l0 σ' ↔ x ∈ l0 ∨ ∃ j, σ' ≤ j ∧ j < E.Q.length ∧ E.qi j = x := by
  have h2 := E.two_le_length
  rw [lcStart, List.mem_append, List.mem_reverse, List.mem_reverse,
    E.mem_lcQs (show E.Q.length - 1 < E.Q.length by omega)]
  constructor
  · rintro (h | ⟨j, h1, h2', h3⟩)
    · exact Or.inl h
    · exact Or.inr ⟨j, h1, by omega, h3⟩
  · rintro (h | ⟨j, h1, h2', h3⟩)
    · exact Or.inl h
    · exact Or.inr ⟨j, h1, by omega, h3⟩

lemma mem_lcEnd {σ : ℕ} (hσ : σ < E.Q.length) {x : V} :
    x ∈ E.lcEnd l0 σ ↔ x ∈ l0 ∨ ∃ j, j ≤ σ ∧ E.qi j = x := by
  rw [lcEnd, List.mem_append, List.mem_reverse, E.mem_lcQs hσ]
  constructor
  · rintro (h | ⟨j, -, h2, h3⟩)
    · exact Or.inl h
    · exact Or.inr ⟨j, h2, h3⟩
  · rintro (h | ⟨j, h2, h3⟩)
    · exact Or.inl h
    · exact Or.inr ⟨j, Nat.zero_le _, h2, h3⟩

/-- `l0` 与 `Q` 只可能在 `r` 相交，而 `r` 不在 `Q` 上。 -/
lemma lcc_l0_not_Q (hrQ : r ∉ E.Q) (hl0Q : ∀ x ∈ l0, x ≠ r → x ∉ E.Q) {x : V} (hx : x ∈ l0) :
    x ∉ E.Q := by
  by_cases hxr : x = r
  · rw [hxr]; exact hrQ
  · exact hl0Q x hx hxr

lemma lcStart_isPathFT (hl0 : E.D.Γ.IsPathFT l0 E.D.ω r) (hrQ : r ∉ E.Q)
    (hl0Q : ∀ x ∈ l0, x ≠ r → x ∉ E.Q) {σ' : ℕ} (hσ' : σ' < E.Q.length) :
    E.D.Γ.IsPathFT (E.lcStart l0 σ') r (E.qi σ') := by
  have h2 := E.two_le_length
  have hL := (E.lcQs_isPathFT (show σ' ≤ E.Q.length - 1 by omega)
    (show E.Q.length - 1 < E.Q.length by omega)).reverse
  have hω : E.D.ω ∉ (E.lcQs σ' (E.Q.length - 1)).reverse := fun h =>
    E.hQω (E.lcc_mem_Q (List.mem_reverse.1 h))
  have hadj : E.D.Γ.adj E.D.ω (E.qi (E.Q.length - 1)) := by
    rw [E.qi_last]; exact E.D.t_adj _
  refine PGraph.isPathFT_append _ hl0.reverse (hL.cons hadj hω) (fun z hz1 hz2 => ?_)
  rcases List.mem_cons.1 hz2 with rfl | hz2
  · rfl
  · exact absurd (E.lcc_mem_Q (List.mem_reverse.1 hz2))
      (E.lcc_l0_not_Q hrQ hl0Q (List.mem_reverse.1 hz1))

lemma lcEnd_isPathFT (hl0 : E.D.Γ.IsPathFT l0 E.D.ω r) (hrQ : r ∉ E.Q)
    (hl0Q : ∀ x ∈ l0, x ≠ r → x ∉ E.Q) {σ : ℕ} (hσ : σ < E.Q.length) :
    E.D.Γ.IsPathFT (E.lcEnd l0 σ) r (E.qi σ) := by
  have hL := E.lcQs_isPathFT (Nat.zero_le σ) hσ
  have hω : E.D.ω ∉ E.lcQs 0 σ := fun h => E.hQω (E.lcc_mem_Q h)
  have hadj : E.D.Γ.adj E.D.ω (E.qi 0) := by
    rw [E.qi_zero]; exact E.D.t_adj _
  refine PGraph.isPathFT_append _ hl0.reverse (hL.cons hadj hω) (fun z hz1 hz2 => ?_)
  rcases List.mem_cons.1 hz2 with rfl | hz2
  · rfl
  · exact absurd (E.lcc_mem_Q hz2) (E.lcc_l0_not_Q hrQ hl0Q (List.mem_reverse.1 hz1))

/-- 起点侧的链的倒数第二点是 `nxt σ'`。 -/
lemma lcStart_pair (hl0 : E.D.Γ.IsPathFT l0 E.D.ω r) {σ' : ℕ} (hσ' : σ' < E.Q.length) :
    [E.nxt σ', E.qi σ'] <:+: E.lcStart l0 σ' := by
  unfold nxt lcStart
  split_ifs with h
  · have hp := E.lcQs_pair (k1 := σ') (le_refl σ') (show σ' < E.Q.length - 1 by omega)
      (show E.Q.length - 1 < E.Q.length by omega)
    have hp' := hp.reverse
    simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append] at hp'
    exact hp'.trans (List.suffix_append _ _).isInfix
  · have hσ : σ' = E.Q.length - 1 := by omega
    rw [hσ, E.lcc_self (show E.Q.length - 1 < E.Q.length by omega), List.reverse_singleton]
    exact ELoc.pair_infix_append (by rw [List.getLast?_reverse]; exact hl0.head?) rfl

/-- 终点侧的链倒过来以 `qi σ, prev σ` 开头。 -/
lemma lcEnd_rev (hl0 : E.D.Γ.IsPathFT l0 E.D.ω r) {σ : ℕ} (hσ : σ < E.Q.length) :
    ∃ d, (E.lcEnd l0 σ).reverse = E.qi σ :: E.prev σ :: d := by
  obtain ⟨t, rfl⟩ := List.head?_eq_some_iff.1 hl0.head?
  unfold lcEnd prev
  rcases σ with _ | σ
  · refine ⟨t, ?_⟩
    rw [E.lcc_self hσ]
    simp
  · obtain ⟨L, hL⟩ := E.lcc_last (Nat.zero_le σ) (show σ < E.Q.length by omega)
    refine ⟨L.reverse ++ E.D.ω :: t, ?_⟩
    rw [E.lcQs_concat (Nat.zero_le _) hσ, hL]
    simp

/-- 起点侧的链不经过边 `qi 0 – ω`。 -/
lemma lcStart_not_usesEdge (hl0 : E.D.Γ.IsPathFT l0 E.D.ω r) (hrQ : r ∉ E.Q) (hrω : r ≠ E.D.ω)
    (hl0Q : ∀ x ∈ l0, x ≠ r → x ∉ E.Q) {σ' : ℕ} (hσ' : σ' < E.Q.length) :
    ¬ UsesEdge (E.lcStart l0 σ') (E.qi 0) E.D.ω := by
  have h2 := E.two_le_length
  have hnd : (l0.reverse ++ (E.lcQs σ' (E.Q.length - 1)).reverse).Nodup :=
    (E.lcStart_isPathFT hl0 hrQ hl0Q hσ').1.nodup
  have hlast : (E.lcQs σ' (E.Q.length - 1)).reverse.head? = some (E.qi (E.Q.length - 1)) := by
    rw [List.head?_reverse]
    exact (E.lcQs_isPathFT (show σ' ≤ E.Q.length - 1 by omega)
      (show E.Q.length - 1 < E.Q.length by omega)).getLast?
  have hωq : [E.D.ω, E.qi (E.Q.length - 1)] <:+:
      l0.reverse ++ (E.lcQs σ' (E.Q.length - 1)).reverse :=
    ELoc.pair_infix_append (by rw [List.getLast?_reverse]; exact hl0.head?) hlast
  have hbQ : ∀ x ∈ l0, x ∉ E.Q := fun x hx => E.lcc_l0_not_Q hrQ hl0Q hx
  show ¬ UsesEdge (l0.reverse ++ (E.lcQs σ' (E.Q.length - 1)).reverse) (E.qi 0) E.D.ω
  obtain ⟨t, rfl⟩ := List.head?_eq_some_iff.1 hl0.head?
  cases t with
  | nil =>
    have h := hl0.getLast?
    simp only [List.getLast?_singleton, Option.some.injEq] at h
    exact absurd h.symm hrω
  | cons b t =>
    have hbω : [b, E.D.ω] <:+:
        (E.D.ω :: b :: t).reverse ++ (E.lcQs σ' (E.Q.length - 1)).reverse :=
      ⟨t.reverse, (E.lcQs σ' (E.Q.length - 1)).reverse, by simp⟩
    rintro (h | h)
    · apply hbQ b (by simp)
      rw [ELoc.pair_unique_left hnd hbω h]
      exact E.qi_mem (by omega)
    · have := E.qi_inj (by omega) (by omega) (ELoc.pair_unique_right hnd h hωq)
      omega

/-- 终点侧的链不经过边 `ω – qi (len-1)`。 -/
lemma lcEnd_not_usesEdge (hl0 : E.D.Γ.IsPathFT l0 E.D.ω r) (hrQ : r ∉ E.Q) (hrω : r ≠ E.D.ω)
    (hl0Q : ∀ x ∈ l0, x ≠ r → x ∉ E.Q) {σ : ℕ} (hσ : σ < E.Q.length) :
    ¬ UsesEdge (E.lcEnd l0 σ) E.D.ω (E.qi (E.Q.length - 1)) := by
  have h2 := E.two_le_length
  have hnd : (l0.reverse ++ E.lcQs 0 σ).Nodup := (E.lcEnd_isPathFT hl0 hrQ hl0Q hσ).1.nodup
  have hωq : [E.D.ω, E.qi 0] <:+: l0.reverse ++ E.lcQs 0 σ :=
    ELoc.pair_infix_append (by rw [List.getLast?_reverse]; exact hl0.head?)
      (E.lcQs_isPathFT (Nat.zero_le σ) hσ).head?
  have hbQ : ∀ x ∈ l0, x ∉ E.Q := fun x hx => E.lcc_l0_not_Q hrQ hl0Q hx
  show ¬ UsesEdge (l0.reverse ++ E.lcQs 0 σ) E.D.ω (E.qi (E.Q.length - 1))
  obtain ⟨t, rfl⟩ := List.head?_eq_some_iff.1 hl0.head?
  cases t with
  | nil =>
    have h := hl0.getLast?
    simp only [List.getLast?_singleton, Option.some.injEq] at h
    exact absurd h.symm hrω
  | cons b t =>
    have hbω : [b, E.D.ω] <:+: (E.D.ω :: b :: t).reverse ++ E.lcQs 0 σ :=
      ⟨t.reverse, E.lcQs 0 σ, by simp⟩
    rintro (h | h)
    · have := E.qi_inj (by omega) (by omega) (ELoc.pair_unique_right hnd hωq h)
      omega
    · apply hbQ b (by simp)
      rw [ELoc.pair_unique_left hnd hbω h]
      exact E.qi_mem (by omega)

end ExtData

end GNW
