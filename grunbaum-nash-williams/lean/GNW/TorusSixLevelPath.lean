module

public import GNW.TorusHomologyBasic
public import GNW.DiscBasic

@[expose] public section

/-!
# 有向简单路（第 6 节层圈用）

`L : Finset D` 是一组有向半边。若每个顶点处 `L` 的流量和（出减入）是 `[v = x] - [v = y]`（`x ≠ y`），
则 `L` 里有一条从 `x` 到 `y` 的有向简单路 `e 0, e 1, …, e (m-1)`：`vert (e 0) = x`，`head (e t) = vert (e (t+1))`，
`head (e (m-1)) = y`，经过的顶点 `vert (e 0), …, vert (e (m-1)), y` 两两不同。
-/

open Equiv Function

set_option linter.unusedSectionVars false

namespace GNW.CMap

variable {D : Type*} [Fintype D] [DecidableEq D] (M : CMap D)

/-- 有向简单路：`e 0, …, e (m-1)` 都在 `L` 中，从 `x` 出发，首尾相接，止于 `y`，
经过的顶点 `vert (e 0), …, vert (e (m-1)), y` 两两不同。 -/
structure IsDPath (L : Finset D) (x y : M.Vertex) (m : ℕ) (e : ℕ → D) : Prop where
  pos : 0 < m
  mem : ∀ t < m, e t ∈ L
  start : M.vert (e 0) = x
  chain : ∀ t, t + 1 < m → M.head (e t) = M.vert (e (t + 1))
  stop : M.head (e (m - 1)) = y
  inj : ∀ s < m, ∀ t < m, M.vert (e s) = M.vert (e t) → s = t
  ne_y : ∀ t < m, M.vert (e t) ≠ y

variable {M}

/-- 截断：走到第 `s` 条的尾为止。 -/
private lemma dpath_trunc {L : Finset D} {x y : M.Vertex} {m : ℕ} {e : ℕ → D}
    (h : M.IsDPath L x y m e) {s : ℕ} (hs0 : 0 < s) (hs : s < m) :
    M.IsDPath L x (M.vert (e s)) s e where
  pos := hs0
  mem t ht := h.mem t (ht.trans hs)
  start := h.start
  chain t ht := h.chain t (ht.trans hs)
  stop := by
    obtain ⟨s', rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
    simpa using h.chain s' hs
  inj a ha b hb hab := h.inj a (ha.trans hs) b (hb.trans hs) hab
  ne_y t ht heq := by
    have := h.inj t (ht.trans hs) s hs heq
    omega

/-- 延长：在末尾接上一条新半边 `d`，其头不在路上。 -/
private lemma dpath_snoc {L : Finset D} {x : M.Vertex} {m : ℕ} {e : ℕ → D} {d : D}
    (h : M.IsDPath L x (M.vert d) m e) (hd : d ∈ L) (hwv : M.head d ≠ M.vert d)
    (hw : ∀ t < m, M.vert (e t) ≠ M.head d) :
    M.IsDPath L x (M.head d) (m + 1) (fun t => if t < m then e t else d) where
  pos := Nat.succ_pos m
  mem t ht := by
    show (if t < m then e t else d) ∈ L
    split_ifs with h1
    · exact h.mem t h1
    · exact hd
  start := by
    show M.vert (if 0 < m then e 0 else d) = x
    rw [if_pos h.pos]; exact h.start
  chain t ht := by
    show M.head (if t < m then e t else d) = M.vert (if t + 1 < m then e (t + 1) else d)
    have htm : t < m := by omega
    rw [if_pos htm]
    by_cases h1 : t + 1 < m
    · rw [if_pos h1]; exact h.chain t h1
    · rw [if_neg h1]
      have h2 := h.stop
      rwa [show m - 1 = t by omega] at h2
  stop := by
    show M.head (if m + 1 - 1 < m then e (m + 1 - 1) else d) = M.head d
    rw [if_neg (by omega)]
  inj a ha b hb hab := by
    change M.vert (if a < m then e a else d) = M.vert (if b < m then e b else d) at hab
    by_cases h1 : a < m <;> by_cases h2 : b < m
    · rw [if_pos h1, if_pos h2] at hab; exact h.inj a h1 b h2 hab
    · rw [if_pos h1, if_neg h2] at hab; exact absurd hab (h.ne_y a h1)
    · rw [if_neg h1, if_pos h2] at hab; exact absurd hab.symm (h.ne_y b h2)
    · omega
  ne_y t ht := by
    show M.vert (if t < m then e t else d) ≠ M.head d
    split_ifs with h1
    · exact hw t h1
    · exact fun h' => hwv h'.symm

/-- 可达给出有向简单路（边走边消圈）。 -/
private lemma dpath_of_reach {L : Finset D} {x w : M.Vertex} (hw : M.FReach L x w) :
    w = x ∨ ∃ m e, M.IsDPath L x w m e := by
  induction hw with
  | refl => exact Or.inl rfl
  | tail _ hst ih =>
    obtain ⟨d, hd, rfl, rfl⟩ := hst
    by_cases hwx : M.head d = x
    · exact Or.inl hwx
    right
    rcases ih with hvx | ⟨m, e, hp⟩
    · exact ⟨1, fun _ => d,
        { pos := Nat.one_pos
          mem := fun _ _ => hd
          start := hvx
          chain := fun t ht => absurd ht (by omega)
          stop := rfl
          inj := fun s hs t ht _ => by omega
          ne_y := fun t _ heq => hwx (heq.symm.trans hvx) }⟩
    · by_cases hwv : M.head d = M.vert d
      · exact ⟨m, e, by rw [hwv]; exact hp⟩
      by_cases hex : ∃ s < m, M.vert (e s) = M.head d
      · obtain ⟨s, hs, hse⟩ := hex
        have hs0 : 0 < s := by
          rcases Nat.eq_zero_or_pos s with rfl | h0
          · exact absurd (hse.symm.trans hp.start) hwx
          · exact h0
        exact ⟨s, e, by rw [← hse]; exact dpath_trunc hp hs0 hs⟩
      · push_neg at hex
        exact ⟨m + 1, _, dpath_snoc hp hd hwv hex⟩

/-- **流量给出有向简单路**。 -/
theorem exists_dpath {L : Finset D} {x y : M.Vertex} (hxy : x ≠ y)
    (hflow : ∀ v, ∑ d ∈ Finset.univ.filter (fun d => M.vert d = v), M.flow L d =
      (if v = x then 1 else 0) - (if v = y then 1 else 0)) :
    ∃ m e, M.IsDPath L x y m e := by
  classical
  have hreach : M.FReach L x y := by
    by_contra hy
    have hxP : M.FReach L x x := Relation.ReflTransGen.refl
    have key : ∀ v, (if M.FReach L x v then
        ∑ d ∈ Finset.univ.filter (fun d => M.vert d = v), M.flow L d else 0) =
        (if v = x then 1 else 0) := by
      intro v
      rw [hflow v]
      by_cases hvx : v = x
      · subst hvx; simp [hxP, hxy]
      · by_cases hvy : v = y
        · subst hvy; simp [hy, hvx]
        · simp [hvx, hvy]
    have hS : ∑ v : M.Vertex, (if M.FReach L x v then
        ∑ d ∈ Finset.univ.filter (fun d => M.vert d = v), M.flow L d else 0) = 1 := by
      rw [Finset.sum_congr rfl (fun v _ => key v)]; simp
    have hS' : ∑ v : M.Vertex, (if M.FReach L x v then
        ∑ d ∈ Finset.univ.filter (fun d => M.vert d = v), M.flow L d else 0) =
        ∑ d, (if M.FReach L x (M.vert d) then M.flow L d else 0) := by
      rw [← Finset.sum_fiberwise Finset.univ M.vert
        (fun d => if M.FReach L x (M.vert d) then M.flow L d else 0)]
      refine Finset.sum_congr rfl fun v _ => ?_
      split_ifs with hv
      · refine Finset.sum_congr rfl fun d hd => ?_
        rw [(Finset.mem_filter.1 hd).2, if_pos hv]
      · symm; refine Finset.sum_eq_zero fun d hd => ?_
        rw [(Finset.mem_filter.1 hd).2, if_neg hv]
    have hle : ∑ d, (if M.FReach L x (M.vert d) then M.flow L d else 0) ≤ 0 := by
      have e1 : ∀ d, (if M.FReach L x (M.vert d) then M.flow L d else 0) =
          (if d ∈ L ∧ M.FReach L x (M.vert d) then (1 : ℤ) else 0) -
          (if M.α d ∈ L ∧ M.FReach L x (M.head (M.α d)) then 1 else 0) := by
        intro d
        have hh : M.head (M.α d) = M.vert d := by simp [CMap.head]
        rw [hh]
        by_cases h1 : d ∈ L <;> by_cases h2 : M.α d ∈ L <;>
          by_cases h3 : M.FReach L x (M.vert d) <;> simp [CMap.flow, h1, h2, h3]
      rw [Finset.sum_congr rfl (fun d _ => e1 d), Finset.sum_sub_distrib,
        Equiv.sum_comp M.α (fun d => if d ∈ L ∧ M.FReach L x (M.head d) then (1 : ℤ) else 0),
        sub_nonpos]
      refine Finset.sum_le_sum fun d _ => ?_
      by_cases h1 : d ∈ L ∧ M.FReach L x (M.vert d)
      · rw [if_pos h1, if_pos ⟨h1.1, h1.2.tail ⟨d, h1.1, rfl, rfl⟩⟩]
      · rw [if_neg h1]; split_ifs <;> norm_num
    rw [hS'] at hS
    linarith
  rcases dpath_of_reach hreach with h | h
  · exact absurd h.symm hxy
  · exact h

namespace IsDPath

variable {L : Finset D} {x y : M.Vertex} {m : ℕ} {e : ℕ → D}

/-- 头：`head (e t)` 是下一条的尾，最后一条的头是 `y`。 -/
lemma head_eq (h : M.IsDPath L x y m e) {t : ℕ} (ht : t < m) :
    M.head (e t) = if t + 1 < m then M.vert (e (t + 1)) else y := by
  split_ifs with h1
  · exact h.chain t h1
  · have : t = m - 1 := by omega
    rw [this]; exact h.stop

/-- 各条半边两两不同。 -/
lemma e_inj (h : M.IsDPath L x y m e) {s t : ℕ} (hs : s < m) (ht : t < m) (hst : e s = e t) :
    s = t :=
  h.inj s hs t ht (by rw [hst])

/-- 头两两不同。 -/
lemma head_inj (h : M.IsDPath L x y m e) {s t : ℕ} (hs : s < m) (ht : t < m)
    (hst : M.head (e s) = M.head (e t)) : s = t := by
  rw [h.head_eq hs, h.head_eq ht] at hst
  by_cases h1 : s + 1 < m <;> by_cases h2 : t + 1 < m
  · rw [if_pos h1, if_pos h2] at hst
    have := h.inj _ h1 _ h2 hst
    omega
  · rw [if_pos h1, if_neg h2] at hst; exact absurd hst (h.ne_y _ h1)
  · rw [if_neg h1, if_pos h2] at hst; exact absurd hst.symm (h.ne_y _ h2)
  · omega

/-- 头不是起点 `x`。 -/
lemma head_ne_x (h : M.IsDPath L x y m e) {t : ℕ} (ht : t < m) : M.head (e t) ≠ x := by
  intro hx
  rw [h.head_eq ht] at hx
  split_ifs at hx with h1
  · have := h.inj _ h1 0 h.pos (hx.trans h.start.symm)
    omega
  · exact h.ne_y 0 h.pos (h.start.trans hx.symm)

/-- 尾不是 `y`、是 `x` 当且仅当是第 0 条。 -/
lemma vert_eq_x_iff (h : M.IsDPath L x y m e) {t : ℕ} (ht : t < m) : M.vert (e t) = x ↔ t = 0 := by
  constructor
  · intro hx; exact h.inj t ht 0 h.pos (hx.trans h.start.symm)
  · rintro rfl; exact h.start

/-- 头是 `y` 当且仅当是最后一条。 -/
lemma head_eq_y_iff (h : M.IsDPath L x y m e) {t : ℕ} (ht : t < m) : M.head (e t) = y ↔ t + 1 = m := by
  rw [h.head_eq ht]
  split_ifs with h1
  · exact ⟨fun hy => absurd hy (h.ne_y _ h1), fun h2 => by omega⟩
  · exact ⟨fun _ => by omega, fun _ => rfl⟩

end IsDPath

end GNW.CMap
