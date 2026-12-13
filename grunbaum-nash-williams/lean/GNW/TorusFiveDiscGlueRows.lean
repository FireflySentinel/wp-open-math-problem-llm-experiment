module

public import GNW.TorusFiveGlue

@[expose] public section

/-!
# PROOF.md 5.5 末尾：两盘接线与保留的原圈边粘回（`G` 层面）

`GlueData G`：
* 原圈组：置换 `A`（每点在所在 `A` 圈上的后继），`v ~ A v` 是 `G` 的边。
* 被替换的行段（两盘各行段的投影）`s : σ`：从 `sst s` 起沿 `A` 走 `slen s` 条边到 `send s`；所有行段的边两两不同
  （`edge_inj`，即 5.4）。
* 盘路 `c : π`（两盘接线中非自配的配对投影回 `G`）：`G` 中从 `dst c` 到 `den c` 的简单路；内点都是行段的内点，
  每个行段内点都被某条盘路经过，两条盘路只在端点相遇；每点作盘路端点的次数等于它作行段起点、终点的次数之和
  （`hcount`；`x`、`y` 处一盘用两次、另一盘略过，次数仍对）。
* 指定段：第 `i ≤ m` 行正盘、负盘的行段 `Dp i`、`Dm i`，在同一个 `A` 圈上，不同 `i` 在不同的 `A` 圈上，每个 `A` 圈上都有
  某个 `Dp i` 的起点；正盘有盘路 `p_{i+1} — q_i`，负盘有 `p_{i+1} — q_i` 与 `p_0 — q_0`，其余（非指定）行段由盘路
  直连两端。

`GlueData.isHamiltonian`：`G` 有 Hamilton 圈。块：盘路，与每条保留的原圈边（不在任何行段上的 `A` 边）。用
GNW/TorusFiveGlue.lean 的 `fg_isHamiltonian_of_rows`：
* 每点作块端点的次数为 2（行段内点不作端点；其余点：保留边数 `2 − [起点] − [终点]`，加上盘路端点次数）；
* `a_i`、`b_i`：从正（负）盘第 `i` 段终点沿 `A` 走，第一个碰到的指定段起点是负（正）盘第 `i` 段起点；途中每条边是
  保留边，或是非指定行段（由盘路越过）。
-/

open Classical

namespace GNW.FiveGlue

open SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- 盘路的两端是 `a`、`b`（不计次序）。 -/
def EndsAt {π : Type} (dst den : π → V) (c : π) (a b : V) : Prop :=
  (dst c = a ∧ den c = b) ∨ (dst c = b ∧ den c = a)

/-- **计数条件的双射形式**：盘路的端点（`(c, false)` 是 `dst c`，`(c, true)` 是 `den c`）与行段的端点
（`(s, false)` 是起点，`(s, true)` 是终点）之间有保持所在点的双射，则每点作盘路端点的次数等于作行段起点、
终点的次数之和（`GlueData.hcount` 的形式）。 -/
lemma hcount_of_bij {π σ : Type} [Fintype π] [Fintype σ] (A : Equiv.Perm V) (sst : σ → V)
    (slen : σ → ℕ) (dst den : π → V) (hne : ∀ c, dst c ≠ den c) (f : π × Bool → σ × Bool)
    (hf : Function.Bijective f)
    (hcomp : ∀ cb : π × Bool, (if cb.2 then den cb.1 else dst cb.1) =
      (if (f cb).2 then (A ^ slen (f cb).1) (sst (f cb).1) else sst (f cb).1)) (v : V) :
    (Finset.univ.filter fun c => v = dst c ∨ v = den c).card =
      (Finset.univ.filter fun s => sst s = v).card +
        (Finset.univ.filter fun s => (A ^ slen s) (sst s) = v).card := by
  classical
  simp only [Finset.card_filter]
  have h1 : ∀ c, (if v = dst c ∨ v = den c then 1 else 0 : ℕ) =
      (if (if false then den c else dst c) = v then 1 else 0) +
        (if (if true then den c else dst c) = v then 1 else 0) := by
    intro c
    simp only [Bool.false_eq_true, if_false, if_true]
    by_cases ha : dst c = v <;> by_cases hb : den c = v
    · exact absurd (ha.trans hb.symm) (hne c)
    · rw [if_pos (Or.inl ha.symm), if_pos ha, if_neg hb]
    · rw [if_pos (Or.inr hb.symm), if_neg ha, if_pos hb]
    · rw [if_neg (by rintro (h | h) <;> [exact ha h.symm; exact hb h.symm]), if_neg ha, if_neg hb]
  have h2 := Fintype.sum_bijective f hf
    (fun cb : π × Bool => (if (if cb.2 then den cb.1 else dst cb.1) = v then 1 else 0 : ℕ))
    (fun sb : σ × Bool => (if (if sb.2 then (A ^ slen sb.1) (sst sb.1) else sst sb.1) = v
      then 1 else 0 : ℕ)) (fun cb => by rw [hcomp cb])
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at h2
  simp only [Fintype.univ_bool, Finset.mem_singleton, Bool.true_eq_false, not_false_eq_true,
    Finset.sum_insert, Finset.sum_singleton] at h2
  rw [Finset.sum_congr rfl (fun c _ => h1 c), ← Finset.sum_add_distrib]
  simp only [Bool.false_eq_true, if_false, if_true] at h2 ⊢
  rw [show (∑ x, ((if den x = v then 1 else 0) + (if dst x = v then 1 else 0)) : ℕ) =
      ∑ x, ((if dst x = v then 1 else 0) + (if den x = v then 1 else 0)) from
      Finset.sum_congr rfl (fun x _ => add_comm _ _)] at h2
  rw [h2]
  first
    | exact Finset.sum_congr rfl (fun x _ => add_comm _ _)
    | (rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl (fun x _ => add_comm _ _))

/-- 粘回的数据（见文件说明）。 -/
structure GlueData (G : SimpleGraph V) where
  A : Equiv.Perm V
  hA : ∀ v, G.Adj v (A v)
  σ : Type
  [fσ : Fintype σ]
  sst : σ → V
  slen : σ → ℕ
  slen_pos : ∀ s, 0 < slen s
  edge_inj : ∀ s s' j j', j < slen s → j' < slen s' → (A ^ j) (sst s) = (A ^ j') (sst s') →
    s = s' ∧ j = j'
  π : Type
  [fπ : Fintype π]
  dp : π → List V
  dst : π → V
  den : π → V
  hdp : ∀ c, (dp c).IsChain G.Adj ∧ (dp c).Nodup ∧ (dp c).head? = some (dst c) ∧
    (dp c).getLast? = some (den c) ∧ dst c ≠ den c
  hint : ∀ c v, v ∈ dp c → v ≠ dst c → v ≠ den c →
    ∃ s j, 0 < j ∧ j < slen s ∧ (A ^ j) (sst s) = v
  hexcl : ∀ c c' v, c ≠ c' → v ∈ dp c → v ∈ dp c' → v = dst c ∨ v = den c
  hcov : ∀ s j, 0 < j → j < slen s → ∃ c, (A ^ j) (sst s) ∈ dp c
  hcount : ∀ v, (Finset.univ.filter fun c => v = dst c ∨ v = den c).card =
    (Finset.univ.filter fun s => sst s = v).card +
      (Finset.univ.filter fun s => (A ^ slen s) (sst s) = v).card
  m : ℕ
  Dp : ℕ → σ
  Dm : ℕ → σ
  hDne : ∀ i ≤ m, Dp i ≠ Dm i
  horb : ∀ i ≤ m, ∃ n : ℕ, (A ^ n) (sst (Dp i)) = sst (Dm i)
  hsep : ∀ i ≤ m, ∀ i' ≤ m, i ≠ i' → ∀ n : ℕ,
    (A ^ n) (sst (Dp i)) ≠ sst (Dp i') ∧ (A ^ n) (sst (Dp i)) ≠ sst (Dm i')
  hall : ∀ v, ∃ i ≤ m, ∃ n : ℕ, (A ^ n) v = sst (Dp i)
  hplus : ∀ i < m, ∃ c, EndsAt dst den c (sst (Dp (i + 1))) ((A ^ slen (Dp i)) (sst (Dp i)))
  hminus : ∀ i < m, ∃ c, EndsAt dst den c (sst (Dm (i + 1))) ((A ^ slen (Dm i)) (sst (Dm i)))
  hzero : ∃ c, EndsAt dst den c (sst (Dm 0)) ((A ^ slen (Dm 0)) (sst (Dm 0)))
  hextra : ∀ s, (∀ i ≤ m, s ≠ Dp i ∧ s ≠ Dm i) →
    ∃ c, EndsAt dst den c (sst s) ((A ^ slen s) (sst s))

namespace GlueData

variable {G : SimpleGraph V} (D : GlueData G)

attribute [instance] GlueData.fσ GlueData.fπ

/-- 行段的终点。 -/
def send (s : D.σ) : V := (D.A ^ D.slen s) (D.sst s)

/-- `v` 的出边（`v → A v`）不在任何行段上。 -/
def Ret (v : V) : Prop := ∀ s j, j < D.slen s → (D.A ^ j) (D.sst s) ≠ v

/-- `v` 是某行段的内点。 -/
def Int (v : V) : Prop := ∃ s j, 0 < j ∧ j < D.slen s ∧ (D.A ^ j) (D.sst s) = v

/-! ## 基本性质 -/

lemma pow_succ_apply (j : ℕ) (v : V) : (D.A ^ (j + 1)) v = D.A ((D.A ^ j) v) := by
  rw [pow_succ', Equiv.Perm.mul_apply]

lemma pow_add_apply (a b : ℕ) (v : V) : (D.A ^ (a + b)) v = (D.A ^ a) ((D.A ^ b) v) := by
  rw [pow_add, Equiv.Perm.mul_apply]

lemma A_ne (v : V) : D.A v ≠ v := (G.ne_of_adj (D.hA v)).symm

lemma symm_ne (v : V) : D.A.symm v ≠ v := by
  intro h
  have := D.A.apply_symm_apply v
  rw [h] at this
  exact D.A_ne v this

lemma send_eq (s : D.σ) : D.send s = D.A ((D.A ^ (D.slen s - 1)) (D.sst s)) := by
  unfold send
  rw [← pow_succ_apply, Nat.sub_add_cancel (D.slen_pos s)]

lemma sst_inj {s s' : D.σ} (h : D.sst s = D.sst s') : s = s' :=
  (D.edge_inj s s' 0 0 (D.slen_pos s) (D.slen_pos s') (by simpa using h)).1

lemma send_inj {s s' : D.σ} (h : D.send s = D.send s') : s = s' := by
  rw [send_eq, send_eq] at h
  exact (D.edge_inj s s' _ _ (by have := D.slen_pos s; omega) (by have := D.slen_pos s'; omega)
    (D.A.injective h)).1

lemma int_ne_sst {v : V} (hv : D.Int v) (s : D.σ) : D.sst s ≠ v := by
  obtain ⟨S, j, hj0, hj, rfl⟩ := hv
  intro h
  have := D.edge_inj s S 0 j (D.slen_pos s) hj (by rw [pow_zero, Equiv.Perm.one_apply]; exact h)
  omega

lemma int_ne_send {v : V} (hv : D.Int v) (s : D.σ) : D.send s ≠ v := by
  obtain ⟨S, j, hj0, hj, rfl⟩ := hv
  intro h
  have h2 : (D.A ^ j) (D.sst S) = D.A ((D.A ^ (j - 1)) (D.sst S)) := by
    rw [← pow_succ_apply, Nat.sub_add_cancel hj0]
  rw [send_eq, h2] at h
  obtain ⟨rfl, h3⟩ := D.edge_inj s S _ _ (by have := D.slen_pos s; omega) (by omega)
    (D.A.injective h)
  omega

lemma int_not_ret {v : V} (hv : D.Int v) : ¬ D.Ret v := by
  obtain ⟨S, j, -, hj, rfl⟩ := hv
  exact fun h => h S j hj rfl

lemma int_not_ret_symm {v : V} (hv : D.Int v) : ¬ D.Ret (D.A.symm v) := by
  obtain ⟨S, j, hj0, hj, rfl⟩ := hv
  intro h
  apply h S (j - 1) (by omega)
  rw [show (D.A ^ j) (D.sst S) = D.A ((D.A ^ (j - 1)) (D.sst S)) by
    rw [← pow_succ_apply, Nat.sub_add_cancel hj0], Equiv.symm_apply_apply]

/-- 不是内点时：出边被替换当且仅当 `v` 是某行段的起点。 -/
lemma not_ret_iff {v : V} (hv : ¬ D.Int v) : ¬ D.Ret v ↔ ∃ s, D.sst s = v := by
  constructor
  · intro h
    unfold Ret at h
    push Not at h
    obtain ⟨s, j, hj, hjv⟩ := h
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · exact ⟨s, by simpa using hjv⟩
    · exact absurd ⟨s, j, hj0, hj, hjv⟩ hv
  · rintro ⟨s, rfl⟩ h
    exact h s 0 (D.slen_pos s) (by simp)

/-- 不是内点时：入边被替换当且仅当 `v` 是某行段的终点。 -/
lemma not_ret_symm_iff {v : V} (hv : ¬ D.Int v) : ¬ D.Ret (D.A.symm v) ↔ ∃ s, D.send s = v := by
  constructor
  · intro h
    unfold Ret at h
    push Not at h
    obtain ⟨s, j, hj, hjv⟩ := h
    have hv' : (D.A ^ (j + 1)) (D.sst s) = v := by
      rw [pow_succ_apply, hjv, Equiv.apply_symm_apply]
    by_cases hjs : j + 1 < D.slen s
    · exact absurd ⟨s, j + 1, by omega, hjs, hv'⟩ hv
    · exact ⟨s, by unfold send; rw [show D.slen s = j + 1 by omega]; exact hv'⟩
  · rintro ⟨s, rfl⟩ h
    apply h s (D.slen s - 1) (by have := D.slen_pos s; omega)
    rw [send_eq, Equiv.symm_apply_apply]

/-! ## 块 -/

/-- 块：盘路与保留的原圈边。 -/
abbrev ι := D.π ⊕ {u : V // D.Ret u}

/-- 块的点表。 -/
def pc : D.ι → List V
  | .inl c => D.dp c
  | .inr u => [u.1, D.A u.1]

/-- 块的起点。 -/
def st : D.ι → V
  | .inl c => D.dst c
  | .inr u => u.1

/-- 块的终点。 -/
def en : D.ι → V
  | .inl c => D.den c
  | .inr u => D.A u.1

lemma hpc (c : D.ι) : (D.pc c).IsChain G.Adj ∧ (D.pc c).Nodup ∧ (D.pc c).head? = some (D.st c) ∧
    (D.pc c).getLast? = some (D.en c) ∧ D.st c ≠ D.en c := by
  rcases c with c | u
  · exact D.hdp c
  · refine ⟨?_, ?_, rfl, rfl, (D.A_ne u.1).symm⟩
    · simp only [pc, List.isChain_pair]
      exact D.hA u.1
    · simp only [pc, List.nodup_cons, List.mem_singleton, List.not_mem_nil, not_false_eq_true,
        List.nodup_nil, and_true]
      exact (D.A_ne u.1).symm

lemma dst_mem (c : D.π) : D.dst c ∈ D.dp c := List.mem_of_mem_head? (D.hdp c).2.2.1

lemma den_mem (c : D.π) : D.den c ∈ D.dp c := List.mem_of_mem_getLast? (D.hdp c).2.2.2.1

/-- 盘路的端点不是行段内点。 -/
lemma end_not_int {c : D.π} {v : V} (hv : v = D.dst c ∨ v = D.den c) : ¬ D.Int v := by
  intro hint
  have hpos : 0 < (Finset.univ.filter fun c => v = D.dst c ∨ v = D.den c).card :=
    Finset.card_pos.2 ⟨c, Finset.mem_filter.2 ⟨Finset.mem_univ _, hv⟩⟩
  rw [D.hcount] at hpos
  rcases Nat.eq_zero_or_pos (Finset.univ.filter fun s => D.sst s = v).card with h0 | h0
  · rw [h0, zero_add] at hpos
    obtain ⟨s, hs⟩ := Finset.card_pos.1 hpos
    exact D.int_ne_send hint s (Finset.mem_filter.1 hs).2
  · obtain ⟨s, hs⟩ := Finset.card_pos.1 h0
    exact D.int_ne_sst hint s (Finset.mem_filter.1 hs).2

/-- 块的端点不是行段内点。 -/
lemma blockEnd_not_int {c : D.ι} {v : V} (hv : v = D.st c ∨ v = D.en c) : ¬ D.Int v := by
  rcases c with c | u
  · exact D.end_not_int hv
  · intro hint
    rcases hv with h | h
    · rw [h] at hint
      exact D.int_not_ret hint u.2
    · rw [h] at hint
      apply D.int_not_ret_symm hint
      show D.Ret (D.A.symm (D.A u.1))
      rw [Equiv.symm_apply_apply]
      exact u.2

/-! ## 每点作块端点恰两次 -/

lemma card_sst_le (v : V) : (Finset.univ.filter fun s => D.sst s = v).card ≤ 1 :=
  Finset.card_le_one.2 fun a ha b hb =>
    D.sst_inj ((Finset.mem_filter.1 ha).2.trans (Finset.mem_filter.1 hb).2.symm)

lemma card_send_le (v : V) : (Finset.univ.filter fun s => D.send s = v).card ≤ 1 :=
  Finset.card_le_one.2 fun a ha b hb =>
    D.send_inj ((Finset.mem_filter.1 ha).2.trans (Finset.mem_filter.1 hb).2.symm)

lemma card_sst_eq (v : V) :
    (Finset.univ.filter fun s => D.sst s = v).card = if ∃ s, D.sst s = v then 1 else 0 := by
  split_ifs with h
  · obtain ⟨s, hs⟩ := h
    have := D.card_sst_le v
    have : 0 < (Finset.univ.filter fun s => D.sst s = v).card :=
      Finset.card_pos.2 ⟨s, Finset.mem_filter.2 ⟨Finset.mem_univ _, hs⟩⟩
    omega
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro s _ hs
    exact h ⟨s, hs⟩

lemma card_send_eq (v : V) :
    (Finset.univ.filter fun s => D.send s = v).card = if ∃ s, D.send s = v then 1 else 0 := by
  split_ifs with h
  · obtain ⟨s, hs⟩ := h
    have := D.card_send_le v
    have : 0 < (Finset.univ.filter fun s => D.send s = v).card :=
      Finset.card_pos.2 ⟨s, Finset.mem_filter.2 ⟨Finset.mem_univ _, hs⟩⟩
    omega
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro s _ hs
    exact h ⟨s, hs⟩

/-- 盘路端点次数。 -/
lemma card_dp (v : V) : (Finset.univ.filter fun c => v = D.dst c ∨ v = D.den c).card =
    (if ∃ s, D.sst s = v then 1 else 0) + (if ∃ s, D.send s = v then 1 else 0) := by
  rw [D.hcount, ← D.card_sst_eq, ← D.card_send_eq]
  rfl

lemma inr_end_iff {v : V} (u : {u : V // D.Ret u}) :
    (v = D.st (.inr u) ∨ v = D.en (.inr u)) ↔ (u.1 = v ∨ u.1 = D.A.symm v) := by
  show (v = u.1 ∨ v = D.A u.1) ↔ _
  constructor
  · rintro (h | h)
    · exact Or.inl h.symm
    · right; rw [h, Equiv.symm_apply_apply]
  · rintro (h | h)
    · exact Or.inl h.symm
    · right; rw [h, Equiv.apply_symm_apply]

/-- **不是行段内点的点恰作两个块的端点**。 -/
lemma ends_pair {v : V} (hv : ¬ D.Int v) :
    ∃ e₁ e₂ : D.ι, e₁ ≠ e₂ ∧ ∀ c, (v = D.st c ∨ v = D.en c) ↔ c = e₁ ∨ c = e₂ := by
  have hcard := D.card_dp v
  have hS := D.not_ret_iff hv
  have hE := D.not_ret_symm_iff hv
  have hne : v ≠ D.A.symm v := (D.symm_ne v).symm
  by_cases h1 : ∃ s, D.sst s = v <;> by_cases h2 : ∃ s, D.send s = v
  · -- 两条盘路
    rw [if_pos h1, if_pos h2] at hcard
    obtain ⟨c₁, c₂, hc, hset⟩ := Finset.card_eq_two.1 hcard
    have hR1 : ¬ D.Ret v := hS.2 h1
    have hR2 : ¬ D.Ret (D.A.symm v) := hE.2 h2
    refine ⟨.inl c₁, .inl c₂, fun e => hc (Sum.inl_injective e), fun c => ?_⟩
    rcases c with c | u
    · have := congrArg (fun F => c ∈ F) hset
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton] at this
      show (v = D.dst c ∨ v = D.den c) ↔ _
      rw [this]
      simp
    · rw [D.inr_end_iff]
      constructor
      · rintro (h | h)
        · exact absurd (h ▸ u.2) hR1
        · exact absurd (h ▸ u.2) hR2
      · rintro (h | h) <;> cases h
  · -- 起点：一条盘路与入边
    rw [if_pos h1, if_neg h2] at hcard
    obtain ⟨c₁, hset⟩ := Finset.card_eq_one.1 hcard
    have hR1 : ¬ D.Ret v := hS.2 h1
    have hR2 : D.Ret (D.A.symm v) := by by_contra h; exact h2 (hE.1 h)
    refine ⟨.inl c₁, .inr ⟨D.A.symm v, hR2⟩, Sum.inl_ne_inr, fun c => ?_⟩
    rcases c with c | u
    · have := congrArg (fun F => c ∈ F) hset
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton] at this
      show (v = D.dst c ∨ v = D.den c) ↔ _
      rw [this]
      simp
    · rw [D.inr_end_iff]
      constructor
      · rintro (h | h)
        · exact absurd (h ▸ u.2) hR1
        · right; exact congrArg Sum.inr (Subtype.ext h)
      · rintro (h | h)
        · cases h
        · right; cases h; rfl
  · -- 终点：一条盘路与出边
    rw [if_neg h1, if_pos h2] at hcard
    obtain ⟨c₁, hset⟩ := Finset.card_eq_one.1 hcard
    have hR1 : D.Ret v := by by_contra h; exact h1 (hS.1 h)
    have hR2 : ¬ D.Ret (D.A.symm v) := hE.2 h2
    refine ⟨.inl c₁, .inr ⟨v, hR1⟩, Sum.inl_ne_inr, fun c => ?_⟩
    rcases c with c | u
    · have := congrArg (fun F => c ∈ F) hset
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton] at this
      show (v = D.dst c ∨ v = D.den c) ↔ _
      rw [this]
      simp
    · rw [D.inr_end_iff]
      constructor
      · rintro (h | h)
        · right; exact congrArg Sum.inr (Subtype.ext h)
        · exact absurd (h ▸ u.2) hR2
      · rintro (h | h)
        · cases h
        · left; cases h; rfl
  · -- 两条保留边
    rw [if_neg h1, if_neg h2] at hcard
    have hR1 : D.Ret v := by by_contra h; exact h1 (hS.1 h)
    have hR2 : D.Ret (D.A.symm v) := by by_contra h; exact h2 (hE.1 h)
    refine ⟨.inr ⟨v, hR1⟩, .inr ⟨D.A.symm v, hR2⟩,
      fun e => hne (congrArg Subtype.val (Sum.inr_injective e)), fun c => ?_⟩
    rcases c with c | u
    · have hnot : ¬ (v = D.dst c ∨ v = D.den c) := by
        intro h
        have : 0 < (Finset.univ.filter fun c => v = D.dst c ∨ v = D.den c).card :=
          Finset.card_pos.2 ⟨c, Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩⟩
        omega
      constructor
      · intro h; exact absurd h hnot
      · rintro (h | h) <;> cases h
    · rw [D.inr_end_iff]
      constructor
      · rintro (h | h)
        · left; exact congrArg Sum.inr (Subtype.ext h)
        · right; exact congrArg Sum.inr (Subtype.ext h)
      · rintro (h | h)
        · left; cases h; rfl
        · right; cases h; rfl

lemma hend (c : D.ι) (v : V) (hv : v = D.st c ∨ v = D.en c) :
    ∃ c', c' ≠ c ∧ (v = D.st c' ∨ v = D.en c') ∧
      ∀ c'', (v = D.st c'' ∨ v = D.en c'') → c'' = c ∨ c'' = c' := by
  obtain ⟨e₁, e₂, hne, hiff⟩ := D.ends_pair (D.blockEnd_not_int hv)
  rcases (hiff c).1 hv with rfl | rfl
  · refine ⟨e₂, hne.symm, (hiff e₂).2 (Or.inr rfl), fun c'' h => (hiff c'').1 h⟩
  · refine ⟨e₁, hne, (hiff e₁).2 (Or.inl rfl), fun c'' h => ?_⟩
    rcases (hiff c'').1 h with h' | h'
    · exact Or.inr h'
    · exact Or.inl h'

lemma hinner (c c' : D.ι) (v : V) (hcc : c' ≠ c) (hv : v ∈ D.pc c) (hv' : v ∈ D.pc c') :
    v = D.st c ∨ v = D.en c := by
  rcases c with d | u
  · by_cases hd : v = D.dst d ∨ v = D.den d
    · exact hd
    push Not at hd
    have hint : D.Int v := by
      obtain ⟨s, j, h0, hj, hjv⟩ := D.hint d v hv hd.1 hd.2
      exact ⟨s, j, h0, hj, hjv⟩
    rcases c' with d' | u'
    · exact D.hexcl d d' v (fun e => hcc (congrArg Sum.inl e.symm)) hv hv'
    · exfalso
      simp only [pc, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv'
      rcases hv' with rfl | rfl
      · exact D.int_not_ret hint u'.2
      · apply D.int_not_ret_symm hint
        rw [Equiv.symm_apply_apply]
        exact u'.2
  · simp only [pc, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
    exact hv

/-! ## 连通 -/

/-- 同在一块。 -/
def SameP (a b : V) : Prop := ∃ c, a ∈ D.pc c ∧ b ∈ D.pc c

/-- 指定段的起点。 -/
def DS (v : V) : Prop := ∃ i ≤ D.m, v = D.sst (D.Dp i) ∨ v = D.sst (D.Dm i)

lemma ds_not_int {v : V} (h : D.DS v) : ¬ D.Int v := by
  obtain ⟨i, -, rfl | rfl⟩ := h
  · intro hi; exact D.int_ne_sst hi _ rfl
  · intro hi; exact D.int_ne_sst hi _ rfl

lemma sameP_of_ends {c : D.π} {a b : V} (h : EndsAt D.dst D.den c a b) : D.SameP a b := by
  refine ⟨.inl c, ?_, ?_⟩ <;> simp only [pc] <;> rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact D.dst_mem c
  · exact D.den_mem c
  · exact D.den_mem c
  · exact D.dst_mem c

/-- **沿 `A` 走**：从非内点 `v₀` 走 `n` 步到非内点，途中不经过指定段起点，则两端在块关系下相连。 -/
lemma walk (v₀ : V) (n : ℕ) (h0 : ¬ D.Int v₀) (hn : ¬ D.Int ((D.A ^ n) v₀))
    (hpre : ∀ s < n, ¬ D.DS ((D.A ^ s) v₀)) :
    Relation.ReflTransGen D.SameP v₀ ((D.A ^ n) v₀) := by
  have key := fg_walk (R := D.SameP) (fun s => (D.A ^ s) v₀) (fun s => ¬ D.Int ((D.A ^ s) v₀))
    (b := n) (fun s hs hsb => ?_) 0 (by simpa using h0) (Nat.zero_le _)
  · simpa using key
  set u := (D.A ^ s) v₀ with hu
  by_cases hr : D.Ret u
  · refine ⟨s + 1, by omega, by omega, ?_, ?_⟩
    · show ¬ D.Int ((D.A ^ (s + 1)) v₀)
      rw [pow_succ_apply, ← hu]
      intro hi
      apply D.int_not_ret_symm hi
      rw [Equiv.symm_apply_apply]
      exact hr
    · show Relation.ReflTransGen D.SameP ((D.A ^ s) v₀) ((D.A ^ (s + 1)) v₀)
      rw [pow_succ_apply, ← hu]
      refine Relation.ReflTransGen.single ⟨.inr ⟨u, hr⟩, ?_, ?_⟩ <;> simp [pc]
  · obtain ⟨S, hS⟩ := (D.not_ret_iff hs).1 hr
    have hnd : ∀ i ≤ D.m, S ≠ D.Dp i ∧ S ≠ D.Dm i := by
      intro i hi
      refine ⟨fun e => hpre s hsb ⟨i, hi, Or.inl ?_⟩, fun e => hpre s hsb ⟨i, hi, Or.inr ?_⟩⟩
      · rw [← hu, ← hS, e]
      · rw [← hu, ← hS, e]
    obtain ⟨c, hc⟩ := D.hextra S hnd
    have hle : s + D.slen S ≤ n := by
      by_contra hlt
      push Not at hlt
      apply hn
      refine ⟨S, n - s, by omega, by omega, ?_⟩
      rw [hS, hu, ← pow_add_apply, Nat.sub_add_cancel hsb.le]
    have hend : (D.A ^ (s + D.slen S)) v₀ = D.send S := by
      rw [add_comm, pow_add_apply, ← hu, ← hS]; rfl
    refine ⟨s + D.slen S, by have := D.slen_pos S; omega, hle, ?_, ?_⟩
    · show ¬ D.Int ((D.A ^ (s + D.slen S)) v₀)
      rw [hend]
      intro hi; exact D.int_ne_send hi S rfl
    · show Relation.ReflTransGen D.SameP ((D.A ^ s) v₀) ((D.A ^ (s + D.slen S)) v₀)
      rw [hend, ← hu, ← hS]
      exact Relation.ReflTransGen.single (D.sameP_of_ends hc)

/-- 有限置换：`v` 在 `A` 的一个正周期后回到自己。 -/
lemma exists_period (v : V) : ∃ N, 0 < N ∧ (D.A ^ N) v = v :=
  ⟨orderOf D.A, orderOf_pos D.A, by rw [pow_orderOf_eq_one, Equiv.Perm.one_apply]⟩

/-- 轨道对称。 -/
lemma orbit_symm {a b : V} {n : ℕ} (h : (D.A ^ n) a = b) : ∃ n' : ℕ, (D.A ^ n') b = a := by
  refine ⟨orderOf D.A * n - n, ?_⟩
  have hO := orderOf_pos D.A
  rw [← h, ← pow_add_apply, Nat.sub_add_cancel (Nat.le_mul_of_pos_left n hO), pow_mul,
    pow_orderOf_eq_one, one_pow, Equiv.Perm.one_apply]

/-- **第一个碰到的指定段起点**：`D₁ ≠ D₂` 的起点在同一轨道上，该轨道上的指定段起点只有这两个；从 `D₁` 的终点
沿 `A` 走，先碰到 `D₂` 的起点。 -/
lemma first_hit {D₁ D₂ : D.σ} (hne : D₁ ≠ D₂) (horb : ∃ n : ℕ, (D.A ^ n) (D.sst D₁) = D.sst D₂)
    (honly : ∀ n : ℕ, D.DS ((D.A ^ n) (D.sst D₁)) →
      (D.A ^ n) (D.sst D₁) = D.sst D₁ ∨ (D.A ^ n) (D.sst D₁) = D.sst D₂) :
    Relation.ReflTransGen D.SameP (D.send D₁) (D.sst D₂) := by
  set a := D.sst D₁ with ha
  set ℓ := D.slen D₁ with hℓ
  have hper : ∃ N, 0 < N ∧ (D.A ^ N) a = a := D.exists_period a
  set N := Nat.find hper with hN
  obtain ⟨hN0, hNa⟩ := Nat.find_spec hper
  set β := Nat.find horb with hβ
  have hβb : (D.A ^ β) a = D.sst D₂ := Nat.find_spec horb
  -- `ℓ ≤ β`
  have hℓβ : ℓ ≤ β := by
    by_contra hlt
    push Not at hlt
    have := D.edge_inj D₁ D₂ β 0 hlt (D.slen_pos D₂) (by rw [hβb]; simp)
    exact hne this.1
  -- `β < N`
  have hβN : β < N := by
    by_contra hge
    push Not at hge
    have e : (D.A ^ β) a = (D.A ^ (β - N)) a := by
      conv_lhs => rw [show β = (β - N) + N by omega]
      rw [pow_add_apply, hNa]
    have h' : (D.A ^ (β - N)) a = D.sst D₂ := e ▸ hβb
    have := Nat.find_min horb (show β - N < β by omega)
    exact this h'
  have hsend : D.send D₁ = (D.A ^ ℓ) a := rfl
  have htgt : (D.A ^ (β - ℓ)) (D.send D₁) = D.sst D₂ := by
    rw [hsend, ← pow_add_apply, Nat.sub_add_cancel hℓβ, hβb]
  have := D.walk (D.send D₁) (β - ℓ) (fun hi => D.int_ne_send hi D₁ rfl)
    (by rw [htgt]; intro hi; exact D.int_ne_sst hi D₂ rfl) (fun s hs hds => ?_)
  · rwa [htgt] at this
  have e : (D.A ^ s) (D.send D₁) = (D.A ^ (s + ℓ)) a := by rw [hsend, pow_add_apply]
  rw [e] at hds
  rcases honly _ hds with h | h
  · -- 回到 `a`：与最小周期矛盾
    have := Nat.find_min hper (show s + ℓ < N by omega)
    exact this ⟨by have := D.slen_pos D₁; omega, h⟩
  · have := Nat.find_min horb (show s + ℓ < β by omega)
    exact this h

/-- 第 `i` 行的轨道上，指定段起点只有 `Dp i`、`Dm i` 的起点。 -/
lemma only_i {i : ℕ} (hi : i ≤ D.m) (n : ℕ) (h : D.DS ((D.A ^ n) (D.sst (D.Dp i)))) :
    (D.A ^ n) (D.sst (D.Dp i)) = D.sst (D.Dp i) ∨ (D.A ^ n) (D.sst (D.Dp i)) = D.sst (D.Dm i) := by
  obtain ⟨i', hi', h'⟩ := h
  by_cases hii : i = i'
  · subst hii; exact h'
  · obtain ⟨h1, h2⟩ := D.hsep i hi i' hi' hii n
    rcases h' with h' | h'
    · exact absurd h' h1
    · exact absurd h' h2

lemma harcA (i : ℕ) (hi : i ≤ D.m) :
    Relation.ReflTransGen D.SameP (D.send (D.Dp i)) (D.sst (D.Dm i)) :=
  D.first_hit (D.hDne i hi) (D.horb i hi) (D.only_i hi)

lemma harcB (i : ℕ) (hi : i ≤ D.m) :
    Relation.ReflTransGen D.SameP (D.send (D.Dm i)) (D.sst (D.Dp i)) := by
  obtain ⟨β, hβ⟩ := D.horb i hi
  refine D.first_hit (D.hDne i hi).symm (D.orbit_symm hβ) (fun n h => ?_)
  have e : (D.A ^ n) (D.sst (D.Dm i)) = (D.A ^ (n + β)) (D.sst (D.Dp i)) := by
    rw [pow_add_apply, hβ]
  rw [e] at h ⊢
  rcases D.only_i hi _ h with h' | h'
  · exact Or.inr h'
  · exact Or.inl h'

/-- 每点连到某个指定段起点。 -/
lemma reach_ds (v : V) : ∃ i ≤ D.m, Relation.ReflTransGen D.SameP v (D.sst (D.Dp i)) ∨
    Relation.ReflTransGen D.SameP v (D.sst (D.Dm i)) := by
  -- 先走到一个非内点
  obtain ⟨u, hvu, hu⟩ : ∃ u, Relation.ReflTransGen D.SameP v u ∧ ¬ D.Int u := by
    by_cases hv : D.Int v
    · obtain ⟨s, j, hj0, hj, rfl⟩ := hv
      obtain ⟨c, hc⟩ := D.hcov s j hj0 hj
      exact ⟨D.dst c, Relation.ReflTransGen.single ⟨.inl c, hc, D.dst_mem c⟩,
        D.end_not_int (Or.inl rfl)⟩
    · exact ⟨v, .refl, hv⟩
  obtain ⟨i, hi, n, hn⟩ := D.hall u
  have hex : ∃ n, D.DS ((D.A ^ n) u) := ⟨n, i, hi, Or.inl hn⟩
  set n₀ := Nat.find hex
  obtain ⟨i', hi', h'⟩ := Nat.find_spec hex
  have hw := D.walk u n₀ hu (D.ds_not_int (Nat.find_spec hex)) (fun s hs => Nat.find_min hex hs)
  refine ⟨i', hi', ?_⟩
  rcases h' with h' | h'
  · exact Or.inl (hvu.trans (h' ▸ hw))
  · exact Or.inr (hvu.trans (h' ▸ hw))

include D in
/-- **`G` 有 Hamilton 圈**。 -/
theorem isHamiltonian (hV : 2 < Fintype.card V) : G.IsHamiltonian := by
  refine fg_isHamiltonian_of_rows G hV D.pc D.st D.en D.hpc (fun c c' v h h1 h2 => D.hinner c c' v h h1 h2)
    D.hend (m := D.m) (fun i => D.sst (D.Dp i)) (fun i => D.send (D.Dp i))
    (fun i => D.sst (D.Dm i)) (fun i => D.send (D.Dm i))
    (fun i hi => D.harcA i hi) (fun i hi => D.harcB i hi) (fun i hi => ?_) (fun i hi => ?_) ?_
    (fun v => ?_)
  · obtain ⟨c, hc⟩ := D.hplus i hi
    exact Relation.ReflTransGen.single (D.sameP_of_ends hc)
  · obtain ⟨c, hc⟩ := D.hminus i hi
    exact Relation.ReflTransGen.single (D.sameP_of_ends hc)
  · obtain ⟨c, hc⟩ := D.hzero
    exact Relation.ReflTransGen.single (D.sameP_of_ends hc)
  · obtain ⟨i, hi, h | h⟩ := D.reach_ds v
    · exact ⟨i, hi, Or.inl h⟩
    · exact ⟨i, hi, Or.inr (Or.inr (Or.inl h))⟩

end GlueData

end GNW.FiveGlue
