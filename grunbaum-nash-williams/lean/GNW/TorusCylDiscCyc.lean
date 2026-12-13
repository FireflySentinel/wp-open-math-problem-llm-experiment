module

public import GNW.EmbeddingCut

@[expose] public section

/-!
# 置换圈上的先后次序

`HitB f z u v`：从 `z` 出发沿 `f` 走，到 `u` 之前没碰到 `v`（`u = v` 时平凡成立）。
`HitB f (f x) y w` 就是圈上的循环次序“`x` 之后先到 `y` 再到 `w`”；主要结论是它的轮换不变性
`hitB_rotate`。
-/

open Equiv Function

set_option linter.unusedSectionVars false

namespace GNW

variable {α : Type*} [Fintype α] [DecidableEq α] (f : Perm α)

/-- 从 `z` 出发沿 `f` 走，到 `u` 之前没碰到 `v`。 -/
def HitB (z u v : α) : Prop := ∃ n : ℕ, (f ^ n) z = u ∧ ∀ k < n, (f ^ k) z ≠ v

variable {f}

theorem hitB_self (z v : α) : HitB f z z v := ⟨0, by simp, fun k hk => absurd hk (Nat.not_lt_zero k)⟩

lemma pow_succ_apply_eq_apply (n : ℕ) (z : α) : (f ^ (n + 1)) z = (f ^ n) (f z) := by
  rw [pow_succ, Perm.mul_apply]

/-- `f^L x = x` 时，步数可以对 `L` 取模。 -/
lemma pow_mod_apply_of_pow_apply_eq {L : ℕ} {x : α} (hL : (f ^ L) x = x) (t : ℕ) :
    (f ^ (t % L)) x = (f ^ t) x := by
  have h1 : ((f ^ L) ^ (t / L)) x = x := Perm.pow_apply_eq_self_of_apply_eq_self hL _
  have e : (f ^ t) x = (f ^ (t % L)) (((f ^ L) ^ (t / L)) x) := by
    rw [← Perm.mul_apply, ← pow_mul, ← pow_add, Nat.mod_add_div]
  rw [e, h1]

/-- 起点不是 `u`、`v` 时，往前挪一步不改变先后。 -/
theorem hitB_step {z u v : α} (hu : z ≠ u) (hv : z ≠ v) : HitB f z u v ↔ HitB f (f z) u v := by
  constructor
  · rintro ⟨n, hn, hk⟩
    cases n with
    | zero => exact (hu (by simpa using hn)).elim
    | succ m =>
      refine ⟨m, by rw [← pow_succ_apply_eq_apply]; exact hn, fun k hk' => ?_⟩
      rw [← pow_succ_apply_eq_apply]
      exact hk (k + 1) (by omega)
  · rintro ⟨m, hm, hk⟩
    refine ⟨m + 1, by rw [pow_succ_apply_eq_apply]; exact hm, fun k hk' => ?_⟩
    cases k with
    | zero => simpa using hv
    | succ j =>
      rw [pow_succ_apply_eq_apply]
      exact hk j (by omega)

theorem hitB_trans {z a b c : α} (h1 : HitB f z a b) (h2 : HitB f z b c) : HitB f z a c := by
  obtain ⟨n1, h1a, h1b⟩ := h1
  obtain ⟨n2, h2b, h2c⟩ := h2
  refine ⟨n1, h1a, fun k hk => h2c k ?_⟩
  by_contra hcon
  exact h1b n2 (by omega) h2b

/-- 同圈的 `a`、`b`：从 `f a` 出发，先到 `b` 再回到 `a`。 -/
theorem hitB_after {a b : α} (h : f.SameCycle a b) : HitB f (f a) b a := by
  obtain ⟨m, hm, hk⟩ := CMap.exists_hit_after f h
  exact ⟨m, hm, fun k hk' => (hk k hk').1⟩

theorem hitB_total {z a b : α} (h : f.SameCycle z a) : HitB f z a b ∨ HitB f z b a := by
  obtain ⟨t, ht⟩ := sameCycle_iff_nat.1 h
  obtain ⟨m, hm, hmin⟩ := CMap.exists_first_hit f z a b ⟨t, Or.inl ht⟩
  rcases hm with hm | hm
  · exact Or.inl ⟨m, hm, fun k hk => (hmin k hk).2⟩
  · exact Or.inr ⟨m, hm, fun k hk => (hmin k hk).1⟩

theorem hitB_antisymm {z a b : α} (hab : a ≠ b) (h : HitB f z a b) : ¬ HitB f z b a := by
  rintro ⟨n2, h2b, h2a⟩
  obtain ⟨n1, h1a, h1b⟩ := h
  rcases lt_trichotomy n1 n2 with hlt | heq | hgt
  · exact h2a n1 hlt h1a
  · subst heq
    exact hab (h1a.symm.trans h2b)
  · exact h1b n2 hgt h2b

/-- 循环次序的轮换：`x` 之后先 `y` 后 `w`，则 `y` 之后先 `w` 后 `x`。 -/
theorem hitB_rotate {x y w : α} (hxy : x ≠ y) (hyw : y ≠ w) (hxw : x ≠ w)
    (hy : f.SameCycle x y) (hw : f.SameCycle x w) (h : HitB f (f x) y w) : HitB f (f y) w x := by
  obtain ⟨n, hn, hnw⟩ := h
  have hxy' : (f ^ (n + 1)) x = y := by rw [pow_succ_apply_eq_apply]; exact hn
  have hyw' : f.SameCycle (f y) w := (Perm.SameCycle.refl f y).apply_left.trans (hy.symm.trans hw)
  obtain ⟨t, ht⟩ := sameCycle_iff_nat.1 hyw'
  obtain ⟨m, hm, hmin⟩ := CMap.exists_first_hit f (f y) w x ⟨t, Or.inl ht⟩
  rcases hm with hm | hm
  · exact ⟨m, hm, fun k hk => (hmin k hk).2⟩
  · exfalso
    -- 从 `x` 走 `n+1` 步到 `y`，再走 `m+1` 步回到 `x`，一路没碰到 `w`；而 `w` 在 `x` 的圈上。
    have hL : (f ^ ((m + 1) + (n + 1))) x = x := by
      rw [pow_add, Perm.mul_apply, hxy', pow_succ_apply_eq_apply, hm]
    have hnot : ∀ j < (m + 1) + (n + 1), (f ^ j) x ≠ w := by
      intro j hj
      by_cases hj1 : j ≤ n + 1
      · cases j with
        | zero => simpa using hxw
        | succ i =>
          rw [pow_succ_apply_eq_apply]
          by_cases hi : i < n
          · exact hnw i hi
          · have hin : i = n := by omega
            subst hin
            rw [hn]
            exact hyw
      · obtain ⟨k, rfl⟩ : ∃ k, j = k + (n + 1 + 1) := ⟨j - (n + 1 + 1), by omega⟩
        rw [pow_add, Perm.mul_apply, pow_succ' f (n + 1), Perm.mul_apply, hxy']
        exact (hmin k (by omega)).1
    obtain ⟨s, hs⟩ := sameCycle_iff_nat.1 hw
    exact hnot (s % ((m + 1) + (n + 1))) (Nat.mod_lt _ (by omega))
      (by rw [pow_mod_apply_of_pow_apply_eq hL, hs])

/-- 首个记号：`u` 是记号，与 `z` 同圈；对 `z` 所在圈里的其余记号 `v`，从 `z` 出发都先到 `u`。
则从 `z` 出发第一个碰到的记号是 `u`。 -/
theorem firstMark_of_hitB {T : α → Prop} {z u : α} (hzu : f.SameCycle z u)
    (h : ∀ v, T v → f.SameCycle z v → v ≠ u → HitB f z u v) :
    ∃ t : ℕ, (f ^ t) z = u ∧ ∀ k < t, ¬ T ((f ^ k) z) := by
  have hex : ∃ t : ℕ, (f ^ t) z = u := sameCycle_iff_nat.1 hzu
  refine ⟨Nat.find hex, Nat.find_spec hex, fun k hk hT => ?_⟩
  have hne : (f ^ k) z ≠ u := Nat.find_min hex hk
  obtain ⟨n, hn, hnv⟩ := h _ hT (CMap.sameCycle_pow_apply f z k) hne
  have hle : Nat.find hex ≤ n := Nat.find_min' hex hn
  exact hnv k (by omega) rfl

end GNW
