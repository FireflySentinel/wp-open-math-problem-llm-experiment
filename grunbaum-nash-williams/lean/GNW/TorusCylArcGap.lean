module

public import Mathlib

@[expose] public section

/-!
# 截弧：周期序列里相邻两个事件之间的“换洞”（GNW/TorusCylArc.lean 用）

`E` 是 `ℕ` 上周期为 `P` 的事件谓词，每个事件 `t` 有进值 `fin t`、出值 `fout t`（也是周期的）。
若一个周期里各事件的 `fout - fin` 之和不为零，则有相邻的两个事件 `p < e`（中间没有事件，
`e ≤ p + P`），使 `fout p ≠ fin e`。
-/

namespace GNW

/-- 周期谓词平移 `P` 的整数倍不变。 -/
private lemma periodic_iter_gap {P : ℕ} (E : ℕ → Prop) (hE : ∀ t, E (t + P) ↔ E t) :
    ∀ q x, E (x + P * q) ↔ E x := by
  intro q
  induction q with
  | zero => intro x; simp
  | succ q ih => intro x; rw [Nat.mul_succ, ← add_assoc, hE, ih]

theorem exists_gap {P : ℕ} (hP : 0 < P) (E : ℕ → Prop) [DecidablePred E] (fin fout : ℕ → ℤ)
    (hE : ∀ t, E (t + P) ↔ E t) (hfin : ∀ t, fin (t + P) = fin t)
    (hfout : ∀ t, fout (t + P) = fout t)
    (hsum : ∑ t ∈ (Finset.range P).filter E, (fout t - fin t) ≠ 0) :
    ∃ p e, E p ∧ E e ∧ p < e ∧ e ≤ p + P ∧ (∀ s, p < s → s < e → ¬ E s) ∧ fout p ≠ fin e := by
  classical
  -- [0, P) 里有事件
  obtain ⟨s, hsP, hEs⟩ : ∃ s, s < P ∧ E s := by
    by_contra hne
    push_neg at hne
    apply hsum
    apply Finset.sum_eq_zero
    intro t ht
    rw [Finset.mem_filter, Finset.mem_range] at ht
    exact (hne t ht.1 ht.2).elim
  -- 每个长 P 的窗口 (t, t + P] 里都有事件
  have hwin : ∀ t, ∃ x, t < x ∧ x ≤ P + t ∧ E x := by
    intro t
    have h1 := Nat.div_add_mod (P + t - s) P
    have h2 := Nat.mod_lt (P + t - s) hP
    refine ⟨s + P * ((P + t - s) / P), ?_, ?_, (periodic_iter_gap E hE _ s).2 hEs⟩
    · generalize P * ((P + t - s) / P) = m at h1 ⊢
      generalize (P + t - s) % P = r at h1 h2
      omega
    · generalize P * ((P + t - s) / P) = m at h1 ⊢
      generalize (P + t - s) % P = r at h1 h2
      omega
  -- L t：(t, t + P] 里最后一个事件
  obtain ⟨L, hL⟩ : ∃ L : ℕ → ℕ, ∀ t, L t = Nat.findGreatest E (P + t) := ⟨_, fun _ => rfl⟩
  have hLspec : ∀ t, E (L t) ∧ t < L t ∧ L t ≤ P + t ∧ ∀ k, L t < k → k ≤ P + t → ¬ E k := by
    intro t
    obtain ⟨x, hx1, hx2, hx3⟩ := hwin t
    rw [hL]
    exact ⟨Nat.findGreatest_spec hx2 hx3, lt_of_lt_of_le hx1 (Nat.le_findGreatest hx2 hx3),
      Nat.findGreatest_le _, fun k hk1 hk2 => Nat.findGreatest_is_greatest hk1 hk2⟩
  have hstep : ∀ t, L (t + 1) = if E (t + 1) then t + 1 + P else L t := by
    intro t
    rw [hL, hL]
    show Nat.findGreatest E (P + t + 1) = _
    rw [Nat.findGreatest_succ]
    have h2 : E (P + t + 1) ↔ E (t + 1) := by
      rw [show P + t + 1 = t + 1 + P by omega]; exact hE (t + 1)
    by_cases h : E (t + 1)
    · rw [if_pos (h2.2 h), if_pos h]; omega
    · rw [if_neg (mt h2.1 h), if_neg h]
  have hper : L P = L 0 + P := by
    obtain ⟨hE0, -, hle0, hmax0⟩ := hLspec 0
    rw [hL P, Nat.findGreatest_eq_iff]
    refine ⟨by omega, fun _ => (hE _).2 hE0, ?_⟩
    intro k hk1 hk2 hk
    have hk' : E (k - P) := (hE (k - P)).1 (by rwa [Nat.sub_add_cancel (by omega : P ≤ k)])
    exact hmax0 (k - P) (by omega) (by omega) hk'
  -- g t := fout (L t)，伸缩求和
  obtain ⟨g, hg⟩ : ∃ g : ℕ → ℤ, ∀ t, g t = fout (L t) := ⟨_, fun _ => rfl⟩
  have hgP : g P = g 0 := by
    rw [hg, hg, hper, hfout]
  have htel : ∑ t ∈ Finset.range P, (g (t + 1) - g t) = 0 := by
    rw [Finset.sum_range_sub g P, hgP, sub_self]
  have hdiff : ∀ t, g (t + 1) - g t = if E (t + 1) then fout (t + 1) - g t else 0 := by
    intro t
    by_cases h : E (t + 1)
    · rw [if_pos h, hg (t + 1), hstep, if_pos h, hfout]
    · rw [if_neg h, hg (t + 1), hstep, if_neg h, ← hg, sub_self]
  have hA : ∑ t ∈ Finset.range P, (if E (t + 1) then fout (t + 1) - g t else 0) = 0 := by
    exact Eq.trans (Finset.sum_congr rfl fun t _ => (hdiff t).symm) htel
  -- 平移一格的和仍不为零
  obtain ⟨φ, hφ⟩ : ∃ φ : ℕ → ℤ, ∀ t, φ t = if E t then fout t - fin t else 0 :=
    ⟨_, fun _ => rfl⟩
  have hφP : φ P = φ 0 := by
    rw [hφ, hφ]
    have e0 := hE 0
    have f0 := hfout 0
    have i0 := hfin 0
    rw [zero_add] at e0 f0 i0
    rw [f0, i0]
    by_cases h : E 0
    · rw [if_pos (e0.2 h), if_pos h]
    · rw [if_neg (mt e0.1 h), if_neg h]
  have hshift : ∑ t ∈ Finset.range P, φ (t + 1) = ∑ t ∈ Finset.range P, φ t := by
    have h1 := Finset.sum_range_succ φ P
    have h2 := Finset.sum_range_succ' φ P
    rw [hφP] at h1
    linarith
  have hB : ∑ t ∈ Finset.range P, φ (t + 1) ≠ 0 := by
    rw [hshift]
    rw [Finset.sum_filter] at hsum
    intro h0
    apply hsum
    exact Eq.trans (Finset.sum_congr rfl fun t _ => (hφ t).symm) h0
  have hC : ∑ t ∈ Finset.range P, (if E (t + 1) then g t - fin (t + 1) else 0) ≠ 0 := by
    intro h0
    apply hB
    have hsplit : ∀ t, φ (t + 1) = (if E (t + 1) then fout (t + 1) - g t else 0) +
        (if E (t + 1) then g t - fin (t + 1) else 0) := by
      intro t
      rw [hφ]
      split_ifs <;> ring
    rw [Finset.sum_congr rfl (fun t _ => hsplit t), Finset.sum_add_distrib, hA, h0, add_zero]
  obtain ⟨t, -, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hC
  have hEt : E (t + 1) := by
    by_contra h
    rw [if_neg h] at hne
    exact hne rfl
  rw [if_pos hEt] at hne
  obtain ⟨hEL, hltL, hleL, hmaxL⟩ := hLspec t
  refine ⟨L t, t + 1 + P, hEL, (hE (t + 1)).2 hEt, by omega, by omega, ?_, ?_⟩
  · intro k hk1 hk2
    exact hmaxL k hk1 (by omega)
  · rw [hfin, ← hg]
    exact sub_ne_zero.mp hne

end GNW
