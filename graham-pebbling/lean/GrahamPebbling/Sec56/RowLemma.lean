module

public import Mathlib
public import GrahamPebbling.Sec56.Basic
public import GrahamPebbling.Sec56.Select
public import GrahamPebbling.Sec56.Strata

@[expose] public section

/-!
# 第 5.1 节：选行引理 (6)

可以取 I ⊆ J、|I| ≤ c，使 3.999T − 3i − w₀ − (i − |U| + w₀)₊ ≥ E。

前两种情形（l ≤ c；l > c 且 E ≥ 10y）与原文相同。第三种情形（l > c 且 E < 10y）里，
原文从 R 中等可能取 0.35y 行并用逐行揭示的集中不等式；这里改为：把 k_q ≤ 10⁴ 的行按 k_q 分层，
在不小于 2000 行的每层里等量取 ⌊0.35·层大小⌋ 行，对所有这样的取法求平均（见 Strata.lean）。
这样 T 与 i 在族中是常数，只有 w₀ 随取法变化，平均数即可。k_q > 10⁴ 的行最后全部加回。
-/

open Finset

namespace Pebbling.Sec56

lemma c_q : (c : ℚ) = 36 * 10 ^ 18 := by norm_num [c]
lemma y_q : (y : ℚ) = 10 ^ 20 := by norm_num [y]

/-- 逐项不等式求和。 -/
lemma sum_bound (s : Finset ℕ) (A B C Dd : ℕ → ℚ) (a b cc dd e : ℚ)
    (h : ∀ k ∈ s, cc * C k - dd * Dd k - e ≤ a * A k - b * B k) :
    cc * ∑ k ∈ s, C k - dd * ∑ k ∈ s, Dd k - s.card * e ≤
      a * ∑ k ∈ s, A k - b * ∑ k ∈ s, B k := by
  have := sum_le_sum h
  simp only [sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul] at this
  linarith

namespace Data

set_option linter.unusedSectionVars false

variable {α β : Type*} [DecidableEq α] [DecidableEq β] (D : Data α β)

/-- 选行引理 (6)。 -/
theorem row_lemma : ∃ I ⊆ D.J, I.card ≤ c ∧ (D.E : ℚ) ≤ D.lhs6 I := by
  have hl : D.J.card ≤ y := D.card_J_le
  have hlq : (D.J.card : ℚ) ≤ 10 ^ 20 := by
    have : (D.J.card : ℚ) ≤ y := by exact_mod_cast hl
    rwa [y_q] at this
  have hK : (D.Mk.card : ℚ) = ∑ q ∈ D.J, (D.kq q : ℚ) := by exact_mod_cast D.Mk_card_eq_sum
  have hK2 : 2 * (D.J.card : ℚ) ≤ D.Mk.card := by
    have := sum_le_sum (s := D.J) (fun q hq => (show (2 : ℚ) ≤ D.kq q by exact_mod_cast D.kq_two hq))
    rw [sum_const, nsmul_eq_mul] at this
    linarith
  have hE := D.E_q
  by_cases hlc : D.J.card ≤ c
  · -- 情形一：l ≤ c，取全部 J
    refine ⟨D.J, subset_refl _, hlc, ?_⟩
    have h6 := D.lhs6_ge D.J
    rw [D.T_J] at h6
    rw [hE]; linarith
  push_neg at hlc
  have hlcq : (36 * 10 ^ 18 : ℚ) < D.J.card := by rw [← c_q]; exact_mod_cast hlc
  by_cases hE10 : 10 * (10 ^ 20 : ℚ) ≤ D.E
  · -- 情形二：E ≥ 10y，取 k_q 最大的 c 行
    obtain ⟨I, hIJ, hIc, havg⟩ := exists_sub_avg_ge D.J (fun q => (D.kq q : ℚ)) hlc.le
    refine ⟨I, hIJ, hIc.le, ?_⟩
    have h6 := D.lhs6_ge I
    have hT : (D.T I : ℚ) = ∑ q ∈ I, (D.kq q : ℚ) := by exact_mod_cast D.T_eq_sum I
    rw [hIc, c_q] at h6
    rw [c_q, ← hK, ← hT] at havg
    rw [hE] at hE10 ⊢
    set T := (D.T I : ℚ)
    set K := (D.Mk.card : ℚ)
    set l := (D.J.card : ℚ)
    have h1 : l * (T - 36 * 10 ^ 18) ≥ 36 * 10 ^ 18 * (K - l) := by nlinarith
    have hTc : 0 ≤ T - 36 * 10 ^ 18 := by
      by_contra hneg
      push_neg at hneg
      have : l * (T - 36 * 10 ^ 18) < 0 := mul_neg_of_pos_of_neg (by linarith) hneg
      nlinarith
    have h2 : 10 ^ 20 * (T - 36 * 10 ^ 18) ≥ l * (T - 36 * 10 ^ 18) :=
      mul_le_mul_of_nonneg_right hlq hTc
    have h3 : T - 36 * 10 ^ 18 ≥ 36 / 100 * (K - l) := by nlinarith
    linarith
  push_neg at hE10
  -- 情形三：分层平均
  set S := D.J.filter (fun q => D.kq q ≤ 10 ^ 4) with hS
  set Bg := D.J.filter (fun q => ¬ D.kq q ≤ 10 ^ 4) with hBg
  have hSN : ∀ q ∈ S, D.kq q ≤ 10 ^ 4 := fun q hq => (mem_filter.1 hq).2
  have hSJ : S ⊆ D.J := filter_subset _ _
  have hBgJ : Bg ⊆ D.J := filter_subset _ _
  obtain ⟨Is, hIs, hw⟩ := Strata.exists_member (S := S) (g := D.kq) (N := 10 ^ 4) (τ := 2000) le_rfl hSN
    D.Us (fun p => S.filter (fun q => (q, p) ∈ D.Mk)) (fun p _ => filter_subset _ _)
  have hIsS : Is ⊆ S := (Strata.mem_fam.1 hIs).1
  have hw0 : D.w0 Is =
      (D.Us.filter (fun p => ¬ Disjoint Is (S.filter (fun q => (q, p) ∈ D.Mk)))).card := by
    unfold w0 W0; congr 1; apply filter_congr; intro p _
    rw [not_disjoint_iff]
    constructor
    · rintro ⟨q, hq, hm⟩; exact ⟨q, hq, mem_filter.2 ⟨hIsS hq, hm⟩⟩
    · rintro ⟨q, hq, hm⟩; exact ⟨q, hq, (mem_filter.1 hm).2⟩
  have hDsumN : ∑ p ∈ D.Us, (S.filter (fun q => (q, p) ∈ D.Mk)).card ≤ D.T S := by
    have e1 : ∑ p ∈ D.Us, (S.filter (fun q => (q, p) ∈ D.Mk)).card =
        ((S ×ˢ D.Us).filter (fun x => x ∈ D.Mk)).card := by
      simp only [card_filter]
      rw [sum_product]
      exact sum_comm
    rw [e1]
    apply card_le_card
    intro x hx
    obtain ⟨hx1, hx2⟩ := mem_filter.1 hx
    exact mem_filter.2 ⟨hx2, (mem_product.1 hx1).1⟩
  have hDsum : ∑ p ∈ D.Us, ((S.filter (fun q => (q, p) ∈ D.Mk)).card : ℚ) ≤ D.T S := by
    exact_mod_cast hDsumN
  -- 族中 T 与 i 是常数
  have hTs : (D.T Is : ℚ) = ∑ k ∈ range (10 ^ 4 + 1), (Strata.mk S D.kq 2000 k : ℚ) * k := by
    rw [D.T_eq_sum]; push_cast
    exact Strata.sum_fam hSN hIs (fun k => (k : ℚ))
  have his : (Is.card : ℚ) = ∑ k ∈ range (10 ^ 4 + 1), (Strata.mk S D.kq 2000 k : ℚ) * 1 := by
    rw [card_eq_sum_ones]; push_cast
    exact Strata.sum_fam hSN hIs (fun _ => (1 : ℚ))
  have hKS : (D.T S : ℚ) = ∑ k ∈ range (10 ^ 4 + 1), (Strata.nk S D.kq k : ℚ) * k := by
    rw [D.T_eq_sum]; push_cast
    exact Strata.sum_S hSN (fun k => (k : ℚ))
  have hlS : (S.card : ℚ) = ∑ k ∈ range (10 ^ 4 + 1), (Strata.nk S D.kq k : ℚ) * 1 := by
    rw [card_eq_sum_ones]; push_cast
    exact Strata.sum_S hSN (fun _ => (1 : ℚ))
  have hnk01 : ∀ k, k < 2 → Strata.nk S D.kq k = 0 := by
    intro k hk
    unfold Strata.nk
    rw [card_eq_zero, filter_eq_empty_iff]
    intro q hq h
    have := D.kq_two (hSJ hq)
    omega
  have hmk01 : ∀ k, k < 2 → Strata.mk S D.kq 2000 k = 0 := by
    intro k hk
    have := Strata.mk_le S D.kq 2000 k
    rw [hnk01 k hk] at this; omega
  -- 逐层的两条不等式
  have hG1 : 35 / 100 * (2999 / 1000) * (D.T S : ℚ) - 35 / 100 * 3 * S.card - 10001 * (701 * 30000) ≤
      2999 / 1000 * (D.T Is : ℚ) - 3 * Is.card := by
    rw [hTs, his, hKS, hlS]
    have := sum_bound (range (10 ^ 4 + 1))
      (fun k => (Strata.mk S D.kq 2000 k : ℚ) * k) (fun k => (Strata.mk S D.kq 2000 k : ℚ) * 1)
      (fun k => (Strata.nk S D.kq k : ℚ) * k) (fun k => (Strata.nk S D.kq k : ℚ) * 1)
      (2999 / 1000) 3 (35 / 100 * (2999 / 1000)) (35 / 100 * 3) (701 * 30000) ?_
    · simpa using this
    intro k hk
    have hk' : k ≤ 10 ^ 4 := Nat.lt_succ_iff.1 (mem_range.1 hk)
    by_cases h2 : k < 2
    · rw [hnk01 k h2, hmk01 k h2]; norm_num
    push_neg at h2
    have hmk := Strata.mk_ge_q S D.kq 2000 k
    have hkq : (2 : ℚ) ≤ k := by exact_mod_cast h2
    have hkq' : (k : ℚ) ≤ 10 ^ 4 := by exact_mod_cast hk'
    have hck0 : (0 : ℚ) ≤ 2999 / 1000 * k - 3 := by linarith
    have hck1 : 2999 / 1000 * (k : ℚ) - 3 ≤ 30000 := by linarith
    have := mul_le_mul_of_nonneg_right hmk hck0
    push_cast at this
    nlinarith
  have hG2 : 35 / 100 * (3999 / 1000) * (D.T S : ℚ) - 35 / 100 * 4 * S.card - 10001 * (701 * 40000) ≤
      3999 / 1000 * (D.T Is : ℚ) - 4 * Is.card := by
    rw [hTs, his, hKS, hlS]
    have := sum_bound (range (10 ^ 4 + 1))
      (fun k => (Strata.mk S D.kq 2000 k : ℚ) * k) (fun k => (Strata.mk S D.kq 2000 k : ℚ) * 1)
      (fun k => (Strata.nk S D.kq k : ℚ) * k) (fun k => (Strata.nk S D.kq k : ℚ) * 1)
      (3999 / 1000) 4 (35 / 100 * (3999 / 1000)) (35 / 100 * 4) (701 * 40000) ?_
    · simpa using this
    intro k hk
    have hk' : k ≤ 10 ^ 4 := Nat.lt_succ_iff.1 (mem_range.1 hk)
    by_cases h2 : k < 2
    · rw [hnk01 k h2, hmk01 k h2]; norm_num
    push_neg at h2
    have hmk := Strata.mk_ge_q S D.kq 2000 k
    have hkq : (2 : ℚ) ≤ k := by exact_mod_cast h2
    have hkq' : (k : ℚ) ≤ 10 ^ 4 := by exact_mod_cast hk'
    have hck0 : (0 : ℚ) ≤ 3999 / 1000 * k - 4 := by linarith
    have hck1 : 3999 / 1000 * (k : ℚ) - 4 ≤ 40000 := by linarith
    have := mul_le_mul_of_nonneg_right hmk hck0
    push_cast at this
    nlinarith
  have hisle : (Is.card : ℚ) ≤ 35 / 100 * S.card := by
    rw [his, hlS, mul_sum]
    apply sum_le_sum; intro k _
    have := Strata.mk_le_q S D.kq 2000 k
    linarith
  -- S 与 Bg 的计数
  have hSB : S.card + Bg.card = D.J.card := card_filter_add_card_filter_not _
  have hSBsum : ∑ q ∈ S, (D.kq q : ℚ) + ∑ q ∈ Bg, (D.kq q : ℚ) = ∑ q ∈ D.J, (D.kq q : ℚ) :=
    sum_filter_add_sum_filter_not _ _ _
  have hTSq : (D.T S : ℚ) = ∑ q ∈ S, (D.kq q : ℚ) := by exact_mod_cast D.T_eq_sum S
  have hBgk : (10001 : ℚ) * Bg.card ≤ ∑ q ∈ Bg, (D.kq q : ℚ) := by
    have := sum_le_sum (s := Bg) (fun q hq =>
      (show (10001 : ℚ) ≤ D.kq q by
        have := (mem_filter.1 hq).2; push_neg at this; exact_mod_cast this))
    rw [sum_const, nsmul_eq_mul] at this; linarith
  have hKS2 : 2 * (S.card : ℚ) ≤ D.T S := by
    have := sum_le_sum (s := S) (fun q hq => (show (2 : ℚ) ≤ D.kq q by exact_mod_cast D.kq_two (hSJ hq)))
    rw [sum_const, nsmul_eq_mul] at this
    rw [hTSq]; linarith
  have hSBq : (S.card : ℚ) + Bg.card = D.J.card := by exact_mod_cast hSB
  have hBgsmall : (10001 : ℚ) * Bg.card ≤ 11 * 10 ^ 20 := by
    have hE10' : (D.Mk.card : ℚ) - D.J.card < 10 * 10 ^ 20 := by rw [← hE]; exact hE10
    have : (0 : ℚ) ≤ ∑ q ∈ S, (D.kq q : ℚ) := sum_nonneg (fun q _ => Nat.cast_nonneg _)
    linarith
  have hlS35 : (35 * 10 ^ 18 : ℚ) ≤ S.card := by
    linarith
  -- I_s 满足 (6)，右端换成 E_S
  have hESle : (D.T S : ℚ) - S.card ≤ D.lhs6 Is := by
    have hw0q : 2 * (D.w0 Is : ℚ) ≤ D.Us.card + 7 / 40 * D.T S := by
      rw [hw0]; linarith
    have hwT : (D.w0 Is : ℚ) ≤ D.T Is := by exact_mod_cast D.w0_le_T Is
    unfold lhs6
    have hmax : max 0 ((Is.card : ℚ) - D.Us.card + D.w0 Is) ≤
        3999 / 1000 * (D.T Is : ℚ) - 3 * Is.card - D.w0 Is - (D.T S - S.card) := by
      apply max_le
      · linarith
      · linarith
    linarith
  -- 加回 k_q > 10⁴ 的行
  have hdisj : Disjoint Is Bg :=
    disjoint_left.2 fun q hq hqB => (mem_filter.1 hqB).2 (mem_filter.1 (hIsS hq)).2
  refine ⟨Is ∪ Bg, union_subset (hIsS.trans hSJ) hBgJ, ?_, ?_⟩
  · have h1 : ((Is ∪ Bg).card : ℚ) ≤ Is.card + Bg.card := by exact_mod_cast card_union_le Is Bg
    have hSy : (S.card : ℚ) ≤ 10 ^ 20 := by linarith
    have : ((Is ∪ Bg).card : ℚ) ≤ 36 * 10 ^ 18 := by
      linarith
    rw [← c_q] at this
    exact_mod_cast this
  · have hu := D.lhs6_union Bg hdisj
    have hBgsum : ∑ q ∈ Bg, ((D.kq q : ℚ) - 1) ≤ ∑ q ∈ Bg, (1999 / 1000 * (D.kq q : ℚ) - 4) := by
      apply sum_le_sum; intro q hq
      have : (10001 : ℚ) ≤ D.kq q := by
        have := (mem_filter.1 hq).2; push_neg at this; exact_mod_cast this
      linarith
    have hBgE : ∑ q ∈ Bg, ((D.kq q : ℚ) - 1) = ∑ q ∈ Bg, (D.kq q : ℚ) - Bg.card := by
      rw [sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one]
    rw [hE, hK]
    linarith

end Data
end Pebbling.Sec56
