module

public import Mathlib
public import GrahamPebbling.Sec4.Sec43

@[expose] public section

/-!
# §4.2: few active positions on both sides

When `X, V < 10^4 y` and `Z_0 < 5y`, take `A` = all non-empty `P` positions, `p_*` and a window of
`0.499 n` columns, `I` = a window of `0.639 y` rows, `B` = all `Z_0` positions.  Averaging over the
`y · n` cyclic windows gives one gate whose savings cover all helpers.
-/

namespace Sec4

open Finset HFacts

section window

variable {N : ℕ} [NeZero N]

/-- the cyclic window `{s, s+1, …, s+k-1}` -/
def win (k : ℕ) (s : Fin N) : Finset (Fin N) := univ.filter fun q => ((q - s : Fin N) : ℕ) < k

theorem card_val_lt (k : ℕ) (hk : k ≤ N) :
    (univ.filter fun u : Fin N => (u : ℕ) < k).card = k := by
  have := Fin.card_filter_val_lt (n := N) (m := k)
  rw [min_eq_right hk] at this
  simpa using this

theorem card_win (k : ℕ) (hk : k ≤ N) (s : Fin N) : (win k s).card = k := by
  refine Eq.trans ?_ (card_val_lt k hk)
  unfold win
  refine card_nbij' (fun q => q - s) (fun u => u + s) ?_ ?_ ?_ ?_
  · intro q hq; simp only [mem_filter, mem_univ, true_and, coe_filter, Set.mem_setOf_eq] at hq ⊢
    exact hq
  · intro u hu; simp only [mem_filter, mem_univ, true_and, coe_filter, Set.mem_setOf_eq] at hu ⊢
    rwa [add_sub_cancel_right]
  · intro q _; exact sub_add_cancel q s
  · intro u _; exact add_sub_cancel_right u s

theorem count_win (k : ℕ) (hk : k ≤ N) (q : Fin N) :
    (univ.filter fun s => q ∈ win k s).card = k := by
  refine Eq.trans ?_ (card_val_lt k hk)
  refine card_nbij' (fun s => q - s) (fun u => q - u) ?_ ?_ ?_ ?_
  · intro s hs; simp only [win, mem_filter, mem_univ, true_and, coe_filter, Set.mem_setOf_eq] at hs ⊢
    exact hs
  · intro u hu; simp only [win, mem_filter, mem_univ, true_and, coe_filter, Set.mem_setOf_eq] at hu ⊢
    rwa [sub_sub_cancel]
  · intro s _; exact sub_sub_cancel q s
  · intro u _; exact sub_sub_cancel q u

theorem sum_ind_win (k : ℕ) (hk : k ≤ N) (q : Fin N) :
    ∑ s : Fin N, (if q ∈ win k s then (1 : ℤ) else 0) = k := by
  rw [sum_boole, count_win k hk]

end window

def i0 : ℕ := 639 * 10 ^ 17
def w0 : ℕ := 499 * 10 ^ 26

theorem yy_num : yy = 100000000000000000000 := by rw [yy_def]; norm_num
theorem nn_num : nn = 100000000000000000000000000000 := by rw [nn_def, yy_def]; norm_num
theorem i0_le : i0 ≤ yy := by rw [yy_num]; norm_num [i0]
theorem w0_le : w0 ≤ nn := by rw [nn_num]; norm_num [w0]

/-- the part of a row's value in §4.2 that is averaged -/
def psi (h : Helpers) (I : Finset (Fin yy)) (W : Finset (Fin nn)) (q : Fin yy) : ℤ :=
  ((h.hR q % 4 : ℕ) : ℤ) * (2 * (if q ∈ I then 1 else 0) - 1) +
    ∑ p ∈ Mq h q, (4 * (if q ∈ I then 1 else 0) * (if p ∈ W then 1 else 0) - 1)

theorem psi_le (h : Helpers) (A W : Finset (Fin nn)) (I : Finset (Fin yy)) (hW : W ⊆ A)
    (q : Fin yy) : psi h I W q ≤ rowV42 h A I q := by
  unfold psi rowV42
  apply add_le_add
  · by_cases hq : q ∈ I <;> simp [hq]
  · apply sum_le_sum
    intro p _
    unfold markV
    by_cases hq : q ∈ I <;> by_cases hp : p ∈ W
    · simp [hq, hp, hW hp]
    · simp only [hq, hp, if_true, if_false]; split_ifs <;> norm_num
    · simp only [hq, hp, if_true, if_false, false_and]; norm_num
    · simp only [hq, hp, if_true, if_false, false_and]; norm_num

theorem psi_avg_row (h : Helpers) (q : Fin yy) :
    ∑ s : Fin yy, ∑ t : Fin nn, psi h (win i0 s) (win w0 t) q =
      ((h.hR q % 4 : ℕ) : ℤ) * (nn * (2 * i0 - yy)) +
        ∑ p ∈ Mq h q, (4 * (i0 : ℤ) * w0 - yy * nn) := by
  unfold psi
  simp only [sum_add_distrib]
  congr 1
  · simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [← mul_sum, ← mul_sum, sum_sub_distrib, ← mul_sum, sum_ind_win i0 i0_le q]
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    ring
  · calc _ = ∑ s : Fin yy, ∑ p ∈ Mq h q, ∑ t : Fin nn, (4 * (if q ∈ win i0 s then (1 : ℤ) else 0) *
            (if p ∈ win w0 t then 1 else 0) - 1) := sum_congr rfl fun s _ => sum_comm
      _ = ∑ p ∈ Mq h q, ∑ s : Fin yy, ∑ t : Fin nn, (4 * (if q ∈ win i0 s then (1 : ℤ) else 0) *
            (if p ∈ win w0 t then 1 else 0) - 1) := sum_comm
      _ = _ := by
        refine sum_congr rfl fun p _ => ?_
        simp only [sum_sub_distrib, ← mul_sum, sum_ind_win w0 w0_le p, sum_const, card_univ,
          Fintype.card_fin, nsmul_eq_mul, mul_one]
        try (rw [← sum_mul, ← mul_sum, sum_ind_win i0 i0_le q])
        try ring

theorem psi_avg_nonneg (h : Helpers) :
    0 ≤ ∑ s : Fin yy, ∑ t : Fin nn, ∑ q, psi h (win i0 s) (win w0 t) q := by
  have e : ∑ s : Fin yy, ∑ t : Fin nn, ∑ q, psi h (win i0 s) (win w0 t) q =
      ∑ q, ∑ s : Fin yy, ∑ t : Fin nn, psi h (win i0 s) (win w0 t) q :=
    calc ∑ s : Fin yy, ∑ t : Fin nn, ∑ q : Fin yy, psi h (win i0 s) (win w0 t) q
        = ∑ s : Fin yy, ∑ q : Fin yy, ∑ t : Fin nn, psi h (win i0 s) (win w0 t) q :=
          sum_congr rfl fun s _ => sum_comm
      _ = ∑ q : Fin yy, ∑ s : Fin yy, ∑ t : Fin nn, psi h (win i0 s) (win w0 t) q := sum_comm
  rw [e]
  refine sum_nonneg fun q _ => ?_
  rw [psi_avg_row]
  have h1 : (0 : ℤ) ≤ nn * (2 * i0 - yy) := by
    rw [nn_num, yy_num]; norm_num [i0]
  have h2 : (0 : ℤ) ≤ 4 * (i0 : ℤ) * w0 - yy * nn := by
    rw [nn_num, yy_num]; norm_num [i0, w0]
  have h3 : (0 : ℤ) ≤ ((h.hR q % 4 : ℕ) : ℤ) := Nat.cast_nonneg _
  exact add_nonneg (mul_nonneg h3 h1) (sum_nonneg fun p _ => h2)

theorem psi_avg (h : Helpers) :
    ∃ s : Fin yy, ∃ t : Fin nn, 0 ≤ ∑ q, psi h (win i0 s) (win w0 t) q := by
  by_contra hcon
  push_neg at hcon
  have hlt : ∑ s : Fin yy, ∑ t : Fin nn, ∑ q, psi h (win i0 s) (win w0 t) q <
      ∑ s : Fin yy, ∑ t : Fin nn, (0 : ℤ) := by
    apply sum_lt_sum_of_nonempty univ_nonempty
    intro s _
    apply sum_lt_sum_of_nonempty univ_nonempty
    intro t _
    exact hcon s t
  simp only [sum_const_zero] at hlt
  linarith [psi_avg_nonneg h]

/-- §4.2 -/
theorem sec42 (F : HFacts) (h : Helpers) (hX : (Xset h).card < 10 ^ 4 * yy)
    (hV : (Vset h).card < 10 ^ 4 * yy) (hZ : (Z0set h).card < 5 * yy) :
    ∃ A I B, ValidGate A I B ∧ F.GrpG A I B (F.cfg h) h.total 0 := by
  obtain ⟨s, t, hst⟩ := psi_avg h
  set W := win w0 t with hW
  set A := Xset h ∪ Vset h ∪ {pstar} ∪ W with hA
  set I := win i0 s with hI
  set B := Z0set h with hB
  have hWA : W ⊆ A := subset_union_right
  have hXA : Xset h ⊆ A := fun p hp => by rw [hA]; simp [hp]
  have hVA : Vset h ⊆ A := fun p hp => by rw [hA]; simp [hp]
  have hcardA : A.card ≤ (Xset h).card + (Vset h).card + 1 + w0 := by
    have h1 : A.card ≤ (Xset h ∪ Vset h ∪ {pstar}).card + W.card := by
      rw [hA]; exact card_union_le _ _
    have h2 := card_union_le (Xset h ∪ Vset h) {pstar}
    have h3 := card_union_le (Xset h) (Vset h)
    rw [card_singleton] at h2
    have h4 : W.card = w0 := card_win w0 w0_le t
    omega
  have hcardI : I.card = i0 := card_win i0 i0_le s
  have hvalid : ValidGate A I B := by
    have hy := yy_num
    have hn := nn_num
    have hr := rr_val
    have hi0 : i0 = 63900000000000000000 := by norm_num [i0]
    have hw0 : w0 = 49900000000000000000000000000 := by norm_num [w0]
    have hc' : cc' = 63999999999999999979 := by unfold cc' bb cc mm; rw [yy_num]; norm_num
    have hm : mm = 20 := rfl
    refine ⟨by rw [hA]; simp, ?_, Or.inr ⟨?_, Or.inl ?_⟩⟩
    · rw [hcardI]; omega
    · omega
    · rw [hcardI]; omega
  refine ⟨A, I, B, hvalid, ?_⟩
  have gP := Grp.sum univ (F.itemP h) (mP h) _ fun p _ => F.itemP_grp h hvalid p
  have gZ := Grp.sum univ (F.itemZ h) (mZ h) _ fun v _ => F.itemZ_grp h hvalid v
  have gR := Grp.sum univ (F.itemR h) (mR h) _ fun q _ => F.itemR42_grp h hvalid q
  refine (((gP.add gZ).add gR).congr (F.cfg_split h).symm (total_split h).symm rfl).mono_v ?_
  have bP := P_bound h A ∅ (empty_subset _)
  rw [sdiff_empty, sdiff_empty, sdiff_eq_empty_iff_subset.mpr hXA,
    sdiff_eq_empty_iff_subset.mpr hVA, card_empty] at bP
  have bZ := Z_bound h B Subset.rfl
  have bR : ∑ q, psi h I W q ≤ ∑ q, rowV42 h A I q := sum_le_sum fun q _ => psi_le h A W I hWA q
  simp only [Nat.cast_zero, sub_zero] at bP
  have hBZ : (B.card : ℤ) = (Z0set h).card := by rw [hB]
  have : (0 : ℤ) ≤ (Xset h ∩ A).card := Nat.cast_nonneg _
  have : (0 : ℤ) ≤ (Vset h ∩ A).card := Nat.cast_nonneg _
  have : (0 : ℤ) ≤ (B.card : ℤ) := Nat.cast_nonneg _
  linarith

end Sec4
