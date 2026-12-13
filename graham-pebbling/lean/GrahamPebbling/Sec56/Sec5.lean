module

public import Mathlib
public import GrahamPebbling.Sec56.Build

@[expose] public section

/-!
# 第 5 节：普通位置或有标记位置很多（max(X, V) ≥ 10⁴ y），用第一类门。
-/

open Finset

namespace Pebbling.Sec56
namespace Data

set_option linter.unusedSectionVars false

variable {α β : Type*} [DecidableEq α] [DecidableEq β] (D : Data α β)

theorem sec5 (hXV : 10 ^ 4 * y ≤ D.Xs.card ∨ 10 ^ 4 * y ≤ D.Vs.card) :
    ∃ A I Don DR, D.Good A I Don DR := by
  obtain ⟨I, hIJ, hIc, h6⟩ := D.row_lemma
  have hIR : I ⊆ D.R := hIJ.trans D.J_sub
  set Extra := D.W0 I with hExtra
  have hExU : Extra ⊆ D.Us := D.W0_sub_Us I
  have hWb : (D.Wb Extra).card ≤ D.w0 I + 1 := D.card_Wb_le Extra
  have hWbU : (D.Wb Extra).card ≤ D.Us.card := card_le_card (Wb_sub_Us hExU)
  have hXVU := D.card_XVU
  have hXVUq := D.card_XVU_q
  set q0 : ℕ := D.Xs.card + D.Vs.card + (D.Wb Extra).card + I.card + t - n with hq0
  have hq0le : q0 ≤ I.card + t := by omega
  set M := max 0 ((I.card : ℚ) - D.Us.card + D.w0 I) with hMdef
  have hM0 : (0 : ℚ) ≤ M := le_max_left _ _
  have hMr : (I.card : ℚ) - D.Us.card + D.w0 I ≤ M := le_max_right _ _
  have hwU : (D.w0 I : ℚ) ≤ D.Us.card := by exact_mod_cast D.w0_le_U I
  have hwT : (D.w0 I : ℚ) ≤ D.T I := by exact_mod_cast D.w0_le_T I
  have hMi : M ≤ I.card := max_le (Nat.cast_nonneg _) (by linarith)
  have hWbq : ((D.Wb Extra).card : ℚ) ≤ D.w0 I + 1 := by exact_mod_cast hWb
  have hq0M : (q0 : ℚ) ≤ 10 + 1 + M := by
    rcases Nat.le_total (D.Xs.card + D.Vs.card + (D.Wb Extra).card + I.card + t) n with h | h
    · have : q0 = 0 := Nat.sub_eq_zero_of_le h
      rw [this]; push_cast; linarith
    · have : (q0 : ℚ) = D.Xs.card + D.Vs.card + (D.Wb Extra).card + I.card + t - n := by
        rw [hq0, Nat.cast_sub h]; push_cast; ring
      rw [this, n_q, t_q]; linarith
  have hIcq : (I.card : ℚ) ≤ 36 * 10 ^ 18 := by rw [← c_q]; exact_mod_cast hIc
  have hq0q : (q0 : ℚ) ≤ 36 * 10 ^ 18 + 10 := by
    have : (q0 : ℚ) ≤ I.card + t := by exact_mod_cast hq0le
    rw [t_q] at this; linarith
  have hH2q : (D.H2.card : ℚ) ≤ 10 ^ 20 := by
    have := D.card_H2_J_q
    have : (0 : ℚ) ≤ D.J.card := Nat.cast_nonneg _
    linarith
  have hE := h6
  unfold lhs6 at hE
  rw [← hMdef] at hE
  have hT0 : (0 : ℚ) ≤ D.T I := Nat.cast_nonneg _
  rcases hXV with hX | hV
  · -- 普通位置很多：去掉 max(h, q0) 个普通位置，其中 h 个捐给双石行
    have hXq : (10 ^ 24 : ℚ) ≤ D.Xs.card := by
      have : ((10 ^ 4 * y : ℕ) : ℚ) ≤ D.Xs.card := by exact_mod_cast hX
      rw [show ((10 ^ 4 * y : ℕ) : ℚ) = 10 ^ 24 by norm_num [y]] at this; exact this
    set cand := D.Xs.erase D.pstar with hcand
    have hcandq : (10 ^ 24 : ℚ) - 1 ≤ cand.card := by
      have h1 : D.Xs.card - 1 ≤ cand.card := pred_card_le_card_erase
      have h2 : D.Xs.card ≤ cand.card + 1 := by omega
      have : (D.Xs.card : ℚ) ≤ cand.card + 1 := by exact_mod_cast h2
      linarith
    set rem := max D.H2.card q0 with hrem
    have hremq : (rem : ℚ) ≤ 10 ^ 20 := by
      rw [hrem, Nat.cast_max]; exact max_le hH2q (by linarith)
    have hremh : (rem : ℚ) ≤ D.H2.card + q0 := by
      rw [hrem, Nat.cast_max]
      exact max_le (le_add_of_nonneg_right (Nat.cast_nonneg _)) (le_add_of_nonneg_left (Nat.cast_nonneg _))
    have hrem_le : rem ≤ cand.card := by
      have : (rem : ℚ) ≤ cand.card := by linarith
      exact_mod_cast this
    obtain ⟨Rem, hRemc, hRemcard, hRemavg⟩ :=
      exists_sub_avg_le cand (fun p => (D.colcnt I p : ℚ)) hrem_le
    have hRemX : Rem ⊆ D.Xs := hRemc.trans (erase_subset _ _)
    have hRemXV : Rem ⊆ D.Xs ∪ D.Vs := hRemX.trans subset_union_left
    have hpsR : D.pstar ∉ Rem := fun h => notMem_erase D.pstar D.Xs (hRemc h)
    have hH2rem : D.H2.card ≤ Rem.card := hRemcard ▸ le_max_left _ _
    obtain ⟨Don, hDonR, hDoncard⟩ := exists_subset_card_eq hH2rem
    have hcardA := card_buildA (Rem := Rem) hExU hRemXV
    have hq0rem : q0 ≤ Rem.card := hRemcard ▸ le_max_right _ _
    refine ⟨D.buildA Extra Rem, I, Don, D.H2, ?_⟩
    apply D.good_of_build hIR hExU hRemXV hpsR
    · intro p hp; exact mem_inter.2 ⟨hDonR hp, hRemX (hDonR hp)⟩
    · intro q hq; exact mem_sdiff.2 ⟨hq, fun hqI => disjoint_left.1 D.H2_J hq (hIJ hqI)⟩
    · exact hDoncard.symm
    · apply le_r1
      have h1 : (D.buildA Extra Rem).card + I.card + t ≤ n := by omega
      have h1q : ((D.buildA Extra Rem).card : ℚ) + I.card + t ≤ n := by exact_mod_cast h1
      rw [n_q, t_q] at h1q
      push_cast; linarith
    · right; apply ym_le
      have : ((D.buildA Extra Rem).card : ℚ) + Rem.card = D.Xs.card + D.Vs.card + (D.Wb Extra).card := by
        exact_mod_cast hcardA
      rw [hRemcard] at this
      have : (0 : ℚ) ≤ D.Vs.card := Nat.cast_nonneg _
      have : (0 : ℚ) ≤ (D.Wb Extra).card := Nat.cast_nonneg _
      linarith
    · left; exact ⟨hIc, by omega⟩
    · -- (5)
      have hRX : (Rem ∩ D.Xs).card = rem := by rw [inter_eq_left.2 hRemX, hRemcard]
      have hRV : (Rem ∩ D.Vs).card = 0 := by
        rw [card_eq_zero]
        exact disjoint_iff_inter_eq_empty.1 (disjoint_of_subset_left hRemX D.XV_disj)
      have hIH : (I ∩ D.H2).card = 0 := by
        rw [card_eq_zero]
        exact disjoint_iff_inter_eq_empty.1 (disjoint_of_subset_left hIJ D.H2_J.symm)
      have hkap := D.T_le_kap (I := I) (Extra := Extra) (Rem := Rem) subset_rfl
      have hkapq : (D.T I : ℚ) ≤ D.kap (D.buildA Extra Rem) I + ∑ p ∈ Rem, (D.colcnt I p : ℚ) := by
        exact_mod_cast hkap
      have hcandsum : ∑ p ∈ cand, (D.colcnt I p : ℚ) ≤ D.T I := by
        exact_mod_cast D.sum_colcnt_le I cand
      have hR0 : (0 : ℚ) ≤ ∑ p ∈ Rem, (D.colcnt I p : ℚ) := sum_nonneg (fun _ _ => Nat.cast_nonneg _)
      have hC0 : (0 : ℚ) ≤ ∑ p ∈ cand, (D.colcnt I p : ℚ) := sum_nonneg (fun _ _ => Nat.cast_nonneg _)
      have hp1 := mul_le_mul_of_nonneg_right hcandq hR0
      have hp2 : (rem : ℚ) * ∑ p ∈ cand, (D.colcnt I p : ℚ) ≤ 10 ^ 20 * D.T I :=
        mul_le_mul hremq hcandsum hC0 (by norm_num)
      have hsmall : 4 * ∑ p ∈ Rem, (D.colcnt I p : ℚ) ≤ 1 / 1000 * D.T I := by linarith
      rw [hRX, hRV, hIH, hDoncard, m_q]
      push_cast
      have : (0 : ℚ) ≤ D.Vs.card := Nat.cast_nonneg _
      linarith
  · -- 有标记位置很多：去掉 q0 个有标记位置
    have hVq : (10 ^ 24 : ℚ) ≤ D.Vs.card := by
      have : ((10 ^ 4 * y : ℕ) : ℚ) ≤ D.Vs.card := by exact_mod_cast hV
      rw [show ((10 ^ 4 * y : ℕ) : ℚ) = 10 ^ 24 by norm_num [y]] at this; exact this
    set cand := D.Vs.erase D.pstar with hcand
    have hcandq : (10 ^ 24 : ℚ) - 1 ≤ cand.card := by
      have h1 : D.Vs.card - 1 ≤ cand.card := pred_card_le_card_erase
      have h2 : D.Vs.card ≤ cand.card + 1 := by omega
      have : (D.Vs.card : ℚ) ≤ cand.card + 1 := by exact_mod_cast h2
      linarith
    have hrem_le : q0 ≤ cand.card := by
      have : (q0 : ℚ) ≤ cand.card := by linarith
      exact_mod_cast this
    obtain ⟨Rem, hRemc, hRemcard, hRemavg⟩ :=
      exists_sub_avg_le cand (fun p => (D.colcnt I p : ℚ)) hrem_le
    have hRemV : Rem ⊆ D.Vs := hRemc.trans (erase_subset _ _)
    have hRemXV : Rem ⊆ D.Xs ∪ D.Vs := hRemV.trans subset_union_right
    have hpsR : D.pstar ∉ Rem := fun h => notMem_erase D.pstar D.Vs (hRemc h)
    have hcardA := card_buildA (Rem := Rem) hExU hRemXV
    refine ⟨D.buildA Extra Rem, I, ∅, ∅, ?_⟩
    apply D.good_of_build hIR hExU hRemXV hpsR
    · exact empty_subset _
    · exact empty_subset _
    · rfl
    · apply le_r1
      have h1 : (D.buildA Extra Rem).card + I.card + t ≤ n := by omega
      have h1q : ((D.buildA Extra Rem).card : ℚ) + I.card + t ≤ n := by exact_mod_cast h1
      rw [n_q, t_q] at h1q
      push_cast; linarith
    · right; apply ym_le
      have : ((D.buildA Extra Rem).card : ℚ) + Rem.card = D.Xs.card + D.Vs.card + (D.Wb Extra).card := by
        exact_mod_cast hcardA
      rw [hRemcard] at this
      have : (0 : ℚ) ≤ D.Xs.card := Nat.cast_nonneg _
      have : (0 : ℚ) ≤ (D.Wb Extra).card := Nat.cast_nonneg _
      linarith
    · left; exact ⟨hIc, by omega⟩
    · -- (5)
      have hRX : (Rem ∩ D.Xs).card = 0 := by
        rw [card_eq_zero]
        exact disjoint_iff_inter_eq_empty.1 (disjoint_of_subset_left hRemV D.XV_disj.symm)
      have hRV : (Rem ∩ D.Vs).card = q0 := by rw [inter_eq_left.2 hRemV, hRemcard]
      have hIH : (I ∩ D.H2).card = 0 := by
        rw [card_eq_zero]
        exact disjoint_iff_inter_eq_empty.1 (disjoint_of_subset_left hIJ D.H2_J.symm)
      have hkap := D.T_le_kap (I := I) (Extra := Extra) (Rem := Rem) subset_rfl
      have hkapq : (D.T I : ℚ) ≤ D.kap (D.buildA Extra Rem) I + ∑ p ∈ Rem, (D.colcnt I p : ℚ) := by
        exact_mod_cast hkap
      have hcandsum : ∑ p ∈ cand, (D.colcnt I p : ℚ) ≤ D.T I := by
        exact_mod_cast D.sum_colcnt_le I cand
      have hR0 : (0 : ℚ) ≤ ∑ p ∈ Rem, (D.colcnt I p : ℚ) := sum_nonneg (fun _ _ => Nat.cast_nonneg _)
      have hC0 : (0 : ℚ) ≤ ∑ p ∈ cand, (D.colcnt I p : ℚ) := sum_nonneg (fun _ _ => Nat.cast_nonneg _)
      have hq0y : (q0 : ℚ) ≤ 10 ^ 20 := by linarith
      have hp1 := mul_le_mul_of_nonneg_right hcandq hR0
      have hp2 : (q0 : ℚ) * ∑ p ∈ cand, (D.colcnt I p : ℚ) ≤ 10 ^ 20 * D.T I :=
        mul_le_mul hq0y hcandsum hC0 (by norm_num)
      have hsmall : 4 * ∑ p ∈ Rem, (D.colcnt I p : ℚ) ≤ 1 / 1000 * D.T I := by linarith
      rw [hRX, hRV, hIH, m_q]
      push_cast
      linarith

end Data
end Pebbling.Sec56
