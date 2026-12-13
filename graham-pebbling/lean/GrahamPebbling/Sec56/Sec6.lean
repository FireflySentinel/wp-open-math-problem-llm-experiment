module

public import Mathlib
public import GrahamPebbling.Sec56.Build
public import GrahamPebbling.Sec56.Sec5

@[expose] public section

/-!
# 第 6 节：普通位置和有标记位置都少（X, V < 10⁴ y），且 Z₀ ≥ 5y，用第二类门。
-/

open Finset

namespace Pebbling.Sec56
namespace Data

set_option linter.unusedSectionVars false

variable {α β : Type*} [DecidableEq α] [DecidableEq β] (D : Data α β)

/-- 不去掉任何非空列、不捐、|I| ≤ c' 的第二类门。 -/
lemma good_simple {I : Finset β} {Extra : Finset α} (hI : I ⊆ D.R) (hEx : Extra ⊆ D.Us)
    (hZ : 5 * y ≤ D.Z0) (hi : (I.card : ℚ) ≤ 64 * 10 ^ 18 - 21)
    (ha : (D.Xs.card : ℚ) + D.Vs.card + (D.Wb Extra).card ≤ 5 * 10 ^ 28 - 11)
    (h5 : (D.H2.card : ℚ) + D.E ≤ 18 + 2 * D.Vs.card + 4 * (I ∩ D.H2).card
      + 4 * D.kap (D.buildA Extra ∅) I - 3 * I.card - (D.Wb Extra).card) :
    D.Good (D.buildA Extra ∅) I ∅ ∅ := by
  have hcardA := card_buildA (Rem := ∅) hEx (empty_subset _)
  rw [card_empty, add_zero] at hcardA
  have haq : ((D.buildA Extra ∅).card : ℚ) = D.Xs.card + D.Vs.card + (D.Wb Extra).card := by
    exact_mod_cast hcardA
  apply D.good_of_build hI hEx (empty_subset _) (notMem_empty _) (empty_subset _) (empty_subset _) rfl
  · apply le_r1; push_cast; linarith
  · left; exact hZ
  · right; exact ⟨le_half (by linarith), Or.inl (le_c' hi)⟩
  · simp only [empty_inter, card_empty, Nat.cast_zero, m_q]
    linarith

theorem sec6 (hX : D.Xs.card < 10 ^ 4 * y) (hV : D.Vs.card < 10 ^ 4 * y) (hZ : 5 * y ≤ D.Z0) :
    ∃ A I Don DR, D.Good A I Don DR := by
  have hXq : (D.Xs.card : ℚ) < 10 ^ 24 := by
    have : (D.Xs.card : ℚ) < ((10 ^ 4 * y : ℕ) : ℚ) := by exact_mod_cast hX
    rwa [show ((10 ^ 4 * y : ℕ) : ℚ) = 10 ^ 24 by norm_num [y]] at this
  have hVq : (D.Vs.card : ℚ) < 10 ^ 24 := by
    have : (D.Vs.card : ℚ) < ((10 ^ 4 * y : ℕ) : ℚ) := by exact_mod_cast hV
    rwa [show ((10 ^ 4 * y : ℕ) : ℚ) = 10 ^ 24 by norm_num [y]] at this
  have hX0 : (0 : ℚ) ≤ D.Xs.card := Nat.cast_nonneg _
  have hV0 : (0 : ℚ) ≤ D.Vs.card := Nat.cast_nonneg _
  have hHJ := D.card_H2_J_q
  have hH0 : (0 : ℚ) ≤ D.H2.card := Nat.cast_nonneg _
  have hl0 : (0 : ℚ) ≤ D.J.card := Nat.cast_nonneg _
  have hE := D.E_q
  have hK2 : 2 * (D.J.card : ℚ) ≤ D.Mk.card := by
    have hK : (D.Mk.card : ℚ) = ∑ q ∈ D.J, (D.kq q : ℚ) := by exact_mod_cast D.Mk_card_eq_sum
    have := sum_le_sum (s := D.J) (fun q hq => (show (2 : ℚ) ≤ D.kq q by exact_mod_cast D.kq_two hq))
    rw [sum_const, nsmul_eq_mul] at this
    linarith
  have hRc : D.R.card = y := D.card_R
  -- Σ_{q∈R} k_q = K
  have hsumR : ∑ q ∈ D.R, (D.kq q : ℚ) = D.Mk.card := by
    have : ∑ q ∈ D.R, D.kq q = D.Mk.card := by
      unfold kq; rw [sum_fiber_fst, filter_true_of_mem]
      intro x hx; exact D.J_sub (D.Mk_fst_mem hx)
    exact_mod_cast this
  by_cases hKbig : (10 ^ 28 : ℚ) ≤ D.Mk.card
  · ---------------- 6.1：K ≥ 0.1n ----------------
    have hiR : 639 * 10 ^ 17 ≤ D.R.card := by rw [hRc]; norm_num [y]
    have hiq : ((639 * 10 ^ 17 : ℕ) : ℚ) = 639 * 10 ^ 17 := by norm_num
    by_cases hKmid : (D.Mk.card : ℚ) ≤ 145 * 10 ^ 27
    · -- 先取标记最多的 0.639y 行，再取列
      obtain ⟨I, hIR, hIcard, havg⟩ := exists_sub_avg_ge D.R (fun q => (D.kq q : ℚ)) hiR
      have hT : (D.T I : ℚ) = ∑ q ∈ I, (D.kq q : ℚ) := by exact_mod_cast D.T_eq_sum I
      rw [hsumR, ← hT, hRc, y_q, hiq] at havg
      have hTK : 639 / 1000 * (D.Mk.card : ℚ) ≤ D.T I := by linarith
      set Cset := (D.marksIn I).image Prod.snd with hCset
      -- 选出列集 Sel
      obtain ⟨Sel, hSelC, hSel⟩ : ∃ Sel ⊆ Cset, Sel.card ≤ 499 * 10 ^ 26 ∧
          (Sel = Cset ∨ Sel.card = 499 * 10 ^ 26) := by
        by_cases hC : Cset.card ≤ 499 * 10 ^ 26
        · exact ⟨Cset, subset_rfl, hC, Or.inl rfl⟩
        · obtain ⟨Sel, h1, h2⟩ := exists_subset_card_eq (s := Cset) (n := 499 * 10 ^ 26) (by omega)
          exact ⟨Sel, h1, h2.le, Or.inr h2⟩
      have hSelP : Sel ⊆ D.P := by
        intro p hp
        obtain ⟨x, hx, rfl⟩ := mem_image.1 (hSelC hp)
        exact D.Mk_snd_mem (mem_filter.1 hx).1
      set Extra := Sel.filter (fun p => p ∈ D.Us) with hExtra
      have hExU : Extra ⊆ D.Us := fun p hp => (mem_filter.1 hp).2
      have hSelA : Sel ⊆ D.buildA Extra ∅ := fun p hp =>
        mem_buildA (hSelP hp) (notMem_empty _) (fun hU => mem_filter.2 ⟨hp, hU⟩)
      set kS := (D.Mk.filter (fun x => x.1 ∈ I ∧ x.2 ∈ Sel)).card with hkS
      have hkap : kS ≤ D.kap (D.buildA Extra ∅) I := D.kap_mono hSelA subset_rfl
      have hSelk : Sel.card ≤ kS := by
        calc Sel.card ≤ ((D.Mk.filter (fun x => x.1 ∈ I ∧ x.2 ∈ Sel)).image Prod.snd).card := by
              apply card_le_card
              intro p hp
              obtain ⟨x, hx, hxp⟩ := mem_image.1 (hSelC hp)
              obtain ⟨hxM, hxI⟩ := mem_filter.1 hx
              exact mem_image.2 ⟨x, mem_filter.2 ⟨hxM, hxI, hxp ▸ hp⟩, hxp⟩
          _ ≤ kS := card_image_le
      have hWb : ((D.Wb Extra).card : ℚ) ≤ Sel.card + 1 := by
        have h1 := D.card_Wb_le Extra
        have h2 : Extra.card ≤ Sel.card := card_filter_le _ _
        exact_mod_cast (show (D.Wb Extra).card ≤ Sel.card + 1 by omega)
      have hSelq : (Sel.card : ℚ) ≤ 499 * 10 ^ 26 := by exact_mod_cast hSel.1
      have hkSq : (Sel.card : ℚ) ≤ kS := by exact_mod_cast hSelk
      have hkapq : (kS : ℚ) ≤ D.kap (D.buildA Extra ∅) I := by exact_mod_cast hkap
      have hkSbound : 639 / 1000 * (D.Mk.card : ℚ) ≤ kS ∨ (499 * 10 ^ 26 : ℚ) ≤ kS := by
        rcases hSel.2 with h | h
        · left
          have : D.T I ≤ kS := by
            apply card_le_card
            intro x hx
            obtain ⟨hxM, hxI⟩ := mem_filter.1 hx
            refine mem_filter.2 ⟨hxM, hxI, ?_⟩
            rw [h]; exact mem_image.2 ⟨x, hx, rfl⟩
          have : (D.T I : ℚ) ≤ kS := by exact_mod_cast this
          linarith
        · right
          have : 499 * 10 ^ 26 ≤ kS := h ▸ hSelk
          exact_mod_cast this
      have hIq : (I.card : ℚ) = 639 * 10 ^ 17 := by rw [hIcard]; norm_num
      refine ⟨_, I, ∅, ∅, D.good_simple hIR hExU hZ (by rw [hIq]; norm_num) (by linarith) ?_⟩
      have : (0 : ℚ) ≤ (I ∩ D.H2).card := Nat.cast_nonneg _
      rw [hE, hIq]
      rcases hkSbound with h | h <;> linarith
    · -- K > 1.45n：先取标记最多的 0.499n 列，再取行
      push_neg at hKmid
      have hselP : 499 * 10 ^ 26 ≤ D.P.card := by rw [D.card_P]; norm_num [n, y]
      set cc : α → ℕ := fun p => (D.Mk.filter (fun x => x.2 = p)).card with hcc
      have hsumP : ∑ p ∈ D.P, (cc p : ℚ) = D.Mk.card := by
        have : ∑ p ∈ D.P, cc p = D.Mk.card := by
          simp only [hcc]; rw [sum_fiber_snd, filter_true_of_mem]
          intro x hx; exact D.Mk_snd_mem hx
        exact_mod_cast this
      obtain ⟨Sel, hSelP, hSelc, htop⟩ := exists_top D.P (fun p => (cc p : ℚ)) hselP
      have havgS := top_avg (fun p => (cc p : ℚ)) hSelP htop
      rw [hsumP, hSelc, D.card_P, n_q] at havgS
      push_cast at havgS
      have hPq : (D.P.card : ℚ) = 10 ^ 29 := by rw [D.card_P, n_q]
      -- Σ_Sel cc ≥ 0.949 n
      have hsplit : ∑ p ∈ Sel, (cc p : ℚ) + ∑ p ∈ D.P \ Sel, (cc p : ℚ) = D.Mk.card := by
        rw [← hsumP, add_comm, sum_sdiff hSelP]
      have hcardPS : ((D.P \ Sel).card : ℚ) = 10 ^ 29 - 499 * 10 ^ 26 := by
        rw [card_sdiff_of_subset hSelP, Nat.cast_sub (card_le_card hSelP), hSelc, hPq]; norm_num
      have h949 : (949 * 10 ^ 26 : ℚ) ≤ ∑ p ∈ Sel, (cc p : ℚ) := by
        by_cases hb : ∃ b ∈ D.P \ Sel, 2 ≤ cc b
        · obtain ⟨b0, hb0, h2⟩ := hb
          have : ∑ p ∈ Sel, (2 : ℚ) ≤ ∑ p ∈ Sel, (cc p : ℚ) := by
            apply sum_le_sum; intro p hp
            have := htop p hp b0 hb0
            have h2' : (2 : ℚ) ≤ cc b0 := by exact_mod_cast h2
            linarith
          rw [sum_const, nsmul_eq_mul, hSelc] at this
          push_cast at this; linarith
        · push_neg at hb
          have : ∑ p ∈ D.P \ Sel, (cc p : ℚ) ≤ ∑ p ∈ D.P \ Sel, (1 : ℚ) := by
            apply sum_le_sum; intro p hp
            have := hb p hp
            exact_mod_cast (by omega : cc p ≤ 1)
          rw [sum_const, nsmul_eq_mul, hcardPS] at this
          linarith
      -- 行
      set rc : β → ℕ := fun q => ((D.Mk.filter (fun x => x.2 ∈ Sel)).filter (fun x => x.1 = q)).card with hrc
      have hsumrc : ∑ q ∈ D.R, (rc q : ℚ) = ∑ p ∈ Sel, (cc p : ℚ) := by
        have h1 : ∑ q ∈ D.R, rc q = (D.Mk.filter (fun x => x.2 ∈ Sel)).card := by
          simp only [hrc]; rw [sum_fiber_fst, filter_true_of_mem]
          intro x hx; exact D.J_sub (D.Mk_fst_mem (mem_filter.1 hx).1)
        have h2 : ∑ p ∈ Sel, cc p = (D.Mk.filter (fun x => x.2 ∈ Sel)).card := by
          simp only [hcc]; rw [sum_fiber_snd]
        have : ∑ q ∈ D.R, rc q = ∑ p ∈ Sel, cc p := by rw [h1, h2]
        exact_mod_cast this
      obtain ⟨I, hIR, hIcard, havg⟩ := exists_sub_avg_ge D.R (fun q => (rc q : ℚ)) hiR
      rw [hsumrc, hRc, y_q, hiq] at havg
      set kS := (D.Mk.filter (fun x => x.1 ∈ I ∧ x.2 ∈ Sel)).card with hkS
      have hkSeq : ∑ q ∈ I, (rc q : ℚ) = kS := by
        have : ∑ q ∈ I, rc q = kS := by
          simp only [hrc, hkS]; rw [sum_fiber_fst, filter_filter]
          congr 1; apply filter_congr; intro x _; exact And.comm
        exact_mod_cast this
      rw [hkSeq] at havg
      set Extra := Sel.filter (fun p => p ∈ D.Us) with hExtra
      have hExU : Extra ⊆ D.Us := fun p hp => (mem_filter.1 hp).2
      have hSelA : Sel ⊆ D.buildA Extra ∅ := fun p hp =>
        mem_buildA (hSelP hp) (notMem_empty _) (fun hU => mem_filter.2 ⟨hp, hU⟩)
      have hkap : kS ≤ D.kap (D.buildA Extra ∅) I := D.kap_mono hSelA subset_rfl
      have hkapq : (kS : ℚ) ≤ D.kap (D.buildA Extra ∅) I := by exact_mod_cast hkap
      have hWb : ((D.Wb Extra).card : ℚ) ≤ 499 * 10 ^ 26 + 1 := by
        have h1 := D.card_Wb_le Extra
        have h2 : Extra.card ≤ Sel.card := card_filter_le _ _
        have : (D.Wb Extra).card ≤ 499 * 10 ^ 26 + 1 := by omega
        exact_mod_cast this
      have hIq : (I.card : ℚ) = 639 * 10 ^ 17 := by rw [hIcard]; norm_num
      refine ⟨_, I, ∅, ∅, D.good_simple hIR hExU hZ (by rw [hIq]; norm_num) (by linarith) ?_⟩
      have : (0 : ℚ) ≤ (I ∩ D.H2).card := Nat.cast_nonneg _
      have : (0 : ℚ) ≤ (D.Wb Extra).card := Nat.cast_nonneg _
      rw [hE, hIq]
      by_cases hK19 : (D.Mk.card : ℚ) ≤ 190 * 10 ^ 27
      · linarith
      · push_neg at hK19; linarith
  · ---------------- 6.2：K < 0.1n ----------------
    push_neg at hKbig
    have hTJ : ∀ I : Finset β, (D.T I : ℚ) ≤ D.Mk.card := fun I => by
      exact_mod_cast (card_filter_le _ _ : D.T I ≤ D.Mk.card)
    have hc'pos : (0 : ℚ) < 64 * 10 ^ 18 - 21 := by norm_num
    by_cases hlc : (64 * 10 ^ 18 - 21 : ℚ) ≤ D.J.card
    · -- l ≥ c'：取 k_q 最大的 c' 行
      have hc'J : c' ≤ D.J.card := by
        have : ((c' : ℕ) : ℚ) ≤ D.J.card := by
          rw [show ((c' : ℕ) : ℚ) = 64 * 10 ^ 18 - 21 by norm_num [c', b, c, y, m]]; exact hlc
        exact_mod_cast this
      obtain ⟨I, hIJ, hIcard, havg⟩ := exists_sub_avg_ge D.J (fun q => (D.kq q : ℚ)) hc'J
      have hT : (D.T I : ℚ) = ∑ q ∈ I, (D.kq q : ℚ) := by exact_mod_cast D.T_eq_sum I
      have hK : (D.Mk.card : ℚ) = ∑ q ∈ D.J, (D.kq q : ℚ) := by exact_mod_cast D.Mk_card_eq_sum
      rw [← hK, ← hT] at havg
      have hc'q : ((c' : ℕ) : ℚ) = 64 * 10 ^ 18 - 21 := by norm_num [c', b, c, y, m]
      rw [hc'q] at havg
      have hIq : (I.card : ℚ) = 64 * 10 ^ 18 - 21 := by rw [hIcard, hc'q]
      set Extra := D.W0 I with hExtra
      have hExU : Extra ⊆ D.Us := D.W0_sub_Us I
      have hkap := D.T_le_kap (I := I) (Extra := Extra) (Rem := ∅) subset_rfl
      rw [sum_empty, add_zero] at hkap
      have hkapq : (D.T I : ℚ) ≤ D.kap (D.buildA Extra ∅) I := by exact_mod_cast hkap
      have hWb : ((D.Wb Extra).card : ℚ) ≤ D.T I + 1 := by
        have h1 := D.card_Wb_le Extra
        have h2 := D.w0_le_T I
        have h3 : Extra.card = D.w0 I := rfl
        exact_mod_cast (show (D.Wb Extra).card ≤ D.T I + 1 by omega)
      have hIH : (I ∩ D.H2).card = 0 := by
        rw [card_eq_zero]
        exact disjoint_iff_inter_eq_empty.1 (disjoint_of_subset_left hIJ D.H2_J.symm)
      have hTK := hTJ I
      refine ⟨_, I, ∅, ∅, D.good_simple (hIJ.trans D.J_sub) hExU hZ (by rw [hIq]) (by linarith) ?_⟩
      rw [hIH, hE, hIq]
      push_cast
      -- 3(T − c') ≥ h + E
      set T := (D.T I : ℚ)
      set K := (D.Mk.card : ℚ)
      set l := (D.J.card : ℚ)
      set h := (D.H2.card : ℚ)
      set cp : ℚ := 64 * 10 ^ 18 - 21
      have hA : l * (T - cp) ≥ cp * (K - l) := by nlinarith
      have hB : 3 * (cp * (K - l)) ≥ l * (10 ^ 20 - l) + l * (K - l) := by
        have e1 : 0 ≤ (K - l - l) * (3 * cp - l) := mul_nonneg (by linarith) (by linarith)
        have e2 : 0 ≤ l * (3 * cp - 10 ^ 20) := mul_nonneg hl0 (by norm_num)
        nlinarith
      have hC : l * h ≤ l * (10 ^ 20 - l) := mul_le_mul_of_nonneg_left (by linarith) hl0
      have hD : l * (h + (K - l)) ≤ l * (3 * (T - cp)) := by nlinarith
      have hlpos : 0 < l := by linarith
      have := le_of_mul_le_mul_left hD hlpos
      linarith
    · push_neg at hlc
      have hlc' : D.J.card < c' := by
        have : (D.J.card : ℚ) < ((c' : ℕ) : ℚ) := by
          rw [show ((c' : ℕ) : ℚ) = 64 * 10 ^ 18 - 21 by norm_num [c', b, c, y, m]]; exact hlc
        exact_mod_cast this
      have hc'q : ((c' : ℕ) : ℚ) = 64 * 10 ^ 18 - 21 := by norm_num [c', b, c, y, m]
      set Extra := D.W0 D.J with hExtra
      have hExU : Extra ⊆ D.Us := D.W0_sub_Us D.J
      have hWbJ : ((D.Wb Extra).card : ℚ) ≤ D.Mk.card + 1 := by
        have h1 := D.card_Wb_le Extra
        have h2 := D.w0_le_T D.J
        rw [D.T_J] at h2
        have h3 : Extra.card = D.w0 D.J := rfl
        exact_mod_cast (show (D.Wb Extra).card ≤ D.Mk.card + 1 by omega)
      set i0 := min D.H2.card (c' - D.J.card) with hi0
      by_cases h8 : (D.H2.card : ℚ) ≤ 17 + 2 * D.Vs.card + 2 * D.E + i0
      · -- (8) 成立：取 J 与 i0 个双石行
        obtain ⟨H0, hH0, hH0c⟩ := exists_subset_card_eq (s := D.H2) (n := i0) (min_le_left _ _)
        have hdisj : Disjoint D.J H0 := disjoint_of_subset_right hH0 D.H2_J.symm
        have hIc : (D.J ∪ H0).card = D.J.card + i0 := by rw [card_union_of_disjoint hdisj, hH0c]
        have hIH : (D.J ∪ H0) ∩ D.H2 = H0 := by
          rw [union_inter_distrib_right, inter_eq_left.2 hH0,
            disjoint_iff_inter_eq_empty.1 D.H2_J.symm, empty_union]
        have hkap := D.T_le_kap (I := D.J) (Extra := Extra) (Rem := ∅) subset_rfl
        rw [sum_empty, add_zero, D.T_J] at hkap
        have hkap2 := D.kap_mono (A := D.buildA Extra ∅) (I := D.J) (I' := D.J ∪ H0) subset_rfl subset_union_left
        have hkapq : (D.Mk.card : ℚ) ≤ D.kap (D.buildA Extra ∅) (D.J ∪ H0) := by
          exact_mod_cast hkap.trans hkap2
        have hi0le : D.J.card + i0 ≤ c' := by omega
        have hIq : ((D.J ∪ H0).card : ℚ) = D.J.card + i0 := by rw [hIc]; push_cast; ring
        have hi0c : ((D.J.card + i0 : ℕ) : ℚ) ≤ 64 * 10 ^ 18 - 21 := by rw [← hc'q]; exact_mod_cast hi0le
        push_cast at hi0c
        refine ⟨_, D.J ∪ H0, ∅, ∅, D.good_simple (union_subset D.J_sub (hH0.trans D.H2_sub)) hExU hZ
          (by rw [hIq]; exact hi0c) (by linarith) ?_⟩
        rw [hIH, hH0c, hIq]
        rw [hE] at h8 ⊢
        linarith
      · -- (8) 不成立
        push_neg at h8
        have hi0lt : i0 < D.H2.card := by
          by_contra hc
          push_neg at hc
          have : (i0 : ℚ) = D.H2.card := by
            have : i0 = D.H2.card := le_antisymm (min_le_left _ _) hc
            rw [this]
          rw [this] at h8
          have : (0 : ℚ) ≤ D.E := by rw [hE]; linarith
          linarith
        have hi0eq : i0 = c' - D.J.card := by
          rcases min_choice D.H2.card (c' - D.J.card) with h | h
          · exfalso
            have : i0 = D.H2.card := by rw [hi0, h]
            omega
          · rw [hi0, h]
        have hi0q : (i0 : ℚ) = 64 * 10 ^ 18 - 21 - D.J.card := by
          rw [hi0eq, Nat.cast_sub hlc'.le, hc'q]
        have hVE : (D.Vs.card : ℚ) + D.E < 18 * 10 ^ 18 + 2 := by
          rw [hi0q] at h8; linarith
        -- 标记所在的列、可捐的普通位置
        set MC := D.Mk.image Prod.snd with hMC
        have hMCK : (MC.card : ℚ) ≤ D.Mk.card := by exact_mod_cast (card_image_le : MC.card ≤ D.Mk.card)
        set avail := (D.Xs \ MC).erase D.pstar with havail
        have havailX : avail ⊆ D.Xs := (erase_subset _ _).trans sdiff_subset
        set d := min D.H2.card avail.card with hd
        obtain ⟨Don, hDonA, hDonc⟩ := exists_subset_card_eq (s := avail) (n := d) (min_le_right _ _)
        obtain ⟨DR, hDRH, hDRc⟩ := exists_subset_card_eq (s := D.H2) (n := d) (min_le_left _ _)
        have hDonX : Don ⊆ D.Xs := hDonA.trans havailX
        have hDonXV : Don ⊆ D.Xs ∪ D.Vs := hDonX.trans subset_union_left
        have hpsDon : D.pstar ∉ Don := fun h => notMem_erase D.pstar _ (hDonA h)
        have hDonMC : ∀ p ∈ Don, p ∉ MC := fun p hp =>
          (mem_sdiff.1 (mem_of_mem_erase (hDonA hp))).2
        have hcol0 : ∑ p ∈ Don, D.colcnt D.J p = 0 := by
          apply sum_eq_zero; intro p hp
          unfold colcnt; rw [card_eq_zero, filter_eq_empty_iff]
          intro x hx hxp
          exact hDonMC p hp (mem_image.2 ⟨x, (mem_filter.1 hx).1, hxp⟩)
        have hkapJ := D.T_le_kap (I := D.J) (Extra := Extra) (Rem := Don) subset_rfl
        rw [hcol0, add_zero, D.T_J] at hkapJ
        have hcardA := card_buildA (Rem := Don) hExU hDonXV
        have hRX : (Don ∩ D.Xs).card = d := by rw [inter_eq_left.2 hDonX, hDonc]
        have hRV : (Don ∩ D.Vs).card = 0 := by
          rw [card_eq_zero]
          exact disjoint_iff_inter_eq_empty.1 (disjoint_of_subset_left hDonX D.XV_disj)
        have hDRJ : Disjoint DR D.J := disjoint_of_subset_left hDRH D.H2_J
        have haq : ((D.buildA Extra Don).card : ℚ) + d = D.Xs.card + D.Vs.card + (D.Wb Extra).card := by
          rw [← hDonc]; exact_mod_cast hcardA
        have hdq0 : (0 : ℚ) ≤ d := Nat.cast_nonneg _
        by_cases hdh : d = D.H2.card
        · -- 捐满：I = J
          refine ⟨D.buildA Extra Don, D.J, Don, DR, ?_⟩
          have hJH : (D.J ∩ D.H2).card = 0 := by
            rw [card_eq_zero]; exact disjoint_iff_inter_eq_empty.1 D.H2_J.symm
          have hkapq : (D.Mk.card : ℚ) ≤ D.kap (D.buildA Extra Don) D.J := by exact_mod_cast hkapJ
          apply D.good_of_build D.J_sub hExU hDonXV hpsDon
          · intro p hp; exact mem_inter.2 ⟨hp, hDonX hp⟩
          · intro q hq; exact mem_sdiff.2 ⟨hDRH hq, fun hqJ => disjoint_left.1 hDRJ hq hqJ⟩
          · rw [hDRc, hDonc]
          · apply le_r1; push_cast; linarith
          · left; exact hZ
          · right; refine ⟨le_half (by linarith), Or.inl hlc'.le⟩
          · rw [hRX, hRV, hJH, hDonc, hdh, hE, m_q]
            push_cast
            linarith
        · -- 没捐满：所有可捐的普通位置都已捐出
          have hdlt : d < D.H2.card := lt_of_le_of_ne (min_le_left _ _) hdh
          have hdav : d = avail.card := by
            rcases min_choice D.H2.card avail.card with h | h
            · rw [← hd] at h; omega
            · rw [← hd] at h; exact h
          have hDoneq : Don = avail := eq_of_subset_of_card_le hDonA (by rw [hDonc, hdav])
          -- a ≤ K + V + 1
          have hAsub : D.buildA Extra Don ⊆ MC ∪ D.Vs ∪ {D.pstar} := by
            intro p hp
            rcases mem_union.1 hp with h1 | h1
            · obtain ⟨hXV, hpD⟩ := mem_sdiff.1 h1
              rcases mem_union.1 hXV with hpX | hpV
              · by_cases hps : p = D.pstar
                · exact mem_union_right _ (mem_singleton.2 hps)
                · by_cases hpM : p ∈ MC
                  · exact mem_union_left _ (mem_union_left _ hpM)
                  · exfalso; apply hpD; rw [hDoneq]
                    exact mem_erase.2 ⟨hps, mem_sdiff.2 ⟨hpX, hpM⟩⟩
              · exact mem_union_left _ (mem_union_right _ hpV)
            · rcases mem_union.1 h1 with hW | hW
              · obtain ⟨-, q, -, hm⟩ := mem_filter.1 hW
                exact mem_union_left _ (mem_union_left _ (mem_image.2 ⟨(q, p), hm, rfl⟩))
              · exact mem_union_right _ (mem_singleton.2 (mem_filter.1 hW).2)
          have haK : ((D.buildA Extra Don).card : ℚ) ≤ D.Mk.card + D.Vs.card + 1 := by
            have h1 := card_le_card hAsub
            have h2 := card_union_le (MC ∪ D.Vs) {D.pstar}
            have h3 := card_union_le MC D.Vs
            rw [card_singleton] at h2
            have : ((D.buildA Extra Don).card : ℚ) ≤ MC.card + D.Vs.card + 1 := by
              exact_mod_cast (show (D.buildA Extra Don).card ≤ MC.card + D.Vs.card + 1 by omega)
            linarith
          have halb : (D.buildA Extra Don).card + D.J.card ≤ b + t := by
            apply le_bt; push_cast; rw [hE] at hVE; linarith
          set s := b + t - (D.buildA Extra Don).card - D.J.card with hs
          set i1 := min (D.H2.card - d) s with hi1
          have hH2DR : (D.H2 \ DR).card = D.H2.card - d := by
            rw [card_sdiff_of_subset hDRH, hDRc]
          obtain ⟨H0, hH0, hH0c⟩ := exists_subset_card_eq (s := D.H2 \ DR) (n := i1)
            (by rw [hH2DR]; exact min_le_left _ _)
          have hH0H : H0 ⊆ D.H2 := hH0.trans sdiff_subset
          have hdisj : Disjoint D.J H0 := disjoint_of_subset_right hH0H D.H2_J.symm
          have hIc : (D.J ∪ H0).card = D.J.card + i1 := by rw [card_union_of_disjoint hdisj, hH0c]
          have hIH : (D.J ∪ H0) ∩ D.H2 = H0 := by
            rw [union_inter_distrib_right, inter_eq_left.2 hH0H,
              disjoint_iff_inter_eq_empty.1 D.H2_J.symm, empty_union]
          have hkap2 := D.kap_mono (A := D.buildA Extra Don) (I := D.J) (I' := D.J ∪ H0) subset_rfl subset_union_left
          have hkapq : (D.Mk.card : ℚ) ≤ D.kap (D.buildA Extra Don) (D.J ∪ H0) := by
            exact_mod_cast hkapJ.trans hkap2
          have hai : (D.buildA Extra Don).card + (D.J ∪ H0).card ≤ b + t := by
            rw [hIc]; have : i1 ≤ s := min_le_right _ _; omega
          refine ⟨D.buildA Extra Don, D.J ∪ H0, Don, DR, ?_⟩
          apply D.good_of_build (union_subset D.J_sub (hH0H.trans D.H2_sub)) hExU hDonXV hpsDon
          · intro p hp; exact mem_inter.2 ⟨hp, hDonX hp⟩
          · intro q hq
            refine mem_sdiff.2 ⟨hDRH hq, ?_⟩
            rw [mem_union, not_or]
            exact ⟨fun hqJ => disjoint_left.1 hDRJ hq hqJ,
              fun hq0 => (mem_sdiff.1 (hH0 hq0)).2 hq⟩
          · rw [hDRc, hDonc]
          · apply le_r1
            have : ((D.buildA Extra Don).card : ℚ) + (D.J ∪ H0).card ≤ 10 ^ 20 - 10 := by
              have h := (show ((b + t : ℕ) : ℚ) = 10 ^ 20 - 10 by norm_num [b, t, y, m])
              have : (((D.buildA Extra Don).card + (D.J ∪ H0).card : ℕ) : ℚ) ≤ ((b + t : ℕ) : ℚ) := by
                exact_mod_cast hai
              push_cast at h this; linarith
            have : (0 : ℚ) ≤ (D.J ∪ H0).card := Nat.cast_nonneg _
            push_cast; linarith
          · left; exact hZ
          · right; refine ⟨le_half (by linarith), Or.inr hai⟩
          · rw [hRX, hRV, hIH, hH0c, hDonc, hIc, m_q]
            push_cast
            -- 17 + 2V + d + 2E + i1 ≥ h
            have hi1 : (i1 : ℚ) = D.H2.card - d ∨
                (i1 : ℚ) = 10 ^ 20 - 10 - (D.buildA Extra Don).card - D.J.card := by
              rcases min_choice (D.H2.card - d) s with h | h
              · left; rw [← hi1] at h; rw [h, Nat.cast_sub hdlt.le]
              · right; rw [← hi1] at h; rw [h, hs]
                rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
                push_cast; norm_num [b, t, y, m]
            have hWbq : ((D.Wb Extra).card : ℚ) ≤ D.Mk.card + 1 := hWbJ
            rw [hE] at hVE ⊢
            rcases hi1 with h | h <;> rw [h] <;> linarith

theorem exists_good_of_sec56
    (hcase : 10 ^ 4 * y ≤ D.Xs.card ∨ 10 ^ 4 * y ≤ D.Vs.card ∨ 5 * y ≤ D.Z0) :
    ∃ A I Don DR, D.Good A I Don DR := by
  by_cases h : 10 ^ 4 * y ≤ D.Xs.card ∨ 10 ^ 4 * y ≤ D.Vs.card
  · exact D.sec5 h
  · push_neg at h
    have hZ : 5 * y ≤ D.Z0 := by
      rcases hcase with h1 | h1 | h1
      · exact absurd h1 (not_le.2 h.1)
      · exact absurd h1 (not_le.2 h.2)
      · exact h1
    exact D.sec6 h.1 h.2 hZ

end Data
end Pebbling.Sec56
