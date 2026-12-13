module

public import Mathlib
public import GrahamPebbling.Sec4.Items

@[expose] public section

/-!
# §4.3: the data handed to §5–6, the choice of `B`, and (5) ⇒ enough savings
-/

namespace Sec4

open Finset HFacts

/-! ## constants of `Sec56/Defs.lean` -/

theorem m_eq : Pebbling.Sec56.m = mm := rfl
theorem t_eq : Pebbling.Sec56.t = tt := rfl
theorem c_eq : Pebbling.Sec56.c = cc := rfl
theorem y_eq : Pebbling.Sec56.y = yy := by rw [yy_def]; rfl
theorem n_eq : Pebbling.Sec56.n = nn := by rw [nn_def, ← y_eq]; rfl
theorem b_eq : Pebbling.Sec56.b = bb := by unfold Pebbling.Sec56.b bb; rw [y_eq]; rfl
theorem r_eq : Pebbling.Sec56.r = rr := by unfold Pebbling.Sec56.r rr; rw [n_eq, b_eq]
theorem c'_eq : Pebbling.Sec56.c' = cc' := by unfold Pebbling.Sec56.c' cc'; rw [b_eq, c_eq]

theorem yy_val : yy = 10 ^ 20 := yy_def
theorem nn_val : nn = 10 ^ 29 := by rw [nn_def, yy_def]; norm_num
theorem zz_val : zz = nn - 40 := by rw [zz_def]; rfl
theorem rr_val : rr = nn + yy - 20 := by
  unfold rr bb mm; have : 20 ≤ yy := by rw [yy_def]; norm_num
  omega

/-! ## the data after the eliminations of §4.1–4.3 -/

section data

variable (h : Helpers)

/-- ordinary positions: one stone on `p`, no mark on `u_p` -/
def Xset : Finset (Fin nn) := univ.filter fun p => h.hP p % 2 = 1 ∧ TP h p % 2 = 0
/-- positions with a mark on `u_p` -/
def Vset : Finset (Fin nn) := univ.filter fun p => TP h p % 2 = 1
/-- `Z` positions with exactly one of a stone and a mark -/
def Z0set : Finset (Fin zz) := univ.filter fun v => h.hZ v % 2 + TZ h v % 2 = 1
def Jset : Finset (Fin yy) := univ.filter fun q => 2 ≤ (Mq' h q).card
/-- double rows: no mark and exactly two stones -/
def H2set : Finset (Fin yy) := univ.filter fun q => Mq h q = ∅ ∧ h.hR q % 4 = 2
def Mkset : Finset (Fin yy × Fin nn) := (Jset h ×ˢ univ).filter fun e => e.2 ∈ Mq' h e.1

theorem Mq'_sub (q : Fin yy) : Mq' h q ⊆ Mq h q := by
  unfold Mq'; split_ifs
  · exact erase_subset _ _
  · exact Subset.rfl

def toData : Pebbling.Sec56.Data (Fin nn) (Fin yy) where
  P := univ
  R := univ
  pstar := pstar
  Xs := Xset h
  Vs := Vset h
  J := Jset h
  H2 := H2set h
  Mk := Mkset h
  Z0 := (Z0set h).card
  card_P := by rw [card_univ, Fintype.card_fin, n_eq]
  card_R := by rw [card_univ, Fintype.card_fin, y_eq]
  pstar_mem := mem_univ _
  Xs_sub := subset_univ _
  Vs_sub := subset_univ _
  XV_disj := by
    unfold Xset Vset
    rw [disjoint_filter]
    intro p _ h1 h2; omega
  J_sub := subset_univ _
  H2_sub := subset_univ _
  H2_J := by
    unfold H2set Jset
    rw [disjoint_filter]
    intro q _ hq hJ
    have hs := card_le_card (Mq'_sub h q)
    rw [hq.1, card_empty] at hs
    omega
  Mk_sub := by
    intro e he
    unfold Mkset at he
    exact (mem_filter.mp he).1
  J_two := by
    intro q hq
    have hq' := hq
    unfold Jset at hq'
    rw [mem_filter] at hq'
    obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.mp hq'.2
    refine ⟨a, b, hab, ?_, ?_⟩
    · unfold Mkset; rw [mem_filter, mem_product]; exact ⟨⟨hq, mem_univ _⟩, ha⟩
    · unfold Mkset; rw [mem_filter, mem_product]; exact ⟨⟨hq, mem_univ _⟩, hb⟩

end data

/-! ## counting -/

theorem sum_ind {α : Type*} [DecidableEq α] (s t : Finset α) (c : ℤ) :
    ∑ i ∈ s, (if i ∈ t then c else 0) = c * (s ∩ t).card := by
  rw [sum_ite_mem, sum_const, nsmul_eq_mul]; ring

theorem P_bound (h : Helpers) (A Don : Finset (Fin nn)) (hDon : Don ⊆ Xset h \ A) :
    ((Xset h ∩ A).card : ℤ) + 3 * (Vset h ∩ A).card - ((Xset h \ A) \ Don).card -
        2 * (Vset h \ A).card ≤
      ∑ p ∈ univ \ Don, (if p ∈ A then ((h.hP p % 2 : ℕ) : ℤ) + 3 * ((TP h p % 2 : ℕ) : ℤ)
        else -((h.hP p % 2 : ℕ) : ℤ) - ((TP h p % 2 : ℕ) : ℤ)) := by
  have hpt : ∀ p, (if p ∈ Xset h ∩ A then (1 : ℤ) else 0) + (if p ∈ Vset h ∩ A then 3 else 0)
      - (if p ∈ Xset h \ A then 1 else 0) - (if p ∈ Vset h \ A then 2 else 0) ≤
      (if p ∈ A then ((h.hP p % 2 : ℕ) : ℤ) + 3 * ((TP h p % 2 : ℕ) : ℤ)
        else -((h.hP p % 2 : ℕ) : ℤ) - ((TP h p % 2 : ℕ) : ℤ)) := by
    intro p
    rcases Nat.mod_two_eq_zero_or_one (h.hP p) with hX | hX <;>
    rcases Nat.mod_two_eq_zero_or_one (TP h p) with hT | hT <;>
    by_cases hA : p ∈ A <;>
    simp [Xset, Vset, hA, hX, hT]
  refine le_trans (le_of_eq ?_) (sum_le_sum fun p _ => hpt p)
  simp only [sum_add_distrib, sum_sub_distrib, sum_ind]
  have e1 : (univ \ Don) ∩ (Xset h ∩ A) = Xset h ∩ A := by
    ext p; simp only [mem_inter, mem_sdiff, mem_univ, true_and]
    constructor
    · exact fun hp => hp.2
    · intro hp; exact ⟨fun hd => (mem_sdiff.mp (hDon hd)).2 hp.2, hp⟩
  have e2 : (univ \ Don) ∩ (Vset h ∩ A) = Vset h ∩ A := by
    ext p; simp only [mem_inter, mem_sdiff, mem_univ, true_and]
    constructor
    · exact fun hp => hp.2
    · intro hp; exact ⟨fun hd => (mem_sdiff.mp (hDon hd)).2 hp.2, hp⟩
  have e3 : (univ \ Don) ∩ (Xset h \ A) = (Xset h \ A) \ Don := by
    ext p; simp only [mem_inter, mem_sdiff, mem_univ, true_and]; tauto
  have e4 : (univ \ Don) ∩ (Vset h \ A) = Vset h \ A := by
    ext p; simp only [mem_inter, mem_sdiff, mem_univ, true_and]
    constructor
    · exact fun hp => hp.2
    · intro hp
      refine ⟨fun hd => ?_, hp⟩
      have hx := (mem_sdiff.mp (hDon hd)).1
      have hvv := hp.1
      simp only [Xset, Vset, mem_filter, mem_univ, true_and] at hx hvv
      omega
  rw [e1, e2, e3, e4]; ring

theorem stoneV_ge (I : Finset (Fin yy)) (q : Fin yy) (s : ℕ) (hs : s ≠ 2) : -1 ≤ stoneV I q s := by
  unfold stoneV; split_ifs <;> omega

theorem markV_ge (A : Finset (Fin nn)) (I : Finset (Fin yy)) (q : Fin yy) (p : Fin nn) :
    -1 ≤ markV A I q p := by unfold markV; split_ifs <;> norm_num

theorem sum_markV_ge (A : Finset (Fin nn)) (I : Finset (Fin yy)) (q : Fin yy) (S : Finset (Fin nn))
    (hS : S.card ≤ 1) : -1 ≤ ∑ p ∈ S, markV A I q p := by
  have := sum_le_sum (s := S) fun p _ => markV_ge A I q p
  simp only [sum_const, nsmul_eq_mul, mul_neg, mul_one] at this
  have : (S.card : ℤ) ≤ 1 := by exact_mod_cast hS
  linarith

theorem row_pt (h : Helpers) (A : Finset (Fin nn)) (I : Finset (Fin yy)) (q : Fin yy) :
    (if q ∈ Jset h then ∑ p ∈ Mq' h q, markV A I q p else 0) +
      (if q ∈ H2set h then (if q ∈ I then (2 : ℤ) else -2) else 0) -
      (if q ∈ univ \ (Jset h ∪ H2set h) then 1 else 0) ≤ rowV h A I q := by
  have hsub := Mq'_sub h q
  unfold rowV
  by_cases hJ : q ∈ Jset h
  · have hJ' := hJ
    simp only [Jset, mem_filter, mem_univ, true_and] at hJ'
    have hne : (Mq h q).Nonempty := by
      rw [← card_pos]; have := card_le_card hsub; omega
    have hH : q ∉ H2set h := by
      simp only [H2set, mem_filter, mem_univ, true_and]
      rintro ⟨h1, -⟩; rw [h1] at hne; simp at hne
    rw [if_pos hJ, if_neg hH, if_neg (by simp [hJ])]
    by_cases hc : Elim h q
    · rw [if_pos hc]; simp
    · rw [if_neg hc]
      have hs0 : h.hR q % 4 = 0 := by
        unfold Elim at hc; push_neg at hc; have := hc hne; omega
      rw [hs0]; simp [stoneV]
  · by_cases hH : q ∈ H2set h
    · have hH' := hH
      simp only [H2set, mem_filter, mem_univ, true_and] at hH'
      have hc : ¬ Elim h q := by
        unfold Elim; rw [hH'.1]; simp
      have hM : Mq' h q = ∅ := by unfold Mq'; rw [dif_neg hc]; exact hH'.1
      have hO : q ∉ univ \ (Jset h ∪ H2set h) := by simp [hH]
      rw [if_neg hJ, if_pos hH, if_neg hO, if_neg hc, hM, hH'.2]
      simp [stoneV]
    · have hO : q ∈ univ \ (Jset h ∪ H2set h) := by simp [hJ, hH]
      rw [if_neg hJ, if_neg hH, if_pos hO]
      have hJ' : (Mq' h q).card ≤ 1 := by
        simp only [Jset, mem_filter, mem_univ, true_and] at hJ; omega
      have hm := sum_markV_ge A I q (Mq' h q) hJ'
      by_cases hc : Elim h q
      · rw [if_pos hc]; linarith
      · rw [if_neg hc]
        by_cases hne : (Mq h q).Nonempty
        · have hs0 : h.hR q % 4 = 0 := by
            unfold Elim at hc; push_neg at hc; have := hc hne; omega
          rw [hs0]; simp only [stoneV]; norm_num; linarith
        · have he : Mq h q = ∅ := not_nonempty_iff_eq_empty.mp hne
          have hM : Mq' h q = ∅ := by unfold Mq'; rw [dif_neg hc]; exact he
          have hs2 : h.hR q % 4 ≠ 2 := by
            intro h2; apply hH; simp only [H2set, mem_filter, mem_univ, true_and]; exact ⟨he, h2⟩
          rw [hM, sum_empty]
          have := stoneV_ge I q (h.hR q % 4) hs2
          linarith

theorem R_bound (h : Helpers) (A : Finset (Fin nn)) (I DR : Finset (Fin yy))
    (hDR : DR ⊆ H2set h \ I) :
    4 * ((Mkset h).filter fun e => e.1 ∈ I ∧ e.2 ∈ A).card - ((Mkset h).card : ℤ) +
      4 * (I ∩ H2set h).card - 2 * ((H2set h).card - DR.card) -
      (yy - (Jset h).card - (H2set h).card) ≤ ∑ q ∈ univ \ DR, rowV h A I q := by
  refine le_trans (le_of_eq ?_) (sum_le_sum fun q _ => row_pt h A I q)
  have hJH : Disjoint (Jset h) (H2set h) := (toData h).H2_J.symm
  have hDRH : DR ⊆ H2set h := fun q hq => (mem_sdiff.mp (hDR hq)).1
  simp only [sum_add_distrib, sum_sub_distrib, sum_ind]
  -- the J part
  have eJ : ∑ q ∈ univ \ DR, (if q ∈ Jset h then ∑ p ∈ Mq' h q, markV A I q p else 0) =
      ∑ e ∈ Mkset h, markV A I e.1 e.2 := by
    rw [sum_ite_mem]
    have : (univ \ DR) ∩ Jset h = Jset h := by
      ext q; simp only [mem_inter, mem_sdiff, mem_univ, true_and]
      constructor
      · exact fun hq => hq.2
      · intro hq; exact ⟨fun hd => disjoint_left.mp hJH hq (hDRH hd), hq⟩
    rw [this, Mkset, sum_filter, sum_product]
    refine sum_congr rfl fun q _ => ?_
    rw [← sum_filter]; congr 1; ext p; simp
  have eMk : ∑ e ∈ Mkset h, markV A I e.1 e.2 =
      4 * ((Mkset h).filter fun e => e.1 ∈ I ∧ e.2 ∈ A).card - (Mkset h).card := by
    have : ∀ e : Fin yy × Fin nn, markV A I e.1 e.2 =
        4 * (if e.1 ∈ I ∧ e.2 ∈ A then (1 : ℤ) else 0) - 1 := by
      intro e; unfold markV; split_ifs <;> norm_num
    simp only [this, sum_sub_distrib, ← mul_sum, sum_boole, sum_const, nsmul_eq_mul, mul_one]
  -- the double rows
  have eH : ∑ q ∈ univ \ DR, (if q ∈ H2set h then (if q ∈ I then (2 : ℤ) else -2) else 0) =
      4 * (I ∩ H2set h).card - 2 * ((H2set h).card - DR.card) := by
    rw [sum_ite_mem]
    have : ∀ q, (if q ∈ I then (2 : ℤ) else -2) = 4 * (if q ∈ I then 1 else 0) - 2 := by
      intro q; split_ifs <;> norm_num
    simp only [this, sum_sub_distrib, ← mul_sum, sum_ind, sum_const, nsmul_eq_mul]
    have e1 : (univ \ DR) ∩ H2set h ∩ I = I ∩ H2set h := by
      ext q; simp only [mem_inter, mem_sdiff, mem_univ, true_and]
      constructor
      · rintro ⟨⟨-, h1⟩, h2⟩; exact ⟨h2, h1⟩
      · rintro ⟨h2, h1⟩; exact ⟨⟨fun hd => (mem_sdiff.mp (hDR hd)).2 h2, h1⟩, h2⟩
    have e2 : ((univ \ DR) ∩ H2set h).card = (H2set h).card - DR.card := by
      have : (univ \ DR) ∩ H2set h = H2set h \ DR := by
        ext q; simp only [mem_inter, mem_sdiff, mem_univ, true_and]; tauto
      rw [this, card_sdiff_of_subset hDRH]
    rw [e1, e2, Nat.cast_sub (card_le_card hDRH)]; ring
  have eO : ((univ \ DR) ∩ (univ \ (Jset h ∪ H2set h))).card = yy - (Jset h).card - (H2set h).card := by
    have : (univ \ DR) ∩ (univ \ (Jset h ∪ H2set h)) = univ \ (Jset h ∪ H2set h) := by
      ext q; simp only [mem_inter, mem_sdiff, mem_univ, true_and, mem_union]
      constructor
      · exact fun hq => hq.2
      · intro hq; exact ⟨fun hd => hq (Or.inr (hDRH hd)), hq⟩
    rw [this, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin,
      card_union_of_disjoint hJH]
    omega
  rw [eJ, eMk, eH, eO]
  have hle : (Jset h).card + (H2set h).card ≤ yy := by
    rw [← card_union_of_disjoint hJH]
    calc _ ≤ (univ : Finset (Fin yy)).card := card_le_card (subset_univ _)
      _ = yy := by rw [card_univ, Fintype.card_fin]
  have ecast : (((yy - (Jset h).card - (H2set h).card : ℕ)) : ℤ) =
      (yy : ℤ) - (Jset h).card - (H2set h).card := by omega
  rw [ecast]; ring

theorem Z_bound (h : Helpers) (B : Finset (Fin zz)) (hB : B ⊆ Z0set h) :
    2 * (B.card : ℤ) - (Z0set h).card ≤
      ∑ v, (if h.hZ v % 2 = 1 ∧ TZ h v % 2 = 1 then 0
        else if v ∈ B then ((h.hZ v % 2 : ℕ) : ℤ) + 3 * ((TZ h v % 2 : ℕ) : ℤ)
        else -((h.hZ v % 2 : ℕ) : ℤ) - ((TZ h v % 2 : ℕ) : ℤ)) := by
  have hpt : ∀ v, (if v ∈ B then (1 : ℤ) else 0) - (if v ∈ Z0set h \ B then 1 else 0) ≤
      (if h.hZ v % 2 = 1 ∧ TZ h v % 2 = 1 then 0
        else if v ∈ B then ((h.hZ v % 2 : ℕ) : ℤ) + 3 * ((TZ h v % 2 : ℕ) : ℤ)
        else -((h.hZ v % 2 : ℕ) : ℤ) - ((TZ h v % 2 : ℕ) : ℤ)) := by
    intro v
    have hBv : v ∈ B → h.hZ v % 2 + TZ h v % 2 = 1 := fun hv => by
      have := hB hv; simp only [Z0set, mem_filter, mem_univ, true_and] at this; exact this
    rcases Nat.mod_two_eq_zero_or_one (h.hZ v) with hX | hX <;>
    rcases Nat.mod_two_eq_zero_or_one (TZ h v) with hT | hT <;>
    by_cases hv : v ∈ B <;>
    simp [Z0set, hv, hX, hT] <;>
    have := hBv hv <;> omega
  refine le_trans (le_of_eq ?_) (sum_le_sum fun v _ => hpt v)
  simp only [sum_sub_distrib, sum_ind, univ_inter]
  rw [card_sdiff_of_subset hB, Nat.cast_sub (card_le_card hB)]; ring

/-! ## pairing `Don` with `DR` -/

theorem regroup {β : Type*} [AddCommMonoid β] (Don : Finset (Fin nn)) (DR : Finset (Fin yy))
    (φ : Don ≃ DR) (f : Fin nn → β) (g : Fin yy → β) :
    ∑ p, f p + ∑ q, g q = ∑ p ∈ univ \ Don, f p + ∑ q ∈ univ \ DR, g q +
      ∑ i : Don, (f i + g (φ i)) := by
  rw [sum_add_distrib, Equiv.sum_comp φ (fun j : DR => g j), sum_coe_sort, sum_coe_sort,
    ← sum_sdiff (subset_univ Don), ← sum_sdiff (subset_univ DR)]
  abel

/-! ## §4.3 -/

theorem sec43 (F : HFacts) (h : Helpers) {A : Finset (Fin nn)} {I : Finset (Fin yy)}
    {Don : Finset (Fin nn)} {DR : Finset (Fin yy)} (hG : (toData h).Good A I Don DR) :
    ∃ B, ValidGate A I B ∧ F.GrpG A I B (F.cfg h) h.total 0 := by
  unfold Pebbling.Sec56.Data.Good at hG
  simp only [toData, Pebbling.Sec56.Data.Us, Pebbling.Sec56.Data.E, r_eq, y_eq, m_eq, t_eq, c_eq,
    n_eq, b_eq, c'_eq] at hG
  obtain ⟨-, -, hpA, hDon, hDR, hcard, hai, hcase, hcls, h5⟩ := hG
  -- choice of B
  set Z0 := (Z0set h).card with hZ0
  set j := min Z0 ((rr - 1 - A.card - 3 * I.card) / 2) with hj
  obtain ⟨B, hBsub, hBcard⟩ := exists_subset_card_eq (show j ≤ (Z0set h).card from min_le_left _ _)
  have hnn := nn_val
  have hyy := yy_val
  have hrr := rr_val
  have hzz := zz_val
  have hZ0z : Z0 ≤ zz := by
    calc Z0 ≤ (univ : Finset (Fin zz)).card := card_le_card (subset_univ _)
      _ = zz := by rw [card_univ, Fintype.card_fin]
  have hvalid : ValidGate A I B := ⟨hpA, by rw [hBcard]; omega, hcls⟩
  refine ⟨B, hvalid, ?_⟩
  have h2j : (yy : ℤ) + mm - 2 - A.card - 3 * I.card ≤ 2 * (B.card : ℤ) - Z0 := by
    rw [hBcard]; unfold mm at hcase ⊢; omega
  -- the pairing
  have hφ : Nonempty (Don ≃ DR) := ⟨Fintype.equivOfCardEq (by simp [hcard])⟩
  obtain ⟨φ⟩ := hφ
  -- savings of each part
  have gP := Grp.sum (univ \ Don) (F.itemP h) (mP h) _ fun p _ => F.itemP_grp h hvalid p
  have gR := Grp.sum (univ \ DR) (F.itemR h) (mR h) _ fun q _ => F.itemR43_grp h hvalid q
  have gZ := Grp.sum univ (F.itemZ h) (mZ h) _ fun v _ => F.itemZ_grp h hvalid v
  have gD := Grp.sum (univ : Finset Don) (fun i => F.itemP h i + F.itemR h (φ i))
    (fun i => mP h i + mR h (φ i)) (fun _ => (-1 : ℤ)) fun i _ => by
      have hp := hDon i.2
      have hq := hDR (φ i).2
      simp only [Xset, H2set, mem_sdiff, mem_filter, mem_univ, true_and] at hp hq
      exact F.itemDon_grp h hvalid i (φ i) hp.1.1 hp.1.2 hq.1.1 hq.1.2
  have gall := ((gP.add gR).add gD).add gZ
  refine (gall.congr ?_ ?_ rfl).mono_v ?_
  · rw [F.cfg_split h, add_right_comm (∑ p, F.itemP h p) (∑ v, F.itemZ h v) (∑ q, F.itemR h q),
      regroup Don DR φ (F.itemP h) (F.itemR h)]
    try abel
  · rw [total_split h, add_right_comm (∑ p, mP h p) (∑ v, mZ h v) (∑ q, mR h q),
      regroup Don DR φ (mP h) (mR h)]
    try ring
  · -- the arithmetic of (5)
    have bP := P_bound h A Don hDon
    have bR := R_bound h A I DR hDR
    have bZ := Z_bound h B hBsub
    simp only [sum_const, card_univ, Fintype.card_coe, nsmul_eq_mul, mul_neg, mul_one] at gD ⊢
    -- cardinalities
    have hXs : ((Xset h ∩ A).card : ℤ) + Don.card + ((Xset h \ A) \ Don).card = (Xset h).card := by
      have e1 := card_inter_add_card_sdiff (Xset h) A
      have hDs : Don ⊆ Xset h \ A := hDon
      have e2 := card_sdiff_add_card_eq_card hDs
      push_cast [← e1, ← e2]; ring
    have hVs : ((Vset h ∩ A).card : ℤ) + (Vset h \ A).card = (Vset h).card := by
      exact_mod_cast card_inter_add_card_sdiff (Vset h) A
    have hA : (A.card : ℤ) = (Xset h ∩ A).card + (Vset h ∩ A).card +
        (A ∩ (univ \ (Xset h ∪ Vset h))).card := by
      have hd := (toData h).XV_disj
      have e : A = (Xset h ∩ A) ∪ (Vset h ∩ A) ∪ (A ∩ (univ \ (Xset h ∪ Vset h))) := by
        ext p
        by_cases hx : p ∈ Xset h <;> by_cases hv : p ∈ Vset h <;> by_cases ha : p ∈ A <;>
          simp [hx, hv, ha]
      have d1 : Disjoint (Xset h ∩ A) (Vset h ∩ A) :=
        Disjoint.mono inter_subset_left inter_subset_left hd
      have d2 : Disjoint ((Xset h ∩ A) ∪ (Vset h ∩ A)) (A ∩ (univ \ (Xset h ∪ Vset h))) := by
        rw [disjoint_left]; intro p hp hq
        simp only [mem_union, mem_inter, mem_sdiff, mem_univ, true_and] at hp hq
        rcases hp with ⟨hx, -⟩ | ⟨hv, -⟩
        · exact hq.2 (Or.inl hx)
        · exact hq.2 (Or.inr hv)
      conv_lhs => rw [e]
      rw [card_union_of_disjoint d2, card_union_of_disjoint d1]; push_cast; ring
    have hcardZ : (Don.card : ℤ) = DR.card := by exact_mod_cast hcard.symm
    have hcast : ((((Xset h \ A) \ Don).card : ℤ)) = (((Xset h \ A) \ Don).card : ℤ) := rfl
    push_cast at h5 h2j
    linarith

end Sec4
