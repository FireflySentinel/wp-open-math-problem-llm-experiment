import SpherePack.DigitAuxGR
import SpherePack.DigitAuxDig

/-!
# J(x, p^i) is a unit when adding p^i to x has no carry (mod-p computation and Lucas's theorem)
-/

open Finset

set_option linter.unusedSectionVars false

noncomputable section
namespace SpherePack
namespace DigitAux

variable {p k : ℕ} [hp : Fact p.Prime] [hk1 : Fact (1 < p ^ k)]

lemma two_le_P : 2 ≤ p ^ k := by
  have h2 := hp.out.two_le
  calc 2 ≤ p := h2
    _ ≤ p ^ k := Nat.le_self_pow (k_ne_zero p k) p

lemma red_Pm1 : red p k ((p ^ k - 1 : ℕ) : Rg p k) = -1 := by
  rw [Nat.cast_sub (one_le_P p k), Nat.cast_one, map_sub, red_P, map_one, zero_sub]

lemma red_iP : red p k (iP p k) = -1 := by
  have h := congrArg (red p k) (iP_mul p k)
  rw [map_mul, red_Pm1, map_one] at h
  linear_combination -h

lemma Fq_Pm1 : ((p ^ k - 1 : ℕ) : Fq p k) = -1 := by
  have := red_Pm1 (p := p) (k := k); rwa [map_natCast] at this

lemma vr_of_mem (n : ℕ) (hn : n ∈ Icc 1 (p ^ k - 1)) : vr (p := p) (k := k) n = n := by
  rw [Finset.mem_Icc] at hn
  unfold vr
  rw [Nat.mod_eq_of_lt (by omega)]; omega

lemma not_dvd_of_lt (t : ℕ) (h1 : 1 ≤ t) (h2 : t < p ^ k - 1) : ¬ (p ^ k - 1) ∣ t := by
  intro h; have := Nat.le_of_dvd (by omega) h; omega

lemma red_cfE (x : ℕ) (hx1 : 1 ≤ x) (hx2 : x ≤ p ^ k - 2) (b : Fq p k) :
    red p k (cf (E p k x) b) = b ^ (p ^ k - 1 - x) := by
  have hP := two_le_P (p := p) (k := k)
  by_cases hb : b = 0
  · subst hb
    rw [cf_E_zero, map_neg, sum_chi, if_neg, map_zero, neg_zero, zero_pow (by omega)]
    rw [dvd_neg]
    intro hd
    exact not_dvd_of_lt x hx1 (by omega) (Int.natCast_dvd_natCast.1 hd)
  · set b' := Units.mk0 b hb
    have hbb : b = (b' : Fq p k) := rfl
    rw [hbb, cf_E_unit, red_chi]
    have h1 : b' ^ (p ^ k - 1 - x) * b' ^ x = 1 := by
      rw [← pow_add, Nat.sub_add_cancel (by omega), pow_card_sub_one]
    have h2 : b' ^ (-(x : ℤ)) = b' ^ (p ^ k - 1 - x) := by
      rw [zpow_neg, zpow_natCast]; exact (eq_inv_of_mul_eq_one_left h1).symm
    rw [h2, Units.val_pow_eq_pow_val]

lemma red_phi (v : ℕ) (z : GA p k) :
    red p k (phi p k v z) = -∑ a : (Fq p k)ˣ, (a : Fq p k) ^ v * red p k (cf z a) := by
  unfold phi
  rw [map_mul, red_iP, map_sum, neg_one_mul]
  congr 1
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [map_mul, red_chi, zpow_natCast, Units.val_pow_eq_pow_val]

lemma red_cf_mul (z w : GA p k) (c : Fq p k) :
    red p k (cf (z * w) c) = ∑ b, red p k (cf z b) * red p k (cf w (c - b)) := by
  rw [cf_mul, map_sum]; simp only [map_mul]

lemma sum_F' (f : Fq p k → Fq p k) : ∑ b, f b = f 0 + ∑ a : (Fq p k)ˣ, f a := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ 0)]
  congr 1
  symm
  refine Finset.sum_nbij' (fun a => (a : Fq p k)) (fun b => if h : b = 0 then 1 else Units.mk0 b h)
    ?_ ?_ ?_ ?_ ?_
  · intro a _; simp [a.ne_zero]
  · intro b _; simp
  · intro a _; simp [a.ne_zero]
  · intro b hb
    have hb' : b ≠ 0 := by simpa using hb
    simp [hb']
  · intro a _; rfl

lemma powsum (t : ℕ) (ht : 1 ≤ t) :
    ∑ b : Fq p k, b ^ t = if (p ^ k - 1) ∣ t then -1 else 0 := by
  rw [sum_F', zero_pow (by omega), zero_add]
  have := FiniteField.sum_pow_units (Fq p k) t
  rw [card_Fq] at this
  rw [← this]

lemma Ksum (x y : ℕ) (hx : 1 ≤ x) (hy : 1 ≤ y) (hxy : x + y ≤ p ^ k - 1) :
    ∑ b : Fq p k, b ^ (p ^ k - 1 - x) * (1 - b) ^ (p ^ k - 1 - y) =
      -((-1) ^ x * (Nat.choose (p ^ k - 1 - y) x : Fq p k)) := by
  set m := p ^ k - 1 - x with hm
  set n := p ^ k - 1 - y with hn
  have hxn : x ≤ n := by omega
  have hP := two_le_P (p := p) (k := k)
  have e1 : ∀ b : Fq p k, b ^ m * (1 - b) ^ n =
      ∑ j ∈ range (n + 1), ((-1) ^ j * (Nat.choose n j : Fq p k)) * b ^ (m + j) := by
    intro b
    rw [show (1 : Fq p k) - b = -b + 1 by ring, add_pow, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [one_pow, mul_one, neg_pow, pow_add]; ring
  rw [Finset.sum_congr rfl (fun b _ => e1 b), Finset.sum_comm]
  simp only [← Finset.mul_sum]
  rw [Finset.sum_eq_single x]
  · rw [powsum _ (by omega), if_pos (by rw [hm]; exact ⟨1, by omega⟩)]; ring
  · intro j hj hjx
    rw [powsum _ (by omega), if_neg, mul_zero]
    have hj' := Finset.mem_range.1 hj
    intro hd
    obtain ⟨t, ht⟩ := hd
    rcases t with _ | _ | t
    · omega
    · apply hjx; omega
    · have h2 : 2 * (p ^ k - 1) ≤ (p ^ k - 1) * (t + 1 + 1) := by nlinarith
      omega
  · intro h; exact absurd (Finset.mem_range.2 (by omega)) h

lemma red_Jc (x y : ℕ) (hx : 1 ≤ x) (hy : 1 ≤ y) (hxy : x + y ≤ p ^ k - 1) :
    red p k (Jc (p := p) (k := k) x y) = -((-1) ^ x * (Nat.choose (p ^ k - 1 - y) x : Fq p k)) := by
  have hP := two_le_P (p := p) (k := k)
  unfold Jc
  rw [vr_of_mem (x + y) (by rw [Finset.mem_Icc]; omega), red_phi]
  simp only [red_cf_mul, red_cfE (p := p) (k := k) x hx (by omega),
    red_cfE (p := p) (k := k) y hy (by omega)]
  set m := p ^ k - 1 - x with hm
  set n := p ^ k - 1 - y with hn
  have hinner : ∀ a : (Fq p k)ˣ, ∑ b : Fq p k, b ^ m * ((a : Fq p k) - b) ^ n =
      (a : Fq p k) ^ (m + n) * ∑ b : Fq p k, b ^ m * (1 - b) ^ n := by
    intro a
    rw [← Equiv.sum_comp (Equiv.mulLeft₀ (a : Fq p k) a.ne_zero)
      (fun b => b ^ m * ((a : Fq p k) - b) ^ n), Finset.mul_sum]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    show ((a : Fq p k) * b) ^ m * ((a : Fq p k) - a * b) ^ n = _
    rw [mul_pow, show (a : Fq p k) - a * b = a * (1 - b) by ring, mul_pow, pow_add]; ring
  have hpow : ∀ a : (Fq p k)ˣ, (a : Fq p k) ^ (x + y) * (a : Fq p k) ^ (m + n) = 1 := by
    intro a
    rw [← pow_add, show x + y + (m + n) = (p ^ k - 1) * 2 by omega, pow_mul]
    have : (a : Fq p k) ^ (p ^ k - 1) = 1 := by
      rw [← Units.val_pow_eq_pow_val, pow_card_sub_one, Units.val_one]
    rw [this, one_pow]
  simp only [hinner, ← mul_assoc, hpow, one_mul]
  rw [Finset.sum_const, Finset.card_univ, card_units, nsmul_eq_mul, Fq_Pm1, Ksum x y hx hy hxy]
  ring

lemma not_dvd_choose_small (a b : ℕ) (ha : a < p) (hb : b ≤ a) : ¬ p ∣ Nat.choose a b := by
  intro h
  have h1 := Nat.choose_mul_factorial_mul_factorial hb
  have h2 : p ∣ a.factorial := by
    rw [← h1]; exact Dvd.dvd.mul_right (Dvd.dvd.mul_right h _) _
  rw [hp.out.dvd_factorial] at h2; omega

lemma digits_Pm1_sub (i : ℕ) (hi : i < k) (j : ℕ) (hj : j < k) :
    dg p (p ^ k - 1 - p ^ i) j = if j = i then p - 2 else p - 1 := by
  have hp2 := hp.out.two_le
  set d : ℕ → ℕ := fun j => if j = i then p - 2 else p - 1 with hd
  have hsum : ∑ j ∈ range k, d j * p ^ j + p ^ i = ∑ j ∈ range k, (p - 1) * p ^ j := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_range.2 hi),
      ← Finset.add_sum_erase (range k) (fun j => (p - 1) * p ^ j) (Finset.mem_range.2 hi)]
    have e : ∑ j ∈ (range k).erase i, d j * p ^ j = ∑ j ∈ (range k).erase i, (p - 1) * p ^ j :=
      Finset.sum_congr rfl (fun j hj => by
        have : j ≠ i := Finset.ne_of_mem_erase hj
        simp [hd, this])
    rw [e]
    have : d i = p - 2 := by simp [hd]
    rw [this]
    have h3 : (p - 2) * p ^ i + p ^ i = (p - 1) * p ^ i := by
      rw [← Nat.succ_mul]; congr 1; omega
    omega
  rw [geom_digits (by omega)] at hsum
  have heq : p ^ k - 1 - p ^ i = ∑ j ∈ range k, d j * p ^ j := by omega
  rw [heq, dg_of_sum hp.out.pos k d (fun j _ => by simp only [hd]; split_ifs <;> omega) j hj]

lemma Jc_isUnit (x i : ℕ) (hi : i < k) (hx : 1 ≤ x) (hxP : x + p ^ i ≤ p ^ k - 1)
    (hdig : dg p x i ≤ p - 2) : IsUnit (Jc (p := p) (k := k) x (p ^ i)) := by
  apply isUnit_of_red_ne_zero
  have hpi : 1 ≤ p ^ i := Nat.one_le_pow _ _ hp.out.pos
  rw [red_Jc x (p ^ i) hx hpi hxP]
  have hC : ((Nat.choose (p ^ k - 1 - p ^ i) x : ℕ) : Fq p k) ≠ 0 := by
    rw [Ne, CharP.cast_eq_zero_iff (Fq p k) p]
    intro hdvd
    have hL := Choose.choose_modEq_prod_range_choose_nat (p := p) (n := p ^ k - 1 - p ^ i) (k := x)
      (a := k) (by omega) (by omega)
    have h1 : p ∣ ∏ j ∈ range k, Nat.choose ((p ^ k - 1 - p ^ i) / p ^ j % p) (x / p ^ j % p) :=
      (Nat.ModEq.dvd_iff hL dvd_rfl).1 hdvd
    obtain ⟨j, hj, hjd⟩ := (Nat.Prime.prime hp.out).dvd_finsetProd_iff _ |>.1 h1
    have hj' := Finset.mem_range.1 hj
    have hdn := digits_Pm1_sub (p := p) (k := k) i hi j hj'
    simp only [dg] at hdn hdig
    rw [hdn] at hjd
    have hxj : x / p ^ j % p < p := Nat.mod_lt _ hp.out.pos
    have hp2 := hp.out.two_le
    split_ifs at hjd with hji
    · subst hji; exact not_dvd_choose_small _ _ (by omega) hdig hjd
    · exact not_dvd_choose_small _ _ (by omega) (by omega) hjd
  intro h
  apply hC
  have : (-1 : Fq p k) ^ x ≠ 0 := pow_ne_zero _ (neg_ne_zero.2 one_ne_zero)
  have h2 := neg_eq_zero.1 h
  exact (mul_eq_zero.1 h2).resolve_left this

end DigitAux
end SpherePack
