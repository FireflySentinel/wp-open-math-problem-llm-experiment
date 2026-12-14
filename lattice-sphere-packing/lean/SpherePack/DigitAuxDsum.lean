import SpherePack.DigitAuxCarry
import SpherePack.DigitSum

/-!
# Digit sums: σ(u) ≡ u mod (p-1), agreement with Nat.digits, and σ(w) ≥ s(p-1) for (p^s-1) | w
-/

open Finset

set_option linter.unusedSectionVars false

noncomputable section
namespace SpherePack
namespace DigitAux

lemma list_sum_eq_range (L : List ℕ) (k : ℕ) (hL : L.length ≤ k) :
    L.sum = ∑ i ∈ range k, L.getD i 0 := by
  induction L generalizing k with
  | nil => simp
  | cons a L ih =>
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by simp at hL; omega⟩
    rw [Finset.sum_range_succ', List.sum_cons, ih k' (by simp at hL; omega)]
    simp [add_comm]

lemma sigma_eq_dsum {p : ℕ} (hp : 2 ≤ p) (k u : ℕ) (hu : u < p ^ k) :
    DigitSum.sigma p u = dsum p k u := by
  unfold DigitSum.sigma dsum
  have hlen : (Nat.digits p u).length ≤ k := (Nat.digits_length_le_iff (by omega) u).2 hu
  rw [list_sum_eq_range _ k hlen]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Nat.getD_digits u i hp]; rfl

variable {p k : ℕ} [hp : Fact p.Prime] [hk1 : Fact (1 < p ^ k)]

lemma dsum_modEq (u : ℕ) (hu : u < p ^ k) :
    ((p - 1 : ℕ) : ℤ) ∣ (u : ℤ) - (dsum p k u : ℤ) := by
  have hu' : (u : ℤ) = ∑ j ∈ range k, (dg p u j : ℤ) * (p : ℤ) ^ j := by
    have := eq_sum_dg p u k hu; exact_mod_cast this
  have e : (u : ℤ) - (dsum p k u : ℤ) = ∑ j ∈ range k, (dg p u j : ℤ) * ((p : ℤ) ^ j - 1 ^ j) := by
    rw [hu']; unfold dsum; push_cast; rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun j _ => by ring)
  rw [e]
  refine Finset.dvd_sum (fun j _ => ?_)
  have h1 : ((p - 1 : ℕ) : ℤ) = (p : ℤ) - 1 := by push_cast [hp.out.one_lt.le]; ring
  rw [h1]
  exact Dvd.dvd.mul_left (sub_dvd_pow_sub_pow _ _ _) _

lemma dsum_pow_sub_one (s : ℕ) : dsum p s (p ^ s - 1) = s * (p - 1) := by
  have h := geom_digits (p := p) hp.out.one_lt.le s
  rw [← h, dsum_of_sum hp.out.pos s (fun _ => p - 1) (fun _ _ => by have := hp.out.one_lt; omega)]
  simp [mul_comm]

lemma dsum_pos (w : ℕ) (hw1 : 1 ≤ w) (hw : w < p ^ k) : 1 ≤ dsum p k w := by
  by_contra h
  have h0 : dsum p k w = 0 := by omega
  have hall : ∀ j ∈ range k, dg p w j = 0 := by
    intro j hj
    have := Finset.single_le_sum (f := fun j => dg p w j) (fun _ _ => Nat.zero_le _) hj
    unfold dsum at h0; omega
  have := eq_sum_dg p w k hw
  rw [Finset.sum_congr rfl (fun j hj => by rw [hall j hj, zero_mul])] at this
  simp at this; omega

/-- σ(w) ≥ s (p - 1) whenever (p^s - 1) ∣ w, w ∈ [1, P-1], s ∣ k -/
lemma dsum_ge_of_dvd (s : ℕ) (hs : 1 ≤ s) (w : ℕ) (hw : w ∈ Icc 1 (p ^ k - 1))
    (hdvd : (p ^ s - 1) ∣ w) : s * (p - 1) ≤ dsum p k w := by
  rw [Finset.mem_Icc] at hw
  have hP := one_le_P p k
  haveI : Fact (1 < p ^ s) := ⟨Nat.one_lt_pow (by omega) hp.out.one_lt⟩
  let g : ℕ → Fin s := fun i => ⟨i % s, Nat.mod_lt _ (by omega)⟩
  let D : Fin s → ℕ := fun j => ∑ i ∈ (range k).filter (fun i => g i = j), dg p w i
  have hSv : Sv D = dsum p k w := by
    unfold Sv dsum
    exact Finset.sum_fiberwise_of_maps_to (s := range k) (t := univ) (g := g)
      (fun _ _ => Finset.mem_univ _) _
  have hD : D ≠ 0 := by
    intro h0
    have : Sv D = 0 := by rw [h0]; simp [Sv]
    rw [hSv] at this
    have := dsum_pos (p := p) (k := k) w hw.1 (by omega); omega
  obtain ⟨γ, N, _, h2, _⟩ := carry (p := p) (k := s) _ D rfl hD
  -- the value of D is ≡ w
  have hWD : ((p ^ s - 1 : ℕ) : ℤ) ∣ (Wv p D : ℤ) - (w : ℤ) := by
    have e1 : (Wv p D : ℤ) = ∑ i ∈ range k, (dg p w i : ℤ) * (p : ℤ) ^ ((g i : Fin s) : ℕ) := by
      unfold Wv
      push_cast
      rw [← Finset.sum_fiberwise_of_maps_to (s := range k) (t := univ) (g := g)
        (fun _ _ => Finset.mem_univ _) (fun i => (dg p w i : ℤ) * (p : ℤ) ^ ((g i : Fin s) : ℕ))]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      show ((∑ i ∈ (range k).filter (fun i => g i = j), dg p w i : ℕ) : ℤ) * (p : ℤ) ^ (j : ℕ) = _
      push_cast
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl (fun i hi => ?_)
      rw [(Finset.mem_filter.1 hi).2]
    have e2 : (w : ℤ) = ∑ i ∈ range k, (dg p w i : ℤ) * (p : ℤ) ^ i := by
      conv_lhs => rw [eq_sum_dg p w k (by omega)]
      push_cast; rfl
    rw [e1, e2, ← Finset.sum_sub_distrib]
    refine Finset.dvd_sum (fun i _ => ?_)
    have hpi : (p : ℤ) ^ i = ((p : ℤ) ^ s) ^ (i / s) * (p : ℤ) ^ (i % s) := by
      rw [← pow_mul, ← pow_add, Nat.div_add_mod]
    have e3 : (dg p w i : ℤ) * (p : ℤ) ^ ((g i : Fin s) : ℕ) - (dg p w i : ℤ) * (p : ℤ) ^ i =
        -((dg p w i : ℤ) * (p : ℤ) ^ (i % s) * (((p : ℤ) ^ s) ^ (i / s) - 1 ^ (i / s))) := by
      rw [show ((g i : Fin s) : ℕ) = i % s from rfl, hpi, one_pow]; ring
    rw [e3, dvd_neg]
    have h4 : ((p ^ s - 1 : ℕ) : ℤ) = (p : ℤ) ^ s - 1 := by
      push_cast [Nat.one_le_pow _ _ hp.out.pos]; ring
    rw [h4]
    exact Dvd.dvd.mul_left (sub_dvd_pow_sub_pow _ _ _) _
  have hvr : vr (p := p) (k := s) (Wv p D) = p ^ s - 1 := by
    apply eq_of_dvd_Icc (p := p) (k := s) _ _ (vr_mem _)
    · rw [Finset.mem_Icc]; have : 1 < p ^ s := Fact.out; omega
    · have h1 := vr_dvd (p := p) (k := s) (Wv p D) (Wv_pos (p := p) D hD)
      have h3 : ((p ^ s - 1 : ℕ) : ℤ) ∣ (w : ℤ) := by exact_mod_cast hdvd
      have : ((vr (p := p) (k := s) (Wv p D) : ℕ) : ℤ) - ((p ^ s - 1 : ℕ) : ℤ) =
          (((vr (p := p) (k := s) (Wv p D) : ℕ) : ℤ) - (Wv p D : ℤ)) + ((Wv p D : ℤ) - w) + (w : ℤ) -
            ((p ^ s - 1 : ℕ) : ℤ) := by ring
      rw [this]
      exact dvd_sub (dvd_add (dvd_add h1 hWD) h3) dvd_rfl
  rw [hvr, dsum_pow_sub_one, hSv] at h2
  omega

end DigitAux
end SpherePack
