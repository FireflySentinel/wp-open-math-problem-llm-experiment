import Mathlib

/-!
# Base-p digits (for §2.3 of the proof with explicit constants)
-/

open Finset

noncomputable section
namespace SpherePack
namespace DigitAux

variable {p : ℕ}

/-- the j-th base-p digit -/
def dg (p n j : ℕ) : ℕ := n / p ^ j % p

/-- digit sum over the first k digits -/
def dsum (p k n : ℕ) : ℕ := ∑ j ∈ range k, dg p n j

lemma dg_lt (hp : 0 < p) (n j : ℕ) : dg p n j < p := Nat.mod_lt _ hp

lemma mod_pow_eq_sum (p n k : ℕ) : n % p ^ k = ∑ j ∈ range k, dg p n j * p ^ j := by
  induction k with
  | zero => simp [Nat.mod_one]
  | succ k ih =>
    rw [Nat.mod_pow_succ, ih, Finset.sum_range_succ]
    simp only [dg]; ring

lemma eq_sum_dg (p n k : ℕ) (hn : n < p ^ k) : n = ∑ j ∈ range k, dg p n j * p ^ j := by
  rw [← mod_pow_eq_sum, Nat.mod_eq_of_lt hn]

lemma sum_lt_pow (hp : 0 < p) (k : ℕ) (d : ℕ → ℕ) (hd : ∀ j < k, d j < p) :
    ∑ j ∈ range k, d j * p ^ j < p ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, pow_succ]
    have h1 := ih (fun j hj => hd j (by omega))
    have h2 : d k ≤ p - 1 := by have := hd k (by omega); omega
    have h3 : d k * p ^ k ≤ (p - 1) * p ^ k := Nat.mul_le_mul_right _ h2
    have h4 : (p - 1) * p ^ k + p ^ k = p ^ k * p := by
      rw [mul_comm (p ^ k) p, ← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hp]
    omega

/-- digits of ∑ d_j p^j with d_j < p -/
lemma dg_of_sum (hp : 0 < p) (k : ℕ) (d : ℕ → ℕ) (hd : ∀ j < k, d j < p) (i : ℕ) (hi : i < k) :
    dg p (∑ j ∈ range k, d j * p ^ j) i = d i := by
  induction k generalizing d i with
  | zero => omega
  | succ k ih =>
    rw [Finset.sum_range_succ']
    simp only [pow_zero, mul_one]
    have hs : ∑ j ∈ range k, d (j + 1) * p ^ (j + 1) = p * ∑ j ∈ range k, d (j + 1) * p ^ j := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun j _ => ?_); ring
    rw [hs]
    rcases i with _ | i
    · simp only [dg, pow_zero, Nat.div_one]
      rw [Nat.mul_add_mod]; exact Nat.mod_eq_of_lt (hd 0 (by omega))
    · simp only [dg] at ih ⊢
      rw [pow_succ', ← Nat.div_div_eq_div_mul]
      have : (p * ∑ j ∈ range k, d (j + 1) * p ^ j + d 0) / p = ∑ j ∈ range k, d (j + 1) * p ^ j := by
        rw [add_comm, Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt (hd 0 (by omega)), zero_add]
      rw [this]
      exact ih (fun j => d (j + 1)) (fun j hj => hd (j + 1) (by omega)) i (by omega)

lemma dsum_of_sum (hp : 0 < p) (k : ℕ) (d : ℕ → ℕ) (hd : ∀ j < k, d j < p) :
    dsum p k (∑ j ∈ range k, d j * p ^ j) = ∑ j ∈ range k, d j := by
  unfold dsum
  exact Finset.sum_congr rfl (fun i hi => dg_of_sum hp k d hd i (Finset.mem_range.1 hi))

lemma geom_digits (hp : 1 ≤ p) (k : ℕ) : ∑ j ∈ range k, (p - 1) * p ^ j = p ^ k - 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, pow_succ]
    have h1 : 1 ≤ p ^ k := Nat.one_le_pow _ _ hp
    have h2 : (p - 1) * p ^ k + p ^ k = p ^ k * p := by
      rw [mul_comm (p ^ k) p, ← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hp]
    omega

end DigitAux
end SpherePack
