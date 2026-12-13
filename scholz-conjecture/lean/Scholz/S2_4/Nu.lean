module

public import Scholz.Chain

@[expose] public section

/-!
# 二进制重量 ν 的基本性质

只用到 ν(x+y) ≤ ν(x)+ν(y)、ν(2^j x) = ν(x)、ν(2^n - 1) = n，以及 x < 2^M 时 ν(x) ≤ M。
-/

namespace Scholz

open Finset

lemma nu_zero : nu 0 = 0 := by simp [nu]

lemma nu_two_mul_add (k e : ℕ) (he : e < 2) : nu (2 * k + e) = nu k + e := by
  rcases Nat.eq_zero_or_pos (2 * k + e) with h | h
  · have hk : k = 0 := by omega
    have he0 : e = 0 := by omega
    subst hk; subst he0; simp [nu]
  · unfold nu
    rw [Nat.digits_def' (by norm_num : 1 < 2) h]
    have h1 : (2 * k + e) % 2 = e := by omega
    have h2 : (2 * k + e) / 2 = k := by omega
    rw [h1, h2, List.sum_cons]; ring

lemma nu_two_mul (k : ℕ) : nu (2 * k) = nu k := by
  have := nu_two_mul_add k 0 (by norm_num); simpa using this

lemma nu_two_pow_mul (j x : ℕ) : nu (2 ^ j * x) = nu x := by
  induction j with
  | zero => simp
  | succ i ih => rw [pow_succ, mul_comm (2 ^ i) 2, mul_assoc, nu_two_mul, ih]

lemma nu_add_le (x y : ℕ) : nu (x + y) ≤ nu x + nu y := by
  induction h : x + y using Nat.strong_induction_on generalizing x y with
  | _ s ih =>
    obtain ⟨x', ex, hex, rfl⟩ : ∃ x' ex, ex < 2 ∧ x = 2 * x' + ex := ⟨x / 2, x % 2, Nat.mod_lt _ (by norm_num), by omega⟩
    obtain ⟨y', ey, hey, rfl⟩ : ∃ y' ey, ey < 2 ∧ y = 2 * y' + ey := ⟨y / 2, y % 2, Nat.mod_lt _ (by norm_num), by omega⟩
    rw [← h, nu_two_mul_add x' ex hex, nu_two_mul_add y' ey hey]
    by_cases hs : s = 0
    · have : x' = 0 ∧ ex = 0 ∧ y' = 0 ∧ ey = 0 := by omega
      obtain ⟨rfl, rfl, rfl, rfl⟩ := this; simp [nu]
    by_cases hc : ex + ey < 2
    · have heq : 2 * x' + ex + (2 * y' + ey) = 2 * (x' + y') + (ex + ey) := by ring
      rw [heq, nu_two_mul_add _ _ hc]
      have := ih (x' + y') (by omega) x' y' rfl
      omega
    · have hex1 : ex = 1 := by omega
      have hey1 : ey = 1 := by omega
      subst hex1; subst hey1
      have heq : 2 * x' + 1 + (2 * y' + 1) = 2 * (x' + (y' + 1)) + 0 := by ring
      rw [heq, nu_two_mul_add _ _ (by norm_num)]
      have h1 := ih (x' + (y' + 1)) (by omega) x' (y' + 1) rfl
      have h2 := ih (y' + 1) (by omega) y' 1 rfl
      have h3 : nu 1 = 1 := by decide
      omega

lemma nu_sum_le {ι : Type*} (s : Finset ι) (f : ι → ℕ) :
    nu (∑ i ∈ s, f i) ≤ ∑ i ∈ s, nu (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [nu_zero]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact le_trans (nu_add_le _ _) (by omega)

lemma nu_le_of_lt_two_pow {x M : ℕ} (hx : x < 2 ^ M) : nu x ≤ M := by
  induction M generalizing x with
  | zero => have : x = 0 := by simpa using hx
            subst this; simp [nu_zero]
  | succ M ih =>
    obtain ⟨k, e, he, rfl⟩ : ∃ k e, e < 2 ∧ x = 2 * k + e := ⟨x / 2, x % 2, Nat.mod_lt _ (by norm_num), by omega⟩
    rw [nu_two_mul_add k e he]
    have : k < 2 ^ M := by rw [pow_succ] at hx; omega
    have := ih this; omega

lemma nu_le_of_le_two_pow {x M : ℕ} (hx : x ≤ 2 ^ M) : nu x ≤ M + 1 :=
  nu_le_of_lt_two_pow (lt_of_le_of_lt hx (by rw [pow_succ]; have := Nat.one_le_two_pow (n := M); omega))

lemma nu_two_pow_sub_one (n : ℕ) : nu (2 ^ n - 1) = n := by
  induction n with
  | zero => simp [nu_zero]
  | succ k ih =>
    have h : 2 ^ (k + 1) - 1 = 2 * (2 ^ k - 1) + 1 := by
      have := Nat.one_le_two_pow (n := k); rw [pow_succ]; omega
    rw [h, nu_two_mul_add _ _ (by norm_num), ih]

/-- 若 x = 2^e r 且 r ≤ 2^M，则 ν(x) ≤ M + 1。 -/
lemma nu_le_of_eq_two_pow_mul {x e r M : ℕ} (hx : x = 2 ^ e * r) (hr : r ≤ 2 ^ M) :
    nu x ≤ M + 1 := by
  rw [hx, nu_two_pow_mul]; exact nu_le_of_le_two_pow hr

end Scholz
