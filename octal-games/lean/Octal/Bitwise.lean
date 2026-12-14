/-!
# Bitwise and XOR helper lemmas for `Nat`

Elementary properties of bitwise XOR (`^^^`) and AND (`&&&`) on `Nat`, including:
* group/algebraic identities (`xor_cancel`, `xor_eq_iff`, `xor_eq_zero_iff`)
* block decomposition modulo powers of two (`xor_div_two_pow`, `xor_mod_two_pow`, `xor_block`)
* arithmetic relations (`xor_add_two_and`, `xor_le_add`, `xor_mod_two`)
* the Sprague–Grundy XOR descent lemma (`exists_lt_xor_of_lt`)
-/

namespace Octal.Bitwise

theorem xor_eq_iff (a b c : Nat) : a ^^^ b = c ↔ a = b ^^^ c := by
  constructor
  · intro h
    rw [← h, Nat.xor_comm a b, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
  · intro h
    rw [h, Nat.xor_comm b c, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]

theorem xor_eq_zero_iff (a b : Nat) : a ^^^ b = 0 ↔ a = b := by
  rw [xor_eq_iff, Nat.xor_zero]

theorem xor_cancel_left (a b : Nat) : a ^^^ (a ^^^ b) = b := by
  rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]

theorem xor_cancel_right (a b : Nat) : (a ^^^ b) ^^^ b = a := by
  rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]

theorem testBit_div_two_pow (x k i : Nat) :
    (x / 2 ^ k).testBit i = x.testBit (i + k) := by
  rw [← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight, Nat.add_comm]

theorem testBit_mod_two_pow (x k i : Nat) :
    (x % 2 ^ k).testBit i = (decide (i < k) && x.testBit i) := by
  rw [Nat.testBit_mod_two_pow]

theorem xor_div_two_pow (a b k : Nat) :
    (a ^^^ b) / 2 ^ k = (a / 2 ^ k) ^^^ (b / 2 ^ k) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [testBit_div_two_pow, Nat.testBit_xor, Nat.testBit_xor,
    testBit_div_two_pow, testBit_div_two_pow]

theorem xor_mod_two_pow (a b k : Nat) :
    (a ^^^ b) % 2 ^ k = (a % 2 ^ k) ^^^ (b % 2 ^ k) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [testBit_mod_two_pow, Nat.testBit_xor, Nat.testBit_xor,
    testBit_mod_two_pow, testBit_mod_two_pow]
  by_cases h : i < k <;> simp [h]

theorem xor_block {q₁ r₁ q₂ r₂ k : Nat} (hr₁ : r₁ < 2 ^ k) (hr₂ : r₂ < 2 ^ k) :
    (q₁ * 2 ^ k + r₁) ^^^ (q₂ * 2 ^ k + r₂) = (q₁ ^^^ q₂) * 2 ^ k + (r₁ ^^^ r₂) := by
  have hpos : 0 < 2 ^ k := Nat.two_pow_pos k
  have hdiv : ((q₁ * 2 ^ k + r₁) ^^^ (q₂ * 2 ^ k + r₂)) / 2 ^ k = q₁ ^^^ q₂ := by
    rw [xor_div_two_pow]
    have h1 : (q₁ * 2 ^ k + r₁) / 2 ^ k = q₁ := by
      rw [Nat.mul_comm, Nat.mul_add_div hpos, Nat.div_eq_of_lt hr₁, Nat.add_zero]
    have h2 : (q₂ * 2 ^ k + r₂) / 2 ^ k = q₂ := by
      rw [Nat.mul_comm, Nat.mul_add_div hpos, Nat.div_eq_of_lt hr₂, Nat.add_zero]
    rw [h1, h2]
  have hmod : ((q₁ * 2 ^ k + r₁) ^^^ (q₂ * 2 ^ k + r₂)) % 2 ^ k = r₁ ^^^ r₂ := by
    rw [xor_mod_two_pow]
    have h1 : (q₁ * 2 ^ k + r₁) % 2 ^ k = r₁ := by
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hr₁]
    have h2 : (q₂ * 2 ^ k + r₂) % 2 ^ k = r₂ := by
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hr₂]
    rw [h1, h2]
  have hdivmod := Nat.div_add_mod ((q₁ * 2 ^ k + r₁) ^^^ (q₂ * 2 ^ k + r₂)) (2 ^ k)
  rw [hdiv, hmod, Nat.mul_comm (2 ^ k)] at hdivmod
  exact hdivmod.symm

theorem xor_mul_two_pow_add {q r k : Nat} (hr : r < 2 ^ k) :
    (q * 2 ^ k) ^^^ r = q * 2 ^ k + r := by
  have h := xor_block (q₁ := q) (r₁ := 0) (q₂ := 0) (r₂ := r) (k := k) (Nat.two_pow_pos k) hr
  simpa using h

theorem xor_add_two_and (a b : Nat) : (a ^^^ b) + 2 * (a &&& b) = a + b := by
  induction a using Nat.strongRecOn generalizing b with
  | ind a ih =>
    by_cases ha : a = 0
    · subst ha; simp
    by_cases hb : b = 0
    · subst hb; simp
    have ha_lt : a / 2 < a := Nat.div_lt_self (Nat.pos_of_ne_zero ha) (by decide)
    have hrec := ih (a / 2) ha_lt (b / 2)
    have hxor_div : (a ^^^ b) / 2 = (a / 2) ^^^ (b / 2) := by
      simpa using xor_div_two_pow a b 1
    have hand_div : (a &&& b) / 2 = (a / 2) &&& (b / 2) := by
      apply Nat.eq_of_testBit_eq
      intro i
      have h1 := testBit_div_two_pow (a &&& b) 1 i
      have h2 := testBit_div_two_pow a 1 i
      have h3 := testBit_div_two_pow b 1 i
      simp only [Nat.pow_one, Nat.testBit_and] at h1 h2 h3 ⊢
      rw [h1, h2, h3]
    have hxor_mod : (a ^^^ b) % 2 = (a % 2) ^^^ (b % 2) := by
      simpa using xor_mod_two_pow a b 1
    have hand_mod : (a &&& b) % 2 = (a % 2) &&& (b % 2) := by
      apply Nat.eq_of_testBit_eq
      intro i
      cases i with
      | zero => simp [Nat.testBit_zero]
      | succ j =>
        have hlt1 : (a &&& b) % 2 < 2 ^ 1 := Nat.mod_lt _ (by decide)
        have hlt2 : ((a % 2) &&& (b % 2)) < 2 ^ 1 := by
          have : a % 2 < 2 := Nat.mod_lt _ (by decide)
          have : b % 2 < 2 := Nat.mod_lt _ (by decide)
          exact Nat.bitwise_lt_two_pow (n := 1) (by omega) (by omega)
        rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hlt1 (Nat.pow_le_pow_right (by decide) (Nat.succ_le_succ (Nat.zero_le j))))]
        rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hlt2 (Nat.pow_le_pow_right (by decide) (Nat.succ_le_succ (Nat.zero_le j))))]
    have hbit : ((a % 2) ^^^ (b % 2)) + 2 * ((a % 2) &&& (b % 2)) = a % 2 + b % 2 := by
      have h1 : a % 2 = 0 ∨ a % 2 = 1 := by omega
      have h2 : b % 2 = 0 ∨ b % 2 = 1 := by omega
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> simp [h1, h2]
    have hda := Nat.div_add_mod a 2
    have hdb := Nat.div_add_mod b 2
    have hdx := Nat.div_add_mod (a ^^^ b) 2
    have hdand := Nat.div_add_mod (a &&& b) 2
    omega

theorem xor_le_add (a b : Nat) : a ^^^ b ≤ a + b := by
  have h := xor_add_two_and a b
  omega

theorem xor_mod_two (a b : Nat) : (a ^^^ b) % 2 = (a + b) % 2 := by
  have h := xor_add_two_and a b
  omega

theorem and_eq_zero_of_lt_two_pow_mul {q r k : Nat} (hr : r < 2 ^ k) :
    (q * 2 ^ k) &&& r = 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, Nat.zero_testBit]
  by_cases hi : i < k
  · have hq : (q * 2 ^ k).testBit i = false := by
      rw [Nat.mul_comm, Nat.testBit_two_pow_mul]
      simp [Nat.not_le.mpr hi]
    simp [hq]
  · have hr' : r.testBit i = false := by
      apply Nat.testBit_lt_two_pow
      exact Nat.lt_of_lt_of_le hr (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt hi))
    simp [hr']

theorem xor_eq_add_of_and_eq_zero {a b : Nat} (h : a &&& b = 0) : a ^^^ b = a + b := by
  have := xor_add_two_and a b
  omega

theorem xor_lt_of_same_div_two_pow {a b k : Nat} (h : a / 2 ^ k = b / 2 ^ k) :
    a ^^^ b < 2 ^ k := by
  have hdiv : (a ^^^ b) / 2 ^ k = 0 := by
    rw [xor_div_two_pow, h, Nat.xor_self]
  have hpos : 0 < 2 ^ k := Nat.two_pow_pos k
  have hmod := Nat.mod_lt (a ^^^ b) hpos
  have hdm := Nat.div_add_mod (a ^^^ b) (2 ^ k)
  rw [hdiv, Nat.mul_zero, Nat.zero_add] at hdm
  omega

theorem xor_lt_of_div_two_pow_eq_zero {a b k : Nat} (ha : a < 2 ^ k) (hb : b < 2 ^ k) :
    a ^^^ b < 2 ^ k :=
  Nat.xor_lt_two_pow ha hb

/-- Auxiliary lemma: if `x` and `y` agree on all bits above `k`, while `x` has bit `k` clear
and `y` has bit `k` set, then `x < y`. -/
theorem lt_of_testBit_highest_diff {x y k : Nat}
    (hx : x.testBit k = false) (hy : y.testBit k = true)
    (hhi : ∀ i > k, x.testBit i = y.testBit i) : x < y := by
  have hdiv_eq : x / 2 ^ (k + 1) = y / 2 ^ (k + 1) := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [testBit_div_two_pow, testBit_div_two_pow]
    exact hhi (i + (k + 1)) (by omega)
  have hx_bit : (x / 2 ^ k) % 2 = 0 := by
    have htb : x.testBit k = decide ((x / 2 ^ k) % 2 = 1) := Nat.testBit_eq_decide_div_mod_eq
    rw [hx] at htb
    have hlt : (x / 2 ^ k) % 2 < 2 := Nat.mod_lt _ (by decide)
    by_cases h1 : (x / 2 ^ k) % 2 = 1
    · simp [h1] at htb
    · omega
  have hy_bit : (y / 2 ^ k) % 2 = 1 := by
    have htb : y.testBit k = decide ((y / 2 ^ k) % 2 = 1) := Nat.testBit_eq_decide_div_mod_eq
    rw [hy] at htb
    simpa using htb.symm
  have hpow : 2 ^ (k + 1) = 2 ^ k * 2 := by rw [Nat.pow_succ]
  have hx_div : x / 2 ^ k = 2 * (x / 2 ^ (k + 1)) + (x / 2 ^ k) % 2 := by
    rw [hpow, ← Nat.div_div_eq_div_mul]
    have := Nat.div_add_mod (x / 2 ^ k) 2
    omega
  have hy_div : y / 2 ^ k = 2 * (y / 2 ^ (k + 1)) + (y / 2 ^ k) % 2 := by
    rw [hpow, ← Nat.div_div_eq_div_mul]
    have := Nat.div_add_mod (y / 2 ^ k) 2
    omega
  have hdiv_lt : x / 2 ^ k < y / 2 ^ k := by omega
  have hpos : 0 < 2 ^ k := Nat.two_pow_pos k
  have hxm := Nat.div_add_mod x (2 ^ k)
  have hym := Nat.div_add_mod y (2 ^ k)
  have hxmod := Nat.mod_lt x hpos
  have hmul : 2 ^ k * (x / 2 ^ k) + 2 ^ k ≤ 2 ^ k * (y / 2 ^ k) := by
    simpa [Nat.mul_add] using Nat.mul_le_mul_left (2 ^ k) hdiv_lt
  omega

/-- Every positive natural number `d` has a highest set bit `k`. -/
theorem exists_highest_set_bit {d : Nat} (hd : d ≠ 0) :
    ∃ k, d.testBit k = true ∧ ∀ i > k, d.testBit i = false := by
  induction d using Nat.strongRecOn with
  | ind d ih =>
    by_cases h1 : d = 1
    · subst h1
      refine ⟨0, by decide, fun i hi => ?_⟩
      apply Nat.testBit_lt_two_pow
      have : 2 ≤ 2 ^ i := by
        simpa using Nat.pow_le_pow_right (n := 2) (by decide) hi
      omega
    · by_cases hdiv0 : d / 2 = 0
      · omega
      · have hlt : d / 2 < d := Nat.div_lt_self (Nat.pos_of_ne_zero hd) (by decide)
        obtain ⟨k, hk, hhi⟩ := ih (d / 2) hlt hdiv0
        refine ⟨k + 1, ?_, ?_⟩
        · rw [Nat.testBit_succ]; exact hk
        · intro i hi
          cases i with
          | zero => omega
          | succ j =>
            rw [Nat.testBit_succ]
            exact hhi j (by omega)

/-- **Sprague–Grundy XOR descent lemma**:
If `w < u ^^^ v`, then either `w ^^^ v < u` or `u ^^^ w < v`. -/
theorem xor_descent {u v w : Nat} (hw : w < u ^^^ v) :
    (w ^^^ v < u) ∨ (u ^^^ w < v) := by
  have hne : (u ^^^ v) ^^^ w ≠ 0 := by
    intro h0
    have := (xor_eq_zero_iff (u ^^^ v) w).mp h0
    omega
  obtain ⟨k, hk, hhi⟩ := exists_highest_set_bit hne
  have hagree : ∀ i > k, w.testBit i = (u ^^^ v).testBit i := by
    intro i hi
    have h0 := hhi i hi
    rw [Nat.testBit_xor] at h0
    cases h1 : (u ^^^ v).testBit i <;> cases h2 : w.testBit i <;> simp_all
  have hdiff : w.testBit k ≠ (u ^^^ v).testBit k := by
    rw [Nat.testBit_xor] at hk
    cases h1 : (u ^^^ v).testBit k <;> cases h2 : w.testBit k <;> simp_all
  have hw_false : w.testBit k = false := by
    cases hw_k : w.testBit k with
    | false => rfl
    | true =>
      have huv_false : (u ^^^ v).testBit k = false := by
        cases h : (u ^^^ v).testBit k <;> simp_all
      have hlt : u ^^^ v < w := lt_of_testBit_highest_diff huv_false hw_k (fun i hi => (hagree i hi).symm)
      omega
  have huv_true : (u ^^^ v).testBit k = true := by
    cases h : (u ^^^ v).testBit k <;> simp_all
  rw [Nat.testBit_xor] at huv_true
  cases hu_k : u.testBit k with
  | true =>
    left
    apply lt_of_testBit_highest_diff (k := k)
    · rw [Nat.testBit_xor, hw_false]
      cases hv_k : v.testBit k <;> simp_all
    · exact hu_k
    · intro i hi
      rw [Nat.testBit_xor, hagree i hi, Nat.testBit_xor]
      cases u.testBit i <;> cases v.testBit i <;> rfl
  | false =>
    right
    have hv_k : v.testBit k = true := by
      cases h : v.testBit k <;> simp_all
    apply lt_of_testBit_highest_diff (k := k)
    · rw [Nat.testBit_xor, hw_false, hu_k]; rfl
    · exact hv_k
    · intro i hi
      rw [Nat.testBit_xor, hagree i hi, Nat.testBit_xor]
      cases u.testBit i <;> cases v.testBit i <;> rfl

end Octal.Bitwise
