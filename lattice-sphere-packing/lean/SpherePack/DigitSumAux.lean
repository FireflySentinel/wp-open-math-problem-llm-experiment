import Mathlib

/-!
# Digit sums: the summation operator, symmetry and log-concavity of the counting function

`S p k Φ = ∑_{u < p^k} Φ(σ(u))` with `σ` the base-`p` digit sum; `G p k s = #{u < p^k : σ(u) ≤ s}`.
`G` satisfies `G(s-1) G(s+1) ≤ G(s)²`: its Toeplitz kernel is TP2, being a product of interval kernels
(2×2 Cauchy–Binet).
-/

open Finset Real
noncomputable section
namespace SpherePack
namespace DigitSumAux

/-- base-`p` digit sum -/
def sig (p u : ℕ) : ℕ := (Nat.digits p u).sum

lemma sig_eq (p n : ℕ) (hp : 2 ≤ p) : sig p n = n % p + sig p (n / p) := by
  unfold sig
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [Nat.digits_def' (by omega) hn]; simp

lemma sig_cons (p d u : ℕ) (hp : 2 ≤ p) (hd : d < p) : sig p (d + p * u) = d + sig p u := by
  rw [sig_eq p _ hp]
  have h1 : (d + p * u) % p = d := by
    rw [Nat.add_mul_mod_self_left]; exact Nat.mod_eq_of_lt hd
  have h2 : (d + p * u) / p = u := by
    rw [Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hd]; simp
  rw [h1, h2]

lemma sum_range_mul (f : ℕ → ℝ) (a b : ℕ) :
    ∑ u ∈ range (a * b), f u = ∑ i ∈ range b, ∑ j ∈ range a, f (j + a * i) := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Nat.mul_succ, sum_range_add, ih, sum_range_succ]
    congr 1; apply sum_congr rfl; intro j _; ring_nf

/-- `S_k Φ = ∑_{u < p^k} Φ(σ(u))` -/
def S (p k : ℕ) (Φ : ℤ → ℝ) : ℝ := ∑ u ∈ range (p ^ k), Φ (sig p u)

lemma S_zero (p : ℕ) (Φ : ℤ → ℝ) : S p 0 Φ = Φ 0 := by simp [S, sig]

lemma S_succ (p k : ℕ) (hp : 2 ≤ p) (Φ : ℤ → ℝ) :
    S p (k + 1) Φ = ∑ d ∈ range p, S p k (fun t => Φ (d + t)) := by
  unfold S
  rw [pow_succ, mul_comm, sum_range_mul, sum_comm]
  apply sum_congr rfl; intro d hd
  apply sum_congr rfl; intro u _
  rw [sig_cons p d u hp (mem_range.1 hd)]; push_cast; rfl

lemma S_mono (p k : ℕ) {Φ Ψ : ℤ → ℝ} (h : ∀ t, Φ t ≤ Ψ t) : S p k Φ ≤ S p k Ψ :=
  sum_le_sum (fun u _ => h _)

lemma S_add (p k : ℕ) (Φ Ψ : ℤ → ℝ) : S p k (fun t => Φ t + Ψ t) = S p k Φ + S p k Ψ := by
  unfold S; rw [sum_add_distrib]

lemma S_smul (p k : ℕ) (a : ℝ) (Φ : ℤ → ℝ) : S p k (fun t => a * Φ t) = a * S p k Φ := by
  unfold S; rw [mul_sum]

lemma S_const (p k : ℕ) (a : ℝ) : S p k (fun _ => a) = (p : ℝ) ^ k * a := by
  unfold S; rw [sum_const, card_range, nsmul_eq_mul]; push_cast; ring

lemma S_nonneg (p k : ℕ) {Φ : ℤ → ℝ} (h : ∀ t, 0 ≤ Φ t) : 0 ≤ S p k Φ :=
  sum_nonneg (fun u _ => h _)

/-- splitting the digits into two blocks -/
lemma S_split (p : ℕ) (hp : 2 ≤ p) (a b : ℕ) (Φ : ℤ → ℝ) :
    S p (a + b) Φ = S p a (fun t₁ => S p b (fun t₂ => Φ (t₁ + t₂))) := by
  induction a generalizing Φ with
  | zero => rw [zero_add, S_zero]; simp
  | succ a ih =>
    rw [show a + 1 + b = (a + b) + 1 by ring, S_succ p _ hp, S_succ p _ hp]
    apply sum_congr rfl; intro d _
    rw [ih]
    congr 1; funext t₁; congr 1; funext t₂; ring_nf

/-- the digit complement `u ↦ p^k - 1 - u` reflects `σ` -/
lemma S_reflect (p : ℕ) (hp : 2 ≤ p) (k : ℕ) (Φ : ℤ → ℝ) :
    S p k Φ = S p k (fun t => Φ (k * ((p : ℤ) - 1) - t)) := by
  induction k generalizing Φ with
  | zero => rw [S_zero, S_zero]; simp
  | succ k ih =>
    rw [S_succ p _ hp, S_succ p _ hp]
    have h1 : ∀ d ∈ range p, S p k (fun t => Φ (d + t)) =
        S p k (fun t => Φ (d + (k * ((p : ℤ) - 1) - t))) := fun d _ => ih _
    rw [sum_congr rfl h1, ← sum_range_reflect]
    apply sum_congr rfl; intro d hd
    have hd' := mem_range.1 hd
    congr 1; funext t; congr 1
    push_cast [show d ≤ p - 1 by omega, show 1 ≤ p by omega]
    ring

/-! ### The counting function -/

/-- `G p k s = #{u < p^k : σ(u) ≤ s}` -/
def G (p k : ℕ) (s : ℤ) : ℝ := S p k (fun t => if t ≤ s then 1 else 0)

lemma G_zero (p : ℕ) (s : ℤ) : G p 0 s = if 0 ≤ s then 1 else 0 := by
  unfold G; rw [S_zero]

lemma G_succ (p k : ℕ) (hp : 2 ≤ p) (s : ℤ) : G p (k + 1) s = ∑ d ∈ range p, G p k (s - d) := by
  unfold G; rw [S_succ p _ hp]
  apply sum_congr rfl; intro d _
  congr 1; funext t
  congr 1; apply propext; constructor <;> intro h <;> linarith

lemma G_nonneg (p k : ℕ) (s : ℤ) : 0 ≤ G p k s := S_nonneg p k (fun t => by split_ifs <;> norm_num)

lemma G_mono (p k : ℕ) {s s' : ℤ} (h : s ≤ s') : G p k s ≤ G p k s' :=
  S_mono p k (fun t => by split_ifs with h1 h2 <;> first | (exfalso; omega) | norm_num)

lemma G_neg (p k : ℕ) {s : ℤ} (hs : s < 0) : G p k s = 0 := by
  unfold G S
  apply sum_eq_zero; intro u _
  show (if ((sig p u : ℕ) : ℤ) ≤ s then (1 : ℝ) else 0) = 0
  rw [if_neg]; omega

lemma G_le (p k : ℕ) (s : ℤ) : G p k s ≤ (p : ℝ) ^ k := by
  calc G p k s ≤ S p k (fun _ => 1) := S_mono p k (fun t => by split_ifs <;> norm_num)
    _ = (p : ℝ) ^ k := by rw [S_const]; ring

lemma G_pos (p k : ℕ) (hp : 2 ≤ p) {s : ℤ} (hs : 0 ≤ s) : 1 ≤ G p k s := by
  unfold G S
  have h0 : 0 ∈ range (p ^ k) := mem_range.2 (pow_pos (by omega) _)
  have := single_le_sum (f := fun u => if (sig p u : ℤ) ≤ s then (1 : ℝ) else 0)
    (fun u _ => by split_ifs <;> norm_num) h0
  simp only [sig, Nat.digits_zero, List.sum_nil, Nat.cast_zero, if_pos hs] at this
  exact this

/-- symmetry: `G(s) + G(k(p-1) - s - 1) = p^k` -/
lemma G_symm (p k : ℕ) (hp : 2 ≤ p) (s : ℤ) :
    G p k s + G p k (k * ((p : ℤ) - 1) - s - 1) = (p : ℝ) ^ k := by
  have h1 : G p k (k * ((p : ℤ) - 1) - s - 1) = S p k (fun t => if s + 1 ≤ t then 1 else 0) := by
    unfold G; rw [S_reflect p hp k]
    congr 1; funext t
    congr 1; apply propext; constructor <;> intro h <;> linarith
  rw [h1]; unfold G
  rw [← S_add]
  have : (fun t : ℤ => (if t ≤ s then (1 : ℝ) else 0) + (if s + 1 ≤ t then 1 else 0)) = fun _ => 1 := by
    funext t; split_ifs <;> first | (exfalso; omega) | norm_num
  rw [this, S_const]; ring

lemma G_half (p k : ℕ) (hp : 2 ≤ p) (s : ℤ) (hs : k * ((p : ℤ) - 1) ≤ 2 * s + 1) :
    (p : ℝ) ^ k / 2 ≤ G p k s := by
  have h1 := G_symm p k hp s
  have h2 : G p k (k * ((p : ℤ) - 1) - s - 1) ≤ G p k s := G_mono p k (by linarith)
  linarith

/-! ### TP2 and log-concavity -/

lemma window_sum (p : ℕ) (hp : 1 ≤ p) (f : ℤ → ℝ) (r L R : ℤ) (hL : L ≤ r - (p - 1)) (hR : r ≤ R) :
    ∑ l ∈ Icc L R, (if r - ((p : ℤ) - 1) ≤ l ∧ l ≤ r then f l else 0) =
      ∑ d ∈ range p, f (r - d) := by
  rw [← sum_filter]
  have hfil : (Icc L R).filter (fun l => r - ((p : ℤ) - 1) ≤ l ∧ l ≤ r) = Icc (r - ((p : ℤ) - 1)) r := by
    ext l; simp only [mem_filter, mem_Icc]; constructor
    · rintro ⟨_, h⟩; exact h
    · rintro h; exact ⟨⟨by omega, by omega⟩, h⟩
  rw [hfil]
  apply Finset.sum_nbij' (fun l => (r - l).toNat) (fun d => r - d)
  · intro l hl; rw [mem_Icc] at hl; rw [mem_range]; omega
  · intro d hd; rw [mem_range] at hd; rw [mem_Icc]; omega
  · intro l hl; rw [mem_Icc] at hl; simp; omega
  · intro d hd; simp
  · intro l hl; rw [mem_Icc] at hl
    congr 1; omega

/-- the Toeplitz kernel of `G p k` is TP2 -/
theorem G_TP2 (p : ℕ) (hp : 2 ≤ p) (k : ℕ) :
    ∀ i i' j j' : ℤ, i ≤ i' → j ≤ j' → G p k (i - j') * G p k (i' - j) ≤ G p k (i - j) * G p k (i' - j') := by
  induction k with
  | zero =>
    intro i i' j j' hi hj
    simp only [G_zero]
    split_ifs <;> first | (exfalso; omega) | norm_num
  | succ k ih =>
    intro i i' j j' hi hj
    set W := Icc (i - ((p : ℤ) - 1)) i' with hW
    set D : ℤ → ℤ → ℝ := fun r l => if r - ((p : ℤ) - 1) ≤ l ∧ l ≤ r then 1 else 0 with hD
    have hrep : ∀ r : ℤ, i ≤ r → r ≤ i' → ∀ jj : ℤ,
        G p (k + 1) (r - jj) = ∑ l ∈ W, D r l * G p k (l - jj) := by
      intro r hr1 hr2 jj
      rw [G_succ p k hp]
      have := window_sum p (by omega) (fun l => G p k (l - jj)) r (i - ((p : ℤ) - 1)) i' (by omega) hr2
      calc ∑ d ∈ range p, G p k (r - jj - d) = ∑ d ∈ range p, G p k (r - d - jj) := by
            apply sum_congr rfl; intro d _; congr 1; ring
        _ = _ := this.symm
        _ = ∑ l ∈ W, D r l * G p k (l - jj) := by
            apply sum_congr rfl; intro l _
            simp only [hD]; split_ifs <;> simp
    rw [hrep i le_rfl hi j', hrep i' hi le_rfl j, hrep i le_rfl hi j, hrep i' hi le_rfl j']
    -- 2×2 Cauchy–Binet
    set a : ℤ → ℝ := fun l => D i l
    set a' : ℤ → ℝ := fun l => D i' l
    set b : ℤ → ℝ := fun l => G p k (l - j)
    set b' : ℤ → ℝ := fun l => G p k (l - j')
    have hDTP : ∀ l l', l ≤ l' → D i l' * D i' l ≤ D i l * D i' l' := by
      intro l l' hl
      simp only [hD]; split_ifs <;> first | (exfalso; omega) | norm_num
    have hD0 : ∀ r l, 0 ≤ D r l := fun r l => by simp only [hD]; split_ifs <;> norm_num
    have hterm : ∀ l l', 0 ≤ (a l * a' l' - a l' * a' l) * (b l * b' l' - b' l * b l') := by
      intro l l'
      rcases le_total l l' with h | h
      · apply mul_nonneg
        · have := hDTP l l' h; simp only [a, a']; linarith
        · have := ih l l' j j' h hj; simp only [b, b']; linarith
      · apply mul_nonneg_of_nonpos_of_nonpos
        · have := hDTP l' l h; simp only [a, a']; linarith
        · have := ih l' l j j' h hj; simp only [b, b']; linarith
    have hexp : (∑ l ∈ W, a l * b l) * (∑ l ∈ W, a' l * b' l) -
        (∑ l ∈ W, a l * b' l) * (∑ l ∈ W, a' l * b l) =
        ∑ l ∈ W, ∑ l' ∈ W, a l * a' l' * (b l * b' l' - b' l * b l') := by
      rw [sum_mul_sum, sum_mul_sum, ← sum_sub_distrib]
      apply sum_congr rfl; intro l _
      rw [← sum_sub_distrib]
      apply sum_congr rfl; intro l' _
      ring
    have hsym : ∑ l ∈ W, ∑ l' ∈ W, a l * a' l' * (b l * b' l' - b' l * b l') =
        ∑ l ∈ W, ∑ l' ∈ W, (-(a l' * a' l * (b l * b' l' - b' l * b l'))) := by
      rw [sum_comm]
      apply sum_congr rfl; intro l _; apply sum_congr rfl; intro l' _; ring
    have h2 : 0 ≤ 2 * ∑ l ∈ W, ∑ l' ∈ W, a l * a' l' * (b l * b' l' - b' l * b l') := by
      rw [two_mul]
      nth_rewrite 2 [hsym]
      rw [← sum_add_distrib]
      apply sum_nonneg; intro l _
      rw [← sum_add_distrib]
      apply sum_nonneg; intro l' _
      have e : a l * a' l' * (b l * b' l' - b' l * b l') + -(a l' * a' l * (b l * b' l' - b' l * b l')) =
          (a l * a' l' - a l' * a' l) * (b l * b' l' - b' l * b l') := by ring
      rw [e]; exact hterm l l'
    have : 0 ≤ (∑ l ∈ W, a l * b l) * (∑ l ∈ W, a' l * b' l) -
        (∑ l ∈ W, a l * b' l) * (∑ l ∈ W, a' l * b l) := by rw [hexp]; linarith
    simp only [a, a', b, b'] at this ⊢
    linarith

/-- log-concavity of the counting function -/
theorem G_logconcave (p : ℕ) (hp : 2 ≤ p) (k : ℕ) (s : ℤ) :
    G p k (s - 1) * G p k (s + 1) ≤ G p k s ^ 2 := by
  have h := G_TP2 p hp k s (s + 1) 0 1 (by omega) (by omega)
  simp only [sub_zero] at h
  rw [show s + 1 - 1 = s by ring] at h
  rw [sq]; linarith

end DigitSumAux
end SpherePack
