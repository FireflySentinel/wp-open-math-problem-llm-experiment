import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.RingTheory.RootsOfUnity.Complex
import Lander.Group
import Lander.Statement

/-!
# Fourier Analysis on `G = C₉ × C₈³ × C₂⁵`

This module develops explicit character theory and Fourier inversion on `GAdd`:
- characters `charG : DualG → GAdd → ℂ` built from `ζ₉`, `ζ₈`, and `-1`;
- orthogonality (`sum_charG_right`, `sum_charG_left`) and restriction to `A` (`restrictA`);
- Formula (1): `fourier_canonicalPulse`;
- Section 2 spectral norm lemmas for the `L`, `N`, and `Q` packets;
- Section 5 difference-set criterion (`difference_set_of_flat_spectrum`).
-/

namespace Lander

noncomputable section

/-- Dual character index group `DualG = ZMod 9 × (Fin 3 → ZMod 8) × (Fin 5 → ZMod 2)`. -/
abbrev DualG : Type := GAdd

/-- Primitive 9th root of unity `ζ₉ = exp(2πi / 9)`. -/
def ζ₉ : ℂ := Complex.exp (2 * Real.pi * Complex.I / 9)

/-- Primitive 8th root of unity `ζ₈ = exp(2πi / 8)`. -/
def ζ₈ : ℂ := Complex.exp (2 * Real.pi * Complex.I / 8)

lemma isPrimitiveRoot_ζ₉ : IsPrimitiveRoot ζ₉ 9 :=
  Complex.isPrimitiveRoot_exp 9 (by norm_num)

lemma isPrimitiveRoot_ζ₈ : IsPrimitiveRoot ζ₈ 8 :=
  Complex.isPrimitiveRoot_exp 8 (by norm_num)

lemma isPrimitiveRoot_neg_one : IsPrimitiveRoot (-1 : ℂ) 2 := by
  rw [IsPrimitiveRoot.iff_def]
  refine ⟨by norm_num, ?_⟩
  intro l hl
  by_contra hndvd
  have hmod : l % 2 = 1 := by omega
  have hl' : l = 2 * (l / 2) + 1 := by omega
  rw [hl', pow_add, pow_mul] at hl
  norm_num at hl

lemma normSq_ζ₉ : Complex.normSq ζ₉ = 1 := by
  rw [Complex.normSq_eq_norm_sq]
  have h : ζ₉ = Complex.exp (((2 * Real.pi / 9 : ℝ) : ℂ) * Complex.I) := by
    simp only [ζ₉]; congr 1; push_cast; ring
  rw [h, Complex.norm_exp_ofReal_mul_I]
  norm_num

lemma normSq_ζ₈ : Complex.normSq ζ₈ = 1 := by
  rw [Complex.normSq_eq_norm_sq]
  have h : ζ₈ = Complex.exp (((2 * Real.pi / 8 : ℝ) : ℂ) * Complex.I) := by
    simp only [ζ₈]; congr 1; push_cast; ring
  rw [h, Complex.norm_exp_ofReal_mul_I]
  norm_num

lemma normSq_neg_one : Complex.normSq (-1 : ℂ) = 1 := by
  simp

lemma ζ₈_pow_four : ζ₈ ^ 4 = -1 := by
  have h8 : (ζ₈ ^ 4) ^ 2 = 1 := by
    rw [← pow_mul]
    exact isPrimitiveRoot_ζ₈.pow_eq_one
  rcases sq_eq_one_iff.mp h8 with h1 | hneg
  · exfalso
    have hdvd : 8 ∣ 4 := (isPrimitiveRoot_ζ₈.pow_eq_one_iff_dvd 4).mp h1
    omega
  · exact hneg

lemma mul_star_eq_normSq (z : ℂ) : z * star z = (Complex.normSq z : ℂ) := by
  simpa [Complex.star_def] using Complex.mul_conj z

lemma star_mul_eq_normSq (z : ℂ) : star z * z = (Complex.normSq z : ℂ) := by
  rw [mul_comm, mul_star_eq_normSq]

/-! ### Characters on `ZMod n` via a primitive `n`-th root of unity -/

/-- Value `ζ^(a.val)` for `a : ZMod n`. -/
def zmodPow {n : ℕ} (ζ : ℂ) (a : ZMod n) : ℂ := ζ ^ a.val

lemma pow_mod_eq {n : ℕ} {ζ : ℂ} (hζ : ζ ^ n = 1) (m : ℕ) : ζ ^ (m % n) = ζ ^ m := by
  conv_rhs => rw [← Nat.div_add_mod m n, pow_add, pow_mul, hζ, one_pow, one_mul]

lemma zmodPow_zero {n : ℕ} [NeZero n] (ζ : ℂ) : zmodPow ζ (0 : ZMod n) = 1 := by
  simp [zmodPow]

lemma zmodPow_add {n : ℕ} [NeZero n] {ζ : ℂ} (hζ : ζ ^ n = 1) (a b : ZMod n) :
    zmodPow ζ (a + b) = zmodPow ζ a * zmodPow ζ b := by
  simp only [zmodPow, ZMod.val_add, pow_mod_eq hζ, pow_add]

lemma zmodPow_nsmul {n : ℕ} [NeZero n] {ζ : ℂ} (hζ : ζ ^ n = 1) (k : ℕ) (a : ZMod n) :
    zmodPow ζ (k • a) = (zmodPow ζ a) ^ k := by
  induction k with
  | zero => simp [zmodPow_zero]
  | succ k ih =>
    rw [succ_nsmul, zmodPow_add hζ, ih, pow_succ]

lemma normSq_zmodPow {n : ℕ} {ζ : ℂ} (hζn : Complex.normSq ζ = 1) (a : ZMod n) :
    Complex.normSq (zmodPow ζ a) = 1 := by
  simp [zmodPow, map_pow, hζn]

lemma star_zmodPow {n : ℕ} [NeZero n] {ζ : ℂ} (hζ : ζ ^ n = 1) (hζn : Complex.normSq ζ = 1)
    (a : ZMod n) : star (zmodPow ζ a) = zmodPow ζ (-a) := by
  have h1 : star (zmodPow ζ a) * zmodPow ζ a = 1 := by
    rw [star_mul_eq_normSq, normSq_zmodPow hζn]
    simp
  have h2 : zmodPow ζ (-a) * zmodPow ζ a = 1 := by
    rw [← zmodPow_add hζ, neg_add_cancel, zmodPow_zero]
  have hne : zmodPow ζ a ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at h1
    exact zero_ne_one h1
  exact mul_right_cancel₀ hne (h1.trans h2.symm)

lemma sum_zmodPow {n : ℕ} [NeZero n] {ζ : ℂ} (hζ : IsPrimitiveRoot ζ n) (k : ZMod n) :
    (∑ a : ZMod n, zmodPow ζ (k * a)) = if k = 0 then (n : ℂ) else 0 := by
  by_cases hk : k = 0
  · subst hk
    simp [zmodPow, ZMod.card]
  · rw [ite_eq_right_iff.mpr (fun h => absurd h hk)]
    have hval_pos : 0 < k.val := Nat.pos_of_ne_zero (fun h => hk ((ZMod.val_eq_zero k).mp h))
    have hval_lt : k.val < n := ZMod.val_lt k
    have hne1 : zmodPow ζ k ≠ 1 := by
      intro h1
      have hdvd : n ∣ k.val := (hζ.pow_eq_one_iff_dvd k.val).mp h1
      exact absurd (Nat.le_of_dvd hval_pos hdvd) (not_le.mpr hval_lt)
    have hshift :
        zmodPow ζ k * (∑ a : ZMod n, zmodPow ζ (k * a)) = ∑ a : ZMod n, zmodPow ζ (k * a) := by
      rw [Finset.mul_sum]
      have h1 : ∀ a : ZMod n, zmodPow ζ k * zmodPow ζ (k * a) = zmodPow ζ (k * (a + 1)) := by
        intro a
        rw [← zmodPow_add hζ.pow_eq_one, mul_add, mul_one, add_comm]
      simp_rw [h1]
      exact Equiv.sum_comp (Equiv.addRight (1 : ZMod n)) (fun a => zmodPow ζ (k * a))
    have hmul : (zmodPow ζ k - 1) * (∑ a : ZMod n, zmodPow ζ (k * a)) = 0 := by
      rw [sub_mul, one_mul, hshift, sub_self]
    exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hne1)

/-! ### Characters on `GAdd` -/

/-- Explicit additive character `ψ ∈ DualG` evaluated at `x ∈ GAdd`. -/
def charG (ψ : DualG) (x : GAdd) : ℂ :=
  zmodPow ζ₉ (ψ.1 * x.1) *
  (∏ k : Fin 3, zmodPow ζ₈ (ψ.2.1 k * x.2.1 k)) *
  (∏ m : Fin 5, zmodPow (-1) (ψ.2.2 m * x.2.2 m))

lemma charG_comm (ψ x : GAdd) : charG ψ x = charG x ψ := by
  simp only [charG, mul_comm]

lemma charG_zero_right (ψ : DualG) : charG ψ 0 = 1 := by
  simp [charG, zmodPow_zero]

lemma charG_zero_left (x : GAdd) : charG 0 x = 1 := by
  rw [charG_comm, charG_zero_right]

lemma charG_add (ψ x y : GAdd) : charG ψ (x + y) = charG ψ x * charG ψ y := by
  simp only [charG, Prod.fst_add, Prod.snd_add, Pi.add_apply, mul_add,
    zmodPow_add isPrimitiveRoot_ζ₉.pow_eq_one,
    zmodPow_add isPrimitiveRoot_ζ₈.pow_eq_one,
    zmodPow_add isPrimitiveRoot_neg_one.pow_eq_one,
    Finset.prod_mul_distrib]
  ring

lemma charG_nsmul (ψ x : GAdd) (k : ℕ) : charG ψ (k • x) = (charG ψ x) ^ k := by
  induction k with
  | zero => simp [charG_zero_right]
  | succ k ih => rw [succ_nsmul, charG_add, ih, pow_succ]

lemma normSq_charG (ψ x : GAdd) : Complex.normSq (charG ψ x) = 1 := by
  simp only [charG, map_mul, map_prod,
    normSq_zmodPow normSq_ζ₉, normSq_zmodPow normSq_ζ₈, normSq_zmodPow normSq_neg_one,
    Finset.prod_const_one, mul_one]

lemma star_charG (ψ x : GAdd) : star (charG ψ x) = charG ψ (-x) := by
  simp only [charG, Prod.fst_neg, Prod.snd_neg, Pi.neg_apply, mul_neg, star_mul', star_prod,
    star_zmodPow isPrimitiveRoot_ζ₉.pow_eq_one normSq_ζ₉,
    star_zmodPow isPrimitiveRoot_ζ₈.pow_eq_one normSq_ζ₈,
    star_zmodPow isPrimitiveRoot_neg_one.pow_eq_one normSq_neg_one]

lemma charG_sub (ψ x y : GAdd) : charG ψ (x - y) = charG ψ x * star (charG ψ y) := by
  rw [sub_eq_add_neg, charG_add, star_charG]

lemma sum_charG_right (ψ : DualG) :
    (∑ x : GAdd, charG ψ x) = if ψ = 0 then (147456 : ℂ) else 0 := by
  have hfactor :
      (∑ x : GAdd, charG ψ x) =
        (∑ r : ZMod 9, zmodPow ζ₉ (ψ.1 * r)) *
        (∏ k : Fin 3, ∑ x : ZMod 8, zmodPow ζ₈ (ψ.2.1 k * x)) *
        (∏ m : Fin 5, ∑ y : ZMod 2, zmodPow (-1) (ψ.2.2 m * y)) := by
    simp only [charG]
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
    have hstep1 : ∀ (a : ZMod 9),
        (∑ b : Fin 3 → ZMod 8, ∑ c : Fin 5 → ZMod 2,
          zmodPow ζ₉ (ψ.1 * a) * (∏ k : Fin 3, zmodPow ζ₈ (ψ.2.1 k * b k)) *
            (∏ m : Fin 5, zmodPow (-1) (ψ.2.2 m * c m))) =
        zmodPow ζ₉ (ψ.1 * a) *
          (∑ b : Fin 3 → ZMod 8, ∏ k : Fin 3, zmodPow ζ₈ (ψ.2.1 k * b k)) *
          (∑ c : Fin 5 → ZMod 2, ∏ m : Fin 5, zmodPow (-1) (ψ.2.2 m * c m)) := by
      intro a
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
      rw [← Finset.mul_sum]
    simp_rw [hstep1, ← Finset.sum_mul]
    rw [Fintype.prod_sum, Fintype.prod_sum]
  rw [hfactor]
  simp_rw [sum_zmodPow isPrimitiveRoot_ζ₉, sum_zmodPow isPrimitiveRoot_ζ₈,
    sum_zmodPow isPrimitiveRoot_neg_one]
  by_cases hψ : ψ = 0
  · subst hψ
    simp only [Prod.fst_zero, Prod.snd_zero, Pi.zero_apply, ↓reduceIte,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    norm_num
  · rw [ite_eq_right_iff.mpr (fun h => absurd h hψ)]
    by_cases h1 : ψ.1 = 0
    · by_cases h2 : ∀ k : Fin 3, ψ.2.1 k = 0
      · have h3 : ∃ m : Fin 5, ψ.2.2 m ≠ 0 := by
          by_contra hall
          push Not at hall
          apply hψ
          exact Prod.ext h1 (Prod.ext (funext h2) (funext hall))
        rcases h3 with ⟨m, hm⟩
        have hp : (∏ i : Fin 5, if ψ.2.2 i = 0 then ((2 : ℕ) : ℂ) else 0) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ m) (by simp [hm])
        rw [hp, mul_zero]
      · push Not at h2
        rcases h2 with ⟨k, hk⟩
        have hp : (∏ i : Fin 3, if ψ.2.1 i = 0 then ((8 : ℕ) : ℂ) else 0) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ k) (by simp [hk])
        rw [hp, mul_zero, zero_mul]
    · rw [ite_eq_right_iff.mpr (fun h => absurd h h1), zero_mul, zero_mul]

lemma sum_charG_left (x : GAdd) :
    (∑ ψ : DualG, charG ψ x) = if x = 0 then (147456 : ℂ) else 0 := by
  simp_rw [charG_comm]
  exact sum_charG_right x

/-! ### Restriction of `charG` to `A` and Formula (1) -/

/-- Restriction `χ|_A` as a label `(τ, s) ∈ Fin 8 × Fin 32`. -/
def restrictA (ψ : DualG) : Label :=
  (uOfVec ψ.2.1, yOfVec ψ.2.2)

private lemma zmodPow_ζ₈_four (a : ZMod 8) (bh : Bool) :
    zmodPow ζ₈ (a * (if bh then 4 else 0)) =
      (signBool (a.val.testBit 0 && bh) : ℂ) := by
  cases bh
  · simp [zmodPow_zero, signBool]
  · simp only [↓reduceIte, Bool.and_true]
    have hmul : a * (4 : ZMod 8) = a.val • (4 : ZMod 8) := by
      rw [nsmul_eq_mul, ZMod.natCast_zmod_val]
    rw [hmul, zmodPow_nsmul isPrimitiveRoot_ζ₈.pow_eq_one]
    have h4 : zmodPow ζ₈ (4 : ZMod 8) = -1 := by
      change ζ₈ ^ (4 : ZMod 8).val = -1
      have hv : (4 : ZMod 8).val = 4 := rfl
      rw [hv]
      exact ζ₈_pow_four
    rw [h4]
    have hodd : a.val.testBit 0 = decide (a.val % 2 = 1) := by
      simp [Nat.testBit_zero]
    rw [hodd]
    by_cases h : a.val % 2 = 1
    · have ha : a.val = 2 * (a.val / 2) + 1 := by omega
      rw [decide_eq_true h, ha, pow_add, pow_mul]
      simp [signBool]
    · have ha : a.val = 2 * (a.val / 2) := by omega
      rw [decide_eq_false h, ha, pow_mul]
      simp [signBool]

private lemma zmodPow_neg_one_y (a : ZMod 2) (by_ : Bool) :
    zmodPow (-1) (a * (if by_ then 1 else 0)) =
      (signBool (decide (a = 1) && by_) : ℂ) := by
  cases by_
  · simp [zmodPow_zero, signBool]
  · fin_cases a
    · change (-1 : ℂ) ^ ((0 : ZMod 2) * 1).val = (signBool (decide ((0 : ZMod 2) = 1) && true) : ℂ)
      have hv : ((0 : ZMod 2) * 1).val = 0 := rfl
      rw [hv]; norm_num [signBool]
    · change (-1 : ℂ) ^ ((1 : ZMod 2) * 1).val = (signBool (decide ((1 : ZMod 2) = 1) && true) : ℂ)
      have hv : ((1 : ZMod 2) * 1).val = 1 := rfl
      rw [hv]; norm_num [signBool]

private lemma fin8_uOfVec_testBit (x : Fin 3 → ZMod 8) :
    (uOfVec x).val.testBit 0 = (x 0).val.testBit 0 ∧
    (uOfVec x).val.testBit 1 = (x 1).val.testBit 0 ∧
    (uOfVec x).val.testBit 2 = (x 2).val.testBit 0 := by
  dsimp only [uOfVec]
  generalize (x 0).val.testBit 0 = b0
  generalize (x 1).val.testBit 0 = b1
  generalize (x 2).val.testBit 0 = b2
  cases b0 <;> cases b1 <;> cases b2 <;> decide

private lemma fin32_yOfVec_testBit (y : Fin 5 → ZMod 2) :
    (yOfVec y).val.testBit 0 = decide (y 0 = 1) ∧
    (yOfVec y).val.testBit 1 = decide (y 1 = 1) ∧
    (yOfVec y).val.testBit 2 = decide (y 2 = 1) ∧
    (yOfVec y).val.testBit 3 = decide (y 3 = 1) ∧
    (yOfVec y).val.testBit 4 = decide (y 4 = 1) := by
  dsimp only [yOfVec]
  generalize decide (y 0 = 1) = b0
  generalize decide (y 1 = 1) = b1
  generalize decide (y 2 = 1) = b2
  generalize decide (y 3 = 1) = b3
  generalize decide (y 4 = 1) = b4
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> decide

/-- Evaluating `charG ψ` on an element `(0, 4h, y) ∈ A` recovers `charA (restrictA ψ) (h, y)`. -/
lemma charG_offset (ψ : DualG) (a : Offset) :
    charG ψ (0, offsetVec a.1, yVec a.2) = (charA (restrictA ψ) a : ℂ) := by
  rcases a with ⟨h, y⟩
  have hu := fin8_uOfVec_testBit ψ.2.1
  have hy := fin32_yOfVec_testBit ψ.2.2
  simp only [charG, mul_zero, zmodPow_zero, one_mul, offsetVec, yVec]
  simp_rw [zmodPow_ζ₈_four, zmodPow_neg_one_y]
  simp only [Fin.prod_univ_three, Fin.prod_univ_five, Fin.val_zero, Fin.val_one, Fin.val_two]
  change ((signBool ((ψ.2.1 0).val.testBit 0 && h.val.testBit 0) : ℂ) *
      (signBool ((ψ.2.1 1).val.testBit 0 && h.val.testBit 1) : ℂ) *
      (signBool ((ψ.2.1 2).val.testBit 0 && h.val.testBit 2) : ℂ)) *
      ((signBool (decide (ψ.2.2 0 = 1) && y.val.testBit 0) : ℂ) *
      (signBool (decide (ψ.2.2 1 = 1) && y.val.testBit 1) : ℂ) *
      (signBool (decide (ψ.2.2 2 = 1) && y.val.testBit 2) : ℂ) *
      (signBool (decide (ψ.2.2 3 = 1) && y.val.testBit 3) : ℂ) *
      (signBool (decide (ψ.2.2 4 = 1) && y.val.testBit 4) : ℂ)) =
      (charA (restrictA ψ) (h, y) : ℂ)
  rw [← hu.1, ← hu.2.1, ← hu.2.2, ← hy.1, ← hy.2.1, ← hy.2.2.1, ← hy.2.2.2.1, ← hy.2.2.2.2]
  norm_cast
  simp only [charA, restrictA, dot3, dot5, signBool_xor]
  ring

lemma charG_offsetVec (ψ : DualG) (h : Fin 8) :
    charG ψ (0, offsetVec h, 0) = (signBool (dot3 (restrictA ψ).1 h) : ℂ) := by
  have h1 := charG_offset ψ (h, 0)
  rw [yVec_zero] at h1
  rw [h1]
  simp [charA, dot5, signBool]

private lemma exists_dot3_true : ∀ τ : Fin 8, τ ≠ 0 → ∃ h : Fin 8, dot3 τ h = true := by
  decide

private lemma exists_dot5_true : ∀ s : Fin 32, s ≠ 0 → ∃ y : Fin 32, dot5 s y = true := by
  decide

private lemma exists_offset_neg_of_ne_zero {μ : Label} (hμ : μ ≠ (0, 0)) :
    ∃ a : Offset, charA μ a = -1 := by
  rcases μ with ⟨τ, s⟩
  by_cases hτ : τ ≠ 0
  · rcases exists_dot3_true τ hτ with ⟨h, hh⟩
    exact ⟨(h, 0), by simp [charA, hh, dot5, signBool]⟩
  · push Not at hτ
    have hs : s ≠ 0 := fun hs0 => hμ (Prod.ext hτ hs0)
    rcases exists_dot5_true s hs with ⟨y, hy⟩
    exact ⟨(0, y), by simp [charA, hτ, dot3_zero_left, hy, signBool]⟩

private lemma eq_of_nat_xor_eq_zero {a b : ℕ} (h : a ^^^ b = 0) : a = b := by
  apply Nat.eq_of_testBit_eq
  intro i
  have hi : (a ^^^ b).testBit i = false := by rw [h]; simp
  rw [Nat.testBit_xor] at hi
  cases ha : a.testBit i <;> cases hb : b.testBit i <;> simp_all

/-- Orthogonality of characters on `A` (size 256). -/
lemma sum_charA_mul (μ ν : Label) :
    (∑ a : Offset, (charA μ a : ℂ) * (charA ν a : ℂ)) = if ν = μ then 256 else 0 := by
  have hmul : ∀ a : Offset, (charA μ a : ℂ) * (charA ν a : ℂ) = (charA (xorLabel μ ν) a : ℂ) := by
    intro a; norm_cast; exact (charA_xor_left μ ν a).symm
  simp_rw [hmul]
  by_cases h : ν = μ
  · subst h
    have h0 : xorLabel ν ν = (0, 0) := by
      ext <;> simp [xorLabel, xor8, xor32]
    rw [ite_eq_left_iff.mpr (fun h => absurd rfl h), h0]
    simp only [charA_zero_left, Int.cast_one, Finset.sum_const, Finset.card_univ,
      Fintype.card_prod, Fintype.card_fin]
    norm_num
  · rw [ite_eq_right_iff.mpr (fun h' => absurd h' h)]
    have hne : xorLabel μ ν ≠ (0, 0) := by
      intro h0
      apply h
      rcases μ with ⟨τ₁, s₁⟩; rcases ν with ⟨τ₂, s₂⟩
      have h1 : τ₁.val ^^^ τ₂.val = 0 := congrArg (fun p : Label => p.1.val) h0
      have h2 : s₁.val ^^^ s₂.val = 0 := congrArg (fun p : Label => p.2.val) h0
      exact Prod.ext (Fin.ext (eq_of_nat_xor_eq_zero h1).symm)
        (Fin.ext (eq_of_nat_xor_eq_zero h2).symm)
    obtain ⟨a₀, ha₀⟩ := exists_offset_neg_of_ne_zero hne
    let e : Offset ≃ Offset :=
      { toFun := fun a => xorLabel a a₀
        invFun := fun a => xorLabel a a₀
        left_inv := fun a => by
          rcases a with ⟨h, y⟩
          ext <;> simp [xorLabel, xor8, xor32, Nat.xor_assoc]
        right_inv := fun a => by
          rcases a with ⟨h, y⟩
          ext <;> simp [xorLabel, xor8, xor32, Nat.xor_assoc] }
    have hneg :
        (∑ a : Offset, (charA (xorLabel μ ν) a : ℂ)) =
          -(∑ a : Offset, (charA (xorLabel μ ν) a : ℂ)) := by
      conv_lhs => rw [← Equiv.sum_comp e (fun a => (charA (xorLabel μ ν) a : ℂ))]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      change (charA (xorLabel μ ν) (xorLabel a a₀) : ℂ) = -(charA (xorLabel μ ν) a : ℂ)
      rw [charA_xor_right, ha₀]
      push_cast
      ring
    exact CharZero.eq_neg_self_iff.mp hneg

/-- Discrete Fourier transform on `GAdd`. -/
def fourier (f : GAdd → ℂ) (ψ : DualG) : ℂ :=
  ∑ x : GAdd, f x * charG ψ x

/-- Canonical pulse supported on coset `c = (r, u, b)` with character `μ` on `A`. -/
def canonicalPulse (c : Cell) (μ : Label) (x : GAdd) : ℤ :=
  if (cellOffsetEquiv.symm x).1 = c then charA μ (cellOffsetEquiv.symm x).2 else 0

/-- **Formula (1)**: Fourier transform of a canonical pulse on coset `c = (r, u, b)`. -/
theorem fourier_canonicalPulse (c : Cell) (μ : Label) (ψ : DualG) :
    fourier (fun x => (canonicalPulse c μ x : ℂ)) ψ =
      if restrictA ψ = μ then
        256 * charG ψ ((c.1.val : ZMod 9), liftVec c.2.1 c.2.2, 0)
      else 0 := by
  unfold fourier
  rw [← Equiv.sum_comp cellOffsetEquiv]
  simp only [canonicalPulse, Equiv.symm_apply_apply]
  rw [Fintype.sum_prod_type]
  have hcell : ∀ c' : Cell,
      (∑ a : Offset, ((if c' = c then charA μ a else 0 : ℤ) : ℂ) * charG ψ (cellOffsetEquiv (c', a))) =
        if c' = c then
          charG ψ ((c.1.val : ZMod 9), liftVec c.2.1 c.2.2, 0) *
            ∑ a : Offset, (charA μ a : ℂ) * (charA (restrictA ψ) a : ℂ)
        else 0 := by
    intro c'
    by_cases hc : c' = c
    · subst hc
      simp only [↓reduceIte, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      have hdecomp : cellOffsetEquiv (c', a) =
          ((c'.1.val : ZMod 9), liftVec c'.2.1 c'.2.2, 0) + (0, offsetVec a.1, yVec a.2) := by
        simp [cellOffsetEquiv]
      rw [hdecomp, charG_add, charG_offset]
      ring
    · simp [hc]
  simp only [hcell, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, sum_charA_mul]
  by_cases h : restrictA ψ = μ
  · simp [h, mul_comm]
  · simp [h]

/-! ### Section 2 Spectral Norm Lemmas (`L`, `N`, `Q`) -/

/-- Spectral factor for an `L`-packet: `|θ^j - 2 ∑_{l ≠ j} θ^l|^2 = 9` whenever `θ^3 = 1`. -/
lemma normSq_L_factor (θ : ℂ) (hθ3 : θ ^ 3 = 1) (hθn : Complex.normSq θ = 1) (j : Fin 3) :
    Complex.normSq (∑ l : Fin 3, (if l = j then (1 : ℂ) else -2) * θ ^ l.val) = 9 := by
  rw [Fin.sum_univ_three]
  by_cases h1 : θ = 1
  · subst h1
    fin_cases j <;> norm_num
  · have hsum : 1 + θ + θ ^ 2 = 0 := by
      have hfac : (θ - 1) * (1 + θ + θ ^ 2) = 0 := by
        linear_combination hθ3
      exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr h1)
    fin_cases j
    · have heq : (1 : ℂ) * θ ^ 0 + (-2) * θ ^ 1 + (-2) * θ ^ 2 = 3 := by
        linear_combination -2 * hsum
      have hval : Complex.normSq ((1 : ℂ) * θ ^ 0 + (-2) * θ ^ 1 + (-2) * θ ^ 2) = 9 := by
        rw [heq]; norm_num
      simpa using hval
    · have heq : (-2 : ℂ) * θ ^ 0 + 1 * θ ^ 1 + (-2) * θ ^ 2 = 3 * θ := by
        linear_combination -2 * hsum
      have hval : Complex.normSq ((-2 : ℂ) * θ ^ 0 + 1 * θ ^ 1 + (-2) * θ ^ 2) = 9 := by
        rw [heq, map_mul, hθn]; norm_num
      simpa using hval
    · have heq : (-2 : ℂ) * θ ^ 0 + (-2) * θ ^ 1 + 1 * θ ^ 2 = 3 * θ ^ 2 := by
        linear_combination -2 * hsum
      have hval : Complex.normSq ((-2 : ℂ) * θ ^ 0 + (-2) * θ ^ 1 + 1 * θ ^ 2) = 9 := by
        rw [heq, map_mul, map_pow, hθn]; norm_num
      simpa using hval

/-- Spectral factor for an `N`-packet: `|±u₁(1+θ+θ²) + u₂(-2+θ+θ²)|^2 = 9` when `θ^3 = 1`. -/
lemma normSq_N_factor (θ u₁ u₂ sgn : ℂ) (hθ3 : θ ^ 3 = 1)
    (hu₁ : Complex.normSq u₁ = 1) (hu₂ : Complex.normSq u₂ = 1)
    (hsgn : sgn = 1 ∨ sgn = -1) :
    Complex.normSq (sgn * u₁ * (1 + θ + θ ^ 2) + u₂ * (-2 + θ + θ ^ 2)) = 9 := by
  by_cases h1 : θ = 1
  · subst h1
    have hval : sgn * u₁ * (1 + 1 + 1 ^ 2) + u₂ * (-2 + 1 + 1 ^ 2) = 3 * sgn * u₁ := by ring
    rw [hval, map_mul, map_mul, hu₁]
    rcases hsgn with rfl | rfl <;> norm_num
  · have hsum : 1 + θ + θ ^ 2 = 0 := by
      have hfac : (θ - 1) * (1 + θ + θ ^ 2) = 0 := by linear_combination hθ3
      exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr h1)
    have hval : sgn * u₁ * (1 + θ + θ ^ 2) + u₂ * (-2 + θ + θ ^ 2) = -3 * u₂ := by
      linear_combination (sgn * u₁ + u₂) * hsum
    rw [hval, map_mul, hu₂]
    norm_num

/-- Spectral factor for a `Q`-packet: `|-1 + 2ξ + 2ξ³|^2 = 9` whenever `ξ^4 = -1` and `|ξ| = 1`. -/
lemma normSq_Q_factor (ξ : ℂ) (hξ4 : ξ ^ 4 = -1) (hξn : Complex.normSq ξ = 1) :
    Complex.normSq (-1 + 2 * ξ + 2 * ξ ^ 3) = 9 := by
  have hstar_mul : star ξ * ξ = 1 := by
    rw [star_mul_eq_normSq, hξn]; simp
  have hne : ξ ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hstar_mul; exact zero_ne_one hstar_mul
  have hstar : star ξ = -ξ ^ 3 := by
    apply mul_right_cancel₀ hne
    rw [hstar_mul]
    linear_combination hξ4
  have hstar3 : star (ξ ^ 3) = -ξ := by
    rw [star_pow, hstar]
    linear_combination (-ξ ^ 5 + ξ) * hξ4
  have hconj : star (-1 + 2 * ξ + 2 * ξ ^ 3) = -1 - 2 * ξ - 2 * ξ ^ 3 := by
    simp only [star_add, star_neg, star_one, star_mul', star_ofNat, hstar, hstar3]
    ring
  have hprod :
      (-1 + 2 * ξ + 2 * ξ ^ 3) * star (-1 + 2 * ξ + 2 * ξ ^ 3) = (9 : ℂ) := by
    rw [hconj]
    linear_combination -4 * (ξ ^ 2 + 2) * hξ4
  rw [mul_star_eq_normSq] at hprod
  exact Complex.ofReal_inj.mp (by simpa using hprod)

/-! ### Section 5: Difference Set Identity from Flat Spectrum -/

private theorem difference_set_of_flat_spectrum_aux
    (F : GAdd → ℤ) (D : Finset GAdd)
    (hD : ∀ x : GAdd, x ∈ D ↔ F x = -2)
    (hF_pm2 : ∀ x : GAdd, F x = 2 ∨ F x = -2)
    (hF_zero : fourier (fun x => (F x : ℂ)) 0 = 768)
    (hF_norm : ∀ ψ : DualG, Complex.normSq (fourier (fun x => (F x : ℂ)) ψ) = 768 ^ 2) :
    IsAddDifferenceSet D 73536 36672 := by
  classical
  let ind : GAdd → ℂ := fun x => if x ∈ D then 1 else 0
  have hind_eq : ∀ x : GAdd, ind x = (1 : ℂ) / 2 - (F x : ℂ) / 4 := by
    intro x
    rcases hF_pm2 x with h2 | hm2
    · have hx : x ∉ D := fun hmem => by have := (hD x).mp hmem; omega
      simp only [ind, ite_eq_right_iff.mpr (fun h => absurd h hx), h2]
      norm_num
    · have hx : x ∈ D := (hD x).mpr hm2
      simp only [ind, ite_eq_left_iff.mpr (fun h => absurd hx h), hm2]
      norm_num
  have hhat_eq : ∀ ψ : DualG,
      fourier ind ψ = (1 / 2 : ℂ) * (∑ x : GAdd, charG ψ x) - fourier (fun x => (F x : ℂ)) ψ / 4 := by
    intro ψ
    unfold fourier
    have hsplit :
        (∑ x : GAdd, ind x * charG ψ x) =
          (∑ x : GAdd, (1 : ℂ) / 2 * charG ψ x) - (∑ x : GAdd, (F x : ℂ) / 4 * charG ψ x) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [hind_eq x, sub_mul]
    have h1 : (∑ x : GAdd, (1 : ℂ) / 2 * charG ψ x) = (1 / 2 : ℂ) * ∑ x : GAdd, charG ψ x := by
      rw [Finset.mul_sum]
    have h2 : (∑ x : GAdd, (F x : ℂ) / 4 * charG ψ x) = (∑ x : GAdd, (F x : ℂ) * charG ψ x) / 4 := by
      rw [div_eq_mul_inv, Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ => by ring
    rw [hsplit, h1, h2]
  have hhat_zero : fourier ind 0 = 73536 := by
    rw [hhat_eq 0, sum_charG_right 0, ite_eq_left_iff.mpr (fun h => absurd rfl h), hF_zero]
    norm_num
  have hcard_complex : (D.card : ℂ) = 73536 := by
    have h1 : fourier ind 0 = (D.card : ℂ) := by
      unfold fourier
      simp_rw [charG_zero_left, mul_one]
      simp only [ind, Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]
    rw [← h1, hhat_zero]
  have hcard : D.card = 73536 := by
    exact_mod_cast hcard_complex
  refine ⟨hcard, ?_⟩
  intro g hg
  have hhat_ne : ∀ ψ : DualG, ψ ≠ 0 → Complex.normSq (fourier ind ψ) = 36864 := by
    intro ψ hψ
    rw [hhat_eq ψ, sum_charG_right ψ, ite_eq_right_iff.mpr (fun h => absurd h hψ),
      mul_zero, zero_sub, Complex.normSq_neg, map_div₀, hF_norm ψ]
    norm_num
  have hstar_ind : ∀ x : GAdd, star (ind x) = ind x := by
    intro x; by_cases hx : x ∈ D <;> simp [ind, hx]
  -- Way 1: expand |1̂_D(ψ)|^2 · conj(ψ(g)) and apply orthogonality in ψ
  have hway1 :
      (∑ ψ : DualG, (Complex.normSq (fourier ind ψ) : ℂ) * star (charG ψ g)) =
        (147456 : ℂ) * (((D ×ˢ D).filter (fun p => p.1 - p.2 = g)).card : ℂ) := by
    have hterm : ∀ ψ : DualG,
        (Complex.normSq (fourier ind ψ) : ℂ) * star (charG ψ g) =
          ∑ x : GAdd, ∑ y : GAdd, ind x * ind y * charG ψ (x - y - g) := by
      intro ψ
      rw [← mul_star_eq_normSq]
      unfold fourier
      rw [star_sum, Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [star_mul', hstar_ind, charG_sub, charG_sub]
      ring
    simp_rw [hterm]
    rw [Finset.sum_comm]
    have hswap :
        (∑ x : GAdd, ∑ ψ : DualG, ∑ y : GAdd, ind x * ind y * charG ψ (x - y - g)) =
          ∑ x : GAdd, ∑ y : GAdd, ∑ ψ : DualG, ind x * ind y * charG ψ (x - y - g) :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    rw [hswap]
    have hinner : ∀ x y : GAdd,
        (∑ ψ : DualG, ind x * ind y * charG ψ (x - y - g)) =
          ind x * ind y * (if x - y = g then (147456 : ℂ) else 0) := by
      intro x y
      rw [← Finset.mul_sum, sum_charG_left]
      simp only [sub_eq_zero]
    simp_rw [hinner]
    rw [← Fintype.sum_prod_type']
    let S : Finset (GAdd × GAdd) := (D ×ˢ D).filter (fun q : GAdd × GAdd => q.1 - q.2 = g)
    have hprod :
        (∑ p : GAdd × GAdd, ind p.1 * ind p.2 * (if p.1 - p.2 = g then (147456 : ℂ) else 0)) =
          (147456 : ℂ) * ∑ p : GAdd × GAdd, if p ∈ S then (1 : ℂ) else 0 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      have hmem : p ∈ S ↔ p.1 ∈ D ∧ p.2 ∈ D ∧ p.1 - p.2 = g := by
        simp only [S, Finset.mem_filter, Finset.mem_product, and_assoc]
      by_cases h1 : p.1 ∈ D <;> by_cases h2 : p.2 ∈ D <;> by_cases h3 : p.1 - p.2 = g <;>
        simp [ind, hmem, h1, h2, h3]
    rw [hprod]
    simp only [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]
    rfl
  -- Way 2: evaluate using flat spectrum (without constructing Finset.univ.erase)
  have hway2 :
      (∑ ψ : DualG, (Complex.normSq (fourier ind ψ) : ℂ) * star (charG ψ g)) =
        (147456 : ℂ) * 36672 := by
    have hpt : ∀ ψ : DualG,
        (Complex.normSq (fourier ind ψ) : ℂ) * star (charG ψ g) =
          (if ψ = 0 then ((73536 : ℂ) ^ 2 - 36864) else 0) + 36864 * star (charG ψ g) := by
      intro ψ
      by_cases hψ : ψ = 0
      · subst hψ
        rw [hhat_zero, charG_zero_left, star_one, mul_one,
          ite_eq_left_iff.mpr (fun h => absurd rfl h)]
        norm_num
      · rw [hhat_ne ψ hψ, ite_eq_right_iff.mpr (fun h => absurd h hψ), zero_add]
        norm_num
    simp_rw [hpt]
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq',
      ite_eq_left_iff.mpr (fun h => absurd (Finset.mem_univ (0 : DualG)) h),
      ← Finset.mul_sum]
    have hall : (∑ ψ : DualG, star (charG ψ g)) = 0 := by
      simp_rw [star_charG]
      rw [sum_charG_left (-g), ite_eq_right_iff.mpr (fun h => absurd h (neg_ne_zero.mpr hg))]
    rw [hall, mul_zero, add_zero]
    norm_num
  have hEq :
      (147456 : ℂ) * (((D ×ˢ D).filter (fun p => p.1 - p.2 = g)).card : ℂ) =
        (147456 : ℂ) * 36672 :=
    hway1.symm.trans hway2
  have hcard_eq : (((D ×ˢ D).filter (fun p => p.1 - p.2 = g)).card : ℂ) = 36672 :=
    mul_left_cancel₀ (by norm_num : (147456 : ℂ) ≠ 0) hEq
  exact_mod_cast hcard_eq

/-- **Section 5 Theorem**: If `F : GAdd → ℤ` takes values in `{-2, 2}`, has `F̂(0) = 768`,
and `|F̂(ψ)|^2 = 768^2` for every character `ψ`, then `D = {x | F x = -2}` is a
`(147456, 73536, 36672)` additive difference set in `GAdd`. -/
theorem difference_set_of_flat_spectrum
    (F : GAdd → ℤ)
    (hF_pm2 : ∀ x : GAdd, F x = 2 ∨ F x = -2)
    (hF_zero : fourier (fun x => (F x : ℂ)) 0 = 768)
    (hF_norm : ∀ ψ : DualG, Complex.normSq (fourier (fun x => (F x : ℂ)) ψ) = 768 ^ 2) :
    IsAddDifferenceSet (Finset.univ.filter (fun x : GAdd => F x = -2)) 73536 36672 :=
  difference_set_of_flat_spectrum_aux F _ (fun x => by simp) hF_pm2 hF_zero hF_norm

end

end Lander
