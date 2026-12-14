import SpherePack.PrimesX6Aux5

/-!
# (33) for the actual parameters: `L ∑_{b_* < l ≤ n} s_l ε_l ≤ Sb = O(n)`.
-/

open Finset Real
noncomputable section
namespace SpherePack
namespace X
namespace PrimesX6Aux

/-! ### Abstract sums under `σ_l ≤ 5/2 + c/√(2l-1)` -/

section AbsSums
variable (σ : ℕ → ℝ) (a n : ℕ) (c : ℝ)

lemma abs_sum_le (ha : 1 ≤ a) (hc : 0 ≤ c)
    (hσ : ∀ l ∈ Ioc a n, σ l ≤ 5 / 2 + c / √(2 * (l : ℝ) - 1)) :
    ∑ l ∈ Ioc a n, σ l ≤ 2.5 * n + 2 * c * √(n : ℝ) := by
  have hterm : ∀ l ∈ Ioc a n, σ l ≤ 5 / 2 + c * (1 / √(l : ℝ)) := by
    intro l hl
    have := hσ l hl
    have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast (show 1 ≤ l by simp at hl; omega)
    have : c / √(2 * (l : ℝ) - 1) ≤ c * (1 / √(l : ℝ)) := by
      rw [mul_one_div]
      apply div_le_div_of_nonneg_left hc (Real.sqrt_pos.2 (by linarith))
      apply Real.sqrt_le_sqrt; linarith
    linarith
  have hcard : ((Ioc a n).card : ℝ) ≤ n := by
    have : (Ioc a n).card ≤ n := by simp
    exact_mod_cast this
  have hsub : ∑ l ∈ Ioc a n, 1 / √(l : ℝ) ≤ ∑ l ∈ Icc 1 n, 1 / √(l : ℝ) := by
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro x hx; simp at hx ⊢; omega
    · intro i _ _; positivity
  have hsq := sum_inv_sqrt_le n
  calc ∑ l ∈ Ioc a n, σ l ≤ ∑ l ∈ Ioc a n, (5 / 2 + c * (1 / √(l : ℝ))) := sum_le_sum hterm
    _ = 5 / 2 * (Ioc a n).card + c * ∑ l ∈ Ioc a n, 1 / √(l : ℝ) := by
        rw [sum_add_distrib, sum_const, nsmul_eq_mul, mul_sum]; ring
    _ ≤ 5 / 2 * n + c * (2 * √(n : ℝ)) := by
        have h1 : c * ∑ l ∈ Ioc a n, 1 / √(l : ℝ) ≤ c * (2 * √(n : ℝ)) :=
          mul_le_mul_of_nonneg_left (hsub.trans hsq) hc
        linarith
    _ = 2.5 * n + 2 * c * √(n : ℝ) := by ring

lemma abs_sq_le (hσ0 : ∀ l ∈ Ioc a n, 0 ≤ σ l)
    (hσ : ∀ l ∈ Ioc a n, σ l ≤ 5 / 2 + c / √(2 * (l : ℝ) - 1)) (l : ℕ) (hl : l ∈ Ioc a n) :
    σ l ^ 2 ≤ 12.5 + 2 * (c ^ 2 / (2 * l - 1)) := by
  have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast (show 1 ≤ l by simp at hl; omega)
  have h2l : (0 : ℝ) < 2 * (l : ℝ) - 1 := by linarith
  have hsq : (c / √(2 * (l : ℝ) - 1)) ^ 2 = c ^ 2 / (2 * l - 1) := by
    rw [div_pow, Real.sq_sqrt h2l.le]
  have := pow_le_pow_left₀ (hσ0 l hl) (hσ l hl) 2
  rw [← hsq]
  nlinarith [sq_nonneg (5 / 2 - c / √(2 * (l : ℝ) - 1))]

lemma abs_sum_sq_le (ha : 1 ≤ a) (han : a ≤ n) (hσ0 : ∀ l ∈ Ioc a n, 0 ≤ σ l)
    (hσ : ∀ l ∈ Ioc a n, σ l ≤ 5 / 2 + c / √(2 * (l : ℝ) - 1)) :
    ∑ l ∈ Ioc a n, σ l ^ 2 ≤ 12.5 * n + 2 * c ^ 2 * (Real.log n - Real.log a) := by
  have hterm : ∀ l ∈ Ioc a n, σ l ^ 2 ≤ 12.5 + 2 * c ^ 2 * (1 / (l : ℝ)) := by
    intro l hl
    have h1 := abs_sq_le σ a n c hσ0 hσ l hl
    have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast (show 1 ≤ l by simp at hl; omega)
    have h2 : c ^ 2 / (2 * l - 1) ≤ c ^ 2 * (1 / (l : ℝ)) := by
      rw [mul_one_div]
      apply div_le_div_of_nonneg_left (sq_nonneg c) (by linarith) (by linarith)
    linarith
  have hcard : ((Ioc a n).card : ℝ) ≤ n := by
    have : (Ioc a n).card ≤ n := by simp
    exact_mod_cast this
  have hlog := sum_inv_le_log a n ha han
  calc ∑ l ∈ Ioc a n, σ l ^ 2 ≤ ∑ l ∈ Ioc a n, (12.5 + 2 * c ^ 2 * (1 / (l : ℝ))) := sum_le_sum hterm
    _ = 12.5 * (Ioc a n).card + 2 * c ^ 2 * ∑ l ∈ Ioc a n, 1 / (l : ℝ) := by
        rw [sum_add_distrib, sum_const, nsmul_eq_mul, mul_sum]; ring
    _ ≤ 12.5 * n + 2 * c ^ 2 * (Real.log n - Real.log a) := by
        have : 2 * c ^ 2 * ∑ l ∈ Ioc a n, 1 / (l : ℝ) ≤ 2 * c ^ 2 * (Real.log n - Real.log a) :=
          mul_le_mul_of_nonneg_left hlog (by positivity)
        linarith

lemma abs_sq_mul_le (hσ0 : ∀ l ∈ Ioc a n, 0 ≤ σ l)
    (hσ : ∀ l ∈ Ioc a n, σ l ≤ 5 / 2 + c / √(2 * (l : ℝ) - 1)) (l : ℕ) (hl : l ∈ Ioc a n) :
    6 * σ l ^ 2 * l ≤ 75 * n + 12 * c ^ 2 := by
  have h1 := abs_sq_le σ a n c hσ0 hσ l hl
  have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast (show 1 ≤ l by simp at hl; omega)
  have hln : (l : ℝ) ≤ n := by exact_mod_cast (show l ≤ n by simp at hl; omega)
  have h2l : (0 : ℝ) < 2 * (l : ℝ) - 1 := by linarith
  have h2 : c ^ 2 / (2 * l - 1) * l ≤ c ^ 2 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ h2l]
    nlinarith [sq_nonneg c]
  have h3 : σ l ^ 2 * l ≤ 12.5 * l + 2 * (c ^ 2 / (2 * l - 1) * l) := by
    have := mul_le_mul_of_nonneg_right h1 (show (0 : ℝ) ≤ l by linarith)
    linarith
  nlinarith

lemma abs_sum_log_le (ha : 1 ≤ a) (hc : 0 ≤ c) (hσ0 : ∀ l ∈ Ioc a n, 0 ≤ σ l)
    (hσ : ∀ l ∈ Ioc a n, σ l ≤ 5 / 2 + c / √(2 * (l : ℝ) - 1)) :
    ∑ l ∈ Ioc a n, σ l * Real.log (n / ((l : ℝ) - 1)) ≤ 2.5 * n + 16 * c * √(n : ℝ) := by
  set g : ℕ → ℝ := fun m => 5 / 2 * Real.log (n / (m : ℝ)) + c * (Real.log (n / (m : ℝ)) / √(m : ℝ))
    with hg
  have hterm : ∀ l ∈ Ioc a n, σ l * Real.log (n / ((l : ℝ) - 1)) ≤ g (l - 1) := by
    intro l hl
    have hl' := mem_Ioc.1 hl
    have hsl := hσ l hl
    have hl1 : ((l - 1 : ℕ) : ℝ) = (l : ℝ) - 1 := by rw [Nat.cast_sub (by omega : 1 ≤ l)]; simp
    simp only [hg, hl1]
    have hl2 : (2 : ℝ) ≤ l := by exact_mod_cast (show 2 ≤ l by omega)
    have hlog0 : 0 ≤ Real.log (n / ((l : ℝ) - 1)) := by
      apply Real.log_nonneg
      rw [le_div_iff₀ (by linarith)]
      have : (l : ℝ) ≤ n := by exact_mod_cast hl'.2
      linarith
    have h1 : c / √(2 * (l : ℝ) - 1) ≤ c / √((l : ℝ) - 1) := by
      apply div_le_div_of_nonneg_left hc (Real.sqrt_pos.2 (by linarith))
      apply Real.sqrt_le_sqrt; linarith
    calc σ l * Real.log (n / ((l : ℝ) - 1))
        ≤ (5 / 2 + c / √((l : ℝ) - 1)) * Real.log (n / ((l : ℝ) - 1)) := by
          apply mul_le_mul_of_nonneg_right _ hlog0; linarith
      _ = _ := by ring
  have hre : ∑ l ∈ Ioc a n, g (l - 1) = ∑ m ∈ Icc a (n - 1), g m := by
    apply Finset.sum_nbij' (fun l => l - 1) (fun m => m + 1)
    · intro l hl; simp at hl ⊢; omega
    · intro m hm; simp at hm ⊢; omega
    · intro l hl; simp at hl; omega
    · intro m _; simp
    · intro l _; rfl
  have hsub : ∑ m ∈ Icc a (n - 1), g m ≤ ∑ m ∈ Icc 1 n, g m := by
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro x hx; simp at hx ⊢; omega
    · intro m hm _
      have hm1 := (mem_Icc.1 hm)
      have hmpos : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
      have hlog0 : 0 ≤ Real.log (n / (m : ℝ)) := by
        apply Real.log_nonneg
        rw [le_div_iff₀ hmpos]
        have : (m : ℝ) ≤ n := by exact_mod_cast hm1.2
        linarith
      simp only [hg]; positivity
  have hsplit : ∑ m ∈ Icc 1 n, g m = 5 / 2 * ∑ m ∈ Icc 1 n, Real.log (n / (m : ℝ)) +
      c * ∑ m ∈ Icc 1 n, Real.log (n / (m : ℝ)) / √(m : ℝ) := by
    simp only [hg]; rw [sum_add_distrib, mul_sum, mul_sum]
  have h1 := sum_log_div_le n
  have h2 := sum_log_div_sqrt_le n
  have h3 : c * ∑ m ∈ Icc 1 n, Real.log (n / (m : ℝ)) / √(m : ℝ) ≤ c * (16 * √(n : ℝ)) :=
    mul_le_mul_of_nonneg_left h2 hc
  calc ∑ l ∈ Ioc a n, σ l * Real.log (n / ((l : ℝ) - 1)) ≤ ∑ l ∈ Ioc a n, g (l - 1) :=
        sum_le_sum hterm
    _ ≤ ∑ m ∈ Icc 1 n, g m := by rw [hre]; exact hsub
    _ ≤ 2.5 * n + 16 * c * √(n : ℝ) := by rw [hsplit]; nlinarith

end AbsSums

namespace PXc
variable {Pm : PX}

/-- the numerical condition of `Hyp.xi_le` -/
def EpsNum (Pm : PX) : Prop :=
  (max (xi Pm Pm.bstar) 3 / 2 + 1) * Pm.w / Pm.L +
    Real.log (32 * Pm.c.n * Pm.L / (5 * Pm.eps * Pm.bstar)) / Pm.L + 10 / Pm.L ≤ 1 / 5

/-- case A of the back segment -/
def CaseA (Pm : PX) : Prop := ∀ l, Pm.bstar < l → l ≤ Pm.c.n → 4 < xi Pm (l - 1)

/-- the constant `c` -/
def cxi (Pm : PX) : ℝ := (xi Pm Pm.bstar - 3) / 2 * √(2 * (Pm.bstar : ℝ) + 1)

lemma Hyp.abs_hyps (h : Hyp Pm) (hb2 : 2 ≤ Pm.bstar) (hεnum : EpsNum Pm) :
    (∀ l, Pm.bstar < l → l ≤ Pm.c.n → sS Pm l = ⌈xi Pm (l - 1) / 2⌉₊) ∧
    (∀ l, Pm.bstar < l → l ≤ Pm.c.n →
      (l : ℝ) * xi Pm l = ((l : ℝ) - 1) * xi Pm (l - 1) + sS Pm l + Pm.lam + epsL Pm l) ∧
    (∀ l, Pm.bstar < l → l ≤ Pm.c.n → 0 ≤ epsL Pm l ∧ Pm.lam + epsL Pm l ≤ 1 / 2) := by
  have hxle := h.xi_le hb2 hεnum
  refine ⟨fun l hl _ => h.sS_eq l (by omega), fun l hl _ => h.rec_back l (by omega) hl, ?_⟩
  intro l hl hln
  refine ⟨h.eps_nonneg l (by omega) hln, ?_⟩
  have := (hxle l hl.le hln).2 hl
  have := h.hlam1
  linarith

lemma Hyp.cxi_nonneg (hA : CaseA Pm) (hbn : Pm.bstar < Pm.c.n) : 0 ≤ cxi Pm := by
  unfold cxi
  have hxb : 4 < xi Pm Pm.bstar := by simpa using hA (Pm.bstar + 1) (by omega) (by omega)
  have : 0 ≤ (xi Pm Pm.bstar - 3) / 2 := by linarith
  positivity

lemma Hyp.s_bound (h : Hyp Pm) (hb2 : 2 ≤ Pm.bstar) (hεnum : EpsNum Pm) (hA : CaseA Pm) :
    ∀ l ∈ Ioc Pm.bstar Pm.c.n, (sS Pm l : ℝ) ≤ 5 / 2 + cxi Pm / √(2 * (l : ℝ) - 1) := by
  obtain ⟨hs, hrec, hε⟩ := h.abs_hyps hb2 hεnum
  intro l hl
  obtain ⟨hl, hln⟩ := mem_Ioc.1 hl
  have hdec := back_decay Pm.lam (xi Pm) (epsL Pm) (sS Pm) Pm.bstar Pm.c.n h.hlam0 hs hrec hε
    (l - 1) (by omega) (by omega) (fun l' h1 h2 => hA l' h1 (by omega))
    (by have := hA l hl hln; linarith)
  have hl1 : ((l - 1 : ℕ) : ℝ) = (l : ℝ) - 1 := by rw [Nat.cast_sub (by omega : 1 ≤ l)]; simp
  rw [hl1] at hdec
  have hx3 : 0 ≤ xi Pm (l - 1) - 3 := by have := hA l hl hln; linarith
  have hxb : 4 < xi Pm Pm.bstar := by simpa using hA (Pm.bstar + 1) (by omega) (by omega)
  have hb3 : 0 ≤ xi Pm Pm.bstar - 3 := by linarith
  have hl' : (2 : ℝ) ≤ l := by exact_mod_cast (show 2 ≤ l by omega)
  have h2l : (0 : ℝ) < 2 * (l : ℝ) - 1 := by linarith
  have e : 2 * ((l : ℝ) - 1) + 1 = 2 * l - 1 := by ring
  rw [e] at hdec
  have hkey : xi Pm (l - 1) - 3 ≤
      (xi Pm Pm.bstar - 3) * √(2 * (Pm.bstar : ℝ) + 1) / √(2 * (l : ℝ) - 1) := by
    rw [le_div_iff₀ (Real.sqrt_pos.2 h2l)]
    have := Real.sqrt_le_sqrt hdec
    rw [Real.sqrt_mul h2l.le, Real.sqrt_mul (by positivity), Real.sqrt_sq hx3,
      Real.sqrt_sq hb3] at this
    linarith
  have hsl := hs l hl hln
  have hceil : (sS Pm l : ℝ) ≤ xi Pm (l - 1) / 2 + 1 := by
    rw [hsl]
    have := Nat.ceil_lt_add_one (show 0 ≤ xi Pm (l - 1) / 2 by
      have := hA l hl hln; positivity)
    linarith
  have e2 : cxi Pm / √(2 * (l : ℝ) - 1) = (xi Pm Pm.bstar - 3) * √(2 * (Pm.bstar : ℝ) + 1) /
      √(2 * (l : ℝ) - 1) / 2 := by unfold cxi; ring
  rw [e2]; linarith

lemma Hyp.s_mono (h : Hyp Pm) (hb2 : 2 ≤ Pm.bstar) (hεnum : EpsNum Pm) (hA : CaseA Pm)
    (l : ℕ) (hl : Pm.bstar + 1 < l) (hln : l ≤ Pm.c.n) : sS Pm l ≤ sS Pm (l - 1) := by
  obtain ⟨hs, hrec, hε⟩ := h.abs_hyps hb2 hεnum
  rw [hs l (by omega) hln, hs (l - 1) (by omega) (by omega)]
  apply Nat.ceil_mono
  have hr := hrec (l - 1) (by omega) (by omega)
  have h4 := hA (l - 1) (by omega) (by omega)
  have hsl := hs (l - 1) (by omega) (by omega)
  have he := hε (l - 1) (by omega) (by omega)
  have hceil : (sS Pm (l - 1) : ℝ) ≤ xi Pm (l - 1 - 1) / 2 + 1 := by
    rw [hsl]
    have := Nat.ceil_lt_add_one (show 0 ≤ xi Pm (l - 1 - 1) / 2 by positivity)
    linarith
  have hl1 : ((l - 1 : ℕ) : ℝ) - 1 = (((l - 1 - 1 : ℕ) : ℝ)) := by
    rw [Nat.cast_sub (show 1 ≤ l - 1 by omega)]; simp
  have hlpos : (1 : ℝ) ≤ ((l - 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ l - 1 by omega)
  have key : ((l - 1 : ℕ) : ℝ) * (xi Pm (l - 1) - xi Pm (l - 1 - 1)) ≤ 0 := by
    have : ((l - 1 : ℕ) : ℝ) * (xi Pm (l - 1) - xi Pm (l - 1 - 1)) =
        sS Pm (l - 1) + Pm.lam + epsL Pm (l - 1) - xi Pm (l - 1 - 1) := by
      rw [mul_sub, hr]; ring
    rw [this]; linarith
  by_contra hc'
  push_neg at hc'
  have : 0 < ((l - 1 : ℕ) : ℝ) * (xi Pm (l - 1) - xi Pm (l - 1 - 1)) :=
    mul_pos (by linarith) (by linarith)
  linarith

lemma Hyp.decomp (h : Hyp Pm) (hb1 : 1 ≤ Pm.bstar) (l : ℕ) (hl : l ∈ Ioc Pm.bstar Pm.c.n) :
    Pm.L * ((sS Pm l : ℝ) * epsL Pm l) =
      (sS Pm l : ℝ) ^ 2 * Pm.w + (sS Pm l : ℝ) * Real.log (4 / Pm.eps) +
        (sS Pm l : ℝ) * Real.log (Pm.c.n / ((l : ℝ) - 1)) +
        (sS Pm l : ℝ) * Real.log (1 / Pm.delta (l - 1)) + 10 * (sS Pm l : ℝ) := by
  have hl' := mem_Ioc.1 hl
  have hLp := h.hLpos
  have hl2 : (2 : ℝ) ≤ l := by exact_mod_cast (show 2 ≤ l by omega)
  have hδ := delta_pos_le Pm hLp (l - 1) (by omega)
  have he := h.heps0
  have hnpos : (0 : ℝ) < Pm.c.n := by exact_mod_cast (show 0 < Pm.c.n by omega)
  have hβ : 4 / Pm.betaB l (Pm.delta (l - 1)) =
      (4 / Pm.eps) * (Pm.c.n / ((l : ℝ) - 1)) * (1 / Pm.delta (l - 1)) := by
    unfold PX.betaB
    have : (l : ℝ) - 1 ≠ 0 := by linarith
    have : Pm.delta (l - 1) ≠ 0 := hδ.1.ne'
    field_simp
  have hl1pos : (0 : ℝ) < (l : ℝ) - 1 := by linarith
  have hx1 : (4 / Pm.eps) * (Pm.c.n / ((l : ℝ) - 1)) ≠ 0 := by positivity
  have hx2 : 1 / Pm.delta (l - 1) ≠ 0 := by have := hδ.1; positivity
  have hx3 : 4 / Pm.eps ≠ 0 := by positivity
  have hx4 : (Pm.c.n : ℝ) / ((l : ℝ) - 1) ≠ 0 := by positivity
  unfold epsL
  rw [hβ, Real.log_mul hx1 hx2, Real.log_mul hx3 hx4]
  field_simp
  ring

/-- `log(1/δ_{l-1}) = log 16 + log⁺(1/(2 s_{l-1} - ξ_{l-2} + 10/L))` for `l - 1 > b_*` -/
lemma Hyp.log_delta_eq (h : Hyp Pm) (l : ℕ) (hl : Pm.bstar + 1 < l) (hb1 : 1 ≤ Pm.bstar) :
    Real.log (1 / Pm.delta (l - 1)) =
      Real.log 16 + logp (2 * sS Pm (l - 1) - xi Pm (l - 1 - 1) + 10 / Pm.L) := by
  have hLp := h.hLpos
  have hδ : Pm.delta (l - 1) = Pm.deltaB (l - 1) (Pm.F (l - 1 - 1)) := by
    rw [delta_succ Pm (l - 1) (by omega), if_neg (by omega)]
  have hx : 2 * (Pm.sB (l - 1) (Pm.F (l - 1 - 1)) : ℝ) - Pm.F (l - 1 - 1) / (((l - 1 : ℕ) : ℝ) - 1) =
      2 * sS Pm (l - 1) - xi Pm (l - 1 - 1) + 10 / Pm.L := by
    unfold sS xi
    have : ((l - 1 - 1 : ℕ) : ℝ) = ((l - 1 : ℕ) : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ l - 1)]; simp
    rw [this]; ring
  have hpos : 0 < 2 * (sS Pm (l - 1) : ℝ) - xi Pm (l - 1 - 1) + 10 / Pm.L := by
    rw [← hx]
    have := sB_ge Pm (l - 1) (Pm.F (l - 1 - 1)) hLp
    have : 0 < 10 / Pm.L := by positivity
    linarith
  rw [hδ]
  unfold PX.deltaB
  rw [hx]
  set x := 2 * (sS Pm (l - 1) : ℝ) - xi Pm (l - 1 - 1) + 10 / Pm.L with hxdef
  have hmin : 0 < min 1 x := lt_min (by norm_num) hpos
  rw [one_div_div, Real.log_div (by norm_num) hmin.ne']
  unfold logp
  rcases le_total x 1 with hx1 | hx1
  · rw [min_eq_right hx1, max_eq_right (by have := Real.log_nonpos hpos.le hx1; linarith)]
    ring
  · rw [min_eq_left hx1, Real.log_one, max_eq_left (by have := Real.log_nonneg hx1; linarith)]
    ring

lemma Hyp.s_le_M (h : Hyp Pm) (hb2 : 2 ≤ Pm.bstar) (hεnum : EpsNum Pm) (hA : CaseA Pm)
    (hbn : Pm.bstar < Pm.c.n) : (sS Pm (Pm.bstar + 1) : ℝ) ≤ xi Pm Pm.bstar / 2 + 1 := by
  obtain ⟨hs, -, -⟩ := h.abs_hyps hb2 hεnum
  have hsl := hs (Pm.bstar + 1) (by omega) (by omega)
  simp only [Nat.add_sub_cancel] at hsl
  have hxb : 4 < xi Pm Pm.bstar := by simpa using hA (Pm.bstar + 1) (by omega) (by omega)
  rw [hsl]
  have := Nat.ceil_lt_add_one (show 0 ≤ xi Pm Pm.bstar / 2 by positivity)
  linarith

/-- the δ-part of (33) -/
theorem Hyp.sum_delta_le (h : Hyp Pm) (hb2 : 2 ≤ Pm.bstar) (hbn : Pm.bstar < Pm.c.n)
    (hεnum : EpsNum Pm) (hA : CaseA Pm) :
    ∑ l ∈ Ioc Pm.bstar Pm.c.n, (sS Pm l : ℝ) * Real.log (1 / Pm.delta (l - 1)) ≤
      (xi Pm Pm.bstar / 2 + 1) * Real.log 8 +
        Real.log 16 * (2.5 * Pm.c.n + 2 * cxi Pm * √(Pm.c.n : ℝ)) +
        ((75 * Pm.c.n + 12 * cxi Pm ^ 2) * (4 / 9) +
          (xi Pm Pm.bstar / 2 + 1) * Real.log (Pm.L / 10) * (xi Pm Pm.bstar / 2 + 1 + 1)) := by
  obtain ⟨hs, hrec, hε⟩ := h.abs_hyps hb2 hεnum
  have hLp := h.hLpos
  set M := xi Pm Pm.bstar / 2 + 1 with hM
  have hxb : 4 < xi Pm Pm.bstar := by simpa using hA (Pm.bstar + 1) (by omega) (by omega)
  have hM0 : 0 ≤ M := by rw [hM]; linarith
  have hc0 := Hyp.cxi_nonneg hA hbn
  have hsplit : Ioc Pm.bstar Pm.c.n = insert (Pm.bstar + 1) (Ioc (Pm.bstar + 1) Pm.c.n) := by
    ext x; simp; omega
  rw [hsplit, sum_insert (by simp)]
  -- first term
  have hfirst : (sS Pm (Pm.bstar + 1) : ℝ) * Real.log (1 / Pm.delta (Pm.bstar + 1 - 1)) ≤
      M * Real.log 8 := by
    simp only [Nat.add_sub_cancel]
    have hδ : Pm.delta Pm.bstar = 1 / 8 := by
      rw [delta_succ Pm Pm.bstar hb2, if_pos le_rfl]
    rw [hδ, one_div_one_div]
    have hsM := h.s_le_M hb2 hεnum hA hbn
    exact mul_le_mul_of_nonneg_right hsM (Real.log_nonneg (by norm_num))
  -- the remaining terms
  set η := 10 / Pm.L with hη
  have hηpos : 0 < η := by positivity
  set g : ℕ → ℝ := fun m => (sS Pm m : ℝ) * Real.log 16 +
    (sS Pm m : ℝ) * logp (2 * sS Pm m - xi Pm (m - 1) + η) with hg
  have hrest_term : ∀ l ∈ Ioc (Pm.bstar + 1) Pm.c.n,
      (sS Pm l : ℝ) * Real.log (1 / Pm.delta (l - 1)) ≤ g (l - 1) := by
    intro l hl
    have hl' := mem_Ioc.1 hl
    have hmono : (sS Pm l : ℝ) ≤ sS Pm (l - 1) := by exact_mod_cast h.s_mono hb2 hεnum hA l hl'.1 hl'.2
    rw [h.log_delta_eq l hl'.1 (by omega)]
    simp only [hg]
    have hs0 : (0 : ℝ) ≤ sS Pm l := Nat.cast_nonneg _
    have hL16 : 0 ≤ Real.log 16 := Real.log_nonneg (by norm_num)
    have hlp := logp_nonneg (2 * sS Pm (l - 1) - xi Pm (l - 1 - 1) + η)
    have := mul_le_mul_of_nonneg_right hmono (add_nonneg hL16 hlp)
    linarith
  have hre : ∑ l ∈ Ioc (Pm.bstar + 1) Pm.c.n, g (l - 1) = ∑ m ∈ Icc (Pm.bstar + 1) (Pm.c.n - 1), g m := by
    apply Finset.sum_nbij' (fun l => l - 1) (fun m => m + 1)
    · intro l hl; simp at hl ⊢; omega
    · intro m hm; simp at hm ⊢; omega
    · intro l hl; simp at hl; omega
    · intro m _; simp
    · intro l _; rfl
  have hgsplit : ∑ m ∈ Icc (Pm.bstar + 1) (Pm.c.n - 1), g m =
      Real.log 16 * ∑ m ∈ Icc (Pm.bstar + 1) (Pm.c.n - 1), (sS Pm m : ℝ) +
        ∑ m ∈ Icc (Pm.bstar + 1) (Pm.c.n - 1), (sS Pm m : ℝ) * logp (2 * sS Pm m - xi Pm (m - 1) + η) := by
    simp only [hg]; rw [sum_add_distrib, mul_sum]; congr 1; apply sum_congr rfl; intro m _; ring
  have hs1 : ∑ m ∈ Icc (Pm.bstar + 1) (Pm.c.n - 1), (sS Pm m : ℝ) ≤ 2.5 * Pm.c.n + 2 * cxi Pm * √(Pm.c.n : ℝ) := by
    have hsub : ∑ m ∈ Icc (Pm.bstar + 1) (Pm.c.n - 1), (sS Pm m : ℝ) ≤ ∑ m ∈ Ioc Pm.bstar Pm.c.n, (sS Pm m : ℝ) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro x hx; simp at hx ⊢; omega
      · intro i _ _; positivity
    exact hsub.trans (abs_sum_le (fun l => (sS Pm l : ℝ)) Pm.bstar Pm.c.n (cxi Pm) (by omega) hc0
      (h.s_bound hb2 hεnum hA))
  have hAbound : ∀ l, Pm.bstar < l → l ≤ Pm.c.n → 6 * (sS Pm l : ℝ) ^ 2 * l ≤ 75 * Pm.c.n + 12 * cxi Pm ^ 2 :=
    fun l hl hln => abs_sq_mul_le (fun l => (sS Pm l : ℝ)) Pm.bstar Pm.c.n (cxi Pm)
      (fun l _ => Nat.cast_nonneg _) (h.s_bound hb2 hεnum hA) l (mem_Ioc.2 ⟨hl, hln⟩)
  have hds := delta_sum Pm.lam (xi Pm) (epsL Pm) (sS Pm) Pm.bstar Pm.c.n (by omega) h.hlam0
    hs hrec hε η (75 * Pm.c.n + 12 * cxi Pm ^ 2) hηpos Pm.c.n hbn le_rfl hA hAbound
  have hs2 : ∑ m ∈ Icc (Pm.bstar + 1) (Pm.c.n - 1), (sS Pm m : ℝ) * logp (2 * sS Pm m - xi Pm (m - 1) + η) ≤
      ∑ m ∈ Icc (Pm.bstar + 1) Pm.c.n, (sS Pm m : ℝ) * logp (2 * sS Pm m - xi Pm (m - 1) + η) := by
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro x hx; simp at hx ⊢; omega
    · intro i _ _; have := logp_nonneg (2 * sS Pm i - xi Pm (i - 1) + η); positivity
  have hsn3 : (3 : ℝ) ≤ sS Pm Pm.c.n := by
    have h4 := hA Pm.c.n hbn le_rfl
    have hsn := hs Pm.c.n hbn le_rfl
    have hc := (ceil_half_spec (show 0 < xi Pm (Pm.c.n - 1) by linarith)).2
    rw [← hsn] at hc
    have h' : 2 < sS Pm Pm.c.n := (Nat.cast_lt (α := ℝ)).1 (by push_cast; linarith)
    exact_mod_cast (show 3 ≤ sS Pm Pm.c.n from h')
  have hθ0 : 0 ≤ 2 * (sS Pm Pm.c.n : ℝ) - xi Pm (Pm.c.n - 1) := by
    have hsn := hs Pm.c.n hbn le_rfl
    have hc := (ceil_half_spec (show 0 < xi Pm (Pm.c.n - 1) by
      linarith [hA Pm.c.n hbn le_rfl])).2
    rw [← hsn] at hc; linarith
  have hG := Gf_le_one hθ0
  have hG0 := Gf_nonneg hθ0
  have hA0 : (0 : ℝ) ≤ 75 * Pm.c.n + 12 * cxi Pm ^ 2 := by positivity
  have hpart1 : (75 * Pm.c.n + 12 * cxi Pm ^ 2) *
      (Gf (2 * sS Pm Pm.c.n - xi Pm (Pm.c.n - 1)) / (sS Pm Pm.c.n : ℝ) ^ 2 +
        1 / sS Pm Pm.c.n) ≤ (75 * Pm.c.n + 12 * cxi Pm ^ 2) * (4 / 9) := by
    apply mul_le_mul_of_nonneg_left _ hA0
    have e1 : Gf (2 * sS Pm Pm.c.n - xi Pm (Pm.c.n - 1)) / (sS Pm Pm.c.n : ℝ) ^ 2 ≤ 1 / 9 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    have e2 : 1 / (sS Pm Pm.c.n : ℝ) ≤ 1 / 3 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    linarith
  have hlogη : logp η = Real.log (Pm.L / 10) := by
    unfold logp
    have hL10 : 10 ≤ Pm.L := h.hL
    rw [hη, max_eq_right]
    · rw [Real.log_div (by norm_num) hLp.ne', Real.log_div hLp.ne' (by norm_num)]; ring
    · rw [neg_nonneg]
      apply Real.log_nonpos (by positivity)
      rw [div_le_one hLp]; linarith
  have hsb1 := h.s_le_M hb2 hεnum hA hbn
  have hlL : 0 ≤ Real.log (Pm.L / 10) :=
    Real.log_nonneg (by rw [le_div_iff₀ (by norm_num)]; linarith [h.hL])
  have hpart2 : (xi Pm Pm.bstar / 2 + 1) * logp η * ((sS Pm (Pm.bstar + 1) : ℝ) - sS Pm Pm.c.n + 1) ≤
      M * Real.log (Pm.L / 10) * (M + 1) := by
    rw [hlogη, ← hM]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have : (0 : ℝ) ≤ sS Pm Pm.c.n := Nat.cast_nonneg _
    linarith
  have hrest : ∑ l ∈ Ioc (Pm.bstar + 1) Pm.c.n, (sS Pm l : ℝ) * Real.log (1 / Pm.delta (l - 1)) ≤
      Real.log 16 * (2.5 * Pm.c.n + 2 * cxi Pm * √(Pm.c.n : ℝ)) +
        ((75 * Pm.c.n + 12 * cxi Pm ^ 2) * (4 / 9) + M * Real.log (Pm.L / 10) * (M + 1)) := by
    have h1 := sum_le_sum hrest_term
    rw [hre, hgsplit] at h1
    have h2 : Real.log 16 * ∑ m ∈ Icc (Pm.bstar + 1) (Pm.c.n - 1), (sS Pm m : ℝ) ≤
        Real.log 16 * (2.5 * Pm.c.n + 2 * cxi Pm * √(Pm.c.n : ℝ)) :=
      mul_le_mul_of_nonneg_left hs1 (Real.log_nonneg (by norm_num))
    linarith
  linarith

/-- (33): the full bound -/
theorem Hyp.sum_eps_le (h : Hyp Pm) (hb2 : 2 ≤ Pm.bstar) (hbn : Pm.bstar < Pm.c.n)
    (hεnum : EpsNum Pm) (hA : CaseA Pm) :
    Pm.L * ∑ l ∈ Ioc Pm.bstar Pm.c.n, (sS Pm l : ℝ) * epsL Pm l ≤
      Pm.w * (12.5 * Pm.c.n + 2 * cxi Pm ^ 2 * (Real.log Pm.c.n - Real.log Pm.bstar)) +
        (Real.log (4 / Pm.eps) + 10) * (2.5 * Pm.c.n + 2 * cxi Pm * √(Pm.c.n : ℝ)) +
        (2.5 * Pm.c.n + 16 * cxi Pm * √(Pm.c.n : ℝ)) +
        ((xi Pm Pm.bstar / 2 + 1) * Real.log 8 +
          Real.log 16 * (2.5 * Pm.c.n + 2 * cxi Pm * √(Pm.c.n : ℝ)) +
          ((75 * Pm.c.n + 12 * cxi Pm ^ 2) * (4 / 9) +
            (xi Pm Pm.bstar / 2 + 1) * Real.log (Pm.L / 10) * (xi Pm Pm.bstar / 2 + 1 + 1))) := by
  have hc0 := Hyp.cxi_nonneg hA hbn
  have hsb := h.s_bound hb2 hεnum hA
  have hs0 : ∀ l ∈ Ioc Pm.bstar Pm.c.n, (0 : ℝ) ≤ sS Pm l := fun _ _ => Nat.cast_nonneg _
  have h1 := abs_sum_sq_le (fun l => (sS Pm l : ℝ)) Pm.bstar Pm.c.n (cxi Pm) (by omega) hbn.le hs0 hsb
  have h2 := abs_sum_le (fun l => (sS Pm l : ℝ)) Pm.bstar Pm.c.n (cxi Pm) (by omega) hc0 hsb
  have h3 := abs_sum_log_le (fun l => (sS Pm l : ℝ)) Pm.bstar Pm.c.n (cxi Pm) (by omega) hc0 hs0 hsb
  have h4 := h.sum_delta_le hb2 hbn hεnum hA
  try simp only at h1 h2 h3
  rw [mul_sum, sum_congr rfl (fun l hl => h.decomp (by omega) l hl)]
  simp only [sum_add_distrib]
  have e1 : ∑ l ∈ Ioc Pm.bstar Pm.c.n, (sS Pm l : ℝ) ^ 2 * Pm.w =
      Pm.w * ∑ l ∈ Ioc Pm.bstar Pm.c.n, (sS Pm l : ℝ) ^ 2 := by
    rw [mul_sum]; apply sum_congr rfl; intro _ _; ring
  have e2 : ∑ l ∈ Ioc Pm.bstar Pm.c.n, (sS Pm l : ℝ) * Real.log (4 / Pm.eps) =
      Real.log (4 / Pm.eps) * ∑ l ∈ Ioc Pm.bstar Pm.c.n, (sS Pm l : ℝ) := by
    rw [mul_sum]; apply sum_congr rfl; intro _ _; ring
  have e3 : ∑ l ∈ Ioc Pm.bstar Pm.c.n, 10 * (sS Pm l : ℝ) =
      10 * ∑ l ∈ Ioc Pm.bstar Pm.c.n, (sS Pm l : ℝ) := by rw [mul_sum]
  rw [e1, e2, e3]
  have hw := h.hw0
  have hlog4 : 0 ≤ Real.log (4 / Pm.eps) := by
    apply Real.log_nonneg; rw [le_div_iff₀ h.heps0]; linarith [h.heps1]
  have hb1 : Pm.w * ∑ l ∈ Ioc Pm.bstar Pm.c.n, (sS Pm l : ℝ) ^ 2 ≤
      Pm.w * (12.5 * Pm.c.n + 2 * cxi Pm ^ 2 * (Real.log Pm.c.n - Real.log Pm.bstar)) :=
    mul_le_mul_of_nonneg_left h1 hw.le
  have hb2' : Real.log (4 / Pm.eps) * ∑ l ∈ Ioc Pm.bstar Pm.c.n, (sS Pm l : ℝ) ≤
      Real.log (4 / Pm.eps) * (2.5 * Pm.c.n + 2 * cxi Pm * √(Pm.c.n : ℝ)) :=
    mul_le_mul_of_nonneg_left h2 hlog4
  have hb3 : 10 * ∑ l ∈ Ioc Pm.bstar Pm.c.n, (sS Pm l : ℝ) ≤
      10 * (2.5 * Pm.c.n + 2 * cxi Pm * √(Pm.c.n : ℝ)) := by linarith
  have e4 : (Real.log (4 / Pm.eps) + 10) * (2.5 * Pm.c.n + 2 * cxi Pm * √(Pm.c.n : ℝ)) =
      Real.log (4 / Pm.eps) * (2.5 * Pm.c.n + 2 * cxi Pm * √(Pm.c.n : ℝ)) +
        10 * (2.5 * Pm.c.n + 2 * cxi Pm * √(Pm.c.n : ℝ)) := by ring
  rw [e4]
  linarith

end PXc
end PrimesX6Aux
end X
end SpherePack
