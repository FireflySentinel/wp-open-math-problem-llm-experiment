import SpherePack.PrimesX6Aux5

/-!
# (8.3) for the actual parameters: `L ∑_{b_* < l ≤ n} s_l ε_l = O(n)`, summed over the whole back range
(`2 ≤ s_l ≤ h`).
-/

open Finset Real
noncomputable section
namespace SpherePack
namespace X
namespace PrimesX6Aux

/-! ### Abstract sums under `σ_l ≤ k₀ + c/√(2l-1)` -/

section AbsSums
variable (σ : ℕ → ℝ) (a n : ℕ) (k₀ c : ℝ)

lemma abs_sum_le (hk : 0 ≤ k₀) (hc : 0 ≤ c)
    (hσ : ∀ l ∈ Ioc a n, σ l ≤ k₀ + c / √(2 * (l : ℝ) - 1)) :
    ∑ l ∈ Ioc a n, σ l ≤ k₀ * n + 2 * c * √(n : ℝ) := by
  have hterm : ∀ l ∈ Ioc a n, σ l ≤ k₀ + c * (1 / √(l : ℝ)) := by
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
  calc ∑ l ∈ Ioc a n, σ l ≤ ∑ l ∈ Ioc a n, (k₀ + c * (1 / √(l : ℝ))) := sum_le_sum hterm
    _ = k₀ * (Ioc a n).card + c * ∑ l ∈ Ioc a n, 1 / √(l : ℝ) := by
        rw [sum_add_distrib, sum_const, nsmul_eq_mul, mul_sum]; ring
    _ ≤ k₀ * n + c * (2 * √(n : ℝ)) := by
        have h1 : c * ∑ l ∈ Ioc a n, 1 / √(l : ℝ) ≤ c * (2 * √(n : ℝ)) :=
          mul_le_mul_of_nonneg_left (hsub.trans hsq) hc
        have h2 : k₀ * (Ioc a n).card ≤ k₀ * n := mul_le_mul_of_nonneg_left hcard hk
        linarith
    _ = k₀ * n + 2 * c * √(n : ℝ) := by ring

lemma abs_sq_le (hσ0 : ∀ l ∈ Ioc a n, 0 ≤ σ l)
    (hσ : ∀ l ∈ Ioc a n, σ l ≤ k₀ + c / √(2 * (l : ℝ) - 1)) (l : ℕ) (hl : l ∈ Ioc a n) :
    σ l ^ 2 ≤ 2 * k₀ ^ 2 + 2 * (c ^ 2 / (2 * l - 1)) := by
  have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast (show 1 ≤ l by simp at hl; omega)
  have h2l : (0 : ℝ) < 2 * (l : ℝ) - 1 := by linarith
  have hsq : (c / √(2 * (l : ℝ) - 1)) ^ 2 = c ^ 2 / (2 * l - 1) := by
    rw [div_pow, Real.sq_sqrt h2l.le]
  have := pow_le_pow_left₀ (hσ0 l hl) (hσ l hl) 2
  rw [← hsq]
  nlinarith [sq_nonneg (k₀ - c / √(2 * (l : ℝ) - 1))]

lemma abs_sum_sq_le (ha : 1 ≤ a) (han : a ≤ n) (hσ0 : ∀ l ∈ Ioc a n, 0 ≤ σ l)
    (hσ : ∀ l ∈ Ioc a n, σ l ≤ k₀ + c / √(2 * (l : ℝ) - 1)) :
    ∑ l ∈ Ioc a n, σ l ^ 2 ≤ 2 * k₀ ^ 2 * n + 2 * c ^ 2 * (Real.log n - Real.log a) := by
  have hterm : ∀ l ∈ Ioc a n, σ l ^ 2 ≤ 2 * k₀ ^ 2 + 2 * c ^ 2 * (1 / (l : ℝ)) := by
    intro l hl
    have h1 := abs_sq_le σ a n k₀ c hσ0 hσ l hl
    have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast (show 1 ≤ l by simp at hl; omega)
    have h2 : c ^ 2 / (2 * l - 1) ≤ c ^ 2 * (1 / (l : ℝ)) := by
      rw [mul_one_div]
      apply div_le_div_of_nonneg_left (sq_nonneg c) (by linarith) (by linarith)
    linarith
  have hcard : ((Ioc a n).card : ℝ) ≤ n := by
    have : (Ioc a n).card ≤ n := by simp
    exact_mod_cast this
  have hlog := sum_inv_le_log a n ha han
  calc ∑ l ∈ Ioc a n, σ l ^ 2 ≤ ∑ l ∈ Ioc a n, (2 * k₀ ^ 2 + 2 * c ^ 2 * (1 / (l : ℝ))) :=
        sum_le_sum hterm
    _ = 2 * k₀ ^ 2 * (Ioc a n).card + 2 * c ^ 2 * ∑ l ∈ Ioc a n, 1 / (l : ℝ) := by
        rw [sum_add_distrib, sum_const, nsmul_eq_mul, mul_sum]; ring
    _ ≤ 2 * k₀ ^ 2 * n + 2 * c ^ 2 * (Real.log n - Real.log a) := by
        have h1 : 2 * c ^ 2 * ∑ l ∈ Ioc a n, 1 / (l : ℝ) ≤ 2 * c ^ 2 * (Real.log n - Real.log a) :=
          mul_le_mul_of_nonneg_left hlog (by positivity)
        have h2 : 2 * k₀ ^ 2 * (Ioc a n).card ≤ 2 * k₀ ^ 2 * n :=
          mul_le_mul_of_nonneg_left hcard (by positivity)
        linarith

lemma abs_sq_mul_le (hσ0 : ∀ l ∈ Ioc a n, 0 ≤ σ l)
    (hσ : ∀ l ∈ Ioc a n, σ l ≤ k₀ + c / √(2 * (l : ℝ) - 1)) (l : ℕ) (hl : l ∈ Ioc a n) :
    5 * σ l ^ 2 * l ≤ 10 * k₀ ^ 2 * n + 10 * c ^ 2 := by
  have h1 := abs_sq_le σ a n k₀ c hσ0 hσ l hl
  have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast (show 1 ≤ l by simp at hl; omega)
  have hln : (l : ℝ) ≤ n := by exact_mod_cast (show l ≤ n by simp at hl; omega)
  have h2l : (0 : ℝ) < 2 * (l : ℝ) - 1 := by linarith
  have h2 : c ^ 2 / (2 * l - 1) * l ≤ c ^ 2 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ h2l]
    nlinarith [sq_nonneg c]
  have h3 : σ l ^ 2 * l ≤ 2 * k₀ ^ 2 * l + 2 * (c ^ 2 / (2 * l - 1) * l) := by
    have := mul_le_mul_of_nonneg_right h1 (show (0 : ℝ) ≤ l by linarith)
    linarith
  have h4 : 2 * k₀ ^ 2 * (l : ℝ) ≤ 2 * k₀ ^ 2 * n := mul_le_mul_of_nonneg_left hln (by positivity)
  nlinarith

lemma abs_sum_log_le (hk : 0 ≤ k₀) (hc : 0 ≤ c) (hσ0 : ∀ l ∈ Ioc a n, 0 ≤ σ l)
    (hσ : ∀ l ∈ Ioc a n, σ l ≤ k₀ + c / √(2 * (l : ℝ) - 1)) (ha : 1 ≤ a) :
    ∑ l ∈ Ioc a n, σ l * Real.log (n / ((l : ℝ) - 1)) ≤ k₀ * n + 16 * c * √(n : ℝ) := by
  set g : ℕ → ℝ := fun m => k₀ * Real.log (n / (m : ℝ)) + c * (Real.log (n / (m : ℝ)) / √(m : ℝ))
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
        ≤ (k₀ + c / √((l : ℝ) - 1)) * Real.log (n / ((l : ℝ) - 1)) := by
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
  have hsplit : ∑ m ∈ Icc 1 n, g m = k₀ * ∑ m ∈ Icc 1 n, Real.log (n / (m : ℝ)) +
      c * ∑ m ∈ Icc 1 n, Real.log (n / (m : ℝ)) / √(m : ℝ) := by
    simp only [hg]; rw [sum_add_distrib, mul_sum, mul_sum]
  have h1 := sum_log_div_le n
  have h2 := sum_log_div_sqrt_le n
  have h3 : c * ∑ m ∈ Icc 1 n, Real.log (n / (m : ℝ)) / √(m : ℝ) ≤ c * (16 * √(n : ℝ)) :=
    mul_le_mul_of_nonneg_left h2 hc
  have h4 : k₀ * ∑ m ∈ Icc 1 n, Real.log (n / (m : ℝ)) ≤ k₀ * n := mul_le_mul_of_nonneg_left h1 hk
  calc ∑ l ∈ Ioc a n, σ l * Real.log (n / ((l : ℝ) - 1)) ≤ ∑ l ∈ Ioc a n, g (l - 1) :=
        sum_le_sum hterm
    _ ≤ ∑ m ∈ Icc 1 n, g m := by rw [hre]; exact hsub
    _ ≤ k₀ * n + 16 * c * √(n : ℝ) := by rw [hsplit]; linarith

end AbsSums

namespace PXc
variable {Pm : PX}

/-- the δ-part of (8.3) -/
theorem sum_delta_le (h : Pm.RecHyp) (hL : 10 ^ 10 ≤ Pm.L) (hEK : Pm.E ≤ Pm.K) :
    ∑ l ∈ Ioc Pm.bstar Pm.c.n, (sS Pm l : ℝ) * Real.log (1 / Pm.delta (l - 1)) ≤
      (Pm.xiL Pm.bstar / 2 + 1) * Real.log 8 +
        Real.log 16 * (10 * Pm.c.n + 2 * Pm.K * √(Pm.c.n : ℝ)) +
        ((1000 * Pm.c.n + 10 * Pm.K ^ 2) * (3 / 4) +
          (Pm.xiL Pm.bstar / 2 + 1) * Real.log (Pm.L / 10) * (Pm.xiL Pm.bstar / 2 + 1 + 1)) := by
  have hB := backHyp h
  have hbn := h.bn
  have hb2 := rec_bstar_two h
  have hLp := rec_Lpos h
  have hK0 : 0 ≤ Pm.K := le_trans (by have := rec_Lpos h; positivity) h.KL3
  set M := Pm.xiL Pm.bstar / 2 + 1 with hM
  have hxb : 3 < Pm.xiL Pm.bstar := xi_gt3 h Pm.bstar (by omega) hbn.le
  have hM0 : 0 ≤ M := by rw [hM]; linarith
  have hsplit : Ioc Pm.bstar Pm.c.n = insert (Pm.bstar + 1) (Ioc (Pm.bstar + 1) Pm.c.n) := by
    ext x; simp; omega
  rw [hsplit, sum_insert (by simp)]
  -- first term
  have hfirst : (sS Pm (Pm.bstar + 1) : ℝ) * Real.log (1 / Pm.delta (Pm.bstar + 1 - 1)) ≤
      M * Real.log 8 := by
    simp only [Nat.add_sub_cancel]
    have hδ : Pm.delta Pm.bstar = 1 / 8 := (Pm.F_front Pm.bstar hb2 le_rfl).2
    rw [hδ, one_div_one_div]
    have hsM := hB.s_le (Pm.bstar + 1) (by omega) (by omega)
    exact mul_le_mul_of_nonneg_right hsM (Real.log_nonneg (by norm_num))
  -- the remaining terms
  set η := 10 / Pm.L with hη
  have hηpos : 0 < η := by positivity
  set g : ℕ → ℝ := fun m => (sS Pm m : ℝ) * Real.log 16 +
    (sS Pm m : ℝ) * logp (2 * sS Pm m - Pm.xiL (m - 1) + η) with hg
  have hrest_term : ∀ l ∈ Ioc (Pm.bstar + 1) Pm.c.n,
      (sS Pm l : ℝ) * Real.log (1 / Pm.delta (l - 1)) ≤ g (l - 1) := by
    intro l hl
    have hl' := mem_Ioc.1 hl
    have hmono : (sS Pm l : ℝ) ≤ sS Pm (l - 1) := by exact_mod_cast s_mono h l hl'.1 hl'.2
    rw [log_delta_eq h l hl'.1]
    simp only [hg]
    have hs0 : (0 : ℝ) ≤ sS Pm l := Nat.cast_nonneg _
    have hL16 : 0 ≤ Real.log 16 := Real.log_nonneg (by norm_num)
    have hlp := logp_nonneg (2 * sS Pm (l - 1) - Pm.xiL (l - 1 - 1) + η)
    have := mul_le_mul_of_nonneg_right hmono (add_nonneg hL16 hlp)
    linarith
  have hre : ∑ l ∈ Ioc (Pm.bstar + 1) Pm.c.n, g (l - 1) =
      ∑ m ∈ Icc (Pm.bstar + 1) (Pm.c.n - 1), g m := by
    apply Finset.sum_nbij' (fun l => l - 1) (fun m => m + 1)
    · intro l hl; simp at hl ⊢; omega
    · intro m hm; simp at hm ⊢; omega
    · intro l hl; simp at hl; omega
    · intro m _; simp
    · intro l _; rfl
  have hgsplit : ∑ m ∈ Icc (Pm.bstar + 1) (Pm.c.n - 1), g m =
      Real.log 16 * ∑ m ∈ Icc (Pm.bstar + 1) (Pm.c.n - 1), (sS Pm m : ℝ) +
        ∑ m ∈ Icc (Pm.bstar + 1) (Pm.c.n - 1),
          (sS Pm m : ℝ) * logp (2 * sS Pm m - Pm.xiL (m - 1) + η) := by
    simp only [hg]; rw [sum_add_distrib, mul_sum]; congr 1; apply sum_congr rfl; intro m _; ring
  have hsb := s_bound h hL hEK
  have hs1 : ∑ m ∈ Icc (Pm.bstar + 1) (Pm.c.n - 1), (sS Pm m : ℝ) ≤
      10 * Pm.c.n + 2 * Pm.K * √(Pm.c.n : ℝ) := by
    have hsub : ∑ m ∈ Icc (Pm.bstar + 1) (Pm.c.n - 1), (sS Pm m : ℝ) ≤
        ∑ m ∈ Ioc Pm.bstar Pm.c.n, (sS Pm m : ℝ) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro x hx; simp at hx ⊢; omega
      · intro i _ _; positivity
    exact hsub.trans (abs_sum_le (fun l => (sS Pm l : ℝ)) Pm.bstar Pm.c.n 10 Pm.K (by norm_num) hK0 hsb)
  have hAbound : ∀ l, Pm.bstar < l → l ≤ Pm.c.n →
      5 * (sS Pm l : ℝ) ^ 2 * l ≤ 1000 * Pm.c.n + 10 * Pm.K ^ 2 := by
    intro l hl hln
    have := abs_sq_mul_le (fun l => (sS Pm l : ℝ)) Pm.bstar Pm.c.n 10 Pm.K
      (fun l _ => Nat.cast_nonneg _) hsb l (mem_Ioc.2 ⟨hl, hln⟩)
    linarith
  have hds := hB.delta_sum η (1000 * Pm.c.n + 10 * Pm.K ^ 2) hηpos Pm.c.n hbn le_rfl hAbound
  have hs2 : ∑ m ∈ Icc (Pm.bstar + 1) (Pm.c.n - 1),
        (sS Pm m : ℝ) * logp (2 * sS Pm m - Pm.xiL (m - 1) + η) ≤
      ∑ m ∈ Icc (Pm.bstar + 1) Pm.c.n, (sS Pm m : ℝ) * logp (2 * sS Pm m - Pm.xiL (m - 1) + η) := by
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro x hx; simp at hx ⊢; omega
    · intro i _ _; have := logp_nonneg (2 * sS Pm i - Pm.xiL (i - 1) + η); positivity
  have hsn2 : (2 : ℝ) ≤ sS Pm Pm.c.n := by exact_mod_cast hB.hs2 Pm.c.n hbn le_rfl
  have hθ0 : 0 ≤ 2 * (sS Pm Pm.c.n : ℝ) - Pm.xiL (Pm.c.n - 1) := by
    have := (hB.ceil_spec Pm.c.n hbn le_rfl).2; linarith
  have hG := Gf_le_one hθ0
  have hG0 := Gf_nonneg hθ0
  have hA0 : (0 : ℝ) ≤ 1000 * Pm.c.n + 10 * Pm.K ^ 2 := by positivity
  have hpart1 : (1000 * Pm.c.n + 10 * Pm.K ^ 2) *
      (Gf (2 * sS Pm Pm.c.n - Pm.xiL (Pm.c.n - 1)) / (sS Pm Pm.c.n : ℝ) ^ 2 +
        1 / sS Pm Pm.c.n) ≤ (1000 * Pm.c.n + 10 * Pm.K ^ 2) * (3 / 4) := by
    apply mul_le_mul_of_nonneg_left _ hA0
    have e1 : Gf (2 * sS Pm Pm.c.n - Pm.xiL (Pm.c.n - 1)) / (sS Pm Pm.c.n : ℝ) ^ 2 ≤ 1 / 4 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    have e2 : 1 / (sS Pm Pm.c.n : ℝ) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    linarith
  have hL10 : 10 ≤ Pm.L := by linarith [h.L_big]
  have hlogη : logp η = Real.log (Pm.L / 10) := by
    unfold logp
    rw [hη, max_eq_right]
    · rw [Real.log_div (by norm_num) hLp.ne', Real.log_div hLp.ne' (by norm_num)]; ring
    · rw [neg_nonneg]
      apply Real.log_nonpos (by positivity)
      rw [div_le_one hLp]; linarith
  have hsb1 := hB.s_le (Pm.bstar + 1) (by omega) (by omega)
  have hlL : 0 ≤ Real.log (Pm.L / 10) :=
    Real.log_nonneg (by rw [le_div_iff₀ (by norm_num)]; linarith)
  have hpart2 : (Pm.xiL Pm.bstar / 2 + 1) * logp η *
      ((sS Pm (Pm.bstar + 1) : ℝ) - sS Pm Pm.c.n + 1) ≤ M * Real.log (Pm.L / 10) * (M + 1) := by
    rw [hlogη, ← hM]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have : (0 : ℝ) ≤ sS Pm Pm.c.n := Nat.cast_nonneg _
    linarith
  have hrest : ∑ l ∈ Ioc (Pm.bstar + 1) Pm.c.n, (sS Pm l : ℝ) * Real.log (1 / Pm.delta (l - 1)) ≤
      Real.log 16 * (10 * Pm.c.n + 2 * Pm.K * √(Pm.c.n : ℝ)) +
        ((1000 * Pm.c.n + 10 * Pm.K ^ 2) * (3 / 4) + M * Real.log (Pm.L / 10) * (M + 1)) := by
    have h1 := sum_le_sum hrest_term
    rw [hre, hgsplit] at h1
    have h2 : Real.log 16 * ∑ m ∈ Icc (Pm.bstar + 1) (Pm.c.n - 1), (sS Pm m : ℝ) ≤
        Real.log 16 * (10 * Pm.c.n + 2 * Pm.K * √(Pm.c.n : ℝ)) :=
      mul_le_mul_of_nonneg_left hs1 (Real.log_nonneg (by norm_num))
    linarith
  linarith

/-- (8.3): `L ∑ s_l ε_l` -/
theorem sum_eps_le (h : Pm.RecHyp) (hL : 10 ^ 10 ≤ Pm.L) (hEK : Pm.E ≤ Pm.K) :
    Pm.L * ∑ l ∈ Ioc Pm.bstar Pm.c.n, (sS Pm l : ℝ) * epsL Pm l ≤
      Pm.w * (200 * Pm.c.n + 2 * Pm.K ^ 2 * (Real.log Pm.c.n - Real.log Pm.bstar)) +
        (Real.log (4 / Pm.eps) + 10) * (10 * Pm.c.n + 2 * Pm.K * √(Pm.c.n : ℝ)) +
        (10 * Pm.c.n + 16 * Pm.K * √(Pm.c.n : ℝ)) +
        ((Pm.xiL Pm.bstar / 2 + 1) * Real.log 8 +
          Real.log 16 * (10 * Pm.c.n + 2 * Pm.K * √(Pm.c.n : ℝ)) +
          ((1000 * Pm.c.n + 10 * Pm.K ^ 2) * (3 / 4) +
            (Pm.xiL Pm.bstar / 2 + 1) * Real.log (Pm.L / 10) * (Pm.xiL Pm.bstar / 2 + 1 + 1))) := by
  have hbn := h.bn
  have hb2 := rec_bstar_two h
  have hK0 : 0 ≤ Pm.K := le_trans (by have := rec_Lpos h; positivity) h.KL3
  have hsb := s_bound h hL hEK
  have hs0 : ∀ l ∈ Ioc Pm.bstar Pm.c.n, (0 : ℝ) ≤ sS Pm l := fun _ _ => Nat.cast_nonneg _
  have h1 := abs_sum_sq_le (fun l => (sS Pm l : ℝ)) Pm.bstar Pm.c.n 10 Pm.K (by omega) hbn.le hs0 hsb
  have h2 := abs_sum_le (fun l => (sS Pm l : ℝ)) Pm.bstar Pm.c.n 10 Pm.K (by norm_num) hK0 hsb
  have h3 := abs_sum_log_le (fun l => (sS Pm l : ℝ)) Pm.bstar Pm.c.n 10 Pm.K (by norm_num) hK0 hs0 hsb
    (by omega)
  have h4 := sum_delta_le h hL hEK
  try simp only at h1 h2 h3
  rw [mul_sum, sum_congr rfl (fun l hl => decomp h l hl)]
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
  have hw := h.w0
  have hlog4 : 0 ≤ Real.log (4 / Pm.eps) := by
    apply Real.log_nonneg; rw [le_div_iff₀ h.eps0]; linarith [h.eps1]
  have hb1 : Pm.w * ∑ l ∈ Ioc Pm.bstar Pm.c.n, (sS Pm l : ℝ) ^ 2 ≤
      Pm.w * (200 * Pm.c.n + 2 * Pm.K ^ 2 * (Real.log Pm.c.n - Real.log Pm.bstar)) := by
    apply mul_le_mul_of_nonneg_left _ hw.le
    have : (2 : ℝ) * 10 ^ 2 * Pm.c.n = 200 * Pm.c.n := by norm_num
    linarith
  have hb2' : Real.log (4 / Pm.eps) * ∑ l ∈ Ioc Pm.bstar Pm.c.n, (sS Pm l : ℝ) ≤
      Real.log (4 / Pm.eps) * (10 * Pm.c.n + 2 * Pm.K * √(Pm.c.n : ℝ)) :=
    mul_le_mul_of_nonneg_left h2 hlog4
  have hb3 : 10 * ∑ l ∈ Ioc Pm.bstar Pm.c.n, (sS Pm l : ℝ) ≤
      10 * (10 * Pm.c.n + 2 * Pm.K * √(Pm.c.n : ℝ)) := by linarith
  have e4 : (Real.log (4 / Pm.eps) + 10) * (10 * Pm.c.n + 2 * Pm.K * √(Pm.c.n : ℝ)) =
      Real.log (4 / Pm.eps) * (10 * Pm.c.n + 2 * Pm.K * √(Pm.c.n : ℝ)) +
        10 * (10 * Pm.c.n + 2 * Pm.K * √(Pm.c.n : ℝ)) := by ring
  rw [e4]
  linarith

end PXc
end PrimesX6Aux
end X
end SpherePack
