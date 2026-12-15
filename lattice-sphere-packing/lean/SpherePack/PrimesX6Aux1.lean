import Mathlib

/-!
# Abstract analysis for §8 of the paper (Proposition 8.1)

* the piecewise linear `Ψ` and the back recursion `l ξ_l = (l-1) ξ_{l-1} + s_l + λ + ε_l` (8.1), (8.2),
  under the facts of Lemma 7.3: `ξ_l` decreases on the whole back range, `s_l ≥ 2`,
  `s_l/5 ≤ l(ξ_{l-1} - ξ_l) ≤ 2 s_l`;
* the potential bound for `∑ s_l log⁺(1/(θ_l + η))` used in (8.3).
-/

open Finset Real
noncomputable section
namespace SpherePack
namespace X
namespace PrimesX6Aux

/-! ### The piecewise linear `Ψ` -/

/-- the linear piece `ψ_s(t) = (s - 1 - λ)(t - s - λ)` -/
def psiL (lam : ℝ) (s : ℕ) (t : ℝ) : ℝ := ((s : ℝ) - 1 - lam) * (t - s - lam)

/-- `Ψ(t) = ψ_{⌈t/2⌉}(t)` -/
def Psi (lam t : ℝ) : ℝ := psiL lam ⌈t / 2⌉₊ t

lemma psiL_sub (lam t : ℝ) (s r : ℕ) :
    psiL lam s t - psiL lam r t = ((s : ℝ) - r) * (t - s - r + 1) := by
  unfold psiL; ring

lemma ceil_half_spec {t : ℝ} (ht : 0 < t) :
    2 * (⌈t / 2⌉₊ : ℝ) - 2 < t ∧ t ≤ 2 * (⌈t / 2⌉₊ : ℝ) := by
  have h1 := Nat.ceil_lt_add_one (show 0 ≤ t / 2 by positivity)
  have h2 := Nat.le_ceil (t / 2)
  constructor <;> linarith

/-- every linear piece lies below `Ψ` (convexity) -/
lemma psiL_le_Psi (lam : ℝ) {t : ℝ} (ht : 0 < t) (r : ℕ) : psiL lam r t ≤ Psi lam t := by
  unfold Psi
  have h := psiL_sub lam t ⌈t / 2⌉₊ r
  obtain ⟨h1, h2⟩ := ceil_half_spec ht
  set s := ⌈t / 2⌉₊
  have : 0 ≤ ((s : ℝ) - r) * (t - s - r + 1) := by
    rcases le_or_gt (r : ℝ) s with hrs | hrs
    · rcases eq_or_lt_of_le hrs with heq | hlt
      · rw [heq]; simp
      · have : (r : ℝ) + 1 ≤ s := by exact_mod_cast (show r + 1 ≤ s by exact_mod_cast hlt)
        apply mul_nonneg <;> linarith
    · have : (s : ℝ) + 1 ≤ r := by exact_mod_cast (show s + 1 ≤ r by exact_mod_cast hrs)
      apply mul_nonneg_of_nonpos_of_nonpos <;> linarith
  linarith

/-- `ξ ≤ 3 + λ + Ψ(ξ)/(2-λ)` -/
lemma le_of_Psi (lam : ℝ) (hlam : lam < 2) {t : ℝ} (ht : 0 < t) :
    t ≤ 3 + lam + Psi lam t / (2 - lam) := by
  have h := psiL_le_Psi lam ht 3
  unfold psiL at h
  have h2 : (0 : ℝ) < 2 - lam := by linarith
  rw [← sub_le_iff_le_add', le_div_iff₀ h2]
  push_cast at h
  nlinarith

lemma Psi_le_sq (lam : ℝ) (h0 : 0 ≤ lam) (h1 : lam ≤ 1) {t : ℝ} (ht : 2 < t) :
    Psi lam t ≤ t ^ 2 / 4 := by
  unfold Psi psiL
  obtain ⟨hs1, hs2⟩ := ceil_half_spec (by linarith : 0 < t)
  have hs' : 1 < ⌈t / 2⌉₊ := Nat.one_lt_cast.1 (show (1 : ℝ) < ⌈t / 2⌉₊ by linarith)
  have hs : (2 : ℝ) ≤ (⌈t / 2⌉₊ : ℝ) := by exact_mod_cast hs'
  nlinarith [sq_nonneg (t / 2 - (⌈t / 2⌉₊ : ℝ) + 1 + lam)]

/-! ### The back recursion -/

/-- the back recursion `l ξ_l = (l-1) ξ_{l-1} + s_l + λ + ε_l`, `s_l = ⌈ξ_{l-1}/2⌉`, with the facts of Lemma 7.3 -/
structure BackHyp (lam : ℝ) (ξ ε : ℕ → ℝ) (s : ℕ → ℕ) (l₀ Nmax : ℕ) : Prop where
  hs : ∀ l, l₀ < l → l ≤ Nmax → s l = ⌈ξ (l - 1) / 2⌉₊
  hrec : ∀ l, l₀ < l → l ≤ Nmax → (l : ℝ) * ξ l = ((l : ℝ) - 1) * ξ (l - 1) + s l + lam + ε l
  hpos : ∀ l, l₀ ≤ l → l ≤ Nmax → 0 < ξ l
  hs2 : ∀ l, l₀ < l → l ≤ Nmax → 2 ≤ s l
  hstep1 : ∀ l, l₀ < l → l ≤ Nmax → (s l : ℝ) / 5 ≤ l * (ξ (l - 1) - ξ l)
  hstep2 : ∀ l, l₀ < l → l ≤ Nmax → (l : ℝ) * (ξ (l - 1) - ξ l) ≤ 2 * s l

namespace BackHyp
variable {lam : ℝ} {ξ ε : ℕ → ℝ} {s : ℕ → ℕ} {l₀ Nmax : ℕ}

lemma dec (h : BackHyp lam ξ ε s l₀ Nmax) (l : ℕ) (hl : l₀ < l) (hlN : l ≤ Nmax) :
    ξ l < ξ (l - 1) := by
  have h1 := h.hstep1 l hl hlN
  have h2 : (2 : ℝ) ≤ s l := by exact_mod_cast h.hs2 l hl hlN
  have hlpos : (0 : ℝ) < l := by exact_mod_cast (show 0 < l by omega)
  have h3 : 0 < (l : ℝ) * (ξ (l - 1) - ξ l) := by linarith
  have := pos_of_mul_pos_right h3 hlpos.le
  linarith

lemma le_start (h : BackHyp lam ξ ε s l₀ Nmax) : ∀ N, l₀ ≤ N → N ≤ Nmax → ξ N ≤ ξ l₀ := by
  intro N hN hNm
  induction N with
  | zero =>
    have : l₀ = 0 := by omega
    subst this; exact le_rfl
  | succ N ih =>
    rcases eq_or_lt_of_le hN with heq | hlt
    · rw [← heq]
    have := h.dec (N + 1) hlt hNm
    simp only [Nat.add_sub_cancel] at this
    linarith [ih (by omega) (by omega)]

lemma ceil_spec (h : BackHyp lam ξ ε s l₀ Nmax) (l : ℕ) (hl : l₀ < l) (hlN : l ≤ Nmax) :
    2 * (s l : ℝ) - 2 < ξ (l - 1) ∧ ξ (l - 1) ≤ 2 * (s l : ℝ) := by
  rw [h.hs l hl hlN]; exact ceil_half_spec (h.hpos (l - 1) (by omega) (by omega))

lemma s_le (h : BackHyp lam ξ ε s l₀ Nmax) (l : ℕ) (hl : l₀ < l) (hlN : l ≤ Nmax) :
    (s l : ℝ) ≤ ξ l₀ / 2 + 1 := by
  have h1 := (h.ceil_spec l hl hlN).1
  have h2 := h.le_start (l - 1) (by omega) (by omega)
  linarith

lemma s_anti (h : BackHyp lam ξ ε s l₀ Nmax) (l : ℕ) (hl : l₀ < l) (hlN : l + 1 ≤ Nmax) :
    s (l + 1) ≤ s l := by
  rw [h.hs (l + 1) (by omega) hlN, h.hs l hl (by omega)]
  apply Nat.ceil_mono
  have := h.dec l hl (by omega)
  simp only [Nat.add_sub_cancel]
  linarith

/-- (8.2) with the crossing errors: an upper bound for `N Ψ(ξ_N)`. -/
theorem segment (h : BackHyp lam ξ ε s l₀ Nmax) :
    ∀ N, l₀ ≤ N → N ≤ Nmax →
      (N : ℝ) * Psi lam (ξ N) + 2 * (ξ l₀ / 2 + 1) * ⌈ξ N / 2⌉₊ ≤
        l₀ * Psi lam (ξ l₀) + 2 * (ξ l₀ / 2 + 1) * ⌈ξ l₀ / 2⌉₊ +
          ∑ l ∈ Ioc l₀ N, ((s l : ℝ) - 1 - lam) * ε l := by
  intro N hN hNm
  induction N with
  | zero =>
    have : l₀ = 0 := by omega
    subst this; simp
  | succ N ih =>
    rcases eq_or_lt_of_le hN with heq | hlt
    · rw [← heq]; simp
    have hN' : l₀ ≤ N := by omega
    have ih := ih hN' (by omega)
    set M := ξ l₀ / 2 + 1 with hM
    have hsN := h.hs (N + 1) hlt hNm
    simp only [Nat.add_sub_cancel] at hsN
    have hrN := h.hrec (N + 1) hlt hNm
    simp only [Nat.add_sub_cancel] at hrN
    push_cast at hrN
    obtain ⟨hc1, hc2⟩ := h.ceil_spec (N + 1) hlt hNm
    simp only [Nat.add_sub_cancel] at hc1 hc2
    have hst := h.hstep2 (N + 1) hlt hNm
    simp only [Nat.add_sub_cancel] at hst
    push_cast at hst
    have hξN1 := h.hpos (N + 1) (by omega) hNm
    have hξN := h.le_start N hN' (by omega)
    have hsM : (s (N + 1) : ℝ) ≤ M := by rw [hM]; linarith
    have hrN' : ((N : ℝ) + 1) * ξ (N + 1) = N * ξ N + s (N + 1) + lam + ε (N + 1) := by
      rw [hrN]; ring
    have hlin : ((N : ℝ) + 1) * psiL lam (s (N + 1)) (ξ (N + 1)) =
        (N : ℝ) * psiL lam (s (N + 1)) (ξ N) + ((s (N + 1) : ℝ) - 1 - lam) * ε (N + 1) := by
      unfold psiL
      linear_combination ((s (N + 1) : ℝ) - 1 - lam) * hrN'
    have hPsiN : Psi lam (ξ N) = psiL lam (s (N + 1)) (ξ N) := by unfold Psi; rw [← hsN]
    have hσ'le : (⌈ξ (N + 1) / 2⌉₊ : ℝ) ≤ s (N + 1) := by
      have hmono := h.dec (N + 1) hlt hNm
      simp only [Nat.add_sub_cancel] at hmono
      have : ⌈ξ (N + 1) / 2⌉₊ ≤ s (N + 1) := by
        rw [hsN]; exact Nat.ceil_mono (by linarith)
      exact_mod_cast this
    have hcross : ((N : ℝ) + 1) * (Psi lam (ξ (N + 1)) - psiL lam (s (N + 1)) (ξ (N + 1))) ≤
        2 * M * ((s (N + 1) : ℝ) - ⌈ξ (N + 1) / 2⌉₊) := by
      have e := psiL_sub lam (ξ (N + 1)) ⌈ξ (N + 1) / 2⌉₊ (s (N + 1))
      unfold Psi
      rw [e]
      rcases eq_or_lt_of_le hσ'le with heq | hlt'
      · rw [heq]; simp
      · have h1 : (⌈ξ (N + 1) / 2⌉₊ : ℝ) + 1 ≤ s (N + 1) := by
          have h' : ⌈ξ (N + 1) / 2⌉₊ < s (N + 1) := by exact_mod_cast hlt'
          exact_mod_cast (show ⌈ξ (N + 1) / 2⌉₊ + 1 ≤ s (N + 1) from h')
        have hN0 : (0 : ℝ) ≤ (N : ℝ) + 1 := by positivity
        have key : ((N : ℝ) + 1) * ((s (N + 1) : ℝ) + ⌈ξ (N + 1) / 2⌉₊ - 1 - ξ (N + 1)) ≤ 2 * M := by
          have h2 : (s (N + 1) : ℝ) + ⌈ξ (N + 1) / 2⌉₊ - 1 - ξ (N + 1) ≤ ξ N - ξ (N + 1) := by
            linarith
          calc ((N : ℝ) + 1) * ((s (N + 1) : ℝ) + ⌈ξ (N + 1) / 2⌉₊ - 1 - ξ (N + 1))
              ≤ ((N : ℝ) + 1) * (ξ N - ξ (N + 1)) := mul_le_mul_of_nonneg_left h2 hN0
            _ ≤ 2 * s (N + 1) := hst
            _ ≤ 2 * M := by linarith
        have hpos : 0 ≤ (s (N + 1) : ℝ) - ⌈ξ (N + 1) / 2⌉₊ := by linarith
        calc ((N : ℝ) + 1) * (((⌈ξ (N + 1) / 2⌉₊ : ℝ) - s (N + 1)) *
              (ξ (N + 1) - ⌈ξ (N + 1) / 2⌉₊ - s (N + 1) + 1))
            = (((N : ℝ) + 1) * ((s (N + 1) : ℝ) + ⌈ξ (N + 1) / 2⌉₊ - 1 - ξ (N + 1))) *
                ((s (N + 1) : ℝ) - ⌈ξ (N + 1) / 2⌉₊) := by ring
          _ ≤ (2 * M) * ((s (N + 1) : ℝ) - ⌈ξ (N + 1) / 2⌉₊) :=
              mul_le_mul_of_nonneg_right key hpos
    rw [Finset.sum_Ioc_succ_top (by omega)]
    push_cast
    have : ((N : ℝ) + 1) * Psi lam (ξ (N + 1)) ≤
        N * Psi lam (ξ N) + ((s (N + 1) : ℝ) - 1 - lam) * ε (N + 1) +
          2 * M * ((s (N + 1) : ℝ) - ⌈ξ (N + 1) / 2⌉₊) := by
      rw [hPsiN]; linarith
    have hceilN : (⌈ξ N / 2⌉₊ : ℝ) = s (N + 1) := by rw [hsN]
    rw [hceilN] at ih
    linarith

end BackHyp

/-! ### The potential for `∑ s_l log⁺(1/(θ_l + η))` (for (8.3)) -/

/-- `log⁺(1/x)` -/
def logp (x : ℝ) : ℝ := max 0 (-Real.log x)

lemma logp_nonneg (x : ℝ) : 0 ≤ logp x := le_max_left _ _

lemma logp_anti {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) : logp y ≤ logp x := by
  unfold logp
  have := Real.log_le_log hx hxy
  apply max_le_max le_rfl; linarith

/-- `G(θ) = ∫_0^θ log⁺(1/t) dt` -/
def Gf (θ : ℝ) : ℝ := if θ ≤ 1 then θ - θ * Real.log θ else 1

lemma Gf_nonneg {θ : ℝ} (h : 0 ≤ θ) : 0 ≤ Gf θ := by
  unfold Gf
  split_ifs with h1
  · rcases eq_or_lt_of_le h with h0 | h0
    · rw [← h0]; simp
    · have : Real.log θ ≤ 0 := Real.log_nonpos h h1
      nlinarith
  · norm_num

lemma Gf_le_one {θ : ℝ} (h : 0 ≤ θ) : Gf θ ≤ 1 := by
  unfold Gf
  split_ifs with h1
  · rcases eq_or_lt_of_le h with h0 | h0
    · rw [← h0]; simp
    · -- θ (1 - log θ) ≤ 1
      have := Real.add_one_le_exp (Real.log (1 / θ))
      rw [Real.exp_log (by positivity), Real.log_div one_ne_zero h0.ne', Real.log_one] at this
      have e : θ - θ * Real.log θ = θ * (1 - Real.log θ) := by ring
      rw [e]
      have : θ * (0 - Real.log θ + 1) ≤ θ * (1 / θ) := mul_le_mul_of_nonneg_left this h
      rw [mul_one_div_cancel h0.ne'] at this
      linarith
  · exact le_rfl

lemma Gf_mono {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    (b - a) * logp b ≤ Gf b - Gf a := by
  unfold logp
  by_cases hb1 : 1 ≤ b
  · have : max 0 (-Real.log b) = 0 := by
      apply max_eq_left; have := Real.log_nonneg hb1; linarith
    rw [this, mul_zero, sub_nonneg]
    -- Gf a ≤ Gf b = 1
    have hGb : Gf b = 1 ∨ b = 1 := by
      unfold Gf; split_ifs with h; · right; linarith
      · left; rfl
    rcases hGb with h | h
    · rw [h]; exact Gf_le_one ha
    · subst h
      have : Gf 1 = 1 := by unfold Gf; simp
      rw [this]; exact Gf_le_one ha
  push_neg at hb1
  have hlb : max 0 (-Real.log b) = -Real.log b := by
    apply max_eq_right
    rcases eq_or_lt_of_le (ha.trans hab) with h0 | h0
    · rw [← h0]; simp
    · have := Real.log_nonpos h0.le hb1.le; linarith
  rw [hlb]
  have hGb : Gf b = b - b * Real.log b := by unfold Gf; rw [if_pos hb1.le]
  have hGa : Gf a = a - a * Real.log a := by unfold Gf; rw [if_pos (by linarith)]
  rw [hGb, hGa]
  rcases eq_or_lt_of_le ha with h0 | h0
  · rw [← h0] at hab ⊢; simp; linarith
  · have hbpos : 0 < b := by linarith
    -- (b - a) + a log (a/b) ≥ 0
    have := Real.add_one_le_exp (Real.log (b / a))
    rw [Real.exp_log (by positivity)] at this
    have hlog : Real.log (b / a) = Real.log b - Real.log a := Real.log_div hbpos.ne' h0.ne'
    rw [hlog] at this
    have : a * (Real.log b - Real.log a + 1) ≤ a * (b / a) := mul_le_mul_of_nonneg_left this ha
    rw [mul_div_cancel₀ _ h0.ne'] at this
    nlinarith

/-- (8.3): the sum of `s_l log⁺(1/(θ_l + η))`, `θ_l = 2 s_l - ξ_{l-1}`, along the back recursion. -/
theorem BackHyp.delta_sum {lam : ℝ} {ξ ε : ℕ → ℝ} {s : ℕ → ℕ} {l₀ Nmax : ℕ}
    (h : BackHyp lam ξ ε s l₀ Nmax) (η A : ℝ) (hη : 0 < η) :
    ∀ N, l₀ < N → N ≤ Nmax →
      (∀ l, l₀ < l → l ≤ N → 5 * (s l : ℝ) ^ 2 * l ≤ A) →
      ∑ l ∈ Icc (l₀ + 1) N, (s l : ℝ) * logp (2 * s l - ξ (l - 1) + η) ≤
        A * (Gf (2 * s N - ξ (N - 1)) / (s N : ℝ) ^ 2 + 1 / s N) +
          (ξ l₀ / 2 + 1) * logp η * ((s (l₀ + 1) : ℝ) - s N + 1) := by
  have hθ : ∀ l, l₀ < l → l ≤ Nmax → 0 ≤ 2 * (s l : ℝ) - ξ (l - 1) := by
    intro l hl hlN; have := (h.ceil_spec l hl hlN).2; linarith
  have hsM : ∀ l, l₀ < l → l ≤ Nmax → (s l : ℝ) ≤ ξ l₀ / 2 + 1 := h.s_le
  have hs2 : ∀ l, l₀ < l → l ≤ Nmax → (2 : ℝ) ≤ s l := fun l hl hlN => by
    exact_mod_cast h.hs2 l hl hlN
  intro N hN hNm hA
  have hM0 : 0 ≤ ξ l₀ / 2 + 1 := by
    have := hsM (l₀ + 1) (by omega) (by omega)
    have := hs2 (l₀ + 1) (by omega) (by omega)
    linarith
  induction N with
  | zero => omega
  | succ N ih =>
    rcases eq_or_lt_of_le (show l₀ + 1 ≤ N + 1 by omega) with heq | hlt
    · -- base
      rw [← heq]
      have hl : l₀ < l₀ + 1 := by omega
      simp only [Icc_self, sum_singleton]
      have hθ0 := hθ (l₀ + 1) hl (by omega)
      have hG := Gf_nonneg hθ0
      have hs20 := hs2 (l₀ + 1) hl (by omega)
      have hAt : 0 ≤ A * (Gf (2 * s (l₀ + 1) - ξ (l₀ + 1 - 1)) / (s (l₀ + 1) : ℝ) ^ 2 +
          1 / s (l₀ + 1)) := by
        have hA0 : 0 ≤ A := by
          have h1 := hA (l₀ + 1) hl (by omega)
          have h2 : (0 : ℝ) ≤ 5 * (s (l₀ + 1) : ℝ) ^ 2 * ((l₀ + 1 : ℕ) : ℝ) := by positivity
          linarith
        positivity
      have hlog : logp (2 * s (l₀ + 1) - ξ (l₀ + 1 - 1) + η) ≤ logp η :=
        logp_anti hη (by linarith)
      have hsm := hsM (l₀ + 1) hl (by omega)
      have := logp_nonneg η
      have : (s (l₀ + 1) : ℝ) * logp (2 * s (l₀ + 1) - ξ (l₀ + 1 - 1) + η) ≤
          (ξ l₀ / 2 + 1) * logp η := by
        calc _ ≤ (s (l₀ + 1) : ℝ) * logp η := by gcongr
          _ ≤ _ := by gcongr
      nlinarith
    have hN1 : l₀ < N := by omega
    have ih' := ih hN1 (by omega) (fun l h1 h2 => hA l h1 (by omega))
    rw [Finset.sum_Icc_succ_top (by omega)]
    simp only [Nat.add_sub_cancel] at ih' ⊢
    -- notation
    have hsN1 := h.hs (N + 1) (by omega) hNm
    simp only [Nat.add_sub_cancel] at hsN1
    have hsN := h.hs N hN1 (by omega)
    obtain ⟨hc1, hc2⟩ := h.ceil_spec N hN1 (by omega)
    have hs3N := hs2 N hN1 (by omega)
    have hs3N1 := hs2 (N + 1) (by omega) hNm
    have hNpos : (0 : ℝ) < N := by
      have : 0 < N := by omega
      exact_mod_cast this
    -- the decrement `Δ = ξ_{N-1} - ξ_N ≥ s_N/(5N)`
    have hΔ : (s N : ℝ) / (5 * N) ≤ ξ (N - 1) - ξ N := by
      rw [div_le_iff₀ (by positivity)]
      have := h.hstep1 N hN1 (by omega)
      nlinarith
    have hΔ0 : 0 < (s N : ℝ) / (5 * N) := div_pos (by linarith) (by positivity)
    have hmonoN : ξ N ≤ ξ (N - 1) := by linarith
    have hs'le : s (N + 1) ≤ s N := by
      rw [hsN1, hsN]; exact Nat.ceil_mono (by linarith)
    have hlogη := logp_nonneg η
    rcases eq_or_lt_of_le hs'le with heq | hlt'
    · -- same run
      rw [heq]
      set σ := s N with hσ
      have hθN := hθ N hN1 (by omega)
      have hdiff : (2 * (σ : ℝ) - ξ N) - (2 * σ - ξ (N - 1)) = ξ (N - 1) - ξ N := by ring
      have hG := Gf_mono hθN (show 2 * (σ : ℝ) - ξ (N - 1) ≤ 2 * σ - ξ N by linarith)
      rw [hdiff] at hG
      have hΔpos : 0 < ξ (N - 1) - ξ N := by linarith
      have hθN1pos : 0 < 2 * (σ : ℝ) - ξ N := by linarith
      have hterm : (σ : ℝ) * logp (2 * σ - ξ N + η) ≤
          A * (Gf (2 * σ - ξ N) - Gf (2 * σ - ξ (N - 1))) / (σ : ℝ) ^ 2 := by
        have hAN := hA N hN1 (by omega)
        rw [← hσ] at hAN
        have h1 : logp (2 * σ - ξ N + η) ≤ logp (2 * σ - ξ N) := logp_anti hθN1pos (by linarith)
        have h2 : logp (2 * (σ : ℝ) - ξ N) ≤
            (Gf (2 * σ - ξ N) - Gf (2 * σ - ξ (N - 1))) / (ξ (N - 1) - ξ N) := by
          rw [le_div_iff₀ hΔpos]; linarith
        have hσpos : (0 : ℝ) < σ := by linarith
        have hGd : 0 ≤ Gf (2 * σ - ξ N) - Gf (2 * σ - ξ (N - 1)) := by
          have := logp_nonneg (2 * (σ : ℝ) - ξ N)
          nlinarith
        calc (σ : ℝ) * logp (2 * σ - ξ N + η) ≤ σ * logp (2 * σ - ξ N) := by gcongr
          _ ≤ σ * ((Gf (2 * σ - ξ N) - Gf (2 * σ - ξ (N - 1))) / (ξ (N - 1) - ξ N)) := by gcongr
          _ ≤ σ * ((Gf (2 * σ - ξ N) - Gf (2 * σ - ξ (N - 1))) / ((σ : ℝ) / (5 * N))) := by
              gcongr
          _ = (5 * σ ^ 2 * N) * (Gf (2 * σ - ξ N) - Gf (2 * σ - ξ (N - 1))) / (σ : ℝ) ^ 2 := by
              field_simp
          _ ≤ A * (Gf (2 * σ - ξ N) - Gf (2 * σ - ξ (N - 1))) / (σ : ℝ) ^ 2 := by
              gcongr
      have : A * (Gf (2 * (σ : ℝ) - ξ (N - 1)) / (σ : ℝ) ^ 2 + 1 / σ) +
          A * (Gf (2 * σ - ξ N) - Gf (2 * σ - ξ (N - 1))) / (σ : ℝ) ^ 2 =
          A * (Gf (2 * σ - ξ N) / (σ : ℝ) ^ 2 + 1 / σ) := by ring
      linarith
    · -- the run changes
      have hθN1 := hθ (N + 1) (by omega) hNm
      simp only [Nat.add_sub_cancel] at hθN1
      have hs1 : (s (N + 1) : ℝ) + 1 ≤ s N := by
        exact_mod_cast (show s (N + 1) + 1 ≤ s N from hlt')
      have hAN := hA N hN1 (by omega)
      have hA0 : 0 ≤ A := by
        have : (0 : ℝ) ≤ 5 * (s N : ℝ) ^ 2 * N := by positivity
        linarith
      have hsN1pos : (0 : ℝ) < s (N + 1) := by linarith
      have hM0' : 0 ≤ (ξ l₀ / 2 + 1) * logp η := by positivity
      have hterm : (s (N + 1) : ℝ) * logp (2 * s (N + 1) - ξ N + η) ≤
          (ξ l₀ / 2 + 1) * logp η * ((s N : ℝ) - s (N + 1)) := by
        have h1 : logp (2 * s (N + 1) - ξ N + η) ≤ logp η := logp_anti hη (by linarith)
        have hsm := hsM (N + 1) (by omega) hNm
        calc (s (N + 1) : ℝ) * logp (2 * s (N + 1) - ξ N + η) ≤ (ξ l₀ / 2 + 1) * logp η :=
              mul_le_mul hsm h1 (logp_nonneg _) hM0
          _ ≤ (ξ l₀ / 2 + 1) * logp η * ((s N : ℝ) - s (N + 1)) := by
              have : (1 : ℝ) ≤ (s N : ℝ) - s (N + 1) := by linarith
              nlinarith
      have hGN := Gf_le_one (hθ N hN1 (by omega))
      have hGN1 := Gf_nonneg hθN1
      have hApart : A * (Gf (2 * s N - ξ (N - 1)) / (s N : ℝ) ^ 2 + 1 / s N) ≤
          A * (Gf (2 * s (N + 1) - ξ N) / (s (N + 1) : ℝ) ^ 2 + 1 / s (N + 1)) := by
        apply mul_le_mul_of_nonneg_left _ hA0
        have hsNpos : (0 : ℝ) < s N := by linarith
        have e1 : Gf (2 * s N - ξ (N - 1)) / (s N : ℝ) ^ 2 ≤ 1 / (s N : ℝ) ^ 2 := by
          gcongr
        have e2a : 1 / (s N : ℝ) ^ 2 + 1 / s N ≤ 1 / ((s N : ℝ) - 1) := by
          rw [show 1 / (s N : ℝ) ^ 2 + 1 / s N = (1 + s N) / (s N : ℝ) ^ 2 by field_simp,
            div_le_div_iff₀ (by positivity) (by linarith)]
          ring_nf; linarith
        have e2b : 1 / ((s N : ℝ) - 1) ≤ 1 / s (N + 1) :=
          one_div_le_one_div_of_le hsN1pos (by linarith)
        have e2 := e2a.trans e2b
        have e3 : 0 ≤ Gf (2 * s (N + 1) - ξ N) / (s (N + 1) : ℝ) ^ 2 := by positivity
        linarith
      linarith

/-! ### Elementary sums -/

lemma sum_inv_sqrt_le (N : ℕ) : ∑ m ∈ Icc 1 N, 1 / √(m : ℝ) ≤ 2 * √(N : ℝ) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_Icc_succ_top (by omega)]
    push_cast
    have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    have h1 : 0 < √((N : ℝ) + 1) := Real.sqrt_pos.2 (by positivity)
    have h2 : √(N : ℝ) ≤ √((N : ℝ) + 1) := Real.sqrt_le_sqrt (by linarith)
    have hsq1 := Real.sq_sqrt (show (0 : ℝ) ≤ N + 1 by positivity)
    have hsq0 := Real.sq_sqrt hN
    have h0 := Real.sqrt_nonneg (N : ℝ)
    have key : 1 / √((N : ℝ) + 1) ≤ 2 * (√((N : ℝ) + 1) - √N) := by
      rw [div_le_iff₀ h1]
      nlinarith
    linarith

lemma sum_inv_le_log (a N : ℕ) (ha : 1 ≤ a) (haN : a ≤ N) :
    ∑ m ∈ Ioc a N, 1 / (m : ℝ) ≤ Real.log N - Real.log a := by
  induction N with
  | zero => omega
  | succ N ih =>
    rcases eq_or_lt_of_le haN with h | h
    · rw [h]; simp
    have haN' : a ≤ N := by omega
    rw [Finset.sum_Ioc_succ_top (by omega)]
    have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    have key : 1 / ((N + 1 : ℕ) : ℝ) ≤ Real.log ((N + 1 : ℕ) : ℝ) - Real.log N := by
      rw [← Real.log_div (by positivity) hNpos.ne']
      push_cast
      have h2 : 1 - (N : ℝ) / (N + 1) ≤ Real.log ((N + 1) / N) := by
        have := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < (N + 1) / N by positivity)
        rwa [inv_div] at this
      have : 1 - (N : ℝ) / (N + 1) = 1 / (N + 1) := by field_simp; ring
      linarith
    linarith [ih haN']

lemma sum_log_div_le (N : ℕ) : ∑ m ∈ Icc 1 N, Real.log ((N : ℝ) / m) ≤ N := by
  rcases Nat.eq_zero_or_pos N with h0 | hN
  · subst h0; simp
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hIcc : Icc 1 N = Ioc 0 N := by ext; simp; omega
  have e1 : ∑ m ∈ Icc 1 N, Real.log ((N : ℝ) / m) =
      N * Real.log N - ∑ m ∈ Icc 1 N, Real.log (m : ℝ) := by
    have : ∀ m ∈ Icc 1 N, Real.log ((N : ℝ) / m) = Real.log N - Real.log m := by
      intro m hm
      have : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by simp at hm; omega)
      rw [Real.log_div hNpos.ne' this.ne']
    rw [sum_congr rfl this, sum_sub_distrib, sum_const, Nat.card_Icc, nsmul_eq_mul]
    simp
  have e2 : ∑ m ∈ Icc 1 N, Real.log (m : ℝ) = Real.log (N.factorial : ℝ) := by
    rw [hIcc]; exact Real.sum_log_eq_log_factorial N
  rw [e1, e2]
  have h := Real.pow_div_factorial_le_exp (N : ℝ) hNpos.le N
  have hf : (0 : ℝ) < N.factorial := by exact_mod_cast Nat.factorial_pos N
  rw [div_le_iff₀ hf] at h
  have h2 : Real.log ((N : ℝ) ^ N) ≤ Real.log (Real.exp N * N.factorial) :=
    Real.log_le_log (by positivity) h
  rw [Real.log_pow, Real.log_mul (Real.exp_pos _).ne' hf.ne', Real.log_exp] at h2
  linarith

lemma sum_inv_sqrt_sqrt4_le (N : ℕ) :
    ∑ m ∈ Icc 1 N, 1 / (√(m : ℝ) * √√(m : ℝ)) ≤ 4 * √√(N : ℝ) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_Icc_succ_top (by omega)]
    push_cast
    have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    set x := √√((N : ℝ) + 1) with hx
    set y := √√(N : ℝ) with hy
    have hx0 : 0 < x := Real.sqrt_pos.2 (Real.sqrt_pos.2 (by positivity))
    have hy0 : 0 ≤ y := Real.sqrt_nonneg _
    have hx2 : x ^ 2 = √((N : ℝ) + 1) := Real.sq_sqrt (Real.sqrt_nonneg _)
    have hy2 : y ^ 2 = √(N : ℝ) := Real.sq_sqrt (Real.sqrt_nonneg _)
    have hx4 : x ^ 4 = (N : ℝ) + 1 := by
      rw [show x ^ 4 = (x ^ 2) ^ 2 by ring, hx2, Real.sq_sqrt (by positivity)]
    have hy4 : y ^ 4 = (N : ℝ) := by
      rw [show y ^ 4 = (y ^ 2) ^ 2 by ring, hy2, Real.sq_sqrt hN]
    have hyx : y ≤ x := by
      apply Real.sqrt_le_sqrt; apply Real.sqrt_le_sqrt; linarith
    have key : 1 / (√((N : ℝ) + 1) * x) ≤ 4 * (x - y) := by
      rw [← hx2, div_le_iff₀ (by positivity)]
      have h1 : x ^ 4 - y ^ 4 = 1 := by rw [hx4, hy4]; ring
      have h2 : (x - y) * ((x + y) * (x ^ 2 + y ^ 2)) = 1 := by rw [← h1]; ring
      have h3 : (x + y) * (x ^ 2 + y ^ 2) ≤ 4 * x ^ 3 := by
        have ha : x + y ≤ 2 * x := by linarith
        have hyy : y ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ hy0 hyx 2
        have hb : x ^ 2 + y ^ 2 ≤ 2 * x ^ 2 := by linarith
        calc (x + y) * (x ^ 2 + y ^ 2) ≤ (2 * x) * (2 * x ^ 2) :=
              mul_le_mul ha hb (by positivity) (by positivity)
          _ = 4 * x ^ 3 := by ring
      have h4 : 0 ≤ x - y := by linarith
      calc (1 : ℝ) = (x - y) * ((x + y) * (x ^ 2 + y ^ 2)) := h2.symm
        _ ≤ (x - y) * (4 * x ^ 3) := mul_le_mul_of_nonneg_left h3 h4
        _ = 4 * (x - y) * (x ^ 2 * x) := by ring
    linarith

lemma sum_log_div_sqrt_le (N : ℕ) :
    ∑ m ∈ Icc 1 N, Real.log ((N : ℝ) / m) / √(m : ℝ) ≤ 16 * √(N : ℝ) := by
  have hterm : ∀ m ∈ Icc 1 N, Real.log ((N : ℝ) / m) / √(m : ℝ) ≤
      4 * √√(N : ℝ) * (1 / (√(m : ℝ) * √√(m : ℝ))) := by
    intro m hm
    have hm1 : 1 ≤ m := (mem_Icc.1 hm).1
    have hmpos : (0 : ℝ) < m := by exact_mod_cast hm1
    have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by simp at hm; omega)
    have hq : 0 < (N : ℝ) / m := by positivity
    -- log q ≤ 4 (q^{1/4} - 1) ≤ 4 q^{1/4}
    have h1 : Real.log ((N : ℝ) / m) ≤ 4 * √√((N : ℝ) / m) := by
      have hs : Real.log ((N : ℝ) / m) = 4 * Real.log (√√((N : ℝ) / m)) := by
        rw [Real.log_sqrt (Real.sqrt_nonneg _), Real.log_sqrt hq.le]; ring
      rw [hs]
      have := Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 (Real.sqrt_pos.2 hq))
      linarith
    have h2 : √√((N : ℝ) / m) = √√(N : ℝ) / √√(m : ℝ) := by
      rw [Real.sqrt_div' _ hmpos.le, Real.sqrt_div' _ (Real.sqrt_nonneg _)]
    have hsm : 0 < √(m : ℝ) := Real.sqrt_pos.2 hmpos
    have hssm : 0 < √√(m : ℝ) := Real.sqrt_pos.2 hsm
    calc Real.log ((N : ℝ) / m) / √(m : ℝ) ≤ 4 * √√((N : ℝ) / m) / √(m : ℝ) := by gcongr
      _ = 4 * √√(N : ℝ) * (1 / (√(m : ℝ) * √√(m : ℝ))) := by rw [h2]; field_simp
  calc ∑ m ∈ Icc 1 N, Real.log ((N : ℝ) / m) / √(m : ℝ)
      ≤ ∑ m ∈ Icc 1 N, 4 * √√(N : ℝ) * (1 / (√(m : ℝ) * √√(m : ℝ))) := sum_le_sum hterm
    _ = 4 * √√(N : ℝ) * ∑ m ∈ Icc 1 N, 1 / (√(m : ℝ) * √√(m : ℝ)) := by rw [mul_sum]
    _ ≤ 4 * √√(N : ℝ) * (4 * √√(N : ℝ)) := by
        gcongr; exact sum_inv_sqrt_sqrt4_le N
    _ = 16 * √(N : ℝ) := by
        rw [show 4 * √√(N : ℝ) * (4 * √√(N : ℝ)) = 16 * (√√(N : ℝ)) ^ 2 by ring,
          Real.sq_sqrt (Real.sqrt_nonneg _)]

end PrimesX6Aux
end X
end SpherePack
