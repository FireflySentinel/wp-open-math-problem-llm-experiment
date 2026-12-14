import Cerny.Ranks
import Cerny.Return

/-!
# Section 7.1: the first half
-/

open Finset

namespace Cerny

variable {Q α : Type*} [Fintype Q] [DecidableEq Q] {δ : Q → α → Q}

/-- The key step of Section 7.1. -/
lemma first_half_step (hsync : Synchronizing δ) [Nonempty Q] {ρ r H0 : ℕ}
    (hn4 : 4 ≤ Fintype.card Q) (hH0 : 2 * H0 ≤ Fintype.card Q) (hρr : ρ ≤ r) (hrH : r < H0)
    (hρ : Fintype.card Q < lam δ (ρ + 1) - lam δ ρ) :
    lam δ (r + 1) - lam δ r ≤ lam δ ρ + (Fintype.card Q - 1) := by
  classical
  by_cases hpos : lam δ r < lam δ (r + 1)
  swap
  · omega
  -- the word z and its image T = Qz
  obtain ⟨z, hzl, hz⟩ := lam_spec (δ := δ) hsync (show ρ ≤ Fintype.card Q - 1 by omega)
  have hzd : defi δ z = ρ := defi_eq_of_lt hsync (by omega) (by omega) hzl hz
  have hTc : (img δ univ z).card = Fintype.card Q - ρ := by
    have := card_img_add_defi (δ := δ) z; omega
  have hinj : ∀ u : List α, u.length ≤ Fintype.card Q - 1 →
      ∀ p ∈ img δ univ z, ∀ q ∈ img δ univ z, run δ p u = run δ q u → p = q := by
    intro u hu
    rw [← card_img_eq_iff]
    by_contra hne
    have hlt : (img δ (img δ univ z) u).card < (img δ univ z).card :=
      lt_of_le_of_ne (card_img_le _ _) hne
    have := lam_succ_le (δ := δ) hz hlt
    omega
  -- the word w
  obtain ⟨w, hwl, hw⟩ := lam_spec (δ := δ) hsync (show r ≤ Fintype.card Q - 1 by omega)
  have hwd : defi δ w = r := defi_eq_of_lt hsync (by omega) hpos hwl hw
  have hwc : (img δ univ w).card = Fintype.card Q - r := by
    have := card_img_add_defi (δ := δ) w; omega
  -- a singleton fibre
  obtain ⟨q, hq⟩ : ∃ q : Q, ∀ q' : Q, run δ q' w = run δ q w → q' = q := by
    by_contra hno
    push Not at hno
    have := card_multi_le (δ := δ) (univ : Finset Q) w (img δ univ w) (by
      intro y hy
      obtain ⟨p, -, rfl⟩ := mem_img.1 hy
      obtain ⟨p', hp', hne⟩ := hno p
      exact ⟨p', mem_univ _, p, mem_univ _, hne, hp', rfl⟩)
    rw [card_univ, hwc] at this
    omega
  -- the short word lemma with A = Qz and W = {q}
  obtain ⟨u, hu, hcard⟩ := short_word δ hsync (img δ univ z) {q} (by omega)
  have hqT : q ∉ img δ (img δ univ z) u := by
    intro hqT
    apply hcard
    obtain ⟨p, hp, hpq⟩ := mem_img.1 hqT
    rw [card_eq_one]
    refine ⟨p, ?_⟩
    ext p'
    simp only [mem_filter, mem_singleton]
    constructor
    · rintro ⟨hp', h⟩
      exact hinj u hu p' hp' p hp (h.trans hpq.symm)
    · rintro rfl; exact ⟨hp, hpq⟩
  have hsub : img δ (img δ (img δ univ z) u) w ⊆ (img δ univ w).erase (run δ q w) := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := mem_img.1 hy
    rw [mem_erase]
    refine ⟨fun h => hqT (hq x h ▸ hx), run_mem_img (mem_univ x) w⟩
  have hc := card_le_card hsub
  rw [card_erase_of_mem (run_mem_img (mem_univ q) w)] at hc
  have hpos' : 0 < (img δ univ w).card := card_pos.2 (img_nonempty univ_nonempty w)
  have hdefi : r + 1 ≤ defi δ (z ++ u ++ w) := by
    have a := card_img_add_defi (δ := δ) (z ++ u ++ w)
    rw [img_append, img_append] at a
    omega
  have := lam_le hdefi
  simp only [List.length_append] at this
  omega

/-- Section 7.1: λ_{H0} ≤ (n+1) λ_C + n (H0 - C)²/4 + 2 n². -/
theorem first_half (hsync : Synchronizing δ) [Nonempty Q] {C H0 : ℕ} (hCH : C ≤ H0)
    (hH0 : 2 * H0 ≤ Fintype.card Q) (hn4 : 4 ≤ Fintype.card Q) :
    (lam δ H0 : ℝ) ≤ (Fintype.card Q + 1) * lam δ C +
      Fintype.card Q * ((H0 : ℝ) - C) ^ 2 / 4 + 2 * (Fintype.card Q : ℝ) ^ 2 := by
  classical
  have hnR : (0 : ℝ) ≤ Fintype.card Q := Nat.cast_nonneg _
  have hlam0 : (0 : ℝ) ≤ lam δ C := Nat.cast_nonneg _
  have hH0n : (2 * H0 : ℝ) ≤ Fintype.card Q := by exact_mod_cast hH0
  have hCR : (C : ℝ) ≤ H0 := by exact_mod_cast hCH
  have hC0 : (0 : ℝ) ≤ C := Nat.cast_nonneg _
  by_cases hρ : ∃ r, C ≤ r ∧ r < H0 ∧ Fintype.card Q < lam δ (r + 1) - lam δ r
  · obtain ⟨ρ, ⟨hCρ, hρH, hρbig⟩, hmin⟩ : ∃ ρ, (C ≤ ρ ∧ ρ < H0 ∧
        Fintype.card Q < lam δ (ρ + 1) - lam δ ρ) ∧
        ∀ r, C ≤ r → r < ρ → lam δ (r + 1) - lam δ r ≤ Fintype.card Q := by
      refine ⟨Nat.find hρ, Nat.find_spec hρ, fun r hCr hrρ => ?_⟩
      have := Nat.find_min hρ hrρ
      push Not at this
      exact this hCr (by have := (Nat.find_spec hρ).2.1; omega)
    -- λ_ρ
    have hlamρ : lam δ ρ ≤ lam δ C + Fintype.card Q * (ρ - C) := by
      rw [lam_telescope (δ := δ) hsync hCρ (by omega)]
      have : ∑ r ∈ Ico C ρ, (lam δ (r + 1) - lam δ r) ≤ ∑ r ∈ Ico C ρ, Fintype.card Q :=
        sum_le_sum (fun r hr => hmin r (mem_Ico.1 hr).1 (mem_Ico.1 hr).2)
      simp only [sum_const, Nat.card_Ico, smul_eq_mul] at this
      rw [mul_comm] at this
      omega
    -- λ_{H0}
    have hlamH : lam δ H0 ≤ lam δ ρ + (H0 - ρ) * (lam δ ρ + (Fintype.card Q - 1)) := by
      rw [lam_telescope (δ := δ) hsync hρH.le (by omega)]
      have : ∑ r ∈ Ico ρ H0, (lam δ (r + 1) - lam δ r) ≤
          ∑ r ∈ Ico ρ H0, (lam δ ρ + (Fintype.card Q - 1)) :=
        sum_le_sum (fun r hr => first_half_step hsync hn4 hH0 (mem_Ico.1 hr).1 (mem_Ico.1 hr).2
          hρbig)
      simp only [sum_const, Nat.card_Ico, smul_eq_mul] at this
      omega
    have h1 : (lam δ H0 : ℝ) ≤ lam δ ρ + ((H0 : ℝ) - ρ) * (lam δ ρ + Fintype.card Q) := by
      have h' : ((lam δ H0 : ℕ) : ℝ) ≤
          ((lam δ ρ + (H0 - ρ) * (lam δ ρ + (Fintype.card Q - 1)) : ℕ) : ℝ) := by
        exact_mod_cast hlamH
      push_cast [Nat.cast_sub hρH.le, Nat.cast_sub (by omega : 1 ≤ Fintype.card Q)] at h'
      have hρH' : (ρ : ℝ) ≤ H0 := by exact_mod_cast hρH.le
      have : ((H0 : ℝ) - ρ) * (lam δ ρ + ((Fintype.card Q : ℝ) - 1)) ≤
          ((H0 : ℝ) - ρ) * (lam δ ρ + Fintype.card Q) :=
        mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      linarith
    have h2 : (lam δ ρ : ℝ) ≤ lam δ C + Fintype.card Q * ((ρ : ℝ) - C) := by
      have h' : ((lam δ ρ : ℕ) : ℝ) ≤ ((lam δ C + Fintype.card Q * (ρ - C) : ℕ) : ℝ) := by
        exact_mod_cast hlamρ
      push_cast [Nat.cast_sub hCρ] at h'
      exact h'
    have hρR : (ρ : ℝ) < H0 := by exact_mod_cast hρH
    have hCρR : (C : ℝ) ≤ ρ := by exact_mod_cast hCρ
    have hlamρ0 : (0 : ℝ) ≤ lam δ ρ := Nat.cast_nonneg _
    set N : ℝ := (Fintype.card Q : ℝ) with hN
    set a : ℝ := (ρ : ℝ) - C with ha
    set bb : ℝ := (H0 : ℝ) - ρ with hbb
    have ha0 : 0 ≤ a := by linarith
    have hb0 : 0 ≤ bb := by linarith
    have hbN : bb ≤ N := by linarith
    have haN : a ≤ N := by linarith
    have amgm : a * bb ≤ ((H0 : ℝ) - C) ^ 2 / 4 := by
      have : (H0 : ℝ) - C = a + bb := by rw [ha, hbb]; ring
      rw [this]; nlinarith [sq_nonneg (a - bb)]
    have step : (lam δ ρ : ℝ) * (1 + bb) ≤ (lam δ C + N * a) * (1 + bb) :=
      mul_le_mul_of_nonneg_right h2 (by linarith)
    have e1 : (lam δ H0 : ℝ) ≤ (lam δ C + N * a) * (1 + bb) + bb * N := by nlinarith
    have e2 : (lam δ C : ℝ) * (1 + bb) ≤ lam δ C * (N + 1) :=
      mul_le_mul_of_nonneg_left (by linarith) hlam0
    have e3 : N * a * (1 + bb) = N * a + N * (a * bb) := by ring
    have e4 : N * a ≤ N * N := mul_le_mul_of_nonneg_left haN hnR
    have e5 : N * (a * bb) ≤ N * (((H0 : ℝ) - C) ^ 2 / 4) := mul_le_mul_of_nonneg_left amgm hnR
    have e6 : bb * N ≤ N * N := by nlinarith
    calc (lam δ H0 : ℝ) ≤ (lam δ C + N * a) * (1 + bb) + bb * N := e1
      _ = lam δ C * (1 + bb) + N * a * (1 + bb) + bb * N := by ring
      _ ≤ lam δ C * (N + 1) + (N * N + N * (((H0 : ℝ) - C) ^ 2 / 4)) + N * N := by
          rw [e3]; linarith
      _ = (N + 1) * lam δ C + N * ((H0 : ℝ) - C) ^ 2 / 4 + 2 * N ^ 2 := by ring
  · push Not at hρ
    have hlamH : lam δ H0 ≤ lam δ C + Fintype.card Q * (H0 - C) := by
      rw [lam_telescope (δ := δ) hsync hCH (by omega)]
      have : ∑ r ∈ Ico C H0, (lam δ (r + 1) - lam δ r) ≤ ∑ r ∈ Ico C H0, Fintype.card Q :=
        sum_le_sum (fun r hr => hρ r (mem_Ico.1 hr).1 (mem_Ico.1 hr).2)
      simp only [sum_const, Nat.card_Ico, smul_eq_mul] at this
      rw [mul_comm] at this
      omega
    have h' : ((lam δ H0 : ℕ) : ℝ) ≤ ((lam δ C + Fintype.card Q * (H0 - C) : ℕ) : ℝ) := by
      exact_mod_cast hlamH
    push_cast [Nat.cast_sub hCH] at h'
    have e1 : (Fintype.card Q : ℝ) * ((H0 : ℝ) - C) ≤ (Fintype.card Q : ℝ) * Fintype.card Q :=
      mul_le_mul_of_nonneg_left (by linarith) hnR
    have e2 : (lam δ C : ℝ) ≤ (Fintype.card Q + 1) * lam δ C := by nlinarith
    have e3 : (0 : ℝ) ≤ Fintype.card Q * ((H0 : ℝ) - C) ^ 2 / 4 := by positivity
    nlinarith

end Cerny
