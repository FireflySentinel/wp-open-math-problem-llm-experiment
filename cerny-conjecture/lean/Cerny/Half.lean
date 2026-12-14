import Cerny.Sum18

/-!
# Section 7.2: the case c = 1/2
-/

open Filter Topology Finset

namespace Cerny

universe u

namespace SeqData

variable {A : AutSeq.{u}} {𝓕 : Ultrafilter ℕ}

/-- Section 7.2: when C/n → 1/2 there is η > 0 such that the steps with (n - r)/n just below 1/4
are at most (3/16) n². -/
theorem half_claim (D : SeqData A 𝓕)
    (hclim : Tendsto (fun k => (D.Cdef k : ℝ) / A.n k) (𝓕 : Filter ℕ) (𝓝 (1/2))) :
    ∃ η : ℝ, 0 < η ∧ η < 1/8 ∧ ∀ᶠ k in (𝓕 : Filter ℕ), ∀ r : ℕ, D.Cdef k ≤ r → r + 2 ≤ A.n k →
      (1/4 - η) * A.n k < ((A.n k - r : ℕ) : ℝ) → ((A.n k - r : ℕ) : ℝ) < A.n k / 4 →
      ((lam (A.δ k) (r + 1) - lam (A.δ k) r : ℕ) : ℝ) ≤ 3/16 * (A.n k : ℝ) ^ 2 := by
  classical
  by_contra H
  push Not at H
  let cond : ℝ → ℕ → ℕ → Prop := fun η k r => D.Cdef k ≤ r ∧ r + 2 ≤ A.n k ∧
      (1/4 - η) * A.n k < ((A.n k - r : ℕ) : ℝ) ∧ ((A.n k - r : ℕ) : ℝ) < A.n k / 4 ∧
      3/16 * (A.n k : ℝ) ^ 2 < ((lam (A.δ k) (r + 1) - lam (A.δ k) r : ℕ) : ℝ)
  let ηj : ℕ → ℝ := fun j => 1 / ((j : ℝ) + 9)
  have hηj0 : ∀ j, 0 < ηj j := fun j => by simp only [ηj]; positivity
  have hηj1 : ∀ j, ηj j < 1/8 := fun j => by
    simp only [ηj]
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    have : (0 : ℝ) ≤ j := Nat.cast_nonneg _
    linarith
  have hE : ∀ j, ∀ᶠ k in (𝓕 : Filter ℕ), ∃ r, cond (ηj j) k r := by
    intro j
    exact H (ηj j) (hηj0 j) (hηj1 j)
  let Pj : ℕ → ℕ → Prop := fun k j => ∀ i ≤ j, ∃ r, cond (ηj i) k r
  let jj : ℕ → ℕ := fun k => Nat.findGreatest (Pj k) (A.n k)
  have hjj_big : ∀ N : ℕ, ∀ᶠ k in (𝓕 : Filter ℕ), N ≤ jj k := by
    intro N
    have hall : ∀ᶠ k in (𝓕 : Filter ℕ), ∀ i ∈ Finset.range (N + 1), ∃ r, cond (ηj i) k r :=
      (Finset.range (N + 1)).eventually_all.2 (fun i _ => hE i)
    filter_upwards [hall, D.n_ge N] with k hk hn
    exact Nat.le_findGreatest hn (fun i hi => hk i (Finset.mem_range.2 (by omega)))
  have hjj_spec : ∀ᶠ k in (𝓕 : Filter ℕ), ∃ r, cond (ηj (jj k)) k r := by
    filter_upwards [hE 0] with k hk
    have hP0 : Pj k 0 := fun i hi => by
      have : i = 0 := by omega
      subst this; exact hk
    have := Nat.findGreatest_spec (P := Pj k) (Nat.zero_le (A.n k)) hP0
    exact this (jj k) le_rfl
  let rr : ℕ → ℕ := fun k => if h : ∃ r, cond (ηj (jj k)) k r then Classical.choose h else 0
  have hrr : ∀ᶠ k in (𝓕 : Filter ℕ), cond (ηj (jj k)) k (rr k) := by
    filter_upwards [hjj_spec] with k hk
    simp only [rr, dif_pos hk]
    exact Classical.choose_spec hk
  -- the images
  have hw : ∀ k, ∃ w : List (A.α k), cond (ηj (jj k)) k (rr k) →
      (w.length = lam (A.δ k) (rr k) ∧ rr k ≤ defi (A.δ k) w) := by
    intro k
    by_cases h : cond (ηj (jj k)) k (rr k)
    · have hn : 0 < Fintype.card (A.Q k) := by
        have := h.2.1; simp only [AutSeq.n_def] at this; omega
      haveI : Nonempty (A.Q k) := Fintype.card_pos_iff.1 hn
      obtain ⟨w, h1, h2⟩ := lam_spec (A.sync k) (show rr k ≤ Fintype.card (A.Q k) - 1 by
        have := h.2.1; simp only [AutSeq.n_def] at this; omega)
      exact ⟨w, fun _ => ⟨h1, h2⟩⟩
    · exact ⟨[], fun h' => absurd h' h⟩
  choose w hwspec using hw
  let S : ∀ k, Finset (A.Q k) := fun k => img (A.δ k) univ (w k)
  have hScard : ∀ᶠ k in (𝓕 : Filter ℕ), (S k).card = A.n k - rr k := by
    filter_upwards [hrr] with k hk
    obtain ⟨h1, h2⟩ := hwspec k hk
    have hpos : lam (A.δ k) (rr k) < lam (A.δ k) (rr k + 1) := by
      have h5 := hk.2.2.2.2
      have : (0 : ℝ) < ((lam (A.δ k) (rr k + 1) - lam (A.δ k) (rr k) : ℕ) : ℝ) := by
        have : (0 : ℝ) ≤ 3/16 * (A.n k : ℝ) ^ 2 := by positivity
        linarith
      have : 0 < lam (A.δ k) (rr k + 1) - lam (A.δ k) (rr k) := by exact_mod_cast this
      omega
    have hn : 0 < Fintype.card (A.Q k) := by
      have := hk.2.1; simp only [AutSeq.n_def] at this; omega
    haveI : Nonempty (A.Q k) := Fintype.card_pos_iff.1 hn
    have hd := defi_eq_of_lt (A.sync k) (by have := hk.2.1; simp only [AutSeq.n_def] at this; omega)
      hpos h1 h2
    have := card_img_add_defi (δ := A.δ k) (w k)
    simp only [S, AutSeq.n_def]
    omega
  -- |S|/n → 1/4
  have hSlim : Tendsto (fun k => ((S k).card : ℝ) / A.n k) (𝓕 : Filter ℕ) (𝓝 (1/4)) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨N, hN⟩ : ∃ N : ℕ, 1 / ε ≤ N := exists_nat_ge _
    filter_upwards [hrr, hScard, hjj_big N] with k hk hS hjN
    have hn : (0 : ℝ) < A.n k := by
      have := hk.2.1; exact_mod_cast (show 0 < A.n k by omega)
    rw [hS, Real.dist_eq, abs_lt]
    have h3 := hk.2.2.1
    have h4 := hk.2.2.2.1
    have hη : ηj (jj k) < ε := by
      simp only [ηj]
      rw [div_lt_iff₀ (by positivity)]
      have h1 := (div_le_iff₀ hε).1 hN
      have : (N : ℝ) ≤ jj k := by exact_mod_cast hjN
      nlinarith
    constructor
    · rw [lt_sub_iff_add_lt, lt_div_iff₀ hn]
      nlinarith
    · rw [sub_lt_iff_lt_add, div_lt_iff₀ hn]
      nlinarith
  have htau := D.tau_bound (1/2) hclim (by norm_num) (by norm_num) S (1/4) (by norm_num) hSlim
    (1/32) (by norm_num)
  have hgc : gc (1/2) (1/4) = 1/8 := by
    unfold gc; rw [if_neg (by norm_num)]; norm_num
  have hev : ∀ᶠ k in (𝓕 : Filter ℕ), False := by
    filter_upwards [hrr, htau, D.n_ge 1] with k hk ht hn1
    obtain ⟨w', hw'l, hw'⟩ := ht
    obtain ⟨h1, h2⟩ := hwspec k hk
    have hle := lam_succ_le (δ := A.δ k) h2 hw'
    have hΔ : ((lam (A.δ k) (rr k + 1) - lam (A.δ k) (rr k) : ℕ) : ℝ) ≤ (w'.length : ℝ) := by
      have : lam (A.δ k) (rr k + 1) - lam (A.δ k) (rr k) ≤ w'.length := by omega
      exact_mod_cast this
    rw [hgc] at hw'l
    have h5 := hk.2.2.2.2
    have hn2 : (0 : ℝ) < (A.n k : ℝ) ^ 2 := by
      have : (0 : ℝ) < A.n k := by exact_mod_cast (show 0 < A.n k by omega)
      positivity
    nlinarith
  obtain ⟨k, hk⟩ := hev.exists
  exact hk

end SeqData

end Cerny
