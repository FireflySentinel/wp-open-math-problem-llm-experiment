import Cerny.Half
import Cerny.Sec21Asymp

/-!
# Sections 6 and 7: the final contradiction
-/

open Filter Topology Finset

namespace Cerny

universe u

namespace SeqData

variable {A : AutSeq.{u}} {𝓕 : Ultrafilter ℕ}

lemma lamC_le (D : SeqData A 𝓕) (k : ℕ) : lam (A.δ k) (D.Cdef k) ≤ (D.Su k).L := by
  have h : D.Cdef k ≤ defi (A.δ k) (D.Su k).v := le_of_eq rfl
  exact (lam_le h).trans (D.Su k).hv

lemma Cdef_le (D : SeqData A 𝓕) (k : ℕ) (hk : 1 ≤ A.n k) : D.Cdef k ≤ A.n k - 1 := by
  have hpos : 0 < (D.Su k).m := by
    haveI : Nonempty (A.Q k) := Fintype.card_pos_iff.1 (by simp only [AutSeq.n_def] at hk; omega)
    exact card_pos.2 (D.Su k).R_nonempty
  unfold Cdef; omega

/-- The general bound: λ_{n-1} ≤ L + n³ (∫_0^{(n-C)/n} g_c + ε) + (ε0 n + 1) n²/2. -/
lemma lam_bound_gen (D : SeqData A 𝓕) (c : ℝ)
    (hclim : Tendsto (fun k => (D.Cdef k : ℝ) / A.n k) (𝓕 : Filter ℕ) (𝓝 c))
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ k in (𝓕 : Filter ℕ), (lam (A.δ k) (A.n k - 1) : ℝ) ≤ (D.Su k).L +
      (A.n k : ℝ) ^ 3 * (∫ x in (0 : ℝ)..(((A.n k - D.Cdef k : ℕ) : ℝ) / A.n k), gc c x) +
      ε * (A.n k : ℝ) ^ 3 + (ε * A.n k + 1) * (A.n k : ℝ) ^ 2 / 2 := by
  filter_upwards [D.step_unif c hclim hc0 hc1 ε ε hε hε, D.n_ge 2] with k hstep hn
  haveI : Nonempty (A.Q k) := Fintype.card_pos_iff.1 (by simp only [AutSeq.n_def] at hn; omega)
  have hC := D.Cdef_le k (by omega)
  have ht := lam_telescope (δ := A.δ k) (A.sync k) hC (le_refl _)
  have hs := sum_steps (δ := A.δ k) (A.sync k) hc0 hc1 hε.le hε.le (a := D.Cdef k) hC hn
    (fun r hr1 hr2 hr3 => hstep r hr1 hr2 hr3)
  simp only [← AutSeq.n_def] at hs
  have hL : (lam (A.δ k) (D.Cdef k) : ℝ) ≤ (D.Su k).L := by exact_mod_cast D.lamC_le k
  have hcast : ((lam (A.δ k) (A.n k - 1) : ℕ) : ℝ) = (lam (A.δ k) (D.Cdef k) : ℝ) +
      ∑ r ∈ Ico (D.Cdef k) (A.n k - 1), ((lam (A.δ k) (r + 1) - lam (A.δ k) r : ℕ) : ℝ) := by
    rw [ht]; push_cast; ring
  rw [hcast]
  linarith only [hs, hL]

/-- The case c ∈ (0, 1/3) ∪ (1/2, 1]. -/
theorem contra_I (D : SeqData A 𝓕) (c : ℝ)
    (hclim : Tendsto (fun k => (D.Cdef k : ℝ) / A.n k) (𝓕 : Filter ℕ) (𝓝 c))
    (hc : (0 < c ∧ c < 1/3) ∨ (1/2 < c ∧ c ≤ 1))
    (hbad : ∀ δ0 > 0, ∀ᶠ k in (𝓕 : Filter ℕ),
      (1/8 - δ0) * (A.n k : ℝ) ^ 3 < lam (A.δ k) (A.n k - 1)) : False := by
  have hc0 : 0 ≤ c := by rcases hc with h | h <;> linarith [h.1]
  have hc1 : c ≤ 1 := by rcases hc with h | h <;> linarith [h.2]
  have hI := integral_gc_lt hc
  set I := ∫ s in (0 : ℝ)..(1 - c), gc c s with hIdef
  set gap := 1/8 - I with hgap
  have hgap0 : 0 < gap := by linarith
  set ε := gap / 16 with hεdef
  have hε : 0 < ε := by positivity
  obtain ⟨N0, hN0⟩ : ∃ N0 : ℕ, 1 / ε ≤ N0 := exists_nat_ge _
  have hnear := hclim.eventually (Ioo_mem_nhds (show c - ε < c by linarith) (show c < c + ε by linarith))
  have hev : ∀ᶠ k in (𝓕 : Filter ℕ), False := by
    filter_upwards [lam_bound_gen D c hclim hc0 hc1 ε hε, hbad (gap / 2) (by positivity),
      D.hL ε hε, hnear, D.n_ge (N0 + 2)] with k hgen hbk hLk hnk hn
    set n : ℝ := (A.n k : ℝ) with hn'
    have hnR : (N0 : ℝ) + 2 ≤ n := by rw [hn']; exact_mod_cast hn
    have hnpos : (0 : ℝ) < n := by have : (0 : ℝ) ≤ N0 := Nat.cast_nonneg _; linarith
    have hεn : 1 ≤ ε * n := by
      have h1 := (div_le_iff₀ hε).1 hN0
      have h2 := mul_le_mul_of_nonneg_left (show (N0 : ℝ) ≤ n by linarith) hε.le
      linarith
    -- the integral bound
    have hCn : D.Cdef k ≤ A.n k := Nat.sub_le _ _
    have hxR : (((A.n k - D.Cdef k : ℕ) : ℝ) / A.n k) = 1 - (D.Cdef k : ℝ) / A.n k := by
      have hn0 : (A.n k : ℝ) ≠ 0 := by rw [← hn']; exact hnpos.ne'
      rw [Nat.cast_sub hCn, sub_div, div_self hn0]
    have hint := integral_gc_close hc0 hc1 (a := ((A.n k - D.Cdef k : ℕ) : ℝ) / A.n k)
      (b := 1 - c) (by positivity) (by linarith)
    have hclose : |((A.n k - D.Cdef k : ℕ) : ℝ) / A.n k - (1 - c)| ≤ ε := by
      rw [hxR, abs_le]; constructor <;> linarith [hnk.1, hnk.2]
    have hint' : ∫ x in (0 : ℝ)..(((A.n k - D.Cdef k : ℕ) : ℝ) / A.n k), gc c x ≤ I + ε / 2 := by
      linarith
    -- assemble
    have hn3 : (0 : ℝ) ≤ n ^ 3 := by positivity
    have h1 : n ^ 3 * (∫ x in (0 : ℝ)..(((A.n k - D.Cdef k : ℕ) : ℝ) / A.n k), gc c x) ≤
        n ^ 3 * (I + ε / 2) := mul_le_mul_of_nonneg_left hint' hn3
    have h2 : ((D.Su k).L : ℝ) ≤ ε * n ^ 3 := by
      have : ε * n ^ 2 ≤ ε * n ^ 3 := by
        have : n ^ 2 ≤ n ^ 3 := by nlinarith
        exact mul_le_mul_of_nonneg_left this hε.le
      linarith
    have h3 : (ε * n + 1) * n ^ 2 / 2 ≤ ε * n ^ 3 := by nlinarith
    have h4 : (1/8 - gap / 2) * n ^ 3 < n ^ 3 * (I + ε / 2) + 3 * ε * n ^ 3 := by
      linarith
    have h5 : n ^ 3 * (I + ε / 2) + 3 * ε * n ^ 3 = (I + 7 * ε / 2) * n ^ 3 := by ring
    rw [h5] at h4
    have hlt : I + 7 * ε / 2 < 1/8 - gap / 2 := by rw [hεdef]; linarith
    have : (I + 7 * ε / 2) * n ^ 3 < (1/8 - gap / 2) * n ^ 3 :=
      mul_lt_mul_of_pos_right hlt (by positivity)
    linarith
  obtain ⟨k, hk⟩ := hev.exists
  exact hk

lemma arith_sq {x ε : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1/2) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    (x + ε) ^ 2 ≤ x ^ 2 + 2 * ε := by nlinarith

set_option maxHeartbeats 1000000 in
/-- The case 1/3 ≤ c < 1/2 (Section 7.1). -/
theorem contra_mid (D : SeqData A 𝓕) (c : ℝ)
    (hclim : Tendsto (fun k => (D.Cdef k : ℝ) / A.n k) (𝓕 : Filter ℕ) (𝓝 c))
    (hc1 : 1/3 ≤ c) (hc2 : c < 1/2)
    (hbad : ∀ δ0 > 0, ∀ᶠ k in (𝓕 : Filter ℕ),
      (1/8 - δ0) * (A.n k : ℝ) ^ 3 < lam (A.δ k) (A.n k - 1)) : False := by
  have hc0 : 0 ≤ c := by linarith
  have hc1' : c ≤ 1 := by linarith
  have hM := integral_gc_mid hc1 hc2
  set J0 := ∫ s in (0 : ℝ)..(1/2), gc c s with hJ0
  set M := (1/2 - c) ^ 2 / 4 + J0 with hMdef
  set gap := 1/8 - M with hgap
  have hgap0 : 0 < gap := by linarith
  set ε := min (gap / 64) ((1/2 - c) / 4) with hεdef
  have hε : 0 < ε := lt_min (by positivity) (by linarith)
  have hεg : ε ≤ gap / 64 := min_le_left _ _
  have hεc : ε ≤ (1/2 - c) / 4 := min_le_right _ _
  obtain ⟨N0, hN0⟩ : ∃ N0 : ℕ, 4 / ε ≤ N0 := exists_nat_ge _
  have hnear := hclim.eventually (Ioo_mem_nhds (show c - ε < c by linarith) (show c < c + ε by linarith))
  have hev : ∀ᶠ k in (𝓕 : Filter ℕ), False := by
    filter_upwards [D.step_unif c hclim hc0 hc1' ε ε hε hε, hbad (gap / 2) (by positivity),
      D.hL ε hε, hnear, D.n_ge (N0 + 4)] with k hstep hbk hLk hnk hn
    haveI : Nonempty (A.Q k) := Fintype.card_pos_iff.1 (by simp only [AutSeq.n_def] at hn; omega)
    set nn := A.n k with hnn
    set n : ℝ := (nn : ℝ) with hn'
    have hnR : (N0 : ℝ) + 4 ≤ n := by rw [hn']; exact_mod_cast hn
    have hnpos : (0 : ℝ) < n := by have : (0 : ℝ) ≤ N0 := Nat.cast_nonneg _; linarith
    have hεn : 4 ≤ ε * n := by
      have h1 := (div_le_iff₀ hε).1 hN0
      have h2 := mul_le_mul_of_nonneg_left (show (N0 : ℝ) ≤ n by linarith) hε.le
      linarith
    set C := D.Cdef k with hC
    have hCR_lo : (c - ε) * n < C := by
      have := hnk.1; rw [lt_div_iff₀ hnpos] at this; exact this
    have hCR_hi : (C : ℝ) < (c + ε) * n := by
      have := hnk.2; rw [div_lt_iff₀ hnpos] at this; exact this
    set H0 := nn / 2 with hH0
    have hH0R : (H0 : ℝ) ≤ n / 2 := by
      have : 2 * H0 ≤ nn := Nat.mul_div_le nn 2
      have : (2 * H0 : ℝ) ≤ nn := by exact_mod_cast this
      rw [hn']; linarith
    have hH0R' : n / 2 - 1 ≤ (H0 : ℝ) := by
      have : nn ≤ 2 * H0 + 1 := by omega
      have : (nn : ℝ) ≤ 2 * H0 + 1 := by exact_mod_cast this
      rw [hn']; linarith
    have hCH : C ≤ H0 := by
      have hce : (c + ε) * n < 1/2 * n := mul_lt_mul_of_pos_right (by linarith) hnpos
      have : (C : ℝ) < n / 2 := by linarith only [hCR_hi, hce]
      have h2 : (2 * C : ℝ) < nn := by rw [← hn']; linarith
      have h3 : 2 * C < nn := by exact_mod_cast h2
      omega
    have hH0n : 2 * H0 ≤ nn := Nat.mul_div_le nn 2
    have hn4 : 4 ≤ Fintype.card (A.Q k) := by simp only [hnn, AutSeq.n_def] at hn; omega
    -- first half
    have hfh := first_half (δ := A.δ k) (A.sync k) hCH hH0n hn4
    have hL : (lam (A.δ k) C : ℝ) ≤ (D.Su k).L := by exact_mod_cast D.lamC_le k
    -- second half
    have hH0le : H0 ≤ nn - 1 := by omega
    have ht := lam_telescope (δ := A.δ k) (A.sync k) hH0le (le_refl _)
    have hs := sum_steps (δ := A.δ k) (A.sync k) hc0 hc1' hε.le hε.le (a := H0) hH0le
      (by omega) (fun r hr1 hr2 hr3 => hstep r (hCH.trans hr1) hr2 hr3)
    simp only [← AutSeq.n_def] at hs hfh
    rw [← hnn] at hs hfh
    rw [← hn'] at hs hfh
    have hcast : ((lam (A.δ k) (nn - 1) : ℕ) : ℝ) = (lam (A.δ k) H0 : ℝ) +
        ∑ r ∈ Ico H0 (nn - 1), ((lam (A.δ k) (r + 1) - lam (A.δ k) r : ℕ) : ℝ) := by
      rw [ht]; push_cast; ring
    -- the integral
    have hHn : H0 ≤ nn := by omega
    have hxR : ((nn - H0 : ℕ) : ℝ) / n = 1 - (H0 : ℝ) / n := by
      rw [Nat.cast_sub hHn, ← hn', sub_div, div_self hnpos.ne']
    have hint := integral_gc_close hc0 hc1' (a := ((nn - H0 : ℕ) : ℝ) / n) (b := 1/2)
      (by positivity) (by norm_num)
    have hclose : |((nn - H0 : ℕ) : ℝ) / n - 1/2| ≤ ε := by
      rw [hxR, abs_le]
      have h1 : (H0 : ℝ) / n ≤ 1/2 := by rw [div_le_iff₀ hnpos]; linarith
      have h2 : 1/2 - ε ≤ (H0 : ℝ) / n := by
        rw [le_div_iff₀ hnpos]
        have : 1 ≤ ε * n := by linarith
        linarith
      constructor <;> linarith
    have hint' : ∫ x in (0 : ℝ)..(((nn - H0 : ℕ) : ℝ) / n), gc c x ≤ J0 + ε / 2 := by linarith
    -- assemble
    have hn3 : (0 : ℝ) ≤ n ^ 3 := by positivity
    have k1 : n ^ 3 * (∫ x in (0 : ℝ)..(((nn - H0 : ℕ) : ℝ) / n), gc c x) ≤ n ^ 3 * (J0 + ε / 2) :=
      mul_le_mul_of_nonneg_left hint' hn3
    have hHC0 : (0 : ℝ) ≤ (H0 : ℝ) - C := by
      have : (C : ℝ) ≤ H0 := by exact_mod_cast hCH
      linarith
    have hHC : (H0 : ℝ) - C ≤ (1/2 - c + ε) * n := by linarith
    have k2 : n * ((H0 : ℝ) - C) ^ 2 / 4 ≤ n ^ 3 * ((1/2 - c) ^ 2 / 4 + ε / 2) := by
      have h1 : ((H0 : ℝ) - C) ^ 2 ≤ ((1/2 - c + ε) * n) ^ 2 := pow_le_pow_left₀ hHC0 hHC 2
      have h2 : (1/2 - c + ε) ^ 2 ≤ (1/2 - c) ^ 2 + 2 * ε :=
        arith_sq (by linarith) (by linarith) hε.le (by linarith)
      have h3 : n * ((H0 : ℝ) - C) ^ 2 / 4 ≤ n * ((1/2 - c + ε) * n) ^ 2 / 4 := by
        have := mul_le_mul_of_nonneg_left h1 hnpos.le; linarith
      have h4 : n * ((1/2 - c + ε) * n) ^ 2 / 4 = n ^ 3 * (1/2 - c + ε) ^ 2 / 4 := by ring
      have h5 : n ^ 3 * (1/2 - c + ε) ^ 2 / 4 ≤ n ^ 3 * ((1/2 - c) ^ 2 + 2 * ε) / 4 := by
        have := mul_le_mul_of_nonneg_left h2 hn3; linarith
      have h6 : n ^ 3 * ((1/2 - c) ^ 2 + 2 * ε) / 4 = n ^ 3 * ((1/2 - c) ^ 2 / 4 + ε / 2) := by ring
      linarith
    have hn2n3 : n ^ 2 ≤ ε / 4 * n ^ 3 := by
      have : n ^ 2 * 4 ≤ n ^ 2 * (ε * n) := mul_le_mul_of_nonneg_left hεn (by positivity)
      have e : n ^ 2 * (ε * n) = ε * n ^ 3 := by ring
      linarith only [this, e]
    have k3 : ((n : ℝ) + 1) * (lam (A.δ k) C : ℝ) ≤ 2 * ε * n ^ 3 := by
      have h1 : ((n : ℝ) + 1) * (lam (A.δ k) C : ℝ) ≤ ((n : ℝ) + 1) * (ε * n ^ 2) :=
        mul_le_mul_of_nonneg_left (hL.trans hLk) (by positivity)
      have h23 : n ^ 2 ≤ n ^ 3 := pow_le_pow_right₀ (by linarith) (by norm_num)
      have h2' : ε * n ^ 2 ≤ ε * n ^ 3 := mul_le_mul_of_nonneg_left h23 hε.le
      have e : ((n : ℝ) + 1) * (ε * n ^ 2) = ε * n ^ 3 + ε * n ^ 2 := by ring
      linarith only [h1, h2', e]
    have k4 : (ε * n + 1) * n ^ 2 / 2 ≤ ε * n ^ 3 := by
      have e : (ε * n + 1) * n ^ 2 / 2 = ε * n ^ 3 / 2 + n ^ 2 / 2 := by ring
      have hεn3' : 0 ≤ ε * n ^ 3 := mul_nonneg hε.le hn3
      linarith only [e, hn2n3, hεn3']
    rw [hcast] at hbk
    have hJM : (M + 6 * ε) * n ^ 3 = n ^ 3 * ((1/2 - c) ^ 2 / 4 + ε / 2) + n ^ 3 * (J0 + ε / 2) +
        5 * ε * n ^ 3 := by rw [hMdef]; ring
    have hfin : (1/8 - gap / 2) * n ^ 3 < (M + 6 * ε) * n ^ 3 := by
      rw [hJM]
      have hεn3 : 0 ≤ ε * n ^ 3 := mul_nonneg hε.le hn3
      linarith only [hbk, hfh, hs, k1, k2, k3, k4, hn2n3, hεn3]
    have hlt : M + 6 * ε < 1/8 - gap / 2 := by linarith
    have : (M + 6 * ε) * n ^ 3 < (1/8 - gap / 2) * n ^ 3 := mul_lt_mul_of_pos_right hlt (by positivity)
    linarith
  obtain ⟨k, hk⟩ := hev.exists
  exact hk

set_option maxHeartbeats 2000000 in
/-- The case c = 1/2 (Section 7.2). -/
theorem contra_half (D : SeqData A 𝓕)
    (hclim : Tendsto (fun k => (D.Cdef k : ℝ) / A.n k) (𝓕 : Filter ℕ) (𝓝 (1/2)))
    (hbad : ∀ δ0 > 0, ∀ᶠ k in (𝓕 : Filter ℕ),
      (1/8 - δ0) * (A.n k : ℝ) ^ 3 < lam (A.δ k) (A.n k - 1)) : False := by
  classical
  obtain ⟨η, hη0, hη8, hhalf⟩ := D.half_claim hclim
  set ε := η / 256 with hεdef
  have hε : 0 < ε := by positivity
  have hI := integral_gc_half
  obtain ⟨N0, hN0⟩ : ∃ N0 : ℕ, 64 / ε ≤ N0 := exists_nat_ge _
  have hnear := hclim.eventually (Ioo_mem_nhds (show (1:ℝ)/2 - ε < 1/2 by linarith)
    (show (1:ℝ)/2 < 1/2 + ε by linarith))
  have hev : ∀ᶠ k in (𝓕 : Filter ℕ), False := by
    filter_upwards [D.step_unif (1/2) hclim (by norm_num) (by norm_num) ε ε hε hε, hhalf,
      hbad (η / 64) (by positivity), D.hL ε hε, hnear, D.n_ge (N0 + 4)]
      with k hstep hhk hbk hLk hnk hn
    haveI : Nonempty (A.Q k) := Fintype.card_pos_iff.1 (by simp only [AutSeq.n_def] at hn; omega)
    set nn := A.n k with hnn
    set n : ℝ := (nn : ℝ) with hn'
    have hnR : (N0 : ℝ) + 4 ≤ n := by rw [hn']; exact_mod_cast hn
    have hnpos : (0 : ℝ) < n := by have : (0 : ℝ) ≤ N0 := Nat.cast_nonneg _; linarith
    have hεn : 64 ≤ ε * n := by
      have h1 := (div_le_iff₀ hε).1 hN0
      have h2 := mul_le_mul_of_nonneg_left (show (N0 : ℝ) ≤ n by linarith) hε.le
      linarith
    have hηn : 256 * 64 ≤ η * n := by rw [hεdef] at hεn; linarith
    set C := D.Cdef k with hC
    have hCR_hi : (C : ℝ) < (1/2 + ε) * n := by
      have := hnk.2; rw [div_lt_iff₀ hnpos] at this; exact this
    have hCle := D.Cdef_le k (by omega)
    -- penalty
    let pen : ℕ → ℝ := fun r =>
      if (1/4 - η) * n < ((nn - r : ℕ) : ℝ) ∧ ((nn - r : ℕ) : ℝ) < n / 4 then n ^ 2 / 16 else 0
    have hpen0 : ∀ r, 0 ≤ pen r := fun r => by
      simp only [pen]; split_ifs <;> positivity
    have hpenbad : ∀ r, ((Fintype.card (A.Q k) - r : ℕ) : ℝ) < ε * Fintype.card (A.Q k) →
        pen r = 0 := by
      intro r hr
      have hr' : ((nn - r : ℕ) : ℝ) < ε * n := hr
      simp only [pen]
      rw [if_neg]
      rintro ⟨h1, -⟩
      have : ε * n ≤ (1/4 - η) * n := mul_le_mul_of_nonneg_right (by linarith) hnpos.le
      linarith
    have hstep' : ∀ r : ℕ, C ≤ r → r + 2 ≤ Fintype.card (A.Q k) →
        ε * Fintype.card (A.Q k) ≤ ((Fintype.card (A.Q k) - r : ℕ) : ℝ) →
        ((lam (A.δ k) (r + 1) - lam (A.δ k) r : ℕ) : ℝ) + pen r ≤
          (gc (1/2) (((Fintype.card (A.Q k) - r : ℕ) : ℝ) / Fintype.card (A.Q k)) + ε) *
            (Fintype.card (A.Q k) : ℝ) ^ 2 := by
      intro r hr1 hr2 hr3
      have h1 := hstep r hr1 hr2 hr3
      show ((lam (A.δ k) (r + 1) - lam (A.δ k) r : ℕ) : ℝ) + pen r ≤
          (gc (1/2) (((nn - r : ℕ) : ℝ) / n) + ε) * n ^ 2
      simp only [pen]
      split_ifs with hw
      · have h2 := hhk r hr1 hr2 hw.1 hw.2
        have hs4 : ((nn - r : ℕ) : ℝ) / n < 1/4 := by rw [div_lt_iff₀ hnpos]; linarith [hw.2]
        have hgc : gc (1/2) (((nn - r : ℕ) : ℝ) / n) = 1/2 - ((nn - r : ℕ) : ℝ) / n := by
          unfold gc
          rw [if_pos (by linarith), max_eq_right (by linarith)]
          ring
        rw [hgc]
        have : (1/2 - ((nn - r : ℕ) : ℝ) / n + ε) * n ^ 2 ≥ (1/4) * n ^ 2 := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          linarith
        linarith
      · linarith
    have hs := sum_steps_pen (δ := A.δ k) (A.sync k) (c := 1/2) (by norm_num) (by norm_num)
      hε.le hε.le (a := C) hCle
      (by have : nn = Fintype.card (A.Q k) := rfl; omega) pen hpen0 hpenbad hstep'
    simp only [← AutSeq.n_def] at hs
    rw [← hnn] at hs
    rw [← hn'] at hs
    -- the window
    set r1 := ⌊3 / 4 * n⌋₊ + 1 with hr1
    set r2 := ⌈(3 / 4 + η) * n⌉₊ with hr2
    have hr1R : (r1 : ℝ) ≤ 3 / 4 * n + 1 := by
      rw [hr1]; push_cast; linarith [Nat.floor_le (show (0 : ℝ) ≤ 3 / 4 * n by positivity)]
    have hr1R' : 3 / 4 * n < (r1 : ℝ) := by
      rw [hr1]; push_cast; exact Nat.lt_floor_add_one _
    have hr2R : (3 / 4 + η) * n ≤ (r2 : ℝ) := Nat.le_ceil _
    have hr2R' : (r2 : ℝ) < (3 / 4 + η) * n + 1 := Nat.ceil_lt_add_one (by positivity)
    have hwin : ∀ r ∈ Ico r1 r2, r ∈ Ico C (nn - 1) ∧ pen r = n ^ 2 / 16 := by
      intro r hr
      rw [mem_Ico] at hr
      have hrR1 : (r1 : ℝ) ≤ r := by exact_mod_cast hr.1
      have hrR2 : (r : ℝ) + 1 ≤ r2 := by exact_mod_cast hr.2
      have hrn : (r : ℝ) + 3 ≤ n := by nlinarith
      have hrnn : r + 3 ≤ nn := by
        have : ((r + 3 : ℕ) : ℝ) ≤ nn := by push_cast; rw [← hn']; exact hrn
        exact_mod_cast this
      have hcast : ((nn - r : ℕ) : ℝ) = n - r := by rw [Nat.cast_sub (by omega), ← hn']
      refine ⟨?_, ?_⟩
      · rw [mem_Ico]
        constructor
        · have : (C : ℝ) ≤ r := by nlinarith
          exact_mod_cast this
        · omega
      · simp only [pen]
        rw [if_pos]
        rw [hcast]
        constructor <;> nlinarith
    have hpensum : (((r2 - r1 : ℕ) : ℝ)) * (n ^ 2 / 16) ≤ ∑ r ∈ Ico C (nn - 1), pen r := by
      have hsub : Ico r1 r2 ⊆ Ico C (nn - 1) := fun r hr => (hwin r hr).1
      calc ((r2 - r1 : ℕ) : ℝ) * (n ^ 2 / 16) = ∑ r ∈ Ico r1 r2, pen r := by
            rw [sum_congr rfl (fun r hr => (hwin r hr).2), sum_const, Nat.card_Ico, nsmul_eq_mul]
        _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub (fun r _ _ => hpen0 r)
    have hcount : η * n - 1 ≤ ((r2 - r1 : ℕ) : ℝ) := by
      have hle : r1 ≤ r2 := by
        have : (r1 : ℝ) ≤ r2 := by nlinarith
        exact_mod_cast this
      rw [Nat.cast_sub hle]
      linarith
    -- integral
    have hCn : C ≤ nn := Nat.sub_le _ _
    have hxR : ((nn - C : ℕ) : ℝ) / n = 1 - (C : ℝ) / n := by
      rw [Nat.cast_sub hCn, ← hn', sub_div, div_self hnpos.ne']
    have hint := integral_gc_close (c := 1/2) (by norm_num) (by norm_num)
      (a := ((nn - C : ℕ) : ℝ) / n) (b := 1/2) (by positivity) (by norm_num)
    have hclose : |((nn - C : ℕ) : ℝ) / n - 1/2| ≤ ε := by
      rw [hxR, abs_le]; constructor <;> linarith [hnk.1, hnk.2]
    rw [hI] at hint
    have hint' : ∫ x in (0 : ℝ)..(((nn - C : ℕ) : ℝ) / n), gc (1/2) x ≤ 1/8 + ε / 2 := by linarith
    -- assemble
    have hn3 : (0 : ℝ) ≤ n ^ 3 := by positivity
    have hεn3 : 0 ≤ ε * n ^ 3 := mul_nonneg hε.le hn3
    have k1 : n ^ 3 * (∫ x in (0 : ℝ)..(((nn - C : ℕ) : ℝ) / n), gc (1/2) x) ≤ n ^ 3 * (1/8 + ε / 2) :=
      mul_le_mul_of_nonneg_left hint' hn3
    have hn2n3 : n ^ 2 ≤ ε / 64 * n ^ 3 := by
      have : n ^ 2 * 64 ≤ n ^ 2 * (ε * n) := mul_le_mul_of_nonneg_left hεn (by positivity)
      have e : n ^ 2 * (ε * n) = ε * n ^ 3 := by ring
      linarith only [this, e]
    have k3 : ((D.Su k).L : ℝ) ≤ ε * n ^ 3 := by
      have h23 : n ^ 2 ≤ n ^ 3 := pow_le_pow_right₀ (by linarith) (by norm_num)
      have := mul_le_mul_of_nonneg_left h23 hε.le
      linarith
    have k4 : (ε * n + 1) * n ^ 2 / 2 ≤ ε * n ^ 3 := by
      have e : (ε * n + 1) * n ^ 2 / 2 = ε * n ^ 3 / 2 + n ^ 2 / 2 := by ring
      linarith only [e, hn2n3, hεn3]
    have k5 : (η * n - 1) * (n ^ 2 / 16) = η / 16 * n ^ 3 - n ^ 2 / 16 := by ring
    have k6 : (η * n - 1) * (n ^ 2 / 16) ≤ ((r2 - r1 : ℕ) : ℝ) * (n ^ 2 / 16) :=
      mul_le_mul_of_nonneg_right hcount (by positivity)
    have hL : (lam (A.δ k) C : ℝ) ≤ (D.Su k).L := by exact_mod_cast D.lamC_le k
    have ht := lam_telescope (δ := A.δ k) (A.sync k) hCle (le_refl _)
    have hcast2 : ((lam (A.δ k) (nn - 1) : ℕ) : ℝ) = (lam (A.δ k) C : ℝ) +
        ∑ r ∈ Ico C (nn - 1), ((lam (A.δ k) (r + 1) - lam (A.δ k) r : ℕ) : ℝ) := by
      rw [ht]; push_cast; ring
    rw [hcast2] at hbk
    have hεη : ε = η / 256 := hεdef
    have hηn3 : 0 ≤ η * n ^ 3 := mul_nonneg hη0.le hn3
    have e1 : ε * n ^ 3 = η / 256 * n ^ 3 := by rw [hεη]
    linarith only [hbk, hs, k1, k3, k4, k5, k6, hpensum, hL, hn2n3, e1, hηn3, hεn3]
  obtain ⟨k, hk⟩ := hev.exists
  exact hk

end SeqData

end Cerny
