import Cerny.Asym2

/-!
# The step bound (10): the case 2s < 1 - c (Section 6)
-/

open Filter Topology Finset

namespace Cerny

universe u

namespace SeqData

variable {A : AutSeq.{u}} {𝓕 : Ultrafilter ℕ}

/-- C_k = n - m. -/
def Cdef (D : SeqData A 𝓕) (k : ℕ) : ℕ := A.n k - (D.Su k).m

/-- E_t has at least t edges when S is not compressed within t' ≥ t steps. -/
lemma two_mul_le_pairsE_of_incomp {Q α : Type*} [Fintype Q] [DecidableEq Q] {δ : Q → α → Q}
    (hsync : Synchronizing δ) {S : Finset Q} (hk : 2 ≤ S.card) {t' t : ℕ} (htt : t ≤ t')
    (hS : ∀ w : List α, w.length ≤ t' → (img δ S w).card = S.card) :
    2 * t ≤ (pairsE δ t univ).card := by
  have hcomp : ∃ w : List α, (img δ S w).card < S.card := by
    obtain ⟨w0, hw0⟩ := hsync
    obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.1 (by omega : 1 < S.card)
    exact ⟨w0, card_img_lt_of_ne hp hq hpq (hw0 p q)⟩
  obtain ⟨τ, -, ⟨w1, hw1l, hw1⟩, ⟨C⟩⟩ := exists_chain δ S hcomp
  have hτ : t ≤ τ := by
    by_contra h
    push Not at h
    have := hS w1 (by omega)
    omega
  exact C.two_mul_le_pairsE t hτ

lemma m_tendsto (D : SeqData A 𝓕) (c : ℝ)
    (hclim : Tendsto (fun k => (D.Cdef k : ℝ) / A.n k) (𝓕 : Filter ℕ) (𝓝 c)) :
    Tendsto (fun k => ((D.Su k).m : ℝ) / A.n k) (𝓕 : Filter ℕ) (𝓝 (1 - c)) := by
  have h1 : ∀ᶠ k in (𝓕 : Filter ℕ), ((D.Su k).m : ℝ) / A.n k = 1 - (D.Cdef k : ℝ) / A.n k := by
    filter_upwards [D.n_ge 1] with k hk
    have hm : (D.Su k).m ≤ A.n k := (D.Su k).m_le_card
    have hnR : (0 : ℝ) < A.n k := by exact_mod_cast hk
    unfold Cdef
    rw [Nat.cast_sub hm]
    field_simp
    ring
  exact (tendsto_const_nhds.sub hclim).congr' (EventuallyEq.symm h1)

lemma Cdef_real (D : SeqData A 𝓕) (k : ℕ) :
    (D.Cdef k : ℝ) = (A.n k : ℝ) - (D.Su k).m := by
  have h : (D.Su k).m ≤ A.n k := (D.Su k).m_le_card
  unfold Cdef; exact Nat.cast_sub h

set_option maxHeartbeats 4000000 in
open Classical in
/-- Case 2s < 1 - c of (10): incompressibility beyond β n² with β above the Section 6 bound is
impossible. -/
theorem caseB_contra (D : SeqData A 𝓕) (S : ∀ k, Finset (A.Q k)) (s c : ℝ) (hs : 0 < s)
    (hSlim : Tendsto (fun k => ((S k).card : ℝ) / A.n k) (𝓕 : Filter ℕ) (𝓝 s))
    (hclim : Tendsto (fun k => (D.Cdef k : ℝ) / A.n k) (𝓕 : Filter ℕ) (𝓝 c))
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (h2s : 2 * s < 1 - c)
    (β β' : ℝ) (hβ : 1/2 - s - c * max (2 * s - c) 0 / 2 < β) (hββ' : β < β') (hβ0 : 0 < β)
    (hS : ∀ᶠ k in (𝓕 : Filter ℕ), ∀ w : List (A.α k), w.length ≤ ⌊β' * (A.n k : ℝ) ^ 2⌋₊ →
      (img (A.δ k) (S k) w).card = (S k).card) : False := by
  set gap := β - (1/2 - s - c * max (2 * s - c) 0 / 2) with hgap
  have hgap0 : 0 < gap := by linarith
  set η := min (min (gap / 40) (s / 4)) ((1 - c - 2 * s) / 4) with hηdef
  have hη0 : 0 < η := lt_min (lt_min (by positivity) (by positivity)) (by linarith)
  have hηg : η ≤ gap / 40 := (min_le_left _ _).trans (min_le_left _ _)
  have hηs : η ≤ s / 4 := (min_le_left _ _).trans (min_le_right _ _)
  have hηc : η ≤ (1 - c - 2 * s) / 4 := min_le_right _ _
  have hdeg := D.deg2_asymp S s hs hSlim β β' hβ0 hββ' hS η hη0
  obtain ⟨Nn, hNn⟩ : ∃ Nn : ℕ, 4 / (η * s) ≤ Nn := exists_nat_ge _
  have hmlim := D.m_tendsto c hclim
  have hS1 := hSlim.eventually (Ioo_mem_nhds (show s - η < s by linarith) (show s < s + η by linarith))
  have hC1 := hclim.eventually (Ioo_mem_nhds (show c - η < c by linarith) (show c < c + η by linarith))
  have hm1 := hmlim.eventually (Ioo_mem_nhds (show 1 - c - η < 1 - c by linarith)
    (show 1 - c < 1 - c + η by linarith))
  have hev : ∀ᶠ k in (𝓕 : Filter ℕ), False := by
    filter_upwards [hdeg, hS, hS1, hC1, hm1, D.n_ge (Nn + 1)] with k hdk hSk hS1k hC1k hm1k hnk
    obtain ⟨hS1a, hS1b⟩ := hS1k
    obtain ⟨hC1a, hC1b⟩ := hC1k
    obtain ⟨hm1a, hm1b⟩ := hm1k
    set n := A.n k with hndef
    set Su := D.Su k with hSudef
    set t := ⌊β * (n : ℝ) ^ 2⌋₊ with htdef
    set t' := ⌊β' * (n : ℝ) ^ 2⌋₊ with ht'def
    set N : ℝ := (n : ℝ) with hN
    have hnR : (Nn : ℝ) + 1 ≤ N := by rw [hN]; exact_mod_cast hnk
    have hNpos : (0 : ℝ) < N := by have : (0 : ℝ) ≤ Nn := Nat.cast_nonneg _; linarith
    have hηsN : 4 ≤ η * s * N := by
      have := (div_le_iff₀ (by positivity : (0 : ℝ) < η * s)).1 hNn
      nlinarith
    haveI : Nonempty (A.Q k) := by
      have : 0 < Fintype.card (A.Q k) := by
        have : 1 ≤ n := by exact_mod_cast (show (1 : ℝ) ≤ n by linarith)
        simp only [hndef, AutSeq.n_def] at this; omega
      exact Fintype.card_pos_iff.1 this
    -- un-normalise
    set σ : ℝ := ((S k).card : ℝ) with hσ
    set x : ℝ := (D.Cdef k : ℝ) with hx
    set mR : ℝ := (Su.m : ℝ) with hmR
    have hσ_lo : (s - η) * N < σ := by rw [lt_div_iff₀ hNpos] at hS1a; exact hS1a
    have hσ_hi : σ < (s + η) * N := by rw [div_lt_iff₀ hNpos] at hS1b; exact hS1b
    have hx_lo : (c - η) * N < x := by rw [lt_div_iff₀ hNpos] at hC1a; exact hC1a
    have hx_hi : x < (c + η) * N := by rw [div_lt_iff₀ hNpos] at hC1b; exact hC1b
    have hm_lo : (1 - c - η) * N < mR := by rw [lt_div_iff₀ hNpos] at hm1a; exact hm1a
    have hxm : x = N - mR := D.Cdef_real k
    -- 2|S| ≤ m and |S| ≥ 2
    have h2Sm : 2 * (S k).card ≤ Su.m := by
      have : 2 * σ < mR := by nlinarith
      have : ((2 * (S k).card : ℕ) : ℝ) < Su.m := by push_cast; linarith
      exact_mod_cast this.le
    have hS2 : 2 ≤ (S k).card := by
      have : (2 : ℝ) ≤ σ := by nlinarith
      rw [hσ] at this
      exact_mod_cast this
    -- slow degrees
    set E := ⌈η * N⌉₊ with hE
    have hE1 : (E : ℝ) < η * N + 1 := Nat.ceil_lt_add_one (by positivity)
    have hE2 : η * N ≤ E := Nat.le_ceil _
    have hslow : ∀ u : List (A.α k), u.length ≤ Su.P → ∀ y ∈ img (A.δ k) Su.R u,
        2 * (S k).card - E ≤ ((img (A.δ k) Su.R u).filter
          (fun z => z ≠ y ∧ ¬ Mergeable (A.δ k) (t + Su.P) y z)).card := by
      intro u hu y hy
      have h1 := hdk u hu y hy
      have hmin : min (Su.m : ℝ) (2 * ((S k).card : ℝ)) = 2 * ((S k).card : ℝ) := by
        apply min_eq_right
        exact_mod_cast h2Sm
      rw [hmin] at h1
      have h2 : ((2 * (S k).card : ℕ) : ℝ) ≤ ((((img (A.δ k) Su.R u).filter
          (fun z => z ≠ y ∧ ¬ Mergeable (A.δ k) (t + Su.P) y z)).card + E : ℕ) : ℝ) := by
        push_cast; linarith
      have h3 := (Nat.cast_le (α := ℝ)).1 h2
      omega
    have hE' := two_mul_le_pairsE_of_incomp (A.sync k) hS2 (Nat.floor_le_floor (by
      have : (0 : ℝ) ≤ (n : ℝ) ^ 2 := by positivity
      nlinarith) : t ≤ t') hSk
    have h6 := Su.sec6_edges (A.sc k) t (2 * (S k).card - E) hslow hE'
    -- to reals
    have ht_lo : β * N ^ 2 - 1 < (t : ℝ) := by rw [hN]; exact Nat.sub_one_lt_floor _
    set Dl := 2 * (S k).card - E with hDl
    have hDlR : 2 * σ - E ≤ (Dl : ℝ) := by
      rw [hDl]
      have : (Nat.cast (2 * (S k).card - E) : ℝ) ≥ (2 * (S k).card : ℕ) - (E : ℝ) := by
        exact_mod_cast (show ((2 * (S k).card : ℕ) : ℤ) - E ≤ ((2 * (S k).card - E : ℕ) : ℤ) by omega)
      push_cast at this
      linarith
    have hCdef : Fintype.card (A.Q k) - Su.m = D.Cdef k := rfl
    set C := D.Cdef k with hC
    have h6R : 2 * (t : ℝ) + (N * Dl + C * ((Dl + 1 - C : ℕ) : ℝ)) ≤ N * (N - 1) := by
      have := h6
      rw [hCdef] at this
      have h' : ((2 * t + (Fintype.card (A.Q k) * Dl + C * (Dl + 1 - C)) : ℕ) : ℝ) ≤
          ((Fintype.card (A.Q k) * (Fintype.card (A.Q k) - 1) : ℕ) : ℝ) := by exact_mod_cast this
      have hn1 : 1 ≤ Fintype.card (A.Q k) := by
        have : 1 ≤ n := by exact_mod_cast (show (1 : ℝ) ≤ n by linarith)
        simpa [hndef] using this
      push_cast [Nat.cast_sub hn1] at h'
      have : (Fintype.card (A.Q k) : ℝ) = N := rfl
      rw [this] at h'
      exact h'
    have hlast : x * max 0 (2 * σ - E - x) ≤ C * ((Dl + 1 - C : ℕ) : ℝ) := by
      have hC0 : (0 : ℝ) ≤ C := Nat.cast_nonneg _
      have : max 0 (2 * σ - E - x) ≤ ((Dl + 1 - C : ℕ) : ℝ) := by
        apply max_le (Nat.cast_nonneg _)
        have : (Dl : ℝ) + 1 - C ≤ ((Dl + 1 - C : ℕ) : ℝ) := by
          have : ((Dl + 1 : ℕ) : ℤ) - C ≤ ((Dl + 1 - C : ℕ) : ℤ) := by omega
          exact_mod_cast this
        push_cast at this
        rw [hx]; linarith
      exact mul_le_mul_of_nonneg_left this hC0
    -- the key estimate
    have hM' : max 0 (2 * s - c - 5 * η) * N ≤ max 0 (2 * σ - E - x) := by
      rw [max_mul_of_nonneg _ _ hNpos.le, zero_mul]
      apply max_le_max le_rfl
      nlinarith
    have hM'0 : 0 ≤ max 0 (2 * s - c - 5 * η) := le_max_left _ _
    have hM'2 : max 0 (2 * s - c - 5 * η) ≤ 1 := max_le (by norm_num) (by linarith)
    have hx0 : 0 ≤ x := Nat.cast_nonneg _
    have hprod : (c - η) * N * (max 0 (2 * s - c - 5 * η) * N) ≤ x * max 0 (2 * σ - E - x) := by
      have a1 : (c - η) * N * (max 0 (2 * s - c - 5 * η) * N) ≤ x * (max 0 (2 * s - c - 5 * η) * N) :=
        mul_le_mul_of_nonneg_right hx_lo.le (by positivity)
      have a2 : x * (max 0 (2 * s - c - 5 * η) * N) ≤ x * max 0 (2 * σ - E - x) :=
        mul_le_mul_of_nonneg_left hM' hx0
      linarith
    have hcM : c * max (2 * s - c) 0 ≤ (c - η) * max 0 (2 * s - c - 5 * η) + 6 * η := by
      rcases le_total (2 * s - c) 0 with h | h
      · rw [max_eq_right h]; nlinarith
      · rw [max_eq_left h]
        have : 2 * s - c - 5 * η ≤ max 0 (2 * s - c - 5 * η) := le_max_right _ _
        nlinarith
    -- combine (everything is a multiple of N²)
    have hfinal : (2 * β - 1 + 2 * s + c * max (2 * s - c) 0 - 20 * η) * N ^ 2 ≤ 0 := by
      nlinarith
    have : 0 < 2 * β - 1 + 2 * s + c * max (2 * s - c) 0 - 20 * η := by linarith
    have : 0 < (2 * β - 1 + 2 * s + c * max (2 * s - c) 0 - 20 * η) * N ^ 2 := by positivity
    linarith
  obtain ⟨k, hk⟩ := hev.exists
  exact hk

end SeqData

end Cerny
