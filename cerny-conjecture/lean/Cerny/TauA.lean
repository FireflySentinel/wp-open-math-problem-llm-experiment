import Cerny.TauB

/-!
# The step bound (10): the case 2s ≥ 1 - c (Sections 4 and 5)
-/

open Filter Topology Finset

namespace Cerny

universe u

lemma arithA_Kη {K ε η : ℝ} (hK : 0 ≤ K) (hε : 0 < ε) (hη : η ≤ ε / (16 * (K + 1))) :
    2 * K * η ≤ ε / 8 := by
  have h1 := mul_le_mul_of_nonneg_left hη (by positivity : (0 : ℝ) ≤ 2 * K)
  have h2 : 2 * K * (ε / (16 * (K + 1))) ≤ ε / 8 := by
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  linarith

lemma arithA_final {β c ε ε0 η N K t xx KD : ℝ} (hβ : 2 * β = c ^ 2 + ε) (hε : 0 < ε)
    (ht : β * N ^ 2 - 1 < t) (hcount : 2 * t ≤ xx + KD) (hxx : xx ≤ (c + 2 * ε0) ^ 2 * N ^ 2)
    (hKD : KD ≤ 2 * K * η * N ^ 2 + K * N) (hcsq : (c + 2 * ε0) ^ 2 ≤ c ^ 2 + ε / 2)
    (hKη : 2 * K * η ≤ ε / 8) (hbig : 24 * (K + 1) * N ≤ 3 * ε / 8 * N ^ 2) (hN1 : 1 ≤ N)
    (hK0 : 0 ≤ K) : False := by
  have hN2 : 0 ≤ N ^ 2 := by positivity
  have s1 : (c + 2 * ε0) ^ 2 * N ^ 2 ≤ (c ^ 2 + ε / 2) * N ^ 2 := mul_le_mul_of_nonneg_right hcsq hN2
  have s2 : 2 * K * η * N ^ 2 ≤ ε / 8 * N ^ 2 := mul_le_mul_of_nonneg_right hKη hN2
  have s3 : 2 * β * N ^ 2 = (c ^ 2 + ε) * N ^ 2 := by rw [hβ]
  have hKN : 0 ≤ K * N := mul_nonneg hK0 (by linarith)
  nlinarith

lemma arithA_csq {c ε ε0 : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (h0 : 0 < ε0) (h1 : ε0 ≤ 1)
    (h2 : ε0 ≤ ε / 16) : (c + 2 * ε0) ^ 2 ≤ c ^ 2 + ε / 2 := by
  nlinarith

namespace SeqData

variable {A : AutSeq.{u}} {𝓕 : Ultrafilter ℕ}

set_option maxHeartbeats 8000000 in
open Classical in
/-- Case 2s ≥ 1 - c of (10): incompressibility beyond β n² with β > c²/2 is impossible. -/
theorem caseA_contra (D : SeqData A 𝓕) (S : ∀ k, Finset (A.Q k)) (s c : ℝ) (hs : 0 < s)
    (hSlim : Tendsto (fun k => ((S k).card : ℝ) / A.n k) (𝓕 : Filter ℕ) (𝓝 s))
    (hclim : Tendsto (fun k => (D.Cdef k : ℝ) / A.n k) (𝓕 : Filter ℕ) (𝓝 c))
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (h2s : 1 - c ≤ 2 * s)
    (β β' : ℝ) (hβ : c ^ 2 / 2 < β) (hββ' : β < β') (hβ0 : 0 < β)
    (hS : ∀ᶠ k in (𝓕 : Filter ℕ), ∀ w : List (A.α k), w.length ≤ ⌊β' * (A.n k : ℝ) ^ 2⌋₊ →
      (img (A.δ k) (S k) w).card = (S k).card) : False := by
  set ε := 2 * β - c ^ 2 with hεdef
  have hε : 0 < ε := by linarith
  set ε0 := min (min (ε / 16) (s / 4)) 1 with hε0def
  have hε00 : 0 < ε0 := lt_min (lt_min (by positivity) (by positivity)) one_pos
  have hε0ε : ε0 ≤ ε / 16 := (min_le_left _ _).trans (min_le_left _ _)
  have hε0s : ε0 ≤ s / 4 := (min_le_left _ _).trans (min_le_right _ _)
  have hε01 : ε0 ≤ 1 := min_le_right _ _
  set ξ := ε0 ^ 2 / 16 with hξ
  obtain ⟨K, hK⟩ := spectral_classes.{0} ξ (by positivity)
  set η := min (min (ε0 / 16) (ε / (16 * (K + 1)))) (s / 8) with hηdef
  have hη0 : 0 < η := lt_min (lt_min (by positivity) (by positivity)) (by positivity)
  have hηε0 : η ≤ ε0 / 16 := (min_le_left _ _).trans (min_le_left _ _)
  have hηK : η ≤ ε / (16 * (K + 1)) := (min_le_left _ _).trans (min_le_right _ _)
  have hηs : η ≤ s / 8 := min_le_right _ _
  have hdeg := D.deg2_asymp S s hs hSlim β β' hβ0 hββ' hS η hη0
  obtain ⟨Nn, hNn⟩ : ∃ Nn : ℕ, 64 * (K + 1) / (ε * ε0) + 64 / (η * s) + 64 / η +
      4 / (β' - β) ≤ Nn := exists_nat_ge _
  have hmlim := D.m_tendsto c hclim
  have hS1 := hSlim.eventually (Ioo_mem_nhds (show s - η / 4 < s by linarith)
    (show s < s + η / 4 by linarith))
  have hC1 := hclim.eventually (Ioo_mem_nhds (show c - η < c by linarith) (show c < c + η by linarith))
  have hm1 := hmlim.eventually (Ioo_mem_nhds (show 1 - c - η / 2 < 1 - c by linarith)
    (show 1 - c < 1 - c + η / 2 by linarith))
  have hev : ∀ᶠ k in (𝓕 : Filter ℕ), False := by
    filter_upwards [hdeg, hS, hS1, hC1, hm1, D.n_ge (Nn + 1), D.he η hη0, D.hP (K + 1),
      D.hL ((β' - β) / 2) (by linarith)] with k hdk hSk hS1k hC1k hm1k hnk hek hPk hLk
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
    have hp1 : (0 : ℝ) ≤ 64 / (η * s) := by positivity
    have hp2 : (0 : ℝ) ≤ 64 * (K + 1) / (ε * ε0) := by positivity
    have hp3 : (0 : ℝ) ≤ 64 / η := by positivity
    have hp4 : (0 : ℝ) ≤ 4 / (β' - β) := by
      have : 0 < β' - β := by linarith
      positivity
    have hNbig1 : 64 * (K + 1) / (ε * ε0) ≤ N := by linarith
    have hNbig2 : 64 / (η * s) ≤ N := by linarith
    have hNbig3 : 64 / η ≤ N := by linarith
    have hNbig4 : 4 / (β' - β) ≤ N := by linarith
    have hηsN : 64 ≤ η * s * N := by
      have := (div_le_iff₀ (by positivity : (0 : ℝ) < η * s)).1 hNbig2
      nlinarith
    have hKN : 64 * (K + 1) ≤ ε * ε0 * N := by
      have := (div_le_iff₀ (by positivity : (0 : ℝ) < ε * ε0)).1 hNbig1
      nlinarith
    have hηN : 64 ≤ η * N := by
      have := (div_le_iff₀ hη0).1 hNbig3
      linarith
    have hn1 : 1 ≤ n := by exact_mod_cast (show (1 : ℝ) ≤ n by linarith)
    haveI : Nonempty (A.Q k) := by
      have : 0 < Fintype.card (A.Q k) := by simp only [hndef, AutSeq.n_def] at hn1; omega
      exact Fintype.card_pos_iff.1 this
    set σ : ℝ := ((S k).card : ℝ) with hσ
    set mR : ℝ := (Su.m : ℝ) with hmR
    have hσ_lo : (s - η / 4) * N < σ := by rw [lt_div_iff₀ hNpos] at hS1a; exact hS1a
    have hx_hi : (D.Cdef k : ℝ) < (c + η) * N := by rw [div_lt_iff₀ hNpos] at hC1b; exact hC1b
    have hm_lo : (1 - c - η / 2) * N < mR := by rw [lt_div_iff₀ hNpos] at hm1a; exact hm1a
    have hm_hi : mR < (1 - c + η / 2) * N := by rw [div_lt_iff₀ hNpos] at hm1b; exact hm1b
    have hmn : mR ≤ N := by rw [hmR, hN]; exact_mod_cast Su.m_le_card
    have heR : (Su.e : ℝ) ≤ η * N := hek
    have hS2 : 2 ≤ (S k).card := by
      have : (2 : ℝ) ≤ σ := by nlinarith
      rw [hσ] at this; exact_mod_cast this
    -- internal fast degrees are small
    set Dthr' := ⌊2 * η * N⌋₊ + 1 with hDthr'
    have hDthr'R : (Dthr' : ℝ) ≤ 2 * η * N + 1 := by
      rw [hDthr']; push_cast; linarith [Nat.floor_le (show (0 : ℝ) ≤ 2 * η * N by positivity)]
    have hint : ∀ u : List (A.α k), u.length ≤ Su.P → ∀ y ∈ img (A.δ k) Su.R u,
        degE (A.δ k) (t + Su.P) (img (A.δ k) Su.R u) y < Dthr' := by
      intro u hu y hy
      have h1 := hdk u hu y hy
      have hc := card_slow_add_degE (δ := A.δ k) (t + Su.P) (img (A.δ k) Su.R u) hy
      have hYm : (img (A.δ k) Su.R u).card ≤ Su.m := card_img_le _ _
      have hmin : mR - η * N ≤ min mR (2 * σ) := by
        apply le_min (by linarith)
        nlinarith
      have h2 : ((degE (A.δ k) (t + Su.P) (img (A.δ k) Su.R u) y : ℕ) : ℝ) < 2 * η * N := by
        have hcR : (((img (A.δ k) Su.R u).filter (fun z => z ≠ y ∧
            ¬ Mergeable (A.δ k) (t + Su.P) y z)).card : ℝ) +
            (degE (A.δ k) (t + Su.P) (img (A.δ k) Su.R u) y : ℝ) + 1 =
            ((img (A.δ k) Su.R u).card : ℝ) := by exact_mod_cast hc
        have hYmR : ((img (A.δ k) Su.R u).card : ℝ) ≤ mR := by rw [hmR]; exact_mod_cast hYm
        linarith
      have h3 : 2 * η * N < Dthr' := by
        rw [hDthr']; push_cast
        exact Nat.lt_floor_add_one _
      have h4 : ((degE (A.δ k) (t + Su.P) (img (A.δ k) Su.R u) y : ℕ) : ℝ) < Dthr' := by linarith
      exact_mod_cast h4
    -- |S| ≤ m and t + L ≤ t'
    have hββ'0 : 0 < β' - β := by linarith only [hββ']
    have hN2 : 4 ≤ (β' - β) * N := by
      have := (div_le_iff₀ hββ'0).1 hNbig4; linarith only [this]
    have hN1 : (1 : ℝ) ≤ N := by linarith only [hnR, Nat.cast_nonneg (α := ℝ) Nn]
    have ht_lo : β * N ^ 2 - 1 < (t : ℝ) := by rw [hN]; exact Nat.sub_one_lt_floor _
    have ht_le : (t : ℝ) ≤ β * N ^ 2 := by rw [hN]; exact Nat.floor_le (by positivity)
    have ht'_lo : β' * N ^ 2 - 1 < (t' : ℝ) := by rw [hN]; exact Nat.sub_one_lt_floor _
    have hNsq : N ≤ N ^ 2 := by nlinarith only [hN1, hNpos]
    have htL : t + Su.L ≤ t' := by
      have h1 : (β' - β) * N ^ 2 = (β' - β) * N * N := by ring
      have h2 : 4 * N ≤ (β' - β) * N * N := mul_le_mul_of_nonneg_right hN2 hNpos.le
      have : ((t + Su.L : ℕ) : ℝ) ≤ t' := by
        push_cast; linarith only [ht_le, hLk, ht'_lo, h1, h2, hN1]
      exact_mod_cast this
    have hSm : (S k).card ≤ Su.m := by
      have h1 := hSk Su.v (Su.hv.trans (by omega))
      rw [← h1]
      exact card_le_card (img_mono (subset_univ _) _)
    have hSmR : σ ≤ mR := by rw [hσ, hmR]; exact_mod_cast hSm
    -- the threshold b
    set B0 := ⌈ε0 * N⌉₊ with hB0
    have hB0R : ε0 * N ≤ B0 := Nat.le_ceil _
    have hB0R' : (B0 : ℝ) < ε0 * N + 1 := Nat.ceil_lt_add_one (by positivity)
    have hηN2 : η * N ≤ ε0 * N / 16 := by
      have := mul_le_mul_of_nonneg_right hηε0 hNpos.le; linarith only [this]
    have hε0N : 1024 ≤ ε0 * N := by linarith only [hηN2, hηN]
    have h1N : 1 ≤ ε0 * N / 4 := by linarith only [hε0N]
    have hsN1 : 64 ≤ s * N := by nlinarith only [hηsN, hηε0, hε01, hη0, hs, hNpos]
    have hB0m : B0 ≤ Su.m := by
      have hsN : ε0 * N ≤ s / 4 * N := mul_le_mul_of_nonneg_right hε0s hNpos.le
      have hsη : η * N ≤ s / 8 * N := mul_le_mul_of_nonneg_right hηs hNpos.le
      have : (B0 : ℝ) ≤ mR := by linarith only [hB0R', hsN, hsη, hσ_lo, hSmR, hsN1]
      rw [hmR] at this; exact_mod_cast this
    set b := Su.m - B0 with hb
    have hbR : (b : ℝ) = mR - B0 := by rw [hb, hmR]; push_cast [Nat.cast_sub hB0m]; ring
    set ex := ⌊ε0 * N / 4⌋₊ with hex
    have hexR : ε0 * N / 4 - 1 < ex := Nat.sub_one_lt_floor _
    have hexR2 : (ex : ℝ) ≤ ε0 * N / 4 := Nat.floor_le (by positivity)
    have hθR : ((Su.e + Dthr' : ℕ) : ℝ) ≤ 3 * η * N + 1 := by
      push_cast; linarith only [hek, hDthr'R]
    have hdegY : ∀ u : List (A.α k), u.length ≤ Su.P → ∀ y ∈ img (A.δ k) Su.R u,
        Su.m ≤ ((img (A.δ k) Su.R u).filter (fun z => z ≠ y ∧
          ¬ Mergeable (A.δ k) (t + Su.P) y z)).card + (Su.e + Dthr') := by
      intro u hu y hy
      have h1 := hint u hu y hy
      have h2 := Su.Ru_loss u hu
      have h3 := card_slow_add_degE (δ := A.δ k) (t + Su.P) (img (A.δ k) Su.R u) hy
      omega
    -- classes
    let adj : A.Q k → A.Q k → Prop := fun y z => z ≠ y ∧ ¬ Mergeable (A.δ k) (t + Su.P) y z
    have hadj : ∀ p q, adj p q → adj q p := fun p q h => ⟨Ne.symm h.1, fun hm => h.2 hm.symm⟩
    obtain ⟨cls, hcls⟩ := hK (A.Q k) adj hadj
    have hcardN : (Fintype.card (A.Q k) : ℝ) = N := rfl
    have hgap : 3 * ε0 * N / 4 ≤ (B0 : ℝ) - (Su.e + Dthr' : ℕ) := by
      linarith only [hB0R, hθR, hηN2, hε0N]
    have hclsok : ∀ u u' : List (A.α k), u.length ≤ Su.P → u'.length ≤ Su.P →
        cls (img (A.δ k) Su.R u) = cls (img (A.δ k) Su.R u') →
        ((img (A.δ k) Su.R u').filter (fun y => ((img (A.δ k) Su.R u).filter
          (fun z => z ≠ y ∧ ¬ Mergeable (A.δ k) (t + Su.P) y z)).card < b)).card ≤ ex := by
      intro u u' hu hu' hc
      set X := img (A.δ k) Su.R u
      set Y := img (A.δ k) Su.R u'
      set T := Y.filter (fun y => (X.filter (fun z => z ≠ y ∧
        ¬ Mergeable (A.δ k) (t + Su.P) y z)).card < b) with hT
      have hsum := hcls X Y hc
      have hterm : ∀ y ∈ T, ((B0 : ℝ) - (Su.e + Dthr' : ℕ)) ≤
          |((X.filter (adj y)).card : ℝ) - ((Y.filter (adj y)).card : ℝ)| := by
        intro y hy
        rw [hT, mem_filter] at hy
        have h1 := hdegY u' hu' y hy.1
        have h2 := hy.2
        have h1R : (Su.m : ℝ) ≤ ((Y.filter (fun z => z ≠ y ∧
            ¬ Mergeable (A.δ k) (t + Su.P) y z)).card : ℝ) + ((Su.e + Dthr' : ℕ) : ℝ) := by
          exact_mod_cast h1
        have h2R : ((X.filter (fun z => z ≠ y ∧
            ¬ Mergeable (A.δ k) (t + Su.P) y z)).card : ℝ) + 1 ≤ b := by exact_mod_cast h2
        have eX : (X.filter (adj y)) = X.filter (fun z => z ≠ y ∧
            ¬ Mergeable (A.δ k) (t + Su.P) y z) := rfl
        have eY : (Y.filter (adj y)) = Y.filter (fun z => z ≠ y ∧
            ¬ Mergeable (A.δ k) (t + Su.P) y z) := rfl
        rw [eX, eY, abs_sub_comm]
        refine le_trans ?_ (le_abs_self _)
        rw [hbR] at h2R
        rw [← hmR] at h1R
        linarith only [h1R, h2R]
      have hTsum : (T.card : ℝ) * ((B0 : ℝ) - (Su.e + Dthr' : ℕ)) ≤ ξ * N ^ 2 := by
        rw [← hcardN]
        calc (T.card : ℝ) * ((B0 : ℝ) - (Su.e + Dthr' : ℕ))
            = ∑ y ∈ T, ((B0 : ℝ) - (Su.e + Dthr' : ℕ)) := by rw [sum_const, nsmul_eq_mul]
          _ ≤ ∑ y ∈ T, |((X.filter (adj y)).card : ℝ) - ((Y.filter (adj y)).card : ℝ)| :=
              sum_le_sum hterm
          _ ≤ ∑ y, |((X.filter (adj y)).card : ℝ) - ((Y.filter (adj y)).card : ℝ)| :=
              sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => abs_nonneg _)
          _ ≤ _ := hsum
      have hT0 : (0 : ℝ) ≤ T.card := Nat.cast_nonneg _
      have h1 : (T.card : ℝ) * (3 * ε0 * N / 4) ≤ ξ * N ^ 2 :=
        le_trans (mul_le_mul_of_nonneg_left hgap hT0) hTsum
      have h2 : ξ * N ^ 2 = (ε0 * N / 12) * (3 * ε0 * N / 4) := by rw [hξ]; ring
      rw [h2] at h1
      have h3 : (T.card : ℝ) ≤ ε0 * N / 12 := le_of_mul_le_mul_right h1 (by positivity)
      have : (T.card : ℝ) ≤ ex := by linarith only [h3, hexR, hε0N]
      exact_mod_cast this
    have hnum : b + ex + (Su.e + Dthr') ≤ Su.m := by
      have : ((ex + (Su.e + Dthr') : ℕ) : ℝ) ≤ B0 := by
        have e1 : ((ex + (Su.e + Dthr') : ℕ) : ℝ) = (ex : ℝ) + ((Su.e + Dthr' : ℕ) : ℝ) := by
          push_cast; ring
        rw [e1]; linarith only [hexR2, hθR, hB0R, hηN2, hε0N]
      have h' : ex + (Su.e + Dthr') ≤ B0 := by exact_mod_cast this
      omega
    have hPK : K * Fintype.card (A.Q k) < Su.P := by
      have : (K : ℝ) * N < Su.P := by linarith only [hPk, hNpos]
      rw [← hcardN] at this
      exact_mod_cast this
    have hD0 : 1 ≤ b - Su.e := by
      have hsN : ε0 * N ≤ s / 4 * N := mul_le_mul_of_nonneg_right hε0s hNpos.le
      have hsη : η * N ≤ s / 8 * N := mul_le_mul_of_nonneg_right hηs hNpos.le
      have : (1 : ℝ) + Su.e ≤ b := by
        rw [hbR]; linarith only [hB0R', hsN, hsη, hσ_lo, hSmR, hsN1, hek]
      have h' : 1 + Su.e ≤ b := by exact_mod_cast this
      omega
    have hcount := Su.sec45_count (A.sc k) (A.sync k) (S k) t t' b K Dthr' ex cls hSk hS2 htL
      hint hclsok hnum hPK hD0
    -- the final estimate
    have hbe : b - Su.e ≤ Fintype.card (A.Q k) := by have := Su.m_le_card; omega
    set x := Fintype.card (A.Q k) - (b - Su.e) with hxdef
    have hxR : (x : ℝ) = N - (mR - B0 - Su.e) := by
      have h1 : Su.e ≤ b := by omega
      have e1 : (x : ℝ) = (Fintype.card (A.Q k) : ℝ) - ((b : ℝ) - Su.e) := by
        rw [hxdef, Nat.cast_sub hbe, Nat.cast_sub h1]
      rw [e1, hcardN, hbR]
    have hCdef := D.Cdef_real k
    have hxh : (D.Cdef k : ℝ) < (c + η) * N := hx_hi
    rw [hCdef] at hxh
    have hxle : (x : ℝ) ≤ (c + 2 * ε0) * N := by
      rw [hxR]
      have : (A.n k : ℝ) = N := rfl
      rw [this, ← hmR] at hxh
      have h2ε : (c + η) * N + (ε0 * N + 1) + η * N ≤ (c + 2 * ε0) * N := by
        have : 2 * (η * N) + 1 ≤ ε0 * N := by linarith only [hηN2, hε0N]
        linarith only [this]
      linarith only [hxh, h2ε, hB0R', hek]
    have hch : 2 * Nat.choose x 2 ≤ x * x := by
      rw [Nat.choose_two_right]
      calc 2 * (x * (x - 1) / 2) ≤ x * (x - 1) := Nat.mul_div_le _ _
        _ ≤ x * x := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    have hcountR : 2 * (t : ℝ) ≤ (x : ℝ) * x + K * (N * Dthr') := by
      have h1 : ((2 * t : ℕ) : ℝ) ≤
          ((2 * Nat.choose x 2 + K * (Fintype.card (A.Q k) * Dthr') : ℕ) : ℝ) := by
        exact_mod_cast hcount
      have h2 : ((2 * Nat.choose x 2 : ℕ) : ℝ) ≤ ((x * x : ℕ) : ℝ) := by exact_mod_cast hch
      push_cast at h1 h2
      rw [hcardN] at h1
      linarith only [h1, h2]
    have hx0 : (0 : ℝ) ≤ x := Nat.cast_nonneg _
    have hcN : (0 : ℝ) ≤ (c + 2 * ε0) * N := by positivity
    have hxx : (x : ℝ) * x ≤ (c + 2 * ε0) ^ 2 * N ^ 2 := by
      have := mul_le_mul hxle hxle hx0 hcN
      have e : (c + 2 * ε0) * N * ((c + 2 * ε0) * N) = (c + 2 * ε0) ^ 2 * N ^ 2 := by ring
      linarith only [this, e]
    have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg _
    have hKD : (K : ℝ) * (N * Dthr') ≤ 2 * K * η * N ^ 2 + K * N := by
      have h1 : N * (Dthr' : ℝ) ≤ N * (2 * η * N + 1) := mul_le_mul_of_nonneg_left hDthr'R hNpos.le
      have h2 := mul_le_mul_of_nonneg_left h1 hK0
      have e : (K : ℝ) * (N * (2 * η * N + 1)) = 2 * K * η * N ^ 2 + K * N := by ring
      linarith only [h2, e]
    have hcsq : (c + 2 * ε0) ^ 2 ≤ c ^ 2 + ε / 2 := arithA_csq hc0 hc1 hε00 hε01 hε0ε
    have hKη : 2 * K * η ≤ ε / 8 := arithA_Kη hK0 hε hηK
    have hbig : 24 * (K + 1) * N ≤ 3 * ε / 8 * N ^ 2 := by
      have h1 := (div_le_iff₀ (by positivity : (0 : ℝ) < ε * ε0)).1 hNbig1
      have h2 : ε * ε0 * N ≤ ε * N := by
        have := mul_le_mul_of_nonneg_left hε01 hε.le
        have := mul_le_mul_of_nonneg_right this hNpos.le
        linarith only [this]
      have h3 : 64 * ((K : ℝ) + 1) ≤ ε * N := by linarith only [h1, h2]
      have h4 := mul_le_mul_of_nonneg_right h3 hNpos.le
      have e : 3 * ε / 8 * N ^ 2 = 3 / 8 * (ε * N * N) := by ring
      linarith only [h4, e]
    have e2β : 2 * β = c ^ 2 + ε := by rw [hεdef]; ring
    exact arithA_final e2β hε ht_lo hcountR hxx hKD hcsq hKη hbig hN1 hK0
  obtain ⟨k, hk⟩ := hev.exists
  exact hk

end SeqData

end Cerny
