import Cerny.Final18
import Cerny.General

/-!
# The main theorem: limsup R_n / n³ < 1/8

R_n is the largest reset threshold of an n-state synchronizing automaton over any alphabet.
-/

open Filter Topology Finset

namespace Cerny

universe u

/-- The final contradiction along a bad sequence. -/
theorem final_contra (A : AutSeq.{u}) (𝓕 : Ultrafilter ℕ) (hbig : Tendsto A.n (𝓕 : Filter ℕ) atTop)
    (hbad : ∀ δ0 > 0, ∀ᶠ k in (𝓕 : Filter ℕ),
      (1/8 - δ0) * (A.n k : ℝ) ^ 3 < lam (A.δ k) (A.n k - 1)) : False := by
  rcases sec21_asymp A 𝓕 hbig with ⟨κ, hκ, t, ht, hDt⟩ | hsmall
  · obtain ⟨Su, J, hP, he, hB, htL, hJ, hJB⟩ := setup_seq A 𝓕 hbig t ht
    let D : SeqData A 𝓕 := ⟨Su, J, hbig, hP, he, hB, hJ, hJB⟩
    obtain ⟨c, hcI, hclim⟩ := exists_ulim (𝓕 := 𝓕) (fun k => (D.Cdef k : ℝ) / A.n k) 0 1
      (Eventually.of_forall (fun k => ⟨by positivity, by
        apply div_le_one_of_le₀ _ (Nat.cast_nonneg _)
        exact_mod_cast Nat.sub_le _ _⟩))
    have hc0 := hcI.1
    have hc1 := hcI.2
    -- c ≥ κ
    have hcκ : κ ≤ c := by
      apply ge_of_tendsto hclim
      filter_upwards [hDt, D.n_ge 1] with k hk hn
      have hnpos : (0 : ℝ) < A.n k := by exact_mod_cast hn
      obtain ⟨y, hy, hd⟩ := Dmax_spec (δ := A.δ k) (t k)
      have h1 := (D.Su k).hopt y (hy.trans (htL k))
      have h2 := card_img_add_defi (δ := A.δ k) y
      have hDC : Dmax (A.δ k) (t k) ≤ D.Cdef k := by
        unfold SeqData.Cdef
        simp only [AutSeq.n_def]
        have : (D.Su k).m = (img (A.δ k) univ (D.Su k).v).card := rfl
        omega
      have : κ * A.n k ≤ D.Cdef k := hk.trans (by exact_mod_cast hDC)
      rw [le_div_iff₀ hnpos]; exact this
    have hcpos : 0 < c := lt_of_lt_of_le hκ hcκ
    by_cases h1 : c < 1/3
    · exact D.contra_I c hclim (Or.inl ⟨hcpos, h1⟩) hbad
    · push Not at h1
      by_cases h2 : c < 1/2
      · exact D.contra_mid c hclim h1 h2 hbad
      · push Not at h2
        by_cases h3 : c = 1/2
        · rw [h3] at hclim
          exact D.contra_half hclim hbad
        · exact D.contra_I c hclim (Or.inr ⟨lt_of_le_of_ne h2 (Ne.symm h3), hc1⟩) hbad
  · have hev : ∀ᶠ k in (𝓕 : Filter ℕ), False := by
      filter_upwards [hsmall (1/16) (by norm_num), hbad (1/16) (by norm_num)] with k h1 h2
      have : (0 : ℝ) ≤ (A.n k : ℝ) ^ 3 := by positivity
      linarith
    obtain ⟨k, hk⟩ := hev.exists
    exact hk

/-- The strongly connected case: there is ρ < 1/8 such that every strongly connected
synchronizing automaton with enough states has a reset word of length at most ρ n³. -/
theorem cerny_sc : ∃ ρ : ℝ, ρ < 1/8 ∧ ∃ N : ℕ, ∀ (Q : Type) [Fintype Q] [DecidableEq Q]
    (α : Type u) (δ : Q → α → Q), StronglyConnected δ → Synchronizing δ → N ≤ Fintype.card Q →
      ∃ w : List α, IsReset δ w ∧ (w.length : ℝ) ≤ ρ * (Fintype.card Q : ℝ) ^ 3 := by
  by_contra H
  have key : ∀ k : ℕ, ∃ (Q : Type) (_ : Fintype Q) (_ : DecidableEq Q) (α : Type u)
      (δ : Q → α → Q), StronglyConnected δ ∧ Synchronizing δ ∧ k ≤ Fintype.card Q ∧
        ∀ w : List α, IsReset δ w → (1/8 - 1 / ((k : ℝ) + 2)) * (Fintype.card Q : ℝ) ^ 3 <
          w.length := by
    intro k
    by_contra hk
    apply H
    refine ⟨1/8 - 1 / ((k : ℝ) + 2), by
      have : (0 : ℝ) < 1 / ((k : ℝ) + 2) := by positivity
      linarith, k, ?_⟩
    intro Q _ _ α δ hsc hsy hN
    by_contra hw
    apply hk
    refine ⟨Q, inferInstance, inferInstance, α, δ, hsc, hsy, hN, ?_⟩
    intro w hw'
    by_contra hlt
    push Not at hlt
    exact hw ⟨w, hw', hlt⟩
  choose Q hfin hdeq α δ hsc hsy hN hbad using key
  let A : AutSeq.{u} := ⟨Q, hfin, hdeq, α, δ, hsc, hsy⟩
  let 𝓕 : Ultrafilter ℕ := Filter.hyperfilter ℕ
  have hid : Tendsto (fun k : ℕ => k) (𝓕 : Filter ℕ) atTop :=
    (Filter.hyperfilter_le_cofinite).trans Nat.cofinite_eq_atTop.le
  have hbig : Tendsto A.n (𝓕 : Filter ℕ) atTop :=
    tendsto_atTop_mono (fun k => hN k) hid
  apply final_contra A 𝓕 hbig
  intro δ0 hδ0
  obtain ⟨K, hK⟩ : ∃ K : ℕ, 1 / δ0 ≤ K := exists_nat_ge _
  filter_upwards [hid.eventually (eventually_ge_atTop (K + 1))] with k hk
  have hn1 : 1 ≤ Fintype.card (Q k) := (show 1 ≤ k by omega).trans (hN k)
  haveI : Nonempty (Q k) := Fintype.card_pos_iff.1 (by omega)
  obtain ⟨w, hwr, hwl⟩ := reset_of_lam (A.sync k)
  have h1 := hbad k w hwr
  have h2 : 1 / ((k : ℝ) + 2) ≤ δ0 := by
    rw [div_le_iff₀ (by positivity)]
    have h3 := (div_le_iff₀ hδ0).1 hK
    have : (K : ℝ) + 1 ≤ k := by exact_mod_cast hk
    nlinarith
  have hn3 : (0 : ℝ) ≤ (Fintype.card (Q k) : ℝ) ^ 3 := by positivity
  have h4 : (1/8 - δ0) * (Fintype.card (Q k) : ℝ) ^ 3 ≤
      (1/8 - 1 / ((k : ℝ) + 2)) * (Fintype.card (Q k) : ℝ) ^ 3 :=
    mul_le_mul_of_nonneg_right (by linarith) hn3
  show (1/8 - δ0) * (Fintype.card (Q k) : ℝ) ^ 3 < lam (δ k) (Fintype.card (Q k) - 1)
  rw [← hwl]
  linarith

/-- Main theorem: there is ρ < 1/8 such that every synchronizing automaton with n ≥ N states
(over any alphabet) has a reset word of length at most ρ n³. -/
theorem cerny_main : ∃ ρ : ℝ, ρ < 1/8 ∧ ∃ N : ℕ, ∀ (Q : Type) [Fintype Q] [DecidableEq Q]
    (α : Type u) (δ : Q → α → Q), Synchronizing δ → N ≤ Fintype.card Q →
      ∃ w : List α, IsReset δ w ∧ (w.length : ℝ) ≤ ρ * (Fintype.card Q : ℝ) ^ 3 := by
  obtain ⟨ρ0, hρ0, N0, H⟩ := cerny_sc.{u}
  set ρ' := max ρ0 0 with hρ'
  have hρ'8 : ρ' < 1/8 := max_lt hρ0 (by norm_num)
  have hρ'0 : 0 ≤ ρ' := le_max_right _ _
  set g := (1/8 - ρ') / 2 with hg
  have hg0 : 0 < g := by linarith
  obtain ⟨N1, hN1⟩ : ∃ N1 : ℕ, 4 / g ≤ N1 := exists_nat_ge _
  refine ⟨ρ' + g, by linarith, max (N0 ^ 2) (N1 + 1), ?_⟩
  intro Q _ _ α δ hsync hN
  have H' : ∀ (Q' : Type) [Fintype Q'] [DecidableEq Q'] (δ' : Q' → α → Q'),
      StronglyConnected δ' → Synchronizing δ' → N0 ≤ Fintype.card Q' →
        ∃ w : List α, IsReset δ' w ∧ (w.length : ℝ) ≤ ρ' * (Fintype.card Q' : ℝ) ^ 3 := by
    intro Q' _ _ δ' hsc hsy hn
    obtain ⟨w, hw, hl⟩ := H Q' α δ' hsc hsy hn
    refine ⟨w, hw, hl.trans ?_⟩
    have : (0 : ℝ) ≤ (Fintype.card Q' : ℝ) ^ 3 := by positivity
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) this
  obtain ⟨w, hw, hl⟩ := reduce_sc hρ'0 H' Q δ hsync
  refine ⟨w, hw, hl.trans ?_⟩
  set n : ℝ := (Fintype.card Q : ℝ) with hn
  have hnN1 : (N1 : ℝ) + 1 ≤ n := by
    have : N1 + 1 ≤ Fintype.card Q := (le_max_right _ _).trans hN
    rw [hn]; exact_mod_cast this
  have hnN0 : ((N0 : ℝ)) ^ 2 ≤ n := by
    have : N0 ^ 2 ≤ Fintype.card Q := (le_max_left _ _).trans hN
    rw [hn]; exact_mod_cast this
  have hgn : 4 ≤ g * n := by
    have h1 := (div_le_iff₀ hg0).1 hN1
    have h2 := mul_le_mul_of_nonneg_left (show (N1 : ℝ) ≤ n by linarith) hg0.le
    linarith
  have hnpos : (0 : ℝ) < n := by
    have : (0 : ℝ) ≤ N1 := Nat.cast_nonneg _
    linarith
  have hn2 : n ^ 2 ≤ g / 4 * n ^ 3 := by
    have : n ^ 2 * 4 ≤ n ^ 2 * (g * n) := mul_le_mul_of_nonneg_left hgn (by positivity)
    nlinarith
  have hN03 : (N0 : ℝ) ^ 3 ≤ n ^ 2 := by
    have h0 : (0 : ℝ) ≤ N0 := Nat.cast_nonneg _
    by_cases hN0 : (N0 : ℝ) ≤ 1
    · have : (N0 : ℝ) ^ 3 ≤ 1 := by
        calc (N0 : ℝ) ^ 3 ≤ 1 ^ 3 := pow_le_pow_left₀ h0 hN0 3
          _ = 1 := by norm_num
      nlinarith
    · push Not at hN0
      have h3 : (N0 : ℝ) ^ 3 ≤ (N0 : ℝ) ^ 4 := pow_le_pow_right₀ hN0.le (by norm_num)
      have h4 : (N0 : ℝ) ^ 4 = ((N0 : ℝ) ^ 2) ^ 2 := by ring
      have h5 : ((N0 : ℝ) ^ 2) ^ 2 ≤ n ^ 2 := pow_le_pow_left₀ (by positivity) hnN0 2
      linarith
  have : (ρ' + g) * n ^ 3 = ρ' * n ^ 3 + g * n ^ 3 := by ring
  nlinarith

/-- The reset threshold: the least length of a reset word (0 if none). -/
noncomputable def rt {Q α : Type*} (δ : Q → α → Q) : ℕ := by
  classical
  exact if h : ∃ ℓ, ∃ w : List α, w.length = ℓ ∧ IsReset δ w then Nat.find h else 0

/-- R_n: the largest reset threshold of an n-state synchronizing automaton (alphabet in Type). -/
noncomputable def Rmax (n : ℕ) : ℕ :=
  sSup {ℓ | ∃ (α : Type) (δ : Fin n → α → Fin n), Synchronizing δ ∧ rt δ = ℓ}

/-- R_n ≤ (1/8 - δ) n³ for all large n. -/
theorem Rmax_bound : ∃ δ0 : ℝ, 0 < δ0 ∧ ∃ N : ℕ, ∀ n ≥ N,
    (Rmax n : ℝ) ≤ (1/8 - δ0) * (n : ℝ) ^ 3 := by
  obtain ⟨ρ, hρ, N, H⟩ := cerny_main.{0}
  refine ⟨min (1/8 - ρ) (1/16), lt_min (by linarith) (by norm_num), N, fun n hn => ?_⟩
  have hδ1 : min (1/8 - ρ) (1/16) ≤ 1/8 - ρ := min_le_left _ _
  have hδ2 : min (1/8 - ρ) (1/16) ≤ 1/16 := min_le_right _ _
  have hn3 : (0 : ℝ) ≤ (n : ℝ) ^ 3 := by positivity
  have hρle : ρ * (n : ℝ) ^ 3 ≤ (1/8 - min (1/8 - ρ) (1/16)) * (n : ℝ) ^ 3 :=
    mul_le_mul_of_nonneg_right (by linarith) hn3
  have hnn : 0 ≤ (1/8 - min (1/8 - ρ) (1/16)) * (n : ℝ) ^ 3 :=
    mul_nonneg (by linarith) hn3
  set S : Set ℕ := {ℓ | ∃ (α : Type) (δ : Fin n → α → Fin n), Synchronizing δ ∧ rt δ = ℓ} with hS
  have hbd : ∀ ℓ ∈ S, (ℓ : ℝ) ≤ ρ * (n : ℝ) ^ 3 := by
    rintro ℓ ⟨α, δ, hs, rfl⟩
    obtain ⟨w, hw, hl⟩ := H (Fin n) α δ hs (by simpa using hn)
    simp only [Fintype.card_fin] at hl
    have : rt δ ≤ w.length := by
      classical
      have h : ∃ ℓ, ∃ w : List α, w.length = ℓ ∧ IsReset δ w := ⟨_, w, rfl, hw⟩
      unfold rt
      rw [dif_pos h]
      exact Nat.find_min' h ⟨w, rfl, hw⟩
    exact (by exact_mod_cast this : (rt δ : ℝ) ≤ w.length).trans hl
  show ((sSup S : ℕ) : ℝ) ≤ _
  by_cases hne : S.Nonempty
  · have hbdd : BddAbove S := ⟨⌊ρ * (n : ℝ) ^ 3⌋₊, fun ℓ hℓ => Nat.le_floor (hbd ℓ hℓ)⟩
    exact (hbd _ (Nat.sSup_mem hne hbdd)).trans hρle
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    rw [hne, csSup_empty]
    simpa using hnn

/-- The theorem: limsup R_n / n³ < 1/8. -/
theorem limsup_Rmax_lt :
    Filter.limsup (fun n : ℕ => (Rmax n : ℝ) / (n : ℝ) ^ 3) atTop < 1/8 := by
  obtain ⟨δ0, hδ0, N, H⟩ := Rmax_bound
  have hev : ∀ᶠ n in atTop, (Rmax n : ℝ) / (n : ℝ) ^ 3 ≤ 1/8 - δ0 := by
    filter_upwards [eventually_ge_atTop (max N 1)] with n hn
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (le_max_right _ _).trans hn
    rw [div_le_iff₀ (by positivity)]
    exact H n ((le_max_left _ _).trans hn)
  have hco : Filter.IsCoboundedUnder (· ≤ ·) atTop (fun n : ℕ => (Rmax n : ℝ) / (n : ℝ) ^ 3) :=
    Filter.isCoboundedUnder_le_of_eventually_le atTop (x := (0 : ℝ))
      (Eventually.of_forall (fun n => by positivity))
  have := Filter.limsup_le_of_le hco hev
  linarith

end Cerny
