import SpherePack.SPXFAux21

/-!
# Proposition 5.3: counting lines in the graph pieces of a split copy
-/

open Finset Module Submodule Real
noncomputable section
namespace SpherePack
namespace SPXFAux

open SPAux

open SPReg

variable {p k l u nt s : ℕ} [hp : Fact p.Prime] [NeZero u] {η : ℝ}

lemma tlog_le (m N : ℕ) (hmN : m ≤ N) (hN : 0 < N) (K : ℝ) (hK1 : 1 ≤ K) (hKN : Real.log N ≤ K) :
    ((m : ℝ) / N) * Real.log (1 / ((m : ℝ) / N)) ≤ K * min ((m : ℝ) / N) (1 - (m : ℝ) / N) := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  rcases Nat.eq_zero_or_pos m with hm | hm
  · subst hm; simp
  rcases eq_or_lt_of_le hmN with hmN' | hmN'
  · subst hmN'; simp [div_self hN'.ne']
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have ht0 : 0 < (m : ℝ) / N := div_pos hm' hN'
  have ht1 : (m : ℝ) / N < 1 := by rw [div_lt_one hN']; exact_mod_cast hmN'
  have hlog1 : Real.log (1 / ((m : ℝ) / N)) ≤ K := by
    rw [one_div_div]
    refine le_trans (Real.log_le_log (div_pos hN' hm') ?_) hKN
    rw [div_le_iff₀ hm']; nlinarith [show (1 : ℝ) ≤ m by exact_mod_cast hm]
  have hlog2 : ((m : ℝ) / N) * Real.log (1 / ((m : ℝ) / N)) ≤ 1 - (m : ℝ) / N := by
    have := Real.log_le_sub_one_of_pos (one_div_pos.mpr ht0)
    have h' : ((m : ℝ) / N) * (1 / ((m : ℝ) / N) - 1) = 1 - (m : ℝ) / N := by field_simp
    calc ((m : ℝ) / N) * Real.log (1 / ((m : ℝ) / N)) ≤ ((m : ℝ) / N) * (1 / ((m : ℝ) / N) - 1) :=
          mul_le_mul_of_nonneg_left this ht0.le
      _ = 1 - (m : ℝ) / N := h'
  rw [mul_min_of_nonneg _ _ (by linarith)]
  refine le_min ?_ ?_
  · calc ((m : ℝ) / N) * Real.log (1 / ((m : ℝ) / N)) ≤ ((m : ℝ) / N) * K :=
          mul_le_mul_of_nonneg_left hlog1 ht0.le
      _ = K * ((m : ℝ) / N) := by ring
  · nlinarith

lemma card_split (hcpu : hcp p k l nt s ≤ u) :
    (univ.filter (fun κ : Fin u => (κ : ℕ) < hcp p k l nt s)).card = hcp p k l nt s := by
  rw [← Finset.card_range (hcp p k l nt s)]
  refine Finset.card_bij (fun κ _ => (κ : ℕ)) (fun κ hκ => by simpa using hκ)
    (fun a _ b _ hab => Fin.ext hab) (fun n hn => ?_)
  rw [mem_range] at hn
  exact ⟨⟨n, by omega⟩, by simpa using hn, rfl⟩

lemma JL_graph_ne (h : GoodL p k l u nt s) {κ : Fin u} (hκ : (κ : ℕ) < hcp p k l nt s)
    {c c' : Fin (p ^ (k - s))} (hcc : c ≠ c') (a : Line p (vdim p k s (some (some c))))
    (b : Line p (vdim p k s (some (some c')))) :
    JL p k s h.hsk (some (some c)) a ≠ JL p k s h.hsk (some (some c')) b := by
  intro hab
  have h1 := lab_JL h (κ := κ) (pc := some (some c)) (by simp [valid, hκ]) a
  have h2 := lab_JL h (κ := κ) (pc := some (some c')) (by simp [valid, hκ]) b
  rw [hab] at h1
  rw [h1] at h2
  exact hcc (by simpa using h2)

open Classical in
/-- lines of the graph pieces inside (resp. outside) `𝓛` are counted at most once -/
lemma sum_card_graph (h : GoodL p k l u nt s) {κ : Fin u} (hκ : (κ : ℕ) < hcp p k l nt s)
    (𝓛 : Finset (Line p k)) :
    ∑ c : Fin (p ^ (k - s)), ((univ.filter (fun ℓ' : Line p (vdim p k s (some (some c))) =>
      JL p k s h.hsk (some (some c)) ℓ' ∈ 𝓛)).card : ℝ) ≤ 𝓛.card := by
  have : ∑ c : Fin (p ^ (k - s)), (univ.filter (fun ℓ' : Line p (vdim p k s (some (some c))) =>
      JL p k s h.hsk (some (some c)) ℓ' ∈ 𝓛)).card ≤ 𝓛.card := by
    rw [← Finset.card_sigma]
    refine Finset.card_le_card_of_injOn (fun q => JL p k s h.hsk (some (some q.1)) q.2) ?_ ?_
    · intro q hq
      simp only [mem_sigma, mem_filter, mem_univ, true_and, mem_coe] at hq
      exact hq
    · rintro ⟨c, a⟩ _ ⟨c', b⟩ _ hab
      by_cases hcc : c = c'
      · subst hcc
        simp only at hab
        rw [JL_injective h.hsk _ hab]
      · exact absurd hab (JL_graph_ne h hκ hcc a b)
  exact_mod_cast this

open Classical in
lemma sum_card_graph_compl (h : GoodL p k l u nt s) {κ : Fin u} (hκ : (κ : ℕ) < hcp p k l nt s)
    (𝓛 : Finset (Line p k)) :
    ∑ c : Fin (p ^ (k - s)), ((univ.filter (fun ℓ' : Line p (vdim p k s (some (some c))) =>
      JL p k s h.hsk (some (some c)) ℓ' ∉ 𝓛)).card : ℝ) ≤ (Fintype.card (Line p k) : ℝ) - 𝓛.card := by
  have : ∑ c : Fin (p ^ (k - s)), (univ.filter (fun ℓ' : Line p (vdim p k s (some (some c))) =>
      JL p k s h.hsk (some (some c)) ℓ' ∉ 𝓛)).card ≤ 𝓛ᶜ.card := by
    rw [← Finset.card_sigma]
    refine Finset.card_le_card_of_injOn (fun q => JL p k s h.hsk (some (some q.1)) q.2) ?_ ?_
    · intro q hq
      simp only [mem_sigma, mem_filter, mem_univ, true_and, mem_coe] at hq
      simpa using hq
    · rintro ⟨c, a⟩ _ ⟨c', b⟩ _ hab
      by_cases hcc : c = c'
      · subst hcc
        simp only at hab
        rw [JL_injective h.hsk _ hab]
      · exact absurd hab (JL_graph_ne h hκ hcc a b)
  rw [card_compl] at this
  have h2 : 𝓛.card ≤ Fintype.card (Line p k) := card_le_univ _
  calc _ ≤ ((Fintype.card (Line p k) - 𝓛.card : ℕ) : ℝ) := by exact_mod_cast this
    _ = _ := by rw [Nat.cast_sub h2]

end SPXFAux
end SpherePack
