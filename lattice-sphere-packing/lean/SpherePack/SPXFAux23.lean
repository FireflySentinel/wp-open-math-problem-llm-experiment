import SpherePack.SPXFAux22

/-!
# Proposition 5.3: the deviation of the line fractions of the graph pieces
-/

open Finset Module Submodule Real
noncomputable section
namespace SpherePack
namespace SPXFAux

open SPAux

open SPReg

variable {p k l u nt s : ℕ} [hp : Fact p.Prime] [NeZero u] {η : ℝ}

/-- the line fraction of a piece -/
def tfr (h : GoodL p k l u nt s) (𝓛 : Finset (Line p k)) (σ : Fin u × PL p k s) : ℝ :=
  (secLs h 𝓛 σ).card / Fintype.card (Line p (vdim p k s σ.2))

lemma ratio_le (h2s : 2 ≤ s) (hsk : s ≤ k) :
    (Fintype.card (Line p k) : ℝ) / Fintype.card (Line p s) ≤ 2 * (p : ℝ) ^ (k - s) := by
  have hk := card_line_real (p := p) k
  have hs := card_line_real (p := p) s
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.out.two_le
  have hNs := card_line_pos (p := p) s (by omega)
  have hpm : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  rw [div_le_iff₀ hNs]
  have hps : (p : ℝ) ^ k = (p : ℝ) ^ (k - s) * (p : ℝ) ^ s := by rw [← pow_add]; congr 1; omega
  have hps2 : (4 : ℝ) ≤ (p : ℝ) ^ s := by
    calc (4 : ℝ) = 2 ^ 2 := by norm_num
      _ ≤ (p : ℝ) ^ 2 := by gcongr
      _ ≤ (p : ℝ) ^ s := pow_le_pow_right₀ hp1.le h2s
  have hP : (1 : ℝ) ≤ (p : ℝ) ^ (k - s) := one_le_pow₀ hp1.le
  -- multiply by p - 1
  have key : (Fintype.card (Line p k) : ℝ) * ((p : ℝ) - 1) ≤
      2 * (p : ℝ) ^ (k - s) * (Fintype.card (Line p s) : ℝ) * ((p : ℝ) - 1) := by
    rw [hk, mul_assoc, hs, hps]
    nlinarith
  exact le_of_mul_le_mul_right key hpm

open Classical in
lemma graph_dev (h : GoodL p k l u nt s) (hl : l ≠ 1) {κ : Fin u} (hκ : (κ : ℕ) < hcp p k l nt s)
    (𝓛 : Finset (Line p k)) :
    ∑ c : Fin (p ^ (k - s)), |tfr h 𝓛 (κ, some (some c)) - (𝓛.card : ℝ) / Fintype.card (Line p k)| ≤
      3 * (p : ℝ) ^ (k - s) * min ((𝓛.card : ℝ) / Fintype.card (Line p k))
        (1 - (𝓛.card : ℝ) / Fintype.card (Line p k)) := by
  obtain ⟨hu, hk2, ⟨hl1, _⟩ | ⟨_, hs2, h2s, _, _⟩⟩ := id h
  · exact absurd hl1 hl
  have hsk : s ≤ k := by omega
  set N : ℝ := (Fintype.card (Line p k) : ℝ) with hN
  set Ns : ℝ := (Fintype.card (Line p s) : ℝ) with hNs
  set t : ℝ := (𝓛.card : ℝ) / N with ht
  have hNpos : 0 < N := card_line_pos (p := p) k (by omega)
  have hNspos : 0 < Ns := card_line_pos (p := p) s (by omega)
  have hmN : (𝓛.card : ℝ) ≤ N := by rw [hN]; exact_mod_cast card_le_univ 𝓛
  have ht0 : 0 ≤ t := div_nonneg (Nat.cast_nonneg _) hNpos.le
  have ht1 : t ≤ 1 := by rw [ht, div_le_one hNpos]; exact hmN
  set P : ℝ := (p : ℝ) ^ (k - s) with hP
  have hcardP : (Fintype.card (Fin (p ^ (k - s))) : ℝ) = P := by simp [hP]
  have hratio : N / Ns ≤ 2 * P := ratio_le hs2 hsk
  set a : Fin (p ^ (k - s)) → ℝ := fun c => (secLs h 𝓛 (κ, some (some c))).card with ha
  have htc : ∀ c, tfr h 𝓛 (κ, some (some c)) = a c / Ns := fun c => rfl
  have hsum_a : ∑ c, a c ≤ 𝓛.card := sum_card_graph h hκ 𝓛
  have hsum_b : ∑ c, (Ns - a c) ≤ N - 𝓛.card := by
    have := sum_card_graph_compl h hκ 𝓛
    refine le_trans (le_of_eq (Finset.sum_congr rfl (fun c _ => ?_))) this
    simp only [ha, secLs]
    have := Finset.card_filter_add_card_filter_not
      (s := (univ : Finset (Line p (vdim p k s (some (some c))))))
      (p := fun ℓ' => JL p k s h.hsk (some (some c)) ℓ' ∈ 𝓛)
    rw [card_univ] at this
    have h' : ((Fintype.card (Line p (vdim p k s (some (some c))))) : ℝ) = Ns := rfl
    rw [← h']
    have := congrArg (fun n : ℕ => (n : ℝ)) this
    push_cast at this
    linarith
  have ha0 : ∀ c, 0 ≤ a c := fun c => Nat.cast_nonneg _
  have haN : ∀ c, a c ≤ Ns := fun c => by
    calc a c ≤ (Fintype.card (Line p (vdim p k s (some (some c)))) : ℝ) := by
          simp only [ha]; exact_mod_cast card_le_univ _
      _ = Ns := rfl
  have hb1 : ∑ c, |a c / Ns - t| ≤ t * (N / Ns + P) := by
    calc ∑ c, |a c / Ns - t| ≤ ∑ c, (a c / Ns + t) := Finset.sum_le_sum (fun c _ => by
          rw [abs_le]; constructor <;> nlinarith [div_nonneg (ha0 c) hNspos.le])
      _ = (∑ c, a c) / Ns + P * t := by
          rw [Finset.sum_add_distrib, ← Finset.sum_div, Finset.sum_const, card_univ, nsmul_eq_mul,
            hcardP]
      _ ≤ 𝓛.card / Ns + P * t := by gcongr
      _ = t * (N / Ns + P) := by rw [ht]; field_simp
  have hb2 : ∑ c, |a c / Ns - t| ≤ (1 - t) * (N / Ns + P) := by
    calc ∑ c, |a c / Ns - t| ≤ ∑ c, ((Ns - a c) / Ns + (1 - t)) := Finset.sum_le_sum (fun c _ => by
          have h1 : a c / Ns ≤ 1 := by rw [div_le_one hNspos]; exact haN c
          rw [abs_le]
          have : (Ns - a c) / Ns = 1 - a c / Ns := by field_simp
          rw [this]; constructor <;> linarith)
      _ = (∑ c, (Ns - a c)) / Ns + P * (1 - t) := by
          rw [Finset.sum_add_distrib, ← Finset.sum_div, Finset.sum_const, card_univ, nsmul_eq_mul,
            hcardP]
      _ ≤ (N - 𝓛.card) / Ns + P * (1 - t) := by gcongr
      _ = (1 - t) * (N / Ns + P) := by rw [ht]; field_simp
  simp only [htc]
  have hmin : ∑ c, |a c / Ns - t| ≤ (N / Ns + P) * min t (1 - t) := by
    rw [mul_min_of_nonneg _ _ (by positivity)]
    exact le_min (by linarith) (by linarith)
  calc ∑ c, |a c / Ns - t| ≤ (N / Ns + P) * min t (1 - t) := hmin
    _ ≤ (3 * P) * min t (1 - t) := by
        apply mul_le_mul_of_nonneg_right (by linarith) (le_min ht0 (by linarith))
    _ = 3 * P * min t (1 - t) := by ring

end SPXFAux
end SpherePack
