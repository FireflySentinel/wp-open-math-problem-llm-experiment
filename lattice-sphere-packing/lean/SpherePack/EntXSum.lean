import SpherePack.EntXBlock

/-!
# Summing the fibre bounds over the states; the block inequality
-/

open Finset Real

set_option linter.unusedSectionVars false

noncomputable section
namespace SpherePack.X.EntXAux

open SpherePack.EntAux

variable {c : Config} {m : Finset (Fin c.n) → ℝ} {z : ℕ → Fin c.n → ℝ} {δ β : ℕ → ℝ}
  {L Q Cerr ρ₂ ρ Amin : ℝ}

/-- `Φ_I = δ_{|I|} |I| L w_I E|f_I - g|` -/
def Phi (m : Finset (Fin c.n) → ℝ) (δ : ℕ → ℝ) (L : ℝ) (S : Finset c.Comp) (I : Finset (Fin c.n)) : ℝ :=
  δ I.card * I.card * L * wI c m I * Dl S I

lemma Dl_empty (S : Finset c.Comp) : Dl S (∅ : Finset (Fin c.n)) = 0 := St.Dl_empty (LnC c) S

lemma sum_P1 (m : Finset (Fin c.n) → ℝ) (S : Finset c.Comp) :
    ∑ I ∈ (univ : Finset (Fin c.n)).powerset, ∑ j ∈ I,
      wI c m (I.erase j) * St.EI (LnC c) I (fun x => negMulLog (St.tj (LnC c) S j x)) =
    ∑ J ∈ (univ : Finset (Fin c.n)).powerset,
      wI c m J * ∑ j ∈ univ \ J, St.EI (LnC c) J (fun x => negMulLog (St.tj (LnC c) S j x)) := by
  refine (St.reindex (fun I j => wI c m (I.erase j) *
    St.EI (LnC c) I (fun x => negMulLog (St.tj (LnC c) S j x)))).trans ?_
  refine Finset.sum_congr rfl (fun J _ => ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun j hj => ?_)
  have hjJ : j ∉ J := (Finset.mem_sdiff.1 hj).2
  rw [Finset.erase_insert hjJ, St.EI_insert (LnC c) J j _ (fun x v => by simp only [St.tj_update])]

section
variable (hB : BlkHyp c m z δ β L Q Cerr ρ₂ ρ Amin)
include hB

lemma wI_single (j : Fin c.n) : wI c m {j} * Aj c j = wI c m ∅ := by
  unfold wI
  have h := prodA_insert c ∅ j (Finset.notMem_empty j)
  rw [hB.m_single j, show insert j (∅ : Finset (Fin c.n)) = {j} from rfl] at *
  rw [h]; ring

lemma wI_insert_le (J : Finset (Fin c.n)) (hJ : J ≠ ∅) (j : Fin c.n) (hj : j ∉ J) :
    wI c m (insert j J) ≤ (if J.card = 1 then ρ₂ else ρ) * wI c m J := by
  have hpA := (prodA_pos c (insert j J)).le
  have e : wI c m J = m J * Aj c j * ∏ i ∈ univ \ insert j J, Aj c i := by
    unfold wI; rw [prodA_insert c J j hj]; ring
  rw [e]; unfold wI
  split_ifs with h1
  · obtain ⟨i, rfl⟩ := Finset.card_eq_one.1 h1
    have hij : i ≠ j := fun h => hj (by simp [h])
    have := hB.rat2 i j hij
    nlinarith
  · have h2 : 2 ≤ J.card := by
      have : J.card ≠ 0 := fun h => hJ (Finset.card_eq_zero.1 h)
      omega
    have := hB.rat J h2 j hj
    nlinarith

lemma sum_card1 :
    ∑ J ∈ (univ : Finset (Fin c.n)).powerset, (if J.card = 1 then wI c m J else 0) ≤
      c.n * wI c m ∅ / Amin := by
  rw [← Finset.sum_filter, ← Finset.powersetCard_eq_filter, Finset.powersetCard_one,
    Finset.sum_map]
  have h : ∀ j : Fin c.n, wI c m {j} ≤ wI c m ∅ / Amin := by
    intro j
    have h1 := wI_single hB j
    have hA := hB.A_ge j
    have hw := (wI_pos hB {j}).le
    rw [le_div_iff₀ hB.Amin_pos]
    nlinarith
  calc ∑ j ∈ (univ : Finset (Fin c.n)), wI c m ({j} : Finset (Fin c.n))
      ≤ ∑ _j ∈ (univ : Finset (Fin c.n)), wI c m ∅ / Amin := Finset.sum_le_sum (fun j _ => h j)
    _ = c.n * wI c m ∅ / Amin := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

lemma sum_card2 :
    ∑ J ∈ (univ : Finset (Fin c.n)).powerset, (if 2 ≤ J.card then (J.card : ℝ) * wI c m J else 0) ≤
      3 * c.n ^ 2 * ρ₂ * wI c m ∅ / Amin := by
  set Sg := ∑ J ∈ (univ : Finset (Fin c.n)).powerset,
    (if 2 ≤ J.card then (J.card : ℝ) * wI c m J else 0) with hSg
  -- Sg = ∑_I ∑_{j ∈ I} [2 ≤ |I|] w_I, reindexed
  have e1 : Sg = ∑ I ∈ (univ : Finset (Fin c.n)).powerset, ∑ j ∈ I,
      (if 2 ≤ I.card then wI c m I else 0) := by
    rw [hSg]; refine Finset.sum_congr rfl (fun I _ => ?_)
    rw [Finset.sum_const, nsmul_eq_mul]
    split_ifs <;> simp
  rw [St.reindex] at e1
  have hb : ∀ J ∈ (univ : Finset (Fin c.n)).powerset,
      ∑ j ∈ univ \ J, (if 2 ≤ (insert j J).card then wI c m (insert j J) else 0) ≤
        (if J.card = 1 then c.n * ρ₂ * wI c m J else 0) +
          (if 2 ≤ J.card then (1 / 8) * ((J.card : ℝ) * wI c m J) else 0) := by
    intro J _
    by_cases hJ : J = ∅
    · subst hJ
      have : ∀ j ∈ univ \ (∅ : Finset (Fin c.n)),
          (if 2 ≤ (insert j (∅ : Finset (Fin c.n))).card then wI c m (insert j ∅) else 0) = 0 :=
        fun j _ => by simp
      rw [Finset.sum_eq_zero this]; simp
    · have hcard : ∀ j ∈ univ \ J, (insert j J).card = J.card + 1 := fun j hj =>
        Finset.card_insert_of_notMem (Finset.mem_sdiff.1 hj).2
      have hle : ∀ j ∈ univ \ J, (if 2 ≤ (insert j J).card then wI c m (insert j J) else 0) ≤
          (if J.card = 1 then ρ₂ else ρ) * wI c m J := by
        intro j hj
        have h1 : 2 ≤ (insert j J).card := by
          rw [hcard j hj]; have : J.card ≠ 0 := fun h => hJ (Finset.card_eq_zero.1 h); omega
        simp only [h1, ↓reduceIte]
        exact wI_insert_le hB J hJ j (Finset.mem_sdiff.1 hj).2
      have hs := Finset.sum_le_sum hle
      rw [Finset.sum_const] at hs
      have hc : ((univ \ J).card : ℝ) ≤ c.n := by
        have := Finset.card_le_univ (univ \ J); rw [Fintype.card_fin] at this; exact_mod_cast this
      have hr : 0 ≤ (if J.card = 1 then ρ₂ else ρ) * wI c m J := by
        split_ifs
        · exact mul_nonneg hB.ρ₂_nonneg (wI_pos hB J).le
        · exact mul_nonneg hB.ρ_nonneg (wI_pos hB J).le
      rw [nsmul_eq_mul] at hs
      have hs2 := hs.trans (mul_le_mul_of_nonneg_right hc hr)
      have hw := (wI_pos hB J).le
      split_ifs at hs2 ⊢ with h1 h2 h2
      · omega
      · linarith
      · have hn := hB.nρ
        have : (c.n : ℝ) * (ρ * wI c m J) ≤ (1 / 4) * wI c m J := by nlinarith
        have h3 : (2 : ℝ) ≤ J.card := by exact_mod_cast h2
        nlinarith
      · have : J.card ≠ 0 := fun h => hJ (Finset.card_eq_zero.1 h); omega
  have h2 := Finset.sum_le_sum hb
  rw [Finset.sum_add_distrib] at h2
  have h3 : ∑ J ∈ (univ : Finset (Fin c.n)).powerset, (if J.card = 1 then c.n * ρ₂ * wI c m J else 0)
      = c.n * ρ₂ * ∑ J ∈ (univ : Finset (Fin c.n)).powerset, (if J.card = 1 then wI c m J else 0) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun J _ => ?_); split_ifs <;> ring
  have h4 : ∑ J ∈ (univ : Finset (Fin c.n)).powerset,
      (if 2 ≤ J.card then (1 / 8) * ((J.card : ℝ) * wI c m J) else 0) = (1 / 8) * Sg := by
    rw [hSg, Finset.mul_sum]; refine Finset.sum_congr rfl (fun J _ => ?_); split_ifs <;> ring
  rw [h3, h4, ← e1] at h2
  have h5 := sum_card1 hB
  have hnr : 0 ≤ (c.n : ℝ) * ρ₂ := mul_nonneg (Nat.cast_nonneg _) hB.ρ₂_nonneg
  have h6 := mul_le_mul_of_nonneg_left h5 hnr
  have hw0 := (wI_pos hB ∅).le
  have hA := hB.Amin_pos
  have h7 : (c.n : ℝ) * ρ₂ * (c.n * wI c m ∅ / Amin) = c.n ^ 2 * ρ₂ * wI c m ∅ / Amin := by ring
  have h8 : 0 ≤ c.n ^ 2 * ρ₂ * wI c m ∅ / Amin :=
    div_nonneg (mul_nonneg (mul_nonneg (by positivity) hB.ρ₂_nonneg) hw0) hA.le
  clear_value Sg
  have h10 : 3 * (c.n : ℝ) ^ 2 * ρ₂ * wI c m ∅ / Amin = 3 * (c.n ^ 2 * ρ₂ * wI c m ∅ / Amin) := by
    ring
  rw [h10]
  generalize hX : (c.n : ℝ) ^ 2 * ρ₂ * wI c m ∅ / Amin = X at h7 h8 ⊢
  generalize hY : (∑ J ∈ (univ : Finset (Fin c.n)).powerset, if J.card = 1 then wI c m J else 0) = Y
    at h2 h6
  linarith

lemma sum_W :
    ∑ J ∈ (univ : Finset (Fin c.n)).powerset, wI c m J ≤ 2 * wI c m ∅ := by
  have e : ∀ J ∈ (univ : Finset (Fin c.n)).powerset, wI c m J =
      (if J = ∅ then wI c m J else 0) + (if J.card = 1 then wI c m J else 0) +
        (if 2 ≤ J.card then wI c m J else 0) := by
    intro J _
    by_cases h0 : J = ∅
    · subst h0; simp
    · have : J.card ≠ 0 := fun h => h0 (Finset.card_eq_zero.1 h)
      by_cases h1 : J.card = 1
      · simp [h0, h1]
      · have h2 : 2 ≤ J.card := by omega
        simp [h0, h1, h2]
  rw [Finset.sum_congr rfl e, Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_ite_eq' _ _ (fun J => wI c m J)]
  simp only [Finset.mem_powerset, Finset.empty_subset, ↓reduceIte]
  have h1 := sum_card1 hB
  have h2 := sum_card2 hB
  have h3 : ∑ J ∈ (univ : Finset (Fin c.n)).powerset, (if 2 ≤ J.card then wI c m J else 0) ≤
      ∑ J ∈ (univ : Finset (Fin c.n)).powerset,
        (if 2 ≤ J.card then (J.card : ℝ) * wI c m J else 0) := by
    refine Finset.sum_le_sum (fun J _ => ?_)
    split_ifs with h
    · have : (1 : ℝ) ≤ J.card := by exact_mod_cast (by omega : 1 ≤ J.card)
      nlinarith [(wI_pos hB J).le]
    · exact le_rfl
  have hw0 := (wI_pos hB ∅).le
  have hA := hB.Amin_pos
  have e1 : c.n * wI c m ∅ / Amin = (c.n / Amin) * wI c m ∅ := by ring
  have e2 : 3 * c.n ^ 2 * ρ₂ * wI c m ∅ / Amin = (3 * c.n ^ 2 * ρ₂ / Amin) * wI c m ∅ := by ring
  have hW1 := mul_le_mul_of_nonneg_right hB.W1 hw0
  have hW2 := mul_le_mul_of_nonneg_right hB.W2 hw0
  linarith

end

end SpherePack.X.EntXAux
