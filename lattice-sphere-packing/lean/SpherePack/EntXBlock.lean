import SpherePack.EntXAux

/-!
# The block inequality: (7.3) for one configuration from `BlkHyp`
-/

open Finset Real

set_option linter.unusedSectionVars false

noncomputable section
namespace SpherePack.X.EntXAux

open SpherePack.EntAux

variable {c : Config}

lemma Rfib_at (m : Finset (Fin c.n) → ℝ) (z : ℕ → Fin c.n → ℝ) (δ β : ℕ → ℝ) (L Cerr : ℝ)
    (j : Fin c.n) (I : Finset (Fin c.n)) (S : Finset c.Comp) (x : c.Comp) :
    Rfib c m z δ β L Cerr j I (univ.filter (fun ℓ => Function.update x j (some ℓ) ∈ S))
        (decide (x ∈ S)) =
      m (I.erase j) * Aj c j * negMulLog (St.tj (LnC c) S j x) +
      m I * L * (z I.card j * St.ind S x * (1 - St.tj (LnC c) S j x) +
        δ I.card * (1 - St.ind S x) * St.tj (LnC c) S j x) +
      (if I.card = 1 then
          1 / 8 * m (I.erase j) * L * (St.tj (LnC c) S j x * (1 - St.tj (LnC c) S j x))
        else -Cerr * β I.card * m (I.erase j) * Aj c j * L *
          min (St.tj (LnC c) S j x) (1 - St.tj (LnC c) S j x)) := by
  simp only [Rfib, St.tj, St.ind, St.NL, negMulLog, one_div, Real.log_inv, decide_eq_true_eq]
  split_ifs <;> ring

/-- `θ_I` of a section -/
abbrev th (S : Finset c.Comp) (I : Finset (Fin c.n)) : ℝ := St.θ (LnC c) S I

/-- `E|f_I - g|` -/
abbrev Dl (S : Finset c.Comp) (I : Finset (Fin c.n)) : ℝ := St.Dl (LnC c) S I

lemma EI_min_le (S : Finset c.Comp) (J : Finset (Fin c.n)) (j : Fin c.n) (hj : j ∉ J) :
    St.EI (LnC c) (insert j J) (fun x => min (St.tj (LnC c) S j x) (1 - St.tj (LnC c) S j x)) ≤
      Dl S J + 2 * th S ∅ * (1 - th S ∅) := by
  have hT : St.EI (LnC c) (insert j J) (St.tj (LnC c) S j) = th S J := by
    rw [St.EI_insert (LnC c) J j _ (fun x v => St.tj_update (LnC c) S j x v),
      St.EI_tj (LnC c) J j hj S]
  have h1 : St.EI (LnC c) (insert j J) (fun x => min (St.tj (LnC c) S j x) (1 - St.tj (LnC c) S j x))
      ≤ th S J := by
    rw [← hT]; exact St.EI_mono (LnC c) _ (fun x _ => min_le_left _ _)
  have h2 : St.EI (LnC c) (insert j J) (fun x => min (St.tj (LnC c) S j x) (1 - St.tj (LnC c) S j x))
      ≤ 1 - th S J := by
    have := St.EI_mono (LnC c) (insert j J) (F := fun x => min (St.tj (LnC c) S j x)
      (1 - St.tj (LnC c) S j x)) (G := fun x => 1 - St.tj (LnC c) S j x) (fun x _ => min_le_right _ _)
    rw [St.EI_sub, St.EI_const, hT] at this
    exact this
  have h3 := min_le_aux (th S ∅) (th S J) (St.θ_nonneg (LnC c) S ∅) (St.θ_le_one (LnC c) S ∅)
  have : St.EI (LnC c) (insert j J) (fun x => min (St.tj (LnC c) S j x) (1 - St.tj (LnC c) S j x))
      ≤ min (th S J) (1 - th S J) := le_min h1 h2
  have h4 : |th S J - th S ∅| ≤ Dl S J := St.abs_θ_sub_le_Dl (LnC c) S J
  linarith

variable {m : Finset (Fin c.n) → ℝ} {z : ℕ → Fin c.n → ℝ} {δ β : ℕ → ℝ}
  {L Q Cerr ρ₂ ρ Amin : ℝ}

section
variable (hB : BlkHyp c m z δ β L Q Cerr ρ₂ ρ Amin)
include hB

lemma wI_pos (I : Finset (Fin c.n)) : 0 < wI c m I := mul_pos (hB.m_pos I) (prodA_pos c I)

/-- the four parts of the lower bound on the fibre `(j, I)` -/
def P4 (m : Finset (Fin c.n) → ℝ) (β : ℕ → ℝ) (L Cerr : ℝ) (S : Finset c.Comp)
    (I : Finset (Fin c.n)) (j : Fin c.n) : ℝ :=
  if I.card = 1 then (∏ i ∈ univ \ I, Aj c i) * (1 / 8 * m (I.erase j) * L) *
      St.EI (LnC c) I (fun x => St.tj (LnC c) S j x * (1 - St.tj (LnC c) S j x))
  else -(Cerr * β I.card * L * wI c m (I.erase j) *
      (Dl S (I.erase j) + 2 * th S ∅ * (1 - th S ∅)))

lemma fibre_lower (S : Finset c.Comp) (I : Finset (Fin c.n)) (j : Fin c.n) (hj : j ∈ I) :
    wI c m (I.erase j) * St.EI (LnC c) I (fun x => negMulLog (St.tj (LnC c) S j x)) +
      (wI c m I * L * (z I.card j * St.dP (LnC c) S I + δ I.card * St.dM (LnC c) S I) -
        wI c m I * L * ((z I.card j + δ I.card) * Dl S (I.erase j))) +
      P4 m β L Cerr S I j ≤
    (∏ i ∈ univ \ I, Aj c i) * St.EI (LnC c) I (fun x =>
      Rfib c m z δ β L Cerr j I (univ.filter (fun ℓ => Function.update x j (some ℓ) ∈ S))
        (decide (x ∈ S))) := by
  have hJ : j ∉ I.erase j := Finset.notMem_erase j I
  have hIJ : insert j (I.erase j) = I := insert_erase hj
  have hpA := (prodA_pos c I).le
  simp only [Rfib_at]
  rw [St.EI_add, St.EI_add, St.EI_mul_left, St.EI_mul_left, mul_add (∏ i ∈ univ \ I, Aj c i),
    mul_add (∏ i ∈ univ \ I, Aj c i)]
  have hw := wI_erase c m I j hj
  -- first part
  have e1 : (∏ i ∈ univ \ I, Aj c i) * (m (I.erase j) * Aj c j *
      St.EI (LnC c) I (fun x => negMulLog (St.tj (LnC c) S j x))) =
      wI c m (I.erase j) * St.EI (LnC c) I (fun x => negMulLog (St.tj (LnC c) S j x)) := by
    rw [← hw]; ring
  -- second part
  have hI1 : 1 ≤ I.card := Finset.card_pos.2 ⟨j, hj⟩
  have hIn : I.card ≤ c.n := by have := Finset.card_le_univ I; rwa [Fintype.card_fin] at this
  have hbr := St.bracket_bound (LnC c) S (I.erase j) j hJ (z I.card j) (δ I.card)
    (hB.z_nonneg _ hI1 hIn _) (hB.δ_nonneg _ hIn)
  rw [hIJ] at hbr
  have e2 : (∏ i ∈ univ \ I, Aj c i) * (m I * L * St.EI (LnC c) I (fun x =>
      z I.card j * St.ind S x * (1 - St.tj (LnC c) S j x) +
        δ I.card * (1 - St.ind S x) * St.tj (LnC c) S j x)) =
      wI c m I * L * St.EI (LnC c) I (fun x =>
        z I.card j * St.ind S x * (1 - St.tj (LnC c) S j x) +
          δ I.card * (1 - St.ind S x) * St.tj (LnC c) S j x) := by
    unfold wI; ring
  have hwL : 0 ≤ wI c m I * L := mul_nonneg (wI_pos hB I).le hB.L_pos.le
  have h2 := mul_le_mul_of_nonneg_left hbr.1 hwL
  -- third part
  have h3 : P4 m β L Cerr S I j ≤ (∏ i ∈ univ \ I, Aj c i) * St.EI (LnC c) I (fun x =>
      if I.card = 1 then
          1 / 8 * m (I.erase j) * L * (St.tj (LnC c) S j x * (1 - St.tj (LnC c) S j x))
        else -Cerr * β I.card * m (I.erase j) * Aj c j * L *
          min (St.tj (LnC c) S j x) (1 - St.tj (LnC c) S j x)) := by
    unfold P4
    by_cases h1 : I.card = 1
    · simp only [h1, ↓reduceIte]
      rw [St.EI_mul_left]; ring_nf; rfl
    · simp only [h1, ↓reduceIte]
      have e : (fun x => -Cerr * β I.card * m (I.erase j) * Aj c j * L *
          min (St.tj (LnC c) S j x) (1 - St.tj (LnC c) S j x)) =
          fun x => (-Cerr * β I.card * m (I.erase j) * Aj c j * L) *
            min (St.tj (LnC c) S j x) (1 - St.tj (LnC c) S j x) := rfl
      rw [e, St.EI_mul_left]
      have hm := EI_min_le S (I.erase j) j hJ
      rw [hIJ] at hm
      have hc : 0 ≤ Cerr * β I.card * L * wI c m (I.erase j) :=
        mul_nonneg (mul_nonneg (mul_nonneg hB.Cerr_nonneg (hB.β_nonneg _ (by omega) hIn)) hB.L_pos.le)
          (wI_pos hB _).le
      have e3 : (∏ i ∈ univ \ I, Aj c i) * ((-Cerr * β I.card * m (I.erase j) * Aj c j * L) *
          St.EI (LnC c) I (fun x => min (St.tj (LnC c) S j x) (1 - St.tj (LnC c) S j x))) =
          -(Cerr * β I.card * L * wI c m (I.erase j)) *
            St.EI (LnC c) I (fun x => min (St.tj (LnC c) S j x) (1 - St.tj (LnC c) S j x)) := by
        rw [← hw]; ring
      rw [e3]
      have := mul_le_mul_of_nonneg_left hm hc
      linarith
  rw [e1, e2]
  linarith [h2, h3]

end

end SpherePack.X.EntXAux
