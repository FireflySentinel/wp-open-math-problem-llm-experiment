import SpherePack.PrimesX6Aux1
import SpherePack.PrimesX6Aux2

/-!
# The layer recursion of §2.2 of the proof with explicit constants: unfolding and the lower bound
`F_l ≥ K ∏_{i=2}^{l} 2i/(2i-1)`.
-/

open Finset Real
noncomputable section
namespace SpherePack
namespace X
namespace PrimesX6Aux
namespace PXc
variable (Pm : PX)

lemma F_one : Pm.F 1 = Pm.K := rfl
lemma delta_one : Pm.delta 1 = 1 / 8 := rfl

lemma F_succ (l : ℕ) (hl : 2 ≤ l) :
    Pm.F l = Pm.F (l - 1) + (if l ≤ Pm.bstar then Pm.aF l (Pm.F (l - 1))
      else Pm.aB l (Pm.F (l - 1)) (Pm.delta (l - 1))) := by
  obtain ⟨m, rfl⟩ : ∃ m, l = m + 2 := ⟨l - 2, by omega⟩
  simp only [show m + 2 - 1 = m + 1 by omega]
  unfold PX.F PX.delta
  conv_lhs => rw [PX.layer]
  split_ifs <;> rfl

lemma delta_succ (l : ℕ) (hl : 2 ≤ l) :
    Pm.delta l = if l ≤ Pm.bstar then 1 / 8 else Pm.deltaB l (Pm.F (l - 1)) := by
  obtain ⟨m, rfl⟩ : ∃ m, l = m + 2 := ⟨l - 2, by omega⟩
  simp only [show m + 2 - 1 = m + 1 by omega]
  unfold PX.F PX.delta
  conv_lhs => rw [PX.layer]
  split_ifs <;> rfl

lemma sB_ge (l : ℕ) (Fp : ℝ) (hL : 0 < Pm.L) :
    (Fp / ((l : ℝ) - 1) + 10 / Pm.L) / 2 ≤ (Pm.sB l Fp : ℝ) := Nat.le_ceil _

lemma deltaB_pos (l : ℕ) (Fp : ℝ) (hL : 0 < Pm.L) : 0 < Pm.deltaB l Fp := by
  unfold PX.deltaB
  have := sB_ge Pm l Fp hL
  have h10 : 0 < 10 / Pm.L := by positivity
  have : 0 < 2 * (Pm.sB l Fp : ℝ) - Fp / ((l : ℝ) - 1) := by linarith
  have := lt_min (show (0 : ℝ) < 1 by norm_num) this
  positivity

lemma deltaB_le (l : ℕ) (Fp : ℝ) : Pm.deltaB l Fp ≤ 1 / 16 := by
  unfold PX.deltaB
  have := min_le_left (1 : ℝ) (2 * Pm.sB l Fp - Fp / ((l : ℝ) - 1))
  linarith

lemma delta_pos_le (hL : 0 < Pm.L) (l : ℕ) (hl : 1 ≤ l) : 0 < Pm.delta l ∧ Pm.delta l ≤ 1 / 8 := by
  rcases eq_or_lt_of_le hl with h | h
  · subst h; rw [delta_one]; norm_num
  rw [delta_succ Pm l h]
  split_ifs
  · norm_num
  · exact ⟨deltaB_pos Pm _ _ hL, (deltaB_le Pm _ _).trans (by norm_num)⟩

/-- numerical facts used for the layer recursion -/
structure Hyp (Pm : PX) : Prop where
  hL : 10 ≤ Pm.L
  hw0 : 0 < Pm.w
  hw1 : Pm.w ≤ 1
  hLj : ∀ j, Pm.L ≤ Pm.Lj j ∧ Pm.Lj j ≤ Pm.L + Pm.w
  hn : 1 ≤ Pm.c.n
  hbn : Pm.bstar ≤ Pm.c.n
  hK : 1 ≤ Pm.K
  hE : 0 ≤ Pm.E
  heps0 : 0 < Pm.eps
  heps1 : Pm.eps ≤ 1 / 16
  hlam0 : 0 ≤ Pm.lam
  hlam1 : Pm.lam ≤ 3 / 10

variable {Pm}

lemma Hyp.hLpos (h : Hyp Pm) : 0 < Pm.L := by linarith [h.hL]

lemma Hyp.Lj_pos (h : Hyp Pm) (j : Fin Pm.c.n) : 0 < Pm.Lj j := by
  linarith [(h.hLj j).1, h.hLpos]

lemma Hyp.nonempty (h : Hyp Pm) : Nonempty (Fin Pm.c.n) := ⟨⟨0, by have := h.hn; omega⟩⟩

lemma Hyp.betaF_pos (h : Hyp Pm) (l : ℕ) (hl : 2 ≤ l) : 0 < Pm.betaF l := by
  unfold PX.betaF
  have hn : (0 : ℝ) < Pm.c.n := by exact_mod_cast (show 0 < Pm.c.n by have := h.hn; omega)
  have hl1 : (0 : ℝ) < (l : ℝ) - 1 := by
    have : (2 : ℝ) ≤ l := by exact_mod_cast hl
    linarith
  have hL := h.hLpos
  split_ifs <;> positivity

lemma Hyp.betaF_le (h : Hyp Pm) (l : ℕ) (hl : 2 ≤ l) (hln : l ≤ Pm.c.n) : Pm.betaF l ≤ 1 := by
  unfold PX.betaF
  have hn : (1 : ℝ) ≤ Pm.c.n := by exact_mod_cast h.hn
  have hl1 : (0 : ℝ) ≤ (l : ℝ) - 1 := by
    have : (2 : ℝ) ≤ l := by exact_mod_cast hl
    linarith
  have hln' : (l : ℝ) - 1 ≤ Pm.c.n := by
    have : (l : ℝ) ≤ Pm.c.n := by exact_mod_cast hln
    linarith
  have hL4 : Pm.L ^ (-(4 : ℝ)) ≤ 1 := by
    apply Real.rpow_le_one_of_one_le_of_nonpos (by linarith [h.hL]) (by norm_num)
  have hL4' : 0 ≤ Pm.L ^ (-(4 : ℝ)) := by have := h.hLpos; positivity
  have hfrac : ((l : ℝ) - 1) / Pm.c.n ≤ 1 := by rw [div_le_one (by linarith)]; exact hln'
  have hfrac0 : 0 ≤ ((l : ℝ) - 1) / Pm.c.n := by positivity
  have hex : Real.exp (-2 * Pm.E) / Pm.c.n ≤ 1 := by
    rw [div_le_one (by linarith)]
    have : Real.exp (-2 * Pm.E) ≤ 1 := by
      rw [Real.exp_le_one_iff]; linarith [h.hE]
    linarith
  have hex0 : 0 ≤ Real.exp (-2 * Pm.E) / Pm.c.n := by positivity
  split_ifs
  · calc Pm.L ^ (-(4 : ℝ)) * ((l : ℝ) - 1) / Pm.c.n * (Real.exp (-2 * Pm.E) / Pm.c.n)
        = Pm.L ^ (-(4 : ℝ)) * (((l : ℝ) - 1) / Pm.c.n) * (Real.exp (-2 * Pm.E) / Pm.c.n) := by ring
      _ ≤ 1 * 1 * 1 := by gcongr
      _ = 1 := by norm_num
  · calc Pm.L ^ (-(4 : ℝ)) * ((l : ℝ) - 1) / Pm.c.n * 1
        = Pm.L ^ (-(4 : ℝ)) * (((l : ℝ) - 1) / Pm.c.n) := by ring
      _ ≤ 1 * 1 := by gcongr
      _ = 1 := by norm_num

lemma Hyp.BF_nonneg (h : Hyp Pm) (l : ℕ) (hl : 2 ≤ l) (hln : l ≤ Pm.c.n) : 0 ≤ Pm.BF l := by
  unfold PX.BF
  apply div_nonneg _ h.hLpos.le
  apply Real.log_nonneg
  have hb := h.betaF_pos l hl
  have hb1 := h.betaF_le l hl hln
  rw [le_div_iff₀ hb]
  linarith [h.hK]

/-- `a_l ≥ F_{l-1}/(2l-1)` on the front segment -/
lemma Hyp.aF_ge (h : Hyp Pm) (l : ℕ) (hl : 2 ≤ l) (hln : l ≤ Pm.c.n) (Fp : ℝ) (hFp : 0 ≤ Fp) :
    Fp / (2 * l - 1) ≤ Pm.aF l Fp := by
  unfold PX.aF
  have hB := h.BF_nonneg l hl hln
  haveI := h.nonempty
  have hl' : (2 : ℝ) ≤ l := by exact_mod_cast hl
  have h2l : (0 : ℝ) < 2 * l - 1 := by linarith
  obtain ⟨j₀⟩ := h.nonempty
  have hbdd : BddAbove (Set.range fun j : Fin Pm.c.n => (Pm.sF l Fp j : ℝ) * Pm.Lj j / Pm.L) :=
    (Set.finite_range _).bddAbove
  have h1 : (Pm.sF l Fp j₀ : ℝ) * Pm.Lj j₀ / Pm.L ≤
      ⨆ j : Fin Pm.c.n, (Pm.sF l Fp j : ℝ) * Pm.Lj j / Pm.L := le_ciSup hbdd j₀
  have hy : Pm.yF l Fp ≤ (Pm.sF l Fp j₀ : ℝ) * Pm.Lj j₀ / Pm.L := by
    have := Nat.le_ceil (Pm.yF l Fp * Pm.L / Pm.Lj j₀)
    unfold PX.sF
    rw [le_div_iff₀ h.hLpos]
    have hLj := h.Lj_pos j₀
    calc Pm.yF l Fp * Pm.L = Pm.yF l Fp * Pm.L / Pm.Lj j₀ * Pm.Lj j₀ := by field_simp
      _ ≤ _ := by gcongr
  have hyF : Fp / (2 * l - 1) ≤ Pm.yF l Fp := by
    unfold PX.yF
    apply div_le_div_of_nonneg_right _ h2l.le
    linarith
  linarith

lemma Hyp.betaB_pos (h : Hyp Pm) (l : ℕ) (hl : 2 ≤ l) (δp : ℝ) (hδ : 0 < δp) :
    0 < Pm.betaB l δp := by
  unfold PX.betaB
  have hn : (0 : ℝ) < Pm.c.n := by exact_mod_cast (show 0 < Pm.c.n by have := h.hn; omega)
  have hl1 : (0 : ℝ) < (l : ℝ) - 1 := by
    have : (2 : ℝ) ≤ l := by exact_mod_cast hl
    linarith
  have := h.heps0
  positivity

lemma Hyp.betaB_le (h : Hyp Pm) (l : ℕ) (hl : 2 ≤ l) (hln : l ≤ Pm.c.n + 1) (δp : ℝ)
    (hδ : 0 < δp) (hδ1 : δp ≤ 1 / 8) : Pm.betaB l δp ≤ 1 / 128 := by
  unfold PX.betaB
  have hn : (0 : ℝ) < Pm.c.n := by exact_mod_cast (show 0 < Pm.c.n by have := h.hn; omega)
  have hl1 : (0 : ℝ) ≤ (l : ℝ) - 1 := by
    have : (2 : ℝ) ≤ l := by exact_mod_cast hl
    linarith
  have hln' : (l : ℝ) - 1 ≤ Pm.c.n := by
    have : (l : ℝ) ≤ Pm.c.n + 1 := by exact_mod_cast hln
    linarith
  rw [div_le_iff₀ hn]
  have := h.heps0; have := h.heps1
  calc Pm.eps * ((l : ℝ) - 1) * δp ≤ (1 / 16) * Pm.c.n * (1 / 8) := by gcongr
    _ = 1 / 128 * Pm.c.n := by ring

/-- `a_l ≥ F_{l-1}/(2l-1)` on the back segment -/
lemma Hyp.aB_ge (h : Hyp Pm) (l : ℕ) (hl : 2 ≤ l) (hln : l ≤ Pm.c.n + 1) (Fp δp : ℝ)
    (hFp : 0 ≤ Fp) (hδ : 0 < δp) (hδ1 : δp ≤ 1 / 8) :
    Fp / (2 * l - 1) ≤ Pm.aB l Fp δp := by
  unfold PX.aB
  have hl' : (2 : ℝ) ≤ l := by exact_mod_cast hl
  have hs := sB_ge Pm l Fp h.hLpos
  have hLp : 1 ≤ Pm.Lp / Pm.L := by
    unfold PX.Lp; rw [le_div_iff₀ h.hLpos]; linarith [h.hw0]
  have hlog : 0 ≤ Real.log (4 / Pm.betaB l δp) / Pm.L := by
    apply div_nonneg _ h.hLpos.le
    apply Real.log_nonneg
    have := h.betaB_le l hl hln δp hδ hδ1
    have := h.betaB_pos l hl δp hδ
    rw [le_div_iff₀ this]; linarith
  have hsB0 : (0 : ℝ) ≤ Pm.sB l Fp := Nat.cast_nonneg _
  have h1 : (Pm.sB l Fp : ℝ) ≤ Pm.sB l Fp * Pm.Lp / Pm.L := by
    rw [mul_div_assoc]; nlinarith
  have h2 : Fp / (2 * l - 1) ≤ (Fp / ((l : ℝ) - 1) + 10 / Pm.L) / 2 := by
    have h10 : 0 ≤ 10 / Pm.L := by have := h.hLpos; positivity
    have : Fp / (2 * l - 1) ≤ Fp / (2 * ((l : ℝ) - 1)) := by
      apply div_le_div_of_nonneg_left hFp (by linarith) (by linarith)
    have e : Fp / (2 * ((l : ℝ) - 1)) = Fp / ((l : ℝ) - 1) / 2 := by
      rw [div_div, mul_comm]
    linarith
  linarith [h.hlam0]

/-- the lower recursion -/
theorem Hyp.F_rec_lower (h : Hyp Pm) :
    ∀ l, 1 ≤ l → l ≤ Pm.c.n → 0 ≤ Pm.F l ∧
      (2 ≤ l → (2 * l / (2 * l - 1)) * Pm.F (l - 1) ≤ Pm.F l) := by
  intro l hl hln
  induction l with
  | zero => omega
  | succ m ih =>
    rcases Nat.eq_zero_or_pos m with hm | hm
    · subst hm; simp only [zero_add, F_one]
      exact ⟨by linarith [h.hK], fun h => by omega⟩
    obtain ⟨ihF, -⟩ := ih hm (by omega)
    have hl2 : 2 ≤ m + 1 := by omega
    have hrec : (2 * ((m + 1 : ℕ) : ℝ) / (2 * ((m + 1 : ℕ) : ℝ) - 1)) * Pm.F m ≤ Pm.F (m + 1) := by
      rw [F_succ Pm (m + 1) hl2]
      simp only [Nat.add_sub_cancel]
      have hl' : (2 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast hl2
      have h2l : (0 : ℝ) < 2 * ((m + 1 : ℕ) : ℝ) - 1 := by linarith
      have key : Pm.F m / (2 * ((m + 1 : ℕ) : ℝ) - 1) ≤
          (if m + 1 ≤ Pm.bstar then Pm.aF (m + 1) (Pm.F m)
            else Pm.aB (m + 1) (Pm.F m) (Pm.delta m)) := by
        split_ifs
        · exact h.aF_ge (m + 1) hl2 hln _ ihF
        · obtain ⟨hδ0, hδ1⟩ := delta_pos_le Pm h.hLpos m hm
          exact h.aB_ge (m + 1) hl2 (by omega) _ _ ihF hδ0 hδ1
      have e : (2 * ((m + 1 : ℕ) : ℝ) / (2 * ((m + 1 : ℕ) : ℝ) - 1)) * Pm.F m =
          Pm.F m + Pm.F m / (2 * ((m + 1 : ℕ) : ℝ) - 1) := by
        field_simp; ring
      linarith
    refine ⟨?_, fun _ => by simpa using hrec⟩
    have : 0 ≤ (2 * ((m + 1 : ℕ) : ℝ) / (2 * ((m + 1 : ℕ) : ℝ) - 1)) * Pm.F m := by
      have hl' : (2 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast hl2
      apply mul_nonneg _ ihF
      apply div_nonneg <;> linarith
    linarith

/-- `F_l ≥ K Qw(l)/2 ≥ K √(π l)/2` -/
theorem Hyp.F_lower (h : Hyp Pm) (l : ℕ) (hl : 1 ≤ l) (hln : l ≤ Pm.c.n) :
    Pm.K * Qw l / 2 ≤ Pm.F l := by
  have := front_lower Pm.F Pm.c.n (fun l h2 hN => (h.F_rec_lower l (by omega) hN).2 h2) l hl hln
  rw [F_one, Qw_one] at this
  have hQ := Qw_pos l
  rw [div_le_div_iff₀ (by norm_num) hQ] at this
  rw [div_le_iff₀ (by norm_num)]
  linarith

lemma Hyp.F_nonneg (h : Hyp Pm) (l : ℕ) (hl : 1 ≤ l) (hln : l ≤ Pm.c.n) : 0 ≤ Pm.F l :=
  (h.F_rec_lower l hl hln).1

end PXc
end PrimesX6Aux
end X
end SpherePack
