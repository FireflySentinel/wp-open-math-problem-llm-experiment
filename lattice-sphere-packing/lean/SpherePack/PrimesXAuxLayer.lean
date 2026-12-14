import SpherePack.ParamsX

/-!
# The layer recursion of §2.2 of the proof with explicit constants: unfolding and elementary bounds
-/

open Finset Real
noncomputable section
namespace SpherePack
namespace X
namespace PrimesXAux

/-! ### `P_l = ∏_{i=1}^l 2i/(2i-1)` -/

def Pw (l : ℕ) : ℝ := ∏ i ∈ Icc 1 l, (2 * (i : ℝ)) / (2 * i - 1)

lemma Pw_zero : Pw 0 = 1 := by simp [Pw]

lemma Pw_succ (l : ℕ) : Pw (l + 1) = Pw l * ((2 * ((l : ℝ) + 1)) / (2 * ((l : ℝ) + 1) - 1)) := by
  unfold Pw
  rw [prod_Icc_succ_top (by omega)]
  push_cast
  ring

lemma Pw_one : Pw 1 = 2 := by
  unfold Pw; rw [Icc_self, prod_singleton]; norm_num

lemma Pw_pos (l : ℕ) : 0 < Pw l := by
  unfold Pw
  apply prod_pos
  intro i hi
  have : (1 : ℝ) ≤ i := by exact_mod_cast (mem_Icc.1 hi).1
  apply div_pos <;> linarith

lemma Pw_sq_ge (l : ℕ) (hl : 1 ≤ l) : (4 / 3) * (2 * (l : ℝ) + 1) ≤ Pw l ^ 2 := by
  induction l with
  | zero => omega
  | succ m ih =>
    rcases Nat.eq_zero_or_pos m with h | h
    · subst h; rw [Pw_one]; norm_num
    · have ih' := ih h
      rw [Pw_succ, mul_pow]
      have hm : (1 : ℝ) ≤ m := by exact_mod_cast h
      have hq : 0 < 2 * ((m : ℝ) + 1) - 1 := by linarith
      rw [div_pow]
      have key : (4 / 3) * (2 * ((m : ℝ) + 1) + 1) * (2 * ((m : ℝ) + 1) - 1) ^ 2 ≤
          (4 / 3) * (2 * (m : ℝ) + 1) * (2 * ((m : ℝ) + 1)) ^ 2 := by nlinarith
      rw [show ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 by push_cast; ring]
      rw [mul_div_assoc', le_div_iff₀ (by positivity)]
      calc (4 / 3) * (2 * ((m : ℝ) + 1) + 1) * (2 * ((m : ℝ) + 1) - 1) ^ 2
          ≤ (4 / 3) * (2 * (m : ℝ) + 1) * (2 * ((m : ℝ) + 1)) ^ 2 := key
        _ ≤ Pw m ^ 2 * (2 * ((m : ℝ) + 1)) ^ 2 := by gcongr

lemma Pw_sq_le (l : ℕ) (hl : 1 ≤ l) : Pw l ^ 2 ≤ 4 * l := by
  induction l with
  | zero => omega
  | succ m ih =>
    rcases Nat.eq_zero_or_pos m with h | h
    · subst h; rw [Pw_one]; norm_num
    · have ih' := ih h
      rw [Pw_succ, mul_pow, div_pow]
      have hm : (1 : ℝ) ≤ m := by exact_mod_cast h
      have hq : 0 < 2 * ((m : ℝ) + 1) - 1 := by linarith
      rw [show ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 by push_cast; ring]
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]
      calc Pw m ^ 2 * (2 * ((m : ℝ) + 1)) ^ 2 ≤ 4 * m * (2 * ((m : ℝ) + 1)) ^ 2 := by gcongr
        _ ≤ 4 * ((m : ℝ) + 1) * (2 * ((m : ℝ) + 1) - 1) ^ 2 := by nlinarith

lemma Pw_ge_sqrt (l : ℕ) (hl : 1 ≤ l) : √((l : ℝ) + 1) ≤ Pw l := by
  rw [Real.sqrt_le_left (Pw_pos l).le]
  have := Pw_sq_ge l hl
  have : (0 : ℝ) ≤ l := by positivity
  nlinarith

lemma Pw_le_sqrt (l : ℕ) (hl : 1 ≤ l) : Pw l ≤ 2 * √(l : ℝ) := by
  have h := Pw_sq_le l hl
  have h2 : (2 * √(l : ℝ)) ^ 2 = 4 * l := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
  exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) (h.trans h2.ge)

/-! ### unfolding the layers -/

section Unfold
variable (Pm : PX)

lemma F_one : Pm.F 1 = Pm.K := rfl
lemma delta_one : Pm.delta 1 = 1 / 8 := rfl

lemma layer_front (l : ℕ) (h2 : 2 ≤ l) (hb : l ≤ Pm.bstar) :
    Pm.F l = Pm.F (l - 1) + Pm.aF l (Pm.F (l - 1)) ∧ Pm.delta l = 1 / 8 := by
  obtain ⟨m, rfl⟩ : ∃ m, l = m + 2 := ⟨l - 2, by omega⟩
  have e : m + 2 - 1 = m + 1 := by omega
  rw [e]
  unfold PX.F PX.delta
  rw [PX.layer]
  simp only [if_pos hb]
  exact ⟨trivial, trivial⟩

lemma layer_back (l : ℕ) (h2 : 2 ≤ l) (hb : Pm.bstar < l) :
    Pm.F l = Pm.F (l - 1) + Pm.aB l (Pm.F (l - 1)) (Pm.delta (l - 1)) ∧
      Pm.delta l = Pm.deltaB l (Pm.F (l - 1)) := by
  obtain ⟨m, rfl⟩ : ∃ m, l = m + 2 := ⟨l - 2, by omega⟩
  have e : m + 2 - 1 = m + 1 := by omega
  rw [e]
  unfold PX.F PX.delta
  rw [PX.layer]
  simp only [if_neg (not_le.2 hb)]
  exact ⟨trivial, trivial⟩

lemma beta_front (l : ℕ) (hb : l ≤ Pm.bstar) : Pm.beta l = Pm.betaF l := by
  unfold PX.beta; rw [if_pos hb]

lemma beta_back (l : ℕ) (hb : Pm.bstar < l) : Pm.beta l = Pm.betaB l (Pm.delta (l - 1)) := by
  unfold PX.beta; rw [if_neg (not_le.2 hb)]

lemma s_front (l : ℕ) (hb : l ≤ Pm.bstar) (j : Fin Pm.c.n) :
    Pm.s l j = Pm.sF l (Pm.F (l - 1)) j := by
  unfold PX.s; rw [if_pos hb]

lemma s_back (l : ℕ) (hb : Pm.bstar < l) (j : Fin Pm.c.n) : Pm.s l j = Pm.sB l (Pm.F (l - 1)) := by
  unfold PX.s; rw [if_neg (not_le.2 hb)]

lemma z_one (j : Fin Pm.c.n) : Pm.z 1 j = Pm.c.k j * Pm.Lj j / Pm.L + 1 / 4 := by
  unfold PX.z; rw [if_pos rfl]

lemma z_front (l : ℕ) (h2 : 2 ≤ l) (hb : l ≤ Pm.bstar) (j : Fin Pm.c.n) :
    Pm.z l j = 2 * Pm.yF l (Pm.F (l - 1)) - 1 / 8 := by
  unfold PX.z; rw [if_neg (by omega), if_pos hb]

lemma z_back (l : ℕ) (h2 : 2 ≤ l) (hb : Pm.bstar < l) (j : Fin Pm.c.n) :
    Pm.z l j = 2 * Pm.sB l (Pm.F (l - 1)) - Pm.delta l := by
  unfold PX.z; rw [if_neg (by omega), if_neg (not_le.2 hb)]

/-! ### elementary bounds on `s`, `a`, `δ` -/

lemma sF_ge (l : ℕ) (Fp : ℝ) (j : Fin Pm.c.n) :
    Pm.yF l Fp * Pm.L / Pm.Lj j ≤ Pm.sF l Fp j := Nat.le_ceil _

lemma sF_le (l : ℕ) (Fp : ℝ) (j : Fin Pm.c.n) (hy : 0 ≤ Pm.yF l Fp * Pm.L / Pm.Lj j) :
    (Pm.sF l Fp j : ℝ) ≤ Pm.yF l Fp * Pm.L / Pm.Lj j + 1 := (Nat.ceil_lt_add_one hy).le

lemma aF_ge (l : ℕ) (Fp : ℝ) (j : Fin Pm.c.n) :
    Pm.BF l + Pm.sF l Fp j * Pm.Lj j / Pm.L ≤ Pm.aF l Fp := by
  unfold PX.aF
  have hb : BddAbove (Set.range fun j : Fin Pm.c.n => (Pm.sF l Fp j : ℝ) * Pm.Lj j / Pm.L) :=
    (Set.finite_range _).bddAbove
  linarith [le_ciSup hb j]

lemma sB_ge (l : ℕ) (Fp : ℝ) : (Fp / ((l : ℝ) - 1) + 10 / Pm.L) / 2 ≤ Pm.sB l Fp := Nat.le_ceil _

lemma sB_le (l : ℕ) (Fp : ℝ) (h : 0 ≤ (Fp / ((l : ℝ) - 1) + 10 / Pm.L) / 2) :
    (Pm.sB l Fp : ℝ) ≤ (Fp / ((l : ℝ) - 1) + 10 / Pm.L) / 2 + 1 := (Nat.ceil_lt_add_one h).le

lemma deltaB_bounds (l : ℕ) (Fp : ℝ) (hL : 10 ≤ Pm.L) :
    10 / (16 * Pm.L) ≤ Pm.deltaB l Fp ∧ Pm.deltaB l Fp ≤ 1 / 16 := by
  have hL0 : 0 < Pm.L := by linarith
  have h1 := sB_ge Pm l Fp
  have h2 : 10 / Pm.L ≤ 2 * Pm.sB l Fp - Fp / ((l : ℝ) - 1) := by linarith
  have h3 : 10 / Pm.L ≤ 1 := by rw [div_le_one hL0]; exact hL
  unfold PX.deltaB
  constructor
  · rw [show 10 / (16 * Pm.L) = (10 / Pm.L) / 16 by field_simp]
    apply div_le_div_of_nonneg_right _ (by norm_num)
    exact le_min h3 h2
  · apply div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)

end Unfold

/-! ### the regime and the layer estimates -/

section Est
variable (Pm : PX)

/-- the numerical regime in which the layer estimates hold (all consequences of `d` large) -/
structure Reg : Prop where
  n1 : 1 ≤ Pm.c.n
  L4000 : 4000 ≤ Pm.L
  w0 : 0 < Pm.w
  w1 : Pm.w ≤ 1
  Lj : ∀ j, Pm.L ≤ Pm.Lj j ∧ Pm.Lj j ≤ Pm.L + Pm.w
  eps0 : 0 < Pm.eps
  eps1 : Pm.eps ≤ 1 / 16
  Kbig : 10 ^ 6 ≤ Pm.K
  hK : 100 * (Pm.hstar : ℝ) ≤ Pm.K
  BF2 : 0 ≤ Pm.BF 2 ∧ Pm.BF 2 ≤ Pm.K / 100
  BF3 : ∀ l, 3 ≤ l → l ≤ Pm.c.n → 0 ≤ Pm.BF l ∧ Pm.BF l ≤ 3
  Bb : ∀ l, 2 ≤ l → l ≤ Pm.c.n → ∀ δ : ℝ, 10 / (16 * Pm.L) ≤ δ → δ ≤ 1 / 8 →
    0 ≤ Real.log (4 / Pm.betaB l δ) ∧ Real.log (4 / Pm.betaB l δ) / Pm.L ≤ 3
  lam0 : 0 ≤ Pm.lam
  lam1 : Pm.lam ≤ 1 / 2
  nK : 11 * (Pm.c.n : ℝ) ≤ Pm.K ^ 2

variable {Pm}

lemma Reg.L0 (h : Reg Pm) : 0 < Pm.L := by linarith [h.L4000]
lemma Reg.K0 (h : Reg Pm) : 0 < Pm.K := by linarith [h.Kbig]

lemma Reg.hstar40 (h : Reg Pm) : 40 ≤ Pm.hstar := by
  unfold PX.hstar
  apply Nat.le_floor
  have := h.L4000
  push_cast
  linarith

lemma Reg.bstar_ge (h : Reg Pm) : Pm.K ^ 2 / (Pm.hstar : ℝ) ^ 2 ≤ Pm.bstar := Nat.le_ceil _

lemma Reg.bstar_le (h : Reg Pm) : (Pm.bstar : ℝ) ≤ Pm.K ^ 2 / (Pm.hstar : ℝ) ^ 2 + 1 :=
  (Nat.ceil_lt_add_one (by positivity)).le

lemma Reg.hs0 (h : Reg Pm) : (40 : ℝ) ≤ Pm.hstar := by exact_mod_cast h.hstar40

lemma Reg.Kh2 (h : Reg Pm) : (10 ^ 4 : ℝ) ≤ Pm.K ^ 2 / (Pm.hstar : ℝ) ^ 2 := by
  have h1 := h.hK
  have h2 := h.hs0
  rw [le_div_iff₀ (by positivity)]
  nlinarith

lemma Reg.bstar_big (h : Reg Pm) : (10 ^ 4 : ℝ) ≤ Pm.bstar := h.Kh2.trans h.bstar_ge

lemma Reg.LjL (h : Reg Pm) (j : Fin Pm.c.n) : Pm.Lj j / Pm.L ≤ 2 := by
  rw [div_le_iff₀ h.L0]
  have := (h.Lj j).2
  linarith [h.w1, h.L4000]

lemma Reg.Lj0 (h : Reg Pm) (j : Fin Pm.c.n) : 0 < Pm.Lj j := lt_of_lt_of_le h.L0 (h.Lj j).1

/-- the basic invariant: `F_l ≥ K`, `δ_l ∈ [10/(16L), 1/8]` -/
lemma Reg.inv (h : Reg Pm) : ∀ l, 1 ≤ l → l ≤ Pm.c.n →
    Pm.K ≤ Pm.F l ∧ 10 / (16 * Pm.L) ≤ Pm.delta l ∧ Pm.delta l ≤ 1 / 8 := by
  intro l hl
  induction l, hl using Nat.le_induction with
  | base =>
    intro _
    refine ⟨le_of_eq (F_one Pm).symm, ?_, le_of_eq (delta_one Pm)⟩
    rw [delta_one, div_le_iff₀ (by linarith [h.L4000])]
    linarith [h.L4000]
  | succ m hm ih =>
    intro hmn
    obtain ⟨ihF, ihδ1, ihδ2⟩ := ih (by omega)
    have hm1 : m + 1 - 1 = m := by omega
    by_cases hb : m + 1 ≤ Pm.bstar
    · obtain ⟨hF, hδ⟩ := layer_front Pm (m + 1) (by omega) hb
      rw [hm1] at hF
      have hBF : 0 ≤ Pm.BF (m + 1) := by
        rcases Nat.lt_or_ge (m + 1) 3 with h3 | h3
        · have : m + 1 = 2 := by omega
          rw [this]; exact h.BF2.1
        · exact (h.BF3 (m + 1) h3 hmn).1
      have ha := aF_ge Pm (m + 1) (Pm.F m) ⟨0, by have := h.n1; omega⟩
      have hs : 0 ≤ (Pm.sF (m + 1) (Pm.F m) ⟨0, by have := h.n1; omega⟩ : ℝ) *
          Pm.Lj ⟨0, by have := h.n1; omega⟩ / Pm.L := by
        have := h.Lj0 ⟨0, by have := h.n1; omega⟩
        have := h.L0
        positivity
      refine ⟨?_, ?_, ?_⟩
      · rw [hF]; linarith
      · rw [hδ, div_le_iff₀ (by linarith [h.L4000])]; linarith [h.L4000]
      · rw [hδ]
    · push Not at hb
      obtain ⟨hF, hδ⟩ := layer_back Pm (m + 1) (by omega) hb
      rw [hm1] at hF hδ
      have hBb := h.Bb (m + 1) (by omega) hmn (Pm.delta m) ihδ1 ihδ2
      have hsB : 0 ≤ (Pm.sB (m + 1) (Pm.F m) : ℝ) * Pm.Lp / Pm.L := by
        unfold PX.Lp
        have := h.w0
        have := h.L0
        positivity
      have hlog : 0 ≤ Real.log (4 / Pm.betaB (m + 1) (Pm.delta m)) / Pm.L :=
        div_nonneg hBb.1 h.L0.le
      have hdB := deltaB_bounds Pm (m + 1) (Pm.F m) (by linarith [h.L4000])
      refine ⟨?_, ?_, ?_⟩
      · rw [hF]; unfold PX.aB; linarith [h.lam0]
      · rw [hδ]; exact hdB.1
      · rw [hδ]; linarith [hdB.2]

lemma Reg.F_pos (h : Reg Pm) (l : ℕ) (hl : 1 ≤ l) (hln : l ≤ Pm.c.n) : 0 < Pm.F l :=
  lt_of_lt_of_le h.K0 (h.inv l hl hln).1

/-- `y_l ≥ F_{l-1}/(2l-1)` and `a_l ≥ B_l + s_{l,j} L_j / L` in the front segment -/
lemma Reg.front_a (h : Reg Pm) (l : ℕ) (h2 : 2 ≤ l) (hb : l ≤ Pm.bstar) (hln : l ≤ Pm.c.n) :
    0 ≤ Pm.BF l ∧ Pm.F (l - 1) / (2 * l - 1) ≤ Pm.yF l (Pm.F (l - 1)) ∧
      Pm.yF l (Pm.F (l - 1)) ≤ Pm.F l - Pm.F (l - 1) ∧
      ∀ j, Pm.BF l + Pm.sF l (Pm.F (l - 1)) j * Pm.Lj j / Pm.L ≤ Pm.F l - Pm.F (l - 1) := by
  obtain ⟨hF, -⟩ := layer_front Pm l h2 hb
  have hBF : 0 ≤ Pm.BF l := by
    rcases Nat.lt_or_ge l 3 with h3 | h3
    · have : l = 2 := by omega
      rw [this]; exact h.BF2.1
    · exact (h.BF3 l h3 hln).1
  have hl2 : (3 : ℝ) ≤ 2 * l - 1 := by
    have : (2 : ℝ) ≤ l := by exact_mod_cast h2
    linarith
  have hFp := h.F_pos (l - 1) (by omega) (by omega)
  have hy : Pm.F (l - 1) / (2 * l - 1) ≤ Pm.yF l (Pm.F (l - 1)) := by
    unfold PX.yF
    apply div_le_div_of_nonneg_right _ (by linarith)
    have : (0 : ℝ) ≤ l := by positivity
    linarith
  refine ⟨hBF, hy, ?_, ?_⟩
  · obtain j := (⟨0, by have := h.n1; omega⟩ : Fin Pm.c.n)
    have ha := aF_ge Pm l (Pm.F (l - 1)) j
    have hs := sF_ge Pm l (Pm.F (l - 1)) j
    have hLj := h.Lj0 j
    have e : Pm.yF l (Pm.F (l - 1)) * Pm.L / Pm.Lj j * Pm.Lj j / Pm.L = Pm.yF l (Pm.F (l - 1)) := by
      field_simp [h.L0.ne']
    have : Pm.yF l (Pm.F (l - 1)) ≤ (Pm.sF l (Pm.F (l - 1)) j : ℝ) * Pm.Lj j / Pm.L := by
      rw [← e]
      apply div_le_div_of_nonneg_right _ h.L0.le
      exact mul_le_mul_of_nonneg_right hs hLj.le
    rw [hF]; linarith
  · intro j
    rw [hF]
    have := aF_ge Pm l (Pm.F (l - 1)) j
    linarith

/-- the front segment lower bound `F_l ≥ K P_l / 2` -/
lemma Reg.front_lower (h : Reg Pm) : ∀ l, 1 ≤ l → l ≤ Pm.bstar → l ≤ Pm.c.n →
    Pm.K * Pw l / 2 ≤ Pm.F l := by
  intro l hl
  induction l, hl using Nat.le_induction with
  | base => intro _ _; rw [Pw_one, F_one]; linarith
  | succ m hm ih =>
    intro hb hmn
    have ih' := ih (by omega) (by omega)
    obtain ⟨-, hy, ha, -⟩ := h.front_a (m + 1) (by omega) hb hmn
    have hm1 : m + 1 - 1 = m := by omega
    rw [hm1] at hy ha
    have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have hq : 0 < 2 * ((m : ℝ) + 1) - 1 := by linarith
    push_cast at hy
    have key : Pm.F m * (2 * ((m : ℝ) + 1) / (2 * ((m : ℝ) + 1) - 1)) ≤ Pm.F (m + 1) := by
      have e : Pm.F m * (2 * ((m : ℝ) + 1) / (2 * ((m : ℝ) + 1) - 1)) =
          Pm.F m + Pm.F m / (2 * ((m : ℝ) + 1) - 1) := by field_simp; ring
      rw [e]; linarith
    rw [Pw_succ]
    have hK := h.K0
    calc Pm.K * (Pw m * (2 * ((m : ℝ) + 1) / (2 * ((m : ℝ) + 1) - 1))) / 2
        = Pm.K * Pw m / 2 * (2 * ((m : ℝ) + 1) / (2 * ((m : ℝ) + 1) - 1)) := by ring
      _ ≤ Pm.F m * (2 * ((m : ℝ) + 1) / (2 * ((m : ℝ) + 1) - 1)) := by
          apply mul_le_mul_of_nonneg_right ih' (by positivity)
      _ ≤ _ := key

lemma Reg.aF_le (h : Reg Pm) (l : ℕ) (Fp : ℝ) (hy : 0 ≤ Pm.yF l Fp) :
    Pm.aF l Fp ≤ Pm.BF l + Pm.yF l Fp + 2 := by
  unfold PX.aF
  haveI : Nonempty (Fin Pm.c.n) := ⟨⟨0, h.n1⟩⟩
  have : (⨆ j, (Pm.sF l Fp j : ℝ) * Pm.Lj j / Pm.L) ≤ Pm.yF l Fp + 2 := by
    apply ciSup_le
    intro j
    have hLj := h.Lj0 j
    have hL := h.L0
    have hs := sF_le Pm l Fp j (by positivity)
    have e : (Pm.yF l Fp * Pm.L / Pm.Lj j + 1) * Pm.Lj j / Pm.L =
        Pm.yF l Fp + Pm.Lj j / Pm.L := by field_simp
    calc (Pm.sF l Fp j : ℝ) * Pm.Lj j / Pm.L
        ≤ (Pm.yF l Fp * Pm.L / Pm.Lj j + 1) * Pm.Lj j / Pm.L := by
          apply div_le_div_of_nonneg_right _ hL.le
          exact mul_le_mul_of_nonneg_right hs hLj.le
      _ = Pm.yF l Fp + Pm.Lj j / Pm.L := e
      _ ≤ Pm.yF l Fp + 2 := by linarith [h.LjL j]
  linarith

/-- the coefficient `α` of the front upper bound -/
def alF (Pm : PX) : ℝ := Pm.K / 2 + Pm.BF 2 / 2 + 2

/-- the front segment upper bound `F_l ≤ α P_l + 14 l` -/
lemma Reg.front_upper (h : Reg Pm) : ∀ l, 2 ≤ l → l ≤ Pm.bstar → l ≤ Pm.c.n →
    Pm.F l ≤ alF Pm * Pw l + 14 * l := by
  intro l hl
  induction l, hl using Nat.le_induction with
  | base =>
    intro hb hn
    obtain ⟨hF, -⟩ := layer_front Pm 2 le_rfl hb
    have hy : Pm.yF 2 Pm.K = (Pm.K + Pm.BF 2 + 4) / 3 := by
      unfold PX.yF; push_cast; ring
    have hy0 : 0 ≤ Pm.yF 2 Pm.K := by rw [hy]; linarith [h.BF2.1, h.K0]
    have ha := h.aF_le 2 Pm.K hy0
    have hP2 : Pw 2 = 8 / 3 := by
      have h := Pw_succ 1
      rw [Pw_one] at h
      norm_num at h
      exact h
    rw [hF, show (2 : ℕ) - 1 = 1 from rfl, F_one, hP2]
    unfold alF
    rw [hy] at ha
    push_cast
    linarith
  | succ m hm ih =>
    intro hb hmn
    have ih' := ih (by omega) (by omega)
    obtain ⟨hF, -⟩ := layer_front Pm (m + 1) (by omega) hb
    have hm1 : m + 1 - 1 = m := by omega
    rw [hm1] at hF
    have hFm := h.F_pos m (by omega) (by omega)
    have hBF := h.BF3 (m + 1) (by omega) hmn
    have hmR : (2 : ℝ) ≤ m := by exact_mod_cast hm
    have hy : Pm.yF (m + 1) (Pm.F m) = (Pm.F m + Pm.BF (m + 1) + 2 + (m + 1)) / (2 * (m + 1) - 1) := by
      unfold PX.yF; push_cast; ring
    have hq : 0 < 2 * ((m : ℝ) + 1) - 1 := by linarith
    have hy0 : 0 ≤ Pm.yF (m + 1) (Pm.F m) := by rw [hy]; apply div_nonneg _ hq.le; linarith
    have ha := h.aF_le (m + 1) (Pm.F m) hy0
    rw [hF, Pw_succ]
    have hal : 0 ≤ alF Pm := by unfold alF; linarith [h.BF2.1, h.K0]
    have key : Pm.F m * (2 * ((m : ℝ) + 1) / (2 * ((m : ℝ) + 1) - 1)) ≤
        alF Pm * (Pw m * (2 * ((m : ℝ) + 1) / (2 * ((m : ℝ) + 1) - 1))) +
          14 * m * (2 * ((m : ℝ) + 1) / (2 * ((m : ℝ) + 1) - 1)) := by
      rw [← mul_assoc, ← add_mul]
      exact mul_le_mul_of_nonneg_right ih' (by positivity)
    have e1 : Pm.F m + (Pm.BF (m + 1) + (Pm.F m + Pm.BF (m + 1) + 2 + (m + 1)) /
        (2 * ((m : ℝ) + 1) - 1) + 2) =
        Pm.F m * (2 * ((m : ℝ) + 1) / (2 * ((m : ℝ) + 1) - 1)) +
          (Pm.BF (m + 1) * (2 * ((m : ℝ) + 1)) + 2 + ((m : ℝ) + 1)) / (2 * ((m : ℝ) + 1) - 1) + 2 := by
      field_simp; ring
    have e2 : 14 * (m : ℝ) * (2 * ((m : ℝ) + 1) / (2 * ((m : ℝ) + 1) - 1)) +
        (Pm.BF (m + 1) * (2 * ((m : ℝ) + 1)) + 2 + ((m : ℝ) + 1)) / (2 * ((m : ℝ) + 1) - 1) + 2 ≤
        14 * ((m : ℝ) + 1) := by
      have e3 : 14 * (m : ℝ) * (2 * ((m : ℝ) + 1) / (2 * ((m : ℝ) + 1) - 1)) +
          (Pm.BF (m + 1) * (2 * ((m : ℝ) + 1)) + 2 + ((m : ℝ) + 1)) / (2 * ((m : ℝ) + 1) - 1) + 2 =
          (14 * m * (2 * ((m : ℝ) + 1)) + Pm.BF (m + 1) * (2 * ((m : ℝ) + 1)) + 2 + ((m : ℝ) + 1) +
            2 * (2 * ((m : ℝ) + 1) - 1)) / (2 * ((m : ℝ) + 1) - 1) := by
        field_simp <;> ring
      rw [e3, div_le_iff₀ hq]
      have : Pm.BF (m + 1) * (2 * ((m : ℝ) + 1)) ≤ 3 * (2 * ((m : ℝ) + 1)) :=
        mul_le_mul_of_nonneg_right hBF.2 (by positivity)
      nlinarith
    rw [hy] at ha
    push_cast
    calc Pm.F m + Pm.aF (m + 1) (Pm.F m)
        ≤ Pm.F m + (Pm.BF (m + 1) + (Pm.F m + Pm.BF (m + 1) + 2 + (m + 1)) /
            (2 * ((m : ℝ) + 1) - 1) + 2) := by push_cast at ha; linarith
      _ = _ := e1
      _ ≤ alF Pm * (Pw m * (2 * ((m : ℝ) + 1) / (2 * ((m : ℝ) + 1) - 1))) +
          14 * m * (2 * ((m : ℝ) + 1) / (2 * ((m : ℝ) + 1) - 1)) +
          (Pm.BF (m + 1) * (2 * ((m : ℝ) + 1)) + 2 + ((m : ℝ) + 1)) / (2 * ((m : ℝ) + 1) - 1) + 2 := by
          linarith
      _ ≤ _ := by linarith

/-- front segment: `2 ≤ y_l ≤ 0.34 K` and `a_l ≤ 0.36 K` -/
lemma Reg.front_y (h : Reg Pm) (l : ℕ) (h2 : 2 ≤ l) (hb : l ≤ Pm.bstar) (hln : l ≤ Pm.c.n) :
    2 ≤ Pm.yF l (Pm.F (l - 1)) ∧ Pm.yF l (Pm.F (l - 1)) ≤ 0.34 * Pm.K ∧
      Pm.F l - Pm.F (l - 1) ≤ 0.36 * Pm.K := by
  obtain ⟨hBF, hylow, -, -⟩ := h.front_a l h2 hb hln
  obtain ⟨hF, -⟩ := layer_front Pm l h2 hb
  have hlR : (2 : ℝ) ≤ l := by exact_mod_cast h2
  have hq : 0 < 2 * (l : ℝ) - 1 := by linarith
  have hK := h.Kbig
  have hB2 := h.BF2
  -- upper bound on y
  have hyup : Pm.yF l (Pm.F (l - 1)) ≤ 0.34 * Pm.K := by
    rcases Nat.lt_or_ge l 3 with h3 | h3
    · have hl : l = 2 := by omega
      subst hl
      unfold PX.yF
      rw [show (2 : ℕ) - 1 = 1 from rfl, F_one]
      push_cast
      rw [div_le_iff₀ (by norm_num)]
      linarith
    · have hfu := h.front_upper (l - 1) (by omega) (by omega) (by omega)
      have hBl := (h.BF3 l h3 hln).2
      have hPw : Pw (l - 1) ≤ 0.58 * (2 * l - 1) := by
        have hsq := Pw_sq_le (l - 1) (by omega)
        have hl1 : ((l - 1 : ℕ) : ℝ) = l - 1 := by rw [Nat.cast_sub (by omega)]; push_cast; ring
        rw [hl1] at hsq
        have h3R : (3 : ℝ) ≤ l := by exact_mod_cast h3
        have : (Pw (l - 1)) ^ 2 ≤ (0.58 * (2 * (l : ℝ) - 1)) ^ 2 := by nlinarith
        exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) this
      have hl1 : ((l - 1 : ℕ) : ℝ) = l - 1 := by rw [Nat.cast_sub (by omega)]; push_cast; ring
      rw [hl1] at hfu
      have hal : alF Pm ≤ 0.506 * Pm.K + 2 := by unfold alF; linarith
      have hal0 : 0 ≤ alF Pm := by unfold alF; linarith
      unfold PX.yF
      rw [div_le_iff₀ hq]
      have : alF Pm * Pw (l - 1) ≤ (0.506 * Pm.K + 2) * (0.58 * (2 * l - 1)) := by
        apply mul_le_mul hal hPw (Pw_pos _).le (by linarith)
      nlinarith
  refine ⟨?_, hyup, ?_⟩
  · -- lower bound on y: y² ≥ K²/(3(2l-1)) ≥ h*²/6.0006
    have hfl := h.front_lower (l - 1) (by omega) (by omega) (by omega)
    have hsq := Pw_sq_ge (l - 1) (by omega)
    have hl1 : ((l - 1 : ℕ) : ℝ) = l - 1 := by rw [Nat.cast_sub (by omega)]; push_cast; ring
    rw [hl1] at hsq
    have hbs := h.bstar_le
    have hbl : (l : ℝ) ≤ Pm.bstar := by exact_mod_cast hb
    have hKh := h.Kh2
    have hs40 := h.hs0
    have hPw0 := Pw_pos (l - 1)
    have hK0 := h.K0
    -- y ≥ (K/2) Pw(l-1)/(2l-1)
    have hy1 : Pm.K * Pw (l - 1) / 2 / (2 * l - 1) ≤ Pm.yF l (Pm.F (l - 1)) :=
      le_trans (div_le_div_of_nonneg_right hfl hq.le) hylow
    -- (K Pw/2)^2 ≥ 4 (2l-1)^2
    have hbig : 2 * (2 * (l : ℝ) - 1) ≤ Pm.K * Pw (l - 1) / 2 := by
      have hA : (2 * (2 * (l : ℝ) - 1)) ^ 2 ≤ (Pm.K * Pw (l - 1) / 2) ^ 2 := by
        have e : (Pm.K * Pw (l - 1) / 2) ^ 2 = Pm.K ^ 2 * Pw (l - 1) ^ 2 / 4 := by ring
        rw [e]
        have h2l : 2 * (l : ℝ) - 1 ≤ 2 * (Pm.K ^ 2 / (Pm.hstar : ℝ) ^ 2 + 1) := by linarith
        have hdiv : Pm.K ^ 2 / (Pm.hstar : ℝ) ^ 2 ≤ Pm.K ^ 2 / 1600 := by
          apply div_le_div_of_nonneg_left (sq_nonneg _) (by norm_num)
          nlinarith
        have hK2 : (10 : ℝ) ^ 12 ≤ Pm.K ^ 2 := by nlinarith
        have h12 : 12 * (2 * (l : ℝ) - 1) ≤ Pm.K ^ 2 := by nlinarith
        have hP : Pm.K ^ 2 * (4 / 3 * (2 * ((l : ℝ) - 1) + 1)) ≤ Pm.K ^ 2 * Pw (l - 1) ^ 2 :=
          mul_le_mul_of_nonneg_left hsq (sq_nonneg Pm.K)
        have h3 : (2 * (2 * (l : ℝ) - 1)) ^ 2 * 3 ≤ Pm.K ^ 2 * (2 * (l : ℝ) - 1) := by
          have := mul_le_mul_of_nonneg_right h12 hq.le
          nlinarith
        nlinarith
      exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) hA
    have : 2 ≤ Pm.K * Pw (l - 1) / 2 / (2 * l - 1) := by
      rw [le_div_iff₀ hq]; linarith
    linarith
  · have hy0 : 0 ≤ Pm.yF l (Pm.F (l - 1)) := by
      have := h.F_pos (l - 1) (by omega) (by omega)
      unfold PX.yF; apply div_nonneg _ hq.le; positivity
    have ha := h.aF_le l (Pm.F (l - 1)) hy0
    rw [hF]
    rcases Nat.lt_or_ge l 3 with h3 | h3
    · have hl : l = 2 := by omega
      subst hl
      linarith [hB2.2]
    · have hBl := (h.BF3 l h3 hln).2
      linarith

/-- `f_{b_*} ≤ 1.02 h_* + 14` -/
def Mf (Pm : PX) : ℝ := 1.02 * Pm.hstar + 14

lemma Reg.front_f (h : Reg Pm) (hbn : Pm.bstar ≤ Pm.c.n) : Pm.F Pm.bstar ≤ Mf Pm * Pm.bstar := by
  have hb2 : 2 ≤ Pm.bstar := by
    have := h.bstar_big
    have : (2 : ℝ) ≤ Pm.bstar := by linarith
    exact_mod_cast this
  have hfu := h.front_upper Pm.bstar hb2 le_rfl hbn
  have hbR : (0 : ℝ) < Pm.bstar := by have := h.bstar_big; linarith
  have hsq := Pw_sq_le Pm.bstar (by omega)
  have hbg := h.bstar_ge
  have hs40 := h.hs0
  have hK0 := h.K0
  -- Pw(b*) ≤ 2 h* b* / K
  have hPw : Pw Pm.bstar ≤ 2 * Pm.hstar * Pm.bstar / Pm.K := by
    have hA : Pw Pm.bstar ^ 2 ≤ (2 * Pm.hstar * Pm.bstar / Pm.K) ^ 2 := by
      have e : (2 * (Pm.hstar : ℝ) * Pm.bstar / Pm.K) ^ 2 =
          4 * Pm.bstar * (Pm.bstar * ((Pm.hstar : ℝ) ^ 2 / Pm.K ^ 2)) := by field_simp <;> ring
      rw [e]
      have : 1 ≤ (Pm.bstar : ℝ) * ((Pm.hstar : ℝ) ^ 2 / Pm.K ^ 2) := by
        rw [div_le_iff₀ (by positivity)] at hbg
        rw [mul_div_assoc', le_div_iff₀ (by positivity)]
        nlinarith
      nlinarith
    exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) hA
  have hal : alF Pm ≤ 0.51 * Pm.K := by unfold alF; linarith [h.BF2.2, h.Kbig]
  have hal0 : 0 ≤ alF Pm := by unfold alF; linarith [h.BF2.1, h.K0]
  unfold Mf
  have hPw0 := (Pw_pos Pm.bstar).le
  calc Pm.F Pm.bstar ≤ alF Pm * Pw Pm.bstar + 14 * Pm.bstar := hfu
    _ ≤ 0.51 * Pm.K * (2 * Pm.hstar * Pm.bstar / Pm.K) + 14 * Pm.bstar := by
        have := mul_le_mul hal hPw hPw0 (by linarith)
        linarith
    _ = (1.02 * Pm.hstar + 14) * Pm.bstar := by field_simp; ring

/-- the back segment: `F_l ≤ M_f l` and `F_l P_l / l ≥ 4K/3` for `b_* ≤ l ≤ n` -/
lemma Reg.back_bounds (h : Reg Pm) (hbn : Pm.bstar ≤ Pm.c.n) : ∀ l, Pm.bstar ≤ l → l ≤ Pm.c.n →
    Pm.F l ≤ Mf Pm * l ∧ 4 / 3 * Pm.K ≤ Pm.F l * Pw l / l := by
  have hb2 : 2 ≤ Pm.bstar := by
    have := h.bstar_big
    have : (2 : ℝ) ≤ Pm.bstar := by linarith
    exact_mod_cast this
  have hbR : (2 : ℝ) ≤ Pm.bstar := by exact_mod_cast hb2
  have hMf : 50 ≤ Mf Pm := by unfold Mf; linarith [h.hs0]
  intro l hl
  induction l, hl using Nat.le_induction with
  | base =>
    intro _
    refine ⟨h.front_f hbn, ?_⟩
    have hfl := h.front_lower Pm.bstar (by omega) le_rfl hbn
    have hsq := Pw_sq_ge Pm.bstar (by omega)
    have hK0 := h.K0
    have hPw0 := Pw_pos Pm.bstar
    rw [le_div_iff₀ (by linarith)]
    have : Pm.K * Pw Pm.bstar / 2 * Pw Pm.bstar ≤ Pm.F Pm.bstar * Pw Pm.bstar :=
      mul_le_mul_of_nonneg_right hfl hPw0.le
    nlinarith
  | succ m hm ih =>
    intro hmn
    obtain ⟨ih1, ih2⟩ := ih (by omega)
    have hlt : Pm.bstar < m + 1 := by omega
    obtain ⟨hF, -⟩ := layer_back Pm (m + 1) (by omega) hlt
    have hm1 : m + 1 - 1 = m := by omega
    rw [hm1] at hF
    have hmR : (2 : ℝ) ≤ m := by
      have : (Pm.bstar : ℝ) ≤ m := by exact_mod_cast hm
      linarith
    have hinv := h.inv m (by omega) (by omega)
    have hBb := h.Bb (m + 1) (by omega) hmn (Pm.delta m) hinv.2.1 hinv.2.2
    have hFm := h.F_pos m (by omega) (by omega)
    have hcast : ((m + 1 : ℕ) : ℝ) - 1 = m := by push_cast; ring
    have hsB1 := sB_ge Pm (m + 1) (Pm.F m)
    rw [hcast] at hsB1
    have hL := h.L0
    have hw := h.w0
    have hLp : Pm.Lp / Pm.L = 1 + Pm.w / Pm.L := by unfold PX.Lp; field_simp
    have hwL : Pm.w / Pm.L ≤ 1 / 1000 := by
      rw [div_le_div_iff₀ hL (by norm_num)]; linarith [h.w1, h.L4000]
    have h10L : 10 / Pm.L ≤ 1 / 100 := by
      rw [div_le_div_iff₀ hL (by norm_num)]; linarith [h.L4000]
    constructor
    · -- upper
      have hsB2 := sB_le Pm (m + 1) (Pm.F m) (by rw [hcast]; positivity)
      rw [hcast] at hsB2
      have hfm : Pm.F m / m ≤ Mf Pm := by rw [div_le_iff₀ (by linarith)]; linarith
      have hsBu : (Pm.sB (m + 1) (Pm.F m) : ℝ) ≤ Mf Pm / 2 + 1.01 := by linarith
      have haB : Pm.aB (m + 1) (Pm.F m) (Pm.delta m) ≤ Mf Pm := by
        unfold PX.aB
        have e : (Pm.sB (m + 1) (Pm.F m) : ℝ) * Pm.Lp / Pm.L =
            Pm.sB (m + 1) (Pm.F m) * (Pm.Lp / Pm.L) := by ring
        rw [e, hLp]
        have hs0 : (0 : ℝ) ≤ Pm.sB (m + 1) (Pm.F m) := by positivity
        have : (Pm.sB (m + 1) (Pm.F m) : ℝ) * (1 + Pm.w / Pm.L) ≤ (Mf Pm / 2 + 1.01) * (1 + 1 / 1000) := by
          apply mul_le_mul hsBu (by linarith) (by positivity) (by linarith)
        linarith [h.lam1, hBb.2]
      rw [hF]
      push_cast
      linarith
    · -- lower
      have haB : Pm.F m / (2 * m) ≤ Pm.aB (m + 1) (Pm.F m) (Pm.delta m) := by
        unfold PX.aB
        have e : (Pm.sB (m + 1) (Pm.F m) : ℝ) * Pm.Lp / Pm.L =
            Pm.sB (m + 1) (Pm.F m) * (Pm.Lp / Pm.L) := by ring
        rw [e, hLp]
        have hs0 : (0 : ℝ) ≤ Pm.sB (m + 1) (Pm.F m) := by positivity
        have h1 : (Pm.sB (m + 1) (Pm.F m) : ℝ) ≤ Pm.sB (m + 1) (Pm.F m) * (1 + Pm.w / Pm.L) := by
          have : 0 ≤ Pm.w / Pm.L := by positivity
          nlinarith
        have h2 : Pm.F m / (2 * m) ≤ (Pm.F m / m + 10 / Pm.L) / 2 := by
          have : Pm.F m / (2 * m) = (Pm.F m / m) / 2 := by field_simp
          rw [this]; have : 0 ≤ 10 / Pm.L := by positivity
          linarith
        have h3 : 0 ≤ Real.log (4 / Pm.betaB (m + 1) (Pm.delta m)) / Pm.L := div_nonneg hBb.1 hL.le
        linarith [h.lam0]
      have hF1 : Pm.F m * ((2 * m + 1) / (2 * m)) ≤ Pm.F (m + 1) := by
        rw [hF]
        have e : Pm.F m * ((2 * m + 1) / (2 * m)) = Pm.F m + Pm.F m / (2 * m) := by
          field_simp <;> ring
        rw [e]; linarith
      rw [Pw_succ]
      have hPw0 := Pw_pos m
      have e : Pm.F m * ((2 * m + 1) / (2 * m)) *
          (Pw m * (2 * ((m : ℝ) + 1) / (2 * ((m : ℝ) + 1) - 1))) / ((m + 1 : ℕ) : ℝ) =
          Pm.F m * Pw m / m := by
        have hq1 : 2 * ((m : ℝ) + 1) - 1 = 2 * m + 1 := by ring
        rw [hq1]
        push_cast
        field_simp <;> ring
      calc 4 / 3 * Pm.K ≤ Pm.F m * Pw m / m := ih2
        _ = _ := e.symm
        _ ≤ Pm.F (m + 1) * (Pw m * (2 * ((m : ℝ) + 1) / (2 * ((m : ℝ) + 1) - 1))) /
            ((m + 1 : ℕ) : ℝ) := by
          apply div_le_div_of_nonneg_right _ (by positivity)
          apply mul_le_mul_of_nonneg_right hF1
          have : 0 < 2 * ((m : ℝ) + 1) - 1 := by linarith
          positivity

/-- back segment: `2 ≤ s_l ≤ M_f/2 + 1.01`, `a_l ≤ M_f`, `a_l ≥ log(4/β_l)/L` -/
lemma Reg.back_s (h : Reg Pm) (l : ℕ) (hbl : Pm.bstar < l) (hln : l ≤ Pm.c.n) :
    2 ≤ Pm.sB l (Pm.F (l - 1)) ∧ (Pm.sB l (Pm.F (l - 1)) : ℝ) ≤ Mf Pm / 2 + 1.01 ∧
      Pm.F l - Pm.F (l - 1) ≤ Mf Pm ∧
      Real.log (4 / Pm.betaB l (Pm.delta (l - 1))) / Pm.L ≤ Pm.F l - Pm.F (l - 1) := by
  have hbn : Pm.bstar ≤ Pm.c.n := by omega
  have hb2 : 2 ≤ Pm.bstar := by
    have := h.bstar_big
    have : (2 : ℝ) ≤ Pm.bstar := by linarith
    exact_mod_cast this
  obtain ⟨hup, hlow⟩ := h.back_bounds hbn (l - 1) (by omega) (by omega)
  obtain ⟨hF, -⟩ := layer_back Pm l (by omega) hbl
  have hl1 : ((l : ℕ) : ℝ) - 1 = ((l - 1 : ℕ) : ℝ) := by rw [Nat.cast_sub (by omega)]; push_cast; ring
  have hlR : (2 : ℝ) ≤ ((l - 1 : ℕ) : ℝ) := by
    have : (Pm.bstar : ℝ) ≤ ((l - 1 : ℕ) : ℝ) := by exact_mod_cast (show Pm.bstar ≤ l - 1 by omega)
    have hb2R : (2 : ℝ) ≤ Pm.bstar := by exact_mod_cast hb2
    linarith
  have hinv := h.inv (l - 1) (by omega) (by omega)
  have hBb := h.Bb l (by omega) hln (Pm.delta (l - 1)) hinv.2.1 hinv.2.2
  have hFm := h.F_pos (l - 1) (by omega) (by omega)
  have hL := h.L0
  have hw := h.w0
  have hsB1 := sB_ge Pm l (Pm.F (l - 1))
  rw [hl1] at hsB1
  have hsB2 := sB_le Pm l (Pm.F (l - 1)) (by rw [hl1]; positivity)
  rw [hl1] at hsB2
  have h10L : 10 / Pm.L ≤ 1 / 100 := by
    rw [div_le_div_iff₀ hL (by norm_num)]; linarith [h.L4000]
  have hLp : Pm.Lp / Pm.L = 1 + Pm.w / Pm.L := by unfold PX.Lp; field_simp
  have hwL : Pm.w / Pm.L ≤ 1 / 1000 := by
    rw [div_le_div_iff₀ hL (by norm_num)]; linarith [h.w1, h.L4000]
  -- f_{l-1} ≥ 2.18
  have hf : 2.18 ≤ Pm.F (l - 1) / ((l - 1 : ℕ) : ℝ) := by
    have hPw := Pw_sq_le (l - 1) (by omega)
    have hln' : ((l - 1 : ℕ) : ℝ) ≤ Pm.c.n := by exact_mod_cast (show l - 1 ≤ Pm.c.n by omega)
    have hK := h.nK
    have hK0 := h.K0
    have hPw0 := Pw_pos (l - 1)
    have hPwK : Pw (l - 1) ≤ 0.61 * Pm.K := by
      have : Pw (l - 1) ^ 2 ≤ (0.61 * Pm.K) ^ 2 := by nlinarith
      exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) this
    have e : Pm.F (l - 1) * Pw (l - 1) / ((l - 1 : ℕ) : ℝ) =
        Pm.F (l - 1) / ((l - 1 : ℕ) : ℝ) * Pw (l - 1) := by ring
    rw [e] at hlow
    by_contra hcon
    push Not at hcon
    have : Pm.F (l - 1) / ((l - 1 : ℕ) : ℝ) * Pw (l - 1) < 2.18 * (0.61 * Pm.K) := by
      have h0 : 0 ≤ Pm.F (l - 1) / ((l - 1 : ℕ) : ℝ) := by positivity
      calc Pm.F (l - 1) / ((l - 1 : ℕ) : ℝ) * Pw (l - 1) ≤ Pm.F (l - 1) / ((l - 1 : ℕ) : ℝ) * (0.61 * Pm.K) :=
            mul_le_mul_of_nonneg_left hPwK h0
        _ < 2.18 * (0.61 * Pm.K) := by
            apply mul_lt_mul_of_pos_right hcon (by positivity)
    linarith
  have hfm : Pm.F (l - 1) / ((l - 1 : ℕ) : ℝ) ≤ Mf Pm := by
    rw [div_le_iff₀ (by linarith)]; linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · have : (1 : ℝ) < Pm.sB l (Pm.F (l - 1)) := by
      have : 0 ≤ 10 / Pm.L := by positivity
      linarith
    exact_mod_cast this
  · linarith
  · rw [hF]
    simp only [add_sub_cancel_left]
    unfold PX.aB
    have e : (Pm.sB l (Pm.F (l - 1)) : ℝ) * Pm.Lp / Pm.L =
        Pm.sB l (Pm.F (l - 1)) * (Pm.Lp / Pm.L) := by ring
    rw [e, hLp]
    have hsBu : (Pm.sB l (Pm.F (l - 1)) : ℝ) ≤ Mf Pm / 2 + 1.01 := by linarith
    have hs0 : (0 : ℝ) ≤ Pm.sB l (Pm.F (l - 1)) := by positivity
    have : (Pm.sB l (Pm.F (l - 1)) : ℝ) * (1 + Pm.w / Pm.L) ≤ (Mf Pm / 2 + 1.01) * (1 + 1 / 1000) := by
      apply mul_le_mul hsBu (by linarith) (by positivity) (by linarith)
    have hMf : 50 ≤ Mf Pm := by unfold Mf; linarith [h.hs0]
    linarith [h.lam1, hBb.2]
  · rw [hF]
    simp only [add_sub_cancel_left]
    unfold PX.aB
    have : 0 ≤ (Pm.sB l (Pm.F (l - 1)) : ℝ) * Pm.Lp / Pm.L := by
      unfold PX.Lp; positivity
    linarith [h.lam0]

/-- `a_l ≤ 0.4 K` for `2 ≤ l ≤ n` -/
lemma Reg.a_le (h : Reg Pm) (l : ℕ) (h2 : 2 ≤ l) (hln : l ≤ Pm.c.n) :
    Pm.F l - Pm.F (l - 1) ≤ 0.4 * Pm.K := by
  by_cases hb : l ≤ Pm.bstar
  · have := (h.front_y l h2 hb hln).2.2
    linarith [h.K0]
  · push Not at hb
    have := (h.back_s l hb hln).2.2.1
    have hMf : Mf Pm ≤ 0.4 * Pm.K := by unfold Mf; linarith [h.hK, h.hs0]
    linarith

/-- `F_l ≤ K + 0.4 K (l - 1)` -/
lemma Reg.F_le (h : Reg Pm) : ∀ l, 1 ≤ l → l ≤ Pm.c.n → Pm.F l ≤ Pm.K + 0.4 * Pm.K * (l - 1) := by
  intro l hl
  induction l, hl using Nat.le_induction with
  | base => intro _; rw [F_one]; norm_num
  | succ m hm ih =>
    intro hmn
    have ih' := ih (by omega)
    have ha := h.a_le (m + 1) (by omega) hmn
    rw [show m + 1 - 1 = m by omega] at ha
    push_cast
    linarith

/-- the ratio bound for the greedy count: `e^{-a_l L} ≤ (l-1)/(4n)` -/
lemma Reg.exp_a_le (h : Reg Pm) (l : ℕ) (h3 : 3 ≤ l) (hln : l ≤ Pm.c.n) :
    Real.exp (-((Pm.F l - Pm.F (l - 1)) * Pm.L)) ≤ ((l : ℝ) - 1) / (4 * Pm.c.n) := by
  have hL := h.L0
  have hn : (1 : ℝ) ≤ Pm.c.n := by exact_mod_cast h.n1
  have hlR : (3 : ℝ) ≤ l := by exact_mod_cast h3
  by_cases hb : l ≤ Pm.bstar
  · obtain ⟨hBF, -, -, haj⟩ := h.front_a l (by omega) hb hln
    have ha := haj ⟨0, h.n1⟩
    have hs : 0 ≤ (Pm.sF l (Pm.F (l - 1)) ⟨0, h.n1⟩ : ℝ) * Pm.Lj ⟨0, h.n1⟩ / Pm.L := by
      have := h.Lj0 ⟨0, h.n1⟩; positivity
    have hle : Pm.BF l * Pm.L ≤ (Pm.F l - Pm.F (l - 1)) * Pm.L :=
      mul_le_mul_of_nonneg_right (by linarith) hL.le
    have hβ : Pm.betaF l = Pm.L ^ (-(4 : ℝ)) * ((l : ℝ) - 1) / Pm.c.n := by
      unfold PX.betaF; rw [if_neg (by omega), mul_one]
    have hβ0 : 0 < Pm.betaF l := by
      rw [hβ]; have : 0 < Pm.L ^ (-(4 : ℝ)) := Real.rpow_pos_of_pos hL _
      apply div_pos _ (by linarith); apply mul_pos this; linarith
    have hK := h.K0
    have hBL : Pm.BF l * Pm.L = Real.log (4 * Pm.K / Pm.betaF l) := by
      unfold PX.BF; field_simp
    have hexp : Real.exp (-(Pm.BF l * Pm.L)) = Pm.betaF l / (4 * Pm.K) := by
      rw [hBL, Real.exp_neg, Real.exp_log (by positivity)]
      field_simp
    have hL4 : Pm.L ^ (-(4 : ℝ)) ≤ 1 := by
      apply Real.rpow_le_one_of_one_le_of_nonpos (by linarith [h.L4000]) (by norm_num)
    calc Real.exp (-((Pm.F l - Pm.F (l - 1)) * Pm.L)) ≤ Real.exp (-(Pm.BF l * Pm.L)) :=
          Real.exp_le_exp.mpr (by linarith)
      _ = Pm.betaF l / (4 * Pm.K) := hexp
      _ ≤ ((l : ℝ) - 1) / (4 * Pm.c.n) := by
          rw [hβ, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
          have : Pm.L ^ (-(4 : ℝ)) * ((l : ℝ) - 1) * (4 * Pm.c.n) ≤ 1 * ((l : ℝ) - 1) * (4 * Pm.c.n) := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            exact mul_le_mul_of_nonneg_right hL4 (by linarith)
          have hK1 : (1 : ℝ) ≤ Pm.K := by linarith [h.Kbig]
          have h0 : 0 ≤ ((l : ℝ) - 1) * (4 * Pm.c.n) := mul_nonneg (by linarith) (by positivity)
          have h4 : 1 * ((l : ℝ) - 1) * (4 * Pm.c.n) ≤ ((l : ℝ) - 1) * (Pm.c.n * (4 * Pm.K)) := by
            have e : ((l : ℝ) - 1) * (Pm.c.n * (4 * Pm.K)) = (((l : ℝ) - 1) * (4 * Pm.c.n)) * Pm.K := by
              ring
            rw [e, one_mul]
            exact le_mul_of_one_le_right h0 hK1
          linarith
  · push Not at hb
    have hlog := (h.back_s l hb hln).2.2.2
    have hinv := h.inv (l - 1) (by omega) (by omega)
    have hβ0 : 0 < Pm.betaB l (Pm.delta (l - 1)) := by
      unfold PX.betaB
      have := h.eps0
      have : 0 < Pm.delta (l - 1) := lt_of_lt_of_le (by positivity) hinv.2.1
      apply div_pos _ (by linarith); apply mul_pos (mul_pos h.eps0 (by linarith)) this
    have hle : Real.log (4 / Pm.betaB l (Pm.delta (l - 1))) ≤ (Pm.F l - Pm.F (l - 1)) * Pm.L := by
      rw [div_le_iff₀ hL] at hlog; exact hlog
    have hexp : Real.exp (-Real.log (4 / Pm.betaB l (Pm.delta (l - 1)))) =
        Pm.betaB l (Pm.delta (l - 1)) / 4 := by
      rw [Real.exp_neg, Real.exp_log (by positivity)]
      field_simp
    calc Real.exp (-((Pm.F l - Pm.F (l - 1)) * Pm.L))
        ≤ Real.exp (-Real.log (4 / Pm.betaB l (Pm.delta (l - 1)))) := Real.exp_le_exp.mpr (by linarith)
      _ = Pm.betaB l (Pm.delta (l - 1)) / 4 := hexp
      _ ≤ ((l : ℝ) - 1) / (4 * Pm.c.n) := by
          unfold PX.betaB
          rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
          have h1 : Pm.eps * Pm.delta (l - 1) ≤ 1 := by
            have := h.eps1
            have : Pm.delta (l - 1) ≤ 1 / 8 := hinv.2.2
            have : 0 ≤ Pm.delta (l - 1) := le_trans (by positivity) hinv.2.1
            nlinarith [h.eps0]
          have hl1 : (0 : ℝ) ≤ (l : ℝ) - 1 := by linarith
          have : Pm.eps * ((l : ℝ) - 1) * Pm.delta (l - 1) = (Pm.eps * Pm.delta (l - 1)) * ((l : ℝ) - 1) := by
            ring
          rw [this]
          have := mul_le_mul_of_nonneg_right h1 hl1
          nlinarith

end Est

end PrimesXAux
end X
end SpherePack
