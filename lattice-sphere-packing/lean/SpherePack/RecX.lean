import SpherePack.ParamsX

/-!
# Lemma 7.3 of the paper (`lem:rec`): the exponents `F_l`, `s_{l,j}`, `δ_l`, `β_l`

Notation of `ParamsX`: `ϖ = E`, `F̄_l = F_l/l` (`Fbar`), `a_l = F_l - F_{l-1}` (`aL`), `ξ_l = F̄_l + 10/L` (`xiL`),
`P_l = ∏_{i=2}^l 2i/(2i-1)` (`Pl`), `K' = K + 3ϖ/L` (`Kp`).

* Front range `2 ≤ l ≤ b_*` ((7.4)): `F_l = K' P_l + 16 l`, `s_{l,j} = ⌈(F̄_l + 1) L/(2 L_j)⌉`, `δ_l = 1/8`,
  `β_l = exp(-4L - 2ϖ 1_{l=2})`; the identity (7.8) `a_l - F̄_l/2 = 24 + 3ϖ/L` (`l = 2`), `= 8` (`3 ≤ l ≤ b_*`).
* Back range `b_* < l ≤ n` ((7.5)): `s_l = ⌈ξ_{l-1}/2⌉`, `δ_l = min(1, 2 s_l - F̄_{l-1})/16`, `β_l = ε (l-1) δ_{l-1}/n`,
  `F_l = F_{l-1} + s_l L_+/L + λ + log(4/β_l)/L`; `ξ_l` decreases throughout, `2 ≤ s_l ≤ h`,
  `s_l/5 ≤ l(ξ_{l-1} - ξ_l) ≤ 2 s_l`, `3 < F̄_l`, `F̄_l ≥ (√π/2) K/√l`, `F_l ≤ K' P_l + 16 l` (proof of Lemma 7.3).
* (7.6) for `2 ≤ l ≤ n`.

`RecHyp` collects the sizes (consequences of `Good d` for large `d`, see `RecXHyp`).
-/

open Real
noncomputable section
namespace SpherePack
namespace X
namespace PX
variable (Pm : PX)

/-- `F̄_l = F_l/l` -/
def Fbar (l : ℕ) : ℝ := Pm.F l / l
/-- `a_l = F_l - F_{l-1}` -/
def aL (l : ℕ) : ℝ := Pm.F l - Pm.F (l - 1)
/-- `ξ_l = F̄_l + 10/L` -/
def xiL (l : ℕ) : ℝ := Pm.F l / l + 10 / Pm.L

/-- the sizes used in Lemma 7.3 -/
structure RecHyp : Prop where
  n1 : 1 ≤ Pm.c.n
  L_big : 10 ^ 4 ≤ Pm.L
  w0 : 0 < Pm.w
  w1 : Pm.w ≤ 1
  Lj : ∀ j, Pm.L ≤ Pm.Lj j ∧ Pm.Lj j ≤ Pm.L + Pm.w
  kL : ∀ j, Pm.D - Pm.E ≤ (Pm.c.k j : ℝ) * Pm.Lj j ∧ (Pm.c.k j : ℝ) * Pm.Lj j ≤ Pm.D
  E0 : 0 ≤ Pm.E
  EK : 1000 * Pm.E ≤ Pm.K * Pm.L
  h40 : 40 ≤ Pm.hstar
  hL : Pm.L ≤ 200 * (Pm.hstar : ℝ)
  hK : 100 * (Pm.hstar : ℝ) ≤ Pm.K
  KL3 : Pm.L ^ 3 ≤ Pm.K
  bn : Pm.bstar < Pm.c.n
  nK1 : 14 * (Pm.c.n : ℝ) ≤ Pm.K ^ 2
  nK2 : Pm.K ^ 2 ≤ 30 * (Pm.c.n : ℝ)
  lam0 : 1 / 5 ≤ Pm.lam
  lam1 : Pm.lam ≤ 3 / 10
  eps0 : 0 < Pm.eps
  eps1 : Pm.eps ≤ 1 / 16
  logn : Real.log (8 * Pm.c.n * Pm.L / (Pm.eps * Pm.bstar)) ≤ Pm.L / 100
  logK : Real.log (2 * Pm.K) ≤ Pm.L

/-! ### Unfolding the definitions -/

lemma F_one : Pm.F 1 = Pm.K := rfl
lemma delta_one : Pm.delta 1 = 1 / 8 := rfl

lemma F_front (l : ℕ) (h2 : 2 ≤ l) (hb : l ≤ Pm.bstar) : Pm.F l = Pm.FF l ∧ Pm.delta l = 1 / 8 := by
  obtain ⟨m, rfl⟩ : ∃ m, l = m + 2 := ⟨l - 2, by omega⟩
  simp only [F, delta, layer, hb, ↓reduceIte]
  exact ⟨trivial, trivial⟩

lemma F_back (l : ℕ) (h2 : 2 ≤ l) (hb : Pm.bstar < l) :
    Pm.F l = Pm.F (l - 1) + Pm.aB l (Pm.F (l - 1)) (Pm.delta (l - 1)) ∧
      Pm.delta l = Pm.deltaB l (Pm.F (l - 1)) := by
  obtain ⟨m, rfl⟩ : ∃ m, l = m + 2 := ⟨l - 2, by omega⟩
  simp only [F, delta, layer, not_le.mpr hb, ↓reduceIte]
  exact ⟨rfl, rfl⟩

lemma beta_front (l : ℕ) (hb : l ≤ Pm.bstar) : Pm.beta l = Pm.betaF l := by
  simp only [beta, hb, ↓reduceIte]

lemma beta_back (l : ℕ) (hb : Pm.bstar < l) : Pm.beta l = Pm.betaB l (Pm.delta (l - 1)) := by
  simp only [beta, not_le.mpr hb, ↓reduceIte]

lemma s_front (l : ℕ) (hb : l ≤ Pm.bstar) (j : Fin Pm.c.n) : Pm.s l j = Pm.sF l j := by
  simp only [s, hb, ↓reduceIte]

lemma s_back (l : ℕ) (hb : Pm.bstar < l) (j : Fin Pm.c.n) : Pm.s l j = Pm.sB l (Pm.F (l - 1)) := by
  simp only [s, not_le.mpr hb, ↓reduceIte]

lemma z_one (j : Fin Pm.c.n) : Pm.z 1 j = Pm.c.k j * Pm.Lj j / Pm.L + 1 / 4 := by
  simp [z]

lemma z_front (l : ℕ) (h2 : 2 ≤ l) (hb : l ≤ Pm.bstar) (j : Fin Pm.c.n) :
    Pm.z l j = 2 * (Pm.s l j : ℝ) * Pm.Lj j / Pm.L - Pm.delta l := by
  rw [s_front Pm l hb j, (F_front Pm l h2 hb).2]
  simp only [z, show l ≠ 1 by omega, hb, ↓reduceIte]

lemma z_back (l : ℕ) (h2 : 2 ≤ l) (hb : Pm.bstar < l) (j : Fin Pm.c.n) :
    Pm.z l j = 2 * (Pm.s l j : ℝ) - Pm.delta l := by
  rw [s_back Pm l hb j]
  simp only [z, show l ≠ 1 by omega, not_le.mpr hb, ↓reduceIte]

/-! ### `P_l` -/

lemma Pl_one : Pl 1 = 1 := by
  simp [Pl]

lemma Pl_succ (l : ℕ) (hl : 1 ≤ l) :
    Pl (l + 1) = Pl l * (2 * ((l : ℝ) + 1) / (2 * ((l : ℝ) + 1) - 1)) := by
  unfold Pl
  rw [Finset.prod_Icc_succ_top (by omega)]
  push_cast
  ring

/-- Wallis: `π l/4 ≤ P_l² ≤ π(2l+1)/8` -/
lemma Pl_sq_eq (l : ℕ) (hl : 1 ≤ l) : Pl l ^ 2 = (2 * l + 1) * Real.Wallis.W l / 4 := by
  induction l, hl using Nat.le_induction with
  | base =>
    rw [Pl_one]
    simp [Real.Wallis.W]
    norm_num
  | succ m hm ih =>
    rw [Pl_succ m hm, mul_pow, ih, Real.Wallis.W_succ]
    have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have h1 : (2 * (m : ℝ) + 1) ≠ 0 := by positivity
    have h3 : (2 * (m : ℝ) + 3) ≠ 0 := by positivity
    have h4 : 2 * ((m : ℝ) + 1) - 1 ≠ 0 := by linarith
    push_cast
    field_simp
    ring

lemma Pl_pos (l : ℕ) : 0 < Pl l := by
  unfold Pl
  apply Finset.prod_pos
  intro i hi
  have : (2 : ℝ) ≤ i := by exact_mod_cast (Finset.mem_Icc.1 hi).1
  apply div_pos <;> linarith

lemma Pl_sq (l : ℕ) (hl : 1 ≤ l) : π * l / 4 ≤ Pl l ^ 2 ∧ Pl l ^ 2 ≤ π * (2 * l + 1) / 8 := by
  rw [Pl_sq_eq l hl]
  have hW1 := Real.Wallis.W_le l
  have hW2 := Real.Wallis.le_W l
  have hl0 : (0 : ℝ) ≤ l := by positivity
  constructor
  · have hpi := Real.pi_pos
    have key : π * l / 4 ≤ (2 * l + 1) * (((2 : ℝ) * l + 1) / (2 * l + 2) * (π / 2)) / 4 := by
      rw [show (2 * (l : ℝ) + 1) * ((2 * l + 1) / (2 * l + 2) * (π / 2)) / 4 =
        π * ((2 * l + 1) ^ 2 / (2 * l + 2)) / 8 by field_simp; ring]
      have : 2 * (l : ℝ) ≤ (2 * l + 1) ^ 2 / (2 * l + 2) := by
        rw [le_div_iff₀ (by positivity)]; nlinarith
      nlinarith
    refine key.trans ?_
    gcongr
  · have : (2 * (l : ℝ) + 1) * Real.Wallis.W l ≤ (2 * l + 1) * (π / 2) := by gcongr
    linarith

lemma Pl_two : Pl 2 = 4 / 3 := by
  have e := Pl_succ 1 le_rfl
  rw [Pl_one] at e
  norm_num at e
  exact e

/-- `P_l/l` decreases -/
lemma Pl_div_anti {l m : ℕ} (hl : 1 ≤ l) (hlm : l ≤ m) : Pl m / m ≤ Pl l / l := by
  induction m, hlm using Nat.le_induction with
  | base => exact le_rfl
  | succ m hm ih =>
    refine le_trans ?_ ih
    rw [Pl_succ m (le_trans hl hm)]
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast le_trans hl hm
    have hP := Pl_pos m
    have e : Pl m * (2 * ((m : ℝ) + 1) / (2 * ((m : ℝ) + 1) - 1)) / ((m + 1 : ℕ) : ℝ) =
        Pl m / m * (2 * m / (2 * m + 1)) := by
      have h1 : (m : ℝ) ≠ 0 := by positivity
      have h2 : 2 * ((m : ℝ) + 1) - 1 ≠ 0 := by linarith
      have h3 : 2 * (m : ℝ) + 1 ≠ 0 := by positivity
      push_cast
      field_simp
      ring
    rw [e]
    exact mul_le_of_le_one_right (div_nonneg hP.le (by positivity))
      ((div_le_one (by positivity)).2 (by linarith))

namespace RecHyp
variable {Pm}

/-! ### Elementary consequences of the sizes -/

lemma L_pos (h : Pm.RecHyp) : 0 < Pm.L := by have := h.L_big; linarith

lemma h_le (h : Pm.RecHyp) : (Pm.hstar : ℝ) ≤ Pm.L / 100 :=
  Nat.floor_le (by have := h.L_big; positivity)

lemma h_ge (h : Pm.RecHyp) : (40 : ℝ) ≤ Pm.hstar := by exact_mod_cast h.h40

lemma K_ge (h : Pm.RecHyp) : 4000 ≤ Pm.K := by have := h.hK; have := h.h_ge; linarith

lemma K_big (h : Pm.RecHyp) : (10 : ℝ) ^ 12 ≤ Pm.K := by
  have h1 : ((10 : ℝ) ^ 4) ^ 3 ≤ Pm.L ^ 3 := pow_le_pow_left₀ (by positivity) h.L_big 3
  have := h.KL3
  norm_num at h1 ⊢; linarith

lemma E_div_le (h : Pm.RecHyp) : Pm.E / Pm.L ≤ Pm.K / 1000 := by
  rw [div_le_iff₀ h.L_pos]; have := h.EK; linarith

lemma E_div_nonneg (h : Pm.RecHyp) : 0 ≤ Pm.E / Pm.L := div_nonneg h.E0 h.L_pos.le

lemma Kp_ge (h : Pm.RecHyp) : Pm.K ≤ Pm.Kp := by
  have := h.E_div_nonneg; unfold Kp; rw [mul_div_assoc]; linarith

lemma Kp_le (h : Pm.RecHyp) : Pm.Kp ≤ 1003 / 1000 * Pm.K := by
  have := h.E_div_le; unfold Kp; rw [mul_div_assoc]; linarith

lemma Kp_pos (h : Pm.RecHyp) : 0 < Pm.Kp := by have := h.Kp_ge; have := h.K_ge; linarith

lemma bstar_ge (h : Pm.RecHyp) : Pm.K ^ 2 ≤ (Pm.hstar : ℝ) ^ 2 * Pm.bstar := by
  have hh : (0 : ℝ) < (Pm.hstar : ℝ) ^ 2 := by have := h.h_ge; positivity
  have := Nat.le_ceil (Pm.K ^ 2 / (Pm.hstar : ℝ) ^ 2)
  rw [div_le_iff₀ hh] at this
  unfold bstar; linarith

lemma bstar_ge' (h : Pm.RecHyp) : (10000 : ℝ) ≤ Pm.bstar ∧ 2 * (Pm.hstar : ℝ) ≤ Pm.bstar := by
  have hb := h.bstar_ge
  have hh := h.h_ge
  have hK := h.hK
  have hhL := h.h_le
  have hL := h.L_big
  have hKL := h.KL3
  have hh2 : (0 : ℝ) < (Pm.hstar : ℝ) ^ 2 := by positivity
  constructor
  · have : (100 * (Pm.hstar : ℝ)) ^ 2 ≤ Pm.K ^ 2 := pow_le_pow_left₀ (by positivity) hK 2
    nlinarith
  · -- `K ≥ L^3 ≥ (100 h)^3`, so `K^2 ≥ K ≥ 2 h^3`
    have h3 : (100 * (Pm.hstar : ℝ)) ^ 3 ≤ Pm.L ^ 3 := pow_le_pow_left₀ (by positivity) (by linarith) 3
    have hK1 : 1 ≤ Pm.K := by have := h.K_ge; linarith
    have : 2 * (Pm.hstar : ℝ) ^ 3 ≤ Pm.K ^ 2 := by nlinarith
    nlinarith

lemma two_le_bstar (h : Pm.RecHyp) : 2 ≤ Pm.bstar := by
  have := h.bstar_ge'.1
  have : (2 : ℝ) ≤ Pm.bstar := by linarith
  exact_mod_cast this

lemma n_pos (h : Pm.RecHyp) : (0 : ℝ) < Pm.c.n := by
  have := h.n1; exact_mod_cast this

lemma Lj_pos (h : Pm.RecHyp) (j : Fin Pm.c.n) : 0 < Pm.Lj j := by
  have := (h.Lj j).1; have := h.L_pos; linarith

/-! ### The front range -/

lemma Fbar_front_eq (l : ℕ) (h2 : 2 ≤ l) (hb : l ≤ Pm.bstar) : Pm.Fbar l = Pm.Kp * Pl l / l + 16 := by
  have h2' : (2 : ℝ) ≤ l := by exact_mod_cast h2
  have hl : (l : ℝ) ≠ 0 := by linarith
  rw [Fbar, (F_front Pm l h2 hb).1, FF]
  field_simp

/-- (7.8) -/
theorem slack (h : Pm.RecHyp) (l : ℕ) (h2 : 2 ≤ l) (hb : l ≤ Pm.bstar) :
    Pm.aL l - Pm.Fbar l / 2 = if l = 2 then 24 + 3 * Pm.E / Pm.L else 8 := by
  have hL := h.L_pos.ne'
  split_ifs with hl2
  · subst hl2
    rw [aL, Fbar, (F_front Pm 2 le_rfl hb).1, show (2 - 1 : ℕ) = 1 from rfl, F_one, FF, Pl_two, Kp]
    push_cast
    field_simp
    ring
  · obtain ⟨m, rfl⟩ : ∃ m, l = m + 1 := ⟨l - 1, by omega⟩
    have hm : 2 ≤ m := by omega
    rw [aL, Fbar, (F_front Pm (m + 1) h2 hb).1, Nat.add_sub_cancel, (F_front Pm m hm (by omega)).1, FF, FF,
      Pl_succ m (by omega)]
    have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
    have h1 : 2 * ((m : ℝ) + 1) - 1 ≠ 0 := by linarith
    have h3 : (m : ℝ) + 1 ≠ 0 := by linarith
    push_cast
    field_simp
    ring

/-- `F̄_l` decreases on the front range -/
theorem Fbar_front_anti (h : Pm.RecHyp) {l m : ℕ} (h2 : 2 ≤ l) (hlm : l ≤ m) (hm : m ≤ Pm.bstar) :
    Pm.Fbar m ≤ Pm.Fbar l := by
  rw [Fbar_front_eq l h2 (hlm.trans hm), Fbar_front_eq m (h2.trans hlm) hm, mul_div_assoc, mul_div_assoc]
  have := Pl_div_anti (by omega : 1 ≤ l) hlm
  have := h.Kp_pos
  gcongr

/-- `ξ_{b_*} < 2h` -/
theorem xi_bstar (h : Pm.RecHyp) : Pm.xiL Pm.bstar < 2 * Pm.hstar := by
  set B := Pm.bstar with hB
  have hB2 := h.two_le_bstar
  have hBr := h.bstar_ge'
  have hBK := h.bstar_ge
  have hh := h.h_ge
  have hK := h.K_ge
  have hKp := h.Kp_le
  have hKp0 := h.Kp_pos
  have hL := h.L_big
  have hP := (Pl_sq B (by omega)).2
  have hP0 := Pl_pos B
  have hpi := Real.pi_lt_d2
  have hB0 : (0 : ℝ) < B := by linarith
  -- `x = K' P_B ≤ 0.9 h B`
  have hx : Pm.Kp * Pl B ≤ 9 / 10 * Pm.hstar * B := by
    have hsq : (Pm.Kp * Pl B) ^ 2 ≤ (9 / 10 * Pm.hstar * B) ^ 2 := by
      have e1 : (Pm.Kp * Pl B) ^ 2 ≤ (1003 / 1000 * Pm.K) ^ 2 * (3.15 * (2 * B + 1) / 8) := by
        rw [mul_pow]
        gcongr
        exact hP.trans (by gcongr)
      have e2 : (1003 / 1000 * Pm.K) ^ 2 * (3.15 * (2 * B + 1) / 8) ≤
          (1003 / 1000) ^ 2 * (3.15 / 8) * ((Pm.hstar : ℝ) ^ 2 * B * (2 * B + 1)) := by
        have : (0 : ℝ) ≤ 2 * B + 1 := by positivity
        nlinarith
      have e3 : (1003 / 1000 : ℝ) ^ 2 * (3.15 / 8) * ((Pm.hstar : ℝ) ^ 2 * B * (2 * B + 1)) ≤
          (9 / 10 * Pm.hstar * B) ^ 2 := by
        have : (0 : ℝ) ≤ (Pm.hstar : ℝ) ^ 2 * B := by positivity
        nlinarith
      linarith
    exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hsq
  rw [xiL, (F_front Pm B hB2 le_rfl).1, FF]
  have : (Pm.Kp * Pl B + 16 * B) / B = Pm.Kp * Pl B / B + 16 := by field_simp
  rw [this]
  have : Pm.Kp * Pl B / B ≤ 9 / 10 * Pm.hstar := by rw [div_le_iff₀ hB0]; linarith
  have : 10 / Pm.L ≤ 1 := by rw [div_le_one (by linarith)]; linarith
  linarith

/-- the ceiling in `s_{l,j}` -/
theorem front_s (h : Pm.RecHyp) (l : ℕ) (h2 : 2 ≤ l) (hb : l ≤ Pm.bstar) (j : Fin Pm.c.n) :
    Pm.Fbar l + 1 ≤ 2 * (Pm.s l j : ℝ) * Pm.Lj j / Pm.L ∧
      (Pm.s l j : ℝ) * Pm.Lj j / Pm.L ≤ Pm.Fbar l / 2 + 2 := by
  have hL := h.L_pos
  have hLj := h.Lj_pos j
  have hLj2 := (h.Lj j).2
  have hw := h.w1
  have hL4 := h.L_big
  have hF : Pm.Fbar l = Pm.FF l / l := by rw [Fbar, (F_front Pm l h2 hb).1]
  have hF0 : 0 ≤ Pm.Fbar l := by
    rw [Fbar_front_eq l h2 hb]; have := h.Kp_pos; have := Pl_pos l; positivity
  rw [s_front Pm l hb j, sF, ← hF]
  set a := (Pm.Fbar l + 1) * Pm.L / (2 * Pm.Lj j) with ha
  have ha0 : 0 ≤ a := by positivity
  have h1 := Nat.le_ceil a
  have h2' := Nat.ceil_lt_add_one ha0
  have hae : a * (2 * Pm.Lj j) = (Pm.Fbar l + 1) * Pm.L := by rw [ha]; field_simp
  constructor
  · rw [le_div_iff₀ hL]
    nlinarith
  · rw [div_le_iff₀ hL]
    nlinarith

/-- Lemma 7.4, first range: `a_l L - s_{l,j} L_j ≥ log(2K/β_l)` -/
theorem front_ratio (h : Pm.RecHyp) (l : ℕ) (h2 : 2 ≤ l) (hb : l ≤ Pm.bstar) (j : Fin Pm.c.n) :
    Real.log (2 * Pm.K / Pm.beta l) ≤ Pm.aL l * Pm.L - Pm.s l j * Pm.Lj j := by
  have hL := h.L_pos
  have hK := h.K_ge
  have hs := (front_s h l h2 hb j).2
  rw [div_le_iff₀ hL] at hs
  have hsl := slack h l h2 hb
  have hlog := h.logK
  have hE := h.E0
  rw [beta_front Pm l hb, betaF, Real.log_div (by positivity) (Real.exp_pos _).ne', Real.log_exp]
  split_ifs at hsl ⊢ with hl2
  · have e : Pm.aL l * Pm.L = Pm.Fbar l / 2 * Pm.L + 24 * Pm.L + 3 * Pm.E := by
      rw [show Pm.aL l = Pm.Fbar l / 2 + (24 + 3 * Pm.E / Pm.L) by linarith]
      field_simp
      ring
    nlinarith
  · have e : Pm.aL l * Pm.L = Pm.Fbar l / 2 * Pm.L + 8 * Pm.L := by
      rw [show Pm.aL l = Pm.Fbar l / 2 + 8 by linarith]
      ring
    nlinarith

/-! ### The back range -/

lemma sB_succ (m : ℕ) (Fp : ℝ) : Pm.sB (m + 1) Fp = ⌈(Fp / m + 10 / Pm.L) / 2⌉₊ := by
  simp only [sB, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]

lemma sB_xi (m : ℕ) : Pm.sB (m + 1) (Pm.F m) = ⌈Pm.xiL m / 2⌉₊ := by
  rw [sB_succ]; rfl

lemma deltaB_succ (m : ℕ) (Fp : ℝ) :
    Pm.deltaB (m + 1) Fp = min 1 (2 * Pm.sB (m + 1) Fp - Fp / m) / 16 := by
  simp only [deltaB, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]

lemma betaB_succ (m : ℕ) (δ : ℝ) : Pm.betaB (m + 1) δ = Pm.eps * m * δ / Pm.c.n := by
  simp only [betaB, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]

lemma F_succ (m : ℕ) : Pm.F (m + 1) = Pm.F m + Pm.aL (m + 1) := by
  rw [aL, Nat.add_sub_cancel]; ring

lemma back_eq (h : Pm.RecHyp) (m : ℕ) (hm : Pm.bstar ≤ m) :
    Pm.F (m + 1) = Pm.F m + Pm.aB (m + 1) (Pm.F m) (Pm.delta m) ∧
      Pm.delta (m + 1) = Pm.deltaB (m + 1) (Pm.F m) ∧ Pm.beta (m + 1) = Pm.betaB (m + 1) (Pm.delta m) ∧
      ∀ j, Pm.s (m + 1) j = Pm.sB (m + 1) (Pm.F m) := by
  have h2 := h.two_le_bstar
  have e := F_back Pm (m + 1) (by omega) (by omega)
  simp only [Nat.add_sub_cancel] at e
  refine ⟨e.1, e.2, ?_, fun j => ?_⟩
  · have e' := beta_back Pm (m + 1) (by omega)
    simp only [Nat.add_sub_cancel] at e'
    exact e'
  · have e' := s_back Pm (m + 1) (by omega) j
    simp only [Nat.add_sub_cancel] at e'
    exact e'

lemma aL_back (h : Pm.RecHyp) (m : ℕ) (hm : Pm.bstar ≤ m) :
    Pm.aL (m + 1) = Pm.sB (m + 1) (Pm.F m) * Pm.Lp / Pm.L + Pm.lam +
      Real.log (4 / Pm.beta (m + 1)) / Pm.L := by
  have e := h.back_eq m hm
  rw [aL, Nat.add_sub_cancel, e.1, e.2.2.1]; unfold aB; ring

lemma delta_bounds (h : Pm.RecHyp) (l : ℕ) (hl : 1 ≤ l) :
    1 / (2 * Pm.L) ≤ Pm.delta l ∧ Pm.delta l ≤ 1 / 8 := by
  have hL := h.L_pos
  have hL4 := h.L_big
  have h18 : 1 / (2 * Pm.L) ≤ 1 / 8 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  rcases Nat.lt_or_ge l 2 with hl2 | hl2
  · obtain rfl : l = 1 := by omega
    rw [delta_one]; exact ⟨h18, le_rfl⟩
  rcases le_or_gt l Pm.bstar with hb | hb
  · rw [(F_front Pm l hl2 hb).2]; exact ⟨h18, le_rfl⟩
  obtain ⟨m, rfl⟩ : ∃ m, l = m + 1 := ⟨l - 1, by omega⟩
  rw [(h.back_eq m (by omega)).2.1, deltaB_succ]
  have hc := Nat.le_ceil ((Pm.F m / m + 10 / Pm.L) / 2)
  rw [← sB_succ m (Pm.F m)] at hc
  have h10 : 10 / Pm.L ≤ 2 * (Pm.sB (m + 1) (Pm.F m) : ℝ) - Pm.F m / m := by linarith
  have h101 : 10 / Pm.L ≤ 1 := by rw [div_le_one hL]; linarith
  constructor
  · have hmin : 10 / Pm.L ≤ min 1 (2 * (Pm.sB (m + 1) (Pm.F m) : ℝ) - Pm.F m / m) := le_min h101 h10
    calc 1 / (2 * Pm.L) ≤ (10 / Pm.L) / 16 := by
          rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
      _ ≤ _ := by gcongr
  · have : min 1 (2 * (Pm.sB (m + 1) (Pm.F m) : ℝ) - Pm.F m / m) ≤ 1 := min_le_left _ _
    linarith

lemma beta_back' (h : Pm.RecHyp) (m : ℕ) (hm : Pm.bstar ≤ m) (_hmn : m ≤ Pm.c.n) :
    Pm.eps * Pm.bstar / (2 * Pm.c.n * Pm.L) ≤ Pm.beta (m + 1) ∧
      Pm.beta (m + 1) ≤ Pm.eps * m / (8 * Pm.c.n) := by
  have hL := h.L_pos
  have hn := h.n_pos
  have he := h.eps0
  have hd := h.delta_bounds m (by have := h.two_le_bstar; omega)
  have hmb : (Pm.bstar : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0 : ℝ) ≤ m := by positivity
  rw [(h.back_eq m hm).2.2.1, betaB_succ]
  constructor
  · rw [div_le_div_iff₀ (by positivity) hn]
    have h1 : 1 ≤ Pm.delta m * (2 * Pm.L) := by
      have := hd.1; rw [div_le_iff₀ (by positivity)] at this; linarith
    have h2 : (Pm.bstar : ℝ) ≤ m * (Pm.delta m * (2 * Pm.L)) := by nlinarith
    have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ Pm.eps * Pm.c.n)
    nlinarith
  · rw [div_le_div_iff₀ hn (by positivity)]
    have h3 := mul_le_mul_of_nonneg_left hd.2 (by positivity : (0 : ℝ) ≤ Pm.eps * m * Pm.c.n)
    nlinarith

lemma beta_back_pos (h : Pm.RecHyp) (m : ℕ) (hm : Pm.bstar ≤ m) (hmn : m ≤ Pm.c.n) :
    0 < Pm.beta (m + 1) := by
  have hβ := (h.beta_back' m hm hmn).1
  have := h.eps0; have := h.n_pos; have := h.bstar_ge'.1; have := h.L_pos
  exact lt_of_lt_of_le (by positivity) hβ

lemma aL_back_lower (h : Pm.RecHyp) (m : ℕ) (hm : Pm.bstar ≤ m) (hmn : m ≤ Pm.c.n) :
    (Pm.sB (m + 1) (Pm.F m) : ℝ) + Pm.lam ≤ Pm.aL (m + 1) := by
  have hL := h.L_pos
  have hβ := h.beta_back' m hm hmn
  have hβ0 := h.beta_back_pos m hm hmn
  have hn := h.n_pos
  have hmn' : (m : ℝ) ≤ Pm.c.n := by exact_mod_cast hmn
  have hβ4 : Pm.beta (m + 1) ≤ 4 := hβ.2.trans (by
    rw [div_le_iff₀ (by positivity)]; have := h.eps1; have := h.eps0
    have : (0 : ℝ) ≤ m := by positivity
    nlinarith)
  have hlog : 0 ≤ Real.log (4 / Pm.beta (m + 1)) :=
    Real.log_nonneg (by rw [le_div_iff₀ hβ0]; linarith)
  rw [h.aL_back m hm]
  have hLp : Pm.L ≤ Pm.Lp := by unfold Lp; have := h.w0; linarith
  have h1 : (Pm.sB (m + 1) (Pm.F m) : ℝ) ≤ Pm.sB (m + 1) (Pm.F m) * Pm.Lp / Pm.L := by
    rw [le_div_iff₀ hL]; exact mul_le_mul_of_nonneg_left hLp (Nat.cast_nonneg _)
  have h2 : 0 ≤ Real.log (4 / Pm.beta (m + 1)) / Pm.L := div_nonneg hlog hL.le
  linarith

lemma aL_back_upper (h : Pm.RecHyp) (m : ℕ) (hm : Pm.bstar ≤ m) (hmn : m ≤ Pm.c.n)
    (hs : Pm.sB (m + 1) (Pm.F m) ≤ Pm.hstar) :
    Pm.aL (m + 1) ≤ Pm.sB (m + 1) (Pm.F m) + Pm.lam + 1 / 50 := by
  have hL := h.L_pos
  have hβ := (h.beta_back' m hm hmn).1
  have he := h.eps0
  have hn := h.n_pos
  have hb := h.bstar_ge'.1
  have hβl : 0 < Pm.eps * Pm.bstar / (2 * Pm.c.n * Pm.L) := by positivity
  have h4 : 4 / Pm.beta (m + 1) ≤ 8 * Pm.c.n * Pm.L / (Pm.eps * Pm.bstar) := by
    have hb0 : (Pm.bstar : ℝ) ≠ 0 := by positivity
    calc 4 / Pm.beta (m + 1) ≤ 4 / (Pm.eps * Pm.bstar / (2 * Pm.c.n * Pm.L)) :=
          div_le_div_of_nonneg_left (by norm_num) hβl hβ
      _ = 8 * Pm.c.n * Pm.L / (Pm.eps * Pm.bstar) := by field_simp; ring
  have hlog : Real.log (4 / Pm.beta (m + 1)) ≤ Pm.L / 100 :=
    (Real.log_le_log (div_pos (by norm_num) (lt_of_lt_of_le hβl hβ)) h4).trans h.logn
  rw [h.aL_back m hm]
  have hsr : (Pm.sB (m + 1) (Pm.F m) : ℝ) ≤ Pm.hstar := by exact_mod_cast hs
  have hhL := h.h_le
  have hw := h.w1
  have hw0 := h.w0
  have e1 : (Pm.sB (m + 1) (Pm.F m) : ℝ) * Pm.Lp / Pm.L ≤ Pm.sB (m + 1) (Pm.F m) + 1 / 100 := by
    rw [div_le_iff₀ hL]; unfold Lp
    have : (Pm.sB (m + 1) (Pm.F m) : ℝ) * Pm.w ≤ Pm.L / 100 := by
      calc (Pm.sB (m + 1) (Pm.F m) : ℝ) * Pm.w ≤ Pm.hstar * 1 :=
            mul_le_mul hsr hw hw0.le (Nat.cast_nonneg _)
        _ ≤ Pm.L / 100 := by linarith
    nlinarith
  have e2 : Real.log (4 / Pm.beta (m + 1)) / Pm.L ≤ 1 / 100 := by
    rw [div_le_iff₀ hL]; linarith
  linarith

/-- the front range in squared form: `π K²/4 ≤ l F̄_l²` -/
lemma lower_front (h : Pm.RecHyp) (l : ℕ) (h2 : 2 ≤ l) (hb : l ≤ Pm.bstar) :
    π * Pm.K ^ 2 / 4 ≤ l * Pm.Fbar l ^ 2 ∧ 0 ≤ Pm.Fbar l := by
  have hl : (0 : ℝ) < l := by
    have : (2 : ℝ) ≤ l := by exact_mod_cast h2
    linarith
  have hK := h.K_ge
  have hKp := h.Kp_ge
  have hP := Pl_pos l
  have hPs := (Pl_sq l (by omega)).1
  have hy0 : 0 ≤ Pm.K * Pl l / l := div_nonneg (mul_nonneg (by linarith) hP.le) hl.le
  have hy : Pm.K * Pl l / l ≤ Pm.Fbar l := by
    rw [Fbar_front_eq l h2 hb]
    have : Pm.K * Pl l / l ≤ Pm.Kp * Pl l / l := by gcongr
    linarith
  refine ⟨?_, hy0.trans hy⟩
  have e : (l : ℝ) * (Pm.K * Pl l / l) ^ 2 = Pm.K ^ 2 * Pl l ^ 2 / l := by field_simp
  have hK2 : 0 ≤ Pm.K ^ 2 := sq_nonneg _
  calc π * Pm.K ^ 2 / 4 = Pm.K ^ 2 * (π * l / 4) / l := by field_simp
    _ ≤ Pm.K ^ 2 * Pl l ^ 2 / l := by gcongr
    _ = l * (Pm.K * Pl l / l) ^ 2 := e.symm
    _ ≤ l * Pm.Fbar l ^ 2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hy0 hy 2) hl.le

lemma lower_back (h : Pm.RecHyp) (m : ℕ) (hm : Pm.bstar ≤ m) (hmn : m ≤ Pm.c.n) :
    π * Pm.K ^ 2 / 4 ≤ m * Pm.Fbar m ^ 2 ∧ 0 ≤ Pm.Fbar m := by
  induction m, hm using Nat.le_induction with
  | base => exact h.lower_front Pm.bstar h.two_le_bstar le_rfl
  | succ m hm ih =>
    obtain ⟨ih1, ih2⟩ := ih (by omega)
    have ha := h.aL_back_lower m hm (by omega)
    have hc := Nat.le_ceil (Pm.xiL m / 2)
    rw [← sB_xi] at hc
    have hL := h.L_pos
    have hlam := h.lam0
    have hxi : Pm.Fbar m ≤ Pm.xiL m := by
      unfold xiL Fbar; have : 0 ≤ 10 / Pm.L := by positivity
      linarith
    have ha2 : Pm.Fbar m / 2 ≤ Pm.aL (m + 1) := by linarith
    have hm0 : (0 : ℝ) < m := by
      have : (2 : ℝ) ≤ m := by exact_mod_cast (h.two_le_bstar.trans hm)
      linarith
    have hFm : Pm.F m = m * Pm.Fbar m := by unfold Fbar; field_simp
    have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by linarith
    have hF1 : Pm.F (m + 1) = ((m : ℝ) + 1) * Pm.Fbar (m + 1) := by
      unfold Fbar; push_cast; field_simp
    have hstep : ((m : ℝ) + 1 / 2) * Pm.Fbar m ≤ ((m : ℝ) + 1) * Pm.Fbar (m + 1) := by
      rw [← hF1, F_succ, hFm]; linarith
    have hf0 : 0 ≤ ((m : ℝ) + 1 / 2) * Pm.Fbar m := mul_nonneg (by positivity) ih2
    have hg0 : 0 ≤ Pm.Fbar (m + 1) := by
      by_contra! hc'
      have : ((m : ℝ) + 1) * Pm.Fbar (m + 1) < 0 := mul_neg_of_pos_of_neg hm1 hc'
      linarith
    refine ⟨?_, hg0⟩
    have hsq : (((m : ℝ) + 1 / 2) * Pm.Fbar m) ^ 2 ≤ (((m : ℝ) + 1) * Pm.Fbar (m + 1)) ^ 2 :=
      pow_le_pow_left₀ hf0 hstep 2
    have h1 : (m : ℝ) * (m + 1) * Pm.Fbar m ^ 2 ≤ (((m : ℝ) + 1 / 2) * Pm.Fbar m) ^ 2 := by
      nlinarith [sq_nonneg (Pm.Fbar m)]
    have h2 : ((m : ℝ) + 1) * ((m : ℝ) * Pm.Fbar m ^ 2) ≤
        ((m : ℝ) + 1) * (((m : ℝ) + 1) * Pm.Fbar (m + 1) ^ 2) := by
      have e1 : ((m : ℝ) + 1) * ((m : ℝ) * Pm.Fbar m ^ 2) = (m : ℝ) * (m + 1) * Pm.Fbar m ^ 2 := by ring
      have e2 : ((m : ℝ) + 1) * (((m : ℝ) + 1) * Pm.Fbar (m + 1) ^ 2) =
          (((m : ℝ) + 1) * Pm.Fbar (m + 1)) ^ 2 := by ring
      rw [e1, e2]; linarith
    have h3 := le_of_mul_le_mul_left h2 hm1
    push_cast
    linarith

lemma gt3 (h : Pm.RecHyp) (l : ℕ) (h1 : 1 ≤ l) (hn : l ≤ Pm.c.n) : 3 < Pm.Fbar l := by
  rcases Nat.lt_or_ge l 2 with hl | hl
  · obtain rfl : l = 1 := by omega
    rw [Fbar, F_one]; have := h.K_ge; norm_num; linarith
  rcases le_or_gt l Pm.bstar with hb | hb
  · rw [Fbar_front_eq l hl hb]
    have := h.Kp_pos; have := Pl_pos l
    have : (0 : ℝ) ≤ Pm.Kp * Pl l / l := by positivity
    linarith
  · obtain ⟨hl1, hl0⟩ := h.lower_back l hb.le hn
    have hnK := h.nK1
    have hln : (l : ℝ) ≤ Pm.c.n := by exact_mod_cast hn
    have hpi := Real.pi_gt_d2
    have hlp : (0 : ℝ) < l := by
      have : (2 : ℝ) ≤ l := by exact_mod_cast hl
      linarith
    have e1 : π * (14 * Pm.c.n) ≤ π * Pm.K ^ 2 := mul_le_mul_of_nonneg_left hnK (by positivity)
    have e2 : π * (14 * (l : ℝ)) ≤ π * (14 * Pm.c.n) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have e3 : (l : ℝ) * 9 < l * Pm.Fbar l ^ 2 := by nlinarith
    have e4 : (3 : ℝ) ^ 2 < Pm.Fbar l ^ 2 := by norm_num; exact lt_of_mul_lt_mul_left e3 hlp.le
    exact lt_of_pow_lt_pow_left₀ 2 hl0 e4

/-- one step of the back induction -/
lemma back_step (h : Pm.RecHyp) (m : ℕ) (hm : Pm.bstar ≤ m) (hmn : m + 1 ≤ Pm.c.n)
    (hxi : Pm.xiL m ≤ 2 * Pm.hstar) :
    Pm.xiL (m + 1) < Pm.xiL m ∧
      2 ≤ Pm.sB (m + 1) (Pm.F m) ∧ Pm.sB (m + 1) (Pm.F m) ≤ Pm.hstar ∧
      (Pm.sB (m + 1) (Pm.F m) : ℝ) + Pm.lam ≤ Pm.aL (m + 1) ∧
      Pm.aL (m + 1) ≤ Pm.sB (m + 1) (Pm.F m) + Pm.lam + 1 / 50 ∧
      (Pm.sB (m + 1) (Pm.F m) : ℝ) / 5 ≤ ((m + 1 : ℕ) : ℝ) * (Pm.xiL m - Pm.xiL (m + 1)) ∧
      ((m + 1 : ℕ) : ℝ) * (Pm.xiL m - Pm.xiL (m + 1)) ≤ 2 * Pm.sB (m + 1) (Pm.F m) := by
  have hL := h.L_pos
  have hL4 := h.L_big
  have hb2 := h.two_le_bstar
  have hm0 : (0 : ℝ) < m := by
    have : (2 : ℝ) ≤ m := by exact_mod_cast (hb2.trans hm)
    linarith
  have hf3 := h.gt3 m (by omega) (by omega)
  have hsx : Pm.sB (m + 1) (Pm.F m) = ⌈Pm.xiL m / 2⌉₊ := sB_xi m
  have hX : Pm.xiL m = Pm.Fbar m + 10 / Pm.L := rfl
  have h10 : 0 < 10 / Pm.L := by positivity
  have h10' : 10 / Pm.L ≤ 1 / 1000 := by
    rw [div_le_div_iff₀ hL (by norm_num)]; linarith
  have hc1 : Pm.xiL m / 2 ≤ Pm.sB (m + 1) (Pm.F m) := by rw [hsx]; exact Nat.le_ceil _
  have hc2 : (Pm.sB (m + 1) (Pm.F m) : ℝ) < Pm.xiL m / 2 + 1 := by
    rw [hsx]; exact Nat.ceil_lt_add_one (by linarith)
  have hsh : Pm.sB (m + 1) (Pm.F m) ≤ Pm.hstar := by rw [hsx]; exact Nat.ceil_le.2 (by linarith)
  have hs2 : 2 ≤ Pm.sB (m + 1) (Pm.F m) := by
    have : (1 : ℝ) < Pm.sB (m + 1) (Pm.F m) := by linarith
    have : 1 < Pm.sB (m + 1) (Pm.F m) := by exact_mod_cast this
    omega
  have ha1 := h.aL_back_lower m hm (by omega)
  have ha2 := h.aL_back_upper m hm (by omega) hsh
  have hlam0 := h.lam0
  have hlam1 := h.lam1
  have hid : ((m + 1 : ℕ) : ℝ) * (Pm.xiL m - Pm.xiL (m + 1)) = Pm.Fbar m - Pm.aL (m + 1) := by
    unfold xiL Fbar; rw [F_succ]; push_cast; field_simp; ring
  have hlow : (Pm.sB (m + 1) (Pm.F m) : ℝ) / 5 ≤ Pm.Fbar m - Pm.aL (m + 1) := by
    rcases Nat.lt_or_ge (Pm.sB (m + 1) (Pm.F m)) 3 with h3 | h3
    · have h22 : Pm.sB (m + 1) (Pm.F m) = 2 := by omega
      rw [h22] at ha2 ⊢; push_cast at ha2 ⊢; linarith
    · have : (3 : ℝ) ≤ Pm.sB (m + 1) (Pm.F m) := by exact_mod_cast h3
      linarith
  refine ⟨?_, hs2, hsh, ha1, ha2, by rw [hid]; exact hlow, by rw [hid]; linarith⟩
  have hpos : 0 < ((m + 1 : ℕ) : ℝ) * (Pm.xiL m - Pm.xiL (m + 1)) := by
    rw [hid]
    have : (0 : ℝ) < Pm.sB (m + 1) (Pm.F m) / 5 := by
      have : (2 : ℝ) ≤ Pm.sB (m + 1) (Pm.F m) := by exact_mod_cast hs2
      positivity
    linarith
  by_contra! hc
  have : ((m + 1 : ℕ) : ℝ) * (Pm.xiL m - Pm.xiL (m + 1)) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
  linarith

lemma xi_le (h : Pm.RecHyp) (m : ℕ) (hm : Pm.bstar ≤ m) (hmn : m + 1 ≤ Pm.c.n) :
    Pm.xiL m ≤ 2 * Pm.hstar := by
  induction m, hm using Nat.le_induction with
  | base => exact h.xi_bstar.le
  | succ m hm ih =>
    have ih' := ih (by omega)
    have := (h.back_step m hm (by omega) ih').1
    linarith

/-- the induction of Lemma 7.3 on the back range: `ξ` decreases, `2 ≤ s_l ≤ h`, `a_l = s_l + λ + o(1)`,
`F_l ≤ K' P_l + 16 l` -/
theorem back (h : Pm.RecHyp) (l : ℕ) (hb : Pm.bstar < l) (hn : l ≤ Pm.c.n) :
    Pm.xiL (l - 1) ≤ 2 * Pm.hstar ∧ Pm.xiL l < Pm.xiL (l - 1) ∧
      2 ≤ Pm.sB l (Pm.F (l - 1)) ∧ Pm.sB l (Pm.F (l - 1)) ≤ Pm.hstar ∧
      (Pm.sB l (Pm.F (l - 1)) : ℝ) + Pm.lam ≤ Pm.aL l ∧
      Pm.aL l ≤ Pm.sB l (Pm.F (l - 1)) + Pm.lam + 1 / 50 ∧
      (Pm.sB l (Pm.F (l - 1)) : ℝ) / 5 ≤ l * (Pm.xiL (l - 1) - Pm.xiL l) ∧
      l * (Pm.xiL (l - 1) - Pm.xiL l) ≤ 2 * Pm.sB l (Pm.F (l - 1)) := by
  obtain ⟨m, rfl⟩ : ∃ m, l = m + 1 := ⟨l - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  have hxi := h.xi_le m (by omega) hn
  exact ⟨hxi, h.back_step m (by omega) hn hxi⟩

/-- `F̄_l ≥ (√π/2) K/√l` -/
theorem Fbar_lower (h : Pm.RecHyp) (l : ℕ) (h2 : 2 ≤ l) (hn : l ≤ Pm.c.n) :
    √π / 2 * Pm.K / √(l : ℝ) ≤ Pm.Fbar l := by
  have hsq : π * Pm.K ^ 2 / 4 ≤ l * Pm.Fbar l ^ 2 ∧ 0 ≤ Pm.Fbar l := by
    rcases le_or_gt l Pm.bstar with hb | hb
    · exact h.lower_front l h2 hb
    · exact h.lower_back l hb.le hn
  have hl : (0 : ℝ) < l := by
    have : (2 : ℝ) ≤ l := by exact_mod_cast h2
    linarith
  rw [div_le_iff₀ (Real.sqrt_pos.2 hl)]
  apply le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg hsq.2 (Real.sqrt_nonneg _))
  rw [mul_pow, mul_pow, div_pow, Real.sq_sqrt Real.pi_pos.le, Real.sq_sqrt hl.le]
  nlinarith [hsq.1]

theorem Fbar_gt3 (h : Pm.RecHyp) (l : ℕ) (h1 : 1 ≤ l) (hn : l ≤ Pm.c.n) : 3 < Pm.Fbar l :=
  h.gt3 l h1 hn

/-- `F_l ≤ K' P_l + 16 l` (proof of Lemma 7.3, used for (7.7)) -/
theorem F_upper (h : Pm.RecHyp) (l : ℕ) (h1 : 1 ≤ l) (hn : l ≤ Pm.c.n) :
    Pm.F l ≤ Pm.Kp * Pl l + 16 * l := by
  induction l, h1 using Nat.le_induction with
  | base => rw [F_one, Pl_one]; have := h.Kp_ge; push_cast; linarith
  | succ m hm ih =>
    rcases le_or_gt (m + 1) Pm.bstar with hb | hb
    · rw [(F_front Pm (m + 1) (by omega) hb).1, FF]
    have hbm : Pm.bstar ≤ m := by omega
    have ihm := ih (by omega)
    have hxi := h.xi_le m hbm hn
    obtain ⟨-, -, hsh, -, ha2, -, -⟩ := h.back_step m hbm hn hxi
    have hL := h.L_pos
    have hL4 := h.L_big
    have hlam1 := h.lam1
    have hm0 : (0 : ℝ) < m := by
      have : (2 : ℝ) ≤ m := by exact_mod_cast (h.two_le_bstar.trans hbm)
      linarith
    have hc2 : (Pm.sB (m + 1) (Pm.F m) : ℝ) < Pm.xiL m / 2 + 1 := by
      rw [sB_xi]; exact Nat.ceil_lt_add_one (by
        have := h.gt3 m (by omega) (by omega)
        have : 0 ≤ 10 / Pm.L := by positivity
        unfold xiL Fbar at *; linarith)
    have hX : Pm.xiL m = Pm.Fbar m + 10 / Pm.L := rfl
    have h10' : 10 / Pm.L ≤ 1 / 1000 := by
      rw [div_le_div_iff₀ hL (by norm_num)]; linarith
    have ha : Pm.aL (m + 1) ≤ Pm.Fbar m / 2 + 133 / 100 := by linarith
    have hfm : Pm.Fbar m ≤ m := by
      have := h.bstar_ge'.2
      have : (Pm.bstar : ℝ) ≤ m := by exact_mod_cast hbm
      have : 0 ≤ 10 / Pm.L := by positivity
      linarith
    have hFm : Pm.F m = m * Pm.Fbar m := by unfold Fbar; field_simp
    have hP := Pl_pos m
    rw [F_succ, Pl_succ m hm]
    push_cast
    have hq : (0 : ℝ) < 2 * ((m : ℝ) + 1) - 1 := by linarith
    have e : Pm.Kp * (Pl m * (2 * ((m : ℝ) + 1) / (2 * ((m : ℝ) + 1) - 1))) + 16 * ((m : ℝ) + 1) =
        (2 * ((m : ℝ) + 1) * (Pm.Kp * Pl m) + 16 * ((m : ℝ) + 1) * (2 * ((m : ℝ) + 1) - 1)) /
          (2 * ((m : ℝ) + 1) - 1) := by
      field_simp
    rw [e, le_div_iff₀ hq]
    have e1 : (2 * (m : ℝ) + 1) * Pm.aL (m + 1) ≤ (2 * (m : ℝ) + 1) * (Pm.Fbar m / 2 + 133 / 100) :=
      mul_le_mul_of_nonneg_left ha (by positivity)
    have e2 : 2 * ((m : ℝ) + 1) * Pm.F m ≤ 2 * ((m : ℝ) + 1) * (Pm.Kp * Pl m + 16 * m) :=
      mul_le_mul_of_nonneg_left ihm (by positivity)
    nlinarith

theorem beta_back_bounds (h : Pm.RecHyp) (l : ℕ) (hb : Pm.bstar < l) (hn : l ≤ Pm.c.n + 1) :
    Pm.eps * Pm.bstar / (2 * Pm.c.n * Pm.L) ≤ Pm.beta l ∧
      Pm.beta l ≤ Pm.eps * ((l : ℝ) - 1) / (8 * Pm.c.n) := by
  obtain ⟨m, rfl⟩ : ∃ m, l = m + 1 := ⟨l - 1, by omega⟩
  rw [show ((m + 1 : ℕ) : ℝ) - 1 = m by push_cast; ring]
  exact h.beta_back' m (by omega) (by omega)

/-- Lemma 7.4, second range -/
theorem back_ratio (h : Pm.RecHyp) (l : ℕ) (hb : Pm.bstar < l) (hn : l ≤ Pm.c.n) (j : Fin Pm.c.n) :
    Pm.lam * Pm.L + Real.log (4 / Pm.beta l) ≤ Pm.aL l * Pm.L - Pm.s l j * Pm.Lj j := by
  obtain ⟨m, rfl⟩ : ∃ m, l = m + 1 := ⟨l - 1, by omega⟩
  have hm : Pm.bstar ≤ m := by omega
  have hL := h.L_pos
  rw [h.aL_back m hm, (h.back_eq m hm).2.2.2 j]
  have e : ((Pm.sB (m + 1) (Pm.F m) : ℝ) * Pm.Lp / Pm.L + Pm.lam +
      Real.log (4 / Pm.beta (m + 1)) / Pm.L) * Pm.L =
      (Pm.sB (m + 1) (Pm.F m) : ℝ) * Pm.Lp + Pm.lam * Pm.L + Real.log (4 / Pm.beta (m + 1)) := by
    field_simp
  rw [e]
  have : (Pm.sB (m + 1) (Pm.F m) : ℝ) * Pm.Lj j ≤ Pm.sB (m + 1) (Pm.F m) * Pm.Lp :=
    mul_le_mul_of_nonneg_left (h.Lj j).2 (Nat.cast_nonneg _)
  linarith

/-! ### (7.6), for `2 ≤ l ≤ n` -/

lemma aL_bounds (h : Pm.RecHyp) (l : ℕ) (h2 : 2 ≤ l) (hn : l ≤ Pm.c.n) :
    2 ≤ Pm.aL l ∧ Pm.aL l ≤ 0.34 * Pm.K := by
  have hK := h.K_big
  rw [show (0.34 : ℝ) = 17 / 50 by norm_num]
  rcases le_or_gt l Pm.bstar with hb | hb
  · have hsl := slack h l h2 hb
    have hF0 : 0 ≤ Pm.Fbar l := by
      rw [Fbar_front_eq l h2 hb]; have := h.Kp_pos; have := Pl_pos l; positivity
    have hF2 : Pm.Fbar l ≤ Pm.Fbar 2 := Fbar_front_anti h le_rfl h2 hb
    have hF2e : Pm.Fbar 2 = Pm.Kp * (4 / 3) / 2 + 16 := by
      rw [Fbar_front_eq 2 le_rfl (h2.trans hb), Pl_two]; norm_num
    have hKp := h.Kp_le
    have hE := h.E_div_le
    have hE0 := h.E_div_nonneg
    split_ifs at hsl
    · rw [mul_div_assoc] at hsl; constructor <;> linarith
    · constructor <;> linarith
  · obtain ⟨m, rfl⟩ : ∃ m, l = m + 1 := ⟨l - 1, by omega⟩
    have hm : Pm.bstar ≤ m := by omega
    obtain ⟨-, hs2, hsh, ha1, ha2, -, -⟩ := h.back_step m hm hn (h.xi_le m hm hn)
    have hhK := h.hK
    have hs : (Pm.sB (m + 1) (Pm.F m) : ℝ) ≤ Pm.hstar := by exact_mod_cast hsh
    have hs2' : (2 : ℝ) ≤ Pm.sB (m + 1) (Pm.F m) := by exact_mod_cast hs2
    have := h.lam0; have := h.lam1
    constructor <;> linarith

theorem room (h : Pm.RecHyp) (l : ℕ) (h2 : 2 ≤ l) (hn : l ≤ Pm.c.n) (j : Fin Pm.c.n) :
    2 ≤ Pm.s l j ∧ 2 * Pm.s l j ≤ Pm.c.k j ∧
      1 / (2 * Pm.L) ≤ Pm.delta l ∧ Pm.delta l ≤ 1 / 8 ∧
      Pm.Fbar l + 5 * Pm.delta l ≤ 2 * (Pm.s l j : ℝ) * Pm.Lj j / Pm.L ∧
      2 ≤ Pm.aL l ∧ Pm.aL l ≤ 0.34 * Pm.K := by
  have hL := h.L_pos
  have hLj := h.Lj_pos j
  have hLjL := (h.Lj j).1
  have hLjU := (h.Lj j).2
  have hw := h.w1
  have hL4 := h.L_big
  have hkL : Pm.K * Pm.L - Pm.E ≤ (Pm.c.k j : ℝ) * Pm.Lj j := (h.kL j).1
  have hK := h.K_big
  have hE := h.EK
  have hd := h.delta_bounds l (by omega)
  have haL := h.aL_bounds l h2 hn
  rcases le_or_gt l Pm.bstar with hb | hb
  · obtain ⟨hs1, hs2⟩ := front_s h l h2 hb j
    have hF16 : 16 ≤ Pm.Fbar l := by
      rw [Fbar_front_eq l h2 hb]; have := h.Kp_pos; have := Pl_pos l
      have : (0 : ℝ) ≤ Pm.Kp * Pl l / l := by positivity
      linarith
    rw [le_div_iff₀ hL] at hs1
    rw [div_le_iff₀ hL] at hs2
    have hδ : Pm.delta l = 1 / 8 := (F_front Pm l h2 hb).2
    refine ⟨?_, ?_, hd.1, hd.2, ?_, haL.1, haL.2⟩
    · have : (1 : ℝ) < Pm.s l j := by
        by_contra! hc
        have : 2 * (Pm.s l j : ℝ) * Pm.Lj j ≤ 2 * 1 * (Pm.L + 1) := by
          have : (0 : ℝ) ≤ Pm.s l j := Nat.cast_nonneg _
          have : Pm.Lj j ≤ Pm.L + 1 := by linarith
          have := mul_le_mul hc this hLj.le (by norm_num)
          linarith
        nlinarith
      have : 1 < Pm.s l j := by exact_mod_cast this
      omega
    · have hF2 : Pm.Fbar l ≤ Pm.Fbar 2 := Fbar_front_anti h le_rfl h2 hb
      have hF2e : Pm.Fbar 2 = Pm.Kp * (4 / 3) / 2 + 16 := by
        rw [Fbar_front_eq 2 le_rfl (h2.trans hb), Pl_two]; norm_num
      have e1 : 2 * (Pm.s l j : ℝ) * Pm.Lj j ≤ (Pm.Fbar l + 4) * Pm.L := by nlinarith
      have e2 : (Pm.Fbar l + 4) * Pm.L ≤ (2 * Pm.Kp / 3 + 20) * Pm.L :=
        mul_le_mul_of_nonneg_right (by linarith) hL.le
      have e3 : (2 * Pm.Kp / 3 + 20) * Pm.L = 2 * (Pm.K * Pm.L) / 3 + 2 * Pm.E + 20 * Pm.L := by
        unfold Kp; field_simp
      have e4 : (10 : ℝ) ^ 12 * Pm.L ≤ Pm.K * Pm.L := mul_le_mul_of_nonneg_right hK hL.le
      have e5 : 2 * (Pm.s l j : ℝ) * Pm.Lj j ≤ (Pm.c.k j : ℝ) * Pm.Lj j := by nlinarith
      have : 2 * (Pm.s l j : ℝ) ≤ Pm.c.k j := le_of_mul_le_mul_right e5 hLj
      exact_mod_cast this
    · rw [hδ, le_div_iff₀ hL]; nlinarith
  · obtain ⟨m, rfl⟩ : ∃ m, l = m + 1 := ⟨l - 1, by omega⟩
    have hm : Pm.bstar ≤ m := by omega
    have hxi := h.xi_le m hm hn
    obtain ⟨hdec, hs2, hsh, -, -, -, -⟩ := h.back_step m hm hn hxi
    rw [(h.back_eq m hm).2.2.2 j]
    refine ⟨hs2, ?_, hd.1, hd.2, ?_, haL.1, haL.2⟩
    · have hs : (Pm.sB (m + 1) (Pm.F m) : ℝ) ≤ Pm.hstar := by exact_mod_cast hsh
      have hhK := h.hK
      have hh0 := h.h_ge
      have e1 : 2 * (Pm.sB (m + 1) (Pm.F m) : ℝ) * Pm.Lj j ≤ 2 * (Pm.K / 100) * (Pm.L + 1) := by
        have : (Pm.sB (m + 1) (Pm.F m) : ℝ) ≤ Pm.K / 100 := by linarith
        have := mul_le_mul this (by linarith : Pm.Lj j ≤ Pm.L + 1) hLj.le (by have := h.K_ge; positivity)
        linarith
      have e4 : (10 : ℝ) ^ 12 * Pm.L ≤ Pm.K * Pm.L := mul_le_mul_of_nonneg_right hK hL.le
      have e5 : 2 * (Pm.sB (m + 1) (Pm.F m) : ℝ) * Pm.Lj j ≤ (Pm.c.k j : ℝ) * Pm.Lj j := by nlinarith
      have : 2 * (Pm.sB (m + 1) (Pm.F m) : ℝ) ≤ Pm.c.k j := le_of_mul_le_mul_right e5 hLj
      exact_mod_cast this
    · -- `F̄_{m+1} ≤ F̄_m ≤ 2 s` and `δ_{m+1} ≤ (2 s - F̄_m)/16`
      have hc := Nat.le_ceil (Pm.xiL m / 2)
      rw [← sB_xi] at hc
      have hX : Pm.xiL m = Pm.Fbar m + 10 / Pm.L := rfl
      have hX1 : Pm.xiL (m + 1) = Pm.Fbar (m + 1) + 10 / Pm.L := rfl
      have h10 : 0 ≤ 10 / Pm.L := by positivity
      have hδ : Pm.delta (m + 1) ≤ (2 * (Pm.sB (m + 1) (Pm.F m) : ℝ) - Pm.Fbar m) / 16 := by
        rw [(h.back_eq m hm).2.1, deltaB_succ]
        have : min 1 (2 * (Pm.sB (m + 1) (Pm.F m) : ℝ) - Pm.F m / m) ≤
            2 * (Pm.sB (m + 1) (Pm.F m) : ℝ) - Pm.F m / m := min_le_right _ _
        unfold Fbar; linarith
      have e : 2 * (Pm.sB (m + 1) (Pm.F m) : ℝ) ≤ 2 * (Pm.sB (m + 1) (Pm.F m) : ℝ) * Pm.Lj j / Pm.L := by
        rw [le_div_iff₀ hL]
        exact mul_le_mul_of_nonneg_left hLjL (by positivity)
      have : Pm.Fbar (m + 1) ≤ Pm.Fbar m := by linarith
      linarith

theorem F_pos (h : Pm.RecHyp) (l : ℕ) (h1 : 1 ≤ l) (hn : l ≤ Pm.c.n) : Pm.K ≤ Pm.F l := by
  induction l, h1 using Nat.le_induction with
  | base => rw [F_one]
  | succ m hm ih =>
    have := (h.aL_bounds (m + 1) (by omega) hn).1
    rw [F_succ]
    linarith [ih (by omega)]

end RecHyp
end PX
end X
end SpherePack
