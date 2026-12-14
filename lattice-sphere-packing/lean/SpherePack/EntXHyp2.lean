import SpherePack.EntXHyp

/-!
# `BlkHyp` for a sub-configuration `c'` embedded in `Pm.c` (a prefix)
-/

open Finset Real

set_option linter.unusedSectionVars false

noncomputable section
namespace SpherePack.X.EntXAux

variable {Pm : PX} (hS : Sz Pm)
include hS

lemma betaF2_eq : Pm.betaF 2 = Real.exp (-2 * Pm.E) / (Pm.L ^ 4 * Pm.c.n ^ 2) := by
  unfold PX.betaF
  rw [Lm4 hS, if_pos rfl]
  have hn := n_pos hS
  have hL := L_pos hS
  field_simp
  norm_num

lemma rho2_le : Real.exp (-(Pm.F 2 - Pm.K) * Pm.L) ≤ Pm.betaF 2 / (4 * Pm.K) := by
  have hL := L_pos hS
  have hK := hS.K_pos
  have hb := betaF_pos hS 2 le_rfl
  have ha := front_a hS 2 le_rfl (by have := hS.bs8; omega)
  rw [show (2 - 1 : ℕ) = 1 from rfl, F_one] at ha
  have h1 : Real.exp (-(Pm.F 2 - Pm.K) * Pm.L) ≤ Real.exp (-(Pm.BF 2 * Pm.L)) := by
    apply Real.exp_le_exp.2
    have := mul_le_mul_of_nonneg_right (show Pm.BF 2 ≤ Pm.F 2 - Pm.K by linarith) hL.le
    linarith
  have h2 : Pm.BF 2 * Pm.L = Real.log (4 * Pm.K / Pm.betaF 2) := by
    unfold PX.BF; field_simp
  rw [h2, Real.exp_neg, Real.exp_log (by positivity), inv_div] at h1
  exact h1

lemma rho2_le' : Real.exp (-(Pm.F 2 - Pm.K) * Pm.L) ≤
    Real.exp (-2 * Pm.E) / (4 * Pm.K * Pm.L ^ 4 * Pm.c.n ^ 2) := by
  have h := rho2_le hS
  rw [betaF2_eq hS] at h
  have e : Real.exp (-2 * Pm.E) / (Pm.L ^ 4 * Pm.c.n ^ 2) / (4 * Pm.K) =
      Real.exp (-2 * Pm.E) / (4 * Pm.K * Pm.L ^ 4 * Pm.c.n ^ 2) := by
    rw [div_div]; ring_nf
  linarith

lemma rho2_le'' : Real.exp (-(Pm.F 2 - Pm.K) * Pm.L) ≤ 1 / (4 * Pm.K * Pm.L ^ 4 * Pm.c.n ^ 2) := by
  have hE : Real.exp (-2 * Pm.E) ≤ 1 := Real.exp_le_one_iff.2 (by linarith [hS.E0])
  have hK := hS.K_pos
  have hL := L_pos hS
  have hn := n_pos hS
  exact (rho2_le' hS).trans (div_le_div_of_nonneg_right hE (by positivity))

lemma beta_front (l : ℕ) (hl : l ≤ Pm.bstar) : Pm.beta l = Pm.betaF l := by
  unfold PX.beta; rw [if_pos hl]

lemma beta_back (l : ℕ) (hl : Pm.bstar < l) :
    Pm.beta l = Pm.eps * ((l : ℝ) - 1) * Pm.delta (l - 1) / Pm.c.n := by
  unfold PX.beta PX.betaB; rw [if_neg (by omega)]

/-- `n β_l ≤ (l - 1)/L⁴` on the front segment -/
lemma nbeta_front (l : ℕ) (h2 : 2 ≤ l) (hl : l ≤ Pm.bstar) :
    Pm.betaF l * Pm.c.n ≤ ((l : ℝ) - 1) / Pm.L ^ 4 := by
  unfold PX.betaF
  rw [Lm4 hS]
  have hn := n_pos hS
  have hL := L_pos hS
  have hl1 : (0 : ℝ) ≤ (l : ℝ) - 1 := by
    have : (2 : ℝ) ≤ l := by exact_mod_cast h2
    linarith
  have hf : (if l = 2 then Real.exp (-2 * Pm.E) / Pm.c.n else 1) ≤ 1 := by
    split_ifs
    · rw [div_le_one hn]
      have : Real.exp (-2 * Pm.E) ≤ 1 := Real.exp_le_one_iff.2 (by linarith [hS.E0])
      have : (1 : ℝ) ≤ Pm.c.n := by exact_mod_cast hS.n1
      linarith
    · exact le_rfl
  have e : 1 / Pm.L ^ 4 * ((l : ℝ) - 1) / Pm.c.n *
      (if l = 2 then Real.exp (-2 * Pm.E) / Pm.c.n else 1) * Pm.c.n =
      ((l : ℝ) - 1) / Pm.L ^ 4 * (if l = 2 then Real.exp (-2 * Pm.E) / Pm.c.n else 1) := by
    field_simp
  rw [e]
  have : 0 ≤ ((l : ℝ) - 1) / Pm.L ^ 4 := by positivity
  exact mul_le_of_le_one_right this hf

lemma delta_nonneg (l : ℕ) (hln : l ≤ Pm.c.n) : 0 ≤ Pm.delta l := by
  by_cases h : l = 0
  · subst h; simp [PX.delta, PX.layer]
  · have := (lay_delta hS l (by omega) hln).1
    have hL := L_pos hS
    have : 0 < 1 / (2 * Pm.L) := by positivity
    linarith

lemma beta_nonneg (l : ℕ) (h2 : 2 ≤ l) (hln : l ≤ Pm.c.n) : 0 ≤ Pm.beta l := by
  by_cases hl : l ≤ Pm.bstar
  · rw [beta_front hS l hl]; exact (betaF_pos hS l h2).le
  · rw [beta_back hS l (by omega)]
    have := delta_nonneg hS (l - 1) (by omega)
    have := hS.eps0
    have := n_pos hS
    have : (0 : ℝ) ≤ (l : ℝ) - 1 := by
      have : (2 : ℝ) ≤ l := by exact_mod_cast h2
      linarith
    positivity

lemma K30 : 30 ≤ Pm.K := by
  have := hS.hc2; have := c2_nonneg hS
  have : 0 ≤ Pm.E / Pm.L := div_nonneg hS.E0 (L_pos hS).le
  linarith

lemma n2 : 2 ≤ Pm.c.n := le_trans (by have := hS.bs8; omega) hS.bs_n

/-! ### the sub-configuration -/

variable (c' : Config) (e : Fin c'.n ↪ Fin Pm.c.n) (hp : ∀ j, c'.p j = Pm.c.p (e j))
  (hk : ∀ j, c'.k j = Pm.c.k (e j))

include hp hk in
lemma Aj_e (j : Fin c'.n) : Aj c' j = Pm.Aj (e j) := by
  unfold Aj PX.Aj; rw [hp, hk]

lemma n_e (e' : Fin c'.n ↪ Fin Pm.c.n) : (c'.n : ℝ) ≤ Pm.c.n := by
  have := Fintype.card_le_of_embedding e'
  simp only [Fintype.card_fin] at this
  exact_mod_cast this

include hp hk in
lemma f_z15a (j : Fin c'.n) :
    Real.log (2 * Aj c' j) + Pm.delta 1 * Pm.L ≤ Pm.L * Pm.z 1 (e j) := by
  rw [Aj_e hS c' e hp hk, delta_one]
  unfold PX.z
  simp only [↓reduceIte]
  have hL := L_pos hS
  have hA := Aj_pos' hS (e j)
  have hp0 : (0 : ℝ) < Pm.c.p (e j) := by exact_mod_cast (Pm.c.prime _).pos
  have hlog : Real.log (Pm.Aj (e j)) ≤ Pm.c.k (e j) * Pm.Lj (e j) := by
    have : Pm.Aj (e j) ≤ (Pm.c.p (e j) : ℝ) ^ (Pm.c.k (e j)) := by unfold PX.Aj; linarith
    calc Real.log (Pm.Aj (e j)) ≤ Real.log ((Pm.c.p (e j) : ℝ) ^ (Pm.c.k (e j))) :=
          Real.log_le_log hA this
      _ = _ := by rw [Real.log_pow]; rfl
  rw [Real.log_mul (by norm_num) hA.ne']
  have hl2 : Real.log 2 ≤ Pm.L / 8 := by have := Real.log_two_lt_d9; linarith [hS.L_big]
  have e2 : Pm.L * (Pm.c.k (e j) * Pm.Lj (e j) / Pm.L + 1 / 4) =
      Pm.c.k (e j) * Pm.Lj (e j) + Pm.L / 4 := by field_simp
  rw [e2]
  linarith

include hp hk in
lemma f_z15b (I : Finset (Fin c'.n)) (hI : 2 ≤ I.card) :
    Real.log (2 * (Pm.u ((∅ : Finset (Fin c'.n)).map e) : ℝ) * (∏ j ∈ I, Aj c' j) /
        (Pm.u (I.map e) : ℝ)) + Pm.delta I.card * I.card * Pm.L ≤
      Pm.L * ∑ j ∈ I, Pm.z I.card (e j) := by
  have hL := L_pos hS
  set I' := I.map e with hI'
  have hc' : I'.card = I.card := Finset.card_map _
  have hp' : ∏ j ∈ I, Aj c' j = ∏ j ∈ I', Pm.Aj j := by
    rw [hI', Finset.prod_map]; exact Finset.prod_congr rfl (fun j _ => Aj_e hS c' e hp hk j)
  rw [Finset.map_empty, u_small hS _ (by simp), hp']
  obtain ⟨hlo, -⟩ := u_big hS I' (by rw [hc']; exact hI)
  have hln : I.card ≤ Pm.c.n := by
    have := Finset.card_le_univ I'; rwa [Fintype.card_fin, hc'] at this
  have hprod : 0 < ∏ j ∈ I', Pm.Aj j := Finset.prod_pos (fun j _ => Aj_pos' hS j)
  have hu := u_pos hS I'
  have hU1 : (1 : ℝ) ≤ Pm.U := by exact_mod_cast hS.U1
  have hlog : Real.log (2 * Pm.U * (∏ j ∈ I', Pm.Aj j) / Pm.u I') ≤ Real.log 4 + Pm.F I.card * Pm.L := by
    have h1 : 2 * Pm.U * (∏ j ∈ I', Pm.Aj j) / Pm.u I' ≤ 4 * Real.exp (Pm.F I.card * Pm.L) := by
      rw [div_le_iff₀ hu]
      have hyd : yI Pm I' * Real.exp (Pm.F I.card * Pm.L) = ∏ j ∈ I', Pm.Aj j := by
        unfold yI; rw [hc', mul_comm (Real.exp _), mul_assoc, ← Real.exp_add]; simp
      have := mul_le_mul_of_nonneg_left hlo (by positivity : (0 : ℝ) ≤ 4 * Real.exp (Pm.F I.card * Pm.L))
      nlinarith
    calc Real.log (2 * Pm.U * (∏ j ∈ I', Pm.Aj j) / Pm.u I')
        ≤ Real.log (4 * Real.exp (Pm.F I.card * Pm.L)) := Real.log_le_log (by positivity) h1
      _ = Real.log 4 + Pm.F I.card * Pm.L := by
        rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp]
  have hz : Pm.F I.card + 4 * Pm.delta I.card * I.card ≤ ∑ j ∈ I, Pm.z I.card (e j) := by
    have h1 : ∀ j ∈ I, Pm.F I.card / I.card + 4 * Pm.delta I.card ≤ Pm.z I.card (e j) :=
      fun j _ => lay_z hS I.card hI hln _
    have := Finset.sum_le_sum h1
    rw [Finset.sum_const, nsmul_eq_mul] at this
    have hc0 : (0 : ℝ) < I.card := by exact_mod_cast (show 0 < I.card by omega)
    have e2 : (I.card : ℝ) * (Pm.F I.card / I.card + 4 * Pm.delta I.card) =
        Pm.F I.card + 4 * Pm.delta I.card * I.card := by field_simp
    linarith
  have hdL := lay_dL hS I.card (by omega) hln
  have hl4 : Real.log 4 ≤ 2 := by
    have : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    have := Real.log_two_lt_d9; linarith
  have := mul_le_mul_of_nonneg_left hz hL.le
  nlinarith

include hp hk in
lemma f_rat2 (i j : Fin c'.n) (hij : i ≠ j) :
    (Pm.u ((insert j {i} : Finset (Fin c'.n)).map e) : ℝ) ≤
      Real.exp (-(Pm.F 2 - Pm.K) * Pm.L) * (Pm.u (({i} : Finset (Fin c'.n)).map e) : ℝ) * Aj c' j := by
  rw [Finset.map_insert, Finset.map_singleton, u_small hS {e i} (by simp), Aj_e hS c' e hp hk]
  have hij' : e j ∉ ({e i} : Finset (Fin Pm.c.n)) := by
    simp only [Finset.mem_singleton]
    intro h; exact hij (e.injective h).symm
  have hc2 : (insert (e j) {e i} : Finset (Fin Pm.c.n)).card = 2 := by
    rw [Finset.card_insert_of_notMem hij', Finset.card_singleton]
  obtain ⟨-, hhi⟩ := u_big hS (insert (e j) {e i}) (by rw [hc2])
  unfold yI at hhi
  rw [hc2, Finset.prod_insert hij', Finset.prod_singleton] at hhi
  have hAi := Aj_le hS (e i)
  have hAj := Aj_pos' hS (e j)
  have e2 : Real.exp (-Pm.F 2 * Pm.L) * Pm.Q = Real.exp (-(Pm.F 2 - Pm.K) * Pm.L) := by
    unfold PX.Q PX.D; rw [← Real.exp_add]; ring_nf
  have h1 : Real.exp (-Pm.F 2 * Pm.L) * (Pm.Aj (e j) * Pm.Aj (e i)) ≤
      Real.exp (-(Pm.F 2 - Pm.K) * Pm.L) * Pm.Aj (e j) := by
    rw [← e2]
    have := mul_le_mul_of_nonneg_left hAi (mul_nonneg (Real.exp_pos (-Pm.F 2 * Pm.L)).le hAj.le)
    nlinarith
  have := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ Pm.U)
  nlinarith

include hp hk in
lemma f_rat (J : Finset (Fin c'.n)) (hJ : 2 ≤ J.card) (j : Fin c'.n) (hj : j ∉ J) :
    (Pm.u ((insert j J).map e) : ℝ) ≤ 2 * Real.exp (-2 * Pm.L) * (Pm.u (J.map e) : ℝ) * Aj c' j := by
  have hL := L_pos hS
  rw [Finset.map_insert, Aj_e hS c' e hp hk]
  set J' := J.map e with hJ'
  have hjJ : e j ∉ J' := by
    rw [hJ', Finset.mem_map]; rintro ⟨x, hx, h⟩
    exact hj (e.injective h ▸ hx)
  have hcJ : J'.card = J.card := Finset.card_map _
  have hci : (insert (e j) J').card = J.card + 1 := by rw [Finset.card_insert_of_notMem hjJ, hcJ]
  have hcn : J.card + 1 ≤ Pm.c.n := by
    have := Finset.card_le_univ (insert (e j) J'); rwa [Fintype.card_fin, hci] at this
  obtain ⟨-, hhi⟩ := u_big hS (insert (e j) J') (by rw [hci]; omega)
  obtain ⟨hlo, -⟩ := u_big hS J' (by rw [hcJ]; exact hJ)
  unfold yI at hhi hlo
  rw [hci, Finset.prod_insert hjJ] at hhi
  rw [hcJ] at hlo
  have ha := lay_a hS (J.card + 1) (by omega) hcn
  rw [show J.card + 1 - 1 = J.card by omega] at ha
  have hexp : Real.exp (-Pm.F (J.card + 1) * Pm.L) ≤
      Real.exp (-2 * Pm.L) * Real.exp (-Pm.F J.card * Pm.L) := by
    rw [← Real.exp_add]; apply Real.exp_le_exp.2
    have := mul_le_mul_of_nonneg_right ha hL.le
    nlinarith
  have hAj := Aj_pos' hS (e j)
  have hprod : 0 ≤ ∏ i ∈ J', Pm.Aj i := Finset.prod_nonneg (fun i _ => (Aj_pos' hS i).le)
  have hU0 : (0 : ℝ) ≤ Pm.U := by positivity
  have h1 : (Pm.u (insert (e j) J') : ℝ) ≤
      Pm.U * (Real.exp (-2 * Pm.L) * Real.exp (-Pm.F J.card * Pm.L) * (Pm.Aj (e j) * ∏ i ∈ J', Pm.Aj i)) := by
    refine hhi.trans (mul_le_mul_of_nonneg_left ?_ hU0)
    exact mul_le_mul_of_nonneg_right hexp (mul_nonneg hAj.le hprod)
  have h3 := mul_le_mul_of_nonneg_left hlo
    (by positivity : (0 : ℝ) ≤ 2 * Real.exp (-2 * Pm.L) * Pm.Aj (e j))
  nlinarith

lemma f_lossT2 (hbn : (c'.n : ℝ) ≤ Pm.c.n) (j : Fin c'.n) :
    Real.exp (-(Pm.F 2 - Pm.K) * Pm.L) * Pm.L * (Pm.z 2 (e j) + Pm.delta 2) ≤
      Pm.delta 1 * Pm.L / (4 * c'.n) := by
  rw [delta_one]
  have hL := L_pos hS
  have hK := hS.K_pos
  have hn := n_pos hS
  have hn2 := n2 hS
  have hzd := lay_zd hS 2 le_rfl hn2 (e j)
  have hρ := rho2_le'' hS
  have hb0 : (0 : ℝ) < c'.n := by have := Fin.pos j; exact_mod_cast this
  have h1 : Real.exp (-(Pm.F 2 - Pm.K) * Pm.L) * Pm.L * (Pm.z 2 (e j) + Pm.delta 2) ≤
      1 / (4 * Pm.K * Pm.L ^ 4 * Pm.c.n ^ 2) * Pm.L * (2 * Pm.K) := by
    have hz0 := lay_z0 hS 2 (by norm_num) hn2 (e j)
    have hd0 := delta_nonneg hS 2 hn2
    exact mul_le_mul (mul_le_mul_of_nonneg_right hρ hL.le) hzd (by linarith) (by positivity)
  have e2 : 1 / (4 * Pm.K * Pm.L ^ 4 * Pm.c.n ^ 2) * Pm.L * (2 * Pm.K) =
      1 / (2 * Pm.L ^ 3 * Pm.c.n ^ 2) := by field_simp; ring
  rw [e2] at h1
  have h2 : 1 / (2 * Pm.L ^ 3 * Pm.c.n ^ 2) ≤ 1 / 8 * Pm.L / (4 * c'.n) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have : (1 : ℝ) ≤ Pm.c.n := by exact_mod_cast hS.n1
    have hL4 : (16 : ℝ) ≤ Pm.L ^ 4 := by
      have := pow_le_pow_left₀ (by norm_num) (show (2 : ℝ) ≤ Pm.L by linarith [hS.L_big]) 4
      norm_num at this; linarith
    have h3 : 4 * (c'.n : ℝ) ≤ 4 * Pm.c.n := by linarith
    have h4 : 4 * (Pm.c.n : ℝ) ≤ Pm.L ^ 4 * Pm.c.n ^ 2 := by nlinarith
    nlinarith
  linarith

lemma f_lossT (hbn : (c'.n : ℝ) ≤ Pm.c.n) (l : ℕ) (h3 : 3 ≤ l) (hlb : l ≤ c'.n) (j : Fin c'.n) :
    2 * Real.exp (-2 * Pm.L) * Pm.L * (Pm.z l (e j) + Pm.delta l) ≤
      Pm.delta (l - 1) * ((l - 1 : ℕ) : ℝ) * Pm.L / (4 * c'.n) := by
  have hL := L_pos hS
  have hK := hS.K_pos
  have hn := n_pos hS
  have hln : l ≤ Pm.c.n := by exact_mod_cast (show (l : ℝ) ≤ Pm.c.n by
    have : (l : ℝ) ≤ c'.n := by exact_mod_cast hlb
    linarith)
  have hzd := lay_zd hS l (by omega) hln (e j)
  have hd1 := (lay_delta hS (l - 1) (by omega) (by omega)).1
  have hb0 : (0 : ℝ) < c'.n := by have := Fin.pos j; exact_mod_cast this
  have hl1 : (2 : ℝ) ≤ ((l - 1 : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ l - 1 by omega)
  have h1 : 2 * Real.exp (-2 * Pm.L) * Pm.L * (Pm.z l (e j) + Pm.delta l) ≤
      2 * Real.exp (-2 * Pm.L) * Pm.L * (2 * Pm.K) :=
    mul_le_mul_of_nonneg_left hzd (by positivity)
  have h3' : 1 ≤ Pm.delta (l - 1) * ((l - 1 : ℕ) : ℝ) * Pm.L := by
    have := mul_le_mul_of_nonneg_right hd1 hL.le
    have e2 : 1 / (2 * Pm.L) * Pm.L = 1 / 2 := by field_simp
    nlinarith
  have h2 : 1 / (4 * (Pm.c.n : ℝ)) ≤ Pm.delta (l - 1) * ((l - 1 : ℕ) : ℝ) * Pm.L / (4 * c'.n) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have h4 : 2 * Real.exp (-2 * Pm.L) * Pm.L * (2 * Pm.K) ≤ 1 / (4 * (Pm.c.n : ℝ)) := by
    have := hS.nKL
    rw [le_div_iff₀ (by positivity)]
    have e2 : 2 * Real.exp (-2 * Pm.L) * Pm.L * (2 * Pm.K) * (4 * Pm.c.n) =
        (16 * Pm.c.n * Pm.K * Pm.L) * Real.exp (-2 * Pm.L) := by ring
    rw [e2]
    have h5 : Real.exp (2 * Pm.L) * Real.exp (-2 * Pm.L) = 1 := by rw [← Real.exp_add]; simp
    have h6 := mul_le_mul_of_nonneg_right this (Real.exp_pos (-2 * Pm.L)).le
    linarith
  linarith

lemma f_lossE1 (hbn : (c'.n : ℝ) ≤ Pm.c.n) (Cerr : ℝ) (hC0 : 0 ≤ Cerr) (hC64 : 64 * Cerr ≤ Pm.L ^ 4) (hCe : Pm.eps * Cerr ≤ 1 / 8)
    (l : ℕ) (h2 : 2 ≤ l) (hlb : l ≤ c'.n) :
    Cerr * Pm.beta l * c'.n ≤ Pm.delta (l - 1) * ((l - 1 : ℕ) : ℝ) / 8 := by
  have hL := L_pos hS
  have hn := n_pos hS
  have hln : l ≤ Pm.c.n := by exact_mod_cast (show (l : ℝ) ≤ Pm.c.n by
    have : (l : ℝ) ≤ c'.n := by exact_mod_cast hlb
    linarith)
  have hl1 : ((l - 1 : ℕ) : ℝ) = l - 1 := by rw [Nat.cast_sub (by omega)]; simp
  rw [hl1]
  have hbeta0 := beta_nonneg hS l h2 hln
  have h0 : Cerr * Pm.beta l * c'.n ≤ Cerr * Pm.beta l * Pm.c.n :=
    mul_le_mul_of_nonneg_left hbn (mul_nonneg hC0 hbeta0)
  refine h0.trans ?_
  have hl1' : (0 : ℝ) ≤ (l : ℝ) - 1 := by
    have : (2 : ℝ) ≤ l := by exact_mod_cast h2
    linarith
  by_cases hl : l ≤ Pm.bstar
  · rw [beta_front hS l hl]
    have hd : Pm.delta (l - 1) = 1 / 8 := by
      by_cases h1 : l - 1 = 1
      · rw [h1]; exact delta_one Pm
      · exact (layer_front Pm (l - 1) (by omega) (by omega)).2
    rw [hd]
    have h3 := mul_le_mul_of_nonneg_left (nbeta_front hS l h2 hl) hC0
    have h4 : Cerr * (((l : ℝ) - 1) / Pm.L ^ 4) ≤ ((l : ℝ) - 1) / 64 := by
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    have e2 : Cerr * Pm.betaF l * Pm.c.n = Cerr * (Pm.betaF l * Pm.c.n) := by ring
    rw [e2]
    have e3 : 1 / 8 * ((l : ℝ) - 1) / 8 = ((l : ℝ) - 1) / 64 := by ring
    rw [e3]
    linarith
  · rw [beta_back hS l (by omega)]
    have hd := delta_nonneg hS (l - 1) (by omega)
    have e2 : Cerr * (Pm.eps * ((l : ℝ) - 1) * Pm.delta (l - 1) / Pm.c.n) * Pm.c.n =
        (Pm.eps * Cerr) * (((l : ℝ) - 1) * Pm.delta (l - 1)) := by field_simp
    rw [e2]
    have := mul_le_mul_of_nonneg_right hCe (mul_nonneg hl1' hd)
    linarith

lemma f_βl (hbn : (c'.n : ℝ) ≤ Pm.c.n) (l : ℕ) (h3 : 3 ≤ l) (hlb : l ≤ c'.n) : Pm.beta l * c'.n ≤ ((l - 1 : ℕ) : ℝ) := by
  have hL := L_pos hS
  have hn := n_pos hS
  have hln : l ≤ Pm.c.n := by exact_mod_cast (show (l : ℝ) ≤ Pm.c.n by
    have : (l : ℝ) ≤ c'.n := by exact_mod_cast hlb
    linarith)
  have hl1 : ((l - 1 : ℕ) : ℝ) = l - 1 := by rw [Nat.cast_sub (by omega)]; simp
  rw [hl1]
  have hl1' : (0 : ℝ) ≤ (l : ℝ) - 1 := by
    have : (3 : ℝ) ≤ l := by exact_mod_cast h3
    linarith
  have hb0 := beta_nonneg hS l (by omega) hln
  have h2 : Pm.beta l * c'.n ≤ Pm.beta l * Pm.c.n := mul_le_mul_of_nonneg_left hbn hb0
  refine h2.trans ?_
  by_cases hl : l ≤ Pm.bstar
  · rw [beta_front hS l hl]
    have h1 := nbeta_front hS l (by omega) hl
    have h3 : ((l : ℝ) - 1) / Pm.L ^ 4 ≤ (l : ℝ) - 1 := by
      rw [div_le_iff₀ (by positivity)]
      have : (1 : ℝ) ≤ Pm.L ^ 4 := one_le_pow₀ (by linarith [hS.L_big])
      nlinarith
    linarith
  · rw [beta_back hS l (by omega)]
    have hd := (lay_delta hS (l - 1) (by omega) (by omega)).2
    have hd0 := delta_nonneg hS (l - 1) (by omega)
    have he := hS.eps1
    have he0 := hS.eps0
    have e2 : Pm.eps * ((l : ℝ) - 1) * Pm.delta (l - 1) / Pm.c.n * Pm.c.n =
        Pm.eps * Pm.delta (l - 1) * ((l : ℝ) - 1) := by field_simp
    rw [e2]
    have : Pm.eps * Pm.delta (l - 1) ≤ 1 := by nlinarith
    exact mul_le_of_le_one_left hl1' this

lemma f_nρ (hbn : (c'.n : ℝ) ≤ Pm.c.n) : (c'.n : ℝ) * (2 * Real.exp (-2 * Pm.L)) ≤ 1 / 4 := by
  have hL := L_pos hS
  have hK := hS.K_pos
  have h1 := hS.nKL
  have hKL : 1 ≤ Pm.K * Pm.L := by nlinarith [K30 hS, hS.L_big]
  have hn := n_pos hS
  have h2 : 8 * (Pm.c.n : ℝ) ≤ Real.exp (2 * Pm.L) := by nlinarith
  have h5 : Real.exp (2 * Pm.L) * Real.exp (-2 * Pm.L) = 1 := by rw [← Real.exp_add]; simp
  have h6 : (c'.n : ℝ) * (2 * Real.exp (-2 * Pm.L)) ≤ Pm.c.n * (2 * Real.exp (-2 * Pm.L)) :=
    mul_le_mul_of_nonneg_right hbn (by positivity)
  have h7 := mul_le_mul_of_nonneg_right h2 (Real.exp_pos (-2 * Pm.L)).le
  linarith

lemma f_W1 (hbn : (c'.n : ℝ) ≤ Pm.c.n) : (c'.n : ℝ) / Real.exp (Pm.D - Pm.E) ≤ 1 / 4 := by
  have := hS.nDE
  rw [div_le_div_iff₀ (Real.exp_pos _) (by norm_num)]
  linarith

lemma f_W2 (hbn : (c'.n : ℝ) ≤ Pm.c.n) : 3 * (c'.n : ℝ) ^ 2 * Real.exp (-(Pm.F 2 - Pm.K) * Pm.L) / Real.exp (Pm.D - Pm.E) ≤ 1 / 4 := by
  have hL := L_pos hS
  have hK := hS.K_pos
  have hn := n_pos hS
  rw [div_le_div_iff₀ (Real.exp_pos _) (by norm_num)]
  have hb2 : (c'.n : ℝ) ^ 2 ≤ (Pm.c.n : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hbn 2
  have h1 : 3 * (c'.n : ℝ) ^ 2 * Real.exp (-(Pm.F 2 - Pm.K) * Pm.L) ≤
      3 * (Pm.c.n : ℝ) ^ 2 * (1 / (4 * Pm.K * Pm.L ^ 4 * Pm.c.n ^ 2)) :=
    mul_le_mul (by linarith) (rho2_le'' hS) (Real.exp_pos _).le (by positivity)
  have e2 : 3 * (Pm.c.n : ℝ) ^ 2 * (1 / (4 * Pm.K * Pm.L ^ 4 * Pm.c.n ^ 2)) = 3 / (4 * Pm.K * Pm.L ^ 4) := by
    field_simp
  rw [e2] at h1
  have h2 : 3 / (4 * Pm.K * Pm.L ^ 4) ≤ 1 := by
    rw [div_le_one (by positivity)]
    have : (1 : ℝ) ≤ Pm.L ^ 4 := one_le_pow₀ (by linarith [hS.L_big])
    nlinarith [K30 hS]
  have := hS.nDE
  have : (1 : ℝ) ≤ Pm.c.n := by exact_mod_cast hS.n1
  linarith

lemma f_E2 (hbn : (c'.n : ℝ) ≤ Pm.c.n) (Cerr : ℝ) (hC0 : 0 ≤ Cerr) (hC64 : 64 * Cerr ≤ Pm.L ^ 4) :
    2 * Cerr * (Pm.beta 2 * c'.n * c'.n + 3 * (c'.n : ℝ) ^ 2 * Real.exp (-(Pm.F 2 - Pm.K) * Pm.L)) /
      Real.exp (Pm.D - Pm.E) ≤ 1 / (16 * Pm.Q) := by
  have hL := L_pos hS
  have hK := hS.K_pos
  have hn := n_pos hS
  have hE0 := hS.E0
  rw [beta_front hS 2 (by have := hS.bs8; omega), betaF2_eq hS]
  have hb2 : (c'.n : ℝ) ^ 2 ≤ (Pm.c.n : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hbn 2
  have h1 : Real.exp (-2 * Pm.E) / (Pm.L ^ 4 * Pm.c.n ^ 2) * c'.n * c'.n ≤
      Real.exp (-2 * Pm.E) / Pm.L ^ 4 := by
    have e2 : Real.exp (-2 * Pm.E) / (Pm.L ^ 4 * Pm.c.n ^ 2) * c'.n * c'.n =
        Real.exp (-2 * Pm.E) / Pm.L ^ 4 * ((c'.n : ℝ) ^ 2 / (Pm.c.n : ℝ) ^ 2) := by field_simp
    rw [e2]
    have : (c'.n : ℝ) ^ 2 / (Pm.c.n : ℝ) ^ 2 ≤ 1 := by rw [div_le_one (by positivity)]; exact hb2
    have : 0 ≤ Real.exp (-2 * Pm.E) / Pm.L ^ 4 := by positivity
    exact mul_le_of_le_one_right this (by assumption)
  have h2 : 3 * (c'.n : ℝ) ^ 2 * Real.exp (-(Pm.F 2 - Pm.K) * Pm.L) ≤ Real.exp (-2 * Pm.E) / Pm.L ^ 4 := by
    have h3 : 3 * (c'.n : ℝ) ^ 2 * Real.exp (-(Pm.F 2 - Pm.K) * Pm.L) ≤
        3 * (Pm.c.n : ℝ) ^ 2 * (Real.exp (-2 * Pm.E) / (4 * Pm.K * Pm.L ^ 4 * Pm.c.n ^ 2)) :=
      mul_le_mul (by linarith) (rho2_le' hS) (Real.exp_pos _).le (by positivity)
    have e2 : 3 * (Pm.c.n : ℝ) ^ 2 * (Real.exp (-2 * Pm.E) / (4 * Pm.K * Pm.L ^ 4 * Pm.c.n ^ 2)) =
        Real.exp (-2 * Pm.E) / Pm.L ^ 4 * (3 / (4 * Pm.K)) := by field_simp
    rw [e2] at h3
    have : 3 / (4 * Pm.K) ≤ 1 := by rw [div_le_one (by positivity)]; linarith [K30 hS]
    have : 0 ≤ Real.exp (-2 * Pm.E) / Pm.L ^ 4 := by positivity
    have := mul_le_of_le_one_right this (by assumption : 3 / (4 * Pm.K) ≤ 1)
    linarith
  have hQ : Real.exp (Pm.D - Pm.E) = Pm.Q * Real.exp (-Pm.E) := by
    unfold PX.Q; rw [← Real.exp_add]; ring_nf
  have hQ0 : 0 < Pm.Q := by unfold PX.Q; positivity
  rw [hQ, div_le_div_iff₀ (by positivity) (by positivity)]
  have hE2 : Real.exp (-2 * Pm.E) = Real.exp (-Pm.E) * Real.exp (-Pm.E) := by
    rw [← Real.exp_add]; ring_nf
  have hEe : Real.exp (-Pm.E) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have hsum : Real.exp (-2 * Pm.E) / (Pm.L ^ 4 * Pm.c.n ^ 2) * c'.n * c'.n +
      3 * (c'.n : ℝ) ^ 2 * Real.exp (-(Pm.F 2 - Pm.K) * Pm.L) ≤ 2 * (Real.exp (-2 * Pm.E) / Pm.L ^ 4) := by
    linarith
  have hL4 : 0 < Pm.L ^ 4 := by positivity
  have key : 2 * Cerr * (2 * (Real.exp (-2 * Pm.E) / Pm.L ^ 4)) * (16 * Pm.Q) ≤
      1 * (Pm.Q * Real.exp (-Pm.E)) := by
    rw [hE2]
    have e2 : 2 * Cerr * (2 * (Real.exp (-Pm.E) * Real.exp (-Pm.E) / Pm.L ^ 4)) * (16 * Pm.Q) =
        (64 * Cerr / Pm.L ^ 4) * Real.exp (-Pm.E) * (Pm.Q * Real.exp (-Pm.E)) := by
      field_simp; ring
    rw [e2]
    have h1' : 64 * Cerr / Pm.L ^ 4 ≤ 1 := by rw [div_le_one hL4]; exact hC64
    have h0 : 0 ≤ 64 * Cerr / Pm.L ^ 4 := by positivity
    have h3 : (64 * Cerr / Pm.L ^ 4) * Real.exp (-Pm.E) ≤ 1 := by
      have := mul_le_mul h1' hEe (Real.exp_pos _).le (by norm_num)
      linarith
    have hp : 0 ≤ Pm.Q * Real.exp (-Pm.E) := by positivity
    have := mul_le_mul_of_nonneg_right h3 hp
    linarith
  have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsum (by linarith : (0 : ℝ) ≤ 2 * Cerr))
    (by positivity : (0 : ℝ) ≤ 16 * Pm.Q)
  linarith

include hp hk in
/-- `BlkHyp` for the sub-configuration -/
theorem blkhyp (Cerr : ℝ) (hC0 : 0 ≤ Cerr) (hC64 : 64 * Cerr ≤ Pm.L ^ 4)
    (hCe : Pm.eps * Cerr ≤ 1 / 8) :
    BlkHyp c' (fun I => (Pm.u (I.map e) : ℝ)) (fun l j => Pm.z l (e j)) Pm.delta Pm.beta Pm.L Pm.Q Cerr
      (Real.exp (-(Pm.F 2 - Pm.K) * Pm.L)) (2 * Real.exp (-2 * Pm.L)) (Real.exp (Pm.D - Pm.E)) := by
  have hbn := n_e hS c' e
  have hle : ∀ l : ℕ, l ≤ c'.n → l ≤ Pm.c.n := fun l hl => by
    have : (l : ℝ) ≤ Pm.c.n := le_trans (by exact_mod_cast hl) hbn
    exact_mod_cast this
  exact
    { m_pos := fun I => u_pos hS _
      m_single := fun j => by
        simp only [Finset.map_singleton, Finset.map_empty]
        rw [u_small hS _ (by simp), u_small hS _ (by simp)]
      A_le := fun j => by rw [Aj_e hS c' e hp hk]; exact Aj_le hS (e j)
      A_ge := fun j => by rw [Aj_e hS c' e hp hk]; exact Aj_ge hS (e j)
      Amin_pos := Real.exp_pos _
      z_nonneg := fun l h1 hlb j => lay_z0 hS l h1 (hle l hlb) _
      δ_nonneg := fun l hl => delta_nonneg hS l (hle l hl)
      β2_nonneg := beta_nonneg hS 2 le_rfl (n2 hS)
      β_nonneg := fun l h2 hlb => beta_nonneg hS l h2 (hle l hlb)
      Cerr_nonneg := hC0
      L_pos := L_pos hS
      L_le_Q := by
        unfold PX.Q PX.D
        have h1 := Real.add_one_le_exp Pm.L
        have h2 : Real.exp Pm.L ≤ Real.exp (Pm.K * Pm.L) :=
          Real.exp_le_exp.2 (by nlinarith [K30 hS, L_pos hS])
        linarith
      ρ₂_nonneg := (Real.exp_pos _).le
      ρ_nonneg := by positivity
      z15a := fun j => f_z15a hS c' e hp hk j
      z15b := fun I hI => f_z15b hS c' e hp hk I hI
      δL := fun l h1 hlb => lay_dL hS l h1 (hle l hlb)
      rat2 := fun i j hij => f_rat2 hS c' e hp hk i j hij
      rat := fun J hJ j hj => f_rat hS c' e hp hk J hJ j hj
      lossT2 := fun j => f_lossT2 hS c' e hbn j
      lossT := fun l h3 hlb j => f_lossT hS c' e hbn l h3 hlb j
      lossE1 := fun l h2 hlb => f_lossE1 hS c' hbn Cerr hC0 hC64 hCe l h2 hlb
      βl := fun l h3 hlb => f_βl hS c' hbn l h3 hlb
      nρ := f_nρ hS c' hbn
      W1 := f_W1 hS c' hbn
      W2 := f_W2 hS c' hbn
      E2 := f_E2 hS c' hbn Cerr hC0 hC64 }

end SpherePack.X.EntXAux
