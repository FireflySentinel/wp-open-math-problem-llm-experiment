import SpherePack.EntXHyp

/-!
# `BlkHyp` for a sub-configuration `c'` embedded in `Pm.c` (a prefix)

`ρ₂ = e^{-a_2 L}`, `ρ = 2 e^{-2L}`, `A_min = e^{D - ϖ}`; the layer facts come from Lemma 7.3 (`RecX`, via `EntXLayer`).
-/

open Finset Real

set_option linter.unusedSectionVars false

noncomputable section
namespace SpherePack.X.EntXAux

variable {Pm : PX} (hR : Pm.RecHyp) (hS : Sz Pm)
include hR hS

lemma beta2_eq : Pm.beta 2 = Real.exp (-(4 * Pm.L) - 2 * Pm.E) := by
  rw [PX.beta_front Pm 2 (by have := bstar_ge hR; omega)]
  unfold PX.betaF
  simp

/-- Lemma 7.4 at `l = 2`: `e^{-a_2 L} ≤ β_2/(2K)` -/
lemma rho2_le : Real.exp (-(Pm.F 2 - Pm.K) * Pm.L) ≤ Pm.beta 2 / (2 * Pm.K) := by
  have hL := L_pos hR
  have hK := K_pos hR
  have hb2 : 2 ≤ Pm.bstar := by have := bstar_ge hR; omega
  have hb := beta_pos_front 2 hb2
  have h1 := hR.front_ratio 2 le_rfl hb2 ⟨0, hR.n1⟩
  have hsL : 0 ≤ (Pm.s 2 ⟨0, hR.n1⟩ : ℝ) * Pm.Lj ⟨0, hR.n1⟩ :=
    mul_nonneg (Nat.cast_nonneg _) (by linarith [(hR.Lj ⟨0, hR.n1⟩).1])
  have ha : Pm.aL 2 = Pm.F 2 - Pm.K := rfl
  rw [ha] at h1
  have e : -(Pm.F 2 - Pm.K) * Pm.L = -((Pm.F 2 - Pm.K) * Pm.L) := by ring
  have h2 : Real.exp (-(Pm.F 2 - Pm.K) * Pm.L) ≤ Real.exp (-Real.log (2 * Pm.K / Pm.beta 2)) := by
    rw [e]; exact Real.exp_le_exp.2 (by linarith)
  rwa [Real.exp_neg, Real.exp_log (by positivity), inv_div] at h2

/-- `e^{-a_2 L} ≤ β_2 ≤ e^{-4L}` -/
lemma rho2_le_beta : Real.exp (-(Pm.F 2 - Pm.K) * Pm.L) ≤ Pm.beta 2 := by
  have hK := K_big hR
  have hb := (beta_pos_front 2 (by have := bstar_ge hR; omega : 2 ≤ Pm.bstar)).le
  exact (rho2_le hR hS).trans (div_le_self hb (by linarith))

lemma beta2_le : Pm.beta 2 ≤ Real.exp (-(4 * Pm.L)) := by
  rw [beta2_eq hR hS]
  apply Real.exp_le_exp.2
  linarith [hR.E0]

lemma K30 : 30 ≤ Pm.K := by linarith [K_big hR]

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
  rw [Aj_e hR hS c' e hp hk, PX.delta_one, PX.z_one]
  have hL := L_pos hR
  have hA := Aj_pos' hR hS (e j)
  have hp0 : (0 : ℝ) < Pm.c.p (e j) := by exact_mod_cast (Pm.c.prime _).pos
  have hlog : Real.log (Pm.Aj (e j)) ≤ Pm.c.k (e j) * Pm.Lj (e j) := by
    have : Pm.Aj (e j) ≤ (Pm.c.p (e j) : ℝ) ^ (Pm.c.k (e j)) := by unfold PX.Aj; linarith
    calc Real.log (Pm.Aj (e j)) ≤ Real.log ((Pm.c.p (e j) : ℝ) ^ (Pm.c.k (e j))) :=
          Real.log_le_log hA this
      _ = _ := by rw [Real.log_pow]; rfl
  rw [Real.log_mul (by norm_num) hA.ne']
  have hl2 : Real.log 2 ≤ Pm.L / 8 := by have := Real.log_two_lt_d9; linarith [hR.L_big]
  have e2 : Pm.L * (Pm.c.k (e j) * Pm.Lj (e j) / Pm.L + 1 / 4) =
      Pm.c.k (e j) * Pm.Lj (e j) + Pm.L / 4 := by field_simp
  rw [e2]
  linarith

include hp hk in
lemma f_z15b (I : Finset (Fin c'.n)) (hI : 2 ≤ I.card) :
    Real.log (2 * (Pm.u ((∅ : Finset (Fin c'.n)).map e) : ℝ) * (∏ j ∈ I, Aj c' j) /
        (Pm.u (I.map e) : ℝ)) + Pm.delta I.card * I.card * Pm.L ≤
      Pm.L * ∑ j ∈ I, Pm.z I.card (e j) := by
  have hL := L_pos hR
  set I' := I.map e with hI'
  have hc' : I'.card = I.card := Finset.card_map _
  have hp' : ∏ j ∈ I, Aj c' j = ∏ j ∈ I', Pm.Aj j := by
    rw [hI', Finset.prod_map]; exact Finset.prod_congr rfl (fun j _ => Aj_e hR hS c' e hp hk j)
  rw [Finset.map_empty, u_small hR hS _ (by simp), hp']
  obtain ⟨hlo, -⟩ := u_big hR hS I' (by rw [hc']; exact hI)
  have hln : I.card ≤ Pm.c.n := by
    have := Finset.card_le_univ I'; rwa [Fintype.card_fin, hc'] at this
  have hprod : 0 < ∏ j ∈ I', Pm.Aj j := Finset.prod_pos (fun j _ => Aj_pos' hR hS j)
  have hu := u_pos hR hS I'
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
      fun j _ => lay_z hR I.card hI hln _
    have := Finset.sum_le_sum h1
    rw [Finset.sum_const, nsmul_eq_mul] at this
    have hc0 : (0 : ℝ) < I.card := by exact_mod_cast (show 0 < I.card by omega)
    have e2 : (I.card : ℝ) * (Pm.F I.card / I.card + 4 * Pm.delta I.card) =
        Pm.F I.card + 4 * Pm.delta I.card * I.card := by field_simp
    linarith
  have hdL := lay_dL hR I.card (by omega) hln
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
  rw [Finset.map_insert, Finset.map_singleton, u_small hR hS {e i} (by simp), Aj_e hR hS c' e hp hk]
  have hij' : e j ∉ ({e i} : Finset (Fin Pm.c.n)) := by
    simp only [Finset.mem_singleton]
    intro h; exact hij (e.injective h).symm
  have hc2 : (insert (e j) {e i} : Finset (Fin Pm.c.n)).card = 2 := by
    rw [Finset.card_insert_of_notMem hij', Finset.card_singleton]
  obtain ⟨-, hhi⟩ := u_big hR hS (insert (e j) {e i}) (by rw [hc2])
  unfold yI at hhi
  rw [hc2, Finset.prod_insert hij', Finset.prod_singleton] at hhi
  have hAi := Aj_le hR hS (e i)
  have hAj := Aj_pos' hR hS (e j)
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
  have hL := L_pos hR
  rw [Finset.map_insert, Aj_e hR hS c' e hp hk]
  set J' := J.map e with hJ'
  have hjJ : e j ∉ J' := by
    rw [hJ', Finset.mem_map]; rintro ⟨x, hx, h⟩
    exact hj (e.injective h ▸ hx)
  have hcJ : J'.card = J.card := Finset.card_map _
  have hci : (insert (e j) J').card = J.card + 1 := by rw [Finset.card_insert_of_notMem hjJ, hcJ]
  have hcn : J.card + 1 ≤ Pm.c.n := by
    have := Finset.card_le_univ (insert (e j) J'); rwa [Fintype.card_fin, hci] at this
  obtain ⟨-, hhi⟩ := u_big hR hS (insert (e j) J') (by rw [hci]; omega)
  obtain ⟨hlo, -⟩ := u_big hR hS J' (by rw [hcJ]; exact hJ)
  unfold yI at hhi hlo
  rw [hci, Finset.prod_insert hjJ] at hhi
  rw [hcJ] at hlo
  have ha := lay_a hR (J.card + 1) (by omega) hcn
  rw [show J.card + 1 - 1 = J.card by omega] at ha
  have hexp : Real.exp (-Pm.F (J.card + 1) * Pm.L) ≤
      Real.exp (-2 * Pm.L) * Real.exp (-Pm.F J.card * Pm.L) := by
    rw [← Real.exp_add]; apply Real.exp_le_exp.2
    have := mul_le_mul_of_nonneg_right ha hL.le
    nlinarith
  have hAj := Aj_pos' hR hS (e j)
  have hprod : 0 ≤ ∏ i ∈ J', Pm.Aj i := Finset.prod_nonneg (fun i _ => (Aj_pos' hR hS i).le)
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
  rw [PX.delta_one]
  have hL := L_pos hR
  have hK := K_pos hR
  have hn := n_pos hR
  have hn2 := n_ge_two hR
  have hzd := lay_zd hR 2 le_rfl hn2 (e j)
  have hz0 := lay_z0 hR 2 (by norm_num) hn2 (e j)
  have hd0 := delta_nonneg hR 2 hn2
  have hb0 : (0 : ℝ) < c'.n := by have := Fin.pos j; exact_mod_cast this
  have hρ' : Real.exp (-(Pm.F 2 - Pm.K) * Pm.L) ≤ Real.exp (-(4 * Pm.L)) / (2 * Pm.K) :=
    (rho2_le hR hS).trans (div_le_div_of_nonneg_right (beta2_le hR hS) (by positivity))
  have h1 : Real.exp (-(Pm.F 2 - Pm.K) * Pm.L) * Pm.L * (Pm.z 2 (e j) + Pm.delta 2) ≤
      Real.exp (-(4 * Pm.L)) / (2 * Pm.K) * Pm.L * (2 * Pm.K) :=
    mul_le_mul (mul_le_mul_of_nonneg_right hρ' hL.le) hzd (by linarith) (by positivity)
  have e2 : Real.exp (-(4 * Pm.L)) / (2 * Pm.K) * Pm.L * (2 * Pm.K) = Pm.L * Real.exp (-(4 * Pm.L)) := by
    field_simp
  rw [e2] at h1
  have hq := nq hR hS
  have hL4 : (1 : ℝ) ≤ Pm.L ^ 4 := one_le_pow₀ (by linarith [hR.L_big])
  have hq1 : 1 / (256 * Pm.L ^ 4) ≤ 1 / 32 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hq' : Real.exp (-(4 * Pm.L)) ≤ 1 / (32 * c'.n) := by
    rw [le_div_iff₀ (by positivity)]
    have : (c'.n : ℝ) * Real.exp (-(4 * Pm.L)) ≤ Pm.c.n * Real.exp (-(4 * Pm.L)) :=
      mul_le_mul_of_nonneg_right hbn (Real.exp_pos _).le
    linarith
  have h2 : Pm.L * Real.exp (-(4 * Pm.L)) ≤ 1 / 8 * Pm.L / (4 * c'.n) := by
    have e3 : 1 / 8 * Pm.L / (4 * c'.n) = Pm.L * (1 / (32 * c'.n)) := by field_simp; ring
    rw [e3]
    exact mul_le_mul_of_nonneg_left hq' hL.le
  linarith

lemma f_lossT (hbn : (c'.n : ℝ) ≤ Pm.c.n) (l : ℕ) (h3 : 3 ≤ l) (hlb : l ≤ c'.n) (j : Fin c'.n) :
    2 * Real.exp (-2 * Pm.L) * Pm.L * (Pm.z l (e j) + Pm.delta l) ≤
      Pm.delta (l - 1) * ((l - 1 : ℕ) : ℝ) * Pm.L / (4 * c'.n) := by
  have hL := L_pos hR
  have hK := K_pos hR
  have hn := n_pos hR
  have hln : l ≤ Pm.c.n := by exact_mod_cast (show (l : ℝ) ≤ Pm.c.n by
    have : (l : ℝ) ≤ c'.n := by exact_mod_cast hlb
    linarith)
  have hzd := lay_zd hR l (by omega) hln (e j)
  have hd1 := (lay_delta hR (l - 1) (by omega) (by omega)).1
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

lemma f_lossE1 (hbn : (c'.n : ℝ) ≤ Pm.c.n) (Cerr : ℝ) (hC0 : 0 ≤ Cerr) (hC64 : 64 * Cerr ≤ Pm.L ^ 4)
    (hCe : Pm.eps * Cerr ≤ 1 / 8) (l : ℕ) (h2 : 2 ≤ l) (hlb : l ≤ c'.n) :
    Cerr * Pm.beta l * c'.n ≤ Pm.delta (l - 1) * ((l - 1 : ℕ) : ℝ) / 8 := by
  have hL := L_pos hR
  have hn := n_pos hR
  have hln : l ≤ Pm.c.n := by exact_mod_cast (show (l : ℝ) ≤ Pm.c.n by
    have : (l : ℝ) ≤ c'.n := by exact_mod_cast hlb
    linarith)
  have hl1 : ((l - 1 : ℕ) : ℝ) = l - 1 := by rw [Nat.cast_sub (by omega)]; simp
  rw [hl1]
  have hbeta0 := beta_nonneg hR l h2 hln
  have h0 : Cerr * Pm.beta l * c'.n ≤ Cerr * Pm.beta l * Pm.c.n :=
    mul_le_mul_of_nonneg_left hbn (mul_nonneg hC0 hbeta0)
  refine h0.trans ?_
  have hl1' : (1 : ℝ) ≤ (l : ℝ) - 1 := by
    have : (2 : ℝ) ≤ l := by exact_mod_cast h2
    linarith
  by_cases hl : l ≤ Pm.bstar
  · rw [delta_front (l - 1) (by omega) (by omega)]
    have h3 := mul_le_mul_of_nonneg_left (nbeta_front hR hS l hl) hC0
    have hL4 : 0 ≤ Pm.L ^ 4 := by positivity
    have h4 : Cerr * (1 / (256 * Pm.L ^ 4)) ≤ ((l : ℝ) - 1) / 64 := by
      rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith [mul_le_mul_of_nonneg_right hl1' hL4]
    have e2 : Cerr * Pm.beta l * Pm.c.n = Cerr * (Pm.beta l * Pm.c.n) := by ring
    rw [e2]
    have e3 : 1 / 8 * ((l : ℝ) - 1) / 8 = ((l : ℝ) - 1) / 64 := by ring
    rw [e3]
    linarith
  · rw [PX.beta_back Pm l (by omega)]
    unfold PX.betaB
    have hd := delta_nonneg hR (l - 1) (by omega)
    have e2 : Cerr * (Pm.eps * ((l : ℝ) - 1) * Pm.delta (l - 1) / Pm.c.n) * Pm.c.n =
        (Pm.eps * Cerr) * (((l : ℝ) - 1) * Pm.delta (l - 1)) := by field_simp
    rw [e2]
    have := mul_le_mul_of_nonneg_right hCe (mul_nonneg (by linarith : (0 : ℝ) ≤ (l : ℝ) - 1) hd)
    linarith

lemma f_βl (hbn : (c'.n : ℝ) ≤ Pm.c.n) (l : ℕ) (h3 : 3 ≤ l) (hlb : l ≤ c'.n) :
    Pm.beta l * c'.n ≤ ((l - 1 : ℕ) : ℝ) := by
  have hL := L_pos hR
  have hn := n_pos hR
  have hln : l ≤ Pm.c.n := by exact_mod_cast (show (l : ℝ) ≤ Pm.c.n by
    have : (l : ℝ) ≤ c'.n := by exact_mod_cast hlb
    linarith)
  have hl1 : ((l - 1 : ℕ) : ℝ) = l - 1 := by rw [Nat.cast_sub (by omega)]; simp
  rw [hl1]
  have hl1' : (2 : ℝ) ≤ (l : ℝ) - 1 := by
    have : (3 : ℝ) ≤ l := by exact_mod_cast h3
    linarith
  have hb0 := beta_nonneg hR l (by omega) hln
  have h2 : Pm.beta l * c'.n ≤ Pm.beta l * Pm.c.n := mul_le_mul_of_nonneg_left hbn hb0
  refine h2.trans ?_
  by_cases hl : l ≤ Pm.bstar
  · have h1 := nbeta_front hR hS l hl
    have h4 : 1 / (256 * Pm.L ^ 4) ≤ 1 := by
      rw [div_le_one (by positivity)]
      have : (1 : ℝ) ≤ Pm.L ^ 4 := one_le_pow₀ (by linarith [hR.L_big])
      linarith
    linarith
  · rw [PX.beta_back Pm l (by omega)]
    unfold PX.betaB
    have hd := (lay_delta hR (l - 1) (by omega) (by omega)).2
    have hd0 := delta_nonneg hR (l - 1) (by omega)
    have he := hR.eps1
    have he0 := hR.eps0
    have e2 : Pm.eps * ((l : ℝ) - 1) * Pm.delta (l - 1) / Pm.c.n * Pm.c.n =
        Pm.eps * Pm.delta (l - 1) * ((l : ℝ) - 1) := by field_simp
    rw [e2]
    have : Pm.eps * Pm.delta (l - 1) ≤ 1 := by nlinarith
    exact mul_le_of_le_one_left (by linarith) this

lemma f_nρ (hbn : (c'.n : ℝ) ≤ Pm.c.n) : (c'.n : ℝ) * (2 * Real.exp (-2 * Pm.L)) ≤ 1 / 4 := by
  have hL := L_pos hR
  have hK := K_pos hR
  have h1 := hS.nKL
  have hKL : 1 ≤ Pm.K * Pm.L := by nlinarith [K30 hR hS, hR.L_big]
  have hn := n_pos hR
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

lemma f_W2 (hbn : (c'.n : ℝ) ≤ Pm.c.n) :
    3 * (c'.n : ℝ) ^ 2 * Real.exp (-(Pm.F 2 - Pm.K) * Pm.L) / Real.exp (Pm.D - Pm.E) ≤ 1 / 4 := by
  have hL := L_pos hR
  have hn := n_pos hR
  rw [div_le_div_iff₀ (Real.exp_pos _) (by norm_num)]
  have hρ := (rho2_le_beta hR hS).trans (beta2_le hR hS)
  have hb2 : (c'.n : ℝ) ^ 2 ≤ (Pm.c.n : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hbn 2
  have h1 : (c'.n : ℝ) ^ 2 * Real.exp (-(Pm.F 2 - Pm.K) * Pm.L) ≤
      (Pm.c.n : ℝ) ^ 2 * Real.exp (-(4 * Pm.L)) :=
    mul_le_mul hb2 hρ (Real.exp_pos _).le (by positivity)
  have h2 := n2q hR hS
  have h3 : 1 / (256 * Pm.L ^ 4) ≤ 1 / 256 := by
    apply div_le_div_of_nonneg_left (by norm_num) (by norm_num)
    have : (1 : ℝ) ≤ Pm.L ^ 4 := one_le_pow₀ (by linarith [hR.L_big])
    linarith
  have := hS.nDE
  have : (1 : ℝ) ≤ Pm.c.n := by exact_mod_cast hR.n1
  linarith

lemma f_E2 (hbn : (c'.n : ℝ) ≤ Pm.c.n) (Cerr : ℝ) (hC0 : 0 ≤ Cerr) (hC64 : 64 * Cerr ≤ Pm.L ^ 4) :
    2 * Cerr * (Pm.beta 2 * c'.n * c'.n + 3 * (c'.n : ℝ) ^ 2 * Real.exp (-(Pm.F 2 - Pm.K) * Pm.L)) /
      Real.exp (Pm.D - Pm.E) ≤ 1 / (16 * Pm.Q) := by
  have hL := L_pos hR
  have hE0 := hR.E0
  have hb0 : 0 ≤ Pm.beta 2 := (beta_pos_front 2 (by have := bstar_ge hR; omega)).le
  have hρ := rho2_le_beta hR hS
  have hb2 : (c'.n : ℝ) ^ 2 ≤ (Pm.c.n : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hbn 2
  -- the bracket is at most `4 n² β₂`
  have hsum : Pm.beta 2 * c'.n * c'.n + 3 * (c'.n : ℝ) ^ 2 * Real.exp (-(Pm.F 2 - Pm.K) * Pm.L) ≤
      4 * ((Pm.c.n : ℝ) ^ 2 * Pm.beta 2) := by
    have h1 : Pm.beta 2 * c'.n * c'.n = (c'.n : ℝ) ^ 2 * Pm.beta 2 := by ring
    have h2 : (c'.n : ℝ) ^ 2 * Pm.beta 2 ≤ (Pm.c.n : ℝ) ^ 2 * Pm.beta 2 :=
      mul_le_mul_of_nonneg_right hb2 hb0
    have h3 : (c'.n : ℝ) ^ 2 * Real.exp (-(Pm.F 2 - Pm.K) * Pm.L) ≤ (Pm.c.n : ℝ) ^ 2 * Pm.beta 2 :=
      mul_le_mul hb2 hρ (Real.exp_pos _).le (by positivity)
    rw [h1]; linarith
  set x := Real.exp (-Pm.E) with hx
  have hx0 : 0 < x := Real.exp_pos _
  have hx1 : x ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  -- `n² β₂ = n² e^{-4L} e^{-2ϖ} ≤ x²/(256 L⁴)`
  have hnb : (Pm.c.n : ℝ) ^ 2 * Pm.beta 2 ≤ 1 / (256 * Pm.L ^ 4) * (x * x) := by
    rw [beta2_eq hR hS]
    have e : Real.exp (-(4 * Pm.L) - 2 * Pm.E) = Real.exp (-(4 * Pm.L)) * (x * x) := by
      rw [hx, ← Real.exp_add, ← Real.exp_add]; ring_nf
    rw [e]
    have := mul_le_mul_of_nonneg_right (n2q hR hS) (by positivity : (0 : ℝ) ≤ x * x)
    have e2 : (Pm.c.n : ℝ) ^ 2 * (Real.exp (-(4 * Pm.L)) * (x * x)) =
        (Pm.c.n : ℝ) ^ 2 * Real.exp (-(4 * Pm.L)) * (x * x) := by ring
    rw [e2]; exact this
  set S := Pm.beta 2 * c'.n * c'.n + 3 * (c'.n : ℝ) ^ 2 * Real.exp (-(Pm.F 2 - Pm.K) * Pm.L) with hS'
  have hQ : Real.exp (Pm.D - Pm.E) = Pm.Q * x := by
    unfold PX.Q; rw [hx, ← Real.exp_add]; ring_nf
  have hQ0 : 0 < Pm.Q := by unfold PX.Q; positivity
  have hL4 : 0 < Pm.L ^ 4 := by positivity
  have key : 32 * (Cerr * S) ≤ x := by
    have h1 : Cerr * S ≤ Cerr * (4 * (1 / (256 * Pm.L ^ 4) * (x * x))) :=
      mul_le_mul_of_nonneg_left (hsum.trans (by linarith)) hC0
    have e3 : Cerr * (4 * (1 / (256 * Pm.L ^ 4) * (x * x))) = Cerr * (x * x) / (64 * Pm.L ^ 4) := by
      field_simp; ring
    rw [e3] at h1
    have h2 : Cerr * (x * x) / (64 * Pm.L ^ 4) ≤ x * x / 4096 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have := mul_le_mul_of_nonneg_right hC64 (by positivity : (0 : ℝ) ≤ x * x)
      nlinarith
    have hxx : x * x ≤ x := by nlinarith
    linarith
  rw [hQ, div_le_div_iff₀ (by positivity) (by positivity)]
  have := mul_le_mul_of_nonneg_left key hQ0.le
  nlinarith

include hp hk in
/-- `BlkHyp` for the sub-configuration -/
theorem blkhyp (Cerr : ℝ) (hC0 : 0 ≤ Cerr) (hC64 : 64 * Cerr ≤ Pm.L ^ 4)
    (hCe : Pm.eps * Cerr ≤ 1 / 8) :
    BlkHyp c' (fun I => (Pm.u (I.map e) : ℝ)) (fun l j => Pm.z l (e j)) Pm.delta Pm.beta Pm.L Pm.Q Cerr
      (Real.exp (-(Pm.F 2 - Pm.K) * Pm.L)) (2 * Real.exp (-2 * Pm.L)) (Real.exp (Pm.D - Pm.E)) := by
  have hbn := n_e hR hS c' e
  have hle : ∀ l : ℕ, l ≤ c'.n → l ≤ Pm.c.n := fun l hl => by
    have : (l : ℝ) ≤ Pm.c.n := le_trans (by exact_mod_cast hl) hbn
    exact_mod_cast this
  exact
    { m_pos := fun I => u_pos hR hS _
      m_single := fun j => by
        simp only [Finset.map_singleton, Finset.map_empty]
        rw [u_small hR hS _ (by simp), u_small hR hS _ (by simp)]
      A_le := fun j => by rw [Aj_e hR hS c' e hp hk]; exact Aj_le hR hS (e j)
      A_ge := fun j => by rw [Aj_e hR hS c' e hp hk]; exact Aj_ge hR hS (e j)
      Amin_pos := Real.exp_pos _
      z_nonneg := fun l h1 hlb j => lay_z0 hR l h1 (hle l hlb) _
      δ_nonneg := fun l hl => delta_nonneg hR l (hle l hl)
      β2_nonneg := beta_nonneg hR 2 le_rfl (n_ge_two hR)
      β_nonneg := fun l h2 hlb => beta_nonneg hR l h2 (hle l hlb)
      Cerr_nonneg := hC0
      L_pos := L_pos hR
      L_le_Q := by
        unfold PX.Q PX.D
        have h1 := Real.add_one_le_exp Pm.L
        have h2 : Real.exp Pm.L ≤ Real.exp (Pm.K * Pm.L) :=
          Real.exp_le_exp.2 (by nlinarith [K30 hR hS, L_pos hR])
        linarith
      ρ₂_nonneg := (Real.exp_pos _).le
      ρ_nonneg := by positivity
      z15a := fun j => f_z15a hR hS c' e hp hk j
      z15b := fun I hI => f_z15b hR hS c' e hp hk I hI
      δL := fun l h1 hlb => lay_dL hR l h1 (hle l hlb)
      rat2 := fun i j hij => f_rat2 hR hS c' e hp hk i j hij
      rat := fun J hJ j hj => f_rat hR hS c' e hp hk J hJ j hj
      lossT2 := fun j => f_lossT2 hR hS c' e hbn j
      lossT := fun l h3 hlb j => f_lossT hR hS c' e hbn l h3 hlb j
      lossE1 := fun l h2 hlb => f_lossE1 hR hS c' hbn Cerr hC0 hC64 hCe l h2 hlb
      βl := fun l h3 hlb => f_βl hR hS c' hbn l h3 hlb
      nρ := f_nρ hR hS c' hbn
      W1 := f_W1 hR hS c' hbn
      W2 := f_W2 hR hS c' hbn
      E2 := f_E2 hR hS c' hbn Cerr hC0 hC64 }

end SpherePack.X.EntXAux
