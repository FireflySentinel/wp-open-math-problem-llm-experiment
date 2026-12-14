import SpherePack.PrimesXAuxLayer
import SpherePack.PrimesXAuxDim

/-!
# The multiplicities `u_I` (8) and the prefix dimensions `C_b`
-/

open Finset Real
noncomputable section
namespace SpherePack
namespace X
namespace PrimesXAux

variable {Pm : PX}

/-- `x_I = e^{-F_{|I|} L} ∏_{j ∈ I} A_j'` -/
def xI (Pm : PX) (I : Finset (Fin Pm.c.n)) : ℝ :=
  Real.exp (-Pm.F I.card * Pm.L) * ∏ j ∈ I, Pm.Aj j

/-- the hypotheses on the group orders used for `u` and `C_b` -/
structure RegU (Pm : PX) : Prop where
  reg : Reg Pm
  pk : ∀ j, (Pm.c.p j : ℝ) ^ (Pm.c.k j) ≤ Real.exp Pm.D
  Alow : ∀ j, Pm.D - Pm.E ≤ Real.log (Pm.Aj j)
  A1 : ∀ j, 1 ≤ Pm.Aj j
  E3 : Pm.E ≤ 0.3 * Pm.D
  nD : (Pm.c.n : ℝ) ^ 3 ≤ Real.exp Pm.D
  U1 : 1 ≤ Pm.U

lemma u_small (I : Finset (Fin Pm.c.n)) (hI : I.card ≤ 1) : Pm.u I = Pm.U := by
  unfold PX.u; rw [if_pos hI]

lemma u_big (I : Finset (Fin Pm.c.n)) (hI : 2 ≤ I.card) : Pm.u I = Pm.U * ⌊xI Pm I⌋₊ := by
  unfold PX.u xI; rw [if_neg (by omega)]

lemma xI_nonneg (h : RegU Pm) (I : Finset (Fin Pm.c.n)) : 0 ≤ xI Pm I := by
  unfold xI
  apply mul_nonneg (Real.exp_pos _).le
  exact prod_nonneg fun j _ => le_trans zero_le_one (h.A1 j)

lemma u_le_x (h : RegU Pm) (I : Finset (Fin Pm.c.n)) (hI : 2 ≤ I.card) :
    (Pm.u I : ℝ) ≤ Pm.U * xI Pm I := by
  rw [u_big I hI]
  push_cast
  exact mul_le_mul_of_nonneg_left (Nat.floor_le (xI_nonneg h I)) (by positivity)

lemma RegU.D_eq (h : RegU Pm) : Pm.D = Pm.K * Pm.L := rfl

lemma RegU.A_le (h : RegU Pm) (j : Fin Pm.c.n) : Pm.Aj j ≤ Real.exp Pm.D := by
  unfold PX.Aj; linarith [h.pk j]

lemma RegU.logA_le (h : RegU Pm) (j : Fin Pm.c.n) : Real.log (Pm.Aj j) ≤ Pm.D := by
  rw [Real.log_le_iff_le_exp (lt_of_lt_of_le zero_lt_one (h.A1 j))]
  exact h.A_le j

/-- `x_I ≥ 1` for `2 ≤ |I| ≤ n` -/
lemma RegU.xI_ge (h : RegU Pm) (I : Finset (Fin Pm.c.n)) (hI : 2 ≤ I.card) (hIn : I.card ≤ Pm.c.n) :
    1 ≤ xI Pm I := by
  have hF := h.reg.F_le I.card (by omega) hIn
  have hL := h.reg.L0
  have hK := h.reg.K0
  have hpos : ∀ j ∈ I, 0 < Pm.Aj j := fun j _ => lt_of_lt_of_le zero_lt_one (h.A1 j)
  unfold xI
  rw [← Real.exp_log (prod_pos hpos), ← Real.exp_add, Real.one_le_exp_iff,
    Real.log_prod (fun j hj => (hpos j hj).ne')]
  have hsum : (I.card : ℝ) * (Pm.D - Pm.E) ≤ ∑ j ∈ I, Real.log (Pm.Aj j) := by
    rw [← nsmul_eq_mul, ← sum_const]
    exact sum_le_sum fun j _ => h.Alow j
  have hlR : (2 : ℝ) ≤ I.card := by exact_mod_cast hI
  have hD : Pm.D = Pm.K * Pm.L := rfl
  have hE := h.E3
  have hFL : Pm.F I.card * Pm.L ≤ (Pm.K + 0.4 * Pm.K * (I.card - 1)) * Pm.L :=
    mul_le_mul_of_nonneg_right hF hL.le
  have hD0 : 0 ≤ Pm.D := by rw [hD]; positivity
  have : (Pm.K + 0.4 * Pm.K * (I.card - 1)) * Pm.L = Pm.D + 0.4 * Pm.D * (I.card - 1) := by
    rw [hD]; ring
  nlinarith

lemma RegU.u_ge (h : RegU Pm) (I : Finset (Fin Pm.c.n)) (hIn : I.card ≤ Pm.c.n) : Pm.U ≤ Pm.u I := by
  by_cases hI : I.card ≤ 1
  · rw [u_small I hI]
  · push Not at hI
    rw [u_big I hI]
    have : 1 ≤ ⌊xI Pm I⌋₊ := Nat.le_floor (by exact_mod_cast h.xI_ge I hI hIn)
    nlinarith

lemma RegU.u_pos (h : RegU Pm) (I : Finset (Fin Pm.c.n)) (hIn : I.card ≤ Pm.c.n) : 1 ≤ Pm.u I :=
  le_trans (by exact_mod_cast h.U1) (h.u_ge I hIn)

lemma xI_erase (I : Finset (Fin Pm.c.n)) (j : Fin Pm.c.n) (hj : j ∈ I) :
    xI Pm I = xI Pm (I.erase j) * (Real.exp (-((Pm.F I.card - Pm.F (I.card - 1)) * Pm.L)) * Pm.Aj j) := by
  unfold xI
  rw [card_erase_of_mem hj, ← mul_prod_erase I _ hj]
  have : Real.exp (-Pm.F I.card * Pm.L) =
      Real.exp (-Pm.F (I.card - 1) * Pm.L) * Real.exp (-((Pm.F I.card - Pm.F (I.card - 1)) * Pm.L)) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [this]; ring

/-- the fibre ratio: `u_J ≤ u_I ≤ 2 u_J e^{-a_l L} A_j'` -/
lemma RegU.u_fiber (h : RegU Pm) (I : Finset (Fin Pm.c.n)) (j : Fin Pm.c.n) (hj : j ∈ I)
    (hI : 2 ≤ I.card) (hIn : I.card ≤ Pm.c.n) :
    Pm.u (I.erase j) ≤ Pm.u I ∧
      (Pm.u I : ℝ) ≤ 2 * Pm.u (I.erase j) *
        (Real.exp (-((Pm.F I.card - Pm.F (I.card - 1)) * Pm.L)) * Pm.Aj j) := by
  have hJc : (I.erase j).card = I.card - 1 := card_erase_of_mem hj
  set g := Real.exp (-((Pm.F I.card - Pm.F (I.card - 1)) * Pm.L)) * Pm.Aj j with hg
  have hA := h.A1 j
  have hL := h.reg.L0
  -- g ≥ 1
  have hg1 : 1 ≤ g := by
    have ha := h.reg.a_le I.card hI hIn
    have hlog := h.Alow j
    have hD : Pm.D = Pm.K * Pm.L := rfl
    have hE := h.E3
    have hApos : 0 < Pm.Aj j := lt_of_lt_of_le zero_lt_one hA
    rw [hg, ← Real.exp_log hApos, ← Real.exp_add, Real.one_le_exp_iff]
    have : (Pm.F I.card - Pm.F (I.card - 1)) * Pm.L ≤ 0.4 * Pm.K * Pm.L :=
      mul_le_mul_of_nonneg_right ha hL.le
    have hD0 : 0 ≤ Pm.D := by rw [hD]; have := h.reg.K0; positivity
    nlinarith
  have hxI := xI_erase I j hj
  rw [← hg] at hxI
  rcases Nat.lt_or_ge I.card 3 with h3 | h3
  · -- |I| = 2, |J| = 1
    have hJ1 : (I.erase j).card ≤ 1 := by omega
    rw [u_small _ hJ1]
    constructor
    · exact h.u_ge I hIn
    · have hu := u_le_x h I hI
      -- x_J = e^{-K L} A_{j'} ≤ 1
      have hxJ : xI Pm (I.erase j) ≤ 1 := by
        unfold xI
        rw [hJc, show I.card - 1 = 1 by omega, F_one]
        obtain ⟨j', hj'⟩ : ∃ j', I.erase j = {j'} := card_eq_one.1 (by omega)
        rw [hj', prod_singleton]
        have := h.A_le j'
        have hD : Pm.K * Pm.L = Pm.D := rfl
        rw [show -Pm.K * Pm.L = -Pm.D by rw [← hD]; ring, Real.exp_neg,
          inv_mul_le_iff₀ (Real.exp_pos _), mul_one]
        exact this
      have hg0 : 0 ≤ g := le_trans zero_le_one hg1
      have hU : (0 : ℝ) ≤ Pm.U := by positivity
      calc (Pm.u I : ℝ) ≤ Pm.U * xI Pm I := hu
        _ = Pm.U * (xI Pm (I.erase j) * g) := by rw [hxI]
        _ ≤ Pm.U * (1 * g) := by gcongr
        _ ≤ 2 * Pm.U * g := by nlinarith
  · have hJ2 : 2 ≤ (I.erase j).card := by omega
    have hJn : (I.erase j).card ≤ Pm.c.n := by omega
    have hxJ1 := h.xI_ge (I.erase j) hJ2 hJn
    rw [u_big _ hJ2, u_big _ hI]
    constructor
    · apply Nat.mul_le_mul_left
      apply Nat.floor_le_floor
      rw [hxI]
      nlinarith
    · push_cast
      have hfl : xI Pm (I.erase j) / 2 ≤ (⌊xI Pm (I.erase j)⌋₊ : ℝ) := by
        have := Nat.lt_floor_add_one (xI Pm (I.erase j))
        have h1 : (1 : ℝ) ≤ ⌊xI Pm (I.erase j)⌋₊ := by exact_mod_cast Nat.le_floor (by exact_mod_cast hxJ1)
        linarith
      have hfI : (⌊xI Pm I⌋₊ : ℝ) ≤ xI Pm I := Nat.floor_le (xI_nonneg h I)
      have hU : (0 : ℝ) ≤ Pm.U := by positivity
      have hg0 : 0 ≤ g := le_trans zero_le_one hg1
      calc (Pm.U : ℝ) * ⌊xI Pm I⌋₊ ≤ Pm.U * xI Pm I := by gcongr
        _ = Pm.U * (xI Pm (I.erase j) * g) := by rw [hxI]
        _ ≤ Pm.U * (2 * ⌊xI Pm (I.erase j)⌋₊ * g) := by
            apply mul_le_mul_of_nonneg_left _ hU
            apply mul_le_mul_of_nonneg_right _ hg0
            linarith
        _ = 2 * (Pm.U * ⌊xI Pm (I.erase j)⌋₊) * g := by ring

/-- `C(n,m) e^{-F_{m+1} L} ≤ n e^{-D}` -/
lemma RegU.binom_exp_le (h : RegU Pm) : ∀ m, 1 ≤ m → m + 1 ≤ Pm.c.n →
    (Pm.c.n.choose m : ℝ) * Real.exp (-Pm.F (m + 1) * Pm.L) ≤ Pm.c.n * Real.exp (-Pm.D) := by
  have hL := h.reg.L0
  intro m hm
  induction m, hm using Nat.le_induction with
  | base =>
    intro hn
    obtain ⟨hF, -⟩ : Pm.F 2 = Pm.F 1 + (Pm.F 2 - Pm.F 1) ∧ True := ⟨by ring, trivial⟩
    have ha : 0 ≤ Pm.F 2 - Pm.F 1 := by
      have := (h.reg.inv 2 (by norm_num) hn).1
      rw [F_one] at *; linarith
    rw [Nat.choose_one_right]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Real.exp_le_exp.mpr
    have hD : Pm.D = Pm.K * Pm.L := rfl
    rw [hD, show (1 + 1 : ℕ) = 2 from rfl]
    have : Pm.K * Pm.L ≤ Pm.F 2 * Pm.L := by
      apply mul_le_mul_of_nonneg_right _ hL.le
      rw [F_one] at ha; linarith
    linarith
  | succ m hm ih =>
    intro hmn
    have ih' := ih (by omega)
    have hr := h.reg.exp_a_le (m + 2) (by omega) (by omega)
    rw [show m + 2 - 1 = m + 1 by omega] at hr
    have hn : (1 : ℝ) ≤ Pm.c.n := by exact_mod_cast h.reg.n1
    have hch : (Pm.c.n.choose (m + 1) : ℝ) * (m + 1) = Pm.c.n.choose m * (Pm.c.n - m) := by
      have := Nat.choose_succ_right_eq Pm.c.n m
      have hmn' : m ≤ Pm.c.n := by omega
      rw [show ((Pm.c.n : ℝ) - m) = ((Pm.c.n - m : ℕ) : ℝ) by rw [Nat.cast_sub hmn']]
      exact_mod_cast this
    have hsplit : Real.exp (-Pm.F (m + 1 + 1) * Pm.L) =
        Real.exp (-Pm.F (m + 1) * Pm.L) * Real.exp (-((Pm.F (m + 2) - Pm.F (m + 1)) * Pm.L)) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hsplit]
    have hm1 : (0 : ℝ) < m + 1 := by positivity
    have hcm : (0 : ℝ) ≤ Pm.c.n.choose m := by positivity
    have he : 0 ≤ Real.exp (-Pm.F (m + 1) * Pm.L) := (Real.exp_pos _).le
    push_cast at hr
    have hr' : Real.exp (-((Pm.F (m + 2) - Pm.F (m + 1)) * Pm.L)) ≤ ((m : ℝ) + 1) / (4 * Pm.c.n) := by
      have e : ((m : ℝ) + 2 - 1) = (m : ℝ) + 1 := by ring
      rw [e] at hr; exact hr
    have hcn : (Pm.c.n.choose (m + 1) : ℝ) = Pm.c.n.choose m * (Pm.c.n - m) / (m + 1) := by
      rw [← hch]; field_simp
    rw [hcn]
    have hnm : (Pm.c.n : ℝ) - m ≤ Pm.c.n := by
      have : (0 : ℝ) ≤ m := by positivity
      linarith
    have hnm0 : (0 : ℝ) ≤ Pm.c.n - m := by
      have : (m : ℝ) + 1 ≤ Pm.c.n := by exact_mod_cast (show m + 1 ≤ Pm.c.n by omega)
      linarith
    calc (Pm.c.n.choose m : ℝ) * (Pm.c.n - m) / (m + 1) *
          (Real.exp (-Pm.F (m + 1) * Pm.L) * Real.exp (-((Pm.F (m + 2) - Pm.F (m + 1)) * Pm.L)))
        ≤ (Pm.c.n.choose m : ℝ) * Pm.c.n / (m + 1) *
          (Real.exp (-Pm.F (m + 1) * Pm.L) * (((m : ℝ) + 1) / (4 * Pm.c.n))) := by
          apply mul_le_mul _ _ (by positivity) (by positivity)
          · apply div_le_div_of_nonneg_right _ hm1.le
            exact mul_le_mul_of_nonneg_left hnm hcm
          · exact mul_le_mul_of_nonneg_left hr' he
      _ = (Pm.c.n.choose m : ℝ) * Real.exp (-Pm.F (m + 1) * Pm.L) / 4 := by
          field_simp
      _ ≤ Pm.c.n * Real.exp (-Pm.D) / 4 := by linarith
      _ ≤ Pm.c.n * Real.exp (-Pm.D) := by
          have : 0 ≤ (Pm.c.n : ℝ) * Real.exp (-Pm.D) := by positivity
          linarith

/-- `C_b ≥ U` -/
lemma RegU.Cs_ge (h : RegU Pm) (b : ℕ) : (Pm.U : ℝ) ≤ Cs Pm b := by
  unfold Cs
  have hmem : (∅ : Finset (Fin Pm.c.n)) ∈ (Sb Pm.c b).powerset := empty_mem_powerset _
  have hnn : ∀ I ∈ (Sb Pm.c b).powerset, 0 ≤ (Pm.u I : ℝ) * ∏ j ∈ Sb Pm.c b \ I, Pm.Aj j :=
    fun I _ => mul_nonneg (by positivity) (prod_nonneg fun j _ => le_trans zero_le_one (h.A1 j))
  have := single_le_sum hnn hmem
  rw [u_small ∅ (by simp), sdiff_empty] at this
  have hprod : 1 ≤ ∏ j ∈ Sb Pm.c b, Pm.Aj j := one_le_prod₀ (fun j _ => h.A1 j)
  have hU : (0 : ℝ) ≤ Pm.U := by positivity
  nlinarith

lemma card_Sb (c : Config) (b : ℕ) (hb : b ≤ c.n) : (Sb c b).card = b := by
  unfold Sb
  rw [show (univ.filter fun j : Fin c.n => j.val < b) = (univ : Finset (Fin b)).map
      (Fin.castLEEmb hb) by
    ext j; simp only [mem_filter, mem_univ, true_and, mem_map]
    constructor
    · intro hj; exact ⟨⟨j.val, hj⟩, Fin.ext rfl⟩
    · rintro ⟨j', rfl⟩; exact j'.2]
  simp

/-- the recursion bound `C_{b+1} ≤ C_b (A_b' (1 + n² e^{-D}) + 1)` -/
lemma RegU.Cs_succ_le (h : RegU Pm) (b : ℕ) (hb : b < Pm.c.n) :
    Cs Pm (b + 1) ≤ Cs Pm b * (Pm.Aj ⟨b, hb⟩ * (1 + (Pm.c.n : ℝ) ^ 2 * Real.exp (-Pm.D)) + 1) := by
  classical
  rw [Cs_succ Pm b hb]
  set Ab := Pm.Aj ⟨b, hb⟩ with hAb
  have hA0 : 0 ≤ Ab := le_trans zero_le_one (h.A1 _)
  have hCs := h.Cs_ge b
  set P := ∏ j ∈ Sb Pm.c b, Pm.Aj j with hP
  have hP1 : 1 ≤ P := one_le_prod₀ (fun j _ => h.A1 j)
  -- U P ≤ C_b
  have hUP : (Pm.U : ℝ) * P ≤ Cs Pm b := by
    unfold Cs
    have hmem : (∅ : Finset (Fin Pm.c.n)) ∈ (Sb Pm.c b).powerset := empty_mem_powerset _
    have hnn : ∀ I ∈ (Sb Pm.c b).powerset, 0 ≤ (Pm.u I : ℝ) * ∏ j ∈ Sb Pm.c b \ I, Pm.Aj j :=
      fun I _ => mul_nonneg (by positivity) (prod_nonneg fun j _ => le_trans zero_le_one (h.A1 j))
    have := single_le_sum hnn hmem
    rw [u_small ∅ (by simp), sdiff_empty] at this
    exact this
  have hbS : (⟨b, hb⟩ : Fin Pm.c.n) ∉ Sb Pm.c b := not_mem_Sb Pm.c b hb
  -- each term with `I ≠ ∅`
  have hterm : ∀ I ∈ (Sb Pm.c b).powerset,
      (Pm.u (insert ⟨b, hb⟩ I) : ℝ) * ∏ j ∈ Sb Pm.c b \ I, Pm.Aj j ≤
        (if I = ∅ then (Pm.U : ℝ) * P else 0) +
          Pm.U * P * Ab * Real.exp (-Pm.F (I.card + 1) * Pm.L) * (if I = ∅ then 0 else 1) := by
    intro I hI
    rw [mem_powerset] at hI
    have hbI : (⟨b, hb⟩ : Fin Pm.c.n) ∉ I := fun hh => hbS (hI hh)
    by_cases hI0 : I = ∅
    · subst hI0
      simp only [if_true, mul_zero, add_zero, sdiff_empty]
      rw [u_small _ (by simp)]
    · simp only [if_neg hI0, zero_add, mul_one]
      have hcard : (insert (⟨b, hb⟩ : Fin Pm.c.n) I).card = I.card + 1 := card_insert_of_notMem hbI
      have hc2 : 2 ≤ (insert (⟨b, hb⟩ : Fin Pm.c.n) I).card := by
        rw [hcard]; have := card_pos.2 (nonempty_iff_ne_empty.2 hI0); omega
      have hu := u_le_x h _ hc2
      unfold xI at hu
      rw [hcard, prod_insert hbI] at hu
      have hsd : (∏ j ∈ I, Pm.Aj j) * ∏ j ∈ Sb Pm.c b \ I, Pm.Aj j = P := by
        rw [hP, ← prod_sdiff hI, mul_comm]
      have hprod0 : 0 ≤ ∏ j ∈ Sb Pm.c b \ I, Pm.Aj j :=
        prod_nonneg fun j _ => le_trans zero_le_one (h.A1 j)
      calc (Pm.u (insert ⟨b, hb⟩ I) : ℝ) * ∏ j ∈ Sb Pm.c b \ I, Pm.Aj j
          ≤ Pm.U * (Real.exp (-Pm.F (I.card + 1) * Pm.L) * (Ab * ∏ j ∈ I, Pm.Aj j)) *
              ∏ j ∈ Sb Pm.c b \ I, Pm.Aj j := mul_le_mul_of_nonneg_right hu hprod0
        _ = Pm.U * Ab * Real.exp (-Pm.F (I.card + 1) * Pm.L) *
              ((∏ j ∈ I, Pm.Aj j) * ∏ j ∈ Sb Pm.c b \ I, Pm.Aj j) := by ring
        _ = Pm.U * P * Ab * Real.exp (-Pm.F (I.card + 1) * Pm.L) := by rw [hsd]; ring
  have hsum := sum_le_sum hterm
  rw [sum_add_distrib, sum_ite_eq' _ _ (fun _ => (Pm.U : ℝ) * P), if_pos (empty_mem_powerset _)] at hsum
  -- the binomial sum
  have hbin : ∑ I ∈ (Sb Pm.c b).powerset,
      (Pm.U : ℝ) * P * Ab * Real.exp (-Pm.F (I.card + 1) * Pm.L) * (if I = ∅ then 0 else 1) ≤
      Pm.U * P * Ab * ((Pm.c.n : ℝ) ^ 2 * Real.exp (-Pm.D)) := by
    set g : ℕ → ℝ := fun m => if m = 0 then 0 else Real.exp (-Pm.F (m + 1) * Pm.L) with hg
    have e : ∀ I ∈ (Sb Pm.c b).powerset,
        (Pm.U : ℝ) * P * Ab * Real.exp (-Pm.F (I.card + 1) * Pm.L) * (if I = ∅ then 0 else 1) =
        Pm.U * P * Ab * g I.card := by
      intro I _
      by_cases hI0 : I = ∅
      · subst hI0; simp [hg]
      · have : I.card ≠ 0 := by rwa [Ne, card_eq_zero]
        simp [hg, hI0, this]
    rw [sum_congr rfl e, ← mul_sum, sum_powerset_apply_card, card_Sb Pm.c b hb.le]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [sum_range_succ']
    have hg0 : g 0 = 0 := by simp [hg]
    have hgs : ∀ m, g (m + 1) = Real.exp (-Pm.F (m + 1 + 1) * Pm.L) := by intro m; simp [hg]
    simp only [hg0, nsmul_eq_mul, mul_zero, add_zero, hgs]
    have hle : ∀ m ∈ range b, ((b.choose (m + 1) : ℕ) : ℝ) * Real.exp (-Pm.F (m + 1 + 1) * Pm.L) ≤
        Pm.c.n * Real.exp (-Pm.D) := by
      intro m hm
      rw [mem_range] at hm
      have h1 : ((b.choose (m + 1) : ℕ) : ℝ) ≤ Pm.c.n.choose (m + 1) := by
        exact_mod_cast Nat.choose_le_choose (m + 1) hb.le
      have h2 := h.binom_exp_le (m + 1) (by omega) (by omega)
      calc ((b.choose (m + 1) : ℕ) : ℝ) * Real.exp (-Pm.F (m + 1 + 1) * Pm.L)
          ≤ Pm.c.n.choose (m + 1) * Real.exp (-Pm.F (m + 1 + 1) * Pm.L) :=
            mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
        _ ≤ _ := h2
    calc ∑ m ∈ range b, ((b.choose (m + 1) : ℕ) : ℝ) * Real.exp (-Pm.F (m + 1 + 1) * Pm.L)
        ≤ ∑ m ∈ range b, (Pm.c.n : ℝ) * Real.exp (-Pm.D) := sum_le_sum hle
      _ = b * (Pm.c.n * Real.exp (-Pm.D)) := by rw [sum_const, card_range, nsmul_eq_mul]
      _ ≤ Pm.c.n * (Pm.c.n * Real.exp (-Pm.D)) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact_mod_cast hb.le
      _ = (Pm.c.n : ℝ) ^ 2 * Real.exp (-Pm.D) := by ring
  have hσ0 : 0 ≤ (Pm.c.n : ℝ) ^ 2 * Real.exp (-Pm.D) := by positivity
  calc Ab * Cs Pm b + ∑ I ∈ (Sb Pm.c b).powerset,
        (Pm.u (insert ⟨b, hb⟩ I) : ℝ) * ∏ j ∈ Sb Pm.c b \ I, Pm.Aj j
      ≤ Ab * Cs Pm b + ((Pm.U : ℝ) * P + Pm.U * P * Ab * ((Pm.c.n : ℝ) ^ 2 * Real.exp (-Pm.D))) := by
        linarith
    _ ≤ Ab * Cs Pm b + (Cs Pm b + Cs Pm b * Ab * ((Pm.c.n : ℝ) ^ 2 * Real.exp (-Pm.D))) := by
        have := mul_le_mul_of_nonneg_right hUP (mul_nonneg hA0 hσ0)
        nlinarith
    _ = Cs Pm b * (Ab * (1 + (Pm.c.n : ℝ) ^ 2 * Real.exp (-Pm.D)) + 1) := by ring

end PrimesXAux
end X
end SpherePack
