import SpherePack.EntNum

/-!
# Lemma 5 of the proof for one prefix
-/

open Finset Real

set_option linter.unusedSectionVars false

noncomputable section
namespace SpherePack
namespace EntAux

variable (c : Config)

/-- z_l of (8) -/
def zf (Ly : Layers) (l : ℕ) : ℝ := if l = 1 then (c.k : ℝ) + 1 / 4 else 2 * (Ly.s l : ℝ) - 1 / 4

/-- the bracket of the second term of (9) -/
def Zt (Ly : Layers) (S : Finset c.Comp) (l : ℕ) (j : Fin c.n) (x : c.Comp) : ℝ :=
  zf c Ly l * ind c S x * (1 - tj c S j x) + 1 / 4 * (1 - ind c S x) * tj c S j x

/-- the error term of (9) -/
def Et (Ly : Layers) (S : Finset c.Comp) (Cerr : ℝ) (l u : ℕ) (j : Fin c.n) (x : c.Comp) : ℝ :=
  if l = 1 then 1 / 8 * u * Real.log (c.p j) * tj c S j x * (1 - tj c S j x)
  else -Cerr * c.k * ((⌈(u * Ly.g l : ℝ) / (c.p j : ℝ) ^ (c.k - Ly.s l)⌉₊ : ℝ) / u) * u * Aj c j *
    Real.log (c.p j) * min (tj c S j x) (1 - tj c S j x)

lemma rhs9_eq (Ly : Layers) (S : Finset c.Comp) (Cerr : ℝ) (j : Fin c.n) (l u : ℕ) (x : c.Comp) :
    SP.rhs9 (c.p j) c.k l u (Ly.g l) (Ly.s l) Cerr
      (univ.filter (fun ℓ => Function.update x j (some ℓ) ∈ S)) (decide (x ∈ S)) =
      ((u : ℝ) * Aj c j) * negMulLog (tj c S j x) +
      ((u : ℝ) * Ly.g l * Real.log (c.p j)) * Zt c Ly S l j x + Et c Ly S Cerr l u j x := by
  simp only [SP.rhs9, Zt, Et, zf, Aj, tj, ind, NL, negMulLog, one_div, Real.log_inv,
    decide_eq_true_eq]
  ring

lemma EI_lin3 (I : Finset (Fin c.n)) (K1 K2 : ℝ) (F1 F2 F3 : c.Comp → ℝ) :
    EI c I (fun x => K1 * F1 x + K2 * F2 x + F3 x) = K1 * EI c I F1 + K2 * EI c I F2 + EI c I F3 := by
  unfold EI ex
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun x _ => by ring)

/-- (θ_I - a)_+ -/
def dP (S : Finset c.Comp) (I : Finset (Fin c.n)) : ℝ := max (θ c S I - θ c S ∅) 0
/-- (a - θ_I)_+ -/
def dM (S : Finset c.Comp) (I : Finset (Fin c.n)) : ℝ := max (θ c S ∅ - θ c S I) 0

/-- lower bound for the second term of (9) on the fibre (J ∪ {j}, j) -/
def Tlow (Ly : Layers) (S : Finset c.Comp) (P : ℝ) (J : Finset (Fin c.n)) (j : Fin c.n) : ℝ :=
  wI c Ly (insert j J) * Real.log P *
      (zf c Ly (J.card + 1) * dP c S (insert j J) + 1 / 4 * dM c S (insert j J)) -
    2 * c.k * Real.log P * wI c Ly (insert j J) * |θ c S J - θ c S ∅|

/-- lower bound for the third term of (9) on the fibre (J ∪ {j}, j) -/
def Elow (Ly : Layers) (S : Finset c.Comp) (P T Cerr : ℝ) (J : Finset (Fin c.n)) (j : Fin c.n) : ℝ :=
  if J = ∅ then wI c Ly ∅ * Real.log P / (24 * P ^ c.k) *
      EI c ∅ (fun x => tj c S j x * (1 - tj c S j x))
  else -(4 * Cerr * c.k / T ^ 4 * Real.log P) * wI c Ly J * min (θ c S J) (1 - θ c S J)

lemma dP_add_dM (S : Finset c.Comp) (I : Finset (Fin c.n)) :
    dP c S I + dM c S I = |θ c S I - θ c S ∅| := by
  unfold dP dM
  rcases le_total (θ c S I) (θ c S ∅) with h | h
  · rw [max_eq_right (by linarith), max_eq_left (by linarith), abs_of_nonpos (by linarith)]; ring
  · rw [max_eq_left (by linarith), max_eq_right (by linarith), abs_of_nonneg (by linarith)]; ring

lemma dP_nonneg (S : Finset c.Comp) (I : Finset (Fin c.n)) : 0 ≤ dP c S I := le_max_right _ _
lemma dM_nonneg (S : Finset c.Comp) (I : Finset (Fin c.n)) : 0 ≤ dM c S I := le_max_right _ _

section
variable {c} {Ly : Layers} {P T Cerr : ℝ} (hN : Num5 c Ly P T Cerr)
include hN

lemma zf_nonneg (l : ℕ) (hl : 1 ≤ l) : 0 ≤ zf c Ly l := by
  unfold zf; split_ifs with h
  · have := k_ge hN; linarith
  · have := s_ge hN l (by omega)
    have : (2 : ℝ) ≤ Ly.s l := by exact_mod_cast this
    linarith

lemma zf_le (l : ℕ) (hl : 1 ≤ l) : zf c Ly l + 1 / 4 ≤ 2 * c.k := by
  unfold zf; split_ifs with h
  · have := k_ge hN; linarith
  · have h1 := s_le hN l (by omega)
    have hk := hN.hk
    have : (Ly.s l : ℝ) ≤ c.k - 1 := by
      have : ((Ly.s l : ℕ) : ℝ) ≤ ((c.k - 1 : ℕ) : ℝ) := by exact_mod_cast h1
      rwa [Nat.cast_sub (by omega), Nat.cast_one] at this
    linarith

lemma z_bound (l : ℕ) (hl : 1 ≤ l) : (l : ℝ) / 4 ≤ l * zf c Ly l - sSum c.k l := by
  unfold zf
  by_cases h1 : l = 1
  · subst h1; simp [sSum, sSeq_one]
  · rw [if_neg h1]
    have hkey := sSeq_key c.k hN.hk l (by omega)
    have : ((l + sSum c.k l : ℕ) : ℝ) ≤ ((2 * l * sSeq c.k l : ℕ) : ℝ) := by exact_mod_cast hkey
    push_cast at this
    rw [hN.hs l]
    nlinarith

lemma termT (S : Finset c.Comp) (J : Finset (Fin c.n)) (j : Fin c.n) (hj : j ∉ J) :
    Tlow c Ly S P J j ≤
      wI c Ly (insert j J) * Real.log (c.p j) * EI c (insert j J) (Zt c Ly S (J.card + 1) j) := by
  unfold Tlow
  set I := insert j J with hI
  set z := zf c Ly (J.card + 1) with hz
  have hz0 : 0 ≤ z := zf_nonneg hN _ (by omega)
  have hz1 : z + 1 / 4 ≤ 2 * c.k := zf_le hN _ (by omega)
  set A := EI c I (fun x => ind c S x * tj c S j x) with hA
  set B := EI c I (tj c S j) with hBdef
  have hB : B = θ c S J := by
    rw [hBdef, hI, EI_insert c J j _ (fun x v => tj_update c S j x v), EI_tj c J j hj S]
  have hE : EI c I (Zt c Ly S (J.card + 1) j) = z * (θ c S I - A) + 1 / 4 * (B - A) := by
    have e : Zt c Ly S (J.card + 1) j = fun x => (z * ind c S x + 1 / 4 * tj c S j x) -
        (z + 1 / 4) * (ind c S x * tj c S j x) := by
      funext x; unfold Zt; rw [← hz]; ring
    rw [e, EI_sub, EI_add, EI_mul_left, EI_mul_left, EI_mul_left]
    unfold θ; ring
  have hAθ : A ≤ θ c S I := EI_mono c I (fun x _ => by
    have := tj_le_one c S j x; have := ind_nonneg c S x; nlinarith)
  have hAB : A ≤ B := EI_mono c I (fun x _ => by
    have := tj_nonneg c S j x; have := ind_le_one c S x; nlinarith)
  have hE0 : 0 ≤ z * (θ c S I - A) + 1 / 4 * (B - A) := by nlinarith
  have hdP : dP c S I ≤ (θ c S I - A) + |B - θ c S ∅| := by
    unfold dP
    refine max_le ?_ (by linarith [abs_nonneg (B - θ c S ∅)])
    linarith [le_abs_self (B - θ c S ∅)]
  have hdM : dM c S I ≤ (B - A) + |B - θ c S ∅| := by
    unfold dM
    refine max_le ?_ (by linarith [abs_nonneg (B - θ c S ∅)])
    linarith [neg_abs_le (B - θ c S ∅)]
  have h1 : z * dP c S I + 1 / 4 * dM c S I ≤
      (z * (θ c S I - A) + 1 / 4 * (B - A)) + 2 * c.k * |B - θ c S ∅| := by
    have := abs_nonneg (B - θ c S ∅)
    nlinarith
  have hL0 : 0 ≤ Real.log P := by linarith [L_ge400 hN]
  have hLp := logp_ge hN j
  have hw := (wI_pos hN I).le
  rw [hE, ← hB]
  have h2 := mul_le_mul_of_nonneg_left h1 (mul_nonneg hw hL0)
  have h3 : wI c Ly I * Real.log P * (z * (θ c S I - A) + 1 / 4 * (B - A)) ≤
      wI c Ly I * Real.log (c.p j) * (z * (θ c S I - A) + 1 / 4 * (B - A)) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hLp hw) hE0
  nlinarith

lemma hq_le (J : Finset (Fin c.n)) (hJ : J ≠ ∅) (j : Fin c.n) :
    (⌈(Ly.u J.card * Ly.g (J.card + 1) : ℝ) / (c.p j : ℝ) ^ (c.k - Ly.s (J.card + 1))⌉₊ : ℝ) /
      Ly.u J.card ≤ 2 / T ^ 4 := by
  have hc : 1 ≤ J.card := Finset.card_pos.2 (Finset.nonempty_iff_ne_empty.2 hJ)
  obtain ⟨_, hgT, _⟩ := g_bounds hN (J.card + 1) (by omega)
  have hu := u_pos hN J.card
  have hT := T_pos hN
  have hp0 : (0 : ℝ) < c.p j := lt_of_lt_of_le (P_pos hN) (hN.hp j).1
  have hpe : P ^ (c.k - Ly.s (J.card + 1)) ≤ (c.p j : ℝ) ^ (c.k - Ly.s (J.card + 1)) :=
    pow_le_pow_left₀ (P_pos hN).le (hN.hp j).1 _
  have hpe0 : (0 : ℝ) < (c.p j : ℝ) ^ (c.k - Ly.s (J.card + 1)) := pow_pos hp0 _
  set x := (Ly.u J.card * Ly.g (J.card + 1) : ℝ) / (c.p j : ℝ) ^ (c.k - Ly.s (J.card + 1)) with hx
  have hx0 : 0 ≤ x := by positivity
  have hceil := Nat.ceil_lt_add_one hx0
  have hU := U_ge hN
  have huU := u_ge_U hN J.card
  have h1 : x ≤ (Ly.u J.card : ℝ) / T ^ 4 := by
    rw [hx, div_le_div_iff₀ hpe0 (by positivity)]
    have : (0 : ℝ) ≤ Ly.u J.card := hu.le
    nlinarith
  have h2 : (1 : ℝ) ≤ Ly.u J.card / T ^ 4 := by
    rw [le_div_iff₀ (by positivity), one_mul]
    have : T ^ 4 ≤ T ^ 8 := pow_le_pow_right₀ (T_one hN) (by norm_num)
    linarith
  rw [div_le_div_iff₀ hu (by positivity)]
  have : ((⌈x⌉₊ : ℕ) : ℝ) ≤ 2 * (Ly.u J.card / T ^ 4) := by linarith
  rw [mul_div_assoc'] at this
  rwa [le_div_iff₀ (by positivity)] at this

lemma termE (S : Finset c.Comp) (J : Finset (Fin c.n)) (j : Fin c.n) (hj : j ∉ J) :
    Elow c Ly S P T Cerr J j ≤
      aI c (insert j J) * EI c (insert j J) (Et c Ly S Cerr (J.card + 1) (Ly.u J.card) j) := by
  unfold Elow
  have hL0 : 0 ≤ Real.log P := by linarith [L_ge400 hN]
  have hLp := logp_ge hN j
  split_ifs with hJ
  · subst hJ
    have e : Et c Ly S Cerr ((∅ : Finset (Fin c.n)).card + 1) (Ly.u (∅ : Finset (Fin c.n)).card) j =
        fun x => (1 / 8 * (Ly.U : ℝ) * Real.log (c.p j)) * (tj c S j x * (1 - tj c S j x)) := by
      funext x; simp [Et, u_zero hN]; ring
    rw [e, EI_mul_left, EI_insert c ∅ j _ (fun x v => by simp only [tj_update])]
    have haI := aI_insert hN ∅ j (by simp)
    have hw0 : wI c Ly ∅ = Ly.U * aI c ∅ := by simp [wI, u_zero hN]
    set X := EI c ∅ (fun x => tj c S j x * (1 - tj c S j x))
    have hX : 0 ≤ X := EI_nonneg c ∅ (fun x => mul_nonneg (tj_nonneg c S j x)
      (by linarith [tj_le_one c S j x]))
    have hA := Aj_le hN j
    have hApos := Aj_pos hN j
    have hPk : 0 < P ^ c.k := by have := P_pos hN; positivity
    have hU := U_pos hN
    have haI0 := (aI_pos hN (insert j ∅)).le
    -- w∅ = U Aj aI{j}
    rw [hw0, haI]
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    have h1 : (Ly.U : ℝ) * (Aj c j * aI c (insert j ∅)) * Real.log P * X ≤
        (Ly.U : ℝ) * (Aj c j * aI c (insert j ∅)) * Real.log (c.p j) * X := by
      apply mul_le_mul_of_nonneg_right _ hX
      exact mul_le_mul_of_nonneg_left hLp (by positivity)
    have h2 : (Ly.U : ℝ) * (Aj c j * aI c (insert j ∅)) * Real.log (c.p j) * X ≤
        aI c (insert j ∅) * (1 / 8 * Ly.U * Real.log (c.p j) * X) * (24 * P ^ c.k) := by
      have hlp0 : 0 ≤ Real.log (c.p j) := le_trans hL0 hLp
      have : 0 ≤ (Ly.U : ℝ) * aI c (insert j ∅) * Real.log (c.p j) * X := by positivity
      nlinarith
    linarith
  · have hc : 1 ≤ J.card := Finset.card_pos.2 (Finset.nonempty_iff_ne_empty.2 hJ)
    have hq := hq_le hN J hJ j
    set hqv := (⌈(Ly.u J.card * Ly.g (J.card + 1) : ℝ) /
      (c.p j : ℝ) ^ (c.k - Ly.s (J.card + 1))⌉₊ : ℝ) / Ly.u J.card with hqdef
    have hq0 : 0 ≤ hqv := by positivity
    have e : Et c Ly S Cerr (J.card + 1) (Ly.u J.card) j =
        fun x => (-(Cerr * c.k * hqv * Ly.u J.card * Aj c j * Real.log (c.p j))) *
          min (tj c S j x) (1 - tj c S j x) := by
      funext x; unfold Et; rw [if_neg (by omega)]; rw [hqdef]; ring
    rw [e, EI_mul_left, EI_insert c J j _ (fun x v => by simp only [tj_update])]
    have hwJ : wI c Ly J = aI c (insert j J) * Ly.u J.card * Aj c j := by
      unfold wI; rw [aI_insert hN J j hj]; ring
    have hmin : EI c J (fun x => min (tj c S j x) (1 - tj c S j x)) ≤ min (θ c S J) (1 - θ c S J) := by
      refine le_min ?_ ?_
      · rw [← EI_tj c J j hj S]; exact EI_mono c J (fun x _ => min_le_left _ _)
      · have := EI_mono c J (F := fun x => min (tj c S j x) (1 - tj c S j x))
          (G := fun x => 1 - tj c S j x) (fun x _ => min_le_right _ _)
        rw [EI_sub, EI_const, EI_tj c J j hj S] at this
        exact this
    have hmin0 : 0 ≤ EI c J (fun x => min (tj c S j x) (1 - tj c S j x)) :=
      EI_nonneg c J (fun x => le_min (tj_nonneg c S j x) (by linarith [tj_le_one c S j x]))
    have hlp2 := logp_le2 hN j
    have hlp0 : 0 ≤ Real.log (c.p j) := le_trans hL0 hLp
    have hk0 : (0 : ℝ) ≤ c.k := by positivity
    have hCe := hN.hCerr
    have hwJ0 := (wI_pos hN J).le
    have hT4 : 0 < T ^ 4 := by have := T_pos hN; positivity
    -- RHS = -(Cerr k hq log p) wJ E[min]
    have hR : aI c (insert j J) * (-(Cerr * c.k * hqv * Ly.u J.card * Aj c j * Real.log (c.p j)) *
        EI c J (fun x => min (tj c S j x) (1 - tj c S j x))) =
        -(Cerr * c.k * hqv * Real.log (c.p j)) * wI c Ly J *
          EI c J (fun x => min (tj c S j x) (1 - tj c S j x)) := by rw [hwJ]; ring
    rw [hR]
    have hb1 : Cerr * c.k * hqv * Real.log (c.p j) ≤ Cerr * c.k * (2 / T ^ 4) * (2 * Real.log P) := by
      have : 0 ≤ Cerr * c.k := mul_nonneg hCe hk0
      have h1 : Cerr * c.k * hqv ≤ Cerr * c.k * (2 / T ^ 4) := mul_le_mul_of_nonneg_left hq this
      exact mul_le_mul h1 hlp2 hlp0 (by positivity)
    have hb2 : Cerr * c.k * hqv * Real.log (c.p j) * wI c Ly J *
        EI c J (fun x => min (tj c S j x) (1 - tj c S j x)) ≤
        Cerr * c.k * (2 / T ^ 4) * (2 * Real.log P) * wI c Ly J * min (θ c S J) (1 - θ c S J) := by
      have h0 : 0 ≤ Cerr * c.k * hqv * Real.log (c.p j) := by positivity
      apply mul_le_mul (mul_le_mul_of_nonneg_right hb1 hwJ0) hmin hmin0
      positivity
    have : 4 * Cerr * c.k / T ^ 4 * Real.log P = Cerr * c.k * (2 / T ^ 4) * (2 * Real.log P) := by
      field_simp; ring
    rw [this]
    nlinarith

lemma term_lower (S : Finset c.Comp) (J : Finset (Fin c.n)) (j : Fin c.n) (hj : j ∉ J) :
    wI c Ly J * EI c J (fun x => negMulLog (tj c S j x)) + Tlow c Ly S P J j +
        Elow c Ly S P T Cerr J j ≤
      aI c (insert j J) * EI c (insert j J) (fun x => SP.rhs9 (c.p j) c.k (insert j J).card
        (Ly.u ((insert j J).card - 1)) (Ly.g (insert j J).card) (Ly.s (insert j J).card) Cerr
        (univ.filter (fun ℓ => Function.update x j (some ℓ) ∈ S)) (decide (x ∈ S))) := by
  rw [Finset.card_insert_of_notMem hj, Nat.add_sub_cancel]
  have e : (fun x => SP.rhs9 (c.p j) c.k (J.card + 1) (Ly.u J.card) (Ly.g (J.card + 1))
      (Ly.s (J.card + 1)) Cerr (univ.filter (fun ℓ => Function.update x j (some ℓ) ∈ S))
      (decide (x ∈ S))) = fun x => ((Ly.u J.card : ℝ) * Aj c j) * negMulLog (tj c S j x) +
      ((Ly.u J.card : ℝ) * Ly.g (J.card + 1) * Real.log (c.p j)) * Zt c Ly S (J.card + 1) j x +
      Et c Ly S Cerr (J.card + 1) (Ly.u J.card) j x := by
    funext x; exact rhs9_eq c Ly S Cerr j (J.card + 1) (Ly.u J.card) x
  rw [e, EI_lin3]
  have h1 : aI c (insert j J) * ((Ly.u J.card : ℝ) * Aj c j) = wI c Ly J := by
    unfold wI; rw [aI_insert hN J j hj]; ring
  have h2 : aI c (insert j J) * ((Ly.u J.card : ℝ) * Ly.g (J.card + 1) * Real.log (c.p j)) =
      wI c Ly (insert j J) * Real.log (c.p j) := by
    unfold wI; rw [Finset.card_insert_of_notMem hj, u_succ hN, Nat.cast_mul]; ring
  have h3 : EI c (insert j J) (fun x => negMulLog (tj c S j x)) =
      EI c J (fun x => negMulLog (tj c S j x)) :=
    EI_insert c J j _ (fun x v => by simp only [tj_update])
  have hT := termT hN S J j hj
  have hE := termE hN S J j hj
  rw [mul_add, mul_add, ← mul_assoc, h1, ← mul_assoc, h2, h3]
  linarith

end

section
variable {c : Config} {Ly : Layers} {P T Cerr : ℝ} (hN : Num5 c Ly P T Cerr)
include hN

lemma P800 : 800 * T ≤ P := by
  have hT1 := T_one hN
  have h7 : (2187 : ℝ) ≤ T ^ 7 := by
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 3) hN.hT 7
    norm_num at this ⊢; linarith
  have h399 : T ^ 7 ≤ T ^ 399 := pow_le_pow_right₀ hT1 (by norm_num)
  have : 800 * T ≤ T ^ 400 := by
    have e : T ^ 400 = T ^ 399 * T := by ring
    rw [e]; nlinarith
  linarith [hN.hP]

lemma n2_le : (c.n : ℝ) * 2 ≤ P ^ 2 := by
  have h1 := n_le hN; have h2 := P_ge_T hN; have h3 := P800 hN; have h4 := hN.hT
  have hP2 : 2 ≤ P := by linarith
  have h5 : 2 * P ≤ P ^ 2 := by nlinarith
  linarith

lemma delta1 : 4 * c.k * c.n / P ^ 2 ≤ 1 / 200 := by
  have hP := P_pos hN
  rw [div_le_iff₀ (by positivity)]
  have h1 : (c.n : ℝ) * c.k ≤ T := nk_le hN
  have h2 := P800 hN
  have h3 := P_one hN
  nlinarith

lemma delta2 : 4 * Cerr * c.k * c.n / T ^ 4 ≤ 1 / 200 := by
  have hT := T_pos hN
  have hT1 := T_one hN
  rw [div_le_iff₀ (by positivity)]
  have h1 : Cerr * (c.k * c.n) ≤ Cerr * T :=
    mul_le_mul_of_nonneg_left (by linarith [nk_le hN]) hN.hCerr
  have h2 : T ^ 2 ≤ T ^ 3 := pow_le_pow_right₀ hT1 (by norm_num)
  have h3 := hN.hCT
  have h4 : T ^ 3 ≤ T ^ 4 / T := by
    rw [le_div_iff₀ hT]; ring_nf; exact le_refl _
  nlinarith

lemma delta3 (X w0 L q : ℝ) (hX0 : 0 ≤ X) (hXP : X * P ^ c.k ≤ 6 * c.n * w0) (hL0 : 0 ≤ L)
    (hq : 0 ≤ q) (hw0 : 0 ≤ w0) :
    (4 * Cerr * c.k * c.n / T ^ 4) * L * (2 * q * X) ≤ w0 * L / (48 * P ^ c.k) * q := by
  have hT := T_pos hN
  have hP := P_pos hN
  have hCe := hN.hCerr
  have hT4 : 0 < T ^ 4 := by positivity
  have hPk : 0 < P ^ c.k := by positivity
  have hknn := knn_le hN
  have hCT := hN.hCT
  have h2 : 2304 * Cerr * (c.k * c.n * c.n) ≤ T ^ 4 := by
    have : Cerr * (c.k * c.n * c.n) ≤ Cerr * T ^ 2 := mul_le_mul_of_nonneg_left hknn hCe
    have e : T ^ 4 = T ^ 2 * T ^ 2 := by ring
    nlinarith [sq_nonneg T]
  have hb : 0 ≤ L * q := mul_nonneg hL0 hq
  have h4 : (384 * Cerr * c.k * c.n) * (X * P ^ c.k) ≤ 384 * Cerr * c.k * c.n * (6 * c.n * w0) :=
    mul_le_mul_of_nonneg_left hXP (by positivity)
  have h5 : 384 * Cerr * c.k * c.n * (6 * c.n * w0) ≤ w0 * T ^ 4 := by
    have : 384 * 6 * Cerr * (c.k * c.n * c.n) ≤ T ^ 4 := by nlinarith
    nlinarith
  have eL : (4 * Cerr * c.k * c.n / T ^ 4) * L * (2 * q * X) =
      (4 * Cerr * c.k * c.n * L * (2 * q * X)) / T ^ 4 := by ring
  have eR : w0 * L / (48 * P ^ c.k) * q = (w0 * L * q) / (48 * P ^ c.k) := by ring
  rw [eL, eR, div_le_div_iff₀ hT4 (by positivity)]
  have h3 : 4 * Cerr * c.k * c.n * L * (2 * q * X) * (48 * P ^ c.k) =
      (384 * Cerr * c.k * c.n) * (X * P ^ c.k) * (L * q) := by ring
  rw [h3]
  calc (384 * Cerr * c.k * c.n) * (X * P ^ c.k) * (L * q)
      ≤ w0 * T ^ 4 * (L * q) := mul_le_mul_of_nonneg_right (le_trans h4 h5) hb
    _ = w0 * L * q * T ^ 4 := by ring


lemma logW_le (hW2 : ∑ I ∈ (univ : Finset (Fin c.n)).powerset, wI c Ly I ≤ 2 * wI c Ly ∅)
    (I : Finset (Fin c.n)) (hI : I ≠ ∅) :
    Real.log ((∑ I ∈ (univ : Finset (Fin c.n)).powerset, wI c Ly I) / wI c Ly I) ≤
      Real.log P * sSum c.k I.card + I.card * (3 + 4 * Real.log T) := by
  have hwI := wI_pos hN I
  have hw0 := wI_pos hN ∅
  have hWpos : 0 < ∑ I ∈ (univ : Finset (Fin c.n)).powerset, wI c Ly I :=
    lt_of_lt_of_le hwI (Finset.single_le_sum (f := fun J => wI c Ly J)
      (fun J _ => (wI_pos hN J).le) (Finset.mem_powerset.2 (Finset.subset_univ I)))
  have h1 : Real.log ((∑ I ∈ (univ : Finset (Fin c.n)).powerset, wI c Ly I) / wI c Ly I) ≤
      Real.log (2 * wI c Ly ∅ / wI c Ly I) :=
    Real.log_le_log (div_pos hWpos hwI) (div_le_div_of_nonneg_right hW2 hwI.le)
  have hsplit : aI c ∅ = aI c I * ∏ j ∈ I, Aj c j := by
    unfold aI; rw [Finset.sdiff_empty, ← Finset.prod_sdiff (Finset.subset_univ I)]
  have hprodA : 0 < ∏ j ∈ I, Aj c j := Finset.prod_pos (fun j _ => Aj_pos hN j)
  have hU := U_pos hN
  have hu := u_pos hN I.card
  have haI := aI_pos hN I
  have h2 : 2 * wI c Ly ∅ / wI c Ly I = 2 * ((Ly.U : ℝ) / Ly.u I.card) * ∏ j ∈ I, Aj c j := by
    unfold wI; rw [hsplit, Finset.card_empty, u_zero hN]; field_simp
  rw [h2, Real.log_mul (by positivity) hprodA.ne', Real.log_mul (by norm_num) (by positivity),
    Real.log_div hU.ne' hu.ne', Real.log_prod (fun j _ => (Aj_pos hN j).ne')] at h1
  have h3 : ∑ j ∈ I, Real.log (Aj c j) ≤ I.card * (c.k * Real.log P + 1) := by
    calc ∑ j ∈ I, Real.log (Aj c j) ≤ ∑ _j ∈ I, ((c.k : ℝ) * Real.log P + 1) :=
          Finset.sum_le_sum (fun j _ => logAj_le hN j)
      _ = I.card * (c.k * Real.log P + 1) := by rw [Finset.sum_const, nsmul_eq_mul]
  have h4 := log_u_ge hN I.card
  have h5 : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
  have hc : (1 : ℝ) ≤ I.card := by
    exact_mod_cast Finset.card_pos.2 (Finset.nonempty_iff_ne_empty.2 hI)
  have h7 : (I.card : ℝ) * Real.log 2 ≤ I.card * 1 := mul_le_mul_of_nonneg_left h5 (by linarith)
  linarith

lemma per_I_bound (S : Finset c.Comp) (W : ℝ)
    (hWd : W = ∑ I ∈ (univ : Finset (Fin c.n)).powerset, wI c Ly I) (hW2 : W ≤ 2 * wI c Ly ∅)
    (I : Finset (Fin c.n)) :
    (Real.log P / 10 + Real.log P / 100) * (wI c Ly I * |θ c S I - θ c S ∅|) ≤
      (I.card : ℝ) * (wI c Ly I * Real.log P * (zf c Ly I.card * dP c S I + 1 / 4 * dM c S I)) -
        wI c Ly I * (dM c S I + Real.log (W / wI c Ly I) * dP c S I) := by
  by_cases hI : I = ∅
  · subst hI; simp [dP, dM]
  · have hc : 1 ≤ I.card := Finset.card_pos.2 (Finset.nonempty_iff_ne_empty.2 hI)
    have hc' : (1 : ℝ) ≤ I.card := by exact_mod_cast hc
    have hlogW := logW_le hN (by rw [← hWd]; exact hW2) I hI
    rw [← hWd] at hlogW
    have hz := z_bound hN I.card hc
    have hw := (wI_pos hN I).le
    have hdP := dP_nonneg c S I
    have hdM := dM_nonneg c S I
    have hsum := dP_add_dM c S I
    have hL400 := L_ge400 hN
    have hLT := L_ge hN
    have hlogT := hN.hlogT
    have hL0 : 0 ≤ Real.log P := by linarith
    have hB0 : 0 ≤ Real.log P / 4 - 3 - 4 * Real.log T := by linarith
    have hcoefP : Real.log P / 10 + Real.log P / 100 ≤
        (I.card : ℝ) * Real.log P * zf c Ly I.card - Real.log (W / wI c Ly I) := by
      have h2 : Real.log P * ((I.card : ℝ) / 4) ≤
          Real.log P * ((I.card : ℝ) * zf c Ly I.card - sSum c.k I.card) :=
        mul_le_mul_of_nonneg_left hz hL0
      have h3 : 1 * (Real.log P / 4 - 3 - 4 * Real.log T) ≤
          (I.card : ℝ) * (Real.log P / 4 - 3 - 4 * Real.log T) :=
        mul_le_mul_of_nonneg_right hc' hB0
      linarith
    have hcoefM : Real.log P / 10 + Real.log P / 100 ≤ (I.card : ℝ) * Real.log P * (1 / 4) - 1 := by
      have : 1 * Real.log P ≤ (I.card : ℝ) * Real.log P := mul_le_mul_of_nonneg_right hc' hL0
      linarith
    have e1 : 0 ≤ wI c Ly I * dP c S I *
        ((I.card : ℝ) * Real.log P * zf c Ly I.card - Real.log (W / wI c Ly I) -
          (Real.log P / 10 + Real.log P / 100)) :=
      mul_nonneg (mul_nonneg hw hdP) (by linarith)
    have e2 : 0 ≤ wI c Ly I * dM c S I * ((I.card : ℝ) * Real.log P * (1 / 4) - 1 -
        (Real.log P / 10 + Real.log P / 100)) :=
      mul_nonneg (mul_nonneg hw hdM) (by linarith)
    rw [← hsum]
    linarith

end

lemma final_bound (W cS a S1 w0 L Pk : ℝ) (hW : 0 < W) (hcS0 : 0 ≤ cS) (hcSW : cS ≤ W)
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hW2 : W ≤ 2 * w0) (hdev : W * |cS / W - a| ≤ S1)
    (hL0 : 0 ≤ L) (hPk : 1 ≤ Pk) (hS10 : 0 ≤ S1) :
    1 / 200 * L * Pk⁻¹ * min cS (W - cS) ≤ w0 * L / (48 * Pk) * (a * (1 - a)) + L / 10 * S1 := by
  have hPk0 : 0 < Pk := by linarith
  have haa : 0 ≤ a * (1 - a) := mul_nonneg ha0 (by linarith)
  have hw0 : 0 ≤ w0 := by linarith
  have hθb0 : 0 ≤ cS / W := div_nonneg hcS0 hW.le
  have hθb1 : cS / W ≤ 1 := by rw [div_le_one hW]; exact hcSW
  have hfa := final_aux (cS / W) a hθb0 hθb1 ha0 ha1
  have hmin : min cS (W - cS) = W * min (cS / W) (1 - cS / W) := by
    rw [mul_min_of_nonneg _ _ hW.le]; congr 1 <;> field_simp
  have hminb : min cS (W - cS) ≤ 4 * w0 * (a * (1 - a)) + 2 * S1 := by
    rw [hmin]
    have h1 := mul_le_mul_of_nonneg_left hfa hW.le
    have h2 : W * (a * (1 - a)) ≤ 2 * w0 * (a * (1 - a)) := mul_le_mul_of_nonneg_right hW2 haa
    linarith
  have hPinv : Pk⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hPk
  have hPinv0 : 0 ≤ Pk⁻¹ := inv_nonneg.2 hPk0.le
  have h1 : 1 / 200 * L * Pk⁻¹ * min cS (W - cS) ≤
      1 / 200 * L * Pk⁻¹ * (4 * w0 * (a * (1 - a)) + 2 * S1) :=
    mul_le_mul_of_nonneg_left hminb (by positivity)
  have h2 : 1 / 200 * L * Pk⁻¹ * (2 * S1) ≤ L / 10 * S1 := by
    have := mul_le_mul_of_nonneg_left hPinv (mul_nonneg hL0 hS10)
    nlinarith
  have h3 : 1 / 200 * L * Pk⁻¹ * (4 * w0 * (a * (1 - a))) ≤ w0 * L / (48 * Pk) * (a * (1 - a)) := by
    have e1 : 1 / 200 * L * Pk⁻¹ * (4 * w0 * (a * (1 - a))) = 1 / 50 * (w0 * L * (a * (1 - a))) / Pk := by
      field_simp; try ring
    have e2 : w0 * L / (48 * Pk) * (a * (1 - a)) = 1 / 48 * (w0 * L * (a * (1 - a))) / Pk := by
      field_simp; try ring
    rw [e1, e2]
    apply div_le_div_of_nonneg_right _ hPk0.le
    have : 0 ≤ w0 * L * (a * (1 - a)) := by positivity
    linarith
  linarith

section
variable {c : Config} {Ly : Layers} {P T Cerr : ℝ} (hN : Num5 c Ly P T Cerr)
include hN

set_option maxHeartbeats 2000000 in
/-- Lemma 5 of the proof, (13), with c₀ = 1/200, for one prefix -/
theorem block5 (Hs : (j : Fin c.n) → ℕ → Finset (Line (c.p j) c.k) → Bool → ℝ)
    (hHs : ∀ j l 𝓛 e, 1 ≤ l → l ≤ c.n →
      SP.rhs9 (c.p j) c.k l (Ly.u (l - 1)) (Ly.g l) (Ly.s l) Cerr 𝓛 e ≤ Hs j l 𝓛 e)
    (S : Finset c.Comp) :
    (c.dS (c.multL Ly) S : ℝ) * Real.log (c.dimL Ly / c.dS (c.multL Ly) S) +
      1 / 200 * Real.log P * P ^ (-(c.k : ℝ)) *
        min (c.dS (c.multL Ly) S : ℝ) (c.dimL Ly - c.dS (c.multL Ly) S) ≤
      c.fiberSum Hs S := by
  have hL400 := L_ge400 hN
  have hP := P_pos hN
  have hP1 := P_one hN
  have hT := T_pos hN
  have ha0 : 0 ≤ θ c S ∅ := θ_nonneg c S ∅
  have ha1 : θ c S ∅ ≤ 1 := θ_le_one c S ∅
  have hw0 : 0 < wI c Ly ∅ := wI_pos hN ∅
  have hPk1 : P ≤ P ^ c.k := le_self_pow₀ hP1 (by have := hN.hk; omega)
  have hPkpos : 0 < P ^ c.k := by positivity
  have hsumw := sum_wI_ne hN (n2_le hN)
  have h6n : 6 * (c.n : ℝ) ≤ P ^ c.k := by
    have := n_le hN; have := P800 hN; linarith
  have hX : ∑ I ∈ (univ : Finset (Fin c.n)).powerset.erase ∅, wI c Ly I ≤ wI c Ly ∅ := by
    have h1 : 6 * (c.n : ℝ) * wI c Ly ∅ ≤ P ^ c.k * wI c Ly ∅ :=
      mul_le_mul_of_nonneg_right h6n hw0.le
    have h2 : (∑ I ∈ (univ : Finset (Fin c.n)).powerset.erase ∅, wI c Ly I) * P ^ c.k ≤
        wI c Ly ∅ * P ^ c.k := by linarith
    exact le_of_mul_le_mul_right h2 hPkpos
  have hWsplit : ∑ I ∈ (univ : Finset (Fin c.n)).powerset, wI c Ly I =
      wI c Ly ∅ + ∑ I ∈ (univ : Finset (Fin c.n)).powerset.erase ∅, wI c Ly I :=
    (Finset.add_sum_erase _ _ (Finset.empty_mem_powerset _)).symm
  have hW2 : ∑ I ∈ (univ : Finset (Fin c.n)).powerset, wI c Ly I ≤ 2 * wI c Ly ∅ := by
    rw [hWsplit]; linarith
  -- Step A: fibre sums from (9)
  have hA : ∑ J ∈ (univ : Finset (Fin c.n)).powerset, ∑ j ∈ univ \ J,
      (wI c Ly J * EI c J (fun x => negMulLog (tj c S j x)) + Tlow c Ly S P J j +
        Elow c Ly S P T Cerr J j) ≤ c.fiberSum Hs S := by
    rw [fiberSum_eq]
    calc _ ≤ ∑ J ∈ (univ : Finset (Fin c.n)).powerset, ∑ j ∈ univ \ J, aI c (insert j J) *
          EI c (insert j J) (fun x => SP.rhs9 (c.p j) c.k (insert j J).card
            (Ly.u ((insert j J).card - 1)) (Ly.g (insert j J).card) (Ly.s (insert j J).card) Cerr
            (univ.filter (fun ℓ => Function.update x j (some ℓ) ∈ S)) (decide (x ∈ S))) :=
          Finset.sum_le_sum (fun J _ => Finset.sum_le_sum (fun j hj =>
            term_lower hN S J j (Finset.mem_sdiff.1 hj).2))
      _ = ∑ I ∈ (univ : Finset (Fin c.n)).powerset, ∑ j ∈ I, aI c I * EI c I (fun x =>
            SP.rhs9 (c.p j) c.k I.card (Ly.u (I.card - 1)) (Ly.g I.card) (Ly.s I.card) Cerr
            (univ.filter (fun ℓ => Function.update x j (some ℓ) ∈ S)) (decide (x ∈ S))) :=
          (reindex c (fun I j => aI c I * EI c I (fun x =>
            SP.rhs9 (c.p j) c.k I.card (Ly.u (I.card - 1)) (Ly.g I.card) (Ly.s I.card) Cerr
            (univ.filter (fun ℓ => Function.update x j (some ℓ) ∈ S)) (decide (x ∈ S))))).symm
      _ ≤ _ := by
          refine Finset.sum_le_sum (fun I _ => Finset.sum_le_sum (fun j hj => ?_))
          refine mul_le_mul_of_nonneg_left (EI_mono c I (fun x _ => hHs j I.card _ _
            (Finset.card_pos.2 ⟨j, hj⟩) ?_)) (aI_pos hN I).le
          simpa using Finset.card_le_univ I
  -- Step B: Lemma 4
  have h4 := lemma4_real (univ : Finset (Fin c.n)).powerset (wI c Ly) (θ c S) (θ c S ∅) ha0
    (fun I _ => wI_pos hN I) (fun I _ => θ_nonneg c S I) (fun I _ => θ_le_one c S I)
  have h5 : ∑ I ∈ (univ : Finset (Fin c.n)).powerset, wI c Ly I * negMulLog (θ c S I) ≤
      ∑ J ∈ (univ : Finset (Fin c.n)).powerset,
        wI c Ly J * ∑ j ∈ univ \ J, EI c J (fun x => negMulLog (tj c S j x)) :=
    Finset.sum_le_sum (fun I _ => mul_le_mul_of_nonneg_left (ent_state c S I) (wI_pos hN I).le)
  -- abbreviations
  obtain ⟨W, hWd⟩ : ∃ W, W = ∑ I ∈ (univ : Finset (Fin c.n)).powerset, wI c Ly I := ⟨_, rfl⟩
  obtain ⟨cS, hcSd⟩ : ∃ cS, cS = ∑ I ∈ (univ : Finset (Fin c.n)).powerset,
      wI c Ly I * θ c S I := ⟨_, rfl⟩
  obtain ⟨S1, hS1d⟩ : ∃ S1, S1 = ∑ I ∈ (univ : Finset (Fin c.n)).powerset,
      wI c Ly I * |θ c S I - θ c S ∅| := ⟨_, rfl⟩
  obtain ⟨X, hXd⟩ : ∃ X, X = ∑ I ∈ (univ : Finset (Fin c.n)).powerset.erase ∅, wI c Ly I :=
    ⟨_, rfl⟩
  obtain ⟨Lt, hLtd⟩ : ∃ Lt, Lt = ∑ J ∈ (univ : Finset (Fin c.n)).powerset,
      wI c Ly J * ∑ j ∈ univ \ J, EI c J (fun x => negMulLog (tj c S j x)) := ⟨_, rfl⟩
  have hBl : cS * Real.log (W / cS) ≤ Lt + ∑ I ∈ (univ : Finset (Fin c.n)).powerset,
      wI c Ly I * (dM c S I + Real.log (W / wI c Ly I) * dP c S I) := by
    rw [← hWd, ← hcSd] at h4; rw [← hLtd] at h5
    have e : ∑ I ∈ (univ : Finset (Fin c.n)).powerset, wI c Ly I *
        (max (θ c S ∅ - θ c S I) 0 + Real.log (W / wI c Ly I) * max (θ c S I - θ c S ∅) 0) =
        ∑ I ∈ (univ : Finset (Fin c.n)).powerset,
          wI c Ly I * (dM c S I + Real.log (W / wI c Ly I) * dP c S I) := rfl
    linarith
  have hL0 : 0 ≤ Real.log P := by linarith
  -- the T sums
  have hTs : ∑ I ∈ (univ : Finset (Fin c.n)).powerset, (I.card : ℝ) *
      (wI c Ly I * Real.log P * (zf c Ly I.card * dP c S I + 1 / 4 * dM c S I)) -
      (4 * c.k * c.n / P ^ 2) * Real.log P * S1 ≤
      ∑ J ∈ (univ : Finset (Fin c.n)).powerset, ∑ j ∈ univ \ J, Tlow c Ly S P J j := by
    unfold Tlow
    simp only [Finset.sum_sub_distrib]
    have e1 : ∑ J ∈ (univ : Finset (Fin c.n)).powerset, ∑ j ∈ univ \ J,
        wI c Ly (insert j J) * Real.log P *
          (zf c Ly (J.card + 1) * dP c S (insert j J) + 1 / 4 * dM c S (insert j J)) =
        ∑ I ∈ (univ : Finset (Fin c.n)).powerset, (I.card : ℝ) *
          (wI c Ly I * Real.log P * (zf c Ly I.card * dP c S I + 1 / 4 * dM c S I)) := by
      have := (reindex c (fun I _ => wI c Ly I * Real.log P *
        (zf c Ly I.card * dP c S I + 1 / 4 * dM c S I))).symm
      rw [show (∑ J ∈ (univ : Finset (Fin c.n)).powerset, ∑ j ∈ univ \ J,
          wI c Ly (insert j J) * Real.log P *
            (zf c Ly (J.card + 1) * dP c S (insert j J) + 1 / 4 * dM c S (insert j J))) =
          ∑ J ∈ (univ : Finset (Fin c.n)).powerset, ∑ j ∈ univ \ J,
          wI c Ly (insert j J) * Real.log P *
            (zf c Ly (insert j J).card * dP c S (insert j J) + 1 / 4 * dM c S (insert j J)) from
        Finset.sum_congr rfl (fun J _ => Finset.sum_congr rfl (fun j hj => by
          rw [Finset.card_insert_of_notMem (Finset.mem_sdiff.1 hj).2]))]
      rw [this]
      refine Finset.sum_congr rfl (fun I _ => ?_)
      rw [Finset.sum_const, nsmul_eq_mul]
    have e2 : ∑ J ∈ (univ : Finset (Fin c.n)).powerset, ∑ j ∈ univ \ J,
        2 * c.k * Real.log P * wI c Ly (insert j J) * |θ c S J - θ c S ∅| ≤
        (4 * c.k * c.n / P ^ 2) * Real.log P * S1 := by
      rw [hS1d, Finset.mul_sum]
      refine Finset.sum_le_sum (fun J _ => ?_)
      by_cases hJ : J = ∅
      · subst hJ; simp
      · calc ∑ j ∈ univ \ J, 2 * c.k * Real.log P * wI c Ly (insert j J) * |θ c S J - θ c S ∅|
            ≤ ∑ j ∈ univ \ J, 2 * c.k * Real.log P * (2 * wI c Ly J / P ^ 2) *
                |θ c S J - θ c S ∅| := by
              refine Finset.sum_le_sum (fun j hj => ?_)
              have h1 := wI_ratio hN J hJ j (Finset.mem_sdiff.1 hj).2
              have hw : wI c Ly (insert j J) ≤ 2 * wI c Ly J / P ^ 2 := by
                rw [le_div_iff₀ (by positivity)]; exact h1
              have : 0 ≤ 2 * (c.k : ℝ) * Real.log P := by positivity
              exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw this) (abs_nonneg _)
          _ = ((univ \ J).card : ℝ) * (2 * c.k * Real.log P * (2 * wI c Ly J / P ^ 2) *
                |θ c S J - θ c S ∅|) := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (c.n : ℝ) * (2 * c.k * Real.log P * (2 * wI c Ly J / P ^ 2) *
                |θ c S J - θ c S ∅|) := by
              apply mul_le_mul_of_nonneg_right _ (by have := (wI_pos hN J).le; positivity)
              have : (univ \ J).card ≤ c.n := by
                have := Finset.card_le_univ (univ \ J); simpa using this
              exact_mod_cast this
          _ = 4 * c.k * c.n / P ^ 2 * Real.log P * (wI c Ly J * |θ c S J - θ c S ∅|) := by
              field_simp
              try ring
    linarith
  -- the E sums
  have hEs : wI c Ly ∅ * Real.log P / (24 * P ^ c.k) * (θ c S ∅ * (1 - θ c S ∅)) -
      (4 * Cerr * c.k * c.n / T ^ 4) * Real.log P * (S1 + 2 * (θ c S ∅ * (1 - θ c S ∅)) * X) ≤
      ∑ J ∈ (univ : Finset (Fin c.n)).powerset, ∑ j ∈ univ \ J, Elow c Ly S P T Cerr J j := by
    rw [← Finset.add_sum_erase _ _ (Finset.empty_mem_powerset _)]
    have e0 : ∑ j ∈ univ \ (∅ : Finset (Fin c.n)), Elow c Ly S P T Cerr ∅ j =
        wI c Ly ∅ * Real.log P / (24 * P ^ c.k) *
          ∑ j, EI c ∅ (fun x => tj c S j x * (1 - tj c S j x)) := by
      rw [Finset.sdiff_empty, Finset.mul_sum]
      exact Finset.sum_congr rfl (fun j _ => by simp [Elow])
    have hv := var_empty c S
    have hc0 : 0 ≤ wI c Ly ∅ * Real.log P / (24 * P ^ c.k) := by positivity
    have h1 : wI c Ly ∅ * Real.log P / (24 * P ^ c.k) * (θ c S ∅ * (1 - θ c S ∅)) ≤
        ∑ j ∈ univ \ (∅ : Finset (Fin c.n)), Elow c Ly S P T Cerr ∅ j := by
      rw [e0]; exact mul_le_mul_of_nonneg_left hv hc0
    have hper : ∀ J ∈ (univ : Finset (Fin c.n)).powerset.erase ∅,
        -((4 * Cerr * c.k * c.n / T ^ 4) * Real.log P *
          (wI c Ly J * |θ c S J - θ c S ∅| + 2 * (θ c S ∅ * (1 - θ c S ∅)) * wI c Ly J)) ≤
        ∑ j ∈ univ \ J, Elow c Ly S P T Cerr J j := by
      intro J hJ
      have hJ0 : J ≠ ∅ := Finset.ne_of_mem_erase hJ
      have e : ∀ j ∈ univ \ J, Elow c Ly S P T Cerr J j =
          -(4 * Cerr * c.k / T ^ 4 * Real.log P) * wI c Ly J * min (θ c S J) (1 - θ c S J) :=
        fun j _ => by simp [Elow, hJ0]
      rw [Finset.sum_congr rfl e, Finset.sum_const, nsmul_eq_mul]
      have hm := min_le_aux (θ c S ∅) (θ c S J) ha0 ha1
      have hmin0 : 0 ≤ min (θ c S J) (1 - θ c S J) :=
        le_min (θ_nonneg c S J) (by linarith [θ_le_one c S J])
      have hcard : ((univ \ J).card : ℝ) ≤ c.n := by
        have := Finset.card_le_univ (univ \ J); simp at this; exact_mod_cast this
      have hwJ := (wI_pos hN J).le
      have hCe := hN.hCerr
      have hK : 0 ≤ 4 * Cerr * c.k / T ^ 4 * Real.log P * wI c Ly J := by positivity
      have h3 : ((univ \ J).card : ℝ) * (4 * Cerr * c.k / T ^ 4 * Real.log P * wI c Ly J *
          min (θ c S J) (1 - θ c S J)) ≤ (c.n : ℝ) * (4 * Cerr * c.k / T ^ 4 * Real.log P *
          wI c Ly J * (|θ c S J - θ c S ∅| + 2 * θ c S ∅ * (1 - θ c S ∅))) := by
        apply mul_le_mul hcard _ (by positivity) (by positivity)
        exact mul_le_mul_of_nonneg_left hm hK
      have e4 : (4 * Cerr * c.k * c.n / T ^ 4) * Real.log P *
          (wI c Ly J * |θ c S J - θ c S ∅| + 2 * (θ c S ∅ * (1 - θ c S ∅)) * wI c Ly J) =
          (c.n : ℝ) * (4 * Cerr * c.k / T ^ 4 * Real.log P *
          wI c Ly J * (|θ c S J - θ c S ∅| + 2 * θ c S ∅ * (1 - θ c S ∅))) := by ring
      have e5 : ((univ \ J).card : ℝ) * (-(4 * Cerr * c.k / T ^ 4 * Real.log P) * wI c Ly J *
          min (θ c S J) (1 - θ c S J)) = -(((univ \ J).card : ℝ) * (4 * Cerr * c.k / T ^ 4 *
          Real.log P * wI c Ly J * min (θ c S J) (1 - θ c S J))) := by ring
      rw [e4, e5]; linarith
    have hsum := Finset.sum_le_sum hper
    have hS1' : ∑ J ∈ (univ : Finset (Fin c.n)).powerset.erase ∅,
        wI c Ly J * |θ c S J - θ c S ∅| ≤ S1 := by
      rw [hS1d]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
        (fun I _ _ => mul_nonneg (wI_pos hN I).le (abs_nonneg _))
    have hKK : 0 ≤ 4 * Cerr * c.k * c.n / T ^ 4 * Real.log P := by
      have := hN.hCerr; positivity
    have e6 : ∑ J ∈ (univ : Finset (Fin c.n)).powerset.erase ∅,
        -((4 * Cerr * c.k * c.n / T ^ 4) * Real.log P *
          (wI c Ly J * |θ c S J - θ c S ∅| + 2 * (θ c S ∅ * (1 - θ c S ∅)) * wI c Ly J)) =
        -((4 * Cerr * c.k * c.n / T ^ 4) * Real.log P *
          (∑ J ∈ (univ : Finset (Fin c.n)).powerset.erase ∅, wI c Ly J * |θ c S J - θ c S ∅| +
            2 * (θ c S ∅ * (1 - θ c S ∅)) * X)) := by
      rw [Finset.sum_neg_distrib, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, hXd]
    rw [e6] at hsum
    have : (4 * Cerr * c.k * c.n / T ^ 4) * Real.log P *
        (∑ J ∈ (univ : Finset (Fin c.n)).powerset.erase ∅, wI c Ly J * |θ c S J - θ c S ∅| +
          2 * (θ c S ∅ * (1 - θ c S ∅)) * X) ≤ (4 * Cerr * c.k * c.n / T ^ 4) * Real.log P *
        (S1 + 2 * (θ c S ∅ * (1 - θ c S ∅)) * X) := by
      apply mul_le_mul_of_nonneg_left _ hKK; linarith
    linarith
  -- numerical constants
  have hδ1 := delta1 hN
  have hδ2 := delta2 hN
  have hX0 : 0 ≤ X := by rw [hXd]; exact Finset.sum_nonneg (fun I _ => (wI_pos hN I).le)
  have hXP : X * P ^ c.k ≤ 6 * c.n * wI c Ly ∅ := by rw [hXd]; exact hsumw
  have haa : 0 ≤ θ c S ∅ * (1 - θ c S ∅) := mul_nonneg ha0 (by linarith)
  have hδ3 := delta3 hN X (wI c Ly ∅) (Real.log P) (θ c S ∅ * (1 - θ c S ∅)) hX0 hXP hL0 haa hw0.le
  have hW2' : W ≤ 2 * wI c Ly ∅ := by rw [hWd]; exact hW2
  have hpsum := Finset.sum_le_sum (fun I (_ : I ∈ (univ : Finset (Fin c.n)).powerset) =>
    per_I_bound hN S W hWd hW2' I)
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← hS1d] at hpsum
  have hS10 : 0 ≤ S1 := by
    rw [hS1d]; exact Finset.sum_nonneg (fun I _ => mul_nonneg (wI_pos hN I).le (abs_nonneg _))
  have hδ : (4 * c.k * c.n / P ^ 2) * Real.log P * S1 +
      (4 * Cerr * c.k * c.n / T ^ 4) * Real.log P * S1 ≤ Real.log P / 100 * S1 := by
    have h1 : (4 * c.k * c.n / P ^ 2 + 4 * Cerr * c.k * c.n / T ^ 4) * (Real.log P * S1) ≤
        (1 / 200 + 1 / 200) * (Real.log P * S1) :=
      mul_le_mul_of_nonneg_right (add_le_add hδ1 hδ2) (mul_nonneg hL0 hS10)
    linarith
  have hw24 : wI c Ly ∅ * Real.log P / (24 * P ^ c.k) * (θ c S ∅ * (1 - θ c S ∅)) =
      2 * (wI c Ly ∅ * Real.log P / (48 * P ^ c.k) * (θ c S ∅ * (1 - θ c S ∅))) := by
    field_simp; try ring
  have hsplitA : ∑ J ∈ (univ : Finset (Fin c.n)).powerset, ∑ j ∈ univ \ J,
      (wI c Ly J * EI c J (fun x => negMulLog (tj c S j x)) + Tlow c Ly S P J j +
        Elow c Ly S P T Cerr J j) = Lt + ∑ J ∈ (univ : Finset (Fin c.n)).powerset,
        ∑ j ∈ univ \ J, Tlow c Ly S P J j + ∑ J ∈ (univ : Finset (Fin c.n)).powerset,
        ∑ j ∈ univ \ J, Elow c Ly S P T Cerr J j := by
    rw [hLtd]; simp only [Finset.sum_add_distrib, Finset.mul_sum]
  rw [hsplitA] at hA
  have hfib : cS * Real.log (W / cS) +
      wI c Ly ∅ * Real.log P / (48 * P ^ c.k) * (θ c S ∅ * (1 - θ c S ∅)) +
      Real.log P / 10 * S1 ≤ c.fiberSum Hs S := by
    linarith
  -- the final form (13)
  rw [dS_eq, dimL_eq, ← hWd, ← hcSd]
  have hWpos : 0 < W := by rw [hWd, hWsplit]; linarith
  have hcS0 : 0 ≤ cS := by
    rw [hcSd]; exact Finset.sum_nonneg (fun I _ => mul_nonneg (wI_pos hN I).le (θ_nonneg c S I))
  have hcSW : cS ≤ W := by
    rw [hcSd, hWd]
    exact Finset.sum_le_sum (fun I _ => by
      have := θ_le_one c S I; have := (wI_pos hN I).le
      calc wI c Ly I * θ c S I ≤ wI c Ly I * 1 := mul_le_mul_of_nonneg_left (θ_le_one c S I) this
        _ = wI c Ly I := mul_one _)
  have hrp : P ^ (-(c.k : ℝ)) = (P ^ c.k)⁻¹ := by
    rw [Real.rpow_neg hP.le, Real.rpow_natCast]
  rw [hrp]
  have hdev : W * |cS / W - θ c S ∅| ≤ S1 := by
    have e : W * |cS / W - θ c S ∅| = |cS - θ c S ∅ * W| := by
      rw [← abs_of_pos hWpos, ← abs_mul, abs_of_pos hWpos]; congr 1; field_simp
    rw [e, hcSd, hWd, Finset.mul_sum, ← Finset.sum_sub_distrib, hS1d]
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) (le_of_eq (Finset.sum_congr rfl (fun I _ => ?_)))
    rw [show wI c Ly I * θ c S I - θ c S ∅ * wI c Ly I = wI c Ly I * (θ c S I - θ c S ∅) by ring,
      abs_mul, abs_of_pos (wI_pos hN I)]
  have hfin := final_bound W cS (θ c S ∅) S1 (wI c Ly ∅) (Real.log P) (P ^ c.k) hWpos hcS0 hcSW
    ha0 ha1 hW2' hdev hL0 (le_trans hP1 hPk1) hS10
  linarith

end

end EntAux
end SpherePack
