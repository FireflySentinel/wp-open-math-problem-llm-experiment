import SpherePack.EntBlock

/-!
# Numerical facts for one prefix ((14), (15) of the proof)
-/

open Finset Real

set_option linter.unusedSectionVars false

noncomputable section
namespace SpherePack
namespace EntAux

/-- numerical hypotheses for one prefix configuration -/
structure Num5 (c : Config) (Ly : Layers) (P T Cerr : ℝ) : Prop where
  hT : 3 ≤ T
  hlogT : 1 ≤ Real.log T
  hP : T ^ (400 : ℕ) ≤ P
  hk : 16 ≤ c.k
  hnkL : (c.n : ℝ) * c.k * Real.log P ≤ T
  hp : ∀ j, P ≤ c.p j ∧ (c.p j : ℝ) ≤ P * (1 + 1 / c.k)
  hs : ∀ l, Ly.s l = sSeq c.k l
  hU : T ^ (8 : ℕ) ≤ Ly.U
  hg1 : Ly.g 1 = 1
  hg : ∀ l, 2 ≤ l → Ly.g l = ⌊P ^ ((c.k : ℝ) - Ly.s l) / T ^ (4 : ℕ)⌋₊
  hCerr : 0 ≤ Cerr
  hCT : 2304 * Cerr ≤ T ^ 2

lemma one_add_inv_pow_le (k : ℕ) (hk : 1 ≤ k) : (1 + 1 / (k : ℝ)) ^ k ≤ 3 := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have h1 : 1 + 1 / (k : ℝ) ≤ Real.exp (1 / k) := by linarith [Real.add_one_le_exp (1 / (k : ℝ))]
  have h2 : (1 + 1 / (k : ℝ)) ^ k ≤ Real.exp (1 / k) ^ k := pow_le_pow_left₀ (by positivity) h1 k
  rw [← Real.exp_nat_mul, mul_one_div_cancel hk0.ne'] at h2
  have := Real.exp_one_lt_d9
  linarith

lemma sum_Icc_eq_sSum (k l : ℕ) : ∑ h ∈ Icc 1 l, (sSeq k h : ℝ) = (sSum k l : ℝ) := by
  induction l with
  | zero => simp [sSum]
  | succ l ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih, sSum_succ]; push_cast; ring

section
variable {c : Config} {Ly : Layers} {P T Cerr : ℝ} (hN : Num5 c Ly P T Cerr)
include hN

lemma T_pos : 0 < T := by linarith [hN.hT]
lemma T_one : 1 ≤ T := by linarith [hN.hT]
lemma P_ge_T : T ≤ P := le_trans (le_self_pow₀ (T_one hN) (by norm_num)) hN.hP
lemma P_pos : 0 < P := lt_of_lt_of_le (T_pos hN) (P_ge_T hN)
lemma P_one : 1 ≤ P := le_trans (T_one hN) (P_ge_T hN)

lemma L_ge : 400 * Real.log T ≤ Real.log P := by
  have := Real.log_le_log (pow_pos (T_pos hN) 400) hN.hP
  rwa [Real.log_pow, Nat.cast_ofNat] at this

lemma L_ge400 : 400 ≤ Real.log P := by nlinarith [L_ge hN, hN.hlogT]

lemma k_ge : (16 : ℝ) ≤ c.k := by exact_mod_cast hN.hk

lemma nk_le : (c.n : ℝ) * c.k ≤ T := by
  have h := hN.hnkL
  have hL := L_ge400 hN
  have : (0 : ℝ) ≤ c.n * c.k := by positivity
  nlinarith

lemma n_le : (c.n : ℝ) ≤ T := by
  have := nk_le hN; have := k_ge hN
  have : (0 : ℝ) ≤ c.n := by positivity
  nlinarith

lemma knn_le : (c.k : ℝ) * c.n * c.n ≤ T ^ 2 := by
  have h1 := nk_le hN; have h2 := n_le hN
  have : (0 : ℝ) ≤ c.n := by positivity
  have : (0 : ℝ) ≤ c.n * c.k := by positivity
  nlinarith

lemma logp_ge (j : Fin c.n) : Real.log P ≤ Real.log (c.p j) :=
  Real.log_le_log (P_pos hN) (hN.hp j).1

lemma logp_le (j : Fin c.n) : Real.log (c.p j) ≤ Real.log P + 1 / c.k := by
  have hk0 : (0 : ℝ) < c.k := by linarith [k_ge hN]
  have h1 : Real.log (c.p j) ≤ Real.log (P * (1 + 1 / c.k)) :=
    Real.log_le_log (lt_of_lt_of_le (P_pos hN) (hN.hp j).1) (hN.hp j).2
  rw [Real.log_mul (P_pos hN).ne' (by positivity)] at h1
  have h2 := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 1 + 1 / c.k)
  linarith

lemma logp_le2 (j : Fin c.n) : Real.log (c.p j) ≤ 2 * Real.log P := by
  have := logp_le hN j; have := L_ge400 hN; have := k_ge hN
  have : 1 / (c.k : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
  linarith

lemma Pk_ge : T ≤ P ^ c.k := by
  have := P_ge_T hN
  exact le_trans this (le_self_pow₀ (P_one hN) (by have := hN.hk; omega))

lemma Pk_ge3 : 3 ≤ P ^ c.k := le_trans hN.hT (Pk_ge hN)

lemma Aj_ge (j : Fin c.n) : P ^ c.k / 2 ≤ Aj c j := by
  unfold Aj
  have := pow_le_pow_left₀ (P_pos hN).le (hN.hp j).1 c.k
  have := Pk_ge3 hN
  linarith

lemma Aj_pos (j : Fin c.n) : 0 < Aj c j := by
  have := Aj_ge hN j; have := Pk_ge3 hN; linarith

lemma Aj_le (j : Fin c.n) : Aj c j ≤ 3 * P ^ c.k := by
  unfold Aj
  have h1 := pow_le_pow_left₀ (by positivity) (hN.hp j).2 c.k
  rw [mul_pow] at h1
  have h2 := one_add_inv_pow_le c.k (by have := hN.hk; omega)
  have h3 : (0 : ℝ) ≤ P ^ c.k := by have := P_pos hN; positivity
  nlinarith

lemma logAj_le (j : Fin c.n) : Real.log (Aj c j) ≤ c.k * Real.log P + 1 := by
  have hp0 : (0 : ℝ) < c.p j := lt_of_lt_of_le (P_pos hN) (hN.hp j).1
  have h1 : Real.log (Aj c j) ≤ Real.log ((c.p j : ℝ) ^ c.k) :=
    Real.log_le_log (Aj_pos hN j) (by unfold Aj; linarith)
  rw [Real.log_pow] at h1
  have h2 := logp_le hN j
  have hk0 : (0 : ℝ) < c.k := by linarith [k_ge hN]
  have : (c.k : ℝ) * (Real.log P + 1 / c.k) = c.k * Real.log P + 1 := by field_simp
  nlinarith

lemma s_one : Ly.s 1 = c.k := by rw [hN.hs, sSeq_one]

lemma s_ge (l : ℕ) (hl : 2 ≤ l) : 2 ≤ Ly.s l := by
  rw [hN.hs]; exact two_le_sSeq c.k (by have := hN.hk; omega) l hl

lemma s_le (l : ℕ) (hl : 2 ≤ l) : Ly.s l ≤ c.k - 1 := by
  rw [hN.hs]; exact sSeq_le_km1 c.k (by have := hN.hk; omega) l hl

/-- the real quantity inside the floor defining g_l -/
lemma g_bounds (l : ℕ) (hl : 2 ≤ l) :
    1 ≤ Ly.g l ∧ (Ly.g l : ℝ) * T ^ 4 ≤ P ^ (c.k - Ly.s l) ∧
      P ^ (c.k - Ly.s l) ≤ 2 * (Ly.g l : ℝ) * T ^ 4 := by
  have hs1 := s_ge hN l hl
  have hs2 := s_le hN l hl
  have hk := hN.hk
  have he : ((c.k : ℝ) - Ly.s l) = ((c.k - Ly.s l : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega)]
  have hT4 : (0 : ℝ) < T ^ 4 := by have := T_pos hN; positivity
  set x := P ^ (c.k - Ly.s l) / T ^ 4 with hx
  have hgx : Ly.g l = ⌊x⌋₊ := by rw [hN.hg l hl, he, Real.rpow_natCast]
  have hx1 : 1 ≤ x := by
    rw [hx, le_div_iff₀ hT4, one_mul]
    have h1 : P ≤ P ^ (c.k - Ly.s l) := le_self_pow₀ (P_one hN) (by omega)
    have h2 : T ^ 4 ≤ T ^ (400 : ℕ) := pow_le_pow_right₀ (T_one hN) (by norm_num)
    linarith [hN.hP]
  have hg1 : 1 ≤ ⌊x⌋₊ := Nat.one_le_floor_iff _ |>.2 hx1
  have hfl := Nat.floor_le (by linarith : (0 : ℝ) ≤ x)
  have hlt := Nat.lt_floor_add_one x
  have hg1' : (1 : ℝ) ≤ ⌊x⌋₊ := by exact_mod_cast hg1
  refine ⟨by rw [hgx]; exact hg1, ?_, ?_⟩
  · rw [hgx]; rw [hx] at hfl; rwa [le_div_iff₀ hT4] at hfl
  · rw [hgx]
    have : x ≤ 2 * ⌊x⌋₊ := by linarith
    rw [hx, div_le_iff₀ hT4] at this; linarith

lemma g_ge_one (l : ℕ) (hl : 1 ≤ l) : 1 ≤ Ly.g l := by
  rcases Nat.lt_or_ge l 2 with h | h
  · have : l = 1 := by omega
    rw [this, hN.hg1]
  · exact (g_bounds hN l h).1

lemma g_le (l : ℕ) (hl : 2 ≤ l) : (Ly.g l : ℝ) ≤ P ^ (c.k - 2) := by
  obtain ⟨_, h2, _⟩ := g_bounds hN l hl
  have hs1 := s_ge hN l hl
  have hT4 : (1 : ℝ) ≤ T ^ 4 := one_le_pow₀ (T_one hN)
  have h3 : P ^ (c.k - Ly.s l) ≤ P ^ (c.k - 2) := pow_le_pow_right₀ (P_one hN) (by omega)
  have : (0 : ℝ) ≤ Ly.g l := by positivity
  nlinarith

lemma log_g_ge (l : ℕ) (hl : 1 ≤ l) :
    ((c.k : ℝ) - Ly.s l) * Real.log P - Real.log 2 - 4 * Real.log T ≤ Real.log (Ly.g l) := by
  rcases Nat.lt_or_ge l 2 with h | h
  · have hl1 : l = 1 := by omega
    rw [hl1, hN.hg1, s_one hN]
    simp only [sub_self, zero_mul, Nat.cast_one, Real.log_one]
    have := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)
    have := hN.hlogT
    linarith
  · obtain ⟨hg1, _, h3⟩ := g_bounds hN l h
    have hs2 := s_le hN l h
    have hg0 : (0 : ℝ) < Ly.g l := by exact_mod_cast hg1
    have hT : 0 < T := T_pos hN
    have hPe : 0 < P ^ (c.k - Ly.s l) := pow_pos (P_pos hN) _
    have h4 := Real.log_le_log hPe h3
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) hg0.ne',
      Real.log_pow, Real.log_pow, Nat.cast_sub (by omega)] at h4
    push_cast at h4
    linarith

lemma u_zero : Ly.u 0 = Ly.U := by simp [Layers.u]

lemma u_succ (l : ℕ) : Ly.u (l + 1) = Ly.u l * Ly.g (l + 1) := by
  unfold Layers.u; rw [Finset.prod_Icc_succ_top (by omega)]; ring

lemma U_ge : T ^ 8 ≤ (Ly.U : ℝ) := hN.hU

lemma U_pos : (0 : ℝ) < Ly.U := lt_of_lt_of_le (by have := T_pos hN; positivity) (U_ge hN)

lemma u_ge_U (l : ℕ) : (Ly.U : ℝ) ≤ Ly.u l := by
  induction l with
  | zero => rw [u_zero hN]
  | succ l ih =>
    rw [u_succ hN, Nat.cast_mul]
    have : (1 : ℝ) ≤ Ly.g (l + 1) := by exact_mod_cast g_ge_one hN (l + 1) (by omega)
    have := U_pos hN
    nlinarith

lemma u_pos (l : ℕ) : (0 : ℝ) < Ly.u l := lt_of_lt_of_le (U_pos hN) (u_ge_U hN l)

lemma u_le (l : ℕ) (hl : 1 ≤ l) :
    (Ly.u l : ℝ) * P ^ (c.k - 2) ≤ Ly.U * (P ^ (c.k - 2)) ^ l := by
  induction l with
  | zero => omega
  | succ l ih =>
    rw [u_succ hN, Nat.cast_mul, pow_succ]
    rcases Nat.eq_zero_or_pos l with h0 | hpos
    · subst h0; rw [hN.hg1, u_zero hN]; simp
    · have h1 := ih hpos
      have h2 := g_le hN (l + 1) (by omega)
      have hu0 : (0 : ℝ) ≤ Ly.u l := (u_pos hN l).le
      have hG0 : (0 : ℝ) ≤ P ^ (c.k - 2) := by have := P_pos hN; positivity
      have h3 : (Ly.u l : ℝ) * Ly.g (l + 1) ≤ Ly.u l * P ^ (c.k - 2) :=
        mul_le_mul_of_nonneg_left h2 hu0
      calc (Ly.u l : ℝ) * Ly.g (l + 1) * P ^ (c.k - 2)
          ≤ Ly.u l * P ^ (c.k - 2) * P ^ (c.k - 2) := mul_le_mul_of_nonneg_right h3 hG0
        _ ≤ Ly.U * (P ^ (c.k - 2)) ^ l * P ^ (c.k - 2) := mul_le_mul_of_nonneg_right h1 hG0
        _ = Ly.U * ((P ^ (c.k - 2)) ^ l * P ^ (c.k - 2)) := by ring

lemma log_u_ge (l : ℕ) :
    l * c.k * Real.log P - Real.log P * sSum c.k l - l * (Real.log 2 + 4 * Real.log T) ≤
      Real.log (Ly.u l) - Real.log Ly.U := by
  have hU := U_pos hN
  have hprod : (Ly.u l : ℝ) = Ly.U * ∏ h ∈ Icc 1 l, (Ly.g h : ℝ) := by
    unfold Layers.u; push_cast; ring
  have hg0 : ∀ h ∈ Icc 1 l, (Ly.g h : ℝ) ≠ 0 := fun h hh => by
    have := g_ge_one hN h (Finset.mem_Icc.1 hh).1
    have : (1 : ℝ) ≤ Ly.g h := by exact_mod_cast this
    linarith
  rw [hprod, Real.log_mul hU.ne' (Finset.prod_ne_zero_iff.2 hg0), Real.log_prod hg0]
  have hsum : ∑ h ∈ Icc 1 l, (((c.k : ℝ) - Ly.s h) * Real.log P - Real.log 2 - 4 * Real.log T) ≤
      ∑ h ∈ Icc 1 l, Real.log (Ly.g h) :=
    Finset.sum_le_sum (fun h hh => log_g_ge hN h (Finset.mem_Icc.1 hh).1)
  have hs : ∑ h ∈ Icc 1 l, ((Ly.s h : ℕ) : ℝ) = sSum c.k l := by
    rw [← sum_Icc_eq_sSum]; exact Finset.sum_congr rfl (fun h _ => by rw [hN.hs])
  have hcalc : ∑ h ∈ Icc 1 l, (((c.k : ℝ) - Ly.s h) * Real.log P - Real.log 2 - 4 * Real.log T) =
      l * c.k * Real.log P - Real.log P * sSum c.k l - l * (Real.log 2 + 4 * Real.log T) := by
    rw [← hs]
    simp only [Finset.sum_sub_distrib, ← Finset.sum_mul, Nat.card_Icc, Finset.sum_const,
      nsmul_eq_mul]
    push_cast; ring
  linarith

/-! ### the weights (14) -/

lemma aI_insert (J : Finset (Fin c.n)) (j : Fin c.n) (hj : j ∉ J) :
    aI c J = Aj c j * aI c (insert j J) := by
  unfold aI
  have : univ \ J = insert j (univ \ insert j J) := by
    ext i; by_cases h : i = j
    · subst h; simp [hj]
    · simp [h]
  rw [this, Finset.prod_insert (by simp)]

lemma aI_pos (I : Finset (Fin c.n)) : 0 < aI c I := Finset.prod_pos (fun j _ => Aj_pos hN j)

lemma wI_pos (I : Finset (Fin c.n)) : 0 < wI c Ly I := mul_pos (u_pos hN _) (aI_pos hN I)

lemma wI_insert (J : Finset (Fin c.n)) (j : Fin c.n) (hj : j ∉ J) :
    wI c Ly (insert j J) * Aj c j = wI c Ly J * Ly.g (J.card + 1) := by
  unfold wI
  rw [Finset.card_insert_of_notMem hj, u_succ hN, aI_insert hN J j hj, Nat.cast_mul]; ring

lemma wI_ratio (J : Finset (Fin c.n)) (hJ : J ≠ ∅) (j : Fin c.n) (hj : j ∉ J) :
    wI c Ly (insert j J) * P ^ 2 ≤ 2 * wI c Ly J := by
  have h1 := wI_insert hN J j hj
  have hc : 1 ≤ J.card := Finset.card_pos.2 (Finset.nonempty_iff_ne_empty.2 hJ)
  have h2 := g_le hN (J.card + 1) (by omega)
  have h3 := Aj_ge hN j
  have hk := hN.hk
  have hP : (0 : ℝ) < P := P_pos hN
  have hPk : P ^ c.k = P ^ (c.k - 2) * P ^ 2 := by rw [← pow_add]; congr 1; omega
  have hw0 := (wI_pos hN (insert j J)).le
  have hwJ := (wI_pos hN J).le
  have hA := Aj_pos hN j
  have hPk2 : 0 < P ^ (c.k - 2) := pow_pos hP _
  -- w(I) Aj = w(J) g ≤ w(J) P^(k-2), Aj ≥ P^(k-2) P^2 / 2
  have h4 : wI c Ly (insert j J) * Aj c j ≤ wI c Ly J * P ^ (c.k - 2) := by
    rw [h1]; exact mul_le_mul_of_nonneg_left h2 hwJ
  have h5 : wI c Ly (insert j J) * (P ^ (c.k - 2) * P ^ 2 / 2) ≤ wI c Ly (insert j J) * Aj c j := by
    rw [← hPk]; exact mul_le_mul_of_nonneg_left h3 hw0
  have h6 : wI c Ly (insert j J) * P ^ 2 * P ^ (c.k - 2) ≤ 2 * wI c Ly J * P ^ (c.k - 2) := by
    nlinarith
  exact le_of_mul_le_mul_right h6 hPk2

lemma wI_empty_insert (j : Fin c.n) : wI c Ly {j} * Aj c j = wI c Ly ∅ := by
  have h := wI_insert hN ∅ j (by simp)
  simp only [Finset.card_empty, zero_add, hN.hg1, Nat.cast_one, mul_one] at h
  simpa using h

/-- (14): the non-empty states carry little weight -/
lemma sum_wI_ne (hn : (c.n : ℝ) * 2 ≤ P ^ 2) :
    (∑ I ∈ (univ : Finset (Fin c.n)).powerset.erase ∅, wI c Ly I) * P ^ c.k ≤
      6 * c.n * wI c Ly ∅ := by
  set G : ℝ := P ^ (c.k - 2) with hG
  have hP := P_pos hN
  have hGpos : 0 < G := pow_pos hP _
  have hk := hN.hk
  have hPk : P ^ c.k = G * P ^ 2 := by rw [hG, ← pow_add]; congr 1; omega
  set r : Fin c.n → ℝ := fun j => G / Aj c j with hr
  have hr0 : ∀ j, 0 ≤ r j := fun j => div_nonneg hGpos.le (Aj_pos hN j).le
  have hrle : ∀ j, r j ≤ 2 / P ^ 2 := by
    intro j
    rw [hr, div_le_div_iff₀ (Aj_pos hN j) (by positivity)]
    have := Aj_ge hN j
    rw [hPk] at this
    nlinarith
  -- each non-empty state
  have hw : ∀ I ∈ (univ : Finset (Fin c.n)).powerset.erase ∅,
      wI c Ly I ≤ wI c Ly ∅ / G * ∏ j ∈ I, r j := by
    intro I hI
    have hI0 : I ≠ ∅ := Finset.ne_of_mem_erase hI
    have hc : 1 ≤ I.card := Finset.card_pos.2 (Finset.nonempty_iff_ne_empty.2 hI0)
    have hu := u_le hN I.card hc
    have hsplit : aI c ∅ = aI c I * ∏ j ∈ I, Aj c j := by
      unfold aI; rw [Finset.sdiff_empty, ← Finset.prod_sdiff (Finset.subset_univ I)]
    have hprodA : 0 < ∏ j ∈ I, Aj c j := Finset.prod_pos (fun j _ => Aj_pos hN j)
    have hprodr : ∏ j ∈ I, r j = G ^ I.card / ∏ j ∈ I, Aj c j := by
      rw [hr, Finset.prod_div_distrib, Finset.prod_const]
    rw [hprodr]
    unfold wI
    rw [hsplit, Finset.card_empty, u_zero hN]
    have haI := aI_pos hN I
    rw [div_mul_div_comm, le_div_iff₀ (by positivity)]
    have hUG : (Ly.u I.card : ℝ) * G ≤ Ly.U * G ^ I.card := hu
    have : (Ly.u I.card : ℝ) * aI c I * (G * ∏ j ∈ I, Aj c j) =
        ((Ly.u I.card : ℝ) * G) * (aI c I * ∏ j ∈ I, Aj c j) := by ring
    rw [this]
    have : (Ly.U : ℝ) * (aI c I * ∏ j ∈ I, Aj c j) * G ^ I.card =
        ((Ly.U : ℝ) * G ^ I.card) * (aI c I * ∏ j ∈ I, Aj c j) := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_right hUG (by positivity)
  have hsum1 : ∑ I ∈ (univ : Finset (Fin c.n)).powerset.erase ∅, ∏ j ∈ I, r j =
      ∏ j, (1 + r j) - 1 := by
    rw [Finset.prod_one_add, ← Finset.add_sum_erase _ _ (Finset.empty_mem_powerset _)]
    simp
  have hsr : ∑ j, r j ≤ 2 * c.n / P ^ 2 := by
    calc ∑ j, r j ≤ ∑ _j : Fin c.n, 2 / P ^ 2 := Finset.sum_le_sum (fun j _ => hrle j)
      _ = 2 * c.n / P ^ 2 := by simp; ring
  have hsr1 : ∑ j, r j ≤ 1 := by
    have : 2 * (c.n : ℝ) / P ^ 2 ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    linarith
  have hexp : ∏ j, (1 + r j) - 1 ≤ 3 * ∑ j, r j := by
    have h1 := Real.prod_one_add_le_exp_sum univ (fun j => hr0 j)
    set s := ∑ j, r j
    have hs0 : 0 ≤ s := Finset.sum_nonneg (fun j _ => hr0 j)
    have h2 : Real.exp s * (1 - s) ≤ 1 := by
      have := Real.add_one_le_exp (-s)
      have h3 : Real.exp s * Real.exp (-s) = 1 := by rw [← Real.exp_add]; simp
      nlinarith [Real.exp_pos s]
    have h4 : Real.exp s ≤ 3 := by
      have := Real.exp_le_exp.2 hsr1
      have := Real.exp_one_lt_d9
      linarith
    nlinarith
  calc (∑ I ∈ (univ : Finset (Fin c.n)).powerset.erase ∅, wI c Ly I) * P ^ c.k
      ≤ (∑ I ∈ (univ : Finset (Fin c.n)).powerset.erase ∅, wI c Ly ∅ / G * ∏ j ∈ I, r j) * P ^ c.k :=
        mul_le_mul_of_nonneg_right (Finset.sum_le_sum hw) (by positivity)
    _ = wI c Ly ∅ / G * (∏ j, (1 + r j) - 1) * P ^ c.k := by rw [← Finset.mul_sum, hsum1]
    _ ≤ wI c Ly ∅ / G * (3 * (2 * c.n / P ^ 2)) * P ^ c.k := by
        have : 0 ≤ wI c Ly ∅ / G := div_nonneg (wI_pos hN ∅).le hGpos.le
        gcongr
        linarith
    _ = 6 * c.n * wI c Ly ∅ := by rw [hPk]; field_simp; ring

end

end EntAux
end SpherePack
