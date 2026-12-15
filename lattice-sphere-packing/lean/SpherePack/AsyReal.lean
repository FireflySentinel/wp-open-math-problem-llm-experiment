import SpherePack.AsyAux

/-!
# Real-variable estimates for the proof of Lemma 8.2 and for (2.2)

Lipschitz bound for x log(1/x) on {0} ∪ [1/D, 1], the comparison of d phi(d_S/d) with the weighted sum
of the prefix entropies, the Stirling part of one term, and the count over the proper supports.
-/

open Real
noncomputable section
namespace SpherePack
namespace AsyAux

/-- x lies in {0} ∪ [1/D, 1] -/
def Zd (D x : ℝ) : Prop := 0 ≤ x ∧ x ≤ 1 ∧ (x = 0 ∨ 1 / D ≤ x)

lemma negMulLog_sub_le_of_le (D a b : ℝ) (hD : 1 ≤ D) (ha : 1 / D ≤ a) (hab : a ≤ b)
    (hb : b ≤ 1) : |negMulLog b - negMulLog a| ≤ (log D + 1) * (b - a) := by
  have hDpos : 0 < D := by linarith
  have ha0 : 0 < a := lt_of_lt_of_le (by positivity) ha
  have hb0 : 0 < b := lt_of_lt_of_le ha0 hab
  have hlogD : 0 ≤ log D := Real.log_nonneg hD
  have hloga : -log D ≤ log a := by
    have := Real.log_le_log (by positivity) ha
    rw [one_div, Real.log_inv] at this
    exact this
  have hlogb : log b ≤ 0 := Real.log_nonpos hb0.le hb
  have hba : 0 < b / a := div_pos hb0 ha0
  have h1 : log (b / a) ≤ b / a - 1 := Real.log_le_sub_one_of_pos hba
  have h2 : 1 - (b / a)⁻¹ ≤ log (b / a) := Real.one_sub_inv_le_log_of_pos hba
  rw [Real.log_div hb0.ne' ha0.ne'] at h1 h2
  rw [inv_div] at h2
  have h1' : a * (log b - log a) ≤ b - a := by
    have := mul_le_mul_of_nonneg_left h1 ha0.le
    have e : a * (b / a - 1) = b - a := by field_simp
    linarith
  have h2' : b - a ≤ b * (log b - log a) := by
    have := mul_le_mul_of_nonneg_left h2 hb0.le
    have e : b * (1 - a / b) = b - a := by field_simp
    linarith
  have p1 : 0 ≤ -log b * (b - a) := mul_nonneg (by linarith) (by linarith)
  have p2 : 0 ≤ log D * (b - a) := mul_nonneg hlogD (by linarith)
  have p3 : 0 ≤ (log a + log D) * (b - a) := mul_nonneg (by linarith) (by linarith)
  unfold negMulLog
  rw [abs_le]
  constructor
  · nlinarith
  · nlinarith

lemma negMulLog_lip (D a b : ℝ) (hD : 1 ≤ D) (ha : Zd D a) (hb : Zd D b) :
    |negMulLog a - negMulLog b| ≤ (log D + 1) * |a - b| := by
  wlog hab : a ≤ b generalizing a b
  · rw [abs_sub_comm, abs_sub_comm a b]
    exact this b a hb ha (le_of_not_ge hab)
  obtain ⟨ha0, ha1, ha'⟩ := ha
  obtain ⟨hb0, hb1, hb'⟩ := hb
  rw [abs_sub_comm, abs_sub_comm a b, abs_of_nonneg (sub_nonneg.mpr hab)]
  rcases ha' with rfl | ha'
  · simp only [Real.negMulLog_zero, sub_zero]
    rcases hb' with rfl | hb'
    · simp
    · have hDpos : 0 < D := by linarith
      have hbpos : 0 < b := lt_of_lt_of_le (by positivity) hb'
      have hlogb' : -log D ≤ log b := by
        have := Real.log_le_log (by positivity) hb'
        rw [one_div, Real.log_inv] at this
        exact this
      have hlogb : log b ≤ 0 := Real.log_nonpos hb0 hb1
      have hlogD : 0 ≤ log D := Real.log_nonneg hD
      unfold negMulLog
      rw [abs_of_nonneg (by nlinarith)]
      nlinarith
  · exact negMulLog_sub_le_of_le D a b hD ha' hab hb1

lemma entropy_cmp {ι : Type*} (s : Finset ι) (w y : ι → ℝ) (w0 y0 ν μ D : ℝ) (hD : 1 ≤ D)
    (hw : ∀ a ∈ s, 0 ≤ w a) (hw0 : 0 ≤ w0)
    (hy : ∀ a ∈ s, w a = 0 ∨ Zd D (y a)) (hy0 : Zd D y0) (hν : Zd D ν) (hμ : Zd D μ)
    (hμW : μ * (∑ a ∈ s, w a + w0) = ∑ a ∈ s, w a * y a + w0 * y0) :
    (∑ a ∈ s, w a + w0) * negMulLog μ - (∑ a ∈ s, w a * negMulLog (y a) + w0 * negMulLog y0) ≤
      2 * (log D + 1) * (∑ a ∈ s, w a * |y a - ν| + w0 * |y0 - ν|) := by
  set Λ := log D + 1 with hΛdef
  have hΛ : 0 ≤ Λ := by have := Real.log_nonneg hD; linarith
  have key : ∀ (ww yy : ℝ), 0 ≤ ww → (ww = 0 ∨ Zd D yy) →
      ww * negMulLog μ - ww * negMulLog yy ≤ Λ * (ww * |μ - ν|) + Λ * (ww * |yy - ν|) := by
    intro ww yy hww h
    rcases h with rfl | hz
    · simp
    · have h1 := negMulLog_lip D μ yy hD hμ hz
      have h2 : |μ - yy| ≤ |μ - ν| + |yy - ν| := by
        calc |μ - yy| = |(μ - ν) - (yy - ν)| := by ring_nf
          _ ≤ |μ - ν| + |yy - ν| := abs_sub _ _
      have h3 : negMulLog μ - negMulLog yy ≤ Λ * (|μ - ν| + |yy - ν|) :=
        le_trans (le_abs_self _) (le_trans h1 (mul_le_mul_of_nonneg_left h2 hΛ))
      have := mul_le_mul_of_nonneg_left h3 hww
      nlinarith
  have hsum : ∑ a ∈ s, (w a * negMulLog μ - w a * negMulLog (y a)) ≤
      ∑ a ∈ s, (Λ * (w a * |μ - ν|) + Λ * (w a * |y a - ν|)) :=
    Finset.sum_le_sum fun a ha => key (w a) (y a) (hw a ha) (hy a ha)
  have e1 : (∑ a ∈ s, w a) * negMulLog μ - ∑ a ∈ s, w a * negMulLog (y a) =
      ∑ a ∈ s, (w a * negMulLog μ - w a * negMulLog (y a)) := by
    rw [Finset.sum_sub_distrib, Finset.sum_mul]
  have e2 : Λ * ((∑ a ∈ s, w a) * |μ - ν|) + Λ * ∑ a ∈ s, w a * |y a - ν| =
      ∑ a ∈ s, (Λ * (w a * |μ - ν|) + Λ * (w a * |y a - ν|)) := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_mul]
  have hsum' : (∑ a ∈ s, w a) * negMulLog μ - ∑ a ∈ s, w a * negMulLog (y a) ≤
      Λ * ((∑ a ∈ s, w a) * |μ - ν|) + Λ * ∑ a ∈ s, w a * |y a - ν| := by
    rw [e1, e2]; exact hsum
  have h0 := key w0 y0 hw0 (Or.inr hy0)
  have hW : (∑ a ∈ s, w a + w0) * |μ - ν| ≤ ∑ a ∈ s, w a * |y a - ν| + w0 * |y0 - ν| := by
    have hWnn : 0 ≤ ∑ a ∈ s, w a + w0 := add_nonneg (Finset.sum_nonneg hw) hw0
    have e : (∑ a ∈ s, w a + w0) * (μ - ν) = ∑ a ∈ s, w a * (y a - ν) + w0 * (y0 - ν) := by
      have e' : ∑ a ∈ s, w a * (y a - ν) = ∑ a ∈ s, w a * y a - (∑ a ∈ s, w a) * ν := by
        rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun a _ => by ring
      rw [e', mul_sub, mul_comm _ μ, hμW]
      ring
    rw [← abs_of_nonneg hWnn, ← abs_mul, e]
    refine le_trans (abs_add_le _ _) (add_le_add ?_ ?_)
    · refine le_trans (Finset.abs_sum_le_sum_abs _ _) (le_of_eq (Finset.sum_congr rfl fun a ha => ?_))
      rw [abs_mul, abs_of_nonneg (hw a ha)]
    · rw [abs_mul, abs_of_nonneg hw0]
  have hW' := mul_le_mul_of_nonneg_left hW hΛ
  nlinarith

/-- the Stirling part of one term -/
lemma vball_part (J D : ℕ) (hJ : 2 ≤ J) (hJD : J ≤ D) :
    log (vball J) - (J / D : ℝ) * log (D * vball D) - (J : ℝ) * log ((D : ℝ) / J) / 2 ≤
      5 / 2 * log D + 2 := by
  have hD2 : 2 ≤ D := le_trans hJ hJD
  have F1 := log_vball_le J hJ
  have F2 := log_vball_ge D hD2
  set j : ℝ := (J : ℝ) with hj
  set δ : ℝ := (D : ℝ) with hδ
  have hj2 : (2 : ℝ) ≤ j := by rw [hj]; exact_mod_cast hJ
  have hjδ : j ≤ δ := by rw [hj, hδ]; exact_mod_cast hJD
  have hjpos : 0 < j := by linarith
  have hδpos : 0 < δ := by linarith
  have hlogδ : 0 ≤ log δ := Real.log_nonneg (by linarith)
  have hBlog : log (δ * vball D) = log δ + log (vball D) :=
    Real.log_mul hδpos.ne' (vball_pos D).ne'
  have hq0 : 0 ≤ j / δ := div_nonneg hjpos.le hδpos.le
  have hq1 : j / δ ≤ 1 := (div_le_one hδpos).mpr hjδ
  have hDD : j / δ * δ = j := div_mul_cancel₀ j hδpos.ne'
  have h1 := mul_le_mul_of_nonneg_left F2 hq0
  have h2 : j / δ * (δ / 2 * log π - δ / 2 * log (δ / 2) + δ / 2 - 2 * log (δ / 2 + 1) - 2) =
      j / 2 * log π - j / 2 * log (δ / 2) + j / 2 - j / δ * (2 * log (δ / 2 + 1) + 2) := by
    calc _ = (j / δ * δ) / 2 * log π - (j / δ * δ) / 2 * log (δ / 2) + (j / δ * δ) / 2 -
            j / δ * (2 * log (δ / 2 + 1) + 2) := by ring
      _ = _ := by rw [hDD]
  have hlogD2 : log (δ / 2 + 1) ≤ log δ := Real.log_le_log (by linarith) (by linarith)
  have hlogD20 : 0 ≤ log (δ / 2 + 1) := Real.log_nonneg (by linarith)
  have h3 : j / δ * (2 * log (δ / 2 + 1) + 2) ≤ 2 * log (δ / 2 + 1) + 2 :=
    mul_le_of_le_one_left (by linarith) hq1
  have h4 : 0 ≤ j / δ * log δ := mul_nonneg hq0 hlogδ
  have h5 : log (δ / j) = log (δ / 2) - log (j / 2) := by
    rw [Real.log_div hδpos.ne' hjpos.ne', Real.log_div hδpos.ne' two_ne_zero,
      Real.log_div hjpos.ne' two_ne_zero]; ring
  have h6 : log (j / 2) ≤ log δ := Real.log_le_log (by linarith) (by linarith)
  rw [hBlog, h5]
  nlinarith

/-- one term as an exponential -/
lemma term_le_exp (J D : ℕ) (hD : 0 < D) (Sg e : ℝ)
    (h : log (vball J) - (J / D : ℝ) * log (D * vball D) - Sg / 2 ≤ e) :
    vball J / (((D : ℝ) * vball D) ^ ((J : ℝ) / D) * Real.exp (Sg / 2)) ≤ Real.exp e := by
  have hDpos : (0 : ℝ) < D := by exact_mod_cast hD
  have hvD : 0 < (D : ℝ) * vball D := mul_pos hDpos (vball_pos D)
  rw [← Real.exp_log (vball_pos J), Real.rpow_def_of_pos hvD, ← Real.exp_add, ← Real.exp_sub]
  apply Real.exp_le_exp.mpr
  have : log (D * vball D) * (J / D) = (J / D : ℝ) * log (D * vball D) := mul_comm _ _
  linarith

/-- the count over the proper supports -/
lemma sum_filter_exp_le {α : Type*} [Fintype α] [DecidableEq α] (β : ℝ) (q : Finset α → ℝ)
    (hq : ∀ S : Finset α, S.Nonempty → S ≠ Finset.univ → min (S.card : ℝ) (Sᶜ.card : ℝ) ≤ q S)
    (hβ : 0 ≤ β) (hN : (Fintype.card α : ℝ) * Real.exp (-β) ≤ 1) :
    ∑ S ∈ Finset.univ.filter (fun S : Finset α => S.Nonempty ∧ S ≠ Finset.univ),
        Real.exp (-β * q S) ≤ 4 * Fintype.card α * Real.exp (-β) := by
  set F := Finset.univ.filter (fun S : Finset α => S.Nonempty ∧ S ≠ Finset.univ) with hF
  set y := Real.exp (-β) with hy
  set N := Fintype.card α with hNdef
  have hy0 : 0 ≤ y := (Real.exp_pos _).le
  have hpow : ∀ m : ℕ, Real.exp (-β * m) = y ^ m := by
    intro m; rw [mul_comm, Real.exp_nat_mul]
  have h1 : ∀ S ∈ F, Real.exp (-β * q S) ≤ y ^ S.card + y ^ Sᶜ.card := by
    intro S hS
    obtain ⟨hne, hnu⟩ := (Finset.mem_filter.mp hS).2
    have hm := hq S hne hnu
    have hle : Real.exp (-β * q S) ≤ Real.exp (-β * min (S.card : ℝ) (Sᶜ.card : ℝ)) := by
      apply Real.exp_le_exp.mpr
      nlinarith
    rcases min_choice (S.card : ℝ) (Sᶜ.card : ℝ) with h | h
    · rw [h, hpow] at hle
      have := pow_nonneg hy0 Sᶜ.card
      linarith
    · rw [h, hpow] at hle
      have := pow_nonneg hy0 S.card
      linarith
  have h2 : ∑ S ∈ F, y ^ Sᶜ.card = ∑ S ∈ F, y ^ S.card := by
    refine Finset.sum_nbij' (fun S => Sᶜ) (fun S => Sᶜ) ?_ ?_ ?_ ?_ ?_
    · intro S hS
      obtain ⟨hne, hnu⟩ := (Finset.mem_filter.mp hS).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
      · rw [Finset.nonempty_iff_ne_empty, Ne, Finset.compl_eq_empty_iff]; exact hnu
      · rw [Ne, Finset.compl_eq_univ_iff, ← Finset.not_nonempty_iff_eq_empty]; exact not_not.mpr hne
    · intro S hS
      obtain ⟨hne, hnu⟩ := (Finset.mem_filter.mp hS).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
      · rw [Finset.nonempty_iff_ne_empty, Ne, Finset.compl_eq_empty_iff]; exact hnu
      · rw [Ne, Finset.compl_eq_univ_iff, ← Finset.not_nonempty_iff_eq_empty]; exact not_not.mpr hne
    · intro S _; exact compl_compl S
    · intro S _; exact compl_compl S
    · intro S _; rfl
  have h3 : ∑ S ∈ F, y ^ S.card ≤ (1 + y) ^ N - 1 := by
    have hsub : F ⊆ (Finset.univ : Finset (Finset α)).erase ∅ := by
      intro S hS
      obtain ⟨hne, _⟩ := (Finset.mem_filter.mp hS).2
      exact Finset.mem_erase.mpr ⟨hne.ne_empty, Finset.mem_univ _⟩
    have htot : ∑ S : Finset α, y ^ S.card = (1 + y) ^ N := by
      have := Finset.sum_pow_mul_eq_add_pow y 1 (Finset.univ : Finset α)
      simp only [one_pow, mul_one, Finset.powerset_univ, Finset.card_univ] at this
      rw [this, add_comm]
    calc ∑ S ∈ F, y ^ S.card ≤ ∑ S ∈ (Finset.univ : Finset (Finset α)).erase ∅, y ^ S.card :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun S _ _ => pow_nonneg hy0 _
      _ = (1 + y) ^ N - 1 := by
          rw [Finset.sum_erase_eq_sub (Finset.mem_univ _), htot, Finset.card_empty, pow_zero]
  have h4 : (1 + y) ^ N - 1 ≤ 2 * N * y := by
    have ha : (1 + y) ^ N ≤ Real.exp (N * y) := by
      rw [Real.exp_nat_mul]
      exact pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp y]) N
    have hb : |Real.exp (N * y) - 1| ≤ 2 * |(N : ℝ) * y| := by
      apply Real.abs_exp_sub_one_le
      rw [abs_of_nonneg (by positivity)]
      exact hN
    rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ N * y)] at hb
    have := le_abs_self (Real.exp (N * y) - 1)
    linarith
  calc ∑ S ∈ F, Real.exp (-β * q S) ≤ ∑ S ∈ F, (y ^ S.card + y ^ Sᶜ.card) :=
        Finset.sum_le_sum h1
    _ = 2 * ∑ S ∈ F, y ^ S.card := by rw [Finset.sum_add_distrib, h2]; ring
    _ ≤ 2 * (2 * N * y) := by linarith
    _ = 4 * N * y := by ring


lemma zd_of_nat (x C D : ℕ) (hxC : x ≤ C) (hCD : C ≤ D) (hD : 1 ≤ D) :
    Zd (D : ℝ) ((x : ℝ) / C) := by
  rcases Nat.eq_zero_or_pos C with hC | hC
  · have hx : x = 0 := by omega
    subst hC; subst hx
    simp [Zd]
  · have hCR : (0 : ℝ) < C := by exact_mod_cast hC
    have hDR : (0 : ℝ) < D := by exact_mod_cast (lt_of_lt_of_le hC hCD)
    refine ⟨div_nonneg (Nat.cast_nonneg _) hCR.le, (div_le_one hCR).mpr (by exact_mod_cast hxC), ?_⟩
    rcases Nat.eq_zero_or_pos x with hx | hx
    · left; subst hx; simp
    · right
      have hx1 : (1 : ℝ) ≤ x := by exact_mod_cast hx
      have hCD' : (C : ℝ) ≤ D := by exact_mod_cast hCD
      calc 1 / (D : ℝ) ≤ 1 / C := one_div_le_one_div_of_le hCR hCD'
        _ ≤ x / C := div_le_div_of_nonneg_right hx1 hCR.le

lemma mul_negMulLog_div (x C : ℝ) (h : C = 0 → x = 0) :
    C * negMulLog (x / C) = x * log (C / x) := by
  by_cases hC : C = 0
  · rw [hC, h hC]; simp
  · unfold negMulLog
    rw [← inv_div x C, Real.log_inv]
    have : C * (x / C) = x := mul_div_cancel₀ x hC
    calc C * (-(x / C) * log (x / C)) = -(C * (x / C)) * log (x / C) := by ring
      _ = x * -log (x / C) := by rw [this]; ring

lemma cmp_q (x C X C' : ℝ) (hx0 : 0 ≤ x) (hxX : x ≤ X) (hcomp : C - x ≤ C' - X) (hC' : 0 < C')
    (hXC' : X ≤ C') (hxC : x ≤ C) : C * |x / C - X / C'| ≤ min X (C' - X) := by
  by_cases hC : C = 0
  · rw [hC, zero_mul]
    exact le_min (by linarith) (by linarith)
  · have hCpos : 0 < C := lt_of_le_of_ne (le_trans hx0 hxC) (Ne.symm hC)
    set ν := X / C' with hν
    have hν0 : 0 ≤ ν := div_nonneg (by linarith) hC'.le
    have hνX : C' * ν = X := by rw [hν]; field_simp
    have hCC' : C ≤ C' := by linarith
    have h1 : C * ν ≤ X := by rw [← hνX]; exact mul_le_mul_of_nonneg_right hCC' hν0
    have hν1 : ν ≤ 1 := by rw [hν, div_le_one hC']; exact hXC'
    have h2 : C * (1 - ν) ≤ C' - X := by
      rw [← hνX]; nlinarith
    have e : C * |x / C - ν| = |x - C * ν| := by
      rw [← abs_of_pos hCpos, ← abs_mul, abs_of_pos hCpos, mul_sub, mul_div_cancel₀ x hC]
    rw [e]
    have hCν : 0 ≤ C * ν := mul_nonneg hCpos.le hν0
    have hC1ν : 0 ≤ C * (1 - ν) := mul_nonneg hCpos.le (by linarith)
    apply le_min
    · rw [abs_le]; constructor <;> nlinarith
    · rw [abs_le]; constructor <;> nlinarith

lemma numeric (c₀ T Q U L n Rn K : ℝ) (hc₀ : 0 < c₀) (hT : 6 + 432 / c₀ ≤ T) (hQ : T ^ 4 ≤ Q)
    (hU1 : 1 ≤ U) (hU : U ≤ T ^ 8 + 1) (hn : n ≤ T) (hn0 : 0 ≤ n) (hL : 1 ≤ L) (hRn0 : 0 ≤ Rn)
    (hRn : Q ^ 10 ≤ (Rn + 1) * (3 * U)) (hK : K ≤ U * (4 * n * Q + U)) :
    (5 / 2 * T + 2) + (T + 1) * K + (3 * T + 4) ≤ c₀ * L * Q⁻¹ * Rn / 2 := by
  have hT6 : 6 ≤ T := by have : 0 < 432 / c₀ := by positivity
                         linarith
  have hT1 : 1 ≤ T := by linarith
  have hT0 : 0 < T := by linarith
  have hcT : 432 + 6 * c₀ ≤ c₀ * T := by
    have := mul_le_mul_of_nonneg_left hT hc₀.le
    have e : c₀ * (6 + 432 / c₀) = 6 * c₀ + 432 := by
      rw [mul_add, mul_div_cancel₀ _ hc₀.ne']; ring
    linarith
  have hQ1 : 1 ≤ Q := le_trans (one_le_pow₀ hT1) hQ
  have hQ0 : 0 < Q := by linarith
  have h8 : 1 ≤ T ^ 8 := one_le_pow₀ hT1
  have hT8 : T ≤ T ^ 8 := le_self_pow₀ hT1 (by norm_num)
  have hU2 : U ≤ 2 * T ^ 8 := by linarith
  have hU0 : 0 ≤ U := by linarith
  -- K
  have hK1 : 4 * n * Q + U ≤ 6 * T ^ 8 * Q := by
    have a1 : n * Q ≤ T * Q := mul_le_mul_of_nonneg_right hn hQ0.le
    have a2 : T * Q ≤ T ^ 8 * Q := mul_le_mul_of_nonneg_right hT8 hQ0.le
    have a3 : T ^ 8 ≤ T ^ 8 * Q := le_mul_of_one_le_right (by linarith) hQ1
    nlinarith
  have hK2 : U * (4 * n * Q + U) ≤ 2 * T ^ 8 * (6 * T ^ 8 * Q) :=
    mul_le_mul hU2 hK1 (by positivity) (by positivity)
  have hK' : K ≤ 12 * T ^ 16 * Q := by
    have e : 2 * T ^ 8 * (6 * T ^ 8 * Q) = 12 * T ^ 16 * Q := by ring
    linarith
  -- left side
  have hT17 : T ≤ T ^ 17 := le_self_pow₀ hT1 (by norm_num)
  have hT17Q : T ^ 17 ≤ T ^ 17 * Q := le_mul_of_one_le_right (by positivity) hQ1
  have hTK : (T + 1) * K ≤ (T + 1) * (12 * T ^ 16 * Q) := mul_le_mul_of_nonneg_left hK' (by linarith)
  have hTK2 : (T + 1) * (12 * T ^ 16 * Q) ≤ 2 * T * (12 * T ^ 16 * Q) :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have e17 : 2 * T * (12 * T ^ 16 * Q) = 24 * (T ^ 17 * Q) := by ring
  have hLHS : (5 / 2 * T + 2) + (T + 1) * K + (3 * T + 4) ≤ 36 * (T ^ 17 * Q) := by
    nlinarith
  -- right side
  have hRn6 : Q ^ 10 ≤ (Rn + 1) * (6 * T ^ 8) :=
    le_trans hRn (mul_le_mul_of_nonneg_left (by linarith) (by linarith))
  have hQ8 : T ^ 32 ≤ Q ^ 8 := by
    calc T ^ 32 = (T ^ 4) ^ 8 := by ring
      _ ≤ Q ^ 8 := pow_le_pow_left₀ (by positivity) hQ 8
  have hQ2 : 1 ≤ Q ^ 2 := one_le_pow₀ hQ1
  have hT31 : T ^ 25 ≤ T ^ 31 := pow_le_pow_right₀ hT1 (by norm_num)
  have hT31' : T ^ 8 ≤ T ^ 31 := pow_le_pow_right₀ hT1 (by norm_num)
  have hA : (432 + 6 * c₀) * (T ^ 31 * Q ^ 2) ≤ c₀ * T * (T ^ 31 * Q ^ 2) :=
    mul_le_mul_of_nonneg_right hcT (by positivity)
  have hB : 432 * (T ^ 25 * Q ^ 2) ≤ 432 * (T ^ 31 * Q ^ 2) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hT31 (by positivity)) (by norm_num)
  have hB' : 6 * c₀ * T ^ 8 ≤ 6 * c₀ * (T ^ 31 * Q ^ 2) :=
    mul_le_mul_of_nonneg_left (le_trans hT31' (le_mul_of_one_le_right (by positivity) hQ2))
      (by positivity)
  have hC : c₀ * (T ^ 32 * Q ^ 2) ≤ c₀ * Q ^ 10 := by
    apply mul_le_mul_of_nonneg_left _ hc₀.le
    calc T ^ 32 * Q ^ 2 ≤ Q ^ 8 * Q ^ 2 := mul_le_mul_of_nonneg_right hQ8 (by positivity)
      _ = Q ^ 10 := by ring
  have hD : c₀ * Q ^ 10 ≤ c₀ * ((Rn + 1) * (6 * T ^ 8)) := mul_le_mul_of_nonneg_left hRn6 hc₀.le
  have hR : 432 * T ^ 25 * Q ^ 2 ≤ c₀ * Rn * (6 * T ^ 8) := by
    have e1 : c₀ * T * (T ^ 31 * Q ^ 2) = c₀ * (T ^ 32 * Q ^ 2) := by ring
    have e2 : c₀ * ((Rn + 1) * (6 * T ^ 8)) = c₀ * Rn * (6 * T ^ 8) + 6 * c₀ * T ^ 8 := by ring
    nlinarith
  have hR' : 72 * T ^ 17 * Q ^ 2 ≤ c₀ * Rn := by
    have hpos : 0 < 6 * T ^ 8 := by positivity
    have e : 432 * T ^ 25 * Q ^ 2 = (72 * T ^ 17 * Q ^ 2) * (6 * T ^ 8) := by ring
    rw [e] at hR
    exact le_of_mul_le_mul_right hR hpos
  have hRHS : 36 * (T ^ 17 * Q) ≤ c₀ * Q⁻¹ * Rn / 2 := by
    have e : c₀ * Q⁻¹ * Rn / 2 = c₀ * Rn / (2 * Q) := by field_simp
    rw [e, le_div_iff₀ (by positivity)]
    nlinarith
  have hLR : c₀ * Q⁻¹ * Rn / 2 ≤ c₀ * L * Q⁻¹ * Rn / 2 := by
    have h0 : 0 ≤ c₀ * Q⁻¹ * Rn := by positivity
    have e : c₀ * L * Q⁻¹ * Rn / 2 = L * (c₀ * Q⁻¹ * Rn) / 2 := by ring
    rw [e]
    nlinarith
  linarith

end AsyAux
end SpherePack
