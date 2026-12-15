import SpherePack.RecX
import SpherePack.EntXBasic

/-!
# The sizes `RecHyp` of Lemma 7.3 hold for `Good` parameters in all large dimensions
-/

open Real Filter Topology
noncomputable section
namespace SpherePack
namespace X
namespace PX

/-- two further polynomial-versus-exponential conditions on `t = log T` -/
lemma ev_reg2 (CX₀ eps : ℝ) : ∀ᶠ t in atTop,
    16 * CX₀ * (t + 1) ^ 2 ≤ Real.exp (1 / 12 * t) ∧
      1 / eps * (t + 1) ^ 3 ≤ Real.exp (1 / 200 * t) :=
  (EntXAux.ev_poly_exp (1 / 12) (16 * CX₀) (by norm_num) 2).and
    (EntXAux.ev_poly_exp (1 / 200) (1 / eps) (by norm_num) 3)

/-- `L ≤ (3/4) log T` -/
lemma L_le_three_quarters (Pm : PX) {d : ℕ} {CX₀ : ℝ} (hG : Pm.Good d) (hCX : Pm.CX ≤ CX₀)
    (hT1 : 1 < Pm.T) (r1 : 200000 ≤ Real.log Pm.T)
    (hR2 : 16 * CX₀ * (Real.log Pm.T + 1) ^ 2 ≤ Real.exp (1 / 12 * Real.log Pm.T)) :
    Pm.L ≤ 3 / 4 * Real.log Pm.T := by
  obtain ⟨-, hCX1, -, -, hn1, hp, -⟩ := hG
  obtain ⟨hXlo, hXhi⟩ := EntXAux.X_bounds Pm hCX1 hCX hT1 r1
  set t := Real.log Pm.T with ht
  set j0 : Fin Pm.c.n := ⟨0, hn1⟩
  obtain ⟨hpj1, hpj2, hLj1, hLj2⟩ := hp j0
  have hXpos : 0 < Pm.Xw := lt_of_lt_of_le (Real.exp_pos _) hXlo
  have hp0 : (0 : ℝ) < Pm.c.p j0 := lt_of_lt_of_le hXpos hpj1
  have h1 : (Pm.c.p j0 : ℝ) ≤ Real.exp (3 / 4 * t) := by
    have h2 : 16 * CX₀ * t ^ 2 ≤ Real.exp (1 / 12 * t) := by
      have h4 : t ^ 2 ≤ (t + 1) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
      have hc : 0 ≤ 16 * CX₀ := by linarith
      have := mul_le_mul_of_nonneg_left h4 hc
      linarith
    have e : Real.exp (3 / 4 * t) = Real.exp (1 / 12 * t) * Real.exp (2 / 3 * t) := by
      rw [← Real.exp_add]; congr 1; ring
    calc (Pm.c.p j0 : ℝ) ≤ 16 * Pm.Xw := hpj2
      _ ≤ 16 * (CX₀ * Real.exp (2 / 3 * t) * t ^ 2) := by linarith
      _ = (16 * CX₀ * t ^ 2) * Real.exp (2 / 3 * t) := by ring
      _ ≤ Real.exp (1 / 12 * t) * Real.exp (2 / 3 * t) :=
          mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
      _ = _ := e.symm
  have h3 : Pm.Lj j0 ≤ 3 / 4 * t := by
    unfold PX.Lj
    have := Real.log_le_log hp0 h1
    rwa [Real.log_exp] at this
  linarith

/-- the `logn` size, in real variables -/
lemma logn_aux {n L eps eps₀ K H bs t : ℝ} (hL0 : 0 < L) (hLt : L ≤ t) (hH0 : 0 < H)
    (hHt : H ≤ t) (he0 : 0 < eps₀) (he : eps₀ ≤ eps) (hbs : K ^ 2 / H ^ 2 ≤ bs) (hnK : 14 * n ≤ K ^ 2)
    (hK : 0 < K) :
    8 * n * L / (eps * bs) ≤ 1 / eps₀ * (t + 1) ^ 3 := by
  have ht : 0 ≤ t := by linarith
  have hbs0 : 0 < bs := lt_of_lt_of_le (div_pos (pow_pos hK 2) (pow_pos hH0 2)) hbs
  have hepos : 0 < eps := lt_of_lt_of_le he0 he
  rw [div_le_iff₀ (mul_pos hepos hbs0)]
  have hH2 : H ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ hH0.le hHt 2
  have hkey : 8 / 14 * L * H ^ 2 ≤ (t + 1) ^ 3 := by
    have h1 : L * H ^ 2 ≤ t * t ^ 2 := mul_le_mul hLt hH2 (sq_nonneg H) ht
    have h2 : t * t ^ 2 ≤ (t + 1) ^ 3 := by nlinarith [sq_nonneg t]
    have h3 : 8 / 14 * L * H ^ 2 = 8 / 14 * (L * H ^ 2) := by ring
    have h4 : 0 ≤ L * H ^ 2 := by positivity
    rw [h3]; linarith
  have hH0' : H ≠ 0 := hH0.ne'
  have he0' : eps₀ ≠ 0 := he0.ne'
  calc 8 * n * L ≤ 8 * (K ^ 2 / 14) * L := by
        have h1 : n ≤ K ^ 2 / 14 := by linarith
        have h2 := mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 8)
        exact mul_le_mul_of_nonneg_right h2 hL0.le
    _ = (K ^ 2 / H ^ 2) * (8 / 14 * L * H ^ 2) := by field_simp
    _ ≤ (K ^ 2 / H ^ 2) * (t + 1) ^ 3 :=
        mul_le_mul_of_nonneg_left hkey (div_pos (pow_pos hK 2) (pow_pos hH0 2)).le
    _ ≤ bs * (t + 1) ^ 3 := mul_le_mul_of_nonneg_right hbs (by positivity)
    _ = 1 / eps₀ * (t + 1) ^ 3 * (eps₀ * bs) := by field_simp
    _ ≤ 1 / eps₀ * (t + 1) ^ 3 * (eps * bs) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact mul_le_mul_of_nonneg_right he hbs0.le

lemma poly_bounds (Pm : PX) {eps₀ CX₀ t : ℝ} (B : EntXAux.Basic Pm t) (hR : EntXAux.Reg 0 eps₀ CX₀ t) :
    t + 1 ≤ Pm.K ∧ (t + 1) ^ 3 ≤ Real.exp (t / 4) ∧ Real.log t ≤ 6 / 1000 * t := by
  obtain ⟨-, r2, -, r4, -, -, -, -, -⟩ := hR
  have ht : (200000 : ℝ) ≤ t := B.ht
  have hpoly3 : (t + 1) ^ 3 ≤ Real.exp (t / 4) := by
    have e : Real.exp (1 / 4 * t) = Real.exp (t / 4) := by congr 1; ring
    rw [← e]; simpa using r4
  refine ⟨?_, hpoly3, ?_⟩
  · have h1 : t + 1 ≤ (t + 1) ^ 3 := le_self_pow₀ (by linarith) (by norm_num)
    linarith [B.hK1]
  · rw [Real.log_le_iff_le_exp (by linarith)]
    have r2' := r2
    rw [pow_one] at r2'
    linarith

lemma lam_bounds (Pm : PX) {t : ℝ} (B : EntXAux.Basic Pm t) (hLup : Pm.L ≤ 3 / 4 * t)
    (hlogt : Real.log t ≤ 6 / 1000 * t) : 1 / 5 ≤ Pm.lam ∧ Pm.lam ≤ 3 / 10 := by
  have ht : (200000 : ℝ) ≤ t := B.ht
  have hL1 := B.hL1
  have hL2 := B.hL2
  have hL0 : 0 < Pm.L := by linarith
  have hK0 := B.hK0
  have hlk_lo : t / 4 ≤ Real.log Pm.K := by
    have := Real.log_le_log (Real.exp_pos _) B.hK1
    rwa [Real.log_exp] at this
  have hlk_hi : Real.log Pm.K ≤ 2 + t / 3 := by
    have h1 := Real.log_le_log hK0 B.hK2
    rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp] at h1
    have : Real.log 3 ≤ 2 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3); linarith
    linarith
  have hxs := EntXAux.xstar_pos
  have hx := EntXAux.xstar_cube_bounds
  have hlk3 : 3 * Real.log Pm.K = t - Real.log (xstar ^ 3) - Real.log Pm.L := by
    have h := congrArg Real.log B.hKcube
    rw [B.hT, Real.log_exp] at h
    rw [Real.log_mul (by positivity) hL0.ne', Real.log_mul (by positivity) (by positivity),
      Real.log_pow Pm.K 3] at h
    push_cast at h
    linarith
  have hlx : Real.log (xstar ^ 3) ≤ 0 :=
    Real.log_nonpos (by positivity) (by linarith [hx.2])
  have hlL : Real.log Pm.L ≤ 6 / 1000 * t := (Real.log_le_log hL0 hL2).trans hlogt
  have hlk_gt : 0 < Real.log Pm.K := by linarith
  have hlk_le_t : Real.log Pm.K ≤ t := by linarith
  have hllk : Real.log (Real.log Pm.K) ≤ 6 / 1000 * t :=
    (Real.log_le_log hlk_gt hlk_le_t).trans hlogt
  have hllk0 : 0 ≤ Real.log (Real.log Pm.K) := Real.log_nonneg (by linarith)
  have hlamform : Pm.lam = (Real.log Pm.K - Real.log (Real.log Pm.K)) / (2 * Pm.L) := by
    unfold PX.lam
    rw [Real.log_div hK0.ne' hlk_gt.ne']
  constructor
  · rw [hlamform, le_div_iff₀ (by linarith)]
    linarith
  · rw [hlamform, div_le_iff₀ (by linarith)]
    linarith

lemma EK_bound (Pm : PX) {t : ℝ} (B : EntXAux.Basic Pm t) : 1000 * Pm.E ≤ Pm.K * Pm.L := by
  have ht : (200000 : ℝ) ≤ t := B.ht
  have hLge1 : (1 : ℝ) ≤ Pm.L := by linarith [B.hL1]
  have hK0 := B.hK0
  have h1 : Real.exp (t / 4) = Real.exp (6 / 100 * t) * Real.exp (19 / 100 * t) := by
    rw [← Real.exp_add]; congr 1; ring
  have h2 : (1000 : ℝ) ≤ Real.exp (19 / 100 * t) := by
    have := Real.add_one_le_exp (19 / 100 * t); linarith
  have h3 : 1000 * Real.exp (6 / 100 * t) ≤ Real.exp (t / 4) := by
    rw [h1]
    have := mul_le_mul_of_nonneg_left h2 (Real.exp_pos (6 / 100 * t)).le
    linarith
  have h4 : Pm.K ≤ Pm.K * Pm.L := le_mul_of_one_le_right hK0.le hLge1
  linarith [B.hE2, B.hK1]

lemma n_bounds (Pm : PX) {t : ℝ} (B : EntXAux.Basic Pm t) (hEK : 1000 * Pm.E ≤ Pm.K * Pm.L)
    (hKsq : 400 ≤ Pm.K ^ 2) :
    14 * (Pm.c.n : ℝ) ≤ Pm.K ^ 2 ∧ Pm.K ^ 2 ≤ 30 * (Pm.c.n : ℝ) := by
  have hL0 : 0 < Pm.L := by linarith [B.ht, B.hL1]
  have hK0 := B.hK0
  have hx := EntXAux.xstar_cube_bounds
  have hDdef : Pm.D = Pm.K * Pm.L := rfl
  have hA : 0 < Pm.K * Pm.L := mul_pos hK0 hL0
  have hTA : Pm.T = xstar ^ 3 * (Pm.K ^ 2 * (Pm.K * Pm.L)) := by rw [B.hKcube]; ring
  constructor
  · have h1 : (Pm.c.n : ℝ) * (1999 / 2000) * (Pm.K * Pm.L) ≤
        7 / 100 * Pm.K ^ 2 * (Pm.K * Pm.L) := by
      calc (Pm.c.n : ℝ) * (1999 / 2000) * (Pm.K * Pm.L)
          = (Pm.c.n : ℝ) * (Pm.K * Pm.L - (Pm.K * Pm.L) / 2000) := by ring
        _ ≤ (Pm.c.n : ℝ) * (Pm.D - Pm.E / 2) := by
            apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
            rw [hDdef]; linarith
        _ ≤ Pm.T := B.hn2
        _ = xstar ^ 3 * (Pm.K ^ 2 * (Pm.K * Pm.L)) := hTA
        _ ≤ 7 / 100 * (Pm.K ^ 2 * (Pm.K * Pm.L)) :=
            mul_le_mul_of_nonneg_right hx.2 (by positivity)
        _ = 7 / 100 * Pm.K ^ 2 * (Pm.K * Pm.L) := by ring
    have h2 := le_of_mul_le_mul_right h1 hA
    linarith
  · have h1 := B.hn3
    rw [hTA, hDdef] at h1
    have h2 : (68 / 1000 * Pm.K ^ 2 - 11) * (Pm.K * Pm.L) ≤ (Pm.c.n : ℝ) * (Pm.K * Pm.L) := by
      calc (68 / 1000 * Pm.K ^ 2 - 11) * (Pm.K * Pm.L)
          = 68 / 1000 * (Pm.K ^ 2 * (Pm.K * Pm.L)) - 11 * (Pm.K * Pm.L) := by ring
        _ ≤ xstar ^ 3 * (Pm.K ^ 2 * (Pm.K * Pm.L)) - 11 * (Pm.K * Pm.L) := by
            have := mul_le_mul_of_nonneg_right hx.1
              (by positivity : (0 : ℝ) ≤ Pm.K ^ 2 * (Pm.K * Pm.L))
            linarith
        _ ≤ _ := h1
    have := le_of_mul_le_mul_right h2 hA
    linarith

lemma bn_bound (Pm : PX) (hh40 : (40 : ℝ) ≤ Pm.hstar) (hKsq : 400 ≤ Pm.K ^ 2)
    (nK2 : Pm.K ^ 2 ≤ 30 * (Pm.c.n : ℝ)) : Pm.bstar < Pm.c.n := by
  have hH2 : (1600 : ℝ) ≤ (Pm.hstar : ℝ) ^ 2 := by nlinarith
  have hH0 : (0 : ℝ) < Pm.hstar := by linarith
  have h1 : Pm.K ^ 2 / (Pm.hstar : ℝ) ^ 2 ≤ Pm.K ^ 2 / 1600 :=
    div_le_div_of_nonneg_left (by linarith) (by norm_num) hH2
  have h2 : (Pm.bstar : ℝ) < Pm.K ^ 2 / (Pm.hstar : ℝ) ^ 2 + 1 := by
    unfold PX.bstar; exact Nat.ceil_lt_add_one (div_nonneg (by linarith) (sq_nonneg _))
  have h3 : (Pm.bstar : ℝ) < Pm.c.n := by
    have : Pm.K ^ 2 / 1600 + 1 ≤ (Pm.c.n : ℝ) := by linarith
    linarith
  exact_mod_cast h3

lemma logn_bound (Pm : PX) {eps₀ t : ℝ} (B : EntXAux.Basic Pm t) (he0 : 0 < eps₀) (he : eps₀ ≤ Pm.eps)
    (hR2 : 1 / eps₀ * (t + 1) ^ 3 ≤ Real.exp (1 / 200 * t)) (hh40 : (40 : ℝ) ≤ Pm.hstar)
    (hhL : (Pm.hstar : ℝ) ≤ Pm.L / 100) (nK1 : 14 * (Pm.c.n : ℝ) ≤ Pm.K ^ 2) :
    Real.log (8 * Pm.c.n * Pm.L / (Pm.eps * Pm.bstar)) ≤ Pm.L / 100 := by
  have hL1 := B.hL1
  have hL2 := B.hL2
  have ht : (200000 : ℝ) ≤ t := B.ht
  have hL0 : 0 < Pm.L := by linarith
  have hK0 := B.hK0
  have hH0 : (0 : ℝ) < Pm.hstar := by linarith
  have hn0 : (0 : ℝ) < Pm.c.n := by exact_mod_cast B.hn1
  have hbs : Pm.K ^ 2 / (Pm.hstar : ℝ) ^ 2 ≤ Pm.bstar := by
    unfold PX.bstar; exact Nat.le_ceil _
  have hbs0 : (0 : ℝ) < Pm.bstar :=
    lt_of_lt_of_le (div_pos (pow_pos hK0 2) (pow_pos hH0 2)) hbs
  have hepos : 0 < Pm.eps := lt_of_lt_of_le he0 he
  rw [Real.log_le_iff_le_exp (div_pos (mul_pos (mul_pos (by norm_num) hn0) hL0) (mul_pos hepos hbs0))]
  have hexp : Real.exp (1 / 200 * t) ≤ Real.exp (Pm.L / 100) := Real.exp_le_exp.2 (by linarith)
  exact (logn_aux hL0 hL2 hH0 (by linarith) he0 he hbs nK1 hK0).trans (hR2.trans hexp)

lemma logK_bound (Pm : PX) {t : ℝ} (B : EntXAux.Basic Pm t) : Real.log (2 * Pm.K) ≤ Pm.L := by
  have ht : (200000 : ℝ) ≤ t := B.ht
  have hK0 := B.hK0
  have h1 := Real.log_le_log (by linarith : 0 < 2 * Pm.K)
    (by linarith [B.hK2] : 2 * Pm.K ≤ 6 * Real.exp (t / 3))
  rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp] at h1
  have : Real.log 6 ≤ 5 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 6); linarith
  linarith [B.hL1]

/-- all the sizes of `RecHyp`, from the basic sizes and `L ≤ (3/4) t` -/
theorem recHyp_of_basic (Pm : PX) {CX₀ eps₀ : ℝ} (t : ℝ) (he0 : 0 < eps₀) (he : eps₀ ≤ Pm.eps)
    (B : EntXAux.Basic Pm t) (hR : EntXAux.Reg 0 eps₀ CX₀ t) (hLup : Pm.L ≤ 3 / 4 * t)
    (hR2 : 1 / eps₀ * (t + 1) ^ 3 ≤ Real.exp (1 / 200 * t)) : Pm.RecHyp := by
  obtain ⟨htK, hpoly3, hlogt⟩ := poly_bounds Pm B hR
  have ht : (200000 : ℝ) ≤ t := B.ht
  have hL1 := B.hL1
  have hL2 := B.hL2
  have hL0 : 0 < Pm.L := by linarith
  have hh1 := B.hh1
  have hh40 : (40 : ℝ) ≤ Pm.hstar := by linarith
  have hhL : (Pm.hstar : ℝ) ≤ Pm.L / 100 := by
    unfold PX.hstar; exact Nat.floor_le (by linarith)
  have hhL' : Pm.L / 100 < Pm.hstar + 1 := by
    unfold PX.hstar; exact Nat.lt_floor_add_one _
  have hEK := EK_bound Pm B
  have hKsq : 400 ≤ Pm.K ^ 2 := by nlinarith
  obtain ⟨nK1, nK2⟩ := n_bounds Pm B hEK hKsq
  obtain ⟨lam0, lam1⟩ := lam_bounds Pm B hLup hlogt
  have KL3 : Pm.L ^ 3 ≤ Pm.K := by
    have h1 : Pm.L ^ 3 ≤ t ^ 3 := pow_le_pow_left₀ hL0.le hL2 3
    have h2 : t ^ 3 ≤ (t + 1) ^ 3 := pow_le_pow_left₀ (by linarith) (by linarith) 3
    linarith [hpoly3, B.hK1]
  exact
    { n1 := B.hn1
      L_big := by norm_num; linarith
      w0 := B.hw0
      w1 := B.hw1
      Lj := fun j => ⟨B.hLj1 j, B.hLj2 j⟩
      kL := fun j => ⟨by have := B.hkL2 j; linarith [B.hE1], B.hkL1 j⟩
      E0 := by linarith [B.hE1]
      EK := hEK
      h40 := by exact_mod_cast hh40
      hL := by linarith
      hK := by linarith
      KL3 := KL3
      bn := bn_bound Pm hh40 hKsq nK2
      nK1 := nK1
      nK2 := nK2
      lam0 := lam0
      lam1 := lam1
      eps0 := lt_of_lt_of_le he0 he
      eps1 := B.heps1
      logn := logn_bound Pm B he0 he hR2 hh40 hhL nK1
      logK := logK_bound Pm B }

theorem rechyp_eventually (eps CX₀ : ℝ) (heps : 0 < eps) :
    ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d → ∀ Pm : PX, Pm.Good d → eps ≤ Pm.eps → Pm.CX ≤ CX₀ → Pm.RecHyp := by
  obtain ⟨t₀, ht₀⟩ := Filter.eventually_atTop.1
    ((EntXAux.ev_reg 0 eps CX₀).and (ev_reg2 CX₀ eps))
  refine ⟨⌈Real.exp (Real.exp (max t₀ 1))⌉₊ + 1, ?_⟩
  intro d hd Pm hG heps' hCX
  have hd' : Real.exp (Real.exp (max t₀ 1)) < d := by
    have h1 := Nat.le_ceil (Real.exp (Real.exp (max t₀ 1)))
    have h2 : ((⌈Real.exp (Real.exp (max t₀ 1))⌉₊ + 1 : ℕ) : ℝ) ≤ d := by exact_mod_cast hd
    push_cast at h2
    linarith
  have hT : Pm.T = Real.log d := hG.1
  have hT1 : Real.exp (max t₀ 1) < Pm.T := by
    rw [hT, ← Real.log_exp (Real.exp (max t₀ 1))]
    exact Real.log_lt_log (Real.exp_pos _) hd'
  have hlogT : max t₀ 1 < Real.log Pm.T := by
    rw [← Real.log_exp (max t₀ 1)]
    exact Real.log_lt_log (Real.exp_pos _) hT1
  obtain ⟨hR, hR2a, hR2b⟩ := ht₀ _ (le_trans (le_max_left _ _) hlogT.le)
  have hT1' : 1 < Pm.T := by
    have h1 : Real.exp 1 ≤ Real.exp (max t₀ 1) := Real.exp_le_exp.2 (le_max_right _ _)
    have h2 := Real.add_one_le_exp (1 : ℝ)
    linarith
  have B := EntXAux.basic_of_good Pm d hG hCX hT1' hR
  have hLup := L_le_three_quarters Pm hG hCX hT1' hR.1 hR2a
  exact recHyp_of_basic Pm _ heps heps' B hR hLup hR2b

end PX
end X
end SpherePack
