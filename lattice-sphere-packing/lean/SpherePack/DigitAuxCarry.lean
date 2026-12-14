import SpherePack.DigitAuxUnit

/-!
# Carries: Y_i^p = c_i Y_{i+1} with p | c_i, and the valuation of J(u, w)
-/

open Finset

set_option linter.unusedSectionVars false

noncomputable section
namespace SpherePack
namespace DigitAux

variable {p k : ℕ} [hp : Fact p.Prime] [hk1 : Fact (1 < p ^ k)]

lemma E_add_period (u : ℕ) : E p k (u + (p ^ k - 1)) = E p k u := by
  unfold E
  refine Finset.sum_congr rfl (fun a _ => ?_)
  congr 1
  have := chi_periodic p k (-((u + (p ^ k - 1) : ℕ) : ℤ)) a
  rw [← this]; congr 1; push_cast; ring

lemma E_vr (n : ℕ) (hn : 1 ≤ n) : E p k (vr (p := p) (k := k) n) = E p k n := by
  unfold vr
  have h := Nat.mod_add_div (n - 1) (p ^ k - 1)
  set q := (n - 1) / (p ^ k - 1)
  have hn' : n = ((n - 1) % (p ^ k - 1) + 1) + q * (p ^ k - 1) := by
    rw [mul_comm]; omega
  conv_rhs => rw [hn']
  generalize (n - 1) % (p ^ k - 1) + 1 = r
  induction q with
  | zero => simp
  | succ q ih => rw [Nat.succ_mul, ← add_assoc, E_add_period, ih]

lemma vr_eq_of_dvd (n m : ℕ) (hn : 1 ≤ n) (hm : 1 ≤ m) (h : ((p ^ k - 1 : ℕ) : ℤ) ∣ (n : ℤ) - m) :
    vr (p := p) (k := k) n = vr (p := p) (k := k) m := by
  apply eq_of_dvd_Icc _ _ (vr_mem n) (vr_mem m)
  have h1 := vr_dvd (p := p) (k := k) n hn
  have h2 := vr_dvd (p := p) (k := k) m hm
  have : ((vr (p := p) (k := k) n : ℕ) : ℤ) - (vr (p := p) (k := k) m : ℕ) =
      (((vr (p := p) (k := k) n : ℕ) : ℤ) - n) - (((vr (p := p) (k := k) m : ℕ) : ℤ) - m) + ((n : ℤ) - m) := by ring
  rw [this]; exact dvd_add (dvd_sub h1 h2) h

/-- Y_i = E_{p^i} -/
def Y (i : ℕ) : GA p k := E p k (p ^ i)

/-- monomials in the Y_i -/
def Mo (e : Fin k → ℕ) : GA p k := ∏ i : Fin k, Y (p := p) (k := k) i ^ e i

/-- value ∑ e_i p^i -/
def Wv (p : ℕ) {k : ℕ} (e : Fin k → ℕ) : ℕ := ∑ i : Fin k, e i * p ^ (i : ℕ)

/-- total exponent -/
def Sv {k : ℕ} (e : Fin k → ℕ) : ℕ := ∑ i : Fin k, e i

lemma Mo_add (e f : Fin k → ℕ) : Mo (p := p) (e + f) = Mo (p := p) e * Mo (p := p) f := by
  unfold Mo; rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl (fun i _ => ?_); rw [Pi.add_apply, pow_add]

lemma Mo_single (i : Fin k) (n : ℕ) : Mo (p := p) (Pi.single i n) = Y (p := p) (k := k) i ^ n := by
  unfold Mo
  rw [Finset.prod_eq_single i]
  · simp
  · intro j _ hj; simp [Pi.single_apply, hj]
  · simp

lemma Wv_add (e f : Fin k → ℕ) : Wv p (e + f) = Wv p e + Wv p f := by
  simp [Wv, add_mul, Finset.sum_add_distrib]

lemma Sv_add (e f : Fin k → ℕ) : Sv (e + f) = Sv e + Sv f := by
  simp [Sv, Finset.sum_add_distrib]

lemma Wv_single (i : Fin k) (n : ℕ) : Wv p (Pi.single i n) = n * p ^ (i : ℕ) := by
  unfold Wv; rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj; simp [Pi.single_apply, hj]
  · simp

lemma Sv_single (i : Fin k) (n : ℕ) : Sv (Pi.single i n) = n := by
  unfold Sv; rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj; simp [Pi.single_apply, hj]
  · simp

lemma aug_Y (i : ℕ) : aug (Y (p := p) (k := k) i) = 0 := aug_E _

lemma aug_pow_Y (i : ℕ) (n : ℕ) (hn : 1 ≤ n) : aug (Y (p := p) (k := k) i ^ n) = 0 := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [pow_succ, aug_mul, aug_Y, mul_zero]

lemma aug_Mo (e : Fin k → ℕ) (he : e ≠ 0) : aug (Mo (p := p) e) = 0 := by
  obtain ⟨i, hi⟩ : ∃ i, e i ≠ 0 := by
    by_contra h; push_neg at h; exact he (funext h)
  unfold Mo
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), aug_mul, aug_pow_Y _ _ (by omega), zero_mul]

lemma sig_pow_Y (c : (Fq p k)ˣ) (i n : ℕ) :
    sig c (Y (p := p) (k := k) i ^ n) = chi p k (n * p ^ i) c • Y (p := p) (k := k) i ^ n := by
  induction n with
  | zero => simp [chi_zero]
  | succ n ih =>
    rw [pow_succ, map_mul, ih, Y, sig_E, smul_mul_smul_comm, ← Y]
    congr 1; push_cast; rw [← chi_add]; congr 1; ring

lemma chi_sum {ι : Type*} (s : Finset ι) (f : ι → ℤ) (c : (Fq p k)ˣ) :
    chi p k (∑ i ∈ s, f i) c = ∏ i ∈ s, chi p k (f i) c := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [chi_zero]
  | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, chi_add, ih]

lemma sig_Mo (c : (Fq p k)ˣ) (e : Fin k → ℕ) :
    sig c (Mo (p := p) e) = chi p k (Wv p e) c • Mo (p := p) e := by
  unfold Mo Wv
  rw [map_prod]
  simp only [sig_pow_Y, Algebra.smul_def]
  rw [Finset.prod_mul_distrib, ← map_prod]
  congr 2
  push_cast
  rw [chi_sum]

/-- monomials are multiples of the eigenbasis -/
lemma Mo_eigen (e : Fin k → ℕ) (he : e ≠ 0) :
    Mo (p := p) e = phi p k (vr (p := p) (k := k) (Wv p e)) (Mo (p := p) e) •
      E p k (vr (p := p) (k := k) (Wv p e)) := by
  have hW : 1 ≤ Wv p e := by
    obtain ⟨i, hi⟩ : ∃ i, e i ≠ 0 := by
      by_contra h; push_neg at h; exact he (funext h)
    unfold Wv
    have : 1 ≤ e i * p ^ (i : ℕ) := Nat.one_le_iff_ne_zero.2
      (Nat.mul_ne_zero hi (pow_ne_zero _ hp.out.ne_zero))
    exact le_trans this (Finset.single_le_sum (f := fun j => e j * p ^ (j : ℕ))
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
  exact eigen _ (aug_Mo e he) _ hW (fun c => sig_Mo c e)

/-! ### Y_i^p ∈ p·R[𝔽_P] -/

lemma pow_p_sum {A : Type*} [CommRing A] {ι : Type*} (s : Finset ι) (x : ι → A) :
    ∃ z, (∑ a ∈ s, x a) ^ p = ∑ a ∈ s, x a ^ p + (p : A) * z := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp [zero_pow hp.out.ne_zero]⟩
  | @insert a s ha ih =>
    obtain ⟨z, hz⟩ := ih
    obtain ⟨r, hr⟩ := exists_add_pow_prime_eq hp.out (x a) (∑ a ∈ s, x a)
    refine ⟨z + x a * (∑ a ∈ s, x a) * r, ?_⟩
    rw [Finset.sum_insert ha, Finset.sum_insert ha, hr, hz]; ring

lemma dl_pow_p (a : Fq p k) : (dl a : GA p k) ^ p = dl 0 := by
  unfold dl
  rw [AddMonoidAlgebra.single_pow, one_pow]
  congr 1
  rw [nsmul_eq_mul, CharP.cast_eq_zero, zero_mul]

lemma dl_sub_pow (a : Fq p k) : ∃ z : GA p k, (dl a - dl 0) ^ p = (p : GA p k) * z := by
  obtain ⟨r, hr⟩ := exists_add_pow_prime_eq hp.out (dl a : GA p k) (-dl 0)
  rcases hp.out.eq_two_or_odd' with h2 | hodd
  · refine ⟨dl 0 + dl a * (-dl 0) * r, ?_⟩
    have hev : Even p := h2 ▸ even_two
    have hc : ((p : ℕ) : GA p k) = ((2 : ℕ) : GA p k) := congrArg (fun n : ℕ => (n : GA p k)) h2
    rw [sub_eq_add_neg, hr, dl_pow_p, hev.neg_pow, dl_pow_p]
    linear_combination (-(dl 0 : GA p k)) * hc
  · refine ⟨dl a * (-dl 0) * r, ?_⟩
    rw [sub_eq_add_neg, hr, dl_pow_p, hodd.neg_pow, dl_pow_p]; ring

lemma Y_pow_p (i : ℕ) : ∃ z : GA p k, Y (p := p) (k := k) i ^ p = (p : Rg p k) • z := by
  unfold Y E
  obtain ⟨z, hz⟩ := pow_p_sum (p := p) (A := GA p k) (univ : Finset (Fq p k)ˣ)
    (fun a => chi p k (-((p ^ i : ℕ) : ℤ)) a • (dl (a : Fq p k) - dl 0))
  choose w hw using fun a : (Fq p k)ˣ => dl_sub_pow (p := p) (k := k) (a : Fq p k)
  refine ⟨∑ a : (Fq p k)ˣ, chi p k (-((p ^ i : ℕ) : ℤ)) a ^ p • w a + z, ?_⟩
  rw [hz]
  simp only [smul_pow, hw]
  rw [smul_add, Finset.smul_sum]
  congr 1
  · refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [smul_comm, ← nsmul_eq_mul, ← Nat.cast_smul_eq_nsmul (Rg p k)]
  · rw [← nsmul_eq_mul, ← Nat.cast_smul_eq_nsmul (Rg p k)]

/-! ### the carry rule -/

/-- extension of a digit vector by zeros -/
def extv (e : Fin k → ℕ) (j : ℕ) : ℕ := if h : j < k then e ⟨j, h⟩ else 0

lemma extv_fin (e : Fin k → ℕ) (i : Fin k) : extv e i = e i := by simp [extv, i.isLt]

lemma Wv_eq_range (e : Fin k → ℕ) : Wv p e = ∑ j ∈ range k, extv e j * p ^ j := by
  unfold Wv; rw [← Fin.sum_univ_eq_sum_range (fun j => extv e j * p ^ j)]; simp [extv_fin]

lemma Sv_eq_range (e : Fin k → ℕ) : Sv e = ∑ j ∈ range k, extv e j := by
  unfold Sv; rw [← Fin.sum_univ_eq_sum_range (fun j => extv e j)]; simp [extv_fin]

lemma extv_lt (e : Fin k → ℕ) (hlt : ∀ i, e i < p) : ∀ j < k, extv e j < p := by
  intro j hj; simp only [extv, dif_pos hj]; exact hlt _

lemma Wv_pos (e : Fin k → ℕ) (he : e ≠ 0) : 1 ≤ Wv p e := by
  obtain ⟨i, hi⟩ : ∃ i, e i ≠ 0 := by
    by_contra h; push_neg at h; exact he (funext h)
  unfold Wv
  have : 1 ≤ e i * p ^ (i : ℕ) := Nat.one_le_iff_ne_zero.2
    (Nat.mul_ne_zero hi (pow_ne_zero _ hp.out.ne_zero))
  exact le_trans this (Finset.single_le_sum (f := fun j => e j * p ^ (j : ℕ))
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))

lemma Wv_mem (e : Fin k → ℕ) (he : e ≠ 0) (hlt : ∀ i, e i < p) :
    Wv p e ∈ Icc 1 (p ^ k - 1) := by
  rw [Finset.mem_Icc]
  refine ⟨Wv_pos e he, ?_⟩
  have := sum_lt_pow hp.out.pos k (extv e) (extv_lt e hlt)
  rw [← Wv_eq_range] at this; omega

lemma dsum_Wv (e : Fin k → ℕ) (hlt : ∀ i, e i < p) : dsum p k (Wv p e) = Sv e := by
  rw [Wv_eq_range, dsum_of_sum hp.out.pos k (extv e) (extv_lt e hlt), Sv_eq_range]

lemma dg_Wv (e : Fin k → ℕ) (hlt : ∀ i, e i < p) (i : Fin k) : dg p (Wv p e) i = e i := by
  rw [Wv_eq_range, dg_of_sum hp.out.pos k (extv e) (extv_lt e hlt) i i.isLt, extv_fin]

/-- the next position (cyclically) -/
def nx (i : Fin k) : Fin k := ⟨((i : ℕ) + 1) % k, Nat.mod_lt _ (by have := i.isLt; omega)⟩

lemma pow_nx_dvd (i : Fin k) :
    ((p ^ k - 1 : ℕ) : ℤ) ∣ ((p ^ ((nx i : Fin k) : ℕ) : ℕ) : ℤ) - ((p * p ^ (i : ℕ) : ℕ) : ℤ) := by
  have hi := i.isLt
  unfold nx
  simp only
  by_cases h : (i : ℕ) + 1 < k
  · rw [Nat.mod_eq_of_lt h, pow_succ', sub_self]; exact dvd_zero _
  · have h' : (i : ℕ) + 1 = k := by omega
    rw [h', Nat.mod_self, pow_zero, ← pow_succ', h']
    refine ⟨-1, ?_⟩
    have : 1 ≤ p ^ k := one_le_P p k
    push_cast [Nat.cast_sub this]; ring

lemma Y_pow_eq (i : Fin k) : ∃ c : Rg p k, (p : Rg p k) ∣ c ∧
    Y (p := p) (k := k) i ^ p = c • Y (p := p) (k := k) (nx i) := by
  have hw : 1 ≤ p * p ^ (i : ℕ) := Nat.one_le_iff_ne_zero.2
    (Nat.mul_ne_zero hp.out.ne_zero (pow_ne_zero _ hp.out.ne_zero))
  have he := eigen (Y (p := p) (k := k) i ^ p) (aug_pow_Y _ _ hp.out.one_lt.le) (p * p ^ (i : ℕ)) hw
    (fun c => by rw [sig_pow_Y]; congr 2)
  obtain ⟨z, hz⟩ := Y_pow_p (p := p) (k := k) (i : ℕ)
  refine ⟨phi p k (vr (p := p) (k := k) (p * p ^ (i : ℕ))) (Y (p := p) (k := k) i ^ p), ?_, ?_⟩
  · rw [hz, phi_smul]; exact dvd_mul_right _ _
  · conv_lhs => rw [he]
    congr 1
    unfold Y
    rw [vr_eq_of_dvd _ (p ^ ((nx i : Fin k) : ℕ)) hw (Nat.one_le_pow _ _ hp.out.pos), E_vr _
      (Nat.one_le_pow _ _ hp.out.pos)]
    have := pow_nx_dvd (p := p) (k := k) i
    rw [← dvd_neg, neg_sub]; exact this

lemma carry : ∀ (n : ℕ) (e : Fin k → ℕ), Sv e = n → e ≠ 0 →
    ∃ (γ : Rg p k) (N : ℕ), Mo (p := p) e = γ • E p k (vr (p := p) (k := k) (Wv p e)) ∧
      N * (p - 1) + dsum p k (vr (p := p) (k := k) (Wv p e)) = Sv e ∧ (p : Rg p k) ^ N ∣ γ := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro e hn he
  by_cases hlt : ∀ i, e i < p
  · refine ⟨_, 0, Mo_eigen e he, ?_, by simp⟩
    rw [vr_of_mem _ (Wv_mem e he hlt), dsum_Wv e hlt]; simp
  · push_neg at hlt
    obtain ⟨i, hi⟩ := hlt
    obtain ⟨c, hcd, hc⟩ := Y_pow_eq (p := p) (k := k) i
    set e₁ := e - Pi.single i p with he₁
    set e₂ := e₁ + Pi.single (nx i) 1 with he₂
    have hsplit : e = e₁ + Pi.single i p := by
      funext l
      by_cases h : l = i
      · subst h; simp [he₁]; omega
      · simp [he₁, Pi.single_apply, h]
    have hMo : Mo (p := p) e = c • Mo (p := p) e₂ := by
      conv_lhs => rw [hsplit]
      rw [Mo_add, Mo_single, hc, he₂, Mo_add, Mo_single, pow_one, mul_smul_comm]
    have hS : Sv e₂ + (p - 1) = Sv e := by
      have h1 : Sv e = Sv e₁ + p := by conv_lhs => rw [hsplit]; rw [Sv_add, Sv_single]
      rw [he₂, Sv_add, Sv_single, h1]
      have := hp.out.one_lt; omega
    have hne : e₂ ≠ 0 := by
      intro h0
      have := congrFun h0 (nx i)
      simp [he₂] at this
    have hW1 : Wv p e = Wv p e₁ + p * p ^ (i : ℕ) := by
      conv_lhs => rw [hsplit]; rw [Wv_add, Wv_single]
    have hW2 : Wv p e₂ = Wv p e₁ + p ^ ((nx i : Fin k) : ℕ) := by
      rw [he₂, Wv_add, Wv_single, one_mul]
    have hW : vr (p := p) (k := k) (Wv p e₂) = vr (p := p) (k := k) (Wv p e) := by
      apply vr_eq_of_dvd _ _ (Wv_pos e₂ hne) (Wv_pos e he)
      rw [hW1, hW2]
      have := pow_nx_dvd (p := p) (k := k) i
      push_cast at this ⊢
      have e3 : ((Wv p e₁ : ℕ) : ℤ) + ((p : ℤ) ^ ((nx i : Fin k) : ℕ)) - ((Wv p e₁ : ℤ) + (p : ℤ) * (p : ℤ) ^ (i : ℕ)) =
          (p : ℤ) ^ ((nx i : Fin k) : ℕ) - (p : ℤ) * (p : ℤ) ^ (i : ℕ) := by ring
      rw [e3]; exact this
    obtain ⟨γ, N, h1, h2, h3⟩ := ih (Sv e₂) (by have := hp.out.one_lt; omega) e₂ rfl hne
    refine ⟨c * γ, N + 1, ?_, ?_, ?_⟩
    · rw [hMo, h1, hW, smul_smul]
    · rw [← hW, ← hS, ← h2]; ring
    · rw [pow_succ']; exact mul_dvd_mul hcd h3

lemma Mo_unit : ∀ (n : ℕ) (e : Fin k → ℕ), Sv e = n → e ≠ 0 → (∀ i, e i < p) →
    ∃ lam : Rg p k, IsUnit lam ∧ Mo (p := p) e = lam • E p k (Wv p e) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro e hn he hlt
  obtain ⟨i, hi⟩ : ∃ i, e i ≠ 0 := by
    by_contra h; push_neg at h; exact he (funext h)
  set e₁ := e - Pi.single i 1 with he₁
  have hsplit : e = e₁ + Pi.single i 1 := by
    funext l
    by_cases h : l = i
    · subst h; simp [he₁]; omega
    · simp [he₁, Pi.single_apply, h]
  by_cases h0 : e₁ = 0
  · refine ⟨1, isUnit_one, ?_⟩
    rw [hsplit, h0, zero_add, Mo_single, pow_one, Wv_single, one_mul, one_smul]; rfl
  · have hlt1 : ∀ j, e₁ j < p := fun j => by
      have := hlt j; simp only [he₁, Pi.sub_apply]; omega
    have hS1 : Sv e₁ < n := by
      have : Sv e = Sv e₁ + 1 := by conv_lhs => rw [hsplit]; rw [Sv_add, Sv_single]
      omega
    obtain ⟨lam, hlam, hM⟩ := ih (Sv e₁) hS1 e₁ rfl h0 hlt1
    have hW : Wv p e = Wv p e₁ + p ^ (i : ℕ) := by
      conv_lhs => rw [hsplit]; rw [Wv_add, Wv_single, one_mul]
    have hpi : 1 ≤ p ^ (i : ℕ) := Nat.one_le_pow _ _ hp.out.pos
    have hmem := Wv_mem e he hlt
    have hdig : dg p (Wv p e₁) i ≤ p - 2 := by
      rw [dg_Wv e₁ hlt1 i]
      have := hlt i; simp only [he₁, Pi.sub_apply, Pi.single_eq_same]; omega
    have hJ := Jc_isUnit (p := p) (k := k) (Wv p e₁) i i.isLt (Wv_pos e₁ h0)
      (by rw [← hW]; exact (Finset.mem_Icc.1 hmem).2) hdig
    refine ⟨lam * Jc (p := p) (k := k) (Wv p e₁) (p ^ (i : ℕ)), hlam.mul hJ, ?_⟩
    conv_lhs => rw [hsplit]
    rw [Mo_add, Mo_single, pow_one, hM, Y, smul_mul_assoc, E_mul _ _ (Wv_pos e₁ h0) hpi, smul_smul,
      ← hW, vr_of_mem _ hmem]

/-- the digit vector of u -/
def dv (u : ℕ) : Fin k → ℕ := fun i => dg p u i

lemma Wv_dv (u : ℕ) (hu : u < p ^ k) : Wv p (dv (p := p) (k := k) u) = u := by
  rw [Wv_eq_range]
  conv_rhs => rw [eq_sum_dg p u k hu]
  refine Finset.sum_congr rfl (fun j hj => ?_)
  simp [extv, Finset.mem_range.1 hj, dv]

lemma Sv_dv (u : ℕ) : Sv (dv (p := p) (k := k) u) = dsum p k u := by
  rw [Sv_eq_range]; unfold dsum
  refine Finset.sum_congr rfl (fun j hj => ?_)
  simp [extv, Finset.mem_range.1 hj, dv]

lemma dv_lt (u : ℕ) (i : Fin k) : dv (p := p) (k := k) u i < p := dg_lt hp.out.pos _ _

/-- the valuation of J(u, w) is at least the number of carries -/
lemma Jc_val (u w : ℕ) (hu : u ∈ Icc 1 (p ^ k - 1)) (hw : w ∈ Icc 1 (p ^ k - 1)) :
    ∃ N, N * (p - 1) + dsum p k (vr (p := p) (k := k) (u + w)) = dsum p k u + dsum p k w ∧
      (p : Rg p k) ^ N ∣ Jc (p := p) (k := k) u w := by
  rw [Finset.mem_Icc] at hu hw
  have hP := one_le_P p k
  have hWu := Wv_dv (p := p) (k := k) u (by omega)
  have hWw := Wv_dv (p := p) (k := k) w (by omega)
  have hne : ∀ x, 1 ≤ x → x < p ^ k → dv (p := p) (k := k) x ≠ 0 := by
    intro x hx1 hx2 h0
    have := Wv_dv (p := p) (k := k) x hx2
    rw [h0] at this; simp [Wv] at this; omega
  obtain ⟨lu, hlu, hMu⟩ := Mo_unit (p := p) (k := k) _ (dv (p := p) (k := k) u) rfl (hne u hu.1 (by omega))
    (dv_lt u)
  obtain ⟨lw, hlw, hMw⟩ := Mo_unit (p := p) (k := k) _ (dv (p := p) (k := k) w) rfl (hne w hw.1 (by omega))
    (dv_lt w)
  have hne2 : dv (p := p) (k := k) u + dv (p := p) (k := k) w ≠ 0 := by
    intro h0
    have := congrArg (Wv p) h0
    rw [Wv_add, hWu, hWw] at this; simp [Wv] at this; omega
  obtain ⟨γ, N, h1, h2, h3⟩ := carry (p := p) (k := k) _ _ rfl hne2
  rw [Wv_add, hWu, hWw] at h1 h2
  rw [Sv_add, Sv_dv, Sv_dv] at h2
  refine ⟨N, h2, ?_⟩
  rw [Mo_add, hMu, hMw, hWu, hWw, smul_mul_smul_comm, E_mul _ _ hu.1 hw.1, smul_smul] at h1
  have h4 := congrArg (phi p k (vr (p := p) (k := k) (u + w))) h1
  rw [phi_smul, phi_smul, phi_E, if_pos (by rw [sub_self]; exact dvd_zero _), mul_one,
    mul_one] at h4
  rw [← h4] at h3
  exact ((hlu.mul hlw).dvd_mul_left).1 h3

end DigitAux
end SpherePack
