import SpherePack.DigitAuxRing

/-!
# Characters, the group ring R[𝔽_P] and its eigenbasis E_u (§2.3 of the proof with explicit constants)
-/

open Finset

set_option linter.unusedSectionVars false

noncomputable section
namespace SpherePack
namespace DigitAux

variable (p k : ℕ) [hp : Fact p.Prime] [hk1 : Fact (1 < p ^ k)]

abbrev Fq := GaloisField p k

/-- P = p^k -/
abbrev PP : ℕ := p ^ k

lemma card_Fq : Fintype.card (Fq p k) = p ^ k := by
  rw [Fintype.card_eq_nat_card, GaloisField.card p k (k_ne_zero p k)]

lemma card_units : Fintype.card (Fq p k)ˣ = p ^ k - 1 := by
  rw [Fintype.card_units, card_Fq]

lemma one_le_P : 1 ≤ p ^ k := hk1.out.le

lemma red_P : red p k ((p ^ k : ℕ) : Rg p k) = 0 := by
  rw [map_natCast]; exact (CharP.cast_eq_zero_iff (Fq p k) p _).2 (dvd_pow_self p (k_ne_zero p k))

/-- (P - 1) is a unit -/
lemma isUnit_Pm1 : IsUnit (((p ^ k - 1 : ℕ) : Rg p k)) := by
  apply isUnit_of_red_ne_zero
  rw [Nat.cast_sub (one_le_P p k), Nat.cast_one, map_sub, red_P, map_one, zero_sub]
  exact neg_ne_zero.2 one_ne_zero

/-- (P - 1)⁻¹ -/
def iP : Rg p k := ((isUnit_Pm1 p k).unit⁻¹ : (Rg p k)ˣ)

lemma iP_mul : iP p k * ((p ^ k - 1 : ℕ) : Rg p k) = 1 := by
  unfold iP; exact (isUnit_Pm1 p k).val_inv_mul

/-- Teichmüller on units -/
def Tu : (Fq p k)ˣ →* (Rg p k)ˣ := Units.map (T p k)

/-- the character a ↦ [a]^j -/
def chi (j : ℤ) (a : (Fq p k)ˣ) : Rg p k := ((Tu p k a ^ j : (Rg p k)ˣ) : Rg p k)

lemma chi_add (i j : ℤ) (a : (Fq p k)ˣ) : chi p k (i + j) a = chi p k i a * chi p k j a := by
  simp [chi, zpow_add]

lemma chi_mul (j : ℤ) (a b : (Fq p k)ˣ) : chi p k j (a * b) = chi p k j a * chi p k j b := by
  simp [chi, mul_zpow]

lemma chi_zero (a : (Fq p k)ˣ) : chi p k 0 a = 1 := by simp [chi]

lemma chi_natCast (j : ℕ) (a : (Fq p k)ˣ) : chi p k j a = T p k a ^ j := by
  simp [chi, Tu]

lemma red_chi (j : ℤ) (a : (Fq p k)ˣ) : red p k (chi p k j a) = ((a ^ j : (Fq p k)ˣ) : Fq p k) := by
  have : ∀ b : (Fq p k)ˣ, red p k ((Tu p k b : (Rg p k)ˣ) : Rg p k) = (b : Fq p k) := fun b => by
    simp [Tu, red_T]
  have h2 := this (a ^ j)
  rw [map_zpow] at h2
  exact h2

lemma chi_isUnit (j : ℤ) (a : (Fq p k)ˣ) : IsUnit (chi p k j a) := by
  simp [chi]

lemma pow_card_sub_one (a : (Fq p k)ˣ) : a ^ (p ^ k - 1) = 1 := by
  rw [← card_units]; exact pow_card_eq_one

lemma zpow_eq_one_of_dvd (a : (Fq p k)ˣ) (j : ℤ) (h : ((p ^ k - 1 : ℕ) : ℤ) ∣ j) : a ^ j = 1 := by
  obtain ⟨t, rfl⟩ := h
  rw [zpow_mul, zpow_natCast, pow_card_sub_one, one_zpow]

lemma chi_periodic (j : ℤ) (a : (Fq p k)ˣ) :
    chi p k (j + (p ^ k - 1 : ℕ)) a = chi p k j a := by
  rw [chi_add]
  have : chi p k ((p ^ k - 1 : ℕ) : ℤ) a = 1 := by
    simp only [chi, map_zpow]
    rw [← map_zpow, zpow_natCast, pow_card_sub_one, map_one, Units.val_one]
  rw [this, mul_one]

/-- a generator of the cyclic group 𝔽_P^× -/
lemma exists_gen : ∃ g : (Fq p k)ˣ, ∀ j : ℤ, g ^ j = 1 → ((p ^ k - 1 : ℕ) : ℤ) ∣ j := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (Fq p k)ˣ)
  refine ⟨g, fun j hj => ?_⟩
  have ho : orderOf g = p ^ k - 1 := by
    rw [← card_units, ← Nat.card_eq_fintype_card]; exact orderOf_eq_card_of_forall_mem_zpowers hg
  rw [← ho]; exact orderOf_dvd_iff_zpow_eq_one.2 hj

/-- orthogonality of characters -/
lemma sum_chi (j : ℤ) :
    ∑ a : (Fq p k)ˣ, chi p k j a = if ((p ^ k - 1 : ℕ) : ℤ) ∣ j then ((p ^ k - 1 : ℕ) : Rg p k) else 0 := by
  split_ifs with h
  · have : ∀ a : (Fq p k)ˣ, chi p k j a = 1 := fun a => by
      simp only [chi]; rw [← map_zpow, zpow_eq_one_of_dvd p k a j h, map_one, Units.val_one]
    simp only [this, Finset.sum_const, Finset.card_univ, card_units, nsmul_eq_mul, mul_one]
  · obtain ⟨g, hg⟩ := exists_gen p k
    have hgj : g ^ j ≠ 1 := fun h' => h (hg j h')
    have hs : ∑ a : (Fq p k)ˣ, chi p k j a = chi p k j g * ∑ a : (Fq p k)ˣ, chi p k j a := by
      rw [Finset.mul_sum]
      exact (Fintype.sum_equiv (Equiv.mulLeft g) _ _ (fun a => by simp [chi_mul])).symm
    have hu : IsUnit (chi p k j g - 1) := by
      apply isUnit_of_red_ne_zero
      rw [map_sub, red_chi, map_one, sub_ne_zero]
      intro h'; exact hgj (Units.val_eq_one.1 h')
    have : (chi p k j g - 1) * ∑ a : (Fq p k)ˣ, chi p k j a = 0 := by rw [sub_mul, ← hs]; ring
    exact (hu.mul_right_eq_zero).1 this

lemma sum_Icc_one {M : Type*} [AddCommMonoid M] (n : ℕ) (f : ℕ → M) :
    ∑ v ∈ Icc 1 n, f v = ∑ v ∈ range n, f (v + 1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_Icc_succ_top (by omega), ih, Finset.sum_range_succ]

/-- the geometric sum over a full period -/
lemma sum_Icc_chi (c : (Fq p k)ˣ) :
    ∑ v ∈ Icc 1 (p ^ k - 1), chi p k v c = if c = 1 then ((p ^ k - 1 : ℕ) : Rg p k) else 0 := by
  split_ifs with h
  · subst h
    have : ∀ v : ℕ, chi p k v 1 = 1 := fun v => by simp [chi]
    simp [this]
  · have hu : IsUnit (T p k c - 1) := by
      apply isUnit_of_red_ne_zero
      rw [map_sub, red_T, map_one, sub_ne_zero]
      intro h'; exact h (Units.val_eq_one.1 h')
    have hP : T p k c ^ (p ^ k - 1) = 1 := by
      rw [← map_pow]
      have : ((c : Fq p k)) ^ (p ^ k - 1) = 1 := by
        rw [← Units.val_pow_eq_pow_val, pow_card_sub_one, Units.val_one]
      rw [this, map_one]
    have hg : (∑ v ∈ range (p ^ k - 1), T p k c ^ v) * (T p k c - 1) = 0 := by
      rw [geom_sum_mul, hP, sub_self]
    have hg0 : ∑ v ∈ range (p ^ k - 1), T p k c ^ v = 0 := (hu.mul_left_eq_zero).1 hg
    have e : ∑ v ∈ Icc 1 (p ^ k - 1), chi p k v c = T p k c * ∑ v ∈ range (p ^ k - 1), T p k c ^ v := by
      rw [Finset.mul_sum, sum_Icc_one]
      refine Finset.sum_congr rfl (fun v _ => ?_)
      rw [chi_natCast, pow_succ, mul_comm]
    rw [e, hg0, mul_zero]

/-! ### the group ring -/

abbrev GA := AddMonoidAlgebra (Rg p k) (Fq p k)

variable {p k}

/-- coefficients -/
def cf (x : GA p k) (a : Fq p k) : Rg p k := x.coeff a

lemma ext_cf {x y : GA p k} (h : ∀ a, cf x a = cf y a) : x = y := by
  apply AddMonoidAlgebra.ext; ext a; exact h a

@[simp] lemma cf_add (x y : GA p k) (a : Fq p k) : cf (x + y) a = cf x a + cf y a := by
  simp [cf]

@[simp] lemma cf_sub (x y : GA p k) (a : Fq p k) : cf (x - y) a = cf x a - cf y a := by
  simp [cf]

@[simp] lemma cf_smul (r : Rg p k) (x : GA p k) (a : Fq p k) : cf (r • x) a = r * cf x a := by
  simp [cf]

@[simp] lemma cf_sum {ι : Type*} (s : Finset ι) (f : ι → GA p k) (a : Fq p k) :
    cf (∑ i ∈ s, f i) a = ∑ i ∈ s, cf (f i) a := by
  simp [cf]

@[simp] lemma cf_single (b : Fq p k) (r : Rg p k) (a : Fq p k) :
    cf (AddMonoidAlgebra.single b r) a = if b = a then r else 0 := by
  simp [cf, Finsupp.single_apply]

@[simp] lemma cf_zero (a : Fq p k) : cf (0 : GA p k) a = 0 := by simp [cf]

lemma cf_mul (x y : GA p k) (c : Fq p k) : cf (x * y) c = ∑ a, cf x a * cf y (c - a) := by
  unfold cf
  rw [AddMonoidAlgebra.coeff_mul_apply_left, Finsupp.sum_fintype _ _ (fun _ => by simp)]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [neg_add_eq_sub]

/-- δ_a -/
def dl (a : Fq p k) : GA p k := AddMonoidAlgebra.single a 1

/-- augmentation -/
def aug (x : GA p k) : Rg p k := ∑ a, cf x a

lemma aug_mul (x y : GA p k) : aug (x * y) = aug x * aug y := by
  unfold aug
  simp only [cf_mul]
  rw [Finset.sum_comm, Finset.sum_mul]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [← Finset.mul_sum]
  congr 1
  exact Fintype.sum_equiv (Equiv.subRight a) _ _ (fun c => rfl)

lemma sum_F (f : Fq p k → Rg p k) : ∑ b, f b = f 0 + ∑ a : (Fq p k)ˣ, f a := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ 0)]
  congr 1
  symm
  refine Finset.sum_nbij' (fun a => (a : Fq p k)) (fun b => if h : b = 0 then 1 else Units.mk0 b h)
    ?_ ?_ ?_ ?_ ?_
  · intro a _; simp [a.ne_zero]
  · intro b _; simp
  · intro a _; simp [a.ne_zero]
  · intro b hb
    have hb' : b ≠ 0 := by simpa using hb
    simp [hb']
  · intro a _; rfl

variable (p k)

/-- E_u = ∑_{a ≠ 0} [a]^{-u} (δ_a - δ_0) -/
def E (u : ℕ) : GA p k := ∑ a : (Fq p k)ˣ, chi p k (-(u : ℤ)) a • (dl (a : Fq p k) - dl 0)

/-- the coordinate functional φ_v(x) = (P-1)⁻¹ ∑_{a ≠ 0} [a]^v x(a) -/
def phi (v : ℕ) (x : GA p k) : Rg p k := iP p k * ∑ a : (Fq p k)ˣ, chi p k v a * cf x a

variable {p k}

lemma cf_E_unit (u : ℕ) (b : (Fq p k)ˣ) : cf (E p k u) b = chi p k (-(u : ℤ)) b := by
  unfold E dl
  simp only [cf_sum, cf_smul, cf_sub, cf_single]
  rw [Finset.sum_eq_single b]
  · have : (0 : Fq p k) ≠ b := fun h => b.ne_zero h.symm
    simp [this]
  · intro a _ hab
    have h1 : (a : Fq p k) ≠ b := fun h => hab (Units.ext h)
    have h2 : (0 : Fq p k) ≠ b := fun h => b.ne_zero h.symm
    simp [h1, h2]
  · simp

lemma cf_E_zero (u : ℕ) : cf (E p k u) 0 = -∑ a : (Fq p k)ˣ, chi p k (-(u : ℤ)) a := by
  unfold E dl
  simp only [cf_sum, cf_smul, cf_sub, cf_single]
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  simp [a.ne_zero]

lemma aug_E (u : ℕ) : aug (E p k u) = 0 := by
  unfold aug; rw [sum_F, cf_E_zero]
  simp only [cf_E_unit]; ring

lemma phi_add (v : ℕ) (x y : GA p k) : phi p k v (x + y) = phi p k v x + phi p k v y := by
  simp only [phi, cf_add, mul_add, Finset.sum_add_distrib]

lemma phi_smul (v : ℕ) (r : Rg p k) (x : GA p k) : phi p k v (r • x) = r * phi p k v x := by
  simp only [phi, cf_smul, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun a _ => by ring)

lemma phi_sum {ι : Type*} (v : ℕ) (s : Finset ι) (f : ι → GA p k) :
    phi p k v (∑ i ∈ s, f i) = ∑ i ∈ s, phi p k v (f i) := by
  simp only [phi, cf_sum, Finset.mul_sum]
  rw [Finset.sum_comm]

lemma phi_zero (v : ℕ) : phi p k v 0 = 0 := by simp [phi]

lemma phi_E (u v : ℕ) :
    phi p k v (E p k u) = if ((p ^ k - 1 : ℕ) : ℤ) ∣ ((v : ℤ) - u) then 1 else 0 := by
  unfold phi
  simp only [cf_E_unit, ← chi_add, ← sub_eq_add_neg]
  rw [sum_chi]
  split_ifs with h
  · exact iP_mul p k
  · simp

/-- expansion in the basis E_v, v ∈ [1, P-1] -/
lemma expand (x : GA p k) (hx : aug x = 0) :
    ∑ v ∈ Icc 1 (p ^ k - 1), phi p k v x • E p k v = x := by
  apply ext_cf
  intro b
  simp only [cf_sum, cf_smul]
  by_cases hb : b = 0
  · subst hb
    simp only [cf_E_zero, sum_chi]
    have hsplit : ∀ v ∈ Icc 1 (p ^ k - 1), phi p k v x *
        -(if ((p ^ k - 1 : ℕ) : ℤ) ∣ -(v : ℤ) then ((p ^ k - 1 : ℕ) : Rg p k) else 0) =
        if v = p ^ k - 1 then -(phi p k v x * ((p ^ k - 1 : ℕ) : Rg p k)) else 0 := by
      intro v hv
      rw [Finset.mem_Icc] at hv
      by_cases hv1 : v = p ^ k - 1
      · rw [if_pos hv1, if_pos (by rw [hv1]; exact dvd_neg.2 dvd_rfl)]; ring
      · rw [if_neg hv1, if_neg, neg_zero, mul_zero]
        rw [dvd_neg]
        intro hd
        have hd' : (p ^ k - 1) ∣ v := Int.natCast_dvd_natCast.1 hd
        have := Nat.le_of_dvd (by omega) hd'
        omega
    rw [Finset.sum_congr rfl hsplit, Finset.sum_ite_eq' (Icc 1 (p ^ k - 1)) (p ^ k - 1)]
    have hmem : p ^ k - 1 ∈ Icc 1 (p ^ k - 1) := by
      rw [Finset.mem_Icc]
      have := hk1.out
      constructor
      · have : 2 ≤ p ^ k := by
          have h2 := hp.out.two_le
          calc 2 ≤ p := h2
            _ ≤ p ^ k := Nat.le_self_pow (k_ne_zero p k) p
        omega
      · exact le_refl _
    rw [if_pos hmem]
    unfold phi aug at *
    rw [sum_F] at hx
    have hchi : ∀ a : (Fq p k)ˣ, chi p k ((p ^ k - 1 : ℕ) : ℕ) a = 1 := fun a => by
      have := chi_periodic p k 0 a; rw [zero_add] at this; rw [this, chi_zero]
    simp only [hchi, one_mul]
    linear_combination (-(∑ a : (Fq p k)ˣ, cf x a)) * iP_mul p k - hx
  · set b' := Units.mk0 b hb
    have hbb : b = (b' : Fq p k) := rfl
    rw [hbb]
    simp only [cf_E_unit]
    unfold phi
    simp only [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    have h1 : ∀ a : (Fq p k)ˣ, ∑ v ∈ Icc 1 (p ^ k - 1),
        iP p k * (chi p k v a * cf x a) * chi p k (-(v : ℤ)) b' =
        iP p k * cf x a * ∑ v ∈ Icc 1 (p ^ k - 1), chi p k v (a * b'⁻¹) := by
      intro a
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun v _ => ?_)
      have : chi p k (-(v : ℤ)) b' = chi p k v b'⁻¹ := by simp [chi]
      rw [this, chi_mul]; ring
    rw [Finset.sum_congr rfl (fun a _ => h1 a)]
    simp only [sum_Icc_chi, mul_inv_eq_one]
    rw [Finset.sum_eq_single b']
    · rw [if_pos rfl, mul_right_comm, iP_mul, one_mul]
    · intro a _ hab; rw [if_neg hab, mul_zero]
    · simp

/-! ### the multiplicative action -/

/-- multiplication by a unit as an additive automorphism -/
def mulE (c : (Fq p k)ˣ) : Fq p k ≃+ Fq p k where
  toFun x := c * x
  invFun x := ((c⁻¹ : (Fq p k)ˣ) : Fq p k) * x
  left_inv x := by simp
  right_inv x := by simp
  map_add' x y := mul_add _ _ _

/-- the ring automorphism δ_a ↦ δ_{c a} -/
def sig (c : (Fq p k)ˣ) : GA p k →+* GA p k :=
  (AddMonoidAlgebra.mapDomainRingEquiv (Rg p k) (mulE c)).toRingHom

lemma cf_sig (c : (Fq p k)ˣ) (x : GA p k) (b : Fq p k) :
    cf (sig c x) b = cf x (((c⁻¹ : (Fq p k)ˣ) : Fq p k) * b) := by
  unfold sig cf
  simp [Finsupp.equivMapDomain_apply, mulE]

lemma phi_sig (v : ℕ) (c : (Fq p k)ˣ) (x : GA p k) : phi p k v (sig c x) = chi p k v c * phi p k v x := by
  unfold phi
  simp only [cf_sig]
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Fintype.sum_equiv (Equiv.mulLeft c⁻¹) _ _ (fun a => ?_)
  simp only [Equiv.coe_mulLeft, Units.val_mul]
  have : chi p k v a = chi p k v c * chi p k v (c⁻¹ * a) := by
    rw [← chi_mul, mul_inv_cancel_left]
  rw [this]; ring

lemma sig_dl (c : (Fq p k)ˣ) (a : Fq p k) : sig c (dl a) = dl ((c : Fq p k) * a) := by
  unfold sig dl
  simp [mulE]

lemma sig_smul (c : (Fq p k)ˣ) (r : Rg p k) (x : GA p k) : sig c (r • x) = r • sig c x := by
  apply ext_cf; intro b; simp [cf_sig]

lemma chi_neg_inv (j : ℤ) (c : (Fq p k)ˣ) : chi p k (-j) c⁻¹ = chi p k j c := by
  simp [chi]

lemma sig_E (c : (Fq p k)ˣ) (u : ℕ) : sig c (E p k u) = chi p k u c • E p k u := by
  apply ext_cf; intro b
  rw [cf_sig, cf_smul]
  by_cases hb : b = 0
  · subst hb
    rw [mul_zero, cf_E_zero, sum_chi]
    split_ifs with h
    · have : chi p k u c = 1 := by
        simp only [chi]; rw [← map_zpow, zpow_natCast]
        have h' : ((p ^ k - 1 : ℕ) : ℤ) ∣ (u : ℤ) := by
          have := dvd_neg.1 h; exact this
        have : c ^ (u : ℤ) = 1 := zpow_eq_one_of_dvd p k c u h'
        rw [zpow_natCast] at this; rw [this, map_one, Units.val_one]
      rw [this, one_mul]
    · simp
  · set b' := Units.mk0 b hb
    have hbb : b = (b' : Fq p k) := rfl
    have h2 : ((c⁻¹ : (Fq p k)ˣ) : Fq p k) * b = ((c⁻¹ * b' : (Fq p k)ˣ) : Fq p k) := by
      rw [hbb, Units.val_mul]
    rw [h2, cf_E_unit, hbb, cf_E_unit, chi_mul, chi_neg_inv]

/-- representative in [1, P-1] of n ≥ 1 modulo P - 1 -/
def vr (n : ℕ) : ℕ := (n - 1) % (p ^ k - 1) + 1

lemma Pm1_pos : 0 < p ^ k - 1 := by have := hk1.out; omega

lemma vr_mem (n : ℕ) : vr (p := p) (k := k) n ∈ Icc 1 (p ^ k - 1) := by
  unfold vr
  have h := Nat.mod_lt (n - 1) (Pm1_pos (p := p) (k := k))
  rw [Finset.mem_Icc]; omega

lemma vr_dvd (n : ℕ) (hn : 1 ≤ n) :
    ((p ^ k - 1 : ℕ) : ℤ) ∣ ((vr (p := p) (k := k) n : ℕ) : ℤ) - (n : ℤ) := by
  unfold vr
  have h := Nat.mod_add_div (n - 1) (p ^ k - 1)
  refine ⟨-(((n - 1) / (p ^ k - 1) : ℕ) : ℤ), ?_⟩
  have : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := by omega
  push_cast
  have h' : (((n - 1) % (p ^ k - 1) : ℕ) : ℤ) + ((p ^ k - 1 : ℕ) : ℤ) * (((n - 1) / (p ^ k - 1) : ℕ) : ℤ)
      = (n : ℤ) - 1 := by rw [← this]; exact_mod_cast h
  linarith

lemma eq_of_dvd_Icc (v w : ℕ) (hv : v ∈ Icc 1 (p ^ k - 1)) (hw : w ∈ Icc 1 (p ^ k - 1))
    (h : ((p ^ k - 1 : ℕ) : ℤ) ∣ (v : ℤ) - (w : ℤ)) : v = w := by
  rw [Finset.mem_Icc] at hv hw
  obtain ⟨t, ht⟩ := h
  have hP := Pm1_pos (p := p) (k := k)
  have h1 : (v : ℤ) - w < ((p ^ k - 1 : ℕ) : ℤ) := by omega
  have h2 : -((p ^ k - 1 : ℕ) : ℤ) < (v : ℤ) - w := by omega
  have ht0 : t = 0 := by
    rcases lt_trichotomy t 0 with h | h | h
    · have : ((p ^ k - 1 : ℕ) : ℤ) * t ≤ -((p ^ k - 1 : ℕ) : ℤ) := by nlinarith
      omega
    · exact h
    · have : ((p ^ k - 1 : ℕ) : ℤ) ≤ ((p ^ k - 1 : ℕ) : ℤ) * t := by nlinarith
      omega
  rw [ht0, mul_zero] at ht; omega

/-- an element of the augmentation ideal on which 𝔽_P^× acts by [c]^w is a multiple of E_{vr w} -/
lemma eigen (x : GA p k) (hx : aug x = 0) (w : ℕ) (hw1 : 1 ≤ w)
    (hw : ∀ c, sig c x = chi p k w c • x) :
    x = phi p k (vr (p := p) (k := k) w) x • E p k (vr (p := p) (k := k) w) := by
  obtain ⟨g, hg⟩ := exists_gen p k
  have hz : ∀ v ∈ Icc 1 (p ^ k - 1), v ≠ vr (p := p) (k := k) w → phi p k v x = 0 := by
    intro v hv hne
    have h1 := phi_sig (p := p) (k := k) v g x
    rw [hw g, phi_smul] at h1
    have hu : IsUnit (chi p k v g - chi p k w g) := by
      apply isUnit_of_red_ne_zero
      rw [map_sub, red_chi, red_chi, sub_ne_zero]
      intro heq
      have h2 : g ^ ((v : ℤ) - w) = 1 := by
        rw [zpow_sub, Units.val_eq_one.symm.trans (by rw [Units.val_mul, heq, ← Units.val_mul,
          mul_inv_cancel, Units.val_one]) |> fun h => h]
      have h3 := hg _ h2
      apply hne
      apply eq_of_dvd_Icc v _ hv (vr_mem w)
      have h4 := vr_dvd (p := p) (k := k) w hw1
      have : (v : ℤ) - (vr (p := p) (k := k) w : ℤ) = ((v : ℤ) - w) - ((vr (p := p) (k := k) w : ℤ) - w) := by ring
      rw [this]; exact dvd_sub h3 h4
    have : (chi p k v g - chi p k w g) * phi p k v x = 0 := by rw [sub_mul, h1]; ring
    exact (hu.mul_right_eq_zero).1 this
  conv_lhs => rw [← expand x hx]
  rw [Finset.sum_eq_single (vr (p := p) (k := k) w)]
  · intro v hv hne; rw [hz v hv hne, zero_smul]
  · intro h; exact absurd (vr_mem w) h

/-- products of the E's: E_u E_w = J(u,w) E_{u+w} -/
def Jc (u w : ℕ) : Rg p k := phi p k (vr (p := p) (k := k) (u + w)) (E p k u * E p k w)

lemma E_mul (u w : ℕ) (hu : 1 ≤ u) (hw : 1 ≤ w) :
    E p k u * E p k w = Jc (p := p) (k := k) u w • E p k (vr (p := p) (k := k) (u + w)) := by
  apply eigen _ _ (u + w) (by omega)
  · intro c
    rw [map_mul, sig_E, sig_E, smul_mul_smul_comm]
    congr 1
    push_cast; rw [chi_add]
  · rw [aug_mul, aug_E, zero_mul]

end DigitAux
end SpherePack
