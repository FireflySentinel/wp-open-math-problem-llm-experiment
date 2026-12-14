import Mathlib

/-!
# Bad vectors are long (§4.2 of the proof of the `d² (log log d)²` bound)

Let `J` be a set of primes `p_j` (distinct), `m = ∏_{j ∈ J} p_j`, and let `f` be an integer
function of `t ∈ ∏_j ℤ/p_j` which is sum-zero in every `t_j` (`j ∈ J`) and independent of the
other `t_j`. Write `ι(t) = ∑_{j ∈ J} (m/p_j) t_j`. If `f ≠ 0` and `∑_t f(t) ω^{ι(t)} = 0` in
`ZMod ℓ` for a primitive `m`-th root of unity `ω`, then `ℓ ≤ (∑_t |f t|)^{φ(m)}`:
`x = ∑_t f(t) ζ^{ι(t)} ∈ ℤ[ζ_m]` is non-zero (Fourier inversion and irreducibility of the
cyclotomic polynomial), lies in the kernel of `ζ ↦ ω` whose norm is `ℓ`, and every conjugate of
`x` has absolute value at most `∑_t |f t|`.
-/

open Polynomial NumberField Module
noncomputable section
set_option linter.unusedSectionVars false
namespace SpherePack
namespace AvgNT

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ι → ℕ) [hp : ∀ j, Fact (p j).Prime]

/-- product of the primes in `J` -/
def mJ (J : Finset ι) : ℕ := ∏ j ∈ J, p j

lemma mJ_pos (J : Finset ι) : 0 < mJ p J := Finset.prod_pos (fun j _ => (hp j).out.pos)

/-- `ι(t) = ∑_{j ∈ J} (m/p_j) t_j` -/
def iota (J : Finset ι) (t : (j : ι) → ZMod (p j)) : ℕ := ∑ j ∈ J, (mJ p J / p j) * (t j).val

lemma mJ_div (J : Finset ι) {j : ι} (hj : j ∈ J) : mJ p J / p j = ∏ j' ∈ J.erase j, p j' := by
  unfold mJ
  rw [← Finset.mul_prod_erase J p hj, Nat.mul_div_cancel_left _ (hp j).out.pos]

lemma dvd_mJ (J : Finset ι) {j : ι} (hj : j ∈ J) : p j ∣ mJ p J := Finset.dvd_prod_of_mem p hj

lemma mul_mJ_div (J : Finset ι) {j : ι} (hj : j ∈ J) : p j * (mJ p J / p j) = mJ p J :=
  Nat.mul_div_cancel' (dvd_mJ p J hj)

/-- fibre sums vanish -/
lemma sum_mul_eq_zero {R : Type*} [CommRing R] (j : ι) (f g : ((j : ι) → ZMod (p j)) → R)
    (hf : ∀ t, ∑ s, f (Function.update t j s) = 0) (hg : ∀ t s, g (Function.update t j s) = g t) :
    ∑ t, f t * g t = 0 := by
  let e : ZMod (p j) × {t : (j : ι) → ZMod (p j) // t j = 0} ≃ ((j : ι) → ZMod (p j)) :=
    { toFun := fun x => Function.update x.2.1 j x.1
      invFun := fun t => (t j, ⟨Function.update t j 0, by simp⟩)
      left_inv := by
        rintro ⟨s, t, ht⟩
        simp only [Function.update_self, Function.update_idem, Prod.mk.injEq, Subtype.mk.injEq,
          true_and]
        rw [← ht, Function.update_eq_self]
      right_inv := by
        intro t
        simp }
  rw [← e.sum_comp, Fintype.sum_prod_type_right]
  refine Finset.sum_eq_zero (fun t _ => ?_)
  simp only [e, Equiv.coe_fn_mk]
  simp_rw [hg, ← Finset.sum_mul]
  rw [hf, zero_mul]

lemma eq_of_agree (J : Finset ι) (f : ((j : ι) → ZMod (p j)) → ℤ)
    (hconst : ∀ t, ∀ j ∉ J, ∀ s, f (Function.update t j s) = f t) :
    ∀ t s, (∀ j ∈ J, t j = s j) → f t = f s := by
  intro t s h
  suffices H : ∀ D : Finset ι, ∀ t, (∀ j, j ∉ D → t j = s j) → (∀ j ∈ D, j ∉ J) → f t = f s by
    refine H (Finset.univ.filter (fun j => t j ≠ s j)) t (fun j hj => ?_)
      (fun j hj hjJ => (Finset.mem_filter.1 hj).2 (h j hjJ))
    by_contra hne
    exact hj (Finset.mem_filter.2 ⟨Finset.mem_univ _, hne⟩)
  intro D
  induction D using Finset.induction_on with
  | empty => intro t ht _; congr 1; funext j; exact ht j (by simp)
  | insert a D ha ih =>
    intro t ht hD
    rw [← hconst t a (hD a (Finset.mem_insert_self a D)) (s a)]
    apply ih
    · intro j hj
      by_cases hja : j = a
      · subst hja; simp
      · rw [Function.update_of_ne hja]; exact ht j (by simp [hja, hj])
    · intro j hj; exact hD j (Finset.mem_insert_of_mem hj)

lemma iota_update (J : Finset ι) {j : ι} (hj : j ∈ J) (t : (j : ι) → ZMod (p j)) (s : ZMod (p j)) :
    iota p J (Function.update t j s) = iota p J (Function.update t j 0) + (mJ p J / p j) * s.val := by
  unfold iota
  rw [← Finset.add_sum_erase J _ hj, ← Finset.add_sum_erase J _ hj]
  have : ∑ x ∈ J.erase j, mJ p J / p x * (Function.update t j s x).val =
      ∑ x ∈ J.erase j, mJ p J / p x * (Function.update t j 0 x).val := by
    refine Finset.sum_congr rfl (fun x hx => ?_)
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hx), Function.update_of_ne (Finset.ne_of_mem_erase hx)]
  rw [this]
  simp only [Function.update_self, ZMod.val_zero, mul_zero, zero_add]
  ring

lemma iota_eq_of_agree (J : Finset ι) {t s : (j : ι) → ZMod (p j)} (h : ∀ j ∈ J, t j = s j) :
    iota p J t = iota p J s := by
  unfold iota
  exact Finset.sum_congr rfl (fun j hj => by rw [h j hj])

/-- the Chinese remainder step -/
lemma eq_of_iota_dvd (hinj : Function.Injective p) (J : Finset ι) {t s : (j : ι) → ZMod (p j)}
    (h : (mJ p J : ℤ) ∣ (iota p J t : ℤ) - iota p J s) : ∀ j ∈ J, t j = s j := by
  intro j hj
  have hq := (hp j).out
  have key : ∀ u : (j : ι) → ZMod (p j),
      ((iota p J u : ℕ) : ZMod (p j)) = ((mJ p J / p j : ℕ) : ZMod (p j)) * u j := by
    intro u
    unfold iota
    rw [Nat.cast_sum, ← Finset.add_sum_erase J _ hj]
    rw [Finset.sum_eq_zero (fun j' hj' => ?_), add_zero]
    · push_cast; rw [ZMod.natCast_zmod_val]
    · have hj'J := Finset.mem_of_mem_erase hj'
      have hne := Finset.ne_of_mem_erase hj'
      have : p j ∣ mJ p J / p j' := by
        rw [mJ_div p J hj'J]
        exact Finset.dvd_prod_of_mem p (Finset.mem_erase.2 ⟨Ne.symm hne, hj⟩)
      rw [Nat.cast_mul, (ZMod.natCast_eq_zero_iff _ _).2 this, zero_mul]
  have hcast : ((iota p J t : ℕ) : ZMod (p j)) = ((iota p J s : ℕ) : ZMod (p j)) := by
    have h' : (p j : ℤ) ∣ (iota p J t : ℤ) - iota p J s :=
      (Int.natCast_dvd_natCast.2 (dvd_mJ p J hj)).trans h
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ (p j)).2 h'
    push_cast at this
    exact sub_eq_zero.1 this
  rw [key, key] at hcast
  have hne : ((mJ p J / p j : ℕ) : ZMod (p j)) ≠ 0 := by
    rw [mJ_div p J hj, Nat.cast_prod, Finset.prod_ne_zero_iff]
    intro j' hj' h0
    rw [ZMod.natCast_eq_zero_iff] at h0
    have := (Nat.prime_dvd_prime_iff_eq hq (hp j').out).1 h0
    exact Finset.ne_of_mem_erase hj' (hinj this).symm
  exact mul_left_cancel₀ hne hcast

/-- injectivity: `∑_t f(t) ζ^{ι(t)} = 0` forces `f = 0` -/
lemma eq_zero_of_sum_eq_zero (hinj : Function.Injective p) (J : Finset ι)
    (f : ((j : ι) → ZMod (p j)) → ℤ)
    (hsum : ∀ t, ∀ j ∈ J, ∑ s, f (Function.update t j s) = 0)
    (hconst : ∀ t, ∀ j ∉ J, ∀ s, f (Function.update t j s) = f t)
    {K : Type*} [Field K] [CharZero K] {ζ : K} (hζ : IsPrimitiveRoot ζ (mJ p J))
    (h0 : ∑ t, (f t : K) * ζ ^ iota p J t = 0) : f = 0 := by
  set m := mJ p J with hm
  have hmpos : 0 < m := mJ_pos p J
  let F : ℤ[X] := ∑ t, C (f t) * X ^ iota p J t
  have hF : aeval ζ F = 0 := by simpa [F] using h0
  have hdvd : cyclotomic m ℤ ∣ F := by
    rw [cyclotomic_eq_minpoly hζ hmpos]
    exact minpoly.isIntegrallyClosed_dvd (hζ.isIntegral hmpos) hF
  let μ : ℂ := Complex.exp (2 * Real.pi * Complex.I / m)
  have hμ : IsPrimitiveRoot μ m := Complex.isPrimitiveRoot_exp m hmpos.ne'
  have hS : ∀ k : ℕ, ∑ t, (f t : ℂ) * (μ ^ k) ^ iota p J t = 0 := by
    intro k
    by_cases hk : Nat.Coprime k m
    · have hμk : IsPrimitiveRoot (μ ^ k) m := hμ.pow_of_coprime k hk
      have hroot : (cyclotomic m ℂ).IsRoot (μ ^ k) := hμk.isRoot_cyclotomic hmpos
      obtain ⟨Q, hQ⟩ := hdvd
      have : eval (μ ^ k) (F.map (Int.castRingHom ℂ)) = 0 := by
        rw [hQ, Polynomial.map_mul, eval_mul, map_cyclotomic, hroot.eq_zero, zero_mul]
      simpa [F, Polynomial.map_sum, eval_finsetSum] using this
    · obtain ⟨q, hqp, hqk, hqm⟩ := Nat.Prime.not_coprime_iff_dvd.1 hk
      obtain ⟨j, hj, hqj⟩ : ∃ j ∈ J, q ∣ p j := (Prime.dvd_finsetProd_iff hqp.prime _).1 hqm
      have hqj' : q = p j := (Nat.prime_dvd_prime_iff_eq hqp (hp j).out).1 hqj
      rw [hqj'] at hqk
      obtain ⟨k', rfl⟩ := hqk
      have hg0 : ∀ u : (j : ι) → ZMod (p j),
          (μ ^ (p j * k')) ^ iota p J u = (μ ^ (p j * k')) ^ iota p J (Function.update u j 0) := by
        intro u
        conv_lhs => rw [← Function.update_eq_self j u]
        rw [iota_update p J hj, pow_add]
        have : (μ ^ (p j * k')) ^ (mJ p J / p j * (u j).val) = 1 := by
          rw [← pow_mul, show p j * k' * (mJ p J / p j * (u j).val) =
            (p j * (mJ p J / p j)) * (k' * (u j).val) by ring, mul_mJ_div p J hj, pow_mul,
            hμ.pow_eq_one, one_pow]
        rw [this, mul_one]
      apply sum_mul_eq_zero p j (fun t => (f t : ℂ)) (fun t => (μ ^ (p j * k')) ^ iota p J t)
      · intro t; exact_mod_cast hsum t j hj
      · intro t s
        rw [hg0, hg0 t, Function.update_idem]
  funext s
  set c := m - iota p J s % m with hc
  have hT : ∑ k ∈ Finset.range m, (μ ^ c) ^ k * ∑ t, (f t : ℂ) * (μ ^ k) ^ iota p J t = 0 :=
    Finset.sum_eq_zero (fun k _ => by rw [hS k, mul_zero])
  have hinner : ∀ t, ∑ k ∈ Finset.range m, (μ ^ (iota p J t + c)) ^ k =
      if (∀ j ∈ J, t j = s j) then (m : ℂ) else 0 := by
    intro t
    have hdvd_iff : (m ∣ iota p J t + c) ↔ (∀ j ∈ J, t j = s j) := by
      have hr : iota p J s % m < m := Nat.mod_lt _ hmpos
      have hd := Nat.mod_add_div (iota p J s) m
      constructor
      · intro hdv
        apply eq_of_iota_dvd p hinj J
        have h1 : (m : ℤ) ∣ ((iota p J t + c : ℕ) : ℤ) := Int.natCast_dvd_natCast.2 hdv
        have h2 : ((iota p J t + c : ℕ) : ℤ) = ((iota p J t : ℤ) - iota p J s) +
            (((m * (iota p J s / m) : ℕ) : ℤ) + m) := by
          rw [hc]
          generalize iota p J s % m = r at hr hd
          generalize m * (iota p J s / m) = P at hd
          omega
        rw [h2] at h1
        have h3 : (m : ℤ) ∣ (((m * (iota p J s / m) : ℕ) : ℤ) + m) :=
          ⟨(iota p J s / m : ℕ) + 1, by push_cast; ring⟩
        exact (Int.dvd_add_left h3).1 h1
      · intro hag
        rw [iota_eq_of_agree p J hag, hc]
        refine ⟨iota p J s / m + 1, ?_⟩
        rw [mul_add, mul_one]
        generalize iota p J s % m = r at hr hd
        generalize m * (iota p J s / m) = P at hd ⊢
        omega
    by_cases hag : ∀ j ∈ J, t j = s j
    · rw [ite_cond_eq_true _ _ (eq_true hag)]
      have : μ ^ (iota p J t + c) = 1 := by
        obtain ⟨q, hq⟩ := hdvd_iff.2 hag
        rw [hq, pow_mul, hμ.pow_eq_one, one_pow]
      simp [this]
    · rw [ite_cond_eq_false _ _ (eq_false hag)]
      have hne : μ ^ (iota p J t + c) ≠ 1 := by
        intro h1
        exact hag (hdvd_iff.1 ((hμ.pow_eq_one_iff_dvd _).1 h1))
      rw [geom_sum_eq hne, ← pow_mul, mul_comm, pow_mul, hμ.pow_eq_one, one_pow, sub_self,
        zero_div]
  have hT' : ∑ k ∈ Finset.range m, (μ ^ c) ^ k * ∑ t, (f t : ℂ) * (μ ^ k) ^ iota p J t =
      ∑ t, (f t : ℂ) * (if (∀ j ∈ J, t j = s j) then (m : ℂ) else 0) := by
    simp_rw [Finset.mul_sum, ← hinner, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun t _ => Finset.sum_congr rfl (fun k _ => ?_))
    rw [← pow_mul, ← pow_mul, ← pow_mul]
    ring
  rw [hT'] at hT
  have hT2 : ∑ t, (f t : ℂ) * (if (∀ j ∈ J, t j = s j) then (m : ℂ) else 0) =
      ((Finset.univ.filter (fun t : (j : ι) → ZMod (p j) => ∀ j ∈ J, t j = s j)).card : ℂ) * m *
        (f s : ℂ) := by
    simp_rw [mul_ite, mul_zero]
    rw [← Finset.sum_filter]
    have : ∀ t ∈ Finset.univ.filter (fun t : (j : ι) → ZMod (p j) => ∀ j ∈ J, t j = s j),
        (f t : ℂ) * m = (f s : ℂ) * m :=
      fun t ht => by rw [eq_of_agree p J f hconst t s (Finset.mem_filter.1 ht).2]
    rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul]; ring
  rw [hT2] at hT
  have hcard : ((Finset.univ.filter (fun t : (j : ι) → ZMod (p j) => ∀ j ∈ J, t j = s j)).card : ℂ) ≠ 0 := by
    rw [Nat.cast_ne_zero, ← Nat.pos_iff_ne_zero, Finset.card_pos]
    exact ⟨s, Finset.mem_filter.2 ⟨Finset.mem_univ _, fun _ _ => rfl⟩⟩
  have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hmpos.ne'
  have := (mul_eq_zero.1 hT).resolve_left (mul_ne_zero hcard hm0)
  rw [Pi.zero_apply]; exact_mod_cast this

theorem cyc_inst (m : ℕ) [NeZero m] : IsCyclotomicExtension {m} ℚ (CyclotomicField m ℚ) := by
  have : NeZero ((m : ℕ) : ℚ) := ⟨by exact_mod_cast NeZero.ne m⟩
  have inst := CyclotomicField.isCyclotomicExtension (n := m) (K := ℚ)
  convert inst using 1
  exact Subsingleton.elim _ _

/-- the bad-vector bound -/
theorem nt_bound (hinj : Function.Injective p) (J : Finset ι) (ℓ : ℕ) [hℓ : Fact ℓ.Prime]
    (ω : ZMod ℓ) (hω : IsPrimitiveRoot ω (mJ p J)) (f : ((j : ι) → ZMod (p j)) → ℤ)
    (hsum : ∀ t, ∀ j ∈ J, ∑ s, f (Function.update t j s) = 0)
    (hconst : ∀ t, ∀ j ∉ J, ∀ s, f (Function.update t j s) = f t)
    (hf : f ≠ 0) (hred : ∑ t, (f t : ZMod ℓ) * ω ^ iota p J t = 0) :
    (ℓ : ℝ) ≤ (∑ t, |(f t : ℝ)|) ^ (mJ p J).totient := by
  set m := mJ p J with hm
  have hmpos : 0 < m := mJ_pos p J
  haveI : NeZero m := ⟨hmpos.ne'⟩
  have := cyc_inst m
  have hζ : IsPrimitiveRoot (IsCyclotomicExtension.zeta m ℚ (CyclotomicField m ℚ)) m :=
    IsCyclotomicExtension.zeta_spec m ℚ (CyclotomicField m ℚ)
  set ζ := IsCyclotomicExtension.zeta m ℚ (CyclotomicField m ℚ) with hζdef
  let x : 𝓞 (CyclotomicField m ℚ) := ∑ t, (f t : 𝓞 (CyclotomicField m ℚ)) * hζ.toInteger ^ iota p J t
  have hxK : (x : CyclotomicField m ℚ) = ∑ t, (f t : CyclotomicField m ℚ) * ζ ^ iota p J t := by
    simp [x]; rfl
  have hx0 : x ≠ 0 := by
    intro hx
    apply hf
    refine eq_zero_of_sum_eq_zero p hinj J f hsum hconst hζ ?_
    rw [← hxK, hx]; rfl
  have hmin : minpoly ℤ hζ.toInteger = cyclotomic m ℤ := by
    rw [cyclotomic_eq_minpoly hζ hmpos]
    exact (minpoly.algebraMap_eq (IsFractionRing.injective (𝓞 (CyclotomicField m ℚ)) (CyclotomicField m ℚ)) hζ.toInteger).symm
  let pb := hζ.integralPowerBasis
  have hgen : pb.gen = hζ.toInteger := hζ.integralPowerBasis_gen
  have hroot : aeval ω (minpoly ℤ pb.gen) = 0 := by
    rw [hgen, hmin, aeval_def, eval₂_eq_eval_map, map_cyclotomic]
    exact (hω.isRoot_cyclotomic hmpos).eq_zero
  let ψ := pb.lift ω hroot
  have hψζ : ψ hζ.toInteger = ω := by rw [← hgen]; exact pb.lift_gen ω hroot
  have hψx : ψ x = 0 := by
    simp only [x, map_sum, map_mul, map_pow, hψζ, map_intCast]
    exact hred
  have hsurj : Function.Surjective (ψ : 𝓞 (CyclotomicField m ℚ) →+* ZMod ℓ) := ZMod.ringHom_surjective _
  have habs : Ideal.absNorm (RingHom.ker (ψ : 𝓞 (CyclotomicField m ℚ) →+* ZMod ℓ)) = ℓ := by
    rw [Ideal.absNorm_apply, Submodule.cardQuot_apply,
      Nat.card_congr (RingHom.quotientKerEquivOfSurjective hsurj).toEquiv, Nat.card_zmod]
  have hdvd : (ℓ : ℤ) ∣ Algebra.norm ℤ x := by
    rw [← habs]; exact Ideal.absNorm_dvd_norm_of_mem (RingHom.mem_ker.2 hψx)
  have hn0 : Algebra.norm ℤ x ≠ 0 := by
    rw [Ne, Algebra.norm_eq_zero_iff]; exact hx0
  have hle : (ℓ : ℝ) ≤ |(Algebra.norm ℤ x : ℝ)| := by
    have := Int.le_of_dvd (abs_pos.2 hn0) ((dvd_abs _ _).2 hdvd)
    have h2 : ((ℓ : ℤ) : ℝ) ≤ ((|Algebra.norm ℤ x| : ℤ) : ℝ) := Int.cast_le.2 this
    simpa using h2
  have hprod := Algebra.norm_eq_prod_embeddings ℚ ℂ (x : CyclotomicField m ℚ)
  have hnormC : ((Algebra.norm ℤ x : ℤ) : ℂ) = ∏ σ : CyclotomicField m ℚ →ₐ[ℚ] ℂ, σ (x : CyclotomicField m ℚ) := by
    rw [← hprod, ← Algebra.coe_norm_int]; simp
  have hσ : ∀ σ : CyclotomicField m ℚ →ₐ[ℚ] ℂ, ‖σ (x : CyclotomicField m ℚ)‖ ≤ ∑ t, |(f t : ℝ)| := by
    intro σ
    have hσζ : ‖σ ζ‖ = 1 := by
      apply Complex.norm_eq_one_of_pow_eq_one (n := m) _ hmpos.ne'
      rw [← map_pow, hζ.pow_eq_one, map_one]
    rw [hxK, map_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun t _ => ?_))
    rw [map_mul, map_pow, norm_mul, norm_pow, hσζ, one_pow, mul_one, map_intCast]
    simp [Complex.norm_intCast]
  have hcardσ : Fintype.card (CyclotomicField m ℚ →ₐ[ℚ] ℂ) = m.totient := by
    rw [AlgHom.card, IsCyclotomicExtension.finrank (CyclotomicField m ℚ) (cyclotomic.irreducible_rat hmpos)]
  calc (ℓ : ℝ) ≤ |(Algebra.norm ℤ x : ℝ)| := hle
    _ = ‖((Algebra.norm ℤ x : ℤ) : ℂ)‖ := by rw [Complex.norm_intCast]
    _ = ∏ σ : CyclotomicField m ℚ →ₐ[ℚ] ℂ, ‖σ (x : CyclotomicField m ℚ)‖ := by rw [hnormC, norm_prod]
    _ ≤ ∏ _σ : CyclotomicField m ℚ →ₐ[ℚ] ℂ, ∑ t, |(f t : ℝ)| :=
        Finset.prod_le_prod₀ (fun σ _ => norm_nonneg _) (fun σ _ => hσ σ)
    _ = (∑ t, |(f t : ℝ)|) ^ m.totient := by rw [Finset.prod_const, Finset.card_univ, hcardσ]

end AvgNT
end SpherePack
