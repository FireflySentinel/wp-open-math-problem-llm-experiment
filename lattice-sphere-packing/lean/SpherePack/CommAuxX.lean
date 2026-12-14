import SpherePack.SetupX

/-!
# Auxiliary lemmas for `Comm.lean`

Deformations: a symmetric matrix `A` on `ℝ^{r₀}` (`r₀ = mult allTriv`) acts on `V` through the coordinates
`π v = (v ⟨allTriv, κ, 0⟩)_κ` of the all-trivial component and the embedding `ι` of `ℝ^{r₀}` into it
(`lift A = ι ∘ A ∘ π`); `π ∘ ι = id`, so `tr (lift A ∘ lift B) = tr (A B)`; `⟪ι u, w⟫ = |Pt| ⟪u, π w⟫`, so
`lift A` is symmetric; `G` acts trivially on the all-trivial component, so `lift A` commutes with `G`.
The family is `A_z = (E_{κκ'} + E_{κ'κ})/√2`, `z = {κ, κ'}`, `κ ≠ κ'`: `r₀(r₀-1)/2 ≥ r₀²/4` matrices.

Free orbits: see `fixed_full`.
-/

open Module Real
noncomputable section
namespace SpherePack
namespace X
namespace Config
variable (c : Config)

section Basic
variable {mult : c.Comp → ℕ}

lemma mem_V_iff' {F : c.E mult} : F ∈ c.V mult ↔ ∀ (i : c.Comp) (κ : Fin (mult i)) (t : c.Pt)
    (j : Fin c.n),
    (i j ≠ none → ∑ s : ZMod (c.p j), F ⟨i, κ, Function.update t j s⟩ = 0) ∧
    (i j = none → ∀ s : ZMod (c.p j), F ⟨i, κ, Function.update t j s⟩ = F ⟨i, κ, t⟩) := Iff.rfl

lemma mem_full_iff' {v : c.V mult} : v ∈ c.full mult ↔ ∀ i, c.cproj mult i (v : c.E mult) ≠ 0 :=
  Iff.rfl

lemma actE_apply' (a : c.Grp) (F : c.E mult) (x : c.X mult) :
    c.actE mult a F x = F ((c.perm mult a).symm x) := rfl

lemma perm_symm_apply' (a : c.Grp) (i : c.Comp) (κ : Fin (mult i)) (t : c.Pt) :
    (c.perm mult a).symm ⟨i, κ, t⟩ = ⟨i, κ, t - c.shift i a⟩ := rfl

lemma perm_fst' (a : c.Grp) (x : c.X mult) : (c.perm mult a x).1 = x.1 := rfl

lemma cproj_apply' (i : c.Comp) (F : c.E mult) (x : c.X mult) :
    c.cproj mult i F x = if x.1 = i then F x else 0 := rfl

lemma shift_allTriv (a : c.Grp) : c.shift c.allTriv a = 0 := by
  funext j
  rfl

lemma actV_coe (a : Multiplicative c.Grp) (v : c.V mult) (x : c.X mult) :
    (c.actV mult a v : c.E mult) x =
      (v : c.E mult) ((c.perm mult (Multiplicative.toAdd a)).symm x) := by
  rw [c.actV_apply]
  rfl

end Basic

/-! ### The all-trivial component -/

section Deform
variable (mult : c.Comp → ℕ)

/-- coordinates on the all-trivial component -/
def piT : c.V mult →ₗ[ℝ] (Fin (mult c.allTriv) → ℝ) where
  toFun v κ := (v : c.E mult) ⟨c.allTriv, κ, 0⟩
  map_add' v w := by funext κ; simp
  map_smul' a v := by funext κ; simp

lemma piT_apply (v : c.V mult) (κ : Fin (mult c.allTriv)) :
    c.piT mult v κ = (v : c.E mult) ⟨c.allTriv, κ, 0⟩ := rfl

/-- the embedding of `ℝ^{r₀}` as the functions on the all-trivial component constant in `t` -/
def iotaE : (Fin (mult c.allTriv) → ℝ) →ₗ[ℝ] c.E mult where
  toFun u := WithLp.toLp 2
    (fun x => if h : x.1 = c.allTriv then u (Fin.cast (congrArg mult h) x.2.1) else 0)
  map_add' u w := by
    refine PiLp.ext fun x => ?_
    simp only [PiLp.add_apply, Pi.add_apply]
    split_ifs <;> simp
  map_smul' a u := by
    refine PiLp.ext fun x => ?_
    simp only [PiLp.smul_apply, Pi.smul_apply, RingHom.id_apply, smul_eq_mul]
    split_ifs <;> simp

lemma iotaE_triv (u : Fin (mult c.allTriv) → ℝ) (κ : Fin (mult c.allTriv)) (t : c.Pt) :
    c.iotaE mult u ⟨c.allTriv, κ, t⟩ = u κ := by
  simp [iotaE]

lemma iotaE_ne (u : Fin (mult c.allTriv) → ℝ) {i : c.Comp} (hi : i ≠ c.allTriv) (κ : Fin (mult i))
    (t : c.Pt) : c.iotaE mult u ⟨i, κ, t⟩ = 0 := by
  simp [iotaE, hi]

lemma iotaE_mem (u : Fin (mult c.allTriv) → ℝ) : c.iotaE mult u ∈ c.V mult := by
  rw [mem_V_iff']
  intro i κ t j
  by_cases hi : i = c.allTriv
  · subst hi
    refine ⟨fun h => absurd rfl h, fun _ s => ?_⟩
    rw [iotaE_triv, iotaE_triv]
  · refine ⟨fun _ => ?_, fun _ s => ?_⟩
    · simp [iotaE_ne _ _ _ hi]
    · rw [iotaE_ne _ _ _ hi, iotaE_ne _ _ _ hi]

/-- `ι` -/
def iota : (Fin (mult c.allTriv) → ℝ) →ₗ[ℝ] c.V mult :=
  (c.iotaE mult).codRestrict (c.V mult) (c.iotaE_mem mult)

lemma iota_coe (u : Fin (mult c.allTriv) → ℝ) :
    ((c.iota mult u : c.V mult) : c.E mult) = c.iotaE mult u := rfl

@[simp] lemma piT_iota_apply (u : Fin (mult c.allTriv) → ℝ) : c.piT mult (c.iota mult u) = u := by
  funext κ
  rw [piT_apply, iota_coe, iotaE_triv]

lemma piT_iota : c.piT mult ∘ₗ c.iota mult = LinearMap.id := by
  refine LinearMap.ext fun u => ?_
  simp

/-- vectors of `V` are constant in `t` on the all-trivial component -/
lemma mem_V_triv (v : c.V mult) (κ : Fin (mult c.allTriv)) (t : c.Pt) :
    (v : c.E mult) ⟨c.allTriv, κ, t⟩ = (v : c.E mult) ⟨c.allTriv, κ, 0⟩ := by
  have hv := c.mem_V_iff'.1 v.2
  have key : ∀ (S : Finset (Fin c.n)) (t : c.Pt), (∀ j ∉ S, t j = 0) →
      (v : c.E mult) ⟨c.allTriv, κ, t⟩ = (v : c.E mult) ⟨c.allTriv, κ, 0⟩ := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro t ht
      have : t = 0 := funext fun j => ht j (Finset.notMem_empty j)
      rw [this]
    | insert j S hj ih =>
      intro t ht
      have h1 := (hv c.allTriv κ t j).2 rfl 0
      rw [← h1]
      apply ih
      intro j' hj'
      by_cases hjj : j' = j
      · subst hjj
        simp
      · rw [Function.update_of_ne hjj]
        exact ht j' (by simp [hjj, hj'])
  exact key Finset.univ t (by simp)

lemma inner_iota (u : Fin (mult c.allTriv) → ℝ) (w : c.V mult) :
    inner ℝ (c.iota mult u) w = (Fintype.card c.Pt : ℝ) * ∑ κ, u κ * c.piT mult w κ := by
  rw [Submodule.coe_inner, PiLp.inner_apply, Fintype.sum_sigma, Finset.sum_eq_single c.allTriv]
  · rw [Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun κ _ => ?_
    have : ∀ t : c.Pt, inner ℝ ((c.iota mult u : c.E mult) ⟨c.allTriv, κ, t⟩)
        ((w : c.E mult) ⟨c.allTriv, κ, t⟩) = u κ * c.piT mult w κ := by
      intro t
      rw [iota_coe, iotaE_triv, c.mem_V_triv mult w κ t, piT_apply]
      simp [mul_comm]
    simp only [this, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  · intro i _ hi
    refine Finset.sum_eq_zero fun y _ => ?_
    rw [iota_coe, iotaE_ne _ _ _ hi]
    simp
  · simp

lemma piT_act (a : Multiplicative c.Grp) (v : c.V mult) :
    c.piT mult (c.actV mult a v) = c.piT mult v := by
  funext κ
  rw [piT_apply, piT_apply, actV_coe, perm_symm_apply', shift_allTriv, sub_zero]

lemma act_iota (a : Multiplicative c.Grp) (u : Fin (mult c.allTriv) → ℝ) :
    c.actV mult a (c.iota mult u) = c.iota mult u := by
  apply Subtype.ext
  refine PiLp.ext fun x => ?_
  change (c.actV mult a (c.iota mult u) : c.E mult) x = (c.iota mult u : c.E mult) x
  rw [actV_coe]
  obtain ⟨i, κ, t⟩ := x
  rw [perm_symm_apply']
  by_cases hi : i = c.allTriv
  · subst hi
    rw [iota_coe, iotaE_triv, iotaE_triv]
  · rw [iota_coe, iotaE_ne _ _ _ hi, iotaE_ne _ _ _ hi]

/-- `lift P = ι ∘ P ∘ π` -/
def lift (P : (Fin (mult c.allTriv) → ℝ) →ₗ[ℝ] (Fin (mult c.allTriv) → ℝ)) :
    c.V mult →ₗ[ℝ] c.V mult :=
  c.iota mult ∘ₗ P ∘ₗ c.piT mult

lemma lift_apply (P : (Fin (mult c.allTriv) → ℝ) →ₗ[ℝ] (Fin (mult c.allTriv) → ℝ)) (v : c.V mult) :
    c.lift mult P v = c.iota mult (P (c.piT mult v)) := rfl

lemma lift_comp (P Q : (Fin (mult c.allTriv) → ℝ) →ₗ[ℝ] (Fin (mult c.allTriv) → ℝ)) :
    c.lift mult P ∘ₗ c.lift mult Q = c.lift mult (P ∘ₗ Q) := by
  refine LinearMap.ext fun v => ?_
  simp [lift_apply]

lemma trace_lift (P : (Fin (mult c.allTriv) → ℝ) →ₗ[ℝ] (Fin (mult c.allTriv) → ℝ)) :
    LinearMap.trace ℝ (c.V mult) (c.lift mult P) = LinearMap.trace ℝ _ P := by
  rw [lift, LinearMap.trace_comp_comm', LinearMap.comp_assoc, piT_iota, LinearMap.comp_id]

lemma lift_act (P : (Fin (mult c.allTriv) → ℝ) →ₗ[ℝ] (Fin (mult c.allTriv) → ℝ))
    (a : Multiplicative c.Grp) (v : c.V mult) :
    c.lift mult P (c.actV mult a v) = c.actV mult a (c.lift mult P v) := by
  rw [lift_apply, lift_apply, piT_act, act_iota]

lemma lift_symm (P : (Fin (mult c.allTriv) → ℝ) →ₗ[ℝ] (Fin (mult c.allTriv) → ℝ))
    (hP : ∀ u w, ∑ κ, P u κ * w κ = ∑ κ, u κ * P w κ) : (c.lift mult P).IsSymmetric := by
  intro x y
  rw [lift_apply, lift_apply, inner_iota, real_inner_comm, inner_iota, hP]
  congr 1
  refine Finset.sum_congr rfl fun κ _ => ?_
  ring

end Deform

/-! ### The matrices `A_z` -/

section Mat
variable {r : ℕ}

/-- `A_z = (E_{κκ'} + E_{κ'κ})/√2` for `z = s(κ, κ')` -/
def Amat (z : Sym2 (Fin r)) : Matrix (Fin r) (Fin r) ℝ :=
  Matrix.of fun κ κ' => if s(κ, κ') = z then (√2)⁻¹ else 0

lemma Amat_symm (z : Sym2 (Fin r)) (κ κ' : Fin r) : Amat z κ κ' = Amat z κ' κ := by
  simp only [Amat, Matrix.of_apply, Sym2.eq_swap]

lemma Amat_dot (z : Sym2 (Fin r)) (u w : Fin r → ℝ) :
    ∑ κ, Matrix.toLin' (Amat z) u κ * w κ = ∑ κ, u κ * Matrix.toLin' (Amat z) w κ := by
  simp only [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun κ _ => Finset.sum_congr rfl fun κ' _ => ?_
  rw [Amat_symm z κ' κ]
  ring

lemma trace_toLin' (A : Matrix (Fin r) (Fin r) ℝ) :
    LinearMap.trace ℝ (Fin r → ℝ) (Matrix.toLin' A) = A.trace := by
  rw [LinearMap.trace_eq_matrix_trace ℝ (Pi.basisFun ℝ (Fin r)), LinearMap.toMatrix_eq_toMatrix',
    LinearMap.toMatrix'_toLin']

lemma trace_Amat (z : Sym2 (Fin r)) (hz : ¬ z.IsDiag) : (Amat z).trace = 0 := by
  simp only [Matrix.trace, Matrix.diag, Amat, Matrix.of_apply]
  refine Finset.sum_eq_zero fun κ _ => ?_
  refine ite_eq_right ?_
  rintro rfl
  exact hz (Sym2.mk_isDiag_iff.2 rfl)

lemma trace_Amat_mul (z w : Sym2 (Fin r)) (hz : ¬ z.IsDiag) :
    (Amat z * Amat w).trace = if z = w then 1 else 0 := by
  have hterm : ∀ κ κ', Amat z κ κ' * Amat w κ' κ =
      if s(κ, κ') = z ∧ z = w then 1 / 2 else 0 := by
    intro κ κ'
    rw [Amat_symm w κ' κ]
    simp only [Amat, Matrix.of_apply]
    by_cases h1 : s(κ, κ') = z
    · by_cases h2 : z = w
      · subst h2
        have h3 : s(κ, κ') = z ∧ z = z := ⟨h1, rfl⟩
        rw [ite_eq_left h1, ite_eq_left h3, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
        norm_num
      · have h3 : ¬ s(κ, κ') = w := by rw [h1]; exact h2
        have h4 : ¬ (s(κ, κ') = z ∧ z = w) := fun h => h2 h.2
        rw [ite_eq_right h3, ite_eq_right h4, mul_zero]
    · have h4 : ¬ (s(κ, κ') = z ∧ z = w) := fun h => h1 h.1
      rw [ite_eq_right h1, ite_eq_right h4, zero_mul]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, hterm]
  by_cases hzw : z = w
  · subst hzw
    simp only [and_true]
    induction z using Sym2.ind with
    | h a b =>
      have hab : a ≠ b := fun h => hz (Sym2.mk_isDiag_iff.2 h)
      have hinner : ∀ κ, ∑ κ', (if s(κ, κ') = s(a, b) then (1 / 2 : ℝ) else 0) =
          (if κ = a then 1 / 2 else 0) + (if κ = b then 1 / 2 else 0) := by
        intro κ
        simp only [Sym2.eq_iff]
        by_cases ha : κ = a
        · subst ha
          simp [hab]
        · by_cases hb : κ = b
          · subst hb
            simp [ha]
          · simp [ha, hb]
      simp only [hinner, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      norm_num
  · simp [hzw]

end Mat

/-! ### Free orbits -/

section Orbits
variable {mult : c.Comp → ℕ}

lemma two_ne_zero_zmod (j : Fin c.n) : (2 : ZMod (c.p j)) ≠ 0 := by
  intro h
  have h' : ((2 : ℕ) : ZMod (c.p j)) = 0 := by exact_mod_cast h
  rw [ZMod.natCast_eq_zero_iff] at h'
  exact c.odd j ((Nat.prime_dvd_prime_iff_eq (c.prime j) Nat.prime_two).1 h')

lemma grp_two_torsion (a : c.Grp) (h : a + a = 0) : a = 0 := by
  funext j i
  have hji : a j i + a j i = 0 := congrFun (congrFun h j) i
  rw [← two_mul] at hji
  exact (mul_eq_zero.1 hji).resolve_left (c.two_ne_zero_zmod j)

lemma periodic_sum_zero {q : ℕ} [Fact q.Prime] (g : ZMod q → ℝ) (c0 : ZMod q) (hc0 : c0 ≠ 0)
    (hg : ∀ s, g (s - c0) = g s) (hsum : ∑ s, g s = 0) (s : ZMod q) : g s = 0 := by
  have hg' : ∀ s, g (s + c0) = g s := fun s => by
    have := hg (s + c0)
    rw [add_sub_cancel_right] at this
    exact this.symm
  have hgn : ∀ (n : ℕ) s, g (s + n * c0) = g s := by
    intro n
    induction n with
    | zero => intro s; simp
    | succ n ih => intro s; rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc, hg', ih]
  have hconst : ∀ s, g s = g 0 := by
    intro s
    have := hgn (s * c0⁻¹).val 0
    rwa [ZMod.natCast_zmod_val, mul_assoc, inv_mul_cancel₀ hc0, mul_one, zero_add] at this
  have hs : ∑ s, g s = q * g 0 := by
    rw [Finset.sum_congr rfl (fun s _ => hconst s), Finset.sum_const, Finset.card_univ, ZMod.card,
      nsmul_eq_mul]
  have hq : (q : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : q.Prime).ne_zero
  rw [hconst s]
  rw [hs] at hsum
  exact (mul_eq_zero.1 hsum).resolve_left hq

/-- A full-support vector is fixed by no non-trivial translation: on the component with the single
non-trivial prime `j` and the line `ℓ = e_{i₀}` (`a j i₀ ≠ 0`), `v` would be periodic in the sum-zero
variable `t_j` with a non-zero period. -/
lemma fixed_full (v : c.V mult) (hv : v ∈ c.full mult) (a : c.Grp)
    (h : ∀ x, (v : c.E mult) ((c.perm mult a).symm x) = (v : c.E mult) x) : a = 0 := by
  by_contra ha
  obtain ⟨j, i0, hji⟩ : ∃ j i0, a j i0 ≠ 0 := by
    by_contra hcon
    simp only [not_exists, not_not] at hcon
    exact ha (funext fun j => funext fun i0 => hcon j i0)
  let ℓ : Line (c.p j) (c.k j) :=
    ⟨Pi.single i0 1, i0, by simp, fun i' hi' => by simp [hi'.ne]⟩
  have hl : lin ℓ (a j) = a j i0 := by
    simp [lin, ℓ, Pi.single_apply]
  obtain ⟨i, hi⟩ : ∃ i : c.Comp, i = Function.update c.allTriv j (some ℓ) := ⟨_, rfl⟩
  have hij : i j = some ℓ := by rw [hi, Function.update_self]
  have hshift : ∀ (t : c.Pt) (s : ZMod (c.p j)),
      Function.update t j s - c.shift i a = Function.update t j (s - lin ℓ (a j)) := by
    intro t s
    funext j'
    by_cases hjj : j' = j
    · subst hjj
      simp [shift, hij]
    · have hn : i j' = none := by rw [hi, Function.update_of_ne hjj]; rfl
      simp [shift, hn, Function.update_of_ne hjj]
  have hfull := (c.mem_full_iff'.1 hv) i
  obtain ⟨x, hx⟩ : ∃ x, c.cproj mult i (v : c.E mult) x ≠ 0 := by
    by_contra hcon
    simp only [not_exists, not_not] at hcon
    exact hfull (PiLp.ext fun x => by simp [hcon x])
  rw [cproj_apply'] at hx
  obtain ⟨i', κ, t⟩ := x
  by_cases hcomp : i' = i
  · subst hcomp
    have hx' : (v : c.E mult) ⟨i', κ, t⟩ ≠ 0 := by simpa using hx
    have hsum := ((c.mem_V_iff'.1 v.2) i' κ t j).1 (by rw [hij]; exact Option.some_ne_none ℓ)
    have key := periodic_sum_zero
      (fun s => (v : c.E mult) ⟨i', κ, Function.update t j s⟩) (lin ℓ (a j)) (by rw [hl]; exact hji)
      (fun s => by
        have := h ⟨i', κ, Function.update t j s⟩
        rw [perm_symm_apply', hshift] at this
        exact this)
      hsum (t j)
    simp only [Function.update_eq_self] at key
    exact hx' key
  · exact hx (ite_eq_right hcomp)

end Orbits

end Config
end X
end SpherePack
