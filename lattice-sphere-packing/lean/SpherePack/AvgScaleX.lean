import SpherePack.AvgBasisX

/-!
# Component projections, componentwise scalings and the reductions modulo `ℓ`
-/

open Module Real Finset
noncomputable section
set_option linter.unusedSectionVars false
namespace SpherePack
namespace X
namespace AvgAux
variable (c : Config) (mult : c.Comp → ℕ)

/-! ### component projections on `V` -/

lemma cproj_mem_V (i : c.Comp) (F : c.E mult) (hF : F ∈ c.V mult) : c.cproj mult i F ∈ c.V mult := by
  rw [mem_V_iff] at hF ⊢
  intro i' κ t j
  obtain ⟨h1, h2⟩ := hF i' κ t j
  by_cases hi : i' = i
  · subst hi; simp only [cproj_apply, ite_true]; exact ⟨h1, h2⟩
  · simp [cproj_apply, hi]

/-- the projection onto `V_i` as an endomorphism of `V` -/
def Pc (i : c.Comp) : c.V mult →ₗ[ℝ] c.V mult :=
  (c.cproj mult i).restrict (fun F hF => cproj_mem_V c mult i F hF)

lemma Pc_coe (i : c.Comp) (x : c.V mult) : ((Pc c mult i x : c.V mult) : c.E mult) = c.cproj mult i x := rfl

lemma sum_Pc (x : c.V mult) : ∑ i, Pc c mult i x = x := by
  apply Subtype.ext
  ext y
  rw [Submodule.coe_sum, E_sum_apply]
  simp only [Pc_coe, cproj_apply]
  rw [Finset.sum_ite_eq]
  simp

lemma Pc_mem (i : c.Comp) (x : c.V mult) : Pc c mult i x ∈ c.compSub mult i := by
  intro i' hi'
  ext y
  simp only [Pc_coe, cproj_apply, PiLp.zero_apply]
  split_ifs with h1 h2
  · exact absurd (h1.symm.trans h2) hi'
  · rfl
  · rfl

lemma Pc_self (i : c.Comp) (y : c.V mult) (hy : y ∈ c.compSub mult i) : Pc c mult i y = y := by
  apply Subtype.ext
  ext x
  simp only [Pc_coe, cproj_apply]
  split_ifs with h
  · rfl
  · have := congrArg (fun F : c.E mult => F x) (hy x.1 h)
    simp only [cproj_apply, ite_true, PiLp.zero_apply] at this
    exact this.symm

lemma Pc_other (i i' : c.Comp) (h : i' ≠ i) (y : c.V mult) (hy : y ∈ c.compSub mult i) :
    Pc c mult i' y = 0 := by
  apply Subtype.ext
  rw [Pc_coe]
  exact hy i' h

lemma Pc_comm (T : c.V mult →ₗ[ℝ] c.V mult)
    (hT : ∀ i x, x ∈ c.compSub mult i → T x ∈ c.compSub mult i) (i : c.Comp) (x : c.V mult) :
    Pc c mult i (T x) = T (Pc c mult i x) := by
  conv_lhs => rw [← sum_Pc c mult x]
  rw [map_sum, map_sum, Finset.sum_eq_single i]
  · exact Pc_self c mult i _ (hT i _ (Pc_mem c mult i x))
  · intro i' _ hi'
    exact Pc_other c mult i' i (Ne.symm hi') _ (hT i' _ (Pc_mem c mult i' x))
  · simp

lemma Pc_comm_symm (T : c.V mult ≃ₗ[ℝ] c.V mult)
    (hT : ∀ i x, x ∈ c.compSub mult i → T x ∈ c.compSub mult i) (i : c.Comp) (x : c.V mult) :
    Pc c mult i (T.symm x) = T.symm (Pc c mult i x) := by
  apply T.injective
  have := Pc_comm c mult (T : c.V mult →ₗ[ℝ] c.V mult) hT i (T.symm x)
  simp only [LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply] at this
  rw [← this, LinearEquiv.apply_symm_apply]

lemma norm_cproj_le (i : c.Comp) (F : c.E mult) : ‖c.cproj mult i F‖ ≤ ‖F‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  apply Real.sqrt_le_sqrt
  apply Finset.sum_le_sum
  intro x _
  rw [cproj_apply]
  split_ifs
  · exact le_rfl
  · simp [sq_nonneg]

lemma abs_apply_le (F : c.E mult) (x : c.X mult) : |F x| ≤ ‖F‖ := by
  have := PiLp.norm_apply_le F x
  rwa [Real.norm_eq_abs] at this

lemma cproj_eq_zero_iff (i : c.Comp) (F : c.E mult) :
    c.cproj mult i F = 0 ↔ ∀ κ t, F ⟨i, κ, t⟩ = 0 := by
  constructor
  · intro h κ t
    have := congrArg (fun G : c.E mult => G ⟨i, κ, t⟩) h
    simpa [cproj_apply] using this
  · intro h
    ext ⟨i', κ, t⟩
    simp only [cproj_apply, PiLp.zero_apply]
    split_ifs with hi
    · subst hi; exact h κ t
    · rfl

/-! ### componentwise scalings -/

/-- scale the coordinates of component `i` by `lam i` -/
def scE (lam : c.Comp → ℝ) : c.E mult →ₗ[ℝ] c.E mult where
  toFun F := WithLp.toLp 2 (fun x => lam x.1 * F x)
  map_add' F G := by ext x; simp [mul_add]
  map_smul' a F := by ext x; simp; ring

lemma scE_apply (lam : c.Comp → ℝ) (F : c.E mult) (x : c.X mult) : scE c mult lam F x = lam x.1 * F x := rfl

lemma scE_mem_V (lam : c.Comp → ℝ) (F : c.E mult) (hF : F ∈ c.V mult) : scE c mult lam F ∈ c.V mult := by
  rw [mem_V_iff] at hF ⊢
  intro i κ t j
  obtain ⟨h1, h2⟩ := hF i κ t j
  simp only [scE_apply]
  refine ⟨fun hj => by rw [← Finset.mul_sum, h1 hj, mul_zero], fun hj s => by rw [h2 hj s]⟩

def scV (lam : c.Comp → ℝ) : c.V mult →ₗ[ℝ] c.V mult :=
  (scE c mult lam).restrict (fun F hF => scE_mem_V c mult lam F hF)

lemma scV_coe (lam : c.Comp → ℝ) (x : c.V mult) : ((scV c mult lam x : c.V mult) : c.E mult) = scE c mult lam x := rfl

lemma cproj_scE (lam : c.Comp → ℝ) (i : c.Comp) (F : c.E mult) :
    c.cproj mult i (scE c mult lam F) = lam i • c.cproj mult i F := by
  ext x
  simp only [cproj_apply, scE_apply, PiLp.smul_apply, smul_eq_mul]
  split_ifs with h
  · rw [h]
  · simp

lemma scE_scE (lam mu : c.Comp → ℝ) (F : c.E mult) :
    scE c mult lam (scE c mult mu F) = scE c mult (fun i => lam i * mu i) F := by
  ext x; simp only [scE_apply]; ring

lemma scE_one (F : c.E mult) : scE c mult (fun _ => 1) F = F := by
  ext x; simp [scE_apply]

/-- the scaling as an automorphism of `V` -/
def scVe (lam : c.Comp → ℝ) (hlam : ∀ i, lam i ≠ 0) : c.V mult ≃ₗ[ℝ] c.V mult :=
  LinearEquiv.ofLinear (scV c mult lam) (scV c mult (fun i => (lam i)⁻¹))
    (by
      refine LinearMap.ext (fun x => Subtype.ext ?_)
      change scE c mult lam (scE c mult (fun i => (lam i)⁻¹) (x : c.E mult)) = (x : c.E mult)
      rw [scE_scE, show (fun i => lam i * (lam i)⁻¹) = (fun _ => (1 : ℝ)) from
        funext (fun i => mul_inv_cancel₀ (hlam i)), scE_one])
    (by
      refine LinearMap.ext (fun x => Subtype.ext ?_)
      change scE c mult (fun i => (lam i)⁻¹) (scE c mult lam (x : c.E mult)) = (x : c.E mult)
      rw [scE_scE, show (fun i => (lam i)⁻¹ * lam i) = (fun _ => (1 : ℝ)) from
        funext (fun i => inv_mul_cancel₀ (hlam i)), scE_one])

lemma scVe_coe (lam : c.Comp → ℝ) (hlam : ∀ i, lam i ≠ 0) (x : c.V mult) :
    ((scVe c mult lam hlam x : c.V mult) : c.E mult) = scE c mult lam x := rfl

lemma scV_mem_VS (lam : c.Comp → ℝ) (S : Finset c.Comp) (x : c.V mult) (hx : x ∈ c.VS mult S) :
    scV c mult lam x ∈ c.VS mult S := by
  intro i hi
  rw [scV_coe, cproj_scE, hx i hi, smul_zero]

/-- the scaling restricted to `V_S` -/
def scS (S : Finset c.Comp) (lam : c.Comp → ℝ) (hlam : ∀ i, lam i ≠ 0) :
    c.VS mult S ≃ₗ[ℝ] c.VS mult S :=
  LinearEquiv.ofLinear ((scV c mult lam).restrict (fun x hx => scV_mem_VS c mult lam S x hx))
    ((scV c mult (fun i => (lam i)⁻¹)).restrict (fun x hx => scV_mem_VS c mult _ S x hx))
    (by
      refine LinearMap.ext (fun x => Subtype.ext (Subtype.ext ?_))
      change scE c mult lam (scE c mult (fun i => (lam i)⁻¹) ((x : c.V mult) : c.E mult)) =
        ((x : c.V mult) : c.E mult)
      rw [scE_scE, show (fun i => lam i * (lam i)⁻¹) = (fun _ => (1 : ℝ)) from
        funext (fun i => mul_inv_cancel₀ (hlam i)), scE_one])
    (by
      refine LinearMap.ext (fun x => Subtype.ext (Subtype.ext ?_))
      change scE c mult (fun i => (lam i)⁻¹) (scE c mult lam ((x : c.V mult) : c.E mult)) =
        ((x : c.V mult) : c.E mult)
      rw [scE_scE, show (fun i => (lam i)⁻¹ * lam i) = (fun _ => (1 : ℝ)) from
        funext (fun i => inv_mul_cancel₀ (hlam i)), scE_one])

lemma scS_coe (S : Finset c.Comp) (lam : c.Comp → ℝ) (hlam : ∀ i, lam i ≠ 0) (w : c.VS mult S) :
    (((scS c mult S lam hlam w : c.VS mult S) : c.V mult) : c.E mult) = scE c mult lam w := rfl

lemma scE_bvE (lam : c.Comp → ℝ) (q : Cpy c mult) (s : c.Pt) :
    scE c mult lam (bvE c mult q s) = lam q.1 • bvE c mult q s := by
  ext x
  simp only [scE_apply, bvE_apply, PiLp.smul_apply, smul_eq_mul]
  split_ifs with h
  · rw [← h]
  · simp

lemma det_eigen {W : Type*} [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W] {ι : Type*}
    [Fintype ι] [DecidableEq ι] (b : Basis ι ℝ W) (f : W →ₗ[ℝ] W) (μ : ι → ℝ)
    (h : ∀ i, f (b i) = μ i • b i) : LinearMap.det f = ∏ i, μ i := by
  rw [← LinearMap.det_toMatrix b]
  have : LinearMap.toMatrix b b f = Matrix.diagonal μ := by
    ext i j
    rw [LinearMap.toMatrix_apply, h, map_smul, b.repr_self, Matrix.diagonal_apply]
    simp only [Finsupp.smul_single, smul_eq_mul, mul_one, Finsupp.single_apply]
    split_ifs with h1 h2 h2
    · subst h1; rfl
    · exact absurd h1.symm h2
    · exact absurd h2.symm h1
    · rfl
  rw [this, Matrix.det_diagonal]

lemma det_scS (S : Finset c.Comp) (lam : c.Comp → ℝ) (hlam : ∀ i, lam i ≠ 0) :
    LinearMap.det (scS c mult S lam hlam : c.VS mult S →ₗ[ℝ] c.VS mult S) =
      ∏ i ∈ S, lam i ^ (c.adim i * mult i) := by
  rw [det_eigen (bS c mult S) _ (fun qs => lam qs.1.1.1) (fun qs => ?_), prod_Ix c mult S lam]
  rw [bS_apply]
  apply Subtype.ext; apply Subtype.ext
  simp only [LinearEquiv.coe_coe]
  rw [scS_coe, bfam_coe]
  exact scE_bvE c mult lam _ _

lemma VS_univ : c.VS mult Finset.univ = ⊤ := by
  ext x; simp only [Submodule.mem_top, iff_true]; intro i hi; exact absurd (Finset.mem_univ i) hi

/-- the rational basis of `V` -/
def bV : Basis (Ix c mult Finset.univ) ℝ (c.V mult) :=
  (bS c mult Finset.univ).map (LinearEquiv.ofTop _ (VS_univ c mult))

lemma bV_coe (qs : Ix c mult Finset.univ) : ((bV c mult qs : c.V mult) : c.E mult) = bvE c mult qs.1.1 qs.1.2 := by
  simp [bV, LinearEquiv.ofTop_apply, bS_apply, bfam_coe]

lemma det_scVe (lam : c.Comp → ℝ) (hlam : ∀ i, lam i ≠ 0) :
    LinearMap.det (scVe c mult lam hlam : c.V mult →ₗ[ℝ] c.V mult) =
      ∏ i, lam i ^ (c.adim i * mult i) := by
  rw [det_eigen (bV c mult) _ (fun qs => lam qs.1.1.1) (fun qs => ?_), prod_Ix c mult Finset.univ lam]
  apply Subtype.ext
  simp only [LinearEquiv.coe_coe, Submodule.coe_smul]
  rw [scVe_coe, bV_coe]
  exact scE_bvE c mult lam _ _

lemma norm_scE_le (lam : c.Comp → ℝ) (Λ : ℝ) (hΛ : 0 ≤ Λ) (h : ∀ i, |lam i| ≤ Λ) (F : c.E mult) :
    ‖scE c mult lam F‖ ≤ Λ * ‖F‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, ← Real.sqrt_sq hΛ, ← Real.sqrt_mul (sq_nonneg _)]
  apply Real.sqrt_le_sqrt
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro x _
  rw [scE_apply, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, mul_pow]
  gcongr
  exact h x.1

/-! ### the action -/

lemma actE_apply (a : c.Grp) (F : c.E mult) (y : c.X mult) :
    c.actE mult a F y = F ⟨y.1, y.2.1, y.2.2 - c.shift y.1 a⟩ := rfl

lemma actE_scE (a : c.Grp) (lam : c.Comp → ℝ) (F : c.E mult) :
    c.actE mult a (scE c mult lam F) = scE c mult lam (c.actE mult a F) := by
  ext y; rfl

lemma actV_scVe (a : Multiplicative c.Grp) (lam : c.Comp → ℝ) (hlam : ∀ i, lam i ≠ 0) (x : c.V mult) :
    c.actV mult a (scVe c mult lam hlam x) = scVe c mult lam hlam (c.actV mult a x) := by
  apply Subtype.ext
  rw [Config.actV_apply, scVe_coe, scVe_coe, Config.actV_apply, actE_scE]

/-! ### reduction modulo `ℓ` -/

/-- `red F (i, κ) = ∑_t [N F(i,κ,t)] ω_i^{ι_i(t)}` -/
def red (ℓ N : ℕ) (ω : c.Comp → ZMod ℓ) (F : c.E mult) (q : Cpy c mult) : ZMod ℓ :=
  ∑ t : c.Pt, ((round ((N : ℝ) * F ⟨q.1, q.2, t⟩) : ℤ) : ZMod ℓ) * ω q.1 ^ AvgNT.iota c.p (ntr c q.1) t

/-- `N F` has integer coordinates -/
def IntOn (N : ℕ) (F : c.E mult) : Prop := ∀ x, ∃ m : ℤ, (N : ℝ) * F x = m

lemma red_add (ℓ N : ℕ) (ω : c.Comp → ZMod ℓ) (F G : c.E mult) (hF : IntOn c mult N F)
    (hG : IntOn c mult N G) (q : Cpy c mult) :
    red c mult ℓ N ω (F + G) q = red c mult ℓ N ω F q + red c mult ℓ N ω G q := by
  unfold red
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun t _ => ?_)
  obtain ⟨m1, h1⟩ := hF ⟨q.1, q.2, t⟩
  obtain ⟨m2, h2⟩ := hG ⟨q.1, q.2, t⟩
  rw [PiLp.add_apply, mul_add, h1, h2, ← Int.cast_add, round_intCast, round_intCast, round_intCast]
  push_cast; ring

lemma red_zero (ℓ N : ℕ) (ω : c.Comp → ZMod ℓ) (q : Cpy c mult) : red c mult ℓ N ω 0 q = 0 := by
  simp [red]

lemma red_of_cproj (ℓ N : ℕ) (ω : c.Comp → ZMod ℓ) (F : c.E mult) (q : Cpy c mult)
    (h : c.cproj mult q.1 F = 0) : red c mult ℓ N ω F q = 0 := by
  unfold red
  refine Finset.sum_eq_zero (fun t _ => ?_)
  rw [(cproj_eq_zero_iff c mult q.1 F).1 h q.2 t]
  simp

lemma red_actE (ℓ N : ℕ) (ω : c.Comp → ZMod ℓ)
    (hω : ∀ i, ω i ^ AvgNT.mJ c.p (ntr c i) = 1) (a : c.Grp) (F : c.E mult) (q : Cpy c mult) :
    red c mult ℓ N ω (c.actE mult a F) q =
      ω q.1 ^ AvgNT.iota c.p (ntr c q.1) (c.shift q.1 a) * red c mult ℓ N ω F q := by
  unfold red
  rw [Finset.mul_sum, ← Equiv.sum_comp (Equiv.addRight (c.shift q.1 a))]
  refine Finset.sum_congr rfl (fun t _ => ?_)
  simp only [Equiv.coe_addRight, actE_apply, add_sub_cancel_right]
  rw [AvgNT.pow_iota_add c.p (ntr c q.1) (hω q.1)]
  ring

/-- a non-zero block with vanishing reduction is long -/
lemma red_ne_zero (ℓ N : ℕ) [Fact ℓ.Prime] (ω : c.Comp → ZMod ℓ) (i : c.Comp)
    (hω : IsPrimitiveRoot (ω i) (AvgNT.mJ c.p (ntr c i))) (F : c.E mult) (hF : F ∈ c.V mult)
    (hInt : IntOn c mult N F) (hNpos : 0 < N) (hc : c.cproj mult i F ≠ 0)
    (hbig : ((N : ℝ) * Fintype.card c.Pt * ‖c.cproj mult i F‖) ^ c.adim i < ℓ) :
    ∃ κ : Fin (mult i), red c mult ℓ N ω F ⟨i, κ⟩ ≠ 0 := by
  by_contra hall
  push Not at hall
  obtain ⟨κ, t0, ht0⟩ : ∃ κ t, F ⟨i, κ, t⟩ ≠ 0 := by
    by_contra h; push Not at h; exact hc ((cproj_eq_zero_iff c mult i F).2 h)
  let f : c.Pt → ℤ := fun t => round ((N : ℝ) * F ⟨i, κ, t⟩)
  have hf : ∀ t, (f t : ℝ) = N * F ⟨i, κ, t⟩ := by
    intro t; obtain ⟨m, hm⟩ := hInt ⟨i, κ, t⟩; simp only [f]; rw [hm, round_intCast]
  have hN : (N : ℝ) ≠ 0 := by positivity
  have hf0 : f ≠ 0 := by
    intro h
    have := hf t0
    rw [h, Pi.zero_apply, Int.cast_zero] at this
    exact ht0 ((mul_eq_zero.1 this.symm).resolve_left hN)
  have hsum : ∀ t, ∀ j ∈ ntr c i, ∑ s, f (Function.update t j s) = 0 := by
    intro t j hj
    have h1 := ((mem_V_iff c mult F).1 hF i κ t j).1 ((mem_ntr c i j).1 hj)
    have : ((∑ s, f (Function.update t j s) : ℤ) : ℝ) = 0 := by
      push_cast; simp_rw [hf]; rw [← Finset.mul_sum, h1, mul_zero]
    exact_mod_cast this
  have hconst : ∀ t, ∀ j ∉ ntr c i, ∀ s, f (Function.update t j s) = f t := by
    intro t j hj s
    have h2 := ((mem_V_iff c mult F).1 hF i κ t j).2 (by
      by_contra h; exact hj ((mem_ntr c i j).2 h)) s
    have : (f (Function.update t j s) : ℝ) = f t := by rw [hf, hf, h2]
    exact_mod_cast this
  have hred := hall κ
  have hbound := AvgNT.nt_bound c.p c.inj (ntr c i) ℓ (ω i) hω f hsum hconst hf0 hred
  rw [AvgNT.totient_mJ c.p c.inj, ← adim_eq] at hbound
  have hsumle : ∑ t, |(f t : ℝ)| ≤ N * Fintype.card c.Pt * ‖c.cproj mult i F‖ := by
    have : ∀ t, |(f t : ℝ)| ≤ N * ‖c.cproj mult i F‖ := by
      intro t
      rw [hf, abs_mul, Nat.abs_cast]
      gcongr
      have := abs_apply_le c mult (c.cproj mult i F) ⟨i, κ, t⟩
      simpa [cproj_apply] using this
    calc ∑ t, |(f t : ℝ)| ≤ ∑ _t : c.Pt, (N : ℝ) * ‖c.cproj mult i F‖ := Finset.sum_le_sum (fun t _ => this t)
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  have := hbound.trans (pow_le_pow_left₀ (Finset.sum_nonneg (fun t _ => abs_nonneg _)) hsumle _)
  linarith

end AvgAux
end X
end SpherePack
