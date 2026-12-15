import SpherePack.AvgScaleX
import SpherePack.AvgLat
import SpherePack.Machine

/-!
# Assembly of the averaging family (proof of Lemma 2.1)
-/

open Module Real Finset MeasureTheory
noncomputable section
set_option linter.unusedSectionVars false
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000
namespace SpherePack
namespace X
namespace AvgAux
variable (c : Config) (mult : c.Comp → ℕ)

/-- shortcut instances (the default search fails on the nested submodule `V_S ⊆ V ⊆ E`) -/
instance instNSVS (S : Finset c.Comp) : @NormedSpace ℝ (c.VS mult S) _
    (@NormedAddCommGroup.toSeminormedAddCommGroup _ (@Submodule.normedAddCommGroup ℝ (c.V mult) _
      (AddSubgroupClass.normedAddCommGroup (c.V mult)) _ (c.VS mult S))) := by
  exact (c.VS mult S).normedSpace
instance instIPSVS (S : Finset c.Comp) : @InnerProductSpace ℝ (c.VS mult S) _
    (@NormedAddCommGroup.toSeminormedAddCommGroup _ (@Submodule.normedAddCommGroup ℝ (c.V mult) _
      (AddSubgroupClass.normedAddCommGroup (c.V mult)) _ (c.VS mult S))) := by
  exact (c.VS mult S).innerProductSpace

/-- the data of a lattice of rational type -/
structure RatData (Γ : Submodule ℤ (c.V mult)) where
  Γr : Submodule ℤ (c.V mult)
  N : ℕ
  T : c.V mult ≃ₗ[ℝ] c.V mult
  hN : 0 < N
  hZ : ∀ x ∈ c.Zint mult, (N : ℝ) • x ∈ Γr
  hZ' : ∀ x ∈ Γr, (N : ℝ) • x ∈ c.Zint mult
  hG : ∀ a x, x ∈ Γr → c.actV mult a x ∈ Γr
  hTG : ∀ a x, T (c.actV mult a x) = c.actV mult a (T x)
  hTc : ∀ i x, x ∈ c.compSub mult i → T x ∈ c.compSub mult i
  hΓ : Γ = Γr.map (T.toLinearMap.restrictScalars ℤ)

variable {c mult}
variable {Γ : Submodule ℤ (c.V mult)} (R : RatData c mult Γ)

lemma RatData.mem (w : c.V mult) (hw : w ∈ R.Γr) : R.T w ∈ Γ :=
  (SetLike.ext_iff.1 R.hΓ _).2 (Submodule.mem_map_of_mem hw)

lemma RatData.symm_mem (u : c.V mult) (hu : u ∈ Γ) : R.T.symm u ∈ R.Γr := by
  obtain ⟨w, hw, hwu⟩ := (SetLike.ext_iff.1 R.hΓ u).1 hu
  rw [← hwu]
  simpa using hw

lemma RatData.intOn (u : c.V mult) (hu : u ∈ Γ) : IntOn c mult R.N ((R.T.symm u : c.V mult) : c.E mult) := by
  intro y
  obtain ⟨m, hm⟩ := R.hZ' _ (R.symm_mem u hu) y
  exact ⟨m, by rw [← hm]; rfl⟩

include R in
lemma RatData.act_mem (u : c.V mult) (hu : u ∈ Γ) (a : Multiplicative c.Grp) : c.actV mult a u ∈ Γ := by
  have h1 := R.symm_mem u hu
  have h2 := R.mem _ (R.hG a _ h1)
  rw [R.hTG, LinearEquiv.apply_symm_apply] at h2
  exact h2

lemma RatData.symm_act (u : c.V mult) (a : Multiplicative c.Grp) :
    R.T.symm (c.actV mult a u) = c.actV mult a (R.T.symm u) := by
  apply R.T.injective
  rw [R.hTG, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]

variable (c mult) in
lemma compSub_le_VS (S : Finset c.Comp) (i : c.Comp) (hi : i ∈ S) (x : c.V mult)
    (hx : x ∈ c.compSub mult i) : x ∈ c.VS mult S :=
  fun i' hi' => hx i' (by rintro rfl; exact hi' hi)

lemma RatData.T_mem_VS (S : Finset c.Comp) (x : c.V mult) (hx : x ∈ c.VS mult S) : R.T x ∈ c.VS mult S := by
  intro i hi
  have h0 : Pc c mult i x = 0 := Subtype.ext (by rw [Pc_coe]; exact hx i hi)
  have := Pc_comm c mult (R.T : c.V mult →ₗ[ℝ] c.V mult) R.hTc i x
  rw [h0, map_zero] at this
  rw [← Pc_coe]
  exact congrArg Subtype.val this

lemma RatData.cproj_symm (u : c.V mult) (i : c.Comp) :
    c.cproj mult i ((R.T.symm u : c.V mult) : c.E mult) = ((R.T.symm (Pc c mult i u) : c.V mult) : c.E mult) := by
  rw [← Pc_coe, Pc_comm_symm c mult R.T R.hTc]

variable (c mult) in
/-- the section lattice `Γ ∩ V_S` in `V_S` -/
abbrev secLat (Γ : Submodule ℤ (c.V mult)) (S : Finset c.Comp) : Submodule ℤ (c.VS mult S) :=
  Γ.comap ((c.VS mult S).subtype.restrictScalars ℤ)

lemma secLat_discrete [DiscreteTopology Γ] (S : Finset c.Comp) : DiscreteTopology (secLat c mult Γ S) :=
  DiscreteTopology.preimage_of_continuous_injective (Γ : Set (c.V mult)) continuous_subtype_val
    Subtype.val_injective

include R in
lemma RatData.secLat_span (S : Finset c.Comp) :
    Submodule.span ℝ (secLat c mult Γ S : Set (c.VS mult S)) = ⊤ := by
  let f : c.VS mult S →ₗ[ℝ] c.VS mult S :=
    ((R.T : c.V mult →ₗ[ℝ] c.V mult) ∘ₗ ((R.N : ℝ) • LinearMap.id)).restrict
      (fun x hx => R.T_mem_VS S _ (Submodule.smul_mem _ _ hx))
  have hNr : (R.N : ℝ) ≠ 0 := by have := R.hN; positivity
  have hinj : Function.Injective f := by
    intro x y hxy
    have h1 := congrArg (fun z : c.VS mult S => (z : c.V mult)) hxy
    simp only [f, LinearMap.restrict_coe_apply, LinearMap.coe_comp, Function.comp_apply,
      LinearMap.smul_apply, LinearMap.id_coe, id_eq, LinearEquiv.coe_coe] at h1
    have h2 := R.T.injective h1
    exact Subtype.ext (smul_right_injective _ hNr h2)
  have hli := (bS c mult S).linearIndependent.map' f (LinearMap.ker_eq_bot.2 hinj)
  have hcard : Fintype.card (Ix c mult S) = finrank ℝ (c.VS mult S) := by
    rw [card_Ix, finrank_VS]
  have htop := hli.span_eq_top_of_card_eq_finrank' hcard
  rw [eq_top_iff, ← htop]
  apply Submodule.span_mono
  rintro _ ⟨qs, rfl⟩
  change ((f (bS c mult S qs) : c.V mult)) ∈ Γ
  simp only [f, LinearMap.restrict_coe_apply, LinearMap.coe_comp, Function.comp_apply,
    LinearMap.smul_apply, LinearMap.id_coe, id_eq, LinearEquiv.coe_coe, bS_apply]
  exact R.mem _ (R.hZ _ (bvec_mem_Zint c mult _ _))

include R in
lemma RatData.secLat_isZLattice [DiscreteTopology Γ] (S : Finset c.Comp) :
    @IsZLattice ℝ _ _ _ _ (secLat c mult Γ S) (secLat_discrete S) :=
  @IsZLattice.mk ℝ _ _ _ _ _ (secLat_discrete S) (R.secLat_span S)

include R in
lemma RatData.secCovol_pos [DiscreteTopology Γ] (S : Finset c.Comp) : 0 < c.secCovol mult Γ S := by
  have := secLat_discrete (c := c) (mult := mult) (Γ := Γ) S
  have := R.secLat_isZLattice S
  exact ZLattice.covolume_pos _ _

variable (c mult) in
lemma dS_pos (hmult : ∀ i, 2 ≤ mult i) (S : Finset c.Comp) (hS : S.Nonempty) : 0 < c.dS mult S := by
  obtain ⟨i, hi⟩ := hS
  have := adim_pos c i
  have h2 := hmult i
  exact lt_of_lt_of_le (by positivity) (Finset.single_le_sum (f := fun i => c.adim i * mult i)
    (fun _ _ => Nat.zero_le _) hi)

/-- primitive roots of unity in `ZMod ℓ` -/
lemma exists_prim (ℓ m : ℕ) [Fact ℓ.Prime] (hm : m ∣ ℓ - 1) : ∃ ω : ZMod ℓ, IsPrimitiveRoot ω m := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod ℓ)ˣ)
  have hord : orderOf g = ℓ - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, ZMod.card_units]
  have hprim : IsPrimitiveRoot (g : ZMod ℓ) (ℓ - 1) := by
    rw [IsPrimitiveRoot.coe_units_iff, ← hord]; exact IsPrimitiveRoot.orderOf g
  obtain ⟨k, hk⟩ := hm
  have hl : 0 < ℓ - 1 := by have := (Fact.out : ℓ.Prime).two_le; omega
  exact ⟨(g : ZMod ℓ) ^ k, hprim.pow hl (by rw [hk, mul_comm])⟩


/-! ### the random family for a fixed prime `ℓ` -/

variable (c mult) in
/-- `λ_i = ℓ^{-1/d_i}`, `d_i = a_i · mult i` -/
def lamL (ℓ : ℕ) (i : c.Comp) : ℝ := (ℓ : ℝ) ^ (-(1 : ℝ) / ((c.adim i * mult i : ℕ) : ℝ))

lemma lamL_pos {ℓ : ℕ} (hℓ : 0 < ℓ) (i : c.Comp) : 0 < lamL c mult ℓ i :=
  Real.rpow_pos_of_pos (by exact_mod_cast hℓ) _

lemma dpos (hmult : ∀ i, 2 ≤ mult i) (i : c.Comp) : 0 < c.adim i * mult i := by
  have := adim_pos c i; have := hmult i; positivity

lemma lamL_pow (hmult : ∀ i, 2 ≤ mult i) {ℓ : ℕ} (hℓ : 0 < ℓ) (i : c.Comp) :
    lamL c mult ℓ i ^ (c.adim i * mult i) = (ℓ : ℝ)⁻¹ := by
  have hd : (0 : ℝ) < ((c.adim i * mult i : ℕ) : ℝ) := by exact_mod_cast dpos hmult i
  unfold lamL
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), div_mul_cancel₀ _ hd.ne', Real.rpow_neg_one]

lemma lamL_le (hmult : ∀ i, 2 ≤ mult i) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (i : c.Comp) {D : ℕ}
    (hD : c.adim i * mult i ≤ D) : lamL c mult ℓ i ≤ (ℓ : ℝ) ^ (-(1 : ℝ) / D) := by
  have hd : (0 : ℝ) < ((c.adim i * mult i : ℕ) : ℝ) := by exact_mod_cast dpos hmult i
  have hD' : ((c.adim i * mult i : ℕ) : ℝ) ≤ D := by exact_mod_cast hD
  apply Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hℓ)
  rw [neg_div, neg_div, neg_le_neg_iff]
  exact one_div_le_one_div_of_le hd hD'

/-- the chosen prime and roots of unity -/
structure Choice where
  ℓ : ℕ
  hℓ : ℓ.Prime
  θ : c.Comp → ZMod ℓ
  hθ : ∀ i, IsPrimitiveRoot (θ i) (AvgNT.mJ c.p (ntr c i))
  hN : R.N < ℓ
  hp : ∀ j, c.p j < ℓ

instance Choice.fact (C : Choice R) : Fact C.ℓ.Prime := ⟨C.hℓ⟩
instance Choice.neZero (C : Choice R) : NeZero C.ℓ := ⟨C.hℓ.ne_zero⟩

variable {R} (C : Choice R)

/-- the scaling `x_i ↦ λ_i x_i` -/
def Sc : c.V mult ≃ₗ[ℝ] c.V mult :=
  scVe c mult (lamL c mult C.ℓ) (fun i => (lamL_pos C.hℓ.pos i).ne')

/-- the probability space: a non-zero functional on each residue space -/
abbrev Om := (i : c.Comp) → {f : Fin (mult i) → ZMod C.ℓ // f ≠ 0}

lemma Om_nonempty (hmult : ∀ i, 2 ≤ mult i) : Nonempty (Om C) := by
  haveI : Fact C.ℓ.Prime := ⟨C.hℓ⟩
  refine ⟨fun i => ⟨fun _ => 1, fun h => ?_⟩⟩
  have := congrFun h ⟨0, by have := hmult i; omega⟩
  exact one_ne_zero this

/-- `Φ_ω(u)_i = ∑_κ ω_i(κ) red(T⁻¹ u)(i, κ)` -/
def phiFun (ω : Om C) (u : c.V mult) : c.Comp → ZMod C.ℓ :=
  fun i => ∑ κ, (ω i).1 κ * red c mult C.ℓ R.N C.θ ((R.T.symm u : c.V mult) : c.E mult) ⟨i, κ⟩

def phiHom (ω : Om C) : Γ.toAddSubgroup →+ (c.Comp → ZMod C.ℓ) where
  toFun y := phiFun C ω y
  map_zero' := by
    funext i
    simp [phiFun, red_zero]
  map_add' y y' := by
    funext i
    simp only [phiFun, Pi.add_apply, AddSubgroup.coe_add, map_add, Submodule.coe_add]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun κ _ => ?_)
    rw [red_add c mult _ _ _ _ _ (R.intOn y y.2) (R.intOn y' y'.2), mul_add]

lemma phiHom_apply (ω : Om C) (y : Γ.toAddSubgroup) : phiHom C ω y = phiFun C ω y := rfl

/-- the kept sublattice -/
def keptG (ω : Om C) : AddSubgroup (c.V mult) := (phiHom C ω).ker.map Γ.toAddSubgroup.subtype

def kept (ω : Om C) : Submodule ℤ (c.V mult) := (keptG C ω).toIntSubmodule

lemma mem_kept (ω : Om C) (u : c.V mult) : u ∈ kept C ω ↔ u ∈ Γ ∧ phiFun C ω u = 0 := by
  change u ∈ keptG C ω ↔ _
  simp only [keptG, AddSubgroup.mem_map, AddMonoidHom.mem_ker, AddSubgroup.coe_subtype]
  constructor
  · rintro ⟨y, hy, rfl⟩; exact ⟨y.2, hy⟩
  · rintro ⟨hu, h⟩; exact ⟨⟨u, hu⟩, h, rfl⟩

lemma kept_le (ω : Om C) : kept C ω ≤ Γ := fun u hu => ((mem_kept C ω u).1 hu).1

/-- the lattices of the family -/
def LG (ω : Om C) : Submodule ℤ (c.V mult) :=
  (kept C ω).map ((Sc C : c.V mult →ₗ[ℝ] c.V mult).restrictScalars ℤ)

lemma smul_mem_kept (ω : Om C) (u : c.V mult) (hu : u ∈ Γ) : ((C.ℓ : ℤ) • u) ∈ kept C ω := by
  rw [mem_kept]
  refine ⟨Submodule.smul_mem _ _ hu, ?_⟩
  have := map_zsmul (phiHom C ω) (C.ℓ : ℤ) ⟨u, hu⟩
  rw [phiHom_apply] at this
  change phiFun C ω ((C.ℓ : ℤ) • u) = _ at this
  rw [this]
  funext i
  simp

lemma kept_act (ω : Om C) (u : c.V mult) (hu : u ∈ kept C ω) (g : Multiplicative c.Grp) :
    c.actV mult g u ∈ kept C ω := by
  haveI : Fact C.ℓ.Prime := ⟨C.hℓ⟩
  rw [mem_kept] at hu ⊢
  refine ⟨R.act_mem u hu.1 g, ?_⟩
  funext i
  have h0 := congrFun hu.2 i
  simp only [phiFun, Pi.zero_apply] at h0 ⊢
  rw [R.symm_act, Config.actV_apply]
  have hθ1 : ∀ i, C.θ i ^ AvgNT.mJ c.p (ntr c i) = 1 := fun i => (C.hθ i).pow_eq_one
  simp_rw [red_actE c mult C.ℓ R.N C.θ hθ1]
  rw [show ∀ (a : ZMod C.ℓ) (f g : Fin (mult i) → ZMod C.ℓ), ∑ κ, f κ * (a * g κ) = a * ∑ κ, f κ * g κ from
    fun a f g => by rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun κ _ => by ring)]
  rw [h0, mul_zero]

lemma Sc_coe (x : c.V mult) : ((Sc C x : c.V mult) : c.E mult) = scE c mult (lamL c mult C.ℓ) x := rfl

lemma LG_act (ω : Om C) (g : Multiplicative c.Grp) (v : c.V mult) (hv : v ∈ LG C ω) :
    c.actV mult g v ∈ LG C ω := by
  obtain ⟨u, hu, rfl⟩ := hv
  refine ⟨c.actV mult g u, kept_act C ω u hu g, ?_⟩
  simp only [LinearMap.coe_restrictScalars, LinearEquiv.coe_coe]
  exact (actV_scVe c mult g _ _ u).symm

lemma kept_discrete [DiscreteTopology Γ] (ω : Om C) : DiscreteTopology (kept C ω) :=
  DiscreteTopology.of_subset (s := (Γ : Set (c.V mult))) (inferInstanceAs (DiscreteTopology Γ))
    (kept_le C ω)

lemma kept_span [DiscreteTopology Γ] [IsZLattice ℝ Γ] (ω : Om C) :
    Submodule.span ℝ (kept C ω : Set (c.V mult)) = ⊤ := by
  rw [eq_top_iff, ← IsZLattice.span_top (K := ℝ) (L := Γ)]
  apply Submodule.span_le.2
  intro u hu
  have hℓ0 : (C.ℓ : ℝ) ≠ 0 := by exact_mod_cast C.hℓ.ne_zero
  have h1 : u = (C.ℓ : ℝ)⁻¹ • ((C.ℓ : ℤ) • u) := by
    rw [← Int.cast_smul_eq_zsmul ℝ, smul_smul]; push_cast; rw [inv_mul_cancel₀ hℓ0, one_smul]
  rw [SetLike.mem_coe, h1]
  exact Submodule.smul_mem _ _ (Submodule.subset_span (smul_mem_kept C ω u hu))


/-! ### surjectivity, index and covolume -/

variable (c) in
/-- the test point with `t_j = 1` on the non-trivial primes of `i` -/
def s0 (i : c.Comp) : c.Pt := fun j => if j ∈ ntr c i then 1 else 0

lemma red_smul_bvE (ℓ N : ℕ) (θ : c.Comp → ZMod ℓ) (q q' : Cpy c mult) (s : c.Pt) :
    red c mult ℓ N θ ((N : ℝ) • bvE c mult q s) q' =
      if q' = q then ((N : ZMod ℓ) ^ 2 * ∑ t, (AvgNT.pfZ c.p (ntr c q.1) s t : ZMod ℓ) *
        θ q.1 ^ AvgNT.iota c.p (ntr c q.1) t) else 0 := by
  unfold red
  by_cases h : q' = q
  · subst h
    rw [if_pos rfl, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun t _ => ?_)
    rw [PiLp.smul_apply, smul_eq_mul, bvE_apply, if_pos rfl]
    rw [show (N : ℝ) * ((N : ℝ) * (AvgNT.pfZ c.p (ntr c q'.1) s t : ℝ)) =
      ((N * N * AvgNT.pfZ c.p (ntr c q'.1) s t : ℤ) : ℝ) by push_cast; ring, round_intCast]
    push_cast; ring
  · rw [if_neg h]
    refine Finset.sum_eq_zero (fun t _ => ?_)
    rw [PiLp.smul_apply, smul_eq_mul, bvE_apply, if_neg h]
    simp

lemma pr_ne_zero (i : c.Comp) :
    ∑ t, (AvgNT.pfZ c.p (ntr c i) (s0 c i) t : ZMod C.ℓ) * C.θ i ^ AvgNT.iota c.p (ntr c i) t ≠ 0 := by
  haveI : Fact C.ℓ.Prime := ⟨C.hℓ⟩
  rw [AvgNT.sum_pfZ_mul_pow, Finset.prod_ne_zero_iff]
  intro j _
  by_cases hj : j ∈ ntr c i
  · rw [if_pos hj]
    haveI : Fact (1 < c.p j) := ⟨(c.prime j).one_lt⟩
    have hs : (s0 c i j).val = 1 := by simp [s0, hj, ZMod.val_one]
    rw [hs, mul_one]
    have hm := AvgNT.mJ_pos c.p (ntr c i)
    have hdvd := AvgNT.dvd_mJ c.p (ntr c i) hj
    have hpos : 0 < AvgNT.mJ c.p (ntr c i) / c.p j :=
      Nat.div_pos (Nat.le_of_dvd hm hdvd) (c.prime j).pos
    have hlt : AvgNT.mJ c.p (ntr c i) / c.p j < AvgNT.mJ c.p (ntr c i) :=
      Nat.div_lt_self hm (c.prime j).one_lt
    exact sub_ne_zero.2 ((C.hθ i).pow_ne_one_of_pos_of_lt hpos.ne' hlt)
  · rw [if_neg hj, Ne, ZMod.natCast_eq_zero_iff]
    intro h
    exact absurd (Nat.le_of_dvd (c.prime j).pos h) (not_le.2 (C.hp j))

lemma phi_yv (ω : Om C) (i : c.Comp) (κ0 : Fin (mult i)) :
    phiFun C ω (R.T ((R.N : ℝ) • bvec c mult ⟨i, κ0⟩ (s0 c i))) =
      Pi.single i ((ω i).1 κ0 * ((R.N : ZMod C.ℓ) ^ 2 * ∑ t, (AvgNT.pfZ c.p (ntr c i) (s0 c i) t : ZMod C.ℓ) *
        C.θ i ^ AvgNT.iota c.p (ntr c i) t)) := by
  funext i'
  simp only [phiFun, LinearEquiv.symm_apply_apply, Submodule.coe_smul]
  change ∑ κ, (ω i').1 κ * red c mult C.ℓ R.N C.θ ((R.N : ℝ) • bvE c mult ⟨i, κ0⟩ (s0 c i)) ⟨i', κ⟩ = _
  simp_rw [red_smul_bvE]
  by_cases hi : i' = i
  · subst hi
    rw [Pi.single_eq_same, Finset.sum_eq_single κ0]
    · rw [if_pos rfl]
    · intro κ _ hκ
      simp [hκ]
    · simp
  · rw [Pi.single_eq_of_ne hi]
    refine Finset.sum_eq_zero (fun κ _ => ?_)
    simp [hi]

lemma phi_surj (ω : Om C) : Function.Surjective (phiHom C ω) := by
  haveI : Fact C.ℓ.Prime := ⟨C.hℓ⟩
  intro v
  have hκ : ∀ i, ∃ κ0, (ω i).1 κ0 ≠ 0 := fun i => Function.ne_iff.1 (ω i).2
  choose κ0 hκ0 using hκ
  set cst : c.Comp → ZMod C.ℓ := fun i => (ω i).1 (κ0 i) * ((R.N : ZMod C.ℓ) ^ 2 *
    ∑ t, (AvgNT.pfZ c.p (ntr c i) (s0 c i) t : ZMod C.ℓ) * C.θ i ^ AvgNT.iota c.p (ntr c i) t) with hcst
  have hN0 : (R.N : ZMod C.ℓ) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro h; exact absurd (Nat.le_of_dvd R.hN h) (not_le.2 C.hN)
  have hc0 : ∀ i, cst i ≠ 0 := fun i =>
    mul_ne_zero (hκ0 i) (mul_ne_zero (pow_ne_zero _ hN0) (pr_ne_zero C i))
  let y : c.Comp → Γ.toAddSubgroup := fun i =>
    ⟨R.T ((R.N : ℝ) • bvec c mult ⟨i, κ0 i⟩ (s0 c i)), R.mem _ (R.hZ _ (bvec_mem_Zint c mult _ _))⟩
  have hy : ∀ i, phiHom C ω (y i) = Pi.single i (cst i) := fun i => phi_yv C ω i (κ0 i)
  refine ⟨∑ i, (((cst i)⁻¹ * v i).val : ℤ) • y i, ?_⟩
  rw [map_sum]
  simp_rw [map_zsmul, hy]
  funext i'
  rw [Finset.sum_apply, Finset.sum_eq_single i']
  · rw [Pi.smul_apply, Pi.single_eq_same, zsmul_eq_mul, Int.cast_natCast, ZMod.natCast_zmod_val,
      mul_comm ((cst i')⁻¹), mul_assoc, inv_mul_cancel₀ (hc0 i'), mul_one]
  · intro i _ hi; rw [Pi.smul_apply, Pi.single_eq_of_ne (Ne.symm hi), smul_zero]
  · simp

lemma relIndex_kept (ω : Om C) :
    (kept C ω).toAddSubgroup.relIndex Γ.toAddSubgroup = C.ℓ ^ Fintype.card c.Comp := by
  rw [kept, AddSubgroup.toIntSubmodule_toAddSubgroup, AddSubgroup.relIndex, keptG]
  change (AddSubgroup.comap Γ.toAddSubgroup.subtype
    (AddSubgroup.map Γ.toAddSubgroup.subtype (phiHom C ω).ker)).index = _
  rw [AddSubgroup.comap_map_eq_self_of_injective Subtype.val_injective, AddSubgroup.index_ker,
    AddMonoidHom.range_eq_top_of_surjective _ (phi_surj C ω), AddSubgroup.card_top, Nat.card_fun,
    Nat.card_zmod, Nat.card_eq_fintype_card]


lemma det_Sc (hmult : ∀ i, 2 ≤ mult i) :
    |LinearMap.det (Sc C : c.V mult →ₗ[ℝ] c.V mult)| = ((C.ℓ : ℝ)⁻¹) ^ Fintype.card c.Comp := by
  rw [Sc, det_scVe]
  simp_rw [lamL_pow hmult C.hℓ.pos]
  rw [Finset.prod_const, Finset.card_univ, abs_of_pos (by have := C.hℓ.pos; positivity)]

lemma LG_props [DiscreteTopology Γ] [IsZLattice ℝ Γ] (hmult : ∀ i, 2 ≤ mult i) (ω : Om C) :
    (∃ _ : DiscreteTopology (LG C ω), IsZLattice ℝ (LG C ω)) ∧
      ZLattice.covolume (LG C ω) = ZLattice.covolume Γ := by
  haveI := kept_discrete C ω
  haveI : IsZLattice ℝ (kept C ω) := ⟨kept_span C ω⟩
  set b := (Module.Free.chooseBasis ℤ (kept C ω)).ofZLatticeBasis ℝ (kept C ω) with hbdef
  have hb : Submodule.span ℤ (Set.range b) = kept C ω :=
    (Module.Free.chooseBasis ℤ (kept C ω)).ofZLatticeBasis_span ℝ (kept C ω)
  have hL : LG C ω = Submodule.span ℤ (Set.range (b.map (Sc C))) := by
    have h2 := AvgLat.map_span b (Sc C)
    rw [hb] at h2
    rw [LG]; exact h2
  have hrel := ZLattice.covolume_div_covolume_eq_relIndex' (kept C ω) Γ (kept_le C ω)
  rw [relIndex_kept] at hrel
  have hΓpos := ZLattice.covolume_pos Γ volume
  have hk : ZLattice.covolume (kept C ω) = (C.ℓ : ℝ) ^ Fintype.card c.Comp * ZLattice.covolume Γ := by
    rw [div_eq_iff hΓpos.ne'] at hrel; rw [hrel]; push_cast; ring
  refine ⟨by rw [hL]; exact ⟨inferInstance, inferInstance⟩, ?_⟩
  rw [hL, AvgLat.covolume_span, AvgLat.vol_fd_map_toReal, ← AvgLat.covolume_span, hb, hk, det_Sc C hmult]
  have hℓ0 : (C.ℓ : ℝ) ≠ 0 := by exact_mod_cast C.hℓ.ne_zero
  rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ hℓ0, one_pow, one_mul]

/-! ### counting hyperplanes -/

lemma hyper_count (ℓ : ℕ) [Fact ℓ.Prime] {ι : Type*} [Fintype ι] [DecidableEq ι] (r : ι → ZMod ℓ)
    (hr : r ≠ 0) :
    ((Finset.univ.filter (fun f : {f : ι → ZMod ℓ // f ≠ 0} => ∑ κ, f.1 κ * r κ = 0)).card : ℝ) * ℓ ≤
      Fintype.card {f : ι → ZMod ℓ // f ≠ 0} := by
  obtain ⟨κ0, hκ0'⟩ := Function.ne_iff.1 hr
  have hκ0 : r κ0 ≠ 0 := hκ0'
  let Lr : (ι → ZMod ℓ) →+ ZMod ℓ :=
    { toFun := fun f => ∑ κ, f κ * r κ
      map_zero' := by simp
      map_add' := fun f g => by simp [add_mul, Finset.sum_add_distrib] }
  have hsurj : Function.Surjective Lr := by
    intro x
    refine ⟨(Pi.single κ0 (x / r κ0) : ι → ZMod ℓ), ?_⟩
    change ∑ κ, (Pi.single κ0 (x / r κ0) : ι → ZMod ℓ) κ * r κ = x
    rw [Finset.sum_eq_single κ0]
    · rw [Pi.single_eq_same, div_mul_cancel₀ _ hκ0]
    · intro κ _ hκ; rw [Pi.single_eq_of_ne hκ, zero_mul]
    · simp
  have hcard := AddSubgroup.card_mul_index Lr.ker
  rw [AddSubgroup.index_ker, AddMonoidHom.range_eq_top_of_surjective _ hsurj, AddSubgroup.card_top,
    Nat.card_zmod] at hcard
  set K := Finset.univ.filter (fun f : ι → ZMod ℓ => Lr f = 0) with hK
  have hKcard : Nat.card Lr.ker = K.card := by
    rw [Nat.card_eq_fintype_card, ← Fintype.card_coe]
    exact Fintype.card_congr (Equiv.subtypeEquivRight (fun f => by simp [K, AddMonoidHom.mem_ker]))
  have h0K : (0 : ι → ZMod ℓ) ∈ K := by simp [K]
  have hsub : ((Finset.univ.filter (fun f : {f : ι → ZMod ℓ // f ≠ 0} => ∑ κ, f.1 κ * r κ = 0)).map
      (Function.Embedding.subtype _)) = K.erase 0 := by
    ext f
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Function.Embedding.coe_subtype, Finset.mem_erase, K]
    constructor
    · rintro ⟨g, hg, rfl⟩; exact ⟨g.2, hg⟩
    · rintro ⟨hf, hf'⟩; exact ⟨⟨f, hf⟩, hf', rfl⟩
  have hall : (Finset.univ.map (Function.Embedding.subtype (fun f : ι → ZMod ℓ => f ≠ 0))) =
      Finset.univ.erase 0 := by
    ext f; simp
  have e1 : (Finset.univ.filter (fun f : {f : ι → ZMod ℓ // f ≠ 0} => ∑ κ, f.1 κ * r κ = 0)).card =
      K.card - 1 := by
    rw [← Finset.card_map, hsub, Finset.card_erase_of_mem h0K]
  have e2 : Fintype.card {f : ι → ZMod ℓ // f ≠ 0} = Fintype.card (ι → ZMod ℓ) - 1 := by
    rw [← Finset.card_univ, ← Finset.card_map, hall, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ]
  have hK1 : 1 ≤ K.card := Finset.card_pos.2 ⟨0, h0K⟩
  have hF : Fintype.card (ι → ZMod ℓ) = K.card * ℓ := by
    rw [← hKcard, hcard, Nat.card_eq_fintype_card]
  have hℓ1 : 1 ≤ ℓ := (Fact.out : ℓ.Prime).one_lt.le
  rw [e1, e2, hF]
  have : 1 ≤ K.card * ℓ := Nat.one_le_iff_ne_zero.2 (by positivity)
  push_cast [hK1, this]
  have h1 : (1 : ℝ) ≤ ℓ := by exact_mod_cast hℓ1
  nlinarith

/-- the support of a vector -/
def supp (u : c.V mult) : Finset c.Comp :=
  haveI := Classical.decPred (fun i => c.cproj mult i (u : c.E mult) ≠ 0)
  Finset.univ.filter (fun i => c.cproj mult i (u : c.E mult) ≠ 0)

lemma mem_supp (u : c.V mult) (i : c.Comp) : i ∈ supp u ↔ c.cproj mult i (u : c.E mult) ≠ 0 := by
  simp [supp]

lemma red_symm_eq_zero (u : c.V mult) (i : c.Comp) (hi : c.cproj mult i (u : c.E mult) = 0) (κ : Fin (mult i)) :
    red c mult C.ℓ R.N C.θ ((R.T.symm u : c.V mult) : c.E mult) ⟨i, κ⟩ = 0 := by
  apply red_of_cproj
  rw [R.cproj_symm]
  have : Pc c mult i u = 0 := Subtype.ext (by rw [Pc_coe]; exact hi)
  rw [this, map_zero]; rfl

open Classical in
/-- the probability that a vector without bad blocks is kept is at most `ℓ^{-|supp|}` -/
lemma card_kept_le (u : c.V mult) (hu : u ∈ Γ)
    (hbad : ∀ i, c.cproj mult i (u : c.E mult) ≠ 0 →
      ∃ κ, red c mult C.ℓ R.N C.θ ((R.T.symm u : c.V mult) : c.E mult) ⟨i, κ⟩ ≠ 0) :
    ((Finset.univ.filter (fun ω : Om C => u ∈ kept C ω)).card : ℝ) * (C.ℓ : ℝ) ^ (supp u).card ≤
      Fintype.card (Om C) := by
  haveI : Fact C.ℓ.Prime := ⟨C.hℓ⟩
  set r : (i : c.Comp) → Fin (mult i) → ZMod C.ℓ :=
    fun i κ => red c mult C.ℓ R.N C.θ ((R.T.symm u : c.V mult) : c.E mult) ⟨i, κ⟩ with hr
  have hfilt : Finset.univ.filter (fun ω : Om C => u ∈ kept C ω) =
      Fintype.piFinset (fun i => Finset.univ.filter
        (fun f : {f : Fin (mult i) → ZMod C.ℓ // f ≠ 0} => ∑ κ, f.1 κ * r i κ = 0)) := by
    ext ω
    rw [Finset.mem_filter, Fintype.mem_piFinset, mem_kept]
    simp only [Finset.mem_univ, true_and, Finset.mem_filter, hu]
    constructor
    · intro h i; exact congrFun h i
    · intro h; funext i; exact h i
  rw [hfilt, Fintype.card_piFinset, Fintype.card_pi]
  push_cast
  rw [show ((C.ℓ : ℝ) ^ (supp u).card) = ∏ i, (if i ∈ supp u then (C.ℓ : ℝ) else 1) by
    rw [Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const], ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod₀ (fun i _ => by positivity) (fun i _ => ?_)
  by_cases hi : i ∈ supp u
  · rw [if_pos hi]
    have hri : r i ≠ 0 := by
      obtain ⟨κ, hκ⟩ := hbad i ((mem_supp u i).1 hi)
      exact fun h => hκ (congrFun h κ)
    exact hyper_count C.ℓ (r i) hri
  · rw [if_neg hi, mul_one]
    exact_mod_cast Finset.card_le_univ _


/-! ### short vectors have no bad blocks -/

lemma red_short (hmult : ∀ i, 2 ≤ mult i) (κT : ℝ) (hκT0 : 0 ≤ κT)
    (hκT : ∀ y : c.V mult, ‖R.T.symm y‖ ≤ κT * ‖y‖) (ρ : ℝ) (hρ0 : 0 ≤ ρ)
    (hbig : ∀ i, ((R.N : ℝ) * Fintype.card c.Pt * (κT * (ρ * (C.ℓ : ℝ) ^ ((1 : ℝ) /
      ((c.adim i * mult i : ℕ) : ℝ))))) ^ c.adim i < C.ℓ)
    (u : c.V mult) (hu : u ∈ Γ) (hρ : ‖Sc C u‖ ≤ ρ) (i : c.Comp) (hi : c.cproj mult i (u : c.E mult) ≠ 0) :
    ∃ κ, red c mult C.ℓ R.N C.θ ((R.T.symm u : c.V mult) : c.E mult) ⟨i, κ⟩ ≠ 0 := by
  have hPc : Pc c mult i u ≠ 0 := fun h => hi (by rw [← Pc_coe, h]; rfl)
  have hc : c.cproj mult i ((R.T.symm u : c.V mult) : c.E mult) ≠ 0 := by
    rw [R.cproj_symm]
    intro h
    apply hPc
    have : R.T.symm (Pc c mult i u) = 0 := Subtype.ext h
    exact (LinearEquiv.map_eq_zero_iff _).1 this
  refine red_ne_zero c mult C.ℓ R.N C.θ i (C.hθ i) _ (R.T.symm u).2 (R.intOn u hu) R.hN hc
    (lt_of_le_of_lt ?_ (hbig i))
  have hlam := lamL_pos (mult := mult) C.hℓ.pos i
  have hd : (0 : ℝ) < ((c.adim i * mult i : ℕ) : ℝ) := by exact_mod_cast dpos hmult i
  have h1 : ‖c.cproj mult i ((R.T.symm u : c.V mult) : c.E mult)‖ ≤ κT * ‖c.cproj mult i (u : c.E mult)‖ := by
    rw [R.cproj_symm]
    exact hκT _
  have h2 : lamL c mult C.ℓ i * ‖c.cproj mult i (u : c.E mult)‖ ≤ ρ := by
    have := norm_cproj_le c mult i (scE c mult (lamL c mult C.ℓ) (u : c.E mult))
    rw [cproj_scE, norm_smul, Real.norm_eq_abs, abs_of_pos hlam] at this
    exact this.trans hρ
  have hinv : (C.ℓ : ℝ) ^ ((1 : ℝ) / ((c.adim i * mult i : ℕ) : ℝ)) * lamL c mult C.ℓ i = 1 := by
    unfold lamL
    rw [← Real.rpow_add (by exact_mod_cast C.hℓ.pos), neg_div, add_neg_cancel, Real.rpow_zero]
  have h3 : ‖c.cproj mult i (u : c.E mult)‖ ≤ ρ * (C.ℓ : ℝ) ^ ((1 : ℝ) / ((c.adim i * mult i : ℕ) : ℝ)) := by
    have hpos : 0 < (C.ℓ : ℝ) ^ ((1 : ℝ) / ((c.adim i * mult i : ℕ) : ℝ)) :=
      Real.rpow_pos_of_pos (by exact_mod_cast C.hℓ.pos) _
    calc ‖c.cproj mult i (u : c.E mult)‖
        = (C.ℓ : ℝ) ^ ((1 : ℝ) / ((c.adim i * mult i : ℕ) : ℝ)) *
            (lamL c mult C.ℓ i * ‖c.cproj mult i (u : c.E mult)‖) := by rw [← mul_assoc, hinv, one_mul]
      _ ≤ (C.ℓ : ℝ) ^ ((1 : ℝ) / ((c.adim i * mult i : ℕ) : ℝ)) * ρ := by gcongr
      _ = _ := by ring
  apply pow_le_pow_left₀ (by positivity)
  have hN0 : (0 : ℝ) ≤ R.N := Nat.cast_nonneg _
  gcongr
  exact h1.trans (by gcongr)

/-! ### the Riemann bound on a section -/

lemma riemann_S (hmult : ∀ i, 2 ≤ mult i) (S : Finset c.Comp) {ι : Type*} [Fintype ι]
    (b0 : Basis ι ℝ (c.VS mult S)) (hb0 : Submodule.span ℤ (Set.range b0) = secLat c mult Γ S)
    (A : Finset (c.V mult)) (hA : ∀ u ∈ A, u ∈ Γ ∧ u ∈ c.VS mult S)
    {φ : c.V mult → ℝ} {K : NNReal} {ρ : ℝ} (hφ0 : ∀ v, 0 ≤ φ v) (hφK : LipschitzWith K φ)
    (hφρ : ∀ v, ρ < ‖v‖ → φ v = 0) :
    (∑ u ∈ A, φ (Sc C u)) * (((C.ℓ : ℝ)⁻¹) ^ S.card * c.secCovol mult Γ S) ≤
      (∫ x : c.VS mult S, φ x) +
        K * (∑ k, ‖scS c mult S (lamL c mult C.ℓ) (fun i => (lamL_pos C.hℓ.pos i).ne') (b0 k)‖) *
          (MeasureTheory.volume (Metric.closedBall (0 : c.VS mult S) (ρ +
            ∑ k, ‖scS c mult S (lamL c mult C.ℓ) (fun i => (lamL_pos C.hℓ.pos i).ne') (b0 k)‖))).toReal := by
  classical
  set f := scS c mult S (lamL c mult C.ℓ) (fun i => (lamL_pos C.hℓ.pos i).ne') with hf
  have hspan1 : Submodule.span ℤ (Set.range (b0.map f)) =
      (secLat c mult Γ S).map (f.toLinearMap.restrictScalars ℤ) := by
    rw [← AvgLat.map_span, hb0]
  let A' : Finset (c.VS mult S) := (A.subtype (fun u => u ∈ c.VS mult S)).map f.toEquiv.toEmbedding
  have hA'mem : ∀ w ∈ A', w ∈ Submodule.span ℤ (Set.range (b0.map f)) := by
    intro w hw
    rw [hspan1]
    simp only [A', Finset.mem_map, Finset.mem_subtype, Equiv.toEmbedding_apply] at hw
    obtain ⟨x, hx, rfl⟩ := hw
    exact ⟨x, (hA x.1 hx).1, rfl⟩
  have hsum : ∑ w ∈ A', φ w = ∑ u ∈ A, φ (Sc C u) := by
    rw [Finset.sum_map]
    calc ∑ x ∈ A.subtype (fun u => u ∈ c.VS mult S), φ ((f.toEquiv.toEmbedding x : c.VS mult S) : c.V mult)
        = ∑ x ∈ A.subtype (fun u => u ∈ c.VS mult S), φ (Sc C (x : c.V mult)) :=
          Finset.sum_congr rfl (fun x _ => rfl)
      _ = ∑ u ∈ A.filter (fun u => u ∈ c.VS mult S), φ (Sc C u) :=
          Finset.sum_subtype_eq_sum_filter (fun u => φ (Sc C u))
      _ = _ := by rw [Finset.filter_true_of_mem (fun u hu => (hA u hu).2)]
  have hφ0' : ∀ v : c.VS mult S, 0 ≤ φ v := fun v => hφ0 v
  have hφK' : LipschitzWith K (fun v : c.VS mult S => φ v) := by
    have := hφK.comp (LipschitzWith.subtype_val (c.VS mult S : Set (c.V mult)))
    rw [mul_one] at this
    exact this
  have hφρ' : ∀ v : c.VS mult S, ρ < ‖v‖ → φ v = 0 := fun v hv => hφρ v hv
  have key := AvgLat.sum_mul_vol_le (b0.map f) A' hA'mem hφ0' hφK' hφρ'
  rw [hsum] at key
  have hdet : |LinearMap.det (f : c.VS mult S →ₗ[ℝ] c.VS mult S)| = ((C.ℓ : ℝ)⁻¹) ^ S.card := by
    rw [hf, det_scS]
    simp_rw [lamL_pow hmult C.hℓ.pos]
    rw [Finset.prod_const, abs_of_pos (by have := C.hℓ.pos; positivity)]
  have h1 := AvgLat.vol_fd_map_toReal b0 f
  have h2 := AvgLat.covolume_span b0
  rw [hb0] at h2
  have h4 : c.secCovol mult Γ S = (MeasureTheory.volume (ZSpan.fundamentalDomain b0)).toReal := h2
  rw [h1, hdet] at key
  rw [h4]
  simp only [Basis.map_apply] at key
  exact key


/-! ### summing over the family -/

open Classical in
lemma sum_omega_le (A : Finset (c.V mult)) (S : Finset c.Comp)
    (hA : ∀ u ∈ A, u ∈ Γ ∧ supp u = S ∧ ∀ i, c.cproj mult i (u : c.E mult) ≠ 0 →
      ∃ κ, red c mult C.ℓ R.N C.θ ((R.T.symm u : c.V mult) : c.E mult) ⟨i, κ⟩ ≠ 0)
    (g : c.V mult → ℝ) (hg : ∀ u, 0 ≤ g u) :
    ∑ ω : Om C, ∑ u ∈ A.filter (fun u => u ∈ kept C ω), g u ≤
      Fintype.card (Om C) * ((C.ℓ : ℝ)⁻¹) ^ S.card * ∑ u ∈ A, g u := by
  have hswap : ∑ ω : Om C, ∑ u ∈ A.filter (fun u => u ∈ kept C ω), g u =
      ∑ u ∈ A, g u * ((Finset.univ.filter (fun ω : Om C => u ∈ kept C ω)).card : ℝ) := by
    simp_rw [Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun u _ => ?_)
    rw [Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun ω _ => ?_)
    split_ifs <;> simp
  rw [hswap, Finset.mul_sum]
  refine Finset.sum_le_sum (fun u hu => ?_)
  obtain ⟨hΓ, hS, hbad⟩ := hA u hu
  have hk := card_kept_le C u hΓ hbad
  rw [hS] at hk
  have hℓpos : (0 : ℝ) < (C.ℓ : ℝ) ^ S.card := by have := C.hℓ.pos; positivity
  have : ((Finset.univ.filter (fun ω : Om C => u ∈ kept C ω)).card : ℝ) ≤
      Fintype.card (Om C) * ((C.ℓ : ℝ)⁻¹) ^ S.card := by
    rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ hℓpos]; exact hk
  calc g u * _ ≤ g u * (Fintype.card (Om C) * ((C.ℓ : ℝ)⁻¹) ^ S.card) :=
        mul_le_mul_of_nonneg_left this (hg u)
    _ = _ := by ring

lemma cproj_Sc_ne (u : c.V mult) (i : c.Comp) :
    c.cproj mult i ((Sc C u : c.V mult) : c.E mult) ≠ 0 ↔ c.cproj mult i (u : c.E mult) ≠ 0 := by
  rw [Sc_coe, cproj_scE, Ne, smul_eq_zero, not_or]
  exact ⟨fun h => h.2, fun h => ⟨(lamL_pos C.hℓ.pos i).ne', h⟩⟩

lemma supp_Sc (u : c.V mult) : supp (Sc C u) = supp u := by
  ext i; rw [mem_supp, mem_supp, cproj_Sc_ne]

lemma full_iff (v : c.V mult) : v ∈ c.full mult ↔ supp v = Finset.univ := by
  rw [Finset.eq_univ_iff_forall]
  simp only [mem_supp]
  rfl

lemma ne_zero_iff (v : c.V mult) : v ≠ 0 ↔ (supp v).Nonempty := by
  constructor
  · intro hv
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    apply hv
    rw [← sum_Pc c mult v]
    refine Finset.sum_eq_zero (fun i _ => Subtype.ext ?_)
    rw [Pc_coe]
    by_contra hi
    have : i ∈ supp v := (mem_supp v i).2 hi
    rw [h] at this; simp at this
  · rintro ⟨i, hi⟩ rfl
    rw [mem_supp] at hi
    exact hi (by simp)

lemma mem_VS_of_supp (u : c.V mult) (S : Finset c.Comp) (h : supp u ⊆ S) : u ∈ c.VS mult S := by
  intro i hi
  by_contra h'
  exact hi (h ((mem_supp u i).2 h'))

/-- converting the `finsum` over a lattice of the family into a finite sum -/
lemma finsum_LG (ω : Om C) {ρ : ℝ} (F : Finset (c.V mult)) (hF : ∀ u, u ∈ F ↔ u ∈ Γ ∧ ‖Sc C u‖ ≤ ρ)
    {φ : c.V mult → ℝ} (hφρ : ∀ v, ρ < ‖v‖ → φ v = 0) (P : c.V mult → Prop) [DecidablePred P]
    [DecidablePred (fun u => u ∈ kept C ω)] :
    ∑ᶠ v ∈ (LG C ω : Set (c.V mult)) ∩ {v | P v}, φ v =
      ∑ u ∈ F.filter (fun u => u ∈ kept C ω ∧ P (Sc C u)), φ (Sc C u) := by
  classical
  rw [finsum_mem_eq_sum_of_inter_support_eq φ (t := (F.filter (fun u => u ∈ kept C ω ∧ P (Sc C u))).image (Sc C))]
  · exact Finset.sum_image (fun x _ y _ h => (Sc C).injective h)
  · ext v
    simp only [Set.mem_inter_iff, Set.mem_setOf_eq, Function.mem_support, Finset.coe_image,
      Finset.coe_filter, Set.mem_image]
    constructor
    · rintro ⟨⟨⟨u, hu, rfl⟩, hP⟩, hφ⟩
      refine ⟨⟨u, ?_, rfl⟩, hφ⟩
      refine ⟨(hF u).2 ⟨kept_le C ω hu, ?_⟩, hu, hP⟩
      by_contra h; exact hφ (hφρ _ (lt_of_not_ge h))
    · rintro ⟨⟨u, ⟨_, hu, hP⟩, rfl⟩, hφ⟩
      exact ⟨⟨⟨u, hu, rfl⟩, hP⟩, hφ⟩

/-- the Riemann bound on the whole space -/
lemma riemann_full [DiscreteTopology Γ] [IsZLattice ℝ Γ] (hmult : ∀ i, 2 ≤ mult i) {ι : Type*} [Fintype ι]
    (b0 : Basis ι ℝ (c.V mult)) (hb0 : Submodule.span ℤ (Set.range b0) = Γ)
    (A : Finset (c.V mult)) (hA : ∀ u ∈ A, u ∈ Γ)
    {φ : c.V mult → ℝ} {K : NNReal} {ρ : ℝ} (hφ0 : ∀ v, 0 ≤ φ v) (hφK : LipschitzWith K φ)
    (hφρ : ∀ v, ρ < ‖v‖ → φ v = 0) :
    (∑ u ∈ A, φ (Sc C u)) * (((C.ℓ : ℝ)⁻¹) ^ Fintype.card c.Comp * ZLattice.covolume Γ) ≤
      (∫ x, φ x) + K * (∑ k, ‖Sc C (b0 k)‖) *
        (MeasureTheory.volume (Metric.closedBall (0 : c.V mult) (ρ + ∑ k, ‖Sc C (b0 k)‖))).toReal := by
  classical
  have hspan1 : Submodule.span ℤ (Set.range (b0.map (Sc C))) =
      Γ.map ((Sc C).toLinearMap.restrictScalars ℤ) := by
    rw [← AvgLat.map_span, hb0]
  let A' : Finset (c.V mult) := A.map (Sc C).toEquiv.toEmbedding
  have hA'mem : ∀ w ∈ A', w ∈ Submodule.span ℤ (Set.range (b0.map (Sc C))) := by
    intro w hw
    rw [hspan1]
    simp only [A', Finset.mem_map, Equiv.toEmbedding_apply] at hw
    obtain ⟨x, hx, rfl⟩ := hw
    exact ⟨x, hA x hx, rfl⟩
  have hsum : ∑ w ∈ A', φ w = ∑ u ∈ A, φ (Sc C u) := by
    rw [Finset.sum_map]; rfl
  have key := AvgLat.sum_mul_vol_le (b0.map (Sc C)) A' hA'mem hφ0 hφK hφρ
  rw [hsum] at key
  have h1 := AvgLat.vol_fd_map_toReal b0 (Sc C)
  have h2 := AvgLat.covolume_span b0
  rw [hb0] at h2
  rw [h1, det_Sc C hmult, ← h2] at key
  simp only [Basis.map_apply] at key
  exact key


/-! ### arithmetic for the choice of `ℓ` -/

lemma hbig_of {N P κ ρ ℓ : ℝ} (hN : 0 ≤ N) (hP : 0 ≤ P) (hκ : 0 ≤ κ) (hρ : 0 ≤ ρ) (hℓ : 1 ≤ ℓ)
    {a m A : ℕ} (ha0 : 1 ≤ a) (haA : a ≤ A) (hm : 2 ≤ m)
    (h1 : 1 ≤ N * P * (κ + 1) * (ρ + 1)) (hQ : ((N * P * (κ + 1) * (ρ + 1)) ^ A) ^ 2 < ℓ) :
    (N * P * (κ * (ρ * ℓ ^ ((1 : ℝ) / ((a * m : ℕ) : ℝ))))) ^ a < ℓ := by
  set B := N * P * (κ + 1) * (ρ + 1) with hB
  have hℓ0 : 0 < ℓ := by linarith
  have hB0 : N * P * κ * ρ ≤ B := by
    rw [hB]
    have : N * P * κ * ρ ≤ N * P * (κ + 1) * ρ := by
      apply mul_le_mul_of_nonneg_right _ hρ
      exact mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hN hP)
    exact this.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
  have ha : (0 : ℝ) < a := by exact_mod_cast ha0
  have hm' : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have e : (N * P * (κ * (ρ * ℓ ^ ((1 : ℝ) / ((a * m : ℕ) : ℝ))))) ^ a =
      (N * P * κ * ρ) ^ a * ℓ ^ ((1 : ℝ) / m) := by
    rw [show N * P * (κ * (ρ * ℓ ^ ((1 : ℝ) / ((a * m : ℕ) : ℝ)))) =
      (N * P * κ * ρ) * ℓ ^ ((1 : ℝ) / ((a * m : ℕ) : ℝ)) by ring, mul_pow, ← Real.rpow_natCast
      (ℓ ^ ((1 : ℝ) / ((a * m : ℕ) : ℝ))) a, ← Real.rpow_mul hℓ0.le]
    congr 2
    push_cast
    field_simp
  rw [e]
  have h2 : (N * P * κ * ρ) ^ a ≤ B ^ A :=
    (pow_le_pow_left₀ (by positivity) hB0 a).trans (pow_le_pow_right₀ h1 haA)
  have h3 : ℓ ^ ((1 : ℝ) / m) ≤ ℓ ^ ((1 : ℝ) / 2) := by
    apply Real.rpow_le_rpow_of_exponent_le hℓ
    apply one_div_le_one_div_of_le (by norm_num)
    exact_mod_cast hm
  have h4 : B ^ A < ℓ ^ ((1 : ℝ) / 2) := by
    rw [← Real.sqrt_eq_rpow]
    exact (Real.lt_sqrt (pow_nonneg (by positivity) _)).2 hQ
  calc (N * P * κ * ρ) ^ a * ℓ ^ ((1 : ℝ) / m) ≤ B ^ A * ℓ ^ ((1 : ℝ) / 2) :=
        mul_le_mul h2 h3 (Real.rpow_nonneg hℓ0.le _) (pow_nonneg (by positivity) _)
    _ < ℓ ^ ((1 : ℝ) / 2) * ℓ ^ ((1 : ℝ) / 2) := mul_lt_mul_of_pos_right h4 (Real.rpow_pos_of_pos hℓ0 _)
    _ = ℓ := by rw [← Real.rpow_add hℓ0, add_halves, Real.rpow_one]

variable (c mult) in
lemma finrank_V_eq : finrank ℝ (c.V mult) = c.dS mult Finset.univ := by
  rw [← finrank_VS c mult Finset.univ]
  exact (LinearEquiv.ofTop _ (VS_univ c mult)).finrank_eq.symm

variable (c mult) in
lemma d_i_le (i : c.Comp) : c.adim i * mult i ≤ finrank ℝ (c.V mult) := by
  rw [finrank_V_eq]
  exact Finset.single_le_sum (f := fun i => c.adim i * mult i) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)

variable (c) in
lemma adim_le_prod (i : c.Comp) : c.adim i ≤ ∏ j, c.p j := by
  rw [adim_eq]
  calc ∏ j ∈ ntr c i, (c.p j - 1) ≤ ∏ j ∈ ntr c i, c.p j :=
        Finset.prod_le_prod' (fun j _ => Nat.sub_le _ _)
    _ ≤ ∏ j, c.p j := Finset.prod_le_prod_of_subset_of_one_le' (Finset.subset_univ _)
        (fun j _ _ => (c.prime j).one_lt.le)

lemma norm_Sc_le (hmult : ∀ i, 2 ≤ mult i) (x : c.V mult) :
    ‖Sc C x‖ ≤ (C.ℓ : ℝ) ^ (-(1 : ℝ) / (finrank ℝ (c.V mult) : ℝ)) * ‖x‖ := by
  have := norm_scE_le c mult (lamL c mult C.ℓ) ((C.ℓ : ℝ) ^ (-(1 : ℝ) / (finrank ℝ (c.V mult) : ℝ)))
    (Real.rpow_nonneg (Nat.cast_nonneg _) _) (fun i => by
      rw [abs_of_pos (lamL_pos C.hℓ.pos i)]
      exact lamL_le hmult C.hℓ.one_lt.le i (d_i_le c mult i)) (x : c.E mult)
  exact this

lemma norm_scS_le (hmult : ∀ i, 2 ≤ mult i) (S : Finset c.Comp) (x : c.VS mult S) :
    ‖scS c mult S (lamL c mult C.ℓ) (fun i => (lamL_pos C.hℓ.pos i).ne') x‖ ≤
      (C.ℓ : ℝ) ^ (-(1 : ℝ) / (finrank ℝ (c.V mult) : ℝ)) * ‖x‖ := by
  have := norm_scE_le c mult (lamL c mult C.ℓ) ((C.ℓ : ℝ) ^ (-(1 : ℝ) / (finrank ℝ (c.V mult) : ℝ)))
    (Real.rpow_nonneg (Nat.cast_nonneg _) _) (fun i => by
      rw [abs_of_pos (lamL_pos C.hℓ.pos i)]
      exact lamL_le hmult C.hℓ.one_lt.le i (d_i_le c mult i)) ((x : c.V mult) : c.E mult)
  exact this

/-! ### the two Siegel-type bounds for a fixed prime -/

lemma finite_short [DiscreteTopology Γ] (ρ : ℝ) :
    Set.Finite {u : c.V mult | u ∈ Γ ∧ ‖Sc C u‖ ≤ ρ} := by
  set κS := ‖LinearMap.toContinuousLinearMap ((Sc C).symm : c.V mult →ₗ[ℝ] c.V mult)‖
  have hclosed : IsClosed (Γ : Set (c.V mult)) := by
    haveI : DiscreteTopology Γ.toAddSubgroup := inferInstanceAs (DiscreteTopology Γ)
    show IsClosed (Γ.toAddSubgroup : Set (c.V mult))
    exact AddSubgroup.isClosed_of_discrete
  refine (Metric.finite_isBounded_inter_isClosed (K := Metric.closedBall (0 : c.V mult) (κS * ρ))
    (s := (Γ : Set (c.V mult))) DiscreteTopology.isDiscrete Metric.isBounded_closedBall hclosed).subset ?_
  rintro u ⟨hu, hρu⟩
  refine ⟨?_, hu⟩
  rw [mem_closedBall_zero_iff]
  have h1 := (LinearMap.toContinuousLinearMap ((Sc C).symm : c.V mult →ₗ[ℝ] c.V mult)).le_opNorm (Sc C u)
  simp only [LinearMap.coe_toContinuousLinearMap', LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply] at h1
  exact h1.trans (mul_le_mul_of_nonneg_left hρu (ContinuousLinearMap.opNorm_nonneg _))

lemma family_bounds [DiscreteTopology Γ] [IsZLattice ℝ Γ] (hmult : ∀ i, 2 ≤ mult i) {ρ ε : ℝ}
    {K : NNReal}
    (hbad : ∀ u ∈ Γ, ‖Sc C u‖ ≤ ρ → ∀ i, c.cproj mult i (u : c.E mult) ≠ 0 →
      ∃ κ, red c mult C.ℓ R.N C.θ ((R.T.symm u : c.V mult) : c.E mult) ⟨i, κ⟩ ≠ 0)
    (b0 : ∀ S : Finset c.Comp, Basis (Fin (finrank ℝ (c.VS mult S))) ℝ (c.VS mult S))
    (hb0 : ∀ S, Submodule.span ℤ (Set.range (b0 S)) = secLat c mult Γ S)
    {ιΓ : Type*} [Fintype ιΓ] (bΓ : Basis ιΓ ℝ (c.V mult)) (hbΓ : Submodule.span ℤ (Set.range bΓ) = Γ)
    (hsmallS : ∑ S ∈ Finset.univ.filter (fun S : Finset c.Comp => S.Nonempty ∧ S ≠ Finset.univ),
      K * (∑ k, ‖scS c mult S (lamL c mult C.ℓ) (fun i => (lamL_pos C.hℓ.pos i).ne') (b0 S k)‖) *
        (MeasureTheory.volume (Metric.closedBall (0 : c.VS mult S) (ρ +
          ∑ k, ‖scS c mult S (lamL c mult C.ℓ) (fun i => (lamL_pos C.hℓ.pos i).ne') (b0 S k)‖))).toReal /
        c.secCovol mult Γ S ≤ ε)
    (hsmallF : K * (∑ k, ‖Sc C (bΓ k)‖) *
        (MeasureTheory.volume (Metric.closedBall (0 : c.V mult) (ρ + ∑ k, ‖Sc C (bΓ k)‖))).toReal /
        ZLattice.covolume Γ ≤ ε)
    (φ : c.V mult → ℝ) (hφ0 : ∀ v, 0 ≤ φ v) (hφK : LipschitzWith K φ) (hφρ : ∀ v, ρ < ‖v‖ → φ v = 0) :
    (∑ ω : Om C, ∑ᶠ v ∈ (LG C ω : Set (c.V mult)) ∩ c.full mult, φ v) ≤
        Fintype.card (Om C) * ((∫ x, φ x) / ZLattice.covolume Γ + ε) ∧
      (∑ ω : Om C, ∑ᶠ v ∈ (LG C ω : Set (c.V mult)) ∩ {v | v ≠ 0 ∧ v ∉ c.full mult}, φ v) ≤
        Fintype.card (Om C) * ((∑ S ∈ Finset.univ.filter (fun S : Finset c.Comp => S.Nonempty ∧ S ≠ Finset.univ),
          (∫ x : c.VS mult S, φ x) / c.secCovol mult Γ S) + ε) := by
  classical
  obtain ⟨F, hF⟩ : ∃ F : Finset (c.V mult), ∀ u, u ∈ F ↔ u ∈ Γ ∧ ‖Sc C u‖ ≤ ρ :=
    ⟨(finite_short C ρ).toFinset, fun u => by simp⟩
  have hΩ0 : (0 : ℝ) ≤ Fintype.card (Om C) := Nat.cast_nonneg _
  have hΓpos := ZLattice.covolume_pos Γ MeasureTheory.volume
  have hφS0 : ∀ u, 0 ≤ φ (Sc C u) := fun u => hφ0 _
  constructor
  · have h1 : ∀ ω : Om C, ∑ᶠ v ∈ (LG C ω : Set (c.V mult)) ∩ c.full mult, φ v =
        ∑ u ∈ (F.filter (fun u => supp u = Finset.univ)).filter (fun u => u ∈ kept C ω), φ (Sc C u) := by
      intro ω
      have := finsum_LG C ω F hF hφρ (fun v => v ∈ c.full mult)
      rw [Set.setOf_mem_eq] at this
      rw [this, Finset.filter_filter]
      refine Finset.sum_congr (Finset.filter_congr (fun u _ => ?_)) (fun _ _ => rfl)
      rw [full_iff, supp_Sc]; tauto
    simp_rw [h1]
    have hA : ∀ u ∈ F.filter (fun u => supp u = Finset.univ), u ∈ Γ ∧ supp u = Finset.univ ∧
        ∀ i, c.cproj mult i (u : c.E mult) ≠ 0 →
          ∃ κ, red c mult C.ℓ R.N C.θ ((R.T.symm u : c.V mult) : c.E mult) ⟨i, κ⟩ ≠ 0 := by
      intro u hu
      rw [Finset.mem_filter, hF] at hu
      exact ⟨hu.1.1, hu.2, hbad u hu.1.1 hu.1.2⟩
    have h2 := sum_omega_le C _ _ hA (fun u => φ (Sc C u)) hφS0
    have h3 := riemann_full C hmult bΓ hbΓ (F.filter (fun u => supp u = Finset.univ))
      (fun u hu => (hA u hu).1) hφ0 hφK hφρ
    rw [Finset.card_univ] at h2
    set s := ∑ u ∈ F.filter (fun u => supp u = Finset.univ), φ (Sc C u)
    set x := ((C.ℓ : ℝ)⁻¹) ^ Fintype.card c.Comp
    have hx : 0 < x := by have := C.hℓ.pos; positivity
    set e := K * (∑ k, ‖Sc C (bΓ k)‖) *
        (MeasureTheory.volume (Metric.closedBall (0 : c.V mult) (ρ + ∑ k, ‖Sc C (bΓ k)‖))).toReal
    have h4 : x * s ≤ (∫ x, φ x) / ZLattice.covolume Γ + ε := by
      have : x * s ≤ ((∫ x, φ x) + e) / ZLattice.covolume Γ := by
        rw [le_div_iff₀ hΓpos]; nlinarith
      rw [add_div] at this
      linarith
    calc _ ≤ Fintype.card (Om C) * x * s := h2
      _ = Fintype.card (Om C) * (x * s) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h4 hΩ0
  · set Aset := Finset.univ.filter (fun S : Finset c.Comp => S.Nonempty ∧ S ≠ Finset.univ) with hAset
    have h1 : ∀ ω : Om C, ∑ᶠ v ∈ (LG C ω : Set (c.V mult)) ∩ {v | v ≠ 0 ∧ v ∉ c.full mult}, φ v =
        ∑ S ∈ Aset, ∑ u ∈ (F.filter (fun u => supp u = S)).filter (fun u => u ∈ kept C ω), φ (Sc C u) := by
      intro ω
      rw [finsum_LG C ω F hF hφρ (fun v => v ≠ 0 ∧ v ∉ c.full mult)]
      rw [← Finset.sum_fiberwise_of_maps_to (t := Aset) (g := supp)]
      · refine Finset.sum_congr rfl (fun S hS => Finset.sum_congr ?_ (fun _ _ => rfl))
        ext u
        simp only [Finset.mem_filter]
        constructor
        · rintro ⟨⟨hF', hk, _⟩, hS'⟩; exact ⟨⟨hF', hS'⟩, hk⟩
        · rintro ⟨⟨hF', hS'⟩, hk⟩
          refine ⟨⟨hF', hk, ?_⟩, hS'⟩
          rw [ne_zero_iff, full_iff, supp_Sc, hS']
          exact (Finset.mem_filter.1 hS).2
      · intro u hu
        rw [Finset.mem_filter] at hu
        obtain ⟨_, _, hne, hnf⟩ := hu
        rw [ne_zero_iff, supp_Sc] at hne
        rw [full_iff, supp_Sc] at hnf
        exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hne, hnf⟩
    simp_rw [h1]
    rw [Finset.sum_comm]
    have hS : ∀ S ∈ Aset, ∑ ω : Om C, ∑ u ∈ (F.filter (fun u => supp u = S)).filter
        (fun u => u ∈ kept C ω), φ (Sc C u) ≤
        Fintype.card (Om C) * (((∫ x : c.VS mult S, φ x) +
          K * (∑ k, ‖scS c mult S (lamL c mult C.ℓ) (fun i => (lamL_pos C.hℓ.pos i).ne') (b0 S k)‖) *
          (MeasureTheory.volume (Metric.closedBall (0 : c.VS mult S) (ρ +
            ∑ k, ‖scS c mult S (lamL c mult C.ℓ) (fun i => (lamL_pos C.hℓ.pos i).ne') (b0 S k)‖))).toReal) /
          c.secCovol mult Γ S) := by
      intro S _
      have hA : ∀ u ∈ F.filter (fun u => supp u = S), u ∈ Γ ∧ supp u = S ∧
          ∀ i, c.cproj mult i (u : c.E mult) ≠ 0 →
            ∃ κ, red c mult C.ℓ R.N C.θ ((R.T.symm u : c.V mult) : c.E mult) ⟨i, κ⟩ ≠ 0 := by
        intro u hu
        rw [Finset.mem_filter, hF] at hu
        exact ⟨hu.1.1, hu.2, hbad u hu.1.1 hu.1.2⟩
      have h2 := sum_omega_le C _ _ hA (fun u => φ (Sc C u)) hφS0
      have h3 := riemann_S C hmult S (b0 S) (hb0 S) (F.filter (fun u => supp u = S))
        (fun u hu => ⟨(hA u hu).1, mem_VS_of_supp u S (hA u hu).2.1.le⟩) hφ0 hφK hφρ
      have hsec := R.secCovol_pos S
      have hx : 0 < ((C.ℓ : ℝ)⁻¹) ^ S.card := by have := C.hℓ.pos; positivity
      calc _ ≤ Fintype.card (Om C) * ((C.ℓ : ℝ)⁻¹) ^ S.card *
            ∑ u ∈ F.filter (fun u => supp u = S), φ (Sc C u) := h2
        _ = Fintype.card (Om C) * (((C.ℓ : ℝ)⁻¹) ^ S.card *
            ∑ u ∈ F.filter (fun u => supp u = S), φ (Sc C u)) := by ring
        _ ≤ _ := by
          apply mul_le_mul_of_nonneg_left _ hΩ0
          rw [le_div_iff₀ hsec]
          nlinarith
    refine (Finset.sum_le_sum hS).trans ?_
    rw [← Finset.mul_sum]
    apply mul_le_mul_of_nonneg_left _ hΩ0
    simp_rw [add_div]
    rw [Finset.sum_add_distrib]
    linarith

lemma small_errs [DiscreteTopology Γ] [IsZLattice ℝ Γ] (hmult : ∀ i, 2 ≤ mult i)
    (b0 : ∀ S : Finset c.Comp, Basis (Fin (finrank ℝ (c.VS mult S))) ℝ (c.VS mult S))
    {ιΓ : Type*} [Fintype ιΓ] (bΓ : Basis ιΓ ℝ (c.V mult)) {ρ ε : ℝ} (hρ : 0 ≤ ρ) (K : NNReal)
    (hS1 : ∀ S, (C.ℓ : ℝ) ^ (-(1 : ℝ) / (finrank ℝ (c.V mult) : ℝ)) * (∑ k, ‖b0 S k‖) ≤ 1)
    (hF1 : (C.ℓ : ℝ) ^ (-(1 : ℝ) / (finrank ℝ (c.V mult) : ℝ)) * (∑ k, ‖bΓ k‖) ≤ 1)
    (hS2 : (C.ℓ : ℝ) ^ (-(1 : ℝ) / (finrank ℝ (c.V mult) : ℝ)) * (∑ S : Finset c.Comp,
      K * (∑ k, ‖b0 S k‖) * (MeasureTheory.volume (Metric.closedBall (0 : c.VS mult S) (ρ + 1))).toReal /
        c.secCovol mult Γ S) ≤ ε)
    (hF2 : (C.ℓ : ℝ) ^ (-(1 : ℝ) / (finrank ℝ (c.V mult) : ℝ)) * (K * (∑ k, ‖bΓ k‖) *
      (MeasureTheory.volume (Metric.closedBall (0 : c.V mult) (ρ + 1))).toReal / ZLattice.covolume Γ) ≤ ε) :
    (∑ S ∈ Finset.univ.filter (fun S : Finset c.Comp => S.Nonempty ∧ S ≠ Finset.univ),
      K * (∑ k, ‖scS c mult S (lamL c mult C.ℓ) (fun i => (lamL_pos C.hℓ.pos i).ne') (b0 S k)‖) *
        (MeasureTheory.volume (Metric.closedBall (0 : c.VS mult S) (ρ +
          ∑ k, ‖scS c mult S (lamL c mult C.ℓ) (fun i => (lamL_pos C.hℓ.pos i).ne') (b0 S k)‖))).toReal /
        c.secCovol mult Γ S ≤ ε) ∧
    (K * (∑ k, ‖Sc C (bΓ k)‖) *
        (MeasureTheory.volume (Metric.closedBall (0 : c.V mult) (ρ + ∑ k, ‖Sc C (bΓ k)‖))).toReal /
        ZLattice.covolume Γ ≤ ε) := by
  set Λ := (C.ℓ : ℝ) ^ (-(1 : ℝ) / (finrank ℝ (c.V mult) : ℝ)) with hΛ
  have hΛ0 : 0 ≤ Λ := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hΓpos := ZLattice.covolume_pos Γ MeasureTheory.volume
  constructor
  · have hterm : ∀ S : Finset c.Comp,
        K * (∑ k, ‖scS c mult S (lamL c mult C.ℓ) (fun i => (lamL_pos C.hℓ.pos i).ne') (b0 S k)‖) *
          (MeasureTheory.volume (Metric.closedBall (0 : c.VS mult S) (ρ +
            ∑ k, ‖scS c mult S (lamL c mult C.ℓ) (fun i => (lamL_pos C.hℓ.pos i).ne') (b0 S k)‖))).toReal /
          c.secCovol mult Γ S ≤
        Λ * (K * (∑ k, ‖b0 S k‖) * (MeasureTheory.volume (Metric.closedBall (0 : c.VS mult S) (ρ + 1))).toReal /
          c.secCovol mult Γ S) := by
      intro S
      have hsec := R.secCovol_pos S
      have hδ : ∑ k, ‖scS c mult S (lamL c mult C.ℓ) (fun i => (lamL_pos C.hℓ.pos i).ne') (b0 S k)‖ ≤
          Λ * ∑ k, ‖b0 S k‖ := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum (fun k _ => norm_scS_le C hmult S _)
      have hδ1 := hδ.trans (hS1 S)
      have hvol : (MeasureTheory.volume (Metric.closedBall (0 : c.VS mult S) (ρ +
            ∑ k, ‖scS c mult S (lamL c mult C.ℓ) (fun i => (lamL_pos C.hℓ.pos i).ne') (b0 S k)‖))).toReal ≤
          (MeasureTheory.volume (Metric.closedBall (0 : c.VS mult S) (ρ + 1))).toReal :=
        ENNReal.toReal_mono measure_closedBall_lt_top.ne
          (MeasureTheory.measure_mono (Metric.closedBall_subset_closedBall (by linarith)))
      rw [div_le_iff₀ hsec, mul_div_assoc', div_mul_cancel₀ _ hsec.ne']
      have hv0 : 0 ≤ (MeasureTheory.volume (Metric.closedBall (0 : c.VS mult S) (ρ +
            ∑ k, ‖scS c mult S (lamL c mult C.ℓ) (fun i => (lamL_pos C.hℓ.pos i).ne') (b0 S k)‖))).toReal :=
        ENNReal.toReal_nonneg
      calc _ ≤ K * (Λ * ∑ k, ‖b0 S k‖) * (MeasureTheory.volume (Metric.closedBall (0 : c.VS mult S) (ρ + 1))).toReal := by
            gcongr
        _ = _ := by ring
    calc _ ≤ ∑ S ∈ Finset.univ.filter (fun S : Finset c.Comp => S.Nonempty ∧ S ≠ Finset.univ),
          Λ * (K * (∑ k, ‖b0 S k‖) * (MeasureTheory.volume (Metric.closedBall (0 : c.VS mult S) (ρ + 1))).toReal /
            c.secCovol mult Γ S) := Finset.sum_le_sum (fun S _ => hterm S)
      _ ≤ ∑ S : Finset c.Comp,
          Λ * (K * (∑ k, ‖b0 S k‖) * (MeasureTheory.volume (Metric.closedBall (0 : c.VS mult S) (ρ + 1))).toReal /
            c.secCovol mult Γ S) := by
          apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          intro S _ _
          have := R.secCovol_pos S
          have : 0 ≤ ∑ k, ‖b0 S k‖ := Finset.sum_nonneg (fun k _ => norm_nonneg _)
          positivity
      _ = Λ * ∑ S : Finset c.Comp, K * (∑ k, ‖b0 S k‖) *
            (MeasureTheory.volume (Metric.closedBall (0 : c.VS mult S) (ρ + 1))).toReal /
            c.secCovol mult Γ S := by rw [Finset.mul_sum]
      _ ≤ ε := hS2
  · have hδ : ∑ k, ‖Sc C (bΓ k)‖ ≤ Λ * ∑ k, ‖bΓ k‖ := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum (fun k _ => norm_Sc_le C hmult _)
    have hδ1 := hδ.trans hF1
    have hvol : (MeasureTheory.volume (Metric.closedBall (0 : c.V mult) (ρ + ∑ k, ‖Sc C (bΓ k)‖))).toReal ≤
        (MeasureTheory.volume (Metric.closedBall (0 : c.V mult) (ρ + 1))).toReal :=
      ENNReal.toReal_mono measure_closedBall_lt_top.ne
        (MeasureTheory.measure_mono (Metric.closedBall_subset_closedBall (by linarith)))
    refine le_trans ?_ hF2
    rw [mul_div_assoc']
    apply div_le_div_of_nonneg_right _ hΓpos.le
    have hv0 : 0 ≤ (MeasureTheory.volume (Metric.closedBall (0 : c.V mult) (ρ + ∑ k, ‖Sc C (bΓ k)‖))).toReal :=
      ENNReal.toReal_nonneg
    calc _ ≤ K * (Λ * ∑ k, ‖bΓ k‖) * (MeasureTheory.volume (Metric.closedBall (0 : c.V mult) (ρ + 1))).toReal := by
          gcongr
      _ = _ := by ring

/-! ### the averaging hypothesis -/

theorem avgHyp_main (hmult : ∀ i, 2 ≤ mult i) [DiscreteTopology Γ] [IsZLattice ℝ Γ]
    (hrat : c.IsRatLattice mult Γ)
    (hcov : ZLattice.covolume Γ = finrank ℝ (c.V mult) * vball (finrank ℝ (c.V mult)))
    (hprop : ∑ S ∈ Finset.univ.filter (fun S : Finset c.Comp => S.Nonempty ∧ S ≠ Finset.univ),
        vball (c.dS mult S) / c.secCovol mult Γ S ≤ 1 / (8 * (finrank ℝ (c.V mult) : ℝ) ^ 2)) :
    AvgHyp (Multiplicative c.Grp) (c.actV mult) (c.full mult) := by
  obtain ⟨Γr, N, T, hN, hZ, hZ', hG, hTG, hTc, hΓ⟩ := hrat
  let R : RatData c mult Γ := ⟨Γr, N, T, hN, hZ, hZ', hG, hTG, hTc, hΓ⟩
  refine ⟨{S : Finset c.Comp // S.Nonempty ∧ S ≠ Finset.univ},
    Subtype.fintype (fun S : Finset c.Comp => S.Nonempty ∧ S ≠ Finset.univ),
    fun α => c.VS mult α.1, fun α => c.secCovol mult Γ α.1,
    fun α => R.secCovol_pos α.1, fun α => ?_, ?_, ?_⟩
  · rw [finrank_VS]; exact dS_pos c mult hmult α.1 α.2.1
  · simp_rw [finrank_VS]
    rw [← Finset.sum_subtype (Finset.univ.filter (fun S : Finset c.Comp => S.Nonempty ∧ S ≠ Finset.univ))
      (fun S => by simp) (fun S => vball (c.dS mult S) / c.secCovol mult Γ S)]
    exact hprop
  intro ρ ε hρ hε K
  have hd : 0 < finrank ℝ (c.V mult) := by
    rw [finrank_V_eq]; exact dS_pos c mult hmult _ Finset.univ_nonempty
  have hdR : (0 : ℝ) < finrank ℝ (c.V mult) := by exact_mod_cast hd
  -- operator norm of T⁻¹
  obtain ⟨κT, hκT0, hκT⟩ : ∃ κT : ℝ, 0 ≤ κT ∧ ∀ y : c.V mult, ‖R.T.symm y‖ ≤ κT * ‖y‖ :=
    ⟨_, ContinuousLinearMap.opNorm_nonneg _, fun y =>
      (LinearMap.toContinuousLinearMap (R.T.symm : c.V mult →ₗ[ℝ] c.V mult)).le_opNorm y⟩
  -- bases of the sections and of Γ
  have hb0 : ∀ S : Finset c.Comp, ∃ b : Basis (Fin (finrank ℝ (c.VS mult S))) ℝ (c.VS mult S),
      Submodule.span ℤ (Set.range b) = secLat c mult Γ S := by
    intro S
    haveI := secLat_discrete (c := c) (mult := mult) (Γ := Γ) S
    haveI := R.secLat_isZLattice S
    let b := (Module.Free.chooseBasis ℤ (secLat c mult Γ S)).ofZLatticeBasis ℝ (secLat c mult Γ S)
    refine ⟨b.reindex (Fintype.equivFinOfCardEq (Module.finrank_eq_card_basis b).symm), ?_⟩
    rw [Basis.range_reindex]
    exact (Module.Free.chooseBasis ℤ (secLat c mult Γ S)).ofZLatticeBasis_span ℝ (secLat c mult Γ S)
  choose b0 hb0 using hb0
  obtain ⟨bΓ, hbΓ⟩ : ∃ b : Basis (Module.Free.ChooseBasisIndex ℤ Γ) ℝ (c.V mult),
      Submodule.span ℤ (Set.range b) = Γ :=
    ⟨_, (Module.Free.chooseBasis ℤ Γ).ofZLatticeBasis_span ℝ Γ⟩
  -- constants
  obtain ⟨Bsum, hBsum⟩ : ∃ x : ℝ, x = ∑ S : Finset c.Comp, ∑ k, ‖b0 S k‖ := ⟨_, rfl⟩
  obtain ⟨BΓ, hBΓ⟩ : ∃ x : ℝ, x = ∑ k, ‖bΓ k‖ := ⟨_, rfl⟩
  obtain ⟨C1, hC1⟩ : ∃ x : ℝ, x = ∑ S : Finset c.Comp,
      K * (∑ k, ‖b0 S k‖) * (MeasureTheory.volume (Metric.closedBall (0 : c.VS mult S) (ρ + 1))).toReal /
        c.secCovol mult Γ S := ⟨_, rfl⟩
  obtain ⟨C2, hC2⟩ : ∃ x : ℝ, x = K * (∑ k, ‖bΓ k‖) *
      (MeasureTheory.volume (Metric.closedBall (0 : c.V mult) (ρ + 1))).toReal / ZLattice.covolume Γ :=
    ⟨_, rfl⟩
  have hΓpos := ZLattice.covolume_pos Γ MeasureTheory.volume
  have hBs0 : ∀ S : Finset c.Comp, 0 ≤ ∑ k, ‖b0 S k‖ := fun S => Finset.sum_nonneg (fun k _ => norm_nonneg _)
  have hBsum0 : 0 ≤ Bsum := hBsum ▸ Finset.sum_nonneg (fun S _ => hBs0 S)
  have hBΓ0 : 0 ≤ BΓ := hBΓ ▸ Finset.sum_nonneg (fun k _ => norm_nonneg _)
  have hC10 : 0 ≤ C1 := hC1 ▸ Finset.sum_nonneg (fun S _ => div_nonneg
    (mul_nonneg (mul_nonneg K.coe_nonneg (hBs0 S)) ENNReal.toReal_nonneg) (R.secCovol_pos S).le)
  have hC20 : 0 ≤ C2 := hC2 ▸ div_nonneg (mul_nonneg (mul_nonneg K.coe_nonneg
    (Finset.sum_nonneg (fun k _ => norm_nonneg _))) ENNReal.toReal_nonneg) hΓpos.le
  obtain ⟨η, hη⟩ : ∃ η : ℝ, η = min (min (1 / (Bsum + 1)) (1 / (BΓ + 1))) (min (ε / (C1 + 1)) (ε / (C2 + 1))) :=
    ⟨_, rfl⟩
  have hη0 : 0 < η := by
    rw [hη]
    refine lt_min (lt_min (div_pos one_pos (by linarith)) (div_pos one_pos (by linarith)))
      (lt_min (div_pos hε (by linarith)) (div_pos hε (by linarith)))
  obtain ⟨Amax, hAmax⟩ : ∃ n : ℕ, n = ∏ j, c.p j := ⟨_, rfl⟩
  obtain ⟨Bq, hBq⟩ : ∃ x : ℝ, x = (N : ℝ) * (Fintype.card c.Pt : ℝ) * (κT + 1) * (ρ + 1) := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ x : ℝ, x = (Bq ^ Amax) ^ 2 := ⟨_, rfl⟩
  -- the prime
  have hev : ∀ᶠ ℓ : ℕ in Filter.atTop, (ℓ : ℝ) ^ (-(1 : ℝ) / (finrank ℝ (c.V mult) : ℝ)) < η := by
    have h1 : Filter.Tendsto (fun x : ℝ => x ^ (-(1 : ℝ) / (finrank ℝ (c.V mult) : ℝ))) Filter.atTop
        (nhds 0) := by
      have := tendsto_rpow_neg_atTop (y := 1 / (finrank ℝ (c.V mult) : ℝ)) (by positivity)
      simpa [neg_div] using this
    exact (h1.comp tendsto_natCast_atTop_atTop).eventually (gt_mem_nhds hη0)
  obtain ⟨L0, hL0⟩ := Filter.eventually_atTop.1 hev
  have hP0 : Amax ≠ 0 := hAmax ▸ Finset.prod_ne_zero_iff.2 (fun j _ => (c.prime j).ne_zero)
  obtain ⟨ℓ, hℓp, hℓgt, hℓmod⟩ := Nat.exists_prime_gt_modEq_one (L0 + ⌈Q⌉₊ + N + Amax) hP0
  haveI : Fact ℓ.Prime := ⟨hℓp⟩
  have hℓL0 : L0 ≤ ℓ := by omega
  have hℓQ : Q < ℓ := lt_of_le_of_lt (Nat.le_ceil Q) (by exact_mod_cast (show ⌈Q⌉₊ < ℓ by omega))
  have hNℓ : N < ℓ := by omega
  have hpℓ : ∀ j, c.p j < ℓ := fun j => lt_of_le_of_lt
    (hAmax ▸ Finset.single_le_prod' (fun j _ => (c.prime j).one_lt.le) (Finset.mem_univ j)) (by omega)
  have hP0dvd : Amax ∣ ℓ - 1 := (Nat.modEq_iff_dvd' hℓp.one_lt.le).1 hℓmod.symm
  have hdvd : ∀ i, AvgNT.mJ c.p (ntr c i) ∣ ℓ - 1 := by
    intro i
    refine dvd_trans ?_ hP0dvd
    rw [hAmax]
    exact Finset.prod_dvd_prod_of_subset _ _ _ (Finset.subset_univ _)
  choose θ hθ using fun i => exists_prim ℓ (AvgNT.mJ c.p (ntr c i)) (hdvd i)
  let C : Choice R := ⟨ℓ, hℓp, θ, hθ, hNℓ, hpℓ⟩
  have hΛ : (C.ℓ : ℝ) ^ (-(1 : ℝ) / (finrank ℝ (c.V mult) : ℝ)) < η := hL0 ℓ hℓL0
  have hΛ0 : 0 ≤ (C.ℓ : ℝ) ^ (-(1 : ℝ) / (finrank ℝ (c.V mult) : ℝ)) :=
    Real.rpow_nonneg (Nat.cast_nonneg _) _
  -- no bad blocks for short vectors
  have hbad : ∀ u ∈ Γ, ‖Sc C u‖ ≤ ρ → ∀ i, c.cproj mult i (u : c.E mult) ≠ 0 →
      ∃ κ, red c mult C.ℓ R.N C.θ ((R.T.symm u : c.V mult) : c.E mult) ⟨i, κ⟩ ≠ 0 := by
    intro u hu hρu i hi
    refine red_short C hmult κT hκT0 hκT ρ hρ.le (fun i => ?_) u hu hρu i hi
    have hP1 : (1 : ℝ) ≤ (Fintype.card c.Pt : ℝ) := by exact_mod_cast Fintype.card_pos
    have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
    have hB1 : 1 ≤ Bq := by
      rw [hBq]
      have h1 : (1 : ℝ) ≤ κT + 1 := by linarith
      have h2 : (1 : ℝ) ≤ ρ + 1 := by linarith
      calc (1 : ℝ) = 1 * 1 * 1 * 1 := by ring
        _ ≤ _ := by gcongr
    have hQ' : ((N * (Fintype.card c.Pt : ℝ) * (κT + 1) * (ρ + 1)) ^ Amax) ^ 2 < (C.ℓ : ℝ) := by
      rw [← hBq, ← hQ]; exact hℓQ
    exact hbig_of (by positivity) (by positivity) hκT0 hρ.le (by exact_mod_cast hℓp.one_lt.le)
      (adim_pos c i) (hAmax ▸ adim_le_prod c i) (hmult i) (hBq ▸ hB1) hQ'
  -- smallness of the Riemann errors
  have hη1 : (C.ℓ : ℝ) ^ (-(1 : ℝ) / (finrank ℝ (c.V mult) : ℝ)) ≤ 1 / (Bsum + 1) :=
    hΛ.le.trans (hη ▸ (min_le_left _ _).trans (min_le_left _ _))
  have hη2 : (C.ℓ : ℝ) ^ (-(1 : ℝ) / (finrank ℝ (c.V mult) : ℝ)) ≤ 1 / (BΓ + 1) :=
    hΛ.le.trans (hη ▸ (min_le_left _ _).trans (min_le_right _ _))
  have hη3 : (C.ℓ : ℝ) ^ (-(1 : ℝ) / (finrank ℝ (c.V mult) : ℝ)) ≤ ε / (C1 + 1) :=
    hΛ.le.trans (hη ▸ (min_le_right _ _).trans (min_le_left _ _))
  have hη4 : (C.ℓ : ℝ) ^ (-(1 : ℝ) / (finrank ℝ (c.V mult) : ℝ)) ≤ ε / (C2 + 1) :=
    hΛ.le.trans (hη ▸ (min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨hsmallS, hsmallF⟩ := small_errs C hmult b0 bΓ (ε := ε) hρ.le K
    (fun S => by
      have h1 : ∑ k, ‖b0 S k‖ ≤ Bsum := hBsum ▸ Finset.single_le_sum (f := fun S => ∑ k, ‖b0 S k‖)
        (fun S _ => hBs0 S) (Finset.mem_univ S)
      rw [le_div_iff₀ (by linarith)] at hη1
      nlinarith [hBs0 S])
    (by
      rw [le_div_iff₀ (by linarith)] at hη2
      rw [← hBΓ]; nlinarith)
    (by
      rw [le_div_iff₀ (by linarith)] at hη3
      rw [← hC1]; nlinarith)
    (by
      rw [le_div_iff₀ (by linarith)] at hη4
      rw [← hC2]; nlinarith)
  -- the family
  refine ⟨Om C, inferInstance, Om_nonempty C hmult, LG C, fun ω => (LG_props C hmult ω).1,
    fun ω => (LG_props C hmult ω).2.trans hcov, fun ω g v hv => LG_act C ω g v hv, ?_⟩
  intro φ hφ0 hφK hφρ
  obtain ⟨hfull, hnf⟩ := family_bounds C hmult hbad b0 hb0 bΓ hbΓ hsmallS hsmallF φ hφ0 hφK hφρ
  refine ⟨?_, ?_⟩
  · rw [hcov] at hfull; exact hfull
  · rw [Finset.sum_subtype (p := fun S : Finset c.Comp => S.Nonempty ∧ S ≠ Finset.univ)
      (Finset.univ.filter (fun S : Finset c.Comp => S.Nonempty ∧ S ≠ Finset.univ))
      (fun S => by simp) (fun S => (∫ x : c.VS mult S, φ x) / c.secCovol mult Γ S)] at hnf
    exact hnf

end AvgAux
end X
end SpherePack
