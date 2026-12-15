import SpherePack.CommAuxX

/-!
# The deformation family and free orbits (§2; end of the proof of Lemma 8.2)

Deformations: traceless symmetric matrices on the multiplicity space of the all-trivial component
(`G` acts trivially there), normalised for `tr(HK)`: `m ≥ r₀(r₀+1)/2 - 1 ≥ r₀²/4`
(end of the proof of Lemma 8.2).
The off-diagonal ones `(E_{κκ'} + E_{κ'κ})/√2` already give `m = r₀(r₀-1)/2 ≥ r₀²/4` (`r₀ ≥ 2`).

Free orbits: if `a ≠ 0` fixes `v` then on a component with a single non-trivial prime `j` and a line `ℓ` with
`lin ℓ (a j) ≠ 0`, `v` is invariant under a non-zero translation of the sum-zero variable `t_j`, hence zero;
`a • v = -v` forces `2a = 0`, so `a = 0` (all `p_j` odd).
-/

open Module Real
noncomputable section
namespace SpherePack
namespace X
namespace Config
variable (c : Config)

theorem deform_exists (mult : c.Comp → ℕ) (h0 : 2 ≤ mult c.allTriv) :
    ∃ (m : ℕ) (H : Fin m → c.V mult →ₗ[ℝ] c.V mult), IsDeformFamily H ∧
      (∀ k (a : Multiplicative c.Grp) v, H k (c.actV mult a v) = c.actV mult a (H k v)) ∧
      (mult c.allTriv : ℝ) ^ 2 / 4 ≤ m := by
  let e := Fintype.equivFin {z : Sym2 (Fin (mult c.allTriv)) // ¬ z.IsDiag}
  refine ⟨Fintype.card {z : Sym2 (Fin (mult c.allTriv)) // ¬ z.IsDiag},
    fun k => c.lift mult (Matrix.toLin' (Amat (e.symm k).1)), ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · intro k
    exact c.lift_symm mult _ (Amat_dot _)
  · intro k
    rw [trace_lift, trace_toLin', trace_Amat _ (e.symm k).2]
  · intro k l
    rw [lift_comp, ← Matrix.toLin'_mul, trace_lift, trace_toLin',
      trace_Amat_mul _ _ (e.symm k).2]
    by_cases hkl : k = l
    · subst hkl
      simp
    · rw [ite_eq_right (fun h => hkl (e.symm.injective (Subtype.ext h))), ite_eq_right hkl]
  · intro k a v
    exact c.lift_act mult _ a v
  · rw [Sym2.card_subtype_not_diag, Fintype.card_fin, Nat.cast_choose_two]
    have h2 : (2 : ℝ) ≤ mult c.allTriv := by exact_mod_cast h0
    nlinarith

theorem full_props (mult : c.Comp → ℕ) :
    (∀ v ∈ c.full mult, ∀ a, c.actV mult a v ∈ c.full mult) ∧ (∀ v ∈ c.full mult, -v ∈ c.full mult) ∧
    ∀ v ∈ c.full mult, Function.Injective
      (fun q : Multiplicative c.Grp × Bool => (if q.2 then (-1 : ℝ) else 1) • c.actV mult q.1 v) := by
  refine ⟨?_, ?_, ?_⟩
  · intro v hv a
    rw [mem_full_iff'] at hv ⊢
    intro i hi
    apply hv i
    refine PiLp.ext fun x => ?_
    have := congrArg (fun F : c.E mult => F (c.perm mult (Multiplicative.toAdd a) x)) hi
    simp only [cproj_apply', actV_coe, Equiv.symm_apply_apply, perm_fst'] at this
    simpa [cproj_apply'] using this
  · intro v hv
    rw [mem_full_iff'] at hv ⊢
    intro i
    rw [Submodule.coe_neg, map_neg, neg_ne_zero]
    exact hv i
  · intro v hv
    have hmul : ∀ x y (w : c.V mult), c.actV mult (x * y) w = c.actV mult x (c.actV mult y w) := by
      intro x y w
      rw [map_mul, LinearIsometryEquiv.coe_mul, Function.comp_apply]
    have hone : ∀ w : c.V mult, c.actV mult 1 w = w := by
      intro w
      rw [map_one]
      rfl
    have key : ∀ b : Multiplicative c.Grp, c.actV mult b v = v → b = 1 := by
      intro b hb
      apply toAdd_eq_zero.1
      apply c.fixed_full v hv
      intro x
      have := congrArg (fun w : c.V mult => (w : c.E mult) x) hb
      simpa only [actV_coe] using this
    have hv0 : v ≠ 0 := by
      intro h0
      apply (c.mem_full_iff'.1 hv) c.allTriv
      rw [h0, Submodule.coe_zero, map_zero]
    have hneg : ∀ b : Multiplicative c.Grp, c.actV mult b v = -v → False := by
      intro b hb
      have h2 : c.actV mult (b * b) v = v := by
        rw [hmul, hb, map_neg, hb, neg_neg]
      have h4 : b = 1 := by
        have h3 := key _ h2
        apply toAdd_eq_zero.1
        apply c.grp_two_torsion
        rw [← toAdd_mul, h3, toAdd_one]
      rw [h4, hone] at hb
      apply hv0
      have h5 : (2 : ℝ) • v = 0 := by
        rw [two_smul]
        nth_rewrite 2 [hb]
        exact add_neg_cancel v
      exact (smul_eq_zero.1 h5).resolve_left two_ne_zero
    rintro ⟨a₁, s₁⟩ ⟨a₂, s₂⟩ hq
    simp only at hq
    have hq2 := congrArg (c.actV mult a₂⁻¹) hq
    simp only [map_smul, ← hmul, inv_mul_cancel, hone] at hq2
    cases s₁ <;> cases s₂
    · simp only [Bool.false_eq_true, ite_false, one_smul] at hq2
      have := key _ hq2
      rw [inv_mul_eq_one] at this
      rw [this]
    · simp only [Bool.false_eq_true, ite_false, ite_true, one_smul, neg_smul] at hq2
      exact (hneg _ hq2).elim
    · simp only [Bool.false_eq_true, ite_false, ite_true, one_smul, neg_smul] at hq2
      exact (hneg _ (neg_eq_iff_eq_neg.1 hq2)).elim
    · simp only [ite_true, neg_smul, one_smul, neg_inj] at hq2
      have := key _ hq2
      rw [inv_mul_eq_one] at this
      rw [this]

end Config
end X
end SpherePack
