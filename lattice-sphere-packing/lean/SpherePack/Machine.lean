import SpherePack.Shell
import SpherePack.Net
import SpherePack.MachCore

/-!
# The ellipsoid machine (§3 of the paper, abstracted from the lattice construction)

Input: a `d`-dimensional real inner product space `V` with an isometric action of a finite group
`G`, a deformation family `H` (`IsDeformFamily`, commuting with `G`) of dimension `m`, a
`G`- and `(-1)`-stable set `full` of vectors with free `G × {±1}` orbits, and a lattice-averaging
hypothesis `AvgHyp`. Output: a lattice with minimum `≥ 1` and covolume `≤ e^9 v_d / (m |G|)`.
Constraints: one per `full` orbit in the shell, one per non-`full` vector in the shell, and the operator-norm
constraints from a `1/4`-net; `s = log(m d N/2) - 4`, `N = 2|G|`. The deformation is chosen by
Lemma 3.1 (`polytope_max`) and the cost of the shell is bounded by Lemma 3.2 (`shell_majorant`, via
`Ell.shell_kernel`).
-/

open MeasureTheory Real Module Metric
noncomputable section
namespace SpherePack

/-- Lattice-averaging hypothesis (Lemma 2.1 and the proof of Theorem 1.2). The non-`full` vectors are
controlled by finitely many subspaces `W α` (the proper supports `V_S`) with covolumes `D α`, and
`∑_α v_{dim W α} / D α ≤ 1/(8 d²)` ((2.2)). For every radius `ρ`, error `ε` and Lipschitz constant `K` there
is a finite uniform family of `G`-invariant lattices of covolume `d v_d` whose `full` vectors and whose
other non-zero vectors satisfy the Siegel-type upper bounds for `K`-Lipschitz test functions supported in
the `ρ`-ball. -/
def AvgHyp {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] (G : Type) [Group G] (act : G →* (V ≃ₗᵢ[ℝ] V))
    (full : Set V) : Prop :=
  ∃ (A : Type) (_ : Fintype A) (Wsub : A → Submodule ℝ V) (D : A → ℝ),
    (∀ α, 0 < D α) ∧ (∀ α, 0 < finrank ℝ (Wsub α)) ∧
    (∑ α, vball (finrank ℝ (Wsub α)) / D α ≤ 1 / (8 * (finrank ℝ V : ℝ) ^ 2)) ∧
    ∀ ρ ε : ℝ, 0 < ρ → 0 < ε → ∀ K : NNReal,
      ∃ (Ω : Type) (_ : Fintype Ω) (_ : Nonempty Ω) (L : Ω → Submodule ℤ V),
        (∀ ω, ∃ (_ : DiscreteTopology (L ω)), IsZLattice ℝ (L ω)) ∧
        (∀ ω, ZLattice.covolume (L ω) = finrank ℝ V * vball (finrank ℝ V)) ∧
        (∀ ω (g : G), ∀ v ∈ L ω, act g v ∈ L ω) ∧
        ∀ φ : V → ℝ, (∀ v, 0 ≤ φ v) → LipschitzWith K φ → (∀ v, ρ < ‖v‖ → φ v = 0) →
          (∑ ω, ∑ᶠ v ∈ (L ω : Set V) ∩ full, φ v) ≤
            Fintype.card Ω * ((∫ x, φ x) / (finrank ℝ V * vball (finrank ℝ V)) + ε) ∧
          (∑ ω, ∑ᶠ v ∈ (L ω : Set V) ∩ {v | v ≠ 0 ∧ v ∉ full}, φ v) ≤
            Fintype.card Ω * ((∑ α, (∫ x : Wsub α, φ x) / D α) + ε)

namespace Mach

/-- Selection of one lattice from the averaging hypothesis (proof of Theorem 1.2): no nonzero vectors in the
closed unit ball, every finite set of `full` lattice vectors has `g`-mass at most `4 I / d`, and
every finite set of nonzero non-`full` lattice vectors has `g`-mass at most `τ₂`. -/
theorem exists_good_lattice {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    (G : Type) [Group G] (act : G →* (V ≃ₗᵢ[ℝ] V)) (full : Set V)
    (hAvg : AvgHyp G act full) (hd : 11 ≤ finrank ℝ V)
    (g : V → ℝ) (hg0 : ∀ v, 0 ≤ g v) (K : NNReal) (hgL : LipschitzWith K g)
    (hg2 : ∀ v, 2 < ‖v‖ → g v = 0)
    (I : ℝ) (hI : 0 < I) (hgI : ∫ v, g v ≤ vball (finrank ℝ V) * I)
    (hgW : ∀ W : Submodule ℝ V, 0 < finrank ℝ W →
      ∫ x : W, g x ≤ vball (finrank ℝ W) * I)
    (τ₂ : ℝ) (hτ₂ : 0 < τ₂) (hτ₂T : τ₂ ≤ 4 * I / finrank ℝ V)
    (hτ₂I : I / (4 * (finrank ℝ V : ℝ) ^ 2) ≤ τ₂ / 3) :
    ∃ L : Submodule ℤ V, ∃ (_ : DiscreteTopology L), IsZLattice ℝ L ∧
      ZLattice.covolume L = finrank ℝ V * vball (finrank ℝ V) ∧
      (∀ (g' : G), ∀ v ∈ L, act g' v ∈ L) ∧
      (∀ v ∈ L, v ≠ 0 → 1 < ‖v‖) ∧
      (∀ t : Finset V, (↑t : Set V) ⊆ (L : Set V) ∩ full →
        ∑ v ∈ t, g v ≤ 4 * I / finrank ℝ V) ∧
      (∀ t : Finset V, (↑t : Set V) ⊆ (L : Set V) ∩ {v | v ≠ 0 ∧ v ∉ full} →
        ∑ v ∈ t, g v ≤ τ₂) := by
  classical
  obtain ⟨A, _, Wsub, Dα, hDαpos, hWpos, hsumA, hAvg'⟩ := hAvg
  set d := finrank ℝ V with hd_def
  have hD : (11 : ℝ) ≤ d := by exact_mod_cast hd
  have hDpos : (0 : ℝ) < d := by linarith
  haveI : Nontrivial V := Module.nontrivial_of_finrank_pos (R := ℝ) (show 0 < finrank ℝ V by omega)
  have hvb : 0 < vball d := vball_pos d
  set T := 4 * I / d with hT
  have hTpos : 0 < T := by positivity
  have he : Real.exp 1 ≤ d / 4 := by linarith [Real.exp_one_lt_d9]
  have hTe : T * Real.exp 1 ≤ I := by
    calc T * Real.exp 1 ≤ T * (d / 4) := by gcongr
      _ = I := by rw [hT]; field_simp
  -- the bump function and the test function
  set h : V → ℝ := bump (d : ℝ) with hh
  have hhlip : LipschitzWith (Real.toNNReal d) h := bump_lipschitz hDpos.le
  have hgc : Continuous g := hgL.continuous
  have h1d : 1 / (d : ℝ) ≤ 1 := by rw [div_le_one hDpos]; linarith
  have hhout : ∀ v : V, 2 < ‖v‖ → h v = 0 := fun v hv => bump_eq_zero hDpos (by linarith)
  set φ : V → ℝ := fun v => g v + T * h v with hφ
  have hφ0 : ∀ v, 0 ≤ φ v := fun v => add_nonneg (hg0 v) (mul_nonneg hTpos.le (bump_nonneg _ v))
  have hφL : LipschitzWith (K + Real.toNNReal (T * d)) φ := by
    apply LipschitzWith.of_dist_le_mul
    intro u w
    have h1 := hgL.dist_le_mul u w
    have h2 := hhlip.dist_le_mul u w
    rw [Real.coe_toNNReal _ hDpos.le] at h2
    rw [NNReal.coe_add, Real.coe_toNNReal _ (by positivity)]
    rw [Real.dist_eq] at h1 h2 ⊢
    calc |φ u - φ w| = |(g u - g w) + T * (h u - h w)| := by simp only [hφ]; ring_nf
      _ ≤ |g u - g w| + |T * (h u - h w)| := abs_add_le _ _
      _ = |g u - g w| + T * |h u - h w| := by rw [abs_mul, abs_of_pos hTpos]
      _ ≤ K * dist u w + T * (d * dist u w) := by gcongr
      _ = (K + T * d) * dist u w := by ring
  have hφ2 : ∀ v : V, 2 < ‖v‖ → φ v = 0 := by
    intro v hv
    simp only [hφ, hg2 v hv, hhout v hv, mul_zero, add_zero]
  -- integrals of `φ` over `V` and over the subspaces `W α`
  have hd1 : 1 ≤ d := by omega
  have hφint : ∫ v, φ v ≤ vball d * I + T * (Real.exp 1 * vball d) := by
    have hgi : Integrable g := integrable_of_vanish hgc 2 hg2
    have hhi : Integrable h := integrable_of_vanish hhlip.continuous 2 hhout
    simp only [hφ]
    rw [integral_add hgi (hhi.const_mul T), integral_const_mul]
    gcongr
    exact integral_bump_le hd1 le_rfl
  have hφW : ∀ α, ∫ x : Wsub α, φ x ≤ vball (finrank ℝ (Wsub α)) * (I + T * Real.exp 1) := by
    intro α
    haveI : Nontrivial (Wsub α) := Module.nontrivial_of_finrank_pos (R := ℝ) (hWpos α)
    have hgWi : Integrable (fun x : Wsub α => g x) :=
      integrable_of_vanish (hgc.comp continuous_subtype_val) 2 (fun x hx => hg2 x hx)
    have hhW : (fun x : Wsub α => h x) = fun x : Wsub α => bump (d : ℝ) x := rfl
    have hhWi : Integrable (fun x : Wsub α => h x) := by
      rw [hhW]
      exact integrable_of_vanish (bump_lipschitz hDpos.le).continuous 2
        (fun x hx => bump_eq_zero hDpos (by linarith))
    have hdimW : finrank ℝ (Wsub α) ≤ d := Submodule.finrank_le _
    have hvbW := vball_pos (finrank ℝ (Wsub α))
    calc ∫ x : Wsub α, φ x = (∫ x : Wsub α, g x) + T * ∫ x : Wsub α, h x := by
          simp only [hφ]
          rw [integral_add hgWi (hhWi.const_mul T), integral_const_mul]
      _ ≤ vball (finrank ℝ (Wsub α)) * I + T * (Real.exp 1 * vball (finrank ℝ (Wsub α))) := by
          gcongr
          · exact hgW _ (hWpos α)
          · rw [hhW]; exact integral_bump_le hd1 hdimW
      _ = vball (finrank ℝ (Wsub α)) * (I + T * Real.exp 1) := by ring
  have hφA : ∑ α, (∫ x : Wsub α, φ x) / Dα α ≤ I / (4 * (d : ℝ) ^ 2) := by
    calc ∑ α, (∫ x : Wsub α, φ x) / Dα α
        ≤ ∑ α, vball (finrank ℝ (Wsub α)) * (I + T * Real.exp 1) / Dα α :=
          Finset.sum_le_sum fun α _ => div_le_div_of_nonneg_right (hφW α) (hDαpos α).le
      _ = (I + T * Real.exp 1) * ∑ α, vball (finrank ℝ (Wsub α)) / Dα α := by
          rw [Finset.mul_sum]; congr 1; ext α; ring
      _ ≤ (I + T * Real.exp 1) * (1 / (8 * (d : ℝ) ^ 2)) := by
          gcongr
      _ ≤ (2 * I) * (1 / (8 * (d : ℝ) ^ 2)) := by gcongr; linarith
      _ = I / (4 * (d : ℝ) ^ 2) := by field_simp; ring
  -- apply the averaging hypothesis
  have hε : 0 < τ₂ / 16 := by positivity
  obtain ⟨Ω, _, _, L, hLZ, hcov, hLG, hY⟩ :=
    hAvg' 2 (τ₂ / 16) (by norm_num) hε (K + Real.toNNReal (T * d))
  obtain ⟨hYf, hYn⟩ := hY φ hφ0 hφL hφ2
  have hΩ : (0 : ℝ) < Fintype.card Ω := by exact_mod_cast Fintype.card_pos
  obtain ⟨Xω, hXω⟩ : ∃ X : Ω → ℝ, X = fun ω => ∑ᶠ v ∈ (L ω : Set V) ∩ full, φ v := ⟨_, rfl⟩
  obtain ⟨Yω, hYω⟩ : ∃ Y : Ω → ℝ,
      Y = fun ω => ∑ᶠ v ∈ (L ω : Set V) ∩ {v | v ≠ 0 ∧ v ∉ full}, φ v := ⟨_, rfl⟩
  have hXnn : ∀ ω, 0 ≤ Xω ω := fun ω => by
    rw [hXω]; exact finsum_nonneg fun v => finsum_nonneg fun _ => hφ0 v
  have hYnn : ∀ ω, 0 ≤ Yω ω := fun ω => by
    rw [hYω]; exact finsum_nonneg fun v => finsum_nonneg fun _ => hφ0 v
  have hsum : ∑ ω, (Xω ω / T + Yω ω / τ₂) < ∑ _ω : Ω, (1 : ℝ) := by
    rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_div, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, mul_one]
    have h1 : (∑ ω, Xω ω) / T ≤ Fintype.card Ω * (9 / 16) := by
      rw [div_le_iff₀ hTpos]
      have hb : (∫ x, φ x) / (d * vball d) + τ₂ / 16 ≤ 9 / 16 * T := by
        rw [div_add' _ _ _ (by positivity), div_le_iff₀ (by positivity)]
        have hI' : I = T * d / 4 := by rw [hT]; field_simp
        have h4 : vball d * I + T * (Real.exp 1 * vball d) ≤
            vball d * (T * d / 4) + T * (d / 4 * vball d) := by
          rw [hI']; gcongr
        have h5 : τ₂ / 16 * (d * vball d) ≤ T / 16 * (d * vball d) := by gcongr
        have h6 : vball d * (T * d / 4) + T * (d / 4 * vball d) = T * (d * vball d) / 2 := by ring
        linarith [hφint]
      calc ∑ ω, Xω ω ≤ Fintype.card Ω * ((∫ x, φ x) / (d * vball d) + τ₂ / 16) := by
            rw [hXω]; exact hYf
        _ ≤ Fintype.card Ω * (9 / 16 * T) := by gcongr
        _ = _ := by ring
    have h2 : (∑ ω, Yω ω) / τ₂ ≤ Fintype.card Ω * (19 / 48) := by
      rw [div_le_iff₀ hτ₂]
      calc ∑ ω, Yω ω ≤ Fintype.card Ω * ((∑ α, (∫ x : Wsub α, φ x) / Dα α) + τ₂ / 16) := by
            rw [hYω]; exact hYn
        _ ≤ Fintype.card Ω * (τ₂ / 3 + τ₂ / 16) := by gcongr; linarith
        _ = _ := by ring
    linarith
  obtain ⟨ω, -, hω⟩ := Finset.exists_lt_of_sum_lt hsum
  obtain ⟨hDisc, hZL⟩ := hLZ ω
  have hXT : 0 ≤ Xω ω / T := div_nonneg (hXnn ω) hTpos.le
  have hYT : 0 ≤ Yω ω / τ₂ := div_nonneg (hYnn ω) hτ₂.le
  have hXlt : Xω ω < T := by
    have : Xω ω / T < 1 := by linarith
    rwa [div_lt_one hTpos] at this
  have hYlt : Yω ω < τ₂ := by
    have : Yω ω / τ₂ < 1 := by linarith
    rwa [div_lt_one hτ₂] at this
  -- finite sums are bounded by the finite sums `∑ᶠ`
  have hsub : ∀ S : Set V, ∀ t : Finset V, (↑t : Set V) ⊆ (L ω : Set V) ∩ S →
      ∑ v ∈ t, φ v ≤ ∑ᶠ v ∈ (L ω : Set V) ∩ S, φ v := by
    intro S t ht
    have hfinF : ((L ω : Set V) ∩ S ∩ closedBall 0 2).Finite :=
      (finite_inter_closedBall (L ω) 2).subset (fun v hv => ⟨hv.1.1, hv.2⟩)
    have heq : ∑ᶠ v ∈ (L ω : Set V) ∩ S, φ v = ∑ v ∈ t ∪ hfinF.toFinset, φ v := by
      apply finsum_mem_eq_sum_of_subset
      · intro v hv
        simp only [Finset.coe_union, Set.Finite.coe_toFinset, Set.mem_union]
        right
        refine ⟨hv.1, ?_⟩
        rw [mem_closedBall_zero_iff]
        by_contra hc
        exact hv.2 (hφ2 v (not_le.1 hc))
      · intro v hv
        simp only [Finset.coe_union, Set.Finite.coe_toFinset, Set.mem_union] at hv
        rcases hv with hv | hv
        · exact ht hv
        · exact hv.1
    rw [heq]
    exact Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
      (fun v _ _ => hφ0 v)
  have hXω' : Xω ω = ∑ᶠ v ∈ (L ω : Set V) ∩ full, φ v := by rw [hXω]
  have hYω' : Yω ω = ∑ᶠ v ∈ (L ω : Set V) ∩ {v | v ≠ 0 ∧ v ∉ full}, φ v := by rw [hYω]
  refine ⟨L ω, hDisc, hZL, hcov ω, hLG ω, ?_, ?_, ?_⟩
  · intro v hv hv0
    by_contra h1
    push_neg at h1
    have hφv : T ≤ φ v := by
      simp only [hφ, hh, bump_eq_one hDpos.le h1, mul_one]
      linarith [hg0 v]
    by_cases hvf : v ∈ full
    · have := hsub full {v} (by simpa using ⟨hv, hvf⟩)
      rw [Finset.sum_singleton, ← hXω'] at this
      linarith
    · have := hsub {v | v ≠ 0 ∧ v ∉ full} {v} (by simpa using ⟨hv, hv0, hvf⟩)
      rw [Finset.sum_singleton, ← hYω'] at this
      linarith
  · intro t ht
    calc ∑ v ∈ t, g v ≤ ∑ v ∈ t, φ v :=
          Finset.sum_le_sum fun v _ => le_add_of_nonneg_right (mul_nonneg hTpos.le (bump_nonneg _ v))
      _ ≤ Xω ω := hXω' ▸ hsub full t ht
      _ ≤ 4 * I / d := hXlt.le
  · intro t ht
    calc ∑ v ∈ t, g v ≤ ∑ v ∈ t, φ v :=
          Finset.sum_le_sum fun v _ => le_add_of_nonneg_right (mul_nonneg hTpos.le (bump_nonneg _ v))
      _ ≤ Yω ω := hYω' ▸ hsub _ t ht
      _ ≤ τ₂ := hYlt.le

end Mach

set_option maxHeartbeats 1000000 in
theorem ellipsoid_machine : ∃ d₀ : ℕ, ∀ {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V], d₀ ≤ finrank ℝ V →
    ∀ (G : Type) [Group G] [Fintype G] (act : G →* (V ≃ₗᵢ[ℝ] V)) {m : ℕ}
      (H : Fin m → V →ₗ[ℝ] V), IsDeformFamily H → (∀ k (g : G) v, H k (act g v) = act g (H k v)) →
    (finrank ℝ V : ℝ) ^ ((19 : ℝ) / 10) ≤ m →
    (Fintype.card G : ℝ) ≤ finrank ℝ V →
    ∀ full : Set V, (∀ v ∈ full, ∀ g, act g v ∈ full) → (∀ v ∈ full, -v ∈ full) →
    (∀ v ∈ full, Function.Injective (fun p : G × Bool => (if p.2 then (-1 : ℝ) else 1) • act p.1 v)) →
    AvgHyp G act full →
    ∃ L : Submodule ℤ V, (∃ (_ : DiscreteTopology L), IsZLattice ℝ L) ∧ (∀ v ∈ L, v ≠ 0 → 1 ≤ ‖v‖) ∧
      ZLattice.covolume L ≤ Real.exp 9 * vball (finrank ℝ V) / (m * Fintype.card G) := by
  obtain ⟨d₁, hshell⟩ := shell_majorant
  obtain ⟨d₂, hasym⟩ := Mach.asymp_facts
  refine ⟨max d₁ d₂, ?_⟩
  intro V _ _ _ _ _ hd G _ _ act m H hH hcomm hm hG full hfG hfneg hinj hAvg
  classical
  obtain ⟨hl3, hl40, hnetD⟩ := hasym (finrank ℝ V) (le_of_max_le_right hd)
  set d := finrank ℝ V with hd_def
  set D : ℝ := (d : ℝ) with hD_def
  set ℓ := Real.log D with hℓ
  set M : ℝ := (m : ℝ) with hM
  set n := Fintype.card G with hn
  set κ := D ^ (-(1 : ℝ) / 3) with hκ
  -- basic facts on `D`
  have hDpos : 0 < D := by
    rcases (Nat.cast_nonneg d : (0 : ℝ) ≤ d).lt_or_eq with h | h
    · exact h
    · rw [hℓ, hD_def, ← h, Real.log_zero] at hl3; norm_num at hl3
  have hDe : Real.exp 3 ≤ D := by
    rw [← Real.exp_log hDpos]; exact Real.exp_le_exp.2 hl3
  have hD20 : 20 ≤ D := by linarith [Mach.exp_three_gt]
  have hD1 : 1 ≤ D := by linarith
  have hd11 : 11 ≤ d := by exact_mod_cast (show (11 : ℝ) ≤ d by linarith)
  have hℓ0 : 0 ≤ ℓ := by linarith
  have hD13 : D ^ ((1 : ℝ) / 3) ≤ D := by
    calc D ^ ((1 : ℝ) / 3) ≤ D ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hD1 (by norm_num)
      _ = D := Real.rpow_one D
  -- facts on `m` and `n`
  have hMD : D ≤ M := by
    calc D = D ^ (1 : ℝ) := (Real.rpow_one D).symm
      _ ≤ D ^ ((19 : ℝ) / 10) := Real.rpow_le_rpow_of_exponent_le hD1 (by norm_num)
      _ ≤ M := hm
  have hMpos : 0 < M := by linarith
  have hm0 : 0 < m := Nat.cast_pos.1 hMpos
  have hMD2 : M ≤ D ^ 2 := by
    rw [sq]
    exact (Nat.cast_le.2 (Mach.IsDeformFamily.card_le hH)).trans_eq (by push_cast; rfl)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast Fintype.card_pos
  have hnD : (n : ℝ) ≤ D := hG
  -- `κ`
  have hκpos : 0 < κ := Real.rpow_pos_of_pos hDpos _
  have hκD : κ * D ^ ((1 : ℝ) / 3) = 1 := by
    rw [hκ, ← Real.rpow_add hDpos]; norm_num
  have hκhalf : κ ≤ 1 / 2 := by
    have h120 : 120 ≤ D ^ ((1 : ℝ) / 3) := by linarith
    have : κ * 120 ≤ 1 := by rw [← hκD]; gcongr
    linarith
  -- `s`
  set s := Real.log (M * D * n) - 4 with hs
  have hMDn : 0 < M * D * n := by positivity
  have e2 : Real.log (D ^ 2) = 2 * ℓ := by rw [Real.log_pow]; push_cast; ring
  have e4 : Real.log (D ^ 4) = 4 * ℓ := by rw [Real.log_pow]; push_cast; ring
  have hlo : 2 * ℓ ≤ Real.log (M * D * n) := by
    rw [← e2]
    apply Real.log_le_log (by positivity)
    calc D ^ 2 = D * D * 1 := by ring
      _ ≤ M * D * n := by gcongr
  have hhi : Real.log (M * D * n) ≤ 4 * ℓ := by
    rw [← e4]
    apply Real.log_le_log hMDn
    calc M * D * n ≤ D ^ 2 * D * D := by gcongr
      _ = D ^ 4 := by ring
  have hs1 : 1 ≤ s := by linarith
  have hs4 : s ≤ 4 * ℓ := by linarith
  have hs20 : s ≤ 20 * Real.log d := by linarith
  have hκs : κ * s ≤ 1 / 10 := by
    have h1 : s ≤ D ^ ((1 : ℝ) / 3) / 10 := by linarith
    calc κ * s ≤ κ * (D ^ ((1 : ℝ) / 3) / 10) := by gcongr
      _ = κ * D ^ ((1 : ℝ) / 3) / 10 := by ring
      _ = 1 / 10 := by rw [hκD]
  -- the shell majorant
  obtain ⟨g, hg0, ⟨K, hgL⟩, hg2, hgF, hgI, hgW⟩ :=
    hshell (le_of_max_le_left hd) H hH hm s hs1 hs20 κ hκpos.le le_rfl
  -- one good lattice
  set I := s + 2 * Real.exp (s + 2) with hI
  have hIpos : 0 < I := by positivity
  have hes : Real.exp (s + 2) = M * D * n * Real.exp (-2) := by
    rw [show s + 2 = Real.log (M * D * n) + (-2) by rw [hs]; ring, Real.exp_add,
      Real.exp_log hMDn]
  have hem2 : 1 / 8 ≤ Real.exp (-2) := by
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ (Real.exp_pos 2) Mach.exp_two_lt.le
  have hem2' : Real.exp (-2) ≤ 1 / 7 := by
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ (by norm_num) Mach.exp_two_gt.le
  have hτ₂T : M / 4 ≤ 4 * I / D := by
    rw [le_div_iff₀ hDpos, hI, hes]
    have h1 : 0 ≤ s := by linarith
    have h2 : M * D * 1 * (1 / 8) ≤ M * D * n * Real.exp (-2) := by gcongr
    nlinarith
  have hℓD : ℓ ≤ D := by linarith [Real.log_le_sub_one_of_pos hDpos]
  have hτ₂I : I / (4 * D ^ 2) ≤ M / 4 / 3 := by
    rw [div_le_iff₀ (by positivity), hI, hes]
    have h1 : 2 * (M * D * n * Real.exp (-2)) ≤ 2 * M * D ^ 2 / 7 := by
      calc 2 * (M * D * n * Real.exp (-2)) ≤ 2 * (M * D * D * (1 / 7)) := by gcongr
        _ = 2 * M * D ^ 2 / 7 := by ring
    have h2 : s ≤ M * D ^ 2 / 21 := by
      have h3 : D * D ^ 2 ≤ M * D ^ 2 := mul_le_mul_of_nonneg_right hMD (sq_nonneg D)
      have h4 : 84 * D ≤ D * D ^ 2 := by nlinarith
      linarith
    linarith
  obtain ⟨L, hDisc, hZL, hcov, hLG, hL1, hgt, hgt₂⟩ :=
    Mach.exists_good_lattice G act full hAvg hd11 g hg0 K hgL hg2 I hIpos hgI hgW
      (M / 4) (by positivity) hτ₂T hτ₂I
  haveI := hDisc
  haveI := hZL
  -- the budget for the constrained walk
  have hτ : 4 * I / D / (2 * n) = 2 * s / (D * n) + 4 * Real.exp (-2) * M := by
    rw [hI, hes]; field_simp; ring
  have he2 : 4 * Real.exp (-2) ≤ 4 / 7 := by linarith
  have h2s : 2 * s / (D * n) ≤ M / 100 := by
    have hDn : D ≤ D * n := le_mul_of_one_le_right hDpos.le hn1
    calc 2 * s / (D * n) ≤ 2 * s / D := div_le_div_of_nonneg_left (by linarith) hDpos hDn
      _ ≤ (D / 5) / D := by
          gcongr
          linarith
      _ = 1 / 5 := by field_simp
      _ ≤ M / 100 := by linarith
  set β := κ / 2 * √(M / 2) with hβ
  have hβ0 : 0 ≤ β := by positivity
  have hnetb : 2 * 9 ^ d * Ft s β ≤ M / 20 := by
    have hs0 : 0 < s := by linarith
    have hβ2 : β ^ 2 = κ ^ 2 * M / 8 := by
      rw [hβ, mul_pow, div_pow, Real.sq_sqrt (by positivity)]; ring
    have hκ2 : κ ^ 2 = D ^ (-(2 : ℝ) / 3) := by
      rw [hκ, ← Real.rpow_natCast, ← Real.rpow_mul hDpos.le]; norm_num
    have hκM : D ^ ((6 : ℝ) / 5) ≤ κ ^ 2 * M := by
      calc D ^ ((6 : ℝ) / 5) ≤ D ^ ((37 : ℝ) / 30) :=
            Real.rpow_le_rpow_of_exponent_le hD1 (by norm_num)
        _ = D ^ (-(2 : ℝ) / 3) * D ^ ((19 : ℝ) / 10) := by
            rw [← Real.rpow_add hDpos]; norm_num
        _ ≤ κ ^ 2 * M := by rw [hκ2]; gcongr
    have key : D ^ ((6 : ℝ) / 5) / (128 * ℓ) ≤ β ^ 2 / (4 * s) := by
      have hℓpos : 0 < ℓ := by linarith
      rw [hβ2, div_le_div_iff₀ (by positivity) (by positivity)]
      have h1 : D ^ ((6 : ℝ) / 5) * (4 * s) ≤ D ^ ((6 : ℝ) / 5) * (16 * ℓ) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      have h2 : D ^ ((6 : ℝ) / 5) * (16 * ℓ) ≤ κ ^ 2 * M * (16 * ℓ) := by gcongr
      linarith
    have hF : Ft s β ≤ 4 * ℓ * Real.exp (-(D ^ ((6 : ℝ) / 5)) / (128 * ℓ)) := by
      calc Ft s β ≤ s * Real.exp (-β ^ 2 / (4 * s)) := Ft_le_exp hs0 hβ0
        _ ≤ 4 * ℓ * Real.exp (-(D ^ ((6 : ℝ) / 5)) / (128 * ℓ)) := by
            apply mul_le_mul hs4 (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le (by linarith)
            rw [neg_div, neg_div]
            exact neg_le_neg key
    calc 2 * 9 ^ d * Ft s β ≤ 2 * 9 ^ d * (4 * ℓ * Real.exp (-(D ^ ((6 : ℝ) / 5)) / (128 * ℓ))) := by
          gcongr
      _ = 2 * 9 ^ d * (4 * ℓ) * Real.exp (-(D ^ ((6 : ℝ) / 5)) / (128 * ℓ)) := by ring
      _ ≤ 1 := hnetD
      _ ≤ M / 20 := by linarith
  have hbudget : 4 * I / D / (2 * n) + M / 4 + 2 * 9 ^ d * Ft s β ≤ M := by
    rw [hτ]
    have : 4 * Real.exp (-2) * M ≤ 4 / 7 * M := by gcongr
    linarith
  -- the core step
  obtain ⟨L', hL'Z, hmin, hcov'⟩ :=
    Mach.machine_core G act hm0 H hH hcomm full hfG hfneg hinj s κ (4 * I / D) (M / 4) hs1 hκpos
      hκhalf L hLG hL1 g hgF hgt hgt₂ hbudget
  refine ⟨L', hL'Z, hmin, ?_⟩
  calc ZLattice.covolume L' ≤ Real.exp (-(1 - κ) * (s - 3)) * ZLattice.covolume L := hcov'
    _ = Real.exp (-(1 - κ) * (s - 3)) * (D * vball d) := by rw [hcov]
    _ ≤ Real.exp (9 - Real.log (M * D * n)) * (D * vball d) := by
        have := Mach.vball_pos d
        gcongr
        have e : -(1 - κ) * (s - 3) = -(s - 3) + κ * s - 3 * κ := by ring
        rw [e]
        linarith
    _ = Real.exp 9 * vball d / (M * n) := by
        rw [Real.exp_sub, Real.exp_log hMDn]
        field_simp

end SpherePack
