import SpherePack.PolyMax
import SpherePack.Eigen
import SpherePack.Net
import SpherePack.MachAux

/-!
# The ellipsoid machine, core step

From a single `G`-invariant lattice without short vectors (other than the shell of `full`
vectors), build the deformed lattice `A^{1/2} L`, choosing the deformation by Lemma 3.1 (the maximum
principle on the polytope cut out by the shell constraints and the net constraints).
-/

open MeasureTheory Real Module Metric
noncomputable section
namespace SpherePack.Mach

section Coords

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- `c_v = (⟪H_k v, v⟫)_k ∈ ℝ^m`. -/
def cvec {m : ℕ} (H : Fin m → V →ₗ[ℝ] V) (v : V) : EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 (fun k => inner ℝ (H k v) v)

lemma cvec_apply {m : ℕ} (H : Fin m → V →ₗ[ℝ] V) (v : V) (k : Fin m) :
    cvec H v k = inner ℝ (H k v) v := rfl

lemma norm_cvec {m : ℕ} (H : Fin m → V →ₗ[ℝ] V) (v : V) :
    ‖cvec H v‖ = √(∑ k, (inner ℝ (H k v) v) ^ 2) := by
  rw [EuclideanSpace.norm_eq]
  simp [cvec_apply]

lemma inner_cvec {m : ℕ} (H : Fin m → V →ₗ[ℝ] V) (v : V) (x : EuclideanSpace ℝ (Fin m)) :
    inner ℝ (cvec H v) x = ∑ k, x k * inner ℝ (H k v) v := by
  simp [PiLp.inner_apply, cvec_apply]

lemma norm_cvec_pos {m : ℕ} (H : Fin m → V →ₗ[ℝ] V) (v : V)
    (h : ∑ k, (inner ℝ (H k v) v) ^ 2 ≠ 0) : 0 < ‖cvec H v‖ := by
  rw [norm_cvec]
  exact Real.sqrt_pos.2 (lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Ne.symm h))

lemma cvec_eq_zero {m : ℕ} (H : Fin m → V →ₗ[ℝ] V) (v : V)
    (h : ∑ k, (inner ℝ (H k v) v) ^ 2 = 0) : cvec H v = 0 := by
  rw [← norm_eq_zero, norm_cvec, h, Real.sqrt_zero]

/-- The deformation `X_x = √(2/m) ∑ x_k H_k`. -/
def Xop {m : ℕ} (H : Fin m → V →ₗ[ℝ] V) (x : EuclideanSpace ℝ (Fin m)) : V →ₗ[ℝ] V :=
  ∑ k, (√(2 / m) * x k) • H k

lemma inner_Xop {m : ℕ} (H : Fin m → V →ₗ[ℝ] V) (x : EuclideanSpace ℝ (Fin m)) (v : V) :
    inner ℝ (Xop H x v) v = √(2 / m) * inner ℝ (cvec H v) x := by
  simp [Xop, inner_cvec, sum_inner, real_inner_smul_left, Finset.mul_sum, mul_assoc]

end Coords

/-- A symmetric operator whose quadratic form is bounded by `κ` has `tr X² ≤ dim · κ²`. -/
theorem trace_sq_le_of_quad {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {X : V →ₗ[ℝ] V} (hX : X.IsSymmetric) {κ : ℝ}
    (hop : ∀ v, |inner ℝ (X v) v| ≤ κ * ‖v‖ ^ 2) :
    LinearMap.trace ℝ V (X ∘ₗ X) ≤ finrank ℝ V * κ ^ 2 := by
  obtain ⟨hμ, -, hsq⟩ := Conc.eigen_facts X hX
  rw [hsq]
  have hb : ∀ i, |hX.eigenvalues rfl i| ≤ κ := by
    intro i
    have h := hop (hX.eigenvectorBasis rfl i)
    rwa [← hμ i, (hX.eigenvectorBasis rfl).orthonormal.1 i, one_pow, mul_one] at h
  calc ∑ i, (hX.eigenvalues rfl i) ^ 2 ≤ ∑ _i : Fin (finrank ℝ V), κ ^ 2 :=
        Finset.sum_le_sum fun i _ => by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hb i) 2
    _ = finrank ℝ V * κ ^ 2 := by simp

theorem machine_core {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    (G : Type) [Group G] [Fintype G] (act : G →* (V ≃ₗᵢ[ℝ] V)) {m : ℕ} (hm : 0 < m)
    (H : Fin m → V →ₗ[ℝ] V) (hH : IsDeformFamily H)
    (hcomm : ∀ k (g : G) v, H k (act g v) = act g (H k v))
    (full : Set V) (hfG : ∀ v ∈ full, ∀ g, act g v ∈ full) (hfneg : ∀ v ∈ full, -v ∈ full)
    (hinj : ∀ v ∈ full, Function.Injective
      (fun p : G × Bool => (if p.2 then (-1 : ℝ) else 1) • act p.1 v))
    (s κ τ τ₂ : ℝ) (hs : 1 ≤ s) (hκ0 : 0 < κ) (hκ : κ ≤ 1 / 2)
    (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L]
    (hLG : ∀ (g : G), ∀ v ∈ L, act g v ∈ L)
    (hL1 : ∀ v ∈ L, v ≠ 0 → 1 < ‖v‖)
    (g : V → ℝ)
    (hgF : ∀ v, 1 < ‖v‖ → ‖v‖ ≤ 1 + 4 * κ → ∑ k, (inner ℝ (H k v) v) ^ 2 ≠ 0 →
      Ft s (bval H v) ≤ g v)
    (hgt : ∀ t : Finset V, (↑t : Set V) ⊆ (L : Set V) ∩ full → ∑ v ∈ t, g v ≤ τ)
    (hgt₂ : ∀ t : Finset V, (↑t : Set V) ⊆ (L : Set V) ∩ {v | v ≠ 0 ∧ v ∉ full} →
      ∑ v ∈ t, g v ≤ τ₂)
    (hbudget : τ / (2 * Fintype.card G) + τ₂ +
      2 * 9 ^ finrank ℝ V * Ft s (κ / 2 * √(m / 2)) ≤ m) :
    ∃ L' : Submodule ℤ V, (∃ (_ : DiscreteTopology L'), IsZLattice ℝ L') ∧
      (∀ v ∈ L', v ≠ 0 → 1 ≤ ‖v‖) ∧
      ZLattice.covolume L' ≤ Real.exp (-(1 - κ) * (s - 3)) * ZLattice.covolume L := by
  classical
  set n := Fintype.card G with hn
  have hn0 : 0 < n := Fintype.card_pos
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hs0 : 0 ≤ s := by linarith
  have hsq : √(2 / m) * √(m / 2) = 1 := by
    rw [← Real.sqrt_mul (by positivity)]
    rw [show (2 / (m : ℝ)) * (m / 2) = 1 by field_simp]
    exact Real.sqrt_one
  -- the shell set
  set P : V → Prop := fun v => 1 < ‖v‖ ∧ ‖v‖ ≤ 1 + 4 * κ ∧ ∑ k, (inner ℝ (H k v) v) ^ 2 ≠ 0
    with hP
  have hShfin : ((L : Set V) ∩ full ∩ {v | P v}).Finite :=
    (finite_inter_closedBall L (1 + 4 * κ)).subset
      (fun v hv => ⟨hv.1.1, mem_closedBall_zero_iff.2 hv.2.2.1⟩)
  set Sh := hShfin.toFinset with hShdef
  have hSh : ∀ v, v ∈ Sh ↔ v ∈ L ∧ v ∈ full ∧ P v := by
    intro v
    simp only [hShdef, Set.Finite.mem_toFinset, Set.mem_inter_iff, SetLike.mem_coe,
      Set.mem_setOf_eq, and_assoc]
  have hSh₂fin : ((L : Set V) ∩ {v | v ≠ 0 ∧ v ∉ full} ∩ {v | P v}).Finite :=
    (finite_inter_closedBall L (1 + 4 * κ)).subset
      (fun v hv => ⟨hv.1.1, mem_closedBall_zero_iff.2 hv.2.2.1⟩)
  set Sh₂ := hSh₂fin.toFinset with hSh₂def
  have hSh₂ : ∀ v, v ∈ Sh₂ ↔ v ∈ L ∧ v ≠ 0 ∧ v ∉ full ∧ P v := by
    intro v
    simp only [hSh₂def, Set.Finite.mem_toFinset, Set.mem_inter_iff, SetLike.mem_coe,
      Set.mem_setOf_eq, and_assoc]
  -- orbit constraints
  let orb : V → EuclideanSpace ℝ (Fin m) × ℝ := fun v => (-(‖cvec H v‖⁻¹) • cvec H v, bval H v)
  set C₁ := Sh.image orb with hC₁
  -- net constraints
  obtain ⟨S, hS1, hScard, hSnet⟩ := exists_sphere_net (V := V)
  set NI := (S ×ˢ (Finset.univ : Finset Bool)).filter
    (fun p => ∑ k, (inner ℝ (H k p.1) p.1) ^ 2 ≠ 0) with hNI
  let ν : V × Bool → EuclideanSpace ℝ (Fin m) × ℝ := fun p =>
    ((if p.2 then (1 : ℝ) else -1) • (‖cvec H p.1‖⁻¹ • cvec H p.1),
      κ / 2 * √(m / 2) / ‖cvec H p.1‖)
  set C₂ := NI.image ν with hC₂
  set C₃ := Sh₂.image orb with hC₃
  set C := C₁ ∪ (C₂ ∪ C₃) with hC
  -- the constraints are normalised and have positive offsets
  have hbval : ∀ v, bval H v = √(m / 2) * (‖v‖ ^ 2 - 1) / ‖cvec H v‖ := by
    intro v; rw [bval, norm_cvec]
  have horbprop : ∀ v : V, 1 < ‖v‖ → ∑ k, (inner ℝ (H k v) v) ^ 2 ≠ 0 →
      ‖(orb v).1‖ = 1 ∧ 0 < (orb v).2 := by
    intro v hv1 hv3
    have hc := norm_cvec_pos H v hv3
    refine ⟨?_, ?_⟩
    · simp only [orb, norm_neg, norm_smul, norm_inv, norm_norm]
      exact inv_mul_cancel₀ hc.ne'
    · simp only [orb]
      rw [hbval]
      have : 0 < ‖v‖ ^ 2 - 1 := by nlinarith
      positivity
  have hCprop : ∀ p ∈ C, ‖p.1‖ = 1 ∧ 0 < p.2 := by
    intro p hp
    rcases Finset.mem_union.1 hp with hp | hp
    · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hp
      obtain ⟨-, -, hv1, -, hv3⟩ := (hSh v).1 hv
      exact horbprop v hv1 hv3
    rcases Finset.mem_union.1 hp with hp | hp
    swap
    · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hp
      obtain ⟨-, -, -, hv1, -, hv3⟩ := (hSh₂ v).1 hv
      exact horbprop v hv1 hv3
    · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hp
      have hq0 := (Finset.mem_filter.1 hq).2
      have hc := norm_cvec_pos H q.1 hq0
      refine ⟨?_, ?_⟩
      · simp only [ν, norm_smul, norm_inv, norm_norm]
        rw [inv_mul_cancel₀ hc.ne', mul_one]
        split_ifs <;> simp
      · simp only [ν]
        positivity
  have hFnn : ∀ p ∈ C, 0 ≤ Ft s p.2 := fun p hp => Ft_nonneg hs0 (hCprop p hp).2.le
  -- orbit invariance
  have horb : ∀ v₀ : V, ∀ q : G × Bool,
      (∀ k, inner ℝ (H k ((if q.2 then (-1 : ℝ) else 1) • act q.1 v₀))
          ((if q.2 then (-1 : ℝ) else 1) • act q.1 v₀) = inner ℝ (H k v₀) v₀) ∧
      ‖(if q.2 then (-1 : ℝ) else 1) • act q.1 v₀‖ = ‖v₀‖ := by
    intro v₀ q
    refine ⟨fun k => ?_, ?_⟩
    · rw [map_smul, hcomm, real_inner_smul_left, real_inner_smul_right,
        LinearIsometryEquiv.inner_map_map]
      split_ifs <;> ring
    · rw [norm_smul, LinearIsometryEquiv.norm_map]
      split_ifs <;> simp
  have horbeq : ∀ v w : V, (∀ k, inner ℝ (H k w) w = inner ℝ (H k v) v) → ‖w‖ = ‖v‖ →
      orb w = orb v := by
    intro v w hk hnorm
    have hc : cvec H w = cvec H v := by
      ext k; simp only [cvec_apply, hk]
    simp only [orb, hc, bval, hnorm, hk]
  -- fibres of `orb` on the shell have at least `2n` elements
  have hmaps : ∀ v ∈ Sh, orb v ∈ C₁ := fun v hv => Finset.mem_image_of_mem orb hv
  have hfib : ∀ p ∈ C₁, (2 * n : ℝ) ≤ ((Sh.filter (fun v => orb v = p)).card : ℝ) := by
    intro p hp
    obtain ⟨v₀, hv₀, rfl⟩ := Finset.mem_image.1 hp
    obtain ⟨hv₀L, hv₀f, hv₀P⟩ := (hSh v₀).1 hv₀
    let f : G × Bool → V := fun q => (if q.2 then (-1 : ℝ) else 1) • act q.1 v₀
    have hcard : (Finset.univ : Finset (G × Bool)).card ≤
        (Sh.filter (fun v => orb v = orb v₀)).card := by
      apply Finset.card_le_card_of_injOn f
      · intro q _
        obtain ⟨hk, hnorm⟩ := horb v₀ q
        rw [Finset.mem_coe, Finset.mem_filter]
        refine ⟨(hSh _).2 ⟨?_, ?_, ?_⟩, horbeq v₀ _ hk hnorm⟩
        · have := hLG q.1 v₀ hv₀L
          simp only [f]
          split_ifs
          · simpa using L.neg_mem this
          · simpa using this
        · have := hfG v₀ hv₀f q.1
          simp only [f]
          split_ifs
          · simpa using hfneg _ this
          · simpa using this
        · simp only [hP, f, hnorm, hk]
          exact hv₀P
      · exact (hinj v₀ hv₀f).injOn
    have h2 : (Finset.univ : Finset (G × Bool)).card = 2 * n := by
      simp [Finset.card_univ, Fintype.card_prod, hn, mul_comm]
    rw [h2] at hcard
    exact_mod_cast hcard
  have hsum1 : 2 * n * ∑ p ∈ C₁, Ft s p.2 ≤ τ := by
    have key : ∑ p ∈ C₁, (2 * n : ℝ) * Ft s p.2 ≤
        ∑ p ∈ C₁, ∑ v ∈ Sh with orb v = p, Ft s (orb v).2 := by
      apply Finset.sum_le_sum
      intro p hp
      rw [Finset.sum_congr rfl (fun v hv => by rw [(Finset.mem_filter.1 hv).2]),
        Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (hfib p hp) (hFnn p (Finset.mem_union_left _ hp))
    rw [Finset.sum_fiberwise_of_maps_to hmaps, ← Finset.mul_sum] at key
    refine key.trans ((Finset.sum_le_sum fun v hv => ?_).trans (hgt Sh ?_))
    · obtain ⟨-, -, h1, h2, h3⟩ := (hSh v).1 hv
      exact hgF v h1 h2 h3
    · intro v hv
      obtain ⟨h1, h2, -⟩ := (hSh v).1 (by exact_mod_cast hv)
      exact ⟨h1, h2⟩
  have hβ0 : 0 ≤ κ / 2 * √(m / 2) := by positivity
  have hsum2 : ∑ p ∈ C₂, Ft s p.2 ≤ 2 * 9 ^ finrank ℝ V * Ft s (κ / 2 * √(m / 2)) := by
    have hle : ∀ p ∈ C₂, Ft s p.2 ≤ Ft s (κ / 2 * √(m / 2)) := by
      intro p hp
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hp
      obtain ⟨hqS, hq0⟩ := Finset.mem_filter.1 hq
      have hqS' : q.1 ∈ S := (Finset.mem_product.1 hqS).1
      have hc := norm_cvec_pos H q.1 hq0
      have hc1 : ‖cvec H q.1‖ ≤ 1 := by
        rw [norm_cvec, Real.sqrt_le_one]
        have := IsDeformFamily.sum_sq_le hH q.1
        rwa [hS1 _ hqS', one_pow] at this
      apply Ft_antitoneOn hs0 (Set.mem_Ici.2 hβ0) (Set.mem_Ici.2 (by positivity))
      exact le_div_self hβ0 hc hc1
    have hcardC₂ : (C₂.card : ℝ) ≤ 2 * 9 ^ finrank ℝ V := by
      have h1 : C₂.card ≤ S.card * 2 := by
        calc C₂.card ≤ NI.card := Finset.card_image_le
          _ ≤ (S ×ˢ (Finset.univ : Finset Bool)).card := Finset.card_filter_le _ _
          _ = S.card * 2 := by simp [Finset.card_product]
      calc (C₂.card : ℝ) ≤ (S.card : ℝ) * 2 := by exact_mod_cast h1
        _ ≤ 9 ^ finrank ℝ V * 2 := by gcongr
        _ = 2 * 9 ^ finrank ℝ V := by ring
    calc ∑ p ∈ C₂, Ft s p.2 ≤ C₂.card • Ft s (κ / 2 * √(m / 2)) :=
          Finset.sum_le_card_nsmul _ _ _ hle
      _ = (C₂.card : ℝ) * Ft s (κ / 2 * √(m / 2)) := by rw [nsmul_eq_mul]
      _ ≤ 2 * 9 ^ finrank ℝ V * Ft s (κ / 2 * √(m / 2)) := by
          gcongr
          exact Ft_nonneg hs0 hβ0
  have hsum3 : ∑ p ∈ C₃, Ft s p.2 ≤ τ₂ := by
    calc ∑ p ∈ C₃, Ft s p.2 ≤ ∑ v ∈ Sh₂, Ft s (orb v).2 :=
          Finset.sum_image_le_of_nonneg (fun p hp =>
            hFnn p (Finset.mem_union_right _ (Finset.mem_union_right _ hp)))
      _ ≤ ∑ v ∈ Sh₂, g v := Finset.sum_le_sum fun v hv => by
          obtain ⟨-, -, -, h1, h2, h3⟩ := (hSh₂ v).1 hv
          exact hgF v h1 h2 h3
      _ ≤ τ₂ := hgt₂ Sh₂ (fun v hv => by
          obtain ⟨h1, h2, h3, -⟩ := (hSh₂ v).1 (by exact_mod_cast hv)
          exact ⟨h1, h2, h3⟩)
  have hsum : ∑ p ∈ C, Ft s p.2 ≤ m := by
    have hle : ∀ X Y : Finset (EuclideanSpace ℝ (Fin m) × ℝ), (∀ p ∈ X ∪ Y, 0 ≤ Ft s p.2) →
        ∑ p ∈ X ∪ Y, Ft s p.2 ≤ ∑ p ∈ X, Ft s p.2 + ∑ p ∈ Y, Ft s p.2 := by
      intro X Y hXY
      have h := Finset.sum_union_inter (s₁ := X) (s₂ := Y) (f := fun p => Ft s p.2)
      have h0 : 0 ≤ ∑ p ∈ X ∩ Y, Ft s p.2 := Finset.sum_nonneg fun p hp =>
        hXY p (Finset.mem_union_left _ (Finset.mem_inter.1 hp).1)
      linarith
    have h1 : ∑ p ∈ C₁, Ft s p.2 ≤ τ / (2 * n) := by
      rw [le_div_iff₀ (by positivity)]; linarith [hsum1]
    have hA := hle C₁ (C₂ ∪ C₃) hFnn
    have hB := hle C₂ C₃ (fun p hp => hFnn p (Finset.mem_union_right _ hp))
    have : ∑ p ∈ C, Ft s p.2 = ∑ p ∈ C₁ ∪ (C₂ ∪ C₃), Ft s p.2 := rfl
    linarith
  -- the deformation of a point `y` of the deformation space
  have hXXy : ∀ y : EuclideanSpace ℝ (Fin m),
      LinearMap.trace ℝ V (Xop H y ∘ₗ Xop H y) = 2 / m * ‖y‖ ^ 2 := by
    intro y
    rw [Xop, IsDeformFamily.trace_sum_comp hH, EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
    congr 1; ext k
    rw [mul_pow, Real.sq_sqrt (by positivity)]
  -- operator norm control via the net, at every point of the polytope
  have hopC : ∀ y : EuclideanSpace ℝ (Fin m), (∀ p ∈ C, inner ℝ p.1 y ≤ p.2) →
      ∀ v, |inner ℝ (Xop H y v) v| ≤ κ * ‖v‖ ^ 2 := by
    intro y hyC
    have hnet : ∀ ω ∈ S, |inner ℝ (Xop H y ω) ω| ≤ κ / 2 := by
      intro ω hω
      rw [inner_Xop]
      by_cases h0 : ∑ k, (inner ℝ (H k ω) ω) ^ 2 = 0
      · rw [cvec_eq_zero H ω h0, inner_zero_left, mul_zero, abs_zero]
        positivity
      · have hc := norm_cvec_pos H ω h0
        have hmemT : ν (ω, true) ∈ C := Finset.mem_union_right _ (Finset.mem_union_left _
          (Finset.mem_image_of_mem ν (Finset.mem_filter.2
            ⟨Finset.mem_product.2 ⟨hω, Finset.mem_univ _⟩, h0⟩)))
        have hmemF : ν (ω, false) ∈ C := Finset.mem_union_right _ (Finset.mem_union_left _
          (Finset.mem_image_of_mem ν (Finset.mem_filter.2
            ⟨Finset.mem_product.2 ⟨hω, Finset.mem_univ _⟩, h0⟩)))
        have hT := hyC _ hmemT
        have hF := hyC _ hmemF
        simp only [ν, if_true, one_smul, real_inner_smul_left] at hT
        simp only [ν, Bool.false_eq_true, if_false, neg_smul, one_smul, inner_neg_left,
          real_inner_smul_left] at hF
        have hb : |inner ℝ (cvec H ω) y| ≤ κ / 2 * √(m / 2) := by
          rw [abs_le]
          constructor
          · have := mul_le_mul_of_nonneg_left hF hc.le
            rw [mul_div_cancel₀ _ hc.ne'] at this
            have e : ‖cvec H ω‖ * -(‖cvec H ω‖⁻¹ * inner ℝ (cvec H ω) y) =
                -inner ℝ (cvec H ω) y := by field_simp
            linarith
          · have := mul_le_mul_of_nonneg_left hT hc.le
            rw [mul_div_cancel₀ _ hc.ne'] at this
            have e : ‖cvec H ω‖ * (‖cvec H ω‖⁻¹ * inner ℝ (cvec H ω) y) =
                inner ℝ (cvec H ω) y := by field_simp
            linarith
        calc |√(2 / m) * inner ℝ (cvec H ω) y| = √(2 / m) * |inner ℝ (cvec H ω) y| := by
              rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
          _ ≤ √(2 / m) * (κ / 2 * √(m / 2)) := by gcongr
          _ = κ / 2 * (√(2 / m) * √(m / 2)) := by ring
          _ = κ / 2 := by rw [hsq, mul_one]
    intro v
    calc |inner ℝ (Xop H y v) v| ≤ 2 * (κ / 2) * ‖v‖ ^ 2 :=
          hSnet (Xop H y) (IsDeformFamily.isSymmetric_sum hH _) (κ / 2) hnet v
      _ = κ * ‖v‖ ^ 2 := by ring
  -- the polytope is bounded
  have hbdd : Bornology.IsBounded
      {y : EuclideanSpace ℝ (Fin m) | ∀ j : C, inner ℝ j.1.1 y ≤ j.1.2} := by
    rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨√(m * finrank ℝ V), fun y hy => ?_⟩
    have hyC : ∀ p ∈ C, inner ℝ p.1 y ≤ p.2 := fun p hp => hy ⟨p, hp⟩
    have htr := trace_sq_le_of_quad (X := Xop H y) (IsDeformFamily.isSymmetric_sum hH _) (hopC y hyC)
    rw [hXXy] at htr
    rw [mem_closedBall_zero_iff]
    apply Real.le_sqrt_of_sq_le
    have hk2 : κ ^ 2 ≤ 1 := by nlinarith
    have hd0 : (0 : ℝ) ≤ finrank ℝ V := Nat.cast_nonneg _
    have h1 : ‖y‖ ^ 2 ≤ m / 2 * (finrank ℝ V * κ ^ 2) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      have := mul_le_mul_of_nonneg_left htr (show (0 : ℝ) ≤ m by positivity)
      rw [← mul_assoc, mul_div_cancel₀ _ hm'.ne'] at this
      linarith
    calc ‖y‖ ^ 2 ≤ m / 2 * (finrank ℝ V * κ ^ 2) := h1
      _ ≤ m / 2 * (finrank ℝ V * 1) := by gcongr
      _ ≤ m * finrank ℝ V := by nlinarith
  -- Lemma 3.1 on the polytope
  obtain ⟨x, hx, hxF⟩ := polytope_max (J := C) (fun j => j.1.1)
    (fun j => (hCprop j.1 j.2).1) (fun j => j.1.2) (fun j => (hCprop j.1 j.2).2) hbdd
    (s := s) (by linarith)
  have hxn : 2 * m * (s - 3) ≤ ‖x‖ ^ 2 := by
    rw [finrank_euclideanSpace_fin] at hxF
    have h1 : ∑ j : C, Ft s j.1.2 ≤ m := by
      rw [Finset.sum_coe_sort C (fun p : EuclideanSpace ℝ (Fin m) × ℝ => Ft s p.2)]
      exact hsum
    nlinarith
  have hxC : ∀ p ∈ C, inner ℝ p.1 x ≤ p.2 := fun p hp => hx ⟨p, hp⟩
  set X := Xop H x with hXdef
  have hXs : X.IsSymmetric := IsDeformFamily.isSymmetric_sum hH _
  have hXtr : LinearMap.trace ℝ V X = 0 := IsDeformFamily.trace_sum hH _
  have hXX : LinearMap.trace ℝ V (X ∘ₗ X) = 2 / m * ‖x‖ ^ 2 := hXXy x
  have hop : ∀ v, |inner ℝ (X v) v| ≤ κ * ‖v‖ ^ 2 := hopC x hxC
  obtain ⟨hdet, hlog⟩ := log_det_le hXs hXtr hκ0.le hκ hop
  -- the positive operator `A = 1 + X` and its square root
  set A : V →ₗ[ℝ] V := 1 + X with hA
  have hAv : ∀ v, inner ℝ (A v) v = ‖v‖ ^ 2 + inner ℝ (X v) v := by
    intro v
    simp [hA, inner_add_left, real_inner_self_eq_norm_sq]
  have hAs : A.IsSymmetric := by
    intro u w
    simp [hA, inner_add_left, inner_add_right, hXs u w]
  have hApos : ∀ v, 0 ≤ inner ℝ (A v) v := by
    intro v
    rw [hAv]
    have h1 := (abs_le.1 (hop v)).1
    have h2 : κ * ‖v‖ ^ 2 ≤ ‖v‖ ^ 2 := mul_le_of_le_one_left (sq_nonneg _) (by linarith)
    linarith
  obtain ⟨T, hTs, hTT⟩ := exists_sqrt_of_nonneg hAs hApos
  have hdetT : LinearMap.det T * LinearMap.det T = LinearMap.det A := by
    rw [← LinearMap.det_comp, hTT]
  have hdetT0 : LinearMap.det T ≠ 0 := by
    intro h; rw [h, mul_zero] at hdetT; linarith
  obtain ⟨E, hET⟩ : ∃ E : V ≃L[ℝ] V, ∀ v, E.symm v = T v :=
    ⟨(LinearMap.equivOfDetNeZero T hdetT0).toContinuousLinearEquiv.symm, fun v => rfl⟩
  have hET' : E.symm.toLinearEquiv.toLinearMap = T := by
    ext v; exact hET v
  refine ⟨ZLattice.comap ℝ L E.toLinearMap, ⟨inferInstance, inferInstance⟩, ?_, ?_⟩
  · -- minimum
    intro w hw hw0
    obtain ⟨u, hu⟩ : ∃ u, u = E w := ⟨_, rfl⟩
    have hEw : u ∈ L := hu ▸ hw
    have hwu : w = T u := by rw [← hET, hu, ContinuousLinearEquiv.symm_apply_apply]
    have hu0 : u ≠ 0 := by
      intro h; apply hw0; rw [hwu, h, map_zero]
    have hnorm : ‖w‖ ^ 2 = inner ℝ (A u) u := by
      rw [hwu, ← real_inner_self_eq_norm_sq, ← hTs (T u) u, ← LinearMap.comp_apply, hTT]
    have hfar : ∀ v : V, 1 + κ < ‖v‖ → 1 ≤ ‖v‖ ^ 2 + inner ℝ (X v) v := by
      intro v hv
      have h1 : (1 + κ) ^ 2 ≤ ‖v‖ ^ 2 := pow_le_pow_left₀ (by linarith) hv.le 2
      have h2 : 1 ≤ (1 - κ) * (1 + κ) ^ 2 := by
        have hk2 : κ ^ 2 ≤ 1 / 4 := by
          have := pow_le_pow_left₀ hκ0.le hκ 2
          norm_num at this ⊢; linarith
        have e : (1 - κ) * (1 + κ) ^ 2 = 1 + κ * (1 - κ - κ ^ 2) := by ring
        have : 0 ≤ κ * (1 - κ - κ ^ 2) := mul_nonneg hκ0.le (by linarith)
        linarith
      have h3 : (1 - κ) * (1 + κ) ^ 2 ≤ (1 - κ) * ‖v‖ ^ 2 :=
        mul_le_mul_of_nonneg_left h1 (by linarith)
      have := (abs_le.1 (hop v)).1
      have e : (1 - κ) * ‖v‖ ^ 2 = ‖v‖ ^ 2 - κ * ‖v‖ ^ 2 := by ring
      linarith
    have hA1 : 1 ≤ inner ℝ (A u) u := by
      rw [hAv]
      have hu1 := hL1 u hEw hu0
      by_cases hfar' : ‖u‖ ≤ 1 + 4 * κ
      · by_cases hz : ∑ k, (inner ℝ (H k u) u) ^ 2 = 0
        · rw [hXdef, inner_Xop, cvec_eq_zero H u hz, inner_zero_left, mul_zero, add_zero]
          exact one_le_pow₀ hu1.le
        · have hc := norm_cvec_pos H u hz
          have hmem : orb u ∈ C := by
            by_cases hfu : u ∈ full
            · exact Finset.mem_union_left _ (hmaps u ((hSh u).2 ⟨hEw, hfu, hu1, hfar', hz⟩))
            · exact Finset.mem_union_right _ (Finset.mem_union_right _
                (Finset.mem_image_of_mem orb ((hSh₂ u).2 ⟨hEw, hu0, hfu, hu1, hfar', hz⟩)))
          have h := hxC _ hmem
          simp only [orb, neg_smul, inner_neg_left, real_inner_smul_left] at h
          rw [hbval] at h
          have h' := mul_le_mul_of_nonneg_left h hc.le
          rw [mul_div_cancel₀ _ hc.ne'] at h'
          have e : ‖cvec H u‖ * -(‖cvec H u‖⁻¹ * inner ℝ (cvec H u) x) =
              -inner ℝ (cvec H u) x := by field_simp
          rw [e] at h'
          rw [hXdef, inner_Xop]
          have h'' := mul_le_mul_of_nonneg_left h' (Real.sqrt_nonneg (2 / m))
          have e2 : √(2 / m) * (√(m / 2) * (‖u‖ ^ 2 - 1)) = ‖u‖ ^ 2 - 1 := by
            rw [← mul_assoc, hsq, one_mul]
          rw [e2] at h''
          linarith
      · exact hfar u (by linarith)
    by_contra hlt
    push_neg at hlt
    have : ‖w‖ ^ 2 < 1 := by
      rw [sq]; exact mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg w) hlt hlt.le
    linarith
  · -- covolume
    rw [covolume_comap_eq L E, hET']
    have hcovpos := ZLattice.covolume_pos L
    gcongr
    have hdA : 0 < LinearMap.det A := hdet
    have habs : 0 < |LinearMap.det T| := abs_pos.2 hdetT0
    rw [← Real.exp_log habs]
    gcongr
    have h2 : 2 * Real.log |LinearMap.det T| = Real.log (LinearMap.det A) := by
      rw [← Real.log_rpow habs, ← hdetT]
      · congr 1
        rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq_abs, sq]
    have h3 : Real.log (LinearMap.det A) ≤ -(1 - κ) * (2 * (s - 3)) := by
      refine hlog.trans ?_
      rw [hXX]
      have hx2 : 2 * (s - 3) ≤ ‖x‖ ^ 2 / m := by
        rw [le_div_iff₀ hm']; linarith
      have : 0 ≤ 1 - κ := by linarith
      have e : -(1 - κ) * (2 / m * ‖x‖ ^ 2) / 2 = -(1 - κ) * (‖x‖ ^ 2 / m) := by
        field_simp
      rw [e]
      nlinarith
    linarith

end SpherePack.Mach
