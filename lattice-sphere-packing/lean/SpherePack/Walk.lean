import SpherePack.WalkAux

/-!
# The constrained walk (replaces the constrained Brownian motion of §5.2 of the proof of the `d² (log log d)²` bound)

Given unit normals `a j` and positive offsets `b j` in `ℝ^m` with `∑ F_s(b_j) ≤ m`, there is a
point `x` satisfying all constraints `⟪a j, x⟫ ≤ b j` with `‖x‖² ≥ 2m(s-3)`.

Proof (deterministic, discrete version of §5.2). Write `y_j(x) = b_j - ⟪a_j, x⟫` and
`Ψ_τ(x) = ‖x‖²/2 - ∑_j F_τ(y_j(x))`. Fix a time step `h` and `ρ = √(2mh)`. At a feasible `x`,
call `j` frozen if `y_j(x) ≤ ρ`, let `U` be the orthogonal complement of the frozen normals,
`r = dim U ≥ m - #frozen`, and `u_1, …, u_r` an orthonormal basis of `U`. Averaging over the
`2r` moves `x ± √(2rh) u_k` (or staying put if `r = 0`):
* `‖x‖²/2` gains `rh`;
* a frozen `j` does not move and gains `F_τ(y) - F_{τ-h}(y) ≥ h P_{τ-h}(y) ≥ h(1 - ρ)`;
* an unfrozen `j` loses at most `hρ`, by `F_τ(y) - F_{τ-h}(y) ≥ h P_{τ-h}(y)`, the second-difference
  bound `F(y+δ) + F(y-δ) - 2F(y) ≤ δ² P(y - |δ|)` and Bessel's inequality.
So some move keeps all constraints and raises `Ψ_τ(x)` to `Ψ_{τ-h}(x') ≥ Ψ_τ(x) + h(m - |J|ρ)`.
Running from `τ = s` to `τ = 1` and using `F ≥ 0` gives `‖x‖²/2 ≥ -m + (s-1)(m - |J|ρ)`,
and `ρ → 0`.
-/

open Real Module
noncomputable section
namespace SpherePack

namespace WalkAux

variable {m : ℕ} {J : Type*} [Fintype J]

/-- The potential `Ψ_τ(x) = ‖x‖²/2 - ∑_j F_τ(b_j - ⟪a_j, x⟫)`. -/
def wpot (a : J → EuclideanSpace ℝ (Fin m)) (b : J → ℝ) (τ : ℝ)
    (x : EuclideanSpace ℝ (Fin m)) : ℝ :=
  ‖x‖ ^ 2 / 2 - ∑ j, Ft τ (b j - inner ℝ (a j) x)

/-- One step when every direction is frozen: stay put. -/
lemma walk_step_stay (a : J → EuclideanSpace ℝ (Fin m)) (b : J → ℝ) {ρ dt τ : ℝ}
    (hρ : 0 ≤ ρ) (hdt : 0 ≤ dt) (hτ : 1 ≤ τ - dt) (x : EuclideanSpace ℝ (Fin m))
    (hx : ∀ j, 0 ≤ b j - inner ℝ (a j) x)
    (hrank : (m : ℝ) ≤ ∑ j, if b j - inner ℝ (a j) x ≤ ρ then (1:ℝ) else 0) :
    wpot a b τ x + dt * (m - Fintype.card J * ρ) ≤ wpot a b (τ - dt) x := by
  have hτ0 : 0 < τ - dt := by linarith
  have hj : ∀ j, dt * ((if b j - inner ℝ (a j) x ≤ ρ then (1:ℝ) else 0) - ρ) ≤
      Ft τ (b j - inner ℝ (a j) x) - Ft (τ - dt) (b j - inner ℝ (a j) x) := by
    intro j
    have h1 := wk_Ft_sub_ge hτ0 hdt (hx j)
    have h2 := wk_Pt_nonneg (τ - dt) (b j - inner ℝ (a j) x)
    split_ifs with hjρ
    · have h3 := wk_one_sub_le_Pt hτ (hx j)
      nlinarith
    · nlinarith
  have hsum := Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) => hj j)
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_sub_distrib] at hsum
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
  unfold wpot
  nlinarith

/-- One step with `r > 0` free directions, given by an orthonormal family `u` orthogonal to
the frozen normals. -/
lemma walk_step_avg (a : J → EuclideanSpace ℝ (Fin m)) (ha : ∀ j, ‖a j‖ = 1) (b : J → ℝ)
    {ρ dt τ : ℝ} (hρ : 0 ≤ ρ) (hdt : 0 ≤ dt) (hτ : 1 ≤ τ - dt)
    (x : EuclideanSpace ℝ (Fin m)) (hx : ∀ j, 0 ≤ b j - inner ℝ (a j) x)
    {r : ℕ} (hr0 : 0 < r) (hρdt : 2 * r * dt ≤ ρ ^ 2) (u : Fin r → EuclideanSpace ℝ (Fin m))
    (hu : Orthonormal ℝ u)
    (hperp : ∀ j, b j - inner ℝ (a j) x ≤ ρ → ∀ k, inner ℝ (a j) (u k) = 0)
    (hrank : (m : ℝ) ≤ r + ∑ j, if b j - inner ℝ (a j) x ≤ ρ then (1:ℝ) else 0) :
    ∃ x' : EuclideanSpace ℝ (Fin m), (∀ j, 0 ≤ b j - inner ℝ (a j) x') ∧
      wpot a b τ x + dt * (m - Fintype.card J * ρ) ≤ wpot a b (τ - dt) x' := by
  obtain ⟨y, hy⟩ : ∃ y : J → ℝ, ∀ j, b j - inner ℝ (a j) x = y j := ⟨_, fun _ => rfl⟩
  obtain ⟨ip, hip⟩ : ∃ ip : J → Fin r → ℝ, ∀ j k, inner ℝ (a j) (u k) = ip j k :=
    ⟨_, fun _ _ => rfl⟩
  simp only [hy] at hx hperp hrank
  simp only [hip] at hperp
  have hτ0 : 0 < τ - dt := by linarith
  have hr' : (0:ℝ) ≤ r := Nat.cast_nonneg r
  obtain ⟨c, hc⟩ : ∃ c, c = √(2 * r * dt) := ⟨_, rfl⟩
  have hc0 : 0 ≤ c := hc ▸ Real.sqrt_nonneg _
  have hc2 : c ^ 2 = 2 * r * dt := by rw [hc]; exact Real.sq_sqrt (by positivity)
  have hcρ : c ≤ ρ := by rw [hc]; exact Real.sqrt_le_iff.2 ⟨hρ, hρdt⟩
  have hun : ∀ k, ‖u k‖ = 1 := fun k => hu.1 k
  have hip1 : ∀ j k, |ip j k| ≤ 1 := by
    intro j k
    have := abs_real_inner_le_norm (a j) (u k)
    rwa [ha j, hun k, one_mul, hip] at this
  have hbessel : ∀ j, ∑ k, ip j k ^ 2 ≤ 1 := by
    intro j
    have := hu.sum_inner_products_le (a j) (s := Finset.univ)
    rw [ha j, one_pow] at this
    refine le_trans (le_of_eq ?_) this
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [Real.norm_eq_abs, sq_abs, real_inner_comm, hip]
  have hnew : ∀ j k (σ : ℝ), b j - inner ℝ (a j) (x + σ • u k) = y j - σ * ip j k := by
    intro j k σ
    rw [inner_add_right, real_inner_smul_right, hip, ← hy j]
    ring
  -- feasibility of the moves
  have hfeas : ∀ k (σ : ℝ), |σ| ≤ c → ∀ j, 0 ≤ b j - inner ℝ (a j) (x + σ • u k) := by
    intro k σ hσ j
    rw [hnew]
    by_cases hj : y j ≤ ρ
    · rw [hperp j hj k, mul_zero, sub_zero]; exact hx j
    · rw [not_le] at hj
      have h1 : |σ * ip j k| ≤ c := by
        rw [abs_mul]
        calc |σ| * |ip j k| ≤ c * 1 := mul_le_mul hσ (hip1 j k) (abs_nonneg _) hc0
          _ = c := mul_one c
      linarith [le_abs_self (σ * ip j k)]
  -- the averaged loss of constraint `j`
  have hT : ∀ j, ∑ k, (Ft (τ - dt) (y j - c * ip j k) + Ft (τ - dt) (y j + c * ip j k)) ≤
      2 * r * Ft τ (y j) - 2 * r * dt * (if y j ≤ ρ then (1:ℝ) else 0) + 2 * r * dt * ρ := by
    intro j
    have htime := wk_Ft_sub_ge hτ0 hdt (hx j)
    by_cases hj : y j ≤ ρ
    · have h0 : ∀ k, ip j k = 0 := hperp j hj
      simp only [h0, mul_zero, sub_zero, add_zero, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, hj, ↓reduceIte]
      have h3 := wk_one_sub_le_Pt hτ (hx j)
      have h4 : dt * (1 - ρ) ≤ dt * Pt (τ - dt) (y j) :=
        mul_le_mul_of_nonneg_left (by linarith) hdt
      have h5 : 2 * r * (dt * (1 - ρ)) ≤ 2 * r * (Ft τ (y j) - Ft (τ - dt) (y j)) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      linarith
    · rw [not_le] at hj
      simp only [not_le.2 hj, ↓reduceIte]
      obtain ⟨P', hP'⟩ : ∃ P', P' = Pt (τ - dt) (y j - ρ) := ⟨_, rfl⟩
      have hP0 : 0 ≤ P' := hP' ▸ wk_Pt_nonneg _ _
      have hk : ∀ k, Ft (τ - dt) (y j - c * ip j k) + Ft (τ - dt) (y j + c * ip j k) ≤
          2 * Ft (τ - dt) (y j) + (c ^ 2 * P') * ip j k ^ 2 := by
        intro k
        have hδ : |c * ip j k| ≤ c := by
          rw [abs_mul, abs_of_nonneg hc0]
          exact mul_le_of_le_one_right hc0 (hip1 j k)
        have h1 := wk_Ft_second_diff hτ0 (y := y j) (δ := c * ip j k) (by linarith)
        have h2 : Pt (τ - dt) (y j - |c * ip j k|) ≤ P' :=
          hP' ▸ wk_Pt_antitone_y hτ0.le (by linarith)
        have h3 : (c * ip j k) ^ 2 * Pt (τ - dt) (y j - |c * ip j k|) ≤ (c * ip j k) ^ 2 * P' :=
          mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
        linarith
      have hsum := Finset.sum_le_sum (fun k (_ : k ∈ Finset.univ) => hk k)
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul] at hsum ⊢
      have h4 : c ^ 2 * P' * ∑ k, ip j k ^ 2 ≤ c ^ 2 * P' :=
        mul_le_of_le_one_right (by positivity) (hbessel j)
      have h5 := wk_Pt_sub_le (t := τ - dt) (y := y j) hτ hρ
      rw [← hP'] at h5
      rw [hc2] at h4 hsum
      have h6 : 2 * r * dt * (P' - Pt (τ - dt) (y j)) ≤ 2 * r * dt * ρ :=
        mul_le_mul_of_nonneg_left h5 (by positivity)
      have h7 : 2 * r * Ft (τ - dt) (y j) ≤ 2 * r * (Ft τ (y j) - dt * Pt (τ - dt) (y j)) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      linarith
  have hsumT : ∑ j, ∑ k, (Ft (τ - dt) (y j - c * ip j k) + Ft (τ - dt) (y j + c * ip j k)) ≤
      2 * r * ∑ j, Ft τ (y j) - 2 * r * dt * (∑ j, if y j ≤ ρ then (1:ℝ) else 0) +
        Fintype.card J * (2 * r * dt * ρ) := by
    refine (Finset.sum_le_sum (fun j _ => hT j)).trans (le_of_eq ?_)
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul]
    ring
  -- the potential at `x ± c u_k`
  have hW : ∀ k, wpot a b (τ - dt) (x + c • u k) + wpot a b (τ - dt) (x + (-c) • u k) =
      (‖x‖ ^ 2 + c ^ 2) -
        ∑ j, (Ft (τ - dt) (y j - c * ip j k) + Ft (τ - dt) (y j + c * ip j k)) := by
    intro k
    unfold wpot
    simp only [hnew, neg_mul, sub_neg_eq_add]
    have hn1 := norm_add_sq_real x (c • u k)
    have hn2 := norm_add_sq_real x ((-c) • u k)
    rw [norm_smul, hun k, real_inner_smul_right] at hn1 hn2
    simp only [Real.norm_eq_abs, abs_neg, mul_one, sq_abs] at hn1 hn2
    rw [Finset.sum_add_distrib]
    linarith
  have htot : ∑ k, (wpot a b (τ - dt) (x + c • u k) + wpot a b (τ - dt) (x + (-c) • u k)) =
      r * (‖x‖ ^ 2 + c ^ 2) -
        ∑ j, ∑ k, (Ft (τ - dt) (y j - c * ip j k) + Ft (τ - dt) (y j + c * ip j k)) := by
    rw [Finset.sum_congr rfl (fun k _ => hW k), Finset.sum_sub_distrib, Finset.sum_comm
      (f := fun k j => Ft (τ - dt) (y j - c * ip j k) + Ft (τ - dt) (y j + c * ip j k))]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hwx : wpot a b τ x = ‖x‖ ^ 2 / 2 - ∑ j, Ft τ (y j) := by
    unfold wpot; simp only [hy]
  -- pigeonhole over `k`
  have hpig : ∑ _k : Fin r, 2 * (wpot a b τ x + dt * (m - Fintype.card J * ρ)) ≤
      ∑ k, (wpot a b (τ - dt) (x + c • u k) + wpot a b (τ - dt) (x + (-c) • u k)) := by
    rw [htot, hwx]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [hc2]
    have h8 : (r:ℝ) * dt * m ≤ r * dt * (r + ∑ j, if y j ≤ ρ then (1:ℝ) else 0) :=
      mul_le_mul_of_nonneg_left hrank (by positivity)
    linarith
  obtain ⟨k, -, hk⟩ := Finset.exists_le_of_sum_le
    (Finset.univ_nonempty_iff.2 ⟨⟨0, hr0⟩⟩) hpig
  by_cases h1 : wpot a b τ x + dt * (m - Fintype.card J * ρ) ≤ wpot a b (τ - dt) (x + c • u k)
  · exact ⟨_, hfeas k c (by rw [abs_of_nonneg hc0]), h1⟩
  · exact ⟨_, hfeas k (-c) (by rw [abs_neg, abs_of_nonneg hc0]), by linarith⟩

/-- One step of the walk. -/
theorem walk_step (a : J → EuclideanSpace ℝ (Fin m)) (ha : ∀ j, ‖a j‖ = 1) (b : J → ℝ)
    {ρ dt τ : ℝ} (hρ : 0 ≤ ρ) (hdt : 0 ≤ dt) (hρdt : 2 * m * dt ≤ ρ ^ 2) (hτ : 1 ≤ τ - dt)
    (x : EuclideanSpace ℝ (Fin m)) (hx : ∀ j, 0 ≤ b j - inner ℝ (a j) x) :
    ∃ x' : EuclideanSpace ℝ (Fin m), (∀ j, 0 ≤ b j - inner ℝ (a j) x') ∧
      wpot a b τ x + dt * (m - Fintype.card J * ρ) ≤ wpot a b (τ - dt) x' := by
  classical
  obtain ⟨S, hS⟩ : ∃ S : Finset J, S = Finset.univ.filter (fun j => b j - inner ℝ (a j) x ≤ ρ) :=
    ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ W : Submodule ℝ (EuclideanSpace ℝ (Fin m)),
      W = Submodule.span ℝ ((S.image a : Finset _) : Set (EuclideanSpace ℝ (Fin m))) := ⟨_, rfl⟩
  have hcount : (S.card : ℝ) = ∑ j, if b j - inner ℝ (a j) x ≤ ρ then (1:ℝ) else 0 := by
    rw [hS, Finset.natCast_card_filter]
  have h1 := Submodule.finrank_add_finrank_orthogonal W
  rw [finrank_euclideanSpace_fin] at h1
  have h2 : finrank ℝ W ≤ S.card := by
    rw [hW]
    exact (finrank_span_finset_le_card (R := ℝ) (S.image a)).trans Finset.card_image_le
  have hrank : (m : ℝ) ≤ finrank ℝ Wᗮ + ∑ j, if b j - inner ℝ (a j) x ≤ ρ then (1:ℝ) else 0 := by
    rw [← hcount]; exact_mod_cast (by omega : m ≤ finrank ℝ Wᗮ + S.card)
  have hperp : ∀ j, b j - inner ℝ (a j) x ≤ ρ → ∀ v ∈ Wᗮ, inner ℝ (a j) v = 0 := by
    intro j hj v hv
    refine Submodule.inner_right_of_mem_orthogonal ?_ hv
    rw [hW]
    apply Submodule.subset_span
    simp only [Finset.coe_image]
    exact Set.mem_image_of_mem a
      (Finset.mem_coe.2 (by rw [hS, Finset.mem_filter]; exact ⟨Finset.mem_univ _, hj⟩))
  by_cases hr : finrank ℝ Wᗮ = 0
  · refine ⟨x, hx, walk_step_stay a b hρ hdt hτ x hx ?_⟩
    rw [hr] at hrank; simpa using hrank
  · have hrm : (finrank ℝ Wᗮ : ℝ) ≤ m := by exact_mod_cast (by omega : finrank ℝ Wᗮ ≤ m)
    refine walk_step_avg a ha b hρ hdt hτ x hx (Nat.pos_of_ne_zero hr) ?_
      (Wᗮ.subtypeₗᵢ ∘ stdOrthonormalBasis ℝ Wᗮ)
      ((stdOrthonormalBasis ℝ Wᗮ).orthonormal.comp_linearIsometry Wᗮ.subtypeₗᵢ)
      (fun j hj k => hperp j hj _ (by simp)) hrank
    nlinarith

/-- `n` steps of the walk. -/
theorem walk_iter (a : J → EuclideanSpace ℝ (Fin m)) (ha : ∀ j, ‖a j‖ = 1) (b : J → ℝ)
    {ρ dt : ℝ} (hρ : 0 ≤ ρ) (hdt : 0 ≤ dt) (hρdt : 2 * m * dt ≤ ρ ^ 2) (τ₀ : ℝ) (n : ℕ)
    (hn : 1 ≤ τ₀ - n * dt) (x : EuclideanSpace ℝ (Fin m)) (hx : ∀ j, 0 ≤ b j - inner ℝ (a j) x) :
    ∃ x' : EuclideanSpace ℝ (Fin m), (∀ j, 0 ≤ b j - inner ℝ (a j) x') ∧
      wpot a b τ₀ x + n * dt * (m - Fintype.card J * ρ) ≤ wpot a b (τ₀ - n * dt) x' := by
  induction n with
  | zero => exact ⟨x, hx, by simp⟩
  | succ n ih =>
    push_cast at hn
    obtain ⟨x₁, hx₁, h₁⟩ := ih (by nlinarith)
    obtain ⟨x₂, hx₂, h₂⟩ := walk_step a ha b hρ hdt hρdt (τ := τ₀ - n * dt) (by linarith) x₁ hx₁
    refine ⟨x₂, hx₂, ?_⟩
    have e : τ₀ - n * dt - dt = τ₀ - ((n + 1 : ℕ) : ℝ) * dt := by push_cast; ring
    rw [e] at h₂
    push_cast at h₂ ⊢
    linarith

end WalkAux

open WalkAux

theorem constrained_walk {m : ℕ} (hm : 0 < m) {s : ℝ} (hs : 1 ≤ s) {J : Type*} [Fintype J]
    (a : J → EuclideanSpace ℝ (Fin m)) (ha : ∀ j, ‖a j‖ = 1) (b : J → ℝ) (hb : ∀ j, 0 < b j)
    (hF : ∑ j, Ft s (b j) ≤ m) :
    ∃ x : EuclideanSpace ℝ (Fin m), (∀ j, inner ℝ (a j) x ≤ b j) ∧ 2 * m * (s - 3) ≤ ‖x‖ ^ 2 := by
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  by_cases hs3 : s ≤ 3
  · refine ⟨0, fun j => by simp [(hb j).le], ?_⟩
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    nlinarith
  rw [not_le] at hs3
  obtain ⟨N, hN⟩ : ∃ N : ℝ, N = Fintype.card J := ⟨_, rfl⟩
  have hN0 : 0 ≤ N := hN ▸ Nat.cast_nonneg _
  obtain ⟨n, hn⟩ := exists_nat_gt (2 * (s - 1) ^ 3 * N ^ 2 / m)
  have hn0 : (0:ℝ) < n := lt_of_le_of_lt (by positivity) hn
  obtain ⟨dt, hdt_def⟩ : ∃ dt : ℝ, dt = (s - 1) / n := ⟨_, rfl⟩
  have hdt : 0 ≤ dt := by rw [hdt_def]; exact div_nonneg (by linarith) hn0.le
  have hndt : (n:ℝ) * dt = s - 1 := by rw [hdt_def]; field_simp
  obtain ⟨ρ, hρ_def⟩ : ∃ ρ : ℝ, ρ = √(2 * m * dt) := ⟨_, rfl⟩
  have hρ0 : 0 ≤ ρ := hρ_def ▸ Real.sqrt_nonneg _
  have hρ2 : ρ ^ 2 = 2 * m * dt := by rw [hρ_def]; exact Real.sq_sqrt (by positivity)
  have hNρ : (s - 1) * N * ρ ≤ m := by
    have hn' : 2 * (s - 1) ^ 3 * N ^ 2 < m * n := by rw [div_lt_iff₀ hm'] at hn; linarith
    have e1 : ((s - 1) * N * ρ) ^ 2 * n = 2 * m * ((s - 1) ^ 2 * N ^ 2) * (n * dt) := by
      rw [mul_pow, hρ2]; ring
    rw [hndt] at e1
    have e2 : ((s - 1) * N * ρ) ^ 2 * n ≤ (m:ℝ) ^ 2 * n := by
      rw [e1]
      have : 0 ≤ s - 1 := by linarith
      nlinarith
    have e3 : ((s - 1) * N * ρ) ^ 2 ≤ (m:ℝ) ^ 2 := le_of_mul_le_mul_right e2 hn0
    have : 0 ≤ (s - 1) * N * ρ := by
      have : 0 ≤ s - 1 := by linarith
      positivity
    nlinarith
  have hτ : 1 ≤ s - n * dt := by rw [hndt]; linarith
  obtain ⟨x, hx, hpot⟩ := walk_iter a ha b hρ0 hdt hρ2.ge s n hτ 0 (fun j => by simp [(hb j).le])
  refine ⟨x, fun j => by linarith [hx j], ?_⟩
  have h0 : wpot a b s 0 = -∑ j, Ft s (b j) := by simp [wpot]
  have hfin : wpot a b (s - n * dt) x ≤ ‖x‖ ^ 2 / 2 := by
    unfold wpot
    have : 0 ≤ ∑ j, Ft (s - n * dt) (b j - inner ℝ (a j) x) :=
      Finset.sum_nonneg (fun j _ => Ft_nonneg (by linarith) (hx j))
    linarith
  rw [h0, hndt, ← hN] at hpot
  rw [hndt] at hfin
  nlinarith

end SpherePack
