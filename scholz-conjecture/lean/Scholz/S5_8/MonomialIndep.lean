module

public import Mathlib

@[expose] public section

/-!
# Linear independence of real-exponent monomials on (0,1)^d

Used in §5.3 (式 (19)、(20)) and §7 (式 (25)→(26)) of COUNTEREXAMPLE.md:
有限个不同实指数的单项式线性无关，可令变量依次趋于零，从最小指数逐项比较。
-/

open Finset Filter Topology

namespace Scholz.S58

/-- One variable: if the sum of a i * x ^ e i vanishes on (0,1), then for every exponent mu
the coefficients with e i = mu sum to zero. -/
theorem coeff_sum_zero_of_rpow_sum_zero {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (a : ι → ℝ) (e : ι → ℝ)
    (h : ∀ x : ℝ, 0 < x → x < 1 → ∑ i ∈ s, a i * x ^ e i = 0) :
    ∀ μ : ℝ, ∑ i ∈ s.filter (fun i => e i = μ), a i = 0 := by
  classical
  suffices H : ∀ n : ℕ, ∀ s : Finset ι, (s.image e).card ≤ n →
      (∀ x : ℝ, 0 < x → x < 1 → ∑ i ∈ s, a i * x ^ e i = 0) →
      ∀ μ : ℝ, ∑ i ∈ s.filter (fun i => e i = μ), a i = 0 from
    H _ s le_rfl h
  intro n
  induction n with
  | zero =>
    intro s hs _ μ
    have : s = ∅ := by
      rw [Nat.le_zero, Finset.card_eq_zero, Finset.image_eq_empty] at hs; exact hs
    simp [this]
  | succ n ih =>
    intro s hs hsum μ
    rcases s.eq_empty_or_nonempty with hse | hne
    · simp [hse]
    set E := s.image e with hE
    have hEne : E.Nonempty := hne.image e
    set μ0 := E.min' hEne with hμ0
    have hμ0le : ∀ i ∈ s, μ0 ≤ e i := fun i hi =>
      Finset.min'_le _ _ (Finset.mem_image_of_mem e hi)
    have hstep : ∑ i ∈ s.filter (fun i => e i = μ0), a i = 0 := by
      let g : ℝ → ℝ := fun x => ∑ i ∈ s, a i * x ^ (e i - μ0)
      have hlim : Tendsto g (𝓝[>] 0)
          (𝓝 (∑ i ∈ s, a i * (if e i = μ0 then 1 else 0))) := by
        apply tendsto_finsetSum
        intro i hi
        apply Tendsto.const_mul
        by_cases hei : e i = μ0
        · simp only [hei, sub_self, Real.rpow_zero, ite_true]
          exact tendsto_const_nhds
        · have hpos : 0 < e i - μ0 := by
            have := hμ0le i hi
            exact sub_pos.mpr (lt_of_le_of_ne this (Ne.symm hei))
          simp only [hei, ite_false]
          have hc : ContinuousAt (fun x : ℝ => x ^ (e i - μ0)) 0 :=
            Real.continuousAt_rpow_const 0 _ (Or.inr hpos.le)
          have : Tendsto (fun x : ℝ => x ^ (e i - μ0)) (𝓝 0) (𝓝 ((0:ℝ) ^ (e i - μ0))) := hc
          rw [Real.zero_rpow hpos.ne'] at this
          exact this.mono_left nhdsWithin_le_nhds
      have hzero : g =ᶠ[𝓝[>] 0] fun _ => 0 := by
        have hmem : Set.Ioo (0:ℝ) 1 ∈ 𝓝[>] (0:ℝ) := Ioo_mem_nhdsGT (by norm_num)
        filter_upwards [hmem] with x hx
        have hx0 : 0 < x := hx.1
        have h1 := hsum x hx.1 hx.2
        have hxμ : 0 < x ^ μ0 := Real.rpow_pos_of_pos hx0 _
        have : g x * x ^ μ0 = 0 := by
          simp only [g, Finset.sum_mul]
          rw [← h1]
          apply Finset.sum_congr rfl
          intro i _
          rw [mul_assoc, ← Real.rpow_add hx0]
          congr 2
          ring
        rcases mul_eq_zero.mp this with h | h
        · exact h
        · exact absurd h hxμ.ne'
      have hlim0 : Tendsto g (𝓝[>] 0) (𝓝 0) :=
        (tendsto_congr' hzero).mpr tendsto_const_nhds
      have := tendsto_nhds_unique hlim hlim0
      rw [← this, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro i _
      split_ifs <;> simp
    set s' := s.filter (fun i => e i ≠ μ0) with hs'
    have hcard : (s'.image e).card ≤ n := by
      have hsub : s'.image e ⊆ E.erase μ0 := by
        intro y hy
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hy
        rw [hs', Finset.mem_filter] at hi
        exact Finset.mem_erase.mpr ⟨hi.2, Finset.mem_image_of_mem e hi.1⟩
      have hmem : μ0 ∈ E := Finset.min'_mem _ _
      have := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem hmem] at this
      omega
    have hsum' : ∀ x : ℝ, 0 < x → x < 1 → ∑ i ∈ s', a i * x ^ e i = 0 := by
      intro x hx0 hx1
      have h1 := hsum x hx0 hx1
      have hsplit := Finset.sum_filter_add_sum_filter_not s (fun i => e i = μ0)
        (fun i => a i * x ^ e i)
      have hfirst : ∑ i ∈ s.filter (fun i => e i = μ0), a i * x ^ e i =
          (∑ i ∈ s.filter (fun i => e i = μ0), a i) * x ^ μ0 := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro i hi
        rw [(Finset.mem_filter.mp hi).2]
      rw [hfirst, hstep, zero_mul, zero_add, h1] at hsplit
      rw [hs']
      simp only [ne_eq]
      linarith [hsplit]
    by_cases hμ : μ = μ0
    · rw [hμ]; exact hstep
    · have := ih s' hcard hsum' μ
      rw [hs', Finset.filter_filter] at this
      rw [← this]
      apply Finset.sum_congr _ (fun _ _ => rfl)
      ext i
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨hi, he⟩; exact ⟨hi, by rw [he]; exact hμ, he⟩
      · rintro ⟨hi, _, he⟩; exact ⟨hi, he⟩

/-- The monomial prod_j X j ^ z j. -/
noncomputable def mono {d : ℕ} (X z : Fin d → ℝ) : ℝ := ∏ j, X j ^ z j

/-- Several variables: if the monomial sum vanishes on (0,1)^d, then for every exponent
vector z the coefficients with e i = z sum to zero. -/
theorem coeff_sum_zero_of_mono_sum_zero {ι : Type*} [DecidableEq ι] :
    ∀ (d : ℕ) (s : Finset ι) (a : ι → ℝ) (e : ι → Fin d → ℝ),
    (∀ X : Fin d → ℝ, (∀ j, 0 < X j ∧ X j < 1) → ∑ i ∈ s, a i * mono X (e i) = 0) →
    ∀ z : Fin d → ℝ, ∑ i ∈ s.filter (fun i => e i = z), a i = 0 := by
  classical
  intro d
  induction d with
  | zero =>
    intro s a e h z
    have h1 := h (fun _ => 1/2) (fun j => j.elim0)
    simp only [mono, Finset.univ_eq_empty, Finset.prod_empty, mul_one] at h1
    have : s.filter (fun i => e i = z) = s := by
      apply Finset.filter_true_of_mem
      intro i _
      funext j; exact j.elim0
    rw [this, h1]
  | succ d ih =>
    intro s a e h z
    have h1 : ∀ X' : Fin d → ℝ, (∀ j, 0 < X' j ∧ X' j < 1) → ∀ μ : ℝ,
        ∑ i ∈ s.filter (fun i => e i 0 = μ), a i * mono X' (Fin.tail (e i)) = 0 := by
      intro X' hX' μ
      apply coeff_sum_zero_of_rpow_sum_zero s (fun i => a i * mono X' (Fin.tail (e i)))
        (fun i => e i 0)
      intro x hx0 hx1
      have := h (Fin.cons x X') (by
        intro j
        refine Fin.cases ?_ ?_ j
        · simpa using And.intro hx0 hx1
        · intro j; simpa using hX' j)
      rw [← this]
      apply Finset.sum_congr rfl
      intro i _
      simp only [mono, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, Fin.tail]
      ring
    have h2 := ih (s.filter (fun i => e i 0 = z 0)) a (fun i => Fin.tail (e i))
      (fun X' hX' => h1 X' hX' (z 0)) (Fin.tail z)
    rw [Finset.filter_filter] at h2
    rw [← h2]
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext i
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hi, rfl⟩; exact ⟨hi, rfl, rfl⟩
    · rintro ⟨hi, h0, ht⟩
      refine ⟨hi, ?_⟩
      funext j
      refine Fin.cases ?_ ?_ j
      · exact h0
      · intro j
        have := congrFun ht j
        simpa [Fin.tail] using this

/-- Comparing coefficients of two monomial sums that agree on (0,1)^d. -/
theorem coeff_eq_of_mono_sum_eq {ι κ : Type*} [DecidableEq ι] [DecidableEq κ] {d : ℕ}
    (s : Finset ι) (a : ι → ℝ) (e : ι → Fin d → ℝ)
    (t : Finset κ) (b : κ → ℝ) (e' : κ → Fin d → ℝ)
    (h : ∀ X : Fin d → ℝ, (∀ j, 0 < X j ∧ X j < 1) →
      ∑ i ∈ s, a i * mono X (e i) = ∑ i ∈ t, b i * mono X (e' i)) :
    ∀ z : Fin d → ℝ, ∑ i ∈ s.filter (fun i => e i = z), a i =
      ∑ i ∈ t.filter (fun i => e' i = z), b i := by
  classical
  intro z
  let u : Finset (ι ⊕ κ) := s.map Function.Embedding.inl ∪ t.map Function.Embedding.inr
  let A : ι ⊕ κ → ℝ := Sum.elim a (fun i => - b i)
  let E : ι ⊕ κ → Fin d → ℝ := Sum.elim e e'
  have hdisj : Disjoint (s.map Function.Embedding.inl) (t.map Function.Embedding.inr) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [Finset.mem_map, Function.Embedding.inl_apply,
      Function.Embedding.inr_apply] at hx1 hx2
    obtain ⟨_, _, rfl⟩ := hx1
    obtain ⟨_, _, h⟩ := hx2
    cases h
  have hu : ∀ X : Fin d → ℝ, (∀ j, 0 < X j ∧ X j < 1) → ∑ i ∈ u, A i * mono X (E i) = 0 := by
    intro X hX
    rw [Finset.sum_union hdisj]
    simp only [Finset.sum_map, Function.Embedding.inl_apply, Function.Embedding.inr_apply,
      A, E, Sum.elim_inl, Sum.elim_inr, neg_mul, Finset.sum_neg_distrib]
    rw [h X hX]; ring
  have := coeff_sum_zero_of_mono_sum_zero d u A E hu z
  rw [Finset.filter_union, Finset.sum_union (Finset.disjoint_filter_filter hdisj)] at this
  rw [Finset.filter_map, Finset.filter_map, Finset.sum_map, Finset.sum_map] at this
  simp only [Function.comp_def, Function.Embedding.inl_apply, Function.Embedding.inr_apply,
    A, E, Sum.elim_inl, Sum.elim_inr, Finset.sum_neg_distrib] at this
  linarith

/-- The monomial over an arbitrary finite index type. -/
noncomputable def monoF {κ : Type*} [Fintype κ] (X z : κ → ℝ) : ℝ := ∏ j, X j ^ z j

/-- Comparing coefficients of two monomial sums over an arbitrary finite index type. -/
theorem coeff_eq_of_monoF_sum_eq {ι κ' κ : Type*} [DecidableEq ι] [DecidableEq κ'] [Fintype κ]
    [DecidableEq κ]
    (s : Finset ι) (a : ι → ℝ) (e : ι → κ → ℝ)
    (t : Finset κ') (b : κ' → ℝ) (e' : κ' → κ → ℝ)
    (h : ∀ X : κ → ℝ, (∀ j, 0 < X j ∧ X j < 1) →
      ∑ i ∈ s, a i * monoF X (e i) = ∑ i ∈ t, b i * monoF X (e' i)) :
    ∀ z : κ → ℝ, ∑ i ∈ s.filter (fun i => e i = z), a i =
      ∑ i ∈ t.filter (fun i => e' i = z), b i := by
  classical
  set n := Fintype.card κ
  let eqv : κ ≃ Fin n := Fintype.equivFin κ
  have key := coeff_eq_of_mono_sum_eq (d := n) s a (fun i => e i ∘ eqv.symm) t b
    (fun i => e' i ∘ eqv.symm) (by
      intro X hX
      have := h (X ∘ eqv) (fun j => hX (eqv j))
      have hm : ∀ z : κ → ℝ, mono X (z ∘ eqv.symm) = monoF (X ∘ eqv) z := by
        intro z
        unfold mono monoF
        rw [← Equiv.prod_comp eqv]
        simp [Function.comp_def]
      simp only [hm]
      exact this)
  intro z
  have := key (z ∘ eqv.symm)
  convert this using 2
  · ext i; simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hi, rfl⟩; exact ⟨hi, rfl⟩
    · rintro ⟨hi, h⟩; refine ⟨hi, ?_⟩
      funext j; have := congrFun h (eqv j); simpa using this
  · ext i; simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hi, rfl⟩; exact ⟨hi, rfl⟩
    · rintro ⟨hi, h⟩; refine ⟨hi, ?_⟩
      funext j; have := congrFun h (eqv j); simpa using this

end Scholz.S58
