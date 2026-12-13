module

public import Mathlib
public import Scholz.S5_8.MonomialIndep

@[expose] public section

/-!
# One-variable consequences of monomial identities (used for (19), (20), (25))

* exps_mem: if ∑ c_π x^{f_π} = ∑ q_b x^{e_b} on (0,1) with all c_π > 0, every f_π is some e_b.
* int_of_geom: if (∑ c_π x^{f_π}) (1 - x) = Q (1 - x^k) on (0,1) with c_π > 0 and Q ≠ 0, then
  k is an integer ("按指数模 1 分组，各组系数和都得是零，故 k_s 为整数").
-/

open Finset

namespace Scholz.S58

theorem exps_mem {ι κ : Type*} [DecidableEq ι] [DecidableEq κ] (P : Finset ι) (c f : ι → ℝ)
    (B : Finset κ) (q e : κ → ℝ) (hc : ∀ π ∈ P, 0 < c π)
    (h : ∀ x : ℝ, 0 < x → x < 1 → ∑ π ∈ P, c π * x ^ f π = ∑ b ∈ B, q b * x ^ e b) :
    ∀ π ∈ P, ∃ b ∈ B, e b = f π := by
  classical
  intro π0 hπ0
  have hcoef := coeff_eq_of_mono_sum_eq (d := 1) P c (fun π _ => f π) B q (fun b _ => e b)
    (by
      intro X hX
      have := h (X 0) (hX 0).1 (hX 0).2
      simpa [mono] using this) (fun _ => f π0)
  have hpos : 0 < ∑ π ∈ P.filter (fun π => (fun _ : Fin 1 => f π) = fun _ => f π0), c π := by
    apply Finset.sum_pos'
    · intro π hπ; exact (hc π (Finset.mem_filter.mp hπ).1).le
    · exact ⟨π0, Finset.mem_filter.mpr ⟨hπ0, rfl⟩, hc π0 hπ0⟩
  rw [hcoef] at hpos
  by_contra hno
  push_neg at hno
  have : B.filter (fun b => (fun _ : Fin 1 => e b) = fun _ => f π0) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro b hb heq
    exact hno b hb (congrFun heq 0)
  rw [this, Finset.sum_empty] at hpos
  exact lt_irrefl 0 hpos

/-- A real number is an integer. -/
def IsIntR (μ : ℝ) : Prop := ∃ n : ℤ, μ = n

theorem isIntR_add_one (μ : ℝ) : IsIntR (μ + 1) ↔ IsIntR μ := by
  constructor
  · rintro ⟨n, hn⟩; exact ⟨n - 1, by push_cast; linarith⟩
  · rintro ⟨n, hn⟩; exact ⟨n + 1, by push_cast; linarith⟩

/-- If (∑ c_π x^{f_π}) (1 - x) = Q (1 - x^k) on (0,1) with c_π > 0 and Q > 0, then every f_π
and k are natural numbers. -/
theorem nat_of_geom {ι : Type*} [DecidableEq ι] (P : Finset ι) (c f : ι → ℝ) (Q k : ℝ)
    (hc : ∀ π ∈ P, 0 < c π) (hQ : 0 < Q)
    (h : ∀ x : ℝ, 0 < x → x < 1 → (∑ π ∈ P, c π * x ^ f π) * (1 - x) = Q * (1 - x ^ k)) :
    (∀ π ∈ P, ∃ n : ℕ, f π = n) ∧ ∃ n : ℕ, k = n := by
  classical
  -- rearrange into two sums with positive coefficients
  have h' : ∀ x : ℝ, 0 < x → x < 1 →
      ∑ t ∈ P.disjSum ({()} : Finset Unit), (Sum.elim c (fun _ => Q) t) * x ^ (Sum.elim f (fun _ => k) t) =
      ∑ t ∈ P.disjSum ({()} : Finset Unit),
        (Sum.elim c (fun _ => Q) t) * x ^ (Sum.elim (fun π => f π + 1) (fun _ => (0:ℝ)) t) := by
    intro x hx0 hx1
    have := h x hx0 hx1
    simp only [Finset.sum_disjSum, Finset.sum_singleton, Sum.elim_inl, Sum.elim_inr, Real.rpow_zero,
      mul_one]
    have hx1' : ∀ π, x ^ (f π + 1) = x ^ f π * x := by
      intro π; rw [Real.rpow_add hx0, Real.rpow_one]
    simp only [hx1']
    have h3 : (∑ π ∈ P, c π * x ^ f π) * (1 - x) =
        ∑ π ∈ P, c π * x ^ f π - ∑ π ∈ P, c π * (x ^ f π * x) := by
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro π _; ring
    rw [h3] at this
    linarith
  have hmem := exps_mem _ _ _ _ _ _ (by
    intro t ht
    rcases t with π | u
    · exact hc π ((Finset.inl_mem_disjSum).mp ht)
    · exact hQ) h'
  -- each f π is 0 or some f π' + 1; and k likewise
  have hf : ∀ π ∈ P, f π = 0 ∨ ∃ π' ∈ P, f π = f π' + 1 := by
    intro π hπ
    obtain ⟨t, ht, he⟩ := hmem (Sum.inl π) (Finset.inl_mem_disjSum.mpr hπ)
    rcases t with π' | u
    · exact Or.inr ⟨π', Finset.inl_mem_disjSum.mp ht, by simpa using he.symm⟩
    · exact Or.inl (by simpa using he.symm)
  have hk : k = 0 ∨ ∃ π' ∈ P, k = f π' + 1 := by
    obtain ⟨t, ht, he⟩ := hmem (Sum.inr ()) (Finset.inr_mem_disjSum.mpr (Finset.mem_singleton_self _))
    rcases t with π' | u
    · exact Or.inr ⟨π', Finset.inl_mem_disjSum.mp ht, by simpa using he.symm⟩
    · exact Or.inl (by simpa using he.symm)
  have hnat : ∀ π ∈ P, ∃ n : ℕ, f π = n := by
    by_contra hcon
    push_neg at hcon
    set Bad := P.filter (fun π => ∀ n : ℕ, f π ≠ n) with hBad
    have hne : Bad.Nonempty := by
      obtain ⟨π, hπ, hn⟩ := hcon
      exact ⟨π, Finset.mem_filter.mpr ⟨hπ, hn⟩⟩
    obtain ⟨π, hπB, hmin⟩ := Finset.exists_min_image Bad f hne
    have hπ := (Finset.mem_filter.mp hπB)
    rcases hf π hπ.1 with h0 | ⟨π', hπ', h1⟩
    · exact hπ.2 0 (by simp [h0])
    · by_cases hb : π' ∈ Bad
      · have := hmin π' hb; linarith
      · have : ∃ n : ℕ, f π' = n := by
          by_contra hh; push_neg at hh
          exact hb (Finset.mem_filter.mpr ⟨hπ', hh⟩)
        obtain ⟨n, hn⟩ := this
        exact hπ.2 (n + 1) (by rw [h1, hn]; push_cast; ring)
  refine ⟨hnat, ?_⟩
  rcases hk with h0 | ⟨π', hπ', h1⟩
  · exact ⟨0, by simp [h0]⟩
  · obtain ⟨n, hn⟩ := hnat π' hπ'
    exact ⟨n + 1, by rw [h1, hn]; push_cast; ring⟩

/-- With k = n natural: the exponents f_π lie in {0, …, n - 1}. -/
theorem box_of_geom {ι : Type*} [DecidableEq ι] (P : Finset ι) (c f : ι → ℝ) (Q : ℝ) (n : ℕ)
    (hc : ∀ π ∈ P, 0 < c π)
    (h : ∀ x : ℝ, 0 < x → x < 1 → (∑ π ∈ P, c π * x ^ f π) * (1 - x) = Q * (1 - x ^ (n : ℝ))) :
    ∀ π ∈ P, ∃ b < n, f π = b := by
  classical
  have h' : ∀ x : ℝ, 0 < x → x < 1 →
      ∑ π ∈ P, c π * x ^ f π = ∑ b ∈ range n, Q * x ^ ((b : ℕ) : ℝ) := by
    intro x hx0 hx1
    have := h x hx0 hx1
    have hx : (1 - x) ≠ 0 := by linarith
    have hgeom : (∑ b ∈ range n, x ^ b) * (1 - x) = 1 - x ^ n := by
      have := geom_sum_mul_neg x n; linarith
    rw [Real.rpow_natCast, ← hgeom, ← mul_assoc] at this
    have := mul_right_cancel₀ hx this
    rw [this, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro b _; rw [Real.rpow_natCast]
  intro π hπ
  obtain ⟨b, hb, he⟩ := exps_mem P c f (range n) (fun _ => Q) (fun b => ((b : ℕ) : ℝ)) hc h' π hπ
  exact ⟨b, Finset.mem_range.mp hb, he.symm⟩

/-- A positive combination equal to a constant has only the exponent 0. -/
theorem zero_of_const {ι : Type*} [DecidableEq ι] (P : Finset ι) (c f : ι → ℝ) (Q : ℝ)
    (hc : ∀ π ∈ P, 0 < c π)
    (h : ∀ x : ℝ, 0 < x → x < 1 → ∑ π ∈ P, c π * x ^ f π = Q) :
    ∀ π ∈ P, f π = 0 := by
  classical
  have h' : ∀ x : ℝ, 0 < x → x < 1 →
      ∑ π ∈ P, c π * x ^ f π = ∑ b ∈ ({()} : Finset Unit), Q * x ^ (0:ℝ) := by
    intro x hx0 hx1; rw [h x hx0 hx1]; simp
  intro π hπ
  obtain ⟨b, _, he⟩ := exps_mem P c f ({()} : Finset Unit) (fun _ => Q) (fun _ => (0:ℝ)) hc h' π hπ
  exact he.symm

/-- The telescoping product behind (19). -/
theorem telescope19 (D X : ℕ → ℝ) :
    ∀ m : ℕ, (∀ j, 1 ≤ j → j ≤ m + 1 → 1 - D j ≠ 0) → (∀ j, 1 ≤ j → j ≤ m → 1 - X j ≠ 0) →
      (∏ j ∈ Icc 1 m, (1 - X j) / (1 - D j)) *
      ((1 - D 1) * ∏ s ∈ Icc 1 m, (1 - D (s + 1)) / (1 - X s)) = 1 - D (m + 1) := by
  intro m
  induction m with
  | zero => intro _ _; simp
  | succ m ih =>
    intro hD hX
    rw [Finset.prod_Icc_succ_top (by omega), Finset.prod_Icc_succ_top (by omega)]
    have h1 := hD (m + 1) (by omega) (by omega)
    have h2 := hX (m + 1) (by omega) (by omega)
    have ih := ih (fun j h1 h2 => hD j h1 (by omega)) (fun j h1 h2 => hX j h1 (by omega))
    calc (∏ j ∈ Icc 1 m, (1 - X j) / (1 - D j)) * ((1 - X (m + 1)) / (1 - D (m + 1))) *
          ((1 - D 1) * ((∏ s ∈ Icc 1 m, (1 - D (s + 1)) / (1 - X s)) *
            ((1 - D (m + 1 + 1)) / (1 - X (m + 1)))))
        = ((∏ j ∈ Icc 1 m, (1 - X j) / (1 - D j)) *
            ((1 - D 1) * ∏ s ∈ Icc 1 m, (1 - D (s + 1)) / (1 - X s))) *
          ((1 - X (m + 1)) / (1 - D (m + 1)) * ((1 - D (m + 1 + 1)) / (1 - X (m + 1)))) := by ring
      _ = 1 - D (m + 1 + 1) := by
          rw [ih]; field_simp

end Scholz.S58
