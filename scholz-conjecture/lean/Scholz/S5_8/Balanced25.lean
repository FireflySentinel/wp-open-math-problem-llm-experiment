module

public import Mathlib
public import Scholz.S5_8.Flow

@[expose] public section

/-!
# §7: from (25) to the flow (26)

"把 (25) 乘 ∏_s K_s(X_s)，并用 K_p(X_p)(1 − X_p) = 1 − X_p^{k_p}。由单项式系数相等，得到以下有向流。"

FlowData.balanced_of_eq25: if for all X ∈ (0,1)^d
  1 - X^h = ∑_π c_π X^{f_π} (1 - X_{p(π)}) / ∏_{s < p(π)} K_s(X_s),   K_s(x) = ∑_{b < k_s} x^b,
then the flow data is Balanced.
-/

open Finset

namespace Scholz.S58

/-- K(x) = 1 + x + ⋯ + x^{k-1}. -/
noncomputable def geomK (k : ℕ) (x : ℝ) : ℝ := ∑ b ∈ range k, x ^ b

theorem geomK_pos {k : ℕ} (hk : 1 ≤ k) {x : ℝ} (hx : 0 < x) : 0 < geomK k x := by
  unfold geomK
  apply Finset.sum_pos (fun b _ => pow_pos hx b)
  exact ⟨0, Finset.mem_range.mpr (by omega)⟩

theorem one_sub_mul_geomK (k : ℕ) (x : ℝ) : (1 - x) * geomK k x = 1 - x ^ k := by
  unfold geomK
  have := geom_sum_mul_neg x k
  rw [mul_comm]; linarith

variable {d : ℕ}

theorem mono_add {X : Fin d → ℝ} (hX : ∀ j, 0 < X j) (u v : Fin d → ℝ) :
    mono X (u + v) = mono X u * mono X v := by
  unfold mono
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro j _
  simp only [Pi.add_apply]
  rw [Real.rpow_add (hX j)]

theorem mono_ncast (X : Fin d → ℝ) (b : Fin d → ℕ) : mono X (ncast b) = ∏ j, X j ^ b j := by
  unfold mono ncast
  apply Finset.prod_congr rfl
  intro j _
  rw [Real.rpow_natCast]

/-- ∏_s K_s(X_s) = ∑_{b ∈ box} X^b. -/
theorem prod_geomK (k : Fin d → ℕ) (X : Fin d → ℝ) :
    ∏ s, geomK (k s) (X s) = ∑ b ∈ box k, mono X (ncast b) := by
  unfold geomK box
  rw [Finset.prod_univ_sum]
  apply Finset.sum_congr rfl
  intro b _
  rw [mono_ncast]

/-- ∏_{s > p} K_s(X_s) = ∑_{b ∈ boxAbove p} X^b. -/
theorem prod_geomK_above (k : Fin d → ℕ) (X : Fin d → ℝ) (p : Fin d) :
    ∏ s, (if p < s then geomK (k s) (X s) else 1) = ∑ b ∈ boxAbove k p, mono X (ncast b) := by
  unfold boxAbove
  have : ∀ s, (if p < s then geomK (k s) (X s) else 1) =
      ∑ b ∈ (if p < s then Finset.range (k s) else {0}), X s ^ b := by
    intro s
    split_ifs
    · rfl
    · simp
  simp only [this]
  rw [Finset.prod_univ_sum]
  apply Finset.sum_congr rfl
  intro b _
  rw [mono_ncast]

theorem mono_stepN {ι : Type*} [DecidableEq ι] (D : FlowData d ι) {X : Fin d → ℝ}
    (e : ι × (Fin d → ℕ)) : mono X (ncast (D.stepN e)) = X (D.p e.1) ^ D.k (D.p e.1) := by
  rw [mono_ncast]
  unfold FlowData.stepN
  rw [Finset.prod_eq_single (D.p e.1)]
  · simp
  · intro j _ hj; simp [Pi.single_apply, hj]
  · simp

namespace FlowData

variable {ι : Type*} [DecidableEq ι] (D : FlowData d ι)

/-- §7: (25) implies the coefficient identity (26). -/
theorem balanced_of_eq25 (hP : D.Pos)
    (h25 : ∀ X : Fin d → ℝ, (∀ j, 0 < X j ∧ X j < 1) →
      1 - mono X D.h = ∑ π ∈ D.T, D.c π * mono X (D.f π) * (1 - X (D.p π)) /
        ∏ s ∈ Finset.univ.filter (· < D.p π), geomK (D.k s) (X s)) :
    D.Balanced := by
  classical
  -- the monomial identity
  have hfun : ∀ X : Fin d → ℝ, (∀ j, 0 < X j ∧ X j < 1) →
      ∑ t ∈ (box D.k).disjSum (box D.k),
        (Sum.elim (fun _ => (1:ℝ)) (fun _ => (-1:ℝ)) t) *
          mono X (Sum.elim (fun b => ncast b) (fun b => ncast b + D.h) t) =
      ∑ t ∈ D.edges.disjSum D.edges,
        (Sum.elim (fun e => D.wt e) (fun e => -D.wt e) t) *
          mono X (Sum.elim D.tail D.head t) := by
    intro X hX
    have hX0 : ∀ j, 0 < X j := fun j => (hX j).1
    have hPipos : 0 < ∏ s, geomK (D.k s) (X s) :=
      Finset.prod_pos (fun s _ => geomK_pos (hP.k_pos s) (hX0 s))
    have h := h25 X hX
    have hL : (1 - mono X D.h) * ∏ s, geomK (D.k s) (X s) =
        ∑ b ∈ box D.k, mono X (ncast b) - ∑ b ∈ box D.k, mono X (ncast b + D.h) := by
      rw [prod_geomK, sub_mul, one_mul, Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl; intro b _
      rw [mono_add hX0, mul_comm]
    have hR : (∑ π ∈ D.T, D.c π * mono X (D.f π) * (1 - X (D.p π)) /
        ∏ s ∈ Finset.univ.filter (· < D.p π), geomK (D.k s) (X s)) * ∏ s, geomK (D.k s) (X s) =
        ∑ π ∈ D.T, ∑ b ∈ boxAbove D.k (D.p π),
          (D.c π * mono X (D.f π + ncast b) -
            D.c π * mono X (D.f π + ncast b + ncast (D.stepN (π, b)))) := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro π _
      set p := D.p π
      have hsplit := Finset.prod_filter_mul_prod_filter_not (Finset.univ : Finset (Fin d))
        (fun s => s < p) (fun s => geomK (D.k s) (X s))
      have hlow : 0 < ∏ s ∈ Finset.univ.filter (· < p), geomK (D.k s) (X s) :=
        Finset.prod_pos (fun s _ => geomK_pos (hP.k_pos s) (hX0 s))
      have hge : ∏ s ∈ Finset.univ.filter (fun s => ¬ s < p), geomK (D.k s) (X s) =
          geomK (D.k p) (X p) * ∏ s, (if p < s then geomK (D.k s) (X s) else 1) := by
        rw [Finset.prod_ite, Finset.prod_const_one, mul_one]
        have : Finset.univ.filter (fun s => ¬ s < p) = insert p (Finset.univ.filter (fun s => p < s)) := by
          ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
          constructor
          · intro h; rcases lt_or_eq_of_le (not_lt.mp h) with h' | h'
            · exact Or.inr h'
            · exact Or.inl h'.symm
          · rintro (h | h)
            · rw [h]; exact lt_irrefl _
            · exact not_lt.mpr h.le
        rw [this, Finset.prod_insert (by simp)]
      rw [prod_geomK_above] at hge
      rw [← hsplit, hge]
      have hlow' := hlow.ne'
      have e : D.c π * mono X (D.f π) * (1 - X p) /
          (∏ s ∈ Finset.univ.filter (· < p), geomK (D.k s) (X s)) *
          ((∏ s ∈ Finset.univ.filter (· < p), geomK (D.k s) (X s)) *
            (geomK (D.k p) (X p) * ∑ b ∈ boxAbove D.k p, mono X (ncast b))) =
          D.c π * mono X (D.f π) * ((1 - X p) * geomK (D.k p) (X p)) *
            ∑ b ∈ boxAbove D.k p, mono X (ncast b) := by
        field_simp <;> ring
      rw [e, one_sub_mul_geomK, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro b _
      have hms : mono X (ncast (D.stepN (π, b))) = X p ^ D.k p := mono_stepN D (π, b)
      rw [mono_add hX0, mono_add hX0, mono_add hX0, hms]
      ring
    have hmain := congrArg (· * ∏ s, geomK (D.k s) (X s)) h
    rw [hL, hR] at hmain
    -- rewrite both sides as the disjoint sums
    rw [Finset.sum_disjSum, Finset.sum_disjSum]
    simp only [Sum.elim_inl, Sum.elim_inr, one_mul, neg_mul, Finset.sum_neg_distrib, ← sub_eq_add_neg]
    rw [hmain]
    -- the double sum over π and b is the sum over the edges
    have hedge : ∀ F : ι × (Fin d → ℕ) → ℝ, ∑ e ∈ D.edges, F e =
        ∑ π ∈ D.T, ∑ b ∈ boxAbove D.k (D.p π), F (π, b) := by
      intro F
      unfold edges
      rw [Finset.sum_filter, Finset.sum_product]
      apply Finset.sum_congr rfl
      intro π _
      rw [← Finset.sum_filter]
      apply Finset.sum_congr _ (fun _ _ => rfl)
      ext b
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨_, h⟩; exact h
      · intro h; exact ⟨boxAbove_subset hP _ h, h⟩
    rw [hedge (fun e => D.wt e * mono X (D.tail e)), hedge (fun e => D.wt e * mono X (D.head e)),
      ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro π _
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro b _
    simp only [wt, tail, head]
  -- compare coefficients
  intro z
  have hc := coeff_eq_of_mono_sum_eq _ _ _ _ _ _ hfun z
  rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_disjSum, Finset.sum_disjSum] at hc
  have k1 : ∀ x ∈ box D.k, (if Sum.elim (fun b => ncast b) (fun b => ncast b + D.h)
      (Sum.inl x : (Fin d → ℕ) ⊕ (Fin d → ℕ)) = z
      then Sum.elim (fun _ => (1:ℝ)) (fun _ => (-1:ℝ)) (Sum.inl x : (Fin d → ℕ) ⊕ (Fin d → ℕ)) else 0) =
      (if z = ncast x then 1 else 0) := by
    intro x _
    split_ifs with h1 h2 h2
    · rfl
    · exact absurd (by simpa using h1.symm) h2
    · exact absurd (by simpa using h2.symm) h1
    · rfl
  have k2 : ∀ x ∈ box D.k, (if Sum.elim (fun b => ncast b) (fun b => ncast b + D.h)
      (Sum.inr x : (Fin d → ℕ) ⊕ (Fin d → ℕ)) = z
      then Sum.elim (fun _ => (1:ℝ)) (fun _ => (-1:ℝ)) (Sum.inr x : (Fin d → ℕ) ⊕ (Fin d → ℕ)) else 0) =
      -(if z = ncast x + D.h then 1 else 0) := by
    intro x _
    split_ifs with h1 h2 h2
    · rfl
    · exact absurd (by simpa using h1.symm) h2
    · exact absurd (by simpa using h2.symm) h1
    · simp
  have k3 : ∀ e ∈ D.edges, (if Sum.elim D.tail D.head
      (Sum.inl e : (ι × (Fin d → ℕ)) ⊕ (ι × (Fin d → ℕ))) = z
      then Sum.elim (fun e => D.wt e) (fun e => -D.wt e)
        (Sum.inl e : (ι × (Fin d → ℕ)) ⊕ (ι × (Fin d → ℕ))) else 0) =
      (if D.tail e = z then D.wt e else 0) := by
    intro e _
    split_ifs with h1 h2 h2
    · rfl
    · exact absurd (by simpa using h1) h2
    · exact absurd (by simpa using h2) h1
    · rfl
  have k4 : ∀ e ∈ D.edges, (if Sum.elim D.tail D.head
      (Sum.inr e : (ι × (Fin d → ℕ)) ⊕ (ι × (Fin d → ℕ))) = z
      then Sum.elim (fun e => D.wt e) (fun e => -D.wt e)
        (Sum.inr e : (ι × (Fin d → ℕ)) ⊕ (ι × (Fin d → ℕ))) else 0) =
      -(if D.head e = z then D.wt e else 0) := by
    intro e _
    split_ifs with h1 h2 h2
    · rfl
    · exact absurd (by simpa using h1) h2
    · exact absurd (by simpa using h2) h1
    · simp
  rw [Finset.sum_congr rfl k1, Finset.sum_congr rfl k2, Finset.sum_congr rfl k3,
    Finset.sum_congr rfl k4, Finset.sum_neg_distrib, Finset.sum_neg_distrib] at hc
  unfold outflow inflow supply demand
  rw [Finset.sum_filter, Finset.sum_filter]
  linarith

end FlowData

end Scholz.S58
