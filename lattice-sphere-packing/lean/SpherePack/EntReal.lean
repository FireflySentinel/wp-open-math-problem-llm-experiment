import Mathlib

/-!
# Real-number lemmas for Lemma 4 / Lemma 5 of the proof
-/

open Finset Real

noncomputable section
namespace SpherePack
namespace EntAux

/-- two-term log-sum inequality -/
lemma logsum2 {u1 u2 v1 v2 : ℝ} (hu1 : 0 ≤ u1) (hu2 : 0 ≤ u2) (hv1 : 0 ≤ v1) (hv2 : 0 ≤ v2)
    (h1 : 0 < u1 → 0 < v1) (h2 : 0 < u2 → 0 < v2) :
    (u1 + u2) * log ((u1 + u2) / (v1 + v2)) ≤ u1 * log (u1 / v1) + u2 * log (u2 / v2) := by
  rcases eq_or_lt_of_le hu1 with e1 | p1 <;> rcases eq_or_lt_of_le hu2 with e2 | p2
  · rw [← e1, ← e2]; simp
  · rw [← e1]; simp only [zero_add, zero_div, Real.log_zero, mul_zero]
    have q2 := h2 p2
    refine mul_le_mul_of_nonneg_left (Real.log_le_log (div_pos p2 (by linarith)) ?_) hu2
    exact div_le_div_of_nonneg_left hu2 q2 (by linarith)
  · rw [← e2]; simp only [add_zero, zero_div, Real.log_zero, mul_zero]
    have q1 := h1 p1
    refine mul_le_mul_of_nonneg_left (Real.log_le_log (div_pos p1 (by linarith)) ?_) hu1
    exact div_le_div_of_nonneg_left hu1 q1 (by linarith)
  · have q1 := h1 p1
    have q2 := h2 p2
    set U := u1 + u2
    set V := v1 + v2
    have hU : 0 < U := by positivity
    have hV : 0 < V := by positivity
    have k1 : u1 - v1 * U / V ≤ u1 * (log (u1 / v1) - log (U / V)) := by
      rw [← Real.log_div (div_pos p1 q1).ne' (div_pos hU hV).ne']
      have := Real.one_sub_inv_le_log_of_pos (div_pos (div_pos p1 q1) (div_pos hU hV))
      have e : (u1 / v1 / (U / V))⁻¹ = v1 * U / (u1 * V) := by field_simp
      rw [e] at this
      have := mul_le_mul_of_nonneg_left this hu1
      have e2 : u1 * (1 - v1 * U / (u1 * V)) = u1 - v1 * U / V := by field_simp
      linarith
    have k2 : u2 - v2 * U / V ≤ u2 * (log (u2 / v2) - log (U / V)) := by
      rw [← Real.log_div (div_pos p2 q2).ne' (div_pos hU hV).ne']
      have := Real.one_sub_inv_le_log_of_pos (div_pos (div_pos p2 q2) (div_pos hU hV))
      have e : (u2 / v2 / (U / V))⁻¹ = v2 * U / (u2 * V) := by field_simp
      rw [e] at this
      have := mul_le_mul_of_nonneg_left this hu2
      have e2 : u2 * (1 - v2 * U / (u2 * V)) = u2 - v2 * U / V := by field_simp
      linarith
    have e3 : u1 - v1 * U / V + (u2 - v2 * U / V) = 0 := by
      have : v1 * U / V + v2 * U / V = U := by
        rw [← add_div, ← add_mul, show v1 + v2 = V from rfl]; field_simp
      linarith
    nlinarith

/-- (11) in real form: with x = min θ a and y = (θ - a)_+ -/
lemma lemma4_real {ι : Type*} (s : Finset ι) (w θ : ι → ℝ) (a : ℝ) (ha0 : 0 ≤ a)
    (hw : ∀ i ∈ s, 0 < w i) (hθ0 : ∀ i ∈ s, 0 ≤ θ i) (hθ1 : ∀ i ∈ s, θ i ≤ 1) :
    (∑ i ∈ s, w i * θ i) * log ((∑ i ∈ s, w i) / ∑ i ∈ s, w i * θ i) ≤
      ∑ i ∈ s, w i * negMulLog (θ i) +
        ∑ i ∈ s, w i * (max (a - θ i) 0 + log ((∑ i ∈ s, w i) / w i) * max (θ i - a) 0) := by
  set W := ∑ i ∈ s, w i with hWdef
  set cS := ∑ i ∈ s, w i * θ i with hcSdef
  have hW : ∀ i ∈ s, w i ≤ W := fun i hi => Finset.single_le_sum (fun j hj => (hw j hj).le) hi
  have hcS0 : 0 ≤ cS := Finset.sum_nonneg (fun i hi => mul_nonneg (hw i hi).le (hθ0 i hi))
  have hcSW : cS ≤ W := Finset.sum_le_sum (fun i hi => by
    have := mul_le_mul_of_nonneg_left (hθ1 i hi) (hw i hi).le; linarith)
  have hR2 : 0 ≤ ∑ i ∈ s, w i * (max (a - θ i) 0 + log (W / w i) * max (θ i - a) 0) := by
    refine Finset.sum_nonneg (fun i hi => mul_nonneg (hw i hi).le
      (add_nonneg (le_max_right _ _) (mul_nonneg ?_ (le_max_right _ _))))
    exact Real.log_nonneg (by rw [le_div_iff₀ (hw i hi)]; linarith [hW i hi])
  have hR1 : 0 ≤ ∑ i ∈ s, w i * negMulLog (θ i) :=
    Finset.sum_nonneg (fun i hi => mul_nonneg (hw i hi).le
      (Real.negMulLog_nonneg (hθ0 i hi) (hθ1 i hi)))
  rcases eq_or_lt_of_le hcS0 with hc | hc
  · rw [← hc, zero_mul]; linarith
  have hWpos : 0 < W := lt_of_lt_of_le hc hcSW
  have hsplit : cS * log (W / cS) = ∑ i ∈ s, w i * negMulLog (θ i) +
      ∑ i ∈ s, w i * (θ i * log (θ i / (cS / W))) := by
    rw [← Finset.sum_add_distrib, hcSdef, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun i hi => ?_)
    rcases eq_or_lt_of_le (hθ0 i hi) with h0 | h0
    · rw [← h0]; simp
    · rw [negMulLog, Real.log_div h0.ne' (div_pos hc hWpos).ne', Real.log_div hc.ne' hWpos.ne',
        Real.log_div hWpos.ne' hc.ne']
      ring
  rw [hsplit]
  set x : ι → ℝ := fun i => min (θ i) a with hx
  set y : ι → ℝ := fun i => max (θ i - a) 0 with hy
  set X := ∑ i ∈ s, w i * x i with hX
  set Y := ∑ i ∈ s, w i * y i with hY
  have hxy : ∀ i, θ i = x i + y i := by
    intro i; simp only [hx, hy]
    rcases le_total (θ i) a with h | h
    · rw [min_eq_left h, max_eq_right (by linarith)]; ring
    · rw [min_eq_right h, max_eq_left (by linarith)]; ring
  have hx0 : ∀ i ∈ s, 0 ≤ x i := fun i hi => le_min (hθ0 i hi) ha0
  have hy0 : ∀ i, 0 ≤ y i := fun i => le_max_right _ _
  have hxa : ∀ i, x i ≤ a := fun i => min_le_right _ _
  have hXY : cS = X + Y := by
    rw [hcSdef, hX, hY, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun i _ => by rw [hxy i]; ring)
  have hX0 : 0 ≤ X := Finset.sum_nonneg (fun i hi => mul_nonneg (hw i hi).le (hx0 i hi))
  have hY0 : 0 ≤ Y := Finset.sum_nonneg (fun i hi => mul_nonneg (hw i hi).le (hy0 i))
  have hwxX : ∀ i ∈ s, w i * x i ≤ X := fun i hi =>
    Finset.single_le_sum (f := fun i => w i * x i) (fun j hj => mul_nonneg (hw j hj).le (hx0 j hj)) hi
  have hwyY : ∀ i ∈ s, w i * y i ≤ Y := fun i hi =>
    Finset.single_le_sum (f := fun i => w i * y i) (fun j hj => mul_nonneg (hw j hj).le (hy0 j)) hi
  have hls : ∀ i ∈ s, θ i * log (θ i / (cS / W)) ≤
      x i * log (x i / (X / W)) + y i * log (y i / (Y / W)) := by
    intro i hi
    have h := logsum2 (hx0 i hi) (hy0 i) (div_nonneg hX0 hWpos.le) (div_nonneg hY0 hWpos.le)
      (fun h => div_pos (lt_of_lt_of_le (mul_pos (hw i hi) h) (hwxX i hi)) hWpos)
      (fun h => div_pos (lt_of_lt_of_le (mul_pos (hw i hi) h) (hwyY i hi)) hWpos)
    rw [← hxy i, ← add_div, ← hXY] at h
    exact h
  have hxpart : ∑ i ∈ s, w i * (x i * log (x i / (X / W))) ≤ ∑ i ∈ s, w i * max (a - θ i) 0 := by
    have hrhs : ∀ i, max (a - θ i) 0 = a - x i := by
      intro i; simp only [hx]
      rcases le_total (θ i) a with h | h
      · rw [min_eq_left h, max_eq_left (by linarith)]
      · rw [min_eq_right h, max_eq_right (by linarith)]; ring
    rcases eq_or_lt_of_le hX0 with hX0' | hXp
    · have hz : ∀ i ∈ s, x i = 0 := by
        intro i hi
        have h1 := hwxX i hi; rw [← hX0'] at h1
        have h2 := mul_nonneg (hw i hi).le (hx0 i hi)
        rcases mul_eq_zero.1 (le_antisymm h1 h2) with h | h
        · exact absurd h (hw i hi).ne'
        · exact h
      rw [Finset.sum_congr rfl (fun i hi => by rw [hz i hi]; simp : ∀ i ∈ s,
        w i * (x i * log (x i / (X / W))) = 0)]
      simp only [Finset.sum_const_zero]
      exact Finset.sum_nonneg (fun i hi => mul_nonneg (hw i hi).le (le_max_right _ _))
    · have hapos : 0 < a := by
        by_contra hna
        have ha' : a = 0 := le_antisymm (not_lt.1 hna) ha0
        have : X = 0 := Finset.sum_eq_zero (fun i hi => by
          have := le_antisymm (ha' ▸ hxa i) (hx0 i hi); rw [this, mul_zero])
        linarith
      have hXW : 0 < X / W := div_pos hXp hWpos
      calc ∑ i ∈ s, w i * (x i * log (x i / (X / W)))
          ≤ ∑ i ∈ s, w i * (x i * log (a / (X / W))) := by
            refine Finset.sum_le_sum (fun i hi => mul_le_mul_of_nonneg_left ?_ (hw i hi).le)
            rcases eq_or_lt_of_le (hx0 i hi) with h0 | h0
            · rw [← h0]; simp
            · exact mul_le_mul_of_nonneg_left (Real.log_le_log (div_pos h0 hXW)
                (div_le_div_of_nonneg_right (hxa i) hXW.le)) (hx0 i hi)
        _ = X * log (a / (X / W)) := by
            rw [hX, Finset.sum_mul]; exact Finset.sum_congr rfl (fun i _ => by ring)
        _ ≤ X * (a / (X / W) - 1) :=
            mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hapos hXW)) hX0
        _ = a * W - X := by field_simp
        _ = ∑ i ∈ s, w i * max (a - θ i) 0 := by
            simp only [hrhs, hX, hWdef, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
            congr 1; exact Finset.sum_congr rfl (fun i _ => by ring)
  have hypart : ∑ i ∈ s, w i * (y i * log (y i / (Y / W))) ≤
      ∑ i ∈ s, w i * (log (W / w i) * max (θ i - a) 0) := by
    refine Finset.sum_le_sum (fun i hi => mul_le_mul_of_nonneg_left ?_ (hw i hi).le)
    rcases eq_or_lt_of_le (hy0 i) with h0 | h0
    · have hy' : max (θ i - a) 0 = 0 := h0.symm
      rw [← h0, hy']; simp
    · have hYp : 0 < Y := lt_of_lt_of_le (mul_pos (hw i hi) h0) (hwyY i hi)
      rw [mul_comm]
      refine mul_le_mul_of_nonneg_right (Real.log_le_log (div_pos h0 (div_pos hYp hWpos)) ?_) (hy0 i)
      rw [div_div_eq_mul_div, div_le_div_iff₀ hYp (hw i hi)]
      have := hwyY i hi
      nlinarith [hWpos]
  have hsum : ∑ i ∈ s, w i * (θ i * log (θ i / (cS / W))) ≤
      ∑ i ∈ s, w i * (x i * log (x i / (X / W))) + ∑ i ∈ s, w i * (y i * log (y i / (Y / W))) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum (fun i hi => ?_)
    rw [← mul_add]; exact mul_le_mul_of_nonneg_left (hls i hi) (hw i hi).le
  have hfin : ∑ i ∈ s, w i * max (a - θ i) 0 + ∑ i ∈ s, w i * (log (W / w i) * max (θ i - a) 0) =
      ∑ i ∈ s, w i * (max (a - θ i) 0 + log (W / w i) * max (θ i - a) 0) := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl (fun i _ => by ring)
  linarith

lemma min_le_aux (a θ : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    min θ (1 - θ) ≤ |θ - a| + 2 * a * (1 - a) := by
  have h1 := le_abs_self (θ - a)
  have h2 := neg_abs_le (θ - a)
  have m1 := min_le_left θ (1 - θ)
  have m2 := min_le_right θ (1 - θ)
  rcases le_total a (1 / 2) with h | h
  · nlinarith
  · nlinarith

lemma final_aux (θb a : ℝ) (h0 : 0 ≤ θb) (h1 : θb ≤ 1) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    min θb (1 - θb) ≤ 2 * (a * (1 - a)) + 2 * |θb - a| := by
  have m1 := min_le_left θb (1 - θb)
  have m2 := min_le_right θb (1 - θb)
  have hmin : min θb (1 - θb) ≤ 2 * (θb * (1 - θb)) := by
    rcases le_total θb (1 / 2) with h | h
    · nlinarith
    · nlinarith
  have hq : θb * (1 - θb) ≤ a * (1 - a) + |θb - a| := by
    rcases le_total a θb with h | h
    · rw [abs_of_nonneg (by linarith)]; nlinarith
    · rw [abs_of_nonpos (by linarith)]; nlinarith
  linarith

end EntAux
end SpherePack
