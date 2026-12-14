import OneThird.Pair
import OneThird.NumGap
import OneThird.NumSmooth
import OneThird.NumAtoms

/-!
# Gap bounds between heights: (3) and (5)

`GapFor d w μ` collects the conclusions of (3) (second inequality) and (5) for a gap `d`
adjacent to an element with waiting time `w` and `μ = 1/p`.
-/

open Finset

namespace OneThird

open scoped Classical

variable {α : Type} [DecidableEq α]

namespace FP

variable (P : FP α)

end FP

/-- The second inequality of (3) and the three inequalities of (5), for one end of a gap. -/
def GapFor (d w μ : ℝ) : Prop :=
  4328/10000 + 1653/10000 * w ≤ d ∧ (4 ≤ μ → 11858/100000 * μ + 40/100 ≤ d) ∧
    (5 ≤ μ → 11858/100000 * μ + 44/100 ≤ d) ∧ (6 ≤ μ → 11858/100000 * μ + 454/1000 ≤ d)

theorem GapFor_of_ge {d w μ : ℝ} (hw1 : 1 ≤ w) (hwμ : (1 + μ) / 2 ≤ w) (hd : w ≤ d) :
    GapFor d w μ :=
  ⟨by linarith, fun h => by linarith, fun h => by linarith, fun h => by linarith⟩

namespace GapAux

/-- Antiderivative of `Φ(t) = θ t₊ + η (-t)₊` (`θ = .8338`, `η = .1662`). -/
noncomputable def F (t : ℝ) : ℝ := 8347/10000 * (max t 0) ^ 2 / 2 - 1653/10000 * (max (-t) 0) ^ 2 / 2

/-- `ψ(t) = E Φ(t + N)` for `N` uniform on `[-1/2, 1/2]`. -/
noncomputable def ψ (t : ℝ) : ℝ := F (t + 1/2) - F (t - 1/2)

lemma F_of_nonneg {t : ℝ} (ht : 0 ≤ t) : F t = 8347/10000 * t ^ 2 / 2 := by
  unfold F; rw [max_eq_left ht, max_eq_right (by linarith)]; ring

lemma F_of_nonpos {t : ℝ} (ht : t ≤ 0) : F t = -(1653/10000 * t ^ 2 / 2) := by
  unfold F; rw [max_eq_right ht, max_eq_left (by linarith)]; ring

/-- The mean of `Φ` over an interval of length `J` is at least `θηJ/2`. -/
lemma F_gap (s J : ℝ) (hJ : 0 ≤ J) : 8347/10000 * (1653/10000) / 2 * J ^ 2 ≤ F (s + J) - F s := by
  rcases le_total 0 s with hs | hs
  · rw [F_of_nonneg (by linarith), F_of_nonneg hs]
    nlinarith [mul_nonneg hs hJ, sq_nonneg J]
  rcases le_total (s + J) 0 with hsJ | hsJ
  · rw [F_of_nonpos hsJ, F_of_nonpos hs]
    nlinarith [mul_nonneg hJ (show 0 ≤ -s - J by linarith), sq_nonneg J]
  · rw [F_of_nonneg hsJ, F_of_nonpos hs]
    nlinarith [sq_nonneg (s + 8347/10000 * J)]

lemma psi_of_ge {t : ℝ} (ht : 1/2 ≤ t) : ψ t = 8347/10000 * t := by
  unfold ψ; rw [F_of_nonneg (by linarith), F_of_nonneg (by linarith)]; ring

lemma psi_of_le {t : ℝ} (ht : t ≤ -1/2) : ψ t = -(1653/10000 * t) := by
  unfold ψ; rw [F_of_nonpos (by linarith), F_of_nonpos (by linarith)]; ring

lemma psi_mid {t : ℝ} (h1 : -1/2 ≤ t) (h2 : t ≤ 1/2) :
    ψ t = 8347/10000 * (t + 1/2) ^ 2 / 2 + 1653/10000 * (t - 1/2) ^ 2 / 2 := by
  unfold ψ; rw [F_of_nonneg (by linarith), F_of_nonpos (by linarith)]; ring

lemma sum_psi_up (lo : ℕ) (s : ℝ) (n : ℕ) :
    ∑ k ∈ Icc lo (lo + n), ψ ((k : ℝ) + s) =
      F ((lo : ℝ) + n + s + 1/2) - F ((lo : ℝ) + s - 1/2) := by
  induction n with
  | zero =>
    simp only [Finset.Icc_self, Finset.sum_singleton, Nat.cast_zero, add_zero]
    unfold ψ
    rfl
  | succ n ih =>
    rw [← Nat.add_assoc, Finset.sum_Icc_succ_top (by omega), ih]
    unfold ψ
    have e1 : ((lo + n + 1 : ℕ) : ℝ) + s - 1/2 = (lo : ℝ) + n + s + 1/2 := by push_cast; ring
    have e2 : ((lo + n + 1 : ℕ) : ℝ) + s + 1/2 = (lo : ℝ) + ((n + 1 : ℕ) : ℝ) + s + 1/2 := by
      push_cast; ring
    rw [e1, e2]
    ring

lemma sum_psi_down (lo : ℕ) (s : ℝ) (n : ℕ) :
    ∑ k ∈ Icc lo (lo + n), ψ (s - (k : ℝ)) = F (s - lo + 1/2) - F (s - lo - n - 1/2) := by
  induction n with
  | zero =>
    simp only [Nat.add_zero, Finset.Icc_self, Finset.sum_singleton, Nat.cast_zero, sub_zero]
    unfold ψ
    have e1 : s - (lo : ℝ) - 1/2 = s - lo - 1/2 := rfl
    ring_nf
  | succ n ih =>
    rw [← Nat.add_assoc, Finset.sum_Icc_succ_top (by omega), ih]
    unfold ψ
    have e1 : s - ((lo + n + 1 : ℕ) : ℝ) + 1/2 = s - lo - n - 1/2 := by push_cast; ring
    have e2 : s - ((lo + n + 1 : ℕ) : ℝ) - 1/2 = s - lo - ((n + 1 : ℕ) : ℝ) - 1/2 := by
      push_cast; ring
    rw [e1, e2]
    ring

lemma sum_psi_up_ge (lo n : ℕ) (s : ℝ) :
    8347/10000 * (1653/10000) / 2 * ((n : ℝ) + 1) ^ 2 ≤ ∑ k ∈ Icc lo (lo + n), ψ ((k : ℝ) + s) := by
  rw [sum_psi_up]
  have h := F_gap ((lo : ℝ) + s - 1/2) ((n : ℝ) + 1) (by positivity)
  have e : (lo : ℝ) + n + s + 1/2 = ((lo : ℝ) + s - 1/2) + ((n : ℝ) + 1) := by ring
  rw [e]
  exact h

lemma sum_psi_down_ge (lo n : ℕ) (s : ℝ) :
    8347/10000 * (1653/10000) / 2 * ((n : ℝ) + 1) ^ 2 ≤ ∑ k ∈ Icc lo (lo + n), ψ (s - (k : ℝ)) := by
  rw [sum_psi_down]
  have h := F_gap (s - lo - n - 1/2) ((n : ℝ) + 1) (by positivity)
  have e : s - (lo : ℝ) + 1/2 = (s - lo - n - 1/2) + ((n : ℝ) + 1) := by ring
  rw [e]
  exact h

/-- `Φ(D - h)` shifted to `V = D - 1_{D>0}`, smoothed by `N`. -/
lemma psi_eq (D : ℤ) (hD : D ≠ 0) (j : ℕ) (hj : 2 ≤ j) (v : ℝ) (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    ψ (((D - if 0 < D then 1 else 0 : ℤ) : ℝ) - ((j : ℝ) - 1/2 - v)) =
      8347/10000 * ((D : ℝ) - (j + 1/2 - v)) + max (((j : ℝ) + 1/2 - v) - (D : ℝ)) 0
        - 1653/10000 * (if D < 0 then 1 else 0)
        + (min v (1 - v)) ^ 2 / 2 * (if D = (j : ℤ) then 1 else 0) := by
  have hjr : (2 : ℝ) ≤ j := by exact_mod_cast hj
  rcases lt_or_gt_of_ne hD with hneg | hpos
  · have hD1 : (D : ℝ) ≤ -1 := by exact_mod_cast (show D ≤ -1 by omega)
    rw [ite_eq_right (show ¬ (0 < D) by omega), ite_eq_left hneg,
      ite_eq_right (show ¬ (D = (j : ℤ)) by omega)]
    push_cast
    rw [psi_of_le (by linarith), max_eq_left (by linarith)]
    ring
  · rw [ite_eq_left hpos, ite_eq_right (show ¬ (D < 0) by omega)]
    rcases lt_trichotomy D (j : ℤ) with h1 | h2 | h3
    · have hD1 : (D : ℝ) ≤ j - 1 := by exact_mod_cast (show D ≤ (j : ℤ) - 1 by omega)
      rw [ite_eq_right (ne_of_lt h1)]
      push_cast
      rw [psi_of_le (by linarith), max_eq_left (by linarith)]
      ring
    · rw [ite_eq_left h2]
      subst h2
      push_cast
      rcases le_total v (1/2) with hv | hv
      · rw [min_eq_left (by linarith), psi_mid (by linarith) (by linarith),
          max_eq_left (by linarith)]
        ring
      · rw [min_eq_right (by linarith), psi_mid (by linarith) (by linarith),
          max_eq_right (by linarith)]
        ring
    · have hD1 : (j : ℝ) + 1 ≤ D := by exact_mod_cast (show (j : ℤ) + 1 ≤ D by omega)
      rw [ite_eq_right (ne_of_gt h3)]
      push_cast
      rw [psi_of_ge (by linarith), max_eq_right (by linarith)]
      ring

lemma max_convex {a b s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    max (s * a + t * b) 0 ≤ s * max a 0 + t * max b 0 := by
  apply max_le
  · nlinarith [mul_le_mul_of_nonneg_left (le_max_left a 0) hs,
      mul_le_mul_of_nonneg_left (le_max_left b 0) ht]
  · nlinarith [mul_nonneg hs (le_max_right a 0), mul_nonneg ht (le_max_right b 0)]

/-- Interpolation between `h = j` and `h = j + 1` (`v ≤ 1/2`). -/
lemma smooth_alg1 {p ℓ v E b : ℝ} (i : ℕ) (hℓ : 0 < ℓ)
    (hE : E ≤ (1/2 + v) * (p * ℓ * (1 + 1/ℓ) ^ (i + 2))
      + (1/2 - v) * (p * ℓ * (1 + 1/ℓ) ^ (i + 3)))
    (hb : b ≤ p * (1 + 1/ℓ) ^ (i + 1) / ℓ) :
    E + v ^ 2 / 2 * b ≤ p * ((1 + 1/ℓ) ^ (i + 2) * (ℓ + 1/2 - v + v ^ 2 / (2 * (ℓ + 1)))) := by
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = (1 + 1/ℓ) ^ (i + 1) := ⟨_, rfl⟩
  have e2 : (1 + 1/ℓ) ^ (i + 2) = Q * (1 + 1/ℓ) := by rw [hQ]; ring
  have e3 : (1 + 1/ℓ) ^ (i + 3) = Q * (1 + 1/ℓ) ^ 2 := by rw [hQ]; ring
  rw [e2, e3] at hE
  rw [e2]
  rw [← hQ] at hb
  have hℓne : ℓ ≠ 0 := hℓ.ne'
  have hℓ1 : ℓ + 1 ≠ 0 := by linarith
  have key : (1/2 + v) * (p * ℓ * (Q * (1 + 1/ℓ))) + (1/2 - v) * (p * ℓ * (Q * (1 + 1/ℓ) ^ 2))
      + v ^ 2 / 2 * (p * Q / ℓ)
      = p * (Q * (1 + 1/ℓ) * (ℓ + 1/2 - v + v ^ 2 / (2 * (ℓ + 1)))) := by
    field_simp
    ring
  have := mul_le_mul_of_nonneg_left hb (by positivity : (0:ℝ) ≤ v ^ 2 / 2)
  linarith

/-- Interpolation between `h = j - 1` and `h = j` (`v ≥ 1/2`). -/
lemma smooth_alg2 {p ℓ v E b : ℝ} (i : ℕ) (hℓ : 0 < ℓ)
    (hE : E ≤ (v - 1/2) * (p * ℓ * (1 + 1/ℓ) ^ (i + 1))
      + (3/2 - v) * (p * ℓ * (1 + 1/ℓ) ^ (i + 2)))
    (hb : b ≤ p * (1 + 1/ℓ) ^ (i + 1) / ℓ) :
    E + (1 - v) ^ 2 / 2 * b ≤
      p * ((1 + 1/ℓ) ^ (i + 2) * (ℓ + 1/2 - v + v ^ 2 / (2 * (ℓ + 1)))) := by
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = (1 + 1/ℓ) ^ (i + 1) := ⟨_, rfl⟩
  have e2 : (1 + 1/ℓ) ^ (i + 2) = Q * (1 + 1/ℓ) := by rw [hQ]; ring
  rw [e2, ← hQ] at hE
  rw [e2]
  rw [← hQ] at hb
  have hℓne : ℓ ≠ 0 := hℓ.ne'
  have hℓ1 : ℓ + 1 ≠ 0 := by linarith
  have key : (v - 1/2) * (p * ℓ * Q) + (3/2 - v) * (p * ℓ * (Q * (1 + 1/ℓ)))
      + (1 - v) ^ 2 / 2 * (p * Q / ℓ)
      = p * (Q * (1 + 1/ℓ) * (ℓ + 1/2 - v + v ^ 2 / (2 * (ℓ + 1)))) := by
    field_simp
    ring
  have := mul_le_mul_of_nonneg_left hb (by positivity : (0:ℝ) ≤ (1 - v) ^ 2 / 2)
  linarith

/-- Integer counting behind `E(D - j)_+ ≥ Σ_{i<N} Pr(D > j + i)`. -/
lemma ind_sum_le (D : ℤ) (j : ℕ) (N : ℕ) :
    ∑ i ∈ Finset.range N, (if (j : ℤ) + i < D then (1 : ℝ) else 0) ≤ max ((D : ℝ) - j) 0 ∧
    ∑ i ∈ Finset.range N, (if (j : ℤ) + i < D then (1 : ℝ) else 0) ≤ N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ]
    obtain ⟨ih1, ih2⟩ := ih
    split_ifs with hN
    · have h1 : (j : ℝ) + N + 1 ≤ D := by exact_mod_cast (show (j : ℤ) + N + 1 ≤ D by omega)
      push_cast
      refine ⟨?_, by linarith⟩
      rw [le_max_iff]
      left
      linarith
    · push_cast
      exact ⟨by linarith, by linarith⟩

/-- Pointwise cover: `1 ≤ 1[D ≤ j] + Σ_{m<i} 1[D = j+m+1] + 1[D > j+i]`. -/
lemma cover (D : ℤ) (j i : ℕ) :
    1 ≤ (if D ≤ (j : ℤ) then (1 : ℝ) else 0)
      + ∑ m ∈ Finset.range i, (if D = (j : ℤ) + m + 1 then (1 : ℝ) else 0)
      + (if (j : ℤ) + i < D then (1 : ℝ) else 0) := by
  induction i with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, add_zero]
    split_ifs with h1 h2 <;> first | (exfalso; omega) | norm_num
  | succ i ih =>
    rw [Finset.sum_range_succ]
    have key : (if (j : ℤ) + i < D then (1 : ℝ) else 0) ≤
        (if D = (j : ℤ) + i + 1 then (1 : ℝ) else 0)
          + (if (j : ℤ) + ((i + 1 : ℕ) : ℤ) < D then (1 : ℝ) else 0) := by
      split_ifs <;> first | (exfalso; omega) | norm_num
    linarith

end GapAux

open GapAux

namespace FP

variable (P : FP α)

/-- Expectation of an indicator, for any decidability instance. -/
lemma gap_Ex_ite (E : List α → Prop) [DecidablePred E] :
    P.Ex (fun l => if E l then (1 : ℝ) else 0) = P.Pr E := by
  rw [← P.Ex_indicator]
  congr 1
  funext l
  split_ifs <;> rfl

/-- Step A of (4): the smoothed loss is at least `θη E J / 2`, inserting `x`. -/
lemma smooth_A_x {x y : α} (hx : x ∈ P.S) (hy : y ∈ P.S) (hxy : x ≠ y) (c : ℝ) :
    8347/10000 * (1653/10000) * (2 * P.w x - 1) / 2 ≤
      P.Ex (fun l => ψ (((dif x y l - if 0 < dif x y l then 1 else 0 : ℤ) : ℝ) - c)) := by
  have key : 8347/10000 * (1653/10000) / 2 * ∑ l ∈ P.ext, (P.Jl x l : ℝ) ≤
      ∑ l ∈ P.ext, ψ (((dif x y l - if 0 < dif x y l then 1 else 0 : ℤ) : ℝ) - c) := by
    rw [P.sum_Jl_eq hx, P.sum_ext_insert hx, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro l' hl'
    have han := P.not_mem_of_er hl'
    have hyl : y ∈ l' := P.mem_of_er hl' (Finset.mem_erase.2 ⟨Ne.symm hxy, hy⟩)
    have hhl := P.hi_le_length (a := x) l'
    obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le (P.lo_le_hi hx hl')
    rw [hn, Nat.add_sub_cancel_left]
    rw [Finset.sum_congr rfl (g := fun k : ℕ => ψ (((l'.idxOf y : ℝ) - c) - k)) ?_]
    · exact sum_psi_down_ge _ n _
    · intro k hk
      rw [Finset.mem_Icc] at hk
      have hk' : k ≤ l'.length := by omega
      have hV : (dif x y (l'.insertIdx k x) - if 0 < dif x y (l'.insertIdx k x) then 1 else 0)
          = (l'.idxOf y : ℤ) - k := by
        unfold dif
        rw [rk_insertIdx_of_mem han hyl hk', rk_insertIdx_self han hk']
        unfold rk
        split_ifs <;> omega
      rw [hV]
      congr 1
      push_cast
      ring
  have he := P.e_pos_real
  calc 8347/10000 * (1653/10000) * (2 * P.w x - 1) / 2
      = 8347/10000 * (1653/10000) / 2 * P.Ex (fun l => (P.Jl x l : ℝ)) := by rw [P.Ex_Jl hx]; ring
    _ = (8347/10000 * (1653/10000) / 2 * ∑ l ∈ P.ext, (P.Jl x l : ℝ)) / P.e := by unfold Ex; ring
    _ ≤ (∑ l ∈ P.ext, ψ (((dif x y l - if 0 < dif x y l then 1 else 0 : ℤ) : ℝ) - c)) / P.e :=
        div_le_div_of_nonneg_right key he.le
    _ = _ := rfl

/-- Step A of (4), inserting `y`. -/
lemma smooth_A_y {x y : α} (hx : x ∈ P.S) (hy : y ∈ P.S) (hxy : x ≠ y) (c : ℝ) :
    8347/10000 * (1653/10000) * (2 * P.w y - 1) / 2 ≤
      P.Ex (fun l => ψ (((dif x y l - if 0 < dif x y l then 1 else 0 : ℤ) : ℝ) - c)) := by
  have key : 8347/10000 * (1653/10000) / 2 * ∑ l ∈ P.ext, (P.Jl y l : ℝ) ≤
      ∑ l ∈ P.ext, ψ (((dif x y l - if 0 < dif x y l then 1 else 0 : ℤ) : ℝ) - c) := by
    rw [P.sum_Jl_eq hy, P.sum_ext_insert hy, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro l' hl'
    have han := P.not_mem_of_er hl'
    have hxl : x ∈ l' := P.mem_of_er hl' (Finset.mem_erase.2 ⟨hxy, hx⟩)
    have hhl := P.hi_le_length (a := y) l'
    obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le (P.lo_le_hi hy hl')
    rw [hn, Nat.add_sub_cancel_left]
    rw [Finset.sum_congr rfl (g := fun k : ℕ => ψ ((k : ℝ) + (-(l'.idxOf x : ℝ) - 1 - c))) ?_]
    · exact sum_psi_up_ge _ n _
    · intro k hk
      rw [Finset.mem_Icc] at hk
      have hk' : k ≤ l'.length := by omega
      have hV : (dif x y (l'.insertIdx k y) - if 0 < dif x y (l'.insertIdx k y) then 1 else 0)
          = (k : ℤ) - l'.idxOf x - 1 := by
        unfold dif
        rw [rk_insertIdx_of_mem han hxl hk', rk_insertIdx_self han hk']
        unfold rk
        split_ifs <;> omega
      rw [hV]
      congr 1
      push_cast
      ring
  have he := P.e_pos_real
  calc 8347/10000 * (1653/10000) * (2 * P.w y - 1) / 2
      = 8347/10000 * (1653/10000) / 2 * P.Ex (fun l => (P.Jl y l : ℝ)) := by rw [P.Ex_Jl hy]; ring
    _ = (8347/10000 * (1653/10000) / 2 * ∑ l ∈ P.ext, (P.Jl y l : ℝ)) / P.e := by unfold Ex; ring
    _ ≤ (∑ l ∈ P.ext, ψ (((dif x y l - if 0 < dif x y l then 1 else 0 : ℤ) : ℝ) - c)) / P.e :=
        div_le_div_of_nonneg_right key he.le
    _ = _ := rfl

/-- Step B of (4): unsmoothing the loss. -/
lemma smooth_B {x y : α} (hx : x ∈ P.S) (hy : y ∈ P.S) (hxy : x ≠ y) (j : ℕ) (hj : 2 ≤ j)
    (v : ℝ) (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    P.Ex (fun l => ψ (((dif x y l - if 0 < dif x y l then 1 else 0 : ℤ) : ℝ)
        - ((j : ℝ) - 1/2 - v))) =
      8347/10000 * ((P.h y - P.h x) - (j + 1/2 - v))
        + P.Ex (fun l => max (((j : ℝ) + 1/2 - v) - (dif x y l : ℝ)) 0)
        - 1653/10000 * P.pn x y + (min v (1 - v)) ^ 2 / 2 * P.bj x y j := by
  rw [P.Ex_congr (fun l hl => psi_eq (dif x y l) (P.dif_ne_zero hl hx hy hxy) j hj v hv0 hv1)]
  rw [P.h_sub_h hx hy]
  simp only [P.Ex_add, P.Ex_sub, P.Ex_const_mul, P.gap_Ex_ite, P.Ex_const]
  unfold pn bj
  ring

/-- Step C of (4): the loss is at most `p G`, by (2) and interpolation. -/
lemma smooth_C (I : Inputs) {x y : α} (h : P.Incomp x y) (j : ℕ) (hj : 2 ≤ j) (v : ℝ)
    (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    P.Ex (fun l => max (((j : ℝ) + 1/2 - v) - (dif x y l : ℝ)) 0)
        + (min v (1 - v)) ^ 2 / 2 * P.bj x y j ≤
      P.pn x y * ((1 + 1 / P.ell x y) ^ j *
        (P.ell x y + 1/2 - v + v ^ 2 / (2 * (P.ell x y + 1)))) := by
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 2 := ⟨j - 2, by omega⟩
  have hℓ := P.one_le_ell h
  have hℓ0 : 0 < P.ell x y := by linarith
  have hbj : P.bj x y ((i + 2 : ℕ) : ℤ) ≤ P.pn x y * (1 + 1 / P.ell x y) ^ (i + 1) / P.ell x y := by
    have hT := P.tail_bound I h (i + 1)
    have e : (((i + 1 : ℕ) : ℤ) + 1) = ((i + 2 : ℕ) : ℤ) := by push_cast; ring
    rw [e] at hT
    exact hT
  rcases le_total v (1/2) with hv | hv
  · rw [min_eq_left (by linarith)]
    have hpt : ∀ l ∈ P.ext, max ((((i + 2 : ℕ) : ℝ) + 1/2 - v) - (dif x y l : ℝ)) 0 ≤
        (1/2 + v) * max (((i + 2 : ℕ) : ℝ) - (dif x y l : ℝ)) 0
          + (1/2 - v) * max (((i + 3 : ℕ) : ℝ) - (dif x y l : ℝ)) 0 := by
      intro l _
      have e : (((i + 2 : ℕ) : ℝ) + 1/2 - v) - (dif x y l : ℝ) =
          (1/2 + v) * (((i + 2 : ℕ) : ℝ) - (dif x y l : ℝ))
            + (1/2 - v) * (((i + 3 : ℕ) : ℝ) - (dif x y l : ℝ)) := by push_cast; ring
      rw [e]
      exact max_convex (by linarith) (by linarith)
    have hE := P.Ex_mono hpt
    rw [P.Ex_add, P.Ex_const_mul, P.Ex_const_mul] at hE
    have h2 := mul_le_mul_of_nonneg_left (P.lowpart_bound I h (i + 2))
      (show (0:ℝ) ≤ 1/2 + v by linarith)
    have h3 := mul_le_mul_of_nonneg_left (P.lowpart_bound I h (i + 3))
      (show (0:ℝ) ≤ 1/2 - v by linarith)
    exact smooth_alg1 i hℓ0 (by linarith) hbj
  · rw [min_eq_right (by linarith)]
    have hpt : ∀ l ∈ P.ext, max ((((i + 2 : ℕ) : ℝ) + 1/2 - v) - (dif x y l : ℝ)) 0 ≤
        (v - 1/2) * max (((i + 1 : ℕ) : ℝ) - (dif x y l : ℝ)) 0
          + (3/2 - v) * max (((i + 2 : ℕ) : ℝ) - (dif x y l : ℝ)) 0 := by
      intro l _
      have e : (((i + 2 : ℕ) : ℝ) + 1/2 - v) - (dif x y l : ℝ) =
          (v - 1/2) * (((i + 1 : ℕ) : ℝ) - (dif x y l : ℝ))
            + (3/2 - v) * (((i + 2 : ℕ) : ℝ) - (dif x y l : ℝ)) := by push_cast; ring
      rw [e]
      exact max_convex (by linarith) (by linarith)
    have hE := P.Ex_mono hpt
    rw [P.Ex_add, P.Ex_const_mul, P.Ex_const_mul] at hE
    have h1 := mul_le_mul_of_nonneg_left (P.lowpart_bound I h (i + 1))
      (show (0:ℝ) ≤ v - 1/2 by linarith)
    have h2 := mul_le_mul_of_nonneg_left (P.lowpart_bound I h (i + 2))
      (show (0:ℝ) ≤ 3/2 - v by linarith)
    exact smooth_alg2 i hℓ0 (by linarith) hbj

/-- The smoothing inequality behind (4), for either end `z` of an incomparable pair. -/
theorem smooth_ineq (I : Inputs) {x y z : α} (h : P.Incomp x y) (hz : z = x ∨ z = y)
    (j : ℕ) (hj : 2 ≤ j) (v : ℝ) (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    8347/10000 * (1653/10000) * (2 * P.w z - 1) / 2 ≤
      8347/10000 * ((P.h y - P.h x) - (j + 1/2 - v))
        + P.pn x y * ((1 + 1 / P.ell x y) ^ j *
            (P.ell x y + 1/2 - v + v ^ 2 / (2 * (P.ell x y + 1)))) - 1653/10000 * P.pn x y := by
  have hx := h.1
  have hy := h.2.1
  have hxy := h.2.2.1
  have hA : 8347/10000 * (1653/10000) * (2 * P.w z - 1) / 2 ≤
      P.Ex (fun l => ψ (((dif x y l - if 0 < dif x y l then 1 else 0 : ℤ) : ℝ)
        - ((j : ℝ) - 1/2 - v))) := by
    rcases hz with rfl | rfl
    · exact P.smooth_A_x hx hy hxy _
    · exact P.smooth_A_y hx hy hxy _
  have hB := P.smooth_B hx hy hxy j hj v hv0 hv1
  have hC := P.smooth_C I h j hj v hv0 hv1
  linarith

/-- `d ≥ i - E(i - D)_+`. -/
lemma gap_ge_sub_lowpart {x y : α} (hx : x ∈ P.S) (hy : y ∈ P.S) (i : ℕ) :
    (i : ℝ) - P.Ex (fun l => max ((i : ℝ) - dif x y l) 0) ≤ P.h y - P.h x := by
  have e : P.Ex (fun l => (i : ℝ) - max ((i : ℝ) - dif x y l) 0) =
      (i : ℝ) - P.Ex (fun l => max ((i : ℝ) - dif x y l) 0) := by
    rw [P.Ex_sub, P.Ex_const]
  rw [← e, P.h_sub_h hx hy]
  apply P.Ex_mono
  intro l _
  have := le_max_left ((i : ℝ) - dif x y l) 0
  linarith

/-- The bound `d ≥ 2.5 - q(ℓ + 2.5 + 2/ℓ)` (from `b₂ ≤ (1-p)/2`). -/
lemma gap_h0 (I : Inputs) {x y : α} (h : P.Incomp x y) (hp : P.pn x y ≤ 6141/20000) :
    5/2 - 6141/20000 * (P.ell x y + 5/2 + 2 / P.ell x y) ≤ P.h y - P.h x := by
  have hx := h.1
  have hy := h.2.1
  have hxy := h.2.2.1
  have hpt : ∀ l ∈ P.ext, 3 - 3 * (if dif x y l < 0 then (1:ℝ) else 0)
      - max (-(dif x y l : ℝ)) 0 - 2 * (if dif x y l = 1 then (1:ℝ) else 0)
      - (if dif x y l = 2 then (1:ℝ) else 0) ≤ (dif x y l : ℝ) := by
    intro l hl
    have hD := P.dif_ne_zero hl hx hy hxy
    rcases lt_or_gt_of_ne hD with h1 | h1
    · have h1' : (dif x y l : ℝ) < 0 := by exact_mod_cast h1
      rw [ite_eq_left h1, ite_eq_right (show ¬ (dif x y l = 1) by omega),
        ite_eq_right (show ¬ (dif x y l = 2) by omega), max_eq_left (by linarith)]
      linarith
    · have h1' : (0 : ℝ) < dif x y l := by exact_mod_cast h1
      rw [ite_eq_right (show ¬ (dif x y l < 0) by omega), max_eq_right (by linarith)]
      rcases (show dif x y l = 1 ∨ dif x y l = 2 ∨ 3 ≤ dif x y l by omega) with h2 | h2 | h2
      · rw [h2]; norm_num
      · rw [h2]; norm_num
      · rw [ite_eq_right (show ¬ (dif x y l = 1) by omega),
          ite_eq_right (show ¬ (dif x y l = 2) by omega)]
        have : (3 : ℝ) ≤ dif x y l := by exact_mod_cast h2
        linarith
  have hEx := P.Ex_mono hpt
  rw [← P.h_sub_h hx hy] at hEx
  simp only [P.Ex_sub, P.Ex_const_mul, P.gap_Ex_ite, P.Ex_const] at hEx
  have hcov : ∀ l ∈ P.ext, (if dif x y l = 1 then (1:ℝ) else 0)
      + (if dif x y l = 2 then (1:ℝ) else 0) + (if dif x y l = 3 then (1:ℝ) else 0)
      + (if dif x y l < 0 then (1:ℝ) else 0) ≤ 1 := by
    intro l _
    split_ifs <;> first | (exfalso; omega) | norm_num
  have hcov' := P.Ex_mono hcov
  simp only [P.Ex_add, P.gap_Ex_ite, P.Ex_const] at hcov'
  have hneg := P.negpart_bound I h
  have hb2 := P.b2_le h
  have hb1pos := P.bj_one_pos h
  have hb1le := P.bj_one_le_pn h
  have hℓ := P.one_le_ell h
  have hℓ0 : 0 < P.ell x y := by linarith
  have hpn : P.pn x y ≠ 0 := (lt_of_lt_of_le hb1pos hb1le).ne'
  have hb1 : P.bj x y 1 = P.pn x y / P.ell x y := by
    unfold ell
    field_simp
  have hpd : P.pn x y / P.ell x y ≤ 6141/20000 / P.ell x y :=
    div_le_div_of_nonneg_right hp hℓ0.le
  have hpl : P.pn x y * P.ell x y ≤ 6141/20000 * P.ell x y :=
    mul_le_mul_of_nonneg_right hp hℓ0.le
  unfold bj at hb1 hb2
  unfold pn at hp hpd hpl hneg hb1
  have e2 : (6141/20000 : ℝ) * (2 / P.ell x y) = 2 * (6141/20000 / P.ell x y) := by ring
  linarith

/-- `d ≥ j + Σ_{i<N} Pr(D > j + i) - E(j - D)_+`. -/
lemma tail_sum_le {x y : α} (hx : x ∈ P.S) (hy : y ∈ P.S) (j N : ℕ) :
    (j : ℝ) + ∑ i ∈ Finset.range N, P.Pr (fun l => (j : ℤ) + i < dif x y l)
      - P.Ex (fun l => max ((j : ℝ) - dif x y l) 0) ≤ P.h y - P.h x := by
  have e : P.Ex (fun l => (j : ℝ)
        + ∑ i ∈ Finset.range N, (if (j : ℤ) + i < dif x y l then (1 : ℝ) else 0)
        - max ((j : ℝ) - dif x y l) 0) =
      (j : ℝ) + ∑ i ∈ Finset.range N, P.Pr (fun l => (j : ℤ) + i < dif x y l)
        - P.Ex (fun l => max ((j : ℝ) - dif x y l) 0) := by
    rw [P.Ex_sub, P.Ex_add, P.Ex_const, P.Ex_sum]
    simp only [P.gap_Ex_ite]
  rw [← e, P.h_sub_h hx hy]
  apply P.Ex_mono
  intro l _
  have h1 := (ind_sum_le (dif x y l) j N).1
  have h2 : (dif x y l : ℝ) = j + max ((dif x y l : ℝ) - j) 0 - max ((j : ℝ) - dif x y l) 0 := by
    rcases le_total (dif x y l : ℝ) j with h | h
    · rw [max_eq_right (by linarith), max_eq_left (by linarith)]; ring
    · rw [max_eq_left (by linarith), max_eq_right (by linarith)]; ring
  linarith

/-- `Pr(D > j + i) ≥ 1 - p R^j - i p_z`. -/
lemma Pr_gt_ge (I : Inputs) {x y z : α} (h : P.Incomp x y) (hz : z = x ∨ z = y) (j i : ℕ) :
    1 - P.pn x y * (1 + 1 / P.ell x y) ^ j - i * P.pf z ≤
      P.Pr (fun l => (j : ℤ) + i < dif x y l) := by
  have hx := h.1
  have hy := h.2.1
  have hxy := h.2.2.1
  have hcov : 1 ≤ P.Pr (fun l => dif x y l ≤ (j : ℤ))
      + ∑ m ∈ Finset.range i, P.Pr (fun l => dif x y l = (j : ℤ) + m + 1)
      + P.Pr (fun l => (j : ℤ) + i < dif x y l) := by
    have := P.Ex_mono (X := fun _ => (1 : ℝ)) (fun l _ => cover (dif x y l) j i)
    simp only [P.Ex_const, P.Ex_add, P.Ex_sum, P.gap_Ex_ite] at this
    exact this
  have hcdf := P.cdf_bound I h j
  have hatom : ∀ m ∈ Finset.range i, P.Pr (fun l => dif x y l = (j : ℤ) + m + 1) ≤ P.pf z := by
    intro m _
    rcases hz with hzx | hzy
    · rw [hzx]; exact P.atom_le hx hy (Ne.symm hxy) (by omega)
    · rw [hzy]
      have := P.atom_le hy hx hxy (k := -((j : ℤ) + m + 1)) (by omega)
      calc P.Pr (fun l => dif x y l = (j : ℤ) + m + 1)
          = P.Pr (fun l => (rk l x : ℤ) - rk l y = -((j : ℤ) + m + 1)) :=
            P.Pr_congr (fun l _ => by unfold dif; omega)
        _ ≤ _ := this
  have hsum : ∑ m ∈ Finset.range i, P.Pr (fun l => dif x y l = (j : ℤ) + m + 1) ≤ i * P.pf z := by
    calc _ ≤ ∑ m ∈ Finset.range i, P.pf z := Finset.sum_le_sum hatom
      _ = i * P.pf z := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  linarith

/-- `b₂ ≤ (1 - p)/2` (from the proof of Bai–Chan Lemma 6.6). -/
lemma b2_half {x y : α} (h : P.Incomp x y) : P.bj x y 2 ≤ (1 - P.pn x y) / 2 := by
  have hcov : ∀ l ∈ P.ext, (if dif x y l = 1 then (1:ℝ) else 0)
      + (if dif x y l = 2 then (1:ℝ) else 0) + (if dif x y l = 3 then (1:ℝ) else 0)
      + (if dif x y l < 0 then (1:ℝ) else 0) ≤ 1 := by
    intro l _
    split_ifs <;> first | (exfalso; omega) | norm_num
  have hcov' := P.Ex_mono hcov
  simp only [P.Ex_add, P.gap_Ex_ite, P.Ex_const] at hcov'
  have hb2 := P.b2_le h
  unfold bj at hb2 ⊢
  unfold pn
  linarith

/-- The smoothing inequality behind (4) at `j = 2`, `h = 2.45`: the increase from `h = 2` to
`h = 2.45` is `.45 (p + p/ℓ + b₂)`, smoothing adds `.05² b₂ / 2`, and `b₂ ≤ (1 - p)/2`
(first case of §1.1 of the proof, Section 3 of the paper). -/
theorem smooth_ineq2 (I : Inputs) {x y z : α} (h : P.Incomp x y) (hz : z = x ∨ z = y) :
    8347/10000 * (1653/10000) * (2 * P.w z - 1) / 2 ≤
      8347/10000 * ((P.h y - P.h x) - 245/100)
        + (P.pn x y * (P.ell x y + 2 + 1 / P.ell x y) + 45/100 * P.pn x y * (1 + 1 / P.ell x y)
            + (1 - P.pn x y) * (95/100) ^ 2 / 4)
        - 1653/10000 * P.pn x y := by
  have hx := h.1
  have hy := h.2.1
  have hxy := h.2.2.1
  have hA : 8347/10000 * (1653/10000) * (2 * P.w z - 1) / 2 ≤
      P.Ex (fun l => ψ (((dif x y l - if 0 < dif x y l then 1 else 0 : ℤ) : ℝ)
        - (((2 : ℕ) : ℝ) - 1/2 - 1/20))) := by
    rcases hz with rfl | rfl
    · exact P.smooth_A_x hx hy hxy _
    · exact P.smooth_A_y hx hy hxy _
  have hB := P.smooth_B hx hy hxy 2 le_rfl (1/20) (by norm_num) (by norm_num)
  have hmin : (min (1/20 : ℝ) (1 - 1/20)) ^ 2 / 2 = 1/800 := by norm_num
  have hbj : P.bj x y ((2 : ℕ) : ℤ) = P.bj x y 2 := by norm_num
  rw [hmin, hbj] at hB
  -- `(2.45 - D)₊ = (2 - D)₊ + .45·1[D ≤ 1] + .45·1[D = 2]`
  have hpt : ∀ l ∈ P.ext, max ((((2 : ℕ) : ℝ) + 1/2 - 1/20) - (dif x y l : ℝ)) 0 ≤
      max (((2 : ℕ) : ℝ) - dif x y l) 0
        + 9/20 * (if dif x y l ≤ ((1 : ℕ) : ℤ) then (1 : ℝ) else 0)
        + 9/20 * (if dif x y l = 2 then (1 : ℝ) else 0) := by
    intro l _
    simp only [Nat.cast_ofNat, Nat.cast_one]
    rcases (show dif x y l ≤ 1 ∨ dif x y l = 2 ∨ 3 ≤ dif x y l by omega) with h1 | h1 | h1
    · have h1' : (dif x y l : ℝ) ≤ 1 := by exact_mod_cast h1
      rw [ite_eq_left h1, ite_eq_right (show ¬ (dif x y l = 2) by omega),
        max_eq_left (by linarith), max_eq_left (by linarith)]
      linarith
    · rw [h1]
      norm_num
    · have h1' : (3 : ℝ) ≤ dif x y l := by exact_mod_cast h1
      rw [ite_eq_right (show ¬ (dif x y l ≤ 1) by omega),
        ite_eq_right (show ¬ (dif x y l = 2) by omega),
        max_eq_right (by linarith), max_eq_right (by linarith)]
      norm_num
  have hE := P.Ex_mono hpt
  simp only [P.Ex_add, P.Ex_const_mul, P.gap_Ex_ite] at hE
  have hL := P.lowpart_bound I h 2
  have hcdf := P.cdf_bound I h 1
  rw [pow_one] at hcdf
  have hb2 := P.b2_half h
  have hbj2 : P.Pr (fun l => dif x y l = 2) = P.bj x y 2 := rfl
  have hℓ := P.one_le_ell h
  have hℓ0 : 0 < P.ell x y := by linarith
  have hR : P.ell x y * (1 + 1 / P.ell x y) ^ 2 = P.ell x y + 2 + 1 / P.ell x y := by
    field_simp
    ring
  have e1 : P.pn x y * P.ell x y * (1 + 1 / P.ell x y) ^ 2 =
      P.pn x y * (P.ell x y + 2 + 1 / P.ell x y) := by
    rw [mul_assoc, hR]
  have h2c : ((2 : ℕ) : ℝ) = 2 := by norm_num
  have e95 : ((95 : ℝ) / 100) ^ 2 = 9025/10000 := by norm_num
  rw [e95]
  linarith

/-- (3) second inequality and (5), at the end `z` of an incomparable pair. -/
lemma gapFor_end (I : Inputs) {x y z : α} (h : P.Incomp x y) (hp : P.pn x y ≤ 6141/20000)
    (hz : z = x ∨ z = y) : GapFor (P.h y - P.h x) (P.w z) (1 / P.pf z) := by
  have ha : z ∈ P.S := by rcases hz with rfl | rfl; exacts [h.1, h.2.1]
  have hℓ := P.one_le_ell h
  have hℓ0 : 0 < P.ell x y := by linarith
  have hp0 : 0 ≤ P.pn x y := P.Pr_nonneg _
  have hR : 0 ≤ 1 + 1 / P.ell x y := by positivity
  have hpf := P.pf_pos ha
  have hpf1 := P.pf_le_one z
  have hμ1 : 1 ≤ 1 / P.pf z := by rw [le_div_iff₀ hpf]; linarith
  have hμ0 : 0 < 1 / P.pf z := by positivity
  have hdiv : ∀ t : ℝ, t / (1 / P.pf z) = t * P.pf z := fun t => by field_simp
  refine ⟨gap_from_smoothing hℓ hp0 hp (P.w_ge_one ha)
    (fun j hj v hv0 hv1 => P.smooth_ineq I h hz j hj v hv0 hv1) (P.smooth_ineq2 I h hz), ?_⟩
  -- bounds on `Pr(D > j + i)`
  have hG : ∀ j i : ℕ, 1 - 6141/20000 * (1 + 1 / P.ell x y) ^ j - i / (1 / P.pf z) ≤
      P.Pr (fun l => (j : ℤ) + i < dif x y l) := by
    intro j i
    have h1 := P.Pr_gt_ge I h hz j i
    have h2 : P.pn x y * (1 + 1 / P.ell x y) ^ j ≤ 6141/20000 * (1 + 1 / P.ell x y) ^ j :=
      mul_le_mul_of_nonneg_right hp (pow_nonneg hR j)
    rw [hdiv]
    linarith
  have hL : ∀ j : ℕ, P.Ex (fun l => max ((j : ℝ) - dif x y l) 0) ≤
      P.ell x y * (6141/20000 * (1 + 1 / P.ell x y) ^ j) := by
    intro j
    have h1 := P.lowpart_bound I h j
    have h2 : P.pn x y * P.ell x y * (1 + 1 / P.ell x y) ^ j ≤
        6141/20000 * P.ell x y * (1 + 1 / P.ell x y) ^ j :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hp hℓ0.le) (pow_nonneg hR j)
    linarith
  apply gap_from_atoms hℓ hμ1
  · intro j k
    have hT := P.tail_sum_le h.1 h.2.1 j k
    have hS : ∑ i ∈ Finset.range k, (1 - 6141/20000 * (1 + 1 / P.ell x y) ^ j - i / (1 / P.pf z))
        ≤ ∑ i ∈ Finset.range k, P.Pr (fun l => (j : ℤ) + i < dif x y l) :=
      Finset.sum_le_sum (fun i _ => hG j i)
    have hc : ∑ i ∈ Finset.range k, (1 - 6141/20000 * (1 + 1 / P.ell x y) ^ j - i / (1 / P.pf z))
        = k * (1 - 6141/20000 * (1 + 1 / P.ell x y) ^ j) - k * (k - 1) / (2 * (1 / P.pf z)) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        ← Finset.sum_div, sum_range_cast_id]
      ring
    have := hL j
    nlinarith
  · intro j
    have hT := P.tail_sum_le h.1 h.2.1 j ⌈1 / P.pf z⌉₊
    have hN : (1 - 6141/20000 * (1 + 1 / P.ell x y) ^ j) * (1 / P.pf z) ≤ ⌈1 / P.pf z⌉₊ := by
      have h1 := Nat.le_ceil (1 / P.pf z)
      have h2 : 0 ≤ 6141/20000 * (1 + 1 / P.ell x y) ^ j * (1 / P.pf z) := by positivity
      nlinarith
    have htr := trapezoid hμ0 _ hN
    have hS : ∑ i ∈ Finset.range ⌈1 / P.pf z⌉₊,
          max (1 - 6141/20000 * (1 + 1 / P.ell x y) ^ j - i / (1 / P.pf z)) 0
        ≤ ∑ i ∈ Finset.range ⌈1 / P.pf z⌉₊, P.Pr (fun l => (j : ℤ) + i < dif x y l) :=
      Finset.sum_le_sum (fun i _ => max_le (hG j i) (P.Pr_nonneg _))
    have := hL j
    linarith

/-- (3) and (5) for an incomparable pair in the minority orientation. -/
theorem gap_incomp (I : Inputs) {x y : α} (h : P.Incomp x y) (hp : P.pn x y ≤ 6141/20000) :
    8112/10000 ≤ P.h y - P.h x ∧ 48/100 + 1807/10000 * P.ell x y ≤ P.h y - P.h x ∧
      GapFor (P.h y - P.h x) (P.w x) (1 / P.pf x) ∧
      GapFor (P.h y - P.h x) (P.w y) (1 / P.pf y) := by
  have hℓ := P.one_le_ell h
  have hℓ0 : 0 < P.ell x y := by linarith
  have hR : 0 ≤ 1 + 1 / P.ell x y := by positivity
  have hj : ∀ j : ℕ, 1 ≤ j →
      (j : ℝ) - 6141/20000 * P.ell x y * (1 + 1 / P.ell x y) ^ j ≤ P.h y - P.h x := by
    intro j _
    have h1 := P.gap_ge_sub_lowpart h.1 h.2.1 j
    have h2 := P.lowpart_bound I h j
    have h3 : P.pn x y * P.ell x y * (1 + 1 / P.ell x y) ^ j ≤
        6141/20000 * P.ell x y * (1 + 1 / P.ell x y) ^ j :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hp hℓ0.le) (pow_nonneg hR j)
    linarith
  obtain ⟨g1, g2⟩ := gap_from_tails hℓ hj (P.gap_h0 I h hp)
  exact ⟨g1, g2, P.gapFor_end I h hp (Or.inl rfl), P.gapFor_end I h hp (Or.inr rfl)⟩

/-- For `x ≺ y` the gap dominates both waiting times. -/
theorem gap_lt {x y : α} (hx : x ∈ P.S) (hy : y ∈ P.S) (hxy : P.lt x y) :
    P.w x ≤ P.h y - P.h x ∧ P.w y ≤ P.h y - P.h x := by
  have hd : P.h y - P.h x = P.Ex (fun l => (rk l y : ℝ) - rk l x) := by
    unfold h; rw [P.Ex_sub]
  rw [hd]
  constructor
  · rw [P.w_eq_Su hx]
    apply P.Ex_mono
    intro l _
    have h1 : P.Su x l ≤ rk l y := by
      unfold Su
      apply Finset.min'_le
      apply Finset.mem_insert_of_mem
      exact Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨hy, hxy⟩)
    have h2 : (P.Su x l : ℝ) ≤ rk l y := by exact_mod_cast h1
    linarith
  · unfold w
    apply P.Ex_mono
    intro l _
    have h1 : rk l x ≤ P.T y l := by
      unfold T
      exact Finset.le_sup (f := rk l) (Finset.mem_filter.2 ⟨hx, hxy⟩)
    have h2 : (rk l x : ℝ) ≤ P.T y l := by exact_mod_cast h1
    linarith

/-- A minimal element has `h = w`. -/
theorem h_eq_w_of_min {a : α} (ha : P.IsMin a) : P.h a = P.w a := by
  unfold h w
  apply P.Ex_congr
  intro l _
  have hb : P.below a = ∅ := Finset.filter_eq_empty_iff.2 (fun z hz => ha.2 z hz)
  have hT : P.T a l = 0 := by
    unfold T
    rw [hb, Finset.sup_empty]
    rfl
  rw [hT]
  simp

/-- A maximal element has `n + 1 - h = w`. -/
theorem w_eq_of_max {a : α} (ha : a ∈ P.S) (hmax : ∀ z ∈ P.S, ¬ P.lt a z) :
    (P.S.card + 1 : ℝ) - P.h a = P.w a := by
  rw [P.w_eq_Su ha]
  have hb : P.above a = ∅ := Finset.filter_eq_empty_iff.2 (fun z hz => hmax z hz)
  have hS : ∀ l, P.Su a l = P.S.card + 1 := by
    intro l
    unfold Su
    simp [hb]
  calc (P.S.card + 1 : ℝ) - P.h a = P.Ex (fun l => ((P.S.card : ℝ) + 1) - rk l a) := by
        rw [P.Ex_sub, P.Ex_const]; rfl
    _ = P.Ex (fun l => (P.Su a l : ℝ) - rk l a) :=
        P.Ex_congr (fun l _ => by rw [hS]; push_cast; ring)

end FP

end OneThird
