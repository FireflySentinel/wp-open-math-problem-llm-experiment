module

public import Mathlib
public import Scholz.S5_8.Sec52

@[expose] public section

/-!
# The identity of shape (16) between two truncations of the same transition

"相同论证适用于同次转移中两个整数截断宽度之差，因为在两次截断间只增加正项。"

For truncations t0, t in the same transition with pres t0 ⊆ pres t:
  ∑_{π ∈ pres t \ pres t0} 2^{U_{t0} - d_π} ∏ (1 - 2^{-B_j}) / (1 - 2^{-A_j}) = 1 - 2^{-(U_t - U_{t0})}.
-/

open Finset

namespace Scholz.S58

namespace TruncData

variable (T : TruncData)

/-- The identity between t0 and t as a FracId. -/
def fracPair (t0 t : T.Tr) : FracId T.σ T.Term ℕ where
  P := T.pres t \ T.pres t0
  J := Icc 1 (T.col t)
  E π := T.d π - T.e (T.U t0)
  I π := (T.I π).filter (fun j => 1 ≤ j ∧ j ≤ T.col t)
  Num j := T.e (T.B j)
  Den j := T.e (T.A j)
  F := T.e (T.U t) - T.e (T.U t0)

@[simp] theorem fracPair_P (t0 t : T.Tr) : (T.fracPair t0 t).P = T.pres t \ T.pres t0 := rfl
@[simp] theorem fracPair_J (t0 t : T.Tr) : (T.fracPair t0 t).J = Icc 1 (T.col t) := rfl
@[simp] theorem fracPair_E (t0 t : T.Tr) (π : T.Term) :
    (T.fracPair t0 t).E π = T.d π - T.e (T.U t0) := rfl
@[simp] theorem fracPair_I (t0 t : T.Tr) (π : T.Term) :
    (T.fracPair t0 t).I π = (T.I π).filter (fun j => 1 ≤ j ∧ j ≤ T.col t) := rfl
@[simp] theorem fracPair_Num (t0 t : T.Tr) (j : ℕ) : (T.fracPair t0 t).Num j = T.e (T.B j) := rfl
@[simp] theorem fracPair_Den (t0 t : T.Tr) (j : ℕ) : (T.fracPair t0 t).Den j = T.e (T.A j) := rfl
@[simp] theorem fracPair_F (t0 t : T.Tr) :
    (T.fracPair t0 t).F = T.e (T.U t) - T.e (T.U t0) := rfl

theorem fracPair_I_sub (t0 t : T.Tr) :
    ∀ π ∈ (T.fracPair t0 t).P, (T.fracPair t0 t).I π ⊆ (T.fracPair t0 t).J := by
  intro π _ j hj
  simp only [fracPair, Finset.mem_filter] at hj
  simp only [fracPair, Finset.mem_Icc]
  exact hj.2

/-- The identity holds for the actual values when t0, t lie in the same transition. -/
theorem fracPair_holds (t0 t : T.Tr) (hcol : T.col t0 = T.col t) (hsub : T.pres t0 ⊆ T.pres t) :
    (T.fracPair t0 t).Holds (FracId.act T.val) := by
  classical
  unfold FracId.Holds FracId.lhs FracId.rhs FracId.act
  simp only [fracPair, evZ_sub, T.evZ_e]
  set Tm : T.Term → ℝ := fun π => (2:ℝ) ^ (-((evZ T.val (T.d π) : ℤ) : ℝ)) *
      ∏ j ∈ (T.I π).filter (fun j => 1 ≤ j ∧ j ≤ T.col t),
        (1 - (2:ℝ) ^ (-((T.val (T.B j) : ℤ) : ℝ))) / (1 - (2:ℝ) ^ (-((T.val (T.A j) : ℤ) : ℝ)))
  have h1 := T.eq15 t
  have h2 := T.eq15 t0
  rw [hcol] at h2
  have hdiff : ∑ π ∈ T.pres t \ T.pres t0, Tm π =
      (2:ℝ) ^ (-((T.val (T.U t0) : ℤ) : ℝ)) - (2:ℝ) ^ (-((T.val (T.U t) : ℤ) : ℝ)) := by
    have := Finset.sum_sdiff hsub (f := Tm)
    simp only [Tm] at this h1 h2 ⊢
    linarith
  have : ∑ π ∈ T.pres t \ T.pres t0,
      (2:ℝ) ^ (-(((evZ T.val (T.d π) - T.val (T.U t0) : ℤ)) : ℝ)) *
        ∏ j ∈ (T.I π).filter (fun j => 1 ≤ j ∧ j ≤ T.col t),
          (1 - (2:ℝ) ^ (-((T.val (T.B j) : ℤ) : ℝ))) /
            (1 - (2:ℝ) ^ (-((T.val (T.A j) : ℤ) : ℝ))) =
      (2:ℝ) ^ ((T.val (T.U t0) : ℤ) : ℝ) * ∑ π ∈ T.pres t \ T.pres t0, Tm π := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro π _
    simp only [Tm]
    push_cast
    rw [show -((evZ T.val (T.d π) : ℝ) - (T.val (T.U t0) : ℝ)) =
      (T.val (T.U t0) : ℝ) + -(evZ T.val (T.d π) : ℝ) by ring, Real.rpow_add (by norm_num)]
    ring
  rw [this, hdiff, mul_sub, ← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]
  push_cast
  rw [show (T.val (T.U t0) : ℝ) + -(T.val (T.U t0) : ℝ) = 0 by ring, Real.rpow_zero]
  congr 2
  ring

theorem fracPair_yv_le (t0 t : T.Tr) (I : Finset ℕ) (j : ℕ) (o : Option T.σ) :
    |(T.fracPair t0 t).yv I j o| ≤ 1 := by
  unfold FracId.yv
  split_ifs
  · rw [fracPair_Num]; exact T.abs_e_le _ _
  · rw [fracPair_Den]; exact T.abs_e_le _ _

theorem fracPair_expo_bound {R : ℕ} (Bd : T.TransferBounds R) (t0 t : T.Tr)
    (τ : (T.Term × Finset ℕ) ⊕ (Finset ℕ × Bool)) (hτ : τ ∈ (T.fracPair t0 t).idx)
    (o : Option T.σ) : |(T.fracPair t0 t).expo τ o| ≤ ((Bd.c0 + 2 + T.r : ℕ) : ℤ) := by
  classical
  have hi : T.col t ≤ T.r := T.col_le t
  have hSJ : ∀ S ∈ (Icc 1 (T.col t)).powerset, (S.card : ℤ) ≤ T.r := by
    intro S hS
    have h1 := Finset.card_le_card (Finset.mem_powerset.mp hS)
    simp only [Nat.card_Icc, Nat.add_sub_cancel] at h1
    exact_mod_cast h1.trans hi
  rcases τ with ⟨π, S⟩ | ⟨S, b⟩
  · rw [FracId.idx, Finset.inl_mem_disjSum, Finset.mem_product, fracPair_J] at hτ
    have hS := hSJ S hτ.2
    have h1 := T.abs_sum_unit_le S (fun j => (T.fracPair t0 t).yv ((T.fracPair t0 t).I π) j)
      (fun j _ o => T.fracPair_yv_le t0 t _ j o) o
    have h2 : |(T.fracPair t0 t).E π o| ≤ Bd.c0 + 1 := by
      rw [fracPair_E, Pi.sub_apply]
      calc |T.d π o - T.e (T.U t0) o| ≤ |T.d π o| + |T.e (T.U t0) o| := abs_sub _ _
        _ ≤ Bd.c0 + 1 := add_le_add (Bd.hc0 π o) (T.abs_e_le _ _)
    show |(-((T.fracPair t0 t).E π + ∑ j ∈ S, (T.fracPair t0 t).yv ((T.fracPair t0 t).I π) j)) o| ≤ _
    rw [Pi.neg_apply, abs_neg, Pi.add_apply]
    calc |(T.fracPair t0 t).E π o + (∑ j ∈ S, (T.fracPair t0 t).yv ((T.fracPair t0 t).I π) j) o|
        ≤ |(T.fracPair t0 t).E π o| + |(∑ j ∈ S, (T.fracPair t0 t).yv ((T.fracPair t0 t).I π) j) o| :=
          abs_add_le _ _
      _ ≤ (Bd.c0 + 1) + S.card := add_le_add h2 h1
      _ ≤ ((Bd.c0 + 2 + T.r : ℕ) : ℤ) := by push_cast; linarith
  · rw [FracId.idx, Finset.inr_mem_disjSum, Finset.mem_product, fracPair_J] at hτ
    have hS := hSJ S hτ.1
    have h1 := T.abs_sum_unit_le S (fun j => (T.fracPair t0 t).Den j)
      (fun j _ o => by rw [fracPair_Den]; exact T.abs_e_le _ _) o
    cases b
    · show |(-(∑ j ∈ S, (T.fracPair t0 t).Den j)) o| ≤ _
      rw [Pi.neg_apply, abs_neg]
      calc |(∑ j ∈ S, (T.fracPair t0 t).Den j) o| ≤ S.card := h1
        _ ≤ ((Bd.c0 + 2 + T.r : ℕ) : ℤ) := by push_cast; linarith
    · show |(-((T.fracPair t0 t).F + ∑ j ∈ S, (T.fracPair t0 t).Den j)) o| ≤ _
      rw [Pi.neg_apply, abs_neg, Pi.add_apply]
      have h2 : |(T.fracPair t0 t).F o| ≤ 2 := by
        rw [fracPair_F, Pi.sub_apply]
        calc |T.e (T.U t) o - T.e (T.U t0) o| ≤ |T.e (T.U t) o| + |T.e (T.U t0) o| :=
              abs_sub _ _
          _ ≤ 1 + 1 := add_le_add (T.abs_e_le _ _) (T.abs_e_le _ _)
          _ = 2 := by norm_num
      calc |(T.fracPair t0 t).F o + (∑ j ∈ S, (T.fracPair t0 t).Den j) o|
          ≤ |(T.fracPair t0 t).F o| + |(∑ j ∈ S, (T.fracPair t0 t).Den j) o| := abs_add_le _ _
        _ ≤ 2 + S.card := add_le_add h2 h1
        _ ≤ ((Bd.c0 + 2 + T.r : ℕ) : ℤ) := by push_cast; linarith

/-- (16) holds under every assignment whose denominators A_j (j ≤ col t, j ∈ some I_π) do not
vanish. -/
theorem fracPair_transfer {R : ℕ} (Bd : T.TransferBounds R) (t0 t : T.Tr) (hcol : T.col t0 = T.col t)
    (hsub : T.pres t0 ⊆ T.pres t) (Asg : Assignment T.val R)
    (hden : ∀ j ∈ (T.fracPair t0 t).J, Asg.z ((T.fracPair t0 t).Den j) ≠ 0) :
    (T.fracPair t0 t).Holds Asg.z := by
  classical
  have hi : T.col t ≤ T.r := T.col_le t
  have hPc : (T.fracPair t0 t).P.card ≤ Bd.Tm := by
    have : (T.fracPair t0 t).P ⊆ T.pres t := Finset.sdiff_subset
    exact (Finset.card_le_card this).trans (Bd.hTm t)
  have hJc : (T.fracPair t0 t).J.card = T.col t := by simp [fracPair]
  set g := (Bd.Tm + 2) * 2 ^ T.r
  apply FracId.transfer (T.fracPair t0 t) T.val R (Bd.c0 + 2 + T.r) g (T.fracPair_I_sub t0 t)
  · -- coefficient bounds
    intro τ hτ o
    exact T.fracPair_expo_bound Bd t0 t τ hτ o
  · -- the number of signed terms
    have h1 : ((T.fracPair t0 t).P.card + 2) * 2 ^ (T.fracPair t0 t).J.card ≤ g := by
      rw [hJc]
      exact Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by norm_num) hi)
    have h2 : g < 2 ^ g := Nat.lt_two_pow_self
    have : ((T.fracPair t0 t).P.card + 2) * 2 ^ (T.fracPair t0 t).J.card < 2 ^ g := lt_of_le_of_lt h1 h2
    exact_mod_cast this
  · -- R is large enough
    have hcard : (T.fracPair t0 t).idx.card = ((T.fracPair t0 t).P.card + 2) * 2 ^ (T.fracPair t0 t).J.card := by
      simp [FracId.idx, Finset.card_disjSum, Finset.card_product, Finset.card_powerset]; ring
    have h1 : (T.fracPair t0 t).idx.card ≤ g := by
      rw [hcard, hJc]
      exact Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by norm_num) hi)
    have := Bd.hR
    calc 2 * (Bd.c0 + 2 + T.r) + (T.fracPair t0 t).idx.card * g ≤ 2 * (Bd.c0 + 2 + T.r) + g * g :=
          by gcongr
      _ ≤ R := this
  · exact T.fracPair_holds t0 t hcol hsub
  · intro j hj
    rw [fracPair_Den, T.evZ_e]
    have hj' : 1 ≤ j ∧ j ≤ T.col t := by simpa using hj
    exact (T.A_pos j hj'.1 (by omega)).ne'
  · exact hden

end TruncData

end Scholz.S58
