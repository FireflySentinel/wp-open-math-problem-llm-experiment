module

public import Mathlib
public import Scholz.S5_8.Positivity

@[expose] public section

/-!
# §5.2 of COUNTEREXAMPLE.md: the identities (15)/(16) as data, and (17)

TruncData is what §4.2 hands to §5: the symbols of §5.1 with their values, the long strings
(A i, B i), the terms π with their exponent d π (an integer formal vector) and the set I π of
long strings they pass, and the integer truncations in restoration order. At every truncation t,
lying in transition col t (0 = the initial segment), (15) holds:

  ∑_{π ∈ pres t} 2^{-d_π} ∏_{j ∈ I_π, j ≤ col t} (1 - 2^{-B_j}) / (1 - 2^{-A_j}) = 1 - 2^{-U_t}.

The truncation st i (i ≥ 1) is the end of long string i (U = B i) and en i is the end of
transition i (U = A (i+1)).

From (15) at t and at st (col t) we get (16) for the terms added since the transition started.
-/

open Finset

namespace Scholz.S58

/-- The data of §4.2 used in §5. -/
structure TruncData where
  σ : Type
  [instF : Fintype σ]
  [instD : DecidableEq σ]
  val : σ → ℤ
  r : ℕ
  A : ℕ → σ
  B : ℕ → σ
  L : ℕ → ℕ
  hBL : ∀ i, 1 ≤ i → i ≤ r → val (B i) = 2 ^ (L i) * val (A i)
  Term : Type
  [instDT : DecidableEq Term]
  d : Term → ZV σ
  I : Term → Finset ℕ
  Tr : Type
  col : Tr → ℕ
  U : Tr → σ
  pres : Tr → Finset Term
  st : ℕ → Tr
  en : ℕ → Tr
  col_le : ∀ t, col t ≤ r
  col_st : ∀ i, 1 ≤ i → i ≤ r → col (st i) = i
  U_st : ∀ i, 1 ≤ i → i ≤ r → U (st i) = B i
  col_en : ∀ i, i ≤ r → col (en i) = i
  U_en : ∀ i, i ≤ r → U (en i) = A (i + 1)
  pres_mono : ∀ t, 1 ≤ col t → pres (st (col t)) ⊆ pres t
  pres_en : ∀ t, pres t ⊆ pres (en (col t))
  pres_final : ∀ t, pres t ⊆ pres (en r)
  pass_later : ∀ t, ∀ π ∈ pres t, ∀ j, col t < j → j ≤ r → j ∈ I π
  I_sub : ∀ π, I π ⊆ Icc 1 r
  A_pos : ∀ i, 1 ≤ i → i ≤ r + 1 → 0 < val (A i)
  eq15 : ∀ t, ∑ π ∈ pres t, (2:ℝ) ^ (-((evZ val (d π) : ℤ) : ℝ)) *
      ∏ j ∈ (I π).filter (fun j => 1 ≤ j ∧ j ≤ col t),
        (1 - (2:ℝ) ^ (-((val (B j) : ℤ) : ℝ))) / (1 - (2:ℝ) ^ (-((val (A j) : ℤ) : ℝ))) =
      1 - (2:ℝ) ^ (-((val (U t) : ℤ) : ℝ))

attribute [instance] TruncData.instF TruncData.instD TruncData.instDT

namespace TruncData

variable (T : TruncData)

/-- The unit formal vector of a symbol. -/
def e (s : T.σ) : ZV T.σ := Pi.single (some s) 1

/-- B i as a formal vector, with B 0 := 0 (the initial segment). -/
def eB (i : ℕ) : ZV T.σ := if i = 0 then 0 else T.e (T.B i)

theorem evZ_e (s : T.σ) : evZ T.val (T.e s) = T.val s := by
  unfold evZ e
  rw [Finset.sum_eq_single (some s)]
  · simp [valO]
  · intro o _ ho; simp [Pi.single_apply, ho]
  · simp

/-- The terms added in transition col t up to t. -/
def newTerms (t : T.Tr) : Finset T.Term :=
  if T.col t = 0 then T.pres t else T.pres t \ T.pres (T.st (T.col t))

/-- The identity (16) at the truncation t, as a FracId. -/
def frac16 (t : T.Tr) : FracId T.σ T.Term ℕ where
  P := T.newTerms t
  J := Icc 1 (T.col t)
  E π := T.d π - T.eB (T.col t)
  I π := (T.I π).filter (fun j => 1 ≤ j ∧ j ≤ T.col t)
  Num j := T.e (T.B j)
  Den j := T.e (T.A j)
  F := T.e (T.U t) - T.eB (T.col t)

@[simp] theorem frac16_P (t : T.Tr) : (T.frac16 t).P = T.newTerms t := rfl
@[simp] theorem frac16_J (t : T.Tr) : (T.frac16 t).J = Icc 1 (T.col t) := rfl
@[simp] theorem frac16_E (t : T.Tr) (π : T.Term) :
    (T.frac16 t).E π = T.d π - T.eB (T.col t) := rfl
@[simp] theorem frac16_I (t : T.Tr) (π : T.Term) :
    (T.frac16 t).I π = (T.I π).filter (fun j => 1 ≤ j ∧ j ≤ T.col t) := rfl
@[simp] theorem frac16_Num (t : T.Tr) (j : ℕ) : (T.frac16 t).Num j = T.e (T.B j) := rfl
@[simp] theorem frac16_Den (t : T.Tr) (j : ℕ) : (T.frac16 t).Den j = T.e (T.A j) := rfl
@[simp] theorem frac16_F (t : T.Tr) : (T.frac16 t).F = T.e (T.U t) - T.eB (T.col t) := rfl

theorem frac16_I_sub (t : T.Tr) : ∀ π ∈ (T.frac16 t).P, (T.frac16 t).I π ⊆ (T.frac16 t).J := by
  intro π _ j hj
  simp only [frac16, Finset.mem_filter] at hj
  simp only [frac16, Finset.mem_Icc]
  exact hj.2

theorem evZ_eB (i : ℕ) : evZ T.val (T.eB i) = if i = 0 then 0 else T.val (T.B i) := by
  unfold eB
  split_ifs
  · simp [evZ]
  · exact T.evZ_e _

/-- (16) holds for the actual values. -/
theorem frac16_holds (t : T.Tr) : (T.frac16 t).Holds (FracId.act T.val) := by
  classical
  unfold FracId.Holds FracId.lhs FracId.rhs FracId.act
  simp only [frac16, evZ_sub, T.evZ_e, T.evZ_eB]
  set i := T.col t
  -- the term expression of (15)
  set Tm : T.Term → ℝ := fun π => (2:ℝ) ^ (-((evZ T.val (T.d π) : ℤ) : ℝ)) *
      ∏ j ∈ (T.I π).filter (fun j => 1 ≤ j ∧ j ≤ i),
        (1 - (2:ℝ) ^ (-((T.val (T.B j) : ℤ) : ℝ))) / (1 - (2:ℝ) ^ (-((T.val (T.A j) : ℤ) : ℝ)))
  by_cases hi : i = 0
  · simp only [hi, if_true, sub_zero, newTerms]
    rw [if_pos hi]
    have h := T.eq15 t
    rw [← h]
    apply Finset.sum_congr rfl
    intro π _
    have hc : T.col t = 0 := hi
    rw [hc]
  · simp only [hi, if_false, newTerms]
    rw [if_neg hi]
    have h1 := T.eq15 t
    have h2 := T.eq15 (T.st i)
    have hcs : T.col (T.st i) = i := T.col_st i (by omega) (T.col_le t)
    have hUs : T.U (T.st i) = T.B i := T.U_st i (by omega) (T.col_le t)
    rw [hcs, hUs] at h2
    have hsub := T.pres_mono t (by omega)
    have hdiff : ∑ π ∈ T.pres t \ T.pres (T.st i), Tm π =
        (2:ℝ) ^ (-((T.val (T.B i) : ℤ) : ℝ)) - (2:ℝ) ^ (-((T.val (T.U t) : ℤ) : ℝ)) := by
      have := Finset.sum_sdiff hsub (f := Tm)
      simp only [Tm] at this h1 h2 ⊢
      linarith
    have : ∑ π ∈ T.pres t \ T.pres (T.st i),
        (2:ℝ) ^ (-(((evZ T.val (T.d π) - T.val (T.B i) : ℤ)) : ℝ)) *
          ∏ j ∈ (T.I π).filter (fun j => 1 ≤ j ∧ j ≤ i),
            (1 - (2:ℝ) ^ (-((T.val (T.B j) : ℤ) : ℝ))) /
              (1 - (2:ℝ) ^ (-((T.val (T.A j) : ℤ) : ℝ))) =
        (2:ℝ) ^ ((T.val (T.B i) : ℤ) : ℝ) * ∑ π ∈ T.pres t \ T.pres (T.st i), Tm π := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro π _
      simp only [Tm]
      push_cast
      rw [show -((evZ T.val (T.d π) : ℝ) - (T.val (T.B i) : ℝ)) =
        (T.val (T.B i) : ℝ) + -(evZ T.val (T.d π) : ℝ) by ring, Real.rpow_add (by norm_num)]
      ring
    rw [this, hdiff, mul_sub, ← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]
    push_cast
    rw [show (T.val (T.B i) : ℝ) + -(T.val (T.B i) : ℝ) = 0 by ring, Real.rpow_zero]
    congr 2
    ring

/-! ## Bounds for the transfer of (16) -/

/-- Numerical side conditions for transferring (16) (to be supplied from (14) and the counts of
§4): coefficients of the d_π at most c0, at most Tm terms per truncation, and R large. -/
structure TransferBounds (R : ℕ) where
  c0 : ℕ
  Tm : ℕ
  hc0 : ∀ π o, |T.d π o| ≤ c0
  hTm : ∀ t, (T.pres t).card ≤ Tm
  hR : 2 * (c0 + 2 + T.r) + ((Tm + 2) * 2 ^ T.r) * ((Tm + 2) * 2 ^ T.r) ≤ R

theorem abs_sum_unit_le {ι : Type*} (S : Finset ι) (f : ι → ZV T.σ)
    (hf : ∀ j ∈ S, ∀ o, |f j o| ≤ 1) (o : Option T.σ) : |(∑ j ∈ S, f j) o| ≤ S.card := by
  rw [Finset.sum_apply]
  calc |∑ j ∈ S, f j o| ≤ ∑ j ∈ S, |f j o| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ S, (1:ℤ) := Finset.sum_le_sum (fun j hj => hf j hj o)
    _ = S.card := by simp

theorem abs_e_le (s : T.σ) (o : Option T.σ) : |T.e s o| ≤ 1 := by
  unfold e; rw [Pi.single_apply]; split_ifs <;> simp

theorem abs_eB_le (i : ℕ) (o : Option T.σ) : |T.eB i o| ≤ 1 := by
  unfold eB; split_ifs
  · simp
  · exact T.abs_e_le _ _

theorem frac16_yv_le (t : T.Tr) (I : Finset ℕ) (j : ℕ) (o : Option T.σ) :
    |(T.frac16 t).yv I j o| ≤ 1 := by
  unfold FracId.yv
  split_ifs
  · rw [frac16_Num]; exact T.abs_e_le _ _
  · rw [frac16_Den]; exact T.abs_e_le _ _

theorem frac16_expo_bound {R : ℕ} (Bd : T.TransferBounds R) (t : T.Tr)
    (τ : (T.Term × Finset ℕ) ⊕ (Finset ℕ × Bool)) (hτ : τ ∈ (T.frac16 t).idx)
    (o : Option T.σ) : |(T.frac16 t).expo τ o| ≤ ((Bd.c0 + 2 + T.r : ℕ) : ℤ) := by
  classical
  have hi : T.col t ≤ T.r := T.col_le t
  have hSJ : ∀ S ∈ (Icc 1 (T.col t)).powerset, (S.card : ℤ) ≤ T.r := by
    intro S hS
    have h1 := Finset.card_le_card (Finset.mem_powerset.mp hS)
    simp only [Nat.card_Icc, Nat.add_sub_cancel] at h1
    exact_mod_cast h1.trans hi
  rcases τ with ⟨π, S⟩ | ⟨S, b⟩
  · rw [FracId.idx, Finset.inl_mem_disjSum, Finset.mem_product, frac16_J] at hτ
    have hS := hSJ S hτ.2
    have h1 := T.abs_sum_unit_le S (fun j => (T.frac16 t).yv ((T.frac16 t).I π) j)
      (fun j _ o => T.frac16_yv_le t _ j o) o
    have h2 : |(T.frac16 t).E π o| ≤ Bd.c0 + 1 := by
      rw [frac16_E, Pi.sub_apply]
      calc |T.d π o - T.eB (T.col t) o| ≤ |T.d π o| + |T.eB (T.col t) o| := abs_sub _ _
        _ ≤ Bd.c0 + 1 := add_le_add (Bd.hc0 π o) (T.abs_eB_le _ _)
    show |(-((T.frac16 t).E π + ∑ j ∈ S, (T.frac16 t).yv ((T.frac16 t).I π) j)) o| ≤ _
    rw [Pi.neg_apply, abs_neg, Pi.add_apply]
    calc |(T.frac16 t).E π o + (∑ j ∈ S, (T.frac16 t).yv ((T.frac16 t).I π) j) o|
        ≤ |(T.frac16 t).E π o| + |(∑ j ∈ S, (T.frac16 t).yv ((T.frac16 t).I π) j) o| :=
          abs_add_le _ _
      _ ≤ (Bd.c0 + 1) + S.card := add_le_add h2 h1
      _ ≤ ((Bd.c0 + 2 + T.r : ℕ) : ℤ) := by push_cast; linarith
  · rw [FracId.idx, Finset.inr_mem_disjSum, Finset.mem_product, frac16_J] at hτ
    have hS := hSJ S hτ.1
    have h1 := T.abs_sum_unit_le S (fun j => (T.frac16 t).Den j)
      (fun j _ o => by rw [frac16_Den]; exact T.abs_e_le _ _) o
    cases b
    · show |(-(∑ j ∈ S, (T.frac16 t).Den j)) o| ≤ _
      rw [Pi.neg_apply, abs_neg]
      calc |(∑ j ∈ S, (T.frac16 t).Den j) o| ≤ S.card := h1
        _ ≤ ((Bd.c0 + 2 + T.r : ℕ) : ℤ) := by push_cast; linarith
    · show |(-((T.frac16 t).F + ∑ j ∈ S, (T.frac16 t).Den j)) o| ≤ _
      rw [Pi.neg_apply, abs_neg, Pi.add_apply]
      have h2 : |(T.frac16 t).F o| ≤ 2 := by
        rw [frac16_F, Pi.sub_apply]
        calc |T.e (T.U t) o - T.eB (T.col t) o| ≤ |T.e (T.U t) o| + |T.eB (T.col t) o| :=
              abs_sub _ _
          _ ≤ 1 + 1 := add_le_add (T.abs_e_le _ _) (T.abs_eB_le _ _)
          _ = 2 := by norm_num
      calc |(T.frac16 t).F o + (∑ j ∈ S, (T.frac16 t).Den j) o|
          ≤ |(T.frac16 t).F o| + |(∑ j ∈ S, (T.frac16 t).Den j) o| := abs_add_le _ _
        _ ≤ 2 + S.card := add_le_add h2 h1
        _ ≤ ((Bd.c0 + 2 + T.r : ℕ) : ℤ) := by push_cast; linarith

/-- (16) holds under every assignment whose denominators A_j (j ≤ col t, j ∈ some I_π) do not
vanish. -/
theorem frac16_transfer {R : ℕ} (Bd : T.TransferBounds R) (t : T.Tr) (Asg : Assignment T.val R)
    (hden : ∀ j ∈ (T.frac16 t).J, Asg.z ((T.frac16 t).Den j) ≠ 0) :
    (T.frac16 t).Holds Asg.z := by
  classical
  have hi : T.col t ≤ T.r := T.col_le t
  have hPc : (T.frac16 t).P.card ≤ Bd.Tm := by
    have : (T.frac16 t).P ⊆ T.pres t := by
      simp only [frac16, newTerms]; split_ifs
      · exact le_refl _
      · exact Finset.sdiff_subset
    exact (Finset.card_le_card this).trans (Bd.hTm t)
  have hJc : (T.frac16 t).J.card = T.col t := by simp [frac16]
  set g := (Bd.Tm + 2) * 2 ^ T.r
  apply FracId.transfer (T.frac16 t) T.val R (Bd.c0 + 2 + T.r) g (T.frac16_I_sub t)
  · -- coefficient bounds
    intro τ hτ o
    exact T.frac16_expo_bound Bd t τ hτ o
  · -- the number of signed terms
    have h1 : ((T.frac16 t).P.card + 2) * 2 ^ (T.frac16 t).J.card ≤ g := by
      rw [hJc]
      exact Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by norm_num) hi)
    have h2 : g < 2 ^ g := Nat.lt_two_pow_self
    have : ((T.frac16 t).P.card + 2) * 2 ^ (T.frac16 t).J.card < 2 ^ g := lt_of_le_of_lt h1 h2
    exact_mod_cast this
  · -- R is large enough
    have hcard : (T.frac16 t).idx.card = ((T.frac16 t).P.card + 2) * 2 ^ (T.frac16 t).J.card := by
      simp [FracId.idx, Finset.card_disjSum, Finset.card_product, Finset.card_powerset]; ring
    have h1 : (T.frac16 t).idx.card ≤ g := by
      rw [hcard, hJc]
      exact Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by norm_num) hi)
    have := Bd.hR
    calc 2 * (Bd.c0 + 2 + T.r) + (T.frac16 t).idx.card * g ≤ 2 * (Bd.c0 + 2 + T.r) + g * g :=
          by gcongr
      _ ≤ R := this
  · exact T.frac16_holds t
  · intro j hj
    rw [frac16_Den, T.evZ_e]
    have hj' : 1 ≤ j ∧ j ≤ T.col t := by simpa using hj
    exact (T.A_pos j hj'.1 (by omega)).ne'
  · exact hden

/-! ## (15) itself as a FracId -/

/-- The identity (15) at the truncation t, as a FracId. -/
def frac15 (t : T.Tr) : FracId T.σ T.Term ℕ where
  P := T.pres t
  J := Icc 1 (T.col t)
  E π := T.d π
  I π := (T.I π).filter (fun j => 1 ≤ j ∧ j ≤ T.col t)
  Num j := T.e (T.B j)
  Den j := T.e (T.A j)
  F := T.e (T.U t)

@[simp] theorem frac15_P (t : T.Tr) : (T.frac15 t).P = T.pres t := rfl
@[simp] theorem frac15_J (t : T.Tr) : (T.frac15 t).J = Icc 1 (T.col t) := rfl
@[simp] theorem frac15_E (t : T.Tr) (π : T.Term) : (T.frac15 t).E π = T.d π := rfl
@[simp] theorem frac15_I (t : T.Tr) (π : T.Term) :
    (T.frac15 t).I π = (T.I π).filter (fun j => 1 ≤ j ∧ j ≤ T.col t) := rfl
@[simp] theorem frac15_Num (t : T.Tr) (j : ℕ) : (T.frac15 t).Num j = T.e (T.B j) := rfl
@[simp] theorem frac15_Den (t : T.Tr) (j : ℕ) : (T.frac15 t).Den j = T.e (T.A j) := rfl
@[simp] theorem frac15_F (t : T.Tr) : (T.frac15 t).F = T.e (T.U t) := rfl

theorem frac15_I_sub (t : T.Tr) : ∀ π ∈ (T.frac15 t).P, (T.frac15 t).I π ⊆ (T.frac15 t).J := by
  intro π _ j hj
  simp only [frac15, Finset.mem_filter] at hj
  simp only [frac15, Finset.mem_Icc]
  exact hj.2

theorem frac15_holds (t : T.Tr) : (T.frac15 t).Holds (FracId.act T.val) := by
  unfold FracId.Holds FracId.lhs FracId.rhs FracId.act
  simp only [frac15, T.evZ_e]
  exact T.eq15 t

theorem frac15_yv_le (t : T.Tr) (I : Finset ℕ) (j : ℕ) (o : Option T.σ) :
    |(T.frac15 t).yv I j o| ≤ 1 := by
  unfold FracId.yv
  split_ifs
  · rw [frac15_Num]; exact T.abs_e_le _ _
  · rw [frac15_Den]; exact T.abs_e_le _ _

theorem frac15_expo_bound {R : ℕ} (Bd : T.TransferBounds R) (t : T.Tr)
    (τ : (T.Term × Finset ℕ) ⊕ (Finset ℕ × Bool)) (hτ : τ ∈ (T.frac15 t).idx)
    (o : Option T.σ) : |(T.frac15 t).expo τ o| ≤ ((Bd.c0 + 2 + T.r : ℕ) : ℤ) := by
  classical
  have hi : T.col t ≤ T.r := T.col_le t
  have hSJ : ∀ S ∈ (Icc 1 (T.col t)).powerset, (S.card : ℤ) ≤ T.r := by
    intro S hS
    have h1 := Finset.card_le_card (Finset.mem_powerset.mp hS)
    simp only [Nat.card_Icc, Nat.add_sub_cancel] at h1
    exact_mod_cast h1.trans hi
  rcases τ with ⟨π, S⟩ | ⟨S, b⟩
  · rw [FracId.idx, Finset.inl_mem_disjSum, Finset.mem_product, frac15_J] at hτ
    have hS := hSJ S hτ.2
    have h1 := T.abs_sum_unit_le S (fun j => (T.frac15 t).yv ((T.frac15 t).I π) j)
      (fun j _ o => T.frac15_yv_le t _ j o) o
    have h2 : |(T.frac15 t).E π o| ≤ Bd.c0 + 1 := by
      rw [frac15_E]; linarith [Bd.hc0 π o]
    show |(-((T.frac15 t).E π + ∑ j ∈ S, (T.frac15 t).yv ((T.frac15 t).I π) j)) o| ≤ _
    rw [Pi.neg_apply, abs_neg, Pi.add_apply]
    calc |(T.frac15 t).E π o + (∑ j ∈ S, (T.frac15 t).yv ((T.frac15 t).I π) j) o|
        ≤ |(T.frac15 t).E π o| + |(∑ j ∈ S, (T.frac15 t).yv ((T.frac15 t).I π) j) o| :=
          abs_add_le _ _
      _ ≤ (Bd.c0 + 1) + S.card := add_le_add h2 h1
      _ ≤ ((Bd.c0 + 2 + T.r : ℕ) : ℤ) := by push_cast; linarith
  · rw [FracId.idx, Finset.inr_mem_disjSum, Finset.mem_product, frac15_J] at hτ
    have hS := hSJ S hτ.1
    have h1 := T.abs_sum_unit_le S (fun j => (T.frac15 t).Den j)
      (fun j _ o => by rw [frac15_Den]; exact T.abs_e_le _ _) o
    cases b
    · show |(-(∑ j ∈ S, (T.frac15 t).Den j)) o| ≤ _
      rw [Pi.neg_apply, abs_neg]
      calc |(∑ j ∈ S, (T.frac15 t).Den j) o| ≤ S.card := h1
        _ ≤ ((Bd.c0 + 2 + T.r : ℕ) : ℤ) := by push_cast; linarith
    · show |(-((T.frac15 t).F + ∑ j ∈ S, (T.frac15 t).Den j)) o| ≤ _
      rw [Pi.neg_apply, abs_neg, Pi.add_apply]
      have h2 : |(T.frac15 t).F o| ≤ 1 := by rw [frac15_F]; exact T.abs_e_le _ _
      calc |(T.frac15 t).F o + (∑ j ∈ S, (T.frac15 t).Den j) o|
          ≤ |(T.frac15 t).F o| + |(∑ j ∈ S, (T.frac15 t).Den j) o| := abs_add_le _ _
        _ ≤ 1 + S.card := add_le_add h2 h1
        _ ≤ ((Bd.c0 + 2 + T.r : ℕ) : ℤ) := by push_cast; linarith

/-- (15) holds under every assignment whose denominators A_j (j ≤ col t) do not vanish. -/
theorem frac15_transfer {R : ℕ} (Bd : T.TransferBounds R) (t : T.Tr) (Asg : Assignment T.val R)
    (hden : ∀ j ∈ (T.frac15 t).J, Asg.z ((T.frac15 t).Den j) ≠ 0) :
    (T.frac15 t).Holds Asg.z := by
  classical
  have hi : T.col t ≤ T.r := T.col_le t
  have hPc : (T.frac15 t).P.card ≤ Bd.Tm := Bd.hTm t
  have hJc : (T.frac15 t).J.card = T.col t := by simp [frac15]
  set g := (Bd.Tm + 2) * 2 ^ T.r
  apply FracId.transfer (T.frac15 t) T.val R (Bd.c0 + 2 + T.r) g (T.frac15_I_sub t)
  · intro τ hτ o
    exact T.frac15_expo_bound Bd t τ hτ o
  · have h1 : ((T.frac15 t).P.card + 2) * 2 ^ (T.frac15 t).J.card ≤ g := by
      rw [hJc]
      exact Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by norm_num) hi)
    have h2 : g < 2 ^ g := Nat.lt_two_pow_self
    have : ((T.frac15 t).P.card + 2) * 2 ^ (T.frac15 t).J.card < 2 ^ g := lt_of_le_of_lt h1 h2
    exact_mod_cast this
  · have hcard : (T.frac15 t).idx.card = ((T.frac15 t).P.card + 2) * 2 ^ (T.frac15 t).J.card := by
      simp [FracId.idx, Finset.card_disjSum, Finset.card_product, Finset.card_powerset]; ring
    have h1 : (T.frac15 t).idx.card ≤ g := by
      rw [hcard, hJc]
      exact Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by norm_num) hi)
    have := Bd.hR
    calc 2 * (Bd.c0 + 2 + T.r) + (T.frac15 t).idx.card * g ≤ 2 * (Bd.c0 + 2 + T.r) + g * g :=
          by gcongr
      _ ≤ R := this
  · exact T.frac15_holds t
  · intro j hj
    rw [frac15_Den, T.evZ_e]
    have hj' : 1 ≤ j ∧ j ≤ T.col t := by simpa using hj
    exact (T.A_pos j hj'.1 (by omega)).ne'
  · exact hden

end TruncData

end Scholz.S58
