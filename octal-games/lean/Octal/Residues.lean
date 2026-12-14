import Octal.Params

/-!
# Residue Sets `F`, `F'`, Shift Classification (Section 3.2), and Earlier-Layer Coverage (Section 4.3)

This module establishes all finite modular arithmetic properties modulo `h = 2^24`:
* Exact interval characterization of `F` and `F'`
* Non-membership of `s_*` and `-v_J` in `F'`
* Exact unique unordered column-pair characterization of the four exceptional residues
  `B`, `-V`, `W`, `V` in `F` (and their non-membership in `FExtra`)
* Complete classification of `s % h` and parity for all `s ∈ S`
* The Section 4.3 earlier-layer column existence theorem `exists_col_for_earlier_layer`
-/

namespace Octal.Residues

open Octal.Bitwise
open Octal.Params

/-! ## 1. Concrete XOR identities for small labels and powers of two -/

theorem xor_fin16_lt {i j : Fin 16} : i.val ^^^ j.val < 16 := by
  have h1 : i.val < 2 ^ 4 := by omega
  have h2 : j.val < 2 ^ 4 := by omega
  simpa using Nat.xor_lt_two_pow h1 h2

theorem xor_L_fin16 (i : Fin 16) : L ^^^ i.val = L + i.val := by
  have h := xor_mul_two_pow_add (q := 16) (r := i.val) (k := 4) (by omega)
  simpa [L] using h

theorem xor_M_fin16 (i : Fin 16) : M ^^^ i.val = M + i.val := by
  have h := xor_mul_two_pow_add (q := 256) (r := i.val) (k := 4) (by omega)
  simpa [M] using h

theorem xor_N_fin16 (i : Fin 16) : N ^^^ i.val = N + i.val := by
  have h := xor_mul_two_pow_add (q := 4096) (r := i.val) (k := 4) (by omega)
  simpa [N] using h

theorem xor_16_fin16 (i : Fin 16) : 16 ^^^ i.val = 16 + i.val := by
  have h := xor_mul_two_pow_add (q := 1) (r := i.val) (k := 4) (by omega)
  simpa using h

theorem xor_fin16_L (i : Fin 16) : i.val ^^^ L = L + i.val := by
  rw [Nat.xor_comm, xor_L_fin16]

theorem xor_fin16_M (i : Fin 16) : i.val ^^^ M = M + i.val := by
  rw [Nat.xor_comm, xor_M_fin16]

theorem xor_fin16_N (i : Fin 16) : i.val ^^^ N = N + i.val := by
  rw [Nat.xor_comm, xor_N_fin16]

theorem xor_fin16_16 (i : Fin 16) : i.val ^^^ 16 = 16 + i.val := by
  rw [Nat.xor_comm, xor_16_fin16]

theorem xor_fin16_one_lt (i : Fin 16) : i.val ^^^ 1 < 16 :=
  xor_fin16_lt (i := i) (j := ⟨1, by decide⟩)

theorem xor_one_fin16_lt (i : Fin 16) : 1 ^^^ i.val < 16 := by
  rw [Nat.xor_comm]; exact xor_fin16_one_lt i

theorem pairRes_comm (A C : Col) : pairRes A C = pairRes C A := by
  unfold pairRes
  rw [Nat.xor_comm A.sigma C.sigma]
  have hA := A.b_le_V
  have hC := C.b_le_V
  have : (C.sigma ^^^ A.sigma) + h - A.b - C.b = (C.sigma ^^^ A.sigma) + h - C.b - A.b := by pomega
  rw [this]

/-! ## 2. Interval superset for `F` and `F'` -/

/-- The 16 small intervals (mod `h`) containing all odd values of `pairRes A C`. -/
def inFBounds (r : Nat) : Prop :=
  (r ≤ 15) ∨
  (r = h - 1) ∨
  (L ≤ r ∧ r ≤ L + 15) ∨
  (M - B ≤ r ∧ r ≤ M - B + 15) ∨
  (M ≤ r ∧ r ≤ M + 15) ∨
  (N - M + 15 = r) ∨
  (N - B ≤ r ∧ r ≤ N - B + 15) ∨
  (N ≤ r ∧ r ≤ N + 15) ∨
  (h - M - N + 15 = r) ∨
  (h - B - V ≤ r ∧ r ≤ h - B - V + 15) ∨
  (h - V ≤ r ∧ r ≤ h - V + 15) ∨
  (h - M - L + 14 ≤ r ∧ r ≤ h - M - L + 29) ∨
  (h - M + 15 ≤ r ∧ r ≤ h - M + 30) ∨
  (h - M + L + 15 = r) ∨
  (h - 2 * B ≤ r ∧ r ≤ h - 2 * B + 15) ∨
  (h - B ≤ r ∧ r ≤ h - B + 15)

/-- The intervals containing all elements of `F'` modulo `h`. -/
def inFPrimeBounds (r : Nat) : Prop :=
  inFBounds r ∨
  (r = h - D ∨ r = h - D - 2 ∨ r = h - D - 2 * L ∨ r = h - D - 2 * (L + 1))

private theorem inFBounds_of_case {r : Nat}
    (h1 : r ≤ 15 ∨ r = h - 1 ∨ (L ≤ r ∧ r ≤ L + 15) ∨ (M - B ≤ r ∧ r ≤ M - B + 15) ∨
          (M ≤ r ∧ r ≤ M + 15) ∨ (N - M + 15 = r) ∨ (N - B ≤ r ∧ r ≤ N - B + 15) ∨
          (N ≤ r ∧ r ≤ N + 15) ∨ (h - M - N + 15 = r) ∨
          (h - B - V ≤ r ∧ r ≤ h - B - V + 15) ∨ (h - V ≤ r ∧ r ≤ h - V + 15) ∨
          (h - M - L + 14 ≤ r ∧ r ≤ h - M - L + 29) ∨ (h - M + 15 ≤ r ∧ r ≤ h - M + 30) ∨
          (h - M + L + 15 = r) ∨ (h - 2 * B ≤ r ∧ r ≤ h - 2 * B + 15) ∨
          (h - B ≤ r ∧ r ≤ h - B + 15)) : inFBounds r := h1

/-- Prove `inFBounds r` by picking the exact interval directly (no 16-way `omega` splitting). -/
private theorem inFB_0 {r : Nat} (hr : r ≤ 15) : inFBounds r := Or.inl hr
private theorem inFB_neg1 {r : Nat} (hr : r = h - 1 ∨ r ≤ 15) : inFBounds r := by
  rcases hr with hr | hr; exact Or.inr (Or.inl hr); exact Or.inl hr
private theorem inFB_L {r : Nat} (hr : L ≤ r ∧ r ≤ L + 15) : inFBounds r :=
  Or.inr (Or.inr (Or.inl hr))
private theorem inFB_MB {r : Nat} (hr : M - B ≤ r ∧ r ≤ M - B + 15) : inFBounds r :=
  Or.inr (Or.inr (Or.inr (Or.inl hr)))
private theorem inFB_M {r : Nat} (hr : M ≤ r ∧ r ≤ M + 15) : inFBounds r :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hr))))
private theorem inFB_NM {r : Nat} (hr : N - M + 15 = r) : inFBounds r :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hr)))))
private theorem inFB_NB {r : Nat} (hr : N - B ≤ r ∧ r ≤ N - B + 15) : inFBounds r :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hr))))))
private theorem inFB_N {r : Nat} (hr : N ≤ r ∧ r ≤ N + 15) : inFBounds r :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hr)))))))
private theorem inFB_hMN {r : Nat} (hr : h - M - N + 15 = r) : inFBounds r :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hr))))))))
private theorem inFB_hBV {r : Nat} (hr : h - B - V ≤ r ∧ r ≤ h - B - V + 15) : inFBounds r :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hr)))))))))
private theorem inFB_hV {r : Nat} (hr : h - V ≤ r ∧ r ≤ h - V + 15) : inFBounds r :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hr))))))))))
private theorem inFB_hML {r : Nat} (hr : h - M - L + 14 ≤ r ∧ r ≤ h - M - L + 29) : inFBounds r :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hr)))))))))))
private theorem inFB_hM {r : Nat} (hr : h - M + 15 ≤ r ∧ r ≤ h - M + 30) : inFBounds r :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hr))))))))))))
private theorem inFB_hML15 {r : Nat} (hr : h - M + L + 15 = r) : inFBounds r :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hr)))))))))))))
private theorem inFB_h2B {r : Nat} (hr : h - 2 * B ≤ r ∧ r ≤ h - 2 * B + 15) : inFBounds r :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hr))))))))))))))
private theorem inFB_hB {r : Nat} (hr : h - B ≤ r ∧ r ≤ h - B + 15) : inFBounds r :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hr))))))))))))))

theorem pairRes_odd_in_bounds {A C : Col} (hodd : pairRes A C % 2 = 1) :
    inFBounds (pairRes A C) := by
  unfold pairRes at hodd ⊢
  cases A <;> cases C <;>
    simp only [Col.sigma, Col.b, xor_fin16_L, xor_L_fin16, xor_fin16_M, xor_M_fin16,
      xor_fin16_N, xor_N_fin16, xor_fin16_16, xor_16_fin16] at hodd ⊢
  · rename_i i j; exact inFB_0 (by have := xor_fin16_lt (i := i) (j := j); pomega)
  · rename_i i j; exact inFB_hB (by have := xor_fin16_lt (i := i) (j := j); pomega)
  · exact inFB_L (by pomega)
  · exact inFB_M (by pomega)
  · exact inFB_N (by pomega)
  · exact inFB_hM (by pomega)
  · rename_i i; exact inFB_hV (by have := xor_fin16_one_lt i; pomega)
  · rename_i i j; exact inFB_hB (by have := xor_fin16_lt (i := i) (j := j); pomega)
  · rename_i i j; exact inFB_h2B (by have := xor_fin16_lt (i := i) (j := j); pomega)
  · exact inFB_neg1 (by pomega)
  · exact inFB_MB (by pomega)
  · exact inFB_NB (by pomega)
  · exact inFB_hML (by pomega)
  · rename_i i; exact inFB_hBV (by have := xor_fin16_one_lt i; pomega)
  · exact inFB_L (by pomega)
  · exact inFB_neg1 (by pomega)
  · exact absurd hodd (by decide)
  · exact absurd hodd (by decide)
  · exact absurd hodd (by decide)
  · exact inFB_hML15 (by decide)
  · exact absurd hodd (by decide)
  · exact inFB_M (by pomega)
  · exact inFB_MB (by pomega)
  · exact absurd hodd (by decide)
  · exact absurd hodd (by decide)
  · exact absurd hodd (by decide)
  · exact inFB_0 (by decide)
  · exact absurd hodd (by decide)
  · exact inFB_N (by pomega)
  · exact inFB_NB (by pomega)
  · exact absurd hodd (by decide)
  · exact absurd hodd (by decide)
  · exact absurd hodd (by decide)
  · exact inFB_NM (by decide)
  · exact absurd hodd (by decide)
  · exact inFB_hM (by pomega)
  · exact inFB_hML (by pomega)
  · exact inFB_hML15 (by decide)
  · exact inFB_0 (by decide)
  · exact inFB_NM (by decide)
  · exact absurd hodd (by decide)
  · exact inFB_hMN (by decide)
  · rename_i i; exact inFB_hV (by have := xor_one_fin16_lt i; pomega)
  · rename_i i; exact inFB_hBV (by have := xor_one_fin16_lt i; pomega)
  · exact absurd hodd (by decide)
  · exact absurd hodd (by decide)
  · exact absurd hodd (by decide)
  · exact inFB_hMN (by decide)
  · exact absurd hodd (by decide)

theorem inF_imp_bounds {r : Nat} (hr : inF r = true) :
    (r % h) % 2 = 1 ∧ inFBounds (r % h) := by
  rcases (inF_iff r).mp hr with ⟨A, C, hodd, heq⟩
  rw [← heq]
  exact ⟨hodd, pairRes_odd_in_bounds hodd⟩

theorem inFPrime_imp_bounds {r : Nat} (hr : inFPrime r = true) :
    (r % h) % 2 = 1 ∧ inFPrimeBounds (r % h) := by
  rcases (inFPrime_iff r).mp hr with hF | hE
  · rcases inF_imp_bounds hF with ⟨hodd, hb⟩
    exact ⟨hodd, Or.inl hb⟩
  · rcases (inFExtra_iff r).mp hE with h1 | h2 | h3 | h4
    · exact ⟨by pomega, Or.inr (Or.inl h1)⟩
    · exact ⟨by pomega, Or.inr (Or.inr (Or.inl h2))⟩
    · exact ⟨by pomega, Or.inr (Or.inr (Or.inr (Or.inl h3)))⟩
    · exact ⟨by pomega, Or.inr (Or.inr (Or.inr (Or.inr h4)))⟩

theorem not_inFPrime_of_not_bounds {r : Nat} (hr : r < h) (hnot : ¬ inFPrimeBounds r) :
    inFPrime r = false := by
  cases hfp : inFPrime r with
  | false => rfl
  | true =>
    have hb := (inFPrime_imp_bounds hfp).2
    rw [Nat.mod_eq_of_lt hr] at hb
    exact absurd hb hnot

/-! ## 3. Specific non-membership and membership facts for `F`, `F'` -/

theorem inFPrime_sStar_false : inFPrime (D - 2) = false := by
  apply not_inFPrime_of_not_bounds (by pomega)
  unfold inFPrimeBounds inFBounds
  pomega

theorem inFPrime_neg_vJ_false {J : Nat} (hJ16 : J % 16 = 0) (hJN : J < N) :
    inFPrime (h - vJ J) = false := by
  have hvpos := vJ_pos J
  have hvlt : vJ J < N := vJ_lt hJ16 (by decide) hJN
  apply not_inFPrime_of_not_bounds (by pomega)
  unfold inFPrimeBounds inFBounds vJ
  split <;> pomega

theorem inF_neg_B_true : inF (h - B) = true := by
  rw [inF_iff]
  refine ⟨.P 0, .R 0, ?_, ?_⟩ <;> decide

theorem inFExtra_B_false : inFExtra B = false := by decide
theorem inFExtra_negV_false : inFExtra (h - V) = false := by decide
theorem inFExtra_W_false : inFExtra W = false := by decide
theorem inFExtra_V_false : inFExtra V = false := by decide

/-! ## 4. Unique unordered column pairs for `B`, `-V`, `W`, `V` in `F` -/

theorem pairRes_eq_B_iff {A C : Col} :
    pairRes A C = B ↔ (A = .P 1 ∧ C = .Q) ∨ (A = .Q ∧ C = .P 1) := by
  constructor
  · intro heq
    unfold pairRes at heq
    cases A <;> cases C <;>
      simp only [Col.sigma, Col.b, xor_fin16_L, xor_L_fin16, xor_fin16_M, xor_M_fin16,
        xor_fin16_N, xor_N_fin16, xor_fin16_16, xor_16_fin16] at heq
    all_goals
      first
      | (exact absurd heq (by decide))
      | pomega
      | (rename_i i j; have hlt : i.val ^^^ j.val < 16 := xor_fin16_lt; pomega)
      | (rename_i i; have hlt1 : i.val ^^^ 1 < 16 := xor_fin16_one_lt i;
         have hlt2 : 1 ^^^ i.val < 16 := xor_one_fin16_lt i; pomega)
      | (left; refine ⟨congrArg Col.P (Fin.ext ?_), rfl⟩; pomega)
      | (right; refine ⟨rfl, congrArg Col.P (Fin.ext ?_)⟩; pomega)
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> decide

theorem pairRes_eq_negV_iff {A C : Col} :
    pairRes A C = h - V ↔ (A = .P 1 ∧ C = .T) ∨ (A = .T ∧ C = .P 1) := by
  constructor
  · intro heq
    unfold pairRes at heq
    cases A <;> cases C <;>
      simp only [Col.sigma, Col.b, xor_fin16_L, xor_L_fin16, xor_fin16_M, xor_M_fin16,
        xor_fin16_N, xor_N_fin16, xor_fin16_16, xor_16_fin16] at heq
    all_goals
      first
      | (exact absurd heq (by decide))
      | pomega
      | (rename_i i j; have hlt : i.val ^^^ j.val < 16 := xor_fin16_lt; pomega)
      | (rename_i i; have hlt := xor_fin16_one_lt i; pomega)
      | (rename_i i; have hlt := xor_one_fin16_lt i; pomega)
      | (rename_i i; have hlt := xor_fin16_one_lt i;
         have h0 : i.val ^^^ 1 = 0 := by pomega
         have hi1 : i.val = 1 := (xor_eq_zero_iff i.val 1).mp h0
         left; exact ⟨congrArg Col.P (Fin.ext hi1), rfl⟩)
      | (rename_i i; have hlt := xor_one_fin16_lt i;
         have h0 : 1 ^^^ i.val = 0 := by pomega
         have hi1 : i.val = 1 := ((xor_eq_zero_iff 1 i.val).mp h0).symm
         right; exact ⟨rfl, congrArg Col.P (Fin.ext hi1)⟩)
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> decide

theorem pairRes_eq_W_iff {A C : Col} :
    pairRes A C = W ↔ (A = .P 1 ∧ C = .X) ∨ (A = .X ∧ C = .P 1) := by
  constructor
  · intro heq
    unfold pairRes at heq
    cases A <;> cases C <;>
      simp only [Col.sigma, Col.b, xor_fin16_L, xor_L_fin16, xor_fin16_M, xor_M_fin16,
        xor_fin16_N, xor_N_fin16, xor_fin16_16, xor_16_fin16] at heq
    all_goals
      first
      | (exact absurd heq (by decide))
      | pomega
      | (rename_i i j; have hlt : i.val ^^^ j.val < 16 := xor_fin16_lt; pomega)
      | (rename_i i; have hlt1 : i.val ^^^ 1 < 16 := xor_fin16_one_lt i;
         have hlt2 : 1 ^^^ i.val < 16 := xor_one_fin16_lt i; pomega)
      | (left; refine ⟨congrArg Col.P (Fin.ext ?_), rfl⟩; pomega)
      | (right; refine ⟨rfl, congrArg Col.P (Fin.ext ?_)⟩; pomega)
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> decide

theorem pairRes_eq_V_iff {A C : Col} :
    pairRes A C = V ↔ (A = .P 1 ∧ C = .Y) ∨ (A = .Y ∧ C = .P 1) := by
  constructor
  · intro heq
    unfold pairRes at heq
    cases A <;> cases C <;>
      simp only [Col.sigma, Col.b, xor_fin16_L, xor_L_fin16, xor_fin16_M, xor_M_fin16,
        xor_fin16_N, xor_N_fin16, xor_fin16_16, xor_16_fin16] at heq
    all_goals
      first
      | (exact absurd heq (by decide))
      | pomega
      | (rename_i i j; have hlt : i.val ^^^ j.val < 16 := xor_fin16_lt; pomega)
      | (rename_i i; have hlt1 : i.val ^^^ 1 < 16 := xor_fin16_one_lt i;
         have hlt2 : 1 ^^^ i.val < 16 := xor_one_fin16_lt i; pomega)
      | (left; refine ⟨congrArg Col.P (Fin.ext ?_), rfl⟩; pomega)
      | (right; refine ⟨rfl, congrArg Col.P (Fin.ext ?_)⟩; pomega)
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> decide

/-! ## 5. Complete modular classification of all `s ∈ S` -/

/-- Explicit structural decomposition of `s ∈ S`. -/
inductive SCase (s : Nat) : Prop where
  | star (hs : s = sStar)
  | qxy (C : Col) (H J : Nat) (hCH : (C = .Q ∧ H = L) ∨ (C = .X ∧ H = M) ∨ (C = .Y ∧ H = N))
      (hJH : J < H) (hJ16 : J % 16 = 0) (hs : s = C.c / 2 - vJ J)
  | half (w : Nat) (hw1 : 1 ≤ w) (hw2 : w < h) (hwodd : w % 2 = 1)
      (hnotF : inFPrime w = false) (hs : s = p / 2 + w)
  | trigR (i : Fin 16) (ell : Nat) (hell : ell = 2 ∨ ell = 3)
      (hs : s = ell * p + (Col.R i).c - (Col.P 1).c - Col.Q.c)
  | trigZero (C : Col) (hb : C.b = 0) (ell : Nat) (hell : ell = 2 ∨ ell = 3)
      (hs : s = ell * p + C.c - (Col.P 1).c - Col.T.c)
  | trigZ (ell : Nat) (hell : ell = 0 ∨ ell = 1)
      (hs : s = ell * p + Col.Z.c - (Col.P 1).c - Col.X.c)
  | trigT (ell : Nat) (hell : ell = 0 ∨ ell = 1)
      (hs : s = ell * p + Col.T.c - (Col.P 1).c - Col.Y.c)

theorem inS_cases {s : Nat} (hs : inS s = true) : SCase s := by
  simp only [inS, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    Bool.not_eq_true', List.any_eq_true, beq_iff_eq] at hs
  rcases hs with ((((((((h1 | h2) | h3) | h4) | h5) | ⟨i, _, h6 | h6⟩) | ⟨C, _, hb, h7 | h7⟩) | (h8 | h8)) | (h9 | h9))
  · exact SCase.star h1
  · have hQ : L < Col.Q.c / 2 := by have := Col.Q.c_ge_P0; pomega
    rcases (isQXYShiftFor_iff (C := .Q) (H := L) (by decide) hQ).mp h2 with ⟨J, hJH, hJ16, heq⟩
    exact SCase.qxy .Q L J (Or.inl ⟨rfl, rfl⟩) hJH hJ16 heq
  · have hX : M < Col.X.c / 2 := by have := Col.X.c_ge_P0; pomega
    rcases (isQXYShiftFor_iff (C := .X) (H := M) (by decide) hX).mp h3 with ⟨J, hJH, hJ16, heq⟩
    exact SCase.qxy .X M J (Or.inr (Or.inl ⟨rfl, rfl⟩)) hJH hJ16 heq
  · have hY : N < Col.Y.c / 2 := by have := Col.Y.c_ge_P0; pomega
    rcases (isQXYShiftFor_iff (C := .Y) (H := N) (by decide) hY).mp h4 with ⟨J, hJH, hJ16, heq⟩
    exact SCase.qxy .Y N J (Or.inr (Or.inr ⟨rfl, rfl⟩)) hJH hJ16 heq
  · rcases h5 with ⟨⟨h5a, h5b, h5c⟩, h5d⟩
    exact SCase.half (s - p / 2) (by omega) (by omega) h5c h5d (by omega)
  · exact SCase.trigR i 2 (Or.inl rfl) h6
  · exact SCase.trigR i 3 (Or.inr rfl) h6
  · exact SCase.trigZero C hb 2 (Or.inl rfl) h7
  · exact SCase.trigZero C hb 3 (Or.inr rfl) h7
  · exact SCase.trigZ 0 (Or.inl rfl) (by simpa using h8)
  · exact SCase.trigZ 1 (Or.inr rfl) (by simpa using h8)
  · exact SCase.trigT 0 (Or.inl rfl) (by simpa using h9)
  · exact SCase.trigT 1 (Or.inr rfl) (by simpa using h9)

/-- General modular subtraction lemma modulo `h`: if `x + y = z`, then `x % h = (z % h + h - y % h) % h`. -/
theorem mod_h_of_add_eq {x y z : Nat} (hsum : x + y = z) :
    x % h = (z % h + h - y % h) % h := by
  have hdx := Nat.div_add_mod x h
  have hdy := Nat.div_add_mod y h
  have hdz := Nat.div_add_mod z h
  have hmx : x % h < h := Nat.mod_lt _ (by decide)
  have hmy : y % h < h := Nat.mod_lt _ (by decide)
  have hmz : z % h < h := Nat.mod_lt _ (by decide)
  have hmul : h * (x / h + y / h) = h * (x / h) + h * (y / h) := Nat.mul_add h _ _
  have hlin : h * (x / h + y / h) + (x % h + y % h) = h * (z / h) + z % h := by omega
  have hmod := congrArg (· % h) hlin
  rw [Nat.mul_add_mod, Nat.mul_add_mod, Nat.mod_eq_of_lt hmz] at hmod
  pomega

theorem mod_h_sub_of_le {a b : Nat} (hle : b ≤ a) :
    (a - b) % h = (a % h + h - b % h) % h :=
  mod_h_of_add_eq (Nat.sub_add_cancel hle)

theorem mul_p_mod_h (k : Nat) : (k * p) % h = 0 := by
  rw [Nat.mul_mod, p_mod_h, Nat.mul_zero, Nat.zero_mod]

theorem SCase.mod_h_qxy {C : Col} {H J : Nat}
    (hCH : (C = .Q ∧ H = L) ∨ (C = .X ∧ H = M) ∨ (C = .Y ∧ H = N))
    (hJH : J < H) (hJ16 : J % 16 = 0) :
    (C.c / 2 - vJ J) % h = h - vJ J := by
  have hb0 : C.b = 0 := by rcases hCH with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> rfl
  have hH16 : H % 16 = 0 := by rcases hCH with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> decide
  have hvlt : vJ J < H := vJ_lt hJ16 hH16 hJH
  have hvN : vJ J < N := by rcases hCH with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> pomega
  have hvpos := vJ_pos J
  have hc0 := C.c_ge_P0
  have hc2 := C.c_div_two_mod_h hb0
  rw [mod_h_sub_of_le (by pomega), hc2, Nat.mod_eq_of_lt (by pomega)]
  rw [Nat.zero_add, Nat.mod_eq_of_lt (by pomega)]

theorem SCase.mod_h_trigR {i : Fin 16} {ell : Nat} (hell : ell = 2 ∨ ell = 3) :
    (ell * p + (Col.R i).c - (Col.P 1).c - Col.Q.c) % h = B := by
  have hTp := cT_lt_p_div_100
  have hQ := Col.Q.c_le_T
  have hP1 := (Col.P 1).c_le_T
  have hle : (Col.P 1).c + Col.Q.c ≤ ell * p + (Col.R i).c := by rcases hell with rfl | rfl <;> pomega
  have hsum : (ell * p + (Col.R i).c - (Col.P 1).c - Col.Q.c) + ((Col.P 1).c + Col.Q.c) =
      ell * p + (Col.R i).c := by omega
  rw [mod_h_of_add_eq hsum]
  have hm1 : (ell * p + (Col.R i).c) % h = B := by
    rw [Nat.add_mod, mul_p_mod_h, Col.c_mod_h]; rfl
  have hm2 : ((Col.P 1).c + Col.Q.c) % h = 0 := by
    rw [Nat.add_mod, Col.c_mod_h, Col.c_mod_h]; rfl
  rw [hm1, hm2]; decide

theorem SCase.mod_h_trigZero {C : Col} (hb : C.b = 0) {ell : Nat} (hell : ell = 2 ∨ ell = 3) :
    (ell * p + C.c - (Col.P 1).c - Col.T.c) % h = h - V := by
  have hTp := cT_lt_p_div_100
  have hP1 := (Col.P 1).c_le_T
  have hle : (Col.P 1).c + Col.T.c ≤ ell * p + C.c := by rcases hell with rfl | rfl <;> pomega
  have hsum : (ell * p + C.c - (Col.P 1).c - Col.T.c) + ((Col.P 1).c + Col.T.c) =
      ell * p + C.c := by omega
  rw [mod_h_of_add_eq hsum]
  have hm1 : (ell * p + C.c) % h = 0 := by
    rw [Nat.add_mod, mul_p_mod_h, Col.c_mod_h, hb]; rfl
  have hm2 : ((Col.P 1).c + Col.T.c) % h = V := by
    rw [Nat.add_mod, Col.c_mod_h, Col.c_mod_h]; rfl
  rw [hm1, hm2]; decide

theorem SCase.mod_h_trigZ (ell : Nat) :
    (ell * p + Col.Z.c - (Col.P 1).c - Col.X.c) % h = W := by
  have hXZ := Col.c_gap (C₁ := .X) (C₂ := .Z) (by simp [Col.nu])
  have hP1X := Col.c_lt_of_nu_lt (C₁ := .P 1) (C₂ := .X) (by simp [Col.nu])
  have hsum : (ell * p + Col.Z.c - (Col.P 1).c - Col.X.c) + ((Col.P 1).c + Col.X.c) =
      ell * p + Col.Z.c := by omega
  rw [mod_h_of_add_eq hsum]
  have hm1 : (ell * p + Col.Z.c) % h = W := by
    rw [Nat.add_mod, mul_p_mod_h, Col.c_mod_h]; rfl
  have hm2 : ((Col.P 1).c + Col.X.c) % h = 0 := by
    rw [Nat.add_mod, Col.c_mod_h, Col.c_mod_h]; rfl
  rw [hm1, hm2]; decide

theorem SCase.mod_h_trigT (ell : Nat) :
    (ell * p + Col.T.c - (Col.P 1).c - Col.Y.c) % h = V := by
  have hYT := Col.c_gap (C₁ := .Y) (C₂ := .T) (by simp [Col.nu])
  have hP1Y := Col.c_lt_of_nu_lt (C₁ := .P 1) (C₂ := .Y) (by simp [Col.nu])
  have hsum : (ell * p + Col.T.c - (Col.P 1).c - Col.Y.c) + ((Col.P 1).c + Col.Y.c) =
      ell * p + Col.T.c := by omega
  rw [mod_h_of_add_eq hsum]
  have hm1 : (ell * p + Col.T.c) % h = V := by
    rw [Nat.add_mod, mul_p_mod_h, Col.c_mod_h]; rfl
  have hm2 : ((Col.P 1).c + Col.Y.c) % h = 0 := by
    rw [Nat.add_mod, Col.c_mod_h, Col.c_mod_h]; rfl
  rw [hm1, hm2]; decide

/-- Every `s ∈ S` is odd. -/
theorem inS_odd {s : Nat} (hs : inS s = true) : s % 2 = 1 := by
  have hmod2 : s % 2 = (s % h) % 2 := by
    have hdm := Nat.div_add_mod s h
    pomega
  rw [hmod2]
  cases inS_cases hs with
  | star heq => rw [heq]; decide
  | qxy C H J hCH hJH hJ16 heq =>
    rw [heq, SCase.mod_h_qxy hCH hJH hJ16]
    have := vJ_odd hJ16
    have hvlt : vJ J < N := by
      have hH16 : H % 16 = 0 := by rcases hCH with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> decide
      have := vJ_lt hJ16 hH16 hJH
      rcases hCH with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> pomega
    pomega
  | half w hw1 hw2 hwodd _ heq =>
    rw [heq, Nat.add_mod, p_div_two_mod_h, Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hw2]
    exact hwodd
  | trigR i ell hell heq => rw [heq, SCase.mod_h_trigR hell]; decide
  | trigZero C hb ell hell heq => rw [heq, SCase.mod_h_trigZero hb hell]; decide
  | trigZ ell _ heq => rw [heq, SCase.mod_h_trigZ ell]; decide
  | trigT ell _ heq => rw [heq, SCase.mod_h_trigT ell]; decide

/-- Every `s ∈ S` avoids `inFExtra` (`-D - 2d` for `d ∈ {0, 1, L, L+1}`). -/
theorem inS_not_inFExtra {s : Nat} (hs : inS s = true) : inFExtra s = false := by
  rw [← inFExtra_mod]
  cases inS_cases hs with
  | star heq => rw [heq]; decide
  | qxy C H J hCH hJH hJ16 heq =>
    rw [heq, SCase.mod_h_qxy hCH hJH hJ16]
    have hJN : J < N := by rcases hCH with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> pomega
    have hfp := inFPrime_neg_vJ_false hJ16 hJN
    cases hfe : inFExtra (h - vJ J) with
    | false => rfl
    | true => simp [inFPrime, hfe] at hfp
  | half w hw1 hw2 _ hnotF heq =>
    rw [heq, Nat.add_mod, p_div_two_mod_h, Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hw2]
    cases hfe : inFExtra w with
    | false => rfl
    | true => simp [inFPrime, hfe] at hnotF
  | trigR i ell hell heq => rw [heq, SCase.mod_h_trigR hell]; exact inFExtra_B_false
  | trigZero C hb ell hell heq => rw [heq, SCase.mod_h_trigZero hb hell]; exact inFExtra_negV_false
  | trigZ ell _ heq => rw [heq, SCase.mod_h_trigZ ell]; exact inFExtra_W_false
  | trigT ell _ heq => rw [heq, SCase.mod_h_trigT ell]; exact inFExtra_V_false

/-- No `s ∈ S` has `s % h = h - B`. -/
theorem inS_mod_h_ne_negB {s : Nat} (hs : inS s = true) : s % h ≠ h - B := by
  cases inS_cases hs with
  | star heq => rw [heq]; decide
  | qxy C H J hCH hJH hJ16 heq =>
    rw [heq, SCase.mod_h_qxy hCH hJH hJ16]
    have hJN : J < N := by rcases hCH with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> pomega
    intro heqB
    have hfp := inFPrime_neg_vJ_false hJ16 hJN
    rw [heqB] at hfp
    have htrue := inF_neg_B_true
    simp [inFPrime, htrue] at hfp
  | half w hw1 hw2 _ hnotF heq =>
    rw [heq, Nat.add_mod, p_div_two_mod_h, Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hw2]
    intro heqB
    rw [heqB] at hnotF
    have htrue := inF_neg_B_true
    simp [inFPrime, htrue] at hnotF
  | trigR i ell hell heq => rw [heq, SCase.mod_h_trigR hell]; decide
  | trigZero C hb ell hell heq => rw [heq, SCase.mod_h_trigZero hb hell]; decide
  | trigZ ell _ heq => rw [heq, SCase.mod_h_trigZ ell]; decide
  | trigT ell _ heq => rw [heq, SCase.mod_h_trigT ell]; decide

/-- If `s ∈ S` and `inF s = true`, then `s` MUST come from the last four rows of the `S` table. -/
theorem inS_and_inF_cases {s : Nat} (hs : inS s = true) (hF : inF s = true) :
    (∃ (i : Fin 16) (ell : Nat), (ell = 2 ∨ ell = 3) ∧
        s = ell * p + (Col.R i).c - (Col.P 1).c - Col.Q.c ∧ s % h = B) ∨
    (∃ (C : Col) (ell : Nat), C.b = 0 ∧ (ell = 2 ∨ ell = 3) ∧
        s = ell * p + C.c - (Col.P 1).c - Col.T.c ∧ s % h = h - V) ∨
    (∃ (ell : Nat), (ell = 0 ∨ ell = 1) ∧
        s = ell * p + Col.Z.c - (Col.P 1).c - Col.X.c ∧ s % h = W) ∨
    (∃ (ell : Nat), (ell = 0 ∨ ell = 1) ∧
        s = ell * p + Col.T.c - (Col.P 1).c - Col.Y.c ∧ s % h = V) := by
  rw [← inF_mod] at hF
  cases inS_cases hs with
  | star heq =>
    rw [heq] at hF
    have hm : sStar % h = D - 2 := by decide
    rw [hm] at hF
    have hfp := inFPrime_sStar_false
    simp [inFPrime, hF] at hfp
  | qxy C H J hCH hJH hJ16 heq =>
    rw [heq, SCase.mod_h_qxy hCH hJH hJ16] at hF
    have hJN : J < N := by rcases hCH with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> pomega
    have hfp := inFPrime_neg_vJ_false hJ16 hJN
    simp [inFPrime, hF] at hfp
  | half w hw1 hw2 _ hnotF heq =>
    rw [heq, Nat.add_mod, p_div_two_mod_h, Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hw2] at hF
    simp [inFPrime, hF] at hnotF
  | trigR i ell hell heq =>
    exact Or.inl ⟨i, ell, hell, heq, by rw [heq]; exact SCase.mod_h_trigR hell⟩
  | trigZero C hb ell hell heq =>
    exact Or.inr (Or.inl ⟨C, ell, hb, hell, heq, by rw [heq]; exact SCase.mod_h_trigZero hb hell⟩)
  | trigZ ell hell heq =>
    exact Or.inr (Or.inr (Or.inl ⟨ell, hell, heq, by rw [heq]; exact SCase.mod_h_trigZ ell⟩))
  | trigT ell hell heq =>
    exact Or.inr (Or.inr (Or.inr ⟨ell, hell, heq, by rw [heq]; exact SCase.mod_h_trigT ell⟩))

/-! ## 6. Section 4.3: Earlier-layer column existence theorem -/

/-- A residue `x < h` is blocked for the `(P, R)` pair choice if:
* `x` is odd and `inFPrime x = true`, or
* `x` is even and `inFPrime ((x + h - B) % h) = true`. -/
def isBadX (x : Nat) : Prop :=
  (x % 2 = 1 ∧ inFPrime x = true) ∨
  (x % 2 = 0 ∧ inFPrime ((x + h - B) % h) = true)

private theorem badX_odd_bounds {x : Nat} (hx : x < h) (hfp : inFPrime x = true) :
    inFPrimeBounds x := by
  have hb := (inFPrime_imp_bounds hfp).2
  rwa [Nat.mod_eq_of_lt hx] at hb

private theorem badX_even_bounds {x : Nat}
    (hfp : inFPrime ((x + h - B) % h) = true) :
    inFPrimeBounds ((x + h - B) % h) := by
  have hb := (inFPrime_imp_bounds hfp).2
  rwa [Nat.mod_mod] at hb

/-- Helper: decompose `inFPrimeBounds u` into cases and check against another narrow bound quickly. -/
private theorem overlap_pair {u v : Nat} (hu_lt : u < h) (hv_lt : v < h)
    (hu : inFPrimeBounds u) (hv : inFPrimeBounds v)
    (hdiff : (u + h - v) % h = B - 1 ∨ (u + h - v) % h = B + 1) :
    (u ≤ 15) ∨
    (u = h - 1) ∨
    (h - B ≤ u ∧ u ≤ h - B + 15) ∨
    (L ≤ u ∧ u ≤ L + 15) ∨
    (M ≤ u ∧ u ≤ M + 15) ∨
    (N ≤ u ∧ u ≤ N + 15) ∨
    (h - M + 15 ≤ u ∧ u ≤ h - M + 30) ∨
    (h - V ≤ u ∧ u ≤ h - V + 15) ∨
    (h - M + L + 15 = u) := by
  unfold inFPrimeBounds inFBounds at hu hv
  rcases hu with (h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1) | (h1 | h1 | h1 | h1)
  all_goals
    first
    | (left; pomega)
    | (right; left; pomega)
    | (right; right; left; pomega)
    | (right; right; right; left; pomega)
    | (right; right; right; right; left; pomega)
    | (right; right; right; right; right; left; pomega)
    | (right; right; right; right; right; right; left; pomega)
    | (right; right; right; right; right; right; right; left; pomega)
    | (right; right; right; right; right; right; right; right; pomega)
    | (exfalso;
       rcases hv with (h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2) | (h2 | h2 | h2 | h2) <;>
         pomega)

/-- If both `x` and `(x + h - 1) % h` are in `isBadX` (one odd, one even), then `x` must lie near
one of the 8 overlapping centers of Section 4.3 (`0, -L, L, M, N, -M, -N, L - M`). -/
private theorem overlap_centers_of_adj_bad {x : Nat} (hx : x < h)
    (h0 : isBadX x) (h1 : isBadX ((x + h - 1) % h)) :
    (x ≤ 16) ∨
    (h - 1 ≤ x) ∨
    (h - L - 1 ≤ x ∧ x ≤ h - L + 15) ∨
    (L ≤ x ∧ x ≤ L + 16) ∨
    (M ≤ x ∧ x ≤ M + 16) ∨
    (N ≤ x ∧ x ≤ N + 16) ∨
    (h - M + 15 ≤ x ∧ x ≤ h - M + 31) ∨
    (h - N - 1 ≤ x ∧ x ≤ h - N + 15) ∨
    (h - M + L + 15 ≤ x ∧ x ≤ h - M + L + 16) := by
  have h1lt : (x + h - 1) % h < h := Nat.mod_lt _ (by decide)
  by_cases hpar : x % 2 = 1
  · have hfp0 : inFPrime x = true := by rcases h0 with ⟨_, h⟩ | ⟨he, _⟩; exact h; omega
    have hpar1 : ((x + h - 1) % h) % 2 = 0 := by pomega
    have hfp1 : inFPrime ((((x + h - 1) % h) + h - B) % h) = true := by
      rcases h1 with ⟨ho, _⟩ | ⟨_, h⟩; omega; exact h
    have hb0 := badX_odd_bounds hx hfp0
    have hb1 := badX_even_bounds hfp1
    have hdiff : (x + h - ((((x + h - 1) % h) + h - B) % h)) % h = B + 1 := by pomega
    have hov := overlap_pair hx (Nat.mod_lt _ (by decide)) hb0 hb1 (Or.inr hdiff)
    pomega
  · have hpar0 : x % 2 = 0 := by omega
    have hfp0 : inFPrime ((x + h - B) % h) = true := by rcases h0 with ⟨ho, _⟩ | ⟨_, h⟩; omega; exact h
    have hpar1 : ((x + h - 1) % h) % 2 = 1 := by pomega
    have hfp1 : inFPrime ((x + h - 1) % h) = true := by
      rcases h1 with ⟨_, h⟩ | ⟨he, _⟩; exact h; omega
    have hb0 := badX_even_bounds hfp0
    have hb1 := badX_odd_bounds h1lt hfp1
    have hdiff : (((x + h - 1) % h) + h - ((x + h - B) % h)) % h = B - 1 := by pomega
    have hov := overlap_pair h1lt (Nat.mod_lt _ (by decide)) hb1 hb0 (Or.inl hdiff)
    pomega

/-- Crucial 4-point lemma: if `r < h` with `r % 16 ∈ {0, 1}` has all four points
`r, r - 1, r - 14, r - 15 (mod h)` blocked by `isBadX`, then `r = L + 16`. -/
theorem eq_L_add_16_of_four_bad {r : Nat} (hr : r < h) (hmod16 : r % 16 = 0 ∨ r % 16 = 1)
    (h0 : isBadX r)
    (h1 : isBadX ((r + h - 1) % h))
    (h14 : isBadX ((r + h - 14) % h))
    (h15 : isBadX ((r + h - 15) % h)) :
    r = L + 16 := by
  have hcent0 := overlap_centers_of_adj_bad hr h0 h1
  have hr14lt : (r + h - 14) % h < h := Nat.mod_lt _ (by decide)
  have h15eq : (((r + h - 14) % h) + h - 1) % h = (r + h - 15) % h := by pomega
  have hcent14 := overlap_centers_of_adj_bad hr14lt h14 (by rw [h15eq]; exact h15)
  by_cases hrEq : r = L + 16
  · exact hrEq
  · have hcand : r = 16 ∨ r = M + 16 ∨ r = N + 16 := by pomega
    rcases hcand with rfl | rfl | rfl
    · rcases h0 with ⟨ho, _⟩ | ⟨_, hfp⟩
      · pomega
      · have hnot : inFPrime ((16 + h - B) % h) = false := by
          apply not_inFPrime_of_not_bounds (by decide)
          unfold inFPrimeBounds inFBounds; pomega
        rw [hnot] at hfp; cases hfp
    · rcases h0 with ⟨ho, _⟩ | ⟨_, hfp⟩
      · pomega
      · have hnot : inFPrime ((M + 16 + h - B) % h) = false := by
          apply not_inFPrime_of_not_bounds (by decide)
          unfold inFPrimeBounds inFBounds; pomega
        rw [hnot] at hfp; cases hfp
    · rcases h0 with ⟨ho, _⟩ | ⟨_, hfp⟩
      · pomega
      · have hnot : inFPrime ((N + 16 + h - B) % h) = false := by
          apply not_inFPrime_of_not_bounds (by decide)
          unfold inFPrimeBounds inFBounds; pomega
        rw [hnot] at hfp; cases hfp

/-- Helper for the exception block `t ∈ [h - L - 16, h - L - 1]`: computing `t ^^^ M` and `t ^^^ 16`. -/
private theorem xor_M_of_exception {t : Nat} (h1 : h - L - 16 ≤ t) (h2 : t < h - L) :
    t ^^^ M = t - M := by
  have hbit : (t - M) &&& M = 0 := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and, Nat.zero_testBit]
    by_cases hi : i = 12
    · subst hi
      have htb : (t - M).testBit 12 = decide (((t - M) / 2 ^ 12) % 2 = 1) := Nat.testBit_eq_decide_div_mod_eq
      have hdiv : ((t - M) / 2 ^ 12) % 2 = 0 := by pomega
      rw [htb, hdiv]; rfl
    · have hM : M.testBit i = false := by
        have hMpow : M = 2 ^ 12 := M_eq_pow
        rw [hMpow, Nat.testBit_two_pow]
        simp [Ne.symm hi]
      simp [hM]
  have hadd : (t - M) ^^^ M = (t - M) + M := xor_eq_add_of_and_eq_zero hbit
  have htm : (t - M) + M = t := by pomega
  rw [htm] at hadd
  calc t ^^^ M = ((t - M) ^^^ M) ^^^ M := by rw [hadd]
    _ = t - M := xor_cancel_right _ _

private theorem xor_16_of_exception {t : Nat} (h1 : h - L - 16 ≤ t) (h2 : t < h - L) :
    t ^^^ 16 = t - 16 := by
  have hbit : (t - 16) &&& 16 = 0 := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and, Nat.zero_testBit]
    by_cases hi : i = 4
    · subst hi
      have htb : (t - 16).testBit 4 = decide (((t - 16) / 2 ^ 4) % 2 = 1) := Nat.testBit_eq_decide_div_mod_eq
      have hdiv : ((t - 16) / 2 ^ 4) % 2 = 0 := by pomega
      rw [htb, hdiv]; rfl
    · have h16 : (16 : Nat).testBit i = false := by
        have hpow : (16 : Nat) = 2 ^ 4 := by decide
        rw [hpow, Nat.testBit_two_pow]
        simp [Ne.symm hi]
      simp [h16]
  have hadd : (t - 16) ^^^ 16 = (t - 16) + 16 := xor_eq_add_of_and_eq_zero hbit
  have ht16 : (t - 16) + 16 = t := by pomega
  rw [ht16] at hadd
  calc t ^^^ 16 = ((t - 16) ^^^ 16) ^^^ 16 := by rw [hadd]
    _ = t - 16 := xor_cancel_right _ _

/-- **Section 4.3 main lemma**: for every target column `C` and every `t < h`,
there exists a column `A` such that `w = (b_C - b_A - (t ⊕ σ_A)) mod h` satisfies
`1 ≤ w < h`, `w` is odd, and `w ∉ F'`. -/
theorem exists_col_for_earlier_layer (C : Col) {t : Nat} (ht : t < h) :
    ∃ A : Col,
      let w := (C.b + 2 * h - A.b - (t ^^^ A.sigma)) % h
      1 ≤ w ∧ w < h ∧ w % 2 = 1 ∧ inFPrime w = false := by
  let J := (t / 16) * 16
  have hJ16 : J % 16 = 0 := by dsimp only [J]; omega
  have hJt1 : J ≤ t := by dsimp only [J]; omega
  have hJt2 : t < J + 16 := by dsimp only [J]; omega
  have hJlt : J < h := by pomega
  by_cases hex : C.b = 0 ∧ J = h - L - 16
  · rcases hex with ⟨hbC, hJeq⟩
    have ht1 : h - L - 16 ≤ t := by omega
    have ht2 : t < h - L := by pomega
    let z := h - 1 - L - t
    by_cases hz : z % 2 = 0
    · refine ⟨.X, ?_⟩
      have hbX : Col.X.b = 0 := rfl
      have hsX : Col.X.sigma = M := rfl
      dsimp only
      rw [hbC, hbX, hsX, xor_M_of_exception ht1 ht2]
      have hw : (0 + 2 * h - 0 - (t - M)) % h = L + M + 1 + z := by
        dsimp only [z]; pomega
      rw [hw]
      refine ⟨by pomega, by pomega, by dsimp only [z]; pomega, ?_⟩
      apply not_inFPrime_of_not_bounds (by dsimp only [z]; pomega)
      unfold inFPrimeBounds inFBounds
      dsimp only [z]; pomega
    · refine ⟨.Z, ?_⟩
      have hbZ : Col.Z.b = W := rfl
      have hsZ : Col.Z.sigma = 16 := rfl
      dsimp only
      rw [hbC, hbZ, hsZ, xor_16_of_exception ht1 ht2]
      have hw : (0 + 2 * h - W - (t - 16)) % h = h - M + L + 16 + z := by
        dsimp only [z]; pomega
      rw [hw]
      refine ⟨by dsimp only [z]; pomega, by dsimp only [z]; pomega, by dsimp only [z]; pomega, ?_⟩
      apply not_inFPrime_of_not_bounds (by dsimp only [z]; pomega)
      unfold inFPrimeBounds inFBounds
      dsimp only [z]; pomega
  · let r := (C.b + h - J) % h
    have hrlt : r < h := Nat.mod_lt _ (by decide)
    have hbC16 : C.b % 16 = 0 ∨ C.b % 16 = 1 := by
      cases C <;> simp [Col.b] <;> decide
    have hr16 : r % 16 = 0 ∨ r % 16 = 1 := by
      dsimp only [r]; pomega
    have hr_ne : r ≠ L + 16 := by
      intro hrEq
      apply hex
      have hCb : C.b = 0 ∨ C.b = B ∨ C.b = W ∨ C.b = V := by
        cases C <;> simp [Col.b]
      dsimp only [r] at hrEq
      rcases hCb with hCb | hCb | hCb | hCb <;> pomega
    have hexK : ∃ k : Nat, k < 16 ∧ ¬ isBadX ((C.b + h - (J + k)) % h) := by
      by_cases h0 : isBadX r
      · by_cases h1 : isBadX ((r + h - 1) % h)
        · by_cases h14 : isBadX ((r + h - 14) % h)
          · by_cases h15 : isBadX ((r + h - 15) % h)
            · exact absurd (eq_L_add_16_of_four_bad hrlt hr16 h0 h1 h14 h15) hr_ne
            · refine ⟨15, by decide, ?_⟩
              have heq : (C.b + h - (J + 15)) % h = (r + h - 15) % h := by
                dsimp only [r]; have := C.b_le_V; pomega
              rwa [heq]
          · refine ⟨14, by decide, ?_⟩
            have heq : (C.b + h - (J + 14)) % h = (r + h - 14) % h := by
              dsimp only [r]; have := C.b_le_V; pomega
            rwa [heq]
        · refine ⟨1, by decide, ?_⟩
          have heq : (C.b + h - (J + 1)) % h = (r + h - 1) % h := by
            dsimp only [r]; have := C.b_le_V; pomega
          rwa [heq]
      · refine ⟨0, by decide, ?_⟩
        simpa [r] using h0
    rcases hexK with ⟨k, hk16, hnotbad⟩
    let u := J + k
    have hu_div : u / 16 = t / 16 := by dsimp only [u, J]; omega
    have hidx_lt : t ^^^ u < 16 := by
      have := xor_lt_of_same_div_two_pow (a := t) (b := u) (k := 4) (by simpa using hu_div.symm)
      simpa using this
    let idx : Fin 16 := ⟨t ^^^ u, hidx_lt⟩
    have htxor : t ^^^ idx.val = u := by
      show t ^^^ (t ^^^ u) = u
      exact xor_cancel_left t u
    let x := (C.b + h - u) % h
    have hxlt : x < h := Nat.mod_lt _ (by decide)
    have hCbV := C.b_le_V
    by_cases hxodd : x % 2 = 1
    · refine ⟨.P idx, ?_⟩
      have hbP : (Col.P idx).b = 0 := rfl
      have hsP : (Col.P idx).sigma = idx.val := rfl
      dsimp only
      rw [hbP, hsP, htxor]
      have hw : (C.b + 2 * h - 0 - u) % h = x := by
        dsimp only [x, u, J]; pomega
      rw [hw]
      have hfp : inFPrime x = false := by
        cases hf : inFPrime x with
        | false => rfl
        | true => exact absurd (Or.inl ⟨hxodd, hf⟩) hnotbad
      exact ⟨by omega, hxlt, hxodd, hfp⟩
    · have hxeven : x % 2 = 0 := by omega
      refine ⟨.R idx, ?_⟩
      have hbR : (Col.R idx).b = B := rfl
      have hsR : (Col.R idx).sigma = idx.val := rfl
      dsimp only
      rw [hbR, hsR, htxor]
      have hw : (C.b + 2 * h - B - u) % h = (x + h - B) % h := by
        dsimp only [x, u, J]; pomega
      rw [hw]
      have hfp : inFPrime ((x + h - B) % h) = false := by
        cases hf : inFPrime ((x + h - B) % h) with
        | false => rfl
        | true => exact absurd (Or.inr ⟨hxeven, hf⟩) hnotbad
      have hwodd : ((x + h - B) % h) % 2 = 1 := by pomega
      have hwlt : (x + h - B) % h < h := Nat.mod_lt _ (by decide)
      exact ⟨by omega, hwlt, hwodd, hfp⟩

end Octal.Residues
