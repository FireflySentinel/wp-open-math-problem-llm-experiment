import Octal.Game

/-!
# Counterexample Parameters, Columns, Sets `(E, U, S)`, and Certificate Function `g`

This module formalizes Section 1 and Section 2 of `COUNTEREXAMPLE.md`:
* Parameters `L, M, N, D, h, B, W, V, baseA, p, ePos, fPos, sStar`
* The 37 columns `Col` (`P_0..P_15, R_0..R_15, Q, X, Y, Z, T`) with indices `nu`,
  residues `b`, low labels `sigma`, and base coordinates `c`
* Residue sets `F`, `F'` and the odd offsets `vJ`
* Finite move sets `inE`, `inU`, `inS` and the resulting `FiniteOctalGame`
* The certificate function `g : Nat → Nat`, non-overlapping position classification,
  unified `HighSpec` view, and the `> 10h` spacing theorem above `10h`
-/

namespace Octal.Params

open Octal.Bitwise
open Octal.Game

/-! ## 1. Numerical parameters -/

abbrev L : Nat := 256          -- 2^8
abbrev M : Nat := 4096         -- 2^12
abbrev N : Nat := 65536        -- 2^16
abbrev D : Nat := 1048577      -- 2^20 + 1
abbrev h : Nat := 16777216     -- 2^24
abbrev B : Nat := L + 1        -- 257
abbrev W : Nat := M + 1        -- 4097
abbrev V : Nat := N + 1        -- 65537
abbrev baseA : Nat := 1000

abbrev ePos : Nat := 2 * h + B
abbrev fPos : Nat := ePos + D
abbrev sStar : Nat := 2 * h + D - 2

/-- Linear arithmetic tactic that unfolds the small numerical constants (never `p` or `1000^k`). -/
macro "pomega" : tactic =>
  `(tactic| ((try dsimp only [L, M, N, D, h, B, W, V, baseA, ePos, fPos, sStar] at *); omega))

theorem h_eq_pow : h = 2 ^ 24 := by decide
theorem L_eq_pow : L = 2 ^ 8 := by decide
theorem M_eq_pow : M = 2 ^ 12 := by decide
theorem N_eq_pow : N = 2 ^ 16 := by decide
theorem D_eq_pow : D = 2 ^ 20 + 1 := by decide

/-- Period `p = h * 1000^40`. Kept as a `def` (not `abbrev`) so tactics do not expand `1000^40`. -/
def p : Nat := h * baseA ^ 40

/-! ## 2. Symbolic bounds for powers of `1000` -/

theorem powA_pos (k : Nat) : 1 ≤ baseA ^ k :=
  Nat.pow_pos (a := baseA) (by decide)

theorem powA_succ (k : Nat) : baseA ^ (k + 1) = baseA ^ k * baseA :=
  Nat.pow_succ baseA k

theorem powA_le_of_le {k m : Nat} (hkm : k ≤ m) : baseA ^ k ≤ baseA ^ m :=
  Nat.pow_le_pow_right (by decide) hkm

theorem powA_step {k m : Nat} (hkm : k < m) : 1000 * baseA ^ k ≤ baseA ^ m := by
  have h1 : baseA ^ (k + 1) ≤ baseA ^ m := powA_le_of_le hkm
  rw [powA_succ, Nat.mul_comm] at h1
  exact h1

theorem powA_step2 {k m : Nat} (hkm : k + 1 < m) : 1000000 * baseA ^ k ≤ baseA ^ m := by
  have h1 : 1000 * baseA ^ k ≤ baseA ^ (k + 1) := powA_step (Nat.lt_succ_self k)
  have h2 : 1000 * baseA ^ (k + 1) ≤ baseA ^ m := powA_step hkm
  pomega

theorem powA_ge_1000 {k : Nat} (hk : 1 ≤ k) : 1000 ≤ baseA ^ k := by
  have := powA_le_of_le hk
  simpa using this

theorem even_powA {k : Nat} (hk : 1 ≤ k) : 2 ∣ baseA ^ k := by
  cases k with
  | zero => omega
  | succ j =>
    rw [powA_succ]
    exact ⟨baseA ^ j * 500, by pomega⟩

/-! ## 3. The 37 columns -/

inductive Col where
  | P (i : Fin 16)
  | R (i : Fin 16)
  | Q
  | X
  | Y
  | Z
  | T
  deriving DecidableEq, Repr

/-- List of all 16 elements of `Fin 16`. -/
def allFin16 : List (Fin 16) := List.finRange 16

theorem mem_allFin16 (i : Fin 16) : i ∈ allFin16 :=
  List.mem_finRange i

/-- List of all 37 columns. -/
def Col.all : List Col :=
  (allFin16.map Col.P) ++ (allFin16.map Col.R) ++ [.Q, .X, .Y, .Z, .T]

theorem Col.mem_all (C : Col) : C ∈ Col.all := by
  cases C with
  | P i => simp [Col.all, mem_allFin16]
  | R i => simp [Col.all, mem_allFin16]
  | Q => simp [Col.all]
  | X => simp [Col.all]
  | Y => simp [Col.all]
  | Z => simp [Col.all]
  | T => simp [Col.all]

/-- Column index `ν_C ∈ {1, …, 37}` in order `P_0, R_0, P_1, R_1, …, P_15, R_15, Q, X, Y, Z, T`. -/
def Col.nu : Col → Nat
  | .P i => 2 * i.val + 1
  | .R i => 2 * i.val + 2
  | .Q   => 33
  | .X   => 34
  | .Y   => 35
  | .Z   => 36
  | .T   => 37

/-- Residue modulo `h` of column `C`. -/
def Col.b : Col → Nat
  | .P _ => 0
  | .R _ => B
  | .Q   => 0
  | .X   => 0
  | .Y   => 0
  | .Z   => W
  | .T   => V

/-- Low label `σ_C` of column `C`. -/
def Col.sigma : Col → Nat
  | .P i => i.val
  | .R i => i.val
  | .Q   => L
  | .X   => M
  | .Y   => N
  | .Z   => 16
  | .T   => 1

/-- Base coordinate `c_C = h * 1000^{ν_C} + b_C`. -/
def Col.c (C : Col) : Nat := h * baseA ^ C.nu + C.b

theorem Col.nu_bounds (C : Col) : 1 ≤ C.nu ∧ C.nu ≤ 37 := by
  cases C with
  | P i => simp [Col.nu]; omega
  | R i => simp [Col.nu]; omega
  | Q | X | Y | Z | T => simp [Col.nu]

theorem Col.nu_inj {C₁ C₂ : Col} (heq : C₁.nu = C₂.nu) : C₁ = C₂ := by
  cases C₁ <;> cases C₂ <;> simp [Col.nu] at heq <;>
    first | rfl | (congr 1; apply Fin.ext; omega) | omega

theorem Col.b_le_V (C : Col) : C.b ≤ V := by
  cases C <;> simp [Col.b] <;> pomega

theorem Col.b_lt_h (C : Col) : C.b < h := by
  have := C.b_le_V; pomega

theorem Col.sigma_le_N (C : Col) : C.sigma ≤ N := by
  cases C <;> simp [Col.sigma] <;> pomega

theorem Col.sigma_lt_h (C : Col) : C.sigma < h := by
  have := C.sigma_le_N; pomega

theorem Col.c_P0_eq : (Col.P 0).c = 1000 * h := by
  decide

theorem Col.c_ge_P0 (C : Col) : 1000 * h ≤ C.c := by
  have h1 : 1000 ≤ baseA ^ C.nu := powA_ge_1000 C.nu_bounds.1
  have h2 : h * 1000 ≤ h * baseA ^ C.nu := Nat.mul_le_mul_left h h1
  unfold Col.c
  pomega

theorem Col.c_mod_h (C : Col) : C.c % h = C.b := by
  unfold Col.c
  rw [Nat.mul_add_mod, Nat.mod_eq_of_lt C.b_lt_h]

theorem Col.c_gap {C₁ C₂ : Col} (hlt : C₁.nu < C₂.nu) : 900 * C₁.c < C₂.c := by
  unfold Col.c
  have hstep : 1000 * baseA ^ C₁.nu ≤ baseA ^ C₂.nu := powA_step hlt
  have hmul : h * (1000 * baseA ^ C₁.nu) ≤ h * baseA ^ C₂.nu := Nat.mul_le_mul_left h hstep
  have hpos : 1000 ≤ baseA ^ C₁.nu := powA_ge_1000 C₁.nu_bounds.1
  have hb1 : C₁.b ≤ V := C₁.b_le_V
  have hbase : 1000 * h ≤ h * baseA ^ C₁.nu := by
    have := Nat.mul_le_mul_left h hpos
    pomega
  have hmul' : 1000 * (h * baseA ^ C₁.nu) ≤ h * baseA ^ C₂.nu := by
    have : h * (1000 * baseA ^ C₁.nu) = 1000 * (h * baseA ^ C₁.nu) := by
      rw [Nat.mul_left_comm]
    omega
  pomega

theorem Col.c_lt_of_nu_lt {C₁ C₂ : Col} (hlt : C₁.nu < C₂.nu) : C₁.c < C₂.c := by
  have := Col.c_gap hlt
  have := C₁.c_ge_P0
  pomega

theorem Col.c_le_T (C : Col) : C.c ≤ Col.T.c := by
  by_cases hT : C = .T
  · subst hT; exact Nat.le_refl _
  · have hlt : C.nu < Col.T.nu := by
      have hb := C.nu_bounds.2
      have hne : C.nu ≠ Col.T.nu := fun heq => hT (Col.nu_inj heq)
      have hTnu : Col.T.nu = 37 := rfl
      omega
    exact Nat.le_of_lt (Col.c_lt_of_nu_lt hlt)

theorem Col.c_inj {C₁ C₂ : Col} (heq : C₁.c = C₂.c) : C₁ = C₂ := by
  by_cases hlt : C₁.nu < C₂.nu
  · have := Col.c_lt_of_nu_lt hlt; omega
  · by_cases hgt : C₂.nu < C₁.nu
    · have := Col.c_lt_of_nu_lt hgt; omega
    · exact Col.nu_inj (by omega)

theorem Col.nu_lt_of_c_lt {C₁ C₂ : Col} (hlt : C₁.c < C₂.c) : C₁.nu < C₂.nu := by
  by_cases h1 : C₁.nu < C₂.nu
  · exact h1
  · by_cases heq : C₁.nu = C₂.nu
    · rw [Col.nu_inj heq] at hlt; omega
    · have := Col.c_lt_of_nu_lt (C₁ := C₂) (C₂ := C₁) (by omega); omega

theorem cT_lt_p_div_100 : 100 * Col.T.c < p := by
  unfold Col.c p
  have hstep : 1000 * baseA ^ Col.T.nu ≤ baseA ^ 40 := by
    apply powA_step
    simp [Col.nu]
  have hmul : 1000 * (h * baseA ^ Col.T.nu) ≤ h * baseA ^ 40 := by
    have := Nat.mul_le_mul_left h hstep
    rw [Nat.mul_left_comm] at this
    exact this
  have hpos : 1000 ≤ baseA ^ Col.T.nu := powA_ge_1000 Col.T.nu_bounds.1
  have hbase : 1000 * h ≤ h * baseA ^ Col.T.nu := by
    have := Nat.mul_le_mul_left h hpos
    pomega
  have hb : Col.T.b = V := rfl
  pomega

theorem p_pos : 0 < p := by
  have := cT_lt_p_div_100
  have := Col.T.c_ge_P0
  pomega

theorem p_mod_h : p % h = 0 := by
  unfold p
  exact Nat.mul_mod_right h _

theorem p_div_two_mul : 2 * (p / 2) = p := by
  unfold p
  obtain ⟨k, hk⟩ := even_powA (k := 40) (by decide)
  rw [hk]
  have : h * (2 * k) = 2 * (h * k) := by rw [Nat.mul_left_comm]
  omega

theorem p_div_two_mod_h : (p / 2) % h = 0 := by
  unfold p
  obtain ⟨k, hk⟩ := even_powA (k := 40) (by decide)
  rw [hk]
  have hmul : h * (2 * k) = 2 * (h * k) := by rw [Nat.mul_left_comm]
  rw [hmul, Nat.mul_div_right _ (by decide)]
  exact Nat.mul_mod_right h k

theorem Col.c_div_two_mul {C : Col} (hb : C.b = 0) : 2 * (C.c / 2) = C.c := by
  unfold Col.c
  rw [hb, Nat.add_zero]
  obtain ⟨k, hk⟩ := even_powA C.nu_bounds.1
  rw [hk]
  have : h * (2 * k) = 2 * (h * k) := by rw [Nat.mul_left_comm]
  omega

theorem Col.c_div_two_mod_h {C : Col} (hb : C.b = 0) : (C.c / 2) % h = 0 := by
  unfold Col.c
  rw [hb, Nat.add_zero]
  obtain ⟨k, hk⟩ := even_powA C.nu_bounds.1
  rw [hk]
  have hmul : h * (2 * k) = 2 * (h * k) := by rw [Nat.mul_left_comm]
  rw [hmul, Nat.mul_div_right _ (by decide)]
  exact Nat.mul_mod_right h k

theorem Col.c_gt_10h (C : Col) : 10 * h < C.c := by
  have := C.c_ge_P0; pomega

/-! ## 4. Residue sets `F`, `F'` and offsets `v_J` -/

/-- `(σ_A ⊕ σ_C) - b_A - b_C (mod h)` computed in `Nat` without underflow. -/
def pairRes (A C : Col) : Nat :=
  ((A.sigma ^^^ C.sigma) + h - A.b - C.b) % h

theorem pairRes_lt_h (A C : Col) : pairRes A C < h :=
  Nat.mod_lt _ (by decide)

/-- Membership in `F` modulo `h`: odd values of `(σ_A ⊕ σ_C) - b_A - b_C (mod h)`. -/
def inF (r : Nat) : Bool :=
  Col.all.any fun A => Col.all.any fun C =>
    (pairRes A C % 2 == 1) && (pairRes A C == r % h)

/-- Extra forbidden residues `-D - 2d (mod h)` for `d ∈ {0, 1, L, L+1}`. -/
def inFExtra (r : Nat) : Bool :=
  let rm := r % h
  (rm == h - D) || (rm == h - D - 2) || (rm == h - D - 2 * L) || (rm == h - D - 2 * (L + 1))

/-- Membership in `F'` modulo `h`. -/
def inFPrime (r : Nat) : Bool :=
  inF r || inFExtra r

theorem inF_iff (r : Nat) :
    inF r = true ↔ ∃ A C : Col, pairRes A C % 2 = 1 ∧ pairRes A C = r % h := by
  simp only [inF, List.any_eq_true, Bool.and_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨A, _, C, _, h1, h2⟩
    exact ⟨A, C, h1, h2⟩
  · rintro ⟨A, C, h1, h2⟩
    exact ⟨A, A.mem_all, C, C.mem_all, h1, h2⟩

theorem inFExtra_iff (r : Nat) :
    inFExtra r = true ↔
      r % h = h - D ∨ r % h = h - D - 2 ∨ r % h = h - D - 2 * L ∨ r % h = h - D - 2 * (L + 1) := by
  simp only [inFExtra, Bool.or_eq_true, beq_iff_eq]
  constructor
  · rintro (((h1 | h2) | h3) | h4)
    · exact Or.inl h1
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr (Or.inl h3))
    · exact Or.inr (Or.inr (Or.inr h4))
  · rintro (h1 | h2 | h3 | h4)
    · exact Or.inl (Or.inl (Or.inl h1))
    · exact Or.inl (Or.inl (Or.inr h2))
    · exact Or.inl (Or.inr h3)
    · exact Or.inr h4

theorem inFPrime_iff (r : Nat) :
    inFPrime r = true ↔ inF r = true ∨ inFExtra r = true := by
  simp [inFPrime]

theorem inF_mod (r : Nat) : inF (r % h) = inF r := by
  simp [inF]

theorem inFExtra_mod (r : Nat) : inFExtra (r % h) = inFExtra r := by
  simp [inFExtra]

theorem inFPrime_mod (r : Nat) : inFPrime (r % h) = inFPrime r := by
  simp [inFPrime, inF_mod, inFExtra_mod]

/-- The odd offset `v_J` defined for non-negative multiples `J < N` of `16`. -/
def vJ (J : Nat) : Nat :=
  if J = 0 ∨ J = L ∨ J = 2 * L ∨ J = M - 16 ∨ J = M + L - 16 ∨ J = M - L - 16 then
    J + 3
  else
    J + 1

theorem vJ_mod_16 {J : Nat} (hJ : J % 16 = 0) : vJ J % 16 = 1 ∨ vJ J % 16 = 3 := by
  unfold vJ
  split <;> omega

theorem vJ_div_16 {J : Nat} (hJ : J % 16 = 0) : vJ J / 16 = J / 16 := by
  unfold vJ
  split <;> omega

theorem vJ_odd {J : Nat} (hJ : J % 16 = 0) : vJ J % 2 = 1 := by
  unfold vJ
  split <;> omega

theorem vJ_pos (J : Nat) : 1 ≤ vJ J := by
  unfold vJ
  split <;> omega

theorem vJ_lt {J H : Nat} (hJ : J % 16 = 0) (hH : H % 16 = 0) (hJH : J < H) : vJ J < H := by
  unfold vJ
  split <;> omega

/-! ## 5. The finite sets `E`, `U`, `S` and the counterexample octal game -/

/-- Set `E`: positions allowing whole-heap removal (take-all, leaving 0 heaps). -/
def inE (j : Nat) : Bool :=
  (decide (j ≤ 10 * h) && j != 0 && j != ePos &&
    j != 5 * h && j != 6 * h && j != 7 * h && j != 8 * h && j != 9 * h && j != 10 * h) ||
  Col.all.any fun C => (C.b == 0) && (j == C.c || j == C.c + p)

/-- Set `U`: subtraction lengths (leaving 1 positive heap). -/
def inU (u : Nat) : Bool :=
  (decide (1 ≤ u ∧ u ≤ h - 1)) ||
  (decide (h + 1 ≤ u ∧ u ≤ 2 * h - 1 ∧ u ≠ h + D)) ||
  (decide (3 * h + 1 ≤ u ∧ u ≤ 4 * h - 1 ∧ u ≠ 4 * h - B)) ||
  (u == 5 * h + D) ||
  (allFin16.any fun i => allFin16.any fun j =>
    decide (j.val < i.val) && (u == (Col.R i).c - (Col.P j).c || u == (Col.P i).c - (Col.R j).c)) ||
  (allFin16.any fun j => u == Col.Z.c - (Col.P j).c) ||
  (u == Col.T.c - (Col.P 0).c) ||
  (allFin16.any fun i => u == (Col.R i).c - fPos || u == (Col.R i).c + p - fPos)

/-- O(1) predicate for the split shift family `s = c_C / 2 - v_J` (`0 ≤ J < H`, `16 ∣ J`). -/
def isQXYShiftFor (C : Col) (H s : Nat) : Bool :=
  if s < C.c / 2 then
    let v := C.c / 2 - s
    let J := (v / 16) * 16
    decide (v < H ∧ v = vJ J)
  else
    false

theorem isQXYShiftFor_iff {C : Col} {H s : Nat} (hH : H % 16 = 0) (hHc : H < C.c / 2) :
    isQXYShiftFor C H s = true ↔ ∃ J < H, J % 16 = 0 ∧ s = C.c / 2 - vJ J := by
  unfold isQXYShiftFor
  constructor
  · intro hs
    split at hs
    · rename_i hlt
      simp only [decide_eq_true_eq] at hs
      rcases hs with ⟨hvH, hvEq⟩
      refine ⟨((C.c / 2 - s) / 16) * 16, by omega, by omega, ?_⟩
      omega
    · simp at hs
  · rintro ⟨J, hJH, hJ16, rfl⟩
    have hvlt : vJ J < H := vJ_lt hJ16 hH hJH
    have hvpos : 1 ≤ vJ J := vJ_pos J
    have hlt : C.c / 2 - vJ J < C.c / 2 := by omega
    simp only [hlt, ↓reduceIte, decide_eq_true_eq]
    have hsub : C.c / 2 - (C.c / 2 - vJ J) = vJ J := by omega
    rw [hsub, vJ_div_16 hJ16]
    have hJeq : J / 16 * 16 = J := by omega
    rw [hJeq]
    exact ⟨hvlt, rfl⟩

/-- Set `S`: split shifts `s` (actual tokens removed = `s - 1`, leaving 2 heaps `x, y` with `x + y + s = j`). -/
def inS (s : Nat) : Bool :=
  (s == sStar) ||
  isQXYShiftFor .Q L s ||
  isQXYShiftFor .X M s ||
  isQXYShiftFor .Y N s ||
  (decide (p / 2 + 1 ≤ s ∧ s < p / 2 + h ∧ (s - p / 2) % 2 = 1) && !inFPrime (s - p / 2)) ||
  (allFin16.any fun i =>
    s == 2 * p + (Col.R i).c - (Col.P 1).c - Col.Q.c ||
    s == 3 * p + (Col.R i).c - (Col.P 1).c - Col.Q.c) ||
  (Col.all.any fun C => (C.b == 0) &&
    (s == 2 * p + C.c - (Col.P 1).c - Col.T.c ||
     s == 3 * p + C.c - (Col.P 1).c - Col.T.c)) ||
  (s == Col.Z.c - (Col.P 1).c - Col.X.c || s == p + Col.Z.c - (Col.P 1).c - Col.X.c) ||
  (s == Col.T.c - (Col.P 1).c - Col.Y.c || s == p + Col.T.c - (Col.P 1).c - Col.Y.c)

theorem inE_bound {j : Nat} (hj : inE j = true) : j < 2 * p := by
  simp only [inE, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne,
    List.any_eq_true, beq_iff_eq] at hj
  have hT := cT_lt_p_div_100
  have hT0 := Col.T.c_ge_P0
  rcases hj with hsmall | ⟨C, _, _, hc | hc⟩
  · pomega
  · have := C.c_le_T; pomega
  · have := C.c_le_T; pomega

theorem inU_bound {u : Nat} (hu : inU u = true) : u < 2 * p := by
  simp only [inU, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    List.any_eq_true, beq_iff_eq] at hu
  have hT := cT_lt_p_div_100
  have hT0 := Col.T.c_ge_P0
  rcases hu with (((((((h1 | h2) | h3) | h4) | ⟨i, _, j, _, _, h5 | h5⟩) | ⟨j, _, h6⟩) | h7) | ⟨i, _, h8 | h8⟩)
  · pomega
  · pomega
  · pomega
  · pomega
  · have := (Col.R i).c_le_T; pomega
  · have := (Col.P i).c_le_T; pomega
  · have := Col.Z.c_le_T; pomega
  · pomega
  · have := (Col.R i).c_le_T; pomega
  · have := (Col.R i).c_le_T; pomega

theorem inS_bound {s : Nat} (hs : inS s = true) : s < 4 * p := by
  simp only [inS, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    List.any_eq_true, beq_iff_eq] at hs
  have hT := cT_lt_p_div_100
  have hT0 := Col.T.c_ge_P0
  have hp2 := p_div_two_mul
  rcases hs with ((((((((h1 | h2) | h3) | h4) | h5) | ⟨i, _, h6 | h6⟩) | ⟨C, _, _, h7 | h7⟩) | (h8 | h8)) | (h9 | h9))
  · pomega
  · unfold isQXYShiftFor at h2
    split at h2
    · have := Col.Q.c_le_T; pomega
    · simp at h2
  · unfold isQXYShiftFor at h3
    split at h3
    · have := Col.X.c_le_T; pomega
    · simp at h3
  · unfold isQXYShiftFor at h4
    split at h4
    · have := Col.Y.c_le_T; pomega
    · simp at h4
  · pomega
  · have := (Col.R i).c_le_T; pomega
  · have := (Col.R i).c_le_T; pomega
  · have := C.c_le_T; pomega
  · have := C.c_le_T; pomega
  · have := Col.Z.c_le_T; pomega
  · have := Col.Z.c_le_T; pomega
  · pomega
  · pomega

theorem inU_zero : inU 0 = false := by
  cases h0 : inU 0 with
  | false => rfl
  | true =>
    simp only [inU, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
      List.any_eq_true, beq_iff_eq] at h0
    rcases h0 with (((((((h1 | h2) | h3) | h4) | ⟨i, _, j, _, hji, h5 | h5⟩) | ⟨j, _, h6⟩) | h7) | ⟨i, _, h8 | h8⟩)
    · pomega
    · pomega
    · pomega
    · pomega
    · have := Col.c_lt_of_nu_lt (C₁ := Col.P j) (C₂ := Col.R i) (by simp [Col.nu]; omega); pomega
    · have := Col.c_lt_of_nu_lt (C₁ := Col.R j) (C₂ := Col.P i) (by simp [Col.nu]; omega); pomega
    · have := Col.c_lt_of_nu_lt (C₁ := Col.P j) (C₂ := Col.Z) (by simp [Col.nu]; omega); pomega
    · have := Col.c_lt_of_nu_lt (C₁ := Col.P 0) (C₂ := Col.T) (by simp [Col.nu]); pomega
    · have := (Col.R i).c_ge_P0; pomega
    · have := (Col.R i).c_ge_P0; pomega

theorem inS_ge_sStar {s : Nat} (hs : inS s = true) : sStar ≤ s := by
  simp only [inS, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    List.any_eq_true, beq_iff_eq] at hs
  have hT := cT_lt_p_div_100
  have hT0 := Col.T.c_ge_P0
  have hp2 := p_div_two_mul
  rcases hs with ((((((((h1 | h2) | h3) | h4) | h5) | ⟨i, _, h6 | h6⟩) | ⟨C, _, _, h7 | h7⟩) | (h8 | h8)) | (h9 | h9))
  · pomega
  · unfold isQXYShiftFor at h2
    split at h2
    · simp only [decide_eq_true_eq] at h2
      have := Col.Q.c_ge_P0; pomega
    · simp at h2
  · unfold isQXYShiftFor at h3
    split at h3
    · simp only [decide_eq_true_eq] at h3
      have := Col.X.c_ge_P0; pomega
    · simp at h3
  · unfold isQXYShiftFor at h4
    split at h4
    · simp only [decide_eq_true_eq] at h4
      have := Col.Y.c_ge_P0; pomega
    · simp at h4
  · pomega
  · have hQ := Col.Q.c_le_T; have hP1 := (Col.P 1).c_le_T; pomega
  · have hQ := Col.Q.c_le_T; have hP1 := (Col.P 1).c_le_T; pomega
  · have hP1 := (Col.P 1).c_le_T; pomega
  · have hP1 := (Col.P 1).c_le_T; pomega
  · have hXZ := Col.c_gap (C₁ := .X) (C₂ := .Z) (by simp [Col.nu])
    have hP1X := Col.c_lt_of_nu_lt (C₁ := .P 1) (C₂ := .X) (by simp [Col.nu])
    have hX0 := Col.X.c_ge_P0
    pomega
  · have hXZ := Col.c_gap (C₁ := .X) (C₂ := .Z) (by simp [Col.nu])
    have hP1X := Col.c_lt_of_nu_lt (C₁ := .P 1) (C₂ := .X) (by simp [Col.nu])
    have hX0 := Col.X.c_ge_P0
    pomega
  · have hYT := Col.c_gap (C₁ := .Y) (C₂ := .T) (by simp [Col.nu])
    have hP1Y := Col.c_lt_of_nu_lt (C₁ := .P 1) (C₂ := .Y) (by simp [Col.nu])
    have hY0 := Col.Y.c_ge_P0
    pomega
  · have hYT := Col.c_gap (C₁ := .Y) (C₂ := .T) (by simp [Col.nu])
    have hP1Y := Col.c_lt_of_nu_lt (C₁ := .P 1) (C₂ := .Y) (by simp [Col.nu])
    have hY0 := Col.Y.c_ge_P0
    pomega

theorem inS_zero : inS 0 = false := by
  cases h0 : inS 0 with
  | false => rfl
  | true => have := inS_ge_sStar h0; pomega

theorem inS_one : inS 1 = false := by
  cases h1 : inS 1 with
  | false => rfl
  | true => have := inS_ge_sStar h1; pomega

/-- The counterexample finite octal game. -/
def counterexampleGame : FiniteOctalGame where
  digit := codeOfEUS inE inU inS
  digit_zero := codeOfEUS_zero inU_zero inS_one
  bound := 4 * p
  finite_support := by
    intro k hk
    have hE : inE (k - 1) = false := by
      cases he : inE (k - 1) with
      | false => rfl
      | true => have := inE_bound he; omega
    have hU : inU k = false := by
      cases hu : inU k with
      | false => rfl
      | true => have := inU_bound hu; omega
    have hS : inS (k + 1) = false := by
      cases hs : inS (k + 1) with
      | false => rfl
      | true => have := inS_bound hs; omega
    simp [codeOfEUS, mkDigit, hE, hU, hS]

/-! ## 6. Extra positions `z_{ij}`, certificate function `g`, and spacing -/

/-- Extra layer-0 high position `z_{ij} = c_{P_i} - c_{R_j} + e` (for `i > j`). -/
def zPos (i j : Fin 16) : Nat := (Col.P i).c - (Col.R j).c + ePos

theorem zPos_bounds {i j : Fin 16} (hij : j.val < i.val) :
    (Col.R ⟨i.val - 1, by omega⟩).c + 10 * h < zPos i j ∧
    zPos i j < (Col.P i).c - 10 * h := by
  unfold zPos
  have h1 : (Col.R j).c ≤ (Col.R ⟨i.val - 1, by omega⟩).c := by
    by_cases heq : j.val = i.val - 1
    · exact Nat.le_of_eq (congrArg (fun x => (Col.R x).c) (Fin.ext heq))
    · exact Nat.le_of_lt (Col.c_lt_of_nu_lt (by simp [Col.nu]; omega))
  have h2 : 900 * (Col.R ⟨i.val - 1, by omega⟩).c < (Col.P i).c :=
    Col.c_gap (by simp [Col.nu]; omega)
  have h3 : 1000 * h ≤ (Col.R j).c := (Col.R j).c_ge_P0
  have h4 : 1000 * h ≤ (Col.R ⟨i.val - 1, by omega⟩).c := (Col.R ⟨i.val - 1, by omega⟩).c_ge_P0
  pomega

theorem zPos_mod_h {i j : Fin 16} (hij : j.val < i.val) : zPos i j % h = 0 := by
  have hbP : (Col.P i).b = 0 := rfl
  have hbR : (Col.R j).b = B := rfl
  unfold zPos Col.c
  rw [hbP, hbR, Nat.add_zero]
  have hstep : 1000 * baseA ^ (Col.R j).nu ≤ baseA ^ (Col.P i).nu :=
    powA_step (by simp [Col.nu]; omega)
  have hpos := powA_pos (Col.R j).nu
  have hpow : baseA ^ (Col.R j).nu < baseA ^ (Col.P i).nu := by omega
  have hEq : h * baseA ^ (Col.P i).nu - (h * baseA ^ (Col.R j).nu + B) + ePos =
      h * (baseA ^ (Col.P i).nu - baseA ^ (Col.R j).nu + 2) := by
    have hmul : h * baseA ^ (Col.R j).nu + h ≤ h * baseA ^ (Col.P i).nu := by
      have := Nat.mul_le_mul_left h hpow
      simpa [Nat.mul_add] using this
    rw [Nat.mul_add, Nat.mul_sub_left_distrib]
    pomega
  rw [hEq]
  exact Nat.mul_mod_right h _

theorem zPos_gt_10h {i j : Fin 16} (hij : j.val < i.val) : 10 * h < zPos i j := by
  have h1 := (zPos_bounds hij).1
  have h2 := (Col.R ⟨i.val - 1, by omega⟩).c_ge_P0
  pomega

theorem zPos_lt_cT {i j : Fin 16} (hij : j.val < i.val) : zPos i j < Col.T.c := by
  have h1 := (zPos_bounds hij).2
  have h2 := (Col.P i).c_le_T
  pomega

theorem zPos_same_i_gap {i j₁ j₂ : Fin 16} (h12 : j₁.val < j₂.val) (h2i : j₂.val < i.val) :
    zPos i j₂ + 10 * h < zPos i j₁ := by
  unfold zPos
  have hgap : 900 * (Col.R j₁).c < (Col.R j₂).c := Col.c_gap (by simp [Col.nu]; omega)
  have hlt : (Col.R j₂).c < (Col.P i).c := Col.c_lt_of_nu_lt (by simp [Col.nu]; omega)
  have hbase := (Col.R j₁).c_ge_P0
  pomega

/-- Decidable check for `j = z_{ik}` for some `k < i`. -/
def isZPos (j : Nat) : Bool :=
  allFin16.any fun i => allFin16.any fun k => decide (k.val < i.val) && (j == zPos i k)

theorem isZPos_iff (j : Nat) :
    isZPos j = true ↔ ∃ i k : Fin 16, k.val < i.val ∧ j = zPos i k := by
  simp only [isZPos, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
  constructor
  · rintro ⟨i, _, k, _, hki, rfl⟩; exact ⟨i, k, hki, rfl⟩
  · rintro ⟨i, k, hki, rfl⟩; exact ⟨i, mem_allFin16 i, k, mem_allFin16 k, hki, rfl⟩

/-- Decidable check for the small layer-0 extra high positions with value `h`. -/
def isSmallExtraZero (j : Nat) : Bool :=
  j == h || j == 2 * h || j == 3 * h || j == 4 * h

/-- Decidable check for the small layer-0 extra high positions with value `h + 1`. -/
def isSmallExtraOne (j : Nat) : Bool :=
  j == 3 * h + B || j == 4 * h + B || j == 6 * h + B

/-- Find the column `C` if `j % p = C.c`. -/
def findCol (j : Nat) : Option Col :=
  Col.all.find? fun C => j % p == C.c

theorem findCol_eq_some_iff (j : Nat) (C : Col) :
    findCol j = some C ↔ j = C.c + (j / p) * p := by
  unfold findCol
  constructor
  · intro hf
    have hpred := List.find?_some hf
    simp only [beq_iff_eq] at hpred
    have hdm := Nat.div_add_mod j p
    rw [hpred, Nat.mul_comm] at hdm
    omega
  · intro heq
    have hlt : C.c < p := by have := cT_lt_p_div_100; have := C.c_le_T; pomega
    have hmod : j % p = C.c := by
      rw [heq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt]
    have hex : ∃ C', Col.all.find? (fun K => j % p == K.c) = some C' :=
      Option.isSome_iff_exists.mp (by
        rw [List.find?_isSome]
        simp only [beq_iff_eq]
        exact ⟨C, C.mem_all, hmod⟩)
    rcases hex with ⟨C', hC'⟩
    have hpred := List.find?_some hC'
    simp only [beq_iff_eq] at hpred
    have hEqC : C = C' := Col.c_inj (by omega)
    rw [hEqC]
    exact hC'

theorem findCol_eq_none_iff (j : Nat) :
    findCol j = none ↔ ∀ C : Col, ∀ n : Nat, j ≠ C.c + n * p := by
  constructor
  · intro hnone C n hEq
    have hlt : C.c < p := by have := cT_lt_p_div_100; have := C.c_le_T; pomega
    have hdiv : j / p = n := by
      rw [hEq, Nat.add_mul_div_right _ _ p_pos, Nat.div_eq_of_lt hlt, Nat.zero_add]
    have hsome := (findCol_eq_some_iff j C).mpr (by rw [hdiv]; exact hEq)
    rw [hnone] at hsome
    cases hsome
  · intro hall
    cases hf : findCol j with
    | none => rfl
    | some C =>
      have hEq := (findCol_eq_some_iff j C).mp hf
      exact absurd hEq (hall C (j / p))

/-- The certificate function `g : Nat → Nat` of Section 2. -/
def g (j : Nat) : Nat :=
  if j = ePos then 0
  else if j = fPos then B
  else if isSmallExtraZero j || isZPos j then h
  else if isSmallExtraOne j then h + 1
  else
    match findCol j with
    | some C => h * (j / p + 1) + C.sigma
    | none => j % h

/-! ### Non-overlap and exact evaluation lemmas for `g` -/

theorem col_ne_small {C : Col} {n : Nat} {j : Nat} (hj : j ≤ 10 * h) :
    C.c + n * p ≠ j := by
  have := C.c_gt_10h; pomega

theorem zPos_ne_col {i k : Fin 16} (hik : k.val < i.val) (C : Col) (n : Nat) :
    zPos i k ≠ C.c + n * p := by
  have hz1 := (zPos_bounds hik).1
  have hz2 := (zPos_bounds hik).2
  have hzT := zPos_lt_cT hik
  have hTp := cT_lt_p_div_100
  cases n with
  | zero =>
    simp only [Nat.zero_mul, Nat.add_zero]
    intro heq
    have hlt1 : (Col.R ⟨i.val - 1, by omega⟩).c < C.c := by pomega
    have hlt2 : C.c < (Col.P i).c := by pomega
    have hnu1 := Col.nu_lt_of_c_lt hlt1
    have hnu2 := Col.nu_lt_of_c_lt hlt2
    simp [Col.nu] at hnu1 hnu2
    omega
  | succ m =>
    have hC0 := C.c_ge_P0
    have : p ≤ C.c + (m + 1) * p := by
      have : p ≤ (m + 1) * p := Nat.le_mul_of_pos_left p (Nat.succ_pos m)
      omega
    pomega

theorem g_ePos : g ePos = 0 := by simp [g]

theorem g_fPos : g fPos = B := by
  simp [g]

theorem g_smallExtraZero {j : Nat} (hj : isSmallExtraZero j = true) : g j = h := by
  simp only [isSmallExtraZero, Bool.or_eq_true, beq_iff_eq] at hj
  have hne1 : j ≠ ePos := by rcases hj with ((rfl | rfl) | rfl) | rfl <;> decide
  have hne2 : j ≠ fPos := by rcases hj with ((rfl | rfl) | rfl) | rfl <;> decide
  have hsmall : isSmallExtraZero j = true := by
    simp only [isSmallExtraZero, Bool.or_eq_true, beq_iff_eq]; exact hj
  simp [g, hne1, hne2, hsmall]

theorem g_zPos {i k : Fin 16} (hik : k.val < i.val) : g (zPos i k) = h := by
  have hgt := zPos_gt_10h hik
  have hne1 : zPos i k ≠ ePos := by pomega
  have hne2 : zPos i k ≠ fPos := by pomega
  have hz : isZPos (zPos i k) = true := (isZPos_iff _).mpr ⟨i, k, hik, rfl⟩
  simp [g, hne1, hne2, hz]

theorem g_smallExtraOne {j : Nat} (hj : isSmallExtraOne j = true) : g j = h + 1 := by
  simp only [isSmallExtraOne, Bool.or_eq_true, beq_iff_eq] at hj
  have hne1 : j ≠ ePos := by rcases hj with (rfl | rfl) | rfl <;> decide
  have hne2 : j ≠ fPos := by rcases hj with (rfl | rfl) | rfl <;> decide
  have hnz : isSmallExtraZero j = false := by
    rcases hj with (rfl | rfl) | rfl <;> decide
  have hnzp : isZPos j = false := by
    cases hzp : isZPos j with
    | false => rfl
    | true =>
      rcases (isZPos_iff j).mp hzp with ⟨i, k, hik, rfl⟩
      have := zPos_gt_10h hik
      rcases hj with (hj' | hj') | hj' <;> pomega
  have hone : isSmallExtraOne j = true := by
    simp only [isSmallExtraOne, Bool.or_eq_true, beq_iff_eq]; exact hj
  simp [g, hne1, hne2, hnz, hnzp, hone]

theorem g_col (C : Col) (n : Nat) : g (C.c + n * p) = h * (n + 1) + C.sigma := by
  have hgt : 10 * h < C.c + n * p := by have := C.c_gt_10h; pomega
  have hne1 : C.c + n * p ≠ ePos := by pomega
  have hne2 : C.c + n * p ≠ fPos := by pomega
  have hnz0 : isSmallExtraZero (C.c + n * p) = false := by
    cases hz : isSmallExtraZero (C.c + n * p) with
    | false => rfl
    | true =>
      simp only [isSmallExtraZero, Bool.or_eq_true, beq_iff_eq] at hz
      rcases hz with ((hz' | hz') | hz') | hz' <;> pomega
  have hnzp : isZPos (C.c + n * p) = false := by
    cases hz : isZPos (C.c + n * p) with
    | false => rfl
    | true =>
      rcases (isZPos_iff _).mp hz with ⟨i, k, hik, heq⟩
      exact absurd heq.symm (zPos_ne_col hik C n)
  have hnz1 : isSmallExtraOne (C.c + n * p) = false := by
    cases hz : isSmallExtraOne (C.c + n * p) with
    | false => rfl
    | true =>
      simp only [isSmallExtraOne, Bool.or_eq_true, beq_iff_eq] at hz
      rcases hz with (hz' | hz') | hz' <;> pomega
  have hlt : C.c < p := by have := cT_lt_p_div_100; have := C.c_le_T; pomega
  have hdiv : (C.c + n * p) / p = n := by
    rw [Nat.add_mul_div_right _ _ p_pos, Nat.div_eq_of_lt hlt, Nat.zero_add]
  have hf : findCol (C.c + n * p) = some C :=
    (findCol_eq_some_iff (C.c + n * p) C).mpr (by rw [hdiv])
  simp [g, hne1, hne2, hnz0, hnzp, hnz1, hf, hdiv]

/-- A position `j` is normal (not `e`, not `f`, and not a high position). -/
def IsNormal (j : Nat) : Prop :=
  j ≠ ePos ∧ j ≠ fPos ∧ isSmallExtraZero j = false ∧ isZPos j = false ∧
    isSmallExtraOne j = false ∧ findCol j = none

theorem g_normal {j : Nat} (hn : IsNormal j) : g j = j % h := by
  rcases hn with ⟨h1, h2, h3, h4, h5, h6⟩
  simp [g, h1, h2, h3, h4, h5, h6]

/-- Unified characterization of high positions (`g j ≥ h`). -/
structure HighSpec (j layer rem : Nat) (C : Col) : Prop where
  eq_pos : j = layer * p + rem
  rem_ge_h : h ≤ rem
  rem_le_cT : rem ≤ Col.T.c
  rem_mod_h : rem % h = C.b
  g_eq : g j = h * (layer + 1) + C.sigma
  kind :
    rem = C.c ∨
    (layer = 0 ∧ C = .P 0 ∧ (isSmallExtraZero rem = true ∨ isZPos rem = true)) ∨
    (layer = 0 ∧ C = .R 1 ∧ isSmallExtraOne rem = true)

theorem HighSpec.layer_pos_imp_col {j layer rem : Nat} {C : Col}
    (hs : HighSpec j layer rem C) (hpos : 0 < layer) : rem = C.c := by
  rcases hs.kind with hc | ⟨h0, _, _⟩ | ⟨h0, _, _⟩
  · exact hc
  · omega
  · omega

theorem HighSpec.non_extra_col_imp_col {j layer rem : Nat} {C : Col}
    (hs : HighSpec j layer rem C) (h1 : C ≠ .P 0) (h2 : C ≠ .R 1) : rem = C.c := by
  rcases hs.kind with hc | ⟨_, hC, _⟩ | ⟨_, hC, _⟩
  · exact hc
  · exact absurd hC h1
  · exact absurd hC h2

theorem HighSpec.g_ge_h {j layer rem : Nat} {C : Col} (hs : HighSpec j layer rem C) :
    h ≤ g j := by
  rw [hs.g_eq]
  have : h ≤ h * (layer + 1) := Nat.le_mul_of_pos_right h (Nat.succ_pos layer)
  omega

theorem HighSpec.g_div_h {j layer rem : Nat} {C : Col} (hs : HighSpec j layer rem C) :
    g j / h = layer + 1 := by
  rw [hs.g_eq, Nat.mul_add_div (by decide), Nat.div_eq_of_lt C.sigma_lt_h, Nat.add_zero]

theorem HighSpec.g_mod_h {j layer rem : Nat} {C : Col} (hs : HighSpec j layer rem C) :
    g j % h = C.sigma := by
  rw [hs.g_eq, Nat.mul_add_mod, Nat.mod_eq_of_lt C.sigma_lt_h]

theorem HighSpec.j_mod_h {j layer rem : Nat} {C : Col} (hs : HighSpec j layer rem C) :
    j % h = C.b := by
  rw [hs.eq_pos, Nat.add_mod]
  have hlp : (layer * p) % h = 0 := by
    rw [Nat.mul_mod, p_mod_h, Nat.mul_zero, Nat.zero_mod]
  rw [hlp, Nat.zero_add, Nat.mod_mod, hs.rem_mod_h]

theorem HighSpec.of_col (C : Col) (n : Nat) : HighSpec (C.c + n * p) n C.c C where
  eq_pos := by omega
  rem_ge_h := by have := C.c_gt_10h; pomega
  rem_le_cT := C.c_le_T
  rem_mod_h := C.c_mod_h
  g_eq := g_col C n
  kind := Or.inl rfl

theorem HighSpec.of_smallExtraZero {j : Nat} (hj : isSmallExtraZero j = true) :
    HighSpec j 0 j (.P 0) where
  eq_pos := by omega
  rem_ge_h := by
    simp only [isSmallExtraZero, Bool.or_eq_true, beq_iff_eq] at hj
    rcases hj with ((rfl | rfl) | rfl) | rfl <;> pomega
  rem_le_cT := by
    have := Col.T.c_ge_P0
    simp only [isSmallExtraZero, Bool.or_eq_true, beq_iff_eq] at hj
    rcases hj with ((rfl | rfl) | rfl) | rfl <;> pomega
  rem_mod_h := by
    simp only [isSmallExtraZero, Bool.or_eq_true, beq_iff_eq] at hj
    rcases hj with ((rfl | rfl) | rfl) | rfl <;> decide
  g_eq := by rw [g_smallExtraZero hj]; simp [Col.sigma]
  kind := Or.inr (Or.inl ⟨rfl, rfl, Or.inl hj⟩)

theorem HighSpec.of_zPos {i k : Fin 16} (hik : k.val < i.val) :
    HighSpec (zPos i k) 0 (zPos i k) (.P 0) where
  eq_pos := by omega
  rem_ge_h := by have := zPos_gt_10h hik; pomega
  rem_le_cT := Nat.le_of_lt (zPos_lt_cT hik)
  rem_mod_h := zPos_mod_h hik
  g_eq := by rw [g_zPos hik]; simp [Col.sigma]
  kind := Or.inr (Or.inl ⟨rfl, rfl, Or.inr ((isZPos_iff _).mpr ⟨i, k, hik, rfl⟩)⟩)

theorem HighSpec.of_smallExtraOne {j : Nat} (hj : isSmallExtraOne j = true) :
    HighSpec j 0 j (.R 1) where
  eq_pos := by omega
  rem_ge_h := by
    simp only [isSmallExtraOne, Bool.or_eq_true, beq_iff_eq] at hj
    rcases hj with (rfl | rfl) | rfl <;> pomega
  rem_le_cT := by
    have := Col.T.c_ge_P0
    simp only [isSmallExtraOne, Bool.or_eq_true, beq_iff_eq] at hj
    rcases hj with (rfl | rfl) | rfl <;> pomega
  rem_mod_h := by
    simp only [isSmallExtraOne, Bool.or_eq_true, beq_iff_eq] at hj
    rcases hj with (rfl | rfl) | rfl <;> decide
  g_eq := by rw [g_smallExtraOne hj]; simp [Col.sigma]
  kind := Or.inr (Or.inr ⟨rfl, rfl, hj⟩)

/-- Every position `j` is either `e`, `f`, normal, or satisfies `HighSpec`. -/
theorem classify_pos (j : Nat) :
    j = ePos ∨ j = fPos ∨ IsNormal j ∨ (∃ layer rem C, HighSpec j layer rem C) := by
  by_cases he : j = ePos
  · exact Or.inl he
  by_cases hf : j = fPos
  · exact Or.inr (Or.inl hf)
  by_cases hz0 : isSmallExtraZero j = true
  · exact Or.inr (Or.inr (Or.inr ⟨0, j, .P 0, HighSpec.of_smallExtraZero hz0⟩))
  by_cases hzp : isZPos j = true
  · rcases (isZPos_iff j).mp hzp with ⟨i, k, hik, rfl⟩
    exact Or.inr (Or.inr (Or.inr ⟨0, zPos i k, .P 0, HighSpec.of_zPos hik⟩))
  by_cases hz1 : isSmallExtraOne j = true
  · exact Or.inr (Or.inr (Or.inr ⟨0, j, .R 1, HighSpec.of_smallExtraOne hz1⟩))
  cases hfc : findCol j with
  | none =>
    have hz0' : isSmallExtraZero j = false := Bool.eq_false_iff.mpr hz0
    have hzp' : isZPos j = false := Bool.eq_false_iff.mpr hzp
    have hz1' : isSmallExtraOne j = false := Bool.eq_false_iff.mpr hz1
    exact Or.inr (Or.inr (Or.inl ⟨he, hf, hz0', hzp', hz1', hfc⟩))
  | some C =>
    have heq := (findCol_eq_some_iff j C).mp hfc
    have hspec := HighSpec.of_col C (j / p)
    rw [← heq] at hspec
    exact Or.inr (Or.inr (Or.inr ⟨j / p, C.c, C, hspec⟩))

theorem low_iff (j : Nat) : g j < h ↔ j = ePos ∨ j = fPos ∨ IsNormal j := by
  rcases classify_pos j with rfl | rfl | hn | ⟨layer, rem, C, hs⟩
  · simp [g_ePos]
  · simp [g_fPos]
    pomega
  · have hlt : j % h < h := Nat.mod_lt j (by decide)
    simp [g_normal hn, hlt, hn]
  · have hge := hs.g_ge_h
    constructor
    · intro hlt; omega
    · rintro (rfl | rfl | hn)
      · rw [g_ePos] at hge; pomega
      · rw [g_fPos] at hge; pomega
      · rw [g_normal hn] at hge; have := Nat.mod_lt j (by decide : 0 < h); omega

theorem high_iff (j : Nat) : h ≤ g j ↔ ∃ layer rem C, HighSpec j layer rem C := by
  constructor
  · intro hge
    rcases classify_pos j with rfl | rfl | hn | hex
    · rw [g_ePos] at hge; pomega
    · rw [g_fPos] at hge; pomega
    · rw [g_normal hn] at hge; have := Nat.mod_lt j (by decide : 0 < h); omega
    · exact hex
  · rintro ⟨layer, rem, C, hs⟩
    exact hs.g_ge_h

theorem HighSpec.unique {j l₁ r₁ l₂ r₂ : Nat} {C₁ C₂ : Col}
    (h1 : HighSpec j l₁ r₁ C₁) (h2 : HighSpec j l₂ r₂ C₂) :
    l₁ = l₂ ∧ r₁ = r₂ ∧ C₁ = C₂ := by
  have hTp := cT_lt_p_div_100
  have hr1 : r₁ < p := by have := h1.rem_le_cT; omega
  have hr2 : r₂ < p := by have := h2.rem_le_cT; omega
  have heq : l₁ * p + r₁ = l₂ * p + r₂ := by rw [← h1.eq_pos, ← h2.eq_pos]
  have hl : l₁ = l₂ := by
    have hd1 : (l₁ * p + r₁) / p = l₁ := by
      rw [Nat.mul_comm, Nat.mul_add_div p_pos, Nat.div_eq_of_lt hr1, Nat.add_zero]
    have hd2 : (l₂ * p + r₂) / p = l₂ := by
      rw [Nat.mul_comm, Nat.mul_add_div p_pos, Nat.div_eq_of_lt hr2, Nat.add_zero]
    rw [← hd1, heq, hd2]
  have hr : r₁ = r₂ := by rw [hl] at heq; omega
  have hC : C₁ = C₂ := by
    have hb : C₁.b = C₂.b := by rw [← h1.rem_mod_h, hr, h2.rem_mod_h]
    have hs : C₁.sigma = C₂.sigma := by rw [← h1.g_mod_h, h2.g_mod_h]
    cases C₁ <;> cases C₂ <;> simp [Col.b, Col.sigma] at hb hs <;>
      first | rfl | (congr 1; apply Fin.ext; exact hs) | pomega
  exact ⟨hl, hr, hC⟩

theorem HighSpec.gt_10h_imp_ge_P0 {j layer rem : Nat} {C : Col}
    (hs : HighSpec j layer rem C) (hgt : 10 * h < j) :
    (Col.P 0).c ≤ j := by
  have hP0 := Col.c_P0_eq
  rcases hs.kind with rfl | ⟨rfl, rfl, h0 | hzp⟩ | ⟨rfl, rfl, h1⟩
  · have := C.c_ge_P0
    rw [hs.eq_pos]; pomega
  · simp only [isSmallExtraZero, Bool.or_eq_true, beq_iff_eq] at h0
    rw [hs.eq_pos] at hgt
    rcases h0 with ((rfl | rfl) | rfl) | rfl <;> pomega
  · rcases (isZPos_iff rem).mp hzp with ⟨i, k, hik, rfl⟩
    have hz := (zPos_bounds hik).1
    have hR := (Col.R ⟨i.val - 1, by omega⟩).c_ge_P0
    rw [hs.eq_pos]; pomega
  · simp only [isSmallExtraOne, Bool.or_eq_true, beq_iff_eq] at h1
    rw [hs.eq_pos] at hgt
    rcases h1 with (rfl | rfl) | rfl <;> pomega

/-- Any two distinct high positions above `10h` are separated by strictly more than `10h`. -/
theorem high_gap {j₁ j₂ l₁ r₁ l₂ r₂ : Nat} {C₁ C₂ : Col}
    (h1 : HighSpec j₁ l₁ r₁ C₁) (h2 : HighSpec j₂ l₂ r₂ C₂)
    (hgt : 10 * h < j₁) (hlt : j₁ < j₂) :
    j₁ + 10 * h < j₂ := by
  have hTp := cT_lt_p_div_100
  have hT0 := Col.T.c_ge_P0
  by_cases hll : l₁ < l₂
  · have hstep : (l₁ + 1) * p ≤ l₂ * p := Nat.mul_le_mul_right p hll
    have hstep' : l₁ * p + p ≤ l₂ * p := by simpa [Nat.add_mul, Nat.one_mul] using hstep
    have hr1 := h1.rem_le_cT
    have hr2 := h2.rem_ge_h
    rw [h1.eq_pos, h2.eq_pos]
    pomega
  · have hl_eq : l₁ = l₂ := by
      by_cases h21 : l₂ < l₁
      · have hstep : l₂ * p + p ≤ l₁ * p := by
          have := Nat.mul_le_mul_right p h21
          simpa [Nat.add_mul, Nat.one_mul] using this
        have hr2 := h2.rem_le_cT
        rw [h1.eq_pos, h2.eq_pos] at hlt
        pomega
      · omega
    subst hl_eq
    have hrlt : r₁ < r₂ := by rw [h1.eq_pos, h2.eq_pos] at hlt; omega
    have hr1_gt : 10 * h < r₁ := by
      cases l₁ with
      | zero => rw [h1.eq_pos] at hgt; omega
      | succ _ =>
        have := h1.layer_pos_imp_col (Nat.succ_pos _)
        rw [this]; exact C₁.c_gt_10h
    have hkind1 : r₁ = C₁.c ∨ isZPos r₁ = true := by
      rcases h1.kind with hc | ⟨_, _, hs | hz⟩ | ⟨_, _, hs⟩
      · exact Or.inl hc
      · simp only [isSmallExtraZero, Bool.or_eq_true, beq_iff_eq] at hs
        rcases hs with ((rfl | rfl) | rfl) | rfl <;> pomega
      · exact Or.inr hz
      · simp only [isSmallExtraOne, Bool.or_eq_true, beq_iff_eq] at hs
        rcases hs with (rfl | rfl) | rfl <;> pomega
    have hkind2 : r₂ = C₂.c ∨ isZPos r₂ = true := by
      rcases h2.kind with hc | ⟨_, _, hs | hz⟩ | ⟨_, _, hs⟩
      · exact Or.inl hc
      · simp only [isSmallExtraZero, Bool.or_eq_true, beq_iff_eq] at hs
        rcases hs with ((rfl | rfl) | rfl) | rfl <;> pomega
      · exact Or.inr hz
      · simp only [isSmallExtraOne, Bool.or_eq_true, beq_iff_eq] at hs
        rcases hs with (rfl | rfl) | rfl <;> pomega
    rw [h1.eq_pos, h2.eq_pos]
    suffices hrgap : r₁ + 10 * h < r₂ by omega
    rcases hkind1 with rfl | hz1 <;> rcases hkind2 with rfl | hz2
    · have hgap := Col.c_gap (Col.nu_lt_of_c_lt hrlt)
      have hbase := C₁.c_ge_P0
      pomega
    · rcases (isZPos_iff r₂).mp hz2 with ⟨i, k, hik, rfl⟩
      have hzb := zPos_bounds hik
      by_cases hle : C₁.nu ≤ (Col.R ⟨i.val - 1, by omega⟩).nu
      · have hc : C₁.c ≤ (Col.R ⟨i.val - 1, by omega⟩).c := by
          by_cases heq : C₁.nu = (Col.R ⟨i.val - 1, by omega⟩).nu
          · rw [Col.nu_inj heq]; exact Nat.le_refl _
          · exact Nat.le_of_lt (Col.c_lt_of_nu_lt (by omega))
        pomega
      · have hge : (Col.P i).nu ≤ C₁.nu := by simp [Col.nu] at hle ⊢; omega
        have hc : (Col.P i).c ≤ C₁.c := by
          by_cases heq : (Col.P i).nu = C₁.nu
          · rw [Col.nu_inj heq]; exact Nat.le_refl _
          · exact Nat.le_of_lt (Col.c_lt_of_nu_lt (by omega))
        pomega
    · rcases (isZPos_iff r₁).mp hz1 with ⟨i, k, hik, rfl⟩
      have hzb := zPos_bounds hik
      by_cases hge : (Col.P i).nu ≤ C₂.nu
      · have hc : (Col.P i).c ≤ C₂.c := by
          by_cases heq : (Col.P i).nu = C₂.nu
          · rw [Col.nu_inj heq]; exact Nat.le_refl _
          · exact Nat.le_of_lt (Col.c_lt_of_nu_lt (by omega))
        pomega
      · have hle : C₂.nu ≤ (Col.R ⟨i.val - 1, by omega⟩).nu := by simp [Col.nu] at hge ⊢; omega
        have hc : C₂.c ≤ (Col.R ⟨i.val - 1, by omega⟩).c := by
          by_cases heq : C₂.nu = (Col.R ⟨i.val - 1, by omega⟩).nu
          · rw [Col.nu_inj heq]; exact Nat.le_refl _
          · exact Nat.le_of_lt (Col.c_lt_of_nu_lt (by omega))
        pomega
    · rcases (isZPos_iff r₁).mp hz1 with ⟨i₁, k₁, hik₁, rfl⟩
      rcases (isZPos_iff r₂).mp hz2 with ⟨i₂, k₂, hik₂, rfl⟩
      have hzb1 := zPos_bounds hik₁
      have hzb2 := zPos_bounds hik₂
      by_cases hi : i₁.val = i₂.val
      · have hi' : i₁ = i₂ := Fin.ext hi
        subst hi'
        have hk : k₂.val < k₁.val := by
          by_cases hle : k₁.val ≤ k₂.val
          · by_cases heq : k₁.val = k₂.val
            · rw [Fin.ext heq] at hrlt; omega
            · have := zPos_same_i_gap (i := i₁) (j₁ := k₁) (j₂ := k₂) (by omega) hik₂; pomega
          · omega
        exact zPos_same_i_gap hk hik₁
      · by_cases hilt : i₁.val < i₂.val
        · have hPR : (Col.P i₁).c < (Col.R ⟨i₂.val - 1, by omega⟩).c :=
            Col.c_lt_of_nu_lt (by simp [Col.nu]; omega)
          pomega
        · have hPR : (Col.P i₂).c < (Col.R ⟨i₁.val - 1, by omega⟩).c :=
            Col.c_lt_of_nu_lt (by simp [Col.nu]; omega)
          pomega

/-- Any position strictly within `(0, 10h]` below a high position above `10h` is normal. -/
theorem normal_sub_of_high_gt_10h {j layer rem d : Nat} {C : Col}
    (hs : HighSpec j layer rem C) (hgt : 10 * h < j) (hd1 : 0 < d) (hd2 : d ≤ 10 * h) :
    IsNormal (j - d) := by
  have hjP0 := hs.gt_10h_imp_ge_P0 hgt
  have hP0 := Col.c_P0_eq
  have hsub_gt : 10 * h < j - d := by pomega
  rcases classify_pos (j - d) with he | hf | hn | ⟨l', r', C', hs'⟩
  · pomega
  · pomega
  · exact hn
  · have hgap := high_gap hs' hs hsub_gt (by omega)
    pomega

/-- Any position strictly between `c_T` and `p` inside any layer (i.e. `c_T < j % p`) is normal. -/
theorem normal_of_mod_p_gt_cT {j : Nat} (hgt : Col.T.c < j % p) : IsNormal j := by
  have hTp := cT_lt_p_div_100
  have hT0 := Col.T.c_ge_P0
  rcases classify_pos j with rfl | rfl | hn | ⟨l, r, C, hs⟩
  · have : ePos % p = ePos := Nat.mod_eq_of_lt (by pomega)
    pomega
  · have : fPos % p = fPos := Nat.mod_eq_of_lt (by pomega)
    pomega
  · exact hn
  · have hmod : j % p = r := by
      rw [hs.eq_pos, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by have := hs.rem_le_cT; omega)]
    have := hs.rem_le_cT
    omega

/-- In layer 0, any position strictly between `c_C / 3` and `c_C` for `C ∈ {Q, X, Y}` is normal. -/
theorem normal_between_prev_and_QXY {j : Nat} {C : Col}
    (hC : C = .Q ∨ C = .X ∨ C = .Y)
    (hlo : C.c / 3 < j) (hhi : j < C.c) : IsNormal j := by
  have hTp := cT_lt_p_div_100
  have hQ0 := Col.Q.c_ge_P0
  have hC_ge_Q : Col.Q.c ≤ C.c := by
    rcases hC with rfl | rfl | rfl
    · exact Nat.le_refl _
    · exact Nat.le_of_lt (Col.c_lt_of_nu_lt (by simp [Col.nu]))
    · exact Nat.le_of_lt (Col.c_lt_of_nu_lt (by simp [Col.nu]))
  have hgt10 : 10 * h < j := by pomega
  rcases classify_pos j with rfl | rfl | hn | ⟨l, r, C', hs⟩
  · pomega
  · pomega
  · exact hn
  · have hl0 : l = 0 := by
      by_cases hl : 0 < l
      · have : p ≤ l * p := Nat.le_mul_of_pos_left p hl
        have := C.c_le_T
        rw [hs.eq_pos] at hhi
        pomega
      · omega
    subst hl0
    have hrj : r = j := by rw [hs.eq_pos]; omega
    subst hrj
    rcases hs.kind with rfl | ⟨_, _, hs0 | hzp⟩ | ⟨_, _, hs1⟩
    · have hlt : C'.nu < C.nu := Col.nu_lt_of_c_lt hhi
      have hgap := Col.c_gap hlt
      pomega
    · simp only [isSmallExtraZero, Bool.or_eq_true, beq_iff_eq] at hs0
      rcases hs0 with ((rfl | rfl) | rfl) | rfl <;> pomega
    · rcases (isZPos_iff r).mp hzp with ⟨i, k, hik, rfl⟩
      have h1 := (zPos_bounds hik).2
      have hgap : 900 * (Col.P i).c < C.c := Col.c_gap (by
        rcases hC with rfl | rfl | rfl <;> simp [Col.nu] <;> omega)
      pomega
    · simp only [isSmallExtraOne, Bool.or_eq_true, beq_iff_eq] at hs1
      rcases hs1 with (rfl | rfl) | rfl <;> pomega

end Octal.Params
