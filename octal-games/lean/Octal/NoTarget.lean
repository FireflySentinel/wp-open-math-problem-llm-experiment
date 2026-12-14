import Octal.Residues

/-!
# Section 3: The Target Value Is Never an Option

This module formalizes Section 3 of `COUNTEREXAMPLE.md`:
* Section 3.1: Take-all (`no_takeAll_target`) and subtraction (`no_sub_target`)
* Section 3.3: Splits targeting a low-value position (`no_split_low_target`)
* Section 3.4: Splits with two high inputs targeting a high position (`no_split_high_high_target`)
* Section 3.5: Splits with one high and one low input targeting a high position (`no_split_high_low_target`)
* Combined split theorem (`no_split_target`)
-/

namespace Octal.NoTarget

open Octal.Bitwise
open Octal.Params
open Octal.Residues

/-! ## Section 3.1: Take-all and subtraction -/

/-- Every position in `E` has `g j ≠ 0`. -/
theorem no_takeAll_target (j : Nat) (hE : inE j = true) : g j ≠ 0 := by
  simp only [inE, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne,
    List.any_eq_true, beq_iff_eq] at hE
  rcases hE with ⟨⟨⟨⟨⟨⟨⟨⟨hle, h0⟩, he⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩ | ⟨C, _, _, rfl | rfl⟩
  · rcases classify_pos j with rfl | rfl | hn | ⟨l, r, C, hs⟩
    · exact absurd rfl he
    · rw [g_fPos]; decide
    · rw [g_normal hn]
      intro hmod
      have hdm := Nat.div_add_mod j h
      rw [hmod, Nat.add_zero] at hdm
      have hq : j / h ≤ 10 := by pomega
      have hcases : j = 0 ∨ j = h ∨ j = 2 * h ∨ j = 3 * h ∨ j = 4 * h ∨
          j = 5 * h ∨ j = 6 * h ∨ j = 7 * h ∨ j = 8 * h ∨ j = 9 * h ∨ j = 10 * h := by pomega
      rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact h0 rfl
      · have := hn.2.2.1; simp [isSmallExtraZero] at this
      · have := hn.2.2.1; simp [isSmallExtraZero] at this
      · have := hn.2.2.1; simp [isSmallExtraZero] at this
      · have := hn.2.2.1; simp [isSmallExtraZero] at this
      · exact h5 rfl
      · exact h6 rfl
      · exact h7 rfl
      · exact h8 rfl
      · exact h9 rfl
      · exact h10 rfl
    · have := hs.g_ge_h; pomega
  · have hcol := g_col C 0
    simp only [Nat.zero_mul, Nat.add_zero] at hcol
    rw [hcol]; pomega
  · have hcol := g_col C 1
    simp only [Nat.one_mul] at hcol
    rw [hcol]; pomega

/-- Structural decomposition of `u ∈ U`. -/
inductive UCase (u : Nat) : Prop where
  | short1 (h1 : 1 ≤ u) (h2 : u ≤ h - 1)
  | short2 (h1 : h + 1 ≤ u) (h2 : u ≤ 2 * h - 1) (hne : u ≠ h + D)
  | short3 (h1 : 3 * h + 1 ≤ u) (h2 : u ≤ 4 * h - 1) (hne : u ≠ 4 * h - B)
  | short5 (heq : u = 5 * h + D)
  | diffRP (i j : Fin 16) (hji : j.val < i.val) (heq : u = (Col.R i).c - (Col.P j).c)
  | diffPR (i j : Fin 16) (hji : j.val < i.val) (heq : u = (Col.P i).c - (Col.R j).c)
  | diffZP (j : Fin 16) (heq : u = Col.Z.c - (Col.P j).c)
  | diffTP0 (heq : u = Col.T.c - (Col.P 0).c)
  | diffRf (i : Fin 16) (heq : u = (Col.R i).c - fPos)
  | diffRpf (i : Fin 16) (heq : u = (Col.R i).c + p - fPos)

theorem inU_cases {u : Nat} (hu : inU u = true) : UCase u := by
  simp only [inU, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    List.any_eq_true, beq_iff_eq] at hu
  rcases hu with (((((((h1 | h2) | h3) | h4) | ⟨i, _, j, _, hji, h5 | h5⟩) | ⟨j, _, h6⟩) | h7) | ⟨i, _, h8 | h8⟩)
  · exact UCase.short1 h1.1 h1.2
  · exact UCase.short2 h2.1 h2.2.1 h2.2.2
  · exact UCase.short3 h3.1 h3.2.1 h3.2.2
  · exact UCase.short5 h4
  · exact UCase.diffRP i j hji h5
  · exact UCase.diffPR i j hji h5
  · exact UCase.diffZP j h6
  · exact UCase.diffTP0 h7
  · exact UCase.diffRf i h8
  · exact UCase.diffRpf i h8

private theorem col_sub_col_mod_h {C₁ C₂ : Col} (hlt : C₁.nu < C₂.nu) :
    (C₂.c - C₁.c) % h = (C₂.b + h - C₁.b) % h := by
  have hle : C₁.c ≤ C₂.c := Nat.le_of_lt (Col.c_lt_of_nu_lt hlt)
  rw [mod_h_sub_of_le hle, Col.c_mod_h, Col.c_mod_h]

private theorem R_sub_f_mod_h (i : Fin 16) : ((Col.R i).c - fPos) % h = h - D := by
  have hle : fPos ≤ (Col.R i).c := by have := (Col.R i).c_ge_P0; pomega
  rw [mod_h_sub_of_le hle, Col.c_mod_h]
  have hf : fPos % h = B + D := by decide
  rw [hf]; simp only [Col.b]; decide

private theorem Rp_sub_f_mod_h (i : Fin 16) : ((Col.R i).c + p - fPos) % h = h - D := by
  have hle : fPos ≤ (Col.R i).c + p := by have := (Col.R i).c_ge_P0; pomega
  rw [mod_h_sub_of_le hle]
  have hm : ((Col.R i).c + p) % h = B := by rw [Nat.add_mod, Col.c_mod_h, p_mod_h]; simp only [Col.b]; decide
  have hf : fPos % h = B + D := by decide
  rw [hm, hf]; decide

theorem inU_mod_h_ne_zero {u : Nat} (hu : inU u = true) : u % h ≠ 0 := by
  cases inU_cases hu with
  | short1 h1 h2 => pomega
  | short2 h1 h2 _ => pomega
  | short3 h1 h2 _ => pomega
  | short5 heq => rw [heq]; decide
  | diffRP i j hji heq =>
    rw [heq, col_sub_col_mod_h (by simp [Col.nu]; omega)]; simp only [Col.b]; decide
  | diffPR i j hji heq =>
    rw [heq, col_sub_col_mod_h (by simp [Col.nu]; omega)]; simp only [Col.b]; decide
  | diffZP j heq =>
    rw [heq, col_sub_col_mod_h (by simp [Col.nu]; omega)]; simp only [Col.b]; decide
  | diffTP0 heq =>
    rw [heq, col_sub_col_mod_h (by simp [Col.nu])]; simp only [Col.b]; decide
  | diffRf i heq =>
    rw [heq, R_sub_f_mod_h i]; decide
  | diffRpf i heq =>
    rw [heq, Rp_sub_f_mod_h i]; decide

theorem inU_mod_negB {u : Nat} (hu : inU u = true) (hm : u % h = h - B) :
    u = h - B ∨ u = 2 * h - B ∨ ∃ i j : Fin 16, j.val < i.val ∧ u = (Col.P i).c - (Col.R j).c := by
  cases inU_cases hu with
  | short1 h1 h2 => left; pomega
  | short2 h1 h2 _ => right; left; pomega
  | short3 h1 h2 hne => exfalso; pomega
  | short5 heq => rw [heq] at hm; exact absurd hm (by decide)
  | diffRP i j hji heq =>
    rw [heq, col_sub_col_mod_h (by simp [Col.nu]; omega)] at hm
    simp only [Col.b] at hm; exact absurd hm (by decide)
  | diffPR i j hji heq =>
    exact Or.inr (Or.inr ⟨i, j, hji, heq⟩)
  | diffZP j heq =>
    rw [heq, col_sub_col_mod_h (by simp [Col.nu]; omega)] at hm
    simp only [Col.b] at hm; exact absurd hm (by decide)
  | diffTP0 heq =>
    rw [heq, col_sub_col_mod_h (by simp [Col.nu])] at hm
    simp only [Col.b] at hm; exact absurd hm (by decide)
  | diffRf i heq =>
    rw [heq, R_sub_f_mod_h i] at hm; exact absurd hm (by decide)
  | diffRpf i heq =>
    rw [heq, Rp_sub_f_mod_h i] at hm; exact absurd hm (by decide)

theorem inU_mod_negD {u : Nat} (hu : inU u = true) (hm : u % h = h - D) :
    u = h - D ∨ u = 2 * h - D ∨ u = 4 * h - D ∨
    ∃ i : Fin 16, u = (Col.R i).c - fPos ∨ u = (Col.R i).c + p - fPos := by
  cases inU_cases hu with
  | short1 h1 h2 => left; pomega
  | short2 h1 h2 _ => right; left; pomega
  | short3 h1 h2 _ => right; right; left; pomega
  | short5 heq => rw [heq] at hm; exact absurd hm (by decide)
  | diffRP i j hji heq =>
    rw [heq, col_sub_col_mod_h (by simp [Col.nu]; omega)] at hm
    simp only [Col.b] at hm; exact absurd hm (by decide)
  | diffPR i j hji heq =>
    rw [heq, col_sub_col_mod_h (by simp [Col.nu]; omega)] at hm
    simp only [Col.b] at hm; exact absurd hm (by decide)
  | diffZP j heq =>
    rw [heq, col_sub_col_mod_h (by simp [Col.nu]; omega)] at hm
    simp only [Col.b] at hm; exact absurd hm (by decide)
  | diffTP0 heq =>
    rw [heq, col_sub_col_mod_h (by simp [Col.nu])] at hm
    simp only [Col.b] at hm; exact absurd hm (by decide)
  | diffRf i heq => exact Or.inr (Or.inr (Or.inr ⟨i, Or.inl heq⟩))
  | diffRpf i heq => exact Or.inr (Or.inr (Or.inr ⟨i, Or.inr heq⟩))

/-- Positive differences between distinct column coordinates uniquely determine both columns. -/
theorem col_diff_unique {C₁ C₂ C₃ C₄ : Col}
    (h12 : C₁.nu < C₂.nu) (h34 : C₃.nu < C₄.nu)
    (heq : C₂.c - C₁.c = C₄.c - C₃.c) :
    C₂ = C₄ ∧ C₁ = C₃ := by
  have hg12 := Col.c_gap h12
  have hg34 := Col.c_gap h34
  have hC24 : C₂ = C₄ := by
    by_cases hlt : C₂.nu < C₄.nu
    · have := Col.c_gap hlt; omega
    · by_cases hgt : C₄.nu < C₂.nu
      · have := Col.c_gap hgt; omega
      · exact Col.nu_inj (by omega)
  subst hC24
  have hC13 : C₁ = C₃ := Col.c_inj (by omega)
  exact ⟨rfl, hC13⟩

/-- Helper: if `x` is a high position with `rem = C.c` and `d ≤ 6h + B`, then `C.c - d` cannot
equal any column difference `C₂.c - C₁.c`. -/
private theorem col_sub_small_ne_col_diff {C C₁ C₂ : Col} {r : Nat}
    (h12 : C₁.nu < C₂.nu) (hr : r ≤ 6 * h + B) :
    C.c - r ≠ C₂.c - C₁.c := by
  intro heq
  have hg12 := Col.c_gap h12
  have hC1 := C₁.c_ge_P0
  have hC0 := C.c_ge_P0
  have hEqC : C = C₂ := by
    by_cases hlt : C.nu < C₂.nu
    · have := Col.c_gap hlt; pomega
    · by_cases hgt : C₂.nu < C.nu
      · have := Col.c_gap hgt; pomega
      · exact Col.nu_inj (by omega)
  subst hEqC
  pomega

/-- Section 3.1: no subtraction move `j - u` (`u ∈ U`) can yield `g j`. -/
theorem no_sub_target (j u : Nat) (hU : inU u = true) (huj : u ≤ j) : g (j - u) ≠ g j := by
  intro heq
  generalize hx_def : j - u = x at heq
  have hxu : x + u = j := by omega
  have hu_pos : 0 < u := by
    by_cases hu0 : u = 0
    · subst hu0; rw [inU_zero] at hU; cases hU
    · omega
  have hxj : x < j := by omega
  -- Case split on `x` and `j`:
  rcases classify_pos j with rfl | rfl | hnj | ⟨lj, rj, Cj, hsj⟩
  · -- `j = ePos`, `g j = 0`.
    rw [g_ePos] at heq
    have hx_lt_e : x < ePos := hxj
    rcases classify_pos x with rfl | rfl | hnx | ⟨lx, rx, Cx, hsx⟩
    · omega
    · rw [g_fPos] at heq; pomega
    · rw [g_normal hnx] at heq
      have hcases : x = 0 ∨ x = h ∨ x = 2 * h := by pomega
      rcases hcases with rfl | rfl | rfl
      · have hue : u = ePos := by omega
        rw [hue] at hU
        cases inU_cases hU with
        | short1 _ h2 => pomega
        | short2 _ h2 _ => pomega
        | short3 h1 _ _ => pomega
        | short5 he => pomega
        | diffRP i k hik he =>
          have h1 := Col.c_gap (C₁ := Col.P k) (C₂ := Col.R i) (by simp [Col.nu]; omega)
          have h2 := (Col.P k).c_ge_P0; pomega
        | diffPR i k hik he =>
          have h1 := Col.c_gap (C₁ := Col.R k) (C₂ := Col.P i) (by simp [Col.nu]; omega)
          have h2 := (Col.R k).c_ge_P0; pomega
        | diffZP k he =>
          have h1 := Col.c_gap (C₁ := Col.P k) (C₂ := Col.Z) (by simp [Col.nu]; omega)
          have h2 := (Col.P k).c_ge_P0; pomega
        | diffTP0 he =>
          have h1 := Col.c_gap (C₁ := Col.P 0) (C₂ := Col.T) (by simp [Col.nu])
          have h2 := (Col.P 0).c_ge_P0; pomega
        | diffRf i he => have := (Col.R i).c_ge_P0; pomega
        | diffRpf i he => have := (Col.R i).c_ge_P0; pomega
      · have := hnx.2.2.1; simp [isSmallExtraZero] at this
      · have := hnx.2.2.1; simp [isSmallExtraZero] at this
    · have := hsx.g_ge_h; pomega
  · -- `j = fPos`, `g j = B`.
    rw [g_fPos] at heq
    have hx_lt_f : x < fPos := hxj
    rcases classify_pos x with rfl | rfl | hnx | ⟨lx, rx, Cx, hsx⟩
    · rw [g_ePos] at heq; pomega
    · omega
    · rw [g_normal hnx] at heq
      have hcases : x = B ∨ x = h + B ∨ x = 2 * h + B := by pomega
      rcases hcases with rfl | rfl | rfl
      · have huf : u = 2 * h + D := by pomega
        rw [huf] at hU
        cases inU_cases hU with
        | short1 _ h2 => pomega
        | short2 _ h2 _ => pomega
        | short3 h1 _ _ => pomega
        | short5 he => pomega
        | diffRP i k hik he =>
          have h1 := Col.c_gap (C₁ := Col.P k) (C₂ := Col.R i) (by simp [Col.nu]; omega)
          have h2 := (Col.P k).c_ge_P0; pomega
        | diffPR i k hik he =>
          have h1 := Col.c_gap (C₁ := Col.R k) (C₂ := Col.P i) (by simp [Col.nu]; omega)
          have h2 := (Col.R k).c_ge_P0; pomega
        | diffZP k he =>
          have h1 := Col.c_gap (C₁ := Col.P k) (C₂ := Col.Z) (by simp [Col.nu]; omega)
          have h2 := (Col.P k).c_ge_P0; pomega
        | diffTP0 he =>
          have h1 := Col.c_gap (C₁ := Col.P 0) (C₂ := Col.T) (by simp [Col.nu])
          have h2 := (Col.P 0).c_ge_P0; pomega
        | diffRf i he => have := (Col.R i).c_ge_P0; pomega
        | diffRpf i he => have := (Col.R i).c_ge_P0; pomega
      · have huf : u = h + D := by pomega
        rw [huf] at hU
        cases inU_cases hU with
        | short1 _ h2 => pomega
        | short2 _ _ hne => exact hne rfl
        | short3 h1 _ _ => pomega
        | short5 he => pomega
        | diffRP i k hik he =>
          have h1 := Col.c_gap (C₁ := Col.P k) (C₂ := Col.R i) (by simp [Col.nu]; omega)
          have h2 := (Col.P k).c_ge_P0; pomega
        | diffPR i k hik he =>
          have h1 := Col.c_gap (C₁ := Col.R k) (C₂ := Col.P i) (by simp [Col.nu]; omega)
          have h2 := (Col.R k).c_ge_P0; pomega
        | diffZP k he =>
          have h1 := Col.c_gap (C₁ := Col.P k) (C₂ := Col.Z) (by simp [Col.nu]; omega)
          have h2 := (Col.P k).c_ge_P0; pomega
        | diffTP0 he =>
          have h1 := Col.c_gap (C₁ := Col.P 0) (C₂ := Col.T) (by simp [Col.nu])
          have h2 := (Col.P 0).c_ge_P0; pomega
        | diffRf i he => have := (Col.R i).c_ge_P0; pomega
        | diffRpf i he => have := (Col.R i).c_ge_P0; pomega
      · exact hnx.1 rfl
    · have := hsx.g_ge_h; pomega
  · -- `j` is normal, `g j = j % h < h`.
    rw [g_normal hnj] at heq
    rcases classify_pos x with rfl | rfl | hnx | ⟨lx, rx, Cx, hsx⟩
    · -- `x = ePos`, `g x = 0`, so `j % h = 0` and `u % h = h - B`.
      rw [g_ePos] at heq
      have hum : u % h = h - B := by
        have hm := mod_h_of_add_eq (x := u) (y := ePos) (z := j) (by omega)
        rw [← heq] at hm
        have he : ePos % h = B := by decide
        rw [he] at hm; pomega
      rcases inU_mod_negB hU hum with huEq | huEq | ⟨i, k, hik, huEq⟩
      · have hj3 : j = 3 * h := by rw [huEq] at hxu; pomega
        rw [hj3] at hnj; have := hnj.2.2.1; simp [isSmallExtraZero] at this
      · have hj4 : j = 4 * h := by rw [huEq] at hxu; pomega
        rw [hj4] at hnj; have := hnj.2.2.1; simp [isSmallExtraZero] at this
      · have hjz : j = zPos i k := by unfold zPos; rw [huEq] at hxu; omega
        rw [hjz] at hnj
        have hz : isZPos (zPos i k) = true := (isZPos_iff _).mpr ⟨i, k, hik, rfl⟩
        rw [hnj.2.2.2.1] at hz; cases hz
    · -- `x = fPos`, `g x = B`, so `j % h = B` and `u % h = h - D`.
      rw [g_fPos] at heq
      have hum : u % h = h - D := by
        have hm := mod_h_of_add_eq (x := u) (y := fPos) (z := j) (by omega)
        rw [← heq] at hm
        have hf : fPos % h = B + D := by decide
        rw [hf] at hm; pomega
      rcases inU_mod_negD hU hum with huEq | huEq | huEq | ⟨i, huEq | huEq⟩
      · have hj3 : j = 3 * h + B := by rw [huEq] at hxu; pomega
        rw [hj3] at hnj; have := hnj.2.2.2.2.1; simp [isSmallExtraOne] at this
      · have hj4 : j = 4 * h + B := by rw [huEq] at hxu; pomega
        rw [hj4] at hnj; have := hnj.2.2.2.2.1; simp [isSmallExtraOne] at this
      · have hj6 : j = 6 * h + B := by rw [huEq] at hxu; pomega
        rw [hj6] at hnj; have := hnj.2.2.2.2.1; simp [isSmallExtraOne] at this
      · have hle : fPos ≤ (Col.R i).c := by have := (Col.R i).c_ge_P0; pomega
        have hjR : j = (Col.R i).c + 0 * p := by rw [huEq] at hxu; omega
        have hnone := (findCol_eq_none_iff j).mp hnj.2.2.2.2.2
        exact hnone (.R i) 0 hjR
      · have hle : fPos ≤ (Col.R i).c + p := by have := (Col.R i).c_ge_P0; pomega
        have hjR : j = (Col.R i).c + 1 * p := by rw [huEq] at hxu; omega
        have hnone := (findCol_eq_none_iff j).mp hnj.2.2.2.2.2
        exact hnone (.R i) 1 hjR
    · -- Both `x` and `j` are normal: `x % h = j % h` contradicts `inU_mod_h_ne_zero`.
      rw [g_normal hnx] at heq
      have hum : u % h = 0 := by
        have hm := mod_h_of_add_eq (x := u) (y := x) (z := j) (by omega)
        rw [← heq] at hm
        have hxlt : x % h < h := Nat.mod_lt _ (by decide)
        pomega
      exact inU_mod_h_ne_zero hU hum
    · -- `x` is high, `j` is normal: impossible since `g x ≥ h > g j`.
      have h1 := hsx.g_ge_h
      have h2 : j % h < h := Nat.mod_lt _ (by decide)
      omega
  · -- `j` is high (`HighSpec j lj rj Cj`), so `x` must also be high with same layer and `sigma`.
    have hgx_ge : h ≤ g x := by rw [heq]; exact hsj.g_ge_h
    rcases (high_iff x).mp hgx_ge with ⟨lx, rx, Cx, hsx⟩
    have hl : lx = lj := by
      have h1 := hsx.g_div_h
      have h2 := hsj.g_div_h
      rw [heq] at h1; omega
    subst hl
    have hsig : Cx.sigma = Cj.sigma := by
      have h1 := hsx.g_mod_h
      have h2 := hsj.g_mod_h
      rw [heq] at h1; exact h1.symm.trans h2
    have hru : rx + u = rj := by rw [hsx.eq_pos, hsj.eq_pos] at hxu; omega
    have hrx_lt : rx < rj := by omega
    have hb_ne : Cx.b ≠ Cj.b := by
      intro hbEq
      have hum : u % h = 0 := by
        have hm := mod_h_of_add_eq (x := u) (y := rx) (z := rj) (by omega)
        rw [hsx.rem_mod_h, hsj.rem_mod_h, hbEq] at hm
        have := Cj.b_lt_h; pomega
      exact inU_mod_h_ne_zero hU hum
    have hu_mod : u % h = (Cj.b + h - Cx.b) % h := by
      have hm := mod_h_of_add_eq (x := u) (y := rx) (z := rj) (by omega)
      rw [hsx.rem_mod_h, hsj.rem_mod_h] at hm
      exact hm
    -- Rule out `diffRf`, `diffRpf` by residue mod `h`, and short `u` by spacing:
    have hnot_short : ¬ u ≤ 6 * h := by
      intro hule
      by_cases hx10 : 10 * h < x
      · have hgap := high_gap hsx hsj hx10 hxj
        pomega
      · -- `x ≤ 10 * h`, so `lx = 0` and `rx = x` is a small extra position!
        have hlx0 : lx = 0 := by
          by_cases hpos : 0 < lx
          · have : p ≤ lx * p := Nat.le_mul_of_pos_left p hpos
            have hT := cT_lt_p_div_100; have hT0 := Col.T.c_ge_P0
            rw [hsx.eq_pos] at hx10; pomega
          · omega
        subst hlx0
        have hrxe : rx = x := by rw [hsx.eq_pos]; omega
        -- Check `rj`: if `10 * h < j`, then `j ≥ 1000 * h`, so `u = j - x ≥ 990 * h > 6 * h`!
        by_cases hj10 : 10 * h < j
        · have hjP0 := hsj.gt_10h_imp_ge_P0 hj10
          have hP0 := Col.c_P0_eq
          pomega
        · -- Both `x` and `j` are `≤ 10 * h`, so both are small extra positions; same `sigma` forces same `b`!
          have hxb : Cx = .P 0 ∨ Cx = .R 1 := by
            rcases hsx.kind with rfl | ⟨_, hC, _⟩ | ⟨_, hC, _⟩
            · have := Cx.c_gt_10h; rw [hsx.eq_pos] at hx10; pomega
            · exact Or.inl hC
            · exact Or.inr hC
          have hjb : Cj = .P 0 ∨ Cj = .R 1 := by
            rcases hsj.kind with rfl | ⟨_, hC, _⟩ | ⟨_, hC, _⟩
            · have := Cj.c_gt_10h; rw [hsj.eq_pos] at hj10; pomega
            · exact Or.inl hC
            · exact Or.inr hC
          rcases hxb with rfl | rfl <;> rcases hjb with rfl | rfl <;>
            simp [Col.sigma, Col.b] at hsig hb_ne
    -- Now `u` must be one of the column-difference steps in `U`:
    have hUcol : ∃ C₁ C₂ : Col, C₁.nu < C₂.nu ∧ C₁.sigma ≠ C₂.sigma ∧ u = C₂.c - C₁.c := by
      cases inU_cases hU with
      | short1 _ h2 => exfalso; apply hnot_short; pomega
      | short2 _ h2 _ => exfalso; apply hnot_short; pomega
      | short3 _ h2 _ => exfalso; apply hnot_short; pomega
      | short5 heq => exfalso; apply hnot_short; pomega
      | diffRP i k hik heq =>
        exact ⟨.P k, .R i, by simp [Col.nu]; omega, by simp [Col.sigma]; omega, heq⟩
      | diffPR i k hik heq =>
        exact ⟨.R k, .P i, by simp [Col.nu]; omega, by simp [Col.sigma]; omega, heq⟩
      | diffZP k heq =>
        exact ⟨.P k, .Z, by simp [Col.nu]; omega, by simp [Col.sigma]; omega, heq⟩
      | diffTP0 heq =>
        exact ⟨.P 0, .T, by simp [Col.nu], by simp [Col.sigma], heq⟩
      | diffRf i heq =>
        rw [heq, R_sub_f_mod_h i] at hu_mod
        have hCb1 : Cx.b = 0 ∨ Cx.b = B ∨ Cx.b = W ∨ Cx.b = V := by cases Cx <;> simp [Col.b]
        have hCb2 : Cj.b = 0 ∨ Cj.b = B ∨ Cj.b = W ∨ Cj.b = V := by cases Cj <;> simp [Col.b]
        rcases hCb1 with h1 | h1 | h1 | h1 <;> rcases hCb2 with h2 | h2 | h2 | h2 <;>
          (rw [h1, h2] at hu_mod; exact absurd hu_mod (by decide))
      | diffRpf i heq =>
        rw [heq, Rp_sub_f_mod_h i] at hu_mod
        have hCb1 : Cx.b = 0 ∨ Cx.b = B ∨ Cx.b = W ∨ Cx.b = V := by cases Cx <;> simp [Col.b]
        have hCb2 : Cj.b = 0 ∨ Cj.b = B ∨ Cj.b = W ∨ Cj.b = V := by cases Cj <;> simp [Col.b]
        rcases hCb1 with h1 | h1 | h1 | h1 <;> rcases hCb2 with h2 | h2 | h2 | h2 <;>
          (rw [h1, h2] at hu_mod; exact absurd hu_mod (by decide))
    rcases hUcol with ⟨C₁, C₂, h12, hsig12, hu_eq⟩
    have hdiff_eq : rj - rx = C₂.c - C₁.c := by omega
    -- Inspect whether `rx` and `rj` are true columns or layer-0 extra high positions:
    rcases hsx.kind with rfl | ⟨_, rfl, hsmx | hzx⟩ | ⟨_, rfl, hsmx⟩
    · -- `rx = Cx.c` is a true column.
      rcases hsj.kind with rfl | ⟨_, rfl, hsmj | hzj⟩ | ⟨_, rfl, hsmj⟩
      · -- Both are true columns!
        have hnu : Cx.nu < Cj.nu := Col.nu_lt_of_c_lt hrx_lt
        have ⟨h2, h1⟩ := col_diff_unique hnu h12 hdiff_eq
        subst h2; subst h1
        exact hsig12 hsig
      · -- `rj` is small extra zero (`≤ 4h`), impossible since `Cx.c ≥ 1000 h`.
        have := Cx.c_ge_P0
        simp only [isSmallExtraZero, Bool.or_eq_true, beq_iff_eq] at hsmj
        rcases hsmj with ((rfl | rfl) | rfl) | rfl <;> pomega
      · -- `rj = zPos a b` (`Cj = P 0`, `σ = 0`). Since `Cx.sigma = 0` and `Cx.b ≠ 0`, `Cx = R 0`!
        have hCxR0 : Cx = .R 0 := by
          cases Cx <;> simp [Col.sigma, Col.b] at hsig hb_ne
          exact congrArg Col.R hsig
        subst hCxR0
        rcases (isZPos_iff rj).mp hzj with ⟨a, b, hba, rfl⟩
        -- Now `zPos a b - (Col.R 0).c = C₂.c - C₁.c`.
        have hC2_eq : C₂ = .P a := by
          have hzb := zPos_bounds hba
          have hR0 := (Col.R 0).c_ge_P0
          have hg12 := Col.c_gap h12
          have hRb_le : (Col.R b).c ≤ (Col.R ⟨a.val - 1, by omega⟩).c := by
            by_cases hba1 : b.val = a.val - 1
            · exact Nat.le_of_eq (congrArg (fun k => (Col.R k).c) (Fin.ext hba1))
            · exact Nat.le_of_lt (Col.c_lt_of_nu_lt (by simp [Col.nu]; omega))
          have hR0_lt : (Col.R 0).c ≤ (Col.R ⟨a.val - 1, by omega⟩).c := by
            by_cases ha1 : a.val - 1 = 0
            · exact Nat.le_of_eq (congrArg (fun k => (Col.R k).c) (Fin.ext (show (0 : Fin 16).val = a.val - 1 by simp; omega)))
            · exact Nat.le_of_lt (Col.c_lt_of_nu_lt (by simp [Col.nu]; omega))
          have hgapRa := Col.c_gap (C₁ := Col.R ⟨a.val - 1, by omega⟩) (C₂ := Col.P a) (by simp [Col.nu]; omega)
          have hz_big : zPos a b = (Col.P a).c - (Col.R b).c + ePos := rfl
          by_cases hlt : C₂.nu < (Col.P a).nu
          · have := Col.c_gap hlt; pomega
          · by_cases hgt : (Col.P a).nu < C₂.nu
            · have := Col.c_gap hgt; pomega
            · exact Col.nu_inj (by omega)
        subst hC2_eq
        -- Now `C₁.c = (Col.R b).c + (Col.R 0).c - ePos`, impossible since `C₁.c` cannot lie strictly
        -- between `(Col.R b).c` and the next column!
        have hC1_eq : C₁.c = (Col.R b).c + (Col.R 0).c - ePos := by
          unfold zPos at hdiff_eq
          have h1 := Col.c_lt_of_nu_lt (C₁ := .R b) (C₂ := .P a) (by simp [Col.nu]; omega)
          have h2 := (Col.R 0).c_ge_P0
          have h3 := (Col.R b).c_ge_P0
          have h4 := Col.c_lt_of_nu_lt h12
          pomega
        have hRb_lt : (Col.R b).c < C₁.c := by have := (Col.R 0).c_ge_P0; pomega
        have hR0_lt : (Col.R 0).c < C₁.c := by have := (Col.R b).c_ge_P0; pomega
        have hgap1 := Col.c_gap (Col.nu_lt_of_c_lt hRb_lt)
        have hgap2 := Col.c_gap (Col.nu_lt_of_c_lt hR0_lt)
        pomega
      · -- `rj` is small extra one (`≤ 6h + B`), impossible since `Cx.c ≥ 1000 h`.
        have := Cx.c_ge_P0
        simp only [isSmallExtraOne, Bool.or_eq_true, beq_iff_eq] at hsmj
        rcases hsmj with (rfl | rfl) | rfl <;> pomega
    · -- `rx` is small extra zero (`≤ 4h`, `Cx = P 0`).
      have hrx_le : rx ≤ 6 * h + B := by
        simp only [isSmallExtraZero, Bool.or_eq_true, beq_iff_eq] at hsmx
        rcases hsmx with ((rfl | rfl) | rfl) | rfl <;> pomega
      rcases hsj.kind with rfl | ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩
      · exact col_sub_small_ne_col_diff h12 hrx_le hdiff_eq
      · simp [Col.b] at hb_ne
      · simp [Col.sigma] at hsig
    · -- `rx = zPos a b` (`Cx = P 0`, `σ = 0`): since `Cj.sigma = 0` and `Cj.b ≠ 0`, `Cj = R 0`.
      have hCjR0 : Cj = .R 0 := by
        cases Cj <;> simp [Col.sigma, Col.b] at hsig hb_ne
        congr 1; exact Fin.ext hsig.symm
      subst hCjR0
      have hrj_eq : rj = (Col.R 0).c := hsj.non_extra_col_imp_col (by decide) (by decide)
      subst hrj_eq
      rcases (isZPos_iff rx).mp hzx with ⟨a, b, hba, rfl⟩
      have hzb := (zPos_bounds hba).1
      have hR0_le : (Col.R 0).c ≤ (Col.R ⟨a.val - 1, by omega⟩).c := by
        by_cases ha1 : a.val - 1 = 0
        · exact Nat.le_of_eq (congrArg (fun k => (Col.R k).c) (Fin.ext (show (0 : Fin 16).val = a.val - 1 by simp; omega)))
        · exact Nat.le_of_lt (Col.c_lt_of_nu_lt (by simp [Col.nu]; omega))
      pomega
    · -- `rx` is small extra one (`≤ 6h + B`, `Cx = R 1`).
      have hrx_le : rx ≤ 6 * h + B := by
        simp only [isSmallExtraOne, Bool.or_eq_true, beq_iff_eq] at hsmx
        rcases hsmx with (rfl | rfl) | rfl <;> pomega
      rcases hsj.kind with rfl | ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩
      · exact col_sub_small_ne_col_diff h12 hrx_le hdiff_eq
      · simp [Col.sigma] at hsig
      · simp [Col.b] at hb_ne

/-! ## Section 3.3: Splits targeting a low-value position -/

/-- `v &&& B` can only take the four values `0, 1, L, L + 1` since `B = 2^8 + 1`. -/
theorem and_B_cases (v : Nat) :
    v &&& B = 0 ∨ v &&& B = 1 ∨ v &&& B = L ∨ v &&& B = L + 1 := by
  have hbit : ∀ i, i ≠ 0 → i ≠ 8 → (v &&& B).testBit i = false := by
    intro i h0 h8
    rw [Nat.testBit_and]
    have hB : B.testBit i = false := by
      have hBeq : B = 2 ^ 8 + 1 := by decide
      have hpow : B.testBit i = (decide (i = 8) || decide (i = 0)) := by
        by_cases hi : i < 9
        · have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 := by omega
          rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
        · have hlt : B < 2 ^ i := by
            have : 2 ^ 9 ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (by omega)
            pomega
          rw [Nat.testBit_lt_two_pow hlt]
          simp [show i ≠ 8 by omega, show i ≠ 0 by omega]
      rw [hpow]
      simp [h0, h8]
    simp [hB]
  -- Reconstruct `v &&& B` from its bits 0 and 8:
  have hrecon : v &&& B = (if (v &&& B).testBit 8 then L else 0) + (if (v &&& B).testBit 0 then 1 else 0) := by
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases h0 : i = 0
    · subst h0
      cases hb8 : (v &&& B).testBit 8 <;> cases hb0 : (v &&& B).testBit 0 <;>
        simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero, Nat.zero_add] <;> decide
    · by_cases h8 : i = 8
      · subst h8
        cases hb8 : (v &&& B).testBit 8 <;> cases hb0 : (v &&& B).testBit 0 <;>
          simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero, Nat.zero_add] <;> decide
      · rw [hbit i h0 h8]
        cases hb8 : (v &&& B).testBit 8 <;> cases hb0 : (v &&& B).testBit 0
        all_goals
          have hlt : ∀ x, x ∈ [0, 1, L, L + 1] → x.testBit i = false := by
            intro x hx
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
            rcases hx with rfl | rfl | rfl | rfl
            · simp
            · have : (1 : Nat) = 2 ^ 0 := rfl
              rw [this, Nat.testBit_two_pow]; simp [Ne.symm h0]
            · have : L = 2 ^ 8 := L_eq_pow
              rw [this, Nat.testBit_two_pow]; simp [Ne.symm h8]
            · -- `L + 1 = B`, whose bit `i` is false for `i ≠ 0, 8`:
              have hBeq : L + 1 = B := rfl
              by_cases hi : i < 9
              · have : i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
                rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
              · apply Nat.testBit_lt_two_pow
                have : 2 ^ 9 ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (by omega)
                pomega
          simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero, Nat.zero_add]
          first
          | exact (hlt 0 (by simp)).symm
          | exact (hlt 1 (by simp)).symm
          | exact (hlt L (by simp)).symm
          | exact (hlt (L + 1) (by simp)).symm
  cases hb8 : (v &&& B).testBit 8 <;> cases hb0 : (v &&& B).testBit 0 <;>
    simp [hb8, hb0] at hrecon
  · exact Or.inl hrecon
  · exact Or.inr (Or.inl hrecon)
  · exact Or.inr (Or.inr (Or.inl hrecon))
  · exact Or.inr (Or.inr (Or.inr hrecon))

/-- Helper for Section 3.3: `f` paired with a normal input cannot hit a normal target. -/
private theorem no_split_f_normal {y s j : Nat}
    (hs : inS s = true) (hny : IsNormal y) (hnj : IsNormal j)
    (hsum : fPos + y + s = j) : g fPos ^^^ g y ≠ g j := by
  intro heq
  rw [g_fPos, g_normal hny, g_normal hnj] at heq
  let v := y % h
  have hvlt : v < h := Nat.mod_lt y (by decide)
  have hand_eq := xor_add_two_and B v
  -- `j % h = B ^^^ v`, while `j = fPos + y + s`.
  have hjm : j % h = (B + D + v + s % h) % h := by
    rw [← hsum]
    have hf : fPos % h = B + D := by decide
    have h1 := Nat.add_mod (fPos + y) s h
    have h2 := Nat.add_mod fPos y h
    rw [hf] at h2
    dsimp only [v]
    pomega
  rw [heq] at hand_eq
  -- So `j % h + 2 * (B &&& v) = B + v`, and `j % h ≡ B + D + v + s % h (mod h)`.
  have hBv : B &&& v = 0 ∨ B &&& v = 1 ∨ B &&& v = L ∨ B &&& v = L + 1 := by
    rw [Nat.and_comm]; exact and_B_cases v
  have hsm : s % h < h := Nat.mod_lt _ (by decide)
  have hjm_lt : j % h < h := Nat.mod_lt _ (by decide)
  have hFE : inFExtra s = true := by
    rw [inFExtra_iff]
    rcases hBv with h0 | h1 | hL | hL1
    · left; pomega
    · right; left; pomega
    · right; right; left; pomega
    · right; right; right; pomega
  rw [inS_not_inFExtra hs] at hFE
  cases hFE

/-- Helper for Section 3.3: `e` paired with a normal input cannot hit a normal target. -/
private theorem no_split_e_normal {y s j : Nat}
    (hs : inS s = true) (hny : IsNormal y) (hnj : IsNormal j)
    (hsum : ePos + y + s = j) : g ePos ^^^ g y ≠ g j := by
  intro heq
  rw [g_ePos, Nat.zero_xor, g_normal hny, g_normal hnj] at heq
  have hsm : s % h = h - B := by
    have hm := mod_h_of_add_eq (x := s) (y := ePos + y) (z := j) (by omega)
    rw [← heq] at hm
    have he : ePos % h = B := by decide
    have hadd : (ePos + y) % h = (B + y % h) % h := by rw [Nat.add_mod, he]
    rw [hadd] at hm
    have hylt : y % h < h := Nat.mod_lt _ (by decide)
    pomega
  exact inS_mod_h_ne_negB hs hsm

/-- Section 3.3: no split `x + y + s = j` (`s ∈ S`) can yield `g j` when `g j < h`. -/
theorem no_split_low_target {j s x y : Nat}
    (hs : inS s = true) (hsum : x + y + s = j) (hlow : g j < h) :
    g x ^^^ g y ≠ g j := by
  intro heq
  have hs_ge := inS_ge_sStar hs
  have hs_odd := inS_odd hs
  rcases (low_iff j).mp hlow with rfl | rfl | hnj
  · -- `j = ePos < sStar ≤ s`: impossible.
    pomega
  · -- `j = fPos`: `s` must be `sStar`, so `x + y = B + 2 < h`, both normal, contradiction by parity of `x &&& y`.
    have hs_eq : s = sStar := by
      cases inS_cases hs with
      | star h1 => exact h1
      | qxy C H J hCH hJH hJ16 h1 =>
        have hvlt : vJ J < N := by
          have hH16 : H % 16 = 0 := by rcases hCH with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> decide
          have := vJ_lt hJ16 hH16 hJH
          rcases hCH with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> pomega
        have := C.c_ge_P0; pomega
      | half w _ _ _ _ h1 =>
        have := cT_lt_p_div_100; have := Col.T.c_ge_P0; have := p_div_two_mul; pomega
      | trigR i ell hell h1 =>
        have := cT_lt_p_div_100; have := Col.T.c_ge_P0; have := Col.Q.c_le_T; have := (Col.P 1).c_le_T
        rcases hell with rfl | rfl <;> pomega
      | trigZero C _ ell hell h1 =>
        have := cT_lt_p_div_100; have := Col.T.c_ge_P0; have := (Col.P 1).c_le_T
        rcases hell with rfl | rfl <;> pomega
      | trigZ ell _ h1 =>
        have h1' := Col.c_gap (C₁ := .X) (C₂ := .Z) (by simp [Col.nu])
        have h2' := Col.c_lt_of_nu_lt (C₁ := .P 1) (C₂ := .X) (by simp [Col.nu])
        have h3' := Col.X.c_ge_P0; pomega
      | trigT ell _ h1 =>
        have h1' := Col.c_gap (C₁ := .Y) (C₂ := .T) (by simp [Col.nu])
        have h2' := Col.c_lt_of_nu_lt (C₁ := .P 1) (C₂ := .Y) (by simp [Col.nu])
        have h3' := Col.Y.c_ge_P0; pomega
    subst hs_eq
    have hxy : x + y = B + 2 := by pomega
    have hnx : IsNormal x := by
      rcases classify_pos x with rfl | rfl | hn | ⟨l, r, C, hsp⟩
      · pomega
      · pomega
      · exact hn
      · have hle := hsp.rem_ge_h; rw [hsp.eq_pos] at hxy; pomega
    have hny : IsNormal y := by
      rcases classify_pos y with rfl | rfl | hn | ⟨l, r, C, hsp⟩
      · pomega
      · pomega
      · exact hn
      · have hle := hsp.rem_ge_h; rw [hsp.eq_pos] at hxy; pomega
    rw [g_normal hnx, g_normal hny, g_fPos, Nat.mod_eq_of_lt (by pomega),
      Nat.mod_eq_of_lt (by pomega)] at heq
    have hand := xor_add_two_and x y
    rw [heq] at hand
    have hand1 : x &&& y = 1 := by pomega
    have hbit0 : (x &&& y).testBit 0 = true := by rw [hand1]; decide
    rw [Nat.testBit_and] at hbit0
    have hx0 : x.testBit 0 = true := by cases hx : x.testBit 0 <;> simp_all
    have hy0 : y.testBit 0 = true := by cases hy : y.testBit 0 <;> simp_all
    have hxor0 : (x ^^^ y).testBit 0 = false := by rw [Nat.testBit_xor, hx0, hy0]; rfl
    rw [heq] at hxor0
    exact absurd hxor0 (by decide)
  · -- `j` is normal (`g j = j % h`).
    have hdiv_zero : (g x ^^^ g y) / h = 0 := by
      rw [heq, g_normal hnj]
      exact Nat.div_eq_of_lt (Nat.mod_lt _ (by decide))
    have hdiv_eq : g x / h = g y / h := by
      rw [h_eq_pow, xor_div_two_pow] at hdiv_zero
      exact (xor_eq_zero_iff _ _).mp hdiv_zero
    by_cases hxh : g x < h
    · -- Both `x` and `y` are low (`g y < h`).
      have hyh : g y < h := by
        have h1 : g x / h = 0 := Nat.div_eq_of_lt hxh
        rw [h1] at hdiv_eq
        have hdm := Nat.div_add_mod (g y) h
        have hlt := Nat.mod_lt (g y) (by decide : 0 < h)
        rw [← hdiv_eq, Nat.mul_zero, Nat.zero_add] at hdm
        omega
      rcases (low_iff x).mp hxh with rfl | rfl | hnx <;>
        rcases (low_iff y).mp hyh with rfl | rfl | hny
      · -- (e, e)
        rw [g_ePos, Nat.xor_self, g_normal hnj] at heq
        have hpar : (j % h) % 2 = j % 2 := by have := Nat.div_add_mod j h; pomega
        rw [← heq] at hpar; pomega
      · -- (e, f)
        rw [g_ePos, g_fPos, Nat.zero_xor, g_normal hnj] at heq
        have hpar : (j % h) % 2 = j % 2 := by have := Nat.div_add_mod j h; pomega
        rw [← heq] at hpar; pomega
      · exact no_split_e_normal hs hny hnj hsum heq
      · -- (f, e)
        rw [g_fPos, g_ePos, Nat.xor_zero, g_normal hnj] at heq
        have hpar : (j % h) % 2 = j % 2 := by have := Nat.div_add_mod j h; pomega
        rw [← heq] at hpar; pomega
      · -- (f, f)
        rw [g_fPos, Nat.xor_self, g_normal hnj] at heq
        have hpar : (j % h) % 2 = j % 2 := by have := Nat.div_add_mod j h; pomega
        rw [← heq] at hpar; pomega
      · exact no_split_f_normal hs hny hnj hsum heq
      · exact no_split_e_normal hs hnx hnj (by omega) (by rwa [Nat.xor_comm])
      · exact no_split_f_normal hs hnx hnj (by omega) (by rwa [Nat.xor_comm])
      · -- Both normal: parity contradiction since `s` is odd!
        rw [g_normal hnx, g_normal hny, g_normal hnj] at heq
        have hp1 : ((x % h) ^^^ (y % h)) % 2 = (x % h + y % h) % 2 := xor_mod_two _ _
        have hpx : (x % h) % 2 = x % 2 := by have := Nat.div_add_mod x h; pomega
        have hpy : (y % h) % 2 = y % 2 := by have := Nat.div_add_mod y h; pomega
        have hpj : (j % h) % 2 = j % 2 := by have := Nat.div_add_mod j h; pomega
        rw [heq, hpj] at hp1
        pomega
    · -- Both `x` and `y` are high (`h ≤ g x` and `h ≤ g y`).
      have hxh' : h ≤ g x := by omega
      rcases (high_iff x).mp hxh' with ⟨lx, rx, Cx, hsx⟩
      have hyh' : h ≤ g y := by
        have h1 := hsx.g_div_h
        rw [h1] at hdiv_eq
        have hdm := Nat.div_add_mod (g y) h
        have hge : h ≤ h * (lx + 1) := Nat.le_mul_of_pos_right h (Nat.succ_pos lx)
        rw [← hdiv_eq] at hdm; omega
      rcases (high_iff y).mp hyh' with ⟨ly, ry, Cy, hsy⟩
      have hl : lx = ly := by
        have h1 := hsx.g_div_h
        have h2 := hsy.g_div_h
        omega
      subst hl
      -- Compute `g x ^^^ g y = Cx.sigma ^^^ Cy.sigma`
      have hxor_xy : g x ^^^ g y = Cx.sigma ^^^ Cy.sigma := by
        rw [hsx.g_eq, hsy.g_eq, Nat.mul_comm h (lx + 1), h_eq_pow]
        have hblk := xor_block (q₁ := lx + 1) (r₁ := Cx.sigma) (q₂ := lx + 1) (r₂ := Cy.sigma)
          (k := 24) (by rw [← h_eq_pow]; exact Cx.sigma_lt_h) (by rw [← h_eq_pow]; exact Cy.sigma_lt_h)
        simpa [Nat.xor_self] using hblk
      rw [hxor_xy, g_normal hnj] at heq
      -- Hence `s % h = pairRes Cx Cy` and `inF s = true`!
      have hsm_pair : s % h = pairRes Cx Cy := by
        have hm := mod_h_of_add_eq (x := s) (y := x + y) (z := j) (by omega)
        rw [← heq] at hm
        have hxy_mod : (x + y) % h = (Cx.b + Cy.b) % h := by
          rw [Nat.add_mod, hsx.j_mod_h, hsy.j_mod_h]
        rw [hxy_mod] at hm
        unfold pairRes
        have hCxV := Cx.b_le_V
        have hCyV := Cy.b_le_V
        have hsig_lt : Cx.sigma ^^^ Cy.sigma < h := by
          rw [h_eq_pow]
          exact Nat.xor_lt_two_pow (by rw [← h_eq_pow]; exact Cx.sigma_lt_h)
            (by rw [← h_eq_pow]; exact Cy.sigma_lt_h)
        rw [hm]
        pomega
      have hF : inF s = true := by
        rw [inF_iff]
        refine ⟨Cx, Cy, ?_, hsm_pair.symm⟩
        rw [← hsm_pair]
        have hdm := Nat.div_add_mod s h; pomega
      -- Apply `inS_and_inF_cases`: all 4 cases force `j` to be a column position, contradicting `IsNormal j`!
      have hnone := (findCol_eq_none_iff j).mp hnj.2.2.2.2.2
      rcases inS_and_inF_cases hs hF with
        ⟨i, ell, hell, hs_eq, hsm⟩ |
        ⟨C, ell, hbC, hell, hs_eq, hsm⟩ |
        ⟨ell, hell, hs_eq, hsm⟩ |
        ⟨ell, hell, hs_eq, hsm⟩
      · -- `s % h = B`: `{Cx, Cy} = {P 1, Q}`
        have hpair := pairRes_eq_B_iff.mp (hsm_pair.symm.trans hsm)
        have hTp := cT_lt_p_div_100
        have hQ := Col.Q.c_le_T; have hP1 := (Col.P 1).c_le_T
        have hle : (Col.P 1).c + Col.Q.c ≤ ell * p + (Col.R i).c := by
          rcases hell with rfl | rfl <;> pomega
        rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · have hrx := hsx.non_extra_col_imp_col (by decide) (by decide)
          have hry := hsy.non_extra_col_imp_col (by decide) (by decide)
          have hjcol : j = (Col.R i).c + (2 * lx + ell) * p := by
            rw [← hsum, hsx.eq_pos, hsy.eq_pos, hrx, hry, hs_eq, Nat.add_mul]
            have : 2 * lx * p = lx * p + lx * p := by rw [Nat.two_mul, Nat.add_mul]
            omega
          exact hnone (.R i) (2 * lx + ell) hjcol
        · have hrx := hsx.non_extra_col_imp_col (by decide) (by decide)
          have hry := hsy.non_extra_col_imp_col (by decide) (by decide)
          have hjcol : j = (Col.R i).c + (2 * lx + ell) * p := by
            rw [← hsum, hsx.eq_pos, hsy.eq_pos, hrx, hry, hs_eq, Nat.add_mul]
            have : 2 * lx * p = lx * p + lx * p := by rw [Nat.two_mul, Nat.add_mul]
            omega
          exact hnone (.R i) (2 * lx + ell) hjcol
      · -- `s % h = h - V`: `{Cx, Cy} = {P 1, T}`
        have hpair := pairRes_eq_negV_iff.mp (hsm_pair.symm.trans hsm)
        have hTp := cT_lt_p_div_100
        have hP1 := (Col.P 1).c_le_T
        have hle : (Col.P 1).c + Col.T.c ≤ ell * p + C.c := by
          rcases hell with rfl | rfl <;> pomega
        rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · have hrx := hsx.non_extra_col_imp_col (by decide) (by decide)
          have hry := hsy.non_extra_col_imp_col (by decide) (by decide)
          have hjcol : j = C.c + (2 * lx + ell) * p := by
            rw [← hsum, hsx.eq_pos, hsy.eq_pos, hrx, hry, hs_eq, Nat.add_mul]
            have : 2 * lx * p = lx * p + lx * p := by rw [Nat.two_mul, Nat.add_mul]
            omega
          exact hnone C (2 * lx + ell) hjcol
        · have hrx := hsx.non_extra_col_imp_col (by decide) (by decide)
          have hry := hsy.non_extra_col_imp_col (by decide) (by decide)
          have hjcol : j = C.c + (2 * lx + ell) * p := by
            rw [← hsum, hsx.eq_pos, hsy.eq_pos, hrx, hry, hs_eq, Nat.add_mul]
            have : 2 * lx * p = lx * p + lx * p := by rw [Nat.two_mul, Nat.add_mul]
            omega
          exact hnone C (2 * lx + ell) hjcol
      · -- `s % h = W`: `{Cx, Cy} = {P 1, X}`
        have hpair := pairRes_eq_W_iff.mp (hsm_pair.symm.trans hsm)
        have hXZ := Col.c_gap (C₁ := .X) (C₂ := .Z) (by simp [Col.nu])
        have hP1X := Col.c_lt_of_nu_lt (C₁ := .P 1) (C₂ := .X) (by simp [Col.nu])
        have hle : (Col.P 1).c + Col.X.c ≤ ell * p + Col.Z.c := by omega
        rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · have hrx := hsx.non_extra_col_imp_col (by decide) (by decide)
          have hry := hsy.non_extra_col_imp_col (by decide) (by decide)
          have hjcol : j = Col.Z.c + (2 * lx + ell) * p := by
            rw [← hsum, hsx.eq_pos, hsy.eq_pos, hrx, hry, hs_eq, Nat.add_mul]
            have : 2 * lx * p = lx * p + lx * p := by rw [Nat.two_mul, Nat.add_mul]
            omega
          exact hnone .Z (2 * lx + ell) hjcol
        · have hrx := hsx.non_extra_col_imp_col (by decide) (by decide)
          have hry := hsy.non_extra_col_imp_col (by decide) (by decide)
          have hjcol : j = Col.Z.c + (2 * lx + ell) * p := by
            rw [← hsum, hsx.eq_pos, hsy.eq_pos, hrx, hry, hs_eq, Nat.add_mul]
            have : 2 * lx * p = lx * p + lx * p := by rw [Nat.two_mul, Nat.add_mul]
            omega
          exact hnone .Z (2 * lx + ell) hjcol
      · -- `s % h = V`: `{Cx, Cy} = {P 1, Y}`
        have hpair := pairRes_eq_V_iff.mp (hsm_pair.symm.trans hsm)
        have hYT := Col.c_gap (C₁ := .Y) (C₂ := .T) (by simp [Col.nu])
        have hP1Y := Col.c_lt_of_nu_lt (C₁ := .P 1) (C₂ := .Y) (by simp [Col.nu])
        have hle : (Col.P 1).c + Col.Y.c ≤ ell * p + Col.T.c := by omega
        rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · have hrx := hsx.non_extra_col_imp_col (by decide) (by decide)
          have hry := hsy.non_extra_col_imp_col (by decide) (by decide)
          have hjcol : j = Col.T.c + (2 * lx + ell) * p := by
            rw [← hsum, hsx.eq_pos, hsy.eq_pos, hrx, hry, hs_eq, Nat.add_mul]
            have : 2 * lx * p = lx * p + lx * p := by rw [Nat.two_mul, Nat.add_mul]
            omega
          exact hnone .T (2 * lx + ell) hjcol
        · have hrx := hsx.non_extra_col_imp_col (by decide) (by decide)
          have hry := hsy.non_extra_col_imp_col (by decide) (by decide)
          have hjcol : j = Col.T.c + (2 * lx + ell) * p := by
            rw [← hsum, hsx.eq_pos, hsy.eq_pos, hrx, hry, hs_eq, Nat.add_mul]
            have : 2 * lx * p = lx * p + lx * p := by rw [Nat.two_mul, Nat.add_mul]
            omega
          exact hnone .T (2 * lx + ell) hjcol

/-! ## Section 3.4: Two high inputs targeting a high position -/

/-- Any extra layer-0 high position has `rem < Col.Q.c`. -/
theorem rem_gt_Q_imp_col {j layer rem : Nat} {C : Col}
    (hs : HighSpec j layer rem C) (hgt : Col.Q.c ≤ rem) : rem = C.c := by
  have hQ0 := Col.Q.c_ge_P0
  rcases hs.kind with hc | ⟨_, _, h0 | hzp⟩ | ⟨_, _, h1⟩
  · exact hc
  · simp only [isSmallExtraZero, Bool.or_eq_true, beq_iff_eq] at h0
    rcases h0 with ((rfl | rfl) | rfl) | rfl <;> pomega
  · rcases (isZPos_iff rem).mp hzp with ⟨i, k, hik, rfl⟩
    have h1 := (zPos_bounds hik).2
    have h2 : (Col.P i).c < Col.Q.c := Col.c_lt_of_nu_lt (by simp [Col.nu]; omega)
    pomega
  · simp only [isSmallExtraOne, Bool.or_eq_true, beq_iff_eq] at h1
    rcases h1 with (rfl | rfl) | rfl <;> pomega

/-- Any high position with `rem = C₀.c` must have type `C₀`. -/
theorem rem_eq_col_imp {j layer rem : Nat} {C C₀ : Col}
    (hs : HighSpec j layer rem C) (heq : rem = C₀.c) : C = C₀ := by
  have hC0_gt := C₀.c_gt_10h
  rcases hs.kind with rfl | ⟨_, _, h0 | hzp⟩ | ⟨_, _, h1⟩
  · exact Col.c_inj heq
  · simp only [isSmallExtraZero, Bool.or_eq_true, beq_iff_eq] at h0
    rcases h0 with ((rfl | rfl) | rfl) | rfl <;> pomega
  · rcases (isZPos_iff rem).mp hzp with ⟨i, k, hik, rfl⟩
    exact absurd heq (by simpa using zPos_ne_col hik C₀ 0)
  · simp only [isSmallExtraOne, Bool.or_eq_true, beq_iff_eq] at h1
    rcases h1 with (rfl | rfl) | rfl <;> pomega

/-- Section 3.4: two high inputs cannot split-hit a high target. -/
theorem no_split_high_high_target {j s x y lx rx ly ry lj rj : Nat} {Cx Cy Cj : Col}
    (hs : inS s = true) (hsum : x + y + s = j)
    (hsx : HighSpec x lx rx Cx) (hsy : HighSpec y ly ry Cy) (hsj : HighSpec j lj rj Cj) :
    g x ^^^ g y ≠ g j := by
  intro heq
  -- Compare high parts (div `h`): `(lx + 1) ^^^ (ly + 1) = lj + 1`.
  have hdiv : (lx + 1) ^^^ (ly + 1) = lj + 1 := by
    have h1 := hsx.g_div_h
    have h2 := hsy.g_div_h
    have h3 := hsj.g_div_h
    have hxd : (g x ^^^ g y) / h = (g x / h) ^^^ (g y / h) := by
      rw [h_eq_pow]; exact xor_div_two_pow _ _ 24
    rw [heq, h3, h1, h2] at hxd
    exact hxd.symm
  -- Compare low parts (mod `h`): `Cx.sigma ^^^ Cy.sigma = Cj.sigma`.
  have hmod : Cx.sigma ^^^ Cy.sigma = Cj.sigma := by
    have h1 := hsx.g_mod_h
    have h2 := hsy.g_mod_h
    have h3 := hsj.g_mod_h
    have hxm : (g x ^^^ g y) % h = (g x % h) ^^^ (g y % h) := by
      rw [h_eq_pow]; exact xor_mod_two_pow _ _ 24
    rw [heq, h3, h1, h2] at hxm
    exact hxm.symm
  -- From `x + y + s = j` with `0 < rx, ry, rj ≤ c_T < p / 100`, deduce `lj ≥ lx + ly`.
  have hTp := cT_lt_p_div_100
  have hT0 := Col.T.c_ge_P0
  have hs_ge := inS_ge_sStar hs
  have hrj_le := hsj.rem_le_cT
  have hrx_ge := hsx.rem_ge_h
  have hry_ge := hsy.rem_ge_h
  have hrx_le := hsx.rem_le_cT
  have hry_le := hsy.rem_le_cT
  have hlj_ge : lx + ly ≤ lj := by
    by_cases hlt : lj < lx + ly
    · have hstep : (lj + 1) * p ≤ (lx + ly) * p := Nat.mul_le_mul_right p hlt
      have hstep' : lj * p + p ≤ lx * p + ly * p := by
        simpa [Nat.add_mul, Nat.one_mul] using hstep
      rw [hsx.eq_pos, hsy.eq_pos, hsj.eq_pos] at hsum
      pomega
    · omega
  -- If `lj = lx + ly`, parity fails; if `lj ≥ lx + ly + 2`, `xor_le_add` fails!
  have hlj_eq : lj = lx + ly + 1 := by
    have hle := xor_le_add (lx + 1) (ly + 1)
    have hpar := xor_mod_two (lx + 1) (ly + 1)
    rw [hdiv] at hle hpar
    omega
  -- Hence `s + rx + ry = p + rj`, so `p - 2 * c_T ≤ s ≤ p + c_T`.
  have hrel : rx + ry + s = p + rj := by
    rw [hsx.eq_pos, hsy.eq_pos, hsj.eq_pos, hlj_eq] at hsum
    have : (lx + ly + 1) * p = lx * p + ly * p + p := by rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]
    omega
  have hs_near_p : p - 2 * Col.T.c ≤ s ∧ s ≤ p + Col.T.c := by pomega
  -- Among `SCase s`, ONLY `trigZ (ell = 1)` and `trigT (ell = 1)` lie in `[p - 2*c_T, p + c_T]`!
  cases inS_cases hs with
  | star he => pomega
  | qxy C H J hCH hJH hJ16 he =>
    have := C.c_le_T; pomega
  | half w _ _ _ _ he =>
    have := p_div_two_mul; pomega
  | trigR i ell hell he =>
    have hQ := Col.Q.c_le_T; have hP1 := (Col.P 1).c_le_T
    rcases hell with rfl | rfl <;> pomega
  | trigZero C _ ell hell he =>
    have hP1 := (Col.P 1).c_le_T
    rcases hell with rfl | rfl <;> pomega
  | trigZ ell hell he =>
    have hXZ := Col.c_gap (C₁ := .X) (C₂ := .Z) (by simp [Col.nu])
    have hYZ := Col.c_gap (C₁ := .Y) (C₂ := .Z) (by simp [Col.nu])
    have hZT := Col.c_gap (C₁ := .Z) (C₂ := .T) (by simp [Col.nu])
    have hQX := Col.c_gap (C₁ := .Q) (C₂ := .X) (by simp [Col.nu])
    have hXY := Col.c_gap (C₁ := .X) (C₂ := .Y) (by simp [Col.nu])
    have hP1X := Col.c_lt_of_nu_lt (C₁ := .P 1) (C₂ := .X) (by simp [Col.nu])
    have hQ0 := Col.Q.c_ge_P0
    have hell1 : ell = 1 := by
      rcases hell with rfl | rfl
      · have := Col.Z.c_le_T; pomega
      · rfl
    subst hell1
    -- `rj = rx + ry + c_Z - c_{P_1} - c_X`
    have hrj_eq : rj = rx + ry + Col.Z.c - (Col.P 1).c - Col.X.c := by omega
    have hrj_gtQ : Col.Q.c ≤ rj := by pomega
    have hrj_col := rem_gt_Q_imp_col hsj hrj_gtQ
    rw [hrj_col] at hrj_eq
    -- `Cj.c > c_Z / 2 > c_Y`, so `Cj = Z` or `Cj = T`.
    have hCj_ZT : Cj = .Z ∨ Cj = .T := by
      have hnu : Col.Y.nu < Cj.nu := Col.nu_lt_of_c_lt (by pomega)
      cases Cj <;> simp [Col.nu] at hnu <;> first | (left; rfl) | (right; rfl) | omega
    rcases hCj_ZT with rfl | rfl
    · have hsum_xy : rx + ry = (Col.P 1).c + Col.X.c := by omega
      by_cases hxy_ord : rx ≤ ry
      · have hry_col := rem_gt_Q_imp_col hsy (by pomega)
        rw [hry_col] at hsum_xy
        have hCyX : Cy = .X := by
          have h1 : Col.Q.nu < Cy.nu := Col.nu_lt_of_c_lt (by pomega)
          have h2 : Cy.nu < Col.Y.nu := Col.nu_lt_of_c_lt (by pomega)
          cases Cy <;> simp [Col.nu] at h1 h2 <;> first | rfl | omega
        subst hCyX
        have hrx_P1 : rx = (Col.P 1).c := by omega
        have hCxP1 : Cx = .P 1 := rem_eq_col_imp hsx hrx_P1
        subst hCxP1
        exact absurd hmod (by decide)
      · have hrx_col := rem_gt_Q_imp_col hsx (by pomega)
        rw [hrx_col] at hsum_xy
        have hCxX : Cx = .X := by
          have h1 : Col.Q.nu < Cx.nu := Col.nu_lt_of_c_lt (by pomega)
          have h2 : Cx.nu < Col.Y.nu := Col.nu_lt_of_c_lt (by pomega)
          cases Cx <;> simp [Col.nu] at h1 h2 <;> first | rfl | omega
        subst hCxX
        have hry_P1 : ry = (Col.P 1).c := by omega
        have hCyP1 : Cy = .P 1 := rem_eq_col_imp hsy hry_P1
        subst hCyP1
        exact absurd hmod (by decide)
    · have hsum_xy : rx + ry = Col.T.c - Col.Z.c + (Col.P 1).c + Col.X.c := by omega
      have hrx_leZ : rx ≤ Col.Z.c := by
        by_cases hgt : Col.Z.c < rx
        · have hcol := rem_gt_Q_imp_col hsx (by pomega)
          rw [hcol] at hgt
          have hT : Cx = .T := by
            have hnu := Col.nu_lt_of_c_lt hgt
            cases Cx <;> simp [Col.nu] at hnu <;> first | rfl | omega
          subst hT; rw [hcol] at hsum_xy; pomega
        · omega
      have hry_leZ : ry ≤ Col.Z.c := by
        by_cases hgt : Col.Z.c < ry
        · have hcol := rem_gt_Q_imp_col hsy (by pomega)
          rw [hcol] at hgt
          have hT : Cy = .T := by
            have hnu := Col.nu_lt_of_c_lt hgt
            cases Cy <;> simp [Col.nu] at hnu <;> first | rfl | omega
          subst hT; rw [hcol] at hsum_xy; pomega
        · omega
      pomega
  | trigT ell hell he =>
    have hYT := Col.c_gap (C₁ := .Y) (C₂ := .T) (by simp [Col.nu])
    have hZT := Col.c_gap (C₁ := .Z) (C₂ := .T) (by simp [Col.nu])
    have hXY := Col.c_gap (C₁ := .X) (C₂ := .Y) (by simp [Col.nu])
    have hYZ := Col.c_gap (C₁ := .Y) (C₂ := .Z) (by simp [Col.nu])
    have hQX := Col.c_gap (C₁ := .Q) (C₂ := .X) (by simp [Col.nu])
    have hP1Y := Col.c_lt_of_nu_lt (C₁ := .P 1) (C₂ := .Y) (by simp [Col.nu])
    have hQ0 := Col.Q.c_ge_P0
    have hell1 : ell = 1 := by
      rcases hell with rfl | rfl
      · pomega
      · rfl
    subst hell1
    have hrj_eq : rj = rx + ry + Col.T.c - (Col.P 1).c - Col.Y.c := by omega
    have hrj_col := rem_gt_Q_imp_col hsj (by pomega)
    rw [hrj_col] at hrj_eq
    have hCjT : Cj = .T := by
      have hnu : Col.Z.nu < Cj.nu := Col.nu_lt_of_c_lt (by pomega)
      cases Cj <;> simp [Col.nu] at hnu <;> first | rfl | omega
    subst hCjT
    have hsum_xy : rx + ry = (Col.P 1).c + Col.Y.c := by omega
    by_cases hxy_ord : rx ≤ ry
    · have hry_col := rem_gt_Q_imp_col hsy (by pomega)
      rw [hry_col] at hsum_xy
      have hCyY : Cy = .Y := by
        have h1 : Col.X.nu < Cy.nu := Col.nu_lt_of_c_lt (by pomega)
        have h2 : Cy.nu < Col.Z.nu := Col.nu_lt_of_c_lt (by pomega)
        cases Cy <;> simp [Col.nu] at h1 h2 <;> first | rfl | omega
      subst hCyY
      have hrx_P1 : rx = (Col.P 1).c := by omega
      have hCxP1 : Cx = .P 1 := rem_eq_col_imp hsx hrx_P1
      subst hCxP1
      exact absurd hmod (by decide)
    · have hrx_col := rem_gt_Q_imp_col hsx (by pomega)
      rw [hrx_col] at hsum_xy
      have hCxY : Cx = .Y := by
        have h1 : Col.X.nu < Cx.nu := Col.nu_lt_of_c_lt (by pomega)
        have h2 : Cx.nu < Col.Z.nu := Col.nu_lt_of_c_lt (by pomega)
        cases Cx <;> simp [Col.nu] at h1 h2 <;> first | rfl | omega
      subst hCxY
      have hry_P1 : ry = (Col.P 1).c := by omega
      have hCyP1 : Cy = .P 1 := rem_eq_col_imp hsy hry_P1
      subst hCyP1
      exact absurd hmod (by decide)

/-! ## Section 3.5: One high input and one low input targeting a high position -/

/-- Helper: if `rx < Cj.c` where `Cj ∈ {Q, X, Y, Z, T}`, then `rx < Cj.c / 900`. -/
private theorem high_rem_lt_div_900 {x lx rx : Nat} {Cx Cj : Col}
    (hsx : HighSpec x lx rx Cx) (hQ : Col.Q.nu ≤ Cj.nu) (hlt : rx < Cj.c) :
    900 * rx < Cj.c := by
  have hQ0 := Col.Q.c_ge_P0
  have hQle : Col.Q.c ≤ Cj.c := by
    by_cases heq : Col.Q.nu = Cj.nu
    · rw [Col.nu_inj heq]; exact Nat.le_refl _
    · exact Nat.le_of_lt (Col.c_lt_of_nu_lt (by omega))
  rcases hsx.kind with rfl | ⟨_, _, h0 | hzp⟩ | ⟨_, _, h1⟩
  · exact Col.c_gap (Col.nu_lt_of_c_lt hlt)
  · simp only [isSmallExtraZero, Bool.or_eq_true, beq_iff_eq] at h0
    have hP0Q := Col.c_gap (C₁ := .P 0) (C₂ := .Q) (by simp [Col.nu])
    have hP0 := Col.c_P0_eq
    rcases h0 with ((rfl | rfl) | rfl) | rfl <;> pomega
  · rcases (isZPos_iff rx).mp hzp with ⟨i, k, hik, rfl⟩
    have h1 := (zPos_bounds hik).2
    have hgap := Col.c_gap (C₁ := Col.P i) (C₂ := Cj) (by simp [Col.nu] at hQ ⊢; omega)
    pomega
  · simp only [isSmallExtraOne, Bool.or_eq_true, beq_iff_eq] at h1
    have hP0Q := Col.c_gap (C₁ := .P 0) (C₂ := .Q) (by simp [Col.nu])
    have hP0 := Col.c_P0_eq
    rcases h1 with (rfl | rfl) | rfl <;> pomega

/-- Section 3.5: one high input `x` and one low input `y` cannot split-hit a high target `j`. -/
theorem no_split_high_low_target {j s x y lx rx lj rj : Nat} {Cx Cj : Col}
    (hs : inS s = true) (hsum : x + y + s = j)
    (hsx : HighSpec x lx rx Cx) (hylow : g y < h) (hsj : HighSpec j lj rj Cj) :
    g x ^^^ g y ≠ g j := by
  intro heq
  -- High part forces `lx = lj` (same layer).
  have hl : lx = lj := by
    have h1 := hsx.g_div_h
    have h2 : g y / h = 0 := Nat.div_eq_of_lt hylow
    have h3 := hsj.g_div_h
    have hxd : (g x ^^^ g y) / h = (g x / h) ^^^ (g y / h) := by
      rw [h_eq_pow]; exact xor_div_two_pow _ _ 24
    rw [heq, h3, h1, h2, Nat.xor_zero] at hxd
    omega
  subst hl
  -- Low part gives `Cx.sigma ^^^ g y = Cj.sigma`, i.e., `g y = Cj.sigma ^^^ Cx.sigma`.
  have hgy_eq : g y = Cj.sigma ^^^ Cx.sigma := by
    have h1 := hsx.g_mod_h
    have h2 : g y % h = g y := Nat.mod_eq_of_lt hylow
    have h3 := hsj.g_mod_h
    have hxm : (g x ^^^ g y) % h = (g x % h) ^^^ (g y % h) := by
      rw [h_eq_pow]; exact xor_mod_two_pow _ _ 24
    rw [heq, h3, h1, h2] at hxm
    have hxm' : g y ^^^ Cx.sigma = Cj.sigma := by rw [Nat.xor_comm]; exact hxm.symm
    have := (xor_eq_iff (g y) Cx.sigma Cj.sigma).mp hxm'
    rw [Nat.xor_comm] at this
    exact this
  -- Wait: simpler directly from `hxm : Cj.sigma = Cx.sigma ^^^ g y`:
  have hgy_bound : g y < 2 * N := by
    rw [hgy_eq]
    have h1 : Cj.sigma < 2 ^ 17 := by have := Cj.sigma_le_N; pomega
    have h2 : Cx.sigma < 2 ^ 17 := by have := Cx.sigma_le_N; pomega
    have := Nat.xor_lt_two_pow h1 h2
    pomega
  -- Also `rx + y + s = rj`, so `s < rj ≤ Col.T.c`!
  have hrel : rx + y + s = rj := by rw [hsx.eq_pos, hsj.eq_pos] at hsum; omega
  have hrj_le := hsj.rem_le_cT
  have hrx_ge := hsx.rem_ge_h
  have hs_lt_cT : s < Col.T.c := by pomega
  have hTp := cT_lt_p_div_100
  have hT0 := Col.T.c_ge_P0
  -- Restrict `SCase s` using `s < Col.T.c`:
  cases inS_cases hs with
  | star he =>
    rw [he] at hrel
    rcases (low_iff y).mp hylow with rfl | rfl | hny
    · have hm := congrArg (· % h) hrel
      rw [hsj.rem_mod_h] at hm
      have h1 : (rx + ePos + sStar) % h = (Cx.b + B + D - 2) % h := by
        have he1 : (ePos + sStar) % h = B + D - 2 := by decide
        have h2 := Nat.add_mod rx (ePos + sStar) h
        rw [hsx.rem_mod_h, he1] at h2
        have hCxV := Cx.b_le_V
        have heq1 : rx + ePos + sStar = rx + (ePos + sStar) := by omega
        rw [heq1, h2]; pomega
      rw [h1] at hm
      have hCxV := Cx.b_le_V; have hCjV := Cj.b_le_V
      pomega
    · have hm := congrArg (· % h) hrel
      rw [hsj.rem_mod_h] at hm
      have h1 : (rx + fPos + sStar) % h = (Cx.b + B + 2 * D - 2) % h := by
        have hf1 : (fPos + sStar) % h = B + 2 * D - 2 := by decide
        have h2 := Nat.add_mod rx (fPos + sStar) h
        rw [hsx.rem_mod_h, hf1] at h2
        have hCxV := Cx.b_le_V
        have heq1 : rx + fPos + sStar = rx + (fPos + sStar) := by omega
        rw [heq1, h2]; pomega
      rw [h1] at hm
      have hCxV := Cx.b_le_V; have hCjV := Cj.b_le_V
      pomega
    · rw [g_normal hny] at hgy_bound
      have hym : y % h = (Cj.b + h - Cx.b + h - (D - 2)) % h := by
        have hadd : y + (rx + sStar) = rj := by
          rw [Nat.add_left_comm, ← Nat.add_assoc]; exact hrel
        have hm := mod_h_of_add_eq hadd
        rw [hsj.rem_mod_h] at hm
        have hxs : (rx + sStar) % h = (Cx.b + D - 2) % h := by
          rw [Nat.add_mod, hsx.rem_mod_h]
          have hs1 : sStar % h = D - 2 := by decide
          rw [hs1]; have := Cx.b_le_V; pomega
        rw [hm, hxs]
        have hCxV := Cx.b_le_V; have hCjV := Cj.b_le_V
        pomega
      have hCxV := Cx.b_le_V; have hCjV := Cj.b_le_V
      pomega
  | qxy C H J hCH hJH hJ16 he =>
    rw [he] at hrel hs_lt_cT
    have hH16 : H % 16 = 0 := by rcases hCH with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> decide
    have hvltH : vJ J < H := vJ_lt hJ16 hH16 hJH
    have hvpos := vJ_pos J
    have hvN : vJ J < N := by rcases hCH with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> pomega
    have hCQ : Col.Q.nu ≤ C.nu := by rcases hCH with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp [Col.nu]
    have hC_ge_Q : Col.Q.c ≤ C.c := by
      rcases hCH with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
      · exact Nat.le_refl _
      · exact Nat.le_of_lt (Col.c_lt_of_nu_lt (by simp [Col.nu]))
      · exact Nat.le_of_lt (Col.c_lt_of_nu_lt (by simp [Col.nu]))
    have hQ0 := Col.Q.c_ge_P0
    have hC0 := C.c_ge_P0
    have hCj_ge_C : C.nu ≤ Cj.nu ∧ rj = Cj.c := by
      have hrj_col : rj = Cj.c := by
        rcases hsj.kind with hc | ⟨_, _, h0 | hzp⟩ | ⟨_, _, h1⟩
        · exact hc
        · simp only [isSmallExtraZero, Bool.or_eq_true, beq_iff_eq] at h0
          rcases h0 with ((rfl | rfl) | rfl) | rfl <;> pomega
        · rcases (isZPos_iff rj).mp hzp with ⟨i, k, hik, rfl⟩
          have h1 := (zPos_bounds hik).2
          have hgap := Col.c_gap (C₁ := Col.P i) (C₂ := Col.Q) (by simp [Col.nu]; omega)
          pomega
        · simp only [isSmallExtraOne, Bool.or_eq_true, beq_iff_eq] at h1
          rcases h1 with (rfl | rfl) | rfl <;> pomega
      refine ⟨?_, hrj_col⟩
      rw [hrj_col] at hrel
      by_cases hlt : Cj.nu < C.nu
      · have := Col.c_gap hlt; pomega
      · omega
    rcases hCj_ge_C with ⟨hnu_le, hrj_col⟩
    rw [hrj_col] at hrel
    have hCj_ge_C_c : C.c ≤ Cj.c := by
      by_cases heq' : C.nu = Cj.nu
      · rw [Col.nu_inj heq']; exact Nat.le_refl _
      · exact Nat.le_of_lt (Col.c_lt_of_nu_lt (by omega))
    have hrx_small : 900 * rx < Cj.c :=
      high_rem_lt_div_900 hsx (Nat.le_trans hCQ hnu_le) (by pomega)
    have hy_gt_f : fPos < y := by pomega
    have hny : IsNormal y := by
      rcases (low_iff y).mp hylow with rfl | rfl | hn
      · pomega
      · pomega
      · exact hn
    have hgy_mod : g y = (Cj.b + h - Cx.b + vJ J) % h := by
      rw [g_normal hny]
      have hm := mod_h_of_add_eq (x := y) (y := rx + (C.c / 2 - vJ J)) (z := Cj.c) (by omega)
      rw [Col.c_mod_h] at hm
      have hxs : (rx + (C.c / 2 - vJ J)) % h = (Cx.b + h - vJ J) % h := by
        rw [Nat.add_mod, hsx.rem_mod_h, SCase.mod_h_qxy hCH hJH hJ16]
        have := Cx.b_le_V; pomega
      rw [hm, hxs]
      have hCxV := Cx.b_le_V; have hCjV := Cj.b_le_V; pomega
    have hCj_ge_33 : 33 ≤ Cj.nu := by
      have hQ33 : Col.Q.nu = 33 := rfl
      omega
    have hCx_lt_Cj : Cx.nu < Cj.nu := by
      rcases hsx.kind with rfl | ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩
      · exact Col.nu_lt_of_c_lt (by pomega)
      · have : (Col.P 0).nu = 1 := rfl; omega
      · have : (Col.R 1).nu = 4 := rfl; omega
    have hCj_cases : Cj = .Q ∨ Cj = .X ∨ Cj = .Y ∨ Cj = .Z ∨ Cj = .T := by
      cases Cj with
      | P i => simp [Col.nu] at hCj_ge_33; omega
      | R i => simp [Col.nu] at hCj_ge_33; omega
      | Q => exact Or.inl rfl
      | X => exact Or.inr (Or.inl rfl)
      | Y => exact Or.inr (Or.inr (Or.inl rfl))
      | Z => exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      | T => exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
    rcases hCj_cases with rfl | rfl | rfl | rfl | rfl
    · have hHL : H = L := by
        rcases hCH with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rfl
        · simp [Col.nu] at hnu_le
        · simp [Col.nu] at hnu_le
      subst hHL
      cases Cx <;> simp [Col.nu, Col.b, Col.sigma] at hCx_lt_Cj hgy_eq hgy_mod
      · rename_i i
        rw [xor_L_fin16] at hgy_eq; pomega
      · rename_i i
        rw [xor_L_fin16] at hgy_eq; pomega
    · have hvM : vJ J < M := by
        rcases hCH with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · pomega
        · exact hvltH
        · simp [Col.nu] at hnu_le
      cases Cx <;> simp [Col.nu, Col.b, Col.sigma] at hCx_lt_Cj hgy_eq hgy_mod
      · rename_i i
        rw [xor_M_fin16] at hgy_eq; pomega
      · rename_i i
        rw [xor_M_fin16] at hgy_eq; pomega
      · have hML : M ^^^ L = M + L := by decide
        rw [hML] at hgy_eq; pomega
    · cases Cx <;> simp [Col.nu, Col.b, Col.sigma] at hCx_lt_Cj hgy_eq hgy_mod
      · rename_i i
        rw [xor_N_fin16] at hgy_eq; pomega
      · rename_i i
        rw [xor_N_fin16] at hgy_eq; pomega
      · have hNL : N ^^^ L = N + L := by decide
        rw [hNL] at hgy_eq; pomega
      · have hNM : N ^^^ M = N + M := by decide
        rw [hNM] at hgy_eq; pomega
    · have hv16 := vJ_mod_16 hJ16
      cases Cx <;> simp [Col.nu, Col.b, Col.sigma] at hCx_lt_Cj hgy_eq hgy_mod
      · rename_i i; rw [xor_16_fin16] at hgy_eq; pomega
      · rename_i i; rw [xor_16_fin16] at hgy_eq; pomega
      · have h16L : 16 ^^^ L = L + 16 := by decide
        rw [h16L] at hgy_eq; pomega
      · have h16M : 16 ^^^ M = M + 16 := by decide
        rw [h16M] at hgy_eq; pomega
      · have h16N : 16 ^^^ N = N + 16 := by decide
        rw [h16N] at hgy_eq; pomega
    · cases Cx <;> simp [Col.nu, Col.b, Col.sigma] at hCx_lt_Cj hgy_eq hgy_mod
      · rename_i i; have := xor_one_fin16_lt i; pomega
      · rename_i i; have := xor_one_fin16_lt i; pomega
      · have h1L : 1 ^^^ L = B := by decide
        rw [h1L] at hgy_eq; pomega
      · have h1M : 1 ^^^ M = W := by decide
        rw [h1M] at hgy_eq; pomega
      · have h1N : 1 ^^^ N = V := by decide
        rw [h1N] at hgy_eq; pomega
      · pomega
  | half w _ _ _ _ he =>
    have := p_div_two_mul; pomega
  | trigR i ell hell he =>
    have hQ := Col.Q.c_le_T; have hP1 := (Col.P 1).c_le_T
    rcases hell with rfl | rfl <;> pomega
  | trigZero C _ ell hell he =>
    have hP1 := (Col.P 1).c_le_T
    rcases hell with rfl | rfl <;> pomega
  | trigZ ell hell he =>
    have hXZ := Col.c_gap (C₁ := .X) (C₂ := .Z) (by simp [Col.nu])
    have hYZ := Col.c_gap (C₁ := .Y) (C₂ := .Z) (by simp [Col.nu])
    have hZT := Col.c_gap (C₁ := .Z) (C₂ := .T) (by simp [Col.nu])
    have hXY := Col.c_gap (C₁ := .X) (C₂ := .Y) (by simp [Col.nu])
    have hP1X := Col.c_lt_of_nu_lt (C₁ := .P 1) (C₂ := .X) (by simp [Col.nu])
    have hP10 := (Col.P 1).c_ge_P0
    have hX0 := Col.X.c_ge_P0
    have hell0 : ell = 0 := by
      rcases hell with rfl | rfl
      · rfl
      · pomega
    subst hell0
    simp only [Nat.zero_mul, Nat.zero_add] at he
    rw [he] at hrel hs_lt_cT
    have hrj_col := rem_gt_Q_imp_col hsj (by have := Col.c_gap (C₁ := .Q) (C₂ := .X) (by simp [Col.nu]); pomega)
    rw [hrj_col] at hrel
    have hCj_ZT : Cj = .Z ∨ Cj = .T := by
      have hnu : Col.Y.nu < Cj.nu := Col.nu_lt_of_c_lt (by pomega)
      cases Cj <;> simp [Col.nu] at hnu <;> first | (left; rfl) | (right; rfl) | omega
    rcases hCj_ZT with rfl | rfl
    · have hsum_xy : rx + y = (Col.P 1).c + Col.X.c := by omega
      have hrx_leX : rx ≤ Col.X.c := by
        by_cases hgt : Col.X.c < rx
        · have hcol := rem_gt_Q_imp_col hsx (by have := Col.c_lt_of_nu_lt (C₁ := .Q) (C₂ := .X) (by simp [Col.nu]); pomega)
          rw [hcol] at hgt
          have hYle : Col.Y.nu ≤ Cx.nu := by
            have hnu := Col.nu_lt_of_c_lt hgt
            cases Cx <;> simp [Col.nu] at hnu ⊢ <;> omega
          have hYc : Col.Y.c ≤ Cx.c := by
            by_cases heq' : Col.Y.nu = Cx.nu
            · rw [Col.nu_inj heq']; exact Nat.le_refl _
            · exact Nat.le_of_lt (Col.c_lt_of_nu_lt (by omega))
          rw [hcol] at hsum_xy; pomega
        · omega
      have hny : IsNormal y := by
        rcases (low_iff y).mp hylow with rfl | rfl | hn
        · pomega
        · pomega
        · exact hn
      have hgy_mod : g y = (h - Cx.b) % h := by
        rw [g_normal hny]
        have hm := mod_h_of_add_eq (x := y) (y := rx) (z := (Col.P 1).c + Col.X.c) (by omega)
        have hPX : ((Col.P 1).c + Col.X.c) % h = 0 := by rw [Nat.add_mod, Col.c_mod_h, Col.c_mod_h]; rfl
        rw [hm, hPX, hsx.rem_mod_h, Nat.zero_add]
      have hCx_leX : Cx.nu ≤ Col.X.nu := by
        rcases hsx.kind with rfl | ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩
        · by_cases hlt : Col.X.nu < Cx.nu
          · have := Col.c_lt_of_nu_lt hlt; omega
          · omega
        · simp [Col.nu]
        · simp [Col.nu]
      cases Cx <;> simp [Col.nu, Col.b, Col.sigma] at hCx_leX hgy_eq hgy_mod
      · rename_i i; rw [xor_16_fin16] at hgy_eq; pomega
      · rename_i i; rw [xor_16_fin16] at hgy_eq; pomega
      · have h16L : 16 ^^^ L = L + 16 := by decide
        rw [h16L] at hgy_eq; pomega
      · have h16M : 16 ^^^ M = M + 16 := by decide
        rw [h16M] at hgy_eq; pomega
    · have hsum_xy : rx + y = Col.T.c - Col.Z.c + (Col.P 1).c + Col.X.c := by omega
      have hrx_leZ : rx ≤ Col.Z.c := by
        by_cases hgt : Col.Z.c < rx
        · have hcol := rem_gt_Q_imp_col hsx (by have := Col.c_lt_of_nu_lt (C₁ := .Q) (C₂ := .Z) (by simp [Col.nu]); pomega)
          rw [hcol] at hgt
          have hT : Cx = .T := by
            have hnu := Col.nu_lt_of_c_lt hgt
            cases Cx <;> simp [Col.nu] at hnu <;> omega
          subst hT; rw [hcol] at hsum_xy; pomega
        · omega
      have hny : IsNormal y := by
        rcases (low_iff y).mp hylow with rfl | rfl | hn
        · pomega
        · pomega
        · exact hn
      have hgy_mod : g y = (N - M + h - Cx.b) % h := by
        rw [g_normal hny]
        have hm := mod_h_of_add_eq (x := y) (y := rx + (Col.Z.c - (Col.P 1).c - Col.X.c)) (z := Col.T.c) (by omega)
        rw [Col.c_mod_h] at hm
        have hTb : Col.T.b = V := rfl
        rw [hTb] at hm
        have hxs : (rx + (Col.Z.c - (Col.P 1).c - Col.X.c)) % h = (Cx.b + W) % h := by
          rw [Nat.add_mod, hsx.rem_mod_h]
          have hsz := SCase.mod_h_trigZ 0
          simp only [Nat.zero_mul, Nat.zero_add] at hsz
          rw [hsz]
        rw [hm, hxs]
        have hCxV := Cx.b_le_V; pomega
      have hCx_leZ : Cx.nu ≤ Col.Z.nu := by
        rcases hsx.kind with rfl | ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩
        · by_cases hlt : Col.Z.nu < Cx.nu
          · have := Col.c_lt_of_nu_lt hlt; omega
          · omega
        · simp [Col.nu]
        · simp [Col.nu]
      cases Cx <;> simp [Col.nu, Col.b, Col.sigma] at hCx_leZ hgy_eq hgy_mod
      · rename_i i; have := xor_one_fin16_lt i; pomega
      · rename_i i; have := xor_one_fin16_lt i; pomega
      · have h1L : 1 ^^^ L = B := by decide
        rw [h1L] at hgy_eq; pomega
      · have h1M : 1 ^^^ M = W := by decide
        rw [h1M] at hgy_eq; pomega
      · have h1N : 1 ^^^ N = V := by decide
        rw [h1N] at hgy_eq; pomega
      · pomega
  | trigT ell hell he =>
    have hYT := Col.c_gap (C₁ := .Y) (C₂ := .T) (by simp [Col.nu])
    have hZT := Col.c_gap (C₁ := .Z) (C₂ := .T) (by simp [Col.nu])
    have hYZ := Col.c_gap (C₁ := .Y) (C₂ := .Z) (by simp [Col.nu])
    have hP1Y := Col.c_lt_of_nu_lt (C₁ := .P 1) (C₂ := .Y) (by simp [Col.nu])
    have hP10 := (Col.P 1).c_ge_P0
    have hY0 := Col.Y.c_ge_P0
    have hell0 : ell = 0 := by
      rcases hell with rfl | rfl
      · rfl
      · pomega
    subst hell0
    simp only [Nat.zero_mul, Nat.zero_add] at he
    rw [he] at hrel hs_lt_cT
    have hrj_col := rem_gt_Q_imp_col hsj (by have := Col.c_lt_of_nu_lt (C₁ := .Q) (C₂ := .Y) (by simp [Col.nu]); pomega)
    rw [hrj_col] at hrel
    have hCjT : Cj = .T := by
      have hnu : Col.Z.nu < Cj.nu := Col.nu_lt_of_c_lt (by pomega)
      cases Cj <;> simp [Col.nu] at hnu <;> first | rfl | omega
    subst hCjT
    have hsum_xy : rx + y = (Col.P 1).c + Col.Y.c := by omega
    have hrx_leY : rx ≤ Col.Y.c := by
      by_cases hgt : Col.Y.c < rx
      · have hcol := rem_gt_Q_imp_col hsx (by have := Col.c_lt_of_nu_lt (C₁ := .Q) (C₂ := .Y) (by simp [Col.nu]); pomega)
        rw [hcol] at hgt
        have hZle : Col.Z.nu ≤ Cx.nu := by
          have hnu := Col.nu_lt_of_c_lt hgt
          cases Cx <;> simp [Col.nu] at hnu ⊢ <;> omega
        have hZc : Col.Z.c ≤ Cx.c := by
          by_cases heq' : Col.Z.nu = Cx.nu
          · rw [Col.nu_inj heq']; exact Nat.le_refl _
          · exact Nat.le_of_lt (Col.c_lt_of_nu_lt (by omega))
        rw [hcol] at hsum_xy; pomega
      · omega
    have hny : IsNormal y := by
      rcases (low_iff y).mp hylow with rfl | rfl | hn
      · pomega
      · pomega
      · exact hn
    have hgy_mod : g y = (h - Cx.b) % h := by
      rw [g_normal hny]
      have hm := mod_h_of_add_eq (x := y) (y := rx) (z := (Col.P 1).c + Col.Y.c) (by omega)
      have hPY : ((Col.P 1).c + Col.Y.c) % h = 0 := by rw [Nat.add_mod, Col.c_mod_h, Col.c_mod_h]; rfl
      rw [hm, hPY, hsx.rem_mod_h, Nat.zero_add]
    have hCx_leY : Cx.nu ≤ Col.Y.nu := by
      rcases hsx.kind with rfl | ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩
      · by_cases hlt : Col.Y.nu < Cx.nu
        · have := Col.c_lt_of_nu_lt hlt; omega
        · omega
      · simp [Col.nu]
      · simp [Col.nu]
    cases Cx with
    | P i =>
      simp only [Col.b, Col.sigma] at hgy_eq hgy_mod
      have h0 : 1 ^^^ i.val = 0 := by pomega
      have hi1 : i = 1 := Fin.ext ((xor_eq_zero_iff 1 i.val).mp h0).symm
      subst hi1
      -- `Cx = P 1` has no layer-0 extra copies, so `rx = (Col.P 1).c`, hence `y = Col.Y.c`!
      have hrx_P1 : rx = (Col.P 1).c := hsx.non_extra_col_imp_col (by decide) (by decide)
      have hy_Y : y = Col.Y.c + 0 * p := by omega
      have hnone := (findCol_eq_none_iff y).mp hny.2.2.2.2.2
      exact hnone .Y 0 hy_Y
    | R i =>
      simp only [Col.b, Col.sigma] at hgy_eq hgy_mod
      have := xor_one_fin16_lt i; pomega
    | Q =>
      simp only [Col.b, Col.sigma] at hgy_eq hgy_mod
      have h1L : 1 ^^^ L = B := by decide
      rw [h1L] at hgy_eq; pomega
    | X =>
      simp only [Col.b, Col.sigma] at hgy_eq hgy_mod
      have h1M : 1 ^^^ M = W := by decide
      rw [h1M] at hgy_eq; pomega
    | Y =>
      simp only [Col.b, Col.sigma] at hgy_eq hgy_mod
      have h1N : 1 ^^^ N = V := by decide
      rw [h1N] at hgy_eq; pomega
    | Z => simp [Col.nu] at hCx_leY
    | T => simp [Col.nu] at hCx_leY

/-! ## Combined split theorem (Sections 3.3–3.5) -/

/-- No split move `x + y + s = j` (`s ∈ S`) can produce the target value `g j`. -/
theorem no_split_target (j s x y : Nat) (hs : inS s = true) (hsum : x + y + s = j) :
    g x ^^^ g y ≠ g j := by
  by_cases hjlow : g j < h
  · exact no_split_low_target hs hsum hjlow
  · rcases (high_iff j).mp (by omega) with ⟨lj, rj, Cj, hsj⟩
    by_cases hxlow : g x < h
    · by_cases hylow : g y < h
      · -- Both `x` and `y` low, so `g x ^^^ g y < h ≤ g j`.
        intro heq
        have hlt : g x ^^^ g y < h := by
          rw [h_eq_pow]; exact Nat.xor_lt_two_pow (by rw [← h_eq_pow]; exact hxlow) (by rw [← h_eq_pow]; exact hylow)
        have hge := hsj.g_ge_h
        omega
      · rcases (high_iff y).mp (by omega) with ⟨ly, ry, Cy, hsy⟩
        rw [Nat.xor_comm]
        exact no_split_high_low_target hs (by omega) hsy hxlow hsj
    · rcases (high_iff x).mp (by omega) with ⟨lx, rx, Cx, hsx⟩
      by_cases hylow : g y < h
      · exact no_split_high_low_target hs hsum hsx hylow hsj
      · rcases (high_iff y).mp (by omega) with ⟨ly, ry, Cy, hsy⟩
        exact no_split_high_high_target hs hsum hsx hsy hsj

end Octal.NoTarget
