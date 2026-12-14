import Octal.NoTarget

/-!
# Section 4: Every Smaller Value Is an Option

This module formalizes Section 4 of `COUNTEREXAMPLE.md`:
* Section 4.1: Normal low values above `10h`, the entire prefix `0 ≤ j ≤ 10h`, and `z_{ij}`
* Section 4.2: Each column's own residue `b_C`
* Section 4.3: All values `h(i+1) + t` from earlier layers `0 ≤ i < n`
* Section 4.4: Smaller labels `h(n+1) + t` (`0 ≤ t < σ_C`) in the current layer
* Combined theorem `all_smaller_have_option`
-/

namespace Octal.AllSmaller

open Octal.Bitwise
open Octal.Params
open Octal.Residues

/-- Predicate saying `t` is achieved by a legal take-all, subtraction, or split move from `j`. -/
def HasOption (j t : Nat) : Prop :=
  (t = 0 ∧ inE j = true) ∨
  (∃ u, inU u = true ∧ u ≤ j ∧ g (j - u) = t) ∨
  (∃ s x y, inS s = true ∧ x + y + s = j ∧ g x ^^^ g y = t)

/-! ## Helper lemmas for membership in `E`, `U`, `S` and normality -/

theorem inU_short1 {u : Nat} (h1 : 1 ≤ u) (h2 : u ≤ h - 1) : inU u = true := by
  unfold inU
  simp only [Bool.or_eq_true, decide_eq_true_eq]
  left; left; left; left; left; left; left; exact ⟨h1, h2⟩

theorem inU_short2 {u : Nat} (h1 : h + 1 ≤ u) (h2 : u ≤ 2 * h - 1) (hne : u ≠ h + D) :
    inU u = true := by
  unfold inU
  simp only [Bool.or_eq_true, decide_eq_true_eq]
  left; left; left; left; left; left; right; exact ⟨h1, h2, hne⟩

theorem inU_short3 {u : Nat} (h1 : 3 * h + 1 ≤ u) (h2 : u ≤ 4 * h - 1) (hne : u ≠ 4 * h - B) :
    inU u = true := by
  unfold inU
  simp only [Bool.or_eq_true, decide_eq_true_eq]
  left; left; left; left; left; right; exact ⟨h1, h2, hne⟩

theorem inU_short5 : inU (5 * h + D) = true := by
  unfold inU
  simp only [Bool.or_eq_true, beq_iff_eq]
  left; left; left; left; right; trivial

theorem inU_diffRP {i j : Fin 16} (hji : j.val < i.val) :
    inU ((Col.R i).c - (Col.P j).c) = true := by
  unfold inU
  simp only [Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
  left; left; left; right
  exact ⟨i, mem_allFin16 i, j, mem_allFin16 j, hji, Or.inl rfl⟩

theorem inU_diffPR {i j : Fin 16} (hji : j.val < i.val) :
    inU ((Col.P i).c - (Col.R j).c) = true := by
  unfold inU
  simp only [Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
  left; left; left; right
  exact ⟨i, mem_allFin16 i, j, mem_allFin16 j, hji, Or.inr rfl⟩

theorem inU_diffZP (j : Fin 16) : inU (Col.Z.c - (Col.P j).c) = true := by
  unfold inU
  simp only [Bool.or_eq_true, List.any_eq_true, beq_iff_eq]
  left; left; right
  exact ⟨j, mem_allFin16 j, rfl⟩

theorem inU_diffTP0 : inU (Col.T.c - (Col.P 0).c) = true := by
  unfold inU
  simp only [Bool.or_eq_true, beq_iff_eq]
  left; right; trivial

theorem inU_diffRf (i : Fin 16) : inU ((Col.R i).c - fPos) = true := by
  unfold inU
  simp only [Bool.or_eq_true, List.any_eq_true, beq_iff_eq]
  right
  exact ⟨i, mem_allFin16 i, Or.inl rfl⟩

theorem inU_diffRpf (i : Fin 16) : inU ((Col.R i).c + p - fPos) = true := by
  unfold inU
  simp only [Bool.or_eq_true, List.any_eq_true, beq_iff_eq]
  right
  exact ⟨i, mem_allFin16 i, Or.inr rfl⟩

theorem inS_star : inS sStar = true := by
  unfold inS
  simp only [Bool.or_eq_true, beq_iff_eq]
  left; left; left; left; left; left; left; left; trivial

theorem inS_half {w : Nat} (hw1 : 1 ≤ w) (hw2 : w < h) (hwodd : w % 2 = 1)
    (hnotF : inFPrime w = false) : inS (p / 2 + w) = true := by
  unfold inS
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true']
  left; left; left; left; right
  have hsub : p / 2 + w - p / 2 = w := by omega
  rw [hsub]
  exact ⟨⟨by omega, by omega, hwodd⟩, hnotF⟩

theorem inS_trigR (i : Fin 16) {ell : Nat} (hell : ell = 2 ∨ ell = 3) :
    inS (ell * p + (Col.R i).c - (Col.P 1).c - Col.Q.c) = true := by
  unfold inS
  simp only [Bool.or_eq_true, List.any_eq_true, beq_iff_eq]
  left; left; left; right
  refine ⟨i, mem_allFin16 i, ?_⟩
  rcases hell with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem inS_trigZero {C : Col} (hb : C.b = 0) {ell : Nat} (hell : ell = 2 ∨ ell = 3) :
    inS (ell * p + C.c - (Col.P 1).c - Col.T.c) = true := by
  unfold inS
  simp only [Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, beq_iff_eq]
  left; left; right
  refine ⟨C, C.mem_all, hb, ?_⟩
  rcases hell with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem inS_trigZ {ell : Nat} (hell : ell = 0 ∨ ell = 1) :
    inS (ell * p + Col.Z.c - (Col.P 1).c - Col.X.c) = true := by
  unfold inS
  simp only [Bool.or_eq_true, beq_iff_eq]
  left; right
  rcases hell with rfl | rfl
  · left; simp only [Nat.zero_mul, Nat.zero_add]
  · right; simp only [Nat.one_mul]

theorem inS_trigT {ell : Nat} (hell : ell = 0 ∨ ell = 1) :
    inS (ell * p + Col.T.c - (Col.P 1).c - Col.Y.c) = true := by
  unfold inS
  simp only [Bool.or_eq_true, beq_iff_eq]
  right
  rcases hell with rfl | rfl
  · left; simp only [Nat.zero_mul, Nat.zero_add]
  · right; simp only [Nat.one_mul]

/-- Any position `j ≤ 10 * h` other than the 9 explicit special points is normal. -/
theorem normal_of_le_10h {j : Nat} (hle : j ≤ 10 * h)
    (he : j ≠ ePos) (hf : j ≠ fPos)
    (h1 : j ≠ h) (h2 : j ≠ 2 * h) (h3 : j ≠ 3 * h) (h4 : j ≠ 4 * h)
    (hb3 : j ≠ 3 * h + B) (hb4 : j ≠ 4 * h + B) (hb6 : j ≠ 6 * h + B) :
    IsNormal j := by
  refine ⟨he, hf, ?_, ?_, ?_, ?_⟩
  · simp [isSmallExtraZero, h1, h2, h3, h4]
  · cases hz : isZPos j with
    | false => rfl
    | true =>
      rcases (isZPos_iff j).mp hz with ⟨i, k, hik, rfl⟩
      have := zPos_gt_10h hik; pomega
  · simp [isSmallExtraOne, hb3, hb4, hb6]
  · rw [findCol_eq_none_iff]
    intro C n
    exact (col_ne_small hle).symm

/-- Any high position strictly above `9 * h` is actually strictly above `10 * h`. -/
theorem gt_9h_imp_gt_10h {j layer rem : Nat} {C : Col}
    (hs : HighSpec j layer rem C) (hgt : 9 * h < j) : 10 * h < j := by
  rcases hs.kind with rfl | ⟨rfl, _, h0 | hzp⟩ | ⟨rfl, _, h1⟩
  · have := C.c_gt_10h; rw [hs.eq_pos]; pomega
  · simp only [isSmallExtraZero, Bool.or_eq_true, beq_iff_eq] at h0
    rw [hs.eq_pos] at hgt
    rcases h0 with ((rfl | rfl) | rfl) | rfl <;> pomega
  · rcases (isZPos_iff rem).mp hzp with ⟨i, k, hik, rfl⟩
    have := zPos_gt_10h hik; rw [hs.eq_pos]; pomega
  · simp only [isSmallExtraOne, Bool.or_eq_true, beq_iff_eq] at h1
    rw [hs.eq_pos] at hgt
    rcases h1 with (rfl | rfl) | rfl <;> pomega

/-! ## Section 4.1: Normal low values above `10h`, prefix `0 ≤ j ≤ 10h`, and `z_{ij}` -/

/-- Section 4.1 (first paragraph): for `j > 10h`, every `t < h` with `t ≠ j % h` is an option. -/
theorem smaller_gt_10h_diff_mod {j t : Nat} (hj : 10 * h < j) (ht : t < h) (hne : t ≠ j % h) :
    HasOption j t := by
  let d := (j % h + h - t) % h
  have hd1 : 1 ≤ d := by dsimp only [d]; pomega
  have hd2 : d ≤ h - 1 := by dsimp only [d]; pomega
  have hsub_gt9 : 9 * h < j - d := by pomega
  have hsub_mod : (j - d) % h = t := by
    rw [mod_h_sub_of_le (by pomega)]
    dsimp only [d]; pomega
  rcases classify_pos (j - d) with he | hf | hn | ⟨l, r, C, hs⟩
  · pomega
  · pomega
  · -- `j - d` is normal: subtract `d ∈ [1, h-1] ⊂ U`.
    right; left
    exact ⟨d, inU_short1 hd1 hd2, by pomega, by rw [g_normal hn, hsub_mod]⟩
  · -- `j - d` is high (hence `> 10h` and `≥ 1000h`): use backup step `h + d` or `3h + D`.
    have hgt10 : 10 * h < j - d := gt_9h_imp_gt_10h hs hsub_gt9
    have hgeP0 : (Col.P 0).c ≤ j - d := hs.gt_10h_imp_ge_P0 hgt10
    have hP0 := Col.c_P0_eq
    by_cases hdD : d = D
    · -- Use `3 * h + D ∈ U`:
      right; left
      refine ⟨3 * h + D, inU_short3 (by pomega) (by pomega) (by pomega), by pomega, ?_⟩
      have hsub_eq : j - (3 * h + D) = (j - d) - 3 * h := by pomega
      rw [hsub_eq]
      have hn' : IsNormal ((j - d) - 3 * h) :=
        normal_sub_of_high_gt_10h hs hgt10 (by pomega) (by pomega)
      rw [g_normal hn', mod_h_sub_of_le (by pomega), hsub_mod]
      have h3m : (3 * h) % h = 0 := by decide
      rw [h3m]; pomega
    · -- Use `h + d ∈ U`:
      right; left
      refine ⟨h + d, inU_short2 (by pomega) (by pomega) (by pomega), by pomega, ?_⟩
      have hsub_eq : j - (h + d) = (j - d) - h := by pomega
      rw [hsub_eq]
      have hn' : IsNormal ((j - d) - h) :=
        normal_sub_of_high_gt_10h hs hgt10 (by pomega) (by pomega)
      rw [g_normal hn', mod_h_sub_of_le (by pomega), hsub_mod]
      have h1m : h % h = 0 := by decide
      rw [h1m]; pomega

/-- Section 4.1: every `j ≤ 10h` and `t < g j` has an option. -/
theorem smaller_le_10h {j t : Nat} (hj : j ≤ 10 * h) (ht : t < g j) : HasOption j t := by
  -- Case 1: `t = 0` → take-all (`inE j = true`).
  by_cases ht0 : t = 0
  · subst ht0
    left
    refine ⟨rfl, ?_⟩
    have h0 : j ≠ 0 := by
      intro hEq; subst hEq
      have hn0 : IsNormal 0 := normal_of_le_10h (by pomega) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      rw [g_normal hn0] at ht; pomega
    have he : j ≠ ePos := by intro hEq; subst hEq; rw [g_ePos] at ht; omega
    have h5 : j ≠ 5 * h := by
      intro hEq; subst hEq
      have hn : IsNormal (5 * h) := normal_of_le_10h (by pomega) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      rw [g_normal hn] at ht; pomega
    have h6 : j ≠ 6 * h := by
      intro hEq; subst hEq
      have hn : IsNormal (6 * h) := normal_of_le_10h (by pomega) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      rw [g_normal hn] at ht; pomega
    have h7 : j ≠ 7 * h := by
      intro hEq; subst hEq
      have hn : IsNormal (7 * h) := normal_of_le_10h (by pomega) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      rw [g_normal hn] at ht; pomega
    have h8 : j ≠ 8 * h := by
      intro hEq; subst hEq
      have hn : IsNormal (8 * h) := normal_of_le_10h (by pomega) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      rw [g_normal hn] at ht; pomega
    have h9 : j ≠ 9 * h := by
      intro hEq; subst hEq
      have hn : IsNormal (9 * h) := normal_of_le_10h (by pomega) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      rw [g_normal hn] at ht; pomega
    have h10 : j ≠ 10 * h := by
      intro hEq; subst hEq
      have hn : IsNormal (10 * h) := normal_of_le_10h (by pomega) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      rw [g_normal hn] at ht; pomega
    unfold inE
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne]
    left
    exact ⟨⟨⟨⟨⟨⟨⟨⟨hj, h0⟩, he⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩
  -- Now `t ≥ 1`. Split on `t < j % h` vs `j % h ≤ t`.
  by_cases htr : t < j % h
  · -- Same-block predecessor `j₀ = j - d` where `d = j % h - t ∈ [1, h - 1]`.
    let d := j % h - t
    have hd1 : 1 ≤ d := by dsimp only [d]; omega
    have hd2 : d ≤ h - 1 := by dsimp only [d]; pomega
    have hdj : d ≤ j := by
      have := Nat.div_add_mod j h; dsimp only [d]; pomega
    let j0 := j - d
    have hj0_le : j0 ≤ 10 * h := by dsimp only [j0]; omega
    have hj0_mod : j0 % h = t := by
      dsimp only [j0, d]
      have hdm := Nat.div_add_mod j h
      pomega
    have hj0_div : j0 / h = j / h := by
      dsimp only [j0, d]
      have hdm := Nat.div_add_mod j h
      pomega
    -- Check the 5 possible non-normal values of `j0` (since `j0 % h = t ≥ 1`, not a multiple of `h`):
    by_cases h_f : j0 = fPos
    · -- Predecessor is `f` (`q = 2`, `t = B + D`).
      have ht_eq : t = B + D := by
        have : j0 % h = B + D := by rw [h_f]; decide
        omega
      by_cases hdD : d = D
      · -- `j = 2h + B + 2D`: split with `sStar`, `x = 1`, `y = B + D + 1`.
        right; right
        refine ⟨sStar, 1, B + D + 1, inS_star, ?_, ?_⟩
        · dsimp only [j0, d] at h_f hdD; pomega
        · have hn1 : IsNormal 1 := normal_of_le_10h (by pomega) (by decide) (by decide)
            (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          have hn2 : IsNormal (B + D + 1) := normal_of_le_10h (by pomega) (by decide) (by decide)
            (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          rw [g_normal hn1, g_normal hn2, ht_eq]
          decide
      · -- `d ≠ D`: subtract `h + d ∈ U`, landing on `h + B + D` (normal).
        right; left
        refine ⟨h + d, inU_short2 (by pomega) (by pomega) (by pomega), ?_, ?_⟩
        · dsimp only [j0] at h_f; pomega
        · have hland : j - (h + d) = h + B + D := by dsimp only [j0] at h_f; pomega
          rw [hland]
          have hn : IsNormal (h + B + D) := normal_of_le_10h (by pomega) (by decide) (by decide)
            (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          rw [g_normal hn, ht_eq]; decide
    · by_cases h_e : j0 = ePos
      · -- Predecessor is `e` (`q = 2`, `t = B`).
        have ht_eq : t = B := by
          have : j0 % h = B := by rw [h_e]; decide
          omega
        by_cases hdD : d = D
        · -- Then `j = fPos`, contradicting `t = B < g fPos = B`.
          have hjf : j = fPos := by dsimp only [j0] at h_e; pomega
          rw [hjf, g_fPos, ht_eq] at ht; omega
        · -- Subtract `h + d ∈ U`, landing on `h + B` (normal).
          right; left
          refine ⟨h + d, inU_short2 (by pomega) (by pomega) (by pomega), ?_, ?_⟩
          · dsimp only [j0] at h_e; pomega
          · have hland : j - (h + d) = h + B := by dsimp only [j0] at h_e; pomega
            rw [hland]
            have hn : IsNormal (h + B) := normal_of_le_10h (by pomega) (by decide) (by decide)
              (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            rw [g_normal hn, ht_eq]; decide
      · by_cases h_3b : j0 = 3 * h + B
        · -- Block 3: use `3 * h + d ∈ U` (`d < h - B`), landing on `B`.
          have ht_eq : t = B := by
            have : j0 % h = B := by rw [h_3b]; decide
            omega
          have hd_lt : d < h - B := by dsimp only [d]; pomega
          right; left
          refine ⟨3 * h + d, inU_short3 (by pomega) (by pomega) (by pomega), ?_, ?_⟩
          · dsimp only [j0] at h_3b; pomega
          · have hland : j - (3 * h + d) = B := by dsimp only [j0] at h_3b; pomega
            rw [hland]
            have hn : IsNormal B := normal_of_le_10h (by pomega) (by decide) (by decide)
              (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            rw [g_normal hn, ht_eq]; decide
        · by_cases h_4b : j0 = 4 * h + B
          · -- Block 4: use `3 * h + d ∈ U`, landing on `h + B`.
            have ht_eq : t = B := by
              have : j0 % h = B := by rw [h_4b]; decide
              omega
            have hd_lt : d < h - B := by dsimp only [d]; pomega
            right; left
            refine ⟨3 * h + d, inU_short3 (by pomega) (by pomega) (by pomega), ?_, ?_⟩
            · dsimp only [j0] at h_4b; pomega
            · have hland : j - (3 * h + d) = h + B := by dsimp only [j0] at h_4b; pomega
              rw [hland]
              have hn : IsNormal (h + B) := normal_of_le_10h (by pomega) (by decide) (by decide)
                (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
              rw [g_normal hn, ht_eq]; decide
          · by_cases h_6b : j0 = 6 * h + B
            · -- Block 6: use `h + d` if `d ≠ D`, else `5h + D`.
              have ht_eq : t = B := by
                have : j0 % h = B := by rw [h_6b]; decide
                omega
              by_cases hdD : d = D
              · right; left
                refine ⟨5 * h + D, inU_short5, ?_, ?_⟩
                · dsimp only [j0] at h_6b; pomega
                · have hland : j - (5 * h + D) = h + B := by dsimp only [j0] at h_6b; pomega
                  rw [hland]
                  have hn : IsNormal (h + B) := normal_of_le_10h (by pomega) (by decide) (by decide)
                    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                  rw [g_normal hn, ht_eq]; decide
              · right; left
                refine ⟨h + d, inU_short2 (by pomega) (by pomega) (by pomega), ?_, ?_⟩
                · dsimp only [j0] at h_6b; pomega
                · have hland : j - (h + d) = 5 * h + B := by dsimp only [j0] at h_6b; pomega
                  rw [hland]
                  have hn : IsNormal (5 * h + B) := normal_of_le_10h (by pomega) (by decide) (by decide)
                    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                  rw [g_normal hn, ht_eq]; decide
            · -- Otherwise `j0` is normal: subtract `d ∈ [1, h - 1] ⊂ U`.
              have hn0 : IsNormal j0 := normal_of_le_10h hj0_le h_e h_f
                (by intro hEq; rw [hEq] at hj0_mod; pomega)
                (by intro hEq; rw [hEq] at hj0_mod; pomega)
                (by intro hEq; rw [hEq] at hj0_mod; pomega)
                (by intro hEq; rw [hEq] at hj0_mod; pomega)
                h_3b h_4b h_6b
              right; left
              exact ⟨d, inU_short1 hd1 hd2, hdj, by change g j0 = t; rw [g_normal hn0, hj0_mod]⟩
  · -- Case 2: `j % h ≤ t < g j` (with `t ≥ 1`). Then `j` must be one of the 7 small extra high positions!
    have h7 : j = h ∨ j = 2 * h ∨ j = 3 * h ∨ j = 4 * h ∨
        j = 3 * h + B ∨ j = 4 * h + B ∨ j = 6 * h + B := by
      rcases classify_pos j with rfl | rfl | hn | ⟨l, r, C, hs⟩
      · rw [g_ePos] at ht; omega
      · rw [g_fPos] at ht; pomega
      · rw [g_normal hn] at ht; omega
      · rcases hs.kind with rfl | ⟨rfl, _, h0 | hzp⟩ | ⟨rfl, _, h1⟩
        · have := C.c_gt_10h; rw [hs.eq_pos] at hj; pomega
        · simp only [isSmallExtraZero, Bool.or_eq_true, beq_iff_eq] at h0
          rw [hs.eq_pos]; simp only [Nat.zero_mul, Nat.zero_add]
          rcases h0 with ((rfl | rfl) | rfl) | rfl
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr (Or.inl rfl))
          · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
        · rcases (isZPos_iff r).mp hzp with ⟨i, k, hik, rfl⟩
          have := zPos_gt_10h hik; rw [hs.eq_pos] at hj; pomega
        · simp only [isSmallExtraOne, Bool.or_eq_true, beq_iff_eq] at h1
          rw [hs.eq_pos]; simp only [Nat.zero_mul, Nat.zero_add]
          rcases h1 with (rfl | rfl) | rfl
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))
    rcases h7 with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · -- `j = h`, `g h = h`, `1 ≤ t < h`
      have hgh : g h = h := g_smallExtraZero (by decide)
      rw [hgh] at ht
      right; left
      refine ⟨h - t, inU_short1 (by pomega) (by pomega), by pomega, ?_⟩
      have hland : h - (h - t) = t := by pomega
      rw [hland]
      have hn : IsNormal t := normal_of_le_10h (by pomega) (by pomega) (by pomega)
        (by pomega) (by pomega) (by pomega) (by pomega) (by pomega) (by pomega) (by pomega)
      rw [g_normal hn]; pomega
    · -- `j = 2 * h`, `g (2*h) = h`, `1 ≤ t < h`
      have hg2 : g (2 * h) = h := g_smallExtraZero (by decide)
      rw [hg2] at ht
      right; left
      refine ⟨h - t, inU_short1 (by pomega) (by pomega), by pomega, ?_⟩
      have hland : 2 * h - (h - t) = h + t := by pomega
      rw [hland]
      have hn : IsNormal (h + t) := normal_of_le_10h (by pomega) (by pomega) (by pomega)
        (by pomega) (by pomega) (by pomega) (by pomega) (by pomega) (by pomega) (by pomega)
      rw [g_normal hn]; pomega
    · -- `j = 3 * h`, `g (3*h) = h`, `1 ≤ t < h`
      have hg3 : g (3 * h) = h := g_smallExtraZero (by decide)
      rw [hg3] at ht
      by_cases htB : t = B
      · subst htB
        right; left
        refine ⟨h - B - D, inU_short1 (by decide) (by decide), by decide, ?_⟩
        have hland : 3 * h - (h - B - D) = fPos := by decide
        rw [hland, g_fPos]
      · by_cases htBD : t = B + D
        · subst htBD
          right; left
          refine ⟨2 * h - B - D, inU_short2 (by decide) (by decide) (by decide), by decide, ?_⟩
          have hland : 3 * h - (2 * h - B - D) = h + B + D := by decide
          rw [hland]
          have hn : IsNormal (h + B + D) := normal_of_le_10h (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          rw [g_normal hn]; decide
        · right; left
          refine ⟨h - t, inU_short1 (by pomega) (by pomega), by pomega, ?_⟩
          have hland : 3 * h - (h - t) = 2 * h + t := by pomega
          rw [hland]
          have hn : IsNormal (2 * h + t) := normal_of_le_10h (by pomega) (by pomega) (by pomega)
            (by pomega) (by pomega) (by pomega) (by pomega) (by pomega) (by pomega) (by pomega)
          rw [g_normal hn]; pomega
    · -- `j = 4 * h`, `g (4*h) = h`, `1 ≤ t < h`
      have hg4 : g (4 * h) = h := g_smallExtraZero (by decide)
      rw [hg4] at ht
      by_cases htB : t = B
      · subst htB
        right; left
        refine ⟨2 * h - B - D, inU_short2 (by decide) (by decide) (by decide), by decide, ?_⟩
        have hland : 4 * h - (2 * h - B - D) = fPos := by decide
        rw [hland, g_fPos]
      · right; left
        refine ⟨h - t, inU_short1 (by pomega) (by pomega), by pomega, ?_⟩
        have hland : 4 * h - (h - t) = 3 * h + t := by pomega
        rw [hland]
        have hn : IsNormal (3 * h + t) := normal_of_le_10h (by pomega) (by pomega) (by pomega)
          (by pomega) (by pomega) (by pomega) (by pomega) (by pomega) (by pomega) (by pomega)
        rw [g_normal hn]; pomega
    · -- `j = 3 * h + B`, `g = h + 1`, `B ≤ t ≤ h`
      have hg3b : g (3 * h + B) = h + 1 := g_smallExtraOne (by decide)
      rw [hg3b] at ht
      have hB_le : B ≤ t := by pomega
      by_cases htB : t = B
      · subst htB
        right; left
        refine ⟨h - D, inU_short1 (by decide) (by decide), by decide, ?_⟩
        have hland : 3 * h + B - (h - D) = fPos := by decide
        rw [hland, g_fPos]
      · by_cases hth : t = h
        · subst hth
          right; left
          refine ⟨B, inU_short1 (by decide) (by decide), by decide, ?_⟩
          have hland : 3 * h + B - B = 3 * h := by decide
          rw [hland]; exact g_smallExtraZero (by decide)
        · by_cases htBD : t = B + D
          · subst htBD
            right; left
            refine ⟨2 * h - D, inU_short2 (by decide) (by decide) (by decide), by decide, ?_⟩
            have hland : 3 * h + B - (2 * h - D) = h + B + D := by decide
            rw [hland]
            have hn : IsNormal (h + B + D) := normal_of_le_10h (by decide) (by decide) (by decide)
              (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            rw [g_normal hn]; decide
          · right; left
            refine ⟨h + B - t, inU_short1 (by pomega) (by pomega), by pomega, ?_⟩
            have hland : 3 * h + B - (h + B - t) = 2 * h + t := by pomega
            rw [hland]
            have hn : IsNormal (2 * h + t) := normal_of_le_10h (by pomega) (by pomega) (by pomega)
              (by pomega) (by pomega) (by pomega) (by pomega) (by pomega) (by pomega) (by pomega)
            rw [g_normal hn]; pomega
    · -- `j = 4 * h + B`, `g = h + 1`, `B ≤ t ≤ h`
      have hg4b : g (4 * h + B) = h + 1 := g_smallExtraOne (by decide)
      rw [hg4b] at ht
      have hB_le : B ≤ t := by pomega
      by_cases htB : t = B
      · subst htB
        right; left
        refine ⟨2 * h - D, inU_short2 (by decide) (by decide) (by decide), by decide, ?_⟩
        have hland : 4 * h + B - (2 * h - D) = fPos := by decide
        rw [hland, g_fPos]
      · by_cases hth : t = h
        · subst hth
          right; left
          refine ⟨B, inU_short1 (by decide) (by decide), by decide, ?_⟩
          have hland : 4 * h + B - B = 4 * h := by decide
          rw [hland]; exact g_smallExtraZero (by decide)
        · right; left
          refine ⟨h + B - t, inU_short1 (by pomega) (by pomega), by pomega, ?_⟩
          have hland : 4 * h + B - (h + B - t) = 3 * h + t := by pomega
          rw [hland]
          have hn : IsNormal (3 * h + t) := normal_of_le_10h (by pomega) (by pomega) (by pomega)
            (by pomega) (by pomega) (by pomega) (by pomega) (by pomega) (by pomega) (by pomega)
          rw [g_normal hn]; pomega
    · -- `j = 6 * h + B`, `g = h + 1`, `B ≤ t ≤ h`
      have hg6b : g (6 * h + B) = h + 1 := g_smallExtraOne (by decide)
      rw [hg6b] at ht
      have hB_le : B ≤ t := by pomega
      by_cases htB : t = B
      · subst htB
        right; left
        refine ⟨4 * h - D, inU_short3 (by decide) (by decide) (by decide), by decide, ?_⟩
        have hland : 6 * h + B - (4 * h - D) = fPos := by decide
        rw [hland, g_fPos]
      · by_cases hth : t = h
        · subst hth
          right; left
          refine ⟨3 * h + B, inU_short3 (by decide) (by decide) (by decide), by decide, ?_⟩
          have hland : 6 * h + B - (3 * h + B) = 3 * h := by decide
          rw [hland]; exact g_smallExtraZero (by decide)
        · right; left
          refine ⟨h + B - t, inU_short1 (by pomega) (by pomega), by pomega, ?_⟩
          have hland : 6 * h + B - (h + B - t) = 5 * h + t := by pomega
          rw [hland]
          have hn : IsNormal (5 * h + t) := normal_of_le_10h (by pomega) (by pomega) (by pomega)
            (by pomega) (by pomega) (by pomega) (by pomega) (by pomega) (by pomega) (by pomega)
          rw [g_normal hn]; pomega

/-- Section 4.1 (end): every `t < h = g (z_{ik})` is an option from `z_{ik}`. -/
theorem smaller_zPos {i k : Fin 16} (hik : k.val < i.val) {t : Nat} (ht : t < h) :
    HasOption (zPos i k) t := by
  by_cases ht0 : t = 0
  · subst ht0
    right; left
    refine ⟨(Col.P i).c - (Col.R k).c, inU_diffPR hik, ?_, ?_⟩
    · unfold zPos; omega
    · have hlt : (Col.R k).c < (Col.P i).c := Col.c_lt_of_nu_lt (by simp [Col.nu]; omega)
      have hland : zPos i k - ((Col.P i).c - (Col.R k).c) = ePos := by unfold zPos; omega
      rw [hland, g_ePos]
  · apply smaller_gt_10h_diff_mod (zPos_gt_10h hik) ht
    rw [zPos_mod_h hik]; omega

/-! ## Section 4.2: Each column's own residue `b_C` -/

theorem smaller_col_own_rem (C : Col) (n : Nat) : HasOption (C.c + n * p) C.b := by
  have hTp := cT_lt_p_div_100
  have hT0 := Col.T.c_ge_P0
  have hP1 := (Col.P 1).c_le_T
  have hQ := Col.Q.c_le_T
  cases C with
  | P i =>
    show HasOption ((Col.P i).c + n * p) 0
    by_cases hn2 : n < 2
    · left
      refine ⟨rfl, ?_⟩
      unfold inE
      simp only [Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, beq_iff_eq]
      right
      refine ⟨.P i, (Col.P i).mem_all, rfl, ?_⟩
      have hn01 : n = 0 ∨ n = 1 := by omega
      rcases hn01 with rfl | rfl
      · left; simp only [Nat.zero_mul, Nat.add_zero]
      · right; simp only [Nat.one_mul]
    · let ell := if n % 2 = 0 then 2 else 3
      let m := (n - ell) / 2
      have hell : ell = 2 ∨ ell = 3 := by dsimp only [ell]; split <;> simp
      have hnm : 2 * m + ell = n := by dsimp only [m, ell]; split <;> omega
      right; right
      refine ⟨ell * p + (Col.P i).c - (Col.P 1).c - Col.T.c,
        (Col.P 1).c + m * p, Col.T.c + m * p,
        inS_trigZero (C := .P i) rfl hell, ?_, ?_⟩
      · have hle : (Col.P 1).c + Col.T.c ≤ ell * p + (Col.P i).c := by
          rcases hell with hl | hl <;> rw [hl] <;> pomega
        have hnp : (2 * m + ell) * p = m * p + m * p + ell * p := by
          rw [Nat.add_mul, Nat.two_mul, Nat.add_mul]
        rw [← hnm, hnp]; omega
      · rw [g_col, g_col]; simp [Col.sigma, Nat.xor_self]
  | Q =>
    show HasOption (Col.Q.c + n * p) 0
    by_cases hn2 : n < 2
    · left
      refine ⟨rfl, ?_⟩
      unfold inE
      simp only [Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, beq_iff_eq]
      right
      refine ⟨.Q, Col.Q.mem_all, rfl, ?_⟩
      have hn01 : n = 0 ∨ n = 1 := by omega
      rcases hn01 with rfl | rfl
      · left; simp only [Nat.zero_mul, Nat.add_zero]
      · right; simp only [Nat.one_mul]
    · let ell := if n % 2 = 0 then 2 else 3
      let m := (n - ell) / 2
      have hell : ell = 2 ∨ ell = 3 := by dsimp only [ell]; split <;> simp
      have hnm : 2 * m + ell = n := by dsimp only [m, ell]; split <;> omega
      right; right
      refine ⟨ell * p + Col.Q.c - (Col.P 1).c - Col.T.c,
        (Col.P 1).c + m * p, Col.T.c + m * p,
        inS_trigZero (C := .Q) rfl hell, ?_, ?_⟩
      · have hle : (Col.P 1).c + Col.T.c ≤ ell * p + Col.Q.c := by
          rcases hell with hl | hl <;> rw [hl] <;> pomega
        have hnp : (2 * m + ell) * p = m * p + m * p + ell * p := by
          rw [Nat.add_mul, Nat.two_mul, Nat.add_mul]
        rw [← hnm, hnp]; omega
      · rw [g_col, g_col]; simp [Col.sigma, Nat.xor_self]
  | X =>
    show HasOption (Col.X.c + n * p) 0
    by_cases hn2 : n < 2
    · left
      refine ⟨rfl, ?_⟩
      unfold inE
      simp only [Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, beq_iff_eq]
      right
      refine ⟨.X, Col.X.mem_all, rfl, ?_⟩
      have hn01 : n = 0 ∨ n = 1 := by omega
      rcases hn01 with rfl | rfl
      · left; simp only [Nat.zero_mul, Nat.add_zero]
      · right; simp only [Nat.one_mul]
    · let ell := if n % 2 = 0 then 2 else 3
      let m := (n - ell) / 2
      have hell : ell = 2 ∨ ell = 3 := by dsimp only [ell]; split <;> simp
      have hnm : 2 * m + ell = n := by dsimp only [m, ell]; split <;> omega
      right; right
      refine ⟨ell * p + Col.X.c - (Col.P 1).c - Col.T.c,
        (Col.P 1).c + m * p, Col.T.c + m * p,
        inS_trigZero (C := .X) rfl hell, ?_, ?_⟩
      · have hle : (Col.P 1).c + Col.T.c ≤ ell * p + Col.X.c := by
          rcases hell with hl | hl <;> rw [hl] <;> pomega
        have hnp : (2 * m + ell) * p = m * p + m * p + ell * p := by
          rw [Nat.add_mul, Nat.two_mul, Nat.add_mul]
        rw [← hnm, hnp]; omega
      · rw [g_col, g_col]; simp [Col.sigma, Nat.xor_self]
  | Y =>
    show HasOption (Col.Y.c + n * p) 0
    by_cases hn2 : n < 2
    · left
      refine ⟨rfl, ?_⟩
      unfold inE
      simp only [Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, beq_iff_eq]
      right
      refine ⟨.Y, Col.Y.mem_all, rfl, ?_⟩
      have hn01 : n = 0 ∨ n = 1 := by omega
      rcases hn01 with rfl | rfl
      · left; simp only [Nat.zero_mul, Nat.add_zero]
      · right; simp only [Nat.one_mul]
    · let ell := if n % 2 = 0 then 2 else 3
      let m := (n - ell) / 2
      have hell : ell = 2 ∨ ell = 3 := by dsimp only [ell]; split <;> simp
      have hnm : 2 * m + ell = n := by dsimp only [m, ell]; split <;> omega
      right; right
      refine ⟨ell * p + Col.Y.c - (Col.P 1).c - Col.T.c,
        (Col.P 1).c + m * p, Col.T.c + m * p,
        inS_trigZero (C := .Y) rfl hell, ?_, ?_⟩
      · have hle : (Col.P 1).c + Col.T.c ≤ ell * p + Col.Y.c := by
          rcases hell with hl | hl <;> rw [hl] <;> pomega
        have hnp : (2 * m + ell) * p = m * p + m * p + ell * p := by
          rw [Nat.add_mul, Nat.two_mul, Nat.add_mul]
        rw [← hnm, hnp]; omega
      · rw [g_col, g_col]; simp [Col.sigma, Nat.xor_self]
  | R i =>
    show HasOption ((Col.R i).c + n * p) B
    by_cases hn0 : n = 0
    · subst hn0
      right; left
      refine ⟨(Col.R i).c - fPos, inU_diffRf i, by omega, ?_⟩
      have hge := (Col.R i).c_ge_P0
      have hland : (Col.R i).c + 0 * p - ((Col.R i).c - fPos) = fPos := by pomega
      rw [hland, g_fPos]
    · by_cases hn1 : n = 1
      · subst hn1
        right; left
        refine ⟨(Col.R i).c + p - fPos, inU_diffRpf i, by omega, ?_⟩
        have hge := (Col.R i).c_ge_P0
        have hland : (Col.R i).c + 1 * p - ((Col.R i).c + p - fPos) = fPos := by pomega
        rw [hland, g_fPos]
      · let ell := if n % 2 = 0 then 2 else 3
        let m := (n - ell) / 2
        have hell : ell = 2 ∨ ell = 3 := by dsimp only [ell]; split <;> simp
        have hnm : 2 * m + ell = n := by dsimp only [m, ell]; split <;> omega
        right; right
        refine ⟨ell * p + (Col.R i).c - (Col.P 1).c - Col.Q.c,
          (Col.P 1).c + m * p, Col.Q.c + m * p,
          inS_trigR i hell, ?_, ?_⟩
        · have hle : (Col.P 1).c + Col.Q.c ≤ ell * p + (Col.R i).c := by
            rcases hell with hl | hl <;> rw [hl] <;> pomega
          have hnp : (2 * m + ell) * p = m * p + m * p + ell * p := by
            rw [Nat.add_mul, Nat.two_mul, Nat.add_mul]
          rw [← hnm, hnp]; omega
        · rw [g_col, g_col, Nat.mul_comm h (m + 1), h_eq_pow]
          have hblk := xor_block (q₁ := m + 1) (r₁ := (Col.P 1).sigma) (q₂ := m + 1) (r₂ := Col.Q.sigma)
            (k := 24) (by simp [Col.sigma]) (by simp [Col.sigma]; decide)
          rw [hblk, Nat.xor_self, Nat.zero_mul, Nat.zero_add]
          decide
  | Z =>
    show HasOption (Col.Z.c + n * p) W
    let ell := n % 2
    let m := (n - ell) / 2
    have hell : ell = 0 ∨ ell = 1 := by dsimp only [ell]; omega
    have hnm : 2 * m + ell = n := by dsimp only [m, ell]; omega
    right; right
    refine ⟨ell * p + Col.Z.c - (Col.P 1).c - Col.X.c,
      (Col.P 1).c + m * p, Col.X.c + m * p,
      inS_trigZ hell, ?_, ?_⟩
    · have hXZ := Col.c_gap (C₁ := .X) (C₂ := .Z) (by simp [Col.nu])
      have hP1X := Col.c_lt_of_nu_lt (C₁ := .P 1) (C₂ := .X) (by simp [Col.nu])
      have hnp : (2 * m + ell) * p = m * p + m * p + ell * p := by
        rw [Nat.add_mul, Nat.two_mul, Nat.add_mul]
      rw [← hnm, hnp]; omega
    · rw [g_col, g_col, Nat.mul_comm h (m + 1), h_eq_pow]
      have hblk := xor_block (q₁ := m + 1) (r₁ := (Col.P 1).sigma) (q₂ := m + 1) (r₂ := Col.X.sigma)
        (k := 24) (by simp [Col.sigma]) (by simp [Col.sigma]; decide)
      rw [hblk, Nat.xor_self, Nat.zero_mul, Nat.zero_add]
      decide
  | T =>
    show HasOption (Col.T.c + n * p) V
    let ell := n % 2
    let m := (n - ell) / 2
    have hell : ell = 0 ∨ ell = 1 := by dsimp only [ell]; omega
    have hnm : 2 * m + ell = n := by dsimp only [m, ell]; omega
    right; right
    refine ⟨ell * p + Col.T.c - (Col.P 1).c - Col.Y.c,
      (Col.P 1).c + m * p, Col.Y.c + m * p,
      inS_trigT hell, ?_, ?_⟩
    · have hYT := Col.c_gap (C₁ := .Y) (C₂ := .T) (by simp [Col.nu])
      have hP1Y := Col.c_lt_of_nu_lt (C₁ := .P 1) (C₂ := .Y) (by simp [Col.nu])
      have hnp : (2 * m + ell) * p = m * p + m * p + ell * p := by
        rw [Nat.add_mul, Nat.two_mul, Nat.add_mul]
      rw [← hnm, hnp]; omega
    · rw [g_col, g_col, Nat.mul_comm h (m + 1), h_eq_pow]
      have hblk := xor_block (q₁ := m + 1) (r₁ := (Col.P 1).sigma) (q₂ := m + 1) (r₂ := Col.Y.sigma)
        (k := 24) (by simp [Col.sigma]) (by simp [Col.sigma]; decide)
      rw [hblk, Nat.xor_self, Nat.zero_mul, Nat.zero_add]
      decide

/-! ## Section 4.3: All values from earlier layers -/

private theorem mod_h_earlier_layer_aux {bC bA s : Nat}
    (hbC : bC ≤ V) (hbA : bA ≤ V) (hs : s < h) :
    (bC + h - (bA + (bC + 2 * h - bA - s) % h) % h) % h = s := by
  pomega

theorem smaller_earlier_layer (C : Col) {n i t : Nat} (hin : i < n) (ht : t < h) :
    HasOption (C.c + n * p) (h * (i + 1) + t) := by
  obtain ⟨A, hw1, hw2, hwodd, hnotF⟩ := exists_col_for_earlier_layer C ht
  let w := (C.b + 2 * h - A.b - (t ^^^ A.sigma)) % h
  have hs_mem : inS (p / 2 + w) = true := inS_half hw1 hw2 hwodd hnotF
  clear hnotF
  let s := p / 2 + w
  let x := A.c + i * p
  let ry := p / 2 + C.c - A.c - w
  let y := (n - i - 1) * p + ry
  have hTp := cT_lt_p_div_100
  have hT0 := Col.T.c_ge_P0
  have hp2 := p_div_two_mul
  have hCle := C.c_le_T
  have hAle := A.c_le_T
  have hw2' : w < h := hw2
  have hry_gt : Col.T.c < ry := by clear hs_mem; dsimp only [ry]; pomega
  have hry_lt : ry < p := by clear hs_mem; dsimp only [ry]; pomega
  have hsum : x + y + s = C.c + n * p := by
    clear hs_mem
    dsimp only [x, y, ry, s]
    have hlayer : i * p + (n - i - 1) * p + p = n * p := by
      have : (i + (n - i - 1) + 1) * p = i * p + (n - i - 1) * p + p := by
        rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]
      have hni : i + (n - i - 1) + 1 = n := by omega
      rw [hni] at this
      exact this.symm
    pomega
  have hy_mod_p : y % p = ry := by
    dsimp only [y]
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hry_lt]
  have hny : IsNormal y := normal_of_mod_p_gt_cT (by rw [hy_mod_p]; exact hry_gt)
  have htsig_lt : t ^^^ A.sigma < h := by
    rw [h_eq_pow]
    exact Nat.xor_lt_two_pow (by rw [← h_eq_pow]; exact ht) (by rw [← h_eq_pow]; exact A.sigma_lt_h)
  have hgy : g y = t ^^^ A.sigma := by
    rw [g_normal hny]
    clear hny hs_mem
    have hm1 : y % h = ry % h := by
      dsimp only [y]
      rw [Nat.add_mod, mul_p_mod_h, Nat.zero_add, Nat.mod_mod]
    rw [hm1]
    have hadd_ry : ry + (A.c + w) = p / 2 + C.c := by dsimp only [ry]; pomega
    have hm2 := mod_h_of_add_eq hadd_ry
    have hpc : (p / 2 + C.c) % h = C.b := by
      rw [Nat.add_mod, p_div_two_mod_h, Col.c_mod_h, Nat.zero_add, Nat.mod_eq_of_lt C.b_lt_h]
    have haw : (A.c + w) % h = (A.b + w) % h := by
      rw [Nat.add_mod, Col.c_mod_h, Nat.mod_eq_of_lt hw2']
    rw [hm2, hpc, haw]
    exact mod_h_earlier_layer_aux C.b_le_V A.b_le_V htsig_lt
  right; right
  refine ⟨s, x, y, hs_mem, hsum, ?_⟩
  rw [show g x = h * (i + 1) + A.sigma from g_col A i, hgy]
  rw [Nat.mul_comm h (i + 1), h_eq_pow]
  have hblk := xor_block (q₁ := i + 1) (r₁ := A.sigma) (q₂ := 0) (r₂ := t ^^^ A.sigma)
    (k := 24) (by rw [← h_eq_pow]; exact A.sigma_lt_h) (by rw [← h_eq_pow]; exact htsig_lt)
  simp only [Nat.zero_mul, Nat.zero_add, Nat.xor_zero] at hblk
  rw [hblk, Nat.xor_comm t A.sigma, xor_cancel_left]

/-! ## Section 4.4: Smaller labels in the current layer -/

/-- Helper for Q, X, Y in Section 4.4. -/
private theorem smaller_same_layer_QXY {C : Col} {H : Nat}
    (hCH : (C = .Q ∧ H = L) ∨ (C = .X ∧ H = M) ∨ (C = .Y ∧ H = N))
    (n : Nat) {t : Nat} (ht : t < H) :
    HasOption (C.c + n * p) (h * (n + 1) + t) := by
  have hb0 : C.b = 0 := by rcases hCH with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> rfl
  have hH16 : H % 16 = 0 := by rcases hCH with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> decide
  have hHN : H ≤ N := by rcases hCH with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> pomega
  have hC_QXY : C = .Q ∨ C = .X ∨ C = .Y := by
    rcases hCH with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
  let J := (t / 16) * 16
  have hJ16 : J % 16 = 0 := by dsimp only [J]; omega
  have hJH : J < H := by dsimp only [J]; omega
  have hvlt : vJ J < H := vJ_lt hJ16 hH16 hJH
  have hvpos : 1 ≤ vJ J := vJ_pos J
  have hv_div : vJ J / 16 = t / 16 := by rw [vJ_div_16 hJ16]; dsimp only [J]; omega
  have hk_lt : t ^^^ vJ J < 16 := by
    have := xor_lt_of_same_div_two_pow (a := t) (b := vJ J) (k := 4) (by simpa using hv_div.symm)
    simpa using this
  let k : Fin 16 := ⟨t ^^^ vJ J, hk_lt⟩
  let s := C.c / 2 - vJ J
  let x := (Col.P k).c + n * p
  let y := C.c / 2 + vJ J - (Col.P k).c
  have hPgap : 900 * (Col.P k).c < C.c := Col.c_gap (by
    rcases hC_QXY with rfl | rfl | rfl <;> simp [Col.nu] <;> omega)
  have hC0 := C.c_ge_P0
  have hP0 := (Col.P k).c_ge_P0
  have hc2 := C.c_div_two_mul hb0
  have hs_mem : inS s = true := by
    unfold inS
    simp only [Bool.or_eq_true]
    rcases hCH with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · left; left; left; left; left; left; left; right
      exact (isQXYShiftFor_iff (C := .Q) (H := L) (by decide) (by pomega)).mpr ⟨J, hJH, hJ16, rfl⟩
    · left; left; left; left; left; left; right
      exact (isQXYShiftFor_iff (C := .X) (H := M) (by decide) (by pomega)).mpr ⟨J, hJH, hJ16, rfl⟩
    · left; left; left; left; left; right
      exact (isQXYShiftFor_iff (C := .Y) (H := N) (by decide) (by pomega)).mpr ⟨J, hJH, hJ16, rfl⟩
  have hsum : x + y + s = C.c + n * p := by
    clear hs_mem; dsimp only [x, y, s]; pomega
  have hny : IsNormal y := normal_between_prev_and_QXY hC_QXY (by clear hs_mem; dsimp only [y]; pomega) (by clear hs_mem; dsimp only [y]; pomega)
  have hgy : g y = vJ J := by
    rw [g_normal hny]
    clear hny hs_mem
    have hadd_y : y + (Col.P k).c = C.c / 2 + vJ J := by dsimp only [y]; pomega
    have hm := mod_h_of_add_eq hadd_y
    have hPk_mod : (Col.P k).c % h = 0 := Col.c_mod_h (.P k)
    have hcv_mod : (C.c / 2 + vJ J) % h = vJ J := by
      rw [Nat.add_mod, C.c_div_two_mod_h hb0, Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (by pomega)]
    rw [hm, hPk_mod, hcv_mod]
    pomega
  right; right
  refine ⟨s, x, y, hs_mem, hsum, ?_⟩
  rw [show g x = h * (n + 1) + k.val from g_col (.P k) n, hgy]
  rw [Nat.mul_comm h (n + 1), h_eq_pow]
  have hblk := xor_block (q₁ := n + 1) (r₁ := k.val) (q₂ := 0) (r₂ := vJ J)
    (k := 24) (by pomega) (by pomega)
  simp only [Nat.zero_mul, Nat.zero_add, Nat.xor_zero] at hblk
  rw [hblk]
  have hkv : k.val ^^^ vJ J = t := xor_cancel_right t (vJ J)
  rw [hkv, ← h_eq_pow, Nat.mul_comm]

theorem smaller_same_layer (C : Col) (n : Nat) {t : Nat} (ht : t < C.sigma) :
    HasOption (C.c + n * p) (h * (n + 1) + t) := by
  cases C with
  | P i =>
    simp only [Col.sigma] at ht
    let k : Fin 16 := ⟨t, by omega⟩
    have hki : k.val < i.val := ht
    have hlt : (Col.R k).c < (Col.P i).c := Col.c_lt_of_nu_lt (by simp [Col.nu]; omega)
    right; left
    refine ⟨(Col.P i).c - (Col.R k).c, inU_diffPR hki, by omega, ?_⟩
    have hland : (Col.P i).c + n * p - ((Col.P i).c - (Col.R k).c) = (Col.R k).c + n * p := by omega
    rw [hland, g_col]; rfl
  | R i =>
    simp only [Col.sigma] at ht
    let k : Fin 16 := ⟨t, by omega⟩
    have hki : k.val < i.val := ht
    have hlt : (Col.P k).c < (Col.R i).c := Col.c_lt_of_nu_lt (by simp [Col.nu]; omega)
    right; left
    refine ⟨(Col.R i).c - (Col.P k).c, inU_diffRP hki, by omega, ?_⟩
    have hland : (Col.R i).c + n * p - ((Col.R i).c - (Col.P k).c) = (Col.P k).c + n * p := by omega
    rw [hland, g_col]; rfl
  | Q => exact smaller_same_layer_QXY (Or.inl ⟨rfl, rfl⟩) n ht
  | X => exact smaller_same_layer_QXY (Or.inr (Or.inl ⟨rfl, rfl⟩)) n ht
  | Y => exact smaller_same_layer_QXY (Or.inr (Or.inr ⟨rfl, rfl⟩)) n ht
  | Z =>
    simp only [Col.sigma] at ht
    let k : Fin 16 := ⟨t, ht⟩
    have hlt : (Col.P k).c < Col.Z.c := Col.c_lt_of_nu_lt (by simp [Col.nu]; omega)
    right; left
    refine ⟨Col.Z.c - (Col.P k).c, inU_diffZP k, by omega, ?_⟩
    have hland : Col.Z.c + n * p - (Col.Z.c - (Col.P k).c) = (Col.P k).c + n * p := by omega
    rw [hland, g_col]; rfl
  | T =>
    simp only [Col.sigma] at ht
    have ht0 : t = 0 := by omega
    subst ht0
    have hlt : (Col.P 0).c < Col.T.c := Col.c_lt_of_nu_lt (by simp [Col.nu])
    right; left
    refine ⟨Col.T.c - (Col.P 0).c, inU_diffTP0, by omega, ?_⟩
    have hland : Col.T.c + n * p - (Col.T.c - (Col.P 0).c) = (Col.P 0).c + n * p := by omega
    rw [hland, g_col]; rfl

/-! ## Combined Section 4 theorem -/

/-- Every value `t < g j` is achieved by a legal move from `j`. -/
theorem all_smaller_have_option (j t : Nat) (ht : t < g j) : HasOption j t := by
  by_cases hj10 : j ≤ 10 * h
  · exact smaller_le_10h hj10 ht
  · have hjgt : 10 * h < j := by omega
    rcases classify_pos j with rfl | rfl | hn | ⟨l, r, C, hs⟩
    · pomega
    · pomega
    · rw [g_normal hn] at ht
      exact smaller_gt_10h_diff_mod hjgt (Nat.lt_trans ht (Nat.mod_lt _ (by decide))) (by omega)
    · rcases hs.kind with rfl | ⟨rfl, rfl, h0 | hzp⟩ | ⟨rfl, rfl, h1⟩
      · -- True column `j = C.c + l * p`!
        have hj_eq : j = C.c + l * p := by rw [hs.eq_pos]; omega
        rw [hj_eq] at ht ⊢
        rw [g_col] at ht
        by_cases hth : t < h
        · by_cases htb : t = C.b
          · subst htb; exact smaller_col_own_rem C l
          · have hmod : (C.c + l * p) % h = C.b := by
              rw [Nat.add_mod, Col.c_mod_h, mul_p_mod_h, Nat.add_zero, Nat.mod_eq_of_lt C.b_lt_h]
            exact smaller_gt_10h_diff_mod (by rw [← hj_eq]; exact hjgt) hth (by rw [hmod]; exact htb)
        · by_cases htl : t < h * (l + 1)
          · -- Earlier layer `i = t / h - 1 < l`, remainder `r' = t % h < h`.
            let i := t / h - 1
            let r' := t % h
            have hi_lt : i < l := by dsimp only [i]; pomega
            have hr_lt : r' < h := Nat.mod_lt _ (by decide)
            have ht_eq : t = h * (i + 1) + r' := by
              have hdm := Nat.div_add_mod t h
              dsimp only [i, r']
              have hdiv_pos : 1 ≤ t / h := by pomega
              have hmul : h * (t / h - 1 + 1) = h * (t / h) := by congr 1; omega
              rw [hmul]; omega
            rw [ht_eq]
            exact smaller_earlier_layer C hi_lt hr_lt
          · -- Same layer `t = h * (l + 1) + r'` with `r' < C.sigma`.
            let r' := t - h * (l + 1)
            have hr_lt : r' < C.sigma := by dsimp only [r']; omega
            have ht_eq : t = h * (l + 1) + r' := by dsimp only [r']; omega
            rw [ht_eq]
            exact smaller_same_layer C l hr_lt
      · -- Small extra zero: impossible since `j > 10h`.
        simp only [isSmallExtraZero, Bool.or_eq_true, beq_iff_eq] at h0
        rw [hs.eq_pos] at hjgt
        rcases h0 with ((rfl | rfl) | rfl) | rfl <;> pomega
      · -- `j = zPos i k` (`k < i`):
        rcases (isZPos_iff r).mp hzp with ⟨i, k, hik, rfl⟩
        have hjz : j = zPos i k := by rw [hs.eq_pos]; omega
        rw [hjz] at ht ⊢
        rw [g_zPos hik] at ht
        exact smaller_zPos hik ht
      · -- Small extra one: impossible since `j > 10h`.
        simp only [isSmallExtraOne, Bool.or_eq_true, beq_iff_eq] at h1
        rw [hs.eq_pos] at hjgt
        rcases h1 with (rfl | rfl) | rfl <;> pomega

end Octal.AllSmaller
