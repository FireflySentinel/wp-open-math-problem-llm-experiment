module

public import Mathlib
public import Scholz.S5_8.Sec53b
public import Scholz.S5_8.Pair
public import Scholz.S5_8.Limits

@[expose] public section

/-!
# §7 of COUNTEREXAMPLE.md, part A: the shape of the truncation widths in a column

"考虑 h_{0i} = 0 的一列 i。以下不仅用该次转移的终点，还可用其中任一整数截断宽度 U。写
U = k B_i + ∑_{s<i0} h_s B_s。由正性，k ≥ 1，0 ≤ h_s ≤ h_{si}。"

Column hypotheses ColHyp: i0 ≤ i ≤ r and A_{i+1} has no constant and no coordinate on the high
B_p (i0 ≤ p < i) (the latter is the consequence of (18) that "每个 h_{pi} > 0 的 p 必为 0 或低端").
Then for every truncation t of column i, U_t - B_i has coordinates only on the low B's and on B_i,
all nonnegative.
-/

open Finset

namespace Scholz.S58

namespace TruncData

variable {T : TruncData} {R : ℕ} {C : Coords T.val R}

/-- A column i ≥ i0 without constant and without high non-main coefficients. -/
structure ColHyp (C : Coords T.val R) (i0 i : ℕ) : Prop where
  hi0i : i0 ≤ i
  hir : i ≤ T.r
  hconst : C.cz (T.e (T.A (i + 1))) none = 0
  hhigh : ∀ p, i0 ≤ p → p < i → C.cz (T.e (T.A (i + 1))) (some (T.B p)) = 0

/-- §7: the coordinates of U_t - B_i for a truncation t of a column i. -/
theorem U_shape {i0 i : ℕ} (H : Low T C i0) (Bd : T.TransferBounds R) (K : ColHyp C i0 i)
    {t : T.Tr} (ht : T.col t = i) :
    (∀ o ∈ C.Bs, o ≠ some (T.B i) → (∀ s, 1 ≤ s → s < i0 → o ≠ some (T.B s)) →
      C.cz (T.e (T.U t) - T.e (T.B i)) o = 0) ∧
    (∀ o ∈ C.Bs, 0 ≤ C.cz (T.e (T.U t) - T.e (T.B i)) o) ∧
    (∀ s, 1 ≤ s → s < i0 → C.cz (T.e (T.U t) - T.e (T.B i)) (some (T.B s)) ≤
      C.cz (T.e (T.A (i + 1))) (some (T.B s))) := by
  classical
  have hi1 : 1 ≤ i := by have := H.hi0; have := K.hi0i; omega
  have hgood : ∀ j, 1 ≤ j → j ≤ T.col t → T.Good C j := fun j h1 h2 =>
    H.hgood j h1 (by have := K.hir; omega)
  -- lower shape from trunc_shape
  have hts := trunc_shape H.hnone H.hB Bd t (by rw [ht]; exact hi1) hgood
  rw [ht] at hts
  obtain ⟨⟨hF0, hFpos, hFc⟩, _⟩ := hts
  -- upper shape: A_{i+1} - U_t ≥ 0 via the pair (t, en i)
  have hcol : T.col (T.en i) = i := T.col_en i K.hir
  have hU : T.U (T.en i) = T.A (i + 1) := T.U_en i K.hir
  have hsub : T.pres t ⊆ T.pres (T.en i) := by have := T.pres_en t; rwa [ht] at this
  have hPos : ∀ y : Option T.σ → ℝ, (∀ p ∈ T.PosSet (i + 1), 0 < y p) →
      ∀ j', 1 ≤ j' → j' ≤ i → ∀ p ∈ T.PosSet j', 0 < y p := by
    intro y hy j' _ hj' p hp
    apply hy
    obtain ⟨q, hq1, hq2, rfl⟩ := T.mem_PosSet.mp hp
    exact T.mem_PosSet.mpr ⟨q, hq1, by omega, rfl⟩
  have hBpos : ∀ j', 1 ≤ j' → j' ≤ i → some (T.B j') ∈ T.PosSet (i + 1) := fun j' h1 h2 =>
    T.mem_PosSet.mpr ⟨j', h1, by omega, rfl⟩
  have hIJ : ∀ π ∈ (T.fracPair t (T.en i)).P, ∀ j' ∈ (T.fracPair t (T.en i)).I π,
      1 ≤ j' ∧ j' ≤ i := by
    intro π _ j' hj'
    simp only [fracPair_I, Finset.mem_filter, hcol] at hj'
    exact hj'.2
  have res := C.step_positivity H.hnone (T.fracPair t (T.en i)) (T.PosSet (i + 1))
    (T.none_not_mem_PosSet _)
    (by
      intro y hy hpos
      apply T.fracPair_transfer Bd t (T.en i) (by rw [ht, hcol]) hsub
      intro j' hj'
      rw [fracPair_Den]
      have hj'' : 1 ≤ j' ∧ j' ≤ i := by simpa [hcol] using hj'
      exact (good_pos H.hnone H.hB hj''.1 (by have := K.hir; omega)
        (H.hgood j' hj''.1 (by have := K.hir; omega)) y hy (hPos y hpos j' hj''.1 hj''.2)).ne')
    (by
      intro y hy hpos π hπ j' hj'
      obtain ⟨h1, h2⟩ := hIJ π hπ j' hj'
      rw [fracPair_Num, z_eB H.hnone (H.hB j' h1 (by have := K.hir; omega)) y hy]
      exact hpos _ (hBpos j' h1 h2))
    (by
      intro y hy hpos π hπ j' hj'
      obtain ⟨h1, h2⟩ := hIJ π hπ j' hj'
      rw [fracPair_Num, z_eB H.hnone (H.hB j' h1 (by have := K.hir; omega)) y hy]
      have := hpos _ (hBpos j' h1 h2); linarith)
    (by
      intro y hy hpos π hπ j' hj'
      obtain ⟨h1, h2⟩ := hIJ π hπ j' hj'
      rw [fracPair_Den]
      exact good_pos H.hnone H.hB h1 (by have := K.hir; omega) (H.hgood j' h1 (by have := K.hir; omega))
        y hy (hPos y hpos j' h1 h2))
  simp only [fracPair_F, hU] at res
  obtain ⟨⟨hG0, hGpos, hGc⟩, _⟩ := res
  -- combine
  have hdiff : ∀ o, C.cz (T.e (T.A (i + 1)) - T.e (T.U t)) o =
      C.cz (T.e (T.A (i + 1))) o - C.cz (T.e (T.U t) - T.e (T.B i)) o - C.cz (T.e (T.B i)) o := by
    intro o; rw [C.cz_sub, C.cz_sub]; ring
  have hBi : some (T.B i) ∈ C.Bs := H.hB i hi1 K.hir
  have hcBi : ∀ o ∈ C.Bs, C.cz (T.e (T.B i)) o = if some (T.B i) = o then 1 else 0 := by
    intro o ho; exact C.cz_unit hBi ho
  refine ⟨?_, ?_, ?_⟩
  · intro o ho hoBi hnotlow
    by_cases hon : o = none
    · subst hon
      have h1 := hFc
      have h2 := hGc
      rw [hdiff, K.hconst, hcBi none H.hnone, if_neg (by simp)] at h2
      linarith
    · by_cases hoP : o ∈ T.PosSet (i + 1)
      · obtain ⟨p, hp1, hp2, rfl⟩ := T.mem_PosSet.mp hoP
        have hpi : p ≠ i := fun h => hoBi (h ▸ rfl)
        have hp0 : i0 ≤ p := by
          by_contra hlt; push_neg at hlt
          exact hnotlow p hp1 hlt rfl
        have h1 := hFpos _ hoP ho
        have h2 := hGpos _ hoP ho
        rw [hdiff, K.hhigh p hp0 (by omega), hcBi _ ho, if_neg (Ne.symm hoBi)] at h2
        linarith
      · exact hF0 o ho hoP hon
  · intro o ho
    by_cases hon : o = none
    · subst hon; exact hFc
    · by_cases hoP : o ∈ T.PosSet (i + 1)
      · exact hFpos o hoP ho
      · rw [hF0 o ho hoP hon]
  · intro s hs1 hs2
    have hsP : some (T.B s) ∈ T.PosSet (i + 1) :=
      T.mem_PosSet.mpr ⟨s, hs1, by have := K.hi0i; omega, rfl⟩
    have hBs := H.hB s hs1 (by have := K.hir; have := K.hi0i; omega)
    have h2 := hGpos _ hsP hBs
    have hsi : some (T.B i) ≠ some (T.B s) := by
      intro h
      have := H.hBinj i s hi1 K.hir hs1 (by have := K.hir; have := K.hi0i; omega)
        (Option.some_injective _ h)
      have := K.hi0i; omega
    rw [hdiff, hcBi _ hBs, if_neg hsi] at h2
    linarith

end TruncData

end Scholz.S58
