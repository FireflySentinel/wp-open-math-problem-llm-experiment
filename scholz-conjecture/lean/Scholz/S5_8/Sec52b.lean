module

public import Mathlib
public import Scholz.S5_8.Sec52

@[expose] public section

/-!
# §5.2: the induction over the long strings, (17)

"按长串次序归纳。由 (14)，A_1 在形式空间中就是正整数常数。……于是有精确等式
  A_{i+1} = k_i B_i + ∑_{0 ≤ p < i} h_{pi} B_p,  B_0 = 1, k_i ≥ 1, h_{pi} ≥ 0."  (17)

In coordinates of a coordinate system C containing 𝟏 and B_1, …, B_r among its unit columns:
the coordinates of A_{j} vanish outside 𝟏, B_1, …, B_{j-1}, are all nonnegative, the constant is
positive for j = 1, and the B_{j-1}-coordinate is at least 1 for j ≥ 2 (Good).
Along the way, for every truncation t of transition i ≥ 1: U_t - B_i and every new d_π - B_i have
zero free coordinates and nonnegative B-coordinates, and U_t - B_i has nonnegative constant.
-/

open Finset

namespace Scholz.S58

namespace Coords

variable {σ : Type*} [Fintype σ] [DecidableEq σ] {val : σ → ℤ} {R : ℕ} (C : Coords val R)

theorem cz_sub (x y : ZV σ) (o : Option σ) : C.cz (x - y) o = C.cz x o - C.cz y o := by
  simp only [cz, coord, toQ_sub, map_sub, Pi.sub_apply, sub_div]

theorem cz_add (x y : ZV σ) (o : Option σ) : C.cz (x + y) o = C.cz x o + C.cz y o := by
  simp only [cz, coord, toQ_add, map_add, Pi.add_apply, add_div]

theorem cz_smul (a : ℤ) (x : ZV σ) (o : Option σ) : C.cz (a • x) o = a * C.cz x o := by
  simp only [cz, toQ_smul]
  rw [C.coord_smul]

theorem toQ_single (o' : Option σ) : toQ (Pi.single o' (1:ℤ) : ZV σ) = Pi.single o' 1 := by
  funext r; simp [toQ, Pi.single_apply]

theorem cz_unit {o' o : Option σ} (ho' : o' ∈ C.Bs) (ho : o ∈ C.Bs) :
    C.cz (Pi.single o' 1) o = if o' = o then 1 else 0 := by
  simp only [cz, toQ_single]
  exact C.coord_unit ho' ho

/-- A symbol with small value is a constant in the formal space. -/
theorem cz_small (hnone : none ∈ C.Bs) (s : σ) (hs : |val s| + 1 ≤ R) {o : Option σ}
    (ho : o ∈ C.Bs) : C.cz (Pi.single (some s) 1) o = val s * (if o = none then 1 else 0) := by
  have hrel : C.cz (Pi.single (some s) 1 - val s • oneZ) o = 0 := by
    simp only [cz]
    apply C.coord_rel _ ho
    apply Submodule.subset_span
    refine ⟨Pi.single (some s) 1 - val s • oneZ, ⟨?_, ?_⟩, rfl⟩
    · intro o'
      simp only [Pi.sub_apply, Pi.smul_apply, oneZ, smul_eq_mul]
      cases o' with
      | none => simp [Pi.single_apply]; linarith [abs_nonneg (val s)]
      | some s' =>
        simp only [Pi.single_apply, Option.some.injEq, reduceCtorEq, if_false, mul_zero, sub_zero]
        split_ifs <;> simp <;> linarith [abs_nonneg (val s)]
    · rw [evZ_sub, evZ_smul, evZ_oneZ]
      unfold evZ
      rw [Finset.sum_eq_single (some s)]
      · simp [valO]
      · intro o' _ ho'; simp [Pi.single_apply, ho']
      · simp
  rw [cz_sub, cz_smul] at hrel
  have : C.cz oneZ o = if o = none then 1 else 0 := by
    unfold oneZ; rw [C.cz_unit hnone ho]; simp [eq_comm]
  rw [this] at hrel
  linarith

end Coords

namespace TruncData

variable (T : TruncData) {R : ℕ} (C : Coords T.val R)

/-- The unit columns B_1, …, B_{j-1}. -/
def PosSet (j : ℕ) : Finset (Option T.σ) := (Icc 1 (j - 1)).image (fun p => some (T.B p))

theorem mem_PosSet {j : ℕ} {o : Option T.σ} :
    o ∈ T.PosSet j ↔ ∃ p, 1 ≤ p ∧ p + 1 ≤ j ∧ o = some (T.B p) := by
  simp only [PosSet, Finset.mem_image, Finset.mem_Icc]
  constructor
  · rintro ⟨p, ⟨h1, h2⟩, rfl⟩; exact ⟨p, h1, by omega, rfl⟩
  · rintro ⟨p, h1, h2, rfl⟩; exact ⟨p, ⟨h1, by omega⟩, rfl⟩

theorem none_not_mem_PosSet (j : ℕ) : none ∉ T.PosSet j := by
  rw [mem_PosSet]; rintro ⟨p, _, _, h⟩; cases h

/-- The shape of A_j asserted by (17). -/
def Good (j : ℕ) : Prop :=
  (∀ o ∈ C.Bs, o ≠ none → o ∉ T.PosSet j → C.cz (T.e (T.A j)) o = 0) ∧
  (∀ o ∈ C.Bs, 0 ≤ C.cz (T.e (T.A j)) o) ∧
  (j = 1 → 0 < C.cz (T.e (T.A j)) none) ∧
  (2 ≤ j → 1 ≤ C.cz (T.e (T.A j)) (some (T.B (j - 1))))

variable {T C}

/-- A good A_j is positive whenever B_1, …, B_{j-1} are. -/
theorem good_pos (hnone : none ∈ C.Bs) (hB : ∀ p, 1 ≤ p → p ≤ T.r → some (T.B p) ∈ C.Bs)
    {j : ℕ} (hj1 : 1 ≤ j) (hjr : j ≤ T.r + 1) (hG : T.Good C j)
    (y : Option T.σ → ℝ) (hy : y none = 1) (hpos : ∀ p ∈ T.PosSet j, 0 < y p) :
    0 < (C.assign hnone y hy).z (T.e (T.A j)) := by
  classical
  rw [C.assign_z_eq hnone y hy]
  unfold linS
  have hterm : ∀ o ∈ C.Bs, 0 ≤ (C.cz (T.e (T.A j)) o : ℝ) * y o := by
    intro o ho
    by_cases hon : o = none
    · subst hon; rw [hy, mul_one]; exact_mod_cast hG.2.1 none ho
    · by_cases hoP : o ∈ T.PosSet j
      · exact mul_nonneg (by exact_mod_cast hG.2.1 o ho) (hpos o hoP).le
      · rw [hG.1 o ho hon hoP]; simp
  rcases Nat.lt_or_ge j 2 with hj | hj
  · have hj1' : j = 1 := by omega
    have := hG.2.2.1 hj1'
    apply lt_of_lt_of_le _ (Finset.single_le_sum hterm hnone)
    rw [hy, mul_one]; exact_mod_cast this
  · have h1 := hG.2.2.2 hj
    have hmem : some (T.B (j - 1)) ∈ C.Bs := hB (j - 1) (by omega) (by omega)
    have hP : some (T.B (j - 1)) ∈ T.PosSet j := T.mem_PosSet.mpr ⟨j - 1, by omega, by omega, rfl⟩
    apply lt_of_lt_of_le _ (Finset.single_le_sum hterm hmem)
    have : (1:ℝ) ≤ C.cz (T.e (T.A j)) (some (T.B (j - 1))) := by exact_mod_cast h1
    nlinarith [hpos _ hP]

theorem z_eB (hnone : none ∈ C.Bs) {p : ℕ} (hp : some (T.B p) ∈ C.Bs)
    (y : Option T.σ → ℝ) (hy : y none = 1) :
    (C.assign hnone y hy).z (T.e (T.B p)) = y (some (T.B p)) := by
  classical
  rw [C.assign_z_eq hnone y hy]
  unfold linS
  rw [Finset.sum_eq_single (some (T.B p))]
  · rw [show T.e (T.B p) = Pi.single (some (T.B p)) 1 from rfl, C.cz_unit hp hp]; simp
  · intro o ho hne
    rw [show T.e (T.B p) = Pi.single (some (T.B p)) 1 from rfl, C.cz_unit hp ho, if_neg (Ne.symm hne)]
    simp
  · intro h; exact absurd hp h

/-- §5.2 at one truncation t of transition i = col t ≥ 1, given (17) for A_1, …, A_i:
U_t - B_i and the new d_π - B_i have zero free coordinates and nonnegative B-coordinates, and
U_t - B_i has nonnegative constant. -/
theorem trunc_shape (hnone : none ∈ C.Bs) (hB : ∀ p, 1 ≤ p → p ≤ T.r → some (T.B p) ∈ C.Bs)
    (Bd : T.TransferBounds R) (t : T.Tr) (hi : 1 ≤ T.col t)
    (hgood : ∀ j, 1 ≤ j → j ≤ T.col t → T.Good C j) :
    ((∀ o ∈ C.Bs, o ∉ T.PosSet (T.col t + 1) → o ≠ none →
        C.cz (T.e (T.U t) - T.e (T.B (T.col t))) o = 0) ∧
      (∀ p ∈ T.PosSet (T.col t + 1), p ∈ C.Bs → 0 ≤ C.cz (T.e (T.U t) - T.e (T.B (T.col t))) p) ∧
      0 ≤ C.cz (T.e (T.U t) - T.e (T.B (T.col t))) none) ∧
    ∀ π ∈ T.newTerms t, (∀ o ∈ C.Bs, o ∉ T.PosSet (T.col t + 1) → o ≠ none →
        C.cz (T.d π - T.e (T.B (T.col t))) o = 0) ∧
      (∀ p ∈ T.PosSet (T.col t + 1), p ∈ C.Bs → 0 ≤ C.cz (T.d π - T.e (T.B (T.col t))) p) := by
  classical
  set i := T.col t with hidef
  have hir : i ≤ T.r := T.col_le t
  have heB : T.eB i = T.e (T.B i) := by unfold eB; rw [if_neg (by omega)]
  have hPos : ∀ y : Option T.σ → ℝ, (∀ p ∈ T.PosSet (i + 1), 0 < y p) →
      ∀ j', 1 ≤ j' → j' ≤ i → ∀ p ∈ T.PosSet j', 0 < y p := by
    intro y hy j' _ hj' p hp
    apply hy
    obtain ⟨q, hq1, hq2, rfl⟩ := T.mem_PosSet.mp hp
    exact T.mem_PosSet.mpr ⟨q, hq1, by omega, rfl⟩
  have hBpos : ∀ y : Option T.σ → ℝ, ∀ j', 1 ≤ j' → j' ≤ i →
      some (T.B j') ∈ T.PosSet (i + 1) := fun y j' h1 h2 =>
    T.mem_PosSet.mpr ⟨j', h1, by omega, rfl⟩
  have hJ : ∀ j' ∈ (T.frac16 t).J, 1 ≤ j' ∧ j' ≤ i := fun j' hj' => by
    simpa using hj'
  have hIJ : ∀ π ∈ (T.frac16 t).P, ∀ j' ∈ (T.frac16 t).I π, 1 ≤ j' ∧ j' ≤ i := by
    intro π _ j' hj'
    simp only [frac16_I, Finset.mem_filter] at hj'
    exact hj'.2
  have res := C.step_positivity hnone (T.frac16 t) (T.PosSet (i + 1)) (T.none_not_mem_PosSet _)
    (by
      intro y hy hpos
      apply T.frac16_transfer Bd t
      intro j' hj'
      rw [frac16_Den]
      obtain ⟨h1, h2⟩ := hJ j' hj'
      exact (good_pos hnone hB h1 (by omega) (hgood j' h1 h2) y hy
        (hPos y hpos j' h1 h2)).ne')
    (by
      intro y hy hpos π hπ j' hj'
      obtain ⟨h1, h2⟩ := hIJ π hπ j' hj'
      rw [frac16_Num, z_eB hnone (hB j' h1 (by omega)) y hy]
      exact hpos _ (hBpos y j' h1 h2))
    (by
      intro y hy hpos π hπ j' hj'
      obtain ⟨h1, h2⟩ := hIJ π hπ j' hj'
      rw [frac16_Num, z_eB hnone (hB j' h1 (by omega)) y hy]
      exact hpos _ (hBpos y j' h1 h2))
    (by
      intro y hy hpos π hπ j' hj'
      obtain ⟨h1, h2⟩ := hIJ π hπ j' hj'
      rw [frac16_Den]
      exact good_pos hnone hB h1 (by omega) (hgood j' h1 h2) y hy (hPos y hpos j' h1 h2))
  simp only [frac16_F, frac16_E, frac16_P] at res
  have heB' : T.eB (T.col t) = T.e (T.B i) := heB
  simp only [heB'] at res
  exact res

/-- (17): every A_j (1 ≤ j ≤ r+1) has the shape asserted by (17). -/
theorem good_all (hnone : none ∈ C.Bs) (hB : ∀ p, 1 ≤ p → p ≤ T.r → some (T.B p) ∈ C.Bs)
    (Bd : T.TransferBounds R) (hA1 : |T.val (T.A 1)| + 1 ≤ R) :
    ∀ j, 1 ≤ j → j ≤ T.r + 1 → T.Good C j := by
  classical
  suffices H : ∀ k j, 1 ≤ j → j ≤ k + 1 → j ≤ T.r + 1 → T.Good C j from
    fun j h1 h2 => H j j h1 (by omega) h2
  intro k
  induction k with
  | zero =>
    intro j h1 h2 _
    have hj : j = 1 := by omega
    subst hj
    have hsm : ∀ o ∈ C.Bs, C.cz (T.e (T.A 1)) o = T.val (T.A 1) * (if o = none then 1 else 0) :=
      fun o ho => C.cz_small hnone (T.A 1) hA1 ho
    have hv : 0 < T.val (T.A 1) := T.A_pos 1 le_rfl (by omega)
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro o ho hon _; rw [hsm o ho, if_neg hon]; simp
    · intro o ho; rw [hsm o ho]; split_ifs <;> simp; exact_mod_cast hv.le
    · intro _; rw [hsm none hnone, if_pos rfl, mul_one]; exact_mod_cast hv
    · intro h; omega
  | succ k ih =>
    intro j h1 h2 h3
    rcases Nat.lt_or_ge j (k + 2) with hj | hj
    · exact ih j h1 (by omega) h3
    have hj' : j = k + 2 := by omega
    subst hj'
    set i := k + 1 with hi
    have hir : i ≤ T.r := by omega
    have hcol : T.col (T.en i) = i := T.col_en i hir
    have hU : T.U (T.en i) = T.A (i + 1) := T.U_en i hir
    have hgood : ∀ j, 1 ≤ j → j ≤ T.col (T.en i) → T.Good C j := by
      intro j hj1 hj2; rw [hcol] at hj2; exact ih j hj1 (by omega) (by omega)
    have res := trunc_shape hnone hB Bd (T.en i) (by rw [hcol]; omega) hgood
    rw [hcol, hU] at res
    obtain ⟨⟨hF0, hFpos, hFc⟩, _⟩ := res
    have hBi : some (T.B i) ∈ C.Bs := hB i (by omega) hir
    have hdecomp : ∀ o ∈ C.Bs, C.cz (T.e (T.A (i + 1))) o =
        C.cz (T.e (T.A (i + 1)) - T.e (T.B i)) o + (if some (T.B i) = o then 1 else 0) := by
      intro o ho
      rw [C.cz_sub, show T.e (T.B i) = Pi.single (some (T.B i)) 1 from rfl, C.cz_unit hBi ho]
      ring
    have hBiP : some (T.B i) ∈ T.PosSet (i + 1) := T.mem_PosSet.mpr ⟨i, by omega, le_rfl, rfl⟩
    have hFnn : ∀ o ∈ C.Bs, 0 ≤ C.cz (T.e (T.A (i + 1)) - T.e (T.B i)) o := by
      intro o ho
      by_cases hon : o = none
      · subst hon; exact hFc
      · by_cases hoP : o ∈ T.PosSet (i + 1)
        · exact hFpos o hoP ho
        · rw [hF0 o ho hoP hon]
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro o ho hon hoP
      rw [hdecomp o ho, hF0 o ho hoP hon]
      have : some (T.B i) ≠ o := fun h => hoP (h ▸ hBiP)
      simp [this]
    · intro o ho
      rw [hdecomp o ho]
      have := hFnn o ho
      split_ifs <;> linarith
    · intro h; omega
    · intro _
      have hidx : k + 2 - 1 = i := by omega
      rw [hidx, hdecomp _ hBi, if_pos rfl]
      linarith [hFnn _ hBi]

end TruncData

end Scholz.S58
