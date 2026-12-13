module

public import Mathlib
public import Scholz.S5_8.Sec7c

@[expose] public section

/-!
# §7, part D: the flow data of a column truncation

For a truncation t of a column i (ColHyp) with at least one low string (2 ≤ i0), the surviving
terms (b(E_π) = 0, i ∉ I_π) give a FlowData on the low rows 1, …, i0 - 1 (indexed by Fin (i0 - 1),
row s ↦ s + 1) satisfying (25), hence Balanced.
-/

open Finset

namespace Scholz.S58

/-- A downward closed set of positive integers is an initial segment {1, …, card}. -/
theorem downclosed_eq_Icc (S : Finset ℕ) (h0 : ∀ j ∈ S, 1 ≤ j)
    (hdc : ∀ j ∈ S, ∀ j', 1 ≤ j' → j' ≤ j → j' ∈ S) :
    ∀ j, 1 ≤ j → (j ∈ S ↔ j ≤ S.card) := by
  intro j hj
  constructor
  · intro hjS
    have hsub : Icc 1 j ⊆ S := fun j' hj' => by
      rw [Finset.mem_Icc] at hj'; exact hdc j hjS j' hj'.1 hj'.2
    have := Finset.card_le_card hsub
    simpa using this
  · intro hle
    by_contra hjS
    have hsub : S ⊆ Icc 1 (j - 1) := by
      intro s hs
      rw [Finset.mem_Icc]
      refine ⟨h0 s hs, ?_⟩
      by_contra hlt; push_neg at hlt
      exact hjS (hdc s hs j hj (by omega))
    have := Finset.card_le_card hsub
    simp at this
    omega

namespace TruncData

variable {T : TruncData} {R : ℕ} {C : Coords T.val R}

/-- The number of low markers passed. -/
def qL (T : TruncData) (i0 : ℕ) (π : T.Term) : ℕ :=
  ((T.I π).filter (fun j => 1 ≤ j ∧ j < i0)).card

theorem mem_I_iff_le_qL {i0 : ℕ} (H : Low T C i0) (Bd : T.TransferBounds R) {π : T.Term}
    (hπ : π ∈ T.pres (T.en T.r)) {j : ℕ} (hj1 : 1 ≤ j) (hj : j < i0) :
    j ∈ T.I π ↔ j ≤ T.qL i0 π := by
  classical
  have := downclosed_eq_Icc ((T.I π).filter (fun j => 1 ≤ j ∧ j < i0))
    (fun j hj => (Finset.mem_filter.mp hj).2.1)
    (by
      intro j hjS j' hj'1 hj'
      have hjS' := Finset.mem_filter.mp hjS
      refine Finset.mem_filter.mpr ⟨?_, hj'1, by omega⟩
      -- prefix property, downwards from j to j'
      induction hd : j - j' generalizing j' with
      | zero => have : j' = j := by omega
                subst this; exact hjS'.1
      | succ m ih =>
        have h1 := ih (j' + 1) (by omega) (by omega) (by omega)
        exact prefix_step H.hnone H.hB H.hBinj Bd H.hgood hj'1 (by have := H.hi0r; omega)
          (H.hlow j' hj'1 (by omega)) hπ h1)
    j hj1
  unfold qL
  rw [← this]
  simp [hj1, hj]

/-- The low columns in Fin (i0 - 1) indexing: s ↦ B_{s+1}. -/
def lowB (T : TruncData) {i0 : ℕ} (s : Fin (i0 - 1)) : Option T.σ := some (T.B (s.1 + 1))

/-- aC of a vector supported on 𝟏, the low B's, B_i (and nothing else). -/
theorem aC_low_expand {i0 i : ℕ} (H : Low T C i0) (K : ColHyp C i0 i) (y : Option T.σ → ℝ)
    (x : ZV T.σ) (hx : ∀ o ∈ C.Bs, o ≠ none → o ≠ some (T.B i) →
      (∀ s, 1 ≤ s → s < i0 → o ≠ some (T.B s)) → C.cz x o = 0) :
    aC C i0 i y x = (C.cz x none : ℝ) * y none +
      ∑ s : Fin (i0 - 1), (C.cz x (T.lowB s) : ℝ) * y (T.lowB s) := by
  classical
  have hi1 := col_i1 H K
  unfold aC
  have hnoneF : none ∈ C.Bs.filter (fun o => o ≠ some (T.B i) ∧ o ∉ T.Hi i0 i) := by
    refine Finset.mem_filter.mpr ⟨H.hnone, by simp, ?_⟩
    simp [Hi]
  rw [← Finset.add_sum_erase _ _ hnoneF]
  congr 1
  -- the remaining sum is over the low B's
  set S := (Finset.univ : Finset (Fin (i0 - 1))).image (fun s => T.lowB s) with hS
  have hlowmem : ∀ s : Fin (i0 - 1), T.lowB s ∈ (C.Bs.filter (fun o => o ≠ some (T.B i) ∧ o ∉ T.Hi i0 i)).erase none := by
    intro s
    have hs := s.2
    refine Finset.mem_erase.mpr ⟨by simp [lowB], Finset.mem_filter.mpr ⟨H.hB _ (by omega)
      (by have := H.hi0r; omega), ?_, ?_⟩⟩
    · intro h
      have := H.hBinj _ i (by omega) (by have := H.hi0r; omega) hi1 K.hir (Option.some_injective _ h)
      have := K.hi0i; omega
    · simp only [Hi, lowB, Finset.mem_image, Finset.mem_Icc, Option.some.injEq, not_exists, not_and]
      intro p hp h
      have := H.hBinj p _ (by have := H.hi0; omega) (by have := K.hir; omega) (by omega)
        (by have := H.hi0r; omega) h
      omega
  have hsub : S ⊆ (C.Bs.filter (fun o => o ≠ some (T.B i) ∧ o ∉ T.Hi i0 i)).erase none := by
    intro o ho
    obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp ho
    exact hlowmem s
  rw [← Finset.sum_subset hsub]
  · rw [hS, Finset.sum_image]
    intro s _ s' _ h
    simp only [lowB, Option.some.injEq] at h
    have := H.hBinj _ _ (by omega) (by have := H.hi0r; have := s.2; omega) (by omega)
      (by have := H.hi0r; have := s'.2; omega) h
    exact Fin.ext (by omega)
  · intro o ho hoS
    have ho' := Finset.mem_erase.mp ho
    have ho'' := Finset.mem_filter.mp ho'.2
    rw [hx o ho''.1 ho'.1 ho''.2.1]
    · simp
    · intro s hs1 hs2 h
      apply hoS
      rw [hS]
      exact Finset.mem_image.mpr ⟨⟨s - 1, by omega⟩, Finset.mem_univ _, by
        simp only [lowB]; rw [h]; congr 2; omega⟩

/-- The assignment with B_{s+1} = -log₂ X_s on the low rows and 1 elsewhere. -/
noncomputable def yX (T : TruncData) {i0 : ℕ} (X : Fin (i0 - 1) → ℝ) : Option T.σ → ℝ :=
  fun o => if h : ∃ s : Fin (i0 - 1), o = T.lowB s then -Real.logb 2 (X h.choose) else 1

theorem yX_none {i0 : ℕ} (X : Fin (i0 - 1) → ℝ) : T.yX X none = 1 := by
  simp [yX, lowB]

theorem lowB_inj {i0 : ℕ} (H : Low T C i0) {s s' : Fin (i0 - 1)} (h : T.lowB s = T.lowB s') : s = s' := by
  simp only [lowB, Option.some.injEq] at h
  have := H.hBinj _ _ (by omega) (by have := H.hi0r; have := s.2; omega) (by omega)
    (by have := H.hi0r; have := s'.2; omega) h
  exact Fin.ext (by omega)

theorem yX_lowB {i0 : ℕ} (H : Low T C i0) (X : Fin (i0 - 1) → ℝ) (s : Fin (i0 - 1)) :
    T.yX X (T.lowB s) = -Real.logb 2 (X s) := by
  have hex : ∃ s' : Fin (i0 - 1), T.lowB s = T.lowB s' := ⟨s, rfl⟩
  simp only [yX, dif_pos hex]
  rw [lowB_inj H hex.choose_spec.symm]

/-- 2^{-aC} in the X variables. -/
theorem two_rpow_aC {i0 i : ℕ} (H : Low T C i0) (K : ColHyp C i0 i) (X : Fin (i0 - 1) → ℝ)
    (hX : ∀ s, 0 < X s) (x : ZV T.σ) (hx : ∀ o ∈ C.Bs, o ≠ none → o ≠ some (T.B i) →
      (∀ s, 1 ≤ s → s < i0 → o ≠ some (T.B s)) → C.cz x o = 0) :
    (2:ℝ) ^ (-aC C i0 i (T.yX X) x) =
      (2:ℝ) ^ (-(C.cz x none : ℝ)) * ∏ s, X s ^ (C.cz x (T.lowB s) : ℝ) := by
  rw [aC_low_expand H K _ x hx, yX_none, mul_one, neg_add, Real.rpow_add (by norm_num)]
  congr 1
  rw [← Finset.sum_neg_distrib, Real.rpow_sum_of_pos (by norm_num)]
  apply Finset.prod_congr rfl
  intro s _
  rw [yX_lowB H X s, show -((C.cz x (T.lowB s) : ℝ) * -Real.logb 2 (X s)) =
    Real.logb 2 (X s) * (C.cz x (T.lowB s) : ℝ) by ring, Real.rpow_mul (by norm_num),
    Real.rpow_logb (by norm_num) (by norm_num) (hX s)]

variable (C) in
/-- The flow data of the truncation t of column i (§7, (25)–(26)). -/
noncomputable def colFlow (i0 i : ℕ) (hi02 : 2 ≤ i0) (t : T.Tr) :
    FlowData (i0 - 1) T.Term where
  k s := ⌊kk C (s.1 + 1)⌋₊
  h s := (C.cz (T.e (T.U t) - T.e (T.B i)) (T.lowB s) : ℝ)
  T := (T.newTerms t).filter (fun π => bC C i0 i (T.d π - T.e (T.B i)) = 0 ∧ i ∉ T.I π)
  c π := (2:ℝ) ^ (-(C.cz (T.d π - T.e (T.B i)) none : ℝ)) / (1 - (2:ℝ) ^ (-(T.val (T.A 1) : ℝ)))
  f π s := (C.cz (T.d π - T.e (T.B i)) (T.lowB s) : ℝ)
  p π := ⟨min (T.qL i0 π - 1) (i0 - 2), by omega⟩

theorem kk_floor {i0 : ℕ} (H : Low T C i0) (Bd : T.TransferBounds R)
    (hA1R : |T.val (T.A 1)| + 1 ≤ R) (hA1 : 0 < T.val (T.A 1)) (s : Fin (i0 - 1)) :
    ((⌊kk C (s.1 + 1)⌋₊ : ℕ) : ℝ) = kk C (s.1 + 1) ∧ 1 ≤ ⌊kk C (s.1 + 1)⌋₊ := by
  obtain ⟨n, hn1, hn, _⟩ := (box20 H Bd hA1R hA1).1 (s.1 + 1) (by omega) (by have := s.2; omega)
  rw [hn, Nat.floor_natCast]
  exact ⟨rfl, hn1⟩

theorem colFlow_pos {i0 i : ℕ} (H : Low T C i0) (Bd : T.TransferBounds R)
    (hA1R : |T.val (T.A 1)| + 1 ≤ R) (hA1 : 0 < T.val (T.A 1)) (hi02 : 2 ≤ i0) (t : T.Tr) :
    (colFlow C i0 i hi02 t).Pos := by
  constructor
  · intro s; exact (kk_floor H Bd hA1R hA1 s).2
  · intro π _
    apply div_pos (Real.rpow_pos_of_pos (by norm_num) _)
    have : (2:ℝ) ^ (-(T.val (T.A 1) : ℝ)) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by
        have : (0:ℝ) < T.val (T.A 1) := by exact_mod_cast hA1
        linarith)
    linarith

theorem two_rpow_neg_yX {i0 : ℕ} (H : Low T C i0) (X : Fin (i0 - 1) → ℝ) (hX : ∀ s, 0 < X s)
    (s : Fin (i0 - 1)) : (2:ℝ) ^ (-T.yX X (T.lowB s)) = X s := by
  rw [yX_lowB H X s, neg_neg, Real.rpow_logb (by norm_num) (by norm_num) (hX s)]

/-- The telescoped product of the low factors up to q. -/
theorem lam_prod_tel {i0 : ℕ} (H : Low T C i0) (Bd : T.TransferBounds R)
    (hA1R : |T.val (T.A 1)| + 1 ≤ R) (hA1 : 0 < T.val (T.A 1))
    (y : Option T.σ → ℝ) (hy : y none = 1) (hpos : ∀ s, 1 ≤ s → s < i0 → 0 < y (some (T.B s)))
    {q : ℕ} (hq1 : 1 ≤ q) (hq : q < i0) :
    ∏ j ∈ Icc 1 q, lam H y hy j =
      (1 - (2:ℝ) ^ (-y (some (T.B q)))) /
        ((1 - (2:ℝ) ^ (-(T.val (T.A 1) : ℝ))) *
          ∏ s ∈ Icc 1 (q - 1), geomK ⌊kk C s⌋₊ ((2:ℝ) ^ (-y (some (T.B s))))) := by
  classical
  obtain ⟨hbox1, _⟩ := box20 H Bd hA1R hA1
  set A := C.assign H.hnone y hy
  set D : ℕ → ℝ := fun j => (2:ℝ) ^ (-A.z (T.e (T.A j))) with hD
  set Xp : ℕ → ℝ := fun j => (2:ℝ) ^ (-y (some (T.B j))) with hXp
  have hlt1 : ∀ u : ℝ, 0 < u → 0 < 1 - (2:ℝ) ^ (-u) := by
    intro u hu
    have : (2:ℝ) ^ (-u) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
    linarith
  have hAj : ∀ j, 1 ≤ j → j ≤ i0 → 0 < A.z (T.e (T.A j)) := by
    intro j h1 h2
    apply good_pos H.hnone H.hB h1 (by have := H.hi0r; omega) (H.hgood j h1 (by have := H.hi0r; omega))
    intro o ho
    obtain ⟨q', hq1', hq2', rfl⟩ := T.mem_PosSet.mp ho
    exact hpos q' hq1' (by omega)
  have hDne : ∀ j, 1 ≤ j → j ≤ q + 1 → 1 - D j ≠ 0 := fun j h1 h2 =>
    (hlt1 _ (hAj j h1 (by omega))).ne'
  have hXne : ∀ j, 1 ≤ j → j ≤ q → 1 - Xp j ≠ 0 := fun j h1 h2 =>
    (hlt1 _ (hpos j h1 (by omega))).ne'
  have htel := telescope19 D Xp q hDne hXne
  -- the factors (1 - D (s+1)) / (1 - Xp s) are geometric sums
  have hgeo : ∀ s, 1 ≤ s → s ≤ q → (1 - D (s + 1)) / (1 - Xp s) = geomK ⌊kk C s⌋₊ (Xp s) := by
    intro s h1 h2
    obtain ⟨n, _, hn, _⟩ := hbox1 s h1 (by omega)
    have hDs : D (s + 1) = Xp s ^ n := by
      simp only [hD, hXp]
      rw [zA_low H y hy h1 (by omega), hn, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      ring_nf
    rw [hDs, hn, Nat.floor_natCast, ← one_sub_mul_geomK]
    field_simp [hXne s h1 h2]
  have hD1 : D 1 = (2:ℝ) ^ (-(T.val (T.A 1) : ℝ)) := by
    simp only [hD]; rw [zA_one H hA1R y hy]
  -- the left side is the product of the lam's
  have hlam : ∏ j ∈ Icc 1 q, lam H y hy j = ∏ j ∈ Icc 1 q, (1 - Xp j) / (1 - D j) := by
    apply Finset.prod_congr rfl
    intro j hj
    have hj' := Finset.mem_Icc.mp hj
    unfold lam; rw [if_pos (by omega)]
  rw [hlam]
  have hgprod : ∏ s ∈ Icc 1 q, (1 - D (s + 1)) / (1 - Xp s) =
      geomK ⌊kk C q⌋₊ (Xp q) * ∏ s ∈ Icc 1 (q - 1), geomK ⌊kk C s⌋₊ (Xp s) := by
    rw [Finset.prod_congr rfl (fun s hs => hgeo s (Finset.mem_Icc.mp hs).1 (Finset.mem_Icc.mp hs).2)]
    have : Icc 1 q = insert q (Icc 1 (q - 1)) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [this, Finset.prod_insert (by simp only [Finset.mem_Icc, not_and, not_le]; omega)]
  rw [hgprod] at htel
  -- solve for the product
  have hgq : 0 < geomK ⌊kk C q⌋₊ (Xp q) := by
    apply geomK_pos _ (Real.rpow_pos_of_pos (by norm_num) _)
    obtain ⟨n, hn1, hn, _⟩ := hbox1 q hq1 hq
    rw [hn, Nat.floor_natCast]; exact hn1
  have hgrest : 0 < ∏ s ∈ Icc 1 (q - 1), geomK ⌊kk C s⌋₊ (Xp s) := by
    apply Finset.prod_pos
    intro s hs
    have hs' := Finset.mem_Icc.mp hs
    apply geomK_pos _ (Real.rpow_pos_of_pos (by norm_num) _)
    obtain ⟨n, hn1, hn, _⟩ := hbox1 s hs'.1 (by omega)
    rw [hn, Nat.floor_natCast]; exact hn1
  have hD1pos : 0 < 1 - D 1 := hlt1 _ (hAj 1 le_rfl H.hi0)
  have hDq1 : 1 - D (q + 1) = (1 - Xp q) * geomK ⌊kk C q⌋₊ (Xp q) := by
    rw [← hgeo q hq1 le_rfl]; field_simp [hXne q hq1 le_rfl]
  rw [hDq1] at htel
  have hP : (∏ j ∈ Icc 1 q, (1 - Xp j) / (1 - D j)) * (1 - D 1) *
      ∏ s ∈ Icc 1 (q - 1), geomK ⌊kk C s⌋₊ (Xp s) = 1 - Xp q := by
    apply mul_right_cancel₀ hgq.ne'
    rw [← htel]; ring
  have hP' : (∏ j ∈ Icc 1 q, (1 - Xp j) / (1 - D j)) * (1 - D 1) *
      ∏ s ∈ Icc 1 (q - 1), geomK ⌊kk C s⌋₊ ((2:ℝ) ^ (-y (some (T.B s)))) =
      1 - (2:ℝ) ^ (-y (some (T.B q))) := hP
  have hG' : 0 < ∏ s ∈ Icc 1 (q - 1), geomK ⌊kk C s⌋₊ ((2:ℝ) ^ (-y (some (T.B s)))) := hgrest
  rw [← hD1, eq_div_iff (mul_pos hD1pos hG').ne', ← hP']
  ring

theorem prod_Fin_lt_eq_Icc {i0 : ℕ} (g : ℕ → ℝ) (p : Fin (i0 - 1)) :
    ∏ s ∈ Finset.univ.filter (· < p), g (s.1 + 1) = ∏ j ∈ Icc 1 p.1, g j := by
  apply Finset.prod_nbij' (fun s => s.1 + 1) (fun j => ⟨min (j - 1) (i0 - 2), by have := p.2; omega⟩)
  · intro s hs
    have := (Finset.mem_filter.mp hs).2
    simp only [Finset.mem_Icc]
    constructor <;> [omega; exact Fin.lt_def.mp this |>.le |> fun h => by omega]
  · intro j hj
    have hj' := Finset.mem_Icc.mp hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def]
    have := p.2; omega
  · intro s hs
    have := (Finset.mem_filter.mp hs).2
    have := Fin.lt_def.mp this
    apply Fin.ext; simp; omega
  · intro j hj
    have hj' := Finset.mem_Icc.mp hj
    have := p.2
    simp; omega
  · intro s _; rfl

/-- §7: the truncation identity in the form (25). -/
theorem colFlow_eq25 {i0 i : ℕ} (H : Low T C i0) (K : ColHyp C i0 i) (Bd : T.TransferBounds R)
    (hA1R : |T.val (T.A 1)| + 1 ≤ R) (hA1 : 0 < T.val (T.A 1)) (hi02 : 2 ≤ i0)
    {t : T.Tr} (ht : T.col t = i) :
    ∀ X : Fin (i0 - 1) → ℝ, (∀ j, 0 < X j ∧ X j < 1) →
      1 - mono X (colFlow C i0 i hi02 t).h =
        ∑ π ∈ (colFlow C i0 i hi02 t).T, (colFlow C i0 i hi02 t).c π *
          mono X ((colFlow C i0 i hi02 t).f π) * (1 - X ((colFlow C i0 i hi02 t).p π)) /
          ∏ s ∈ Finset.univ.filter (· < (colFlow C i0 i hi02 t).p π),
            geomK ((colFlow C i0 i hi02 t).k s) (X s) := by
  classical
  intro X hX
  have hX0 : ∀ s, 0 < X s := fun s => (hX s).1
  have hi1 := col_i1 H K
  set y := T.yX X with hy
  have hy0 : y none = 1 := yX_none X
  have hlowB : ∀ s, 1 ≤ s → s < i0 →
      some (T.B s) = T.lowB (⟨min (s - 1) (i0 - 2), by omega⟩ : Fin (i0 - 1)) := by
    intro s h1 h2; simp only [lowB]; congr 2; omega
  have hpos : ∀ s, 1 ≤ s → s < i0 → 0 < y (some (T.B s)) := by
    intro s h1 h2
    rw [hlowB s h1 h2, hy, yX_lowB H X]
    have hs := hX ⟨min (s - 1) (i0 - 2), by omega⟩
    have := Real.logb_neg (b := 2) (by norm_num) hs.1 hs.2
    linarith
  have hlim := limit16 H K y hy0 Bd ht hpos
  have hshape := U_shape H Bd K ht
  -- the left side
  have hL : (2:ℝ) ^ (-aC C i0 i y (T.e (T.U t) - T.e (T.B i))) = mono X (colFlow C i0 i hi02 t).h := by
    rw [hy, two_rpow_aC H K X hX0 _ (fun o ho _ hoi hlow => hshape.1 o ho hoi hlow)]
    have h0 : C.cz (T.e (T.U t) - T.e (T.B i)) none = 0 :=
      hshape.1 none H.hnone (by simp) (fun s _ _ => by simp)
    rw [h0]
    simp only [Rat.cast_zero, neg_zero, Real.rpow_zero, one_mul]
    rfl
  rw [← hL, hlim]
  -- restrict to the survivors
  rw [← Finset.sum_filter_add_sum_filter_not (T.newTerms t)
    (fun π => bC C i0 i (T.d π - T.e (T.B i)) = 0 ∧ i ∉ T.I π)]
  have hzero : ∑ π ∈ (T.newTerms t).filter (fun π => ¬ (bC C i0 i (T.d π - T.e (T.B i)) = 0 ∧ i ∉ T.I π)),
      (if bC C i0 i (T.d π - T.e (T.B i)) = 0 then
        (2:ℝ) ^ (-aC C i0 i y (T.d π - T.e (T.B i))) else 0) *
        ∏ j ∈ (T.I π).filter (fun j => 1 ≤ j ∧ j ≤ i), mu H i y hy0 j = 0 := by
    apply Finset.sum_eq_zero
    intro π hπ
    have hnot := (Finset.mem_filter.mp hπ).2
    by_cases hb : bC C i0 i (T.d π - T.e (T.B i)) = 0
    · have hiI : i ∈ T.I π := by by_contra h; exact hnot ⟨hb, h⟩
      apply mul_eq_zero_of_right
      apply Finset.prod_eq_zero (i := i)
      · exact Finset.mem_filter.mpr ⟨hiI, hi1, le_rfl⟩
      · unfold mu; rw [if_pos rfl]
    · rw [if_neg hb, zero_mul]
  rw [hzero, add_zero]
  apply Finset.sum_congr rfl
  intro π hπ
  have hπ' := Finset.mem_filter.mp hπ
  have hπnew := hπ'.1
  have hb := hπ'.2.1
  have hiI := hπ'.2.2
  have hπfin := newTerms_final hπnew
  obtain ⟨hi0gt, h1I, hi0I⟩ := survivors H K Bd hA1R hA1 ht hπnew hb hiI
  set q := T.qL i0 π with hq
  have hmemq : ∀ j, 1 ≤ j → j < i0 → (j ∈ T.I π ↔ j ≤ q) := fun j h1 h2 =>
    mem_I_iff_le_qL H Bd hπfin h1 h2
  have hq1 : 1 ≤ q := (hmemq 1 le_rfl hi0gt).mp h1I
  have hqi0 : q < i0 := by
    have : q ≤ ((Finset.Icc 1 (i0 - 1)) : Finset ℕ).card := by
      apply Finset.card_le_card
      intro j hj; have := (Finset.mem_filter.mp hj).2; simp only [Finset.mem_Icc]; omega
    simp at this; omega
  -- the product over the passed markers
  have hprod : ∏ j ∈ (T.I π).filter (fun j => 1 ≤ j ∧ j ≤ i), mu H i y hy0 j =
      ∏ j ∈ Icc 1 q, lam H y hy0 j := by
    rw [← Finset.prod_filter_mul_prod_filter_not ((T.I π).filter (fun j => 1 ≤ j ∧ j ≤ i))
      (fun j => j < i0)]
    have hhigh : ∏ j ∈ ((T.I π).filter (fun j => 1 ≤ j ∧ j ≤ i)).filter (fun j => ¬ j < i0),
        mu H i y hy0 j = 1 := by
      apply Finset.prod_eq_one
      intro j hj
      have hj' := Finset.mem_filter.mp hj
      have hj'' := Finset.mem_filter.mp hj'.1
      have hji : j ≠ i := fun h => hiI (h ▸ hj''.1)
      have hji0 : j ≠ i0 := fun h => hi0I (h ▸ hj''.1)
      unfold mu lam
      rw [if_neg hji, if_neg hj'.2, if_neg hji0]
    rw [hhigh, mul_one]
    have hset : ((T.I π).filter (fun j => 1 ≤ j ∧ j ≤ i)).filter (fun j => j < i0) = Icc 1 q := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_Icc]
      constructor
      · rintro ⟨⟨hjI, h1, _⟩, h3⟩; exact ⟨h1, (hmemq j h1 h3).mp hjI⟩
      · rintro ⟨h1, h2⟩
        exact ⟨⟨(hmemq j h1 (by omega)).mpr h2, h1, by have := K.hi0i; omega⟩, by omega⟩
    rw [hset]
    apply Finset.prod_congr rfl
    intro j hj
    have hj' := Finset.mem_Icc.mp hj
    unfold mu; rw [if_neg (by have := K.hi0i; omega)]
  rw [if_pos hb, hprod, lam_prod_tel H Bd hA1R hA1 y hy0 hpos hq1 hqi0]
  -- the support of E
  have hgood : ∀ j, 1 ≤ j → j ≤ T.col t → T.Good C j := fun j h1 h2 =>
    H.hgood j h1 (by rw [ht] at h2; have := K.hir; omega)
  have hts := (trunc_shape H.hnone H.hB Bd t (by rw [ht]; exact hi1) hgood).2 π hπnew
  rw [ht] at hts
  have hEsupp : ∀ o ∈ C.Bs, o ≠ none → o ≠ some (T.B i) →
      (∀ s, 1 ≤ s → s < i0 → o ≠ some (T.B s)) → C.cz (T.d π - T.e (T.B i)) o = 0 := by
    intro o ho hon hoi hlow
    by_cases hoP : o ∈ T.PosSet (i + 1)
    · obtain ⟨p, hp1, hp2, rfl⟩ := T.mem_PosSet.mp hoP
      have hpi : p ≠ i := fun h => hoi (h ▸ rfl)
      have hp0 : i0 ≤ p := by
        by_contra hlt; push_neg at hlt; exact hlow p hp1 hlt rfl
      -- a high coordinate: the sum bC is zero and every term is nonnegative
      have hHi : some (T.B p) ∈ T.Hi i0 i := by
        simp only [Hi, Finset.mem_image, Finset.mem_Icc]; exact ⟨p, ⟨hp0, by omega⟩, rfl⟩
      have hnn : ∀ o' ∈ C.Bs.filter (fun o => o ∈ T.Hi i0 i), 0 ≤ (C.cz (T.d π - T.e (T.B i)) o' : ℝ) := by
        intro o' ho'
        have ho'' := Finset.mem_filter.mp ho'
        obtain ⟨p', hp', rfl⟩ := Finset.mem_image.mp ho''.2
        rw [Finset.mem_Icc] at hp'
        exact_mod_cast hts.2 _ (T.mem_PosSet.mpr ⟨p', by have := H.hi0; omega, by omega, rfl⟩) ho''.1
      have := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hb (some (T.B p))
        (Finset.mem_filter.mpr ⟨ho, hHi⟩)
      exact_mod_cast this
    · exact hts.1 o ho hoP hon
  rw [hy, two_rpow_aC H K X hX0 _ hEsupp]
  -- assemble
  have hc : (colFlow C i0 i hi02 t).c π = (2:ℝ) ^ (-(C.cz (T.d π - T.e (T.B i)) none : ℝ)) /
      (1 - (2:ℝ) ^ (-(T.val (T.A 1) : ℝ))) := rfl
  have hf : (colFlow C i0 i hi02 t).f π = fun s => (C.cz (T.d π - T.e (T.B i)) (T.lowB s) : ℝ) := rfl
  have hk : ∀ s, (colFlow C i0 i hi02 t).k s = ⌊kk C (s.1 + 1)⌋₊ := fun s => rfl
  have hpv : ((colFlow C i0 i hi02 t).p π).1 = q - 1 := by
    show min (T.qL i0 π - 1) (i0 - 2) = q - 1
    omega
  have hXq : X ((colFlow C i0 i hi02 t).p π) = (2:ℝ) ^ (-T.yX X (some (T.B q))) := by
    rw [hlowB q hq1 hqi0, two_rpow_neg_yX H X hX0]
    congr 1
  have hden : ∏ s ∈ Finset.univ.filter (· < (colFlow C i0 i hi02 t).p π),
      geomK ((colFlow C i0 i hi02 t).k s) (X s) =
      ∏ j ∈ Icc 1 (q - 1), geomK ⌊kk C j⌋₊ ((2:ℝ) ^ (-T.yX X (some (T.B j)))) := by
    have hXs : ∀ s : Fin (i0 - 1), X s = (2:ℝ) ^ (-T.yX X (some (T.B (s.1 + 1)))) := by
      intro s; rw [show some (T.B (s.1 + 1)) = T.lowB s from rfl, two_rpow_neg_yX H X hX0]
    have : ∀ s : Fin (i0 - 1), geomK ((colFlow C i0 i hi02 t).k s) (X s) =
        (fun j => geomK ⌊kk C j⌋₊ ((2:ℝ) ^ (-T.yX X (some (T.B j))))) (s.1 + 1) := by
      intro s; rw [hk, hXs]
    rw [Finset.prod_congr rfl (fun s _ => this s)]
    exact (prod_Fin_lt_eq_Icc (fun j => geomK ⌊kk C j⌋₊ ((2:ℝ) ^ (-T.yX X (some (T.B j)))))
      ((colFlow C i0 i hi02 t).p π)).trans (by rw [hpv])
  rw [hc, hf, hXq, hden]
  unfold mono
  have hA1' : (1:ℝ) - (2:ℝ) ^ (-(T.val (T.A 1) : ℝ)) ≠ 0 := by
    have : (2:ℝ) ^ (-(T.val (T.A 1) : ℝ)) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by
        have : (0:ℝ) < T.val (T.A 1) := by exact_mod_cast hA1
        linarith)
    linarith
  field_simp

/-- §7: the flow of a column truncation is balanced, i.e. satisfies (26). -/
theorem colFlow_balanced {i0 i : ℕ} (H : Low T C i0) (K : ColHyp C i0 i) (Bd : T.TransferBounds R)
    (hA1R : |T.val (T.A 1)| + 1 ≤ R) (hA1 : 0 < T.val (T.A 1)) (hi02 : 2 ≤ i0)
    {t : T.Tr} (ht : T.col t = i) : (colFlow C i0 i hi02 t).Balanced :=
  (colFlow C i0 i hi02 t).balanced_of_eq25 (colFlow_pos H Bd hA1R hA1 hi02 t)
    (colFlow_eq25 H K Bd hA1R hA1 hi02 ht)

end TruncData

end Scholz.S58
