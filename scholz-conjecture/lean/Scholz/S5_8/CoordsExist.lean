module

public import Mathlib
public import Scholz.S5_8.Coords

@[expose] public section

/-!
# §5.1: existence of the coordinate system, height bounds, and independence of 𝟏, B_1, …, B_r

See Coords.lean for the plan. Main results:
* exists_coords: for any set P of prescribed symbols there is a coordinate system C, and every
  prescribed p not among the unit columns C.Bs carries a nonzero integer relation supported on P
  with coefficients at most n! (max R 1)^n, n = card (Option σ).
* Coords.det_bound, Coords.cramer_bound: the heights of the coordinates of symbols.
* no_small_relation_of_scale_sep: values 1 = B_0 < B_1 < ⋯ with B_{j+1} > H (r+1) B_j and
  B_1 > H (r+1) admit no nonzero integer relation with coefficients at most H.
-/

open Finset Matrix

namespace Scholz.S58

variable {σ : Type*} [Fintype σ] [DecidableEq σ]

/-- The rational value functional. -/
def evQ (val : σ → ℤ) : QV σ →ₗ[ℚ] ℚ where
  toFun x := ∑ o, x o * (valO val o : ℚ)
  map_add' x y := by simp [add_mul, Finset.sum_add_distrib]
  map_smul' a x := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro o _; ring

theorem evQ_toQ (val : σ → ℤ) (x : ZV σ) : evQ val (toQ x) = (evZ val x : ℚ) := by
  simp [evQ, evZ, toQ]

theorem evQ_rel (val : σ → ℤ) (R : ℕ) {w : QV σ} (hw : w ∈ relSpace val R) : evQ val w = 0 := by
  have : relSpace val R ≤ LinearMap.ker (evQ val) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨x, hx, rfl⟩
    simp only [SetLike.mem_coe, LinearMap.mem_ker, evQ_toQ]
    exact_mod_cast hx.2
  exact this hw

theorem evZ_of_rel (val : σ → ℤ) (R : ℕ) {x : ZV σ} (hx : toQ x ∈ relSpace val R) :
    evZ val x = 0 := by
  have := evQ_rel val R hx
  rw [evQ_toQ] at this
  exact_mod_cast this

/-- Reindexing a finitely supported combination along an equivalence onto a set containing its
support. -/
theorem sum_equiv_linearCombination {ι : Type*} [DecidableEq ι] {b : Set ι}
    (e : Option σ ≃ b) (l : ι →₀ ℚ) (hl : (l.support : Set ι) ⊆ b) (f : ι → QV σ) :
    ∑ k, l (e k) • f (e k) = Finsupp.linearCombination ℚ f l := by
  classical
  rw [Finsupp.linearCombination_apply, Finsupp.sum]
  have himg : ∑ k, l (e k) • f (e k) =
      ∑ i ∈ Finset.univ.image (fun k => ((e k : b) : ι)), l i • f i := by
    rw [Finset.sum_image]
    intro k _ k' _ h
    exact e.injective (Subtype.ext h)
  rw [himg]
  symm
  apply Finset.sum_subset
  · intro i hi
    have hib : i ∈ b := hl hi
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨e.symm ⟨i, hib⟩, by simp⟩
  · intro i _ hi
    rw [Finsupp.notMem_support_iff.mp hi, zero_smul]

/-- The bound on the matrix entries. -/
def entBound (R : ℕ) : ℤ := max (R : ℤ) 1

theorem abs_det_le {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℤ) (M : ℤ)
    (h : ∀ i j, |A i j| ≤ M) : |A.det| ≤ (Fintype.card n).factorial * M ^ Fintype.card n := by
  have := Matrix.det_le (abv := AbsoluteValue.abs) (x := M) (fun i j => by simpa using h i j)
  simpa [nsmul_eq_mul] using this

theorem candZ_bound (val : σ → ℤ) (R : ℕ) {i : ZV σ ⊕ Option σ}
    (hi : (∃ x ∈ SRZ val R, i = Sum.inl x) ∨ (∃ o : Option σ, i = Sum.inr o)) (r : Option σ) :
    |candZ i r| ≤ entBound R := by
  rcases hi with ⟨x, hx, rfl⟩ | ⟨o, rfl⟩
  · exact (hx.1 r).trans (le_max_left _ _)
  · simp only [candZ, Sum.elim_inr]
    rw [Pi.single_apply]
    split_ifs <;> simp [entBound]

namespace Coords

variable {val : σ → ℤ} {R : ℕ} (C : Coords val R)

theorem entry_bound (r k : Option σ) : |C.MZ r k| ≤ entBound R := by
  apply candZ_bound val R _ r
  rcases C.col_mem k with ⟨x, hx, h⟩ | ⟨o, _, h⟩
  · exact Or.inl ⟨x, hx, h⟩
  · exact Or.inr ⟨o, h⟩

/-- Height bound for the common denominator. -/
theorem det_bound : |C.MZ.det| ≤
    (Fintype.card (Option σ)).factorial * entBound R ^ Fintype.card (Option σ) :=
  abs_det_le _ _ C.entry_bound

/-- Height bound for the Cramer numerators of a unit vector. -/
theorem cramer_unit_bound (s k : Option σ) :
    |Matrix.cramer C.MZ (Pi.single s 1) k| ≤
      (Fintype.card (Option σ)).factorial * entBound R ^ Fintype.card (Option σ) := by
  rw [Matrix.cramer_apply]
  apply abs_det_le
  intro i j
  rw [Matrix.updateCol_apply]
  split_ifs
  · rw [Pi.single_apply]; split_ifs <;> simp [entBound]
  · exact C.entry_bound i j

/-- The coordinates of a unit vector are integers over the common denominator det M:
coord e_s o = (cramer M e_s)(kidx o) / det M with integer numerator. -/
theorem coord_unit_eq (s o : Option σ) :
    C.coord (Pi.single s 1) o = (Matrix.cramer C.MZ (Pi.single s 1) (C.kidx o) : ℚ) /
      (C.MZ.det : ℚ) := by
  unfold coord
  rw [C.detQ]
  congr 1
  rw [Matrix.cramer_apply, Matrix.cramer_apply, C.MQ_eq]
  have : (C.MZ.map (Int.castRingHom ℚ)).updateCol (C.kidx o) (Pi.single s 1) =
      (C.MZ.updateCol (C.kidx o) (Pi.single s 1)).map (Int.castRingHom ℚ) := by
    ext i j
    simp only [Matrix.updateCol_apply, Matrix.map_apply]
    split_ifs <;> simp [Pi.single_apply]
  rw [this]
  exact (RingHom.map_det (Int.castRingHom ℚ) _).symm

end Coords

theorem exists_coords (val : σ → ℤ) (R : ℕ) (P : Finset (Option σ)) :
    ∃ C : Coords val R, ∀ p ∈ P, p ∉ C.Bs → ∃ y : ZV σ, y p ≠ 0 ∧ (∀ o, o ∉ P → y o = 0) ∧
      evZ val y = 0 ∧
      ∀ o, |y o| ≤ (Fintype.card (Option σ)).factorial * entBound R ^ Fintype.card (Option σ) := by
  classical
  set ι := ZV σ ⊕ Option σ
  -- step 0: a basis of W among the small relations
  obtain ⟨b0, hb0t, -, hb0span, hb0li⟩ := exists_linearIndepOn_extension
    (linearIndepOn_empty ℚ (cand (σ := σ))) (Set.empty_subset (Sum.inl '' SRZ val R))
  -- step 1: add the prescribed unit vectors
  obtain ⟨b1, hb1t, hb01, hb1span, hb1li⟩ := exists_linearIndepOn_extension hb0li
    (Set.subset_union_left : b0 ⊆ b0 ∪ Sum.inr '' (P : Set (Option σ)))
  -- step 2: add all unit vectors
  obtain ⟨b2, hb2t, hb12, hb2span, hb2li⟩ := exists_linearIndepOn_extension hb1li
    (Set.subset_union_left : b1 ⊆ b1 ∪ Set.range Sum.inr)
  have hb2sub : b2 ⊆ Sum.inl '' SRZ val R ∪ Set.range Sum.inr := by
    intro i hi
    rcases hb2t hi with h | h
    · rcases hb1t h with h' | h'
      · exact Or.inl (hb0t h')
      · obtain ⟨o, _, rfl⟩ := h'; exact Or.inr ⟨o, rfl⟩
    · exact Or.inr h
  have hfin : b2.Finite :=
    Set.Finite.subset (Set.Finite.union ((SRZ_finite val R).image _) (Set.finite_range _)) hb2sub
  letI : Fintype b2 := hfin.fintype
  -- b2 spans
  have hspan : (⊤ : Submodule ℚ (QV σ)) ≤ Submodule.span ℚ (Set.range (fun i : b2 => cand (i : ι))) := by
    have hunits : ∀ o : Option σ, (Pi.single o 1 : QV σ) ∈
        Submodule.span ℚ (Set.range (fun i : b2 => cand (i : ι))) := by
      intro o
      have : cand (Sum.inr o : ι) ∈ cand '' (b1 ∪ Set.range Sum.inr) := ⟨Sum.inr o, Or.inr ⟨o, rfl⟩, rfl⟩
      have h2 := hb2span this
      rw [Set.image_eq_range] at h2
      exact h2
    intro x _
    have : x = ∑ o, x o • (Pi.single o 1 : QV σ) := by
      funext r; simp [Finset.sum_apply, Pi.single_apply]
    rw [this]
    exact Submodule.sum_mem _ (fun o _ => Submodule.smul_mem _ _ (hunits o))
  let bb := Module.Basis.mk hb2li hspan
  have hcard : Fintype.card b2 = Fintype.card (Option σ) := by
    have h1 := Module.finrank_eq_card_basis bb
    rw [Module.finrank_fintype_fun_eq_card] at h1
    exact h1.symm
  let e : Option σ ≃ b2 := Fintype.equivOfCardEq hcard.symm
  -- the columns
  let col : Option σ → ι := fun k => (e k : ι)
  let Bs : Finset (Option σ) := Finset.univ.filter (fun o => (Sum.inr o : ι) ∈ b2)
  let kidx : Option σ → Option σ := fun o =>
    if h : (Sum.inr o : ι) ∈ b2 then e.symm ⟨Sum.inr o, h⟩ else o
  have col_kidx : ∀ o ∈ Bs, col (kidx o) = Sum.inr o := by
    intro o ho
    have h : (Sum.inr o : ι) ∈ b2 := by simpa [Bs] using ho
    simp [col, kidx, h]
  have col_mem : ∀ k, (∃ x ∈ SRZ val R, col k = Sum.inl x) ∨ (∃ o ∈ Bs, col k = Sum.inr o) := by
    intro k
    have hk : col k ∈ b2 := (e k).2
    rcases hb2sub hk with ⟨x, hx, hxk⟩ | ⟨o, ho⟩
    · exact Or.inl ⟨x, hx, hxk.symm⟩
    · refine Or.inr ⟨o, ?_, ho.symm⟩
      simp only [Bs, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [ho]; exact hk
  have col_inj : Function.Injective col := fun k k' h => e.injective (Subtype.ext h)
  have hli : LinearIndependent ℚ (fun k => cand (col k)) :=
    hb2li.comp (fun k => e k) e.injective
  -- the rational matrix and its invertibility
  have hMQ : (Matrix.of fun r k => (candZ (col k) r : ℚ)).col = fun k => cand (col k) := by
    funext k r
    simp [Matrix.col, cand_eq, toQ]
  have hunitQ : IsUnit (Matrix.of fun r k => (candZ (col k) r : ℚ)) := by
    rw [← linearIndependent_col_iff_isUnit, hMQ]; exact hli
  have hdetQ : (Matrix.of fun r k => (candZ (col k) r : ℚ)).det ≠ 0 := by
    rw [Matrix.isUnit_iff_isUnit_det] at hunitQ
    exact hunitQ.ne_zero
  have hdetZ : (Matrix.of fun r k => candZ (col k) r).det ≠ 0 := by
    intro h
    apply hdetQ
    have : (Matrix.of fun r k => (candZ (col k) r : ℚ)) =
        (Matrix.of fun r k => candZ (col k) r).map (Int.castRingHom ℚ) := by
      ext r k; simp
    have h3 := RingHom.map_det (Int.castRingHom ℚ) (Matrix.of fun r k => candZ (col k) r)
    rw [h, map_zero] at h3
    rw [this]; exact h3.symm
  -- representation of span elements
  have hrep : ∀ s ⊆ b2, ∀ x ∈ Submodule.span ℚ (cand '' s), ∃ c : Option σ → ℚ,
      (∀ k, col k ∉ s → c k = 0) ∧ (Matrix.of fun r k => (candZ (col k) r : ℚ)) *ᵥ c = x := by
    intro s hs x hx
    obtain ⟨l, hl, rfl⟩ := (Finsupp.mem_span_image_iff_linearCombination ℚ).mp hx
    refine ⟨fun k => l (col k), ?_, ?_⟩
    · intro k hk
      exact Finsupp.notMem_support_iff.mp (fun h => hk (hl h))
    · rw [← sum_equiv_linearCombination e l (fun i hi => hs (hl hi)) cand]
      funext r
      simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul, col, cand_eq, toQ]
      apply Finset.sum_congr rfl; intro k _; ring
  have hb0b2 : b0 ⊆ b2 := fun i hi => hb12 (hb01 hi)
  have hb1b2 : b1 ⊆ b2 := hb12
  have rel_span : ∀ w ∈ relSpace val R, ∃ c : Option σ → ℚ,
      (∀ k, (∃ o, col k = Sum.inr o) → c k = 0) ∧
      (Matrix.of fun r k => (candZ (col k) r : ℚ)) *ᵥ c = w := by
    intro w hw
    have hW : w ∈ Submodule.span ℚ (cand '' b0) := by
      have : relSpace val R ≤ Submodule.span ℚ (cand '' b0) := by
        apply Submodule.span_le.mpr
        rintro _ ⟨x, hx, rfl⟩
        exact hb0span ⟨Sum.inl x, ⟨x, hx, rfl⟩, rfl⟩
      exact this hw
    obtain ⟨c, hc0, hc⟩ := hrep b0 hb0b2 w hW
    refine ⟨c, ?_, hc⟩
    rintro k ⟨o, ho⟩
    apply hc0
    rw [ho]
    intro hmem
    obtain ⟨x, _, hx⟩ := hb0t hmem
    cases hx
  let C : Coords val R := ⟨col, Bs, kidx, col_kidx, col_mem, col_inj, hdetZ, rel_span⟩
  refine ⟨C, ?_⟩
  intro p hpP hpB
  have hpb2 : (Sum.inr p : ι) ∉ b2 := by
    intro h; apply hpB; simp [C, Bs, h]
  -- e_p lies in the span of b1
  have hep : (Pi.single p 1 : QV σ) ∈ Submodule.span ℚ (cand '' b1) := by
    have hmem : (Sum.inr p : ι) ∈ b0 ∪ Sum.inr '' (P : Set (Option σ)) :=
      Or.inr ⟨p, hpP, rfl⟩
    have := hb1span (Set.mem_image_of_mem cand hmem)
    simpa [cand] using this
  obtain ⟨c, hc0, hc⟩ := hrep b1 hb1b2 _ hep
  -- the integer Cramer vector
  set MZ : Matrix (Option σ) (Option σ) ℤ := Matrix.of fun r k => candZ (col k) r with hMZ
  set epZ : ZV σ := Pi.single p 1 with hepZ
  set N := Matrix.cramer MZ epZ with hN
  have hNZ : MZ *ᵥ N = MZ.det • epZ := Matrix.mulVec_cramer MZ epZ
  -- compare with the rational representation
  have hNc : ∀ k, (N k : ℚ) = (MZ.det : ℚ) * c k := by
    have hinj := C.MQ_inj
    have h1 : C.MQ *ᵥ (fun k => (N k : ℚ)) = C.MQ *ᵥ ((MZ.det : ℚ) • c) := by
      rw [Matrix.mulVec_smul]
      have : C.MQ = Matrix.of fun r k => (candZ (col k) r : ℚ) := rfl
      rw [this, hc]
      funext r
      have := congrFun hNZ r
      simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.smul_apply, smul_eq_mul, hMZ,
        hepZ] at this ⊢
      have h2 : ((∑ x, candZ (col x) r * N x : ℤ) : ℚ) =
          ((MZ.det * (Pi.single p (1:ℤ) : ZV σ) r : ℤ) : ℚ) := by
        rw [this]
      simp only [Int.cast_sum, Int.cast_mul] at h2
      rw [h2]
      by_cases hr : r = p
      · subst hr; simp only [Pi.single_eq_same, Int.cast_one, mul_one]; rw [hMZ]
      · simp [Pi.single_apply, hr]
    have := hinj h1
    intro k
    have := congrFun this k
    simpa using this
  have hNzero : ∀ k, col k ∉ b1 → N k = 0 := by
    intro k hk
    have := hNc k
    rw [hc0 k hk, mul_zero] at this
    exact_mod_cast this
  -- the relation
  set y : ZV σ := MZ.det • epZ -
      ∑ o ∈ Bs, N (kidx o) • (Pi.single o 1 : ZV σ) with hy
  refine ⟨y, ?_, ?_, ?_, ?_⟩
  · -- y p = det ≠ 0
    have hpBs : p ∉ Bs := by simpa [C] using hpB
    simp only [hy, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hepZ, Pi.single_eq_same, mul_one,
      Finset.sum_apply]
    rw [Finset.sum_eq_zero]
    · simpa using hdetZ
    · intro o ho
      have : o ≠ p := fun h => hpBs (h ▸ ho)
      simp [Pi.single_apply, Ne.symm this]
  · -- support in P
    intro o hoP
    simp only [hy, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hepZ, Finset.sum_apply]
    have hop : o ≠ p := fun h => hoP (h ▸ hpP)
    rw [Pi.single_apply, if_neg hop, mul_zero, zero_sub, neg_eq_zero]
    apply Finset.sum_eq_zero
    intro o' ho'
    by_cases hoo : o = o'
    · subst hoo
      have : N (kidx o) = 0 := by
        apply hNzero
        rw [col_kidx o ho']
        intro hmem
        rcases hb1t hmem with h | h
        · obtain ⟨x, _, hx⟩ := hb0t h; cases hx
        · obtain ⟨o'', ho'', heq⟩ := h
          cases heq
          exact hoP ho''
      simp [this]
    · simp [Pi.single_apply, hoo]
  · -- the value vanishes: y is a combination of relation columns
    apply evZ_of_rel val R
    have hsplit : MZ *ᵥ N = ∑ k, N k • candZ (col k) := by
      funext r; simp [Matrix.mulVec, dotProduct, hMZ, Finset.sum_apply, mul_comm]
    have hyrel : y = ∑ k ∈ Finset.univ.filter (fun k => ¬ ∃ o ∈ Bs, col k = Sum.inr o),
        N k • candZ (col k) := by
      have h1 := Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun k => ∃ o ∈ Bs, col k = Sum.inr o) (fun k => N k • candZ (col k))
      have hunits : ∑ k ∈ Finset.univ.filter (fun k => ∃ o ∈ Bs, col k = Sum.inr o),
          N k • candZ (col k) = ∑ o ∈ Bs, N (kidx o) • (Pi.single o 1 : ZV σ) := by
        symm
        apply Finset.sum_nbij' (fun o => kidx o) (fun k => (col k).elim (fun _ => none) id)
        · intro o ho
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨o, ho, col_kidx o ho⟩
        · intro k hk
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
          obtain ⟨o, ho, hko⟩ := hk
          simp [hko, ho]
        · intro o ho
          simp [col_kidx o ho]
        · intro k hk
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
          obtain ⟨o, ho, hko⟩ := hk
          simp only [hko, Sum.elim_inr, id]
          apply col_inj
          rw [col_kidx o ho, hko]
        · intro o ho
          simp [col_kidx o ho, candZ]
      rw [hy]
      have h2 : MZ.det • epZ = ∑ o ∈ Bs, N (kidx o) • (Pi.single o 1 : ZV σ) +
          ∑ k ∈ Finset.univ.filter (fun k => ¬ ∃ o ∈ Bs, col k = Sum.inr o),
            N k • candZ (col k) := by
        rw [← hNZ, hsplit, ← h1, hunits]
      rw [h2]; abel
    rw [hyrel]
    have : toQ (∑ k ∈ Finset.univ.filter (fun k => ¬ ∃ o ∈ Bs, col k = Sum.inr o),
        N k • candZ (col k)) =
        ∑ k ∈ Finset.univ.filter (fun k => ¬ ∃ o ∈ Bs, col k = Sum.inr o),
          (N k : ℚ) • toQ (candZ (col k)) := by
      funext r; simp [toQ, Finset.sum_apply]
    rw [this]
    apply Submodule.sum_mem
    intro k hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
    apply Submodule.smul_mem
    rcases col_mem k with ⟨x, hx, hkx⟩ | ⟨o, ho, hko⟩
    · exact Submodule.subset_span ⟨x, hx, by rw [hkx]; rfl⟩
    · exact absurd ⟨o, ho, hko⟩ hk
  · -- bounds
    intro o
    have hdb : |MZ.det| ≤ (Fintype.card (Option σ)).factorial *
        entBound R ^ Fintype.card (Option σ) := C.det_bound
    have hNb : ∀ k, |N k| ≤ (Fintype.card (Option σ)).factorial *
        entBound R ^ Fintype.card (Option σ) := fun k => C.cramer_unit_bound p k
    have hpBs : p ∉ Bs := by simpa [C] using hpB
    by_cases hop : o = p
    · subst hop
      simp only [hy, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hepZ, Pi.single_eq_same, mul_one,
        Finset.sum_apply]
      rw [Finset.sum_eq_zero]
      · simpa using hdb
      · intro o' ho'
        have : o' ≠ o := fun h => hpBs (h ▸ ho')
        simp [Pi.single_apply, Ne.symm this]
    · simp only [hy, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hepZ, Finset.sum_apply]
      rw [Pi.single_apply, if_neg hop, mul_zero, zero_sub, abs_neg]
      by_cases hoB : o ∈ Bs
      · rw [Finset.sum_eq_single o]
        · simpa using hNb (kidx o)
        · intro b _ hb; simp [Pi.single_apply, Ne.symm hb]
        · intro h; exact absurd hoB h
      · rw [Finset.sum_eq_zero]
        · simp only [abs_zero]
          have : (0:ℤ) < entBound R := lt_of_lt_of_le one_pos (le_max_right _ _)
          exact mul_nonneg (by positivity) (pow_nonneg this.le _)
        · intro b hb
          have : o ≠ b := fun h => hoB (h ▸ hb)
          simp [Pi.single_apply, this]

end Scholz.S58
