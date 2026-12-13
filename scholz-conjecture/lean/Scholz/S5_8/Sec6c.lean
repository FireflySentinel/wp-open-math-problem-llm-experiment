module

public import Mathlib
public import Scholz.S5_8.Sec6a
public import Scholz.S5_8.Sec6b
public import Scholz.S5_8.PathIface
public import Scholz.S5_8.Eq18Data

@[expose] public section

/-!
# §6: |𝒫| ≥ 2m − 1, (22)

The missed markers of a term are a linear function of its 𝒫 slots (PathData.hmiss). Interpreting
the marker j as ū_j − ū_{j−1} in the second formal space, the term of (21) for a pair (p, i) with
h_{pi} > 0 gives ū_i − ū_p = c̄ − ᾱ_a − β̄_b, and every incidence a ∼ b arises (18). These vectors
have rank 2m − 1, so |𝒫| ≥ 2m − 1.
-/

open Finset

namespace Scholz.S58

/-- Telescoping over (p, i]. -/
theorem sum_Ioc_sub {M : Type*} [AddCommGroup M] (u : ℕ → M) {p i : ℕ} (hpi : p ≤ i) :
    ∑ j ∈ Ioc p i, (u j - u (j - 1)) = u i - u p := by
  induction i, hpi using Nat.le_induction with
  | base => simp
  | succ i hpi ih =>
    rw [Finset.sum_Ioc_succ_top hpi, ih, Nat.add_sub_cancel]; abel

namespace TruncData

variable {T : TruncData} {R : ℕ} {C : Coords T.val R}

/-- (22). -/
theorem eq22 {i0 : ℕ} (H : Low T C i0) (Bd : T.TransferBounds R)
    (hA1R : |T.val (T.A 1)| + 1 ≤ R) (hA1 : 0 < T.val (T.A 1))
    (PD : PathData T i0) (V : Vec18Out (T.expData C) T.r)
    (hrc : ∀ e ∈ Hset (T.expData C) T.r, e.1 < i0 ∧ i0 ≤ e.2) :
    2 * m - 1 ≤ PD.P.card := by
  classical
  set r := T.r
  -- the marker vectors
  set μv : PD.Gate → Option (Sym2 r) → ℚ := fun g => ∑ j ∈ PD.μ g, (V.ub j - V.ub (j - 1)) with hμv
  let Λ : ({g // g ∈ PD.P} → ℚ) →ₗ[ℚ] (Option (Sym2 r) → ℚ) :=
    { toFun := fun f => ∑ g, f g • μv g.1
      map_add' := by intro f f'; simp [add_smul, Finset.sum_add_distrib]
      map_smul' := by intro a f; simp [Finset.smul_sum, smul_smul] }
  have hcard : Fintype.card {g // g ∈ PD.P} = PD.P.card := Fintype.card_coe PD.P
  rw [← hcard]
  apply card_ge_of_cover r Λ
  intro x hx
  obtain ⟨e, he, hsum⟩ := V.h18b x hx
  obtain ⟨hpi, hir, hpos⟩ := mem_Hset.mp he
  obtain ⟨hp, hi0i⟩ := hrc e he
  set p := e.1
  set i := e.2
  -- the term of (21)
  have hh : (p = 0 ∧ 0 < C.cz (T.e (T.A (i + 1))) none) ∨
      (1 ≤ p ∧ 0 < C.cz (T.e (T.A (i + 1))) (some (T.B p))) := by
    rcases Nat.eq_zero_or_pos p with h0 | h0
    · left; refine ⟨h0, ?_⟩
      rw [← T.expData_h0 (C := C) (by omega) hir]; rw [h0] at hpos; exact_mod_cast hpos
    · right; refine ⟨h0, ?_⟩
      rw [← T.expData_h (C := C) h0 hpi hir]; exact_mod_cast hpos
  obtain ⟨π, hπ, hQ⟩ := eq21 H Bd hA1R hA1 hi0i hir hp hh
  have hπi : π ∈ T.pres (T.en i) := by
    unfold newTerms at hπ
    rw [T.col_en i hir] at hπ
    split_ifs at hπ with h
    · exact hπ
    · exact (Finset.mem_sdiff.mp hπ).1
  refine ⟨fun g => if g.1 ∈ PD.selP π then 1 else 0, ?_⟩
  show ∑ g : {g // g ∈ PD.P}, (if g.1 ∈ PD.selP π then (1:ℚ) else 0) • μv g.1 = wInc r x
  -- reduce to a sum over selP π
  have h1 : ∑ g : {g // g ∈ PD.P}, (if g.1 ∈ PD.selP π then (1:ℚ) else 0) • μv g.1 =
      ∑ g ∈ PD.selP π, μv g := by
    rw [Finset.sum_coe_sort PD.P (fun g => (if g ∈ PD.selP π then (1:ℚ) else 0) • μv g)]
    rw [← Finset.sum_subset (PD.selP_sub π) (fun g _ hg => by simp [hg])]
    apply Finset.sum_congr rfl
    intro g hg; simp [hg]
  rw [h1]
  -- exchange the sums
  have hμsub : ∀ g, PD.μ g ⊆ Icc 1 r := by
    intro g j hj; have := (PD.μ_iff g j).mp hj; simp only [Finset.mem_Icc]; omega
  have h2 : ∑ g ∈ PD.selP π, μv g = ∑ j ∈ Icc 1 r,
      ((∑ g ∈ PD.selP π, if j ∈ PD.μ g then 1 else 0 : ℕ) : ℚ) • (V.ub j - V.ub (j - 1)) := by
    simp only [hμv]
    calc ∑ g ∈ PD.selP π, ∑ j ∈ PD.μ g, (V.ub j - V.ub (j - 1))
        = ∑ g ∈ PD.selP π, ∑ j ∈ Icc 1 r, (if j ∈ PD.μ g then (V.ub j - V.ub (j - 1)) else 0) := by
          apply Finset.sum_congr rfl
          intro g _
          rw [← Finset.sum_filter]
          congr 1
          ext j; simp only [Finset.mem_filter]
          constructor
          · intro hj; exact ⟨hμsub g hj, hj⟩
          · intro hj; exact hj.2
      _ = ∑ j ∈ Icc 1 r, ∑ g ∈ PD.selP π, (if j ∈ PD.μ g then (V.ub j - V.ub (j - 1)) else 0) :=
          Finset.sum_comm
      _ = _ := by
          apply Finset.sum_congr rfl
          intro j _
          push_cast
          rw [Finset.sum_smul]
          apply Finset.sum_congr rfl
          intro g _
          split_ifs <;> simp
  rw [h2]
  -- the count is the indicator of (p, i]
  have hcnt : ∀ j ∈ Icc 1 r, ((∑ g ∈ PD.selP π, if j ∈ PD.μ g then 1 else 0 : ℕ) : ℚ) =
      if p < j ∧ j ≤ i then 1 else 0 := by
    intro j hj
    have hj' := Finset.mem_Icc.mp hj
    rw [← PD.hmiss π j hj'.1 hj'.2]
    have hI : j ∈ T.I π ↔ ¬ (p < j ∧ j ≤ i) := by
      by_cases hji : j ≤ i
      · have : j ∈ T.Qf i π ↔ j ∈ T.I π := by
          simp only [Qf, Finset.mem_filter]; exact ⟨fun h => h.1, fun h => ⟨h, hj'.1, hji⟩⟩
        rw [← this, hQ, Finset.mem_Icc]; omega
      · have := T.pass_later (T.en i) π hπi j (by rw [T.col_en i hir]; omega) hj'.2
        simp only [this, true_iff]; omega
    by_cases hc : p < j ∧ j ≤ i
    · rw [if_neg (fun h => (hI.mp h) hc), if_pos hc]; simp
    · rw [if_pos (hI.mpr hc), if_neg hc]; simp
  rw [Finset.sum_congr rfl (fun j hj => by rw [hcnt j hj])]
  have h3 : ∑ j ∈ Icc 1 r, (if p < j ∧ j ≤ i then (1:ℚ) else 0) • (V.ub j - V.ub (j - 1)) =
      ∑ j ∈ Ioc p i, (V.ub j - V.ub (j - 1)) := by
    rw [← Finset.sum_filter_add_sum_filter_not (Icc 1 r) (fun j => p < j ∧ j ≤ i)]
    have hz : ∑ j ∈ (Icc 1 r).filter (fun j => ¬ (p < j ∧ j ≤ i)),
        (if p < j ∧ j ≤ i then (1:ℚ) else 0) • (V.ub j - V.ub (j - 1)) = 0 := by
      apply Finset.sum_eq_zero; intro j hj
      rw [if_neg (Finset.mem_filter.mp hj).2, zero_smul]
    rw [hz, add_zero]
    have hf : (Icc 1 r).filter (fun j => p < j ∧ j ≤ i) = Ioc p i := by
      ext j; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]; omega
    rw [hf]
    apply Finset.sum_congr rfl
    intro j hj
    rw [if_pos (Finset.mem_Ioc.mp hj), one_smul]
  rw [h3, sum_Ioc_sub V.ub hpi.le]
  have hvb := V.hvb i hir
  have hur := V.hur
  unfold wInc
  have : V.ub i = V.ub r - V.vb i := by rw [hvb]; abel
  rw [this, hur]
  have hsum' : V.ub p = Pi.single (symA r x.1) 1 + Pi.single (symB r x.2) 1 - V.vb i := by
    rw [← hsum]; abel
  rw [hsum']
  abel

end TruncData

end Scholz.S58
