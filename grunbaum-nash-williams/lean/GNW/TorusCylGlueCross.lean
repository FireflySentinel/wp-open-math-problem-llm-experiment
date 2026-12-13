module

public import GNW.TorusCylGlueBase

@[expose] public section

/-!
# 粘回第 4 步的交数部分与格引理（PROOF.md 3.3 末段）

* `CylArc.det_cls_curveCls_of_locPos`：满足 `LocPos` 的圈组 `C` 在每个 `S` 的顶点处出边在扇区内、
  入边反向后在扇区外，所以交数公式给出 `[cls C, cls S] = Σ_i #(C ∩ sector i) ≥ 0`；为零时 `C` 不经过
  `S` 的顶点。
* 整数格：`det_sum_left`；`x ≠ 0`、`[x,y] = [x,z] = 0` 推出 `[y,z] = 0`；平行的本原向量相等或相反；
  `r • x = k • a`（`x, a` 本原，`r > 0`）推出 `r = k` 且 `x = a`。
-/

open Equiv Function

set_option linter.unusedSectionVars false

namespace GNW

lemma det_sum_left {ι : Type*} (s : Finset ι) (f : ι → ℤ × ℤ) (y : ℤ × ℤ) :
    det (∑ i ∈ s, f i) y = ∑ i ∈ s, det (f i) y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [det_zero_left]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, det_add_left, ih]

/-- `x ≠ 0` 与 `y`、`z` 都平行时，`y`、`z` 平行。 -/
lemma det_eq_zero_of_ne_zero {x y z : ℤ × ℤ} (hx : x ≠ 0) (hy : det x y = 0) (hz : det x z = 0) :
    det y z = 0 := by
  by_contra h
  apply hx
  have h1 : det y z * x.1 = 0 := by
    unfold det at hy hz ⊢
    linear_combination y.1 * hz - z.1 * hy
  have h2 : det y z * x.2 = 0 := by
    unfold det at hy hz ⊢
    linear_combination y.2 * hz - z.2 * hy
  exact Prod.ext ((mul_eq_zero.1 h1).resolve_left h) ((mul_eq_zero.1 h2).resolve_left h)

/-- 平行的本原向量相等或相反。 -/
lemma eq_or_eq_neg_of_det_eq_zero {x y : ℤ × ℤ} (hx : Lattice.Primitive x)
    (hy : Lattice.Primitive y) (h : det x y = 0) : x = y ∨ x = -y := by
  obtain ⟨t, rfl⟩ := Lattice.eq_smul_of_det_eq_zero hy h
  have h1 : Int.gcd (t * y.1) (t * y.2) = 1 := hx
  have hy' : Int.gcd y.1 y.2 = 1 := hy
  rw [Int.gcd_mul_left, hy', mul_one] at h1
  rcases Int.natAbs_eq_iff.1 h1 with ht | ht
  · left
    rw [ht]
    simp
  · right
    rw [ht]
    simp

/-- `r • x = k • a`（`x, a` 本原，`r > 0`）推出 `r = k` 且 `x = a`。 -/
lemma eq_of_nsmul_eq_nsmul {x a : ℤ × ℤ} (hx : Lattice.Primitive x) (ha : Lattice.Primitive a)
    {r k : ℕ} (hr : 0 < r) (hk : 0 < k) (h : r • x = k • a) : r = k ∧ x = a := by
  have hc1 : (r : ℤ) * x.1 = (k : ℤ) * a.1 := by
    have := congrArg Prod.fst h
    simpa [Prod.smul_fst, nsmul_eq_mul] using this
  have hc2 : (r : ℤ) * x.2 = (k : ℤ) * a.2 := by
    have := congrArg Prod.snd h
    simpa [Prod.smul_snd, nsmul_eq_mul] using this
  have hr' : (r : ℤ) ≠ 0 := by exact_mod_cast hr.ne'
  have hdet : det x a = 0 := by
    have e : (r : ℤ) * det x a = 0 := by
      unfold det
      linear_combination a.2 * hc1 - a.1 * hc2
    exact (mul_eq_zero.1 e).resolve_left hr'
  have ha0 := ha.ne_zero
  rcases eq_or_eq_neg_of_det_eq_zero hx ha hdet with hxa | hxa
  · subst hxa
    refine ⟨?_, rfl⟩
    by_contra hne
    have hrk : ((r : ℤ) - k) ≠ 0 := sub_ne_zero.2 (by exact_mod_cast hne)
    apply ha0
    exact Prod.ext
      ((mul_eq_zero.1 (show ((r : ℤ) - k) * x.1 = 0 by linear_combination hc1)).resolve_left hrk)
      ((mul_eq_zero.1 (show ((r : ℤ) - k) * x.2 = 0 by linear_combination hc2)).resolve_left hrk)
  · subst hxa
    exfalso
    simp only [Prod.fst_neg, Prod.snd_neg] at hc1 hc2
    have hrk : ((r : ℤ) + k) ≠ 0 := by positivity
    apply ha0
    exact Prod.ext
      ((mul_eq_zero.1 (show ((r : ℤ) + k) * a.1 = 0 by linear_combination -hc1)).resolve_left hrk)
      ((mul_eq_zero.1 (show ((r : ℤ) + k) * a.2 = 0 by linear_combination -hc2)).resolve_left hrk)

namespace CMap

variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D} {n : ℕ} {S : M.VFCurve n}

/-- **满足 `LocPos` 的圈组与 `S` 的交数非负，为零时不经过 `S` 的顶点**。 -/
theorem CylArc.det_cls_curveCls_of_locPos (CA : CylArc S) {τ : M.TorusCoords} (hτ : τ.IsGood)
    {C : Finset D} (hC : M.IsFamily C) (hCp : CA.LocPos C) :
    0 ≤ det (τ.cls C) (τ.curveCls S) ∧
      (det (τ.cls C) (τ.curveCls S) = 0 → ∀ d ∈ C, ∀ i, M.vert d ≠ S.vertex i) := by
  classical
  have hcr := hτ.1 n S C hC.balanced
  have hsec : ∀ i, ∑ d ∈ S.sector i, M.flow C d = (((S.sector i).filter (· ∈ C)).card : ℤ) := by
    intro i
    have h0 : (S.sector i).filter (fun d => M.α d ∈ C) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro d hd hαd
      have hv : M.vert d = S.vertex i := VFCurve.mem_sector_vert hd
      have hs : CA.Split (M.α (M.α d)) := by
        rw [M.α_α']
        exact Or.inl ⟨i, hv⟩
      have hL := hCp.2 (M.α d) hαd hs
      rw [M.α_α'] at hL
      exact hL.1 i hv hd
    simp only [CMap.flow, Finset.sum_sub_distrib, Finset.sum_boole]
    rw [h0]
    simp
  have hcross : S.crossing C = ∑ i, (((S.sector i).filter (· ∈ C)).card : ℤ) := by
    unfold VFCurve.crossing
    exact Finset.sum_congr rfl fun i _ => hsec i
  rw [← hcr, hcross]
  refine ⟨Finset.sum_nonneg (fun i _ => by positivity), fun h0 d hd i hdi => ?_⟩
  have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => by positivity)).1 h0 i
    (Finset.mem_univ _)
  have hH := hCp.1 d hd (Or.inl ⟨i, hdi⟩)
  have hmem : d ∈ (S.sector i).filter (· ∈ C) := Finset.mem_filter.2 ⟨hH.1 i hdi, hd⟩
  have : 0 < ((S.sector i).filter (· ∈ C)).card := Finset.card_pos.2 ⟨d, hmem⟩
  omega

end CMap

end GNW
