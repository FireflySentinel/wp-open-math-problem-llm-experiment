import Mathlib

/-!
# Section 4.1: boundedly many classes of short-word images

For a symmetric relation on n points with adjacency matrix A, the vectors A χ_X (X ⊆ Q)
fall into a bounded number of classes (depending only on ξ) of small l¹-diameter.
-/

open Finset

namespace Cerny

universe u

/-- Spectral theorem for a real symmetric matrix, written with plain finite sums:
an orthonormal eigenbasis `u i` with eigenvalues `lam i`. -/
theorem spectral_data {Q : Type*} [Fintype Q] [DecidableEq Q] (A : Q → Q → ℝ)
    (hA : ∀ x y, A x y = A y x) :
    ∃ (u : Q → Q → ℝ) (lam : Q → ℝ),
      (∀ i y, ∑ x, A y x * u i x = lam i * u i y) ∧
      (∀ w : Q → ℝ, ∑ i, (∑ x, u i x * w x) ^ 2 = ∑ x, w x ^ 2) ∧
      (∀ i, ∑ x, u i x ^ 2 = 1) := by
  have hH : (Matrix.of A).IsHermitian := by
    show Matrix.conjTranspose (Matrix.of A) = Matrix.of A
    ext x y
    simp only [Matrix.conjTranspose_apply, Matrix.of_apply, star_trivial]
    exact hA y x
  refine ⟨fun i x => hH.eigenvectorBasis i x, hH.eigenvalues, ?_, ?_, ?_⟩
  · intro i y
    have := congrFun (hH.mulVec_eigenvectorBasis i) y
    simpa [Matrix.mulVec, dotProduct] using this
  · intro w
    have h := hH.eigenvectorBasis.sum_sq_inner_right (WithLp.toLp 2 w)
    rw [EuclideanSpace.real_norm_sq_eq] at h
    simpa [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm] using h
  · intro i
    have h1 : ‖hH.eigenvectorBasis i‖ = 1 := hH.eigenvectorBasis.orthonormal.1 i
    have h2 : ‖hH.eigenvectorBasis i‖ ^ 2 = 1 := by rw [h1]; norm_num
    rw [EuclideanSpace.real_norm_sq_eq] at h2
    simpa using h2

/-- `⟨u_i, A w⟩ = λ_i ⟨u_i, w⟩` for symmetric `A`. -/
theorem coef_mul {Q : Type*} [Fintype Q] (A u : Q → Q → ℝ) (lam : Q → ℝ)
    (hA : ∀ x y, A x y = A y x) (ha : ∀ i y, ∑ x, A y x * u i x = lam i * u i y)
    (i : Q) (w : Q → ℝ) :
    ∑ y, u i y * ∑ x, A y x * w x = lam i * ∑ x, u i x * w x := by
  calc ∑ y, u i y * ∑ x, A y x * w x = ∑ x, (∑ y, A x y * u i y) * w x := by
        simp_rw [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
        rw [hA y x]; ring
    _ = lam i * ∑ x, u i x * w x := by
        simp_rw [ha, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        ring

/-- `‖A w‖² = Σ λ_i² ⟨u_i, w⟩²`. -/
theorem sum_sq_mul {Q : Type*} [Fintype Q] (A u : Q → Q → ℝ) (lam : Q → ℝ)
    (hA : ∀ x y, A x y = A y x) (ha : ∀ i y, ∑ x, A y x * u i x = lam i * u i y)
    (hb : ∀ w : Q → ℝ, ∑ i, (∑ x, u i x * w x) ^ 2 = ∑ x, w x ^ 2) (w : Q → ℝ) :
    ∑ y, (∑ x, A y x * w x) ^ 2 = ∑ i, lam i ^ 2 * (∑ x, u i x * w x) ^ 2 := by
  have h := hb (fun y => ∑ x, A y x * w x)
  rw [← h]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [coef_mul A u lam hA ha i w]; ring

/-- `Σ λ_i² = ‖A‖_F² ≤ n²` for a matrix with entries of square at most 1. -/
theorem sum_lam_sq_le {Q : Type*} [Fintype Q] (A u : Q → Q → ℝ) (lam : Q → ℝ)
    (ha : ∀ i y, ∑ x, A y x * u i x = lam i * u i y)
    (hb : ∀ w : Q → ℝ, ∑ i, (∑ x, u i x * w x) ^ 2 = ∑ x, w x ^ 2)
    (hc : ∀ i, ∑ x, u i x ^ 2 = 1) (hA1 : ∀ x y, A x y ^ 2 ≤ 1) :
    ∑ i, lam i ^ 2 ≤ (Fintype.card Q : ℝ) ^ 2 := by
  calc ∑ i, lam i ^ 2 = ∑ i, ∑ y, (∑ x, A y x * u i x) ^ 2 := by
        refine Finset.sum_congr rfl fun i _ => ?_
        simp_rw [ha, mul_pow, ← Finset.mul_sum, hc]; ring
    _ = ∑ y, ∑ i, (∑ x, u i x * A y x) ^ 2 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun i _ => ?_
        congr 1
        exact Finset.sum_congr rfl fun x _ => mul_comm _ _
    _ = ∑ y, ∑ x, A y x ^ 2 := Finset.sum_congr rfl fun y _ => hb (fun x => A y x)
    _ ≤ ∑ y : Q, ∑ x : Q, (1 : ℝ) := by
        gcongr with y _ x _
        exact hA1 y x
    _ = (Fintype.card Q : ℝ) ^ 2 := by simp [sq]

/-- A map with values in a finite set of size at most `K` factors through `Fin K`. -/
theorem exists_fin_cls {α β : Type*} (F : α → β) (S : Finset β) (hS : ∀ a, F a ∈ S)
    (K : ℕ) (hK : S.card ≤ K) : ∃ cls : α → Fin K, ∀ a b, cls a = cls b → F a = F b := by
  refine ⟨fun a => Fin.castLE hK (S.equivFin ⟨F a, hS a⟩), fun a b h => ?_⟩
  have h2 := S.equivFin.injective (Fin.castLE_injective hK h)
  exact congrArg Subtype.val h2

theorem spectral_classes (ξ : ℝ) (hξ : 0 < ξ) :
    ∃ K : ℕ, ∀ (Q : Type u) [Fintype Q] [DecidableEq Q] (adj : Q → Q → Prop) [DecidableRel adj],
      (∀ p q, adj p q → adj q p) →
      ∃ cls : Finset Q → Fin K, ∀ X Y : Finset Q, cls X = cls Y →
        ∑ y : Q, |((X.filter (adj y)).card : ℝ) - ((Y.filter (adj y)).card : ℝ)| ≤
          ξ * (Fintype.card Q : ℝ) ^ 2 := by
  set ζ : ℝ := ξ / 2 with hζdef
  have hζ : 0 < ζ := by positivity
  set B : ℕ := ⌈1 / ζ⌉₊ with hBdef
  set m : ℕ := 2 * B + 1 with hmdef
  set R : ℕ := ⌊1 / ζ ^ 2⌋₊ with hRdef
  refine ⟨m ^ R, ?_⟩
  intro Q _ _ adj _ hsym
  set n : ℝ := (Fintype.card Q : ℝ) with hndef
  have hn0 : 0 ≤ n := Nat.cast_nonneg _
  -- adjacency matrix
  let A : Q → Q → ℝ := fun y x => if adj y x then 1 else 0
  have hA : ∀ x y, A x y = A y x := by
    intro x y
    simp only [A]
    by_cases h : adj x y
    · have h' := hsym _ _ h
      simp [h, h']
    · have h' : ¬ adj y x := fun h' => h (hsym _ _ h')
      simp [h, h']
  have hA1 : ∀ x y, A x y ^ 2 ≤ 1 := by
    intro x y; simp only [A]; split_ifs <;> norm_num
  obtain ⟨u, lam, ha, hb, hc⟩ := spectral_data A hA
  have hlam : ∑ i, lam i ^ 2 ≤ n ^ 2 := sum_lam_sq_le A u lam ha hb hc hA1
  -- indicator vectors and their coordinates in the eigenbasis
  let χ : Finset Q → Q → ℝ := fun X x => if x ∈ X then 1 else 0
  let c : Q → Finset Q → ℝ := fun i X => ∑ x, u i x * χ X x
  have hχ : ∀ X, ∑ x, χ X x ^ 2 ≤ n := by
    intro X
    calc ∑ x, χ X x ^ 2 ≤ ∑ x : Q, (1 : ℝ) := by
          gcongr with x _
          simp only [χ]; split_ifs <;> norm_num
      _ = n := by simp [n]
  have hcabs : ∀ i X, |c i X| ≤ Real.sqrt n := by
    intro i X
    apply Real.abs_le_sqrt
    calc c i X ^ 2 ≤ ∑ j, c j X ^ 2 :=
          Finset.single_le_sum (f := fun j => c j X ^ 2) (fun j _ => sq_nonneg _)
            (Finset.mem_univ i)
      _ = ∑ x, χ X x ^ 2 := hb (χ X)
      _ ≤ n := hχ X
  -- large eigenvalues
  let L : Finset Q := univ.filter (fun i => ζ * n < |lam i|)
  have hLR : L.card ≤ R := by
    rcases Nat.eq_zero_or_pos (Fintype.card Q) with h0 | hpos
    · have : L.card ≤ Fintype.card Q := by
        calc L.card ≤ (univ : Finset Q).card := Finset.card_le_univ _
          _ = _ := Finset.card_univ
      omega
    · have hnpos : 0 < n := by simp [n, hpos]
      apply Nat.le_floor
      have h1 : L.card • (ζ * n) ^ 2 ≤ ∑ i ∈ L, lam i ^ 2 := by
        apply Finset.card_nsmul_le_sum
        intro i hi
        have hi' := (Finset.mem_filter.mp hi).2
        have : (ζ * n) ^ 2 ≤ |lam i| ^ 2 := pow_le_pow_left₀ (by positivity) hi'.le 2
        simpa [sq_abs] using this
      rw [nsmul_eq_mul] at h1
      have h2 : ∑ i ∈ L, lam i ^ 2 ≤ ∑ i, lam i ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun i _ _ => sq_nonneg _)
      rw [le_div_iff₀ (by positivity)]
      have h3 : (L.card : ℝ) * ζ ^ 2 * n ^ 2 ≤ 1 * n ^ 2 := by
        calc (L.card : ℝ) * ζ ^ 2 * n ^ 2 = L.card * (ζ * n) ^ 2 := by ring
          _ ≤ n ^ 2 := h1.trans (h2.trans hlam)
          _ = 1 * n ^ 2 := by ring
      exact le_of_mul_le_mul_right h3 (by positivity)
  -- rounding of the large coordinates
  set s : ℝ := Real.sqrt n with hsdef
  let t : Q → Finset Q → ℝ := fun i X => c i X / (ζ * s) + B
  let k : Q → Finset Q → ℕ := fun i X => ⌊t i X⌋₊
  have hspos : ∀ i : Q, 0 < s := by
    intro i
    have hpos : 0 < Fintype.card Q := Fintype.card_pos_iff.mpr ⟨i⟩
    exact Real.sqrt_pos.mpr (by simp [n, hpos])
  have ht : ∀ i X, 0 ≤ t i X ∧ t i X ≤ 2 * B := by
    intro i X
    have hs := hspos i
    have h1 := hcabs i X
    have hB : 1 / ζ ≤ (B : ℝ) := Nat.le_ceil _
    have h2 : |c i X / (ζ * s)| ≤ 1 / ζ := by
      rw [abs_div, abs_of_pos (by positivity : 0 < ζ * s), div_le_div_iff₀ (by positivity) hζ]
      nlinarith
    obtain ⟨h3, h4⟩ := abs_le.mp h2
    constructor <;> simp only [t] <;> linarith
  have hk : ∀ i X, k i X < m := by
    intro i X
    have h5 : (k i X : ℝ) ≤ 2 * B := (Nat.floor_le (ht i X).1).trans (ht i X).2
    have h6 : k i X ≤ 2 * B := by exact_mod_cast h5
    omega
  -- the class of X: the rounded large coordinates
  let τ : Finset Q → Q → ℕ := fun X q => if q ∈ L then k q X else 0
  let emb : (L → Fin m) → (Q → ℕ) := fun g q => if h : q ∈ L then (g ⟨q, h⟩ : ℕ) else 0
  let T : Finset (Q → ℕ) := univ.image emb
  have hT : T.card ≤ m ^ R := by
    calc T.card ≤ (univ : Finset (L → Fin m)).card := Finset.card_image_le
      _ = m ^ L.card := by simp
      _ ≤ m ^ R := Nat.pow_le_pow_right (by omega) hLR
  have hτT : ∀ X, τ X ∈ T := by
    intro X
    refine Finset.mem_image.mpr ⟨fun i => ⟨k i.1 X, hk i.1 X⟩, Finset.mem_univ _, ?_⟩
    funext q
    simp only [emb, τ]
    split_ifs <;> rfl
  obtain ⟨cls, hcls⟩ := exists_fin_cls τ T hτT (m ^ R) hT
  refine ⟨cls, fun X Y hXY => ?_⟩
  have hτXY := hcls X Y hXY
  -- same class: large coordinates are close
  have hclose : ∀ i ∈ L, (c i X - c i Y) ^ 2 ≤ ζ ^ 2 * n := by
    intro i hi
    have hkXY : k i X = k i Y := by
      have := congrFun hτXY i
      simpa [τ, hi] using this
    have hs := hspos i
    have hX1 := Nat.floor_le (ht i X).1
    have hX2 := Nat.lt_floor_add_one (t i X)
    have hY1 := Nat.floor_le (ht i Y).1
    have hY2 := Nat.lt_floor_add_one (t i Y)
    have hk' : (⌊t i X⌋₊ : ℝ) = ⌊t i Y⌋₊ := by exact_mod_cast hkXY
    have hdiff : |t i X - t i Y| < 1 := by
      rw [abs_lt]; constructor <;> linarith
    have : t i X - t i Y = (c i X - c i Y) / (ζ * s) := by simp only [t]; ring
    rw [this, abs_div, abs_of_pos (by positivity : 0 < ζ * s),
      div_lt_one (by positivity)] at hdiff
    have hsq : s ^ 2 = n := Real.sq_sqrt hn0
    calc (c i X - c i Y) ^ 2 = |c i X - c i Y| ^ 2 := (sq_abs _).symm
      _ ≤ (ζ * s) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hdiff.le 2
      _ = ζ ^ 2 * n := by rw [mul_pow, hsq]
  -- the difference vector
  let w : Q → ℝ := fun x => χ X x - χ Y x
  have hcard : ∀ (Z : Finset Q) (y : Q),
      ((Z.filter (adj y)).card : ℝ) = ∑ x, A y x * χ Z x := by
    intro Z y
    have e : ∀ x, A y x * χ Z x = if x ∈ Z.filter (adj y) then 1 else 0 := by
      intro x
      simp only [A, χ, Finset.mem_filter]
      split_ifs <;> simp_all
    simp only [e, Finset.sum_boole]
    simp only [Nat.cast_inj]
    congr 1
    ext x
    simp
  have hd : ∀ y, ((X.filter (adj y)).card : ℝ) - ((Y.filter (adj y)).card : ℝ) =
      ∑ x, A y x * w x := by
    intro y
    rw [hcard X y, hcard Y y, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [w]; ring
  have hw : ∑ x, w x ^ 2 ≤ n := by
    calc ∑ x, w x ^ 2 ≤ ∑ x : Q, (1 : ℝ) := by
          gcongr with x _
          simp only [w, χ]; split_ifs <;> norm_num
      _ = n := by simp [n]
  have hcw : ∀ i, ∑ x, u i x * w x = c i X - c i Y := by
    intro i
    simp only [w, c, mul_sub, Finset.sum_sub_distrib]
  have hL2 : ∑ y, (∑ x, A y x * w x) ^ 2 ≤ 2 * ζ ^ 2 * n ^ 3 := by
    rw [sum_sq_mul A u lam hA ha hb w]
    calc ∑ i, lam i ^ 2 * (∑ x, u i x * w x) ^ 2
        ≤ ∑ i, (ζ ^ 2 * n ^ 2 * (∑ x, u i x * w x) ^ 2 + ζ ^ 2 * n * lam i ^ 2) := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [hcw i]
          by_cases hi : i ∈ L
          · have h1 := hclose i hi
            have h2 : lam i ^ 2 * (c i X - c i Y) ^ 2 ≤ lam i ^ 2 * (ζ ^ 2 * n) :=
              mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
            have h3 : 0 ≤ ζ ^ 2 * n ^ 2 * (c i X - c i Y) ^ 2 := by positivity
            nlinarith
          · have hle : |lam i| ≤ ζ * n := by
              have : ¬ (ζ * n < |lam i|) := fun h => hi (Finset.mem_filter.mpr ⟨mem_univ _, h⟩)
              exact not_lt.mp this
            have h1 : lam i ^ 2 ≤ (ζ * n) ^ 2 := by
              rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hle 2
            have h2 : lam i ^ 2 * (c i X - c i Y) ^ 2 ≤ (ζ * n) ^ 2 * (c i X - c i Y) ^ 2 :=
              mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
            have h3 : 0 ≤ ζ ^ 2 * n * lam i ^ 2 := by positivity
            nlinarith
      _ = ζ ^ 2 * n ^ 2 * ∑ i, (∑ x, u i x * w x) ^ 2 + ζ ^ 2 * n * ∑ i, lam i ^ 2 := by
          rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
      _ ≤ ζ ^ 2 * n ^ 2 * n + ζ ^ 2 * n * n ^ 2 := by
          rw [hb w]
          exact add_le_add (mul_le_mul_of_nonneg_left hw (by positivity))
            (mul_le_mul_of_nonneg_left hlam (by positivity))
      _ = 2 * ζ ^ 2 * n ^ 3 := by ring
  -- from l² to l¹
  have hCS : (∑ y, |∑ x, A y x * w x|) ^ 2 ≤ n * ∑ y, (∑ x, A y x * w x) ^ 2 := by
    have := Finset.sum_mul_sq_le_sq_mul_sq univ (fun _ => (1 : ℝ))
      (fun y => |∑ x, A y x * w x|)
    simpa [n, sq_abs] using this
  have hfin : (∑ y, |∑ x, A y x * w x|) ^ 2 ≤ (ξ * n ^ 2) ^ 2 := by
    calc (∑ y, |∑ x, A y x * w x|) ^ 2 ≤ n * ∑ y, (∑ x, A y x * w x) ^ 2 := hCS
      _ ≤ n * (2 * ζ ^ 2 * n ^ 3) := mul_le_mul_of_nonneg_left hL2 hn0
      _ = ξ ^ 2 / 2 * n ^ 4 := by rw [hζdef]; ring
      _ ≤ ξ ^ 2 * n ^ 4 := by nlinarith [mul_nonneg (sq_nonneg ξ) (pow_nonneg hn0 4)]
      _ = (ξ * n ^ 2) ^ 2 := by ring
  have hfin' : ∑ y, |∑ x, A y x * w x| ≤ ξ * n ^ 2 :=
    (pow_le_pow_iff_left₀ (Finset.sum_nonneg fun y _ => abs_nonneg _) (by positivity)
      two_ne_zero).mp hfin
  calc ∑ y : Q, |((X.filter (adj y)).card : ℝ) - ((Y.filter (adj y)).card : ℝ)|
      = ∑ y, |∑ x, A y x * w x| := Finset.sum_congr rfl fun y _ => by rw [hd y]
    _ ≤ ξ * n ^ 2 := hfin'

end Cerny
