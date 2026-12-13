module

public import Mathlib
public import Scholz.S5_8.Grouping

@[expose] public section

/-!
# §5.1 of COUNTEREXAMPLE.md: the formal space and the transfer of identities

"给要用的整数各配一个有理向量空间中的形式符号，并给常数 1 配符号 𝟏。……取这些符号上的自由有理
向量空间，商去所有实际成立且每个整系数绝对值至多 R*_3 的线性关系的张成空间，包括以 𝟏 表示的
常数项。实际取值当然是一个把 𝟏 送到 1 的线性赋值。"

"式 (15) 的求和等式及 (16)……在任意把 𝟏 送到 1 的实线性赋值下仍成立，只须所用分母非零。"

Symbols form a finite type σ with integer values val; the constant is none in Option σ.
Integer formal vectors are ZV σ = Option σ → ℤ. The relation space relSpace val R is the
ℚ-span of all integer vectors with coefficients at most R in absolute value whose actual value is
zero. An assignment is a ℚ-linear map to ℝ killing the relation space and sending 𝟏 to 1.
-/

open Finset

namespace Scholz.S58

variable {σ : Type*} [Fintype σ] [DecidableEq σ]

/-- Integer formal vectors over the symbols σ and the constant (none). -/
abbrev ZV (σ : Type*) := Option σ → ℤ

/-- Rational formal vectors. -/
abbrev QV (σ : Type*) := Option σ → ℚ

/-- The constant symbol 𝟏. -/
def oneZ : ZV σ := Pi.single none 1

/-- Values of symbols, with 𝟏 ↦ 1. -/
def valO (val : σ → ℤ) : Option σ → ℤ := fun o => o.elim 1 val

/-- The actual value of an integer formal vector. -/
def evZ (val : σ → ℤ) (x : ZV σ) : ℤ := ∑ o, x o * valO val o

theorem evZ_add (val : σ → ℤ) (x y : ZV σ) : evZ val (x + y) = evZ val x + evZ val y := by
  simp [evZ, add_mul, Finset.sum_add_distrib]

theorem evZ_sub (val : σ → ℤ) (x y : ZV σ) : evZ val (x - y) = evZ val x - evZ val y := by
  simp [evZ, sub_mul, Finset.sum_sub_distrib]

theorem evZ_smul (val : σ → ℤ) (c : ℤ) (x : ZV σ) : evZ val (c • x) = c * evZ val x := by
  unfold evZ
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro o _
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

theorem evZ_oneZ (val : σ → ℤ) : evZ val (oneZ (σ := σ)) = 1 := by
  unfold evZ oneZ
  rw [Finset.sum_eq_single none]
  · simp [valO]
  · intro o _ ho; simp [Pi.single_apply, ho]
  · simp

/-- Cast to rational formal vectors. -/
def toQ (x : ZV σ) : QV σ := fun o => (x o : ℚ)

theorem toQ_add (x y : ZV σ) : toQ (x + y) = toQ x + toQ y := by
  funext o; simp [toQ]

theorem toQ_sub (x y : ZV σ) : toQ (x - y) = toQ x - toQ y := by
  funext o; simp [toQ]

theorem toQ_smul (c : ℤ) (x : ZV σ) : toQ (c • x) = (c : ℚ) • toQ x := by
  funext o; simp [toQ]

/-- The small relations: integer vectors with coefficients at most R whose value is 0. -/
def smallRel (val : σ → ℤ) (R : ℕ) : Set (QV σ) :=
  toQ '' {x : ZV σ | (∀ o, |x o| ≤ R) ∧ evZ val x = 0}

/-- The relation space W of §5.1. -/
def relSpace (val : σ → ℤ) (R : ℕ) : Submodule ℚ (QV σ) :=
  Submodule.span ℚ (smallRel val R)

/-- A real linear assignment of the formal space that kills the relations and sends 𝟏 to 1. -/
structure Assignment (val : σ → ℤ) (R : ℕ) where
  φ : QV σ →ₗ[ℚ] ℝ
  kills : ∀ x ∈ relSpace val R, φ x = 0
  one : φ (toQ oneZ) = 1

namespace Assignment

variable {val : σ → ℤ} {R : ℕ} (A : Assignment val R)

/-- The assignment on integer formal vectors. -/
noncomputable def z (x : ZV σ) : ℝ := A.φ (toQ x)

theorem z_add (x y : ZV σ) : A.z (x + y) = A.z x + A.z y := by
  simp [z, toQ_add]

theorem z_sub (x y : ZV σ) : A.z (x - y) = A.z x - A.z y := by
  simp [z, toQ_sub]

theorem z_zero : A.z (0 : ZV σ) = 0 := by
  have := A.z_add 0 0; simp at this; linarith

theorem z_neg (x : ZV σ) : A.z (-x) = - A.z x := by
  have := A.z_add x (-x); simp [A.z_zero] at this; linarith

theorem z_smul (c : ℤ) (x : ZV σ) : A.z (c • x) = c * A.z x := by
  simp only [z, toQ_smul]
  rw [LinearMap.map_smul_of_tower]
  simp [Rat.smul_def]

theorem z_sum {ι : Type*} (s : Finset ι) (f : ι → ZV σ) :
    A.z (∑ i ∈ s, f i) = ∑ i ∈ s, A.z (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [A.z_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, A.z_add, ih]

/-- A small relation is sent to zero. -/
theorem z_of_small {x : ZV σ} (hx : ∀ o, |x o| ≤ R) (hv : evZ val x = 0) : A.z x = 0 :=
  A.kills _ (Submodule.subset_span ⟨x, ⟨hx, hv⟩, rfl⟩)

/-- If two integer formal vectors with small coefficients differ by a small amount in actual
value, the assignment sees the same difference. -/
theorem z_sub_eq {x y : ZV σ} (c0 : ℕ) (hx : ∀ o, |x o| ≤ c0) (hy : ∀ o, |y o| ≤ c0)
    (hR : 2 * c0 + |evZ val x - evZ val y| ≤ R) :
    A.z x - A.z y = (evZ val x - evZ val y : ℤ) := by
  set δ := evZ val x - evZ val y
  have hrel : A.z (x - y - δ • oneZ) = 0 := by
    apply A.z_of_small
    · intro o
      cases o with
      | none =>
        simp only [Pi.sub_apply, Pi.smul_apply, oneZ, Pi.single_eq_same, smul_eq_mul, mul_one]
        have h1 := hx none; have h2 := hy none
        calc |x none - y none - δ| ≤ |x none| + |y none| + |δ| := by
              have := abs_sub (x none - y none) δ
              have := abs_sub (x none) (y none)
              linarith
          _ ≤ R := by push_cast; linarith
      | some s =>
        simp only [Pi.sub_apply, Pi.smul_apply, oneZ, smul_eq_mul]
        rw [Pi.single_apply, if_neg (by simp), mul_zero, sub_zero]
        have h1 := hx (some s); have h2 := hy (some s)
        calc |x (some s) - y (some s)| ≤ |x (some s)| + |y (some s)| := abs_sub _ _
          _ ≤ R := by push_cast; linarith [abs_nonneg δ]
    · rw [evZ_sub, evZ_sub, evZ_smul, evZ_oneZ]; ring
  rw [A.z_sub, A.z_sub, A.z_smul] at hrel
  have h1 : A.z oneZ = 1 := A.one
  rw [h1] at hrel
  linarith

end Assignment

/-- The transfer of §5.1: a vanishing signed sum of powers of two whose exponents are small
integer formal vectors stays vanishing under every assignment. -/
theorem transfer_signed {ι : Type*} [DecidableEq ι] (val : σ → ℤ) (R : ℕ)
    (s : Finset ι) (a : ι → ℤ) (E : ι → ZV σ) (c0 g : ℕ)
    (hcoef : ∀ i ∈ s, ∀ o, |E i o| ≤ c0)
    (hsum : ∑ i ∈ s, (a i : ℝ) * (2:ℝ) ^ ((evZ val (E i) : ℤ) : ℝ) = 0)
    (hA : ∑ i ∈ s, |a i| < 2 ^ g) (hR : 2 * c0 + s.card * g ≤ R)
    (A : Assignment val R) :
    ∑ i ∈ s, (a i : ℝ) * (2:ℝ) ^ (A.z (E i)) = 0 := by
  classical
  rcases s.eq_empty_or_nonempty with hse | hne
  · simp [hse]
  set m := (s.image (fun i => evZ val (E i))).min' (hne.image _) with hm
  have hmle : ∀ i ∈ s, m ≤ evZ val (E i) := fun i hi =>
    Finset.min'_le _ _ (Finset.mem_image_of_mem _ hi)
  set e : ι → ℕ := fun i => (evZ val (E i) - m).toNat with he
  have he' : ∀ i ∈ s, (e i : ℤ) = evZ val (E i) - m := fun i hi => by
    simp only [he]; rw [Int.toNat_of_nonneg (by linarith [hmle i hi])]
  have hint : ∑ i ∈ s, a i * 2 ^ e i = 0 := by
    have h1 : ∑ i ∈ s, (a i : ℝ) * (2:ℝ) ^ ((e i : ℕ) : ℝ) = 0 := by
      have : ∑ i ∈ s, (a i : ℝ) * (2:ℝ) ^ ((e i : ℕ) : ℝ) =
          (2:ℝ) ^ (-(m:ℝ)) * ∑ i ∈ s, (a i : ℝ) * (2:ℝ) ^ ((evZ val (E i) : ℤ) : ℝ) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i hi
        have : ((e i : ℕ) : ℝ) = -(m:ℝ) + ((evZ val (E i) : ℤ) : ℝ) := by
          have := he' i hi
          have : ((e i : ℤ) : ℝ) = ((evZ val (E i) - m : ℤ) : ℝ) := by rw [this]
          push_cast at this ⊢; linarith
        rw [this, Real.rpow_add (by norm_num)]; ring
      rw [this, hsum, mul_zero]
    have h2 : ((∑ i ∈ s, a i * 2 ^ e i : ℤ) : ℝ) = 0 := by
      push_cast
      rw [← h1]
      apply Finset.sum_congr rfl
      intro i _
      rw [Real.rpow_natCast]
    exact_mod_cast h2
  have hx : ∀ i ∈ s, ∀ j ∈ s, Linked s e g i j →
      (A.z (E i) - m) - (A.z (E j) - m) = (e i : ℝ) - e j := by
    intro i hi j hj hl
    have hd : |evZ val (E i) - evZ val (E j)| ≤ s.card * g := by
      have hei := he' i hi; have hej := he' j hj
      rcases le_total (e i) (e j) with hle | hle
      · have := linked_dist_le s e g hl hle
        have hc : ((e j - e i : ℕ) : ℤ) ≤ s.card * g := by exact_mod_cast this
        rw [Nat.cast_sub hle] at hc
        rw [abs_le]; constructor <;> linarith
      · have hl' : Linked s e g j i := fun t ht => (hl t ht).symm
        have := linked_dist_le s e g hl' hle
        have hc : ((e i - e j : ℕ) : ℤ) ≤ s.card * g := by exact_mod_cast this
        rw [Nat.cast_sub hle] at hc
        rw [abs_le]; constructor <;> linarith
    have hz := A.z_sub_eq c0 (hcoef i hi) (hcoef j hj) (by
      have : (2 * c0 + s.card * g : ℤ) ≤ R := by exact_mod_cast hR
      linarith)
    have hei := he' i hi; have hej := he' j hj
    have : ((e i : ℤ) : ℝ) - ((e j : ℤ) : ℝ) = ((evZ val (E i) - evZ val (E j) : ℤ) : ℝ) := by
      rw [hei, hej]; push_cast; ring
    push_cast at this hz ⊢
    linarith
  have := group_transfer a e g (fun i => A.z (E i) - m) s hint hA hx
  have hfin : ∑ i ∈ s, (a i : ℝ) * (2:ℝ) ^ (A.z (E i)) =
      (2:ℝ) ^ (m:ℝ) * ∑ i ∈ s, (a i : ℝ) * (2:ℝ) ^ (A.z (E i) - m) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [show A.z (E i) = (m:ℝ) + (A.z (E i) - m) by ring, Real.rpow_add (by norm_num)]
    ring_nf
  rw [hfin, this, mul_zero]

end Scholz.S58
