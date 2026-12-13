module

public import Mathlib.Data.Rat.Defs
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
public import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
public import Mathlib.Tactic

@[expose] public section

namespace RevCA

/-! ## Section 1: Parameters and the quaternion division ring `D` -/

def hVal : ℚ := 1 / (2 ^ 25 : ℚ)
def deltaVal : ℚ := hVal ^ 2
def dVal : ℚ := 1 - deltaVal
def etaVal : ℚ := 1 / 128

lemma hVal_pos : (0 : ℚ) < hVal := by unfold hVal; positivity
lemma deltaVal_pos : (0 : ℚ) < deltaVal := by unfold deltaVal hVal; positivity
lemma dVal_pos : (0 : ℚ) < dVal := by unfold dVal deltaVal hVal; norm_num
lemma dVal_lt_one : dVal < 1 := by unfold dVal deltaVal hVal; norm_num
lemma dVal_ne_zero : dVal ≠ 0 := ne_of_gt dVal_pos
lemma etaVal_pos : (0 : ℚ) < etaVal := by unfold etaVal; norm_num
lemma hVal_ne_zero : hVal ≠ 0 := ne_of_gt hVal_pos
lemma etaVal_ne_zero : etaVal ≠ 0 := ne_of_gt etaVal_pos

/-- Elements of the quaternion algebra `D = ℚ⟨i, j⟩ / (i² - d, j² + 1, ij + ji)`
in the basis `1, i, j, k = ij`. -/
@[ext]
structure Quat where
  c0 : ℚ
  c1 : ℚ
  c2 : ℚ
  c3 : ℚ
  deriving DecidableEq

namespace Quat

def zero : Quat := ⟨0, 0, 0, 0⟩
def one : Quat := ⟨1, 0, 0, 0⟩
def qi : Quat := ⟨0, 1, 0, 0⟩
def qj : Quat := ⟨0, 0, 1, 0⟩
def qk : Quat := ⟨0, 0, 0, 1⟩
def qe : Quat := ⟨1, 1, 0, 0⟩

def add (x y : Quat) : Quat :=
  ⟨x.c0 + y.c0, x.c1 + y.c1, x.c2 + y.c2, x.c3 + y.c3⟩

def neg (x : Quat) : Quat :=
  ⟨-x.c0, -x.c1, -x.c2, -x.c3⟩

def sub (x y : Quat) : Quat :=
  ⟨x.c0 - y.c0, x.c1 - y.c1, x.c2 - y.c2, x.c3 - y.c3⟩

def smul (q : ℚ) (x : Quat) : Quat :=
  ⟨q * x.c0, q * x.c1, q * x.c2, q * x.c3⟩

def mul (x y : Quat) : Quat :=
  ⟨x.c0 * y.c0 + dVal * x.c1 * y.c1 - x.c2 * y.c2 + dVal * x.c3 * y.c3,
   x.c0 * y.c1 + x.c1 * y.c0 + x.c2 * y.c3 - x.c3 * y.c2,
   x.c0 * y.c2 + x.c2 * y.c0 + dVal * (x.c1 * y.c3 - x.c3 * y.c1),
   x.c0 * y.c3 + x.c3 * y.c0 + x.c1 * y.c2 - x.c2 * y.c1⟩

def conj (x : Quat) : Quat := ⟨x.c0, -x.c1, -x.c2, -x.c3⟩
def trd (x : Quat) : ℚ := 2 * x.c0
def qnorm (x : Quat) : ℚ := x.c0 ^ 2 + x.c2 ^ 2 - dVal * (x.c1 ^ 2 + x.c3 ^ 2)

instance : Zero Quat := ⟨zero⟩
instance : One Quat := ⟨one⟩
instance : Add Quat := ⟨add⟩
instance : Neg Quat := ⟨neg⟩
instance : Sub Quat := ⟨sub⟩
instance : Mul Quat := ⟨mul⟩
instance : SMul ℚ Quat := ⟨smul⟩

@[simp] lemma zero_c0 : (0 : Quat).c0 = 0 := rfl
@[simp] lemma zero_c1 : (0 : Quat).c1 = 0 := rfl
@[simp] lemma zero_c2 : (0 : Quat).c2 = 0 := rfl
@[simp] lemma zero_c3 : (0 : Quat).c3 = 0 := rfl
@[simp] lemma one_c0 : (1 : Quat).c0 = 1 := rfl
@[simp] lemma one_c1 : (1 : Quat).c1 = 0 := rfl
@[simp] lemma one_c2 : (1 : Quat).c2 = 0 := rfl
@[simp] lemma one_c3 : (1 : Quat).c3 = 0 := rfl
@[simp] lemma add_c0 (x y : Quat) : (x + y).c0 = x.c0 + y.c0 := rfl
@[simp] lemma add_c1 (x y : Quat) : (x + y).c1 = x.c1 + y.c1 := rfl
@[simp] lemma add_c2 (x y : Quat) : (x + y).c2 = x.c2 + y.c2 := rfl
@[simp] lemma add_c3 (x y : Quat) : (x + y).c3 = x.c3 + y.c3 := rfl
@[simp] lemma neg_c0 (x : Quat) : (-x).c0 = -x.c0 := rfl
@[simp] lemma neg_c1 (x : Quat) : (-x).c1 = -x.c1 := rfl
@[simp] lemma neg_c2 (x : Quat) : (-x).c2 = -x.c2 := rfl
@[simp] lemma neg_c3 (x : Quat) : (-x).c3 = -x.c3 := rfl
@[simp] lemma sub_c0 (x y : Quat) : (x - y).c0 = x.c0 - y.c0 := rfl
@[simp] lemma sub_c1 (x y : Quat) : (x - y).c1 = x.c1 - y.c1 := rfl
@[simp] lemma sub_c2 (x y : Quat) : (x - y).c2 = x.c2 - y.c2 := rfl
@[simp] lemma sub_c3 (x y : Quat) : (x - y).c3 = x.c3 - y.c3 := rfl
@[simp] lemma smul_c0 (q : ℚ) (x : Quat) : (q • x).c0 = q * x.c0 := rfl
@[simp] lemma smul_c1 (q : ℚ) (x : Quat) : (q • x).c1 = q * x.c1 := rfl
@[simp] lemma smul_c2 (q : ℚ) (x : Quat) : (q • x).c2 = q * x.c2 := rfl
@[simp] lemma smul_c3 (q : ℚ) (x : Quat) : (q • x).c3 = q * x.c3 := rfl
@[simp] lemma mul_c0 (x y : Quat) :
    (x * y).c0 = x.c0 * y.c0 + dVal * x.c1 * y.c1 - x.c2 * y.c2 + dVal * x.c3 * y.c3 := rfl
@[simp] lemma mul_c1 (x y : Quat) :
    (x * y).c1 = x.c0 * y.c1 + x.c1 * y.c0 + x.c2 * y.c3 - x.c3 * y.c2 := rfl
@[simp] lemma mul_c2 (x y : Quat) :
    (x * y).c2 = x.c0 * y.c2 + x.c2 * y.c0 + dVal * (x.c1 * y.c3 - x.c3 * y.c1) := rfl
@[simp] lemma mul_c3 (x y : Quat) :
    (x * y).c3 = x.c0 * y.c3 + x.c3 * y.c0 + x.c1 * y.c2 - x.c2 * y.c1 := rfl

instance : Ring Quat where
  add_assoc a b c := by ext <;> simp <;> ring
  zero_add a := by ext <;> simp
  add_zero a := by ext <;> simp
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := by ext <;> simp
  add_comm a b := by ext <;> simp <;> ring
  sub_eq_add_neg a b := by ext <;> simp [sub_eq_add_neg]
  mul_assoc a b c := by ext <;> simp <;> ring
  zero_mul a := by ext <;> simp
  mul_zero a := by ext <;> simp
  one_mul a := by ext <;> simp
  mul_one a := by ext <;> simp
  left_distrib a b c := by ext <;> simp <;> ring
  right_distrib a b c := by ext <;> simp <;> ring

instance : Module ℚ Quat where
  one_smul a := by ext <;> simp
  mul_smul q r a := by ext <;> simp <;> ring
  smul_zero q := by ext <;> simp
  smul_add q a b := by ext <;> simp <;> ring
  add_smul q r a := by ext <;> simp <;> ring
  zero_smul a := by ext <;> simp

instance : Algebra ℚ Quat :=
  Algebra.ofModule
    (fun r x y => by ext <;> simp <;> ring)
    (fun r x y => by ext <;> simp <;> ring)

@[simp] lemma algebraMap_c0 (q : ℚ) : (algebraMap ℚ Quat q).c0 = q := by
  simp [Algebra.algebraMap_eq_smul_one]
@[simp] lemma algebraMap_c1 (q : ℚ) : (algebraMap ℚ Quat q).c1 = 0 := by
  simp [Algebra.algebraMap_eq_smul_one]
@[simp] lemma algebraMap_c2 (q : ℚ) : (algebraMap ℚ Quat q).c2 = 0 := by
  simp [Algebra.algebraMap_eq_smul_one]
@[simp] lemma algebraMap_c3 (q : ℚ) : (algebraMap ℚ Quat q).c3 = 0 := by
  simp [Algebra.algebraMap_eq_smul_one]

lemma mul_conj (x : Quat) : x * conj x = algebraMap ℚ Quat (qnorm x) := by
  ext <;> simp only [conj, qnorm, mul_c0, mul_c1, mul_c2, mul_c3,
    algebraMap_c0, algebraMap_c1, algebraMap_c2, algebraMap_c3] <;> ring

lemma conj_mul (x : Quat) : conj x * x = algebraMap ℚ Quat (qnorm x) := by
  ext <;> simp only [conj, qnorm, mul_c0, mul_c1, mul_c2, mul_c3,
    algebraMap_c0, algebraMap_c1, algebraMap_c2, algebraMap_c3] <;> ring

/-! ### Division ring proof via mod-3 infinite descent -/

private lemma dvd_three_of_sum_sq {a b : ℤ} (h : (3 : ℤ) ∣ a ^ 2 + b ^ 2) :
    (3 : ℤ) ∣ a ∧ (3 : ℤ) ∣ b := by
  have hmod : (a ^ 2 + b ^ 2) % 3 = 0 := Int.emod_eq_zero_of_dvd h
  have ha : a % 3 = 0 ∨ a % 3 = 1 ∨ a % 3 = 2 := by omega
  have hb : b % 3 = 0 ∨ b % 3 = 1 ∨ b % 3 = 2 := by omega
  have hsq : ∀ t : ℤ, t ^ 2 % 3 = (t % 3) ^ 2 % 3 := fun t => by
    rw [sq, sq, Int.mul_emod]
  have hcomb : ((a % 3) ^ 2 % 3 + (b % 3) ^ 2 % 3) % 3 = 0 := by
    rw [← hsq a, ← hsq b, ← Int.add_emod, hmod]
  constructor <;> apply Int.dvd_of_emod_eq_zero <;>
    rcases ha with ha | ha | ha <;> rcases hb with hb | hb | hb <;>
    simp [ha, hb] at hcomb <;> omega

private lemma int_norm_eq_zero_imp (K : ℤ) (hK_mod : K % 3 = 1) :
    ∀ n : ℕ, ∀ A B C F : ℤ,
      A.natAbs + B.natAbs + C.natAbs + F.natAbs ≤ n →
      A ^ 2 + C ^ 2 = (3 * K) * (B ^ 2 + F ^ 2) →
      A = 0 ∧ B = 0 ∧ C = 0 ∧ F = 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro A B C F hle heq
    have h3_AC : (3 : ℤ) ∣ A ^ 2 + C ^ 2 := by
      rw [heq]; exact ⟨K * (B ^ 2 + F ^ 2), by ring⟩
    obtain ⟨⟨A', rfl⟩, ⟨C', rfl⟩⟩ := dvd_three_of_sum_sq h3_AC
    have heq1 : 3 * (A' ^ 2 + C' ^ 2) = K * (B ^ 2 + F ^ 2) := by
      have : 3 * (3 * (A' ^ 2 + C' ^ 2)) = 3 * (K * (B ^ 2 + F ^ 2)) := by
        calc 3 * (3 * (A' ^ 2 + C' ^ 2)) = (3 * A') ^ 2 + (3 * C') ^ 2 := by ring
          _ = 3 * K * (B ^ 2 + F ^ 2) := heq
          _ = 3 * (K * (B ^ 2 + F ^ 2)) := by ring
      omega
    have h3_BF : (3 : ℤ) ∣ B ^ 2 + F ^ 2 := by
      have h1 : (K * (B ^ 2 + F ^ 2)) % 3 = 0 := by
        rw [← heq1]; omega
      rw [Int.mul_emod, hK_mod] at h1
      apply Int.dvd_of_emod_eq_zero
      omega
    obtain ⟨⟨B', rfl⟩, ⟨F', rfl⟩⟩ := dvd_three_of_sum_sq h3_BF
    have heq2 : A' ^ 2 + C' ^ 2 = (3 * K) * (B' ^ 2 + F' ^ 2) := by
      have : 3 * (A' ^ 2 + C' ^ 2) = 3 * (3 * K * (B' ^ 2 + F' ^ 2)) := by
        calc 3 * (A' ^ 2 + C' ^ 2) = K * ((3 * B') ^ 2 + (3 * F') ^ 2) := heq1
          _ = 3 * (3 * K * (B' ^ 2 + F' ^ 2)) := by ring
      omega
    by_cases h0 : A' = 0 ∧ B' = 0 ∧ C' = 0 ∧ F' = 0
    · rcases h0 with ⟨rfl, rfl, rfl, rfl⟩; simp
    · have hsum_pos : 0 < A'.natAbs + B'.natAbs + C'.natAbs + F'.natAbs := by
        by_contra hc
        push Not at hc
        have : A'.natAbs = 0 ∧ B'.natAbs = 0 ∧ C'.natAbs = 0 ∧ F'.natAbs = 0 := by omega
        exact h0 ⟨Int.natAbs_eq_zero.mp this.1, Int.natAbs_eq_zero.mp this.2.1,
                  Int.natAbs_eq_zero.mp this.2.2.1, Int.natAbs_eq_zero.mp this.2.2.2⟩
      have hlt : A'.natAbs + B'.natAbs + C'.natAbs + F'.natAbs < n := by
        have h3a : (3 * A').natAbs = 3 * A'.natAbs := by rw [Int.natAbs_mul]; rfl
        have h3b : (3 * B').natAbs = 3 * B'.natAbs := by rw [Int.natAbs_mul]; rfl
        have h3c : (3 * C').natAbs = 3 * C'.natAbs := by rw [Int.natAbs_mul]; rfl
        have h3f : (3 * F').natAbs = 3 * F'.natAbs := by rw [Int.natAbs_mul]; rfl
        omega
      have hres := ih _ hlt A' B' C' F' le_rfl heq2
      exact absurd hres h0

lemma qnorm_ne_zero_of_ne_zero {x : Quat} (hx : x ≠ 0) : qnorm x ≠ 0 := by
  intro hnorm
  let m : ℕ := x.c0.den * x.c1.den * x.c2.den * x.c3.den
  have hm_pos : 0 < m := by
    dsimp [m]; positivity
  have hm_ne : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hm_pos)
  let A0 : ℤ := x.c0.num * (x.c1.den * x.c2.den * x.c3.den : ℕ)
  let B0 : ℤ := x.c1.num * (x.c0.den * x.c2.den * x.c3.den : ℕ)
  let C0 : ℤ := x.c2.num * (x.c0.den * x.c1.den * x.c3.den : ℕ)
  let F0 : ℤ := x.c3.num * (x.c0.den * x.c1.den * x.c2.den : ℕ)
  have hA0 : (A0 : ℚ) = (m : ℚ) * x.c0 := by
    dsimp [A0, m]; push_cast
    have := x.c0.mul_den_eq_num
    have hd : (x.c0.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr x.c0.den_nz
    field_simp [hd]; linarith
  have hB0 : (B0 : ℚ) = (m : ℚ) * x.c1 := by
    dsimp [B0, m]; push_cast
    have := x.c1.mul_den_eq_num
    have hd : (x.c1.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr x.c1.den_nz
    field_simp [hd]; linarith
  have hC0 : (C0 : ℚ) = (m : ℚ) * x.c2 := by
    dsimp [C0, m]; push_cast
    have := x.c2.mul_den_eq_num
    have hd : (x.c2.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr x.c2.den_nz
    field_simp [hd]; linarith
  have hF0 : (F0 : ℚ) = (m : ℚ) * x.c3 := by
    dsimp [F0, m]; push_cast
    have := x.c3.mul_den_eq_num
    have hd : (x.c3.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr x.c3.den_nz
    field_simp [hd]; linarith
  let A : ℤ := (2 ^ 25 : ℤ) * A0
  let C : ℤ := (2 ^ 25 : ℤ) * C0
  have hq : ((A ^ 2 + C ^ 2 : ℤ) : ℚ) = (((2 ^ 50 - 1 : ℤ) * (B0 ^ 2 + F0 ^ 2) : ℤ) : ℚ) := by
    dsimp [A, C]; push_cast
    rw [hA0, hB0, hC0, hF0]
    have hnorm' : x.c0 ^ 2 + x.c2 ^ 2 - (1 - (1 / (2 ^ 25 : ℚ)) ^ 2) * (x.c1 ^ 2 + x.c3 ^ 2) = 0 := by
      simpa [qnorm, dVal, deltaVal, hVal] using hnorm
    have hnorm'' : x.c0 ^ 2 + x.c2 ^ 2 = (1 - (1 / (2 ^ 25 : ℚ)) ^ 2) * (x.c1 ^ 2 + x.c3 ^ 2) := by
      linarith [hnorm']
    calc ((2 : ℚ) ^ 25 * ((m : ℚ) * x.c0)) ^ 2 + ((2 : ℚ) ^ 25 * ((m : ℚ) * x.c2)) ^ 2
        = (2 : ℚ) ^ 50 * (m : ℚ) ^ 2 * (x.c0 ^ 2 + x.c2 ^ 2) := by ring
      _ = (2 : ℚ) ^ 50 * (m : ℚ) ^ 2 * ((1 - (1 / (2 ^ 25 : ℚ)) ^ 2) * (x.c1 ^ 2 + x.c3 ^ 2)) := by
          rw [hnorm'']
      _ = ((2 : ℚ) ^ 50 - 1) * (((m : ℚ) * x.c1) ^ 2 + ((m : ℚ) * x.c3) ^ 2) := by ring
      _ = 1125899906842623 * (((m : ℚ) * x.c1) ^ 2 + ((m : ℚ) * x.c3) ^ 2) := by norm_num
  have hint : A ^ 2 + C ^ 2 = (3 * ((2 ^ 50 - 1 : ℤ) / 3)) * (B0 ^ 2 + F0 ^ 2) := by
    have hK : (2 ^ 50 - 1 : ℤ) = 3 * ((2 ^ 50 - 1 : ℤ) / 3) := by norm_num
    rw [← hK]; exact_mod_cast hq
  have hK_mod : ((2 ^ 50 - 1 : ℤ) / 3) % 3 = 1 := by norm_num
  have hzero := int_norm_eq_zero_imp _ hK_mod _ A B0 C F0 le_rfl hint
  rcases hzero with ⟨hA, hB, hC, hF⟩
  have hA0' : A0 = 0 := by dsimp [A] at hA; omega
  have hC0' : C0 = 0 := by dsimp [C] at hC; omega
  apply hx
  ext
  · have : (m : ℚ) * x.c0 = 0 := by rw [← hA0, hA0']; simp
    exact (mul_eq_zero.mp this).resolve_left hm_ne
  · have : (m : ℚ) * x.c1 = 0 := by rw [← hB0, hB]; simp
    exact (mul_eq_zero.mp this).resolve_left hm_ne
  · have : (m : ℚ) * x.c2 = 0 := by rw [← hC0, hC0']; simp
    exact (mul_eq_zero.mp this).resolve_left hm_ne
  · have : (m : ℚ) * x.c3 = 0 := by rw [← hF0, hF]; simp
    exact (mul_eq_zero.mp this).resolve_left hm_ne

noncomputable instance : Inv Quat := ⟨fun x => (qnorm x)⁻¹ • conj x⟩

noncomputable instance : DivisionRing Quat where
  inv_zero := by
    change (qnorm 0)⁻¹ • conj 0 = 0
    ext <;> simp [qnorm, conj]
  mul_inv_cancel x hx := by
    change x * ((qnorm x)⁻¹ • conj x) = 1
    rw [Algebra.mul_smul_comm, mul_conj, Algebra.algebraMap_eq_smul_one, smul_smul,
        inv_mul_cancel₀ (qnorm_ne_zero_of_ne_zero hx), one_smul]
  exists_pair_ne := ⟨0, 1, by intro h; have := congrArg Quat.c0 h; simp at this⟩
  nnqsmul := _
  qsmul := _

/-! ### Vector space structure and reduced trace -/

def toVec : Quat ≃ₗ[ℚ] (Fin 4 → ℚ) where
  toFun x := ![x.c0, x.c1, x.c2, x.c3]
  invFun v := ⟨v 0, v 1, v 2, v 3⟩
  left_inv x := by ext <;> rfl
  right_inv v := by ext i; fin_cases i <;> rfl
  map_add' x y := by ext i; fin_cases i <;> rfl
  map_smul' q x := by ext i; fin_cases i <;> rfl

@[simp] lemma toVec_0 (x : Quat) : toVec x 0 = x.c0 := rfl
@[simp] lemma toVec_1 (x : Quat) : toVec x 1 = x.c1 := rfl
@[simp] lemma toVec_2 (x : Quat) : toVec x 2 = x.c2 := rfl
@[simp] lemma toVec_3 (x : Quat) : toVec x 3 = x.c3 := rfl

lemma finrank_quat : Module.finrank ℚ Quat = 4 := by
  rw [toVec.finrank_eq, Module.finrank_fin_fun]

def trdLin : Quat →ₗ[ℚ] ℚ where
  toFun := trd
  map_add' x y := by simp [trd]; ring
  map_smul' q x := by simp [trd]; ring

@[simp] lemma trd_one : trd 1 = 2 := by simp [trd]
lemma trd_mul_comm (x y : Quat) : trd (x * y) = trd (y * x) := by
  simp [trd]; ring

def stdBasisElem : Fin 4 → Quat := ![1, qi, qj, qk]

@[simp] lemma stdBasisElem_0 : stdBasisElem 0 = 1 := rfl
@[simp] lemma stdBasisElem_1 : stdBasisElem 1 = qi := rfl
@[simp] lemma stdBasisElem_2 : stdBasisElem 2 = qj := rfl
@[simp] lemma stdBasisElem_3 : stdBasisElem 3 = qk := rfl

lemma eq_sum_stdBasis (x : Quat) :
    x = x.c0 • (1 : Quat) + x.c1 • qi + x.c2 • qj + x.c3 • qk := by
  ext <;> simp [qi, qj, qk]

lemma qk_eq : qk = qi * qj := by ext <;> simp [qi, qj, qk]

/-! ### Left-right operators `[a, b]` and trace formula (2) -/

def lrMat (a b : Quat) : Matrix (Fin 4) (Fin 4) ℚ :=
  fun r c => toVec (a * stdBasisElem c * b) r

lemma toVec_mul_eq (a b x : Quat) :
    toVec (a * x * b) = (lrMat a b).mulVec (toVec x) := by
  ext r
  simp only [Matrix.mulVec, dotProduct, lrMat, Fin.sum_univ_four,
    toVec_0, toVec_1, toVec_2, toVec_3,
    stdBasisElem_0, stdBasisElem_1, stdBasisElem_2, stdBasisElem_3]
  fin_cases r <;> simp [qi, qj, qk] <;> ring

lemma lrMat_mul (a₁ b₁ a₂ b₂ : Quat) :
    lrMat a₁ b₁ * lrMat a₂ b₂ = lrMat (a₁ * a₂) (b₂ * b₁) := by
  ext r c
  have h1 : ((lrMat a₁ b₁ * lrMat a₂ b₂).mulVec (toVec (stdBasisElem c))) r =
      (lrMat (a₁ * a₂) (b₂ * b₁)).mulVec (toVec (stdBasisElem c)) r := by
    rw [← Matrix.mulVec_mulVec, ← toVec_mul_eq, ← toVec_mul_eq, ← toVec_mul_eq]
    congr 1; simp [mul_assoc]
  have hvec : ∀ (M : Matrix (Fin 4) (Fin 4) ℚ),
      M.mulVec (toVec (stdBasisElem c)) r = M r c := fun M => by
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four,
      toVec_0, toVec_1, toVec_2, toVec_3]
    fin_cases c <;> simp [qi, qj, qk]
  rwa [hvec, hvec] at h1

lemma lrMat_one : lrMat 1 1 = 1 := by
  ext r c; fin_cases r <;> fin_cases c <;> simp [lrMat, qi, qj, qk]

/-- Equation (2): `Tr [a, b] = τ(a) τ(b)`. -/
lemma trace_lrMat (a b : Quat) : Matrix.trace (lrMat a b) = trd a * trd b := by
  simp only [Matrix.trace, Matrix.diag, lrMat, Fin.sum_univ_four,
    toVec_0, toVec_1, toVec_2, toVec_3,
    stdBasisElem_0, stdBasisElem_1, stdBasisElem_2, stdBasisElem_3,
    qi, qj, qk, trd, mul_c0, mul_c1, mul_c2, mul_c3, one_c0, one_c1, one_c2, one_c3]
  ring

/-! ### Basis families `z_s(t)`, `a_s`, `b_s`, change-of-basis `J_t`, and identity (5) -/

def signEps : Fin 4 → ℚ := ![-1, -1, 1, 1]
def signNu : Fin 4 → ℚ := ![-1, 1, -1, 1]

@[simp] lemma signEps_0 : signEps 0 = -1 := rfl
@[simp] lemma signEps_1 : signEps 1 = -1 := rfl
@[simp] lemma signEps_2 : signEps 2 = 1 := rfl
@[simp] lemma signEps_3 : signEps 3 = 1 := rfl
@[simp] lemma signNu_0 : signNu 0 = -1 := rfl
@[simp] lemma signNu_1 : signNu 1 = 1 := rfl
@[simp] lemma signNu_2 : signNu 2 = -1 := rfl
@[simp] lemma signNu_3 : signNu 3 = 1 := rfl

def zVec (t : ℚ) (s : Fin 4) : Quat :=
  ⟨1, 1 + t * signEps s, t * signNu s, t * signEps s * signNu s⟩

def aElem (s : Fin 4) : Quat := zVec hVal s

def bElem (s : Fin 4) : Quat :=
  ⟨1 - deltaVal / 2 + hVal * signEps s / 2,
   1 + hVal * signEps s / (2 * dVal),
   -hVal * signNu s / 2,
   hVal * signEps s * signNu s / (2 * dVal)⟩

def coords (t : ℚ) (x : Quat) (s : Fin 4) : ℚ :=
  (x.c0 + (signEps s * (x.c1 - x.c0) + signNu s * x.c2 + signEps s * signNu s * x.c3) / t) / 4

def coordsLin (t : ℚ) (s : Fin 4) : Quat →ₗ[ℚ] ℚ where
  toFun x := coords t x s
  map_add' x y := by simp [coords]; ring
  map_smul' q x := by simp [coords]; ring

def JMat (t : ℚ) : Matrix (Fin 4) (Fin 4) ℚ :=
  fun r s => toVec (zVec t s) r

def JInvMat (t : ℚ) : Matrix (Fin 4) (Fin 4) ℚ :=
  fun s r => coords t (stdBasisElem r) s

lemma coords_eq_mulVec (t : ℚ) (x : Quat) :
    coords t x = (JInvMat t).mulVec (toVec x) := by
  ext s
  simp only [Matrix.mulVec, dotProduct, JInvMat, coords, Fin.sum_univ_four,
    toVec_0, toVec_1, toVec_2, toVec_3,
    stdBasisElem_0, stdBasisElem_1, stdBasisElem_2, stdBasisElem_3]
  fin_cases s <;> simp [qi, qj, qk] <;> ring

lemma JInvMat_mul_JMat {t : ℚ} (ht : t ≠ 0) : JInvMat t * JMat t = 1 := by
  ext r c
  simp only [Matrix.mul_apply, JInvMat, JMat, Fin.sum_univ_four, coords,
    toVec_0, toVec_1, toVec_2, toVec_3,
    stdBasisElem_0, stdBasisElem_1, stdBasisElem_2, stdBasisElem_3, zVec]
  fin_cases r <;> fin_cases c <;>
    simp [qi, qj, qk, Matrix.one_apply] <;>
    field_simp [ht] <;> ring

lemma JMat_mul_JInvMat {t : ℚ} (ht : t ≠ 0) : JMat t * JInvMat t = 1 := by
  ext r c
  simp only [Matrix.mul_apply, JInvMat, JMat, Fin.sum_univ_four, coords,
    toVec_0, toVec_1, toVec_2, toVec_3,
    stdBasisElem_0, stdBasisElem_1, stdBasisElem_2, stdBasisElem_3, zVec]
  fin_cases r <;> fin_cases c <;>
    simp [qi, qj, qk, Matrix.one_apply] <;>
    field_simp [ht] <;> ring

lemma sum_coords_smul_zVec {t : ℚ} (ht : t ≠ 0) (x : Quat) :
    ∑ s : Fin 4, coords t x s • zVec t s = x := by
  apply toVec.injective
  ext r
  have h1 : toVec (∑ s : Fin 4, coords t x s • zVec t s) r =
      ((JMat t * JInvMat t).mulVec (toVec x)) r := by
    rw [map_sum, ← Matrix.mulVec_mulVec, ← coords_eq_mulVec]
    simp [Matrix.mulVec, dotProduct, JMat]
    congr 1; ext s; ring
  rw [h1, JMat_mul_JInvMat ht, Matrix.one_mulVec]

lemma coords_zVec {t : ℚ} (ht : t ≠ 0) (s s' : Fin 4) :
    coords t (zVec t s) s' = if s' = s then 1 else 0 := by
  have := congr_fun (congr_fun (JInvMat_mul_JMat ht) s') s
  simpa [Matrix.mul_apply, JMat, Matrix.one_apply, coords_eq_mulVec, Matrix.mulVec, dotProduct] using this

/-- Equation (5): `∑ s, a_s * x * b_s = 4 e τ(e x)`. -/
lemma sum_aElem_mul_bElem (x : Quat) :
    ∑ s : Fin 4, aElem s * x * bElem s = (4 * trd (qe * x)) • qe := by
  have hd : dVal = 1 - hVal ^ 2 := rfl
  have hne : dVal ≠ 0 := dVal_ne_zero
  ext <;>
  · simp only [Fin.sum_univ_four, add_c0, add_c1, add_c2, add_c3,
      aElem, bElem, zVec, signEps_0, signEps_1, signEps_2, signEps_3,
      signNu_0, signNu_1, signNu_2, signNu_3, qe, trd, smul_c0, smul_c1, smul_c2, smul_c3,
      mul_c0, mul_c1, mul_c2, mul_c3, deltaVal]
    field_simp [hne]
    rw [hd]
    ring

lemma aElem_ne_zero (s : Fin 4) : aElem s ≠ 0 := by
  intro h
  have := congrArg Quat.c0 h
  simp [aElem, zVec] at this

lemma bElem_ne_zero (s : Fin 4) : bElem s ≠ 0 := by
  intro h
  have := congrArg Quat.c0 h
  fin_cases s <;>
    simp [bElem, deltaVal, hVal] at this <;> norm_num at this

/-- Explicit rational coordinates showing `{aElem s}` spans `Quat` (it's a basis). -/
lemma eq_sum_aElem (x : Quat) :
    x = ∑ s : Fin 4, coords hVal x s • aElem s :=
  (sum_coords_smul_zVec hVal_ne_zero x).symm

/-- Explicit rational coordinates showing `{bElem s}` spans `Quat` (it's a basis). -/
def bCoords (x : Quat) (s : Fin 4) : ℚ :=
  let v0 := (x.c0 - dVal * x.c1) / (deltaVal / 2)
  let v1 := (x.c1 - v0) * (2 * dVal / hVal)
  let v2 := -x.c2 * (2 / hVal)
  let v3 := x.c3 * (2 * dVal / hVal)
  (v0 + signEps s * v1 + signNu s * v2 + signEps s * signNu s * v3) / 4

lemma eq_sum_bElem (x : Quat) :
    x = ∑ s : Fin 4, bCoords x s • bElem s := by
  have hd : dVal = 1 - hVal ^ 2 := rfl
  have hdel : deltaVal = hVal ^ 2 := rfl
  have hne_d : dVal ≠ 0 := dVal_ne_zero
  have hne_h : hVal ≠ 0 := hVal_ne_zero
  have hne_del : deltaVal ≠ 0 := ne_of_gt deltaVal_pos
  ext <;>
  · simp only [Fin.sum_univ_four, add_c0, add_c1, add_c2, add_c3,
      smul_c0, smul_c1, smul_c2, smul_c3, bCoords, bElem,
      signEps_0, signEps_1, signEps_2, signEps_3,
      signNu_0, signNu_1, signNu_2, signNu_3]
    field_simp [hne_d, hne_h, hne_del]
    rw [hd, hdel]
    ring

/-! ### Operator matrices `opMat`, `KMat`, `N0Mat`, Kronecker products, and Swap `RMat` -/

def opMat (t : ℚ) (a b : Quat) : Matrix (Fin 4) (Fin 4) ℚ :=
  fun r c => coords t (a * zVec t c * b) r

lemma opMat_eq_conj (t : ℚ) (a b : Quat) :
    opMat t a b = JInvMat t * lrMat a b * JMat t := by
  ext r c
  calc opMat t a b r c
      = coords t (a * zVec t c * b) r := rfl
    _ = ((JInvMat t).mulVec (toVec (a * zVec t c * b))) r := by
        rw [← coords_eq_mulVec]
    _ = ((JInvMat t).mulVec ((lrMat a b).mulVec (toVec (zVec t c)))) r := by
        rw [toVec_mul_eq]
    _ = ((JInvMat t * lrMat a b).mulVec (toVec (zVec t c))) r := by
        rw [Matrix.mulVec_mulVec]
    _ = (JInvMat t * lrMat a b * JMat t) r c := by
        simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, JMat]

lemma opMat_mul {t : ℚ} (ht : t ≠ 0) (a₁ b₁ a₂ b₂ : Quat) :
    opMat t a₁ b₁ * opMat t a₂ b₂ = opMat t (a₁ * a₂) (b₂ * b₁) := by
  rw [opMat_eq_conj, opMat_eq_conj, opMat_eq_conj]
  calc JInvMat t * lrMat a₁ b₁ * JMat t * (JInvMat t * lrMat a₂ b₂ * JMat t)
      = JInvMat t * lrMat a₁ b₁ * (JMat t * JInvMat t) * lrMat a₂ b₂ * JMat t := by
          simp [Matrix.mul_assoc]
    _ = JInvMat t * (lrMat a₁ b₁ * lrMat a₂ b₂) * JMat t := by
          rw [JMat_mul_JInvMat ht]; simp [Matrix.mul_assoc]
    _ = JInvMat t * lrMat (a₁ * a₂) (b₂ * b₁) * JMat t := by
          rw [lrMat_mul]

lemma trace_opMat {t : ℚ} (ht : t ≠ 0) (a b : Quat) :
    Matrix.trace (opMat t a b) = trd a * trd b := by
  rw [opMat_eq_conj, Matrix.trace_mul_cycle, JMat_mul_JInvMat ht, Matrix.one_mul, trace_lrMat]

def KMat (s t : Fin 4) : Matrix (Fin 4) (Fin 4) ℚ := opMat etaVal (aElem s) (bElem t)
def N0Mat (s t : Fin 4) : Matrix (Fin 4) (Fin 4) ℚ := opMat 1 (aElem s) (bElem t)

/-- Kronecker product of `4 × 4` matrices indexed by `Fin 4 × Fin 4`. -/
def kron {α : Type*} [Mul α] (A B : Matrix (Fin 4) (Fin 4) α) :
    Matrix (Fin 4 × Fin 4) (Fin 4 × Fin 4) α :=
  fun p q => A p.1 q.1 * B p.2 q.2

lemma kron_mul {R : Type*} [CommSemiring R] (A₁ B₁ A₂ B₂ : Matrix (Fin 4) (Fin 4) R) :
    kron A₁ B₁ * kron A₂ B₂ = kron (A₁ * A₂) (B₁ * B₂) := by
  ext ⟨p1, p2⟩ ⟨q1, q2⟩
  simp only [Matrix.mul_apply, kron, Fintype.sum_prod_type, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r2 _ => Finset.sum_congr rfl fun r1 _ => ?_
  ring

lemma kron_one {R : Type*} [CommSemiring R] : kron (1 : Matrix (Fin 4) (Fin 4) R) 1 = 1 := by
  ext ⟨p1, p2⟩ ⟨q1, q2⟩
  by_cases h1 : p1 = q1 <;> by_cases h2 : p2 = q2 <;> simp [kron, Matrix.one_apply, h1, h2]

lemma kron_add_left {R : Type*} [CommSemiring R] (A₁ A₂ B : Matrix (Fin 4) (Fin 4) R) :
    kron (A₁ + A₂) B = kron A₁ B + kron A₂ B := by
  ext ⟨p1, p2⟩ ⟨q1, q2⟩; simp [kron, add_mul]

lemma kron_add_right {R : Type*} [CommSemiring R] (A B₁ B₂ : Matrix (Fin 4) (Fin 4) R) :
    kron A (B₁ + B₂) = kron A B₁ + kron A B₂ := by
  ext ⟨p1, p2⟩ ⟨q1, q2⟩; simp [kron, mul_add]

lemma kron_smul_left {R : Type*} [CommSemiring R] (c : R) (A B : Matrix (Fin 4) (Fin 4) R) :
    kron (c • A) B = c • kron A B := by
  ext ⟨p1, p2⟩ ⟨q1, q2⟩; simp [kron, mul_assoc]

lemma kron_smul_right {R : Type*} [CommSemiring R] (c : R) (A B : Matrix (Fin 4) (Fin 4) R) :
    kron A (c • B) = c • kron A B := by
  ext ⟨p1, p2⟩ ⟨q1, q2⟩; simp [kron]; ring

def omegaCoeff : Fin 4 → ℚ := ![1 / 2, 1 / (2 * dVal), -(1 / 2), 1 / (2 * dVal)]

@[simp] lemma omegaCoeff_0 : omegaCoeff 0 = 1 / 2 := rfl
@[simp] lemma omegaCoeff_1 : omegaCoeff 1 = 1 / (2 * dVal) := rfl
@[simp] lemma omegaCoeff_2 : omegaCoeff 2 = -(1 / 2) := rfl
@[simp] lemma omegaCoeff_3 : omegaCoeff 3 = 1 / (2 * dVal) := rfl

/-- Swap operator `S` (right multiplication by `Ω` in `D ⊗ D`), in the standard basis. -/
def SMat : Matrix (Fin 4 × Fin 4) (Fin 4 × Fin 4) ℚ :=
  ∑ m : Fin 4, omegaCoeff m • kron (lrMat 1 (stdBasisElem m)) (lrMat 1 (stdBasisElem m))

lemma SMat_transpose_swap (p q : Fin 4 × Fin 4) :
    SMat (p.2, p.1) (q.2, q.1) = SMat p q := by
  simp only [SMat, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, kron]
  refine Finset.sum_congr rfl fun m _ => ?_
  ring

private lemma lrMat_left_comm_right (a u : Quat) :
    lrMat a 1 * lrMat 1 u = lrMat 1 u * lrMat a 1 := by
  rw [lrMat_mul, lrMat_mul, one_mul, mul_one, mul_one, one_mul]

lemma SMat_comm_left (a c : Quat) :
    SMat * kron (lrMat a 1) (lrMat c 1) = kron (lrMat a 1) (lrMat c 1) * SMat := by
  simp only [SMat, Finset.sum_mul, Finset.mul_sum, Matrix.smul_mul, Matrix.mul_smul, kron_mul]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [lrMat_left_comm_right, lrMat_left_comm_right]

private lemma lrMat_right_add (b₁ b₂ : Quat) :
    lrMat 1 (b₁ + b₂) = lrMat 1 b₁ + lrMat 1 b₂ := by
  ext r c; simp [lrMat, mul_add]

private lemma lrMat_right_smul (q : ℚ) (b : Quat) :
    lrMat 1 (q • b) = q • lrMat 1 b := by
  ext r c; simp [lrMat, Algebra.mul_smul_comm]

private lemma lrMat_right_neg (b : Quat) :
    lrMat 1 (-b) = -(lrMat 1 b) := by
  have := lrMat_right_smul (-1) b
  simpa using this

private lemma qi_mul_qi : qi * qi = dVal • (1 : Quat) := by ext <;> simp [qi]
private lemma qj_mul_qj : qj * qj = (-1 : ℚ) • (1 : Quat) := by ext <;> simp [qj]
private lemma qk_mul_qk : qk * qk = dVal • (1 : Quat) := by ext <;> simp [qk]
private lemma qi_mul_qj : qi * qj = qk := by ext <;> simp [qi, qj, qk]
private lemma qj_mul_qi : qj * qi = -qk := by ext <;> simp [qi, qj, qk]
private lemma qi_mul_qk : qi * qk = dVal • qj := by ext <;> simp [qi, qj, qk]
private lemma qk_mul_qi : qk * qi = (-dVal) • qj := by ext <;> simp [qi, qj, qk]
private lemma qj_mul_qk : qj * qk = qi := by ext <;> simp [qi, qj, qk]
private lemma qk_mul_qj : qk * qj = -qi := by ext <;> simp [qi, qj, qk]

private lemma SMat_swap_qi_left :
    SMat * kron (lrMat 1 qi) 1 = kron 1 (lrMat 1 qi) * SMat := by
  have hne : dVal ≠ 0 := dVal_ne_zero
  have hnegR : ∀ A B : Matrix (Fin 4) (Fin 4) ℚ, kron A (-B) = -kron A B := by
    intro A B; ext p q; simp [kron]
  have h1 : (1 / (2 * dVal) * dVal : ℚ) = 1 / 2 := by field_simp [hne]
  have h2 : (1 / (2 * dVal) * -dVal : ℚ) = -(1 / 2) := by field_simp [hne]
  simp only [SMat, Fin.sum_univ_four,
    omegaCoeff_0, omegaCoeff_1, omegaCoeff_2, omegaCoeff_3,
    stdBasisElem_0, stdBasisElem_1, stdBasisElem_2, stdBasisElem_3,
    Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
    ← lrMat_one, kron_mul, lrMat_mul, one_mul, mul_one,
    qi_mul_qi, qi_mul_qj, qj_mul_qi, qi_mul_qk, qk_mul_qi,
    lrMat_right_smul, lrMat_right_neg, kron_smul_left, kron_smul_right,
    hnegR, smul_smul, smul_neg, h1, h2, neg_smul, neg_neg, Matrix.neg_mul, Matrix.mul_neg]
  abel

private lemma SMat_swap_qj_left :
    SMat * kron (lrMat 1 qj) 1 = kron 1 (lrMat 1 qj) * SMat := by
  have hnegL : ∀ A B : Matrix (Fin 4) (Fin 4) ℚ, kron (-A) B = -kron A B := by
    intro A B; ext p q; simp [kron]
  have hnegR : ∀ A B : Matrix (Fin 4) (Fin 4) ℚ, kron A (-B) = -kron A B := by
    intro A B; ext p q; simp [kron]
  simp only [SMat, Fin.sum_univ_four,
    omegaCoeff_0, omegaCoeff_1, omegaCoeff_2, omegaCoeff_3,
    stdBasisElem_0, stdBasisElem_1, stdBasisElem_2, stdBasisElem_3,
    Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
    ← lrMat_one, kron_mul, lrMat_mul, one_mul, mul_one,
    qj_mul_qj, qj_mul_qi, qi_mul_qj, qj_mul_qk, qk_mul_qj,
    lrMat_right_smul, lrMat_right_neg, kron_smul_left, kron_smul_right,
    hnegL, hnegR, smul_smul, smul_neg, neg_smul, neg_neg, mul_neg, mul_one, neg_mul]
  abel

private lemma SMat_swap_qk_left :
    SMat * kron (lrMat 1 qk) 1 = kron 1 (lrMat 1 qk) * SMat := by
  have h1 : lrMat 1 qk = lrMat 1 qj * lrMat 1 qi := by
    rw [lrMat_mul, one_mul, qk_eq]
  rw [h1]
  have h2 : kron (lrMat 1 qj * lrMat 1 qi) (1 : Matrix (Fin 4) (Fin 4) ℚ) =
      kron (lrMat 1 qj) 1 * kron (lrMat 1 qi) 1 := by rw [kron_mul, one_mul]
  have h3 : kron (1 : Matrix (Fin 4) (Fin 4) ℚ) (lrMat 1 qj * lrMat 1 qi) =
      kron 1 (lrMat 1 qj) * kron 1 (lrMat 1 qi) := by rw [kron_mul, one_mul]
  rw [h2, h3, ← Matrix.mul_assoc, SMat_swap_qj_left, Matrix.mul_assoc, SMat_swap_qi_left,
      ← Matrix.mul_assoc]

lemma SMat_swap_left (b : Quat) :
    SMat * kron (lrMat 1 b) 1 = kron 1 (lrMat 1 b) * SMat := by
  rw [eq_sum_stdBasis b]
  simp only [lrMat_right_add, lrMat_right_smul, kron_add_left, kron_add_right,
    kron_smul_left, kron_smul_right, Matrix.mul_add, Matrix.add_mul,
    Matrix.mul_smul, Matrix.smul_mul]
  rw [lrMat_one, kron_one, Matrix.mul_one, Matrix.one_mul,
      SMat_swap_qi_left, SMat_swap_qj_left, SMat_swap_qk_left]

lemma SMat_swap_right (c : Quat) :
    SMat * kron 1 (lrMat 1 c) = kron (lrMat 1 c) 1 * SMat := by
  ext ⟨r1, r2⟩ ⟨c1, c2⟩
  have h := congr_fun (congr_fun (SMat_swap_left c) (r2, r1)) (c2, c1)
  simp only [Matrix.mul_apply, Fintype.sum_prod_type] at h ⊢
  calc ∑ k1 : Fin 4, ∑ k2 : Fin 4, SMat (r1, r2) (k1, k2) * kron (1 : Matrix (Fin 4) (Fin 4) ℚ) (lrMat 1 c) (k1, k2) (c1, c2)
      = ∑ k2 : Fin 4, ∑ k1 : Fin 4, SMat (r2, r1) (k2, k1) * kron (lrMat 1 c) 1 (k2, k1) (c2, c1) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k2 _ => Finset.sum_congr rfl fun k1 _ => ?_
          rw [SMat_transpose_swap (r1, r2) (k1, k2)]; simp only [kron]; ring
    _ = ∑ k2 : Fin 4, ∑ k1 : Fin 4, kron 1 (lrMat 1 c) (r2, r1) (k2, k1) * SMat (k2, k1) (c2, c1) := h
    _ = ∑ k1 : Fin 4, ∑ k2 : Fin 4, kron (lrMat 1 c) 1 (r1, r2) (k1, k2) * SMat (k1, k2) (c1, c2) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k1 _ => Finset.sum_congr rfl fun k2 _ => ?_
          rw [SMat_transpose_swap (k1, k2) (c1, c2)]; simp only [kron]; ring

lemma SMat_swap_right_both (b c : Quat) :
    SMat * kron (lrMat 1 b) (lrMat 1 c) = kron (lrMat 1 c) (lrMat 1 b) * SMat := by
  have h1 : kron (lrMat 1 b) (lrMat 1 c) = kron (lrMat 1 b) 1 * kron 1 (lrMat 1 c) := by
    rw [kron_mul, mul_one, one_mul]
  have h2 : kron (lrMat 1 c) (lrMat 1 b) = kron 1 (lrMat 1 b) * kron (lrMat 1 c) 1 := by
    rw [kron_mul, one_mul, mul_one]
  rw [h1, h2, ← Matrix.mul_assoc, SMat_swap_left, Matrix.mul_assoc, SMat_swap_right,
      ← Matrix.mul_assoc]

/-- Main intertwining identity for `S` and `[a, b] ⊗ [c, d']`. -/
lemma SMat_intertwine (a b c d' : Quat) :
    SMat * kron (lrMat a b) (lrMat c d') = kron (lrMat a d') (lrMat c b) * SMat := by
  have hL : kron (lrMat a b) (lrMat c d') =
      kron (lrMat a 1) (lrMat c 1) * kron (lrMat 1 b) (lrMat 1 d') := by
    rw [kron_mul, lrMat_mul, lrMat_mul, mul_one, mul_one, mul_one, mul_one]
  have hR : kron (lrMat a d') (lrMat c b) =
      kron (lrMat a 1) (lrMat c 1) * kron (lrMat 1 d') (lrMat 1 b) := by
    rw [kron_mul, lrMat_mul, lrMat_mul, mul_one, mul_one, mul_one, mul_one]
  rw [hL, hR, ← Matrix.mul_assoc, SMat_comm_left, Matrix.mul_assoc, SMat_swap_right_both,
      ← Matrix.mul_assoc]

/-- Equation (3a): `Ω² = 1`, i.e., `S² = I`. -/
lemma SMat_sq : SMat * SMat = 1 := by
  have hne : dVal ≠ 0 := dVal_ne_zero
  have hneg2 : ∀ A : Matrix (Fin 4) (Fin 4) ℚ, kron (-A) (-A) = kron A A := by
    intro A; ext p q; simp [kron]
  simp only [SMat, Fin.sum_univ_four,
    omegaCoeff_0, omegaCoeff_1, omegaCoeff_2, omegaCoeff_3,
    stdBasisElem_0, stdBasisElem_1, stdBasisElem_2, stdBasisElem_3,
    Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
    kron_mul, lrMat_mul, one_mul, mul_one,
    qi_mul_qi, qj_mul_qj, qk_mul_qk, qi_mul_qj, qj_mul_qi,
    qi_mul_qk, qk_mul_qi, qj_mul_qk, qk_mul_qj,
    lrMat_right_smul, lrMat_right_neg, kron_smul_left, kron_smul_right,
    hneg2, smul_smul]
  rw [lrMat_one, kron_one]
  ext p q
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
  field_simp [hne]
  ring

/-! ### `RMat`, `RInvMat`, and Equation (6) -/

def RMat : Matrix (Fin 4 × Fin 4) (Fin 4 × Fin 4) ℚ :=
  kron (JInvMat 1) (JInvMat 1) * SMat * kron (JMat etaVal) (JMat etaVal)

def RInvMat : Matrix (Fin 4 × Fin 4) (Fin 4 × Fin 4) ℚ :=
  kron (JInvMat etaVal) (JInvMat etaVal) * SMat * kron (JMat 1) (JMat 1)

lemma RMat_mul_RInvMat : RMat * RInvMat = 1 := by
  unfold RMat RInvMat
  calc kron (JInvMat 1) (JInvMat 1) * SMat * kron (JMat etaVal) (JMat etaVal) *
        (kron (JInvMat etaVal) (JInvMat etaVal) * SMat * kron (JMat 1) (JMat 1))
      = kron (JInvMat 1) (JInvMat 1) * SMat *
        (kron (JMat etaVal) (JMat etaVal) * kron (JInvMat etaVal) (JInvMat etaVal)) *
        SMat * kron (JMat 1) (JMat 1) := by simp [Matrix.mul_assoc]
    _ = kron (JInvMat 1) (JInvMat 1) * (SMat * SMat) * kron (JMat 1) (JMat 1) := by
        rw [kron_mul, JMat_mul_JInvMat etaVal_ne_zero, kron_one, Matrix.mul_one]
        simp [Matrix.mul_assoc]
    _ = kron (JInvMat 1) (JInvMat 1) * kron (JMat 1) (JMat 1) := by
        rw [SMat_sq, Matrix.mul_one]
    _ = 1 := by
        rw [kron_mul, JInvMat_mul_JMat one_ne_zero, kron_one]

lemma RInvMat_mul_RMat : RInvMat * RMat = 1 := by
  unfold RMat RInvMat
  calc kron (JInvMat etaVal) (JInvMat etaVal) * SMat * kron (JMat 1) (JMat 1) *
        (kron (JInvMat 1) (JInvMat 1) * SMat * kron (JMat etaVal) (JMat etaVal))
      = kron (JInvMat etaVal) (JInvMat etaVal) * SMat *
        (kron (JMat 1) (JMat 1) * kron (JInvMat 1) (JInvMat 1)) *
        SMat * kron (JMat etaVal) (JMat etaVal) := by simp [Matrix.mul_assoc]
    _ = kron (JInvMat etaVal) (JInvMat etaVal) * (SMat * SMat) * kron (JMat etaVal) (JMat etaVal) := by
        rw [kron_mul, JMat_mul_JInvMat one_ne_zero, kron_one, Matrix.mul_one]
        simp [Matrix.mul_assoc]
    _ = kron (JInvMat etaVal) (JInvMat etaVal) * kron (JMat etaVal) (JMat etaVal) := by
        rw [SMat_sq, Matrix.mul_one]
    _ = 1 := by
        rw [kron_mul, JInvMat_mul_JMat etaVal_ne_zero, kron_one]

/-- Equation (6): `R (K_{st} ⊗ K_{vu}) R⁻¹ = N⁰_{su} ⊗ N⁰_{vt}`. -/
lemma RMat_conj_KMat (s t u v : Fin 4) :
    RMat * kron (KMat s t) (KMat v u) * RInvMat = kron (N0Mat s u) (N0Mat v t) := by
  unfold RMat RInvMat KMat N0Mat
  rw [opMat_eq_conj, opMat_eq_conj, opMat_eq_conj, opMat_eq_conj]
  have hK : kron (JInvMat etaVal * lrMat (aElem s) (bElem t) * JMat etaVal)
                 (JInvMat etaVal * lrMat (aElem v) (bElem u) * JMat etaVal) =
      kron (JInvMat etaVal) (JInvMat etaVal) *
      kron (lrMat (aElem s) (bElem t)) (lrMat (aElem v) (bElem u)) *
      kron (JMat etaVal) (JMat etaVal) := by
    rw [kron_mul, kron_mul]
  have hN : kron (JInvMat 1 * lrMat (aElem s) (bElem u) * JMat 1)
                 (JInvMat 1 * lrMat (aElem v) (bElem t) * JMat 1) =
      kron (JInvMat 1) (JInvMat 1) *
      kron (lrMat (aElem s) (bElem u)) (lrMat (aElem v) (bElem t)) *
      kron (JMat 1) (JMat 1) := by
    rw [kron_mul, kron_mul]
  rw [hK, hN]
  calc kron (JInvMat 1) (JInvMat 1) * SMat * kron (JMat etaVal) (JMat etaVal) *
        (kron (JInvMat etaVal) (JInvMat etaVal) *
         kron (lrMat (aElem s) (bElem t)) (lrMat (aElem v) (bElem u)) *
         kron (JMat etaVal) (JMat etaVal)) *
        (kron (JInvMat etaVal) (JInvMat etaVal) * SMat * kron (JMat 1) (JMat 1))
      = kron (JInvMat 1) (JInvMat 1) * SMat *
        (kron (JMat etaVal) (JMat etaVal) * kron (JInvMat etaVal) (JInvMat etaVal)) *
        kron (lrMat (aElem s) (bElem t)) (lrMat (aElem v) (bElem u)) *
        (kron (JMat etaVal) (JMat etaVal) * kron (JInvMat etaVal) (JInvMat etaVal)) *
        SMat * kron (JMat 1) (JMat 1) := by simp [Matrix.mul_assoc]
    _ = kron (JInvMat 1) (JInvMat 1) *
        (SMat * kron (lrMat (aElem s) (bElem t)) (lrMat (aElem v) (bElem u))) *
        SMat * kron (JMat 1) (JMat 1) := by
        rw [kron_mul, JMat_mul_JInvMat etaVal_ne_zero, kron_one]
        simp [Matrix.mul_assoc]
    _ = kron (JInvMat 1) (JInvMat 1) *
        kron (lrMat (aElem s) (bElem u)) (lrMat (aElem v) (bElem t)) *
        (SMat * SMat) * kron (JMat 1) (JMat 1) := by
        rw [SMat_intertwine]
        simp [Matrix.mul_assoc]
    _ = kron (JInvMat 1) (JInvMat 1) *
        kron (lrMat (aElem s) (bElem u)) (lrMat (aElem v) (bElem t)) *
        kron (JMat 1) (JMat 1) := by
        rw [SMat_sq, Matrix.mul_one]

/-- Key formula for `(K_{st} ⊗ K_{vu}) R⁻¹` used in Section 2 positivity. -/
lemma KMat_kron_mul_RInvMat (s t u v : Fin 4) :
    kron (KMat s t) (KMat v u) * RInvMat =
      kron (JInvMat etaVal) (JInvMat etaVal) * SMat *
      kron (lrMat (aElem s) (bElem u) * JMat 1) (lrMat (aElem v) (bElem t) * JMat 1) := by
  have h1 := congr_arg (RInvMat * ·) (RMat_conj_KMat s t u v)
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, RInvMat_mul_RMat, Matrix.one_mul] at h1
  rw [h1]
  unfold RInvMat N0Mat
  rw [opMat_eq_conj, opMat_eq_conj]
  have hN : kron (JInvMat 1 * lrMat (aElem s) (bElem u) * JMat 1)
                 (JInvMat 1 * lrMat (aElem v) (bElem t) * JMat 1) =
      kron (JInvMat 1) (JInvMat 1) *
      kron (lrMat (aElem s) (bElem u) * JMat 1) (lrMat (aElem v) (bElem t) * JMat 1) := by
    rw [kron_mul]
    simp [Matrix.mul_assoc]
  rw [hN]
  calc kron (JInvMat etaVal) (JInvMat etaVal) * SMat * kron (JMat 1) (JMat 1) *
        (kron (JInvMat 1) (JInvMat 1) *
         kron (lrMat (aElem s) (bElem u) * JMat 1) (lrMat (aElem v) (bElem t) * JMat 1))
      = kron (JInvMat etaVal) (JInvMat etaVal) * SMat *
        (kron (JMat 1) (JMat 1) * kron (JInvMat 1) (JInvMat 1)) *
        kron (lrMat (aElem s) (bElem u) * JMat 1) (lrMat (aElem v) (bElem t) * JMat 1) := by
          simp [Matrix.mul_assoc]
    _ = kron (JInvMat etaVal) (JInvMat etaVal) * SMat *
        kron (lrMat (aElem s) (bElem u) * JMat 1) (lrMat (aElem v) (bElem t) * JMat 1) := by
        rw [kron_mul, JMat_mul_JInvMat one_ne_zero, kron_one, Matrix.mul_one]

/-! ### Rank-1 diagonal sums `H0` and `H0'` -/

def H0Mat : Matrix (Fin 4) (Fin 4) ℚ := ∑ s : Fin 4, KMat s s
def H0'Mat : Matrix (Fin 4) (Fin 4) ℚ := ∑ s : Fin 4, N0Mat s s

lemma H0Mat_entry (r c : Fin 4) :
    H0Mat r c = trd (qe * zVec etaVal c) := by
  simp only [H0Mat, KMat, Matrix.sum_apply, opMat]
  change ∑ s : Fin 4, coordsLin etaVal r (aElem s * zVec etaVal c * bElem s) = _
  rw [← map_sum, sum_aElem_mul_bElem]
  simp [coordsLin, coords, qe]
  ring

lemma H0Mat_sq : H0Mat * H0Mat = (8 * (1 + dVal)) • H0Mat := by
  ext r c
  simp only [Matrix.mul_apply, H0Mat_entry, Matrix.smul_apply, smul_eq_mul]
  have hsum : ∑ k : Fin 4, trd (qe * zVec etaVal k) = 8 * (1 + dVal) := by
    simp [Fin.sum_univ_four, trd, qe, zVec]
    ring
  rw [← Finset.sum_mul, hsum]

lemma trace_H0Mat : Matrix.trace H0Mat = 8 * (1 + dVal) := by
  simp only [Matrix.trace, Matrix.diag, H0Mat_entry]
  simp [Fin.sum_univ_four, trd, qe, zVec]
  ring

lemma H0Mat_rank_one (r₁ c₁ r₂ c₂ : Fin 4) :
    H0Mat r₁ c₁ * H0Mat r₂ c₂ = H0Mat r₁ c₂ * H0Mat r₂ c₁ := by
  simp [H0Mat_entry]; ring

/-- Column matrix `W0 = ∑_{s,u} N0_{su} ⊗ N0_{us} = R (H0 ⊗ H0) R⁻¹`. -/
def W0Mat : Matrix (Fin 4 × Fin 4) (Fin 4 × Fin 4) ℚ :=
  ∑ s : Fin 4, ∑ u : Fin 4, kron (N0Mat s u) (N0Mat u s)

lemma W0Mat_eq_conj : W0Mat = RMat * kron H0Mat H0Mat * RInvMat := by
  have hk : kron H0Mat H0Mat = ∑ s : Fin 4, ∑ u : Fin 4, kron (KMat s s) (KMat u u) := by
    ext ⟨r1, r2⟩ ⟨c1, c2⟩
    simp only [kron, H0Mat, Matrix.sum_apply, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
  rw [hk, Matrix.mul_sum, Matrix.sum_mul]
  unfold W0Mat
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun u _ => ?_
  exact (RMat_conj_KMat s s u u).symm

lemma W0Mat_rank_one (p₁ q₁ p₂ q₂ : Fin 4 × Fin 4) :
    W0Mat p₁ q₁ * W0Mat p₂ q₂ = W0Mat p₁ q₂ * W0Mat p₂ q₁ := by
  rw [W0Mat_eq_conj]
  have hfactor : ∀ p q : Fin 4 × Fin 4,
      (RMat * kron H0Mat H0Mat * RInvMat) p q =
        (∑ a : Fin 4 × Fin 4, RMat p a) *
        (∑ b : Fin 4 × Fin 4, trd (qe * zVec etaVal b.1) * trd (qe * zVec etaVal b.2) * RInvMat b q) := by
    intro p q
    simp only [Matrix.mul_apply, kron, H0Mat_entry, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
    ring
  rw [hfactor p₁ q₁, hfactor p₂ q₂, hfactor p₁ q₂, hfactor p₂ q₁]
  ring

end Quat
end RevCA
