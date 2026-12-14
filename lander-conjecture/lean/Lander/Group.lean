import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic
import Mathlib.GroupTheory.Sylow

/-!
# The Group `G = C₉ × C₈³ × C₂⁵`, Its Sylow 3-Subgroup, and Coset Decomposition

This module defines:
- the additive group `GAdd = ZMod 9 × (Fin 3 → ZMod 8) × (Fin 5 → ZMod 2)` and multiplicative
  counterpart `G = Multiplicative GAdd`;
- cardinality `|G| = 147456` and the proof that every Sylow 3-subgroup of `G` is cyclic;
- the decomposition `Cell × Offset ≃ GAdd` corresponding to `U = H / A = C₄³` (576 cells with
  `C₉`) and `A = 4 C₈³ × C₂⁵ ≅ C₂⁸` (256 offsets);
- the characters `charA` on `A` indexed by `Label = Fin 8 × Fin 32`, and bit-level helpers for
  `Q`-packet translations.
-/

namespace Lander

/-- Additive 2-part `H = C₈³ × C₂⁵`. -/
abbrev HAdd : Type := (Fin 3 → ZMod 8) × (Fin 5 → ZMod 2)

/-- Additive group `G = C₉ × C₈³ × C₂⁵`. -/
abbrev GAdd : Type := ZMod 9 × HAdd

/-- Multiplicative 2-part `H`. -/
abbrev H : Type := Multiplicative HAdd

/-- Multiplicative group `G = C₉ × C₈³ × C₂⁵`. -/
abbrev G : Type := Multiplicative GAdd

theorem card_HAdd : Fintype.card HAdd = 16384 := by
  simp [HAdd]

theorem card_GAdd : Fintype.card GAdd = 147456 := by
  simp [GAdd, HAdd]

theorem card_H : Fintype.card H = 16384 := by
  simp [H]

theorem card_G : Fintype.card G = 147456 := by
  simp [G]

/-- Group isomorphism `G ≃* C₉ × H`. -/
def G_mulEquiv_prod : G ≃* Multiplicative (ZMod 9) × H where
  toFun g := (Multiplicative.ofAdd (Multiplicative.toAdd g).1,
              Multiplicative.ofAdd (Multiplicative.toAdd g).2)
  invFun p := Multiplicative.ofAdd (Multiplicative.toAdd p.1, Multiplicative.toAdd p.2)
  left_inv g := by cases g; rfl
  right_inv p := by rcases p with ⟨a, b⟩; rfl
  map_mul' g₁ g₂ := by rfl

/-- In `ZMod 8`, if `3 ^ k • x = 0`, then `x = 0`. -/
private lemma zmod8_eq_zero_of_three_pow_nsmul {k : ℕ} {x : ZMod 8}
    (h : 3 ^ k • x = 0) : x = 0 := by
  have hcop : Nat.Coprime (3 ^ k) 8 := (by decide : Nat.Coprime 3 8).pow_left k
  have hu : IsUnit ((3 ^ k : ℕ) : ZMod 8) := (ZMod.isUnit_iff_coprime (3 ^ k) 8).mpr hcop
  rw [nsmul_eq_mul] at h
  exact hu.mul_right_eq_zero.mp h

/-- In `ZMod 2`, if `3 ^ k • y = 0`, then `y = 0`. -/
private lemma zmod2_eq_zero_of_three_pow_nsmul {k : ℕ} {y : ZMod 2}
    (h : 3 ^ k • y = 0) : y = 0 := by
  have hcop : Nat.Coprime (3 ^ k) 2 := (by decide : Nat.Coprime 3 2).pow_left k
  have hu : IsUnit ((3 ^ k : ℕ) : ZMod 2) := (ZMod.isUnit_iff_coprime (3 ^ k) 2).mpr hcop
  rw [nsmul_eq_mul] at h
  exact hu.mul_right_eq_zero.mp h

/-- Projection `G →* Multiplicative (ZMod 9)`. -/
def projC9 : G →* Multiplicative (ZMod 9) where
  toFun g := Multiplicative.ofAdd (Multiplicative.toAdd g).1
  map_one' := rfl
  map_mul' _ _ := rfl

/-- Every Sylow 3-subgroup of `G = C₉ × C₈³ × C₂⁵` is cyclic. -/
theorem sylow3_cyclic (P : Sylow 3 G) : IsCyclic P := by
  let f : P →* Multiplicative (ZMod 9) := projC9.comp P.toSubgroup.subtype
  have hf : Function.Injective f := by
    intro a b hab
    apply Subtype.ext
    have h1 : (Multiplicative.toAdd (a : G)).1 = (Multiplicative.toAdd (b : G)).1 := by
      simpa [f, projC9] using congrArg Multiplicative.toAdd hab
    have h2 : ∀ g : P, (Multiplicative.toAdd (g : G)).2 = 0 := by
      intro g
      obtain ⟨k, hk⟩ := P.isPGroup' g
      have hk' : (3 ^ k) • (Multiplicative.toAdd (g : G)) = 0 := by
        have := congrArg Multiplicative.toAdd (congrArg Subtype.val hk)
        simpa [toAdd_pow] using this
      ext i
      · exact zmod8_eq_zero_of_three_pow_nsmul (congrFun (congrArg (fun z : GAdd => z.2.1) hk') i)
      · exact zmod2_eq_zero_of_three_pow_nsmul (congrFun (congrArg (fun z : GAdd => z.2.2) hk') i)
    apply Multiplicative.toAdd.injective
    exact Prod.ext h1 (by rw [h2 a, h2 b])
  exact isCyclic_of_injective f hf

/-! ### Bit-level coordinates for `A` and `U = H / A` -/

/-- Label `μ = (τ, s) ∈ 𝔽₂³ × 𝔽₂⁵` for a character of `A = 4 C₈³ × C₂⁵`. -/
abbrev Label : Type := Fin 8 × Fin 32

/-- Cell `(r, u, b) ∈ C₉ × 𝔽₂³ × 𝔽₂³` indexing the 576 cosets of `A` in `G`. -/
abbrev Cell : Type := Fin 9 × Fin 8 × Fin 8

/-- Offset `(h, y) ∈ 𝔽₂³ × 𝔽₂⁵` indexing the 256 elements of `A`. -/
abbrev Offset : Type := Fin 8 × Fin 32

/-- Bitwise XOR on `Fin 8`. -/
def xor8 (a b : Fin 8) : Fin 8 :=
  ⟨a.val ^^^ b.val, Nat.xor_lt_two_pow (n := 3) a.isLt b.isLt⟩

/-- Bitwise XOR on `Fin 32`. -/
def xor32 (a b : Fin 32) : Fin 32 :=
  ⟨a.val ^^^ b.val, Nat.xor_lt_two_pow (n := 5) a.isLt b.isLt⟩

/-- Bitwise XOR on `Label` (or `Offset`). -/
def xorLabel (μ₁ μ₂ : Label) : Label :=
  (xor8 μ₁.1 μ₂.1, xor32 μ₁.2 μ₂.2)

/-- Dot product in `𝔽₂³` (low bit first). -/
def dot3 (a b : Fin 8) : Bool :=
  xor (a.val.testBit 0 && b.val.testBit 0)
    (xor (a.val.testBit 1 && b.val.testBit 1)
         (a.val.testBit 2 && b.val.testBit 2))

/-- Dot product in `𝔽₂⁵` (low bit first). -/
def dot5 (a b : Fin 32) : Bool :=
  xor (a.val.testBit 0 && b.val.testBit 0)
    (xor (a.val.testBit 1 && b.val.testBit 1)
      (xor (a.val.testBit 2 && b.val.testBit 2)
        (xor (a.val.testBit 3 && b.val.testBit 3)
             (a.val.testBit 4 && b.val.testBit 4))))

/-- Sign `(-1)^b ∈ {1, -1} ⊆ ℤ`. -/
def signBool (b : Bool) : ℤ := if b then -1 else 1

/-- Value of the character `μ = (τ, s)` of `A` at `a = (h, y)`. -/
def charA (μ : Label) (a : Offset) : ℤ :=
  signBool (xor (dot3 μ.1 a.1) (dot5 μ.2 a.2))

lemma signBool_xor (b₁ b₂ : Bool) : signBool (xor b₁ b₂) = signBool b₁ * signBool b₂ := by
  cases b₁ <;> cases b₂ <;> rfl

lemma signBool_mul_self (b : Bool) : signBool b * signBool b = 1 := by
  cases b <;> rfl

lemma signBool_eq_one_or_neg_one (b : Bool) : signBool b = 1 ∨ signBool b = -1 := by
  cases b <;> simp [signBool]

lemma dot3_xor_left (a₁ a₂ b : Fin 8) : dot3 (xor8 a₁ a₂) b = xor (dot3 a₁ b) (dot3 a₂ b) := by
  simp only [dot3, xor8, Nat.testBit_xor]
  cases a₁.val.testBit 0 <;> cases a₂.val.testBit 0 <;> cases b.val.testBit 0 <;>
  cases a₁.val.testBit 1 <;> cases a₂.val.testBit 1 <;> cases b.val.testBit 1 <;>
  cases a₁.val.testBit 2 <;> cases a₂.val.testBit 2 <;> cases b.val.testBit 2 <;> rfl

lemma dot3_xor_right (a b₁ b₂ : Fin 8) : dot3 a (xor8 b₁ b₂) = xor (dot3 a b₁) (dot3 a b₂) := by
  simp only [dot3, xor8, Nat.testBit_xor]
  cases a.val.testBit 0 <;> cases b₁.val.testBit 0 <;> cases b₂.val.testBit 0 <;>
  cases a.val.testBit 1 <;> cases b₁.val.testBit 1 <;> cases b₂.val.testBit 1 <;>
  cases a.val.testBit 2 <;> cases b₁.val.testBit 2 <;> cases b₂.val.testBit 2 <;> rfl

private lemma xor_pair_distrib (x₁ x₂ y : Bool) :
    ((xor x₁ x₂) && y) = xor (x₁ && y) (x₂ && y) := by
  cases x₁ <;> cases x₂ <;> cases y <;> rfl

private lemma xor_swap4 (a b c d : Bool) :
    xor (xor a b) (xor c d) = xor (xor a c) (xor b d) := by
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

lemma dot5_xor_left (a₁ a₂ b : Fin 32) :
    dot5 (xor32 a₁ a₂) b = xor (dot5 a₁ b) (dot5 a₂ b) := by
  simp only [dot5, xor32, Nat.testBit_xor, xor_pair_distrib]
  simp only [xor_swap4]

lemma dot5_xor_right (a b₁ b₂ : Fin 32) :
    dot5 a (xor32 b₁ b₂) = xor (dot5 a b₁) (dot5 a b₂) := by
  have hcomm : ∀ x y : Fin 32, dot5 x y = dot5 y x := by
    intro x y
    simp only [dot5, Bool.and_comm]
  rw [hcomm, dot5_xor_left, hcomm b₁ a, hcomm b₂ a]

lemma dot3_zero_left (b : Fin 8) : dot3 0 b = false := rfl
lemma dot5_zero_left (b : Fin 32) : dot5 0 b = false := rfl

lemma charA_mul_self (μ : Label) (a : Offset) : charA μ a * charA μ a = 1 :=
  signBool_mul_self _

lemma charA_eq_one_or_neg_one (μ : Label) (a : Offset) : charA μ a = 1 ∨ charA μ a = -1 :=
  signBool_eq_one_or_neg_one _

lemma charA_zero_left (a : Offset) : charA (0, 0) a = 1 := by
  simp [charA, dot3_zero_left, dot5_zero_left, signBool]

lemma charA_xor_left (μ₁ μ₂ : Label) (a : Offset) :
    charA (xorLabel μ₁ μ₂) a = charA μ₁ a * charA μ₂ a := by
  simp only [charA, xorLabel, dot3_xor_left, dot5_xor_left, signBool_xor]
  ring

lemma charA_xor_right (μ : Label) (a₁ a₂ : Offset) :
    charA μ (xorLabel a₁ a₂) = charA μ a₁ * charA μ a₂ := by
  simp only [charA, xorLabel, dot3_xor_right, dot5_xor_right, signBool_xor]
  ring

/-- Standard representative `g([u, b])` in `(ZMod 8)³` of `[u, b] = u + 2b ∈ C₄³`. -/
def liftVec (u b : Fin 8) : Fin 3 → ZMod 8 :=
  fun k => (if u.val.testBit k.val then 1 else 0) + (if b.val.testBit k.val then 2 else 0)

/-- Offset vector `4h ∈ (ZMod 8)³` for `h ∈ 𝔽₂³`. -/
def offsetVec (h : Fin 8) : Fin 3 → ZMod 8 :=
  fun k => if h.val.testBit k.val then 4 else 0

/-- Vector in `(ZMod 2)⁵` for `y ∈ Fin 32`. -/
def yVec (y : Fin 32) : Fin 5 → ZMod 2 :=
  fun m => if y.val.testBit m.val then 1 else 0

lemma offsetVec_xor (h₁ h₂ : Fin 8) :
    offsetVec (xor8 h₁ h₂) = offsetVec h₁ + offsetVec h₂ := by
  funext k
  simp only [offsetVec, xor8, Pi.add_apply, Nat.testBit_xor]
  cases h₁.val.testBit k.val <;> cases h₂.val.testBit k.val <;> decide

lemma offsetVec_zero : offsetVec 0 = 0 := by
  funext k
  simp [offsetVec]

lemma yVec_zero : yVec 0 = 0 := by
  funext m
  simp [yVec]

lemma liftVec_zero : liftVec 0 0 = 0 := by
  funext k
  simp [liftVec]

private lemma fin8_from_bits_lt (b0 b1 b2 : Bool) :
    (if b0 then 1 else 0) + (if b1 then 2 else 0) + (if b2 then 4 else 0) < 8 := by
  cases b0 <;> cases b1 <;> cases b2 <;> decide

private lemma fin32_from_bits_lt (b0 b1 b2 b3 b4 : Bool) :
    (if b0 then 1 else 0) + (if b1 then 2 else 0) + (if b2 then 4 else 0) +
    (if b3 then 8 else 0) + (if b4 then 16 else 0) < 32 := by
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> decide

/-- Extract the `(u, b, h)` coordinates from `x : Fin 3 → ZMod 8`. -/
def uOfVec (x : Fin 3 → ZMod 8) : Fin 8 :=
  ⟨(if (x 0).val.testBit 0 then 1 else 0) +
   (if (x 1).val.testBit 0 then 2 else 0) +
   (if (x 2).val.testBit 0 then 4 else 0), fin8_from_bits_lt _ _ _⟩

def bOfVec (x : Fin 3 → ZMod 8) : Fin 8 :=
  ⟨(if (x 0).val.testBit 1 then 1 else 0) +
   (if (x 1).val.testBit 1 then 2 else 0) +
   (if (x 2).val.testBit 1 then 4 else 0), fin8_from_bits_lt _ _ _⟩

def hOfVec (x : Fin 3 → ZMod 8) : Fin 8 :=
  ⟨(if (x 0).val.testBit 2 then 1 else 0) +
   (if (x 1).val.testBit 2 then 2 else 0) +
   (if (x 2).val.testBit 2 then 4 else 0), fin8_from_bits_lt _ _ _⟩

def yOfVec (y : Fin 5 → ZMod 2) : Fin 32 :=
  ⟨(if decide (y 0 = 1) then 1 else 0) +
   (if decide (y 1 = 1) then 2 else 0) +
   (if decide (y 2 = 1) then 4 else 0) +
   (if decide (y 3 = 1) then 8 else 0) +
   (if decide (y 4 = 1) then 16 else 0), fin32_from_bits_lt _ _ _ _ _⟩

private lemma zmod8_bits_reconstruct (z : ZMod 8) :
    (if z.val.testBit 0 then (1 : ZMod 8) else 0) +
    (if z.val.testBit 1 then (2 : ZMod 8) else 0) +
    (if z.val.testBit 2 then (4 : ZMod 8) else 0) = z := by
  fin_cases z <;> rfl

private lemma fin8_reconstruct_bits (a : Fin 8) :
    (⟨(if a.val.testBit 0 then 1 else 0) +
      (if a.val.testBit 1 then 2 else 0) +
      (if a.val.testBit 2 then 4 else 0), fin8_from_bits_lt _ _ _⟩ : Fin 8) = a := by
  fin_cases a <;> decide

private lemma fin32_reconstruct_bits (a : Fin 32) :
    (⟨(if a.val.testBit 0 then 1 else 0) +
      (if a.val.testBit 1 then 2 else 0) +
      (if a.val.testBit 2 then 4 else 0) +
      (if a.val.testBit 3 then 8 else 0) +
      (if a.val.testBit 4 then 16 else 0), fin32_from_bits_lt _ _ _ _ _⟩ : Fin 32) = a := by
  fin_cases a <;> decide

private lemma zmod8_bit_of_parts (bu bb bh : Bool) :
    let z : ZMod 8 := (if bu then 1 else 0) + (if bb then 2 else 0) + (if bh then 4 else 0)
    z.val.testBit 0 = bu ∧ z.val.testBit 1 = bb ∧ z.val.testBit 2 = bh := by
  cases bu <;> cases bb <;> cases bh <;> decide

private lemma fin8_bits_testBit (b0 b1 b2 : Bool) :
    let a : Fin 8 := ⟨(if b0 then 1 else 0) + (if b1 then 2 else 0) + (if b2 then 4 else 0),
                      fin8_from_bits_lt _ _ _⟩
    a.val.testBit 0 = b0 ∧ a.val.testBit 1 = b1 ∧ a.val.testBit 2 = b2 := by
  cases b0 <;> cases b1 <;> cases b2 <;> decide

private lemma fin32_bits_testBit (b0 b1 b2 b3 b4 : Bool) :
    let a : Fin 32 := ⟨(if b0 then 1 else 0) + (if b1 then 2 else 0) + (if b2 then 4 else 0) +
                       (if b3 then 8 else 0) + (if b4 then 16 else 0),
                       fin32_from_bits_lt _ _ _ _ _⟩
    a.val.testBit 0 = b0 ∧ a.val.testBit 1 = b1 ∧ a.val.testBit 2 = b2 ∧
    a.val.testBit 3 = b3 ∧ a.val.testBit 4 = b4 := by
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> decide

private lemma zmod2_reconstruct (z : ZMod 2) :
    (if decide (z = 1) then (1 : ZMod 2) else 0) = z := by
  fin_cases z <;> rfl

/-- Equivalence `Cell × Offset ≃ GAdd` decomposing `GAdd` into 576 cosets of `A` of size 256. -/
def cellOffsetEquiv : Cell × Offset ≃ GAdd where
  toFun p := ((p.1.1.val : ZMod 9), liftVec p.1.2.1 p.1.2.2 + offsetVec p.2.1, yVec p.2.2)
  invFun g := ((⟨g.1.val, ZMod.val_lt g.1⟩, uOfVec g.2.1, bOfVec g.2.1),
               (hOfVec g.2.1, yOfVec g.2.2))
  left_inv := by
    rintro ⟨⟨r, u, b⟩, ⟨h, y⟩⟩
    have hr : (⟨((r.val : ZMod 9)).val, ZMod.val_lt _⟩ : Fin 9) = r := by
      ext; simp [ZMod.val_natCast, Nat.mod_eq_of_lt r.isLt]
    have hx : ∀ k : Fin 3,
        ((liftVec u b + offsetVec h) k).val.testBit 0 = u.val.testBit k.val ∧
        ((liftVec u b + offsetVec h) k).val.testBit 1 = b.val.testBit k.val ∧
        ((liftVec u b + offsetVec h) k).val.testBit 2 = h.val.testBit k.val := by
      intro k
      simpa [liftVec, offsetVec, Pi.add_apply] using
        zmod8_bit_of_parts (u.val.testBit k.val) (b.val.testBit k.val) (h.val.testBit k.val)
    have hu : uOfVec (liftVec u b + offsetVec h) = u := by
      simp only [uOfVec, (hx 0).1, (hx 1).1, (hx 2).1]
      exact fin8_reconstruct_bits u
    have hb : bOfVec (liftVec u b + offsetVec h) = b := by
      simp only [bOfVec, (hx 0).2.1, (hx 1).2.1, (hx 2).2.1]
      exact fin8_reconstruct_bits b
    have hh : hOfVec (liftVec u b + offsetVec h) = h := by
      simp only [hOfVec, (hx 0).2.2, (hx 1).2.2, (hx 2).2.2]
      exact fin8_reconstruct_bits h
    have hy : yOfVec (yVec y) = y := by
      have hbit : ∀ m : Fin 5, decide (yVec y m = 1) = y.val.testBit m.val := by
        intro m
        by_cases hm : y.val.testBit m.val = true
        · simp [yVec, hm]
        · simp [yVec, hm]
      simp only [yOfVec, hbit]
      exact fin32_reconstruct_bits y
    simp only [hr, hu, hb, hh, hy]
  right_inv := by
    rintro ⟨r, x, y⟩
    refine Prod.ext (ZMod.natCast_zmod_val r) (Prod.ext ?_ ?_)
    · funext k
      have hu := fin8_bits_testBit ((x 0).val.testBit 0) ((x 1).val.testBit 0) ((x 2).val.testBit 0)
      have hb := fin8_bits_testBit ((x 0).val.testBit 1) ((x 1).val.testBit 1) ((x 2).val.testBit 1)
      have hh := fin8_bits_testBit ((x 0).val.testBit 2) ((x 1).val.testBit 2) ((x 2).val.testBit 2)
      fin_cases k
      · simp only [liftVec, offsetVec, Pi.add_apply, uOfVec, bOfVec, hOfVec, hu.1, hb.1, hh.1]
        exact zmod8_bits_reconstruct (x 0)
      · simp only [liftVec, offsetVec, Pi.add_apply, uOfVec, bOfVec, hOfVec, hu.2.1, hb.2.1, hh.2.1]
        exact zmod8_bits_reconstruct (x 1)
      · simp only [liftVec, offsetVec, Pi.add_apply, uOfVec, bOfVec, hOfVec, hu.2.2, hb.2.2, hh.2.2]
        exact zmod8_bits_reconstruct (x 2)
    · funext m
      have hy := fin32_bits_testBit (decide (y 0 = 1)) (decide (y 1 = 1)) (decide (y 2 = 1))
        (decide (y 3 = 1)) (decide (y 4 = 1))
      fin_cases m
      · simp only [yVec, yOfVec, hy.1]; exact zmod2_reconstruct (y 0)
      · simp only [yVec, yOfVec, hy.2.1]; exact zmod2_reconstruct (y 1)
      · simp only [yVec, yOfVec, hy.2.2.1]; exact zmod2_reconstruct (y 2)
      · change (if (yOfVec y).val.testBit 3 then (1 : ZMod 2) else 0) = y 3
        simp only [yOfVec, hy.2.2.2.1]; exact zmod2_reconstruct (y 3)
      · change (if (yOfVec y).val.testBit 4 then (1 : ZMod 2) else 0) = y 4
        simp only [yOfVec, hy.2.2.2.2]; exact zmod2_reconstruct (y 4)

/-! ### Bit-level identities for `Q`-packet translations -/

/-- For a single coordinate bit quadruple `(u, b, w, y)`, the high bit (bit 2) of
`3 * (w + 2y) - 2 * (u + 2b)` modulo 8. -/
def otherHighBit (bu bb bw by_ : Bool) : Bool :=
  let g : Nat := (if bu then 1 else 0) + (if bb then 2 else 0)
  let e : Nat := (if bw then 1 else 0) + (if by_ then 2 else 0)
  (((3 * e + 6 * g) % 8) / 4) == 1

/-- High-bit vector `h ∈ Fin 8` of `3 • liftVec w y - 2 • liftVec u b` in `(ZMod 8)³`. -/
def highOther (u b w y : Fin 8) : Fin 8 :=
  ⟨(if otherHighBit (u.val.testBit 0) (b.val.testBit 0) (w.val.testBit 0) (y.val.testBit 0)
      then 1 else 0) +
   (if otherHighBit (u.val.testBit 1) (b.val.testBit 1) (w.val.testBit 1) (y.val.testBit 1)
      then 2 else 0) +
   (if otherHighBit (u.val.testBit 2) (b.val.testBit 2) (w.val.testBit 2) (y.val.testBit 2)
      then 4 else 0), fin8_from_bits_lt _ _ _⟩

private lemma other_coord_eq (bu bb bw by_ : Bool) :
    let g : ZMod 8 := (if bu then 1 else 0) + (if bb then 2 else 0)
    let e : ZMod 8 := (if bw then 1 else 0) + (if by_ then 2 else 0)
    let b' : Bool := xor by_ (xor bu bw)
    ((if bw then (1 : ZMod 8) else 0) + (if b' then 2 else 0)) +
      (if otherHighBit bu bb bw by_ then 4 else 0) = 3 * e - 2 * g := by
  cases bu <;> cases bb <;> cases bw <;> cases by_ <;> decide

/-- Exact decomposition of the second `Q`-endpoint `g(x) + 3z = 3 g([w,y]) - 2 g([u,b])`. -/
lemma liftVec_other_eq (u b w y : Fin 8) :
    liftVec w (xor8 y (xor8 u w)) + offsetVec (highOther u b w y) =
      (3 : ℕ) • liftVec w y - (2 : ℕ) • liftVec u b := by
  funext k
  have hh := fin8_bits_testBit
    (otherHighBit (u.val.testBit 0) (b.val.testBit 0) (w.val.testBit 0) (y.val.testBit 0))
    (otherHighBit (u.val.testBit 1) (b.val.testBit 1) (w.val.testBit 1) (y.val.testBit 1))
    (otherHighBit (u.val.testBit 2) (b.val.testBit 2) (w.val.testBit 2) (y.val.testBit 2))
  fin_cases k
  · simp only [liftVec, offsetVec, highOther, Pi.add_apply, Pi.sub_apply,
      hh.1, xor8, Nat.testBit_xor, nsmul_eq_mul, Nat.cast_ofNat]
    exact other_coord_eq (u.val.testBit 0) (b.val.testBit 0) (w.val.testBit 0) (y.val.testBit 0)
  · simp only [liftVec, offsetVec, highOther, Pi.add_apply, Pi.sub_apply,
      hh.2.1, xor8, Nat.testBit_xor, nsmul_eq_mul, Nat.cast_ofNat]
    exact other_coord_eq (u.val.testBit 1) (b.val.testBit 1) (w.val.testBit 1) (y.val.testBit 1)
  · simp only [liftVec, offsetVec, highOther, Pi.add_apply, Pi.sub_apply,
      hh.2.2, xor8, Nat.testBit_xor, nsmul_eq_mul, Nat.cast_ofNat]
    exact other_coord_eq (u.val.testBit 2) (b.val.testBit 2) (w.val.testBit 2) (y.val.testBit 2)

private lemma four_mul_sub_coord (bu bb bw by_ : Bool) :
    let g : ZMod 8 := (if bu then 1 else 0) + (if bb then 2 else 0)
    let e : ZMod 8 := (if bw then 1 else 0) + (if by_ then 2 else 0)
    (4 : ZMod 8) * (e - g) = if xor bu bw then 4 else 0 := by
  cases bu <;> cases bb <;> cases bw <;> cases by_ <;> decide

/-- `4z = 4(g([w,y]) - g([u,b])) = offsetVec (u ⊕ w)` in `(ZMod 8)³`. -/
lemma four_nsmul_sub_liftVec (u b w y : Fin 8) :
    (4 : ℕ) • (liftVec w y - liftVec u b) = offsetVec (xor8 u w) := by
  funext k
  simpa [liftVec, offsetVec, xor8, Nat.testBit_xor, nsmul_eq_mul] using
    four_mul_sub_coord (u.val.testBit k.val) (b.val.testBit k.val)
      (w.val.testBit k.val) (y.val.testBit k.val)

end Lander
