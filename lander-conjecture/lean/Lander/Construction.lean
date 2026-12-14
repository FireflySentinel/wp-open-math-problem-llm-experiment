import Lander.Group

/-!
# The 256-Packet Construction (Sections 2–4)

This module formalizes the exact construction from Sections 2–4 of the paper:
- `Packet` (`L`, `N`, `Q`), `Atom`, and `CellData` (`one`, `four`);
- the `𝔽₈` field arithmetic (`mulF8`, `invF8` with `a³ = a + 1`);
- the row 0–1 pairings and plane coloring (`firstRowEdges`, `colorLean`);
- the closed-form assignment `pktFormula : Label → Packet` covering all 256 labels
  (8 `N`-packets, 50 `L`-packets, 198 `Q`-packets).
-/

namespace Lander

/-- The three packet types of Section 2. -/
inductive Packet : Type where
  | L (i j : Fin 3) (u b : Fin 8)
  | N (i : Fin 2) (neg : Bool) (b2 : Fin 8)
  | Q (r : Fin 9) (u b w y : Fin 8)
  deriving DecidableEq

/-- Number of canonical pulse atoms in a packet (3 for `L` and `Q`, 6 for `N`). -/
def packetArity : Packet → ℕ
  | .L _ _ _ _ => 3
  | .N _ _ _ => 6
  | .Q _ _ _ _ _ => 3

lemma packetArity_le (p : Packet) : packetArity p ≤ 6 := by
  cases p <;> simp [packetArity]

/-- Side condition of Section 2: for `Q`-packets, `τ · (u ⊕ w) = 1`. -/
def packetValid (μ : Label) : Packet → Bool
  | .L _ _ _ _ => true
  | .N _ _ _ => true
  | .Q _ u _ w _ => dot3 μ.1 (xor8 u w)

/-- An atomic pulse entry `(cell, label, coeff)` representing `coeff * canonicalPulse cell label`. -/
structure Atom : Type where
  cell : Cell
  label : Label
  coeff : ℤ
  deriving DecidableEq

/-- The `k`-th atomic entry produced by packet `p` with label `μ`. -/
def packetAtom (μ : Label) (p : Packet) (k : Fin (packetArity p)) : Atom :=
  match p, k with
  | .L i j u b, ⟨k, hk⟩ =>
    let r : Fin 9 := ⟨i.val + 3 * k, by have := i.isLt; simp [packetArity] at hk; omega⟩
    ⟨(r, u, b), μ, if k = j.val then 1 else -2⟩
  | .N i neg b2, ⟨k, hk⟩ =>
    if hlt : k < 3 then
      let r : Fin 9 := ⟨i.val + 3 * k, by have := i.isLt; omega⟩
      ⟨(r, 0, 0), μ, if neg then -1 else 1⟩
    else
      let l := k - 3
      let r : Fin 9 := ⟨2 + 3 * l, by simp [packetArity] at hk; omega⟩
      ⟨(r, 0, b2), μ, if l = 0 then -2 else 1⟩
  | .Q r u b w y, ⟨k, _⟩ =>
    match k with
    | 0 => ⟨(r, u, b), μ, -1⟩
    | 1 => ⟨(r, w, y), μ, 2⟩
    | _ => ⟨(r, w, xor8 y (xor8 u w)), μ, 2 * signBool (dot3 μ.1 (highOther u b w y))⟩

/-- Contents of a single coset cell `(r, u, b)`: either one `±2` entry or four `±1` entries. -/
inductive CellData : Type where
  | one (μ : Label) (neg : Bool)
  | four (μ₀ : Label) (s₀ : Bool) (μ₁ : Label) (s₁ : Bool)
         (μ₂ : Label) (s₂ : Bool) (μ₃ : Label) (s₃ : Bool)
  deriving DecidableEq

/-- Number of atoms landing in a cell (1 or 4). -/
def cellArity : CellData → ℕ
  | .one _ _ => 1
  | .four _ _ _ _ _ _ _ _ => 4

lemma cellArity_le (d : CellData) : cellArity d ≤ 4 := by
  cases d <;> simp [cellArity]

/-- Section 2 pointwise `±2` condition on a cell: for four `±1` entries, the labels XOR to `0`
and the product of signs is `-1` (odd number of negative signs). -/
def cellValid : CellData → Bool
  | .one _ _ => true
  | .four μ₀ s₀ μ₁ s₁ μ₂ s₂ μ₃ s₃ =>
    (xorLabel (xorLabel μ₀ μ₁) (xorLabel μ₂ μ₃) == (0, 0)) &&
    (xor (xor s₀ s₁) (xor s₂ s₃))

/-- The `k`-th atomic entry stored in cell `c` with data `d`. -/
def cellAtom (c : Cell) (d : CellData) (k : Fin (cellArity d)) : Atom :=
  match d, k with
  | .one μ neg, _ => ⟨c, μ, if neg then -2 else 2⟩
  | .four μ₀ s₀ μ₁ s₁ μ₂ s₂ μ₃ s₃, ⟨k, _⟩ =>
    match k with
    | 0 => ⟨c, μ₀, if s₀ then -1 else 1⟩
    | 1 => ⟨c, μ₁, if s₁ then -1 else 1⟩
    | 2 => ⟨c, μ₂, if s₂ then -1 else 1⟩
    | _ => ⟨c, μ₃, if s₃ then -1 else 1⟩

/-! ### `𝔽₈` arithmetic and Section 3–4 closed-form construction -/

private def mulStep (x y out : Nat) : Nat × Nat × Nat :=
  let out' := if y % 2 == 1 then out ^^^ x else out
  let y' := y / 2
  let x1 := x * 2
  let x' := if x1 >= 8 then x1 ^^^ 11 else x1
  (x', y', out')

/-- Multiplication in `𝔽₈ = 𝔽₂[a]/(a³ + a + 1)` with basis `1, a, a²` (low bit first). -/
def mulF8 (x y : Fin 8) : Fin 8 :=
  let (x1, y1, o1) := mulStep x.val y.val 0
  let (x2, y2, o2) := mulStep x1 y1 o1
  let (_, _, o3) := mulStep x2 y2 o2
  ⟨o3 % 8, Nat.mod_lt _ (by decide)⟩

/-- Multiplicative inverse in `𝔽₈*` (`x⁻¹ = x⁶`). -/
def invF8 (x : Fin 8) : Fin 8 :=
  let x2 := mulF8 x x
  let x4 := mulF8 x2 x2
  mulF8 x2 x4

private def allFin8 : List (Fin 8) := [0, 1, 2, 3, 4, 5, 6, 7]
private def nonzeroFin8 : List (Fin 8) := [1, 2, 3, 4, 5, 6, 7]

private def firstMatch (l : List (Fin 8)) (p : Fin 8 → Bool) : Fin 8 :=
  match l.find? p with
  | some x => x
  | none => 0

/-- Minimal nonzero vector `d₀` outside `{v₀, v₁, v₂}`. -/
def minOutside (v₀ v₁ v₂ : Fin 8) : Fin 8 :=
  firstMatch nonzeroFin8 (fun x => x != v₀ && x != v₁ && x != v₂)

/-- Section 3 label coloring for three directions `(v₀, v₁, v₂)` on affine plane `τ · d₀ = side`.
Returns `(τ₀, τ₁, τ₂, τ_L)` for the three `Q`-packets and the `L`-packet. -/
def colorLean (v₀ v₁ v₂ : Fin 8) (side : Bool) : Fin 8 × Fin 8 × Fin 8 × Fin 8 :=
  let d := minOutside v₀ v₁ v₂
  let plane := allFin8.filter (fun z => dot3 z d == side)
  let first := plane.filter (fun z => dot3 z v₀)
  let second := plane.filter (fun z => dot3 z v₁)
  let third := plane.filter (fun z => dot3 z v₂)
  let a0 := firstMatch first (fun _ => true)
  let b0 := firstMatch second (fun z => z != a0)
  let rem3 := third.filter (fun z => z != a0 && z != b0)
  let (a, b, c) :=
    match rem3 with
    | c0 :: _ => (a0, b0, c0)
    | [] =>
      if first != third then
        (firstMatch first (fun z => !third.contains z), b0, a0)
      else
        (a0, firstMatch second (fun z => !third.contains z), b0)
  let l := firstMatch plane (fun z => z != a && z != b && z != c)
  (a, b, c, l)

/-- Section 3 center `[u, b]` and three endpoint records `(w, y, v)` for slot `j` and `c ∈ 𝔽₈*`. -/
def firstRowEdges (j : Fin 3) (c : Fin 8) :
    (Fin 8 × Fin 8) × (Fin 8 × Fin 8 × Fin 8) × (Fin 8 × Fin 8 × Fin 8) × (Fin 8 × Fin 8 × Fin 8) :=
  if j.val == 0 then
    let w0 := mulF8 c 1
    let w1 := mulF8 c 2
    let w2 := mulF8 c 4
    ((0, c),
     (w0, mulF8 w0 2, w0),
     (w1, mulF8 w1 4, w1),
     (w2, mulF8 w2 6, w2))
  else
    let w0 := mulF8 c (invF8 7) -- 1 ⊕ (2 ⊕ 4) = 1 ⊕ 6 = 7
    let w1 := mulF8 c (invF8 4) -- 1 ⊕ (3 ⊕ 6) = 1 ⊕ 5 = 4
    let w2 := mulF8 c (invF8 3) -- 1 ⊕ (5 ⊕ 7) = 1 ⊕ 2 = 3
    let cell := (c, if j.val == 1 then 0 else c)
    (cell,
     (w0, mulF8 w0 2, mulF8 w0 6),
     (w1, mulF8 w1 3, mulF8 w1 5),
     (w2, mulF8 w2 5, mulF8 w2 2))

/-- The `idx`-th element `y ∈ Fin 8` satisfying `y < y ⊕ v` (in increasing order). -/
def kthStart (v : Fin 8) (idx : Nat) : Fin 8 :=
  let starts := allFin8.filter (fun y => y.val < (xor8 y v).val)
  starts.getD idx 0

/-- Closed-form Section 3–4 assignment of a `Packet` to each of the 256 labels `μ = (τ, s)`. -/
def pktFormula (μ : Label) : Packet :=
  let τ := μ.1
  let s := μ.2
  if hs11 : 11 ≤ s.val then
    let j : Fin 3 := ⟨(s.val - 11) / 7, by omega⟩
    let c : Fin 8 := ⟨(s.val - 11) % 7 + 1, by omega⟩
    let (cell, e0, e1, e2) := firstRowEdges j c
    let d0 := minOutside e0.2.2 e1.2.2 e2.2.2
    let side := dot3 τ d0
    let i : Fin 3 := if side then 1 else 0
    let r : Fin 9 := ⟨i.val + 3 * j.val, by have := i.isLt; have := j.isLt; omega⟩
    let (a, bm, cm, lm) := colorLean e0.2.2 e1.2.2 e2.2.2 side
    if τ == lm then .L i j cell.1 cell.2
    else if τ == a then .Q r cell.1 cell.2 e0.1 e0.2.1
    else if τ == bm then .Q r cell.1 cell.2 e1.1 e1.2.1
    else .Q r cell.1 cell.2 e2.1 e2.2.1
  else if hs8 : 8 ≤ s.val then
    let h := s.val - 8
    let p := τ.val / 4
    let k := τ.val % 4
    let b : Fin 8 := ⟨2 + 2 * h + p, by omega⟩
    if k == 0 then .L 2 0 4 b
    else if p == 1 && h < 2 then
      let v : Fin 8 := match k with | 1 => 6 | 2 => 5 | _ => 7
      let rank := if b.val == 3 then 2 else 3
      .Q 2 4 b (xor8 4 v) (kthStart v rank)
    else
      let v : Fin 8 := match k with | 1 => 1 | 2 => 3 | _ => 2
      let rank := match b.val with | 2 => 0 | 4 => 1 | 6 => 2 | _ => 3
      .Q 2 4 b (xor8 4 v) (kthStart v rank)
  else
    -- s < 8
    if τ.val == 0 then
      .N ⟨s.val / 4, by omega⟩ (s.val % 4 == 3) ⟨s.val, by omega⟩
    else if τ.val == 4 then
      let b : Fin 8 := ⟨s.val / 4, by omega⟩
      let k := s.val % 4
      if k == 0 then .L 2 0 4 b
      else
        let v : Fin 8 := match k with | 1 => 5 | 2 => 6 | _ => 7
        .Q 2 4 b (xor8 4 v) (kthStart v b.val)
    else if τ.val % 4 == 1 then
      let eps := τ.val / 4
      let j := 1 + eps
      let r : Fin 9 := ⟨2 + 3 * j, by omega⟩
      let t := (s.val / 2) % 2
      let v : Fin 8 := ⟨1 + 2 * t, by omega⟩
      let rank := (s.val / 4) * 2 + (s.val % 2)
      .Q r 0 ⟨s.val, by omega⟩ v (kthStart v rank)
    else if τ.val % 4 == 2 then
      let b := τ.val / 4
      let eps := s.val % 2
      let j := 1 + eps
      let r : Fin 9 := ⟨2 + 3 * j, by omega⟩
      let rbit := (b + eps) % 2
      let cellS : Fin 8 := ⟨(s.val / 2) * 2 + rbit, by omega⟩
      let v : Fin 8 := if b == 0 then 6 else 5
      let rank := s.val / 2
      .Q r 0 cellS v (kthStart v rank)
    else
      let rbit := τ.val / 4
      let eps := s.val % 2
      let j := 1 + eps
      let r : Fin 9 := ⟨2 + 3 * j, by omega⟩
      let cellS : Fin 8 := ⟨(s.val / 2) * 2 + rbit, by omega⟩
      let v : Fin 8 := if rbit == 0 then 2 else 7
      let rank := s.val / 2
      .Q r 0 cellS v (kthStart v rank)

end Lander
