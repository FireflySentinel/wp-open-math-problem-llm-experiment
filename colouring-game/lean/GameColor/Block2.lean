module

public import GameColor.Graph

@[expose] public section

/-!
# Second-kind block: local coordinates

A second-kind block `(D, e)` (one copy) seen on its own. `L0`, `R0` are the special points;
`ord z i r` is the ordinary point of position `i` in zone `z`, left (`r = false`) or right
(`r = true`); `aux zp j r` is the endpoint `x` (`r = false`) or `y` (`r = true`) of the
auxiliary edge number `j` of the zone pair `zp`.

`lam S3 Λo` gives the colours available from outside the block: `S3` for the special points and
the auxiliary endpoints (they are joined to the pairs of `D`), `Λo` for the ordinary points
(joined to the pair `e`).
-/

namespace GameColor

inductive W2 (h : ℕ) : Type
  | L0 : W2 h
  | R0 : W2 h
  | ord (z : Fin 10) (i : Fin h) (r : Bool) : W2 h
  | aux (zp : ZonePair) (j : Fin 5) (r : Bool) : W2 h
  deriving DecidableEq

namespace W2

variable {h : ℕ}

/-- Zone `z` is one of the two zones of `zp`. -/
def inZ (zp : ZonePair) (z : Fin 10) : Prop := z = zp.1.1 ∨ z = zp.1.2

/-- Adjacency inside a second-kind block. -/
def Adj : W2 h → W2 h → Prop
  | L0, L0 => False
  | L0, R0 => True
  | L0, ord _ _ r => r = true
  | L0, aux _ _ _ => False
  | R0, L0 => True
  | R0, R0 => False
  | R0, ord _ _ r => r = false
  | R0, aux _ _ _ => False
  | ord _ _ r, L0 => r = true
  | ord _ _ r, R0 => r = false
  | ord z i r, ord z' i' r' => r ≠ r' ∧ (z ≠ z' ∨ i ≠ i')
  | ord z _ r, aux zp _ r' => r = r' ∧ inZ zp z
  | aux _ _ _, L0 => False
  | aux _ _ _, R0 => False
  | aux zp _ r, ord z _ r' => r = r' ∧ inZ zp z
  | aux zp j r, aux zp' j' r' => r ≠ r' ∧ zp = zp' ∧ j = j'

/-- Colours available from outside: `S3` for special points and auxiliary endpoints, `Λo` for
ordinary points. -/
def lam {C : Type*} (S3 Λo : Finset C) : W2 h → Finset C
  | L0 => S3
  | R0 => S3
  | ord _ _ _ => Λo
  | aux _ _ _ => S3

theorem Adj.symm {v w : W2 h} (hvw : Adj v w) : Adj w v := by
  cases v <;> cases w <;> simp only [Adj] at hvw ⊢ <;>
    first
    | exact hvw
    | exact ⟨Ne.symm hvw.1, hvw.2.imp Ne.symm Ne.symm⟩
    | exact ⟨hvw.1.symm, hvw.2⟩
    | exact ⟨Ne.symm hvw.1, hvw.2.1.symm, hvw.2.2.symm⟩

theorem Adj.irrefl (v : W2 h) : ¬ Adj v v := by
  cases v <;> simp [Adj]

@[simp] theorem adj_ord_ord {z z' : Fin 10} {i i' : Fin h} {r r' : Bool} :
    Adj (ord z i r) (ord z' i' r') ↔ r ≠ r' ∧ (z ≠ z' ∨ i ≠ i') := Iff.rfl

end W2

end GameColor
