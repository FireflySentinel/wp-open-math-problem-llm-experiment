module

public import Mathlib
public import GrahamPebbling.FC

@[expose] public section

/-!
# The graph H of the counterexample (Section 1 of COUNTEREXAMPLE.md)

Levels: x (level 0); one v for v in P, R, Z (level 1); low l j for a low line label
l in {u_p, u_z, k_qp} at level j + 2 (levels 2 .. L-1); high g j for a gate g at level
L + j (levels L .. D-1); s (level D).
-/

namespace PebblingLean

/-- The numerical parameters of the construction. They are kept as fields with equations so that
nothing ever tries to evaluate 2 ^ D. -/
structure Params where
  m : ℕ
  t : ℕ
  y : ℕ
  n : ℕ
  L : ℕ
  D : ℕ
  hm : m = 20
  ht : t = 10
  hy : y = 10 ^ 20
  hn : n = 10 ^ 9 * y
  hL : L = 100 * n
  hD : D = 10 * L

namespace Params
variable (P : Params)
/-- |Z| = n - 2m -/
def z : ℕ := P.n - 2 * P.m
/-- b = y - m -/
def b : ℕ := P.y - P.m
/-- r = n + b -/
def r : ℕ := P.n + P.b
/-- c = 0.36 y (exact, since y = 10^20). -/
def c : ℕ := 36 * P.y / 100
/-- c' = b - 1 - c -/
def c' : ℕ := P.b - 1 - P.c
/-- Q = 2 ^ D -/
def Q : ℕ := 2 ^ P.D

lemma n_pos : 0 < P.n := by rw [P.hn, P.hy]; positivity
lemma y_pos : 0 < P.y := by rw [P.hy]; positivity
lemma three_le_L : 3 ≤ P.L := by rw [P.hL, P.hn, P.hy]; norm_num
lemma L_lt_D : P.L < P.D := by rw [P.hD]; have := P.three_le_L; omega
lemma c_eq : P.c = 36 * 10 ^ 18 := by rw [c, P.hy]; norm_num
end Params

/-- The concrete parameters m = 20, t = 10, y = 10^20, n = 10^9 y, L = 100 n, D = 10 L.
(Chosen through Classical.choice so that the kernel never unfolds the fields and evaluates 2 ^ D;
all fields are fixed by the equations in Params.) -/
noncomputable def P0 : Params :=
  Classical.choice ⟨⟨20, 10, 10 ^ 20, 10 ^ 9 * 10 ^ 20, 100 * (10 ^ 9 * 10 ^ 20),
    10 * (100 * (10 ^ 9 * 10 ^ 20)), rfl, rfl, rfl, rfl, rfl, rfl⟩⟩

variable (P : Params)

/-- Level-1 vertices: P (p i), R (q i), Z (z i). -/
inductive Base (P : Params) : Type
  | p (i : Fin P.n)
  | q (i : Fin P.y)
  | z (i : Fin P.z)
  deriving DecidableEq, Fintype

/-- Labels of the low vertical lines (levels 2 .. L-1): u_p, u_z, k_qp. -/
inductive Line (P : Params) : Type
  | up (i : Fin P.n)
  | uz (i : Fin P.z)
  | k (q : Fin P.y) (p : Fin P.n)
  deriving DecidableEq, Fintype

/-- The distinguished element p_* of P. -/
def pstar : Fin P.n := ⟨0, P.n_pos⟩

/-- The conditions on a gate (A, I, B): p_* ∈ A, (1), and type 1 or type 2. -/
def GateCond (g : Finset (Fin P.n) × Finset (Fin P.y) × Finset (Fin P.z)) : Prop :=
  pstar P ∈ g.1 ∧ g.1.card + 3 * g.2.1.card + 2 * g.2.2.card ≤ P.r - 1 ∧
  ((g.2.1.card ≤ P.c ∧ g.1.card + g.2.1.card + P.t ≤ P.n) ∨
   (2 * g.1.card ≤ P.n - P.m - 1 ∧ (g.2.1.card ≤ P.c' ∨ g.1.card + g.2.1.card ≤ P.b + P.t)))

instance : DecidablePred (GateCond P) := fun g => by unfold GateCond; infer_instance

/-- Gates. -/
def Gate : Type := {g : Finset (Fin P.n) × Finset (Fin P.y) × Finset (Fin P.z) // GateCond P g}

instance : DecidableEq (Gate P) := by unfold Gate; infer_instance
instance : Fintype (Gate P) := by unfold Gate; infer_instance

namespace Gate
variable {P}
def A (g : Gate P) : Finset (Fin P.n) := g.1.1
def I (g : Gate P) : Finset (Fin P.y) := g.1.2.1
def B (g : Gate P) : Finset (Fin P.z) := g.1.2.2
lemma pstar_mem (g : Gate P) : pstar P ∈ g.A := g.2.1
lemma card_le (g : Gate P) : g.A.card + 3 * g.I.card + 2 * g.B.card ≤ P.r - 1 := g.2.2.1
lemma cls (g : Gate P) :
    (g.I.card ≤ P.c ∧ g.A.card + g.I.card + P.t ≤ P.n) ∨
    (2 * g.A.card ≤ P.n - P.m - 1 ∧ (g.I.card ≤ P.c' ∨ g.A.card + g.I.card ≤ P.b + P.t)) :=
  g.2.2.2
/-- Build a gate from data and proofs. -/
def mk' (A : Finset (Fin P.n)) (I : Finset (Fin P.y)) (B : Finset (Fin P.z))
    (h : GateCond P (A, I, B)) : Gate P := ⟨(A, I, B), h⟩
@[simp] lemma mk'_A (A I B h) : (mk' (P := P) A I B h).A = A := rfl
@[simp] lemma mk'_I (A I B h) : (mk' (P := P) A I B h).I = I := rfl
@[simp] lemma mk'_B (A I B h) : (mk' (P := P) A I B h).B = B := rfl
end Gate

variable {P}

/-- v ∈ P ∪ Z (the level-1 clique). -/
def Base.inPZ : Base P → Prop
  | .p _ => True
  | .q _ => False
  | .z _ => True

/-- The level-1 neighbours of a low line (its level-2 vertex is adjacent to them). -/
def Line.base : Line P → Base P → Prop
  | .up i, v => v = .p i
  | .uz i, v => v = .z i
  | .k q p, v => v = .q q ∨ v = .p p

/-- The line passes through the gate (its level-(L-1) vertex is adjacent to the gate's level-L
vertex): u_v for v ∈ A ∪ B, k_qp for q ∈ I, p ∈ A. -/
def Line.through : Line P → Gate P → Prop
  | .up i, g => i ∈ g.A
  | .uz i, g => i ∈ g.B
  | .k q p, g => q ∈ g.I ∧ p ∈ g.A

variable (P)

/-- Vertices of H. low l j is at level j + 2, high g j at level L + j. -/
inductive Vtx (P : Params) : Type
  | x
  | one (v : Base P)
  | low (l : Line P) (j : Fin (P.L - 2))
  | high (g : Gate P) (j : Fin (P.D - P.L))
  | s
  deriving DecidableEq, Fintype

variable {P}

/-- The level. -/
def Vtx.lev : Vtx P → ℕ
  | .x => 0
  | .one _ => 1
  | .low _ j => j.val + 2
  | .high _ j => P.L + j.val
  | .s => P.D

/-- One orientation of every edge of H (symmetrised by SimpleGraph.fromRel). -/
def Edge : Vtx P → Vtx P → Prop
  | .x, .one _ => True
  | .one a, .one b => a.inPZ ∧ b.inPZ
  | .one a, .low l j => j.val = 0 ∧ l.base a
  | .low l j, .low l' j' => (l = l' ∧ j'.val = j.val + 1) ∨ j = j'
  | .low l j, .high g j' => j.val + 3 = P.L ∧ j'.val = 0 ∧ l.through g
  | .high g j, .high g' j' => (g = g' ∧ j'.val = j.val + 1) ∨ j = j'
  | .high _ j, .s => j.val + 1 = P.D - P.L
  | _, _ => False

variable (P)

/-- The graph H. -/
def H : SimpleGraph (Vtx P) := SimpleGraph.fromRel (Edge (P := P))

/-- K₂. -/
abbrev K2 : SimpleGraph (Fin 2) := ⊤

variable {P}

lemma H_adj {u v : Vtx P} : (H P).Adj u v ↔ u ≠ v ∧ (Edge u v ∨ Edge v u) :=
  SimpleGraph.fromRel_adj _ _ _

/-! ### Adjacency lemmas -/

lemma adj_x_one (v : Base P) : (H P).Adj .x (.one v) := H_adj.2 ⟨by simp, Or.inl trivial⟩

lemma adj_one_one {a b : Base P} (ha : a.inPZ) (hb : b.inPZ) (hab : a ≠ b) :
    (H P).Adj (.one a) (.one b) :=
  H_adj.2 ⟨by simpa using hab, Or.inl ⟨ha, hb⟩⟩

lemma adj_one_low {a : Base P} {l : Line P} (h : l.base a) (j : Fin (P.L - 2)) (hj : j.val = 0) :
    (H P).Adj (.one a) (.low l j) :=
  H_adj.2 ⟨by simp, Or.inl ⟨hj, h⟩⟩

lemma adj_low_succ (l : Line P) (j j' : Fin (P.L - 2)) (h : j'.val = j.val + 1) :
    (H P).Adj (.low l j) (.low l j') :=
  H_adj.2 ⟨by intro e; cases e; omega, Or.inl (Or.inl ⟨rfl, h⟩)⟩

lemma adj_low_same {l l' : Line P} (hl : l ≠ l') (j : Fin (P.L - 2)) :
    (H P).Adj (.low l j) (.low l' j) :=
  H_adj.2 ⟨by intro e; cases e; exact hl rfl, Or.inl (Or.inr rfl)⟩

lemma adj_low_high {l : Line P} {g : Gate P} (h : l.through g) (j : Fin (P.L - 2))
    (hj : j.val + 3 = P.L) (j' : Fin (P.D - P.L)) (hj' : j'.val = 0) :
    (H P).Adj (.low l j) (.high g j') :=
  H_adj.2 ⟨by simp, Or.inl ⟨hj, hj', h⟩⟩

lemma adj_high_succ (g : Gate P) (j j' : Fin (P.D - P.L)) (h : j'.val = j.val + 1) :
    (H P).Adj (.high g j) (.high g j') :=
  H_adj.2 ⟨by intro e; cases e; omega, Or.inl (Or.inl ⟨rfl, h⟩)⟩

lemma adj_high_same {g g' : Gate P} (hg : g ≠ g') (j : Fin (P.D - P.L)) :
    (H P).Adj (.high g j) (.high g' j) :=
  H_adj.2 ⟨by intro e; cases e; exact hg rfl, Or.inl (Or.inr rfl)⟩

lemma adj_high_s (g : Gate P) (j : Fin (P.D - P.L)) (hj : j.val + 1 = P.D - P.L) :
    (H P).Adj (.high g j) .s :=
  H_adj.2 ⟨by simp, Or.inl hj⟩

end PebblingLean
