module

public import Mathlib
public import GrahamPebbling.FC

@[expose] public section

/-!
# Pebbling moves

`Move` has the same shape as `IsPebblingMove` in google-deepmind/formal-conjectures
(FormalConjectures/Wikipedia/PebblingNumberConjecture.lean); `Reach` is its reflexive-transitive
closure.  `CanGet G A v k`: from `A` one can reach a distribution with at least `k` pebbles on `v`.
-/

namespace Sec4

variable {V : Type*} [DecidableEq V]

def Move (G : SimpleGraph V) (A B : V → ℕ) : Prop :=
  ∃ v w : V, 2 ≤ A v ∧ G.Adj v w ∧
    B = fun u => if u = w then A u + 1 else if u = v then A u - 2 else A u

def Reach (G : SimpleGraph V) : (V → ℕ) → (V → ℕ) → Prop := Relation.ReflTransGen (Move G)

def CanGet (G : SimpleGraph V) (A : V → ℕ) (v : V) (k : ℕ) : Prop :=
  ∃ B, Reach G A B ∧ k ≤ B v

/-- there is a walk of length exactly `j` from `a` to `b` -/
def WL (G : SimpleGraph V) (a b : V) (j : ℕ) : Prop :=
  ∃ p : G.Walk a b, p.length = j

variable {G : SimpleGraph V}

theorem Move.add_right {A B : V → ℕ} (h : Move G A B) (E : V → ℕ) :
    Move G (A + E) (B + E) := by
  obtain ⟨v, w, hv, hvw, rfl⟩ := h
  refine ⟨v, w, ?_, hvw, ?_⟩
  · simp only [Pi.add_apply]; omega
  · funext u
    simp only [Pi.add_apply]
    by_cases hw : u = w
    · subst hw; simp; omega
    · by_cases hu : u = v
      · subst hu; simp only [hw, ite_false, ite_true]; omega
      · simp [hw, hu]

theorem Reach.refl' (A : V → ℕ) : Reach G A A := Relation.ReflTransGen.refl

theorem Reach.trans {A B C : V → ℕ} (h1 : Reach G A B) (h2 : Reach G B C) : Reach G A C :=
  Relation.ReflTransGen.trans h1 h2

theorem Reach.add_right {A B : V → ℕ} (h : Reach G A B) (E : V → ℕ) :
    Reach G (A + E) (B + E) := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hm ih => exact ih.tail (hm.add_right E)

theorem Reach.add_left {A B : V → ℕ} (h : Reach G A B) (E : V → ℕ) :
    Reach G (E + A) (E + B) := by
  simpa [add_comm] using h.add_right E

theorem Reach.add {A B A' B' : V → ℕ} (h : Reach G A B) (h' : Reach G A' B') :
    Reach G (A + A') (B + B') :=
  (h.add_right A').trans (h'.add_left B)

theorem CanGet.zero (A : V → ℕ) (v : V) : CanGet G A v 0 := ⟨A, Reach.refl' A, Nat.zero_le _⟩

theorem CanGet.self (A : V → ℕ) (v : V) : CanGet G A v (A v) := ⟨A, Reach.refl' A, le_rfl⟩

theorem CanGet.of_reach {A B : V → ℕ} {v : V} {k : ℕ} (hAB : Reach G A B) (h : CanGet G B v k) :
    CanGet G A v k := by
  obtain ⟨C, hC, hk⟩ := h
  exact ⟨C, hAB.trans hC, hk⟩

theorem CanGet.mono {A A' : V → ℕ} {v : V} {k k' : ℕ} (h : CanGet G A v k) (hA : A ≤ A')
    (hk : k' ≤ k) : CanGet G A' v k' := by
  obtain ⟨B, hB, hkB⟩ := h
  have e : A + (A' - A) = A' := by
    funext u; have h' : A u ≤ A' u := hA u; simp only [Pi.add_apply, Pi.sub_apply]; omega
  have h2 := hB.add_right (A' - A)
  rw [e] at h2
  refine ⟨B + (A' - A), h2, ?_⟩
  simp only [Pi.add_apply]; omega

theorem CanGet.le {A : V → ℕ} {v : V} {k k' : ℕ} (h : CanGet G A v k) (hk : k' ≤ k) :
    CanGet G A v k' := h.mono le_rfl hk

theorem CanGet.add {A A' : V → ℕ} {v : V} {k k' : ℕ} (h : CanGet G A v k) (h' : CanGet G A' v k') :
    CanGet G (A + A') v (k + k') := by
  obtain ⟨B, hB, hk⟩ := h
  obtain ⟨B', hB', hk'⟩ := h'
  refine ⟨B + B', hB.add hB', ?_⟩
  simp only [Pi.add_apply]; omega

theorem CanGet.single (v : V) (k : ℕ) : CanGet G (Pi.single v k) v k := by
  simpa using CanGet.self (G := G) (Pi.single v k) v

theorem Reach.move_many {A : V → ℕ} {v w : V} (hvw : G.Adj v w) :
    ∀ k : ℕ, 2 * k ≤ A v → ∃ B, Reach G A B ∧ A w + k ≤ B w := by
  intro k
  induction k generalizing A with
  | zero => intro _; exact ⟨A, Reach.refl' A, le_refl _⟩
  | succ k ih =>
    intro hk
    have hne : v ≠ w := hvw.ne
    let A1 : V → ℕ := fun u => if u = w then A u + 1 else if u = v then A u - 2 else A u
    have hm : Move G A A1 := ⟨v, w, by omega, hvw, rfl⟩
    have h1v : A1 v = A v - 2 := by simp [A1, hne]
    have h1w : A1 w = A w + 1 := by simp [A1]
    obtain ⟨B, hB, hBw⟩ := ih (A := A1) (by omega)
    exact ⟨B, Relation.ReflTransGen.head hm hB, by omega⟩

theorem CanGet.step {A : V → ℕ} {v w : V} {k : ℕ} (h : CanGet G A v (2 * k)) (hvw : G.Adj v w) :
    CanGet G A w k := by
  obtain ⟨B, hB, hk⟩ := h
  obtain ⟨B', hB', hw⟩ := Reach.move_many (A := B) hvw k hk
  exact ⟨B', hB.trans hB', by omega⟩

theorem CanGet.walk {A : V → ℕ} {v w : V} (p : G.Walk v w) :
    ∀ {k : ℕ}, CanGet G A v (2 ^ p.length * k) → CanGet G A w k := by
  induction p with
  | nil => intro k h; simpa using h
  | cons hadj p ih =>
    intro k h
    apply ih
    apply CanGet.step _ hadj
    have e : 2 ^ (SimpleGraph.Walk.cons hadj p).length * k = 2 * (2 ^ p.length * k) := by
      rw [SimpleGraph.Walk.length_cons, pow_succ]; ring
    rwa [e] at h

theorem CanGet.wl {A : V → ℕ} {v w : V} {j k : ℕ} (hw : WL G v w j)
    (h : CanGet G A v (2 ^ j * k)) : CanGet G A w k := by
  obtain ⟨p, rfl⟩ := hw
  exact CanGet.walk p h

/-- use pebbles first gathered on `w` together with further pebbles `E` -/
theorem CanGet.chain {A E : V → ℕ} {w v : V} {j k : ℕ} (h1 : CanGet G A w j)
    (h2 : CanGet G (Pi.single w j + E) v k) : CanGet G (A + E) v k := by
  obtain ⟨B, hB, hj⟩ := h1
  have hle : Pi.single w j + E ≤ B + E := by
    intro u
    simp only [Pi.add_apply]
    by_cases hu : u = w
    · subst hu; simp; omega
    · simp [hu]
  exact CanGet.of_reach (hB.add_right E) (h2.mono hle le_rfl)

omit [DecidableEq V] in
theorem WL.refl (a : V) : WL G a a 0 := ⟨SimpleGraph.Walk.nil, rfl⟩

omit [DecidableEq V] in
theorem WL.adj {a b : V} (h : G.Adj a b) : WL G a b 1 :=
  ⟨SimpleGraph.Walk.cons h SimpleGraph.Walk.nil, rfl⟩

omit [DecidableEq V] in
theorem WL.trans {a b c : V} {i j : ℕ} (h1 : WL G a b i) (h2 : WL G b c j) : WL G a c (i + j) := by
  obtain ⟨p, rfl⟩ := h1
  obtain ⟨q, rfl⟩ := h2
  exact ⟨p.append q, SimpleGraph.Walk.length_append p q⟩

omit [DecidableEq V] in
theorem WL.cast {a b : V} {i j : ℕ} (h : WL G a b i) (e : i = j) : WL G a b j := e ▸ h

/-- bridge to the formal-conjectures notion of reachability -/
theorem Reach.toFC {V : Type} [DecidableEq V] {G : SimpleGraph V} {A B : V → ℕ}
    (h : Reach G A B) : PebblingNumberConjecture.IsReachable G A B := by
  induction h with
  | refl => exact ⟨PebblingNumberConjecture.PebblePath.refl _⟩
  | tail _ hm ih =>
    obtain ⟨p⟩ := ih
    obtain ⟨v, w, h1, h2, h3⟩ := hm
    exact ⟨p.step ⟨v, w, h1, h2, h3⟩⟩

end Sec4
