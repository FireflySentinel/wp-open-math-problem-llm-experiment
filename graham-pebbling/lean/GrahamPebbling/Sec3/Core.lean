module

public import Mathlib

@[expose] public section

/-!
# Section 3, generic pebbling tools

Step and Reach have exactly the shape of IsPebblingMove and IsReachable in
google-deepmind/formal-conjectures (namespace PebblingNumberConjecture).
Gen G A B means: from A one can reach a distribution that is pointwise at least B.
-/

open Finset

namespace Peb3

set_option linter.unusedSectionVars false

variable {V : Type} [DecidableEq V] (G : SimpleGraph V)

/-- One pebbling move (same expression as FC's IsPebblingMove). -/
def Step (A B : V → ℕ) : Prop :=
  ∃ v w : V, (A v) ≥ 2 ∧ G.Adj v w ∧
    B = (fun u => if u = w then A u + 1 else if u = v then A u - 2 else A u)

/-- Reachability by finitely many moves. -/
def Reach : (V → ℕ) → (V → ℕ) → Prop := Relation.ReflTransGen (Step G)

/-- From A one can reach some distribution pointwise at least B. -/
def Gen (A B : V → ℕ) : Prop := ∃ B', Reach G A B' ∧ B ≤ B'

/-- A can put a pebble on t. -/
def Solves (A : V → ℕ) (t : V) : Prop := ∃ B, Reach G A B ∧ 1 ≤ B t

variable {G}

theorem Step.add_right {A B : V → ℕ} (h : Step G A B) (C : V → ℕ) :
    Step G (A + C) (B + C) := by
  obtain ⟨v, w, hv, hadj, rfl⟩ := h
  refine ⟨v, w, ?_, hadj, ?_⟩
  · simp only [Pi.add_apply]; omega
  · funext u
    simp only [Pi.add_apply]
    by_cases h1 : u = w
    · subst h1; simp only [↓reduceIte]; omega
    · by_cases h2 : u = v
      · subst h2; simp only [h1, ↓reduceIte]; omega
      · simp [h1, h2]

theorem Reach.add_right {A B : V → ℕ} (h : Reach G A B) (C : V → ℕ) :
    Reach G (A + C) (B + C) := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hs ih => exact ih.tail (hs.add_right C)

theorem Reach.trans {A B C : V → ℕ} (h1 : Reach G A B) (h2 : Reach G B C) : Reach G A C :=
  Relation.ReflTransGen.trans h1 h2

theorem fadd_sub_of_le {B B' : V → ℕ} (h : B ≤ B') : B + (B' - B) = B' := by
  funext v; have h' : B v ≤ B' v := h v; simp only [Pi.add_apply, Pi.sub_apply]; omega

theorem Gen.refl (A : V → ℕ) : Gen G A A := ⟨A, Relation.ReflTransGen.refl, le_rfl⟩

theorem Gen.of_le {A B : V → ℕ} (h : B ≤ A) : Gen G A B := ⟨A, Relation.ReflTransGen.refl, h⟩

theorem Gen.trans {A B C : V → ℕ} (h1 : Gen G A B) (h2 : Gen G B C) : Gen G A C := by
  obtain ⟨B', hAB', hBB'⟩ := h1
  obtain ⟨C', hBC', hCC'⟩ := h2
  refine ⟨C' + (B' - B), ?_, le_trans hCC' le_self_add⟩
  have h3 := hBC'.add_right (B' - B)
  rw [fadd_sub_of_le hBB'] at h3
  exact hAB'.trans h3

theorem Gen.add {A B C D : V → ℕ} (h1 : Gen G A B) (h2 : Gen G C D) :
    Gen G (A + C) (B + D) := by
  obtain ⟨B', h1, hB⟩ := h1
  obtain ⟨D', h2, hD⟩ := h2
  refine ⟨B' + D', ?_, add_le_add hB hD⟩
  have a := h1.add_right C
  have b := h2.add_right B'
  rw [add_comm D' B', add_comm C B'] at b
  exact a.trans b

theorem Gen.mono_left {A A' B : V → ℕ} (hA : A ≤ A') (h : Gen G A B) : Gen G A' B :=
  (Gen.of_le hA).trans h

theorem Gen.mono_right {A B B' : V → ℕ} (hB : B' ≤ B) (h : Gen G A B) : Gen G A B' :=
  h.trans (Gen.of_le hB)

theorem Gen.sum {ι : Type*} (s : Finset ι) (A B : ι → V → ℕ)
    (h : ∀ i ∈ s, Gen G (A i) (B i)) : Gen G (∑ i ∈ s, A i) (∑ i ∈ s, B i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Gen.refl (G := G) (0 : V → ℕ)
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem Gen.nsmul {A B : V → ℕ} (h : Gen G A B) (k : ℕ) : Gen G (k • A) (k • B) := by
  induction k with
  | zero => simpa using Gen.refl (G := G) (0 : V → ℕ)
  | succ k ih => rw [succ_nsmul, succ_nsmul]; exact ih.add h

theorem nsmul_single (a : V) (k c : ℕ) : k • Pi.single a c = (Pi.single a (k * c) : V → ℕ) := by
  funext u; by_cases h : u = a <;> simp [h]

theorem single_add' (a : V) (c d : ℕ) :
    (Pi.single a (c + d) : V → ℕ) = Pi.single a c + Pi.single a d := by
  funext u; by_cases h : u = a <;> simp [h]

theorem single_mono (a : V) {c d : ℕ} (h : c ≤ d) : (Pi.single a c : V → ℕ) ≤ Pi.single a d := by
  intro u; simp only [Pi.single_apply]; split_ifs <;> omega

theorem Gen.step {v w : V} (h : G.Adj v w) : Gen G (Pi.single v 2) (Pi.single w 1) := by
  refine ⟨_, Relation.ReflTransGen.single ⟨v, w, by simp, h, rfl⟩, ?_⟩
  intro u
  have hvw : v ≠ w := h.ne
  by_cases h1 : u = w
  · subst h1; simp [Pi.single_apply]
  · simp [Pi.single_apply, h1]

/-- Several pebbles at once along one edge. -/
theorem Gen.step_mul {v w : V} (h : G.Adj v w) (c : ℕ) :
    Gen G (Pi.single v (2 * c)) (Pi.single w c) := by
  have := (Gen.step h).nsmul c
  rwa [nsmul_single, nsmul_single, mul_comm, mul_one] at this

/-- Move c/2 pebbles across an edge from a pile of c. -/
theorem Gen.step_half {v w : V} (h : G.Adj v w) (c : ℕ) :
    Gen G (Pi.single v c) (Pi.single w (c / 2)) :=
  (Gen.step_mul h (c / 2)).mono_left (single_mono v (Nat.mul_div_le c 2))

/-- Along a walk of length m, 2^m * c pebbles at the start give c at the end. -/
theorem Gen.path (p : ℕ → V) (m : ℕ) (hadj : ∀ i < m, G.Adj (p i) (p (i + 1))) (c : ℕ) :
    Gen G (Pi.single (p 0) (2 ^ m * c)) (Pi.single (p m) c) := by
  induction m generalizing c with
  | zero => simpa using Gen.refl (G := G) (Pi.single (p 0) c)
  | succ m ih =>
    have h1 := ih (fun i hi => hadj i (by omega)) (2 * c)
    have h2 := Gen.step_mul (hadj m (by omega)) c
    rw [show 2 ^ (m + 1) * c = 2 ^ m * (2 * c) by ring]
    exact h1.trans h2

/-- Supply along a walk of length m when one pebble already sits at position i. -/
theorem Gen.path_with (p : ℕ → V) (m i : ℕ) (hi : i ≤ m)
    (hadj : ∀ j < m, G.Adj (p j) (p (j + 1))) :
    Gen G (Pi.single (p 0) (2 ^ m - 2 ^ i) + Pi.single (p i) 1) (Pi.single (p m) 1) := by
  have e : 2 ^ m - 2 ^ i = 2 ^ i * (2 ^ (m - i) - 1) := by
    rw [Nat.mul_sub, mul_one, ← pow_add, Nat.add_sub_cancel' hi]
  have h1 := Gen.path (G := G) p i (fun j hj => hadj j (by omega)) (2 ^ (m - i) - 1)
  have h2 := Gen.path (G := G) (fun j => p (i + j)) (m - i)
    (fun j hj => by simpa [Nat.add_assoc] using hadj (i + j) (by omega)) 1
  simp only [add_zero, Nat.add_sub_cancel' hi, mul_one] at h2
  have h3 : (Pi.single (p i) (2 ^ (m - i) - 1) + Pi.single (p i) 1 : V → ℕ)
      = Pi.single (p i) (2 ^ (m - i)) := by
    rw [← single_add']; congr 1; have := Nat.one_le_two_pow (n := m - i); omega
  rw [e]
  have h4 := h1.add (Gen.refl (G := G) (Pi.single (p i) 1))
  rw [h3] at h4
  exact h4.trans h2

/-- Path collection: weight 2^(m-i) at position i, target at position 0. -/
theorem Gen.collect (q : ℕ → V) (m : ℕ) (hadj : ∀ i < m, G.Adj (q (i + 1)) (q i))
    (c : ℕ → ℕ) (hc : 2 ^ m ≤ ∑ i ∈ range (m + 1), c i * 2 ^ (m - i)) :
    Gen G (∑ i ∈ range (m + 1), Pi.single (q i) (c i)) (Pi.single (q 0) 1) := by
  induction m generalizing c with
  | zero =>
    simp only [zero_add, range_one, sum_singleton, pow_zero, mul_one, Nat.sub_self] at hc ⊢
    exact Gen.of_le (single_mono _ hc)
  | succ m ih =>
    set c' : ℕ → ℕ := fun i => c i + if i = m then c (m + 1) / 2 else 0 with hc'
    have hsum : ∑ i ∈ range (m + 1), (Pi.single (q i) (c' i) : V → ℕ)
        = ∑ i ∈ range (m + 1), Pi.single (q i) (c i) + Pi.single (q m) (c (m + 1) / 2) := by
      simp only [hc', single_add', Finset.sum_add_distrib]
      congr 1
      rw [Finset.sum_eq_single m]
      · simp
      · intro b _ hb; simp [hb]
      · intro h; simp at h
    have hmove : Gen G (∑ i ∈ range (m + 1 + 1), Pi.single (q i) (c i))
        (∑ i ∈ range (m + 1), Pi.single (q i) (c' i)) := by
      rw [Finset.sum_range_succ, hsum]
      exact (Gen.refl _).add (Gen.step_half (hadj m (by omega)) _)
    refine hmove.trans (ih (fun i hi => hadj i (by omega)) c' ?_)
    have hS : ∑ i ∈ range (m + 1), c i * 2 ^ (m + 1 - i)
        = 2 * ∑ i ∈ range (m + 1), c i * 2 ^ (m - i) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      have : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      rw [show m + 1 - i = (m - i) + 1 by omega, pow_succ]; ring
    have hS' : ∑ i ∈ range (m + 1), c' i * 2 ^ (m - i)
        = ∑ i ∈ range (m + 1), c i * 2 ^ (m - i) + c (m + 1) / 2 := by
      simp only [hc', add_mul, Finset.sum_add_distrib]
      congr 1
      rw [Finset.sum_eq_single m]
      · simp
      · intro b _ hb; simp [hb]
      · intro h; simp at h
    rw [Finset.sum_range_succ, hS, Nat.sub_self, pow_zero, mul_one, pow_succ] at hc
    rw [hS']
    omega

/-- Restriction of a distribution to an injective walk. -/
theorem sum_single_le (B : V → ℕ) (q : ℕ → V) (m : ℕ)
    (hq : ∀ i ∈ range (m + 1), ∀ j ∈ range (m + 1), q i = q j → i = j) :
    (∑ i ∈ range (m + 1), Pi.single (q i) (B (q i)) : V → ℕ) ≤ B := by
  intro u
  rw [Finset.sum_apply]
  simp only [Pi.single_apply]
  rw [← Finset.sum_filter]
  by_cases h : ∃ i ∈ range (m + 1), u = q i
  · obtain ⟨i, hi, rfl⟩ := h
    rw [Finset.sum_eq_single i]
    · intro b hb hbi
      simp only [Finset.mem_filter] at hb
      exact absurd (hq i hi b hb.1 hb.2) (Ne.symm hbi)
    · intro h; simp at h; exact absurd hi (by simpa using h)
  · push Not at h
    rw [Finset.sum_eq_zero]
    · exact Nat.zero_le _
    · intro i hi; simp only [Finset.mem_filter] at hi; exact absurd hi.2 (h i hi.1)

/-- Potential of a distribution along a walk with target q 0. -/
def pot (q : ℕ → V) (m : ℕ) (B : V → ℕ) : ℕ := ∑ i ∈ range (m + 1), B (q i) * 2 ^ (m - i)

theorem solves_of_pot (q : ℕ → V) (m : ℕ) (hadj : ∀ i < m, G.Adj (q (i + 1)) (q i))
    (hq : ∀ i ∈ range (m + 1), ∀ j ∈ range (m + 1), q i = q j → i = j)
    (B : V → ℕ) (h : 2 ^ m ≤ pot q m B) : Gen G B (Pi.single (q 0) 1) :=
  (Gen.collect q m hadj (fun i => B (q i)) h).mono_left (sum_single_le B q m hq)

theorem pot_add (q : ℕ → V) (m : ℕ) (A B : V → ℕ) : pot q m (A + B) = pot q m A + pot q m B := by
  simp [pot, add_mul, Finset.sum_add_distrib]

theorem pot_sum {ι : Type*} (s : Finset ι) (q : ℕ → V) (m : ℕ) (A : ι → V → ℕ) :
    pot q m (∑ i ∈ s, A i) = ∑ i ∈ s, pot q m (A i) := by
  unfold pot
  simp only [Finset.sum_apply, Finset.sum_mul]
  rw [Finset.sum_comm]

theorem pot_single_ge (q : ℕ → V) (m i : ℕ) (hi : i ≤ m) (c : ℕ) :
    c * 2 ^ (m - i) ≤ pot q m (Pi.single (q i) c) := by
  unfold pot
  have := Finset.single_le_sum (f := fun j => (Pi.single (q i) c : V → ℕ) (q j) * 2 ^ (m - j))
    (fun j _ => Nat.zero_le _) (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))
  simpa using this

theorem gen_single_iff_solves (A : V → ℕ) (t : V) : Gen G A (Pi.single t 1) ↔ Solves G A t := by
  constructor
  · rintro ⟨B, h, hB⟩; exact ⟨B, h, by simpa using hB t⟩
  · rintro ⟨B, h, hB⟩
    refine ⟨B, h, fun u => ?_⟩
    by_cases hu : u = t
    · subst hu; simpa using hB
    · simp [hu]

end Peb3
