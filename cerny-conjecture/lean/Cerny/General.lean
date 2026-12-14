import Cerny.Ranks

/-!
# Section 7.3: reduction of the general case to the strongly connected case
-/

open Finset

namespace Cerny

universe u

section Aux

variable {Q : Type} {α : Type u}

/-- Repeated compression: a set of at most k+1 states is sent to at most one state by a word of
length at most k·C(n,2). -/
lemma compress_all [Fintype Q] [DecidableEq Q] (δ : Q → α → Q) (hsync : Synchronizing δ) :
    ∀ k : ℕ, ∀ S : Finset Q, S.card ≤ k + 1 → ∃ w : List α,
      2 * w.length ≤ k * (Fintype.card Q * (Fintype.card Q - 1)) ∧ (img δ S w).card ≤ 1 := by
  intro k
  induction k with
  | zero =>
    intro S hS
    exact ⟨[], by simp, by simpa using hS⟩
  | succ k ih =>
    intro S hS
    by_cases h1 : S.card ≤ 1
    · exact ⟨[], by simp, by simpa using h1⟩
    · obtain ⟨w1, hw1, hc⟩ := compress_le_choose δ hsync S (by omega)
      obtain ⟨w2, hw2, hc2⟩ := ih (img δ S w1) (by omega)
      refine ⟨w1 ++ w2, ?_, ?_⟩
      · rw [List.length_append, add_mul, one_mul]
        omega
      · rw [img_append]; exact hc2

/-- Words keep a closed set of states inside it. -/
lemma run_mem_of_closed {δ : Q → α → Q} {Q0 : Finset Q} (hcl : ∀ q ∈ Q0, ∀ a, δ q a ∈ Q0)
    {q : Q} (hq : q ∈ Q0) (w : List α) : run δ q w ∈ Q0 := by
  induction w generalizing q with
  | nil => exact hq
  | cons a w ih => exact ih (hcl q hq a)

/-- Restriction of an automaton to a closed set of states. -/
def restr (δ : Q → α → Q) (Q0 : Finset Q) (hcl : ∀ q ∈ Q0, ∀ a, δ q a ∈ Q0) :
    {q // q ∈ Q0} → α → {q // q ∈ Q0} :=
  fun x a => ⟨δ x.1 a, hcl x.1 x.2 a⟩

lemma restr_run (δ : Q → α → Q) (Q0 : Finset Q) (hcl : ∀ q ∈ Q0, ∀ a, δ q a ∈ Q0)
    (x : {q // q ∈ Q0}) (w : List α) : (run (restr δ Q0 hcl) x w).1 = run δ x.1 w := by
  induction w generalizing x with
  | nil => rfl
  | cons a w ih => exact ih _

/-- Sending all points of S into a closed set Q0 reachable from everywhere: at most k steps of
length at most n-1, where k bounds the number of points of S outside Q0. -/
lemma into_closed [Fintype Q] [DecidableEq Q] (δ : Q → α → Q) (Q0 : Finset Q)
    (hcl : ∀ q ∈ Q0, ∀ a, δ q a ∈ Q0) (hreach : ∀ q, ∃ u : List α, run δ q u ∈ Q0) :
    ∀ k : ℕ, ∀ S : Finset Q, (S \ Q0).card ≤ k → ∃ u : List α,
      u.length ≤ k * (Fintype.card Q - 1) ∧ ∀ q ∈ S, run δ q u ∈ Q0 := by
  have base : ∀ S : Finset Q, (S \ Q0).card = 0 → ∀ q ∈ S, q ∈ Q0 := by
    intro S hS q hq
    by_contra h
    have hm : q ∈ S \ Q0 := Finset.mem_sdiff.2 ⟨hq, h⟩
    rw [Finset.card_eq_zero] at hS
    simp [hS] at hm
  intro k
  induction k with
  | zero =>
    intro S hS
    exact ⟨[], by simp, fun q hq => base S (by omega) q hq⟩
  | succ k ih =>
    intro S hS
    by_cases hE : (S \ Q0).card = 0
    · exact ⟨[], by simp, fun q hq => base S hE q hq⟩
    · obtain ⟨x, hx⟩ := Finset.card_pos.1 (Nat.pos_of_ne_zero hE)
      obtain ⟨u0, hu0⟩ := hreach x
      obtain ⟨u1, hu1, hu1x⟩ := reach_short δ x _ u0 rfl
      have hxin : run δ x u1 ∈ Q0 := by rw [hu1x]; exact hu0
      have hsub : img δ S u1 \ Q0 ⊆ img δ ((S \ Q0).erase x) u1 := by
        intro y hy
        obtain ⟨hy1, hy2⟩ := Finset.mem_sdiff.1 hy
        obtain ⟨q, hq, rfl⟩ := mem_img.1 hy1
        refine run_mem_img (Finset.mem_erase.2 ⟨?_, Finset.mem_sdiff.2 ⟨hq, ?_⟩⟩) u1
        · intro hqx; subst hqx; exact hy2 hxin
        · intro hq0; exact hy2 (run_mem_of_closed hcl hq0 u1)
      have hcard : (img δ S u1 \ Q0).card ≤ k := by
        have h1 := Finset.card_le_card hsub
        have h2 := card_img_le (δ := δ) ((S \ Q0).erase x) u1
        have h3 := Finset.card_erase_of_mem hx
        omega
      obtain ⟨u2, hu2, hu2S⟩ := ih (img δ S u1) hcard
      refine ⟨u1 ++ u2, ?_, fun q hq => ?_⟩
      · rw [List.length_append, add_mul, one_mul]
        omega
      · rw [run_append]; exact hu2S _ (run_mem_img hq u1)

end Aux

/-- A crude bound valid for every n: rt ≤ n³. -/
theorem reset_le_cube {Q : Type} [Fintype Q] [DecidableEq Q] {α : Type u} (δ : Q → α → Q)
    (hsync : Synchronizing δ) :
    ∃ w : List α, IsReset δ w ∧ (w.length : ℝ) ≤ (Fintype.card Q : ℝ) ^ 3 := by
  obtain ⟨w, hw, hc⟩ := compress_all δ hsync (Fintype.card Q) univ (by rw [card_univ]; omega)
  refine ⟨w, ?_, ?_⟩
  · intro p q
    exact Finset.card_le_one.1 hc _ (run_mem_img (mem_univ p) w) _ (run_mem_img (mem_univ q) w)
  · have h3 : 2 * w.length ≤ Fintype.card Q ^ 3 :=
      calc 2 * w.length ≤ Fintype.card Q * (Fintype.card Q * (Fintype.card Q - 1)) := hw
        _ ≤ Fintype.card Q * (Fintype.card Q * Fintype.card Q) :=
          Nat.mul_le_mul le_rfl (Nat.mul_le_mul le_rfl (Nat.sub_le _ _))
        _ = Fintype.card Q ^ 3 := by ring
    have : w.length ≤ Fintype.card Q ^ 3 := by omega
    exact_mod_cast this

/-- The terminal strongly connected component: a bound for strongly connected automata with at
least N states gives a bound for all synchronizing automata. -/
theorem reduce_sc {α : Type u} {ρ : ℝ} (hρ : 0 ≤ ρ) {N : ℕ}
    (H : ∀ (Q' : Type) [Fintype Q'] [DecidableEq Q'] (δ' : Q' → α → Q'),
      StronglyConnected δ' → Synchronizing δ' → N ≤ Fintype.card Q' →
        ∃ w : List α, IsReset δ' w ∧ (w.length : ℝ) ≤ ρ * (Fintype.card Q' : ℝ) ^ 3)
    (Q : Type) [Fintype Q] [DecidableEq Q] (δ : Q → α → Q) (hsync : Synchronizing δ) :
    ∃ w : List α, IsReset δ w ∧
      (w.length : ℝ) ≤ ρ * (Fintype.card Q : ℝ) ^ 3 + (Fintype.card Q : ℝ) ^ 2 + (N : ℝ) ^ 3 := by
  classical
  obtain ⟨w0, hw0⟩ := hsync
  -- Q0: the states reachable from the image of a reset word (the terminal component)
  obtain ⟨Q0, memQ0⟩ : ∃ Q0 : Finset Q,
      ∀ q, q ∈ Q0 ↔ ∃ p : Q, ∃ u : List α, run δ (run δ p w0) u = q :=
    ⟨univ.filter (fun q => ∃ p : Q, ∃ u : List α, run δ (run δ p w0) u = q), by simp⟩
  have hcl : ∀ q ∈ Q0, ∀ a, δ q a ∈ Q0 := by
    intro q hq a
    obtain ⟨p, u, rfl⟩ := (memQ0 q).1 hq
    exact (memQ0 _).2 ⟨p, u ++ [a], run_concat δ _ u a⟩
  have hreach : ∀ q, ∃ u : List α, run δ q u ∈ Q0 := fun q => ⟨w0, (memQ0 _).2 ⟨q, [], rfl⟩⟩
  -- first part: send every state into Q0
  obtain ⟨u, hu, huQ⟩ := into_closed δ Q0 hcl hreach (Fintype.card Q) univ
    (Finset.card_le_univ _)
  -- the restricted automaton is synchronizing and strongly connected
  have hsync' : Synchronizing (restr δ Q0 hcl) :=
    ⟨w0, fun x y => Subtype.ext (by rw [restr_run, restr_run]; exact hw0 _ _)⟩
  have hsc' : StronglyConnected (restr δ Q0 hcl) := by
    intro x y
    obtain ⟨p, v, hv⟩ := (memQ0 y.1).1 y.2
    refine ⟨w0 ++ v, Subtype.ext ?_⟩
    rw [restr_run, run_append, hw0 x.1 p, hv]
  have hm : Fintype.card {q // q ∈ Q0} ≤ Fintype.card Q := by
    rw [Fintype.card_coe]; exact Finset.card_le_univ Q0
  -- second part: a reset word of the restricted automaton
  obtain ⟨w', hw', hlen'⟩ : ∃ w' : List α, IsReset (restr δ Q0 hcl) w' ∧
      (w'.length : ℝ) ≤ ρ * (Fintype.card Q : ℝ) ^ 3 + (N : ℝ) ^ 3 := by
    by_cases hN : N ≤ Fintype.card {q // q ∈ Q0}
    · obtain ⟨w', hw', hl⟩ := H {q // q ∈ Q0} (restr δ Q0 hcl) hsc' hsync' hN
      refine ⟨w', hw', ?_⟩
      have h3 : (Fintype.card {q // q ∈ Q0} : ℝ) ^ 3 ≤ (Fintype.card Q : ℝ) ^ 3 := by
        exact_mod_cast Nat.pow_le_pow_left hm 3
      have h4 := mul_le_mul_of_nonneg_left h3 hρ
      have h5 : (0 : ℝ) ≤ (N : ℝ) ^ 3 := by positivity
      linarith
    · obtain ⟨w', hw', hl⟩ := reset_le_cube (restr δ Q0 hcl) hsync'
      refine ⟨w', hw', ?_⟩
      have h3 : (Fintype.card {q // q ∈ Q0} : ℝ) ^ 3 ≤ (N : ℝ) ^ 3 := by
        exact_mod_cast Nat.pow_le_pow_left (by omega) 3
      have h5 : (0 : ℝ) ≤ ρ * (Fintype.card Q : ℝ) ^ 3 := by positivity
      linarith
  refine ⟨u ++ w', ?_, ?_⟩
  · intro p q
    rw [run_append, run_append]
    have e := congrArg Subtype.val
      (hw' ⟨run δ p u, huQ p (mem_univ p)⟩ ⟨run δ q u, huQ q (mem_univ q)⟩)
    rw [restr_run, restr_run] at e
    exact e
  · rw [List.length_append, Nat.cast_add]
    have hu' : (u.length : ℝ) ≤ (Fintype.card Q : ℝ) ^ 2 := by
      have : u.length ≤ Fintype.card Q ^ 2 :=
        calc u.length ≤ Fintype.card Q * (Fintype.card Q - 1) := hu
          _ ≤ Fintype.card Q * Fintype.card Q := Nat.mul_le_mul le_rfl (Nat.sub_le _ _)
          _ = Fintype.card Q ^ 2 := by ring
      exact_mod_cast this
    linarith

end Cerny
