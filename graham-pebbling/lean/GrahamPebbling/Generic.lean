module

public import Mathlib
public import GrahamPebbling.FC

@[expose] public section

/-!
# Generic facts about the formal-conjectures pebbling definitions
-/

namespace PebblingNumberConjecture

/-- The statement of `pebbling_number_conjecture` in formal-conjectures, as a proposition. -/
def PebblingNumberConjectureStatement : Prop :=
  ∀ {V W : Type} [DecidableEq V] [Fintype V] [Fintype W] [DecidableEq W]
    (G : SimpleGraph V) (H : SimpleGraph W), G.Connected → H.Connected →
    PebblingNumber (G □ H) ≤ PebblingNumber G * PebblingNumber H

end PebblingNumberConjecture

namespace PebblingLean
open PebblingNumberConjecture

variable {V : Type} [DecidableEq V] {G : SimpleGraph V}

lemma IsReachable.trans' {A B C : PebbleDistribution V} (h1 : IsReachable G A B)
    (h2 : IsReachable G B C) : IsReachable G A C := by
  obtain ⟨p⟩ := h1; obtain ⟨q⟩ := h2
  refine ⟨?_⟩
  induction q with
  | refl => exact p
  | step _ h ih => exact .step ih h

lemma IsReachable.single {A B : PebbleDistribution V} (h : IsPebblingMove G A B) :
    IsReachable G A B :=
  ⟨.step (.refl A) h⟩

lemma move_add {A B : PebbleDistribution V} (E : V → ℕ) (h : IsPebblingMove G A B) :
    IsPebblingMove G (fun u => A u + E u) (fun u => B u + E u) := by
  obtain ⟨v, w, hv, hadj, rfl⟩ := h
  refine ⟨v, w, by simp only; omega, hadj, ?_⟩
  funext u
  have hvw : v ≠ w := G.ne_of_adj hadj
  by_cases huw : u = w
  · subst huw; simp <;> ring
  · by_cases huv : u = v
    · subst huv; simp [huw]; omega
    · simp [huw, huv]

lemma reach_add {A B : PebbleDistribution V} (E : V → ℕ) (h : IsReachable G A B) :
    IsReachable G (fun u => A u + E u) (fun u => B u + E u) := by
  obtain ⟨p⟩ := h
  induction p with
  | refl => exact IsReachable.refl _ _
  | step _ h ih => exact IsReachable.trans' ih (IsReachable.single (move_add E h))

lemma reach_mono {C D D' : PebbleDistribution V} (hDC : ∀ v, D v ≤ C v)
    (h : IsReachable G D D') : ∃ C', IsReachable G C C' ∧ ∀ v, D' v ≤ C' v := by
  have h' := reach_add (fun u => C u - D u) h
  have hC : (fun u => D u + (C u - D u)) = C := funext fun u => by have := hDC u; omega
  rw [hC] at h'
  exact ⟨_, h', fun v => Nat.le_add_right _ _⟩

lemma exists_sub [Fintype V] (C : V → ℕ) (k : ℕ) (hk : k ≤ ∑ v, C v) :
    ∃ D : V → ℕ, (∀ v, D v ≤ C v) ∧ ∑ v, D v = k := by
  suffices H : ∀ n (C : V → ℕ) k, ∑ v, C v = k + n →
      ∃ D : V → ℕ, (∀ v, D v ≤ C v) ∧ ∑ v, D v = k by
    exact H (∑ v, C v - k) C k (by omega)
  intro n
  induction n with
  | zero => intro C k h; exact ⟨C, fun _ => le_rfl, by simpa using h⟩
  | succ n ih =>
    intro C k h
    have : ∃ v, 0 < C v := by
      by_contra hc; push_neg at hc
      have : ∑ v, C v = 0 := Finset.sum_eq_zero fun v _ => Nat.le_zero.1 (hc v)
      omega
    obtain ⟨v, hv⟩ := this
    let C' : V → ℕ := fun u => if u = v then C u - 1 else C u
    have hpt : ∀ u, C u = C' u + (if u = v then 1 else 0) := by
      intro u; by_cases huv : u = v
      · subst huv; simp [C']; omega
      · simp [C', huv]
    have hsum : ∑ u, C u = ∑ u, C' u + 1 := by
      rw [Finset.sum_congr rfl (fun u _ => hpt u), Finset.sum_add_distrib, Finset.sum_ite_eq']
      simp
    obtain ⟨D, hD, hDs⟩ := ih C' k (by omega)
    refine ⟨D, fun u => le_trans (hD u) ?_, hDs⟩
    rw [hpt u]; exact Nat.le_add_right _ _

/-- an unsolvable distribution gives a strict lower bound -/
lemma lt_pebblingNumber [Fintype V] (C0 : PebbleDistribution V) (r : V)
    (hC0 : ∀ D', IsReachable G C0 D' → D' r = 0)
    (hne : { n | ∀ D, NumberOfPebbles D = n → ∀ v, ∃ D', IsReachable G D D' ∧ 1 ≤ D' v }.Nonempty) :
    NumberOfPebbles C0 < PebblingNumber G := by
  unfold PebblingNumber
  have hmem := Nat.sInf_mem hne
  by_contra hle; push_neg at hle
  obtain ⟨D, hDC, hDsum⟩ := exists_sub C0 _ hle
  obtain ⟨D', hD', h1⟩ := hmem D hDsum r
  obtain ⟨C', hC', hle'⟩ := reach_mono hDC hD'
  have := hC0 C' hC'
  have := hle' r
  omega

lemma reach_moves (D : PebbleDistribution V) {u v : V} (hadj : G.Adj u v) :
    ∀ k, 2 * k ≤ D u → ∃ D', IsReachable G D D' ∧ D' v = D v + k ∧ D' u = D u - 2 * k := by
  intro k
  induction k with
  | zero => intro _; exact ⟨D, IsReachable.refl _ _, by simp, by simp⟩
  | succ k ih =>
    intro hk
    obtain ⟨D', hD', hv, hu⟩ := ih (by omega)
    have huv : u ≠ v := G.ne_of_adj hadj
    refine ⟨_, IsReachable.trans' hD' (IsReachable.single
      (IsPebblingMove.refl G D' (v := u) (w := v) (by omega) hadj)), ?_, ?_⟩
    · simp [hv]; ring
    · simp [huv, hu]; omega

lemma reach_walk : ∀ {u r : V} (p : G.Walk u r) (D : PebbleDistribution V), 2 ^ p.length ≤ D u →
    ∃ D', IsReachable G D D' ∧ 1 ≤ D' r := by
  intro u r p
  induction p with
  | nil => intro D h; exact ⟨D, IsReachable.refl _ _, by simpa using h⟩
  | cons hadj p ih =>
    intro D h
    rw [SimpleGraph.Walk.length_cons, pow_succ] at h
    obtain ⟨D', hD', hv, -⟩ := reach_moves D hadj (2 ^ p.length) (by omega)
    obtain ⟨D'', hD'', h1⟩ := ih D' (by omega)
    exact ⟨D'', IsReachable.trans' hD' hD'', h1⟩

lemma pebbling_set_nonempty [Fintype V] (hG : G.Connected) :
    { n | ∀ D, NumberOfPebbles D = n → ∀ v, ∃ D', IsReachable G D D' ∧ 1 ≤ D' v }.Nonempty := by
  refine ⟨Fintype.card V * 2 ^ Fintype.card V, ?_⟩
  intro D hD r
  have : ∃ u, 2 ^ Fintype.card V ≤ D u := by
    by_contra hc; push_neg at hc
    have : ∑ v, D v < Fintype.card V * 2 ^ Fintype.card V := by
      calc ∑ v, D v < ∑ _v : V, 2 ^ Fintype.card V :=
            Finset.sum_lt_sum_of_nonempty ⟨r, Finset.mem_univ _⟩ (fun v _ => hc v)
        _ = _ := by simp [Finset.card_univ]
    unfold NumberOfPebbles at hD; omega
  obtain ⟨u, hu⟩ := this
  obtain ⟨p⟩ := hG.preconnected u r
  have hlen : (p.toPath : G.Walk u r).length < Fintype.card V := p.toPath.2.length_lt
  exact reach_walk (p.toPath : G.Walk u r) D
    (le_trans (Nat.pow_le_pow_right (by norm_num) hlen.le) hu)

/-- 2 pebbles suffice on K₂ -/
lemma two_mem_K2 : 2 ∈ { n | ∀ D, NumberOfPebbles D = n →
    ∀ v, ∃ D', IsReachable (⊤ : SimpleGraph (Fin 2)) D D' ∧ 1 ≤ D' v } := by
  intro D hD v
  unfold NumberOfPebbles at hD
  have hD2 : D 0 + D 1 = 2 := (Fin.sum_univ_two (fun i => D i)).symm.trans hD
  by_cases hv : 1 ≤ D v
  · exact ⟨D, IsReachable.refl _ _, hv⟩
  · obtain ⟨w, hw, hwv⟩ : ∃ w, 2 ≤ D w ∧ w ≠ v := by
      fin_cases v
      · exact ⟨1, by simp at hv ⊢; omega, by decide⟩
      · exact ⟨0, by simp at hv ⊢; omega, by decide⟩
    exact ⟨_, IsReachable.single (IsPebblingMove.refl _ D hw (by simpa using hwv)), by simp⟩

lemma pebblingNumber_K2_le : PebblingNumber (⊤ : SimpleGraph (Fin 2)) ≤ 2 :=
  Nat.sInf_le two_mem_K2

/-- from a distribution with at most one pebble on each vertex nothing moves -/
lemma reach_of_le_one {A B : PebbleDistribution V} (hA : ∀ v, A v ≤ 1) (h : IsReachable G A B) :
    B = A := by
  obtain ⟨p⟩ := h
  induction p with
  | refl => rfl
  | step _ h ih =>
    subst ih
    obtain ⟨v, w, hv, -, -⟩ := h
    have := hA v; omega

lemma pebblingNumber_K2 : PebblingNumber (⊤ : SimpleGraph (Fin 2)) = 2 := by
  refine le_antisymm pebblingNumber_K2_le ?_
  have hne : { n | ∀ D, NumberOfPebbles D = n →
      ∀ v, ∃ D', IsReachable (⊤ : SimpleGraph (Fin 2)) D D' ∧ 1 ≤ D' v }.Nonempty :=
    ⟨2, two_mem_K2⟩
  have := lt_pebblingNumber (G := (⊤ : SimpleGraph (Fin 2)))
    (fun v => if v = 0 then 1 else 0) 1
    (fun D' h => by
      have := reach_of_le_one (fun v => by split_ifs <;> omega) h
      subst this; simp) hne
  have h1 : NumberOfPebbles (V := Fin 2) (fun v => if v = 0 then 1 else 0) = 1 := by
    simp [NumberOfPebbles, Fin.sum_univ_two]
  omega

lemma K2_connected : (⊤ : SimpleGraph (Fin 2)).Connected := by
  rw [SimpleGraph.connected_iff]
  refine ⟨fun u v => ?_, ⟨0⟩⟩
  by_cases h : u = v
  · subst h; rfl
  · exact (SimpleGraph.top_adj u v |>.2 h).reachable

end PebblingLean
