module

public import Mathlib
public import GrahamPebbling.Sec2
public import GrahamPebbling.Generic

@[expose] public section

/-!
# Assembly: connectivity of H, the lower bound for K₂ □ H, and the disproof given π(H) ≤ Q
-/

namespace PebblingLean
open PebblingNumberConjecture

variable {P : Params}

/-- the gate ({p_*}, ∅, ∅) -/
def gate0 (P : Params) : Gate P :=
  Gate.mk' {pstar P} ∅ ∅ (by
    refine ⟨Finset.mem_singleton_self _, ?_, Or.inl ⟨?_, ?_⟩⟩ <;>
      simp [P.r_val, P.t_val, P.n_val])

lemma reach_low (l : Line P) (j : Fin (P.L - 2)) : (H P).Reachable .x (.low l j) := by
  obtain ⟨j, hj⟩ := j
  induction j with
  | zero =>
    obtain ⟨b, hb⟩ : ∃ b, l.base b := by
      rcases l with i | i | ⟨q, p⟩
      · exact ⟨.p i, rfl⟩
      · exact ⟨.z i, rfl⟩
      · exact ⟨.q q, Or.inl rfl⟩
    exact (adj_x_one b).reachable.trans (adj_one_low hb ⟨0, hj⟩ rfl).reachable
  | succ j ih =>
    exact (ih (by omega)).trans (adj_low_succ l ⟨j, by omega⟩ ⟨j + 1, hj⟩ rfl).reachable

lemma reach_high (g : Gate P) (j : Fin (P.D - P.L)) : (H P).Reachable .x (.high g j) := by
  obtain ⟨j, hj⟩ := j
  induction j with
  | zero =>
    have h3 := P.three_le_L
    exact (reach_low (.up (pstar P)) ⟨P.L - 3, by omega⟩).trans
      (adj_low_high (l := .up (pstar P)) (g := g) g.pstar_mem ⟨P.L - 3, by omega⟩ (by simp; omega)
        ⟨0, hj⟩ rfl).reachable
  | succ j ih =>
    exact (ih (by omega)).trans (adj_high_succ g ⟨j, by omega⟩ ⟨j + 1, hj⟩ rfl).reachable

lemma reach_x (v : Vtx P) : (H P).Reachable .x v := by
  rcases v with _ | b | ⟨l, j⟩ | ⟨g, j⟩ | _
  · rfl
  · exact (adj_x_one b).reachable
  · exact reach_low l j
  · exact reach_high g j
  · exact (reach_high (gate0 P) (topJ P)).trans
      (adj_high_s (gate0 P) (topJ P) (by simp only [topJ]; have := P.L_lt_D; omega)).reachable

theorem H_connected (P : Params) : (H P).Connected := by
  rw [SimpleGraph.connected_iff]
  exact ⟨fun u v => (reach_x u).symm.trans (reach_x v), ⟨.x⟩⟩

/-- π(K₂ □ H) > 2Q -/
theorem prod_lower (P : Params) : 2 * P.Q < PebblingNumber (K2 □ H P) := by
  have := lt_pebblingNumber (G := K2 □ H P) (C0 (P := P)) tgt
    (fun D' h => C0_unsolvable h)
    (pebbling_set_nonempty (K2_connected.boxProd (H_connected P)))
  unfold NumberOfPebbles at this
  rwa [sum_C0] at this

/-- The disproof, given the upper bound π(H) ≤ Q of Sections 3–6. -/
theorem disproof_of_upper (hH : PebblingNumber (H P0) ≤ P0.Q) :
    ¬ PebblingNumberConjectureStatement := by
  intro h
  have h1 := h K2 (H P0) K2_connected (H_connected P0)
  have h2 := pebblingNumber_K2_le
  have h3 := prod_lower P0
  have h4 : PebblingNumber K2 * PebblingNumber (H P0) ≤ 2 * P0.Q := Nat.mul_le_mul h2 hH
  omega

end PebblingLean
