module

public import Mathlib
public import GrahamPebbling.FC

@[expose] public section

/-!
# Pebble provenance tokens

If a distribution D is reachable from C0, every pebble of D can be traced back to a set of
initial pebbles (a "token" (v, L) with L ≤ C0, the leaves of its merge tree). Any predicate
Good on tokens that holds for single initial pebbles and is preserved by merging two tokens at u
into one at a neighbour v holds for some token at every occupied vertex of D.
-/

namespace PebblingLean
open PebblingNumberConjecture

variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}

theorem token_invariant (C₀ : V → ℕ) (Good : V → (V → ℕ) → Prop)
    (hleaf : ∀ v, 1 ≤ C₀ v → Good v (Pi.single v 1))
    (hstep : ∀ u v L₁ L₂, G.Adj u v → Good u L₁ → Good u L₂ → L₁ + L₂ ≤ C₀ →
      Good v (L₁ + L₂))
    {D : PebbleDistribution V} (hD : IsReachable G C₀ D) {v : V} (hv : 1 ≤ D v) :
    ∃ L, L ≤ C₀ ∧ Good v L := by
  obtain ⟨p⟩ := hD
  have key : ∀ {D : PebbleDistribution V}, PebblePath (IsPebblingMove G) C₀ D →
      ∃ T : Multiset (V × (V → ℕ)), (∀ a ∈ T, Good a.1 a.2) ∧ (T.map Prod.snd).sum ≤ C₀ ∧
        ∀ w, (T.map Prod.fst).count w = D w := by
    intro D p
    induction p with
    | refl =>
      refine ⟨Finset.univ.val.bind (fun w => Multiset.replicate (C₀ w) (w, Pi.single w 1)),
        ?_, ?_, ?_⟩
      · intro a ha
        simp only [Multiset.mem_bind, Multiset.mem_replicate] at ha
        obtain ⟨w, -, hw, rfl⟩ := ha
        exact hleaf w (Nat.one_le_iff_ne_zero.2 hw)
      · apply le_of_eq
        ext w
        simp [Multiset.map_bind, Multiset.sum_bind, Multiset.map_replicate,
          Multiset.sum_replicate, Finset.sum_apply, Pi.single_apply]
      · intro w
        simp [Multiset.map_bind, Multiset.count_bind, Multiset.map_replicate,
          Multiset.count_replicate]
    | step p h ih =>
      obtain ⟨T, hgood, hsum, hcount⟩ := ih
      obtain ⟨a, w, ha2, hadj, rfl⟩ := h
      have haw : a ≠ w := G.ne_of_adj hadj
      have h1 : a ∈ T.map Prod.fst := by
        rw [← Multiset.count_pos, hcount]; omega
      obtain ⟨t1, ht1, ht1a⟩ := Multiset.mem_map.1 h1
      obtain ⟨T1, rfl⟩ : ∃ T1, T = t1 ::ₘ T1 := ⟨T.erase t1, (Multiset.cons_erase ht1).symm⟩
      have h2 : a ∈ T1.map Prod.fst := by
        have := hcount a
        rw [Multiset.map_cons, ht1a, Multiset.count_cons_self] at this
        rw [← Multiset.count_pos]; omega
      obtain ⟨t2, ht2, ht2a⟩ := Multiset.mem_map.1 h2
      obtain ⟨T2, rfl⟩ : ∃ T2, T1 = t2 ::ₘ T2 := ⟨T1.erase t2, (Multiset.cons_erase ht2).symm⟩
      have hs : (((t1 ::ₘ t2 ::ₘ T2).map Prod.snd).sum) = t1.2 + t2.2 + (T2.map Prod.snd).sum := by
        simp [add_assoc]
      refine ⟨(w, t1.2 + t2.2) ::ₘ T2, ?_, ?_, ?_⟩
      · intro x hx
        rcases Multiset.mem_cons.1 hx with rfl | hx
        · have g1 := hgood t1 (Multiset.mem_cons_self _ _)
          have g2 := hgood t2 (Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _))
          rw [ht1a] at g1; rw [ht2a] at g2
          refine hstep a w t1.2 t2.2 hadj g1 g2 ?_
          refine le_trans ?_ hsum
          rw [hs]; intro u; simp
        · exact hgood x (Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hx))
      · simpa [hs, add_assoc] using hsum
      · intro u
        have := hcount u
        simp only [Multiset.map_cons, Multiset.count_cons, ht1a, ht2a] at this ⊢
        rcases eq_or_ne u w with rfl | huw <;> rcases eq_or_ne u a with rfl | hua <;>
          simp_all <;> omega
  obtain ⟨T, hgood, hsum, hcount⟩ := key p
  have hmem : v ∈ T.map Prod.fst := by rw [← Multiset.count_pos, hcount]; omega
  obtain ⟨t, ht, htv⟩ := Multiset.mem_map.1 hmem
  refine ⟨t.2, ?_, htv ▸ hgood t ht⟩
  obtain ⟨T1, rfl⟩ : ∃ T1, T = t ::ₘ T1 := ⟨T.erase t, (Multiset.cons_erase ht).symm⟩
  refine le_trans ?_ hsum
  intro u
  simp

end PebblingLean
