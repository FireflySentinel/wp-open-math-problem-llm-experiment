module

public import Scholz.S2_4.Sec4b

@[expose] public section

/-!
# (12)：每条骨架路径给出 2^a ∏ (2^w + 1)

* Skel_lt：骨架路径从起点严格下降；
* dbl p：路径上纯倍增（两槽同父）的步数；passG p：路径经过的普通门；
* wt_one：wt 1 p = 2^{dbl p} ∏_{g ∈ passG p} (2^{w_g} + 1)；
* eq12：Σ_{p ∈ Skel N} 2^{dbl p} ∏_{g ∈ passG p} (2^{w_g} + 1) = 2^n − 1。
-/

namespace Scholz.Setting

open Finset Chain

variable (P : Setting)

lemma Skel_lt : ∀ u, ∀ p ∈ P.Skel u, ∃ t, p = u :: t ∧ ∀ a ∈ t, a < u := by
  intro u
  induction u using Nat.strong_induction_on with
  | _ u ih =>
    intro p hp
    by_cases h0 : u = 0
    · subst h0; rw [P.Skel_zero, Finset.mem_singleton] at hp; exact ⟨[], hp, by simp⟩
    by_cases ht : P.IsTop u
    · rw [P.Skel_top h0 ht, Finset.mem_image] at hp
      obtain ⟨q, hq, rfl⟩ := hp
      have hlt := P.segOf_lt ht
      obtain ⟨t, rfl, ht'⟩ := ih _ hlt q hq
      refine ⟨_, rfl, ?_⟩
      intro a ha
      rcases List.mem_cons.mp ha with h | h
      · omega
      · have := ht' a h; omega
    by_cases hN : u ≤ P.C.N
    · have hu0 : 0 < u := Nat.pos_of_ne_zero h0
      rw [P.Skel_norm h0 ht hN, Finset.mem_image] at hp
      obtain ⟨q, hq, rfl⟩ := hp
      refine ⟨q, rfl, ?_⟩
      rcases Finset.mem_union.mp hq with hq | hq
      · have hlt := P.C.bp_lt u hu0 hN
        obtain ⟨t, rfl, ht'⟩ := ih _ hlt q hq
        intro a ha
        rcases List.mem_cons.mp ha with h | h
        · omega
        · have := ht' a h; omega
      · have hlt := P.C.sp_lt hu0 hN
        obtain ⟨t, rfl, ht'⟩ := ih _ hlt q hq
        intro a ha
        rcases List.mem_cons.mp ha with h | h
        · omega
        · have := ht' a h; omega
    · rw [Skel] at hp; simp [h0, ht, hN] at hp

open Classical in
/-- 纯倍增步数。 -/
noncomputable def dbl : List ℕ → ℕ
  | a :: b :: t => (if ¬ P.IsTop a ∧ P.C.bp a = b ∧ P.C.sp a = b then 1 else 0) + dbl (b :: t)
  | _ => 0

open Classical in
/-- 路径经过的普通门。 -/
noncomputable def passG (p : List ℕ) : Finset ℕ := P.OrdGates.filter (fun g => P.topOf g ∈ p)

open Classical in
lemma dbl_cons_of_mem {u v : ℕ} {q : List ℕ} (hq : q ∈ P.Skel v) :
    P.dbl (u :: q) = (if ¬ P.IsTop u ∧ P.C.bp u = v ∧ P.C.sp u = v then 1 else 0) + P.dbl q := by
  obtain ⟨t, rfl⟩ := P.Skel_head v q hq
  rfl

/-- (12) 的单条路径形式。 -/
theorem wt_one : ∀ u, ∀ p ∈ P.Skel u,
    P.wt (fun _ => 1) p = 2 ^ P.dbl p * ∏ g ∈ P.passG p, (2 ^ P.wOf g + 1) := by
  classical
  intro u
  induction u using Nat.strong_induction_on with
  | _ u ih =>
    intro p hp
    by_cases h0 : u = 0
    · subst h0; rw [P.Skel_zero, Finset.mem_singleton] at hp; subst hp
      have : P.passG [0] = ∅ := by
        unfold passG; rw [Finset.filter_eq_empty_iff]
        intro g hg
        have hg' := (P.mem_OrdGates).mp hg
        have := P.top_ge hg'
        have := P.sp_lt_g hg'
        simp; omega
      rw [this]; rfl
    by_cases ht : P.IsTop u
    · rw [P.Skel_top h0 ht, Finset.mem_image] at hp
      obtain ⟨q, hq, rfl⟩ := hp
      have hlt := P.segOf_lt ht
      obtain ⟨hg, htop⟩ := P.segOf_spec ht
      rw [P.wt_cons_of_mem hq, P.dbl_cons_of_mem hq, ih _ hlt q hq]
      have hnot : P.segOf u ∉ P.passG q := by
        unfold passG; rw [Finset.mem_filter, htop]
        rintro ⟨-, hm⟩
        obtain ⟨t, rfl, hlt'⟩ := P.Skel_lt _ q hq
        rcases List.mem_cons.mp hm with h | h
        · omega
        · have := hlt' u h; omega
      have hpass : P.passG (u :: q) = insert (P.segOf u) (P.passG q) := by
        ext g
        unfold passG
        simp only [Finset.mem_filter, Finset.mem_insert, List.mem_cons]
        constructor
        · rintro ⟨hgm, h | h⟩
          · left; rw [← htop] at h; exact P.top_inj ((P.mem_OrdGates).mp hgm) hg h
          · right; exact ⟨hgm, h⟩
        · rintro (rfl | ⟨hgm, h⟩)
          · exact ⟨(P.mem_OrdGates).mpr hg, Or.inl htop⟩
          · exact ⟨hgm, Or.inr h⟩
      rw [hpass, Finset.prod_insert hnot]
      unfold stepW; rw [if_pos ht, if_neg (by tauto)]
      ring
    by_cases hN : u ≤ P.C.N
    · have hu0 : 0 < u := Nat.pos_of_ne_zero h0
      rw [P.Skel_norm h0 ht hN, Finset.mem_image] at hp
      obtain ⟨q, hq, rfl⟩ := hp
      have hpass : P.passG (u :: q) = P.passG q := by
        ext g
        unfold passG
        simp only [Finset.mem_filter, List.mem_cons]
        constructor
        · rintro ⟨hgm, h | h⟩
          · exact absurd ⟨g, (P.mem_OrdGates).mp hgm, h⟩ ht
          · exact ⟨hgm, h⟩
        · rintro ⟨hgm, h⟩; exact ⟨hgm, Or.inr h⟩
      rw [hpass]
      have hw1 : wsp (P.C.Fset 10) (fun _ => 1) u = 1 := by unfold wsp; split_ifs <;> rfl
      rcases Finset.mem_union.mp hq with hq' | hq'
      · have hlt := P.C.bp_lt u hu0 hN
        rw [P.wt_cons_of_mem hq', P.dbl_cons_of_mem hq', ih _ hlt q hq']
        unfold stepW edge; rw [if_neg ht, hw1, if_pos rfl]
        by_cases hbs : P.C.sp u = P.C.bp u
        · rw [if_pos hbs, if_pos ⟨ht, rfl, hbs⟩, pow_add]; ring
        · rw [if_neg hbs, if_neg (fun h => hbs h.2.2)]; ring
      · have hlt := P.C.sp_lt hu0 hN
        rw [P.wt_cons_of_mem hq', P.dbl_cons_of_mem hq', ih _ hlt q hq']
        unfold stepW edge; rw [if_neg ht, hw1]
        by_cases hbs : P.C.bp u = P.C.sp u
        · rw [if_pos hbs, if_pos rfl, if_pos ⟨ht, hbs, rfl⟩, pow_add]; ring
        · rw [if_neg hbs, if_pos rfl, if_neg (fun h => hbs h.2.1)]; ring
    · rw [Skel] at hp; simp [h0, ht, hN] at hp

/-- (12)。 -/
theorem eq12 : ∑ p ∈ P.Skel P.C.N, 2 ^ P.dbl p * ∏ g ∈ P.passG p, (2 ^ P.wOf g + 1) = 2 ^ P.n - 1 := by
  have h := P.skel_sum (fun _ => 1) P.C.N le_rfl P.not_inner_N
  rw [P.C.W_one _ _ le_rfl, P.hY] at h
  rw [h]
  exact Finset.sum_congr rfl (fun p hp => (P.wt_one _ p hp).symm)

end Scholz.Setting
