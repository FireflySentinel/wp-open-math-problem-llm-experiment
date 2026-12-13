module

public import Scholz.S2_4.Sec4a

@[expose] public section

/-!
# 骨架路径与 (12)

压缩图：普通段 (U, top) 的内部收起，段顶 top 直接连到 U，权重 2^w + x_g。
* Skel u：从 u 出发到 0 的骨架路径（经过的节点列表）；
* skel_sum：u 不在任何普通段内部时，W(x)(u) = Σ_{p ∈ Skel u} wt x p；
* (12)：Σ_{p ∈ Skel N} 2^{dbl p} ∏_{g 经过} (2^{w_g} + 1) = 2^n − 1。
-/

namespace Scholz.Setting

open Finset Chain

variable (P : Setting)

open Classical in
/-- 普通门的集合。 -/
noncomputable def OrdGates : Finset ℕ :=
  ((Finset.range (P.C.nF 10)).filter (fun p => P.Ord p)).image P.gate

lemma mem_OrdGates {g : ℕ} : g ∈ P.OrdGates ↔ P.OrdG g := by
  classical
  unfold OrdGates OrdG
  rw [Finset.mem_image]
  constructor
  · rintro ⟨p, hp, rfl⟩
    rw [Finset.mem_filter, Finset.mem_range] at hp
    exact ⟨p, hp.1, rfl, hp.2⟩
  · rintro ⟨p, hp, rfl, ho⟩
    exact ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hp, ho⟩, rfl⟩

/-- u 是某个普通段的段顶。 -/
def IsTop (u : ℕ) : Prop := ∃ g, P.OrdG g ∧ P.topOf g = u

/-- u 在某个普通段内部。 -/
def Inner (u : ℕ) : Prop := ∃ g, P.OrdG g ∧ P.C.sp g < u ∧ u < P.topOf g

lemma top_inj {g g' : ℕ} (hg : P.OrdG g) (hg' : P.OrdG g') (h : P.topOf g = P.topOf g') : g = g' := by
  rcases lt_trichotomy g g' with hlt | heq | hgt
  · have := P.seg_disjoint hg hg' hlt
    have := P.sp_lt_g hg'
    have := P.top_ge hg'
    omega
  · exact heq
  · have := P.seg_disjoint hg' hg hgt
    have := P.sp_lt_g hg
    have := P.top_ge hg
    omega

open Classical in
/-- 段顶对应的普通门。 -/
noncomputable def segOf (u : ℕ) : ℕ := if h : P.IsTop u then h.choose else 0

lemma segOf_spec {u : ℕ} (h : P.IsTop u) : P.OrdG (P.segOf u) ∧ P.topOf (P.segOf u) = u := by
  classical
  unfold segOf; rw [dif_pos h]; exact h.choose_spec

lemma segOf_top {g : ℕ} (hg : P.OrdG g) : P.segOf (P.topOf g) = g :=
  P.top_inj (P.segOf_spec ⟨g, hg, rfl⟩).1 hg (P.segOf_spec ⟨g, hg, rfl⟩).2

lemma segOf_lt {u : ℕ} (h : P.IsTop u) : P.C.sp (P.segOf u) < u := by
  obtain ⟨hg, ht⟩ := P.segOf_spec h
  have := P.sp_lt_g hg
  have := P.top_ge hg
  omega

lemma not_inner_sp {g : ℕ} (hg : P.OrdG g) : ¬ P.Inner (P.C.sp g) := by
  rintro ⟨g', hg', h1, h2⟩
  rcases lt_trichotomy g' g with hlt | rfl | hgt
  · have := P.seg_disjoint hg' hg hlt; omega
  · omega
  · have := P.seg_disjoint hg hg' hgt
    have := P.top_ge hg
    have := P.sp_lt_g hg
    omega

lemma not_inner_parents {u : ℕ} (hu0 : 0 < u) (huN : u ≤ P.C.N) (hI : ¬ P.Inner u)
    (hT : ¬ P.IsTop u) : ¬ P.Inner (P.C.bp u) ∧ ¬ P.Inner (P.C.sp u) := by
  have hout : ∀ g, P.OrdG g → u ≤ P.C.sp g ∨ P.topOf g < u := by
    intro g hg
    by_contra h; push_neg at h
    rcases lt_or_eq_of_le h.2 with h2 | h2
    · exact hI ⟨g, hg, h.1, h2⟩
    · exact hT ⟨g, hg, h2.symm⟩
  constructor
  · rintro ⟨g, hg, h1, h2⟩
    exact (P.seg_isolated hg hu0 huN (hout g hg)).1 ⟨h1, h2⟩
  · rintro ⟨g, hg, h1, h2⟩
    exact (P.seg_isolated hg hu0 huN (hout g hg)).2 ⟨h1, h2⟩

lemma not_inner_N : ¬ P.Inner P.C.N := by
  rintro ⟨g, hg, -, h2⟩
  have := P.top_le_N hg
  omega

open Classical in
/-- 骨架路径（经过的节点列表）。 -/
noncomputable def Skel (u : ℕ) : Finset (List ℕ) :=
  if h0 : u = 0 then {[0]}
  else if ht : P.IsTop u then
    have : P.C.sp (P.segOf u) < u := P.segOf_lt ht
    (Skel (P.C.sp (P.segOf u))).image (List.cons u)
  else if hN : u ≤ P.C.N then
    have h1 : P.C.bp u < u := P.C.bp_lt u (Nat.pos_of_ne_zero h0) hN
    have h2 : P.C.sp u < u := P.C.sp_lt (Nat.pos_of_ne_zero h0) hN
    ((Skel (P.C.bp u)) ∪ (Skel (P.C.sp u))).image (List.cons u)
  else ∅
termination_by u

open Classical in
/-- 一步的权重。 -/
noncomputable def stepW (x : ℕ → ℕ) (a b : ℕ) : ℕ :=
  if P.IsTop a then 2 ^ P.wOf (P.segOf a) + x (P.segOf a) else P.C.edge (P.C.Fset 10) x a b

/-- 路径的权重。 -/
noncomputable def wt (x : ℕ → ℕ) : List ℕ → ℕ
  | a :: b :: t => P.stepW x a b * wt x (b :: t)
  | _ => 1

lemma Skel_zero : P.Skel 0 = {[0]} := by
  rw [Skel]; simp

lemma Skel_top {u : ℕ} (hu : u ≠ 0) (ht : P.IsTop u) :
    P.Skel u = (P.Skel (P.C.sp (P.segOf u))).image (List.cons u) := by
  rw [Skel]; simp [hu, ht]

lemma Skel_norm {u : ℕ} (hu : u ≠ 0) (ht : ¬ P.IsTop u) (hN : u ≤ P.C.N) :
    P.Skel u = ((P.Skel (P.C.bp u)) ∪ (P.Skel (P.C.sp u))).image (List.cons u) := by
  rw [Skel]; simp [hu, ht, hN]

/-- 骨架路径以起点开头。 -/
lemma Skel_head : ∀ u, ∀ p ∈ P.Skel u, ∃ t, p = u :: t := by
  intro u
  induction u using Nat.strong_induction_on with
  | _ u ih =>
    intro p hp
    by_cases h0 : u = 0
    · subst h0; rw [P.Skel_zero, Finset.mem_singleton] at hp; exact ⟨[], hp⟩
    by_cases ht : P.IsTop u
    · rw [P.Skel_top h0 ht, Finset.mem_image] at hp
      obtain ⟨q, -, rfl⟩ := hp; exact ⟨q, rfl⟩
    by_cases hN : u ≤ P.C.N
    · rw [P.Skel_norm h0 ht hN, Finset.mem_image] at hp
      obtain ⟨q, -, rfl⟩ := hp; exact ⟨q, rfl⟩
    · rw [Skel] at hp; simp [h0, ht, hN] at hp

lemma wt_cons_of_mem {x : ℕ → ℕ} {u v : ℕ} {q : List ℕ} (hq : q ∈ P.Skel v) :
    P.wt x (u :: q) = P.stepW x u v * P.wt x q := by
  obtain ⟨t, rfl⟩ := P.Skel_head v q hq
  rfl

/-- 压缩图上的路径展开。 -/
theorem skel_sum (x : ℕ → ℕ) : ∀ u, u ≤ P.C.N → ¬ P.Inner u →
    P.C.W (P.C.Fset 10) x u = ∑ p ∈ P.Skel u, P.wt x p := by
  classical
  intro u
  induction u using Nat.strong_induction_on with
  | _ u ih =>
    intro huN hI
    by_cases h0 : u = 0
    · subst h0; rw [P.Skel_zero, Finset.sum_singleton, P.C.W_zero]; rfl
    by_cases ht : P.IsTop u
    · obtain ⟨hg, htop⟩ := P.segOf_spec ht
      have hlt := P.segOf_lt ht
      rw [P.Skel_top h0 ht, Finset.sum_image (fun a _ b _ h => List.cons_injective h)]
      have hW := P.seg_W hg x
      rw [htop] at hW
      rw [hW, ih _ hlt (by omega) (P.not_inner_sp hg), Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro q hq
      rw [P.wt_cons_of_mem hq]
      unfold stepW; rw [if_pos ht]
    · have hu0 : 0 < u := Nat.pos_of_ne_zero h0
      obtain ⟨hIb, hIs⟩ := P.not_inner_parents hu0 huN hI ht
      have hb := P.C.bp_lt u hu0 huN
      have hs := P.C.sp_lt hu0 huN
      rw [P.Skel_norm h0 ht huN, Finset.sum_image (fun a _ b _ h => List.cons_injective h)]
      rw [P.C.W_unfold _ _ hu0 huN, ih _ hb (by omega) hIb, ih _ hs (by omega) hIs]
      have hstep : ∀ v, ∀ q ∈ P.Skel v, P.wt x (u :: q) = P.C.edge (P.C.Fset 10) x u v * P.wt x q := by
        intro v q hq
        rw [P.wt_cons_of_mem hq]; unfold stepW; rw [if_neg ht]
      by_cases hbs : P.C.bp u = P.C.sp u
      · rw [← hbs, Finset.union_self]
        rw [Finset.sum_congr rfl (hstep _), ← Finset.mul_sum]
        unfold edge wsp
        rw [if_pos rfl, if_pos hbs.symm]
        split_ifs <;> ring
      · have hdisj : Disjoint (P.Skel (P.C.bp u)) (P.Skel (P.C.sp u)) := by
          rw [Finset.disjoint_left]
          intro p h1 h2
          obtain ⟨t1, rfl⟩ := P.Skel_head _ p h1
          obtain ⟨t2, h⟩ := P.Skel_head _ _ h2
          exact hbs (List.cons.inj h).1
        rw [Finset.sum_union hdisj]
        have e1 : ∑ p ∈ P.Skel (P.C.bp u), P.wt x (u :: p) = ∑ p ∈ P.Skel (P.C.bp u), P.wt x p := by
          apply Finset.sum_congr rfl
          intro q hq; rw [hstep _ q hq]
          unfold edge wsp; rw [if_pos rfl, if_neg (Ne.symm hbs)]; ring
        have e2 : ∑ p ∈ P.Skel (P.C.sp u), P.wt x (u :: p) =
            wsp (P.C.Fset 10) x u * ∑ p ∈ P.Skel (P.C.sp u), P.wt x p := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro q hq; rw [hstep _ q hq]
          unfold edge; rw [if_neg hbs, if_pos rfl]; ring
        rw [e1, e2]
        unfold wsp
        rfl

end Scholz.Setting
