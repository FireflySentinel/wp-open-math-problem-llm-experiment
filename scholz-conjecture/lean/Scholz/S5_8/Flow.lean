module

public import Mathlib
public import Scholz.S5_8.MonomialIndep

@[expose] public section

/-!
# §7 of COUNTEREXAMPLE.md: the flow (26) obtained from (25)

After multiplying (25) by prod_s K_s(X_s) and comparing monomial coefficients one gets
a weighted directed graph on exponent vectors z in R^d: for every term pi (weight c pi > 0,
exponent f pi, last low marker p pi) and every offset b with b_s = 0 for s ≤ p,
0 ≤ b_s < k_s for s > p, an edge

    z = f pi + b  ⟶  z + k_p e_p .                                        (26)

The net outflow at every point equals 1_B - 1_{B+h}, B the integer box prod_s [0,k_s).
This file proves, from this identity alone, everything §7, §11.2 and §12.2 use:
* every f pi and h are integer (natural) vectors;
* a row p occurs as some p pi iff h_p > 0 (活跃行);
* in each residue class modulo k there is a walk from the unique supply point to the
  unique demand point; with residue 0 on the active coordinates every active row is
  used by a step of the walk;
* coordinates never decrease along a walk, coordinate s only increases at steps of row s,
  so an inactive coordinate is constant;
* for an inactive s: f pi s = 0 when s > p pi, and f pi s ≤ k_s - 1 when s < p pi.
-/

open Finset

namespace Scholz.S58

set_option linter.unusedSectionVars false

/-! ## Walks in a finite weighted digraph -/

section Walk

variable {V ε : Type*}

/-- A walk along edges of E from the first vertex to the second one. -/
inductive Walk (E : Finset ε) (tail head : ε → V) : V → V → List ε → Prop
  | nil (v : V) : Walk E tail head v v []
  | cons (e : ε) (he : e ∈ E) {v : V} {l : List ε} :
      Walk E tail head (head e) v l → Walk E tail head (tail e) v (e :: l)

variable {E : Finset ε} {tail head : ε → V}

theorem Walk.append {u v w : V} {l l' : List ε} (h1 : Walk E tail head u v l)
    (h2 : Walk E tail head v w l') : Walk E tail head u w (l ++ l') := by
  induction h1 with
  | nil v => simpa using h2
  | cons e he _ ih => exact Walk.cons e he (ih h2)

theorem Walk.mem {u v : V} {l : List ε} (h : Walk E tail head u v l) : ∀ e ∈ l, e ∈ E := by
  induction h with
  | nil v => simp
  | cons e he _ ih =>
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact he
    · exact ih x hx

/-- Splitting a walk along a splitting of its edge list. -/
theorem Walk.split {u w : V} : ∀ {l₁ l₂ : List ε}, Walk E tail head u w (l₁ ++ l₂) →
    ∃ v, Walk E tail head u v l₁ ∧ Walk E tail head v w l₂
  | [], l₂, h => ⟨u, Walk.nil u, by simpa using h⟩
  | e :: l₁, l₂, h => by
    cases h with
    | cons _ he hrest =>
      obtain ⟨v, h1, h2⟩ := Walk.split (l₁ := l₁) hrest
      exact ⟨v, Walk.cons e he h1, h2⟩

/-- In an additive group, if every edge moves by step e, a walk moves by the sum of steps. -/
theorem Walk.eq_add_sum [AddCommGroup V] (step : ε → V)
    (hstep : ∀ e ∈ E, head e = tail e + step e) {u v : V} {l : List ε}
    (h : Walk E tail head u v l) : v = u + (l.map step).sum := by
  induction h with
  | nil v => simp
  | cons e he _ ih =>
    rw [ih, hstep e he]
    simp [add_assoc]

end Walk

section Sinks

variable {V ε : Type*} [DecidableEq V] (E : Finset ε) (tail head : ε → V) (w : ε → ℝ)

/-- Total weight of the edges leaving v. -/
noncomputable def outflow (v : V) : ℝ := ∑ e ∈ E.filter (fun e => tail e = v), w e

/-- Total weight of the edges entering v. -/
noncomputable def inflow (v : V) : ℝ := ∑ e ∈ E.filter (fun e => head e = v), w e

variable {E tail head w}

theorem exists_edge_of_outflow_pos {v : V} (h : 0 < outflow E tail w v) :
    ∃ e ∈ E, tail e = v := by
  by_contra hne
  push_neg at hne
  have : E.filter (fun e => tail e = v) = ∅ := by
    rw [Finset.filter_eq_empty_iff]; exact hne
  simp [outflow, this] at h

theorem exists_edge_of_inflow_pos {v : V} (h : 0 < inflow E head w v) :
    ∃ e ∈ E, head e = v := by
  by_contra hne
  push_neg at hne
  have : E.filter (fun e => head e = v) = ∅ := by
    rw [Finset.filter_eq_empty_iff]; exact hne
  simp [inflow, this] at h

theorem le_inflow (hw : ∀ e ∈ E, 0 < w e) {e : ε} (he : e ∈ E) :
    w e ≤ inflow E head w (head e) := by
  unfold inflow
  apply Finset.single_le_sum (f := w) (fun x hx => (hw x (Finset.mem_filter.mp hx).1).le)
  exact Finset.mem_filter.mpr ⟨he, rfl⟩

theorem le_outflow (hw : ∀ e ∈ E, 0 < w e) {e : ε} (he : e ∈ E) :
    w e ≤ outflow E tail w (tail e) := by
  unfold outflow
  apply Finset.single_le_sum (f := w) (fun x hx => (hw x (Finset.mem_filter.mp hx).1).le)
  exact Finset.mem_filter.mpr ⟨he, rfl⟩

/-- Forward: from a vertex with positive outflow one reaches a vertex with negative net
outflow (a demand point), provided the weights are positive and a potential increases by at
least one along every edge. -/
theorem exists_walk_to_sink (hw : ∀ e ∈ E, 0 < w e) (φ : V → ℝ)
    (hφ : ∀ e ∈ E, φ (tail e) + 1 ≤ φ (head e)) {v : V}
    (hv : 0 < outflow E tail w v) :
    ∃ u l, Walk E tail head v u l ∧ outflow E tail w u < inflow E head w u := by
  set M : ℝ := ∑ e ∈ E, |φ (tail e)| with hM
  have hMle : ∀ e ∈ E, φ (tail e) ≤ M := fun e he =>
    (le_abs_self _).trans (Finset.single_le_sum (f := fun e => |φ (tail e)|)
      (fun _ _ => abs_nonneg _) he)
  have key : ∀ n : ℕ, ∀ v : V, 0 < outflow E tail w v → M < φ v + n →
      ∃ u l, Walk E tail head v u l ∧ outflow E tail w u < inflow E head w u := by
    intro n
    induction n with
    | zero =>
      intro v hv hlt
      obtain ⟨e, he, rfl⟩ := exists_edge_of_outflow_pos hv
      have := hMle e he
      simp at hlt; linarith
    | succ n ih =>
      intro v hv hlt
      obtain ⟨e, he, rfl⟩ := exists_edge_of_outflow_pos hv
      by_cases hneg : outflow E tail w (head e) < inflow E head w (head e)
      · exact ⟨head e, [e], Walk.cons e he (Walk.nil _), hneg⟩
      · push_neg at hneg
        have hpos : 0 < outflow E tail w (head e) :=
          lt_of_lt_of_le ((hw e he).trans_le (le_inflow hw he)) hneg
        have hlt' : M < φ (head e) + n := by
          have := hφ e he; push_cast at hlt; linarith
        obtain ⟨u, l, hwalk, hu⟩ := ih (head e) hpos hlt'
        exact ⟨u, e :: l, Walk.cons e he hwalk, hu⟩
  obtain ⟨n, hn⟩ := exists_nat_gt (M - φ v)
  exact key n v hv (by linarith)

/-- Backward: a vertex with positive inflow is reached from a vertex with positive net
outflow (a supply point). -/
theorem exists_walk_from_source (hw : ∀ e ∈ E, 0 < w e) (φ : V → ℝ)
    (hφ : ∀ e ∈ E, φ (tail e) + 1 ≤ φ (head e)) {v : V}
    (hv : 0 < inflow E head w v) :
    ∃ u l, Walk E tail head u v l ∧ inflow E head w u < outflow E tail w u := by
  set M : ℝ := ∑ e ∈ E, |φ (head e)| with hM
  have hMle : ∀ e ∈ E, -M ≤ φ (head e) := fun e he => by
    have := (neg_abs_le (φ (head e)))
    have h2 := Finset.single_le_sum (f := fun e => |φ (head e)|)
      (fun _ _ => abs_nonneg _) he
    linarith
  have key : ∀ n : ℕ, ∀ v : V, 0 < inflow E head w v → φ v - n < -M →
      ∃ u l, Walk E tail head u v l ∧ inflow E head w u < outflow E tail w u := by
    intro n
    induction n with
    | zero =>
      intro v hv hlt
      obtain ⟨e, he, rfl⟩ := exists_edge_of_inflow_pos hv
      have := hMle e he
      simp at hlt; linarith
    | succ n ih =>
      intro v hv hlt
      obtain ⟨e, he, rfl⟩ := exists_edge_of_inflow_pos hv
      by_cases hneg : inflow E head w (tail e) < outflow E tail w (tail e)
      · exact ⟨tail e, [e], Walk.cons e he (Walk.nil _), hneg⟩
      · push_neg at hneg
        have hpos : 0 < inflow E head w (tail e) :=
          lt_of_lt_of_le ((hw e he).trans_le (le_outflow hw he)) hneg
        have hlt' : φ (tail e) - n < -M := by
          have := hφ e he; push_cast at hlt; linarith
        obtain ⟨u, l, hwalk, hu⟩ := ih (tail e) hpos hlt'
        exact ⟨u, l ++ [e], hwalk.append (Walk.cons e he (Walk.nil _)), hu⟩
  obtain ⟨n, hn⟩ := exists_nat_gt (φ v + M)
  exact key n v hv (by linarith)

end Sinks

/-! ## The flow of §7 -/

section Flow

variable {d : ℕ}

/-- The integer box prod_s {0, ..., k_s - 1} of (20). -/
def box (k : Fin d → ℕ) : Finset (Fin d → ℕ) :=
  Fintype.piFinset fun s => Finset.range (k s)

/-- Offsets b of (26): b_s = 0 for s ≤ p and 0 ≤ b_s < k_s for s > p. -/
def boxAbove (k : Fin d → ℕ) (p : Fin d) : Finset (Fin d → ℕ) :=
  Fintype.piFinset fun s => if p < s then Finset.range (k s) else {0}

/-- Natural vectors as real vectors. -/
def ncast (b : Fin d → ℕ) : Fin d → ℝ := fun s => (b s : ℝ)

theorem ncast_injective : Function.Injective (ncast (d := d)) := by
  intro a b h
  funext s
  have := congrFun h s
  simpa [ncast] using this

@[simp] theorem ncast_add (a b : Fin d → ℕ) : ncast (a + b) = ncast a + ncast b := by
  funext s; simp [ncast]

@[simp] theorem ncast_zero : ncast (0 : Fin d → ℕ) = 0 := by
  funext s; simp [ncast]

/-- The data of (25)/(26): the low geometric orders k_s, the truncation exponent h, and the
terms pi with weights c, exponents f and last low markers p. -/
structure FlowData (d : ℕ) (ι : Type*) where
  k : Fin d → ℕ
  h : Fin d → ℝ
  T : Finset ι
  c : ι → ℝ
  f : ι → Fin d → ℝ
  p : ι → Fin d

namespace FlowData

variable {ι : Type*} [DecidableEq ι] (D : FlowData d ι)

/-- Edges of (26): a term pi together with an offset b. -/
def edges : Finset (ι × (Fin d → ℕ)) :=
  (D.T ×ˢ box D.k).filter (fun e => e.2 ∈ boxAbove D.k (D.p e.1))

/-- The step k_p e_p as a natural vector. -/
def stepN (e : ι × (Fin d → ℕ)) : Fin d → ℕ := Pi.single (D.p e.1) (D.k (D.p e.1))

/-- Tail z = f pi + b of the edge (pi, b). -/
noncomputable def tail (e : ι × (Fin d → ℕ)) : Fin d → ℝ := D.f e.1 + ncast e.2

/-- Head z + k_p e_p of the edge (pi, b). -/
noncomputable def head (e : ι × (Fin d → ℕ)) : Fin d → ℝ := D.tail e + ncast (D.stepN e)

/-- Weight of an edge. -/
def wt (e : ι × (Fin d → ℕ)) : ℝ := D.c e.1

/-- Supply 1_B. -/
noncomputable def supply (z : Fin d → ℝ) : ℝ :=
  ∑ b ∈ box D.k, if z = ncast b then 1 else 0

/-- Demand 1_{B+h}. -/
noncomputable def demand (z : Fin d → ℝ) : ℝ :=
  ∑ b ∈ box D.k, if z = ncast b + D.h then 1 else 0

/-- The coefficient identity obtained from (25) after multiplying by prod_s K_s(X_s):
net outflow = 1_B - 1_{B+h} at every exponent vector. -/
def Balanced : Prop :=
  ∀ z : Fin d → ℝ, outflow D.edges D.tail D.wt z - inflow D.edges D.head D.wt z =
    D.supply z - D.demand z

/-- Standing positivity hypotheses: k_s ≥ 1 and c pi > 0. -/
structure Pos : Prop where
  k_pos : ∀ s, 1 ≤ D.k s
  c_pos : ∀ π ∈ D.T, 0 < D.c π

variable {D}

theorem supply_eq_one_or_zero (z : Fin d → ℝ) :
    (D.supply z = 1 ∧ ∃ b ∈ box D.k, z = ncast b) ∨
    (D.supply z = 0 ∧ ∀ b ∈ box D.k, z ≠ ncast b) := by
  classical
  by_cases hz : ∃ b ∈ box D.k, z = ncast b
  · left
    refine ⟨?_, hz⟩
    obtain ⟨b, hb, rfl⟩ := hz
    unfold supply
    rw [Finset.sum_eq_single b]
    · simp
    · intro b' _ hne
      simp only [ite_eq_right_iff, one_ne_zero, imp_false]
      intro heq; exact hne (ncast_injective heq).symm
    · intro hnb; exact absurd hb hnb
  · right
    push_neg at hz
    refine ⟨?_, hz⟩
    unfold supply
    apply Finset.sum_eq_zero
    intro b hb
    simp [hz b hb]

theorem demand_eq_one_or_zero (z : Fin d → ℝ) :
    (D.demand z = 1 ∧ ∃ b ∈ box D.k, z = ncast b + D.h) ∨
    (D.demand z = 0 ∧ ∀ b ∈ box D.k, z ≠ ncast b + D.h) := by
  classical
  by_cases hz : ∃ b ∈ box D.k, z = ncast b + D.h
  · left
    refine ⟨?_, hz⟩
    obtain ⟨b, hb, rfl⟩ := hz
    unfold demand
    rw [Finset.sum_eq_single b]
    · simp
    · intro b' _ hne
      simp only [ite_eq_right_iff, one_ne_zero, imp_false]
      intro heq
      exact hne (ncast_injective (add_right_cancel heq)).symm
    · intro hnb; exact absurd hb hnb
  · right
    push_neg at hz
    refine ⟨?_, hz⟩
    unfold demand
    apply Finset.sum_eq_zero
    intro b hb
    simp [hz b hb]

theorem head_eq (e : ι × (Fin d → ℕ)) : D.head e = D.tail e + ncast (D.stepN e) := rfl

/-- The potential: sum of coordinates. -/
noncomputable def pot (z : Fin d → ℝ) : ℝ := ∑ s, z s

theorem pot_step (hP : D.Pos) (e : ι × (Fin d → ℕ)) :
    pot (D.tail e) + 1 ≤ pot (D.head e) := by
  classical
  unfold pot head
  simp only [Pi.add_apply, Finset.sum_add_distrib]
  have : ∑ s, ncast (D.stepN e) s = (D.k (D.p e.1) : ℝ) := by
    unfold ncast stepN
    rw [Finset.sum_eq_single (D.p e.1)]
    · simp
    · intro b _ hb; simp [Pi.single_apply, hb]
    · simp
  rw [this]
  have := hP.k_pos (D.p e.1)
  have : (1:ℝ) ≤ D.k (D.p e.1) := by exact_mod_cast this
  linarith

theorem wt_pos (hP : D.Pos) : ∀ e ∈ D.edges, 0 < D.wt e := by
  intro e he
  exact hP.c_pos e.1 (Finset.mem_product.mp (Finset.mem_filter.mp he).1).1

/-- Natural displacement of a walk: the sum of its steps. -/
def disp (l : List (ι × (Fin d → ℕ))) : Fin d → ℕ := (l.map D.stepN).sum

theorem sum_map_ncast (l : List (ι × (Fin d → ℕ))) :
    (l.map (fun e => ncast (D.stepN e))).sum = ncast (l.map D.stepN).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih]

theorem walk_eq {u v : Fin d → ℝ} {l : List (ι × (Fin d → ℕ))}
    (hw : Walk D.edges D.tail D.head u v l) : v = u + ncast (D.disp l) := by
  have := hw.eq_add_sum (fun e => ncast (D.stepN e)) (fun e _ => rfl)
  rw [this, sum_map_ncast]
  rfl

theorem disp_apply (l : List (ι × (Fin d → ℕ))) (s : Fin d) :
    D.disp l s = ((l.filter (fun e => D.p e.1 = s)).map (fun e => D.k (D.p e.1))).sum := by
  classical
  unfold disp
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, Pi.add_apply, ih, List.filter_cons]
    unfold stepN
    by_cases ha : D.p a.1 = s
    · subst ha; simp
    · simp [ha, Pi.single_apply, Ne.symm ha]

theorem disp_pos_of_mem (hP : D.Pos) {l : List (ι × (Fin d → ℕ))} {e} (he : e ∈ l) :
    D.k (D.p e.1) ≤ D.disp l (D.p e.1) := by
  classical
  rw [disp_apply]
  have hmem : e ∈ l.filter (fun x => D.p x.1 = D.p e.1) := List.mem_filter.mpr ⟨he, by simp⟩
  exact List.le_sum_of_mem (List.mem_map_of_mem hmem)

theorem disp_eq_zero_of_not_mem {l : List (ι × (Fin d → ℕ))} {s : Fin d}
    (h : ∀ e ∈ l, D.p e.1 ≠ s) : D.disp l s = 0 := by
  classical
  rw [disp_apply]
  have : l.filter (fun e => D.p e.1 = s) = [] := by
    rw [List.filter_eq_nil_iff]; intro e he; simpa using h e he
  simp [this]

theorem exists_row_of_disp_pos {l : List (ι × (Fin d → ℕ))} {s : Fin d}
    (h : 0 < D.disp l s) : ∃ e ∈ l, D.p e.1 = s := by
  by_contra hne
  push_neg at hne
  rw [disp_eq_zero_of_not_mem hne] at h
  exact lt_irrefl 0 h

theorem zero_mem_box (hP : D.Pos) : (0 : Fin d → ℕ) ∈ box D.k := by
  simp only [box, Fintype.mem_piFinset, Pi.zero_apply, Finset.mem_range]
  intro s; exact hP.k_pos s

theorem zero_mem_boxAbove (hP : D.Pos) (p : Fin d) : (0 : Fin d → ℕ) ∈ boxAbove D.k p := by
  simp only [boxAbove, Fintype.mem_piFinset, Pi.zero_apply]
  intro s; split_ifs <;> simp <;> exact hP.k_pos s

theorem boxAbove_subset (hP : D.Pos) (p : Fin d) : boxAbove D.k p ⊆ box D.k := by
  intro b hb
  simp only [boxAbove, Fintype.mem_piFinset] at hb
  simp only [box, Fintype.mem_piFinset, Finset.mem_range]
  intro s
  have := hb s
  split_ifs at this with hs
  · simpa using this
  · simp only [Finset.mem_singleton] at this; rw [this]; exact hP.k_pos s

theorem mem_edges (hP : D.Pos) {π : ι} (hπ : π ∈ D.T) {b : Fin d → ℕ}
    (hb : b ∈ boxAbove D.k (D.p π)) : (π, b) ∈ D.edges := by
  unfold edges
  exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hπ, boxAbove_subset hP _ hb⟩, hb⟩

/-- Every edge tail is reached by a walk from a supply point of the box. -/
theorem walk_to_tail (hP : D.Pos) (hB : D.Balanced) {e} (he : e ∈ D.edges) :
    ∃ u ∈ box D.k, ∃ l, Walk D.edges D.tail D.head (ncast u) (D.tail e) l := by
  classical
  rcases supply_eq_one_or_zero (D := D) (D.tail e) with ⟨_, b, hb, hbe⟩ | ⟨hs0, _⟩
  · exact ⟨b, hb, [], by rw [hbe]; exact Walk.nil _⟩
  · have hout : 0 < outflow D.edges D.tail D.wt (D.tail e) :=
      (wt_pos hP e he).trans_le (le_outflow (wt_pos hP) he)
    have hdem : 0 ≤ D.demand (D.tail e) := by
      rcases demand_eq_one_or_zero (D := D) (D.tail e) with ⟨h1, _⟩ | ⟨h1, _⟩ <;> rw [h1] <;>
        norm_num
    have hin : 0 < inflow D.edges D.head D.wt (D.tail e) := by
      have := hB (D.tail e); rw [hs0] at this; linarith
    obtain ⟨u, l, hwalk, hu⟩ := exists_walk_from_source (wt_pos hP) pot (fun e _ => pot_step hP e) hin
    have hnet := hB u
    rcases supply_eq_one_or_zero (D := D) u with ⟨_, b, hb, rfl⟩ | ⟨hs, _⟩
    · exact ⟨b, hb, l, hwalk⟩
    · rcases demand_eq_one_or_zero (D := D) u with ⟨h1, _⟩ | ⟨h1, _⟩ <;> rw [hs, h1] at hnet <;>
        linarith

/-- (26): every f pi is a natural vector. -/
theorem f_nat (hP : D.Pos) (hB : D.Balanced) {π : ι} (hπ : π ∈ D.T) :
    ∃ g : Fin d → ℕ, D.f π = ncast g := by
  have he := mem_edges hP hπ (zero_mem_boxAbove hP (D.p π))
  obtain ⟨u, _, l, hw⟩ := walk_to_tail hP hB he
  refine ⟨u + D.disp l, ?_⟩
  have := walk_eq hw
  simp only [tail, ncast_zero, add_zero] at this
  rw [this, ncast_add]

/-- (26): the truncation exponent h is a natural vector. -/
theorem h_nat (hP : D.Pos) (hB : D.Balanced) : ∃ g : Fin d → ℕ, D.h = ncast g := by
  classical
  rcases supply_eq_one_or_zero (D := D) D.h with ⟨_, b, _, hb⟩ | ⟨hs0, _⟩
  · exact ⟨b, hb⟩
  · have hd : D.demand D.h = 1 := by
      rcases demand_eq_one_or_zero (D := D) D.h with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact h1
      · exact absurd (by simp) (h2 0 (zero_mem_box hP))
    have hin : 0 < inflow D.edges D.head D.wt D.h := by
      have := hB D.h
      rw [hs0, hd] at this
      have hout : 0 ≤ outflow D.edges D.tail D.wt D.h :=
        Finset.sum_nonneg (fun e he => (wt_pos hP e (Finset.mem_filter.mp he).1).le)
      linarith
    obtain ⟨u, l, hwalk, hu⟩ := exists_walk_from_source (wt_pos hP) pot (fun e _ => pot_step hP e) hin
    have hnet := hB u
    rcases supply_eq_one_or_zero (D := D) u with ⟨_, b, hb, rfl⟩ | ⟨hs, _⟩
    · refine ⟨b + D.disp l, ?_⟩
      rw [walk_eq hwalk, ncast_add]
    · rcases demand_eq_one_or_zero (D := D) u with ⟨h1, _⟩ | ⟨h1, _⟩ <;> rw [hs, h1] at hnet <;>
        linarith

/-- A walk ending at a demand point, starting from any vertex with positive outflow. -/
theorem walk_from_out (hP : D.Pos) (hB : D.Balanced) {v : Fin d → ℝ}
    (hv : 0 < outflow D.edges D.tail D.wt v) :
    ∃ b ∈ box D.k, ∃ l, Walk D.edges D.tail D.head v (ncast b + D.h) l := by
  classical
  obtain ⟨u, l, hwalk, hu⟩ := exists_walk_to_sink (wt_pos hP) pot (fun e _ => pot_step hP e) hv
  have hnet := hB u
  rcases demand_eq_one_or_zero (D := D) u with ⟨_, b, hb, rfl⟩ | ⟨hd, _⟩
  · exact ⟨b, hb, l, hwalk⟩
  · rcases supply_eq_one_or_zero (D := D) u with ⟨h1, _⟩ | ⟨h1, _⟩ <;> rw [hd, h1] at hnet <;>
      linarith

/-- The rows that occur are active: h_{p pi} > 0 for every term pi. -/
theorem h_pos_of_term (hP : D.Pos) (hB : D.Balanced) {π : ι} (hπ : π ∈ D.T) :
    0 < D.h (D.p π) := by
  classical
  obtain ⟨g, hg⟩ := h_nat hP hB
  set e : ι × (Fin d → ℕ) := (π, 0)
  have he : e ∈ D.edges := mem_edges hP hπ (zero_mem_boxAbove hP (D.p π))
  obtain ⟨u, hu, l₁, hw₁⟩ := walk_to_tail hP hB he
  have hin : 0 < outflow D.edges D.tail D.wt (D.head e) ∨
      outflow D.edges D.tail D.wt (D.head e) < inflow D.edges D.head D.wt (D.head e) := by
    by_cases h : outflow D.edges D.tail D.wt (D.head e) < inflow D.edges D.head D.wt (D.head e)
    · exact Or.inr h
    · push_neg at h
      exact Or.inl (lt_of_lt_of_le ((wt_pos hP e he).trans_le (le_inflow (wt_pos hP) he)) h)
  -- reach a demand point after e
  have : ∃ b ∈ box D.k, ∃ l₂, Walk D.edges D.tail D.head (D.head e) (ncast b + D.h) l₂ := by
    rcases hin with h | h
    · exact walk_from_out hP hB h
    · have hnet := hB (D.head e)
      rcases demand_eq_one_or_zero (D := D) (D.head e) with ⟨_, b, hb, hbe⟩ | ⟨hd, _⟩
      · exact ⟨b, hb, [], by rw [← hbe]; exact Walk.nil _⟩
      · rcases supply_eq_one_or_zero (D := D) (D.head e) with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
          rw [hd, h1] at hnet <;> linarith
  obtain ⟨b, hb, l₂, hw₂⟩ := this
  have hw := hw₁.append (Walk.cons e he hw₂)
  have heq := walk_eq hw
  have hcoord := congrFun heq (D.p π)
  have hdisp : D.k (D.p e.1) ≤ D.disp (l₁ ++ e :: l₂) (D.p e.1) :=
    disp_pos_of_mem hP (List.mem_append.mpr (Or.inr (List.mem_cons_self)))
  change D.k (D.p π) ≤ D.disp (l₁ ++ e :: l₂) (D.p π) at hdisp
  have hbk : b (D.p π) < D.k (D.p π) := by
    simpa [box] using (Fintype.mem_piFinset.mp hb) (D.p π)
  rw [hg] at hcoord ⊢
  simp only [ncast, Pi.add_apply] at hcoord
  have h1 : (D.k (D.p π) : ℝ) ≤ (D.disp (l₁ ++ e :: l₂) (D.p π) : ℝ) := by exact_mod_cast hdisp
  have h2 : (b (D.p π) : ℝ) + 1 ≤ D.k (D.p π) := by exact_mod_cast hbk
  have h3 : (0:ℝ) ≤ u (D.p π) := by positivity
  show (0:ℝ) < g (D.p π)
  linarith

/-- Inactive coordinates are constant along walks. -/
theorem coord_const_of_inactive (hP : D.Pos) (hB : D.Balanced) {s : Fin d} (hs : D.h s = 0)
    {u v l} (hw : Walk D.edges D.tail D.head u v l) : v s = u s := by
  have heq := congrFun (walk_eq hw) s
  have : D.disp l s = 0 := by
    apply disp_eq_zero_of_not_mem
    intro e he hrow
    have hT : e.1 ∈ D.T := (Finset.mem_product.mp (Finset.mem_filter.mp (hw.mem e he)).1).1
    have := h_pos_of_term hP hB hT
    rw [hrow, hs] at this
    exact lt_irrefl 0 this
  simp [heq, ncast, this]

/-- The edge tails have their inactive coordinates in [0, k_s - 1]. -/
theorem tail_inactive_le (hP : D.Pos) (hB : D.Balanced) {s : Fin d} (hs : D.h s = 0)
    {e} (he : e ∈ D.edges) : 0 ≤ D.tail e s ∧ D.tail e s + 1 ≤ D.k s := by
  obtain ⟨u, hu, l, hw⟩ := walk_to_tail hP hB he
  have := coord_const_of_inactive hP hB hs hw
  rw [this]
  have hus : u s < D.k s := by simpa [box] using (Fintype.mem_piFinset.mp hu) s
  refine ⟨by simp [ncast], ?_⟩
  simp only [ncast]
  exact_mod_cast hus

/-- §11.2: for an inactive s above the last low marker, f pi s = 0. -/
theorem f_inactive_above (hP : D.Pos) (hB : D.Balanced) {π : ι} (hπ : π ∈ D.T) {s : Fin d}
    (hs : D.h s = 0) (hps : D.p π < s) : D.f π s = 0 := by
  classical
  let b : Fin d → ℕ := Pi.single s (D.k s - 1)
  have hb : b ∈ boxAbove D.k (D.p π) := by
    simp only [boxAbove, Fintype.mem_piFinset]
    intro t
    by_cases hts : t = s
    · subst hts; simp [b, hps, hP.k_pos t]; have := hP.k_pos t; omega
    · split_ifs <;> simp [b, Pi.single_apply, hts] <;> exact hP.k_pos t
  have he := mem_edges hP hπ hb
  obtain ⟨h0, h1⟩ := tail_inactive_le hP hB hs he
  obtain ⟨g, hg⟩ := f_nat hP hB hπ
  simp only [tail, Pi.add_apply, ncast, b, Pi.single_eq_same] at h1
  have hk := hP.k_pos s
  have : ((D.k s - 1 : ℕ) : ℝ) = (D.k s : ℝ) - 1 := by
    rw [Nat.cast_sub hk]; simp
  rw [this] at h1
  have hf0 : 0 ≤ D.f π s := by rw [hg]; simp [ncast]
  linarith

/-- §11.2: for an inactive s below the last low marker, 0 ≤ f pi s ≤ k_s - 1. -/
theorem f_inactive_below (hP : D.Pos) (hB : D.Balanced) {π : ι} (hπ : π ∈ D.T) {s : Fin d}
    (hs : D.h s = 0) : 0 ≤ D.f π s ∧ D.f π s + 1 ≤ D.k s := by
  have he := mem_edges hP hπ (zero_mem_boxAbove hP (D.p π))
  have := tail_inactive_le hP hB hs he
  simpa [tail, ncast] using this

/-- Residue classes modulo k meet the shifted box g + B in exactly one point. -/
theorem eq_of_modEq_box {k g x y : Fin d → ℕ} (hx : x ∈ box k) (hy : y ∈ box k)
    (hxy : ∀ s, (x s + g s) % k s = (y s + g s) % k s) : x = y := by
  funext s
  have hx' : x s < k s := by simpa [box] using (Fintype.mem_piFinset.mp hx) s
  have hy' : y s < k s := by simpa [box] using (Fintype.mem_piFinset.mp hy) s
  have h : x s ≡ y s [MOD k s] := Nat.ModEq.add_right_cancel' (g s) (hxy s)
  unfold Nat.ModEq at h
  rw [Nat.mod_eq_of_lt hx', Nat.mod_eq_of_lt hy'] at h
  exact h

/-- §7: in each residue class r there is a walk from the supply point r to the demand
point of the same class. -/
theorem walk_in_class (hP : D.Pos) (hB : D.Balanced) {g : Fin d → ℕ} (hg : D.h = ncast g)
    {r : Fin d → ℕ} (hr : r ∈ box D.k) :
    ∃ b ∈ box D.k, (∀ s, (b s + g s) % D.k s = r s % D.k s) ∧
      ∃ l, Walk D.edges D.tail D.head (ncast r) (ncast (b + g)) l := by
  classical
  rcases demand_eq_one_or_zero (D := D) (ncast r) with ⟨_, b, hb, hbe⟩ | ⟨hd0, _⟩
  · refine ⟨b, hb, ?_, [], ?_⟩
    · intro s
      have := congrFun hbe s
      rw [hg] at this
      simp only [ncast, Pi.add_apply] at this
      have : r s = b s + g s := by exact_mod_cast this
      rw [this]
    · rw [hbe, hg, ncast_add]; exact Walk.nil _
  · have hs1 : D.supply (ncast r) = 1 := by
      rcases supply_eq_one_or_zero (D := D) (ncast r) with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact h1
      · exact absurd rfl (h2 r hr)
    have hout : 0 < outflow D.edges D.tail D.wt (ncast r) := by
      have := hB (ncast r)
      rw [hs1, hd0] at this
      have hin : 0 ≤ inflow D.edges D.head D.wt (ncast r) :=
        Finset.sum_nonneg (fun e he => (wt_pos hP e (Finset.mem_filter.mp he).1).le)
      linarith
    obtain ⟨b, hb, l, hw⟩ := walk_from_out hP hB hout
    refine ⟨b, hb, ?_, l, by rw [hg, ← ncast_add] at hw; exact hw⟩
    intro s
    have heq := congrFun (walk_eq hw) s
    rw [hg] at heq
    simp only [ncast, Pi.add_apply] at heq
    have heqN : b s + g s = r s + D.disp l s := by exact_mod_cast heq
    rw [heqN, Nat.add_mod]
    -- disp is a sum of multiples of k_s in coordinate s
    have hdvd : D.k s ∣ D.disp l s := by
      rw [disp_apply]
      apply List.dvd_sum
      intro x hx
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
      have := (List.mem_filter.mp he).2
      simp only [decide_eq_true_eq] at this
      simp [this]
    rw [Nat.mod_eq_zero_of_dvd hdvd, add_zero, Nat.mod_mod]

/-- §7: an active row occurs among the terms. -/
theorem exists_term_of_h_pos (hP : D.Pos) (hB : D.Balanced) {s : Fin d} (hs : 0 < D.h s) :
    ∃ π ∈ D.T, D.p π = s := by
  classical
  obtain ⟨g, hg⟩ := h_nat hP hB
  obtain ⟨b, hb, _, l, hw⟩ := walk_in_class hP hB hg (zero_mem_box hP)
  have heq := congrFun (walk_eq hw) s
  simp only [ncast, Pi.add_apply, Pi.zero_apply, Nat.cast_zero, zero_add] at heq
  rw [hg] at hs
  simp only [ncast] at hs
  have hgs : 0 < g s := by exact_mod_cast hs
  have : 0 < D.disp l s := by
    have : b s + g s = D.disp l s := by exact_mod_cast heq
    omega
  obtain ⟨e, he, hrow⟩ := exists_row_of_disp_pos this
  exact ⟨e.1, (Finset.mem_product.mp (Finset.mem_filter.mp (hw.mem e he)).1).1, hrow⟩

/-- §7, last paragraph: with residue 0 on every active coordinate, the walk uses a step of
every active row. -/
theorem walk_uses_active_rows (hP : D.Pos) (hB : D.Balanced) {g : Fin d → ℕ}
    (hg : D.h = ncast g) {r : Fin d → ℕ} (hr : r ∈ box D.k)
    (hr0 : ∀ s, 0 < g s → r s = 0) {b : Fin d → ℕ} (hb : b ∈ box D.k) {l}
    (hw : Walk D.edges D.tail D.head (ncast r) (ncast (b + g)) l) :
    ∀ s, 0 < g s → ∃ e ∈ l, D.p e.1 = s := by
  intro s hs
  apply exists_row_of_disp_pos
  have heq := congrFun (walk_eq hw) s
  simp only [ncast, Pi.add_apply] at heq
  have : b s + g s = r s + D.disp l s := by exact_mod_cast heq
  rw [hr0 s hs] at this
  omega

end FlowData

end Flow

end Scholz.S58
