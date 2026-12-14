import OneThird.Sec3

/-!
# Common setting of Sections 4 and 5: the only minimal elements are labels 1 and 2

`t = p_2`, `s = 1 - t`, `r = Pr(12) = Pr(21)`, `E = t - r`; `TL` is the set of labels `i`
with `D_i = {1}`; `a_i = Pr(1i)`, `c_i = Pr(12i) = Pr(21i) = Pr(1i2)`.
-/

open Finset

namespace OneThird

open scoped Classical

variable {α : Type} [DecidableEq α]

namespace FP

variable (P : FP α)

/-- Hypotheses of Sections 4 and 5. -/
structure S45 (I : Inputs) (L : P.Lab) : Prop where
  hHQ : P.HQ
  hn : 2 ≤ P.S.card
  h11 : ∀ i, 1 ≤ i → i ≤ P.S.card → |L.H i - i| < 782/1000
  hmin : ∀ a, P.IsMin a ↔ (a = L.v 1 ∨ a = L.v 2)

/-- Labels whose only predecessor is label 1. -/
noncomputable def TL (L : P.Lab) : Finset ℕ :=
  (Finset.Icc 1 P.S.card).filter (fun i => P.below (L.v i) = {L.v 1})

/-- `r = Pr(12)`. -/
noncomputable def r12 (L : P.Lab) : ℝ := P.Pr (fun l => [L.v 1, L.v 2] <+: l)

/-- `a_i = Pr(1i)`. -/
noncomputable def a1 (L : P.Lab) (i : α) : ℝ := P.Pr (fun l => [L.v 1, i] <+: l)

/-- `c_i = Pr(12i)`. -/
noncomputable def c12 (L : P.Lab) (i : α) : ℝ := P.Pr (fun l => [L.v 1, L.v 2, i] <+: l)

variable {P}

/-! ### Auxiliary facts about extensions -/

theorem s45_rk_eq_iff {l : List α} (hl : l ∈ P.ext) {a : α} (ha : a ∈ P.S) (k : ℕ) :
    rk l a = k + 1 ↔ l[k]? = some a := by
  have hext := P.mem_ext.1 hl
  have hal : a ∈ l := (hext.2.1 a).2 ha
  unfold rk
  constructor
  · intro h
    have hlt := List.idxOf_lt_length_of_mem hal
    have hk : l.idxOf a = k := by omega
    subst hk
    exact List.getElem?_eq_some_iff.2 ⟨hlt, List.getElem_idxOf hlt⟩
  · intro h
    obtain ⟨hk, hlk⟩ := List.getElem?_eq_some_iff.1 h
    rw [← hlk, hext.1.idxOf_getElem k hk]

theorem s45_below_subset_take {l : List α} (hl : l ∈ P.ext) {k : ℕ} {a : α}
    (h : l[k]? = some a) : P.below a ⊆ (l.take k).toFinset := by
  intro z hz
  simp only [below, Finset.mem_filter] at hz
  have hext := P.mem_ext.1 hl
  obtain ⟨hk, hlk⟩ := List.getElem?_eq_some_iff.1 h
  have ha : a ∈ P.S := (hext.2.1 a).1 (hlk ▸ List.getElem_mem hk)
  have hlt := P.rk_lt_rk hl hz.1 ha hz.2
  have hra := (P.s45_rk_eq_iff hl ha k).2 h
  have hzl : z ∈ l := (hext.2.1 z).2 hz.1
  rw [List.mem_toFinset, List.mem_take_iff_idxOf_lt hzl]
  unfold rk at hlt hra
  omega

theorem s45_take_isIdeal {l : List α} (hl : l ∈ P.ext) (k : ℕ) :
    P.IsIdeal (l.take k).toFinset := by
  have hext := P.mem_ext.1 hl
  refine ⟨fun x hx => (hext.2.1 x).1 (List.mem_of_mem_take (List.mem_toFinset.1 hx)), ?_⟩
  intro a ha z hz hza
  have hal : a ∈ l := List.mem_of_mem_take (List.mem_toFinset.1 ha)
  have hzl : z ∈ l := (hext.2.1 z).2 hz
  rw [List.mem_toFinset, List.mem_take_iff_idxOf_lt hal] at ha
  rw [List.mem_toFinset, List.mem_take_iff_idxOf_lt hzl]
  have := P.rk_lt_rk hl hz ((hext.2.1 a).1 hal) hza
  unfold rk at this
  omega

theorem s45_getLast_take_iff {l : List α} (hl : l ∈ P.ext) {a : α} (ha : a ∈ P.S) {k : ℕ}
    (hk : k ≤ P.S.card) : (l.take k).getLast? = some a ↔ rk l a = k := by
  have hlen := (P.mem_ext.1 hl).length
  rw [List.getLast?_take]
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · simp only [↓reduceIte]
    have := rk_pos l a
    constructor
    · intro h; cases h
    · intro h; omega
  · rw [ite_eq_right (by omega)]
    have hlt : k - 1 < l.length := by omega
    rw [List.getElem?_eq_getElem hlt, Option.some_or, ← List.getElem?_eq_getElem hlt,
      ← P.s45_rk_eq_iff hl ha]
    constructor <;> intro h <;> omega

omit [DecidableEq α] in
theorem s45_below_eq_empty {a : α} (ha : P.IsMin a) : P.below a = ∅ :=
  Finset.filter_eq_empty_iff.2 (fun z hz => ha.2 z hz)

theorem s45_isSeg_of {u : List α} (hmem : ∀ x ∈ u, x ∈ P.S)
    (hdown : ∀ x ∈ u, ∀ z ∈ P.S, P.lt z x → z ∈ u) (hnd : u.Nodup)
    (hpw : u.Pairwise (fun a b => ¬ P.lt b a)) : P.IsSeg u :=
  ⟨⟨fun x hx => hmem x (List.mem_toFinset.1 hx), fun a ha z hz hza =>
      List.mem_toFinset.2 (hdown a (List.mem_toFinset.1 ha) z hz hza)⟩,
    hnd, fun _ => List.mem_toFinset.symm, hpw⟩

theorem s45_rk_cons2 (x y a : α) (rest : List α) :
    rk (x :: y :: rest) a = if x = a then 1 else if y = a then 2 else rk rest a + 2 := by
  unfold rk
  simp only [List.idxOf_cons, beq_iff_eq]
  split_ifs <;> omega

theorem s45_Pr_sum_disj {ι : Type*} (s : Finset ι) (E : ι → List α → Prop)
    (h : ∀ l ∈ P.ext, ∀ i ∈ s, ∀ j ∈ s, E i l → E j l → i = j) :
    ∑ i ∈ s, P.Pr (E i) = P.Pr (fun l => ∃ i ∈ s, E i l) := by
  simp only [P.Pr_eq_sum]
  rw [← Finset.sum_div, Finset.sum_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro l hl
  by_cases hex : ∃ i ∈ s, E i l
  · obtain ⟨i0, hi0, hE0⟩ := hex
    rw [ite_eq_left ⟨i0, hi0, hE0⟩, Finset.sum_eq_single_of_mem i0 hi0]
    · rw [ite_eq_left hE0]
    · intro j hj hji
      rw [ite_eq_right]
      intro hEj
      exact hji (h l hl j hj i0 hi0 hEj hE0)
  · rw [ite_eq_right hex]
    apply Finset.sum_eq_zero
    intro i hi
    rw [ite_eq_right]
    intro hE
    exact hex ⟨i, hi, hE⟩

theorem s45_pi_nonneg (a : α) (J : Finset α) : 0 ≤ P.pi a J := Pr_nonneg _ _

/-- `E rk = ∑_{k < n} Pr(k < rk)`. -/
theorem s45_h_eq_sum {a : α} (ha : a ∈ P.S) :
    P.h a = ∑ k ∈ Finset.range P.S.card, P.Pr (fun l => k < rk l a) := by
  unfold h Ex
  simp only [P.Pr_eq_sum]
  rw [← Finset.sum_div, Finset.sum_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro l hl
  have h1 := P.rk_le hl ha
  rw [← Finset.sum_range_add_sum_Ico _ h1,
    Finset.sum_eq_zero (s := Finset.Ico (rk l a) P.S.card) ?z, add_zero]
  · rw [Finset.sum_congr rfl (g := fun _ => (1:ℝ)) ?o]
    · simp
    · intro k hk
      exact ite_eq_left (Finset.mem_range.1 hk)
  · intro k hk
    exact ite_eq_right (by have := (Finset.mem_Ico.1 hk).1; omega)

theorem s45_sum_shift (f : ℕ → ℝ) (n : ℕ) :
    ∑ k ∈ Finset.range n, f (k + 1) = ∑ k ∈ Finset.range n, f k - f 0 + f n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, ih]
    ring

theorem s45_Ex_ind (E : List α → Prop) [DecidablePred E] :
    P.Ex (fun l => if E l then (1:ℝ) else 0) = P.Pr E := by
  rw [← P.Ex_indicator]
  apply P.Ex_congr
  intro l _
  split_ifs <;> rfl

section
variable {I : Inputs} {L : P.Lab} (hS : P.S45 I L)
include hS

/-! ### Basic facts under `S45` -/

theorem S45.mem1 : L.v 1 ∈ P.S := L.mem 1 le_rfl (by have := hS.hn; omega)

theorem S45.mem2 : L.v 2 ∈ P.S := L.mem 2 (by norm_num) hS.hn

theorem S45.min1 : P.IsMin (L.v 1) := (hS.hmin _).2 (Or.inl rfl)

theorem S45.min2 : P.IsMin (L.v 2) := (hS.hmin _).2 (Or.inr rfl)

theorem S45.v12_ne : L.v 1 ≠ L.v 2 := fun h => by
  have := L.inj le_rfl (by have := hS.hn; omega) (by norm_num) hS.hn h
  omega

theorem S45.nlt1 {z : α} (hz : z ∈ P.S) : ¬ P.lt z (L.v 1) := hS.min1.2 z hz

theorem S45.nlt2 {z : α} (hz : z ∈ P.S) : ¬ P.lt z (L.v 2) := hS.min2.2 z hz

/-- Every extension starts with `1` or `2`, followed by an element whose predecessors are
among the first entry. -/
theorem S45.shape {l : List α} (hl : l ∈ P.ext) :
    ∃ x y rest, l = x :: y :: rest ∧ (x = L.v 1 ∨ x = L.v 2) ∧ x ≠ y ∧ y ∈ P.S ∧
      P.below y ⊆ {x} := by
  have hext := P.mem_ext.1 hl
  have hlen := hext.length
  have hn := hS.hn
  rcases l with _ | ⟨x, _ | ⟨y, rest⟩⟩
  · simp only [List.length_nil] at hlen; omega
  · simp only [List.length_cons, List.length_nil] at hlen; omega
  · refine ⟨x, y, rest, rfl, ?_, ?_, ?_, ?_⟩
    · apply (hS.hmin x).1
      refine ⟨(hext.2.1 x).1 (by simp), fun z hz hzx => ?_⟩
      have hsub := P.s45_below_subset_take hl (k := 0) (a := x) (by simp)
      have hz' : z ∈ P.below x := Finset.mem_filter.2 ⟨hz, hzx⟩
      have := hsub hz'
      simp at this
    · intro h
      subst h
      exact (List.nodup_cons.1 hext.1).1 (by simp)
    · exact (hext.2.1 y).1 (by simp)
    · have := P.s45_below_subset_take hl (k := 1) (a := y) (by simp)
      simpa using this

theorem S45.TL_below {i : ℕ} (hi : i ∈ P.TL L) : P.below (L.v i) = {L.v 1} :=
  (Finset.mem_filter.1 hi).2

theorem S45.TL_ge3 {i : ℕ} (hi : i ∈ P.TL L) : 3 ≤ i ∧ i ≤ P.S.card := by
  have hb := hS.TL_below hi
  simp only [TL, Finset.mem_filter, Finset.mem_Icc] at hi
  obtain ⟨⟨h1, h2⟩, -⟩ := hi
  refine ⟨?_, h2⟩
  by_contra hlt
  have h12 : i = 1 ∨ i = 2 := by omega
  have hmin : P.IsMin (L.v i) := (hS.hmin _).2 (by rcases h12 with rfl | rfl <;> simp)
  rw [P.s45_below_eq_empty hmin] at hb
  exact (Finset.singleton_ne_empty _) hb.symm

theorem S45.TL_mem {i : ℕ} (hi : i ∈ P.TL L) : L.v i ∈ P.S :=
  L.mem i (by have := (hS.TL_ge3 hi).1; omega) (hS.TL_ge3 hi).2

theorem S45.TL_ne1 {i : ℕ} (hi : i ∈ P.TL L) : L.v i ≠ L.v 1 := fun h => by
  have h3 := hS.TL_ge3 hi
  have := L.inj (by omega) h3.2 le_rfl (by have := hS.hn; omega) h
  omega

theorem S45.TL_ne2 {i : ℕ} (hi : i ∈ P.TL L) : L.v i ≠ L.v 2 := fun h => by
  have h3 := hS.TL_ge3 hi
  have := L.inj (by omega) h3.2 (by norm_num) hS.hn h
  omega

theorem S45.TL_inj {i j : ℕ} (hi : i ∈ P.TL L) (hj : j ∈ P.TL L) (h : L.v i = L.v j) : i = j := by
  have h3 := hS.TL_ge3 hi
  have h4 := hS.TL_ge3 hj
  exact L.inj (by omega) h3.2 (by omega) h4.2 h

theorem S45.TL_lt_iff {i : ℕ} (hi : i ∈ P.TL L) {z : α} (hz : z ∈ P.S) :
    P.lt z (L.v i) ↔ z = L.v 1 := by
  have hb := hS.TL_below hi
  constructor
  · intro h
    have : z ∈ P.below (L.v i) := Finset.mem_filter.2 ⟨hz, h⟩
    rw [hb] at this
    simpa using this
  · rintro rfl
    have : L.v 1 ∈ P.below (L.v i) := by rw [hb]; simp
    exact (Finset.mem_filter.1 this).2

/-! ### Initial segments made of `1`, `2` and elements of `TL` -/

theorem S45.seg1 : P.IsSeg [L.v 1] :=
  P.s45_isSeg_of (by simp [hS.mem1])
    (by
      intro x hx z hz hzx
      simp only [List.mem_singleton] at hx
      subst hx
      exact absurd hzx (hS.nlt1 hz))
    (by simp) (by simp)

theorem S45.seg12 : P.IsSeg [L.v 1, L.v 2] :=
  P.s45_isSeg_of (by simp [hS.mem1, hS.mem2])
    (by
      intro x hx z hz hzx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact absurd hzx (hS.nlt1 hz)
      · exact absurd hzx (hS.nlt2 hz))
    (by simp [hS.v12_ne]) (by simp [hS.nlt1 hS.mem2])

theorem S45.seg21 : P.IsSeg [L.v 2, L.v 1] :=
  P.s45_isSeg_of (by simp [hS.mem1, hS.mem2])
    (by
      intro x hx z hz hzx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact absurd hzx (hS.nlt2 hz)
      · exact absurd hzx (hS.nlt1 hz))
    (by simp [hS.v12_ne.symm]) (by simp [hS.nlt2 hS.mem1])

theorem S45.seg1i {i : ℕ} (hi : i ∈ P.TL L) : P.IsSeg [L.v 1, L.v i] :=
  P.s45_isSeg_of (by simp [hS.mem1, hS.TL_mem hi])
    (by
      intro x hx z hz hzx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact absurd hzx (hS.nlt1 hz)
      · simp [(hS.TL_lt_iff hi hz).1 hzx])
    (by simp [(hS.TL_ne1 hi).symm]) (by simp [hS.nlt1 (hS.TL_mem hi)])

theorem S45.seg12i {i : ℕ} (hi : i ∈ P.TL L) : P.IsSeg [L.v 1, L.v 2, L.v i] :=
  P.s45_isSeg_of (by simp [hS.mem1, hS.mem2, hS.TL_mem hi])
    (by
      intro x hx z hz hzx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact absurd hzx (hS.nlt1 hz)
      · exact absurd hzx (hS.nlt2 hz)
      · simp [(hS.TL_lt_iff hi hz).1 hzx])
    (by simp [hS.v12_ne, (hS.TL_ne1 hi).symm, (hS.TL_ne2 hi).symm])
    (by simp [hS.nlt1 hS.mem2, hS.nlt1 (hS.TL_mem hi), hS.nlt2 (hS.TL_mem hi)])

theorem S45.seg21i {i : ℕ} (hi : i ∈ P.TL L) : P.IsSeg [L.v 2, L.v 1, L.v i] :=
  P.s45_isSeg_of (by simp [hS.mem1, hS.mem2, hS.TL_mem hi])
    (by
      intro x hx z hz hzx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact absurd hzx (hS.nlt2 hz)
      · exact absurd hzx (hS.nlt1 hz)
      · simp [(hS.TL_lt_iff hi hz).1 hzx])
    (by simp [hS.v12_ne.symm, (hS.TL_ne1 hi).symm, (hS.TL_ne2 hi).symm])
    (by simp [hS.nlt2 hS.mem1, hS.nlt1 (hS.TL_mem hi), hS.nlt2 (hS.TL_mem hi)])

theorem S45.seg1i2 {i : ℕ} (hi : i ∈ P.TL L) : P.IsSeg [L.v 1, L.v i, L.v 2] :=
  P.s45_isSeg_of (by simp [hS.mem1, hS.mem2, hS.TL_mem hi])
    (by
      intro x hx z hz hzx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact absurd hzx (hS.nlt1 hz)
      · simp [(hS.TL_lt_iff hi hz).1 hzx]
      · exact absurd hzx (hS.nlt2 hz))
    (by simp [hS.v12_ne, (hS.TL_ne1 hi).symm, (hS.TL_ne2 hi)])
    (by
      have h2i : ¬ P.lt (L.v 2) (L.v i) := fun h =>
        hS.v12_ne ((hS.TL_lt_iff hi hS.mem2).1 h).symm
      simp [hS.nlt1 hS.mem2, hS.nlt1 (hS.TL_mem hi), h2i])

theorem S45.seg1jk {j k : ℕ} (hj : j ∈ P.TL L) (hk : k ∈ P.TL L) (hjk : j ≠ k) :
    P.IsSeg [L.v 1, L.v j, L.v k] :=
  P.s45_isSeg_of (by simp [hS.mem1, hS.TL_mem hj, hS.TL_mem hk])
    (by
      intro x hx z hz hzx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact absurd hzx (hS.nlt1 hz)
      · simp [(hS.TL_lt_iff hj hz).1 hzx]
      · simp [(hS.TL_lt_iff hk hz).1 hzx])
    (by
      have hne : L.v j ≠ L.v k := fun h => hjk (hS.TL_inj hj hk h)
      simp [(hS.TL_ne1 hj).symm, (hS.TL_ne1 hk).symm, hne])
    (by
      have hkj : ¬ P.lt (L.v k) (L.v j) := fun h =>
        hS.TL_ne1 hk ((hS.TL_lt_iff hj (hS.TL_mem hk)).1 h)
      simp [hS.nlt1 (hS.TL_mem hj), hS.nlt1 (hS.TL_mem hk), hkj])

/-! ### The statements -/

theorem S45.pf2_eq : P.pf (L.v 2) = P.prec (L.v 2) (L.v 1) := by
  rw [P.pf_of_min hS.min2]
  unfold prec
  apply P.Pr_congr
  intro l hl
  obtain ⟨x, y, rest, rfl, hx, hxy, -⟩ := hS.shape hl
  have hne := hS.v12_ne
  rw [s45_rk_cons2, s45_rk_cons2]
  rcases hx with rfl | rfl
  · simp only [List.head?_cons, Option.some.injEq, ite_eq_right hne]
    have := rk_pos rest (L.v 2)
    constructor
    · intro h; exact absurd h hne
    · intro h; split_ifs at h <;> omega
  · simp only [List.head?_cons, ite_eq_right hne.symm, true_iff]
    split_ifs <;> omega

theorem S45.t_le : P.pf (L.v 2) ≤ 6141/20000 := by
  rw [hS.pf2_eq]
  exact L.minority I hS.hHQ le_rfl (by norm_num) hS.hn

theorem S45.pf1_eq : P.pf (L.v 1) = 1 - P.pf (L.v 2) := by
  rw [P.pf_of_min hS.min1, P.pf_of_min hS.min2, ← P.Pr_compl]
  apply P.Pr_congr
  intro l hl
  obtain ⟨x, y, rest, rfl, hx, -⟩ := hS.shape hl
  have hne := hS.v12_ne
  rcases hx with rfl | rfl
  · simp [hne]
  · simp [hne.symm]

theorem S45.Pr_one : P.Pr (fun l => [L.v 1] <+: l) = 1 - P.pf (L.v 2) := by
  rw [← hS.pf1_eq, P.pf_of_min hS.min1]
  apply P.Pr_congr
  intro l hl
  obtain ⟨x, y, rest, rfl, -⟩ := hS.shape hl
  simp only [List.cons_prefix_cons, List.nil_prefix, and_true, List.head?_cons,
    Option.some.injEq]
  exact eq_comm

theorem S45.r_eq : P.r12 L = P.Pr (fun l => [L.v 2, L.v 1] <+: l) :=
  P.Pr_prefix_eq hS.seg12 hS.seg21 (by ext x; simp [or_comm])

theorem S45.r_le : P.r12 L ≤ P.pf (L.v 2) := by
  rw [hS.r_eq, P.pf_of_min hS.min2]
  apply P.Pr_mono
  intro l _ h
  obtain ⟨t, rfl⟩ := h
  simp

theorem S45.pi1_ge (J : Finset α) (hJ : P.IsIdeal J) (h1 : L.v 1 ∉ J) :
    1 - P.pf (L.v 2) ≤ P.pi (L.v 1) J := by
  have h := (I.bc152 P ∅ J (L.v 1) ⟨Finset.empty_subset _, by simp⟩ hJ (Finset.empty_subset _)
    hS.mem1 h1 (by rw [P.s45_below_eq_empty hS.min1])).1
  rwa [P.pi_empty, ← P.pf_of_min hS.min1, hS.pf1_eq] at h

theorem S45.r_ge : (1 - P.pf (L.v 2)) * P.pf (L.v 2) ≤ P.r12 L := by
  have happ := P.Pr_prefix_append hS.seg1 hS.mem2 (by simp [hS.v12_ne.symm])
    (by rw [P.s45_below_eq_empty hS.min2]; exact Finset.empty_subset _)
  have hpi := (I.bc152 P ∅ [L.v 1].toFinset (L.v 2) ⟨Finset.empty_subset _, by simp⟩
    hS.seg1.1 (Finset.empty_subset _) hS.mem2 (by simp [hS.v12_ne.symm])
    (by rw [P.s45_below_eq_empty hS.min2])).1
  rw [P.pi_empty, ← P.pf_of_min hS.min2] at hpi
  have hr : P.r12 L = P.Pr (fun l => [L.v 1] ++ [L.v 2] <+: l) := rfl
  rw [hr, happ, hS.Pr_one]
  have := hS.t_le
  exact mul_le_mul_of_nonneg_left hpi (by linarith)

theorem S45.E_eq : P.Pr (fun l => 3 ≤ rk l (L.v 1)) = P.pf (L.v 2) - P.r12 L := by
  have h1 : P.Pr (fun l => l.head? = some (L.v 1)) = 1 - P.pf (L.v 2) := by
    rw [← P.pf_of_min hS.min1, hS.pf1_eq]
  have hne := hS.v12_ne
  have hsplit : P.Pr (fun l => (l.head? = some (L.v 1) ∨ [L.v 2, L.v 1] <+: l) ∨
      3 ≤ rk l (L.v 1)) = 1 := by
    rw [← P.Pr_true]
    apply P.Pr_congr
    intro l hl
    obtain ⟨x, y, rest, rfl, hx, hxy, -⟩ := hS.shape hl
    simp only [List.head?_cons, Option.some.injEq, List.cons_prefix_cons, List.nil_prefix,
      and_true, iff_true, s45_rk_cons2]
    have := rk_pos rest (L.v 1)
    rcases hx with rfl | rfl
    · left; left; rfl
    · by_cases hy : y = L.v 1
      · left; right; exact ⟨rfl, hy.symm⟩
      · right; rw [ite_eq_right hne.symm, ite_eq_right hy]; omega
  have hd1 : ∀ l ∈ P.ext, ¬ (l.head? = some (L.v 1) ∧ [L.v 2, L.v 1] <+: l) := by
    intro l hl ⟨h1, h2⟩
    obtain ⟨t, rfl⟩ := h2
    simp [hne.symm] at h1
  have hd2 : ∀ l ∈ P.ext, ¬ ((l.head? = some (L.v 1) ∨ [L.v 2, L.v 1] <+: l) ∧
      3 ≤ rk l (L.v 1)) := by
    intro l hl ⟨h1, h2⟩
    obtain ⟨x, y, rest, rfl, hx, hxy, -⟩ := hS.shape hl
    simp only [List.head?_cons, Option.some.injEq, List.cons_prefix_cons, List.nil_prefix,
      and_true, s45_rk_cons2] at h1 h2
    rcases h1 with rfl | ⟨rfl, rfl⟩
    · rw [ite_eq_left rfl] at h2; omega
    · rw [ite_eq_right hne.symm, ite_eq_left rfl] at h2; omega
  rw [P.Pr_or hd2, P.Pr_or hd1, h1, ← hS.r_eq] at hsplit
  linarith

/-- The waiting step for label 1: `Pr(k + 1 < f(1)) ≤ t Pr(k < f(1))`. -/
theorem S45.g_rec (k : ℕ) :
    P.Pr (fun l => k + 1 < rk l (L.v 1)) ≤ P.pf (L.v 2) * P.Pr (fun l => k < rk l (L.v 1)) := by
  have m1 := hS.mem1
  have hsplit := P.Pr_and_add_and_not (fun l => k < rk l (L.v 1)) (fun l => k + 1 < rk l (L.v 1))
  have e1 : P.Pr (fun l => k < rk l (L.v 1) ∧ k + 1 < rk l (L.v 1)) =
      P.Pr (fun l => k + 1 < rk l (L.v 1)) :=
    P.Pr_congr (fun l _ => ⟨fun h => h.2, fun h => ⟨by omega, h⟩⟩)
  have key : (1 - P.pf (L.v 2)) * P.Pr (fun l => k < rk l (L.v 1)) ≤
      P.Pr (fun l => k < rk l (L.v 1) ∧ ¬ k + 1 < rk l (L.v 1)) := by
    rw [P.Pr_eq_sum, P.Pr_eq_sum, ← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ P.e_pos_real.le
    let G : List α → ℝ := fun u => if L.v 1 ∉ u then 1 else 0
    have hnext := P.sum_next k (L.v 1) G
    have hmem : ∀ l ∈ P.ext, (L.v 1 ∉ l.take k ↔ k < rk l (L.v 1)) := by
      intro l hl
      have hl1 : L.v 1 ∈ l := ((P.mem_ext.1 hl).2.1 _).2 m1
      rw [List.mem_take_iff_idxOf_lt hl1]
      unfold rk
      omega
    calc _ = ∑ l ∈ P.ext, G (l.take k) * (1 - P.pf (L.v 2)) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro l hl
          simp only [G, hmem l hl]
          split_ifs <;> ring
      _ ≤ ∑ l ∈ P.ext, G (l.take k) *
            (if L.v 1 ∉ l.take k ∧ P.below (L.v 1) ⊆ (l.take k).toFinset ∧ L.v 1 ∈ P.S
              then P.pi (L.v 1) (l.take k).toFinset else 0) := by
          apply Finset.sum_le_sum
          intro l hl
          by_cases hin : L.v 1 ∈ l.take k
          · simp [G, hin]
          · have hcond : L.v 1 ∉ l.take k ∧ P.below (L.v 1) ⊆ (l.take k).toFinset ∧
                L.v 1 ∈ P.S :=
              ⟨hin, by rw [P.s45_below_eq_empty hS.min1]; exact Finset.empty_subset _, m1⟩
            rw [ite_eq_left hcond]
            simp only [G, ite_eq_left hin, one_mul]
            exact hS.pi1_ge _ (P.s45_take_isIdeal hl k) (by simpa using hin)
      _ = ∑ l ∈ P.ext, G (l.take k) * (if l[k]? = some (L.v 1) then 1 else 0) := hnext.symm
      _ = _ := by
          apply Finset.sum_congr rfl
          intro l hl
          simp only [G, hmem l hl, ← P.s45_rk_eq_iff hl m1]
          split_ifs <;> first | (exfalso; omega) | norm_num
  linarith

/-- (15). -/
theorem S45.eq15 :
    P.h (L.v 1) ≤ 1 + P.pf (L.v 2) + (P.pf (L.v 2) - P.r12 L) / (1 - P.pf (L.v 2)) ∧
    P.h (L.v 1) ≤ 1 / (1 - P.pf (L.v 2)) ∧
    1 + P.pf (L.v 2) ≤ P.h (L.v 1) ∧
    4 - 3 * P.pf (L.v 2) - 3 * P.r12 L ≤ P.h (L.v 2) := by
  have m1 := hS.mem1
  have hne := hS.v12_ne
  have ht := hS.t_le
  have ht0 : 0 ≤ P.pf (L.v 2) := P.Pr_nonneg _
  have hr := hS.r_le
  have hs : 0 < 1 - P.pf (L.v 2) := by linarith
  set n := P.S.card with hn_def
  set g : ℕ → ℝ := fun k => P.Pr (fun l => k < rk l (L.v 1)) with hg
  have hh1 : P.h (L.v 1) = ∑ k ∈ Finset.range n, g k := P.s45_h_eq_sum m1
  have g0 : g 0 = 1 := by
    simp only [hg]
    rw [← P.Pr_true]
    exact P.Pr_congr (fun l _ => ⟨fun _ => trivial, fun _ => by
      have := rk_pos l (L.v 1); omega⟩)
  have g1 : g 1 = P.pf (L.v 2) := by
    simp only [hg]
    rw [P.pf_of_min hS.min2]
    apply P.Pr_congr
    intro l hl
    obtain ⟨x, y, rest, rfl, hx, hxy, -⟩ := hS.shape hl
    rw [s45_rk_cons2]
    have := rk_pos rest (L.v 1)
    rcases hx with rfl | rfl
    · simp [hne]
    · simp only [List.head?_cons, iff_true]
      rw [ite_eq_right hne.symm]
      split_ifs <;> omega
  have g2 : g 2 = P.pf (L.v 2) - P.r12 L := hS.E_eq
  have gn : ∀ m, n ≤ m → g m = 0 := by
    intro m hm
    simp only [hg]
    rw [← P.Pr_false]
    exact P.Pr_congr (fun l hl => ⟨fun h => by have := P.rk_le hl m1; omega, fun h => h.elim⟩)
  have grec : ∀ k, g (k + 1) ≤ P.pf (L.v 2) * g k := fun k => hS.g_rec k
  have T1 : ∑ k ∈ Finset.range n, g (k + 1) = ∑ k ∈ Finset.range n, g k - g 0 + g n :=
    s45_sum_shift g n
  have T2 : ∑ k ∈ Finset.range n, g (k + 2) =
      ∑ k ∈ Finset.range n, g (k + 1) - g 1 + g (n + 1) :=
    s45_sum_shift (fun k => g (k + 1)) n
  have T3 : ∑ k ∈ Finset.range n, g (k + 3) =
      ∑ k ∈ Finset.range n, g (k + 2) - g 2 + g (n + 2) :=
    s45_sum_shift (fun k => g (k + 2)) n
  have R1 : ∑ k ∈ Finset.range n, g (k + 1) ≤ P.pf (L.v 2) * ∑ k ∈ Finset.range n, g k := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun k _ => grec k)
  have R3 : ∑ k ∈ Finset.range n, g (k + 3) ≤
      P.pf (L.v 2) * ∑ k ∈ Finset.range n, g (k + 2) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun k _ => grec (k + 2))
  have S2nn : 0 ≤ ∑ k ∈ Finset.range n, g (k + 2) :=
    Finset.sum_nonneg (fun k _ => P.Pr_nonneg _)
  rw [gn n le_rfl] at T1
  rw [gn (n + 1) (by omega)] at T2
  rw [gn (n + 2) (by omega)] at T3
  have hS2 : ∑ k ∈ Finset.range n, g (k + 2) ≤ (P.pf (L.v 2) - P.r12 L) / (1 - P.pf (L.v 2)) := by
    rw [le_div_iff₀ hs]
    nlinarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hh1]
    linarith
  · rw [hh1, le_div_iff₀ hs]
    nlinarith
  · rw [hh1]
    linarith
  · have e1 : P.Pr (fun l => rk l (L.v 2) = 1) = P.pf (L.v 2) := by
      rw [P.pf_of_min hS.min2]
      apply P.Pr_congr
      intro l hl
      obtain ⟨x, y, rest, rfl, hx, hxy, -⟩ := hS.shape hl
      rw [s45_rk_cons2]
      have := rk_pos rest (L.v 2)
      rcases hx with rfl | rfl
      · simp only [List.head?_cons, Option.some.injEq, ite_eq_right hne]
        constructor
        · intro h
          split_ifs at h <;> omega
        · intro h
          exact absurd h hne
      · simp
    have e2 : P.Pr (fun l => rk l (L.v 2) = 2) = P.r12 L := by
      unfold r12
      apply P.Pr_congr
      intro l hl
      obtain ⟨x, y, rest, rfl, hx, hxy, -⟩ := hS.shape hl
      rw [s45_rk_cons2]
      simp only [List.cons_prefix_cons, List.nil_prefix, and_true]
      have := rk_pos rest (L.v 2)
      rcases hx with rfl | rfl
      · rw [ite_eq_right hne]
        constructor
        · intro h
          split_ifs at h with hy
          · exact ⟨rfl, hy.symm⟩
          · omega
        · rintro ⟨-, rfl⟩
          rw [ite_eq_left rfl]
      · rw [ite_eq_left rfl]
        constructor
        · intro h
          omega
        · rintro ⟨h, -⟩
          exact absurd h hne
    have e3 : P.Pr (fun l => rk l (L.v 2) = 3) ≤ P.Pr (fun l => rk l (L.v 2) = 2) :=
      P.min_rank_antitone hS.min2 2 (by norm_num)
    have hX : P.Ex (fun l => (4:ℝ) - 3 * (if rk l (L.v 2) = 1 then 1 else 0)
        - 2 * (if rk l (L.v 2) = 2 then 1 else 0) - (if rk l (L.v 2) = 3 then 1 else 0)) ≤
        P.h (L.v 2) := by
      apply P.Ex_mono
      intro l _
      show (4:ℝ) - 3 * (if rk l (L.v 2) = 1 then 1 else 0)
        - 2 * (if rk l (L.v 2) = 2 then 1 else 0) - (if rk l (L.v 2) = 3 then 1 else 0) ≤
        (rk l (L.v 2) : ℝ)
      have hpos := rk_pos l (L.v 2)
      generalize rk l (L.v 2) = m at hpos ⊢
      rcases Nat.lt_or_ge m 4 with h | h
      · interval_cases m <;> norm_num
      · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
        have : (4:ℝ) ≤ m := by exact_mod_cast h
        linarith
    rw [P.Ex_sub, P.Ex_sub, P.Ex_sub, P.Ex_const, P.Ex_const_mul, P.Ex_const_mul, P.s45_Ex_ind,
      P.s45_Ex_ind, P.s45_Ex_ind] at hX
    linarith

/-- (16), first part. -/
theorem S45.sum_a : ∑ i ∈ P.TL L, P.a1 L (L.v i) = 1 - P.pf (L.v 2) - P.r12 L := by
  have hdisj : ∀ l ∈ P.ext, ∀ i ∈ P.TL L, ∀ j ∈ P.TL L,
      [L.v 1, L.v i] <+: l → [L.v 1, L.v j] <+: l → i = j := by
    intro l _ i hi j hj h1 h2
    obtain ⟨t, rfl⟩ := h1
    simp only [List.cons_append, List.nil_append, List.cons_prefix_cons, List.nil_prefix,
      and_true, true_and] at h2
    exact hS.TL_inj hi hj h2.symm
  have hsum := P.s45_Pr_sum_disj (P.TL L) (fun i l => [L.v 1, L.v i] <+: l) hdisj
  unfold a1
  rw [hsum]
  have hd : ∀ l ∈ P.ext, ¬ ([L.v 1, L.v 2] <+: l ∧ ∃ i ∈ P.TL L, [L.v 1, L.v i] <+: l) := by
    intro l _ ⟨h1, i, hi, h2⟩
    obtain ⟨t, rfl⟩ := h1
    simp only [List.cons_append, List.nil_append, List.cons_prefix_cons, List.nil_prefix,
      and_true, true_and] at h2
    exact hS.TL_ne2 hi h2
  have hcov : P.Pr (fun l => l.head? = some (L.v 1)) =
      P.Pr (fun l => [L.v 1, L.v 2] <+: l ∨ ∃ i ∈ P.TL L, [L.v 1, L.v i] <+: l) := by
    apply P.Pr_congr
    intro l hl
    obtain ⟨x, y, rest, rfl, -, hxy, hy, hby⟩ := hS.shape hl
    simp only [List.head?_cons, Option.some.injEq, List.cons_prefix_cons, List.nil_prefix,
      and_true]
    constructor
    · rintro rfl
      obtain ⟨j, hj1, hj2, rfl⟩ := L.surj y hy
      rcases Finset.subset_singleton_iff.1 hby with h0 | h1
      · have hmin : P.IsMin (L.v j) := ⟨hy, fun z hz hzy => by
          have : z ∈ P.below (L.v j) := Finset.mem_filter.2 ⟨hz, hzy⟩
          rw [h0] at this
          simp at this⟩
        rcases (hS.hmin _).1 hmin with h | h
        · exact absurd h.symm hxy
        · exact Or.inl ⟨rfl, h.symm⟩
      · exact Or.inr ⟨j, Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨hj1, hj2⟩, h1⟩, rfl, rfl⟩
    · rintro (⟨h, -⟩ | ⟨i, -, h, -⟩) <;> exact h.symm
  rw [P.Pr_or hd, ← P.pf_of_min hS.min1, hS.pf1_eq] at hcov
  unfold r12
  linarith

/-- (16), second part. -/
theorem S45.a_le {i : ℕ} (hi : i ∈ P.TL L) :
    P.a1 L (L.v i) ≤ P.prec (L.v i) (L.v 2) ∧ P.a1 L (L.v i) ≤ 6141/20000 := by
  have h3 := hS.TL_ge3 hi
  have h1 : P.a1 L (L.v i) ≤ P.prec (L.v i) (L.v 2) := by
    unfold a1 prec
    apply P.Pr_mono
    intro l _ h
    obtain ⟨t, rfl⟩ := h
    show rk (L.v 1 :: L.v i :: t) (L.v i) < rk (L.v 1 :: L.v i :: t) (L.v 2)
    rw [s45_rk_cons2, s45_rk_cons2, ite_eq_right (hS.TL_ne1 hi).symm,
      ite_eq_left (rfl : L.v i = L.v i), ite_eq_right hS.v12_ne, ite_eq_right (hS.TL_ne2 hi)]
    have := rk_pos t (L.v 2)
    omega
  exact ⟨h1, h1.trans (L.minority I hS.hHQ (by norm_num) (by omega) h3.2)⟩

theorem S45.c_eq {i : ℕ} (hi : i ∈ P.TL L) :
    P.c12 L (L.v i) = P.Pr (fun l => [L.v 2, L.v 1, L.v i] <+: l) ∧
    P.c12 L (L.v i) = P.Pr (fun l => [L.v 1, L.v i, L.v 2] <+: l) :=
  ⟨P.Pr_prefix_eq (hS.seg12i hi) (hS.seg21i hi) (by ext x; simp; tauto),
    P.Pr_prefix_eq (hS.seg12i hi) (hS.seg1i2 hi) (by ext x; simp; tauto)⟩

/-- For `i ∈ TL`, `p_i` is the probability that `i` comes right after `1`. -/
theorem S45.pf_T {i : ℕ} (hi : i ∈ P.TL L) :
    P.pf (L.v i) = P.Pr (fun l => rk l (L.v i) = rk l (L.v 1) + 1) := by
  unfold pf T
  rw [hS.TL_below hi]
  simp only [Finset.sup_singleton]

/-- `p_i ≤ h_1 π_i({1})`: the element `i` is available after the random ideal at `1`. -/
theorem S45.pf_le {i : ℕ} (hi : i ∈ P.TL L) :
    P.pf (L.v i) ≤ P.h (L.v 1) * P.pi (L.v i) [L.v 1].toFinset := by
  have m1 := hS.mem1
  have mi := hS.TL_mem hi
  have hπ0 : 0 ≤ P.pi (L.v i) [L.v 1].toFinset := P.s45_pi_nonneg _ _
  let G : ℕ → List α → ℝ := fun _ u => if u.getLast? = some (L.v 1) then 1 else 0
  have hG : ∀ l ∈ P.ext, ∀ k, k ≤ P.S.card →
      G k (l.take k) = if rk l (L.v 1) = k then 1 else 0 := by
    intro l hl k hk
    simp only [G, P.s45_getLast_take_iff hl m1 hk]
  rw [hS.pf_T hi, P.Pr_eq_sum]
  unfold h Ex
  rw [div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ P.e_pos_real.le
  rw [Finset.sum_mul]
  calc _ = ∑ l ∈ P.ext, ∑ k ∈ Finset.range (P.S.card + 1),
          G k (l.take k) * (if l[k]? = some (L.v i) then 1 else 0) := by
        apply Finset.sum_congr rfl
        intro l hl
        have hr1 := P.rk_le hl m1
        rw [Finset.sum_eq_single_of_mem (rk l (L.v 1)) (Finset.mem_range.2 (by omega))]
        · rw [hG l hl _ hr1, ite_eq_left rfl, one_mul]
          have hiff := P.s45_rk_eq_iff hl mi (rk l (L.v 1))
          by_cases hA : rk l (L.v i) = rk l (L.v 1) + 1
          · rw [ite_eq_left hA, ite_eq_left (hiff.1 hA)]
          · rw [ite_eq_right hA, ite_eq_right (fun h => hA (hiff.2 h))]
        · intro k hk hne
          rw [hG l hl k (by have := Finset.mem_range.1 hk; omega), ite_eq_right (Ne.symm hne),
            zero_mul]
    _ = ∑ k ∈ Finset.range (P.S.card + 1), ∑ l ∈ P.ext,
          G k (l.take k) * (if l[k]? = some (L.v i) then 1 else 0) := Finset.sum_comm
    _ = ∑ k ∈ Finset.range (P.S.card + 1), ∑ l ∈ P.ext,
          G k (l.take k) * (if L.v i ∉ l.take k ∧ P.below (L.v i) ⊆ (l.take k).toFinset ∧
            L.v i ∈ P.S then P.pi (L.v i) (l.take k).toFinset else 0) := by
        apply Finset.sum_congr rfl
        intro k _
        exact P.sum_next k (L.v i) (G k)
    _ ≤ ∑ k ∈ Finset.range (P.S.card + 1), ∑ l ∈ P.ext,
          G k (l.take k) * ((k : ℝ) * P.pi (L.v i) [L.v 1].toFinset) := by
        apply Finset.sum_le_sum
        intro k hk
        apply Finset.sum_le_sum
        intro l hl
        have hkn : k ≤ P.S.card := by have := Finset.mem_range.1 hk; omega
        rw [hG l hl k hkn]
        split_ifs with h1 h2
        · rw [one_mul, one_mul]
          obtain ⟨hni, -, -⟩ := h2
          have hext := P.mem_ext.1 hl
          have hlen := hext.length
          have hk1 : 1 ≤ k := by have := rk_pos l (L.v 1); omega
          have hl1 : L.v 1 ∈ l := (hext.2.1 _).2 m1
          have hv1 : L.v 1 ∈ (l.take k).toFinset := by
            rw [List.mem_toFinset, List.mem_take_iff_idxOf_lt hl1]
            unfold rk at h1
            omega
          have hbc := (I.bc152 P [L.v 1].toFinset (l.take k).toFinset (L.v i) hS.seg1.1
            (P.s45_take_isIdeal hl k) (by simpa using hv1) mi (by simpa using hni)
            (by rw [hS.TL_below hi]; simp)).2
          have hnd : (l.take k).Nodup := hext.1.sublist (List.take_sublist k l)
          have hc1 : (l.take k).toFinset.card = k := by
            rw [List.toFinset_card_of_nodup hnd, List.length_take, min_eq_left (by omega)]
          have hsd : (l.take k).toFinset \ [L.v 1].toFinset = (l.take k).toFinset.erase (L.v 1) := by
            rw [← Finset.sdiff_singleton_eq_erase]
            simp
          have hcard : ((((l.take k).toFinset \ [L.v 1].toFinset).card : ℕ) : ℝ) = (k : ℝ) - 1 := by
            rw [hsd, Finset.card_erase_of_mem hv1, hc1, Nat.cast_sub hk1]
            simp
          rw [hcard] at hbc
          linarith
        · rw [one_mul, one_mul]
          positivity
        · simp
        · simp
    _ = ∑ l ∈ P.ext, ∑ k ∈ Finset.range (P.S.card + 1),
          G k (l.take k) * ((k : ℝ) * P.pi (L.v i) [L.v 1].toFinset) := Finset.sum_comm
    _ = _ := by
        apply Finset.sum_congr rfl
        intro l hl
        have hr1 := P.rk_le hl m1
        rw [Finset.sum_eq_single_of_mem (rk l (L.v 1)) (Finset.mem_range.2 (by omega))]
        · rw [hG l hl _ hr1, ite_eq_left rfl, one_mul]
        · intro k hk hne
          rw [hG l hl k (by have := Finset.mem_range.1 hk; omega), ite_eq_right (Ne.symm hne),
            zero_mul]

/-- (17) and `c_i / r ≥ a_i / s`. -/
theorem S45.eq17 {i : ℕ} (hi : i ∈ P.TL L) :
    (1 - P.pf (L.v 2)) ^ 2 * P.pf (L.v i) ≤ P.a1 L (L.v i) ∧
    P.r12 L * (1 - P.pf (L.v 2)) * P.pf (L.v i) ≤ P.c12 L (L.v i) ∧
    P.r12 L * P.a1 L (L.v i) ≤ (1 - P.pf (L.v 2)) * P.c12 L (L.v i) := by
  have mi := hS.TL_mem hi
  have ht := hS.t_le
  have ht0 : 0 ≤ P.pf (L.v 2) := P.Pr_nonneg _
  have hs : 0 < 1 - P.pf (L.v 2) := by linarith
  have hr0 : 0 ≤ P.r12 L := P.Pr_nonneg _
  have hb1 : P.below (L.v i) ⊆ [L.v 1].toFinset := by rw [hS.TL_below hi]; simp
  have ha : P.a1 L (L.v i) = (1 - P.pf (L.v 2)) * P.pi (L.v i) [L.v 1].toFinset := by
    rw [← hS.Pr_one]
    exact P.Pr_prefix_append hS.seg1 mi (by simp [hS.TL_ne1 hi]) hb1
  have hc : P.c12 L (L.v i) = P.r12 L * P.pi (L.v i) [L.v 1, L.v 2].toFinset :=
    P.Pr_prefix_append hS.seg12 mi (by simp [hS.TL_ne1 hi, hS.TL_ne2 hi])
      (by rw [hS.TL_below hi]; simp)
  have hπ : P.pi (L.v i) [L.v 1].toFinset ≤ P.pi (L.v i) [L.v 1, L.v 2].toFinset :=
    (I.bc152 P _ _ (L.v i) hS.seg1.1 hS.seg12.1 (by simp) mi
      (by simp [hS.TL_ne1 hi, hS.TL_ne2 hi]) hb1).1
  have hπ0 : 0 ≤ P.pi (L.v i) [L.v 1].toFinset := P.s45_pi_nonneg _ _
  have hp := hS.pf_le hi
  have hh := hS.eq15.2.1
  rw [le_div_iff₀ hs] at hh
  have hA : (1 - P.pf (L.v 2)) ^ 2 * P.pf (L.v i) ≤ P.a1 L (L.v i) := by
    rw [ha]
    calc (1 - P.pf (L.v 2)) ^ 2 * P.pf (L.v i)
        ≤ (1 - P.pf (L.v 2)) ^ 2 * (P.h (L.v 1) * P.pi (L.v i) [L.v 1].toFinset) :=
          mul_le_mul_of_nonneg_left hp (by positivity)
      _ = (1 - P.pf (L.v 2)) * (P.h (L.v 1) * (1 - P.pf (L.v 2))) *
            P.pi (L.v i) [L.v 1].toFinset := by ring
      _ ≤ (1 - P.pf (L.v 2)) * 1 * P.pi (L.v i) [L.v 1].toFinset := by gcongr
      _ = (1 - P.pf (L.v 2)) * P.pi (L.v i) [L.v 1].toFinset := by ring
  have hC : P.r12 L * P.a1 L (L.v i) ≤ (1 - P.pf (L.v 2)) * P.c12 L (L.v i) := by
    rw [ha, hc]
    calc P.r12 L * ((1 - P.pf (L.v 2)) * P.pi (L.v i) [L.v 1].toFinset)
        = (P.r12 L * (1 - P.pf (L.v 2))) * P.pi (L.v i) [L.v 1].toFinset := by ring
      _ ≤ (P.r12 L * (1 - P.pf (L.v 2))) * P.pi (L.v i) [L.v 1, L.v 2].toFinset :=
          mul_le_mul_of_nonneg_left hπ (by positivity)
      _ = (1 - P.pf (L.v 2)) * (P.r12 L * P.pi (L.v i) [L.v 1, L.v 2].toFinset) := by ring
  refine ⟨hA, ?_, hC⟩
  have key : (P.r12 L * (1 - P.pf (L.v 2)) * P.pf (L.v i)) * (1 - P.pf (L.v 2)) ≤
      P.c12 L (L.v i) * (1 - P.pf (L.v 2)) := by
    calc (P.r12 L * (1 - P.pf (L.v 2)) * P.pf (L.v i)) * (1 - P.pf (L.v 2))
        = P.r12 L * ((1 - P.pf (L.v 2)) ^ 2 * P.pf (L.v i)) := by ring
      _ ≤ P.r12 L * P.a1 L (L.v i) := mul_le_mul_of_nonneg_left hA hr0
      _ ≤ (1 - P.pf (L.v 2)) * P.c12 L (L.v i) := hC
      _ = P.c12 L (L.v i) * (1 - P.pf (L.v 2)) := by ring
  exact le_of_mul_le_mul_right key hs

/-- Two elements of `TL` after `1`: `Pr(1jk) = Pr(1kj) ≥ a_j a_k / s`. -/
theorem S45.pair_jk {j k : ℕ} (hj : j ∈ P.TL L) (hk : k ∈ P.TL L) (hjk : j ≠ k) :
    P.Pr (fun l => [L.v 1, L.v j, L.v k] <+: l) = P.Pr (fun l => [L.v 1, L.v k, L.v j] <+: l) ∧
    P.a1 L (L.v j) * P.a1 L (L.v k) ≤
      (1 - P.pf (L.v 2)) * P.Pr (fun l => [L.v 1, L.v j, L.v k] <+: l) := by
  have mk := hS.TL_mem hk
  have hne : L.v j ≠ L.v k := fun h => hjk (hS.TL_inj hj hk h)
  refine ⟨P.Pr_prefix_eq (hS.seg1jk hj hk hjk) (hS.seg1jk hk hj (Ne.symm hjk)) (by
    ext x
    simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false]
    tauto), ?_⟩
  have ht := hS.t_le
  have hbk1 : P.below (L.v k) ⊆ [L.v 1].toFinset := by rw [hS.TL_below hk]; simp
  have hak : P.a1 L (L.v k) = (1 - P.pf (L.v 2)) * P.pi (L.v k) [L.v 1].toFinset := by
    rw [← hS.Pr_one]
    exact P.Pr_prefix_append hS.seg1 mk (by simp [hS.TL_ne1 hk]) hbk1
  have hjk' : P.Pr (fun l => [L.v 1, L.v j, L.v k] <+: l) =
      P.a1 L (L.v j) * P.pi (L.v k) [L.v 1, L.v j].toFinset :=
    P.Pr_prefix_append (hS.seg1i hj) mk (by simp [hS.TL_ne1 hk, hne.symm])
      (by rw [hS.TL_below hk]; simp)
  have hπ : P.pi (L.v k) [L.v 1].toFinset ≤ P.pi (L.v k) [L.v 1, L.v j].toFinset :=
    (I.bc152 P _ _ (L.v k) hS.seg1.1 (hS.seg1i hj).1 (by simp) mk
      (by simp [hS.TL_ne1 hk, hne.symm]) hbk1).1
  have haj0 : 0 ≤ P.a1 L (L.v j) := P.Pr_nonneg _
  rw [hak, hjk']
  calc P.a1 L (L.v j) * ((1 - P.pf (L.v 2)) * P.pi (L.v k) [L.v 1].toFinset)
      = (1 - P.pf (L.v 2)) * (P.a1 L (L.v j) * P.pi (L.v k) [L.v 1].toFinset) := by ring
    _ ≤ (1 - P.pf (L.v 2)) * (P.a1 L (L.v j) * P.pi (L.v k) [L.v 1, L.v j].toFinset) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hπ haj0) (by linarith)

/-- `|T| ≥ 2`. -/
theorem S45.TL_card : 2 ≤ (P.TL L).card := by
  by_contra hlt
  have hsum := hS.sum_a
  have hle : ∑ i ∈ P.TL L, P.a1 L (L.v i) ≤ (P.TL L).card * (6141/20000 : ℝ) := by
    have := Finset.sum_le_card_nsmul (P.TL L) (fun i => P.a1 L (L.v i)) (6141/20000)
      (fun i hi => (hS.a_le hi).2)
    simpa using this
  have hc : ((P.TL L).card : ℝ) ≤ 1 := by exact_mod_cast (by omega : (P.TL L).card ≤ 1)
  have ht := hS.t_le
  have hr := hS.r_le
  nlinarith

end

end FP

end OneThird
