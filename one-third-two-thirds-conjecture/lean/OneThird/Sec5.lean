import OneThird.Setup45

/-!
# Section 5: the third element of `T` has label `l ≥ 6`

Following §5 of the proof (Section 7 of the paper): with `x = l - 1`, `y = l`, display (24) is proved from
Bai–Chan Lemma 12.2 (ideal `{1}`), the insertion counts of `y` into `P - y`, the moment bound
for positive distances, Bai–Chan 6.3 for `y`, and Section 5.2 (the poset `P₀` obtained by
removing the relation `1 ≺ y`, and Bai–Chan 15.2 in `P₀` and in `P - y`).  The bounds (23) on
`h_x` use (20), (12), (3), (5) and (15).
-/

open Finset

namespace OneThird

open scoped Classical

variable {α : Type} [DecidableEq α]

namespace FP

/-! ### Generic helpers for Section 5 -/

theorem s5_rk_prefix2 {a b : α} {l : List α} (hab : a ≠ b) (h : [a, b] <+: l) :
    rk l a = 1 ∧ rk l b = 2 := by
  obtain ⟨t, rfl⟩ := h
  refine ⟨?_, ?_⟩
  · simp [rk]
  · simp [rk, List.idxOf_cons_ne _ hab]

theorem s5_rk_prefix3 {a b c : α} {l : List α} (hnd : l.Nodup) (h : [a, b, c] <+: l) :
    rk l a = 1 ∧ rk l b = 2 ∧ rk l c = 3 ∧ ∀ z, z ≠ a → z ≠ b → z ≠ c → 4 ≤ rk l z := by
  obtain ⟨t, rfl⟩ := h
  simp only [List.cons_append, List.nil_append, List.nodup_cons, List.mem_cons,
    not_or] at hnd
  obtain ⟨⟨hab, hac, -⟩, ⟨hbc, -⟩, -, -⟩ := hnd
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [rk]
  · simp [rk, List.idxOf_cons_ne _ hab]
  · simp [rk, List.idxOf_cons_ne _ hac, List.idxOf_cons_ne _ hbc]
  · intro z hza hzb hzc
    simp only [rk, List.cons_append, List.nil_append]
    rw [List.idxOf_cons_ne _ (Ne.symm hza), List.idxOf_cons_ne _ (Ne.symm hzb),
      List.idxOf_cons_ne _ (Ne.symm hzc)]
    omega

theorem s5_Pr_exists_le (P : FP α) {ι : Type} (s : Finset ι) (E : ι → List α → Prop) :
    P.Pr (fun l => ∃ m ∈ s, E m l) ≤ ∑ m ∈ s, P.Pr (E m) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.notMem_empty, false_and, exists_false, Finset.sum_empty]
    rw [P.Pr_false]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    calc P.Pr (fun l => ∃ m ∈ insert a s, E m l)
        = P.Pr (fun l => E a l ∨ ∃ m ∈ s, E m l) := by
          apply P.Pr_congr; intro l _; simp
      _ ≤ P.Pr (E a) + P.Pr (fun l => ∃ m ∈ s, E m l) := P.Pr_or_le _ _
      _ ≤ _ := by linarith

theorem s5_ext_congr {R R' : FP α} (hS : R.S = R'.S)
    (hlt : ∀ u ∈ R.S, ∀ w ∈ R.S, (R.lt u w ↔ R'.lt u w)) : R.ext = R'.ext := by
  ext l
  rw [R.mem_ext, R'.mem_ext]
  unfold IsExt
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, fun x => by rw [h2 x, hS], ?_⟩
    refine h3.imp_of_mem ?_
    intro u w hu hw huw hlt'
    exact huw ((hlt w ((h2 w).1 hw) u ((h2 u).1 hu)).2 hlt')
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, fun x => by rw [h2 x, hS], ?_⟩
    refine h3.imp_of_mem ?_
    intro u w hu hw huw hlt'
    have hw' : w ∈ R.S := by rw [hS]; exact (h2 w).1 hw
    have hu' : u ∈ R.S := by rw [hS]; exact (h2 u).1 hu
    exact huw ((hlt w hw' u hu').1 hlt')

theorem s5_Pr_of_ext {R R' : FP α} (h : R.ext = R'.ext) (E : List α → Prop) :
    R.Pr E = R'.Pr E := by
  unfold Pr cnt e
  rw [h]

theorem s5_e_of_ext {R R' : FP α} (h : R.ext = R'.ext) : R.e = R'.e := by
  unfold e
  rw [h]

theorem s5_e_sum (R : FP α) : (R.e : ℝ) = ∑ l ∈ R.ext, (1 : ℝ) := by
  rw [Finset.sum_const, nsmul_eq_mul, mul_one]
  rfl

theorem s5_Ex_ind (R : FP α) (E : List α → Prop) [DecidablePred E] :
    R.Ex (fun l => if E l then (1 : ℝ) else 0) = R.Pr E := by
  unfold Ex
  rw [R.Pr_eq_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro l _
  by_cases h : E l <;> simp [h]

theorem s5_below_min {R : FP α} {a : α} (ha : R.IsMin a) : R.below a = ∅ := by
  unfold below
  rw [Finset.filter_eq_empty_iff]
  intro z hz
  exact ha.2 z hz

/-- The first entry of an extension forms an ideal. -/
theorem s5_ideal_take1 (R : FP α) {l : List α} (hl : l ∈ R.ext) :
    R.IsIdeal (l.take 1).toFinset := by
  obtain ⟨hnd, hmem, hpw⟩ := R.mem_ext.1 hl
  rcases l with _ | ⟨b, t⟩
  · exact ⟨by simp, by simp⟩
  · have hb : b ∈ R.S := (hmem b).1 (by simp)
    refine ⟨by simpa using hb, ?_⟩
    intro c hc z hz hzc
    simp only [List.take_succ_cons, List.take_zero, List.toFinset_cons, List.toFinset_nil,
      insert_empty_eq, Finset.mem_singleton] at hc
    subst hc
    have hzl : z ∈ c :: t := (hmem z).2 hz
    rcases List.mem_cons.1 hzl with rfl | hzt
    · exact absurd hzc (R.irrefl _)
    · exact absurd hzc ((List.pairwise_cons.1 hpw).1 z hzt)

/-- In `R` with `a` minimal: `Pr(f(a) ≥ 3) ≤ (1 - Pr(a first))²` (from Bai–Chan 15.2). -/
theorem s5_third (I : Inputs) (R : FP α) {a : α} (ha : R.IsMin a) :
    R.Pr (fun l => 3 ≤ rk l a) ≤ (1 - R.Pr (fun l => l.head? = some a)) ^ 2 := by
  set s' := R.Pr (fun l => l.head? = some a) with hs'
  have hbelow := s5_below_min ha
  -- the event `f(a) = 2`
  have key := R.sum_next 1 a (fun u => if a ∈ u then 0 else 1)
  have hL : ∑ l ∈ R.ext, (if a ∈ l.take 1 then (0 : ℝ) else 1) *
      (if l[1]? = some a then 1 else 0) =
      R.Pr (fun l => a ∉ l.take 1 ∧ l[1]? = some a) * R.e := by
    rw [R.Pr_eq_sum, div_mul_cancel₀ _ (ne_of_gt R.e_pos_real)]
    apply Finset.sum_congr rfl
    intro l _
    by_cases h1 : a ∈ l.take 1 <;> by_cases h2 : l[1]? = some a <;> simp [h1, h2]
  have hR : s' * (R.Pr (fun l => a ∉ l.take 1) * R.e) ≤
      ∑ l ∈ R.ext, (if a ∈ l.take 1 then (0 : ℝ) else 1) *
        (if a ∉ l.take 1 ∧ R.below a ⊆ (l.take 1).toFinset ∧ a ∈ R.S
          then R.pi a (l.take 1).toFinset else 0) := by
    rw [R.Pr_eq_sum, div_mul_cancel₀ _ (ne_of_gt R.e_pos_real), Finset.mul_sum]
    apply Finset.sum_le_sum
    intro l hl
    by_cases h1 : a ∈ l.take 1
    · simp [h1]
    · have hc : a ∉ l.take 1 ∧ R.below a ⊆ (l.take 1).toFinset ∧ a ∈ R.S :=
        ⟨h1, by rw [hbelow]; exact Finset.empty_subset _, ha.1⟩
      rw [if_pos h1, if_neg h1, if_pos hc, one_mul, mul_one]
      have hK := s5_ideal_take1 R hl
      have h152 := (I.bc152 R ∅ (l.take 1).toFinset a ⟨Finset.empty_subset _, by simp⟩ hK
        (Finset.empty_subset _) ha.1 (by rw [List.mem_toFinset]; exact h1)
        (by rw [hbelow])).1
      rw [R.pi_empty] at h152
      exact h152
  rw [key] at hL
  have hN : s' * R.Pr (fun l => a ∉ l.take 1) ≤ R.Pr (fun l => a ∉ l.take 1 ∧ l[1]? = some a) := by
    have := hR.trans_eq hL
    rw [← mul_assoc] at this
    exact le_of_mul_le_mul_right this R.e_pos_real
  have hnot : R.Pr (fun l => a ∉ l.take 1) = 1 - s' := by
    rw [hs', ← R.Pr_compl]
    apply R.Pr_congr
    intro l _
    rcases l with _ | ⟨b, t⟩
    · simp
    · simp [eq_comm]
  rw [hnot] at hN
  -- partition
  have hpart : R.Pr (fun l => 3 ≤ rk l a) + R.Pr (fun l => a ∉ l.take 1 ∧ l[1]? = some a) ≤
      1 - s' := by
    rw [← R.Pr_compl]
    rw [← R.Pr_or]
    · apply R.Pr_mono
      intro l hl h
      rcases h with h | h
      · intro hh
        rcases l with _ | ⟨b, t⟩
        · simp at hh
        · simp only [List.head?_cons, Option.some.injEq] at hh
          subst hh
          simp [rk] at h
      · obtain ⟨h1, h2⟩ := h
        intro hh
        rcases l with _ | ⟨b, t⟩
        · simp at hh
        · simp only [List.head?_cons, Option.some.injEq] at hh
          subst hh
          simp at h1
    · intro l hl ⟨h1, h2, h3⟩
      rcases l with _ | ⟨b, t⟩
      · simp at h3
      · rcases t with _ | ⟨c, t⟩
        · simp at h3
        · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at h3
          subst h3
          have hb : b ≠ c := by intro hbc; apply h2; simp [hbc]
          simp [rk, List.idxOf_cons_ne _ hb] at h1
  nlinarith [R.Pr_nonneg (fun l => a ∉ l.take 1 ∧ l[1]? = some a),
    R.Pr_le_one (fun l => l.head? = some a)]


/-! ### Removing the single relation `a ≺ y` -/

/-- `P` with the single relation `a ≺ y` removed (valid when `D_y = {a}`). -/
def s5P0 (P : FP α) (a y : α) (hy : ∀ z ∈ P.S, P.lt z y → z = a) : FP α where
  S := P.S
  lt u w := u ∈ P.S ∧ w ∈ P.S ∧ P.lt u w ∧ ¬ (u = a ∧ w = y)
  irrefl u h := P.irrefl u h.2.2.1
  trans := by
    intro u v w h1 h2
    refine ⟨h1.1, h2.2.1, P.trans h1.2.2.1 h2.2.2.1, ?_⟩
    rintro ⟨hua, hwy⟩
    have h3 : P.lt v y := by rw [← hwy]; exact h2.2.2.1
    have hva : v = a := hy v h1.2.1 h3
    have h4 : P.lt u v := h1.2.2.1
    rw [hua, hva] at h4
    exact P.irrefl _ h4

/-- Section 5.2: `s' ≥ s - 1/μ`, i.e. `Pr(a first) ≤ Pr_{P-y}(a first) + p_y`. -/
theorem s5_first_P0 (I : Inputs) (P : FP α) {a y : α} (ha : P.IsMin a) (hy : y ∈ P.S)
    (hay : a ≠ y) (hby : P.below y = {a}) :
    P.Pr (fun l => l.head? = some a) ≤ (P.er y).Pr (fun l => l.head? = some a) + P.pf y := by
  have hyc : ∀ z ∈ P.S, P.lt z y → z = a := by
    intro z hz hzy
    have : z ∈ P.below y := Finset.mem_filter.2 ⟨hz, hzy⟩
    rw [hby] at this
    exact Finset.mem_singleton.1 this
  set P0 := s5P0 P a y hyc with hP0
  set Q := P.er y with hQ
  have hlt0 : ∀ u w, P0.lt u w ↔ (u ∈ P.S ∧ w ∈ P.S ∧ P.lt u w ∧ ¬ (u = a ∧ w = y)) :=
    fun u w => Iff.rfl
  have hextQ : (P0.er y).ext = Q.ext := by
    apply s5_ext_congr (R := P0.er y) (R' := Q) rfl
    intro u hu w hw
    have hu' := Finset.mem_erase.1 hu
    have hw' := Finset.mem_erase.1 hw
    show P0.lt u w ↔ P.lt u w
    rw [hlt0]
    exact ⟨fun h => h.2.2.1, fun h => ⟨hu'.2, hw'.2, h, fun h' => hw'.1 h'.2⟩⟩
  have hbelow0 : P0.below y = ∅ := by
    unfold below
    rw [Finset.filter_eq_empty_iff]
    intro z hz h
    exact h.2.2.2 ⟨hyc z hz h.2.2.1, rfl⟩
  have habove0 : P0.above y = P.above y := by
    unfold above
    apply Finset.filter_congr
    intro z hz
    exact ⟨fun h => h.2.2.1, fun h => ⟨hy, hz, h, fun h' => hay h'.1.symm⟩⟩
  have he0 : (P0.e : ℝ) = ∑ l' ∈ Q.ext, ((P.hi y l' : ℝ) + 1) := by
    rw [s5_e_sum P0, P0.sum_ext_insert (show y ∈ P0.S from hy) (fun _ => 1), hextQ]
    apply Finset.sum_congr rfl
    intro l' _
    have hlo : P0.lo y l' = 0 := by unfold lo; rw [hbelow0]; rfl
    have hhi : P0.hi y l' = P.hi y l' := by unfold hi; congr 1; rw [habove0]
    rw [hlo, hhi, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one]
    push_cast
    ring
  have he : (P.e : ℝ) = ∑ l' ∈ Q.ext, ((P.hi y l' : ℝ) + 1 - rk l' a) := by
    rw [s5_e_sum P, P.sum_ext_insert hy (fun _ => 1)]
    apply Finset.sum_congr rfl
    intro l' hl'
    have hlo : P.lo y l' = rk l' a := by unfold lo; rw [hby, Finset.sup_singleton]
    have hle := P.lo_le_hi hy hl'
    rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one, Nat.cast_sub (by omega), ← hlo]
    push_cast
    ring
  have hQh : ∑ l' ∈ Q.ext, (rk l' a : ℝ) = Q.h a * Q.e := by
    unfold FP.h Ex
    rw [div_mul_cancel₀ _ (ne_of_gt Q.e_pos_real)]
  have haQ : a ∈ Q.S := Finset.mem_erase.2 ⟨hay, ha.1⟩
  have hQmin : Q.IsMin a := ⟨haQ, fun z hz => ha.2 z (Finset.mem_of_mem_erase hz)⟩
  have hbc63 := I.bc63 Q a haQ
  rw [← Q.h_eq_w_of_min hQmin, Q.pf_of_min hQmin] at hbc63
  have hcnt : P0.cnt (fun l => l.head? = some a) = P.cnt (fun l => l.head? = some a) := by
    unfold cnt
    congr 1
    ext l
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hl, hh⟩
      refine ⟨?_, hh⟩
      obtain ⟨hnd, hmem, hpw⟩ := P0.mem_ext.1 hl
      apply P.mem_ext.2
      refine ⟨hnd, hmem, ?_⟩
      rcases l with _ | ⟨b, t⟩
      · simp at hh
      · simp only [List.head?_cons, Option.some.injEq] at hh
        rw [hh] at hpw hnd hmem ⊢
        rw [List.pairwise_cons] at hpw ⊢
        refine ⟨fun w hw => ha.2 w ((hmem w).1 (List.mem_cons_of_mem _ hw)), ?_⟩
        refine hpw.2.imp_of_mem ?_
        intro u w hu hw h1 h2
        apply h1
        refine ⟨(hmem w).1 (List.mem_cons_of_mem _ hw), (hmem u).1 (List.mem_cons_of_mem _ hu),
          h2, ?_⟩
        rintro ⟨hwa, -⟩
        rw [hwa] at hw
        exact (List.nodup_cons.1 hnd).1 hw
    · rintro ⟨hl, hh⟩
      refine ⟨?_, hh⟩
      obtain ⟨hnd, hmem, hpw⟩ := P.mem_ext.1 hl
      apply P0.mem_ext.2
      exact ⟨hnd, hmem, hpw.imp fun h1 h2 => h1 h2.2.2.1⟩
  have hP0min : P0.below a ⊆ ∅ := by
    intro z hz
    have h' := (Finset.mem_filter.1 hz).2
    exact absurd h'.2.2.1 (ha.2 z h'.1)
  have hidy : P0.IsIdeal {y} := by
    refine ⟨fun z hz => by rw [Finset.mem_singleton.1 hz]; exact hy, ?_⟩
    intro b hb z hz hzb
    rw [Finset.mem_singleton] at hb
    rw [hb] at hzb
    exact absurd ⟨hyc z hz hzb.2.2.1, rfl⟩ hzb.2.2.2
  have h152 := (I.bc152 P0 ∅ {y} a ⟨Finset.empty_subset _, by simp⟩ hidy
    (Finset.empty_subset _) ha.1 (by simpa using hay) hP0min).1
  rw [P0.pi_empty] at h152
  have hpiy : P0.pi a {y} = Q.Pr (fun l => l.head? = some a) := by
    unfold pi
    apply s5_Pr_of_ext
    apply s5_ext_congr (Finset.sdiff_singleton_eq_erase y P.S)
    intro u hu w hw
    have hw' := Finset.mem_sdiff.1 hw
    show P0.lt u w ↔ P.lt u w
    rw [hlt0]
    exact ⟨fun h => h.2.2.1, fun h => ⟨(Finset.mem_sdiff.1 hu).1, hw'.1, h,
      fun h' => hw'.2 (by rw [h'.2]; exact Finset.mem_singleton_self _)⟩⟩
  rw [hpiy] at h152
  have hsum : (P0.e : ℝ) = P.e + ∑ l' ∈ Q.ext, (rk l' a : ℝ) := by
    rw [he0, he, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro _ _
    ring
  have hcnt' : P0.Pr (fun l => l.head? = some a) * P0.e =
      P.Pr (fun l => l.head? = some a) * P.e := by
    unfold Pr
    rw [hcnt, div_mul_cancel₀ _ (ne_of_gt P0.e_pos_real),
      div_mul_cancel₀ _ (ne_of_gt P.e_pos_real)]
  have hePpos := P.e_pos_real
  have heQpos := Q.e_pos_real
  have hsQ := Q.Pr_nonneg (fun l => l.head? = some a)
  have hhQ : 0 ≤ Q.h a * Q.e := by rw [← hQh]; positivity
  have key : P.Pr (fun l => l.head? = some a) * P.e ≤
      Q.Pr (fun l => l.head? = some a) * P.e + Q.e := by
    calc P.Pr (fun l => l.head? = some a) * P.e
        = P0.Pr (fun l => l.head? = some a) * P0.e := hcnt'.symm
      _ ≤ Q.Pr (fun l => l.head? = some a) * P0.e :=
          mul_le_mul_of_nonneg_right h152 (Nat.cast_nonneg _)
      _ = Q.Pr (fun l => l.head? = some a) * P.e +
            (Q.h a * Q.Pr (fun l => l.head? = some a)) * Q.e := by
          rw [hsum, hQh]; ring
      _ ≤ Q.Pr (fun l => l.head? = some a) * P.e + Q.e := by
          nlinarith [mul_le_mul_of_nonneg_right hbc63 heQpos.le]
  rw [P.pf_eq hy, ← sub_le_iff_le_add', le_div_iff₀ hePpos]
  linarith

/-! ### Insertion of `y` -/

theorem s5_ins_le (P : FP α) {y : α} (hy : y ∈ P.S) (E G : List α → Prop) (k0 : List α → ℕ)
    (h : ∀ l' ∈ (P.er y).ext, ∀ k, P.lo y l' ≤ k → k ≤ P.hi y l' → E (l'.insertIdx k y) →
      k = k0 l' ∧ G l') :
    P.Pr E ≤ (P.er y).Pr G * P.pf y := by
  have he := P.e_pos_real
  have heQ := (P.er y).e_pos_real
  have hrhs : (P.er y).Pr G * P.pf y =
      (∑ l' ∈ (P.er y).ext, if G l' then (1 : ℝ) else 0) / P.e := by
    rw [P.pf_eq hy, (P.er y).Pr_eq_sum]
    field_simp
  rw [hrhs, P.Pr_eq_sum, P.sum_ext_insert hy]
  apply div_le_div_of_nonneg_right _ he.le
  apply Finset.sum_le_sum
  intro l' hl'
  by_cases hG : G l'
  · rw [if_pos hG]
    calc ∑ k ∈ Icc (P.lo y l') (P.hi y l'), (if E (l'.insertIdx k y) then (1 : ℝ) else 0)
        ≤ ∑ k ∈ Icc (P.lo y l') (P.hi y l'), (if k = k0 l' then (1 : ℝ) else 0) := by
          apply Finset.sum_le_sum
          intro k hk
          rw [Finset.mem_Icc] at hk
          by_cases hE : E (l'.insertIdx k y)
          · rw [if_pos hE, if_pos (h l' hl' k hk.1 hk.2 hE).1]
          · rw [if_neg hE]
            split_ifs <;> norm_num
      _ ≤ 1 := by
          rw [Finset.sum_ite_eq']
          split_ifs <;> norm_num
  · rw [if_neg hG]
    apply le_of_eq
    apply Finset.sum_eq_zero
    intro k hk
    rw [Finset.mem_Icc] at hk
    rw [if_neg (fun hE => hG (h l' hl' k hk.1 hk.2 hE).2)]

theorem s5_ins_ge (P : FP α) {y : α} (hy : y ∈ P.S) (E G : List α → Prop) (k0 : List α → ℕ)
    (h : ∀ l' ∈ (P.er y).ext, G l' →
      P.lo y l' ≤ k0 l' ∧ k0 l' ≤ P.hi y l' ∧ E (l'.insertIdx (k0 l') y)) :
    (P.er y).Pr G * P.pf y ≤ P.Pr E := by
  have he := P.e_pos_real
  have heQ := (P.er y).e_pos_real
  have hrhs : (P.er y).Pr G * P.pf y =
      (∑ l' ∈ (P.er y).ext, if G l' then (1 : ℝ) else 0) / P.e := by
    rw [P.pf_eq hy, (P.er y).Pr_eq_sum]
    field_simp
  rw [hrhs, P.Pr_eq_sum, P.sum_ext_insert hy]
  apply div_le_div_of_nonneg_right _ he.le
  apply Finset.sum_le_sum
  intro l' hl'
  by_cases hG : G l'
  · rw [if_pos hG]
    obtain ⟨h1, h2, h3⟩ := h l' hl' hG
    have hmem : k0 l' ∈ Icc (P.lo y l') (P.hi y l') := Finset.mem_Icc.2 ⟨h1, h2⟩
    calc (1 : ℝ) = if E (l'.insertIdx (k0 l') y) then 1 else 0 := by rw [if_pos h3]
      _ ≤ ∑ k ∈ Icc (P.lo y l') (P.hi y l'), (if E (l'.insertIdx k y) then (1 : ℝ) else 0) :=
          Finset.single_le_sum (f := fun k => if E (l'.insertIdx k y) then (1 : ℝ) else 0)
            (fun k _ => by split_ifs <;> norm_num) hmem
  · rw [if_neg hG]
    apply Finset.sum_nonneg
    intro k _
    split_ifs <;> norm_num

section Ins

variable (P : FP α) {a x y : α} (hy : y ∈ P.S) (hx : x ∈ P.S) (ha : a ∈ P.S)
  (hby : P.below y = {a}) (hxy : x ≠ y) (hxa : x ≠ a) (hay : a ≠ y)
include hy hx ha hby hxy hxa hay

theorem s5_er_facts {l' : List α} (hl' : l' ∈ (P.er y).ext) :
    y ∉ l' ∧ x ∈ l' ∧ a ∈ l' ∧ P.hi y l' ≤ l'.length ∧ P.lo y l' = rk l' a ∧
      rk l' x = l'.idxOf x + 1 ∧ rk l' a = l'.idxOf a + 1 ∧ rk l' a ≠ rk l' x := by
  have hm := ((P.er y).mem_ext.1 hl').2.1
  have hxQ : x ∈ (P.er y).S := Finset.mem_erase.2 ⟨hxy, hx⟩
  have haQ : a ∈ (P.er y).S := Finset.mem_erase.2 ⟨hay, ha⟩
  refine ⟨fun h => ?_, (hm x).2 hxQ, (hm a).2 haQ, P.hi_le_length l', ?_, rfl, rfl, ?_⟩
  · have := (hm y).1 h
    simp [er, restrict] at this
  · unfold lo; rw [hby, Finset.sup_singleton]
  · intro h
    exact hxa ((P.er y).rk_inj hl' haQ hxQ h).symm

/-- `Pr(f(y) = f(x) + 1) ≤ Pr_{P-y}(1 ◁ x) p_y`. -/
theorem s5_insF1 :
    P.Pr (fun l => rk l y = rk l x + 1) ≤
      (P.er y).Pr (fun l' => rk l' a < rk l' x) * P.pf y := by
  apply s5_ins_le P hy _ _ (fun l' => rk l' x)
  intro l' hl' k hk1 hk2 hE
  obtain ⟨hyl, hxl, hal, hlen, hlo, hrx, hra, hne⟩ := s5_er_facts P hy hx ha hby hxy hxa hay hl'
  have hk : k ≤ l'.length := le_trans hk2 hlen
  rw [rk_insertIdx_self hyl hk, rk_insertIdx_of_mem hyl hxl hk] at hE
  split_ifs at hE with hc
  · refine ⟨by omega, ?_⟩
    have : rk l' a ≤ rk l' x := by omega
    omega
  · omega

/-- `Pr_{P-y}(1 ◁ x) p_y ≤ Pr(1 ◁ x, f(y) = f(1) + 1)`. -/
theorem s5_insF2 :
    (P.er y).Pr (fun l' => rk l' a < rk l' x) * P.pf y ≤
      P.Pr (fun l => (rk l a < rk l x ∧ rk l a < rk l y) ∧ rk l y = rk l a + 1) := by
  apply s5_ins_ge P hy _ _ (fun l' => rk l' a)
  intro l' hl' hG
  obtain ⟨hyl, hxl, hal, hlen, hlo, hrx, hra, hne⟩ := s5_er_facts P hy hx ha hby hxy hxa hay hl'
  have hle := P.lo_le_hi hy hl'
  refine ⟨le_of_eq hlo, by omega, ?_⟩
  have hk : rk l' a ≤ l'.length := by omega
  rw [rk_insertIdx_self hyl hk, rk_insertIdx_of_mem hyl hxl hk, rk_insertIdx_of_mem hyl hal hk]
  split_ifs <;> omega

/-- Each positive distance `f(y) - f(x) = m` on `1 ◁ x ◁ y` has mass at most
`Pr(f(y) = f(x) + 1)`. -/
theorem s5_insF3 (m : ℕ) (hm : 1 ≤ m) :
    P.Pr (fun l => (rk l a < rk l x ∧ rk l x < rk l y) ∧ rk l y = rk l x + m) ≤
      P.Pr (fun l => rk l y = rk l x + 1) := by
  have h1 := s5_ins_le P hy (fun l => (rk l a < rk l x ∧ rk l x < rk l y) ∧ rk l y = rk l x + m)
    (fun l' => rk l' a < rk l' x ∧ rk l' x ≤ P.hi y l') (fun l' => rk l' x + m - 1) (by
      intro l' hl' k hk1 hk2 hE
      obtain ⟨hyl, hxl, hal, hlen, hlo, hrx, hra, hne⟩ :=
        s5_er_facts P hy hx ha hby hxy hxa hay hl'
      have hk : k ≤ l'.length := le_trans hk2 hlen
      try simp only at hE
      rw [rk_insertIdx_self hyl hk, rk_insertIdx_of_mem hyl hxl hk,
        rk_insertIdx_of_mem hyl hal hk] at hE
      split_ifs at hE <;> omega)
  have h2 := s5_ins_ge P hy (fun l => rk l y = rk l x + 1)
    (fun l' => rk l' a < rk l' x ∧ rk l' x ≤ P.hi y l') (fun l' => rk l' x) (by
      intro l' hl' hG
      obtain ⟨hyl, hxl, hal, hlen, hlo, hrx, hra, hne⟩ :=
        s5_er_facts P hy hx ha hby hxy hxa hay hl'
      refine ⟨by omega, hG.2, ?_⟩
      have hk : rk l' x ≤ l'.length := le_trans hG.2 hlen
      try simp only
      rw [rk_insertIdx_self hyl hk, rk_insertIdx_of_mem hyl hxl hk]
      split_ifs <;> omega)
  exact h1.trans h2

end Ins


/-! ### Elements whose only predecessor is `b` -/

theorem s5_T_single {P : FP α} {a b : α} (hb : P.below a = {b}) (l : List α) :
    P.T a l = rk l b := by
  unfold T
  rw [hb, Finset.sup_singleton]

theorem s5_w_single {P : FP α} {a b : α} (hb : P.below a = {b}) :
    P.w a = P.h a - P.h b := by
  unfold w FP.h
  rw [← P.Ex_sub]
  apply P.Ex_congr
  intro l _
  rw [s5_T_single hb]

theorem s5_ExT_single {P : FP α} {a b : α} (hb : P.below a = {b}) :
    P.Ex (fun l => (P.T a l : ℝ)) = P.h b := by
  unfold FP.h
  apply P.Ex_congr
  intro l _
  rw [s5_T_single hb]

theorem s5_TL {P : FP α} {L : P.Lab} {i : ℕ} (hi : i ∈ P.TL L) :
    (1 ≤ i ∧ i ≤ P.S.card) ∧ P.below (L.v i) = {L.v 1} := by
  unfold TL at hi
  rw [Finset.mem_filter, Finset.mem_Icc] at hi
  exact hi

theorem s5_lt1 {P : FP α} {L : P.Lab} {i : ℕ} (hi : i ∈ P.TL L) : P.lt (L.v 1) (L.v i) := by
  have h : L.v 1 ∈ P.below (L.v i) := by
    rw [(s5_TL hi).2]
    exact Finset.mem_singleton_self _
  exact (Finset.mem_filter.1 h).2

/-! ### The moment bound for positive distances -/

/-- If each positive value of `f(y) - f(x)` on `A` has mass at most `β`, then the first moment
on `A` is at least `u²/(2β) + u/2`, `u = Pr(A)`. -/
theorem s5_moment (P : FP α) {a x y : α} (hy : y ∈ P.S) {β : ℝ} (hβ : 0 < β)
    (hatom : ∀ m : ℕ, 1 ≤ m →
      P.Pr (fun w => (rk w a < rk w x ∧ rk w x < rk w y) ∧ rk w y = rk w x + m) ≤ β) :
    (1 / β) / 2 * P.Pr (fun w => rk w a < rk w x ∧ rk w x < rk w y) ^ 2 +
        1 / 2 * P.Pr (fun w => rk w a < rk w x ∧ rk w x < rk w y) ≤
      P.Ex (fun w => if rk w a < rk w x ∧ rk w x < rk w y then
        ((rk w y : ℝ) - rk w x) else 0) := by
  set n := P.S.card with hn
  set u := P.Pr (fun w => rk w a < rk w x ∧ rk w x < rk w y) with hu
  have hu0 : 0 ≤ u := P.Pr_nonneg _
  -- write the distance as a sum of indicators
  have hpt : ∀ w ∈ P.ext, (if rk w a < rk w x ∧ rk w x < rk w y then
      ((rk w y : ℝ) - rk w x) else 0) =
      ∑ i ∈ Finset.range n,
        (if (rk w a < rk w x ∧ rk w x < rk w y) ∧ rk w x + i < rk w y then (1 : ℝ) else 0) := by
    intro w hw
    by_cases hA : rk w a < rk w x ∧ rk w x < rk w y
    · simp only [hA, true_and, ↓reduceIte]
      rw [Finset.sum_boole]
      have hry := P.rk_le hw hy
      have hf : (Finset.range n).filter (fun i => rk w x + i < rk w y) =
          Finset.range (rk w y - rk w x) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_range]
        omega
      rw [hf, Finset.card_range, Nat.cast_sub (by omega)]
    · simp only [hA, false_and, ↓reduceIte, Finset.sum_const_zero]
  rw [P.Ex_congr hpt, P.Ex_sum]
  simp only [s5_Ex_ind]
  -- mass of `A` with distance at most `i`
  have hle : ∀ i : ℕ, P.Pr (fun w => (rk w a < rk w x ∧ rk w x < rk w y) ∧
      ¬ (rk w x + i < rk w y)) ≤ i * β := by
    intro i
    calc P.Pr (fun w => (rk w a < rk w x ∧ rk w x < rk w y) ∧ ¬ (rk w x + i < rk w y))
        ≤ P.Pr (fun w => ∃ m ∈ Finset.Icc 1 i,
            (rk w a < rk w x ∧ rk w x < rk w y) ∧ rk w y = rk w x + m) := by
          apply P.Pr_mono
          intro w _ h
          exact ⟨rk w y - rk w x, Finset.mem_Icc.2 ⟨by omega, by omega⟩, h.1, by omega⟩
      _ ≤ ∑ m ∈ Finset.Icc 1 i,
            P.Pr (fun w => (rk w a < rk w x ∧ rk w x < rk w y) ∧ rk w y = rk w x + m) :=
          s5_Pr_exists_le P _ _
      _ ≤ ∑ m ∈ Finset.Icc 1 i, β := by
          apply Finset.sum_le_sum
          intro m hm
          exact hatom m (Finset.mem_Icc.1 hm).1
      _ = i * β := by
          rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
          simp
  have hterm : ∀ i : ℕ, max (u - i * β) 0 ≤
      P.Pr (fun w => (rk w a < rk w x ∧ rk w x < rk w y) ∧ rk w x + i < rk w y) := by
    intro i
    have h1 := P.Pr_and_add_and_not (fun w => rk w a < rk w x ∧ rk w x < rk w y)
      (fun w => rk w x + i < rk w y)
    have h2 := hle i
    have h3 := P.Pr_nonneg (fun w => (rk w a < rk w x ∧ rk w x < rk w y) ∧ rk w x + i < rk w y)
    apply max_le _ h3
    rw [hu]
    linarith
  -- `u ≤ n β`
  have hun : u * (1 / β) ≤ n := by
    have h1 : u ≤ n * β := by
      calc u ≤ P.Pr (fun w => (rk w a < rk w x ∧ rk w x < rk w y) ∧ ¬ (rk w x + n < rk w y)) := by
            apply P.Pr_mono
            intro w hw h
            refine ⟨h, ?_⟩
            have := P.rk_le hw hy
            omega
        _ ≤ n * β := hle n
    rw [mul_one_div, div_le_iff₀ hβ]
    exact h1
  have htr := trapezoid (U := 1 - u) (μ := 1 / β) (by positivity) n (by rw [sub_sub_cancel]; exact hun)
  rw [sub_sub_cancel, max_eq_left hu0] at htr
  refine htr.trans (Finset.sum_le_sum fun i _ => ?_)
  have : (i : ℝ) / (1 / β) = i * β := by field_simp
  rw [this]
  exact hterm i

/-! ### Sections 5.1 and 5.2 -/

theorem s5_f2 {B : ℝ} (h0 : 0 ≤ B) (h1 : B ≤ 943/10000) :
    0 ≤ 25311/100000 - 694/1000 * B -
      (63/100 - 137/100 * B) * (37711881/400000000 + 6141/20000 * (1 - B)) := by
  nlinarith [mul_nonneg h0 (sub_nonneg.2 h1)]

set_option maxHeartbeats 1000000 in
/-- The numerical part of Sections 5.1–5.2. -/
theorem s5_core_num {B p β σ s' T3 s E pfy hx' hy' ha' MOM b0n EX NEG Hn : ℝ}
    (hB0 : 0 ≤ B) (hBE : B ≤ E) (hE : E ≤ 943/10000) (hs : 13859/20000 ≤ s)
    (hK : 3648/1000 + 556/1000 * B ≤ hx' - ha')
    (hgap : 5 ≤ 1 / pfy → 11858/100000 * (1 / pfy) + 44/100 ≤ Hn - hy')
    (hp : p ≤ 6141/20000) (hp0 : 0 ≤ p)
    (hβpos : 0 < β) (hF1 : β ≤ (1 - σ) * pfy) (hF2 : (1 - σ) * pfy ≤ b0n)
    (h1B : 0 < 1 - B) (hbc : b0n / (1 - B) * EX ≤ p) (hEX0 : 0 ≤ EX)
    (hneg : NEG ≤ p * (p / β))
    (h25 : hx' - ha' ≤ EX + NEG - B)
    (h26 : MOM + 2 * B - NEG ≤ hy' - hx')
    (hmom : (1 / β) / 2 * (1 - B - p) ^ 2 + 1 / 2 * (1 - B - p) ≤ MOM)
    (h63 : (hy' - ha') * pfy ≤ 1)
    (hfirst : s ≤ s' + pfy) (hthird : T3 ≤ (1 - s') ^ 2) (hσ3 : σ ≤ T3)
    (hs'1 : s' ≤ 1) (hσ0 : 0 ≤ σ) (hpfy : 0 < pfy) :
    hx' + 654/1000 + 15/10 * B + (63/100 - 137/100 * B) * (hx' - ha' + B) ≤ Hn := by
  -- `D = (1 - σ) p_y`
  have hD : 0 < (1 - σ) * pfy := lt_of_lt_of_le hβpos hF1
  have h1σ : 0 < 1 - σ := by
    by_contra hc
    push_neg at hc
    have := mul_le_mul_of_nonneg_right hc hpfy.le
    linarith
  have hEXb : (1 - σ) * pfy * EX ≤ p * (1 - B) := by
    have h1 : (1 - σ) * pfy / (1 - B) * EX ≤ b0n / (1 - B) * EX := by
      apply mul_le_mul_of_nonneg_right _ hEX0
      exact div_le_div_of_nonneg_right hF2 h1B.le
    have h2 := h1.trans hbc
    rw [div_mul_eq_mul_div, div_le_iff₀ h1B] at h2
    exact h2
  obtain ⟨z, hz⟩ : ∃ z : ℝ, z = 1 / β := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v : ℝ, v = 1 / ((1 - σ) * pfy) := ⟨_, rfl⟩
  obtain ⟨μ, hμ⟩ : ∃ μ : ℝ, μ = 1 / pfy := ⟨_, rfl⟩
  have hvD : v * ((1 - σ) * pfy) = 1 := by rw [hv]; field_simp
  have hμp : μ * pfy = 1 := by rw [hμ]; field_simp
  have hz0 : 0 < z := by rw [hz]; positivity
  have hv0 : 0 < v := by rw [hv]; positivity
  have hμ0 : 0 < μ := by rw [hμ]; positivity
  have hzv : v ≤ z := by rw [hz, hv]; exact one_div_le_one_div_of_le hβpos hF1
  have hvμ : v * (1 - σ) = μ := by
    have : v * (1 - σ) * pfy = μ * pfy := by rw [mul_assoc, hvD, hμp]
    exact mul_right_cancel₀ (ne_of_gt hpfy) this
  -- (25)
  have hEXv : EX ≤ p * (1 - B) * v := by
    have := mul_le_mul_of_nonneg_left hEXb hv0.le
    calc EX = v * ((1 - σ) * pfy) * EX := by rw [hvD, one_mul]
      _ = v * ((1 - σ) * pfy * EX) := by ring
      _ ≤ v * (p * (1 - B)) := this
      _ = p * (1 - B) * v := by ring
  have hNEG : NEG ≤ p * p * z := by
    have : p * (p / β) = p * p * z := by rw [hz]; ring
    linarith
  have hp2 : p * p ≤ 37711881/400000000 := by
    have := mul_le_mul hp hp hp0 (by norm_num : (0 : ℝ) ≤ 6141/20000)
    linarith
  have h25' : hx' - ha' + B ≤ 6141/20000 * (1 - B) * v + 37711881/400000000 * z := by
    have h1 := mul_le_mul_of_nonneg_right hp (mul_nonneg h1B.le hv0.le)
    have h2 : p * p * z ≤ 37711881/400000000 * z := mul_le_mul_of_nonneg_right hp2 hz0.le
    linarith
  -- (26)
  have h26' : (14581/100000 - 694/1000 * B + B ^ 2 / 2) * z + 346475/1000000 + 15/10 * B ≤
      hy' - hx' := by
    rw [← hz] at hmom
    have hu1 : 13859/20000 - B ≤ 1 - B - p := by linarith
    have hu2 : 0 ≤ 13859/20000 - B := by linarith
    have hsq : (13859/20000 - B) ^ 2 ≤ (1 - B - p) ^ 2 := pow_le_pow_left₀ hu2 hu1 2
    have hzsq : z / 2 * (13859/20000 - B) ^ 2 ≤ z / 2 * (1 - B - p) ^ 2 :=
      mul_le_mul_of_nonneg_left hsq (by positivity)
    have hpz : p * p * z ≤ 37711881/400000000 * z := mul_le_mul_of_nonneg_right hp2 hz0.le
    have hzB : 0 ≤ z * B := mul_nonneg hz0.le hB0
    linarith
  -- `μ > 5`
  have hμy : hy' - ha' ≤ μ := by
    have h1 := mul_le_mul_of_nonneg_right h63 hμ0.le
    have e : (hy' - ha') * pfy * μ = hy' - ha' := by
      rw [mul_assoc, mul_comm pfy μ, hμp, mul_one]
    linarith
  have hzH : hx' - ha' + B ≤ (6141/20000 * (1 - B) + 37711881/400000000) * z := by
    have h1 : (1 - B) * v ≤ (1 - B) * z := mul_le_mul_of_nonneg_left hzv h1B.le
    linarith
  have hfac : (6141/20000 * (1 - B) + 37711881/400000000) * (1 + 76/100 * B) ≤ 4014/10000 := by
    linarith [mul_nonneg hB0 hB0]
  have hK' : 3648/1000 + 1556/1000 * B ≤ hx' - ha' + B := by linarith
  have h76 : (0:ℝ) ≤ 1 + 76/100 * B := by linarith
  have hP1 := mul_le_mul_of_nonneg_right hzH h76
  have hP2 := mul_le_mul_of_nonneg_right hfac hz0.le
  have hP3 := mul_le_mul_of_nonneg_right hK' h76
  have hz4 : 3648/1000 + 4328/1000 * B ≤ 4014/10000 * z := by
    linarith [mul_nonneg hB0 hB0]
  have hc1 : 0 ≤ 14261/100000 - 614/1000 * B := by linarith
  have hB2 : (14261/100000 - 614/1000 * B) * z ≤ (14581/100000 - 694/1000 * B + B ^ 2 / 2) * z := by
    have := mul_nonneg (sq_nonneg (B - 8/100)) hz0.le
    nlinarith
  have hA1 := mul_le_mul_of_nonneg_left hz4 hc1
  have hBB := mul_nonneg hB0 (show 0 ≤ 943/10000 - B by linarith)
  have hμ5 : 5 < μ := by linarith
  -- Section 5.2: `σ ≤ (q + 1/μ)²`
  have hpf2 : pfy < 2/10 := by
    have := mul_pos (sub_pos.2 hμ5) hpfy
    linarith
  have hs'b : 1 - s' ≤ 6141/20000 + pfy := by linarith
  have hs'0 : 0 ≤ 1 - s' := by linarith
  have hσb : σ ≤ (6141/20000 + pfy) ^ 2 := by
    have := pow_le_pow_left₀ hs'0 hs'b 2
    linarith
  have e1 : pfy * pfy * μ = pfy := by rw [mul_assoc, mul_comm pfy μ, hμp, mul_one]
  have hσμ : (σ - 943/10000) * μ ≤ 8141/10000 := by
    have := mul_le_mul_of_nonneg_right (show σ - 943/10000 ≤ (6141/20000 + pfy) ^ 2 - 943/10000 by
      linarith) hμ0.le
    linarith
  have h1σ' : 7429/10000 ≤ 1 - σ := by
    have := mul_le_mul_of_nonneg_left hpf2.le hpfy.le
    linarith
  have hσv : (σ - 943/10000) * v ≤ 11/10 := by
    by_cases hc : σ ≤ 943/10000
    · have := mul_le_mul_of_nonneg_right hc hv0.le
      linarith
    · push_neg at hc
      have e2 : (σ - 943/10000) * v * (1 - σ) = (σ - 943/10000) * μ := by rw [← hvμ]; ring
      have h3 := mul_le_mul_of_nonneg_left h1σ'
        (show 0 ≤ (σ - 943/10000) * v from mul_nonneg (by linarith) hv0.le)
      linarith
  -- the gap after `y`
  rw [← hμ] at hgap
  have hg := hgap hμ5.le
  -- assembly
  have hC : 0 ≤ 63/100 - 137/100 * B := by linarith
  have hCH := mul_le_mul_of_nonneg_left h25' hC
  have hf1 : 0 ≤ 14581/100000 - 694/1000 * B - 37711881/400000000 * (63/100 - 137/100 * B) := by
    linarith
  have hf2 := s5_f2 hB0 (hBE.trans hE)
  have hA3 := mul_nonneg hf1 (sub_nonneg.2 hzv)
  have hA4 := mul_nonneg hf2 hv0.le
  have hzB2 : 0 ≤ z * B ^ 2 := by positivity
  linarith

/-- Display (24) for `x`, `y` with `D_y = {a}`, `a` minimal, `x` above some `z`. -/
theorem s5_core (I : Inputs) (P : FP α) {a x y z : α}
    (ha : P.IsMin a) (hx : x ∈ P.S) (hy : y ∈ P.S) (hz : z ∈ P.S)
    (hby : P.below y = {a}) (hxy : x ≠ y) (hxa : x ≠ a) (hay : a ≠ y)
    (hzx : P.lt z x) (hnyx : ¬ P.lt y x)
    (hp : P.prec y x ≤ 6141/20000)
    (hE : P.Pr (fun w => 3 ≤ rk w a) ≤ 943/10000)
    (hs : 13859/20000 ≤ P.Pr (fun w => w.head? = some a))
    (hK : 3648/1000 + 556/1000 * P.prec x a ≤ P.h x - P.h a)
    {Hn : ℝ} (hgap : 5 ≤ 1 / P.pf y → 11858/100000 * (1 / P.pf y) + 44/100 ≤ Hn - P.h y) :
    P.h x + 654/1000 + 15/10 * P.prec x a +
      (63/100 - 137/100 * P.prec x a) * (P.h x - P.h a + P.prec x a) ≤ Hn := by
  have haS := ha.1
  have hnxy : ¬ P.lt x y := by
    intro h
    have : x ∈ P.below y := Finset.mem_filter.2 ⟨hx, h⟩
    rw [hby] at this
    exact hxa (Finset.mem_singleton.1 this)
  have hay_lt : P.lt a y := by
    have : a ∈ P.below y := by rw [hby]; exact Finset.mem_singleton_self _
    exact (Finset.mem_filter.1 this).2
  have hinc : P.Incomp x y := ⟨hx, hy, hxy, hnxy, hnyx⟩
  have hzy : z ≠ y := fun h => hnyx (h ▸ hzx)
  -- `B ≤ E`
  have hBE : P.prec x a ≤ P.Pr (fun w => 3 ≤ rk w a) := by
    apply P.Pr_mono
    intro w hw h
    have h1 := P.rk_lt_rk hw hz hx hzx
    have h2 := rk_pos w z
    omega
  have hB0 : 0 ≤ P.prec x a := P.Pr_nonneg _
  -- the pair `x, y`
  have hβeq : P.bj x y 1 = P.Pr (fun w => rk w y = rk w x + 1) := by
    unfold bj
    apply P.Pr_congr
    intro w _
    unfold dif
    omega
  have hβpos : 0 < P.Pr (fun w => rk w y = rk w x + 1) := hβeq ▸ P.bj_one_pos hinc
  -- insertion counts in `P - y`
  have hF1 := s5_insF1 P hy hx haS hby hxy hxa hay
  have hF2 := s5_insF2 P hy hx haS hby hxy hxa hay
  have hF3 := s5_insF3 P hy hx haS hby hxy hxa hay
  have hxQ : x ∈ (P.er y).S := Finset.mem_erase.2 ⟨hxy, hx⟩
  have haQ : a ∈ (P.er y).S := Finset.mem_erase.2 ⟨hay, haS⟩
  have hσ : (P.er y).Pr (fun w => rk w a < rk w x) = 1 - (P.er y).prec x a := by
    have := (P.er y).prec_add_prec haQ hxQ (Ne.symm hxa)
    unfold prec at this ⊢
    linarith
  rw [hσ] at hF1 hF2
  -- Bai–Chan 12.2 with the ideal `{a}`
  have hid : P.IsIdeal {a} := by
    refine ⟨fun w hw => by rw [Finset.mem_singleton.1 hw]; exact haS, ?_⟩
    intro b hb w hw hwb
    rw [Finset.mem_singleton.1 hb] at hwb
    exact absurd hwb (ha.2 w hw)
  have hPC : P.Pr (fun w => rk w a < rk w x ∧ rk w a < rk w y) = 1 - P.prec x a := by
    have h1 := P.prec_add_prec haS hx (Ne.symm hxa)
    have h2 : P.Pr (fun w => rk w a < rk w x ∧ rk w a < rk w y) = P.prec a x := by
      unfold prec
      apply P.Pr_congr
      intro w hw
      exact ⟨fun h => h.1, fun h => ⟨h, P.rk_lt_rk hw haS hy hay_lt⟩⟩
    rw [h2]
    linarith
  have h1B : 0 < 1 - P.prec x a := by linarith
  have hbc := I.bc122 P {a} x y hid hx hy (by simpa using hxa) (by simpa using Ne.symm hay) hxy
    (by simp only [Finset.sup_singleton]; rw [hPC]; exact h1B)
  simp only [Finset.sup_singleton] at hbc
  rw [hPC] at hbc
  have hpC : P.Pr (fun w => (rk w a < rk w x ∧ rk w a < rk w y) ∧ rk w y < rk w x) =
      P.prec y x := by
    unfold prec
    apply P.Pr_congr
    intro w hw
    have := P.rk_lt_rk hw haS hy hay_lt
    exact ⟨fun h => h.2, fun h => ⟨⟨by omega, this⟩, h⟩⟩
  rw [hpC] at hbc
  set EX := P.Ex (fun w => if rk w a < rk w x ∧ rk w a < rk w y then
    ((min (rk w x) (rk w y) : ℕ) : ℝ) - (rk w a : ℝ) else 0) with hEX
  have hEX0 : 0 ≤ EX := by
    apply P.Ex_nonneg
    intro w _
    split_ifs with h
    · have : rk w a ≤ min (rk w x) (rk w y) := by omega
      have : ((rk w a : ℕ) : ℝ) ≤ ((min (rk w x) (rk w y) : ℕ) : ℝ) := by exact_mod_cast this
      linarith
    · exact le_refl _
  -- negative part
  have hneg := P.negpart_bound I hinc
  rw [P.pn_eq_prec] at hneg
  unfold ell at hneg
  rw [P.pn_eq_prec, hβeq] at hneg
  set NEG := P.Ex (fun w => max (-(dif x y w : ℝ)) 0) with hNEG
  -- (25): pointwise decomposition of `f(x) - f(1)`
  have h25pt : ∀ w ∈ P.ext, (rk w x : ℝ) - rk w a ≤
      (if rk w a < rk w x ∧ rk w a < rk w y then
        ((min (rk w x) (rk w y) : ℕ) : ℝ) - (rk w a : ℝ) else 0) +
      max (-(dif x y w : ℝ)) 0 - (if rk w x < rk w a then 1 else 0) := by
    intro w hw
    have hay' := P.rk_lt_rk hw haS hy hay_lt
    have hne : rk w x ≠ rk w a := fun h => hxa (P.rk_inj hw hx haS h)
    unfold dif
    push_cast
    by_cases h1 : rk w a < rk w x
    · rw [if_pos ⟨h1, hay'⟩, if_neg (by omega)]
      rcases le_total (rk w x) (rk w y) with h2 | h2
      · have h2' : ((rk w x : ℕ) : ℝ) ≤ (rk w y : ℝ) := by exact_mod_cast h2
        rw [min_eq_left h2', max_eq_right (by linarith)]
        linarith
      · have h2' : ((rk w y : ℕ) : ℝ) ≤ (rk w x : ℝ) := by exact_mod_cast h2
        rw [min_eq_right h2', max_eq_left (by linarith)]
        linarith
    · rw [if_neg (fun h => h1 h.1), if_pos (by omega)]
      have h3 : rk w x + 1 ≤ rk w a := by omega
      have h4 : rk w x < rk w y := by omega
      have h3' : ((rk w x : ℕ) : ℝ) + 1 ≤ (rk w a : ℝ) := by exact_mod_cast h3
      have h4' : ((rk w x : ℕ) : ℝ) < (rk w y : ℝ) := by exact_mod_cast h4
      rw [max_eq_right (by linarith)]
      linarith
  have h25 := P.Ex_mono h25pt
  rw [P.Ex_sub, P.Ex_sub, P.Ex_add, s5_Ex_ind] at h25
  change P.h x - P.h a ≤ EX + NEG - P.prec x a at h25
  -- (26): pointwise decomposition of `f(y) - f(x)`
  have h26pt : ∀ w ∈ P.ext,
      (if rk w a < rk w x ∧ rk w x < rk w y then ((rk w y : ℝ) - rk w x) else 0) +
        2 * (if rk w x < rk w a then 1 else 0) - max (-(dif x y w : ℝ)) 0 ≤
      (rk w y : ℝ) - rk w x := by
    intro w hw
    have hay' := P.rk_lt_rk hw haS hy hay_lt
    have hne : rk w x ≠ rk w a := fun h => hxa (P.rk_inj hw hx haS h)
    have hne' : rk w x ≠ rk w y := fun h => hxy (P.rk_inj hw hx hy h)
    unfold dif
    push_cast
    by_cases h1 : rk w a < rk w x
    · rw [if_neg (show ¬ (rk w x < rk w a) by omega)]
      by_cases h2 : rk w x < rk w y
      · rw [if_pos ⟨h1, h2⟩]
        have : ((rk w x : ℕ) : ℝ) < (rk w y : ℝ) := by exact_mod_cast h2
        rw [max_eq_right (by linarith)]
        linarith
      · rw [if_neg (fun h => h2 h.2)]
        have : ((rk w y : ℕ) : ℝ) ≤ (rk w x : ℝ) := by exact_mod_cast (by omega : rk w y ≤ rk w x)
        rw [max_eq_left (by linarith)]
        linarith
    · rw [if_neg (fun h => h1 h.1), if_pos (show rk w x < rk w a by omega)]
      have h3 : rk w x + 2 ≤ rk w y := by omega
      have h3' : ((rk w x : ℕ) : ℝ) + 2 ≤ (rk w y : ℝ) := by exact_mod_cast h3
      rw [max_eq_right (by linarith)]
      linarith
  have h26 := P.Ex_mono h26pt
  rw [P.Ex_sub, P.Ex_add, P.Ex_const_mul, s5_Ex_ind, P.Ex_sub] at h26
  change _ + 2 * P.prec x a - NEG ≤ P.h y - P.h x at h26
  -- the moment bound
  have hmom := s5_moment P (a := a) (x := x) hy hβpos (fun m hm => hF3 m hm)
  -- `u = 1 - B - p`
  have hu : P.Pr (fun w => rk w a < rk w x ∧ rk w x < rk w y) =
      1 - P.prec x a - P.prec y x := by
    have h1 := P.Pr_and_add_and_not (fun w => rk w a < rk w x) (fun w => rk w x < rk w y)
    have h2 : P.Pr (fun w => rk w a < rk w x ∧ ¬ rk w x < rk w y) = P.prec y x := by
      unfold prec
      apply P.Pr_congr
      intro w hw
      have hay' := P.rk_lt_rk hw haS hy hay_lt
      have hne' : rk w x ≠ rk w y := fun h => hxy (P.rk_inj hw hx hy h)
      omega
    have h3 : P.Pr (fun w => rk w a < rk w x) + P.prec x a = 1 :=
      P.prec_add_prec haS hx (Ne.symm hxa)
    try simp only at h1
    rw [h2] at h1
    linarith
  rw [hu] at hmom
  -- Bai–Chan 6.3 for `y`
  have h63 := I.bc63 P y hy
  rw [s5_w_single hby] at h63
  -- Section 5.2
  have hfirst := s5_first_P0 I P ha hy hay hby
  have hQmin : (P.er y).IsMin a := ⟨haQ, fun w hw => ha.2 w (Finset.mem_of_mem_erase hw)⟩
  have hthird := s5_third I (P.er y) hQmin
  have hσ3 : (P.er y).prec x a ≤ (P.er y).Pr (fun w => 3 ≤ rk w a) := by
    have hzQ : z ∈ (P.er y).S := Finset.mem_erase.2 ⟨hzy, hz⟩
    apply (P.er y).Pr_mono
    intro w hw h
    have h1 := (P.er y).rk_lt_rk hw hzQ hxQ hzx
    have h2 := rk_pos w z
    omega
  have hs'1 := (P.er y).Pr_le_one (fun w => w.head? = some a)
  have hσ0 : 0 ≤ (P.er y).prec x a := (P.er y).Pr_nonneg _
  have hpfy := P.pf_pos hy
  have hp0 : 0 ≤ P.prec y x := P.Pr_nonneg _
  exact s5_core_num hB0 hBE hE hs hK hgap hp hp0 hβpos hF1 hF2 h1B hbc.1 hEX0 hneg h25 h26 hmom
    h63 hfirst hthird hσ3 hs'1 hσ0 hpfy


/-! ### Labels -/

section Lab

variable {P : FP α} {I : Inputs} {L : P.Lab}

/-- (20): `q ≥ a [1 + r + (1 + 2rs) b]` with `a = p_k`, `b = p_m`. -/
theorem s5_eq20 (hS : P.S45 I L) {j k m : ℕ} (hj : j ∈ P.TL L) (hk : k ∈ P.TL L)
    (hm : m ∈ P.TL L) (hjk : j < k) (hjm : j ≠ m) (hkm : k ≠ m) :
    P.pf (L.v k) * (1 + P.r12 L + (1 + 2 * P.r12 L * (1 - P.pf (L.v 2))) * P.pf (L.v m))
      ≤ 6141/20000 := by
  obtain ⟨⟨hj1, hjn⟩, -⟩ := s5_TL hj
  obtain ⟨⟨hk1, hkn⟩, -⟩ := s5_TL hk
  obtain ⟨⟨hm1, hmn⟩, -⟩ := s5_TL hm
  have hj3 := (hS.TL_ge3 hj).1
  have hk3 := (hS.TL_ge3 hk).1
  have hm3 := (hS.TL_ge3 hm).1
  have hn := hS.hn
  have m1 := L.mem 1 le_rfl (by omega)
  have m2 := L.mem 2 (by norm_num) hn
  have mj := L.mem j hj1 hjn
  have mk := L.mem k hk1 hkn
  have mm := L.mem m hm1 hmn
  have hne : ∀ {i i' : ℕ}, 1 ≤ i → i ≤ P.S.card → 1 ≤ i' → i' ≤ P.S.card → i ≠ i' →
      L.v i ≠ L.v i' := fun h1 h2 h3 h4 hii he => hii (L.inj h1 h2 h3 h4 he)
  have dj1 : L.v j ≠ L.v 1 := hne hj1 hjn le_rfl (by omega) (by omega)
  have dj2 : L.v j ≠ L.v 2 := hne hj1 hjn (by norm_num) hn (by omega)
  have djm : L.v j ≠ L.v m := hne hj1 hjn hm1 hmn hjm
  have dk1 : L.v k ≠ L.v 1 := hne hk1 hkn le_rfl (by omega) (by omega)
  have dk2 : L.v k ≠ L.v 2 := hne hk1 hkn (by norm_num) hn (by omega)
  have dkm : L.v k ≠ L.v m := hne hk1 hkn hm1 hmn hkm
  have dm2 : L.v m ≠ L.v 2 := hne hm1 hmn (by norm_num) hn (by omega)
  have d12 : L.v 1 ≠ L.v 2 := hne le_rfl (by omega) (by norm_num) hn (by omega)
  have lj := s5_lt1 hj
  have lk := s5_lt1 hk
  have hmin1 : P.IsMin (L.v 1) := (hS.hmin _).2 (Or.inl rfl)
  have hid : P.IsIdeal {L.v 1} := by
    refine ⟨fun w hw => by rw [Finset.mem_singleton.1 hw]; exact m1, ?_⟩
    intro b hb w hw hwb
    rw [Finset.mem_singleton.1 hb] at hwb
    exact absurd hwb (hmin1.2 w hw)
  have hC : ∀ w ∈ P.ext, rk w (L.v 1) < rk w (L.v j) ∧ rk w (L.v 1) < rk w (L.v k) :=
    fun w hw => ⟨P.rk_lt_rk hw m1 mj lj, P.rk_lt_rk hw m1 mk lk⟩
  have hPC : P.Pr (fun w => rk w (L.v 1) < rk w (L.v j) ∧ rk w (L.v 1) < rk w (L.v k)) = 1 := by
    rw [← P.Pr_true]
    exact P.Pr_congr (fun w hw => iff_true_intro (hC w hw))
  have hbc := (I.bc122 P {L.v 1} (L.v j) (L.v k) hid mj mk
    (by rw [Finset.mem_singleton]; exact dj1) (by rw [Finset.mem_singleton]; exact dk1)
    (hne hj1 hjn hk1 hkn (by omega))
    (by simp only [Finset.sup_singleton]; rw [hPC]; norm_num)).1
  simp only [Finset.sup_singleton] at hbc
  rw [hPC, div_one] at hbc
  have hb0 : P.Pr (fun w => (rk w (L.v 1) < rk w (L.v j) ∧ rk w (L.v 1) < rk w (L.v k)) ∧
      rk w (L.v k) = rk w (L.v 1) + 1) = P.pf (L.v k) := by
    rw [hS.pf_T hk]
    apply P.Pr_congr
    intro w hw
    exact ⟨fun h => h.2, fun h => ⟨hC w hw, h⟩⟩
  rw [hb0] at hbc
  have hp : P.Pr (fun w => (rk w (L.v 1) < rk w (L.v j) ∧ rk w (L.v 1) < rk w (L.v k)) ∧
      rk w (L.v k) < rk w (L.v j)) ≤ 6141/20000 := by
    refine le_trans (P.Pr_mono ?_) (L.minority I hS.hHQ hj1 hjk hkn)
    intro w _ h
    exact h.2
  have hA : P.Pr (fun w => ¬ rk w (L.v j) = rk w (L.v 1) + 1 ∧
      ¬ rk w (L.v k) = rk w (L.v 1) + 1) = 1 - P.pf (L.v j) - P.pf (L.v k) := by
    have hdis : ∀ w ∈ P.ext, ¬ (rk w (L.v j) = rk w (L.v 1) + 1 ∧
        rk w (L.v k) = rk w (L.v 1) + 1) := by
      intro w hw ⟨h1, h2⟩
      exact hne hj1 hjn hk1 hkn (by omega) (P.rk_inj hw mj mk (by omega))
    rw [hS.pf_T hj, hS.pf_T hk, sub_sub, ← P.Pr_or hdis, ← P.Pr_compl]
    apply P.Pr_congr
    intro w _
    exact not_or.symm
  have hPf : P.Pr (fun w => [L.v 1, L.v 2, L.v m] <+: w ∨ [L.v 1, L.v m, L.v 2] <+: w) =
      2 * P.c12 L (L.v m) := by
    have hdis : ∀ w ∈ P.ext, ¬ ([L.v 1, L.v 2, L.v m] <+: w ∧ [L.v 1, L.v m, L.v 2] <+: w) := by
      intro w hw ⟨h1, h2⟩
      have hnd := (P.mem_ext.1 hw).1
      have e1 := (s5_rk_prefix3 hnd h1).2.2.1
      have e2 := (s5_rk_prefix3 hnd h2).2.1
      omega
    rw [P.Pr_or hdis, ← (hS.c_eq hm).2, two_mul]
    rfl
  have hkey : ∀ w ∈ P.ext, (1 : ℝ) +
      (if ¬ rk w (L.v j) = rk w (L.v 1) + 1 ∧ ¬ rk w (L.v k) = rk w (L.v 1) + 1 then 1 else 0) +
      (if [L.v 1, L.v 2, L.v m] <+: w ∨ [L.v 1, L.v m, L.v 2] <+: w then 1 else 0) ≤
      (if rk w (L.v 1) < rk w (L.v j) ∧ rk w (L.v 1) < rk w (L.v k) then
        ((min (rk w (L.v j)) (rk w (L.v k)) : ℕ) : ℝ) - (rk w (L.v 1) : ℝ) else 0) := by
    intro w hw
    obtain ⟨c1, c2⟩ := hC w hw
    rw [if_pos (show rk w (L.v 1) < rk w (L.v j) ∧ rk w (L.v 1) < rk w (L.v k) from ⟨c1, c2⟩)]
    have hnd := (P.mem_ext.1 hw).1
    by_cases hPf : [L.v 1, L.v 2, L.v m] <+: w ∨ [L.v 1, L.v m, L.v 2] <+: w
    · have h4 : 4 ≤ rk w (L.v j) ∧ 4 ≤ rk w (L.v k) ∧ rk w (L.v 1) = 1 := by
        rcases hPf with h | h
        · obtain ⟨e1, -, -, e4⟩ := s5_rk_prefix3 hnd h
          exact ⟨e4 _ dj1 dj2 djm, e4 _ dk1 dk2 dkm, e1⟩
        · obtain ⟨e1, -, -, e4⟩ := s5_rk_prefix3 hnd h
          exact ⟨e4 _ dj1 djm dj2, e4 _ dk1 dkm dk2, e1⟩
      rw [if_pos (show ¬ rk w (L.v j) = rk w (L.v 1) + 1 ∧ ¬ rk w (L.v k) = rk w (L.v 1) + 1 by
        omega), if_pos hPf]
      have h5 : rk w (L.v 1) + 3 ≤ min (rk w (L.v j)) (rk w (L.v k)) := by omega
      have h6 : ((rk w (L.v 1) : ℕ) : ℝ) + 3 ≤ ((min (rk w (L.v j)) (rk w (L.v k)) : ℕ) : ℝ) := by
        exact_mod_cast h5
      linarith
    · rw [if_neg hPf]
      by_cases hA' : ¬ rk w (L.v j) = rk w (L.v 1) + 1 ∧ ¬ rk w (L.v k) = rk w (L.v 1) + 1
      · rw [if_pos hA']
        have h5 : rk w (L.v 1) + 2 ≤ min (rk w (L.v j)) (rk w (L.v k)) := by omega
        have h6 : ((rk w (L.v 1) : ℕ) : ℝ) + 2 ≤
            ((min (rk w (L.v j)) (rk w (L.v k)) : ℕ) : ℝ) := by exact_mod_cast h5
        linarith
      · rw [if_neg hA']
        have h5 : rk w (L.v 1) + 1 ≤ min (rk w (L.v j)) (rk w (L.v k)) := by omega
        have h6 : ((rk w (L.v 1) : ℕ) : ℝ) + 1 ≤
            ((min (rk w (L.v j)) (rk w (L.v k)) : ℕ) : ℝ) := by exact_mod_cast h5
        linarith
  have hEx := P.Ex_mono hkey
  rw [P.Ex_add, P.Ex_add, P.Ex_const, s5_Ex_ind, s5_Ex_ind, hA, hPf] at hEx
  have hsum4 : P.pf (L.v j) + P.pf (L.v k) + P.pf (L.v m) + P.r12 L ≤ 1 := by
    have d1 : ∀ w ∈ P.ext, ¬ (rk w (L.v j) = rk w (L.v 1) + 1 ∧
        rk w (L.v k) = rk w (L.v 1) + 1) := by
      intro w hw ⟨h1, h2⟩
      exact hne hj1 hjn hk1 hkn (by omega) (P.rk_inj hw mj mk (by omega))
    have d2 : ∀ w ∈ P.ext, ¬ ((rk w (L.v j) = rk w (L.v 1) + 1 ∨
        rk w (L.v k) = rk w (L.v 1) + 1) ∧ rk w (L.v m) = rk w (L.v 1) + 1) := by
      intro w hw ⟨h1, h2⟩
      rcases h1 with h1 | h1
      · exact djm (P.rk_inj hw mj mm (by omega))
      · exact dkm (P.rk_inj hw mk mm (by omega))
    have d3 : ∀ w ∈ P.ext, ¬ (((rk w (L.v j) = rk w (L.v 1) + 1 ∨
        rk w (L.v k) = rk w (L.v 1) + 1) ∨ rk w (L.v m) = rk w (L.v 1) + 1) ∧
        [L.v 1, L.v 2] <+: w) := by
      intro w hw ⟨h1, h2⟩
      obtain ⟨e1, e2⟩ := s5_rk_prefix2 d12 h2
      rcases h1 with (h1 | h1) | h1
      · exact dj2 (P.rk_inj hw mj m2 (by omega))
      · exact dk2 (P.rk_inj hw mk m2 (by omega))
      · exact dm2 (P.rk_inj hw mm m2 (by omega))
    rw [hS.pf_T hj, hS.pf_T hk, hS.pf_T hm]
    unfold r12
    rw [← P.Pr_or d1, ← P.Pr_or d2, ← P.Pr_or d3]
    exact P.Pr_le_one _
  have h17 := (hS.eq17 hm).2.1
  have hpk := P.pf_pos mk
  have hfac : 1 + P.r12 L + (1 + 2 * P.r12 L * (1 - P.pf (L.v 2))) * P.pf (L.v m) ≤
      1 + (1 - P.pf (L.v j) - P.pf (L.v k)) + 2 * P.c12 L (L.v m) := by
    have e : (1 + 2 * P.r12 L * (1 - P.pf (L.v 2))) * P.pf (L.v m) =
        P.pf (L.v m) + 2 * (P.r12 L * (1 - P.pf (L.v 2)) * P.pf (L.v m)) := by ring
    rw [e]
    linarith
  exact (mul_le_mul_of_nonneg_left (hfac.trans hEx) hpk.le).trans (hbc.trans hp)

/-- `1/p_k ≥ W(r)` from (20) and `p_m ≥ b₀`. -/
theorem s5_W (hS : P.S45 I L) {j k m : ℕ} (hj : j ∈ P.TL L) (hk : k ∈ P.TL L)
    (hm : m ∈ P.TL L) (hjk : j < k) (hjm : j ≠ m) (hkm : k ≠ m) {b0 : ℝ} (hb00 : 0 ≤ b0)
    (hb0 : b0 ≤ P.pf (L.v m)) :
    (1 + P.r12 L + b0 * (1 + 13859/10000 * P.r12 L)) / (6141/20000) ≤ 1 / P.pf (L.v k) := by
  have h20 := s5_eq20 hS hj hk hm hjk hjm hkm
  have ht := hS.t_le
  have hr0 : 0 ≤ P.r12 L := P.Pr_nonneg _
  obtain ⟨⟨hk1, hkn⟩, -⟩ := s5_TL hk
  have hpk := P.pf_pos (L.mem k hk1 hkn)
  have e1 : 0 ≤ 2 * P.r12 L * (1 - P.pf (L.v 2)) - 13859/10000 * P.r12 L := by
    nlinarith [mul_nonneg hr0 (show 0 ≤ 6141/10000 - 2 * P.pf (L.v 2) by linarith)]
  have h1 : (1 + 13859/10000 * P.r12 L) * b0 ≤
      (1 + 2 * P.r12 L * (1 - P.pf (L.v 2))) * P.pf (L.v m) := by
    have e2 := mul_le_mul_of_nonneg_left hb0
      (show 0 ≤ 1 + 2 * P.r12 L * (1 - P.pf (L.v 2)) by linarith)
    nlinarith [mul_nonneg e1 hb00]
  rw [div_le_div_iff₀ (by norm_num) hpk]
  nlinarith [mul_le_mul_of_nonneg_left h1 hpk.le]

theorem s5_gapR (hS : P.S45 I L) {i j : ℕ} (hij : j = i + 1) (hi1 : 1 ≤ i)
    (hj : j ≤ P.S.card) :
    GapFor (P.h (L.v j) - P.h (L.v i)) (P.w (L.v j)) (1 / P.pf (L.v j)) := by
  subst hij
  have := (L.gap I hS.hHQ i (by omega)).2.2 hj
  rwa [L.H_of_le (by omega) hj, L.H_of_le hi1 (by omega)] at this

theorem s5_gapL (hS : P.S45 I L) {i j : ℕ} (hij : j = i + 1) (hi1 : 1 ≤ i)
    (hj : j ≤ P.S.card) :
    GapFor (P.h (L.v j) - P.h (L.v i)) (P.w (L.v i)) (1 / P.pf (L.v i)) := by
  subst hij
  have := (L.gap I hS.hHQ i (by omega)).2.1 hi1
  rwa [L.H_of_le (by omega) hj, L.H_of_le hi1 (by omega)] at this

theorem s5_gapTop (hS : P.S45 I L) {i : ℕ} (hi1 : 1 ≤ i) (hi : i ≤ P.S.card) :
    GapFor (L.H (i + 1) - P.h (L.v i)) (P.w (L.v i)) (1 / P.pf (L.v i)) := by
  have := (L.gap I hS.hHQ i hi).2.1 hi1
  rwa [L.H_of_le hi1 hi] at this

theorem s5_Hsub (hS : P.S45 I L) {i j : ℕ} (hi1 : 1 ≤ i) (hij : i ≤ j) (hj : j ≤ P.S.card) :
    8112/10000 * ((j : ℝ) - i) ≤ P.h (L.v j) - P.h (L.v i) := by
  have := L.H_sub_ge I hS.hHQ hij (by omega)
  rwa [L.H_of_le (by omega) hj, L.H_of_le hi1 (by omega)] at this

/-- Display (24) in terms of labels: `x = l - 1`, `y = l`. -/
theorem s5_lab (hS : P.S45 I L) {m : ℕ} (hm : m ∈ P.TL L) (hm6 : 6 ≤ m)
    (hK : 3648/1000 + 556/1000 * (P.pf (L.v 2) - P.r12 L) ≤ P.h (L.v (m - 1)) - P.h (L.v 1)) :
    ∃ B : ℝ, 0 ≤ B ∧ B ≤ P.pf (L.v 2) - P.r12 L ∧
      P.h (L.v (m - 1)) + 654/1000 + 15/10 * B +
        (63/100 - 137/100 * B) * (P.h (L.v (m - 1)) - P.h (L.v 1) + B) ≤ L.H (m + 1) := by
  obtain ⟨⟨hm1, hmn⟩, hby⟩ := s5_TL hm
  have hn := hS.hn
  have ha : L.v 1 ∈ P.S := L.mem 1 le_rfl (by omega)
  have hx : L.v (m - 1) ∈ P.S := L.mem (m - 1) (by omega) (by omega)
  have hy : L.v m ∈ P.S := L.mem m hm1 hmn
  have hne : ∀ {i i' : ℕ}, 1 ≤ i → i ≤ P.S.card → 1 ≤ i' → i' ≤ P.S.card → i ≠ i' →
      L.v i ≠ L.v i' := fun h1 h2 h3 h4 hii he => hii (L.inj h1 h2 h3 h4 he)
  have hxy : L.v (m - 1) ≠ L.v m := hne (by omega) (by omega) hm1 hmn (by omega)
  have hxa : L.v (m - 1) ≠ L.v 1 := hne (by omega) (by omega) le_rfl (by omega) (by omega)
  have hay : L.v 1 ≠ L.v m := hne le_rfl (by omega) hm1 hmn (by omega)
  have hamin : P.IsMin (L.v 1) := (hS.hmin _).2 (Or.inl rfl)
  have hxnm : ¬ P.IsMin (L.v (m - 1)) := by
    rw [hS.hmin]
    rintro (h | h)
    · exact hxa h
    · exact hne (by omega) (by omega) (by norm_num) hn (by omega) h
  obtain ⟨z, hz, hzx⟩ : ∃ z ∈ P.S, P.lt z (L.v (m - 1)) := by
    by_contra hc
    exact hxnm ⟨hx, fun z hz h => hc ⟨z, hz, h⟩⟩
  have hnyx : ¬ P.lt (L.v m) (L.v (m - 1)) := by
    intro h
    have := L.lt_of_lt hm1 hmn (by omega) (by omega) h
    omega
  have hp := L.minority I hS.hHQ (i := m - 1) (j := m) (by omega) (by omega) hmn
  have hE3 := hS.E_eq
  have ht := hS.t_le
  have hrge := hS.r_ge
  have ht0 : 0 ≤ P.pf (L.v 2) := P.Pr_nonneg _
  have hE : P.Pr (fun w => 3 ≤ rk w (L.v 1)) ≤ 943/10000 := by
    rw [hE3]
    nlinarith
  have hs : 13859/20000 ≤ P.Pr (fun w => w.head? = some (L.v 1)) := by
    rw [← P.pf_of_min hamin, hS.pf1_eq]
    linarith
  have hBE : P.prec (L.v (m - 1)) (L.v 1) ≤ P.Pr (fun w => 3 ≤ rk w (L.v 1)) := by
    apply P.Pr_mono
    intro w hw h
    have h1 := P.rk_lt_rk hw hz hx hzx
    have h2 := rk_pos w z
    omega
  rw [hE3] at hBE
  have hgap := (s5_gapTop hS hm1 hmn).2.2.1
  refine ⟨P.prec (L.v (m - 1)) (L.v 1), P.Pr_nonneg _, hBE, ?_⟩
  exact s5_core I P hamin hx hy hz hby hxy hxa hay hzx hnyx hp hE hs
    (by linarith) hgap

/-- The final numerical step of Section 5.3. -/
theorem s5_fin {hx ha B E X Hn : ℝ} (hB0 : 0 ≤ B) (hBE : B ≤ E) (hE : E ≤ 943/10000)
    (hX : X ≤ hx) (hha : ha ≤ 130705/100000 + 1444/1000 * E)
    (hK : 3648/1000 ≤ X - 130705/100000 - 1444/1000 * E)
    (hG : hx + 654/1000 + 15/10 * B + (63/100 - 137/100 * B) * (hx - ha + B) ≤ Hn) :
    X + 654/1000 + 15/10 * E + (63/100 - 137/100 * E) * (X - 130705/100000 - 444/1000 * E) ≤
      Hn := by
  have hC : 0 ≤ 63/100 - 137/100 * B := by linarith
  have h1 := mul_nonneg hC (show 0 ≤ (hx - ha) - (X - 130705/100000 - 1444/1000 * E) by linarith)
  have h2 := mul_nonneg (show 0 ≤ E - B by linarith)
    (show 0 ≤ 137/100 * ((X - 130705/100000 - 1444/1000 * E) + B + E) - 213/100 by linarith)
  nlinarith


theorem s5_numB {E Hn : ℝ} (hE0 : 0 ≤ E) (hE : E ≤ 943/10000)
    (h : (4956/1000 + 2 * E) + 654/1000 + 15/10 * E +
      (63/100 - 137/100 * E) * ((4956/1000 + 2 * E) - 130705/100000 - 444/1000 * E) ≤ Hn) :
    6 + 1782/1000 ≤ Hn := by
  nlinarith [mul_nonneg hE0 (sub_nonneg.2 hE)]

theorem s5_numC {E Hn : ℝ} (hE0 : 0 ≤ E) (hE : E ≤ 943/10000)
    (h : (5539/1000 + 254/100 * E) + 654/1000 + 15/10 * E +
      (63/100 - 137/100 * E) * ((5539/1000 + 254/100 * E) - 130705/100000 - 444/1000 * E) ≤ Hn) :
    7 + 1782/1000 ≤ Hn := by
  nlinarith [mul_nonneg hE0 (sub_nonneg.2 hE)]

theorem s5_numD {E Hn l : ℝ} (hE0 : 0 ≤ E) (hE : E ≤ 943/10000) (hl : 8 ≤ l)
    (h : (62137/10000 + 3 * E + 8112/10000 * (l - 8)) + 654/1000 + 15/10 * E +
      (63/100 - 137/100 * E) *
        ((62137/10000 + 3 * E + 8112/10000 * (l - 8)) - 130705/100000 - 444/1000 * E) ≤ Hn) :
    l + 1782/1000 ≤ Hn := by
  nlinarith [mul_nonneg hE0 (sub_nonneg.2 hE), mul_nonneg (sub_nonneg.2 hE) (sub_nonneg.2 hl),
    mul_nonneg hE0 (sub_nonneg.2 hl)]

/-- Section 5, the proof. -/
theorem s5_proof (hS : P.S45 I L) {j k l : ℕ}
    (hj : j ∈ P.TL L) (hk : k ∈ P.TL L) (hl : l ∈ P.TL L) (hjk : j < k) (hkl : k < l)
    (hfirst : ∀ i ∈ P.TL L, i < l → i = j ∨ i = k) (hl6 : 6 ≤ l) : False := by
  have hn := hS.hn
  obtain ⟨⟨hj1, hjn⟩, hbj⟩ := s5_TL hj
  obtain ⟨⟨hk1, hkn⟩, hbk⟩ := s5_TL hk
  obtain ⟨⟨hl1, hln⟩, hbl⟩ := s5_TL hl
  have hj3 := (hS.TL_ge3 hj).1
  have hHQ := hS.hHQ
  have h11 : ∀ i, 1 ≤ i → i ≤ P.S.card →
      P.h (L.v i) < i + 782/1000 ∧ (i : ℝ) - 782/1000 < P.h (L.v i) := by
    intro i h1 h2
    have := hS.h11 i h1 h2
    rw [L.H_of_le h1 h2] at this
    obtain ⟨h3, h4⟩ := abs_lt.1 this
    exact ⟨by linarith, by linarith⟩
  have hcontra : ∀ i, i ≤ P.S.card → (i : ℝ) + 1782/1000 ≤ L.H (i + 1) → False := by
    intro i hi h
    rcases lt_or_eq_of_le hi with hlt | heq
    · have := (h11 (i + 1) (by omega) hlt).1
      rw [L.H_of_le (by omega) hlt] at h
      push_cast at this
      linarith
    · subst heq
      rw [L.H_top] at h
      linarith
  have ht := hS.t_le
  have hrle := hS.r_le
  have hrge := hS.r_ge
  obtain ⟨h15a, -, h15c, h15d⟩ := hS.eq15
  have m2 := L.mem 2 (by norm_num) hn
  have ht0 := P.pf_pos m2
  have hmin2 : P.IsMin (L.v 2) := (hS.hmin _).2 (Or.inr rfl)
  have htb : 1 < 463/100 * P.pf (L.v 2) := by
    have hw := P.w_ge m2
    rw [← P.h_eq_w_of_min hmin2] at hw
    have h2 := (h11 2 (by norm_num) hn).1
    have h3 : 1 / P.pf (L.v 2) < 463/100 := by push_cast at h2; linarith
    rw [div_lt_iff₀ ht0] at h3
    linarith
  have hr14 : 14/100 < P.r12 L := by
    nlinarith [mul_pos (show (0:ℝ) < P.pf (L.v 2) - 2/10 by linarith)
      (show (0:ℝ) < 8/10 - P.pf (L.v 2) by linarith)]
  have hE0 : 0 ≤ P.pf (L.v 2) - P.r12 L := by linarith
  have hE94 : P.pf (L.v 2) - P.r12 L ≤ 943/10000 := by
    nlinarith [mul_le_mul ht ht ht0.le (by norm_num : (0:ℝ) ≤ 6141/20000)]
  have hh1 : P.h (L.v 1) ≤ 130705/100000 + 1444/1000 * (P.pf (L.v 2) - P.r12 L) := by
    have hs : 0 < 1 - P.pf (L.v 2) := by linarith
    have : (P.pf (L.v 2) - P.r12 L) / (1 - P.pf (L.v 2)) ≤
        1444/1000 * (P.pf (L.v 2) - P.r12 L) := by
      rw [div_le_iff₀ hs]
      nlinarith [mul_nonneg hE0 (show (0:ℝ) ≤ 1444/1000 * (1 - P.pf (L.v 2)) - 1 by linarith)]
    linarith
  have hh2 : 21577/10000 + 3 * (6141/20000 - P.r12 L) ≤ P.h (L.v 2) := by linarith
  have hbl_bound : 1 / P.pf (L.v l) < 2 * l - 137/100 := by
    have hw := P.w_ge (L.mem l hl1 hln)
    rw [s5_w_single hbl] at hw
    have := (h11 l hl1 hln).1
    linarith
  have hpl0 := P.pf_pos (L.mem l hl1 hln)
  rw [div_lt_iff₀ hpl0] at hbl_bound
  have hr0 : 0 ≤ P.r12 L := P.Pr_nonneg _
  rcases (show (l = 6 ∧ k = 5) ∨ (l = 6 ∧ k = 4) ∨ l = 7 ∨ 8 ≤ l by omega) with
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | rfl | hl8
  · -- `l = 6`, `k = 5`
    push_cast at hbl_bound
    have hpl : 94/1000 ≤ P.pf (L.v 6) := by linarith
    have hW := s5_W hS hj hk hl hjk (by omega) (by omega) (b0 := 94/1000) (by norm_num) hpl
    have hμ5 : 4 ≤ 1 / P.pf (L.v 5) := by
      have : (4:ℝ) ≤ (1 + P.r12 L + 94/1000 * (1 + 13859/10000 * P.r12 L)) / (6141/20000) := by
        rw [le_div_iff₀ (by norm_num)]
        linarith
      linarith
    have g45 := (s5_gapR hS (i := 4) (j := 5) rfl (by norm_num) (by omega)).2.1 hμ5
    have hs24 := s5_Hsub hS (i := 2) (j := 4) (by norm_num) (by norm_num) (by omega)
    push_cast at hs24
    have hx5 : 4736/1000 + 254/100 * (6141/20000 - P.r12 L) ≤ P.h (L.v 5) := by linarith
    have m5 := L.mem 5 (by norm_num) (by omega)
    have m6 := L.mem 6 (by norm_num) hln
    have hne56 : L.v 5 ≠ L.v 6 := fun he => by
      have := L.inj (by norm_num) (by omega) (by norm_num) hln he
      omega
    obtain ⟨hbpos, hble, -, hb4, hb5, hb6⟩ := P.bc124 I hHQ m5 m6 hne56
      (L.mono 5 6 (by norm_num) (by norm_num) hln) (hbl.trans hbk.symm).subset
    rw [s5_ExT_single hbl] at hb4
    have hb4' := le_trans (le_add_of_nonneg_right (by positivity)) hb4
    have hb6' := le_trans (le_add_of_nonneg_right (by positivity)) hb6
    have hib := one_div_le_one_div_of_le hbpos hble
    have e1 : (6141/20000 : ℝ) ^ 2 / P.Pr (fun w => rk w (L.v 6) = rk w (L.v 5) + 1) =
        37711881/400000000 * (1 / P.Pr (fun w => rk w (L.v 6) = rk w (L.v 5) + 1)) := by ring
    have e2 : (14581/100000 : ℝ) / P.Pr (fun w => rk w (L.v 6) = rk w (L.v 5) + 1) =
        14581/100000 * (1 / P.Pr (fun w => rk w (L.v 6) = rk w (L.v 5) + 1)) := by ring
    rw [e1] at hb4' hb5
    rw [e2] at hb6'
    have hμ6 : 6 ≤ 1 / P.pf (L.v 6) := by linarith
    have g67 := (s5_gapTop hS (i := 6) (by norm_num) hln).2.2.2 hμ6
    apply hcontra 6 hln
    push_cast
    linarith
  · -- `l = 6`, `k = 4`, `j = 3`
    have hj3' : j = 3 := by omega
    subst hj3'
    push_cast at hbl_bound
    have hpl : 94/1000 ≤ P.pf (L.v 6) := by linarith
    have hW := s5_W hS hj hk hl hjk (by omega) (by omega) (b0 := 94/1000) (by norm_num) hpl
    have hμ4 : 4 ≤ 1 / P.pf (L.v 4) := by
      have : (4:ℝ) ≤ (1 + P.r12 L + 94/1000 * (1 + 13859/10000 * P.r12 L)) / (6141/20000) := by
        rw [le_div_iff₀ (by norm_num)]
        linarith
      linarith
    have m3 := L.mem 3 (by norm_num) (by omega)
    have m4 := L.mem 4 (by norm_num) (by omega)
    have hne34 : L.v 3 ≠ L.v 4 := fun he => by
      have := L.inj (by norm_num) (by omega) (by norm_num) (by omega) he
      omega
    obtain ⟨hbpos, hble, -, -, -, hb6⟩ := P.bc124 I hHQ m3 m4 hne34
      (L.mono 3 4 (by norm_num) (by norm_num) (by omega)) (hbk.trans hbj.symm).subset
    have hb6' := le_trans (le_add_of_nonneg_right (by positivity)) hb6
    have hib := one_div_le_one_div_of_le hbpos hble
    have e2 : (14581/100000 : ℝ) / P.Pr (fun w => rk w (L.v 4) = rk w (L.v 3) + 1) =
        14581/100000 * (1 / P.Pr (fun w => rk w (L.v 4) = rk w (L.v 3) + 1)) := by ring
    rw [e2] at hb6'
    have g45 := (s5_gapL hS (i := 4) (j := 5) rfl (by norm_num) (by omega)).2.1 hμ4
    have hs23 := s5_Hsub hS (i := 2) (j := 3) (by norm_num) (by norm_num) (by omega)
    push_cast at hs23
    have hX : 4956/1000 + 2 * (P.pf (L.v 2) - P.r12 L) ≤ P.h (L.v 5) := by linarith
    obtain ⟨B, hB0, hBE, hG⟩ := s5_lab hS hl (by norm_num)
      (by show _ ≤ P.h (L.v 5) - _; linarith)
    rw [show (6:ℕ) - 1 = 5 from rfl] at hG
    have hfin := s5_fin hB0 hBE hE94 hX hh1 (by linarith) hG
    apply hcontra 6 hln
    push_cast
    exact s5_numB hE0 hE94 hfin
  · -- `l = 7`
    push_cast at hbl_bound
    have hpl : 79/1000 ≤ P.pf (L.v 7) := by linarith
    have hk4 : 4 ≤ k := by omega
    have hW := s5_W hS hj hk hl hjk (by omega) (by omega) (b0 := 79/1000) (by norm_num) hpl
    have hμk : 4 ≤ 1 / P.pf (L.v k) := by
      have : (4:ℝ) ≤ (1 + P.r12 L + 79/1000 * (1 + 13859/10000 * P.r12 L)) / (6141/20000) := by
        rw [le_div_iff₀ (by norm_num)]
        linarith
      linarith
    have gk := (s5_gapR hS (i := k - 1) (j := k) (by omega) (by omega) hkn).2.1 hμk
    have hsA := s5_Hsub hS (i := 2) (j := k - 1) (by norm_num) (by omega) (by omega)
    have hsB := s5_Hsub hS (i := k) (j := 6) (by omega) (by omega) (by omega)
    have ek : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega)]
      push_cast
      ring
    rw [ek] at hsA
    push_cast at hsA hsB
    have hX : 5539/1000 + 254/100 * (P.pf (L.v 2) - P.r12 L) ≤ P.h (L.v 6) := by linarith
    obtain ⟨B, hB0, hBE, hG⟩ := s5_lab hS hl (by norm_num)
      (by show _ ≤ P.h (L.v 6) - _; linarith)
    rw [show (7:ℕ) - 1 = 6 from rfl] at hG
    have hfin := s5_fin hB0 hBE hE94 hX hh1 (by linarith) hG
    apply hcontra 7 hln
    push_cast
    exact s5_numC hE0 hE94 hfin
  · -- `l ≥ 8`
    have hl8' : (8:ℝ) ≤ l := by exact_mod_cast hl8
    have hsA := s5_Hsub hS (i := 2) (j := l - 1) (by norm_num) (by omega) (by omega)
    have el : ((l - 1 : ℕ) : ℝ) = (l : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega)]
      push_cast
      ring
    rw [el] at hsA
    push_cast at hsA
    have hX : 62137/10000 + 3 * (P.pf (L.v 2) - P.r12 L) + 8112/10000 * ((l : ℝ) - 8) ≤
        P.h (L.v (l - 1)) := by linarith
    obtain ⟨B, hB0, hBE, hG⟩ := s5_lab hS hl (by omega) (by linarith)
    have hfin := s5_fin hB0 hBE hE94 hX hh1 (by linarith) hG
    apply hcontra l hln
    exact s5_numD hE0 hE94 hl8' hfin

end Lab

variable (P : FP α)

variable {P}

/-- Section 5. -/
theorem sec5 {I : Inputs} {L : P.Lab} (hS : P.S45 I L) {j k l : ℕ}
    (hj : j ∈ P.TL L) (hk : k ∈ P.TL L) (hl : l ∈ P.TL L) (hjk : j < k) (hkl : k < l)
    (hfirst : ∀ i ∈ P.TL L, i < l → i = j ∨ i = k) (hl6 : 6 ≤ l) : False :=
  s5_proof hS hj hk hl hjk hkl hfirst hl6

end FP

end OneThird
