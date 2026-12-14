import OneThird.Sec2
import OneThird.BC124

/-!
# Section 3: the only minimal elements are the labels 1 and 2

(12) is Bai–Chan Lemma 12.4 with `t = q` together with the adjacent counts of its proof.
-/

open Finset

namespace OneThird

open scoped Classical

variable {α : Type} [DecidableEq α]

namespace FP

variable (P : FP α)

/-! ### Auxiliary lemmas -/

theorem s3_Ex_ite (E : List α → Prop) {inst : DecidablePred E} :
    P.Ex (fun l => @ite ℝ (E l) (inst l) 1 0) = P.Pr E := by
  rw [← P.Ex_indicator]
  apply P.Ex_congr
  intro l _
  by_cases h : E l <;> simp [h]

theorem s3_Pr_eq_sum_ite (E : List α → Prop) [DecidablePred E] :
    P.Pr E = (∑ l ∈ P.ext, if E l then (1 : ℝ) else 0) / P.e := by
  rw [P.Pr_eq_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro l _
  by_cases h : E l <;> simp [h]

/-- The `i`-th entry (0-based) of an extension is `a` iff `a` has rank `i + 1`. -/
theorem s3_getElem?_eq_some_iff_rk {l : List α} (hl : l ∈ P.ext) {a : α} (ha : a ∈ P.S) (i : ℕ) :
    l[i]? = some a ↔ rk l a = i + 1 := by
  have hnd := (P.mem_ext.1 hl).1
  have hmem : a ∈ l := ((P.mem_ext.1 hl).2.1 a).2 ha
  unfold rk
  constructor
  · intro h
    obtain ⟨hi, hia⟩ := List.getElem?_eq_some_iff.1 h
    have h2 := hnd.idxOf_getElem i hi
    rw [hia] at h2
    omega
  · intro h
    have h' : l.idxOf a = i := by omega
    rw [← h']
    exact List.getElem?_idxOf hmem

theorem s3_head?_eq_some_iff_rk {l : List α} (hl : l ∈ P.ext) {a : α} (ha : a ∈ P.S) :
    l.head? = some a ↔ rk l a = 1 := by
  rw [List.head?_eq_getElem?]
  exact P.s3_getElem?_eq_some_iff_rk hl ha 0

theorem s3_isMin_of_head {l : List α} (hl : l ∈ P.ext) {a : α} (h : l.head? = some a) :
    P.IsMin a := by
  have ha : a ∈ P.S := ((P.mem_ext.1 hl).2.1 a).1 (List.mem_of_mem_head? (Option.mem_def.2 h))
  refine ⟨ha, fun z hz hza => ?_⟩
  have h1 := P.rk_lt_rk hl hz ha hza
  have h2 := (P.s3_head?_eq_some_iff_rk hl ha).1 h
  have h3 := rk_pos l z
  omega

theorem s3_below_eq_empty_of_min {a : α} (ha : P.IsMin a) : P.below a = ∅ :=
  Finset.filter_false_of_mem (fun z hz => ha.2 z hz)

theorem s3_isIdeal_empty : P.IsIdeal ∅ :=
  ⟨Finset.empty_subset _, fun c hc => absurd hc (Finset.notMem_empty c)⟩

theorem s3_isIdeal_single {a : α} (ha : P.IsMin a) : P.IsIdeal {a} := by
  refine ⟨Finset.singleton_subset_iff.2 ha.1, ?_⟩
  intro c hc z hz hzc
  rw [Finset.mem_singleton] at hc
  subst hc
  exact absurd hzc (ha.2 z hz)

/-- (14) with `J = ∅`, `K = {first entry}`: for a minimal `b`, the probability that the first
entry satisfies `F` (never `b`) and the second entry is `b` is at least `Pr(F(first)) p_b`. -/
theorem s3_second_ge (I : Inputs) {b : α} (hb : P.IsMin b) (F : α → Prop)
    (hF : ∀ a, F a → a ≠ b) :
    P.Pr (fun l => ∃ a, l.head? = some a ∧ F a) * P.Pr (fun l => l.head? = some b) ≤
      P.Pr (fun l => (∃ a, l.head? = some a ∧ F a) ∧ l[1]? = some b) := by
  have key := P.sum_next 1 b (fun u => if ∃ a, u.head? = some a ∧ F a then (1 : ℝ) else 0)
  have hhead : ∀ l : List α, (l.take 1).head? = l.head? := by
    intro l
    cases l <;> simp
  have hle : ∀ l ∈ P.ext,
      (if ∃ a, l.head? = some a ∧ F a then (1 : ℝ) else 0) * P.Pr (fun l => l.head? = some b) ≤
      (if ∃ a, (l.take 1).head? = some a ∧ F a then (1 : ℝ) else 0) *
        (if b ∉ (l.take 1) ∧ P.below b ⊆ (l.take 1).toFinset ∧ b ∈ P.S
          then P.pi b (l.take 1).toFinset else 0) := by
    intro l hl
    rw [hhead l]
    by_cases h1 : ∃ a, l.head? = some a ∧ F a
    · obtain ⟨a, ha, hFa⟩ := id h1
      have hab : a ≠ b := hF a hFa
      have htake : l.take 1 = [a] := by rw [List.take_one, ha]; rfl
      have hamin := P.s3_isMin_of_head hl ha
      rw [if_pos h1, one_mul, one_mul, htake]
      have hcond : b ∉ [a] ∧ P.below b ⊆ [a].toFinset ∧ b ∈ P.S := by
        refine ⟨by rw [List.mem_singleton]; exact Ne.symm hab, ?_, hb.1⟩
        rw [P.s3_below_eq_empty_of_min hb]
        exact Finset.empty_subset _
      rw [if_pos hcond]
      have hts : [a].toFinset = ({a} : Finset α) := by ext; simp
      rw [hts, ← P.pi_empty]
      have hbK : b ∉ ({a} : Finset α) := by rw [Finset.mem_singleton]; exact Ne.symm hab
      have hbel : P.below b ⊆ ∅ := by rw [P.s3_below_eq_empty_of_min hb]
      exact (I.bc152 P ∅ {a} b P.s3_isIdeal_empty (P.s3_isIdeal_single hamin)
        (Finset.empty_subset _) hb.1 hbK hbel).1
    · rw [if_neg h1, zero_mul, zero_mul]
  have heq : ∀ l ∈ P.ext,
      (if ∃ a, (l.take 1).head? = some a ∧ F a then (1 : ℝ) else 0) *
        (if l[1]? = some b then (1 : ℝ) else 0) =
      (if (∃ a, l.head? = some a ∧ F a) ∧ l[1]? = some b then (1 : ℝ) else 0) := by
    intro l _
    rw [hhead l]
    by_cases h1 : ∃ a, l.head? = some a ∧ F a <;> by_cases h2 : l[1]? = some b <;>
      simp [h1, h2]
  have hsum : (∑ l ∈ P.ext, if ∃ a, l.head? = some a ∧ F a then (1 : ℝ) else 0) *
      P.Pr (fun l => l.head? = some b) ≤
      ∑ l ∈ P.ext, if (∃ a, l.head? = some a ∧ F a) ∧ l[1]? = some b then (1 : ℝ) else 0 := by
    rw [Finset.sum_mul]
    calc _ ≤ _ := Finset.sum_le_sum hle
      _ = _ := key.symm
      _ = _ := Finset.sum_congr rfl heq
  rw [P.s3_Pr_eq_sum_ite (fun l => ∃ a, l.head? = some a ∧ F a),
    P.s3_Pr_eq_sum_ite (fun l => (∃ a, l.head? = some a ∧ F a) ∧ l[1]? = some b),
    div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right hsum P.e_pos_real.le

/-- The first few ranks of a minimal element have probability at most `p_a`, so
`h_a ≥ 4 - 6 p_a`. -/
theorem s3_h_ge_four {a : α} (ha : P.IsMin a) : 4 - 6 * P.pf a ≤ P.h a := by
  have h1 := P.min_rank_le_first ha 1 le_rfl
  have h2 := P.min_rank_le_first ha 2 (by norm_num)
  have h3 := P.min_rank_le_first ha 3 (by norm_num)
  have key : P.Ex (fun l => 4 - (3 * (if rk l a = 1 then (1 : ℝ) else 0) +
      2 * (if rk l a = 2 then (1 : ℝ) else 0) + (if rk l a = 3 then (1 : ℝ) else 0))) ≤
      P.h a := by
    unfold h
    apply P.Ex_mono
    intro l _
    have hp := rk_pos l a
    rcases (show rk l a = 1 ∨ rk l a = 2 ∨ rk l a = 3 ∨ 4 ≤ rk l a by omega) with e | e | e | e
    · have n2 : rk l a ≠ 2 := by omega
      have n3 : rk l a ≠ 3 := by omega
      rw [if_pos e, if_neg n2, if_neg n3, e]
      norm_num
    · have n1 : rk l a ≠ 1 := by omega
      have n3 : rk l a ≠ 3 := by omega
      rw [if_neg n1, if_pos e, if_neg n3, e]
      norm_num
    · have n1 : rk l a ≠ 1 := by omega
      have n2 : rk l a ≠ 2 := by omega
      rw [if_neg n1, if_neg n2, if_pos e, e]
      norm_num
    · have n1 : rk l a ≠ 1 := by omega
      have n2 : rk l a ≠ 2 := by omega
      have n3 : rk l a ≠ 3 := by omega
      rw [if_neg n1, if_neg n2, if_neg n3]
      have : (4 : ℝ) ≤ rk l a := by exact_mod_cast e
      linarith
  rw [P.Ex_sub, P.Ex_const, P.Ex_add, P.Ex_add, P.Ex_const_mul, P.Ex_const_mul,
    P.s3_Ex_ite, P.s3_Ex_ite, P.s3_Ex_ite] at key
  linarith

/-- If `x ≺ y`, then `h_y ≥ 2 + Pr(c ◁ y)` for any third element `c`. -/
theorem s3_h_ge_two {x y c : α} (hx : x ∈ P.S) (hy : y ∈ P.S) (hc : c ∈ P.S) (hxy : P.lt x y)
    (hcx : c ≠ x) : 2 + P.prec c y ≤ P.h y := by
  have key : P.Ex (fun l => 2 + (if rk l c < rk l y then (1 : ℝ) else 0)) ≤
      P.Ex (fun l => (rk l y : ℝ)) := by
    apply P.Ex_mono
    intro l hl
    have h1 := P.rk_lt_rk hl hx hy hxy
    have h2 := rk_pos l x
    by_cases h : rk l c < rk l y
    · rw [if_pos h]
      have h3 : rk l c ≠ rk l x := fun e => hcx (P.rk_inj hl hc hx e)
      have h4 := rk_pos l c
      have h5 : 3 ≤ rk l y := by omega
      have h6 : (3 : ℝ) ≤ rk l y := by exact_mod_cast h5
      linarith
    · rw [if_neg h]
      have h5 : 2 ≤ rk l y := by omega
      have h6 : (2 : ℝ) ≤ rk l y := by exact_mod_cast h5
      linarith
  rw [P.Ex_add, P.Ex_const, P.s3_Ex_ite] at key
  exact key


/-- (12) for a minimal `y`: then `D_y = ∅`, `E T_y = 0` and `r = |D_x|`; `B = 1/b`. -/
theorem s3_bc124_min (I : Inputs) (hHQ : P.HQ) {x y : α} (hx : x ∈ P.S) (hy : P.IsMin y)
    (hxy : x ≠ y) (hh : P.h x < P.h y) :
    ∃ B : ℝ, 0 < B ∧ 1 / P.pf y ≤ B ∧
      1 + ((P.below x).card : ℝ) ≤ P.prec y x * B ∧
      P.h x + 153/1000 * ((P.below x).card : ℝ) ≤
        6141/20000 * (1 / P.pf y) + (6141/20000) ^ 2 * B ∧
      13859/20000 * B ≤ 1 / P.pf y ∧
      14581/100000 * B + 346475/1000000 + 153/1000 * ((P.below x).card : ℝ) ≤
        P.h y - P.h x := by
  have hbe := P.s3_below_eq_empty_of_min hy
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ :=
    P.bc124 I hHQ hx hy.1 hxy hh (by rw [hbe]; exact Finset.empty_subset _)
  have hfilt : (P.below x).filter (fun v => P.below y ⊆ P.below v) = P.below x := by
    apply Finset.filter_true_of_mem
    intro v _
    rw [hbe]
    exact Finset.empty_subset _
  have hT : P.Ex (fun l => (P.T y l : ℝ)) = 0 := by
    have hT0 : ∀ l, P.T y l = 0 := by
      intro l
      unfold T
      rw [hbe]
      rfl
    simp only [hT0, Nat.cast_zero]
    exact P.Ex_const 0
  rw [hfilt] at h2 h3 h5
  rw [hT, sub_zero] at h3
  have hB : ∀ c : ℝ, c / P.Pr (fun l => rk l y = rk l x + 1) =
      c * (1 / P.Pr (fun l => rk l y = rk l x + 1)) := fun c => (mul_one_div _ _).symm
  rw [hB] at h3 h4 h5
  have e2 : 6141/20000 * (1 / P.pf y) / (13859/20000) =
      6141/20000 * (1 / P.pf y) * (20000/13859) := by
    ring
  rw [e2] at h4
  refine ⟨1 / P.Pr (fun l => rk l y = rk l x + 1), by positivity,
    one_div_le_one_div_of_le h0 h1, ?_, h3, by linarith, h5⟩
  rw [mul_one_div, le_div_iff₀ h0]
  exact h2

/-- `h_i < i + 0.836` for every label `i`, including the artificial endpoint `n + 1`. -/
theorem s3_H_lt (L : P.Lab) (h11 : ∀ i, 1 ≤ i → i ≤ P.S.card → |L.H i - i| < 782/1000)
    (i : ℕ) (hi1 : 1 ≤ i) (hi : i ≤ P.S.card + 1) : L.H i < (i : ℝ) + 782/1000 := by
  rcases Nat.lt_or_ge i (P.S.card + 1) with h | h
  · have := h11 i hi1 (by omega)
    rw [abs_lt] at this
    linarith [this.2]
  · have e : i = P.S.card + 1 := by omega
    subst e
    rw [L.H_top]
    push_cast
    linarith

theorem s3_v_ne (L : P.Lab) {i j : ℕ} (hi : 1 ≤ i) (hij : i < j) (hj : j ≤ P.S.card) :
    L.v i ≠ L.v j := by
  intro h
  have := L.mono i j hi hij hj
  rw [h] at this
  exact lt_irrefl _ this

theorem s3_lt12 (L : P.Lab) (hn : 2 ≤ P.S.card) (h2 : ¬ P.IsMin (L.v 2)) :
    P.lt (L.v 1) (L.v 2) := by
  have hv2 := L.mem 2 (by norm_num) hn
  obtain ⟨z, hz, hzl⟩ : ∃ z ∈ P.S, P.lt z (L.v 2) := by
    by_contra hc
    push_neg at hc
    exact h2 ⟨hv2, hc⟩
  obtain ⟨i, hi1, hin, rfl⟩ := L.surj z hz
  have := L.lt_of_lt hi1 hin (by norm_num) hn hzl
  have e : i = 1 := by omega
  subst e
  exact hzl

/-- Section 3, first case: `3` is minimal and `1 ≺ 2`. -/
theorem s3_caseA (I : Inputs) (hHQ : P.HQ) (L : P.Lab)
    (h11 : ∀ i, 1 ≤ i → i ≤ P.S.card → |L.H i - i| < 782/1000)
    (hn3 : 3 ≤ P.S.card) (h3 : P.IsMin (L.v 3)) (h12 : P.lt (L.v 1) (L.v 2)) : False := by
  have hv1 := L.mem 1 le_rfl (by omega)
  have hv2 := L.mem 2 (by norm_num) (by omega)
  have hv3 := h3.1
  have hne13 := P.s3_v_ne L (i := 1) (j := 3) le_rfl (by norm_num) hn3
  have hne23 := P.s3_v_ne L (i := 2) (j := 3) (by norm_num) (by norm_num) hn3
  have hh23 := L.mono 2 3 (by norm_num) (by norm_num) hn3
  have hpq := L.minority I hHQ (i := 2) (j := 3) (by norm_num) (by norm_num) hn3
  obtain ⟨B, hB0, -, hBr, -, -, hgap⟩ := P.s3_bc124_min I hHQ hv2 h3 hne23 hh23
  have hr : (1 : ℝ) ≤ ((P.below (L.v 2)).card : ℝ) := by
    have : L.v 1 ∈ P.below (L.v 2) := Finset.mem_filter.2 ⟨hv1, h12⟩
    exact_mod_cast Finset.card_pos.2 ⟨_, this⟩
  have h2ge := P.s3_h_ge_two hv1 hv2 hv3 h12 hne13.symm
  -- `p = Pr(3 ◁ 2)`, `p B ≥ 1 + r ≥ 2`
  have hpB : 2 ≤ P.prec (L.v 3) (L.v 2) * B := by linarith
  have hp0 : 0 < P.prec (L.v 3) (L.v 2) := by
    by_contra hc
    push_neg at hc
    nlinarith [mul_le_mul_of_nonneg_right hc hB0.le]
  have hkey : 125/100 ≤ P.prec (L.v 3) (L.v 2) + 14581/100000 * B := by
    have h1 : 0 ≤ P.prec (L.v 3) (L.v 2) *
        (P.prec (L.v 3) (L.v 2) + 14581/100000 * B - 125/100) := by
      nlinarith [mul_nonneg (show (0 : ℝ) ≤ 31/100 - P.prec (L.v 3) (L.v 2) by linarith)
        (show (0 : ℝ) ≤ 94/100 - P.prec (L.v 3) (L.v 2) by linarith)]
    by_contra hc
    push_neg at hc
    have : P.prec (L.v 3) (L.v 2) *
        (P.prec (L.v 3) (L.v 2) + 14581/100000 * B - 125/100) < 0 :=
      mul_neg_of_pos_of_neg hp0 (by linarith)
    linarith
  have hH3 : 3749475/1000000 ≤ P.h (L.v 3) := by linarith
  -- `2 ◁ 3` forces `3` out of the first two places: `c ≤ (1 - p₃)²`
  have hA : P.Pr (fun l => ∃ a, l.head? = some a ∧ a ≠ L.v 3) *
      P.Pr (fun l => l.head? = some (L.v 3)) ≤
      P.Pr (fun l => (∃ a, l.head? = some a ∧ a ≠ L.v 3) ∧ l[1]? = some (L.v 3)) :=
    P.s3_second_ge I h3 (fun a => a ≠ L.v 3) (fun a h => h)
  rw [← P.pf_of_min h3] at hA
  have hsplit := P.Pr_and_add_and_not (fun l => ∃ a, l.head? = some a ∧ a ≠ L.v 3)
    (fun l => l[1]? = some (L.v 3))
  have hdisj := P.Pr_or (E := fun l => ∃ a, l.head? = some a ∧ a ≠ L.v 3)
    (F := fun l => l.head? = some (L.v 3)) (by
      rintro l _ ⟨⟨a, ha, hne⟩, h⟩
      rw [h] at ha
      exact hne (Option.some.inj ha).symm)
  have hle1 := P.Pr_le_one
    (fun l => (∃ a, l.head? = some a ∧ a ≠ L.v 3) ∨ l.head? = some (L.v 3))
  rw [← P.pf_of_min h3] at hdisj
  have hmono : P.prec (L.v 2) (L.v 3) ≤
      P.Pr (fun l => (∃ a, l.head? = some a ∧ a ≠ L.v 3) ∧ ¬ l[1]? = some (L.v 3)) := by
    apply P.Pr_mono
    intro l hl hlt
    have h1 := P.rk_lt_rk hl hv1 hv2 h12
    have h0 := rk_pos l (L.v 1)
    have hmem : L.v 3 ∈ l := ((P.mem_ext.1 hl).2.1 _).2 hv3
    obtain ⟨x, hx⟩ : ∃ x, l.head? = some x := by
      cases l with
      | nil => simp at hmem
      | cons x xs => exact ⟨x, rfl⟩
    refine ⟨⟨x, hx, ?_⟩, ?_⟩
    · rintro rfl
      have := (P.s3_head?_eq_some_iff_rk hl hv3).1 hx
      omega
    · intro hc
      have := (P.s3_getElem?_eq_some_iff_rk hl hv3 1).1 hc
      omega
  have hprec := P.prec_add_prec hv2 hv3 hne23
  have hp3pos := P.pf_pos hv3
  have hp3le := P.pf_le_one (L.v 3)
  have hA0 := P.Pr_nonneg (fun l => ∃ a, l.head? = some a ∧ a ≠ L.v 3)
  have hA1 : P.Pr (fun l => ∃ a, l.head? = some a ∧ a ≠ L.v 3) ≤ 1 - P.pf (L.v 3) := by
    linarith
  have hsq : 13859/20000 ≤ (1 - P.pf (L.v 3)) ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_right hA1 (show 0 ≤ 1 - P.pf (L.v 3) by linarith)]
  have hp3 : P.pf (L.v 3) < 10/59 := by
    by_contra hc
    push_neg at hc
    nlinarith [mul_nonneg (show (0 : ℝ) ≤ P.pf (L.v 3) - 10/59 by linarith)
      (show (0 : ℝ) ≤ 108/59 - P.pf (L.v 3) by linarith)]
  have hmu : 59/10 ≤ 1 / P.pf (L.v 3) := by
    rw [le_div_iff₀ hp3pos]
    linarith
  have g : 11858/100000 * (1 / P.pf (L.v 3)) + 44/100 ≤ L.H (3 + 1) - P.h (L.v 3) := by
    have := ((L.gap I hHQ 3 hn3).2.1 (by norm_num)).2.2.1 (by linarith)
    rwa [L.H_of_le (by norm_num) hn3] at this
  have hup := P.s3_H_lt L h11 (3 + 1) (by norm_num) (by omega)
  have e4 : ((3 + 1 : ℕ) : ℝ) = 4 := by norm_num
  linarith

/-- Section 3, second case: `1, 2, 3` are all minimal. -/
theorem s3_caseB (I : Inputs) (hHQ : P.HQ) (L : P.Lab)
    (h11 : ∀ i, 1 ≤ i → i ≤ P.S.card → |L.H i - i| < 782/1000)
    (hn3 : 3 ≤ P.S.card) (h2 : P.IsMin (L.v 2)) (h3 : P.IsMin (L.v 3)) : False := by
  have hv1 := L.mem 1 le_rfl (by omega)
  have hv2 := h2.1
  have hv3 := h3.1
  have hne12 := P.s3_v_ne L (i := 1) (j := 2) le_rfl (by norm_num) (by omega)
  have hne13 := P.s3_v_ne L (i := 1) (j := 3) le_rfl (by norm_num) hn3
  have hne23 := P.s3_v_ne L (i := 2) (j := 3) (by norm_num) (by norm_num) hn3
  have hh23 := L.mono 2 3 (by norm_num) (by norm_num) hn3
  have hpq := L.minority I hHQ (i := 1) (j := 2) le_rfl (by norm_num) (by omega)
  -- prefixes `2` and `32` both give `2 ◁ 1`: `a (1 + z) ≤ q`
  have hAeq : P.Pr (fun l => ∃ a, l.head? = some a ∧ a = L.v 3) = P.pf (L.v 3) := by
    rw [P.pf_of_min h3]
    apply P.Pr_congr
    intro l _
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact ha
    · intro h
      exact ⟨_, h, rfl⟩
  have hsec : P.Pr (fun l => ∃ a, l.head? = some a ∧ a = L.v 3) *
      P.Pr (fun l => l.head? = some (L.v 2)) ≤
      P.Pr (fun l => (∃ a, l.head? = some a ∧ a = L.v 3) ∧ l[1]? = some (L.v 2)) :=
    P.s3_second_ge I h2 (fun a => a = L.v 3) (fun a ha => by rw [ha]; exact hne23.symm)
  have hor := P.Pr_or (E := fun l => l.head? = some (L.v 2))
    (F := fun l => (∃ a, l.head? = some a ∧ a = L.v 3) ∧ l[1]? = some (L.v 2)) (by
      rintro l _ ⟨h1, ⟨a, ha, rfl⟩, _⟩
      rw [h1] at ha
      exact hne23 (Option.some.inj ha))
  have hmono : P.Pr (fun l => l.head? = some (L.v 2) ∨
      ((∃ a, l.head? = some a ∧ a = L.v 3) ∧ l[1]? = some (L.v 2))) ≤
      P.prec (L.v 2) (L.v 1) := by
    apply P.Pr_mono
    intro l hl h
    have hr1 := rk_pos l (L.v 1)
    have hn12 : rk l (L.v 1) ≠ rk l (L.v 2) := fun e => hne12 (P.rk_inj hl hv1 hv2 e)
    have hn13 : rk l (L.v 1) ≠ rk l (L.v 3) := fun e => hne13 (P.rk_inj hl hv1 hv3 e)
    rcases h with h | ⟨⟨a, ha, rfl⟩, hc⟩
    · have := (P.s3_head?_eq_some_iff_rk hl hv2).1 h
      omega
    · have e1 := (P.s3_head?_eq_some_iff_rk hl hv3).1 ha
      have e2 := (P.s3_getElem?_eq_some_iff_rk hl hv2 1).1 hc
      omega
  rw [hor, ← P.pf_of_min h2] at hmono
  rw [hAeq, ← P.pf_of_min h2] at hsec
  have haz : P.pf (L.v 2) + P.pf (L.v 3) * P.pf (L.v 2) ≤ 6141/20000 := by linarith
  have ha0 := P.pf_pos hv2
  have hz0 := P.pf_pos hv3
  have h2ge := P.s3_h_ge_four h2
  obtain ⟨B, hB0, hBZ, -, hH, -, hgap⟩ := P.s3_bc124_min I hHQ hv2 h3 hne23 hh23
  have hr0 : (0 : ℝ) ≤ ((P.below (L.v 2)).card : ℝ) := Nat.cast_nonneg _
  obtain ⟨g1, -, g3, g4⟩ := (L.gap I hHQ 3 hn3).2.1 (by norm_num)
  rw [L.H_of_le (by norm_num) hn3] at g1 g3 g4
  have hw3 := P.h_eq_w_of_min h3
  have hup := P.s3_H_lt L h11 (3 + 1) (by norm_num) (by omega)
  have e4 : ((3 + 1 : ℕ) : ℝ) = 4 := by norm_num
  have hzZ : P.pf (L.v 3) * (1 / P.pf (L.v 3)) = 1 := by field_simp
  rcases le_or_gt (P.pf (L.v 3)) (200/1213) with hz1 | hz1
  · -- `z ≤ 1/6.065`: first form of (12)
    have hZ61 : 1213/200 ≤ 1 / P.pf (L.v 3) := by
      rw [le_div_iff₀ hz0]
      linarith
    have g := g4 (by linarith)
    have hX : 0 < 26439/100000 * (1 / P.pf (L.v 3)) - 6 * P.pf (L.v 2) - 1/1000 := by
      have e : (26439/100000 * (1 / P.pf (L.v 3)) - 6 * P.pf (L.v 2) - 1/1000) *
          (1 + P.pf (L.v 3)) =
          26439/100000 * (1 / P.pf (L.v 3)) + 26439/100000 * (P.pf (L.v 3) * (1 / P.pf (L.v 3)))
            - 6 * (P.pf (L.v 2) + P.pf (L.v 3) * P.pf (L.v 2)) - 1/1000
            - 1/1000 * P.pf (L.v 3) := by ring
      have hpos : 0 < (26439/100000 * (1 / P.pf (L.v 3)) - 6 * P.pf (L.v 2) - 1/1000) *
          (1 + P.pf (L.v 3)) := by
        rw [e, hzZ]
        linarith
      by_contra hc
      push_neg at hc
      nlinarith [mul_le_mul_of_nonneg_right hc (show (0 : ℝ) ≤ 1 + P.pf (L.v 3) by linarith)]
    linarith
  rcases le_or_gt (P.pf (L.v 3)) (1/6) with hz2 | hz2
  · -- `1/6.065 < z ≤ 1/6`
    have hZ6 : 6 ≤ 1 / P.pf (L.v 3) := by
      rw [le_div_iff₀ hz0]
      linarith
    have hZ61 : 1 / P.pf (L.v 3) ≤ 1213/200 := by
      rw [div_le_iff₀ hz0]
      linarith
    have g := g4 hZ6
    have ha1 : P.pf (L.v 2) * (200/1213) ≤ P.pf (L.v 2) * P.pf (L.v 3) :=
      mul_le_mul_of_nonneg_left hz1.le ha0.le
    linarith
  rcases le_or_gt (P.pf (L.v 3)) (343/2000) with hz3 | hz3
  · -- `1/6 < z ≤ .1715`
    have hZ5 : 2000/343 ≤ 1 / P.pf (L.v 3) := by
      rw [le_div_iff₀ hz0]
      linarith
    have hZ6 : 1 / P.pf (L.v 3) ≤ 6 := by
      rw [div_le_iff₀ hz0]
      linarith
    have g := g3 (by linarith)
    have ha1 : P.pf (L.v 2) * (1/6) ≤ P.pf (L.v 2) * P.pf (L.v 3) :=
      mul_le_mul_of_nonneg_left hz2.le ha0.le
    linarith
  · -- `z > .1715`
    have hZ : 1 / P.pf (L.v 3) ≤ 2000/343 := by
      rw [div_le_iff₀ hz0]
      linarith
    have ha1 : P.pf (L.v 2) * (343/2000) ≤ P.pf (L.v 2) * P.pf (L.v 3) :=
      mul_le_mul_of_nonneg_left hz3.le ha0.le
    linarith

/-- Section 3, third case: the earliest minimal element after `2` is `y = k + 1 ≥ 4`. -/
theorem s3_caseC (I : Inputs) (hHQ : P.HQ) (L : P.Lab)
    (h11 : ∀ i, 1 ≤ i → i ≤ P.S.card → |L.H i - i| < 782/1000)
    {k : ℕ} (hk3 : 3 ≤ k) (hkn : k + 1 ≤ P.S.card) (hy : P.IsMin (L.v (k + 1)))
    (hx : ¬ P.IsMin (L.v k)) : False := by
  have hn2 : 2 ≤ P.S.card := by omega
  have hvx := L.mem k (by omega) (by omega)
  have hvy := hy.1
  have hv1 := L.mem 1 le_rfl (by omega)
  have hv2 := L.mem 2 (by norm_num) hn2
  have hxy := P.s3_v_ne L (i := k) (j := k + 1) (by omega) (by omega) hkn
  have hhxy := L.mono k (k + 1) (by omega) (by omega) hkn
  obtain ⟨B, hB0, hBZ, -, hH, hHc, hgap⟩ := P.s3_bc124_min I hHQ hvx hy hxy hhxy
  have hr : (1 : ℝ) ≤ ((P.below (L.v k)).card : ℝ) := by
    obtain ⟨z, hz, hzx⟩ : ∃ z ∈ P.S, P.lt z (L.v k) := by
      by_contra hc
      push_neg at hc
      exact hx ⟨hvx, hc⟩
    exact_mod_cast Finset.card_pos.2 ⟨z, Finset.mem_filter.2 ⟨hz, hzx⟩⟩
  have hpfy0 := P.pf_pos hvy
  have hy1 : L.v (k + 1) ≠ L.v 1 := (P.s3_v_ne L (i := 1) (j := k + 1) le_rfl (by omega) hkn).symm
  have hy2 : L.v (k + 1) ≠ L.v 2 :=
    (P.s3_v_ne L (i := 2) (j := k + 1) (by norm_num) (by omega) hkn).symm
  -- for `k = 3`: `p_y > 1/8.564` from (1) and (11)
  have hpfy : k = 3 → 11/100 < P.pf (L.v (k + 1)) := by
    intro hk
    have hk' : (k : ℝ) = 3 := by exact_mod_cast hk
    have hw := P.w_ge hvy
    have hwh := P.h_eq_w_of_min hy
    have h4 := h11 (k + 1) (by omega) hkn
    rw [L.H_of_le (by omega) hkn, abs_lt] at h4
    push_cast at h4
    have hlt : 1 / P.pf (L.v (k + 1)) < 8564/1000 := by linarith [h4.2]
    rw [div_lt_iff₀ hpfy0] at hlt
    linarith
  have hh2 : 2 ≤ P.h (L.v 2) ∧ (k = 3 → 211/100 ≤ P.h (L.v 2)) := by
    by_cases h2m : P.IsMin (L.v 2)
    · have hle : P.pf (L.v 2) ≤ 6141/20000 := by
        have := L.minority I hHQ (i := 1) (j := 2) le_rfl (by norm_num) hn2
        refine le_trans ?_ this
        rw [P.pf_of_min h2m]
        apply P.Pr_mono
        intro l hl h
        have e := (P.s3_head?_eq_some_iff_rk hl hv2).1 h
        have hn12 : rk l (L.v 1) ≠ rk l (L.v 2) := fun e' =>
          (P.s3_v_ne L (i := 1) (j := 2) le_rfl (by norm_num) hn2) (P.rk_inj hl hv1 hv2 e')
        have := rk_pos l (L.v 1)
        omega
      have := P.s3_h_ge_four h2m
      exact ⟨by linarith, fun _ => by linarith⟩
    · have h12 := P.s3_lt12 L hn2 h2m
      have hge := P.s3_h_ge_two hv1 hv2 hvy h12 hy1
      have hpp : P.pf (L.v (k + 1)) ≤ P.prec (L.v (k + 1)) (L.v 2) := by
        rw [P.pf_of_min hy]
        apply P.Pr_mono
        intro l hl h
        have := (P.s3_head?_eq_some_iff_rk hl hvy).1 h
        have := P.rk_lt_rk hl hv1 hv2 h12
        have := rk_pos l (L.v 1)
        omega
      refine ⟨by linarith, fun hk => ?_⟩
      have := hpfy hk
      linarith
  have hsub := L.H_sub_ge I hHQ (i := 2) (j := k) (by omega) (by omega)
  rw [L.H_of_le (i := 2) (by norm_num) (by omega), L.H_of_le (i := k) (by omega) (by omega)] at hsub
  push_cast at hsub
  have hHx : 29212/10000 ≤ P.h (L.v k) := by
    rcases (show k = 3 ∨ 4 ≤ k by omega) with hk | hk
    · have := hh2.2 hk
      have hk' : (k : ℝ) = 3 := by exact_mod_cast hk
      rw [hk'] at hsub
      linarith
    · have : (4 : ℝ) ≤ k := by exact_mod_cast hk
      nlinarith [hh2.1]
  have hZ6 : 6 ≤ 1 / P.pf (L.v (k + 1)) := by linarith
  have g : 11858/100000 * (1 / P.pf (L.v (k + 1))) + 454/1000 ≤
      L.H (k + 1 + 1) - P.h (L.v (k + 1)) := by
    have := ((L.gap I hHQ (k + 1) hkn).2.1 (by omega)).2.2.2 hZ6
    rwa [L.H_of_le (by omega) hkn] at this
  have hup := P.s3_H_lt L h11 (k + 1 + 1) (by omega) (by omega)
  push_cast at hup
  rcases (show k = 3 ∨ 4 ≤ k by omega) with hk | hk
  · have hk' : (k : ℝ) = 3 := by exact_mod_cast hk
    linarith
  · have : (4 : ℝ) ≤ k := by exact_mod_cast hk
    linarith [hh2.1]

/-- Section 3. -/
theorem sec3 (I : Inputs) (hHQ : P.HQ) (L : P.Lab)
    (h11 : ∀ i, 1 ≤ i → i ≤ P.S.card → |L.H i - i| < 782/1000)
    (hmin : ∃ a b, a ≠ b ∧ P.IsMin a ∧ P.IsMin b) :
    2 ≤ P.S.card ∧ ∀ a, P.IsMin a ↔ (a = L.v 1 ∨ a = L.v 2) := by
  obtain ⟨a0, b0, hab, ha0, hb0⟩ := hmin
  have hn : 2 ≤ P.S.card := by
    have hsub : ({a0, b0} : Finset α) ⊆ P.S := by
      intro z hz
      rw [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact ha0.1
      · exact hb0.1
    have := Finset.card_le_card hsub
    rwa [Finset.card_pair hab] at this
  -- no minimal element carries a label `≥ 3`
  have key : ∀ m, 3 ≤ m → m ≤ P.S.card → ¬ P.IsMin (L.v m) := by
    intro m0 hm03 hm0n hm0
    have hex : ∃ m, 3 ≤ m ∧ m ≤ P.S.card ∧ P.IsMin (L.v m) := ⟨m0, hm03, hm0n, hm0⟩
    obtain ⟨m, ⟨hm3, hmn, hmM⟩, hmmin⟩ : ∃ m, (3 ≤ m ∧ m ≤ P.S.card ∧ P.IsMin (L.v m)) ∧
        ∀ k < m, ¬ (3 ≤ k ∧ k ≤ P.S.card ∧ P.IsMin (L.v k)) :=
      ⟨Nat.find hex, Nat.find_spec hex, fun k hk => Nat.find_min hex hk⟩
    rcases (show m = 3 ∨ 4 ≤ m by omega) with h3 | h4
    · subst h3
      by_cases h2 : P.IsMin (L.v 2)
      · exact P.s3_caseB I hHQ L h11 hmn h2 hmM
      · exact P.s3_caseA I hHQ L h11 hmn hmM (P.s3_lt12 L hn h2)
    · obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
      have hxk : ¬ P.IsMin (L.v k) := fun hk' => hmmin k (by omega) ⟨by omega, by omega, hk'⟩
      exact P.s3_caseC I hHQ L h11 (k := k) (by omega) hmn hmM hxk
  have fwd : ∀ a, P.IsMin a → a = L.v 1 ∨ a = L.v 2 := by
    intro a ha
    obtain ⟨i, hi1, hin, rfl⟩ := L.surj a ha.1
    by_contra hne
    push_neg at hne
    have h3i : 3 ≤ i := by
      by_contra hlt
      push_neg at hlt
      interval_cases i
      · exact hne.1 rfl
      · exact hne.2 rfl
    exact key i h3i hin ha
  refine ⟨hn, fun a => ⟨fwd a, fun ha => ?_⟩⟩
  rcases ha with rfl | rfl
  · exact L.v_one_min (by omega)
  · rcases fwd a0 ha0 with h | h
    · rcases fwd b0 hb0 with h' | h'
      · exact absurd (h.trans h'.symm) hab
      · rw [← h']
        exact hb0
    · rw [← h]
      exact ha0

end FP

end OneThird
