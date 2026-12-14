import OneThird.Ext

/-!
# Erasing and re-inserting one element (uniform insertion, Bai–Chan Lemma 5.2)

For `a ∈ P.S`, every linear extension of `P` is obtained in exactly one way by inserting `a`
into a linear extension `l'` of `P.er a` at a 0-based index `k` with `lo ≤ k ≤ hi`.
-/

open Finset

namespace OneThird

open scoped Classical

variable {α : Type*} [DecidableEq α]

/-! ### List lemmas -/

omit [DecidableEq α] in
theorem list_insertIdx_eq_take_drop (l : List α) {k : ℕ} (a : α) (hk : k ≤ l.length) :
    l.insertIdx k a = l.take k ++ a :: l.drop k := by
  induction l generalizing k with
  | nil =>
    simp only [List.length_nil, Nat.le_zero] at hk
    subst hk
    simp
  | cons b t ih =>
    cases k with
    | zero => simp
    | succ k =>
      rw [List.insertIdx_succ_cons, ih (by simpa using hk)]
      simp

theorem list_idxOf_take_drop (l : List α) (k : ℕ) (z : α) :
    l.idxOf z = if z ∈ l.take k then (l.take k).idxOf z
      else (l.drop k).idxOf z + (l.take k).length := by
  conv_lhs => rw [← List.take_append_drop k l]
  rw [List.idxOf_append]

theorem list_mem_take_iff {l : List α} {z : α} (hz : z ∈ l) (k : ℕ) :
    z ∈ l.take k ↔ l.idxOf z < k := by
  constructor
  · intro h
    have h1 := list_idxOf_take_drop l k z
    rw [ite_eq_left h] at h1
    have h2 := List.idxOf_lt_length_of_mem h
    have h3 : (l.take k).length ≤ k := by simp
    omega
  · intro h
    by_contra hn
    rcases le_or_gt k l.length with hk | hk
    · have h1 := list_idxOf_take_drop l k z
      rw [ite_eq_right hn] at h1
      have : (l.take k).length = k := by simp [hk]
      omega
    · exact hn (by rw [List.take_of_length_le hk.le]; exact hz)

theorem list_idxOf_insertIdx_self {l : List α} {a : α} (ha : a ∉ l) {k : ℕ}
    (hk : k ≤ l.length) : (l.insertIdx k a).idxOf a = k := by
  rw [list_insertIdx_eq_take_drop l a hk, List.idxOf_append,
    ite_eq_right (fun h => ha (List.mem_of_mem_take h)), List.idxOf_cons_self]
  simp [hk]

theorem list_idxOf_insertIdx_of_mem {l : List α} {a z : α} (ha : a ∉ l) (hz : z ∈ l) {k : ℕ}
    (hk : k ≤ l.length) :
    (l.insertIdx k a).idxOf z = if l.idxOf z < k then l.idxOf z else l.idxOf z + 1 := by
  have hza : a ≠ z := fun h => ha (h ▸ hz)
  rw [list_insertIdx_eq_take_drop l a hk, List.idxOf_append, List.idxOf_cons_ne _ hza]
  have h1 := list_idxOf_take_drop l k z
  have hlen : (l.take k).length = k := by simp [hk]
  by_cases hm : z ∈ l.take k
  · have h2 := (list_mem_take_iff hz k).1 hm
    rw [ite_eq_left hm, ite_eq_left h2]
    rw [ite_eq_left hm] at h1
    exact h1.symm
  · have h2 := mt (list_mem_take_iff hz k).2 hm
    rw [ite_eq_right hm, ite_eq_right h2]
    rw [ite_eq_right hm] at h1
    omega

theorem list_erase_insertIdx {l : List α} {a : α} (ha : a ∉ l) {k : ℕ} (hk : k ≤ l.length) :
    (l.insertIdx k a).erase a = l := by
  rw [list_insertIdx_eq_take_drop l a hk,
    List.erase_append_right _ (fun h => ha (List.mem_of_mem_take h)),
    List.erase_cons_head, List.take_append_drop]

theorem list_insertIdx_erase_idxOf {l : List α} {a : α} (ha : a ∈ l) :
    (l.erase a).insertIdx (l.idxOf a) a = l := by
  induction l with
  | nil => simp at ha
  | cons b t ih =>
    by_cases hb : b = a
    · subst hb
      rw [List.erase_cons_head, List.idxOf_cons_self, List.insertIdx_zero]
    · have hat : a ∈ t := by
        rcases List.mem_cons.1 ha with h | h
        · exact absurd h.symm hb
        · exact h
      rw [List.erase_cons_tail (by simpa using hb), List.idxOf_cons_ne _ hb, Nat.succ_eq_add_one,
        List.insertIdx_succ_cons, ih hat]

theorem sum_ite_le_one {ι : Type*} (s : Finset ι) (p : ι → Prop) {_ : DecidablePred p}
    (h : ∀ x ∈ s, ∀ y ∈ s, p x → p y → x = y) : ∑ x ∈ s, (if p x then (1 : ℝ) else 0) ≤ 1 := by
  rw [Finset.sum_boole, Nat.cast_le_one, Finset.card_le_one]
  intro x hx y hy
  rw [Finset.mem_filter] at hx hy
  exact h x hx.1 y hy.1 hx.2 hy.2

omit [DecidableEq α] in
theorem sum_Icc_shift (lo n : ℕ) :
    ∑ k ∈ Icc lo (lo + n), ((k : ℝ) + 1 - lo) = ((n : ℝ) + 1) * ((n : ℝ) + 2) / 2 := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [← Nat.add_assoc, Finset.sum_Icc_succ_top (by omega), ih]
    push_cast
    ring

namespace FP

variable (P : FP α)

/-- `P` with `a` erased. -/
def er (a : α) : FP α := P.restrict (P.S.erase a)

/-- Lowest legal 0-based insertion index of `a` into `l'`: the number of entries of `l'` up to
and including the last predecessor of `a`. -/
noncomputable def lo (a : α) (l' : List α) : ℕ := (P.below a).sup (rk l')

/-- Highest legal 0-based insertion index of `a` into `l'`: the index of the first successor of
`a` in `l'`, or the length of `l'`. -/
noncomputable def hi (a : α) (l' : List α) : ℕ :=
  (insert l'.length ((P.above a).image (fun z => l'.idxOf z))).min' (insert_nonempty _ _)

/-- Number of legal slots for `a` after erasing it from `l`. -/
noncomputable def Jl (a : α) (l : List α) : ℕ := P.hi a (l.erase a) - P.lo a (l.erase a) + 1

/-! ### Auxiliary facts -/

omit [DecidableEq α] in
theorem mem_below {a z : α} : z ∈ P.below a ↔ z ∈ P.S ∧ P.lt z a := Finset.mem_filter

omit [DecidableEq α] in
theorem mem_above {a z : α} : z ∈ P.above a ↔ z ∈ P.S ∧ P.lt a z := Finset.mem_filter

theorem below_mem_erase {a z : α} (hz : z ∈ P.below a) : z ∈ P.S.erase a := by
  rw [P.mem_below] at hz
  refine Finset.mem_erase.2 ⟨?_, hz.1⟩
  rintro rfl
  exact P.irrefl _ hz.2

theorem above_mem_erase {a z : α} (hz : z ∈ P.above a) : z ∈ P.S.erase a := by
  rw [P.mem_above] at hz
  refine Finset.mem_erase.2 ⟨?_, hz.1⟩
  rintro rfl
  exact P.irrefl _ hz.2

theorem mem_of_er {a : α} {l' : List α} (hl' : l' ∈ (P.er a).ext) {x : α}
    (hx : x ∈ P.S.erase a) : x ∈ l' :=
  (((P.er a).mem_ext.1 hl').2.1 x).2 hx

theorem mem_erase_of_er {a : α} {l' : List α} (hl' : l' ∈ (P.er a).ext) {x : α}
    (hx : x ∈ l') : x ∈ P.S.erase a :=
  (((P.er a).mem_ext.1 hl').2.1 x).1 hx

theorem not_mem_of_er {a : α} {l' : List α} (hl' : l' ∈ (P.er a).ext) : a ∉ l' := by
  intro h
  have := P.mem_erase_of_er hl' h
  simp at this

theorem length_of_er {a : α} (ha : a ∈ P.S) {l' : List α} (hl' : l' ∈ (P.er a).ext) :
    l'.length + 1 = P.S.card := by
  have h := ((P.er a).mem_ext.1 hl').length
  have h2 : (P.er a).S.card = P.S.card - 1 := Finset.card_erase_of_mem ha
  have h3 : 0 < P.S.card := Finset.card_pos.2 ⟨a, ha⟩
  omega

theorem rk_le_lo {a z : α} {l' : List α} (hz : z ∈ P.below a) : rk l' z ≤ P.lo a l' :=
  Finset.le_sup hz

theorem hi_le_idxOf {a y : α} {l' : List α} (hy : y ∈ P.above a) : P.hi a l' ≤ l'.idxOf y :=
  Finset.min'_le _ _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hy))

theorem pairwise_of_idxOf {l : List α} (hnd : l.Nodup)
    (h : ∀ x ∈ l, ∀ y ∈ l, P.lt x y → l.idxOf x < l.idxOf y) :
    l.Pairwise (fun a b => ¬ P.lt b a) := by
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij hlt
  have h1 := h _ (List.getElem_mem hj) _ (List.getElem_mem hi) hlt
  rw [hnd.idxOf_getElem, hnd.idxOf_getElem] at h1
  omega

/-! ### Main statements -/

theorem lo_le_hi {a : α} (ha : a ∈ P.S) {l' : List α} (hl' : l' ∈ (P.er a).ext) :
    P.lo a l' ≤ P.hi a l' := by
  have hlen := ((P.er a).mem_ext.1 hl').length
  apply Finset.sup_le
  intro z hz
  apply Finset.le_min'
  intro y hy
  rw [Finset.mem_insert, Finset.mem_image] at hy
  have hzS : z ∈ (P.er a).S := P.below_mem_erase hz
  rcases hy with rfl | ⟨u, hu, rfl⟩
  · have := (P.er a).rk_le hl' hzS
    omega
  · have huS : u ∈ (P.er a).S := P.above_mem_erase hu
    have := (P.er a).rk_lt_rk hl' hzS huS
      (P.trans ((P.mem_below).1 hz).2 ((P.mem_above).1 hu).2)
    unfold rk at this ⊢
    omega

theorem hi_le_length {a : α} (l' : List α) : P.hi a l' ≤ l'.length :=
  Finset.min'_le _ _ (Finset.mem_insert_self _ _)

theorem insertIdx_mem_ext {a : α} (ha : a ∈ P.S) {l' : List α} (hl' : l' ∈ (P.er a).ext) {k : ℕ}
    (hk1 : P.lo a l' ≤ k) (hk2 : k ≤ P.hi a l') : l'.insertIdx k a ∈ P.ext := by
  have hext := (P.er a).mem_ext.1 hl'
  have han := P.not_mem_of_er hl'
  have hk : k ≤ l'.length := le_trans hk2 (P.hi_le_length l')
  have hnd : (l'.insertIdx k a).Nodup :=
    (List.perm_insertIdx a l' hk).nodup_iff.2 (List.nodup_cons.2 ⟨han, hext.1⟩)
  have hmem : ∀ x, x ∈ l'.insertIdx k a ↔ x ∈ P.S := by
    intro x
    rw [List.mem_insertIdx hk]
    constructor
    · rintro (rfl | h)
      · exact ha
      · exact (Finset.mem_erase.1 (P.mem_erase_of_er hl' h)).2
    · intro h
      by_cases hx : x = a
      · exact Or.inl hx
      · exact Or.inr (P.mem_of_er hl' (Finset.mem_erase.2 ⟨hx, h⟩))
  rw [P.mem_ext]
  refine ⟨hnd, hmem, P.pairwise_of_idxOf hnd ?_⟩
  intro x hx y hy hxy
  have hxS := (hmem x).1 hx
  have hyS := (hmem y).1 hy
  rcases (List.mem_insertIdx hk).1 hx with hxa | hxl <;>
    rcases (List.mem_insertIdx hk).1 hy with hya | hyl
  · subst hxa hya
    exact absurd hxy (P.irrefl _)
  · subst hxa
    have h1 := P.hi_le_idxOf (l' := l') ((P.mem_above).2 ⟨hyS, hxy⟩)
    rw [list_idxOf_insertIdx_self han hk, list_idxOf_insertIdx_of_mem han hyl hk]
    split_ifs <;> omega
  · subst hya
    have h1 := P.rk_le_lo (l' := l') ((P.mem_below).2 ⟨hxS, hxy⟩)
    unfold rk at h1
    rw [list_idxOf_insertIdx_self han hk, list_idxOf_insertIdx_of_mem han hxl hk]
    split_ifs <;> omega
  · have h1 := (P.er a).rk_lt_rk hl' (P.mem_erase_of_er hl' hxl) (P.mem_erase_of_er hl' hyl) hxy
    unfold rk at h1
    rw [list_idxOf_insertIdx_of_mem han hxl hk, list_idxOf_insertIdx_of_mem han hyl hk]
    split_ifs <;> omega

theorem erase_mem_ext {a : α} (ha : a ∈ P.S) {l : List α} (hl : l ∈ P.ext) :
    l.erase a ∈ (P.er a).ext := by
  have h := P.mem_ext.1 hl
  rw [(P.er a).mem_ext]
  refine ⟨h.1.erase a, ?_, h.2.2.sublist List.erase_sublist⟩
  intro x
  rw [h.1.mem_erase_iff, h.2.1 x]
  show x ≠ a ∧ x ∈ P.S ↔ x ∈ P.S.erase a
  rw [Finset.mem_erase]

/-- Converse of `insertIdx_mem_ext`: a legal insertion index lies between `lo` and `hi`. -/
theorem lo_le_and_le_hi_of_mem {a : α} (ha : a ∈ P.S) {l' : List α}
    (hl' : l' ∈ (P.er a).ext) {k : ℕ} (hk : k ≤ l'.length) (h : l'.insertIdx k a ∈ P.ext) :
    P.lo a l' ≤ k ∧ k ≤ P.hi a l' := by
  have han := P.not_mem_of_er hl'
  constructor
  · apply Finset.sup_le
    intro z hz
    have hzl : z ∈ l' := P.mem_of_er hl' (P.below_mem_erase hz)
    have h1 := P.rk_lt_rk h ((P.mem_below).1 hz).1 ha ((P.mem_below).1 hz).2
    unfold rk at h1 ⊢
    rw [list_idxOf_insertIdx_self han hk, list_idxOf_insertIdx_of_mem han hzl hk] at h1
    split_ifs at h1 <;> omega
  · apply Finset.le_min'
    intro y hy
    rw [Finset.mem_insert, Finset.mem_image] at hy
    rcases hy with rfl | ⟨u, hu, rfl⟩
    · exact hk
    · have hul : u ∈ l' := P.mem_of_er hl' (P.above_mem_erase hu)
      have h1 := P.rk_lt_rk h ha ((P.mem_above).1 hu).1 ((P.mem_above).1 hu).2
      unfold rk at h1
      rw [list_idxOf_insertIdx_self han hk, list_idxOf_insertIdx_of_mem han hul hk] at h1
      split_ifs at h1 <;> omega

theorem idxOf_mem_Icc {a : α} (ha : a ∈ P.S) {l : List α} (hl : l ∈ P.ext) :
    l.idxOf a ∈ Icc (P.lo a (l.erase a)) (P.hi a (l.erase a)) := by
  have hal : a ∈ l := ((P.mem_ext.1 hl).2.1 a).2 ha
  have h1 := P.erase_mem_ext ha hl
  have hk : l.idxOf a ≤ (l.erase a).length := by
    rw [List.length_erase_of_mem hal]
    have := List.idxOf_lt_length_of_mem hal
    omega
  have h2 : (l.erase a).insertIdx (l.idxOf a) a ∈ P.ext := by
    rw [list_insertIdx_erase_idxOf hal]
    exact hl
  exact Finset.mem_Icc.2 (P.lo_le_and_le_hi_of_mem ha h1 hk h2)

/-- The insertion bijection, as a change of summation. -/
theorem sum_ext_insert {a : α} (ha : a ∈ P.S) (F : List α → ℝ) :
    ∑ l ∈ P.ext, F l =
      ∑ l' ∈ (P.er a).ext, ∑ k ∈ Icc (P.lo a l') (P.hi a l'), F (l'.insertIdx k a) := by
  rw [Finset.sum_sigma']
  refine Finset.sum_nbij' (fun l => (⟨l.erase a, l.idxOf a⟩ : Σ _ : List α, ℕ))
    (fun x => x.1.insertIdx x.2 a) ?_ ?_ ?_ ?_ ?_
  · intro l hl
    rw [Finset.mem_sigma]
    exact ⟨P.erase_mem_ext ha hl, P.idxOf_mem_Icc ha hl⟩
  · intro x hx
    rw [Finset.mem_sigma, Finset.mem_Icc] at hx
    exact P.insertIdx_mem_ext ha hx.1 hx.2.1 hx.2.2
  · intro l hl
    exact list_insertIdx_erase_idxOf (((P.mem_ext.1 hl).2.1 a).2 ha)
  · intro x hx
    rw [Finset.mem_sigma, Finset.mem_Icc] at hx
    have han := P.not_mem_of_er hx.1
    have hk : x.2 ≤ x.1.length := le_trans hx.2.2 (P.hi_le_length _)
    exact Sigma.ext (list_erase_insertIdx han hk) (heq_of_eq (list_idxOf_insertIdx_self han hk))
  · intro l hl
    show F l = F ((l.erase a).insertIdx (l.idxOf a) a)
    rw [list_insertIdx_erase_idxOf (((P.mem_ext.1 hl).2.1 a).2 ha)]

theorem rk_insertIdx_self {a : α} {l' : List α} (ha : a ∉ l') {k : ℕ} (hk : k ≤ l'.length) :
    rk (l'.insertIdx k a) a = k + 1 := by
  unfold rk
  rw [list_idxOf_insertIdx_self ha hk]

theorem rk_insertIdx_of_mem {a z : α} {l' : List α} (ha : a ∉ l') (hz : z ∈ l') {k : ℕ}
    (hk : k ≤ l'.length) :
    rk (l'.insertIdx k a) z = if l'.idxOf z < k then rk l' z else rk l' z + 1 := by
  unfold rk
  rw [list_idxOf_insertIdx_of_mem ha hz hk]
  split_ifs <;> rfl

theorem erase_insertIdx {a : α} {l' : List α} (ha : a ∉ l') {k : ℕ} (hk : k ≤ l'.length) :
    (l'.insertIdx k a).erase a = l' :=
  list_erase_insertIdx ha hk

theorem T_insertIdx {a : α} (ha : a ∈ P.S) {l' : List α} (hl' : l' ∈ (P.er a).ext) {k : ℕ}
    (hk1 : P.lo a l' ≤ k) (hk2 : k ≤ P.hi a l') : P.T a (l'.insertIdx k a) = P.lo a l' := by
  have han := P.not_mem_of_er hl'
  have hk : k ≤ l'.length := le_trans hk2 (P.hi_le_length l')
  show (P.below a).sup (rk (l'.insertIdx k a)) = (P.below a).sup (rk l')
  apply Finset.sup_congr rfl
  intro z hz
  have hzl : z ∈ l' := P.mem_of_er hl' (P.below_mem_erase hz)
  have h1 : rk l' z ≤ P.lo a l' := P.rk_le_lo hz
  have h2 : l'.idxOf z < k := by
    unfold rk at h1
    omega
  rw [rk_insertIdx_of_mem han hzl hk, ite_eq_left h2]

theorem Su_insertIdx {a : α} (ha : a ∈ P.S) {l' : List α} (hl' : l' ∈ (P.er a).ext) {k : ℕ}
    (hk1 : P.lo a l' ≤ k) (hk2 : k ≤ P.hi a l') : P.Su a (l'.insertIdx k a) = P.hi a l' + 2 := by
  have han := P.not_mem_of_er hl'
  have hk : k ≤ l'.length := le_trans hk2 (P.hi_le_length l')
  have hlen : l'.length + 1 = P.S.card := P.length_of_er ha hl'
  have hrk : ∀ y ∈ P.above a, rk (l'.insertIdx k a) y = l'.idxOf y + 2 := by
    intro y hy
    have hyl : y ∈ l' := P.mem_of_er hl' (P.above_mem_erase hy)
    have h1 : P.hi a l' ≤ l'.idxOf y := P.hi_le_idxOf hy
    rw [rk_insertIdx_of_mem han hyl hk, ite_eq_right (by omega)]
    unfold rk
    rfl
  unfold Su
  apply le_antisymm
  · apply Finset.min'_le
    have hm : P.hi a l' ∈ insert l'.length ((P.above a).image (fun z => l'.idxOf z)) :=
      Finset.min'_mem _ _
    rw [Finset.mem_insert, Finset.mem_image] at hm
    rcases hm with h | ⟨y, hy, h⟩
    · rw [h, show l'.length + 2 = P.S.card + 1 by omega]
      exact Finset.mem_insert_self _ _
    · apply Finset.mem_insert_of_mem
      rw [Finset.mem_image]
      exact ⟨y, hy, by rw [hrk y hy, ← h]⟩
  · apply Finset.le_min'
    intro x hx
    rw [Finset.mem_insert, Finset.mem_image] at hx
    rcases hx with rfl | ⟨y, hy, rfl⟩
    · have := P.hi_le_length (a := a) l'
      omega
    · rw [hrk y hy]
      have := P.hi_le_idxOf (l' := l') hy
      omega

/-- Bai–Chan (5.2): `p_a = e(P - a)/e(P)`. -/
theorem pf_eq {a : α} (ha : a ∈ P.S) : P.pf a = ((P.er a).e : ℝ) / P.e := by
  unfold pf
  rw [P.Pr_eq_sum, P.sum_ext_insert ha]
  congr 1
  have he' : ((P.er a).e : ℝ) = ∑ l' ∈ (P.er a).ext, (1 : ℝ) := by
    rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    rfl
  rw [he']
  apply Finset.sum_congr rfl
  intro l' hl'
  have han := P.not_mem_of_er hl'
  have hlh := P.lo_le_hi ha hl'
  rw [Finset.sum_congr rfl (g := fun k => if k = P.lo a l' then (1 : ℝ) else 0) ?_]
  · rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_Icc.2 ⟨le_refl _, hlh⟩)]
  · intro k hk
    rw [Finset.mem_Icc] at hk
    have hk' : k ≤ l'.length := le_trans hk.2 (P.hi_le_length l')
    rw [rk_insertIdx_self han hk', P.T_insertIdx ha hl' hk.1 hk.2]
    by_cases h : k = P.lo a l' <;> simp [h]

theorem pf_pos {a : α} (ha : a ∈ P.S) : 0 < P.pf a := by
  rw [P.pf_eq ha]
  exact div_pos (P.er a).e_pos_real P.e_pos_real

theorem pf_le_one (a : α) : P.pf a ≤ 1 := P.Pr_le_one _

/-- Number of extensions as a sum of slot counts. -/
theorem sum_one_eq {a : α} (ha : a ∈ P.S) :
    (P.e : ℝ) = ∑ l' ∈ (P.er a).ext, (((P.hi a l' - P.lo a l' : ℕ) : ℝ) + 1) := by
  have h := P.sum_ext_insert ha (fun _ => 1)
  rw [Finset.sum_const, nsmul_eq_mul, mul_one] at h
  rw [show (P.e : ℝ) = (P.ext.card : ℝ) from rfl, h]
  apply Finset.sum_congr rfl
  intro l' hl'
  rw [Finset.sum_const, nsmul_eq_mul, mul_one, Nat.card_Icc]
  have := P.lo_le_hi ha hl'
  rw [show P.hi a l' + 1 - P.lo a l' = (P.hi a l' - P.lo a l') + 1 by omega]
  push_cast
  ring

theorem sum_w_eq {a : α} (ha : a ∈ P.S) :
    ∑ l ∈ P.ext, ((rk l a : ℝ) - P.T a l) =
      ∑ l' ∈ (P.er a).ext, (((P.hi a l' - P.lo a l' : ℕ) : ℝ) + 1) *
        (((P.hi a l' - P.lo a l' : ℕ) : ℝ) + 2) / 2 := by
  rw [P.sum_ext_insert ha]
  apply Finset.sum_congr rfl
  intro l' hl'
  have han := P.not_mem_of_er hl'
  have hlh := P.lo_le_hi ha hl'
  rw [Finset.sum_congr rfl (g := fun k : ℕ => ((k : ℝ) + 1) - P.lo a l') ?_]
  · obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le hlh
    rw [hn, sum_Icc_shift, Nat.add_sub_cancel_left]
  · intro k hk
    rw [Finset.mem_Icc] at hk
    rw [rk_insertIdx_self han (le_trans hk.2 (P.hi_le_length l')), P.T_insertIdx ha hl' hk.1 hk.2]
    push_cast
    ring

theorem sum_Jl_eq {a : α} (ha : a ∈ P.S) :
    ∑ l ∈ P.ext, (P.Jl a l : ℝ) =
      ∑ l' ∈ (P.er a).ext, (((P.hi a l' - P.lo a l' : ℕ) : ℝ) + 1) ^ 2 := by
  rw [P.sum_ext_insert ha]
  apply Finset.sum_congr rfl
  intro l' hl'
  have han := P.not_mem_of_er hl'
  rw [Finset.sum_congr rfl (g := fun _ => (((P.hi a l' - P.lo a l' : ℕ) : ℝ) + 1)) ?_]
  · rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Icc]
    have := P.lo_le_hi ha hl'
    rw [show P.hi a l' + 1 - P.lo a l' = (P.hi a l' - P.lo a l') + 1 by omega]
    push_cast
    ring
  · intro k hk
    rw [Finset.mem_Icc] at hk
    unfold Jl
    rw [erase_insertIdx han (le_trans hk.2 (P.hi_le_length l'))]
    push_cast
    ring

/-- Bai–Chan (5.3): `w_a = E(S_a - f(a))`. -/
theorem w_eq_Su {a : α} (ha : a ∈ P.S) :
    P.w a = P.Ex (fun l => (P.Su a l : ℝ) - rk l a) := by
  unfold w Ex
  congr 1
  rw [P.sum_ext_insert ha, P.sum_ext_insert ha]
  apply Finset.sum_congr rfl
  intro l' hl'
  have han := P.not_mem_of_er hl'
  have hlh := P.lo_le_hi ha hl'
  have hhl := P.hi_le_length (a := a) l'
  refine Finset.sum_nbij' (fun k => P.lo a l' + P.hi a l' - k)
    (fun k => P.lo a l' + P.hi a l' - k) ?_ ?_ ?_ ?_ ?_
  · intro k hk
    simp only [Finset.mem_Icc] at hk ⊢
    omega
  · intro k hk
    simp only [Finset.mem_Icc] at hk ⊢
    omega
  · intro k hk
    simp only [Finset.mem_Icc] at hk
    omega
  · intro k hk
    simp only [Finset.mem_Icc] at hk
    omega
  · intro k hk
    rw [Finset.mem_Icc] at hk
    have hk' : k ≤ l'.length := le_trans hk.2 hhl
    have hk2 : P.lo a l' + P.hi a l' - k ≤ l'.length := by omega
    rw [rk_insertIdx_self han hk', P.T_insertIdx ha hl' hk.1 hk.2,
      P.Su_insertIdx ha hl' (by omega) (by omega), rk_insertIdx_self han hk2]
    have hc : ((P.lo a l' + P.hi a l' - k : ℕ) : ℝ) = P.lo a l' + P.hi a l' - k := by
      rw [Nat.cast_sub (by omega)]
      push_cast
      ring
    push_cast
    rw [hc]
    ring

/-- Bai–Chan (5.3): `w_a = (1 + E J_a)/2`. -/
theorem Ex_Jl {a : α} (ha : a ∈ P.S) : P.Ex (fun l => (P.Jl a l : ℝ)) = 2 * P.w a - 1 := by
  have he := P.e_pos_real
  have h1 := P.sum_one_eq ha
  unfold w Ex
  rw [P.sum_Jl_eq ha, P.sum_w_eq ha]
  have key : ∑ l' ∈ (P.er a).ext, (((P.hi a l' - P.lo a l' : ℕ) : ℝ) + 1) ^ 2 =
      2 * (∑ l' ∈ (P.er a).ext, (((P.hi a l' - P.lo a l' : ℕ) : ℝ) + 1) *
        (((P.hi a l' - P.lo a l' : ℕ) : ℝ) + 2) / 2) - P.e := by
    rw [h1, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro l' _
    ring
  rw [key, sub_div, div_self (ne_of_gt he), mul_div_assoc]

/-- Bai–Chan (5.3): `w_a ≥ (1 + μ_a)/2`. -/
theorem w_ge {a : α} (ha : a ∈ P.S) : (1 + 1 / P.pf a) / 2 ≤ P.w a := by
  have hJ := P.Ex_Jl ha
  have he := P.e_pos_real
  have he' := (P.er a).e_pos_real
  have h1 := P.sum_one_eq ha
  have hw : P.w a = (P.Ex (fun l => (P.Jl a l : ℝ)) + 1) / 2 := by
    rw [hJ]
    ring
  rw [hw]
  have hmain : 1 / P.pf a ≤ P.Ex (fun l => (P.Jl a l : ℝ)) := by
    rw [P.pf_eq ha, one_div_div]
    unfold Ex
    rw [P.sum_Jl_eq ha, div_le_div_iff₀ he' he]
    have cs := Finset.sum_mul_sq_le_sq_mul_sq (P.er a).ext (fun _ => (1 : ℝ))
      (fun l' => ((P.hi a l' - P.lo a l' : ℕ) : ℝ) + 1)
    simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at cs
    rw [← h1] at cs
    have hc : ((P.er a).e : ℝ) = ((P.er a).ext.card : ℝ) := rfl
    rw [hc]
    nlinarith [cs]
  linarith

theorem w_ge_one {a : α} (ha : a ∈ P.S) : 1 ≤ P.w a := by
  have h1 := P.w_ge ha
  have h2 := P.pf_pos ha
  have h3 := P.pf_le_one a
  have h4 : 1 ≤ 1 / P.pf a := by
    rw [le_div_iff₀ h2]
    linarith
  linarith

/-- Bai–Chan (5.4): each nonzero rank difference to `a` has probability at most `p_a`. -/
theorem atom_le {a y : α} (ha : a ∈ P.S) (hy : y ∈ P.S) (hya : y ≠ a) {k : ℤ} (hk : k ≠ 0) :
    P.Pr (fun l => (rk l y : ℤ) - rk l a = k) ≤ P.pf a := by
  rw [P.pf_eq ha, P.Pr_eq_sum, P.sum_ext_insert ha]
  apply div_le_div_of_nonneg_right _ (le_of_lt P.e_pos_real)
  have he' : ((P.er a).e : ℝ) = ∑ l' ∈ (P.er a).ext, (1 : ℝ) := by
    rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    rfl
  rw [he']
  apply Finset.sum_le_sum
  intro l' hl'
  have han := P.not_mem_of_er hl'
  have hyl : y ∈ l' := P.mem_of_er hl' (Finset.mem_erase.2 ⟨hya, hy⟩)
  refine sum_ite_le_one _ _ ?_
  intro j1 hj1 j2 hj2 e1 e2
  rw [Finset.mem_Icc] at hj1 hj2
  have hk1 : j1 ≤ l'.length := le_trans hj1.2 (P.hi_le_length l')
  have hk2 : j2 ≤ l'.length := le_trans hj2.2 (P.hi_le_length l')
  rw [rk_insertIdx_of_mem han hyl hk1, rk_insertIdx_self han hk1] at e1
  rw [rk_insertIdx_of_mem han hyl hk2, rk_insertIdx_self han hk2] at e2
  unfold rk at e1 e2
  split_ifs at e1 e2 <;> push_cast at e1 e2 <;> omega

end FP

end OneThird
