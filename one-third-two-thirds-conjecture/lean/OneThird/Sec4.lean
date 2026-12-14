import OneThird.Setup45
import OneThird.Sec2b
import OneThird.Sec4AuxB

/-!
# §4.1 of the proof (Section 6.1 of the paper): `|T| = 2`

`Q4Cfg` collects the configuration `T = {j, k}`.  The counts of §4.1.1–4.1.2 (`count_kx` for
`k = 4`, `kj_bound2`, `J_ge_sum`, `Uev_succ`, `Uev1_le`, `Jev1_le`, `mean_part`, `mean_part_1j`)
give the hypotheses `Sec41Hyp` (`hyp_of`, using `sE_le` and (11) for `hJup`) of the real-number
lemmas `sec41_bounds`, `sec41_Jstar`, `sec41_slack` (`Sec4AuxB.lean`).  For (19d'), the prefixes
`12, 21, 1j` are split by their third entry (`mean_split` with `atom_xyj`, `atom_xyo`, `atom_1j2`,
`atom_1jo`), the prefixes `12j, 21j, 1j2` taken with truncation `6` (`sE2_le`).  The final
contradiction (4.1.6) uses the local conclusion of Section 2 in the dual poset
(`displacement_local_P` in `Sec2b.lean`): the dual `Γ_0`, `λ_0`, `𝒮` are written through the cuts
of the original extensions (`q4_dual_Gam`, `q4_dual_lam`, `q4_dual_Slk`); the cuts `1, 12, 21, 1j`
bound `Γ_0` together with the cut after `12w, 21w` (`Q4Cfg.cut_bound2`, `Q4Cfg.kj_count`), the cuts
`14`, `134/143`, `124/142/214` bound `𝒮` from below
(`Q4Cfg.slk_lb`), and (9b) for the dual label of `5` follows from `Q4Cfg.b9_2` (`2 ∈ D_5`) and
`Q4Cfg.b9_j` (`j ∈ D_5`).
-/


open Finset

namespace OneThird

open scoped Classical

variable {α : Type} [DecidableEq α]

namespace FP

variable (P : FP α)

variable {P}

/-! ### General facts about first-place probabilities and insertion -/

theorem q4_pi_sum_le (K W : Finset α) : ∑ w ∈ W, P.pi w K ≤ 1 := by
  have h := s45_Pr_sum_disj (P := P.restrict (P.S \ K)) W (fun w l => l.head? = some w)
    (by intro l _ i _ j _ hi hj; rw [hi] at hj; exact (Option.some.inj hj).symm ▸ rfl)
  calc ∑ w ∈ W, P.pi w K
      = (P.restrict (P.S \ K)).Pr (fun l => ∃ w ∈ W, l.head? = some w) := h
    _ ≤ 1 := Pr_le_one _ _

theorem q4_pi_sum_eq_one {K : Finset α} (hne : (P.S \ K).Nonempty) :
    ∑ w ∈ P.S \ K, P.pi w K = 1 := by
  have h := s45_Pr_sum_disj (P := P.restrict (P.S \ K)) (P.S \ K) (fun w l => l.head? = some w)
    (by intro l _ i _ j _ hi hj; rw [hi] at hj; exact (Option.some.inj hj).symm ▸ rfl)
  calc ∑ w ∈ P.S \ K, P.pi w K
      = (P.restrict (P.S \ K)).Pr (fun l => ∃ w ∈ P.S \ K, l.head? = some w) := h
    _ = 1 := by
      rw [← (P.restrict (P.S \ K)).Pr_true]
      apply Pr_congr
      intro l hl
      have hext := (P.restrict (P.S \ K)).mem_ext.1 hl
      have hlen : l.length = (P.S \ K).card := hext.length
      have hpos := Finset.card_pos.2 hne
      simp only [iff_true]
      rcases l with _ | ⟨x, rest⟩
      · simp only [List.length_nil] at hlen
        omega
      · exact ⟨x, (hext.2.1 x).1 (by simp), rfl⟩

theorem q4_pi_eq_zero {K : Finset α} {w : α} (h : ¬ P.below w ⊆ K) : P.pi w K = 0 := by
  unfold pi
  rw [← (P.restrict (P.S \ K)).Pr_false]
  apply Pr_congr
  intro l hl
  simp only [iff_false]
  intro hw
  obtain ⟨z, hz, hzK⟩ := Finset.not_subset.1 h
  simp only [below, Finset.mem_filter] at hz
  have hsub := (P.restrict (P.S \ K)).s45_below_subset_take hl (k := 0) (a := w)
    (by rw [← List.head?_eq_getElem?]; exact hw)
  have hz' : z ∈ (P.restrict (P.S \ K)).below w := by
    simp only [below, Finset.mem_filter]
    exact ⟨Finset.mem_sdiff.2 ⟨hz.1, hzK⟩, hz.2⟩
  simpa using hsub hz'

theorem q4_pi_er (a w : α) (K : Finset α) : (P.er a).pi w K = P.pi w (insert a K) := by
  have h : (P.er a).S \ K = P.S \ insert a K := by
    ext x
    simp only [er, restrict, Finset.mem_sdiff, Finset.mem_erase, Finset.mem_insert]
    tauto
  unfold pi
  rw [h]
  rfl

theorem q4_Pr_rk_ins {a : α} (ha : a ∈ P.S) (c : ℕ) (E : List α → Prop) :
    P.Pr (fun l => rk l a = c + 1 ∧ E l) * P.e =
      ∑ l' ∈ (P.er a).ext,
        if P.lo a l' ≤ c ∧ c ≤ P.hi a l' ∧ E (l'.insertIdx c a) then (1:ℝ) else 0 := by
  rw [P.Pr_eq_sum, div_mul_cancel₀ _ (ne_of_gt P.e_pos_real), P.sum_ext_insert ha]
  apply Finset.sum_congr rfl
  intro l' hl'
  have hna := P.not_mem_of_er hl'
  by_cases hc : P.lo a l' ≤ c ∧ c ≤ P.hi a l'
  · rw [Finset.sum_eq_single_of_mem c (Finset.mem_Icc.2 hc)]
    · have hcl : c ≤ l'.length := hc.2.trans (P.hi_le_length l')
      by_cases hE : E (l'.insertIdx c a)
      · rw [ite_eq_left ⟨rk_insertIdx_self hna hcl, hE⟩, ite_eq_left ⟨hc.1, hc.2, hE⟩]
      · rw [ite_eq_right (fun h => hE h.2), ite_eq_right (fun h => hE h.2.2)]
    · intro b hb hbc
      have hbl : b ≤ l'.length := (Finset.mem_Icc.1 hb).2.trans (P.hi_le_length l')
      apply ite_eq_right
      intro h
      rw [rk_insertIdx_self hna hbl] at h
      exact hbc (by omega)
  · rw [ite_eq_right (fun h => hc ⟨h.1, h.2.1⟩)]
    apply Finset.sum_eq_zero
    intro b hb
    have hbl : b ≤ l'.length := (Finset.mem_Icc.1 hb).2.trans (P.hi_le_length l')
    apply ite_eq_right
    intro h
    rw [rk_insertIdx_self hna hbl] at h
    have : b = c := by omega
    subst this
    exact hc (Finset.mem_Icc.1 hb)

omit [DecidableEq α] in
theorem q4_prefix_insertIdx {u l : List α} {c : ℕ} (a : α) (hu : u.length ≤ c)
    (hc : c ≤ l.length) : u <+: l.insertIdx c a ↔ u <+: l := by
  rw [list_insertIdx_eq_take_drop l a hc, List.prefix_iff_eq_take, List.prefix_iff_eq_take,
    List.take_append_of_le_length (by simp; omega), List.take_take, min_eq_left hu]

theorem q4_le_hi_iff {a : α} {l' : List α} (hl' : l' ∈ (P.er a).ext) {c : ℕ} :
    c ≤ P.hi a l' ↔ c ≤ l'.length ∧ ∀ z ∈ l'.take c, z ∉ P.above a := by
  unfold hi
  rw [Finset.le_min'_iff]
  simp only [Finset.forall_mem_insert, Finset.forall_mem_image]
  apply and_congr_right
  intro _
  constructor
  · intro h z hz hza
    have hzl := List.mem_of_mem_take hz
    have h1 := h hza
    rw [list_mem_take_iff hzl] at hz
    omega
  · intro h z hza
    have hzl : z ∈ l' := P.mem_of_er hl' (P.above_mem_erase hza)
    by_contra hlt
    exact h z ((list_mem_take_iff hzl c).2 (not_le.1 hlt)) hza

theorem q4_lo_of_below {a b : α} (hb : P.below a = {b}) (l' : List α) : P.lo a l' = rk l' b := by
  unfold lo
  rw [hb, Finset.sup_singleton]

theorem q4_lo_of_min {a : α} (ha : P.IsMin a) (l' : List α) : P.lo a l' = 0 := by
  unfold lo
  rw [P.s45_below_eq_empty ha, Finset.sup_empty]
  rfl

/-- Appending one element to a legal initial segment. -/
theorem q4_Pr_app {u : List α} (hu : P.IsSeg u) {x : α} (hx : x ∈ P.S) (hxu : x ∉ u) :
    P.Pr (fun l => u ++ [x] <+: l) = P.Pr (fun l => u <+: l) * P.pi x u.toFinset := by
  by_cases hb : P.below x ⊆ u.toFinset
  · exact P.Pr_prefix_append hu hx hxu hb
  · rw [q4_pi_eq_zero hb, mul_zero, ← P.Pr_false]
    apply Pr_congr
    intro l hl
    simp only [iff_false]
    intro h
    exact hb (P.pfx_cond hl h).2.1

omit [DecidableEq α] in
/-- Two prefixes of one list cannot disagree at a common position. -/
theorem q4_pfx_ne {u u' l : List α} (h : u <+: l) (h' : u' <+: l) {i : ℕ} {a b : α}
    (ha : u[i]? = some a) (hb : u'[i]? = some b) (hab : a ≠ b) : False := by
  have hi := (List.getElem?_eq_some_iff.1 ha).1
  have hi' := (List.getElem?_eq_some_iff.1 hb).1
  have e1 : l[i]? = some a := by
    obtain ⟨t, rfl⟩ := h
    rw [List.getElem?_append_left hi]
    exact ha
  have e2 : l[i]? = some b := by
    obtain ⟨t, rfl⟩ := h'
    rw [List.getElem?_append_left hi']
    exact hb
  rw [e1] at e2
  exact hab (Option.some.inj e2)

theorem q4_rk_lt_of_prefix {u l : List α} {x y : α} (hu : u <+: l) (hy : y ∈ u) (hx : x ∉ u) :
    rk l y < rk l x := by
  obtain ⟨w, rfl⟩ := hu
  unfold rk
  rw [List.idxOf_append_of_mem hy, List.idxOf_append_of_notMem hx]
  have := List.idxOf_lt_length_of_mem hy
  omega

theorem q4_rk_c0 (x y : α) (rest : List α) : rk (x :: y :: rest) x = 1 := by
  rw [s45_rk_cons2, ite_eq_left rfl]

theorem q4_rk_c1 {x y : α} (h : x ≠ y) (rest : List α) : rk (x :: y :: rest) y = 2 := by
  rw [s45_rk_cons2, ite_eq_right h, ite_eq_left rfl]

theorem q4_rk_c2 {x y z : α} (hx : x ≠ z) (hy : y ≠ z) (rest : List α) :
    rk (x :: y :: rest) z = rk rest z + 2 := by
  rw [s45_rk_cons2, ite_eq_right hx, ite_eq_right hy]

theorem q4_seg_nil : P.IsSeg [] :=
  ⟨⟨by simp, by simp⟩, List.nodup_nil, by simp [restrict], List.Pairwise.nil⟩

/-- Elements other than `1, 2, k` whose predecessors lie in `{1, 2}`. -/
noncomputable def Q4Z (P : FP α) (v1 v2 vk : α) : Finset α :=
  (P.S \ {v1, v2, vk}).filter (fun w => P.below w ⊆ {v1, v2})

/-- `Q4Z` without `j`. -/
noncomputable def Q4X (P : FP α) (v1 v2 vj vk : α) : Finset α := (Q4Z P v1 v2 vk).erase vj

/-- Elements other than `1, 2, j, k` whose predecessors lie in `{1, k}`. -/
noncomputable def Q4V (P : FP α) (v1 v2 vj vk : α) : Finset α :=
  (P.S \ {v1, v2, vj, vk}).filter (fun w => P.below w ⊆ {v1, vk})

theorem q4_seg_snoc {u : List α} (hu : P.IsSeg u) {x : α} (hx : x ∈ P.S) (hxu : x ∉ u)
    {B : Finset α} (hb : P.below x ⊆ B) (hB : ∀ y ∈ B, y ∈ u) : P.IsSeg (u ++ [x]) :=
  P.pfx_isSeg_append hu hx hxu (fun y hy => List.mem_toFinset.2 (hB y (hb hy)))

omit [DecidableEq α] in
theorem q4_pfx_cases {u u' l : List α} (h : u <+: l) (h' : u' <+: l) : u <+: u' ∨ u' <+: u :=
  List.prefix_or_prefix_of_prefix h h'

theorem q4_tf1 (a : α) : [a].toFinset = {a} := by simp
theorem q4_tf2 (a b : α) : [a, b].toFinset = {a, b} := by simp
theorem q4_tf3 (a b d : α) : [a, b, d].toFinset = {a, b, d} := by simp

/-- Pairwise incompatible prefixes: their probabilities add up. -/
theorem q4_Pr_pfx_sum (L : List (List α))
    (hL : L.Pairwise (fun u u' => ∀ l ∈ P.ext, ¬ (u <+: l ∧ u' <+: l))) :
    (L.map (fun u => P.Pr (fun l => u <+: l))).sum = P.Pr (fun l => ∃ u ∈ L, u <+: l) := by
  induction L with
  | nil =>
    simp only [List.map_nil, List.sum_nil, List.not_mem_nil, false_and, exists_false]
    exact P.Pr_false.symm
  | cons a L ih =>
    rw [List.pairwise_cons] at hL
    rw [List.map_cons, List.sum_cons, ih hL.2]
    have h := P.Pr_or (E := fun l => a <+: l) (F := fun l => ∃ u ∈ L, u <+: l) (by
      intro l hl ⟨h1, u, hu, h2⟩
      exact hL.1 u hu l hl ⟨h1, h2⟩)
    rw [← h]
    apply Pr_congr
    intro l _
    simp only [List.mem_cons, exists_eq_or_imp]

theorem q4_rk_one_iff {t : List α} {a : α} (ha : a ∈ t) : rk t a = 1 ↔ [a] <+: t := by
  rcases t with _ | ⟨x, r⟩
  · simp at ha
  · unfold rk
    rw [List.idxOf_cons]
    simp only [List.cons_prefix_cons, List.nil_prefix, and_true, beq_iff_eq]
    by_cases h : x = a
    · simp [h]
    · have h' : a ≠ x := fun e => h e.symm
      simp [h, h']

/-- `U_i`: after `1k`, `i` entries avoiding `2, j`, then `2`. -/
def Q4U (v1 v2 vj vk : α) (i : ℕ) (l : List α) : Prop :=
  [v1, vk] <+: l ∧ rk l v2 = i + 3 ∧ i + 3 < rk l vj

/-- `J_i`: after `1k`, `i` entries avoiding `2, j`, then `j`. -/
def Q4J (v1 v2 vj vk : α) (i : ℕ) (l : List α) : Prop :=
  [v1, vk] <+: l ∧ rk l vj = i + 3 ∧ i + 3 < rk l v2

theorem q4_ite_iff {p q : Prop} {_ : Decidable p} {_ : Decidable q} (h : p ↔ q) :
    (if p then (1:ℝ) else 0) = (if q then 1 else 0) := by
  by_cases hp : p
  · rw [ite_eq_left hp, ite_eq_left (h.1 hp)]
  · rw [ite_eq_right hp, ite_eq_right (fun hq => hp (h.2 hq))]

theorem q4_ideal_insert {a : α} (ha : a ∈ P.S) {K : Finset α} (hK : (P.er a).IsIdeal K)
    (hb : P.below a ⊆ K) : P.IsIdeal (insert a K) := by
  refine ⟨?_, ?_⟩
  · intro x hx
    rcases Finset.mem_insert.1 hx with rfl | hx
    · exact ha
    · exact Finset.mem_of_mem_erase (hK.1 hx)
  · intro b hbK z hz hzb
    rcases Finset.mem_insert.1 hbK with rfl | hbK
    · exact Finset.mem_insert_of_mem (hb (Finset.mem_filter.2 ⟨hz, hzb⟩))
    · by_cases hza : z = a
      · rw [hza]; exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (hK.2 b hbK z (Finset.mem_erase.2 ⟨hza, hz⟩) hzb)

/-- `U_i` seen after deleting `2`: the list starts with `1k`, and its first `i + 2` entries avoid
`j` and the successors of `2`. -/
def Q4E (P : FP α) (v1 v2 vj vk : α) (i : ℕ) (l : List α) : Prop :=
  [v1, vk] <+: l ∧ i + 2 ≤ l.length ∧ ∀ z ∈ l.take (i + 2), z ≠ vj ∧ z ∉ P.above v2

/-- Lists starting with `x y` whose first `m + 2` entries avoid the successors of `k`. -/
def Q4A (P : FP α) (vk x y : α) (m : ℕ) (l : List α) : Prop :=
  [x, y] <+: l ∧ m + 2 ≤ l.length ∧ ∀ z ∈ l.take (m + 2), z ∉ P.above vk

/-- The part of `f(k) - 2` coming from extensions starting with `x y`, truncated at `9`. -/
noncomputable def q4_fpart (x y vk : α) (l : List α) : ℝ :=
  7 * (if [x, y] <+: l then 1 else 0) -
    ∑ m ∈ Finset.range 6, ((6:ℝ) - m) * (if [x, y] <+: l ∧ rk l vk = m + 3 then 1 else 0)

theorem q4_G41_eq (x : ℝ) : G41 x = ∑ m ∈ Finset.range 6, ((6:ℝ) - m) * (1 - x) ^ m := by
  simp only [G41, Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num

theorem q4_G541_eq (x : ℝ) : G541 x = ∑ m ∈ Finset.range 5, ((5:ℝ) - m) * (1 - x) ^ m := by
  simp only [G541, Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num

theorem q4_G4_eq (x : ℝ) :
    ∑ m ∈ Finset.range 4, ((4:ℝ) - m) * (1 - x) ^ m = G541 x - S541 x := by
  simp only [G541, S541, Finset.sum_range_succ, Finset.sum_range_zero]
  push_cast
  ring

theorem q4_G41_G541 (x : ℝ) : G41 x = 6 + (1 - x) * G541 x := by
  unfold G41 G541; ring


theorem q4_trunc (r : ℕ) (hr : 3 ≤ r) :
    7 - ∑ m ∈ Finset.range 6, ((6:ℝ) - m) * (if r = m + 3 then 1 else 0) ≤ (r : ℝ) - 2 := by
  rcases Nat.lt_or_ge r 9 with h | h
  · interval_cases r <;> simp [Finset.sum_range_succ] <;> norm_num
  · rw [Finset.sum_eq_zero (fun m hm => by
      rw [ite_eq_right (by have := Finset.mem_range.1 hm; omega)]; ring)]
    have : (9:ℝ) ≤ r := by exact_mod_cast h
    linarith

theorem q4_trunc6 (r : ℕ) (hr : 4 ≤ r) :
    6 - ∑ m ∈ Finset.range 4, ((4:ℝ) - m) * (if r = m + 4 then 1 else 0) ≤
      7 - ∑ m ∈ Finset.range 6, ((6:ℝ) - m) * (if r = m + 3 then 1 else 0) := by
  rcases Nat.lt_or_ge r 9 with h | h
  · interval_cases r <;> simp [Finset.sum_range_succ] <;> norm_num
  · rw [Finset.sum_eq_zero (fun m hm => by
        rw [ite_eq_right (by have := Finset.mem_range.1 hm; omega)]; ring),
      Finset.sum_eq_zero (fun m hm => by
        rw [ite_eq_right (by have := Finset.mem_range.1 hm; omega)]; ring)]
    norm_num

theorem q4_trunc7 (r : ℕ) (hr : 4 ≤ r) :
    7 - ∑ m ∈ Finset.range 5, ((5:ℝ) - m) * (if r = m + 4 then 1 else 0) =
      7 - ∑ m ∈ Finset.range 6, ((6:ℝ) - m) * (if r = m + 3 then 1 else 0) := by
  rcases Nat.lt_or_ge r 9 with h | h
  · interval_cases r <;> simp [Finset.sum_range_succ] <;> norm_num
  · rw [Finset.sum_eq_zero (fun m hm => by
        rw [ite_eq_right (by have := Finset.mem_range.1 hm; omega)]; ring),
      Finset.sum_eq_zero (fun m hm => by
        rw [ite_eq_right (by have := Finset.mem_range.1 hm; omega)]; ring)]

omit [DecidableEq α] in
theorem q4_rk_ge_pfx [DecidableEq α] {u l : List α} {z : α} (hu : u <+: l) (hz : z ∉ u) :
    u.length + 1 ≤ rk l z := by
  obtain ⟨t, rfl⟩ := hu
  unfold rk
  rw [List.idxOf_append_of_notMem hz]
  omega

theorem q4_fpart_of {x y vk : α} {l : List α} (h : [x, y] <+: l) :
    q4_fpart x y vk l = 7 - ∑ m ∈ Finset.range 6, ((6:ℝ) - m) * (if rk l vk = m + 3 then 1 else 0) := by
  unfold q4_fpart
  rw [ite_eq_left h]
  congr 1
  · ring
  · exact Finset.sum_congr rfl (fun m _ => by rw [q4_ite_iff (and_iff_right h)])

theorem q4_fpart_not {x y vk : α} {l : List α} (h : ¬ [x, y] <+: l) : q4_fpart x y vk l = 0 := by
  unfold q4_fpart
  rw [ite_eq_right h, Finset.sum_eq_zero (fun m _ => by rw [ite_eq_right (fun h' => h h'.1)]; ring)]
  ring

theorem q4_two_ext {u : List α} {a b : α} (hab : a ≠ b) :
    P.Pr (fun l => u ++ [a] <+: l) + P.Pr (fun l => u ++ [b] <+: l) ≤ P.Pr (fun l => u <+: l) := by
  rw [← P.Pr_or (by
    rintro l _ ⟨h1, h2⟩
    exact q4_pfx_ne (i := u.length) (a := a) (b := b) h1 h2 (by simp) (by simp) hab)]
  apply P.Pr_mono
  rintro l _ (h | h)
  · exact (List.prefix_append u [a]).trans h
  · exact (List.prefix_append u [b]).trans h

theorem q4_cancel {s a b : ℝ} (hs : 0 < s) (h : s * a ≤ s * b) : a ≤ b :=
  le_of_mul_le_mul_left h hs

/-- The scalar facts of §4 used in §4.1. -/
structure Q4Sc (P : FP α) (v1 v2 vj vk : α) (s : ℝ) : Prop where
  hs : 13859 / 20000 ≤ s
  hPr1 : P.Pr (fun l => [v1] <+: l) = s
  hsum : P.Pr (fun l => [v1, vj] <+: l) + P.Pr (fun l => [v1, vk] <+: l) +
    P.Pr (fun l => [v1, v2] <+: l) = s
  hAj0 : 0 < P.Pr (fun l => [v1, vj] <+: l)
  hAk0 : 0 < P.Pr (fun l => [v1, vk] <+: l)
  hr0 : 0 < P.Pr (fun l => [v1, v2] <+: l)
  haj : P.Pr (fun l => [v1, vj] <+: l) ≤ 6141 / 20000
  hak : P.Pr (fun l => [v1, vk] <+: l) ≤ 6141 / 20000
  hr : P.Pr (fun l => [v1, v2] <+: l) ≤ 6141 / 20000
  hCge : P.Pr (fun l => [v1, v2] <+: l) * P.Pr (fun l => [v1, vk] <+: l) ≤
    s * P.Pr (fun l => [v1, v2, vk] <+: l)
  hFge : P.Pr (fun l => [v1, vj] <+: l) * P.Pr (fun l => [v1, vk] <+: l) ≤
    s * P.Pr (fun l => [v1, vj, vk] <+: l)
  hDge : P.Pr (fun l => [v1, v2] <+: l) * P.Pr (fun l => [v1, vj] <+: l) ≤
    s * P.Pr (fun l => [v1, v2, vj] <+: l)
  hkj : P.prec vk vj ≤ 6141 / 20000
  hj2 : P.prec vj v2 ≤ 6141 / 20000

/-- The configuration of §4.1: `T = {j, k}`. -/
structure Q4Cfg (P : FP α) (v1 v2 vj vk : α) : Prop where
  m1 : P.IsMin v1
  m2 : P.IsMin v2
  hmin : ∀ a, P.IsMin a ↔ (a = v1 ∨ a = v2)
  n12 : v1 ≠ v2
  jS : vj ∈ P.S
  kS : vk ∈ P.S
  bj : P.below vj = {v1}
  bk : P.below vk = {v1}
  njk : vj ≠ vk
  avail : ∀ x ∈ P.S, P.below x = {v1} → x = vj ∨ x = vk

namespace Q4Cfg

variable {v1 v2 vj vk : α} (c : P.Q4Cfg v1 v2 vj vk)
include c

theorem s1 : v1 ∈ P.S := c.m1.1
theorem s2 : v2 ∈ P.S := c.m2.1

theorem nmin_j : ¬ P.IsMin vj := fun h => by
  have := P.s45_below_eq_empty h
  rw [c.bj] at this
  exact Finset.singleton_ne_empty _ this

theorem nmin_k : ¬ P.IsMin vk := fun h => by
  have := P.s45_below_eq_empty h
  rw [c.bk] at this
  exact Finset.singleton_ne_empty _ this

theorem j1 : vj ≠ v1 := fun h => c.nmin_j (h ▸ c.m1)
theorem j2 : vj ≠ v2 := fun h => c.nmin_j (h ▸ c.m2)
theorem k1 : vk ≠ v1 := fun h => c.nmin_k (h ▸ c.m1)
theorem k2 : vk ≠ v2 := fun h => c.nmin_k (h ▸ c.m2)

theorem nlt1 {z : α} (hz : z ∈ P.S) : ¬ P.lt z v1 := c.m1.2 z hz
theorem nlt2 {z : α} (hz : z ∈ P.S) : ¬ P.lt z v2 := c.m2.2 z hz

theorem lt_j {z : α} (hz : z ∈ P.S) : P.lt z vj ↔ z = v1 := by
  have h : z ∈ P.below vj ↔ z = v1 := by rw [c.bj]; simp
  rw [← h]
  simp [below, hz]

theorem lt_k {z : α} (hz : z ∈ P.S) : P.lt z vk ↔ z = v1 := by
  have h : z ∈ P.below vk ↔ z = v1 := by rw [c.bk]; simp
  rw [← h]
  simp [below, hz]

theorem lt1k : P.lt v1 vk := (c.lt_k c.s1).2 rfl
theorem lt1j : P.lt v1 vj := (c.lt_j c.s1).2 rfl

/-- Elements whose predecessors are among `{1}`. -/
theorem sub1 {x : α} (hx : x ∈ P.S) (hb : P.below x ⊆ {v1}) :
    x = v1 ∨ x = v2 ∨ x = vj ∨ x = vk := by
  rcases Finset.subset_singleton_iff.1 hb with h0 | h1
  · have hmin : P.IsMin x := ⟨hx, fun z hz hzx => by
      have : z ∈ P.below x := Finset.mem_filter.2 ⟨hz, hzx⟩
      rw [h0] at this
      simp at this⟩
    rcases (c.hmin x).1 hmin with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  · rcases c.avail x hx h1 with h | h
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr h))

theorem card4 : 4 ≤ P.S.card := by
  have h : ({v1, v2, vj, vk} : Finset α) ⊆ P.S := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl
    exacts [c.s1, c.s2, c.jS, c.kS]
  have := Finset.card_le_card h
  rw [Finset.card_insert_of_notMem (by simp [c.n12, c.j1.symm, c.k1.symm]),
    Finset.card_insert_of_notMem (by simp [c.j2.symm, c.k2.symm]),
    Finset.card_pair c.njk] at this
  omega

/-- Every extension starts with `1` or `2`, followed by an element whose predecessors are among
the first entry. -/
theorem shape {l : List α} (hl : l ∈ P.ext) :
    ∃ x y rest, l = x :: y :: rest ∧ (x = v1 ∨ x = v2) ∧ x ≠ y ∧ y ∈ P.S ∧
      P.below y ⊆ {x} := by
  have hext := P.mem_ext.1 hl
  have hlen := hext.length
  have hn := c.card4
  rcases l with _ | ⟨x, _ | ⟨y, rest⟩⟩
  · simp only [List.length_nil] at hlen; omega
  · simp only [List.length_cons, List.length_nil] at hlen; omega
  · refine ⟨x, y, rest, rfl, ?_, ?_, ?_, ?_⟩
    · apply (c.hmin x).1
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

/-- `1, k` start the list iff both come before `2` and `j`. -/
theorem cond1k {l : List α} (hl : l ∈ P.ext) :
    (max (rk l v1) (rk l vk) < rk l v2 ∧ max (rk l v1) (rk l vk) < rk l vj) ↔
      [v1, vk] <+: l := by
  obtain ⟨x, y, rest, rfl, hx, hxy, hy, hby⟩ := c.shape hl
  constructor
  · rintro ⟨h2, hj⟩
    rw [max_lt_iff] at h2 hj
    have hr1 := rk_pos (x :: y :: rest) v1
    rcases hx with rfl | rfl
    · rcases c.sub1 hy hby with h | h | h | h
      · exact absurd h.symm hxy
      · subst h
        rw [q4_rk_c1 c.n12, q4_rk_c2 c.k1.symm c.k2.symm] at h2
        omega
      · subst h
        rw [q4_rk_c1 c.j1.symm, q4_rk_c2 c.k1.symm c.njk] at hj
        omega
      · subst h
        simp
    · rw [q4_rk_c0] at h2
      omega
  · rintro ⟨t, ht⟩
    simp only [List.cons_append, List.nil_append, List.cons.injEq] at ht
    obtain ⟨rfl, rfl, rfl⟩ := ht
    rw [q4_rk_c0, q4_rk_c1 c.k1.symm, q4_rk_c2 c.n12 c.k2, q4_rk_c2 c.j1.symm c.njk.symm,
      max_lt_iff, max_lt_iff]
    have := rk_pos t v2
    have := rk_pos t vj
    omega

theorem b1 : P.below v1 = ∅ := P.s45_below_eq_empty c.m1
theorem b2 : P.below v2 = ∅ := P.s45_below_eq_empty c.m2

theorem mem_Z {w : α} : w ∈ Q4Z P v1 v2 vk ↔
    w ∈ P.S ∧ w ≠ v1 ∧ w ≠ v2 ∧ w ≠ vk ∧ P.below w ⊆ {v1, v2} := by
  simp only [Q4Z, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
  tauto

theorem mem_X {w : α} : w ∈ Q4X P v1 v2 vj vk ↔
    w ∈ P.S ∧ w ≠ v1 ∧ w ≠ v2 ∧ w ≠ vj ∧ w ≠ vk ∧ P.below w ⊆ {v1, v2} := by
  simp only [Q4X, Finset.mem_erase, c.mem_Z]
  tauto

theorem mem_V {w : α} : w ∈ Q4V P v1 v2 vj vk ↔
    w ∈ P.S ∧ w ≠ v1 ∧ w ≠ v2 ∧ w ≠ vj ∧ w ≠ vk ∧ P.below w ⊆ {v1, vk} := by
  simp only [Q4V, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
  tauto

theorem j_mem_Z : vj ∈ Q4Z P v1 v2 vk :=
  c.mem_Z.2 ⟨c.jS, c.j1, c.j2, c.njk, by rw [c.bj]; simp⟩

/-- An element of `Q4V` is a successor of `k`. -/
theorem V_above {w : α} (hw : w ∈ Q4V P v1 v2 vj vk) : w ∈ P.above vk := by
  obtain ⟨hS', h1, h2, hj, hk, hb⟩ := c.mem_V.1 hw
  simp only [above, Finset.mem_filter]
  refine ⟨hS', ?_⟩
  by_contra hlt
  have hb' : P.below w ⊆ {v1} := by
    intro z hz
    have hz' := hb hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz'
    rcases hz' with rfl | rfl
    · simp
    · exact absurd (Finset.mem_filter.1 hz).2 hlt
  rcases c.sub1 hS' hb' with h | h | h | h <;> contradiction

/-- An element of `Q4X` has `2` as a predecessor. -/
theorem X_above2 {w : α} (hw : w ∈ Q4X P v1 v2 vj vk) : P.lt v2 w := by
  obtain ⟨hS', h1, h2, hj, hk, hb⟩ := c.mem_X.1 hw
  by_contra hlt
  have hb' : P.below w ⊆ {v1} := by
    intro z hz
    have hz' := hb hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz'
    rcases hz' with rfl | rfl
    · simp
    · exact absurd (Finset.mem_filter.1 hz).2 hlt
  rcases c.sub1 hS' hb' with h | h | h | h <;> contradiction

/-- (Z1): the first-place rates after `{1,2}`. -/
theorem sum_Z12 :
    ∑ w ∈ Q4Z P v1 v2 vk, P.pi w {v1, v2} + P.pi vk {v1, v2} = 1 := by
  have hne : (P.S \ {v1, v2}).Nonempty := ⟨vk, by simp [c.kS, c.k1, c.k2]⟩
  have h1 := q4_pi_sum_eq_one hne
  have hk : vk ∈ P.S \ {v1, v2} := by simp [c.kS, c.k1, c.k2]
  rw [← Finset.add_sum_erase _ _ hk] at h1
  have he : (P.S \ {v1, v2}).erase vk = P.S \ {v1, v2, vk} := by
    ext x
    simp only [Finset.mem_erase, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
    tauto
  rw [he, ← Finset.sum_filter_add_sum_filter_not _ (fun w => P.below w ⊆ {v1, v2})] at h1
  rw [Finset.sum_eq_zero (s := (P.S \ {v1, v2, vk}).filter (fun w => ¬ P.below w ⊆ {v1, v2}))
    (fun w hw => q4_pi_eq_zero (Finset.mem_filter.1 hw).2)] at h1
  unfold Q4Z
  linarith

/-- (Z2): the first-place rates after `{1,2,k}`. -/
theorem sum_Z12k :
    ∑ w ∈ Q4Z P v1 v2 vk, P.pi w {v1, v2, vk} + ∑ w ∈ P.above vk, P.pi w {v1, v2, vk} = 1 := by
  have hne : (P.S \ {v1, v2, vk}).Nonempty :=
    ⟨vj, by simp [c.jS, c.j1, c.j2, c.njk]⟩
  have h1 := q4_pi_sum_eq_one hne
  rw [← Finset.sum_filter_add_sum_filter_not _ (fun w => P.below w ⊆ {v1, v2})] at h1
  have hsub : P.above vk ⊆ (P.S \ {v1, v2, vk}).filter (fun w => ¬ P.below w ⊆ {v1, v2}) := by
    intro w hw
    simp only [above, Finset.mem_filter] at hw
    simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨⟨hw.1, ?_⟩, ?_⟩
    · rintro (rfl | rfl | rfl)
      · exact c.nlt1 c.kS hw.2
      · exact c.nlt2 c.kS hw.2
      · exact P.irrefl _ hw.2
    · intro h
      have : vk ∈ P.below w := Finset.mem_filter.2 ⟨c.kS, hw.2⟩
      have := h this
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with h' | h'
      · exact c.k1 h'
      · exact c.k2 h'
  rw [← Finset.sum_subset hsub] at h1
  · unfold Q4Z
    linarith
  · intro w hw hwa
    apply q4_pi_eq_zero
    intro hb
    simp only [Finset.mem_filter] at hw
    apply hw.2
    intro z hz
    have hz' := hb hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz' ⊢
    rcases hz' with rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact absurd (Finset.mem_filter.2 ⟨(Finset.mem_sdiff.1 hw.1).1,
        (Finset.mem_filter.1 hz).2⟩) hwa

/-! #### Legal initial segments -/

theorem seg1 : P.IsSeg [v1] :=
  q4_seg_snoc q4_seg_nil c.s1 (by simp) (B := ∅) (by rw [c.b1]) (by simp)
theorem seg12 : P.IsSeg [v1, v2] :=
  q4_seg_snoc c.seg1 c.s2 (by simp [c.n12.symm]) (B := ∅) (by rw [c.b2]) (by simp)
theorem seg2 : P.IsSeg [v2] :=
  q4_seg_snoc q4_seg_nil c.s2 (by simp) (B := ∅) (by rw [c.b2]) (by simp)
theorem seg21 : P.IsSeg [v2, v1] :=
  q4_seg_snoc c.seg2 c.s1 (by simp [c.n12]) (B := ∅) (by rw [c.b1]) (by simp)
theorem seg1k : P.IsSeg [v1, vk] :=
  q4_seg_snoc c.seg1 c.kS (by simp [c.k1]) (B := {v1}) (by rw [c.bk]) (by simp)
theorem seg1j : P.IsSeg [v1, vj] :=
  q4_seg_snoc c.seg1 c.jS (by simp [c.j1]) (B := {v1}) (by rw [c.bj]) (by simp)
theorem seg12k : P.IsSeg [v1, v2, vk] :=
  q4_seg_snoc c.seg12 c.kS (by simp [c.k1, c.k2]) (B := {v1}) (by rw [c.bk]) (by simp)
theorem seg21k : P.IsSeg [v2, v1, vk] :=
  q4_seg_snoc c.seg21 c.kS (by simp [c.k1, c.k2]) (B := {v1}) (by rw [c.bk]) (by simp)
theorem seg12j : P.IsSeg [v1, v2, vj] :=
  q4_seg_snoc c.seg12 c.jS (by simp [c.j1, c.j2]) (B := {v1}) (by rw [c.bj]) (by simp)
theorem seg21j : P.IsSeg [v2, v1, vj] :=
  q4_seg_snoc c.seg21 c.jS (by simp [c.j1, c.j2]) (B := {v1}) (by rw [c.bj]) (by simp)
theorem seg1k2 : P.IsSeg [v1, vk, v2] :=
  q4_seg_snoc c.seg1k c.s2 (by simp [c.n12.symm, c.k2.symm]) (B := ∅) (by rw [c.b2]) (by simp)
theorem seg1j2 : P.IsSeg [v1, vj, v2] :=
  q4_seg_snoc c.seg1j c.s2 (by simp [c.n12.symm, c.j2.symm]) (B := ∅) (by rw [c.b2]) (by simp)
theorem seg1kj : P.IsSeg [v1, vk, vj] :=
  q4_seg_snoc c.seg1k c.jS (by simp [c.j1, c.njk]) (B := {v1}) (by rw [c.bj]) (by simp)
theorem seg1jk : P.IsSeg [v1, vj, vk] :=
  q4_seg_snoc c.seg1j c.kS (by simp [c.k1, c.njk.symm]) (B := {v1}) (by rw [c.bk]) (by simp)
theorem seg12jk : P.IsSeg [v1, v2, vj, vk] :=
  q4_seg_snoc c.seg12j c.kS (by simp [c.k1, c.k2, c.njk.symm]) (B := {v1}) (by rw [c.bk])
    (by simp)
theorem seg21jk : P.IsSeg [v2, v1, vj, vk] :=
  q4_seg_snoc c.seg21j c.kS (by simp [c.k1, c.k2, c.njk.symm]) (B := {v1}) (by rw [c.bk])
    (by simp)
theorem seg1j2k : P.IsSeg [v1, vj, v2, vk] :=
  q4_seg_snoc c.seg1j2 c.kS (by simp [c.k1, c.k2, c.njk.symm]) (B := {v1}) (by rw [c.bk])
    (by simp)

theorem seg12x {x : α} (hx : x ∈ Q4X P v1 v2 vj vk) : P.IsSeg [v1, v2, x] := by
  obtain ⟨hS', h1, h2, -, -, hb⟩ := c.mem_X.1 hx
  exact q4_seg_snoc c.seg12 hS' (by simp [h1, h2]) hb (by simp)
theorem seg21x {x : α} (hx : x ∈ Q4X P v1 v2 vj vk) : P.IsSeg [v2, v1, x] := by
  obtain ⟨hS', h1, h2, -, -, hb⟩ := c.mem_X.1 hx
  exact q4_seg_snoc c.seg21 hS' (by simp [h1, h2]) hb (by simp)
theorem seg12xk {x : α} (hx : x ∈ Q4X P v1 v2 vj vk) : P.IsSeg [v1, v2, x, vk] := by
  obtain ⟨-, -, -, -, hk, -⟩ := c.mem_X.1 hx
  exact q4_seg_snoc (c.seg12x hx) c.kS (by simp [c.k1, c.k2, hk.symm]) (B := {v1})
    (by rw [c.bk]) (by simp)
theorem seg21xk {x : α} (hx : x ∈ Q4X P v1 v2 vj vk) : P.IsSeg [v2, v1, x, vk] := by
  obtain ⟨-, -, -, -, hk, -⟩ := c.mem_X.1 hx
  exact q4_seg_snoc (c.seg21x hx) c.kS (by simp [c.k1, c.k2, hk.symm]) (B := {v1})
    (by rw [c.bk]) (by simp)
theorem seg12kx {x : α} (hx : x ∈ Q4X P v1 v2 vj vk) : P.IsSeg [v1, v2, vk, x] := by
  obtain ⟨hS', h1, h2, -, hk, hb⟩ := c.mem_X.1 hx
  exact q4_seg_snoc c.seg12k hS' (by simp [h1, h2, hk]) hb (by simp)

theorem seg1kx {x : α} (hx : x ∈ Q4V P v1 v2 vj vk) : P.IsSeg [v1, vk, x] := by
  obtain ⟨hS', h1, -, -, hk, hb⟩ := c.mem_V.1 hx
  exact q4_seg_snoc c.seg1k hS' (by simp [h1, hk]) hb (by simp)
theorem seg1kxj {x : α} (hx : x ∈ Q4V P v1 v2 vj vk) : P.IsSeg [v1, vk, x, vj] := by
  obtain ⟨-, -, -, hj, -, -⟩ := c.mem_V.1 hx
  exact q4_seg_snoc (c.seg1kx hx) c.jS (by simp [c.j1, c.njk, hj.symm]) (B := {v1})
    (by rw [c.bj]) (by simp)
theorem seg1kjx {x : α} (hx : x ∈ Q4V P v1 v2 vj vk) : P.IsSeg [v1, vk, vj, x] := by
  obtain ⟨hS', h1, -, hj, hk, hb⟩ := c.mem_V.1 hx
  exact q4_seg_snoc c.seg1kj hS' (by simp [h1, hj, hk]) hb (by simp)
theorem seg1kx2 {x : α} (hx : x ∈ Q4V P v1 v2 vj vk) : P.IsSeg [v1, vk, x, v2] := by
  obtain ⟨-, -, h2, -, -, -⟩ := c.mem_V.1 hx
  exact q4_seg_snoc (c.seg1kx hx) c.s2 (by simp [c.n12.symm, c.k2.symm, h2.symm]) (B := ∅)
    (by rw [c.b2]) (by simp)
theorem seg1k2x {x : α} (hx : x ∈ Q4V P v1 v2 vj vk) : P.IsSeg [v1, vk, v2, x] := by
  obtain ⟨hS', h1, h2, -, hk, hb⟩ := c.mem_V.1 hx
  exact q4_seg_snoc c.seg1k2 hS' (by simp [h1, h2, hk]) (fun z hz => by
    have := hb hz; simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢; tauto)
    (B := {v1, vk, v2}) (by simp)

/-! #### Equal prefix probabilities -/

theorem pr21 : P.Pr (fun l => [v2, v1] <+: l) = P.Pr (fun l => [v1, v2] <+: l) :=
  P.Pr_prefix_eq c.seg21 c.seg12 (by ext; simp; tauto)
theorem pr21k : P.Pr (fun l => [v2, v1, vk] <+: l) = P.Pr (fun l => [v1, v2, vk] <+: l) :=
  P.Pr_prefix_eq c.seg21k c.seg12k (by ext; simp; tauto)
theorem pr1k2 : P.Pr (fun l => [v1, vk, v2] <+: l) = P.Pr (fun l => [v1, v2, vk] <+: l) :=
  P.Pr_prefix_eq c.seg1k2 c.seg12k (by ext; simp; tauto)
theorem pr21j : P.Pr (fun l => [v2, v1, vj] <+: l) = P.Pr (fun l => [v1, v2, vj] <+: l) :=
  P.Pr_prefix_eq c.seg21j c.seg12j (by ext; simp; tauto)
theorem pr1j2 : P.Pr (fun l => [v1, vj, v2] <+: l) = P.Pr (fun l => [v1, v2, vj] <+: l) :=
  P.Pr_prefix_eq c.seg1j2 c.seg12j (by ext; simp; tauto)
theorem pr1kj : P.Pr (fun l => [v1, vk, vj] <+: l) = P.Pr (fun l => [v1, vj, vk] <+: l) :=
  P.Pr_prefix_eq c.seg1kj c.seg1jk (by ext; simp; tauto)
theorem pr21xk {x : α} (hx : x ∈ Q4X P v1 v2 vj vk) :
    P.Pr (fun l => [v2, v1, x, vk] <+: l) = P.Pr (fun l => [v1, v2, x, vk] <+: l) :=
  P.Pr_prefix_eq (c.seg21xk hx) (c.seg12xk hx) (by ext; simp; tauto)
theorem pr12xk {x : α} (hx : x ∈ Q4X P v1 v2 vj vk) :
    P.Pr (fun l => [v1, v2, x, vk] <+: l) = P.Pr (fun l => [v1, v2, vk, x] <+: l) :=
  P.Pr_prefix_eq (c.seg12xk hx) (c.seg12kx hx) (by ext; simp; tauto)

/-! #### The count for `k ◁ j` -/

theorem count_kj :
    P.Pr (fun l => [v1, vk] <+: l) + P.Pr (fun l => [v1, v2, vk] <+: l) +
      P.Pr (fun l => [v2, v1, vk] <+: l) +
      ∑ x ∈ Q4X P v1 v2 vj vk, P.Pr (fun l => [v1, v2, x, vk] <+: l) +
      ∑ x ∈ Q4X P v1 v2 vj vk, P.Pr (fun l => [v2, v1, x, vk] <+: l) ≤ P.prec vk vj := by
  have n1 := c.n12
  have n2 := c.n12.symm
  have n3 := c.j1
  have n4 := c.j1.symm
  have n5 := c.j2
  have n6 := c.j2.symm
  have n7 := c.k1
  have n8 := c.k1.symm
  have n9 := c.k2
  have n10 := c.k2.symm
  have n11 := c.njk
  have n12 := c.njk.symm
  have hD := s45_Pr_sum_disj (P := P) (Q4X P v1 v2 vj vk) (fun x l => [v1, v2, x, vk] <+: l) (by
    intro l _ x _ y _ h1 h2
    by_contra hne
    exact q4_pfx_ne (i := 2) (a := x) (b := y) h1 h2 rfl rfl hne)
  have hE := s45_Pr_sum_disj (P := P) (Q4X P v1 v2 vj vk) (fun x l => [v2, v1, x, vk] <+: l) (by
    intro l _ x _ y _ h1 h2
    by_contra hne
    exact q4_pfx_ne (i := 2) (a := x) (b := y) h1 h2 rfl rfl hne)
  rw [hD, hE]
  rw [← P.Pr_or (E := fun l => [v1, vk] <+: l) (F := fun l => [v1, v2, vk] <+: l) (by
      intro l _ ⟨h1, h2⟩
      rcases q4_pfx_cases h1 h2 with h | h <;> simp_all)]
  rw [← P.Pr_or (E := fun l => [v1, vk] <+: l ∨ [v1, v2, vk] <+: l)
      (F := fun l => [v2, v1, vk] <+: l) (by
      intro l _ ⟨h1, h2⟩
      rcases h1 with h1 | h1 <;> rcases q4_pfx_cases h1 h2 with h | h <;> simp_all)]
  rw [← P.Pr_or (E := fun l => ([v1, vk] <+: l ∨ [v1, v2, vk] <+: l) ∨ [v2, v1, vk] <+: l)
      (F := fun l => ∃ x ∈ Q4X P v1 v2 vj vk, [v1, v2, x, vk] <+: l) (by
      intro l _ ⟨h1, x, hx, h2⟩
      have hx' := c.mem_X.1 hx
      rcases h1 with (h1 | h1) | h1 <;> rcases q4_pfx_cases h1 h2 with h | h <;> simp_all)]
  rw [← P.Pr_or (E := fun l => (([v1, vk] <+: l ∨ [v1, v2, vk] <+: l) ∨ [v2, v1, vk] <+: l) ∨
      ∃ x ∈ Q4X P v1 v2 vj vk, [v1, v2, x, vk] <+: l)
      (F := fun l => ∃ x ∈ Q4X P v1 v2 vj vk, [v2, v1, x, vk] <+: l) (by
      intro l _ ⟨h1, x, hx, h2⟩
      have hx' := c.mem_X.1 hx
      rcases h1 with ((h1 | h1) | h1) | ⟨y, hy, h1⟩
      · rcases q4_pfx_cases h1 h2 with h | h <;> simp_all
      · rcases q4_pfx_cases h1 h2 with h | h <;> simp_all
      · rcases q4_pfx_cases h1 h2 with h | h <;> simp_all
      · rcases q4_pfx_cases h1 h2 with h | h <;> simp_all)]
  unfold prec
  apply P.Pr_mono
  intro l _ h
  rcases h with (((h | h) | h) | ⟨x, hx, h⟩) | ⟨x, hx, h⟩
  · exact q4_rk_lt_of_prefix h (by simp) (by simp [n3, n11])
  · exact q4_rk_lt_of_prefix h (by simp) (by simp [n3, n5, n11])
  · exact q4_rk_lt_of_prefix h (by simp) (by simp [n3, n5, n11])
  · have hx' := c.mem_X.1 hx
    exact q4_rk_lt_of_prefix h (by simp) (by simp [n3, n5, n11, hx'.2.2.2.1.symm])
  · have hx' := c.mem_X.1 hx
    exact q4_rk_lt_of_prefix h (by simp) (by simp [n3, n5, n11, hx'.2.2.2.1.symm])

/-! #### Products of first-place rates -/

theorem id1 : P.IsIdeal {v1} := by have := c.seg1.1; rwa [q4_tf1] at this
theorem id12 : P.IsIdeal {v1, v2} := by have := c.seg12.1; rwa [q4_tf2] at this
theorem id12k : P.IsIdeal {v1, v2, vk} := by have := c.seg12k.1; rwa [q4_tf3] at this
theorem id12j : P.IsIdeal {v1, v2, vj} := by have := c.seg12j.1; rwa [q4_tf3] at this
theorem id1jk : P.IsIdeal {v1, vj, vk} := by have := c.seg1jk.1; rwa [q4_tf3] at this
theorem id1k : P.IsIdeal {v1, vk} := by have := c.seg1k.1; rwa [q4_tf2] at this
theorem id1j : P.IsIdeal {v1, vj} := by have := c.seg1j.1; rwa [q4_tf2] at this

theorem pr1k_eq : P.Pr (fun l => [v1, vk] <+: l) = P.Pr (fun l => [v1] <+: l) * P.pi vk {v1} := by
  rw [← q4_tf1]; exact q4_Pr_app c.seg1 c.kS (by simp [c.k1])
theorem pr1j_eq : P.Pr (fun l => [v1, vj] <+: l) = P.Pr (fun l => [v1] <+: l) * P.pi vj {v1} := by
  rw [← q4_tf1]; exact q4_Pr_app c.seg1 c.jS (by simp [c.j1])
theorem pr12k_eq :
    P.Pr (fun l => [v1, v2, vk] <+: l) = P.Pr (fun l => [v1, v2] <+: l) * P.pi vk {v1, v2} := by
  rw [← q4_tf2]; exact q4_Pr_app c.seg12 c.kS (by simp [c.k1, c.k2])
theorem pr12j_eq :
    P.Pr (fun l => [v1, v2, vj] <+: l) = P.Pr (fun l => [v1, v2] <+: l) * P.pi vj {v1, v2} := by
  rw [← q4_tf2]; exact q4_Pr_app c.seg12 c.jS (by simp [c.j1, c.j2])
theorem pr1jk_eq :
    P.Pr (fun l => [v1, vj, vk] <+: l) = P.Pr (fun l => [v1, vj] <+: l) * P.pi vk {v1, vj} := by
  rw [← q4_tf2]; exact q4_Pr_app c.seg1j c.kS (by simp [c.k1, c.njk.symm])
theorem pr12x_eq {x : α} (hx : x ∈ Q4X P v1 v2 vj vk) :
    P.Pr (fun l => [v1, v2, x] <+: l) = P.Pr (fun l => [v1, v2] <+: l) * P.pi x {v1, v2} := by
  obtain ⟨hS', h1, h2, -, -, -⟩ := c.mem_X.1 hx
  rw [← q4_tf2]; exact q4_Pr_app c.seg12 hS' (by simp [h1, h2])
theorem pr12xk_eq' {x : α} (hx : x ∈ Q4X P v1 v2 vj vk) :
    P.Pr (fun l => [v1, v2, x, vk] <+: l) =
      P.Pr (fun l => [v1, v2, x] <+: l) * P.pi vk {v1, v2, x} := by
  obtain ⟨-, -, -, -, hk, -⟩ := c.mem_X.1 hx
  rw [← q4_tf3]; exact q4_Pr_app (c.seg12x hx) c.kS (by simp [c.k1, c.k2, hk.symm])
theorem pr12kx_eq {x : α} (hx : x ∈ Q4X P v1 v2 vj vk) :
    P.Pr (fun l => [v1, v2, vk, x] <+: l) =
      P.Pr (fun l => [v1, v2, vk] <+: l) * P.pi x {v1, v2, vk} := by
  obtain ⟨hS', h1, h2, -, hk, -⟩ := c.mem_X.1 hx
  rw [← q4_tf3]; exact q4_Pr_app c.seg12k hS' (by simp [h1, h2, hk])

theorem sum_X12 :
    ∑ x ∈ Q4X P v1 v2 vj vk, P.pi x {v1, v2} = 1 - P.pi vk {v1, v2} - P.pi vj {v1, v2} := by
  have h := c.sum_Z12
  rw [← Finset.add_sum_erase _ _ c.j_mem_Z] at h
  unfold Q4X
  linarith

theorem sum_X12k :
    ∑ x ∈ Q4X P v1 v2 vj vk, P.pi x {v1, v2, vk} =
      1 - P.pi vj {v1, v2, vk} - ∑ w ∈ P.above vk, P.pi w {v1, v2, vk} := by
  have h := c.sum_Z12k
  rw [← Finset.add_sum_erase _ _ c.j_mem_Z] at h
  unfold Q4X
  linarith

theorem pik_mono_X (I : Inputs) {x : α} (hx : x ∈ Q4X P v1 v2 vj vk) :
    P.pi vk {v1} ≤ P.pi vk {v1, v2, x} ∧ P.pi vk {v1, v2} ≤ P.pi vk {v1, v2, x} := by
  obtain ⟨-, -, -, -, hk, -⟩ := c.mem_X.1 hx
  have hK : P.IsIdeal {v1, v2, x} := by have := (c.seg12x hx).1; rwa [q4_tf3] at this
  have hnot : vk ∉ ({v1, v2, x} : Finset α) := by simp [c.k1, c.k2, hk.symm]
  exact ⟨(I.bc152 P {v1} _ vk c.id1 hK (by simp) c.kS hnot (by rw [c.bk])).1,
    (I.bc152 P {v1, v2} _ vk c.id12 hK (by intro y; simp; tauto) c.kS hnot
      (by rw [c.bk]; simp)).1⟩

/-- `Q ≥ β + 2C + 2 π (ρ - C - D)` for a lower bound `π` of the first-place rate of `k`
after `12x`. -/
theorem kj_bound (π0 : ℝ)
    (h : ∀ x ∈ Q4X P v1 v2 vj vk, π0 ≤ P.pi vk {v1, v2, x}) :
    P.Pr (fun l => [v1, vk] <+: l) + 2 * P.Pr (fun l => [v1, v2, vk] <+: l) +
      2 * π0 * (P.Pr (fun l => [v1, v2] <+: l) - P.Pr (fun l => [v1, v2, vk] <+: l) -
        P.Pr (fun l => [v1, v2, vj] <+: l)) ≤ P.prec vk vj := by
  have hc := c.count_kj
  rw [c.pr21k, Finset.sum_congr rfl (fun x hx => c.pr21xk hx)] at hc
  have hsum : π0 * (P.Pr (fun l => [v1, v2] <+: l) - P.Pr (fun l => [v1, v2, vk] <+: l) -
        P.Pr (fun l => [v1, v2, vj] <+: l)) ≤
      ∑ x ∈ Q4X P v1 v2 vj vk, P.Pr (fun l => [v1, v2, x, vk] <+: l) := by
    rw [c.pr12k_eq, c.pr12j_eq]
    have e : P.Pr (fun l => [v1, v2] <+: l) - P.Pr (fun l => [v1, v2] <+: l) * P.pi vk {v1, v2} -
        P.Pr (fun l => [v1, v2] <+: l) * P.pi vj {v1, v2} =
        P.Pr (fun l => [v1, v2] <+: l) * ∑ x ∈ Q4X P v1 v2 vj vk, P.pi x {v1, v2} := by
      rw [c.sum_X12]; ring
    rw [e, Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro x hx
    rw [c.pr12xk_eq' hx, c.pr12x_eq hx]
    have h0 : 0 ≤ P.Pr (fun l => [v1, v2] <+: l) * P.pi x {v1, v2} :=
      mul_nonneg (Pr_nonneg _ _) (s45_pi_nonneg _ _)
    nlinarith [h x hx]
  linarith

/-- `Q ≥ β + 2C(2 - a - u)`. -/
theorem kj_bound2 :
    P.Pr (fun l => [v1, vk] <+: l) + 2 * P.Pr (fun l => [v1, v2, vk] <+: l) +
      2 * P.Pr (fun l => [v1, v2, vk] <+: l) *
        (1 - P.pi vj {v1, v2, vk} - ∑ w ∈ P.above vk, P.pi w {v1, v2, vk}) ≤ P.prec vk vj := by
  have hc := c.count_kj
  rw [c.pr21k, Finset.sum_congr rfl (fun x hx => c.pr21xk hx)] at hc
  have hsum : ∑ x ∈ Q4X P v1 v2 vj vk, P.Pr (fun l => [v1, v2, x, vk] <+: l) =
      P.Pr (fun l => [v1, v2, vk] <+: l) *
        (1 - P.pi vj {v1, v2, vk} - ∑ w ∈ P.above vk, P.pi w {v1, v2, vk}) := by
    rw [← c.sum_X12k, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x hx
    rw [c.pr12xk hx, c.pr12kx_eq hx]
  linarith

/-- The count behind `k = 4`: prefixes in which `k` precedes a fifth element `x`. -/
theorem count_kx (I : Inputs) {x : α} (hx1 : x ≠ v1) (hx2 : x ≠ v2) (hxj : x ≠ vj)
    (hxk : x ≠ vk) :
    P.Pr (fun l => [v1, vk] <+: l) + 2 * P.Pr (fun l => [v1, v2, vk] <+: l) +
      P.Pr (fun l => [v1, vj, vk] <+: l) +
      3 * P.Pr (fun l => [v1, v2, vj] <+: l) * P.pi vk {v1} ≤ P.prec vk x := by
  have n1 := c.n12
  have n2 := c.n12.symm
  have n3 := c.j1
  have n4 := c.j1.symm
  have n5 := c.j2
  have n6 := c.j2.symm
  have n7 := c.k1
  have n8 := c.k1.symm
  have n9 := c.k2
  have n10 := c.k2.symm
  have n11 := c.njk
  have n12 := c.njk.symm
  have hsum := q4_Pr_pfx_sum (P := P) [[v1, vk], [v1, v2, vk], [v2, v1, vk], [v1, vj, vk],
    [v1, v2, vj, vk], [v2, v1, vj, vk], [v1, vj, v2, vk]] (by
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq, List.Pairwise.nil, and_true]
    repeat' apply And.intro
    all_goals first
      | (intro l _ ⟨h1, h2⟩
         rcases q4_pfx_cases h1 h2 with h | h <;> simp_all)
      | (intro _ h; exact h.elim))
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hsum
  have hle : P.Pr (fun l => ∃ u ∈ [[v1, vk], [v1, v2, vk], [v2, v1, vk], [v1, vj, vk],
      [v1, v2, vj, vk], [v2, v1, vj, vk], [v1, vj, v2, vk]], u <+: l) ≤ P.prec vk x := by
    unfold prec
    apply P.Pr_mono
    intro l _ ⟨u, hu, h⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact q4_rk_lt_of_prefix h (by simp) (by simp [hx1, hx2, hxj, hxk])
  have hπ : P.pi vk {v1} ≤ P.pi vk {v1, v2, vj} :=
    (I.bc152 P {v1} _ vk c.id1 c.id12j (by simp) c.kS (by simp [c.k1, c.k2, c.njk.symm])
      (by rw [c.bk])).1
  have e1 : P.Pr (fun l => [v1, v2, vj, vk] <+: l) =
      P.Pr (fun l => [v1, v2, vj] <+: l) * P.pi vk {v1, v2, vj} := by
    rw [← q4_tf3]; exact q4_Pr_app c.seg12j c.kS (by simp [c.k1, c.k2, c.njk.symm])
  have e2 : P.Pr (fun l => [v2, v1, vj, vk] <+: l) =
      P.Pr (fun l => [v1, v2, vj] <+: l) * P.pi vk {v1, v2, vj} := by
    rw [← c.pr21j, show ({v1, v2, vj} : Finset α) = [v2, v1, vj].toFinset by ext; simp; tauto]
    exact q4_Pr_app c.seg21j c.kS (by simp [c.k1, c.k2, c.njk.symm])
  have e3 : P.Pr (fun l => [v1, vj, v2, vk] <+: l) =
      P.Pr (fun l => [v1, v2, vj] <+: l) * P.pi vk {v1, v2, vj} := by
    rw [← c.pr1j2, show ({v1, v2, vj} : Finset α) = [v1, vj, v2].toFinset by ext; simp; tauto]
    exact q4_Pr_app c.seg1j2 c.kS (by simp [c.k1, c.k2, c.njk.symm])
  rw [e1, e2, e3, c.pr21k] at hsum
  have h0 : 0 ≤ P.Pr (fun l => [v1, v2, vj] <+: l) := Pr_nonneg _ _
  nlinarith

/-! #### Ranks after the prefix `1k` -/

theorem rk_ge3 {l : List α} (hl : l ∈ P.ext) (h : [v1, vk] <+: l) {a : α} (ha1 : a ≠ v1)
    (hak : a ≠ vk) : 3 ≤ rk l a := by
  obtain ⟨t, rfl⟩ := h
  show 3 ≤ rk (v1 :: vk :: t) a
  rw [q4_rk_c2 ha1.symm hak.symm]
  have := rk_pos t a
  omega

theorem pfx1ka {l : List α} (hl : l ∈ P.ext) {a : α} (ha : a ∈ P.S) (ha1 : a ≠ v1)
    (hak : a ≠ vk) : [v1, vk, a] <+: l ↔ [v1, vk] <+: l ∧ rk l a = 3 := by
  constructor
  · intro h
    obtain ⟨t, rfl⟩ := h
    refine ⟨⟨a :: t, rfl⟩, ?_⟩
    show rk (v1 :: vk :: a :: t) a = 3
    rw [q4_rk_c2 ha1.symm hak.symm]
    simp [rk]
  · rintro ⟨⟨t, rfl⟩, h⟩
    have hal : a ∈ t := by
      have := ((P.mem_ext.1 hl).2.1 a).2 ha
      simp only [List.cons_append, List.nil_append, List.mem_cons] at this
      rcases this with h' | h' | h'
      · exact absurd h' ha1
      · exact absurd h' hak
      · exact h'
    change rk (v1 :: vk :: t) a = 3 at h
    rw [q4_rk_c2 ha1.symm hak.symm] at h
    have h1 := (q4_rk_one_iff hal).1 (by omega)
    simpa using h1

theorem pr_Uev0 : P.Pr (Q4U v1 v2 vj vk 0) = P.Pr (fun l => [v1, vk, v2] <+: l) := by
  apply Pr_congr
  intro l hl
  rw [c.pfx1ka hl c.s2 c.n12.symm c.k2.symm]
  unfold Q4U
  constructor
  · rintro ⟨h1, h2, -⟩; exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    refine ⟨h1, h2, ?_⟩
    have := c.rk_ge3 hl h1 c.j1 c.njk
    have hne : rk l vj ≠ rk l v2 := fun h => c.j2 (P.rk_inj hl c.jS c.s2 h)
    omega

theorem pr_Jev0 : P.Pr (Q4J v1 v2 vj vk 0) = P.Pr (fun l => [v1, vk, vj] <+: l) := by
  apply Pr_congr
  intro l hl
  rw [c.pfx1ka hl c.jS c.j1 c.njk]
  unfold Q4J
  constructor
  · rintro ⟨h1, h2, -⟩; exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    refine ⟨h1, h2, ?_⟩
    have := c.rk_ge3 hl h1 c.n12.symm c.k2.symm
    have hne : rk l vj ≠ rk l v2 := fun h => c.j2 (P.rk_inj hl c.jS c.s2 h)
    omega

theorem sum_Jev : ∑ i ∈ Finset.range P.S.card, P.Pr (Q4J v1 v2 vj vk i) =
    P.Pr (fun l => [v1, vk] <+: l ∧ rk l vj < rk l v2) := by
  rw [s45_Pr_sum_disj (P := P) _ (Q4J v1 v2 vj vk) (by
    intro l _ i _ i' _ h h'
    have := h.2.1; have := h'.2.1; omega)]
  apply Pr_congr
  intro l hl
  constructor
  · rintro ⟨i, -, h1, h2, h3⟩; exact ⟨h1, by omega⟩
  · rintro ⟨h1, h2⟩
    have h3 := c.rk_ge3 hl h1 c.j1 c.njk
    have h4 := P.rk_le hl c.jS
    exact ⟨rk l vj - 3, Finset.mem_range.2 (by omega), h1, by omega, by omega⟩

theorem sum_Uev : ∑ i ∈ Finset.range P.S.card, P.Pr (Q4U v1 v2 vj vk i) =
    P.Pr (fun l => [v1, vk] <+: l ∧ ¬ rk l vj < rk l v2) := by
  rw [s45_Pr_sum_disj (P := P) _ (Q4U v1 v2 vj vk) (by
    intro l _ i _ i' _ h h'
    have := h.2.1; have := h'.2.1; omega)]
  apply Pr_congr
  intro l hl
  have hne : rk l vj ≠ rk l v2 := fun h => c.j2 (P.rk_inj hl c.jS c.s2 h)
  constructor
  · rintro ⟨i, -, h1, h2, h3⟩; exact ⟨h1, by omega⟩
  · rintro ⟨h1, h2⟩
    have h3 := c.rk_ge3 hl h1 c.n12.symm c.k2.symm
    have h4 := P.rk_le hl c.s2
    exact ⟨rk l v2 - 3, Finset.mem_range.2 (by omega), h1, by omega, by omega⟩

theorem sum_UJ : ∑ i ∈ Finset.range P.S.card, P.Pr (Q4U v1 v2 vj vk i) +
    ∑ i ∈ Finset.range P.S.card, P.Pr (Q4J v1 v2 vj vk i) = P.Pr (fun l => [v1, vk] <+: l) := by
  rw [c.sum_Uev, c.sum_Jev, add_comm]
  exact P.Pr_and_add_and_not _ _

theorem Jev_large {i : ℕ} (hi : P.S.card ≤ i) : P.Pr (Q4J v1 v2 vj vk i) = 0 := by
  rw [← P.Pr_false]
  apply Pr_congr
  intro l hl
  simp only [iff_false]
  intro h
  have := P.rk_le hl c.jS
  have := h.2.1
  omega

/-! #### `(18)`: Bai–Chan Lemma 12.2 after the prefix `1k` -/

theorem count_j2 (I : Inputs) (hpos : 0 < P.Pr (fun l => [v1, vk] <+: l)) :
    P.Pr (fun l => [v1, vk, vj] <+: l) / P.Pr (fun l => [v1, vk] <+: l) *
      (2 * P.Pr (fun l => [v1, vk] <+: l) - P.Pr (fun l => [v1, vk, vj] <+: l) -
        P.Pr (fun l => [v1, vk, v2] <+: l)) ≤
      P.Pr (fun l => [v1, vk] <+: l ∧ rk l vj < rk l v2) := by
  have hsup : ∀ l : List α, ({v1, vk} : Finset α).sup (rk l) = max (rk l v1) (rk l vk) := by
    intro l
    rw [Finset.sup_insert, Finset.sup_singleton]
  have hcond : ∀ l ∈ P.ext, (({v1, vk} : Finset α).sup (rk l) < rk l v2 ∧
      ({v1, vk} : Finset α).sup (rk l) < rk l vj) ↔ [v1, vk] <+: l := by
    intro l hl
    rw [hsup]
    exact c.cond1k hl
  have hnext : ∀ a ∈ P.S, a ≠ v1 → a ≠ vk → ∀ l ∈ P.ext,
      ((({v1, vk} : Finset α).sup (rk l) < rk l v2 ∧
        ({v1, vk} : Finset α).sup (rk l) < rk l vj) ∧
        rk l a = ({v1, vk} : Finset α).sup (rk l) + 1) ↔ [v1, vk, a] <+: l := by
    intro a ha ha1 hak l hl
    rw [hcond l hl, c.pfx1ka hl ha ha1 hak]
    apply and_congr_right
    intro h
    obtain ⟨t, rfl⟩ := h
    rw [hsup]
    show rk (v1 :: vk :: t) a = max (rk (v1 :: vk :: t) v1) (rk (v1 :: vk :: t) vk) + 1 ↔
      rk (v1 :: vk :: t) a = 3
    rw [q4_rk_c0, q4_rk_c1 c.k1.symm]
    norm_num
  have hb := (I.bc122 P {v1, vk} v2 vj c.id1k c.s2 c.jS (by simp [c.n12.symm, c.k2.symm])
    (by simp [c.j1, c.njk]) c.j2.symm (by rw [P.Pr_congr hcond]; exact hpos)).1
  rw [P.Pr_congr hcond, P.Pr_congr (hnext vj c.jS c.j1 c.njk)] at hb
  have hT : P.Pr (fun l => (({v1, vk} : Finset α).sup (rk l) < rk l v2 ∧
      ({v1, vk} : Finset α).sup (rk l) < rk l vj) ∧ rk l vj < rk l v2) =
      P.Pr (fun l => [v1, vk] <+: l ∧ rk l vj < rk l v2) :=
    P.Pr_congr (fun l hl => and_congr_left' (hcond l hl))
  rw [hT] at hb
  have hEx : 2 * P.Pr (fun l => [v1, vk] <+: l) - P.Pr (fun l => [v1, vk, vj] <+: l) -
      P.Pr (fun l => [v1, vk, v2] <+: l) ≤
      P.Ex (fun l => if ({v1, vk} : Finset α).sup (rk l) < rk l v2 ∧
          ({v1, vk} : Finset α).sup (rk l) < rk l vj then
        ((min (rk l v2) (rk l vj) : ℕ) : ℝ) - ({v1, vk} : Finset α).sup (rk l) else 0) := by
    have e := P.Ex_mono (X := fun l =>
      2 * (if ({v1, vk} : Finset α).sup (rk l) < rk l v2 ∧
          ({v1, vk} : Finset α).sup (rk l) < rk l vj then (1:ℝ) else 0) -
        (if (({v1, vk} : Finset α).sup (rk l) < rk l v2 ∧
          ({v1, vk} : Finset α).sup (rk l) < rk l vj) ∧
          rk l vj = ({v1, vk} : Finset α).sup (rk l) + 1 then 1 else 0) -
        (if (({v1, vk} : Finset α).sup (rk l) < rk l v2 ∧
          ({v1, vk} : Finset α).sup (rk l) < rk l vj) ∧
          rk l v2 = ({v1, vk} : Finset α).sup (rk l) + 1 then 1 else 0))
      (Y := fun l => if ({v1, vk} : Finset α).sup (rk l) < rk l v2 ∧
          ({v1, vk} : Finset α).sup (rk l) < rk l vj then
        ((min (rk l v2) (rk l vj) : ℕ) : ℝ) - ({v1, vk} : Finset α).sup (rk l) else 0) (by
      intro l hl
      have hne : rk l vj ≠ rk l v2 := fun h => c.j2 (P.rk_inj hl c.jS c.s2 h)
      generalize ({v1, vk} : Finset α).sup (rk l) = m
      generalize rk l v2 = a at hne ⊢
      generalize rk l vj = b at hne ⊢
      by_cases hC : m < a ∧ m < b
      · rw [ite_eq_left hC, ite_eq_left hC]
        by_cases hb' : b = m + 1
        · rw [ite_eq_left ⟨hC, hb'⟩, ite_eq_right (fun h => hne (hb'.trans h.2.symm))]
          have : m + 1 ≤ min a b := by omega
          have : (m : ℝ) + 1 ≤ ((min a b : ℕ) : ℝ) := by exact_mod_cast this
          linarith
        · rw [ite_eq_right (fun h => hb' h.2)]
          by_cases ha' : a = m + 1
          · rw [ite_eq_left ⟨hC, ha'⟩]
            have : m + 1 ≤ min a b := by omega
            have : (m : ℝ) + 1 ≤ ((min a b : ℕ) : ℝ) := by exact_mod_cast this
            linarith
          · rw [ite_eq_right (fun h => ha' h.2)]
            have : m + 2 ≤ min a b := by omega
            have : (m : ℝ) + 2 ≤ ((min a b : ℕ) : ℝ) := by exact_mod_cast this
            linarith
      · rw [ite_eq_right hC, ite_eq_right hC, ite_eq_right (fun h => hC h.1),
          ite_eq_right (fun h => hC h.1)]
        norm_num)
    rw [P.Ex_sub, P.Ex_sub, P.Ex_const_mul, P.s45_Ex_ind, P.s45_Ex_ind, P.s45_Ex_ind,
      P.Pr_congr hcond, P.Pr_congr (hnext vj c.jS c.j1 c.njk),
      P.Pr_congr (hnext v2 c.s2 c.n12.symm c.k2.symm)] at e
    exact e
  have hF : 0 ≤ P.Pr (fun l => [v1, vk, vj] <+: l) / P.Pr (fun l => [v1, vk] <+: l) :=
    div_nonneg (Pr_nonneg _ _) (Pr_nonneg _ _)
  calc _ ≤ P.Pr (fun l => [v1, vk, vj] <+: l) / P.Pr (fun l => [v1, vk] <+: l) *
        P.Ex (fun l => if ({v1, vk} : Finset α).sup (rk l) < rk l v2 ∧
          ({v1, vk} : Finset α).sup (rk l) < rk l vj then
        ((min (rk l v2) (rk l vj) : ℕ) : ℝ) - ({v1, vk} : Finset α).sup (rk l) else 0) :=
        mul_le_mul_of_nonneg_left hEx hF
    _ ≤ _ := hb

theorem count_j2' : P.Pr (fun l => [v1, vj] <+: l) +
    P.Pr (fun l => [v1, vk] <+: l ∧ rk l vj < rk l v2) ≤ P.prec vj v2 := by
  rw [← P.Pr_or (by
    rintro l _ ⟨h1, h2, -⟩
    exact q4_pfx_ne (i := 1) (a := vj) (b := vk) h1 h2 rfl rfl c.njk)]
  unfold prec
  apply P.Pr_mono
  intro l _ h
  rcases h with h | ⟨-, h⟩
  · exact q4_rk_lt_of_prefix h (by simp) (by simp [c.n12.symm, c.j2.symm])
  · exact h

/-! #### The chain `(19b)` -/

/-- After a `U_i`-prefix the next entry is `j` with probability at least `a`. -/
theorem UJ_ge (I : Inputs) (i : ℕ) :
    P.pi vj {v1, v2, vk} * P.Pr (Q4U v1 v2 vj vk i) ≤
      P.Pr (fun l => Q4U v1 v2 vj vk i l ∧ rk l vj = i + 4) := by
  let G : List α → ℝ := fun w =>
    if [v1, vk] <+: w ∧ w[i + 2]? = some v2 ∧ vj ∉ w then 1 else 0
  have hiff : ∀ l ∈ P.ext, ([v1, vk] <+: l.take (i + 3) ∧ (l.take (i + 3))[i + 2]? = some v2 ∧
      vj ∉ l.take (i + 3)) ↔ Q4U v1 v2 vj vk i l := by
    intro l hl
    have hjl : vj ∈ l := ((P.mem_ext.1 hl).2.1 vj).2 c.jS
    rw [List.prefix_take_iff, List.getElem?_take, ite_eq_left (by omega),
      ← P.s45_rk_eq_iff hl c.s2, list_mem_take_iff hjl]
    unfold Q4U
    unfold rk
    simp only [List.length_cons, List.length_nil]
    constructor
    · rintro ⟨⟨h1, -⟩, h2, h3⟩; exact ⟨h1, by omega, by omega⟩
    · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h1, by omega⟩, by omega, by omega⟩
  have hG : ∀ l ∈ P.ext, G (l.take (i + 3)) = if Q4U v1 v2 vj vk i l then 1 else 0 := by
    intro l hl
    simp only [G]
    by_cases h : Q4U v1 v2 vj vk i l
    · rw [ite_eq_left ((hiff l hl).2 h), ite_eq_left h]
    · rw [ite_eq_right (fun h' => h ((hiff l hl).1 h')), ite_eq_right h]
  have hnext := P.sum_next (i + 3) vj G
  rw [P.Pr_eq_sum, P.Pr_eq_sum, ← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ P.e_pos_real.le
  calc _ = ∑ l ∈ P.ext, G (l.take (i + 3)) * P.pi vj {v1, v2, vk} := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro l hl
        rw [hG l hl]
        ring
    _ ≤ ∑ l ∈ P.ext, G (l.take (i + 3)) *
          (if vj ∉ l.take (i + 3) ∧ P.below vj ⊆ (l.take (i + 3)).toFinset ∧ vj ∈ P.S
            then P.pi vj (l.take (i + 3)).toFinset else 0) := by
        apply Finset.sum_le_sum
        intro l hl
        rw [hG l hl]
        by_cases h : Q4U v1 v2 vj vk i l
        · rw [ite_eq_left h, one_mul, one_mul]
          obtain ⟨h1, h2, h3⟩ := (hiff l hl).2 h
          have hv1 : v1 ∈ l.take (i + 3) := h1.subset (by simp)
          have hvk : vk ∈ l.take (i + 3) := h1.subset (by simp)
          have hv2 : v2 ∈ l.take (i + 3) := List.mem_of_getElem? h2
          rw [ite_eq_left ⟨h3, by rw [c.bj]; simpa using hv1, c.jS⟩]
          refine (I.bc152 P {v1, v2, vk} _ vj c.id12k (P.s45_take_isIdeal hl _) ?_ c.jS
            (by simpa using h3) (by rw [c.bj]; simp)).1
          intro z hz
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl | rfl <;> simpa
        · rw [ite_eq_right h, zero_mul, zero_mul]
    _ = ∑ l ∈ P.ext, G (l.take (i + 3)) * (if l[i + 3]? = some vj then 1 else 0) := hnext.symm
    _ = _ := by
        apply Finset.sum_congr rfl
        intro l hl
        rw [hG l hl]
        have hr := P.s45_rk_eq_iff hl c.jS (i + 3)
        by_cases h : Q4U v1 v2 vj vk i l
        · by_cases h' : l[i + 3]? = some vj
          · rw [ite_eq_left h, ite_eq_left h', ite_eq_left ⟨h, hr.2 h'⟩]; ring
          · rw [ite_eq_left h, ite_eq_right h', ite_eq_right (fun h'' => h' (hr.1 h''.2))]
            ring
        · rw [ite_eq_right h, zero_mul]
          exact (ite_eq_right (fun h'' => h h''.1)).symm

/-- Swapping the last two entries: `J_i ≥ J_{i+1} + (U_i followed by j)`. -/
theorem J_step (i : ℕ) :
    P.Pr (Q4J v1 v2 vj vk (i + 1)) + P.Pr (fun l => Q4U v1 v2 vj vk i l ∧ rk l vj = i + 4) ≤
      P.Pr (Q4J v1 v2 vj vk i) := by
  have e1 : P.Pr (Q4J v1 v2 vj vk (i + 1)) =
      P.Pr (fun l => rk l vj = (i + 3) + 1 ∧ ([v1, vk] <+: l ∧ i + 4 < rk l v2)) :=
    P.Pr_congr (fun l _ => by unfold Q4J; constructor <;> rintro ⟨a, b, d⟩ <;> exact ⟨b, a, d⟩)
  have e2 : P.Pr (fun l => Q4U v1 v2 vj vk i l ∧ rk l vj = i + 4) =
      P.Pr (fun l => rk l vj = (i + 3) + 1 ∧ ([v1, vk] <+: l ∧ rk l v2 = i + 3)) :=
    P.Pr_congr (fun l _ => by
      unfold Q4U
      constructor
      · rintro ⟨⟨a, b, -⟩, d⟩; exact ⟨d, a, b⟩
      · rintro ⟨d, a, b⟩; exact ⟨⟨a, b, by omega⟩, d⟩)
  have e3 : P.Pr (Q4J v1 v2 vj vk i) =
      P.Pr (fun l => rk l vj = (i + 2) + 1 ∧ ([v1, vk] <+: l ∧ i + 3 < rk l v2)) :=
    P.Pr_congr (fun l _ => by unfold Q4J; constructor <;> rintro ⟨a, b, d⟩ <;> exact ⟨b, a, d⟩)
  rw [e1, e2, e3]
  have he := P.e_pos_real
  rw [← mul_le_mul_iff_of_pos_right he, add_mul, q4_Pr_rk_ins c.jS, q4_Pr_rk_ins c.jS,
    q4_Pr_rk_ins c.jS, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro l hl
  have hna := P.not_mem_of_er hl
  have h2l : v2 ∈ l := P.mem_of_er hl (by simp [c.s2, c.j2.symm])
  have hhi := P.hi_le_length (a := vj) l
  have hlo := q4_lo_of_below c.bj l
  have hr2 : ∀ d, d ≤ l.length → rk (l.insertIdx d vj) v2 =
      if l.idxOf v2 < d then rk l v2 else rk l v2 + 1 :=
    fun d hd => rk_insertIdx_of_mem hna h2l hd
  have hp : ∀ d, 2 ≤ d → d ≤ l.length → ([v1, vk] <+: l.insertIdx d vj ↔ [v1, vk] <+: l) :=
    fun d hd hd' => q4_prefix_insertIdx vj (by simp; omega) hd'
  have hv1 : [v1, vk] <+: l → rk l v1 = 1 := by
    rintro ⟨t, rfl⟩
    simp [rk]
  have hrk : rk l v2 = l.idxOf v2 + 1 := rfl
  have imp1 : (P.lo vj l ≤ i + 3 ∧ i + 3 ≤ P.hi vj l ∧ [v1, vk] <+: l.insertIdx (i + 3) vj ∧
      i + 4 < rk (l.insertIdx (i + 3) vj) v2) →
      (P.lo vj l ≤ i + 2 ∧ i + 2 ≤ P.hi vj l ∧ [v1, vk] <+: l.insertIdx (i + 2) vj ∧
      i + 3 < rk (l.insertIdx (i + 2) vj) v2) := by
    rintro ⟨hA1, hA2, hA3, hA4⟩
    have hl3 : i + 3 ≤ l.length := hA2.trans hhi
    rw [hp _ (by omega) hl3] at hA3
    rw [hr2 _ hl3] at hA4
    refine ⟨by rw [hlo, hv1 hA3]; omega, by omega, (hp _ (by omega) (by omega)).2 hA3, ?_⟩
    rw [hr2 _ (by omega)]
    split_ifs at hA4 ⊢ <;> omega
  have imp2 : (P.lo vj l ≤ i + 3 ∧ i + 3 ≤ P.hi vj l ∧ [v1, vk] <+: l.insertIdx (i + 3) vj ∧
      rk (l.insertIdx (i + 3) vj) v2 = i + 3) →
      (P.lo vj l ≤ i + 2 ∧ i + 2 ≤ P.hi vj l ∧ [v1, vk] <+: l.insertIdx (i + 2) vj ∧
      i + 3 < rk (l.insertIdx (i + 2) vj) v2) := by
    rintro ⟨hA1, hA2, hA3, hA4⟩
    have hl3 : i + 3 ≤ l.length := hA2.trans hhi
    rw [hp _ (by omega) hl3] at hA3
    rw [hr2 _ hl3] at hA4
    refine ⟨by rw [hlo, hv1 hA3]; omega, by omega, (hp _ (by omega) (by omega)).2 hA3, ?_⟩
    rw [hr2 _ (by omega)]
    split_ifs at hA4 ⊢ <;> omega
  by_cases h1 : P.lo vj l ≤ i + 3 ∧ i + 3 ≤ P.hi vj l ∧ [v1, vk] <+: l.insertIdx (i + 3) vj ∧
      i + 4 < rk (l.insertIdx (i + 3) vj) v2
  · have h2 : ¬ (P.lo vj l ≤ i + 3 ∧ i + 3 ≤ P.hi vj l ∧ [v1, vk] <+: l.insertIdx (i + 3) vj ∧
        rk (l.insertIdx (i + 3) vj) v2 = i + 3) := fun h2 => by
      have := h1.2.2.2; rw [h2.2.2.2] at this; omega
    rw [ite_eq_left h1, ite_eq_right h2, ite_eq_left (imp1 h1)]
    norm_num
  · by_cases h2 : P.lo vj l ≤ i + 3 ∧ i + 3 ≤ P.hi vj l ∧ [v1, vk] <+: l.insertIdx (i + 3) vj ∧
        rk (l.insertIdx (i + 3) vj) v2 = i + 3
    · rw [ite_eq_right h1, ite_eq_left h2, ite_eq_left (imp2 h2)]
      norm_num
    · rw [ite_eq_right h1, ite_eq_right h2]
      split_ifs <;> norm_num

theorem Uev_ins (i : ℕ) : P.Pr (Q4U v1 v2 vj vk i) * P.e =
    ∑ l ∈ (P.er v2).ext, if Q4E P v1 v2 vj vk i l then (1:ℝ) else 0 := by
  have e : P.Pr (Q4U v1 v2 vj vk i) =
      P.Pr (fun l => rk l v2 = (i + 2) + 1 ∧ ([v1, vk] <+: l ∧ i + 3 < rk l vj)) :=
    P.Pr_congr (fun l _ => by unfold Q4U; constructor <;> rintro ⟨a, b, d⟩ <;> exact ⟨b, a, d⟩)
  rw [e, q4_Pr_rk_ins c.s2]
  apply Finset.sum_congr rfl
  intro l hl
  apply q4_ite_iff
  have hna := P.not_mem_of_er hl
  have hjl : vj ∈ l := P.mem_of_er hl (by simp [c.jS, c.j2])
  rw [q4_lo_of_min c.m2, q4_le_hi_iff hl]
  unfold Q4E
  constructor
  · rintro ⟨-, ⟨hl2, hz⟩, hp, hr⟩
    rw [q4_prefix_insertIdx v2 (by simp) hl2] at hp
    rw [rk_insertIdx_of_mem hna hjl hl2] at hr
    refine ⟨hp, hl2, fun z hzt => ⟨?_, hz z hzt⟩⟩
    rintro rfl
    rw [list_mem_take_iff hjl] at hzt
    rw [ite_eq_left hzt] at hr
    unfold rk at hr
    omega
  · rintro ⟨hp, hl2, hz⟩
    refine ⟨Nat.zero_le _, ⟨hl2, fun z hzt => (hz z hzt).2⟩,
      (q4_prefix_insertIdx v2 (by simp) hl2).2 hp, ?_⟩
    rw [rk_insertIdx_of_mem hna hjl hl2]
    have : ¬ l.idxOf vj < i + 2 := fun h => (hz vj ((list_mem_take_iff hjl _).2 h)).1 rfl
    rw [ite_eq_right this]
    unfold rk
    omega

/-- `U_{i+1} ≤ h U_i`. -/
theorem Uev_succ (I : Inputs) (i : ℕ) :
    P.Pr (Q4U v1 v2 vj vk (i + 1)) ≤ P.pi vk {v1, v2} * P.Pr (Q4U v1 v2 vj vk i) := by
  have he := P.e_pos_real
  rw [← mul_le_mul_iff_of_pos_right he, mul_assoc, c.Uev_ins, c.Uev_ins]
  set Zs := (P.S.erase v2).filter (fun z => z ≠ vj ∧ z ∉ P.above v2) with hZs
  let G : List α → ℝ := fun w =>
    if [v1, vk] <+: w ∧ w.length = i + 2 ∧ ∀ z ∈ w, z ≠ vj ∧ z ∉ P.above v2 then 1 else 0
  have hG : ∀ l ∈ (P.er v2).ext, G (l.take (i + 2)) =
      if Q4E P v1 v2 vj vk i l then 1 else 0 := by
    intro l _
    apply q4_ite_iff
    unfold Q4E
    rw [List.prefix_take_iff, List.length_take]
    simp only [List.length_cons, List.length_nil]
    constructor
    · rintro ⟨⟨h1, -⟩, h2, h3⟩; exact ⟨h1, by omega, h3⟩
    · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h1, by omega⟩, by omega, h3⟩
  -- (a) the next entry lies in `Zs`
  have hA : ∀ l ∈ (P.er v2).ext, (if Q4E P v1 v2 vj vk (i + 1) l then (1:ℝ) else 0) ≤
      ∑ z ∈ Zs, G (l.take (i + 2)) * (if l[i + 2]? = some z then 1 else 0) := by
    intro l hl
    by_cases h : Q4E P v1 v2 vj vk (i + 1) l
    · rw [ite_eq_left h]
      obtain ⟨h1, h2, h3⟩ := h
      have hE : Q4E P v1 v2 vj vk i l :=
        ⟨h1, by omega, fun z hz => h3 z (List.take_subset_take_left l
          (show i + 2 ≤ i + 1 + 2 by omega) hz)⟩
      obtain ⟨z, hz⟩ : ∃ z, l[i + 2]? = some z :=
        ⟨l[i + 2], List.getElem?_eq_getElem (by omega)⟩
      have hz' : (l.take (i + 3))[i + 2]? = some z := by
        rw [List.getElem?_take, ite_eq_left (by omega)]; exact hz
      have hzt : z ∈ l.take (i + 3) := List.mem_of_getElem? hz'
      have hzZ : z ∈ Zs := by
        rw [hZs, Finset.mem_filter]
        exact ⟨P.mem_erase_of_er hl (List.mem_of_getElem? hz), h3 z hzt⟩
      calc (1:ℝ) = G (l.take (i + 2)) * (if l[i + 2]? = some z then 1 else 0) := by
            rw [hG l hl, ite_eq_left hE, ite_eq_left hz]; ring
        _ ≤ _ := Finset.single_le_sum (f := fun x => G (l.take (i + 2)) *
            (if l[i + 2]? = some x then 1 else 0))
            (fun x _ => by rw [hG l hl]; split_ifs <;> norm_num) hzZ
    · rw [ite_eq_right h]
      exact Finset.sum_nonneg (fun x _ => by rw [hG l hl]; split_ifs <;> norm_num)
  -- (c) the total first-place rate of `Zs`
  have hC : ∀ l ∈ (P.er v2).ext, Q4E P v1 v2 vj vk i l →
      ∑ z ∈ Zs, (P.er v2).pi z (l.take (i + 2)).toFinset ≤ P.pi vk {v1, v2} := by
    intro l hl hE
    obtain ⟨h1, h2, h3⟩ := hE
    set K' := (l.take (i + 2)).toFinset with hK'
    have hK'id : P.IsIdeal (insert v2 K') :=
      q4_ideal_insert c.s2 ((P.er v2).s45_take_isIdeal hl _) (by rw [c.b2]; exact Finset.empty_subset _)
    have hv1 : v1 ∈ K' := by
      rw [hK', List.mem_toFinset]; exact (List.prefix_take_iff.2 ⟨h1, by simp⟩).subset (by simp)
    have hdisj : Disjoint Zs (Q4Z P v1 v2 vk) := by
      rw [Finset.disjoint_left]
      intro y hy hyZ
      rw [hZs, Finset.mem_filter] at hy
      by_cases hyj : y = vj
      · exact hy.2.1 hyj
      · have hyX : y ∈ Q4X P v1 v2 vj vk := Finset.mem_erase.2 ⟨hyj, hyZ⟩
        exact hy.2.2 (Finset.mem_filter.2 ⟨(c.mem_X.1 hyX).1, c.X_above2 hyX⟩)
    have hsum := q4_pi_sum_le (P := P) (insert v2 K') (Zs ∪ Q4Z P v1 v2 vk)
    rw [Finset.sum_union hdisj] at hsum
    have hge : ∑ y ∈ Q4Z P v1 v2 vk, P.pi y {v1, v2} ≤
        ∑ y ∈ Q4Z P v1 v2 vk, P.pi y (insert v2 K') := by
      apply Finset.sum_le_sum
      intro y hy
      obtain ⟨hyS, hy1, hy2, hyk, hyb⟩ := c.mem_Z.1 hy
      have hyK : y ∉ insert v2 K' := by
        rw [Finset.mem_insert, not_or]
        refine ⟨hy2, fun hyK => ?_⟩
        rw [hK', List.mem_toFinset] at hyK
        obtain ⟨hzj, hza⟩ := h3 y hyK
        exact hza (Finset.mem_filter.2 ⟨hyS, c.X_above2 (Finset.mem_erase.2 ⟨hzj, hy⟩)⟩)
      refine (I.bc152 P {v1, v2} _ y c.id12 hK'id ?_ hyS hyK hyb).1
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact Finset.mem_insert_of_mem hv1
      · exact Finset.mem_insert_self _ _
    have hZ := c.sum_Z12
    have e : ∑ z ∈ Zs, (P.er v2).pi z K' = ∑ z ∈ Zs, P.pi z (insert v2 K') :=
      Finset.sum_congr rfl (fun z _ => q4_pi_er v2 z K')
    rw [e]
    linarith
  calc ∑ l ∈ (P.er v2).ext, (if Q4E P v1 v2 vj vk (i + 1) l then (1:ℝ) else 0)
      ≤ ∑ l ∈ (P.er v2).ext, ∑ z ∈ Zs, G (l.take (i + 2)) *
          (if l[i + 2]? = some z then 1 else 0) := Finset.sum_le_sum hA
    _ = ∑ z ∈ Zs, ∑ l ∈ (P.er v2).ext, G (l.take (i + 2)) *
          (if l[i + 2]? = some z then 1 else 0) := Finset.sum_comm
    _ = ∑ z ∈ Zs, ∑ l ∈ (P.er v2).ext, G (l.take (i + 2)) *
          (if z ∉ l.take (i + 2) ∧ (P.er v2).below z ⊆ (l.take (i + 2)).toFinset ∧
            z ∈ (P.er v2).S then (P.er v2).pi z (l.take (i + 2)).toFinset else 0) :=
        Finset.sum_congr rfl (fun z _ => (P.er v2).sum_next (i + 2) z G)
    _ ≤ ∑ z ∈ Zs, ∑ l ∈ (P.er v2).ext, G (l.take (i + 2)) *
          (P.er v2).pi z (l.take (i + 2)).toFinset := by
        apply Finset.sum_le_sum; intro z _
        apply Finset.sum_le_sum; intro l hl
        rw [hG l hl]
        split_ifs <;> simp [s45_pi_nonneg]
    _ = ∑ l ∈ (P.er v2).ext, G (l.take (i + 2)) *
          ∑ z ∈ Zs, (P.er v2).pi z (l.take (i + 2)).toFinset := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro l _
        rw [Finset.mul_sum]
    _ ≤ ∑ l ∈ (P.er v2).ext, G (l.take (i + 2)) * P.pi vk {v1, v2} := by
        apply Finset.sum_le_sum; intro l hl
        rw [hG l hl]
        by_cases h : Q4E P v1 v2 vj vk i l
        · rw [ite_eq_left h, one_mul, one_mul]; exact hC l hl h
        · rw [ite_eq_right h, zero_mul, zero_mul]
    _ = _ := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro l hl
        rw [hG l hl]; ring

/-- Decomposition of a `U_1`- or `J_1`-prefix. -/
theorem one_step {l : List α} (hl : l ∈ P.ext) (h1 : [v1, vk] <+: l) {a b : α}
    (hab : (a = v2 ∧ b = vj) ∨ (a = vj ∧ b = v2)) (ha1 : a ≠ v1) (hak : a ≠ vk)
    (hb1 : b ≠ v1) (hbk : b ≠ vk) (hr : rk l a = 4) (hrb : 4 < rk l b) :
    ∃ x ∈ Q4V P v1 v2 vj vk, [v1, vk, x, a] <+: l := by
  have hext := P.mem_ext.1 hl
  have hlen := hext.length
  have h4 := c.card4
  obtain ⟨t, rfl⟩ := h1
  rcases t with _ | ⟨x, _ | ⟨y, t'⟩⟩
  · simp at hlen; omega
  · simp at hlen; omega
  simp only [List.cons_append, List.nil_append] at hl hext hr hrb ⊢
  rw [q4_rk_c2 ha1.symm hak.symm, s45_rk_cons2] at hr
  rw [q4_rk_c2 hb1.symm hbk.symm, s45_rk_cons2] at hrb
  have hxa : x ≠ a := fun h => by rw [ite_eq_left h] at hr; omega
  have hxb : x ≠ b := fun h => by rw [ite_eq_left h] at hrb; omega
  have hya : y = a := by
    by_contra h
    rw [ite_eq_right hxa, ite_eq_right h] at hr
    have := rk_pos t' a
    omega
  subst hya
  have hnd := hext.1
  simp only [List.nodup_cons, List.mem_cons, not_or] at hnd
  refine ⟨x, c.mem_V.2 ⟨(hext.2.1 x).1 (by simp), fun h => hnd.1.2.1 h.symm,
    ?_, ?_, fun h => hnd.2.1.1 h.symm, ?_⟩, by simp⟩
  · rcases hab with ⟨rfl, -⟩ | ⟨-, rfl⟩
    · exact hxa
    · exact hxb
  · rcases hab with ⟨-, rfl⟩ | ⟨rfl, -⟩
    · exact hxb
    · exact hxa
  · have := P.s45_below_subset_take hl (k := 2) (a := x) (by simp)
    simpa using this

theorem Uev1_le : P.Pr (Q4U v1 v2 vj vk 1) ≤
    P.Pr (fun l => [v1, v2, vk] <+: l) * ∑ w ∈ P.above vk, P.pi w {v1, v2, vk} := by
  have hmono : P.Pr (Q4U v1 v2 vj vk 1) ≤
      P.Pr (fun l => ∃ x ∈ Q4V P v1 v2 vj vk, [v1, vk, x, v2] <+: l) := by
    apply P.Pr_mono
    rintro l hl ⟨h1, h2, h3⟩
    exact c.one_step hl h1 (Or.inl ⟨rfl, rfl⟩) c.n12.symm c.k2.symm c.j1 c.njk h2 h3
  rw [← s45_Pr_sum_disj (P := P) (Q4V P v1 v2 vj vk) (fun x l => [v1, vk, x, v2] <+: l) (by
    intro l _ x _ y _ h1 h2
    by_contra hne
    exact q4_pfx_ne (i := 2) (a := x) (b := y) h1 h2 rfl rfl hne)] at hmono
  refine hmono.trans ?_
  have e : ∀ x ∈ Q4V P v1 v2 vj vk, P.Pr (fun l => [v1, vk, x, v2] <+: l) =
      P.Pr (fun l => [v1, v2, vk] <+: l) * P.pi x {v1, v2, vk} := by
    intro x hx
    obtain ⟨hS', h1, h2, -, hk, -⟩ := c.mem_V.1 hx
    rw [P.Pr_prefix_eq (c.seg1kx2 hx) (c.seg1k2x hx) (by ext; simp; tauto), ← c.pr1k2,
      show ({v1, v2, vk} : Finset α) = [v1, vk, v2].toFinset by ext; simp; tauto]
    exact q4_Pr_app c.seg1k2 hS' (by simp [h1, h2, hk])
  rw [Finset.sum_congr rfl e, ← Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ (Pr_nonneg _ _)
  exact Finset.sum_le_sum_of_subset_of_nonneg (fun w hw => c.V_above hw)
    (fun w _ _ => s45_pi_nonneg _ _)

theorem Jev1_le : P.Pr (Q4J v1 v2 vj vk 1) ≤
    P.Pr (fun l => [v1, vj, vk] <+: l) * ∑ w ∈ Q4V P v1 v2 vj vk, P.pi w {v1, vj, vk} := by
  have hmono : P.Pr (Q4J v1 v2 vj vk 1) ≤
      P.Pr (fun l => ∃ x ∈ Q4V P v1 v2 vj vk, [v1, vk, x, vj] <+: l) := by
    apply P.Pr_mono
    rintro l hl ⟨h1, h2, h3⟩
    exact c.one_step hl h1 (Or.inr ⟨rfl, rfl⟩) c.j1 c.njk c.n12.symm c.k2.symm h2 h3
  rw [← s45_Pr_sum_disj (P := P) (Q4V P v1 v2 vj vk) (fun x l => [v1, vk, x, vj] <+: l) (by
    intro l _ x _ y _ h1 h2
    by_contra hne
    exact q4_pfx_ne (i := 2) (a := x) (b := y) h1 h2 rfl rfl hne)] at hmono
  refine hmono.trans (le_of_eq ?_)
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x hx
  obtain ⟨hS', h1, -, hj, hk, -⟩ := c.mem_V.1 hx
  rw [P.Pr_prefix_eq (c.seg1kxj hx) (c.seg1kjx hx) (by ext; simp; tauto), ← c.pr1kj,
    show ({v1, vj, vk} : Finset α) = [v1, vk, vj].toFinset by ext; simp; tauto]
  exact q4_Pr_app c.seg1kj hS' (by simp [h1, hj, hk])

/-! #### `(19d)`: the conditional ranks of `k` -/

theorem pfx2a {l : List α} (hl : l ∈ P.ext) {x y a : α} (ha : a ∈ P.S) (hax : a ≠ x)
    (hay : a ≠ y) : [x, y, a] <+: l ↔ [x, y] <+: l ∧ rk l a = 3 := by
  constructor
  · intro h
    obtain ⟨t, rfl⟩ := h
    refine ⟨⟨a :: t, rfl⟩, ?_⟩
    show rk (x :: y :: a :: t) a = 3
    rw [q4_rk_c2 hax.symm hay.symm]
    simp [rk]
  · rintro ⟨⟨t, rfl⟩, h⟩
    have hal : a ∈ t := by
      have := ((P.mem_ext.1 hl).2.1 a).2 ha
      simp only [List.cons_append, List.nil_append, List.mem_cons] at this
      rcases this with h' | h' | h'
      · exact absurd h' hax
      · exact absurd h' hay
      · exact h'
    change rk (x :: y :: t) a = 3 at h
    rw [q4_rk_c2 hax.symm hay.symm] at h
    have h1 := (q4_rk_one_iff hal).1 (by omega)
    simpa using h1

theorem Aev_ins {x y : α} (hv1 : x = v1 ∨ y = v1) (m : ℕ) :
    P.Pr (fun l => [x, y] <+: l ∧ rk l vk = m + 3) * P.e =
      ∑ l ∈ (P.er vk).ext, if Q4A P vk x y m l then (1:ℝ) else 0 := by
  have e : P.Pr (fun l => [x, y] <+: l ∧ rk l vk = m + 3) =
      P.Pr (fun l => rk l vk = (m + 2) + 1 ∧ [x, y] <+: l) :=
    P.Pr_congr (fun l _ => and_comm)
  rw [e, q4_Pr_rk_ins c.kS]
  apply Finset.sum_congr rfl
  intro l hl
  apply q4_ite_iff
  rw [q4_lo_of_below c.bk, q4_le_hi_iff hl]
  unfold Q4A
  constructor
  · rintro ⟨-, ⟨hl2, hz⟩, hp⟩
    exact ⟨(q4_prefix_insertIdx vk (by simp) hl2).1 hp, hl2, hz⟩
  · rintro ⟨hp, hl2, hz⟩
    refine ⟨?_, ⟨hl2, hz⟩, (q4_prefix_insertIdx vk (by simp) hl2).2 hp⟩
    obtain ⟨t, rfl⟩ := hp
    rcases hv1 with rfl | rfl
    · simp [rk]
    · simp only [List.cons_append, List.nil_append]
      rw [s45_rk_cons2]
      split_ifs with h1 h2
      · omega
      · omega
      · exact absurd rfl h2

theorem atom (I : Inputs) {x y : α} (W : Finset α) (hW : W ⊆ P.above vk)
    (hp : P.IsSeg [x, y, vk]) (hv1 : x = v1 ∨ y = v1) (hxS : x ∈ P.S) (hyS : y ∈ P.S)
    (hxk : x ≠ vk) (hyk : y ≠ vk) (m : ℕ) :
    P.Pr (fun l => [x, y] <+: l ∧ rk l vk = m + 3) ≤
      P.Pr (fun l => [x, y, vk] <+: l) * (1 - ∑ w ∈ W, P.pi w {x, y, vk}) ^ m := by
  have he := P.e_pos_real
  set σ := ∑ w ∈ W, P.pi w {x, y, vk} with hσ
  have hσ1 : σ ≤ 1 := q4_pi_sum_le _ _
  have hJ : P.IsIdeal {x, y, vk} := by have := hp.1; rwa [q4_tf3] at this
  -- one step of the decay
  have hstep : ∀ m, ∑ l ∈ (P.er vk).ext, (if Q4A P vk x y (m + 1) l then (1:ℝ) else 0) ≤
      (1 - σ) * ∑ l ∈ (P.er vk).ext, (if Q4A P vk x y m l then (1:ℝ) else 0) := by
    intro m
    let G : List α → ℝ := fun w =>
      if [x, y] <+: w ∧ w.length = m + 2 ∧ ∀ z ∈ w, z ∉ P.above vk then 1 else 0
    have hG : ∀ l ∈ (P.er vk).ext, G (l.take (m + 2)) =
        if Q4A P vk x y m l then 1 else 0 := by
      intro l _
      apply q4_ite_iff
      unfold Q4A
      rw [List.prefix_take_iff, List.length_take]
      simp only [List.length_cons, List.length_nil]
      constructor
      · rintro ⟨⟨h1, -⟩, h2, h3⟩; exact ⟨h1, by omega, h3⟩
      · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h1, by omega⟩, by omega, h3⟩
    have hpt : ∀ l ∈ (P.er vk).ext, (if Q4A P vk x y (m + 1) l then (1:ℝ) else 0) +
        ∑ w ∈ W, G (l.take (m + 2)) * (if l[m + 2]? = some w then 1 else 0) ≤
        (if Q4A P vk x y m l then (1:ℝ) else 0) := by
      intro l hl
      rw [Finset.sum_congr rfl (fun w _ => by rw [hG l hl])]
      by_cases hA : Q4A P vk x y m l
      · rw [ite_eq_left hA]
        simp only [one_mul]
        by_cases hA' : Q4A P vk x y (m + 1) l
        · rw [ite_eq_left hA', Finset.sum_eq_zero (fun w hw => by
            apply ite_eq_right
            intro h
            have h' : (l.take (m + 3))[m + 2]? = some w := by
              rw [List.getElem?_take, ite_eq_left (by omega)]; exact h
            have hwt : w ∈ l.take (m + 3) := List.mem_of_getElem? h'
            exact hA'.2.2 w hwt (hW hw))]
          norm_num
        · rw [ite_eq_right hA', zero_add]
          exact sum_ite_le_one W _ (fun a _ b _ ha hb => by rw [ha] at hb; exact Option.some.inj hb)
      · have hA' : ¬ Q4A P vk x y (m + 1) l := fun h => hA
          ⟨h.1, by have := h.2.1; omega, fun z hz => h.2.2 z
            (List.take_subset_take_left l (show m + 2 ≤ m + 1 + 2 by omega) hz)⟩
        rw [ite_eq_right hA', ite_eq_right hA]
        simp
    have hlow : ∀ w ∈ W, σ * 0 + P.pi w {x, y, vk} *
        ∑ l ∈ (P.er vk).ext, (if Q4A P vk x y m l then (1:ℝ) else 0) ≤
        ∑ l ∈ (P.er vk).ext, G (l.take (m + 2)) * (if l[m + 2]? = some w then 1 else 0) := by
      intro w hw
      rw [mul_zero, zero_add, (P.er vk).sum_next (m + 2) w G, Finset.mul_sum]
      apply Finset.sum_le_sum
      intro l hl
      rw [hG l hl]
      by_cases hA : Q4A P vk x y m l
      · rw [ite_eq_left hA, mul_one, one_mul]
        have hwa := hW hw
        have hwS : w ∈ P.S := (Finset.mem_filter.1 hwa).1
        have hwk : w ≠ vk := fun h => by rw [h] at hwa; exact P.irrefl _ (Finset.mem_filter.1 hwa).2
        have hwt : w ∉ l.take (m + 2) := fun h => hA.2.2 w h hwa
        by_cases hb : P.below w ⊆ {x, y, vk}
        · obtain ⟨h1, h2, -⟩ := hA
          have hxt : x ∈ l.take (m + 2) := (List.prefix_take_iff.2 ⟨h1, by simp⟩).subset (by simp)
          have hyt : y ∈ l.take (m + 2) := (List.prefix_take_iff.2 ⟨h1, by simp⟩).subset (by simp)
          have hcond : w ∉ l.take (m + 2) ∧ (P.er vk).below w ⊆ (l.take (m + 2)).toFinset ∧
              w ∈ (P.er vk).S := by
            refine ⟨hwt, ?_, Finset.mem_erase.2 ⟨hwk, hwS⟩⟩
            intro z hz
            have hz0 : z ∈ P.S.erase vk ∧ P.lt z w := Finset.mem_filter.1 hz
            have hz := hz0
            rw [Finset.mem_erase] at hz
            have hz' := hb (Finset.mem_filter.2 ⟨hz.1.2, hz.2⟩)
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz'
            rw [List.mem_toFinset]
            rcases hz' with rfl | rfl | rfl
            · exact hxt
            · exact hyt
            · exact absurd rfl hz.1.1
          rw [ite_eq_left hcond, q4_pi_er]
          have hK : P.IsIdeal (insert vk (l.take (m + 2)).toFinset) :=
            q4_ideal_insert c.kS ((P.er vk).s45_take_isIdeal hl _) (by
              rw [c.bk]; intro z hz; rw [Finset.mem_singleton] at hz; subst hz
              rw [List.mem_toFinset]; rcases hv1 with rfl | rfl
              · exact hxt
              · exact hyt)
          refine (I.bc152 P {x, y, vk} _ w hJ hK ?_ hwS ?_ hb).1
          · intro z hz
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl | rfl
            · exact Finset.mem_insert_of_mem (List.mem_toFinset.2 hxt)
            · exact Finset.mem_insert_of_mem (List.mem_toFinset.2 hyt)
            · exact Finset.mem_insert_self _ _
          · rw [Finset.mem_insert, List.mem_toFinset, not_or]
            exact ⟨hwk, hwt⟩
        · rw [q4_pi_eq_zero hb]
          split_ifs <;> simp [s45_pi_nonneg]
      · rw [ite_eq_right hA, mul_zero, zero_mul]
    have hsumpt := Finset.sum_le_sum hpt
    rw [Finset.sum_add_distrib, Finset.sum_comm] at hsumpt
    have hlow' := Finset.sum_le_sum hlow
    simp only [mul_zero, zero_add, ← Finset.sum_mul] at hlow'
    rw [← hσ] at hlow'
    linarith
  -- iterate
  have hiter : ∀ m, ∑ l ∈ (P.er vk).ext, (if Q4A P vk x y m l then (1:ℝ) else 0) ≤
      (1 - σ) ^ m * ∑ l ∈ (P.er vk).ext, (if Q4A P vk x y 0 l then (1:ℝ) else 0) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      calc _ ≤ (1 - σ) * ∑ l ∈ (P.er vk).ext, (if Q4A P vk x y m l then (1:ℝ) else 0) :=
            hstep m
        _ ≤ (1 - σ) * ((1 - σ) ^ m *
              ∑ l ∈ (P.er vk).ext, (if Q4A P vk x y 0 l then (1:ℝ) else 0)) :=
            mul_le_mul_of_nonneg_left ih (by linarith)
        _ = _ := by ring
  have h0 : P.Pr (fun l => [x, y] <+: l ∧ rk l vk = 0 + 3) =
      P.Pr (fun l => [x, y, vk] <+: l) := by
    apply Pr_congr
    intro l hl
    rw [c.pfx2a hl c.kS hxk.symm hyk.symm]
  have hm := hiter m
  rw [← c.Aev_ins hv1, ← c.Aev_ins hv1, h0] at hm
  rw [← mul_le_mul_iff_of_pos_right he]
  calc _ ≤ (1 - σ) ^ m * (P.Pr (fun l => [x, y, vk] <+: l) * P.e) := hm
    _ = _ := by ring

/-- `E[(f(k) - 2) 1_{xy}] ≥ 7 Pr(xy) - Pr(xyk) G(σ)`. -/
theorem mean_part (I : Inputs) {x y : α} (W : Finset α) (hW : W ⊆ P.above vk)
    (hp : P.IsSeg [x, y, vk]) (hv1 : x = v1 ∨ y = v1) (hxS : x ∈ P.S) (hyS : y ∈ P.S)
    (hxk : x ≠ vk) (hyk : y ≠ vk) :
    7 * P.Pr (fun l => [x, y] <+: l) -
        P.Pr (fun l => [x, y, vk] <+: l) * G41 (∑ w ∈ W, P.pi w {x, y, vk}) ≤
      P.Ex (q4_fpart x y vk) := by
  unfold q4_fpart
  rw [P.Ex_sub, P.Ex_const_mul, P.s45_Ex_ind, P.Ex_sum]
  simp only [P.Ex_const_mul, P.s45_Ex_ind]
  rw [q4_G41_eq, Finset.mul_sum]
  have : ∑ m ∈ Finset.range 6, ((6:ℝ) - m) * P.Pr (fun l => [x, y] <+: l ∧ rk l vk = m + 3) ≤
      ∑ m ∈ Finset.range 6, P.Pr (fun l => [x, y, vk] <+: l) *
        (((6:ℝ) - m) * (1 - ∑ w ∈ W, P.pi w {x, y, vk}) ^ m) := by
    apply Finset.sum_le_sum
    intro m hm
    have h6 : (0:ℝ) ≤ 6 - m := by
      have := Finset.mem_range.1 hm
      have : (m : ℝ) ≤ 5 := by exact_mod_cast (by omega : m ≤ 5)
      linarith
    have := c.atom I W hW hp hv1 hxS hyS hxk hyk m
    nlinarith
  linarith

theorem mean_total : 2 + P.Ex (q4_fpart v1 v2 vk) + P.Ex (q4_fpart v2 v1 vk) + P.Ex (q4_fpart v1 vj vk) ≤
    P.h vk := by
  rw [← P.Ex_const 2, ← P.Ex_add, ← P.Ex_add, ← P.Ex_add]
  apply P.Ex_mono
  intro l hl
  show 2 + q4_fpart v1 v2 vk l + q4_fpart v2 v1 vk l + q4_fpart v1 vj vk l ≤ (rk l vk : ℝ)
  have h2 : 2 ≤ rk l vk := by
    have := P.rk_lt_rk hl c.s1 c.kS c.lt1k
    have := rk_pos l v1
    omega
  have h3 : ∀ x y : α, x ≠ vk → y ≠ vk → [x, y] <+: l → 3 ≤ rk l vk := by
    intro x y hx hy h
    obtain ⟨t, rfl⟩ := h
    show 3 ≤ rk (x :: y :: t) vk
    rw [q4_rk_c2 hx hy]
    have := rk_pos t vk
    omega
  by_cases h12 : [v1, v2] <+: l
  · have h21 : ¬ [v2, v1] <+: l := fun h =>
      q4_pfx_ne (i := 0) (a := v1) (b := v2) h12 h rfl rfl c.n12
    have h1j : ¬ [v1, vj] <+: l := fun h =>
      q4_pfx_ne (i := 1) (a := v2) (b := vj) h12 h rfl rfl c.j2.symm
    rw [q4_fpart_of h12, q4_fpart_not h21, q4_fpart_not h1j]
    have := q4_trunc (rk l vk) (h3 v1 v2 c.k1.symm c.k2.symm h12)
    linarith
  · by_cases h21 : [v2, v1] <+: l
    · have h1j : ¬ [v1, vj] <+: l := fun h =>
        q4_pfx_ne (i := 0) (a := v2) (b := v1) h21 h rfl rfl c.n12.symm
      rw [q4_fpart_not h12, q4_fpart_of h21, q4_fpart_not h1j]
      have := q4_trunc (rk l vk) (h3 v2 v1 c.k2.symm c.k1.symm h21)
      linarith
    · rw [q4_fpart_not h12, q4_fpart_not h21]
      by_cases h1j : [v1, vj] <+: l
      · rw [q4_fpart_of h1j]
        have := q4_trunc (rk l vk) (h3 v1 vj c.k1.symm c.njk h1j)
        linarith
      · rw [q4_fpart_not h1j]
        have : (2:ℝ) ≤ rk l vk := by exact_mod_cast h2
        linarith

/-! #### §4.1.2: the conditional rank after `1j`, split by the entry after `1j` -/

/-- Lists starting with `u` whose first `m + |u|` entries avoid the successors of `k`. -/
def Q4AL (P : FP α) (vk : α) (u : List α) (m : ℕ) (l : List α) : Prop :=
  u <+: l ∧ m + u.length ≤ l.length ∧ ∀ z ∈ l.take (m + u.length), z ∉ P.above vk

theorem q4_pfx_snoc_iff {l u : List α} {a : α} (hl : l ∈ P.ext) (ha : a ∈ P.S) (hau : a ∉ u) :
    u ++ [a] <+: l ↔ u <+: l ∧ rk l a = u.length + 1 := by
  constructor
  · rintro ⟨t, rfl⟩
    refine ⟨⟨[a] ++ t, by simp⟩, ?_⟩
    unfold rk
    rw [List.append_assoc, List.idxOf_append_of_notMem hau]
    simp
  · rintro ⟨⟨t, rfl⟩, h⟩
    have hat : a ∈ t := by
      have := ((P.mem_ext.1 hl).2.1 a).2 ha
      rw [List.mem_append] at this
      exact this.resolve_left hau
    unfold rk at h
    rw [List.idxOf_append_of_notMem hau] at h
    have h0 : t.idxOf a = 0 := by omega
    rcases t with _ | ⟨b, t⟩
    · simp at hat
    · have hb : b = a := by
        by_contra hb
        rw [List.idxOf_cons_ne _ hb] at h0
        omega
      subst hb
      exact ⟨t, by simp⟩

theorem AevL_ins {u : List α} (hv1 : v1 ∈ u) (m : ℕ) :
    P.Pr (fun l => u <+: l ∧ rk l vk = m + u.length + 1) * P.e =
      ∑ l ∈ (P.er vk).ext, if Q4AL P vk u m l then (1:ℝ) else 0 := by
  have e : P.Pr (fun l => u <+: l ∧ rk l vk = m + u.length + 1) =
      P.Pr (fun l => rk l vk = (m + u.length) + 1 ∧ u <+: l) :=
    P.Pr_congr (fun l _ => and_comm)
  rw [e, q4_Pr_rk_ins c.kS]
  apply Finset.sum_congr rfl
  intro l hl
  apply q4_ite_iff
  rw [q4_lo_of_below c.bk, q4_le_hi_iff hl]
  unfold Q4AL
  constructor
  · rintro ⟨-, ⟨hl2, hz⟩, hp⟩
    exact ⟨(q4_prefix_insertIdx vk (by omega) hl2).1 hp, hl2, hz⟩
  · rintro ⟨hp, hl2, hz⟩
    refine ⟨?_, ⟨hl2, hz⟩, (q4_prefix_insertIdx vk (by omega) hl2).2 hp⟩
    have : rk l v1 ≤ u.length := by
      obtain ⟨t, rfl⟩ := hp
      unfold rk
      rw [List.idxOf_append_of_mem hv1]
      have := List.idxOf_lt_length_of_mem hv1
      omega
    omega

/-- The decay of the rank of `k` after a legal prefix `u` containing `1`. -/
theorem atomL (I : Inputs) {u : List α} (W : Finset α) (hW : W ⊆ P.above vk)
    (hp : P.IsSeg (u ++ [vk])) (hv1 : v1 ∈ u) (hku : vk ∉ u) (m : ℕ) :
    P.Pr (fun l => u <+: l ∧ rk l vk = m + u.length + 1) ≤
      P.Pr (fun l => u ++ [vk] <+: l) * (1 - ∑ w ∈ W, P.pi w (u ++ [vk]).toFinset) ^ m := by
  have he := P.e_pos_real
  set J0 := (u ++ [vk]).toFinset with hJ0
  set σ := ∑ w ∈ W, P.pi w J0 with hσ
  have hσ1 : σ ≤ 1 := q4_pi_sum_le _ _
  have hJ : P.IsIdeal J0 := hp.1
  have hstep : ∀ m, ∑ l ∈ (P.er vk).ext, (if Q4AL P vk u (m + 1) l then (1:ℝ) else 0) ≤
      (1 - σ) * ∑ l ∈ (P.er vk).ext, (if Q4AL P vk u m l then (1:ℝ) else 0) := by
    intro m
    let G : List α → ℝ := fun w =>
      if u <+: w ∧ w.length = m + u.length ∧ ∀ z ∈ w, z ∉ P.above vk then 1 else 0
    have hG : ∀ l ∈ (P.er vk).ext, G (l.take (m + u.length)) =
        if Q4AL P vk u m l then 1 else 0 := by
      intro l _
      apply q4_ite_iff
      unfold Q4AL
      rw [List.prefix_take_iff, List.length_take]
      constructor
      · rintro ⟨⟨h1, -⟩, h2, h3⟩; exact ⟨h1, by omega, h3⟩
      · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h1, by omega⟩, by omega, h3⟩
    have hpt : ∀ l ∈ (P.er vk).ext, (if Q4AL P vk u (m + 1) l then (1:ℝ) else 0) +
        ∑ w ∈ W, G (l.take (m + u.length)) * (if l[m + u.length]? = some w then 1 else 0) ≤
        (if Q4AL P vk u m l then (1:ℝ) else 0) := by
      intro l hl
      rw [Finset.sum_congr rfl (fun w _ => by rw [hG l hl])]
      by_cases hA : Q4AL P vk u m l
      · rw [ite_eq_left hA]
        simp only [one_mul]
        by_cases hA' : Q4AL P vk u (m + 1) l
        · rw [ite_eq_left hA', Finset.sum_eq_zero (fun w hw => by
            apply ite_eq_right
            intro h
            have h' : (l.take (m + 1 + u.length))[m + u.length]? = some w := by
              rw [List.getElem?_take, ite_eq_left (by omega)]; exact h
            have hwt : w ∈ l.take (m + 1 + u.length) := List.mem_of_getElem? h'
            exact hA'.2.2 w hwt (hW hw))]
          norm_num
        · rw [ite_eq_right hA', zero_add]
          exact sum_ite_le_one W _ (fun a _ b _ ha hb => by rw [ha] at hb; exact Option.some.inj hb)
      · have hA' : ¬ Q4AL P vk u (m + 1) l := fun h => hA
          ⟨h.1, by have := h.2.1; omega, fun z hz => h.2.2 z
            (List.take_subset_take_left l (show m + u.length ≤ m + 1 + u.length by omega) hz)⟩
        rw [ite_eq_right hA', ite_eq_right hA]
        simp
    have hlow : ∀ w ∈ W, P.pi w J0 *
        ∑ l ∈ (P.er vk).ext, (if Q4AL P vk u m l then (1:ℝ) else 0) ≤
        ∑ l ∈ (P.er vk).ext, G (l.take (m + u.length)) *
          (if l[m + u.length]? = some w then 1 else 0) := by
      intro w hw
      rw [(P.er vk).sum_next (m + u.length) w G, Finset.mul_sum]
      apply Finset.sum_le_sum
      intro l hl
      rw [hG l hl]
      by_cases hA : Q4AL P vk u m l
      · rw [ite_eq_left hA, mul_one, one_mul]
        have hwa := hW hw
        have hwS : w ∈ P.S := (Finset.mem_filter.1 hwa).1
        have hwk : w ≠ vk := fun h => by
          rw [h] at hwa; exact P.irrefl _ (Finset.mem_filter.1 hwa).2
        have hwt : w ∉ l.take (m + u.length) := fun h => hA.2.2 w h hwa
        have hut : ∀ z ∈ u, z ∈ l.take (m + u.length) := fun z hz =>
          (List.prefix_take_iff.2 ⟨hA.1, by omega⟩).subset hz
        by_cases hb : P.below w ⊆ J0
        · have hcond : w ∉ l.take (m + u.length) ∧
              (P.er vk).below w ⊆ (l.take (m + u.length)).toFinset ∧ w ∈ (P.er vk).S := by
            refine ⟨hwt, ?_, Finset.mem_erase.2 ⟨hwk, hwS⟩⟩
            intro z hz
            have hz0 : z ∈ P.S.erase vk ∧ P.lt z w := Finset.mem_filter.1 hz
            rw [Finset.mem_erase] at hz0
            have hz' := hb (Finset.mem_filter.2 ⟨hz0.1.2, hz0.2⟩)
            rw [hJ0, List.mem_toFinset, List.mem_append, List.mem_singleton] at hz'
            rw [List.mem_toFinset]
            rcases hz' with h | h
            · exact hut z h
            · exact absurd h hz0.1.1
          rw [ite_eq_left hcond, q4_pi_er]
          have hK : P.IsIdeal (insert vk (l.take (m + u.length)).toFinset) :=
            q4_ideal_insert c.kS ((P.er vk).s45_take_isIdeal hl _) (by
              rw [c.bk]; intro z hz; rw [Finset.mem_singleton] at hz; subst hz
              rw [List.mem_toFinset]; exact hut _ hv1)
          refine (I.bc152 P J0 _ w hJ hK ?_ hwS ?_ hb).1
          · intro z hz
            rw [hJ0, List.mem_toFinset, List.mem_append, List.mem_singleton] at hz
            rcases hz with h | h
            · exact Finset.mem_insert_of_mem (List.mem_toFinset.2 (hut z h))
            · rw [h]; exact Finset.mem_insert_self _ _
          · rw [Finset.mem_insert, List.mem_toFinset, not_or]
            exact ⟨hwk, hwt⟩
        · rw [q4_pi_eq_zero hb]
          split_ifs <;> simp [s45_pi_nonneg]
      · rw [ite_eq_right hA, mul_zero, zero_mul]
    have hsumpt := Finset.sum_le_sum hpt
    rw [Finset.sum_add_distrib, Finset.sum_comm] at hsumpt
    have hlow' := Finset.sum_le_sum hlow
    rw [← Finset.sum_mul, ← hσ] at hlow'
    linarith
  have hiter : ∀ m, ∑ l ∈ (P.er vk).ext, (if Q4AL P vk u m l then (1:ℝ) else 0) ≤
      (1 - σ) ^ m * ∑ l ∈ (P.er vk).ext, (if Q4AL P vk u 0 l then (1:ℝ) else 0) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      calc _ ≤ (1 - σ) * ∑ l ∈ (P.er vk).ext, (if Q4AL P vk u m l then (1:ℝ) else 0) :=
            hstep m
        _ ≤ (1 - σ) * ((1 - σ) ^ m *
              ∑ l ∈ (P.er vk).ext, (if Q4AL P vk u 0 l then (1:ℝ) else 0)) :=
            mul_le_mul_of_nonneg_left ih (by linarith)
        _ = _ := by ring
  have h0 : P.Pr (fun l => u <+: l ∧ rk l vk = 0 + u.length + 1) =
      P.Pr (fun l => u ++ [vk] <+: l) := by
    apply Pr_congr
    intro l hl
    rw [c.q4_pfx_snoc_iff hl c.kS hku, zero_add]
  have hm := hiter m
  rw [← c.AevL_ins hv1, ← c.AevL_ins hv1, h0] at hm
  rw [← mul_le_mul_iff_of_pos_right he]
  calc _ ≤ (1 - σ) ^ m * (P.Pr (fun l => u ++ [vk] <+: l) * P.e) := hm
    _ = _ := by ring

/-- The extensions of `1jk` by `2`, by an element of `𝒱`, and by an element other than `2`
available after `1j` are pairwise disjoint. -/
theorem sum_1jk :
    P.Pr (fun l => [v1, vj, vk, v2] <+: l) +
      ∑ w ∈ Q4V P v1 v2 vj vk, P.Pr (fun l => [v1, vj, vk, w] <+: l) +
      ∑ y ∈ (P.S \ {v1, vj, vk}).erase v2,
        (if P.below y ⊆ {v1, vj} then P.Pr (fun l => [v1, vj, vk, y] <+: l) else 0) ≤
      P.Pr (fun l => [v1, vj, vk] <+: l) := by
  set T := P.S \ {v1, vj, vk} with hT
  have h2T : v2 ∈ T := by simp [hT, c.s2, c.n12.symm, c.j2.symm, c.k2.symm]
  have hVT : Q4V P v1 v2 vj vk ⊆ T.erase v2 := by
    intro w hw
    obtain ⟨hwS, hw1, hw2, hwj, hwk, -⟩ := c.mem_V.1 hw
    simp [hT, hwS, hw1, hw2, hwj, hwk]
  have hdisj : ∑ z ∈ T, P.Pr (fun l => [v1, vj, vk, z] <+: l) ≤
      P.Pr (fun l => [v1, vj, vk] <+: l) := by
    rw [s45_Pr_sum_disj T (fun z l => [v1, vj, vk, z] <+: l)]
    · apply P.Pr_mono
      rintro l _ ⟨z, -, hz⟩
      exact (List.prefix_append [v1, vj, vk] [z]).trans hz
    · intro l _ z _ z' _ h h'
      by_contra hne
      exact q4_pfx_ne (i := 3) h h' rfl rfl hne
  rw [← Finset.add_sum_erase _ _ h2T] at hdisj
  have hsplit : ∑ w ∈ Q4V P v1 v2 vj vk, P.Pr (fun l => [v1, vj, vk, w] <+: l) =
      ∑ z ∈ T.erase v2,
        (if z ∈ Q4V P v1 v2 vj vk then P.Pr (fun l => [v1, vj, vk, z] <+: l) else 0) := by
    rw [Finset.sum_ite_mem, Finset.inter_eq_right.2 hVT]
  have hpt : ∀ z ∈ T.erase v2,
      (if z ∈ Q4V P v1 v2 vj vk then P.Pr (fun l => [v1, vj, vk, z] <+: l) else 0) +
      (if P.below z ⊆ {v1, vj} then P.Pr (fun l => [v1, vj, vk, z] <+: l) else 0) ≤
      P.Pr (fun l => [v1, vj, vk, z] <+: l) := by
    intro z _
    have hp := P.Pr_nonneg (fun l => [v1, vj, vk, z] <+: l)
    by_cases hV : z ∈ Q4V P v1 v2 vj vk
    · have hb : ¬ P.below z ⊆ {v1, vj} := by
        intro hb
        have hk := hb (Finset.mem_filter.2 ⟨c.kS, (Finset.mem_filter.1 (c.V_above hV)).2⟩)
        simp only [Finset.mem_insert, Finset.mem_singleton] at hk
        rcases hk with h | h
        · exact c.k1 h
        · exact c.njk h.symm
      rw [ite_eq_left hV, ite_eq_right hb]; linarith
    · rw [ite_eq_right hV]; split_ifs <;> linarith
  have := Finset.sum_le_sum hpt
  rw [Finset.sum_add_distrib, ← hsplit] at this
  linarith

theorem above_ne {w : α} (hw : w ∈ P.above vk) : w ≠ v1 ∧ w ≠ v2 ∧ w ≠ vj ∧ w ≠ vk := by
  have hwa := Finset.mem_filter.1 hw
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro rfl; exact c.nlt1 c.kS hwa.2
  · rintro rfl; exact c.nlt2 c.kS hwa.2
  · rintro rfl; exact c.k1 ((c.lt_j c.kS).1 hwa.2)
  · rintro rfl; exact P.irrefl _ hwa.2

/-- §4.1.2: `Pr(1j, f(k) = m + 4) ≤ Pr(1jk2)(1 - u)^m + Y(1 - v)^m`, `Y` the mass of `1jky` over
`y ≠ 2` available after `1j`. -/
theorem atom_1j (I : Inputs) (m : ℕ) :
    P.Pr (fun l => [v1, vj] <+: l ∧ rk l vk = m + 4) ≤
      P.Pr (fun l => [v1, vj, vk, v2] <+: l) *
          (1 - ∑ w ∈ P.above vk, P.pi w {v1, v2, vk}) ^ m +
        (∑ y ∈ (P.S \ {v1, vj, vk}).erase v2,
          (if P.below y ⊆ {v1, vj} then P.Pr (fun l => [v1, vj, vk, y] <+: l) else 0)) *
          (1 - ∑ w ∈ Q4V P v1 v2 vj vk, P.pi w {v1, vj, vk}) ^ m := by
  set T := P.S \ {v1, vj, vk} with hT
  set u := ∑ w ∈ P.above vk, P.pi w {v1, v2, vk} with hu
  set v := ∑ w ∈ Q4V P v1 v2 vj vk, P.pi w {v1, vj, vk} with hv
  have h2T : v2 ∈ T := by simp [hT, c.s2, c.n12.symm, c.j2.symm, c.k2.symm]
  -- decomposition by the third entry
  have hdec : P.Pr (fun l => [v1, vj] <+: l ∧ rk l vk = m + 4) =
      ∑ y ∈ T, P.Pr (fun l => [v1, vj, y] <+: l ∧ rk l vk = m + 4) := by
    rw [s45_Pr_sum_disj T (fun y l => [v1, vj, y] <+: l ∧ rk l vk = m + 4)]
    · apply Pr_congr
      intro l hl
      constructor
      · rintro ⟨⟨t, rfl⟩, hr⟩
        have hnd := (P.mem_ext.1 hl).1
        rcases t with _ | ⟨y, t⟩
        · have h1 := P.rk_le hl c.kS
          have h2 := (P.mem_ext.1 hl).length
          simp only [List.append_nil, List.length_cons, List.length_nil] at h2
          omega
        · have hyS : y ∈ P.S := ((P.mem_ext.1 hl).2.1 y).1 (by simp)
          simp only [List.cons_append, List.nil_append, List.nodup_cons, List.mem_cons,
            not_or] at hnd
          have hyk : y ≠ vk := by
            intro hyk
            have h3 : rk (v1 :: vj :: y :: t) vk = 3 := by
              rw [← hyk, q4_rk_c2 hnd.1.2.1 hnd.2.1.1]; simp [rk]
            simp only [List.cons_append, List.nil_append] at hr
            omega
          refine ⟨y, ?_, ⟨t, rfl⟩, hr⟩
          simp only [hT, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨hyS, fun h => hnd.1.2.1 h.symm, fun h => hnd.2.1.1 h.symm, hyk⟩
      · rintro ⟨y, -, ⟨t, rfl⟩, hr⟩
        exact ⟨⟨y :: t, rfl⟩, hr⟩
    · intro l _ y _ y' _ h h'
      by_contra hne
      exact q4_pfx_ne (i := 2) h.1 h'.1 rfl rfl hne
  -- the branch `y = 2`
  have hb2 : P.Pr (fun l => [v1, vj, v2] <+: l ∧ rk l vk = m + 4) ≤
      P.Pr (fun l => [v1, vj, vk, v2] <+: l) * (1 - u) ^ m := by
    have hseg : P.IsSeg ([v1, vj, v2] ++ [vk]) := by simpa using c.seg1j2k
    have hseg' : P.IsSeg [v1, vj, vk, v2] := by
      have := q4_seg_snoc c.seg1jk c.s2 (by simp [c.n12.symm, c.j2.symm, c.k2.symm])
        (B := ∅) (by rw [c.b2]) (by simp)
      simpa using this
    have h : P.Pr (fun l => [v1, vj, v2] <+: l ∧ rk l vk = m + 4) ≤
        P.Pr (fun l => [v1, vj, v2] ++ [vk] <+: l) *
          (1 - ∑ w ∈ P.above vk, P.pi w ([v1, vj, v2] ++ [vk]).toFinset) ^ m :=
      c.atomL I (P.above vk) (subset_refl _) hseg (by simp)
        (by simp [c.k1, Ne.symm c.njk, c.k2]) m
    have e2 : P.Pr (fun l => [v1, vj, v2] ++ [vk] <+: l) =
        P.Pr (fun l => [v1, vj, vk, v2] <+: l) := by
      have := P.Pr_prefix_eq hseg hseg' (by ext z; simp; tauto)
      simpa using this
    refine h.trans ?_
    rw [e2]
    apply mul_le_mul_of_nonneg_left _ (Pr_nonneg _ _)
    apply pow_le_pow_left₀
    · have := q4_pi_sum_le (P := P) ([v1, vj, v2] ++ [vk]).toFinset (P.above vk); linarith
    · have : u ≤ ∑ w ∈ P.above vk, P.pi w ([v1, vj, v2] ++ [vk]).toFinset := by
        apply Finset.sum_le_sum
        intro w hw
        obtain ⟨hw1, hw2, hwj, hwk⟩ := c.above_ne hw
        by_cases hb : P.below w ⊆ {v1, v2, vk}
        · refine (I.bc152 P {v1, v2, vk} _ w c.id12k hseg.1 ?_ (Finset.mem_filter.1 hw).1 ?_
            hb).1
          · intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            simp only [List.mem_toFinset, List.mem_append, List.mem_cons, List.not_mem_nil]
            tauto
          · simp [hw1, hw2, hwj, hwk]
        · rw [q4_pi_eq_zero hb]; exact s45_pi_nonneg _ _
      linarith
  -- the other branches
  have hby : ∀ y ∈ T.erase v2, P.Pr (fun l => [v1, vj, y] <+: l ∧ rk l vk = m + 4) ≤
      (if P.below y ⊆ {v1, vj} then P.Pr (fun l => [v1, vj, vk, y] <+: l) else 0) *
        (1 - v) ^ m := by
    intro y hy
    have hyT := (Finset.mem_erase.1 hy).2
    simp only [hT, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hyT
    obtain ⟨hyS, hy1, hyj, hyk⟩ := hyT
    by_cases hb : P.below y ⊆ {v1, vj}
    · rw [ite_eq_left hb]
      have hseg3 : P.IsSeg [v1, vj, y] := by
        have := q4_seg_snoc c.seg1j hyS (by simp [hy1, hyj]) (B := {v1, vj}) hb
          (by simp)
        simpa using this
      have hseg : P.IsSeg ([v1, vj, y] ++ [vk]) :=
        q4_seg_snoc hseg3 c.kS (by simp [c.k1, Ne.symm c.njk, Ne.symm hyk]) (B := {v1})
          (by rw [c.bk]) (by simp)
      have hseg' : P.IsSeg [v1, vj, vk, y] := by
        have := q4_seg_snoc c.seg1jk hyS (by simp [hy1, hyj, hyk])
          (B := {v1, vj}) hb (by simp)
        simpa using this
      have h : P.Pr (fun l => [v1, vj, y] <+: l ∧ rk l vk = m + 4) ≤
          P.Pr (fun l => [v1, vj, y] ++ [vk] <+: l) *
            (1 - ∑ w ∈ Q4V P v1 v2 vj vk, P.pi w ([v1, vj, y] ++ [vk]).toFinset) ^ m :=
        c.atomL I (Q4V P v1 v2 vj vk) (fun w hw => c.V_above hw) hseg (by simp)
          (by simp [c.k1, Ne.symm c.njk, Ne.symm hyk]) m
      have e2 : P.Pr (fun l => [v1, vj, y] ++ [vk] <+: l) =
          P.Pr (fun l => [v1, vj, vk, y] <+: l) := by
        have := P.Pr_prefix_eq hseg hseg' (by ext z; simp; tauto)
        simpa using this
      refine h.trans ?_
      rw [e2]
      apply mul_le_mul_of_nonneg_left _ (Pr_nonneg _ _)
      apply pow_le_pow_left₀
      · have := q4_pi_sum_le (P := P) ([v1, vj, y] ++ [vk]).toFinset (Q4V P v1 v2 vj vk)
        linarith
      · have : v ≤ ∑ w ∈ Q4V P v1 v2 vj vk, P.pi w ([v1, vj, y] ++ [vk]).toFinset := by
          apply Finset.sum_le_sum
          intro w hw
          obtain ⟨hwS, hw1, hw2, hwj, hwk, hwb⟩ := c.mem_V.1 hw
          have hwy : w ≠ y := by
            intro hwy
            have hk := hb (Finset.mem_filter.2 ⟨c.kS,
              (Finset.mem_filter.1 (hwy ▸ c.V_above hw)).2⟩)
            simp only [Finset.mem_insert, Finset.mem_singleton] at hk
            rcases hk with h | h
            · exact c.k1 h
            · exact c.njk h.symm
          refine (I.bc152 P {v1, vj, vk} _ w c.id1jk hseg.1 ?_ hwS ?_ ?_).1
          · intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            simp only [List.mem_toFinset, List.mem_append, List.mem_cons, List.not_mem_nil]
            tauto
          · simp [hw1, hwj, hwy, hwk]
          · intro z hz
            have := hwb hz
            simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
            tauto
        linarith
    · rw [ite_eq_right hb, zero_mul]
      apply le_of_eq
      rw [← P.Pr_false]
      apply Pr_congr
      intro l hl
      simp only [iff_false]
      rintro ⟨hp, -⟩
      have hp' : [v1, vj] ++ [y] <+: l := by simpa using hp
      have := (P.pfx_cond hl hp').2.1
      exact hb (by simpa using this)
  rw [hdec, ← Finset.add_sum_erase _ _ h2T]
  have hs := Finset.sum_le_sum hby
  rw [← Finset.sum_mul] at hs
  linarith [hb2]

/-- §4.1.2: `E[(f(k) - 2) 1_{1j}] ≥ 7 Pr(1j) - 6 Pr(1jk) - Pr(1jk2) G_5(u) -
(Pr(1jk) - Pr(1jk2) - ∑_{w ∈ 𝒱} Pr(1jkw)) G_5(v)`. -/
theorem mean_part_1j (I : Inputs) :
    7 * P.Pr (fun l => [v1, vj] <+: l) - 6 * P.Pr (fun l => [v1, vj, vk] <+: l) -
      P.Pr (fun l => [v1, vj, vk, v2] <+: l) * G541 (∑ w ∈ P.above vk, P.pi w {v1, v2, vk}) -
      (P.Pr (fun l => [v1, vj, vk] <+: l) - P.Pr (fun l => [v1, vj, vk, v2] <+: l) -
        ∑ w ∈ Q4V P v1 v2 vj vk, P.Pr (fun l => [v1, vj, vk, w] <+: l)) *
        G541 (∑ w ∈ Q4V P v1 v2 vj vk, P.pi w {v1, vj, vk}) ≤
    P.Ex (q4_fpart v1 vj vk) := by
  set u := ∑ w ∈ P.above vk, P.pi w {v1, v2, vk} with hu
  set v := ∑ w ∈ Q4V P v1 v2 vj vk, P.pi w {v1, vj, vk} with hv
  set Y := ∑ y ∈ (P.S \ {v1, vj, vk}).erase v2,
    (if P.below y ⊆ {v1, vj} then P.Pr (fun l => [v1, vj, vk, y] <+: l) else 0) with hY
  have hsum := c.sum_1jk
  rw [← hY] at hsum
  have hv1 : 0 ≤ 1 - v := by
    have := q4_pi_sum_le (P := P) {v1, vj, vk} (Q4V P v1 v2 vj vk); linarith
  have hG5v : 0 ≤ G541 v := by unfold G541; positivity
  unfold q4_fpart
  rw [P.Ex_sub, P.Ex_const_mul, P.s45_Ex_ind, P.Ex_sum]
  simp only [P.Ex_const_mul, P.s45_Ex_ind]
  rw [Finset.sum_range_succ']
  have h0 : ((6:ℝ) - ((0:ℕ):ℝ)) * P.Pr (fun l => [v1, vj] <+: l ∧ rk l vk = 0 + 3) =
      6 * P.Pr (fun l => [v1, vj, vk] <+: l) := by
    have : P.Pr (fun l => [v1, vj] <+: l ∧ rk l vk = 0 + 3) =
        P.Pr (fun l => [v1, vj, vk] <+: l) := by
      apply Pr_congr
      intro l hl
      rw [c.pfx2a hl c.kS c.k1 c.njk.symm]
    rw [this]; norm_num
  rw [h0]
  have hterm : ∀ m ∈ Finset.range 5,
      ((6:ℝ) - ((m + 1 : ℕ) : ℝ)) * P.Pr (fun l => [v1, vj] <+: l ∧ rk l vk = m + 1 + 3) ≤
      P.Pr (fun l => [v1, vj, vk, v2] <+: l) * (((5:ℝ) - m) * (1 - u) ^ m) +
        Y * (((5:ℝ) - m) * (1 - v) ^ m) := by
    intro m hm
    have h5 : (0:ℝ) ≤ 5 - m := by
      have := Finset.mem_range.1 hm
      have : (m : ℝ) ≤ 4 := by exact_mod_cast (by omega : m ≤ 4)
      linarith
    have e : P.Pr (fun l => [v1, vj] <+: l ∧ rk l vk = m + 1 + 3) =
        P.Pr (fun l => [v1, vj] <+: l ∧ rk l vk = m + 4) := rfl
    rw [e]
    have := c.atom_1j I m
    have e6 : (6:ℝ) - ((m + 1 : ℕ) : ℝ) = 5 - m := by push_cast; ring
    rw [e6]
    nlinarith [mul_le_mul_of_nonneg_left this h5]
  have hs := Finset.sum_le_sum hterm
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← q4_G541_eq,
    ← q4_G541_eq] at hs
  have hYX : Y * G541 v ≤ (P.Pr (fun l => [v1, vj, vk] <+: l) -
      P.Pr (fun l => [v1, vj, vk, v2] <+: l) -
        ∑ w ∈ Q4V P v1 v2 vj vk, P.Pr (fun l => [v1, vj, vk, w] <+: l)) * G541 v :=
    mul_le_mul_of_nonneg_right (by linarith) hG5v
  linarith

/-! #### §4.1.3, (19d'): the prefixes `12j, 21j, 1j2` with truncation `6` -/

/-- Pointwise: on `xyk` the part is `1`, on `xyz0` truncation `6`, on the rest truncation `7`. -/
theorem fpart_split {x y z0 : α} (hxk : x ≠ vk) (hyk : y ≠ vk) (hzk : z0 ≠ vk) {l : List α}
    (hl : l ∈ P.ext) :
    (if [x, y, vk] <+: l then (1:ℝ) else 0) +
      (6 * (if [x, y, z0] <+: l then (1:ℝ) else 0) -
        ∑ m ∈ Finset.range 4, ((4:ℝ) - m) *
          (if [x, y, z0] <+: l ∧ rk l vk = m + 4 then 1 else 0)) +
      (7 * (if [x, y] <+: l ∧ ¬ [x, y, z0] <+: l ∧ ¬ [x, y, vk] <+: l then (1:ℝ) else 0) -
        ∑ m ∈ Finset.range 5, ((5:ℝ) - m) *
          (if [x, y] <+: l ∧ ¬ [x, y, z0] <+: l ∧ rk l vk = m + 4 then 1 else 0)) ≤
    q4_fpart x y vk l := by
  by_cases hp : [x, y] <+: l
  · rw [q4_fpart_of hp]
    have hr3 : 3 ≤ rk l vk := by
      have := q4_rk_ge_pfx hp (show vk ∉ [x, y] by simp [hxk.symm, hyk.symm])
      simpa using this
    by_cases hk : [x, y, vk] <+: l
    · have hr : rk l vk = 3 := ((c.pfx2a hl c.kS hxk.symm hyk.symm).1 hk).2
      have hz : ¬ [x, y, z0] <+: l := fun h => q4_pfx_ne (i := 2) hk h rfl rfl hzk.symm
      have n1 : ¬ ([x, y] <+: l ∧ ¬ [x, y, z0] <+: l ∧ ¬ [x, y, vk] <+: l) := fun h => h.2.2 hk
      rw [ite_eq_left hk, ite_eq_right hz, ite_eq_right n1]
      rw [Finset.sum_eq_zero (fun m _ => by
          split_ifs with h
          · exact absurd h.1 hz
          · ring),
        Finset.sum_eq_zero (fun m _ => by
          split_ifs with h
          · have := h.2.2; omega
          · ring)]
      rw [hr]
      norm_num [Finset.sum_range_succ]
    · have hr : 4 ≤ rk l vk := by
        have : rk l vk ≠ 3 := fun h => hk ((c.pfx2a hl c.kS hxk.symm hyk.symm).2 ⟨hp, h⟩)
        omega
      rw [ite_eq_right hk]
      by_cases hz : [x, y, z0] <+: l
      · have n1 : ¬ ([x, y] <+: l ∧ ¬ [x, y, z0] <+: l ∧ ¬ [x, y, vk] <+: l) := fun h => h.2.1 hz
        have s4 : ∑ m ∈ Finset.range 4, ((4:ℝ) - m) *
            (if [x, y, z0] <+: l ∧ rk l vk = m + 4 then (1:ℝ) else 0) =
            ∑ m ∈ Finset.range 4, ((4:ℝ) - m) * (if rk l vk = m + 4 then (1:ℝ) else 0) :=
          Finset.sum_congr rfl (fun m _ => by rw [q4_ite_iff (and_iff_right hz)])
        have s5 : ∑ m ∈ Finset.range 5, ((5:ℝ) - m) *
            (if [x, y] <+: l ∧ ¬ [x, y, z0] <+: l ∧ rk l vk = m + 4 then (1:ℝ) else 0) = 0 :=
          Finset.sum_eq_zero (fun m _ => by
            split_ifs with h
            · exact absurd hz h.2.1
            · ring)
        rw [ite_eq_left hz, ite_eq_right n1, s4, s5]
        have := q4_trunc6 (rk l vk) hr
        linarith
      · rw [ite_eq_right hz, ite_eq_left ⟨hp, hz, hk⟩,
          Finset.sum_eq_zero (fun m _ => by
            split_ifs with h
            · exact absurd h.1 hz
            · ring),
          Finset.sum_congr rfl (fun m _ => by
            rw [q4_ite_iff (show [x, y] <+: l ∧ ¬ [x, y, z0] <+: l ∧ rk l vk = m + 4 ↔
              rk l vk = m + 4 from ⟨fun h => h.2.2, fun h => ⟨hp, hz, h⟩⟩)])]
        have := q4_trunc7 (rk l vk) hr
        linarith
  · rw [q4_fpart_not hp]
    have h1 : ¬ [x, y, vk] <+: l := fun h => hp ((List.prefix_append [x, y] [vk]).trans h)
    have h2 : ¬ [x, y, z0] <+: l := fun h => hp ((List.prefix_append [x, y] [z0]).trans h)
    have n1 : ¬ ([x, y] <+: l ∧ ¬ [x, y, z0] <+: l ∧ ¬ [x, y, vk] <+: l) := fun h => hp h.1
    rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right n1,
      Finset.sum_eq_zero (fun m _ => by
        split_ifs with h
        · exact absurd h.1 h2
        · ring),
      Finset.sum_eq_zero (fun m _ => by
        split_ifs with h
        · exact absurd h.1 hp
        · ring)]
    norm_num

/-- The expectation of the split of `fpart`. -/
theorem mean_split {x y z0 : α} (hxk : x ≠ vk) (hyk : y ≠ vk) (hzk : z0 ≠ vk)
    {A0 Yo r1 r2 : ℝ}
    (hA : ∀ m, P.Pr (fun l => [x, y, z0] <+: l ∧ rk l vk = m + 4) ≤ A0 * r1 ^ m)
    (hY : ∀ m, P.Pr (fun l => [x, y] <+: l ∧ ¬ [x, y, z0] <+: l ∧ rk l vk = m + 4) ≤
      Yo * r2 ^ m) :
    P.Pr (fun l => [x, y, vk] <+: l) + 6 * P.Pr (fun l => [x, y, z0] <+: l) -
        A0 * ∑ m ∈ Finset.range 4, ((4:ℝ) - m) * r1 ^ m +
      7 * (P.Pr (fun l => [x, y] <+: l) - P.Pr (fun l => [x, y, z0] <+: l) -
        P.Pr (fun l => [x, y, vk] <+: l)) -
      Yo * ∑ m ∈ Finset.range 5, ((5:ℝ) - m) * r2 ^ m ≤
    P.Ex (q4_fpart x y vk) := by
  have hpt := P.Ex_mono (fun l hl => c.fpart_split hxk hyk hzk hl)
  simp only [P.Ex_add, P.Ex_sub, P.Ex_const_mul, P.Ex_sum, s45_Ex_ind] at hpt
  have e1 := P.Pr_and_add_and_not (fun l => [x, y] <+: l) (fun l => [x, y, z0] <+: l)
  have e2 := P.Pr_and_add_and_not (fun l => [x, y] <+: l ∧ ¬ [x, y, z0] <+: l)
    (fun l => [x, y, vk] <+: l)
  have e3 : P.Pr (fun l => [x, y] <+: l ∧ [x, y, z0] <+: l) =
      P.Pr (fun l => [x, y, z0] <+: l) :=
    P.Pr_congr (fun l _ => ⟨fun h => h.2, fun h => ⟨(List.prefix_append [x, y] [z0]).trans h, h⟩⟩)
  have e4 : P.Pr (fun l => ([x, y] <+: l ∧ ¬ [x, y, z0] <+: l) ∧ [x, y, vk] <+: l) =
      P.Pr (fun l => [x, y, vk] <+: l) :=
    P.Pr_congr (fun l _ => ⟨fun h => h.2, fun h => ⟨⟨(List.prefix_append [x, y] [vk]).trans h,
      fun h' => q4_pfx_ne (i := 2) h h' rfl rfl hzk.symm⟩, h⟩⟩)
  have e5 : P.Pr (fun l => ([x, y] <+: l ∧ ¬ [x, y, z0] <+: l) ∧ ¬ [x, y, vk] <+: l) =
      P.Pr (fun l => [x, y] <+: l ∧ ¬ [x, y, z0] <+: l ∧ ¬ [x, y, vk] <+: l) :=
    P.Pr_congr (fun l _ => and_assoc)
  have h4 : ∑ m ∈ Finset.range 4, ((4:ℝ) - m) *
      P.Pr (fun l => [x, y, z0] <+: l ∧ rk l vk = m + 4) ≤
      A0 * ∑ m ∈ Finset.range 4, ((4:ℝ) - m) * r1 ^ m := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro m hm
    have h4m : (0:ℝ) ≤ 4 - m := by
      have := Finset.mem_range.1 hm
      have : (m : ℝ) ≤ 3 := by exact_mod_cast (by omega : m ≤ 3)
      linarith
    nlinarith [mul_le_mul_of_nonneg_left (hA m) h4m]
  have h5 : ∑ m ∈ Finset.range 5, ((5:ℝ) - m) *
      P.Pr (fun l => [x, y] <+: l ∧ ¬ [x, y, z0] <+: l ∧ rk l vk = m + 4) ≤
      Yo * ∑ m ∈ Finset.range 5, ((5:ℝ) - m) * r2 ^ m := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro m hm
    have h5m : (0:ℝ) ≤ 5 - m := by
      have := Finset.mem_range.1 hm
      have : (m : ℝ) ≤ 4 := by exact_mod_cast (by omega : m ≤ 4)
      linarith
    nlinarith [mul_le_mul_of_nonneg_left (hY m) h5m]
  linarith

/-- The decay of the rank of `k` after `u` (containing `1`), with the successors of `k`. -/
theorem atomU (I : Inputs) {u : List α} (hp : P.IsSeg (u ++ [vk])) (hv1 : v1 ∈ u) (hku : vk ∉ u)
    (hsub : ({v1, v2, vk} : Finset α) ⊆ (u ++ [vk]).toFinset)
    (hW : ∀ w ∈ P.above vk, w ∉ (u ++ [vk]).toFinset) (m : ℕ) :
    P.Pr (fun l => u <+: l ∧ rk l vk = m + u.length + 1) ≤
      P.Pr (fun l => u ++ [vk] <+: l) * (1 - ∑ w ∈ P.above vk, P.pi w {v1, v2, vk}) ^ m := by
  refine (c.atomL I (P.above vk) (subset_refl _) hp hv1 hku m).trans ?_
  apply mul_le_mul_of_nonneg_left _ (Pr_nonneg _ _)
  apply pow_le_pow_left₀
  · have := q4_pi_sum_le (P := P) (u ++ [vk]).toFinset (P.above vk); linarith
  · have : ∑ w ∈ P.above vk, P.pi w {v1, v2, vk} ≤
        ∑ w ∈ P.above vk, P.pi w (u ++ [vk]).toFinset := by
      apply Finset.sum_le_sum
      intro w hw
      by_cases hb : P.below w ⊆ {v1, v2, vk}
      · exact (I.bc152 P {v1, v2, vk} _ w c.id12k hp.1 hsub (Finset.mem_filter.1 hw).1
          (hW w hw) hb).1
      · rw [q4_pi_eq_zero hb]; exact s45_pi_nonneg _ _
    linarith

/-- The extensions starting with `xy` (`{x, y} = {1, 2}`) whose third entry is not `j`, by the
third entry. -/
theorem dec3 {x y z0 : α} (hxk : x ≠ vk) (hyk : y ≠ vk) (m : ℕ) :
    P.Pr (fun l => [x, y] <+: l ∧ ¬ [x, y, z0] <+: l ∧ rk l vk = m + 4) =
      ∑ z ∈ (P.S \ {x, y, vk}).erase z0, P.Pr (fun l => [x, y, z] <+: l ∧ rk l vk = m + 4) := by
  rw [s45_Pr_sum_disj _ (fun z l => [x, y, z] <+: l ∧ rk l vk = m + 4)]
  · apply Pr_congr
    intro l hl
    constructor
    · rintro ⟨⟨t, rfl⟩, hz0, hr⟩
      have hnd := (P.mem_ext.1 hl).1
      rcases t with _ | ⟨z, t⟩
      · have h1 := P.rk_le hl c.kS
        have h2 := (P.mem_ext.1 hl).length
        simp only [List.append_nil, List.length_cons, List.length_nil] at h2
        omega
      · have hzS : z ∈ P.S := ((P.mem_ext.1 hl).2.1 z).1 (by simp)
        simp only [List.cons_append, List.nil_append, List.nodup_cons, List.mem_cons,
          not_or] at hnd
        have hzk : z ≠ vk := by
          intro hzk
          have h3 : rk (x :: y :: z :: t) vk = 3 := by
            rw [← hzk, q4_rk_c2 hnd.1.2.1 hnd.2.1.1]; simp [rk]
          simp only [List.cons_append, List.nil_append] at hr
          omega
        have hz0' : z ≠ z0 := by
          intro h
          rw [h] at hnd
          exact hz0 ⟨t, by rw [h]; rfl⟩
        refine ⟨z, ?_, ⟨t, rfl⟩, hr⟩
        simp only [Finset.mem_erase, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton,
          not_or]
        exact ⟨hz0', hzS, fun h => hnd.1.2.1 h.symm, fun h => hnd.2.1.1 h.symm, hzk⟩
    · rintro ⟨z, hz, ⟨t, rfl⟩, hr⟩
      have hz0 : z ≠ z0 := (Finset.mem_erase.1 hz).1
      exact ⟨⟨z :: t, rfl⟩, fun h => q4_pfx_ne (i := 2) (List.prefix_append [x, y, z] t) h rfl rfl
        hz0, hr⟩
  · intro l _ z _ z' _ h h'
    by_contra hne
    exact q4_pfx_ne (i := 2) h.1 h'.1 rfl rfl hne

/-- `Pr(xyj, f(k) = m + 4) ≤ Pr(xyjk)(1 - u)^m`. -/
theorem atom_xyj (I : Inputs) {x y : α} (hsegj : P.IsSeg [x, y, vj, vk])
    (hxyS : ∀ z, z = x ∨ z = y ↔ z = v1 ∨ z = v2) (hxk : x ≠ vk) (hyk : y ≠ vk) (m : ℕ) :
    P.Pr (fun l => [x, y, vj] <+: l ∧ rk l vk = m + 4) ≤
      P.Pr (fun l => [x, y, vj, vk] <+: l) * (1 - ∑ w ∈ P.above vk, P.pi w {v1, v2, vk}) ^ m := by
  have hp : P.IsSeg ([x, y, vj] ++ [vk]) := by simpa using hsegj
  have hv1 : v1 ∈ [x, y, vj] := by
    have := (hxyS v1).2 (Or.inl rfl)
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    tauto
  exact c.atomU I hp hv1 (by simp [Ne.symm hxk, Ne.symm hyk, Ne.symm c.njk])
    (by
      intro w hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      simp only [List.mem_toFinset, List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
      have := (hxyS w).2
      tauto)
    (by
      intro w hw
      obtain ⟨hw1, hw2, hwj, hwk⟩ := c.above_ne hw
      have := (hxyS w).1
      simp only [List.mem_toFinset, List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
      tauto) m

/-- `Pr(xy, third ≠ j, f(k) = m + 4) ≤ Y_{xy}(1 - u)^m`. -/
theorem atom_xyo (I : Inputs) {x y : α} (hseg2 : P.IsSeg [x, y]) (hsegk : P.IsSeg [x, y, vk])
    (hxyS : ∀ z, z = x ∨ z = y ↔ z = v1 ∨ z = v2) (hxk : x ≠ vk) (hyk : y ≠ vk) (m : ℕ) :
    P.Pr (fun l => [x, y] <+: l ∧ ¬ [x, y, vj] <+: l ∧ rk l vk = m + 4) ≤
      (∑ z ∈ (P.S \ {x, y, vk}).erase vj,
        (if P.below z ⊆ {v1, v2} then P.Pr (fun l => [x, y, vk, z] <+: l) else 0)) *
        (1 - ∑ w ∈ P.above vk, P.pi w {v1, v2, vk}) ^ m := by
  have hB : ({v1, v2} : Finset α) = [x, y].toFinset := by
    ext z; simp only [Finset.mem_insert, Finset.mem_singleton, List.mem_toFinset,
      List.mem_cons, List.not_mem_nil, or_false]; exact (hxyS z).symm
  rw [c.dec3 hxk hyk m, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro z hz
  have hz' := hz
  simp only [Finset.mem_erase, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton,
    not_or] at hz'
  obtain ⟨hzj, hzS, hzx, hzy, hzk⟩ := hz'
  by_cases hb : P.below z ⊆ {v1, v2}
  · rw [ite_eq_left hb]
    have hseg3 : P.IsSeg ([x, y] ++ [z]) :=
      q4_seg_snoc hseg2 hzS (by simp [hzx, hzy]) (B := {v1, v2}) hb
        (by intro w hw; rw [hB, List.mem_toFinset] at hw; exact hw)
    have hp : P.IsSeg ([x, y, z] ++ [vk]) := by
      have := q4_seg_snoc hseg3 c.kS (by simp [Ne.symm hxk, Ne.symm hyk, Ne.symm hzk])
        (B := {v1}) (by rw [c.bk]) (by
          intro w hw; rw [Finset.mem_singleton] at hw; rw [hw]
          have := (hxyS v1).2 (Or.inl rfl); simp; tauto)
      simpa using this
    have hp' : P.IsSeg [x, y, vk, z] := by
      have := q4_seg_snoc hsegk hzS (by simp [hzx, hzy, hzk]) (B := {v1, v2}) hb
        (by intro w hw; have := (hxyS w).2 (by simpa using hw); simp; tauto)
      simpa using this
    have hv1 : v1 ∈ [x, y, z] := by
      have := (hxyS v1).2 (Or.inl rfl)
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      tauto
    have h : P.Pr (fun l => [x, y, z] <+: l ∧ rk l vk = m + 4) ≤
        P.Pr (fun l => [x, y, z] ++ [vk] <+: l) *
          (1 - ∑ w ∈ P.above vk, P.pi w {v1, v2, vk}) ^ m :=
      c.atomU I hp hv1 (by simp [Ne.symm hxk, Ne.symm hyk, Ne.symm hzk])
        (by
          intro w hw
          simp only [Finset.mem_insert, Finset.mem_singleton] at hw
          simp only [List.mem_toFinset, List.mem_append, List.mem_cons, List.not_mem_nil,
            or_false]
          have := (hxyS w).2
          tauto)
        (by
          intro w hw
          obtain ⟨hw1, hw2, hwj, hwk⟩ := c.above_ne hw
          have hwz : w ≠ z := by
            intro hwz
            have hk := hb (Finset.mem_filter.2 ⟨c.kS, (Finset.mem_filter.1 (hwz ▸ hw)).2⟩)
            simp only [Finset.mem_insert, Finset.mem_singleton] at hk
            rcases hk with h | h
            · exact c.k1 h
            · exact c.k2 h
          have := (hxyS w).1
          simp only [List.mem_toFinset, List.mem_append, List.mem_cons, List.not_mem_nil,
            or_false]
          tauto) m
    have e2 : P.Pr (fun l => [x, y, z] ++ [vk] <+: l) = P.Pr (fun l => [x, y, vk, z] <+: l) := by
      have := P.Pr_prefix_eq hp hp' (by ext w; simp; tauto)
      simpa using this
    rw [e2] at h
    exact h
  · rw [ite_eq_right hb, zero_mul]
    apply le_of_eq
    rw [← P.Pr_false]
    apply Pr_congr
    intro l hl
    simp only [iff_false]
    rintro ⟨hp, -⟩
    have hp' : [x, y] ++ [z] <+: l := by simpa using hp
    have := (P.pfx_cond hl hp').2.1
    exact hb (by rw [hB]; exact this)

/-- The extensions of `xyk` by `j`, by a successor of `k`, and by an element other than `j`
available after `12` are pairwise disjoint. -/
theorem sum_xyk {x y : α} (hxyS : ∀ z, z = x ∨ z = y ↔ z = v1 ∨ z = v2) :
    P.Pr (fun l => [x, y, vk, vj] <+: l) +
      ∑ w ∈ P.above vk, P.Pr (fun l => [x, y, vk, w] <+: l) +
      ∑ z ∈ (P.S \ {x, y, vk}).erase vj,
        (if P.below z ⊆ {v1, v2} then P.Pr (fun l => [x, y, vk, z] <+: l) else 0) ≤
      P.Pr (fun l => [x, y, vk] <+: l) := by
  set T := P.S \ {x, y, vk} with hT
  have hjT : vj ∈ T := by
    have h1 := (hxyS vj).1
    simp only [hT, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or]
    refine ⟨c.jS, fun h => ?_, fun h => ?_, c.njk⟩
    · rcases h1 (Or.inl h) with h | h
      · exact c.j1 h
      · exact c.j2 h
    · rcases h1 (Or.inr h) with h | h
      · exact c.j1 h
      · exact c.j2 h
  have hAT : P.above vk ⊆ T.erase vj := by
    intro w hw
    obtain ⟨hw1, hw2, hwj, hwk⟩ := c.above_ne hw
    have := (hxyS w).1
    simp only [hT, Finset.mem_erase, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton,
      not_or]
    refine ⟨hwj, (Finset.mem_filter.1 hw).1, fun h => ?_, fun h => ?_, hwk⟩
    · rcases this (Or.inl h) with h | h
      · exact hw1 h
      · exact hw2 h
    · rcases this (Or.inr h) with h | h
      · exact hw1 h
      · exact hw2 h
  have hdisj : ∑ z ∈ T, P.Pr (fun l => [x, y, vk, z] <+: l) ≤
      P.Pr (fun l => [x, y, vk] <+: l) := by
    rw [s45_Pr_sum_disj T (fun z l => [x, y, vk, z] <+: l)]
    · apply P.Pr_mono
      rintro l _ ⟨z, -, hz⟩
      exact (List.prefix_append [x, y, vk] [z]).trans hz
    · intro l _ z _ z' _ h h'
      by_contra hne
      exact q4_pfx_ne (i := 3) h h' rfl rfl hne
  rw [← Finset.add_sum_erase _ _ hjT] at hdisj
  have hsplit : ∑ w ∈ P.above vk, P.Pr (fun l => [x, y, vk, w] <+: l) =
      ∑ z ∈ T.erase vj,
        (if z ∈ P.above vk then P.Pr (fun l => [x, y, vk, z] <+: l) else 0) := by
    rw [Finset.sum_ite_mem, Finset.inter_eq_right.2 hAT]
  have hpt : ∀ z ∈ T.erase vj,
      (if z ∈ P.above vk then P.Pr (fun l => [x, y, vk, z] <+: l) else 0) +
      (if P.below z ⊆ {v1, v2} then P.Pr (fun l => [x, y, vk, z] <+: l) else 0) ≤
      P.Pr (fun l => [x, y, vk, z] <+: l) := by
    intro z _
    have hp := P.Pr_nonneg (fun l => [x, y, vk, z] <+: l)
    by_cases hV : z ∈ P.above vk
    · have hb : ¬ P.below z ⊆ {v1, v2} := by
        intro hb
        have hk := hb (Finset.mem_filter.2 ⟨c.kS, (Finset.mem_filter.1 hV).2⟩)
        simp only [Finset.mem_insert, Finset.mem_singleton] at hk
        rcases hk with h | h
        · exact c.k1 h
        · exact c.k2 h
      rw [ite_eq_left hV, ite_eq_right hb]; linarith
    · rw [ite_eq_right hV]; split_ifs <;> linarith
  have := Finset.sum_le_sum hpt
  rw [Finset.sum_add_distrib, ← hsplit] at this
  linarith

/-- `Pr(1j2, f(k) = m + 4) ≤ Pr(1jk2)(1 - u)^m`. -/
theorem atom_1j2 (I : Inputs) (m : ℕ) :
    P.Pr (fun l => [v1, vj, v2] <+: l ∧ rk l vk = m + 4) ≤
      P.Pr (fun l => [v1, vj, vk, v2] <+: l) *
        (1 - ∑ w ∈ P.above vk, P.pi w {v1, v2, vk}) ^ m := by
  have hseg : P.IsSeg ([v1, vj, v2] ++ [vk]) := by simpa using c.seg1j2k
  have hseg' : P.IsSeg [v1, vj, vk, v2] := by
    have := q4_seg_snoc c.seg1jk c.s2 (by simp [c.n12.symm, c.j2.symm, c.k2.symm])
      (B := ∅) (by rw [c.b2]) (by simp)
    simpa using this
  have h : P.Pr (fun l => [v1, vj, v2] <+: l ∧ rk l vk = m + 4) ≤
      P.Pr (fun l => [v1, vj, v2] ++ [vk] <+: l) *
        (1 - ∑ w ∈ P.above vk, P.pi w {v1, v2, vk}) ^ m :=
    c.atomU I hseg (by simp) (by simp [c.k1, Ne.symm c.njk, c.k2])
      (by intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          simp only [List.mem_toFinset, List.mem_append, List.mem_cons, List.not_mem_nil]
          tauto)
      (by
        intro w hw
        obtain ⟨hw1, hw2, hwj, hwk⟩ := c.above_ne hw
        simp [hw1, hw2, hwj, hwk]) m
  have e2 : P.Pr (fun l => [v1, vj, v2] ++ [vk] <+: l) =
      P.Pr (fun l => [v1, vj, vk, v2] <+: l) := by
    have := P.Pr_prefix_eq hseg hseg' (by ext z; simp; tauto)
    simpa using this
  rw [e2] at h
  exact h

/-- `Pr(1j, third ≠ 2, f(k) = m + 4) ≤ Y(1 - v)^m`. -/
theorem atom_1jo (I : Inputs) (m : ℕ) :
    P.Pr (fun l => [v1, vj] <+: l ∧ ¬ [v1, vj, v2] <+: l ∧ rk l vk = m + 4) ≤
      (∑ y ∈ (P.S \ {v1, vj, vk}).erase v2,
        (if P.below y ⊆ {v1, vj} then P.Pr (fun l => [v1, vj, vk, y] <+: l) else 0)) *
        (1 - ∑ w ∈ Q4V P v1 v2 vj vk, P.pi w {v1, vj, vk}) ^ m := by
  set v := ∑ w ∈ Q4V P v1 v2 vj vk, P.pi w {v1, vj, vk} with hv
  rw [c.dec3 c.k1.symm c.njk m, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro y hy
  have hyT := (Finset.mem_erase.1 hy).2
  simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hyT
  obtain ⟨hyS, hy1, hyj, hyk⟩ := hyT
  by_cases hb : P.below y ⊆ {v1, vj}
  · rw [ite_eq_left hb]
    have hseg3 : P.IsSeg [v1, vj, y] := by
      have := q4_seg_snoc c.seg1j hyS (by simp [hy1, hyj]) (B := {v1, vj}) hb
        (by simp)
      simpa using this
    have hseg : P.IsSeg ([v1, vj, y] ++ [vk]) :=
      q4_seg_snoc hseg3 c.kS (by simp [c.k1, Ne.symm c.njk, Ne.symm hyk]) (B := {v1})
        (by rw [c.bk]) (by simp)
    have hseg' : P.IsSeg [v1, vj, vk, y] := by
      have := q4_seg_snoc c.seg1jk hyS (by simp [hy1, hyj, hyk])
        (B := {v1, vj}) hb (by simp)
      simpa using this
    have h : P.Pr (fun l => [v1, vj, y] <+: l ∧ rk l vk = m + 4) ≤
        P.Pr (fun l => [v1, vj, y] ++ [vk] <+: l) *
          (1 - ∑ w ∈ Q4V P v1 v2 vj vk, P.pi w ([v1, vj, y] ++ [vk]).toFinset) ^ m :=
      c.atomL I (Q4V P v1 v2 vj vk) (fun w hw => c.V_above hw) hseg (by simp)
        (by simp [c.k1, Ne.symm c.njk, Ne.symm hyk]) m
    have e2 : P.Pr (fun l => [v1, vj, y] ++ [vk] <+: l) =
        P.Pr (fun l => [v1, vj, vk, y] <+: l) := by
      have := P.Pr_prefix_eq hseg hseg' (by ext z; simp; tauto)
      simpa using this
    refine h.trans ?_
    rw [e2]
    apply mul_le_mul_of_nonneg_left _ (Pr_nonneg _ _)
    apply pow_le_pow_left₀
    · have := q4_pi_sum_le (P := P) ([v1, vj, y] ++ [vk]).toFinset (Q4V P v1 v2 vj vk)
      linarith
    · have : v ≤ ∑ w ∈ Q4V P v1 v2 vj vk, P.pi w ([v1, vj, y] ++ [vk]).toFinset := by
        apply Finset.sum_le_sum
        intro w hw
        obtain ⟨hwS, hw1, hw2, hwj, hwk, hwb⟩ := c.mem_V.1 hw
        have hwy : w ≠ y := by
          intro hwy
          have hk := hb (Finset.mem_filter.2 ⟨c.kS,
            (Finset.mem_filter.1 (hwy ▸ c.V_above hw)).2⟩)
          simp only [Finset.mem_insert, Finset.mem_singleton] at hk
          rcases hk with h | h
          · exact c.k1 h
          · exact c.njk h.symm
        refine (I.bc152 P {v1, vj, vk} _ w c.id1jk hseg.1 ?_ hwS ?_ ?_).1
        · intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          simp only [List.mem_toFinset, List.mem_append, List.mem_cons, List.not_mem_nil]
          tauto
        · simp [hw1, hwj, hwy, hwk]
        · intro z hz
          have := hwb hz
          simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
          tauto
      linarith
  · rw [ite_eq_right hb, zero_mul]
    apply le_of_eq
    rw [← P.Pr_false]
    apply Pr_congr
    intro l hl
    simp only [iff_false]
    rintro ⟨hp, -⟩
    have hp' : [v1, vj] ++ [y] <+: l := by simpa using hp
    have := (P.pfx_cond hl hp').2.1
    exact hb (by simpa using this)


theorem Uev_large {i : ℕ} (hi : P.S.card ≤ i) : P.Pr (Q4U v1 v2 vj vk i) = 0 := by
  rw [← P.Pr_false]
  apply Pr_congr
  intro l hl
  simp only [iff_false]
  intro h
  have := P.rk_le hl c.s2
  have := h.2.1
  omega

/-- `J_i ≥ a ∑_{t ≥ i} U_t`. -/
theorem J_ge_sum (I : Inputs) (i : ℕ) :
    P.pi vj {v1, v2, vk} * ∑ t ∈ Finset.Ico i P.S.card, P.Pr (Q4U v1 v2 vj vk t) ≤
      P.Pr (Q4J v1 v2 vj vk i) := by
  induction h : P.S.card - i generalizing i with
  | zero =>
    rw [Finset.Ico_eq_empty (by omega), Finset.sum_empty, mul_zero]
    exact Pr_nonneg _ _
  | succ d ih =>
    rw [Finset.sum_eq_sum_Ico_succ_bot (by omega), mul_add]
    have h1 := ih (i + 1) (by omega)
    have h2 := c.UJ_ge I i
    have h3 := c.J_step i
    linarith

theorem u_le_h (I : Inputs) :
    ∑ w ∈ P.above vk, P.pi w {v1, v2, vk} ≤ P.pi vk {v1, v2} := by
  have h1 := c.sum_Z12
  have h2 := c.sum_Z12k
  have h3 : ∑ w ∈ Q4Z P v1 v2 vk, P.pi w {v1, v2} ≤ ∑ w ∈ Q4Z P v1 v2 vk, P.pi w {v1, v2, vk} := by
    apply Finset.sum_le_sum
    intro w hw
    obtain ⟨hwS, hw1, hw2, hwk, hwb⟩ := c.mem_Z.1 hw
    exact (I.bc152 P {v1, v2} _ w c.id12 c.id12k (by intro z; simp; tauto) hwS
      (by simp [hw1, hw2, hwk]) hwb).1
  linarith

theorem a_add_u :
    P.pi vj {v1, v2, vk} + ∑ w ∈ P.above vk, P.pi w {v1, v2, vk} ≤ 1 := by
  have h2 := c.sum_Z12k
  have h3 : P.pi vj {v1, v2, vk} ≤ ∑ w ∈ Q4Z P v1 v2 vk, P.pi w {v1, v2, vk} :=
    Finset.single_le_sum (f := fun w => P.pi w {v1, v2, vk}) (fun w _ => s45_pi_nonneg _ _)
      c.j_mem_Z
  linarith

/-! #### Normalization by `s` -/

variable {s : ℝ}

theorem norm_mul (sc : Q4Sc P v1 v2 vj vk s) (x : ℝ) : s * (x / s) = x := by
  have : 0 < s := lt_of_lt_of_le (by norm_num) sc.hs
  field_simp

theorem base_of (I : Inputs) (sc : Q4Sc P v1 v2 vj vk s) :
    Sec41Base (P.Pr (fun l => [v1, vj] <+: l) / s) (P.Pr (fun l => [v1, vk] <+: l) / s)
      (P.Pr (fun l => [v1, v2] <+: l) / s) (P.Pr (fun l => [v1, v2, vk] <+: l) / s)
      (P.Pr (fun l => [v1, v2, vj] <+: l) / s) (P.Pr (fun l => [v1, vj, vk] <+: l) / s) := by
  have hs0 : 0 < s := lt_of_lt_of_le (by norm_num) sc.hs
  have hq : (6141:ℝ) / 20000 ≤ s * (6141 / 13859) := by linarith [sc.hs]
  have nm := c.norm_mul sc
  have hβ1 : P.pi vk {v1} = P.Pr (fun l => [v1, vk] <+: l) / s := by
    have := c.pr1k_eq
    rw [sc.hPr1] at this
    rw [this]; field_simp
  have hh : P.pi vk {v1, v2} = (P.Pr (fun l => [v1, v2, vk] <+: l) / s) /
      (P.Pr (fun l => [v1, v2] <+: l) / s) := by
    have := c.pr12k_eq
    rw [this]; field_simp [sc.hr0.ne']
  refine ⟨?_, div_pos sc.hAj0 hs0, div_pos sc.hAk0 hs0, div_pos sc.hr0 hs0, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← add_div, ← add_div, sc.hsum, div_self hs0.ne']
  · apply q4_cancel hs0; rw [nm]; linarith [sc.haj]
  · apply q4_cancel hs0; rw [nm]; linarith [sc.hak]
  · apply q4_cancel hs0; rw [nm]; linarith [sc.hr]
  · apply q4_cancel (mul_pos hs0 hs0)
    have e : s * s * (P.Pr (fun l => [v1, v2] <+: l) / s * (P.Pr (fun l => [v1, vk] <+: l) / s)) =
        P.Pr (fun l => [v1, v2] <+: l) * P.Pr (fun l => [v1, vk] <+: l) := by field_simp
    rw [e, mul_assoc, nm]; exact sc.hCge
  · apply q4_cancel (mul_pos hs0 hs0)
    have e : s * s * (P.Pr (fun l => [v1, vj] <+: l) / s * (P.Pr (fun l => [v1, vk] <+: l) / s)) =
        P.Pr (fun l => [v1, vj] <+: l) * P.Pr (fun l => [v1, vk] <+: l) := by field_simp
    rw [e, mul_assoc, nm]; exact sc.hFge
  · apply q4_cancel (mul_pos hs0 hs0)
    have e : s * s * (P.Pr (fun l => [v1, v2] <+: l) / s * (P.Pr (fun l => [v1, vj] <+: l) / s)) =
        P.Pr (fun l => [v1, v2] <+: l) * P.Pr (fun l => [v1, vj] <+: l) := by field_simp
    rw [e, mul_assoc, nm]; exact sc.hDge
  · have := q4_two_ext (P := P) (u := [v1, vj]) (a := v2) (b := vk) c.k2.symm
    simp only [List.cons_append, List.nil_append] at this
    rw [c.pr1j2] at this
    rw [← add_div]; apply q4_cancel hs0; rw [nm, nm]; exact this
  · have := q4_two_ext (P := P) (u := [v1, vk]) (a := v2) (b := vj) c.j2.symm
    simp only [List.cons_append, List.nil_append] at this
    rw [c.pr1k2, c.pr1kj] at this
    rw [← add_div]; apply q4_cancel hs0; rw [nm, nm]; exact this
  · have := q4_two_ext (P := P) (u := [v1, v2]) (a := vk) (b := vj) c.njk.symm
    simp only [List.cons_append, List.nil_append] at this
    rw [← add_div]; apply q4_cancel hs0; rw [nm, nm]; exact this
  · have h := c.kj_bound (P.pi vk {v1}) (fun x hx => (c.pik_mono_X I hx).1)
    rw [hβ1] at h
    apply q4_cancel hs0
    have e : s * (P.Pr (fun l => [v1, vk] <+: l) / s + 2 * (P.Pr (fun l => [v1, v2, vk] <+: l) / s) +
        2 * (P.Pr (fun l => [v1, v2] <+: l) / s - P.Pr (fun l => [v1, v2, vk] <+: l) / s -
          P.Pr (fun l => [v1, v2, vj] <+: l) / s) * (P.Pr (fun l => [v1, vk] <+: l) / s)) =
        P.Pr (fun l => [v1, vk] <+: l) + 2 * P.Pr (fun l => [v1, v2, vk] <+: l) +
          2 * (P.Pr (fun l => [v1, vk] <+: l) / s) * (P.Pr (fun l => [v1, v2] <+: l) -
            P.Pr (fun l => [v1, v2, vk] <+: l) - P.Pr (fun l => [v1, v2, vj] <+: l)) := by
      field_simp
    rw [e]; linarith [sc.hkj]
  · have h := c.kj_bound (P.pi vk {v1, v2}) (fun x hx => (c.pik_mono_X I hx).2)
    rw [hh] at h
    apply q4_cancel hs0
    have e : s * (P.Pr (fun l => [v1, vk] <+: l) / s + 2 * (P.Pr (fun l => [v1, v2, vk] <+: l) / s) +
        2 * (P.Pr (fun l => [v1, v2] <+: l) / s - P.Pr (fun l => [v1, v2, vk] <+: l) / s -
          P.Pr (fun l => [v1, v2, vj] <+: l) / s) *
        (P.Pr (fun l => [v1, v2, vk] <+: l) / s / (P.Pr (fun l => [v1, v2] <+: l) / s))) =
        P.Pr (fun l => [v1, vk] <+: l) + 2 * P.Pr (fun l => [v1, v2, vk] <+: l) +
          2 * (P.Pr (fun l => [v1, v2, vk] <+: l) / s / (P.Pr (fun l => [v1, v2] <+: l) / s)) *
            (P.Pr (fun l => [v1, v2] <+: l) - P.Pr (fun l => [v1, v2, vk] <+: l) -
              P.Pr (fun l => [v1, v2, vj] <+: l)) := by
      field_simp
    rw [e]; linarith [sc.hkj]
  · have h1 := c.count_j2 I sc.hAk0
    have h2 := c.count_j2'
    rw [c.pr1kj, c.pr1k2] at h1
    apply q4_cancel hs0
    have e : s * (P.Pr (fun l => [v1, vj] <+: l) / s +
        P.Pr (fun l => [v1, vj, vk] <+: l) / s / (P.Pr (fun l => [v1, vk] <+: l) / s) *
          (2 * (P.Pr (fun l => [v1, vk] <+: l) / s) - P.Pr (fun l => [v1, vj, vk] <+: l) / s -
            P.Pr (fun l => [v1, v2, vk] <+: l) / s)) =
        P.Pr (fun l => [v1, vj] <+: l) +
        P.Pr (fun l => [v1, vj, vk] <+: l) / P.Pr (fun l => [v1, vk] <+: l) *
          (2 * P.Pr (fun l => [v1, vk] <+: l) - P.Pr (fun l => [v1, vj, vk] <+: l) -
            P.Pr (fun l => [v1, v2, vk] <+: l)) := by
      field_simp
    rw [e]; linarith [sc.hj2]

theorem k5 (I : Inputs) (sc : Q4Sc P v1 v2 vj vk s) {x : α} (hx1 : x ≠ v1) (hx2 : x ≠ v2)
    (hxj : x ≠ vj) (hxk : x ≠ vk) (hkx : P.prec vk x ≤ 6141 / 20000) : False := by
  have hs0 : 0 < s := lt_of_lt_of_le (by norm_num) sc.hs
  have h := c.count_kx I hx1 hx2 hxj hxk
  have hβ1 : P.pi vk {v1} = P.Pr (fun l => [v1, vk] <+: l) / s := by
    have := c.pr1k_eq
    rw [sc.hPr1] at this
    rw [this]; field_simp
  rw [hβ1] at h
  apply sec41_k5 (c.base_of I sc)
  apply q4_cancel hs0
  have e : s * (P.Pr (fun l => [v1, vk] <+: l) / s + 2 * (P.Pr (fun l => [v1, v2, vk] <+: l) / s) +
      P.Pr (fun l => [v1, vj, vk] <+: l) / s +
      3 * (P.Pr (fun l => [v1, v2, vj] <+: l) / s) * (P.Pr (fun l => [v1, vk] <+: l) / s)) =
      P.Pr (fun l => [v1, vk] <+: l) + 2 * P.Pr (fun l => [v1, v2, vk] <+: l) +
        P.Pr (fun l => [v1, vj, vk] <+: l) +
        3 * P.Pr (fun l => [v1, v2, vj] <+: l) * (P.Pr (fun l => [v1, vk] <+: l) / s) := by
    field_simp
  rw [e]; linarith [sc.hs]

end Q4Cfg

/-! ### §4.1.6: the dual quantities in terms of prefixes of the original poset -/

theorem q4_pi_mem_zero {K : Finset α} {w : α} (h : w ∈ K) : P.pi w K = 0 := by
  unfold pi
  rw [← (P.restrict (P.S \ K)).Pr_false]
  apply Pr_congr
  intro l hl
  simp only [iff_false]
  intro hh
  have hwl : w ∈ l := List.mem_of_mem_head? hh
  have := ((P.restrict (P.S \ K)).mem_ext.1 hl).2.1 w
  rw [this] at hwl
  simp only [FP.restrict, Finset.mem_sdiff] at hwl
  exact hwl.2 h

theorem q4_dual_rho {X : Finset α} (hX : X ⊆ P.S) (a : α) :
    P.dual.rho X {a} = P.pi a (P.S \ X) := by
  unfold rho pi
  rw [Finset.sdiff_sdiff_eq_self hX]
  show (P.restrict X).dual.Pr _ = _
  rw [dual_Pr]
  apply Pr_congr
  intro l _
  simp [List.getLast?_reverse]

theorem q4_dual_lam {X : Finset α} (hX : X ⊆ P.S) (a : α) :
    P.dual.lam X a = P.pi a (P.S \ X) := q4_dual_rho hX a

theorem q4_sdiff_drop {l : List α} (hl : l ∈ P.ext) (c : ℕ) :
    P.S \ (l.drop c).toFinset = (l.take c).toFinset := by
  have hext := P.mem_ext.1 hl
  have hnd : (l.take c ++ l.drop c).Nodup := by rw [List.take_append_drop]; exact hext.1
  ext x
  simp only [Finset.mem_sdiff, List.mem_toFinset]
  constructor
  · rintro ⟨hx, hxd⟩
    have hxl : x ∈ l := (hext.2.1 x).2 hx
    rw [← List.take_append_drop c l, List.mem_append] at hxl
    exact hxl.resolve_right hxd
  · intro hxt
    refine ⟨(hext.2.1 x).1 (List.mem_of_mem_take hxt), fun hxd => ?_⟩
    exact (List.nodup_append.1 hnd).2.2 x hxt x hxd rfl

theorem q4_dual_Gam {X : Finset α} (hX : X ⊆ P.S) (a : α) :
    P.dual.Gam X a = ∑ c ∈ Finset.range P.S.card,
      P.Ex (fun l => min (P.pi a (P.S \ X)) (P.pi a (l.take c).toFinset)) := by
  unfold Gam
  rw [q4_dual_lam hX]
  show ∑ k ∈ Finset.range P.S.card, P.dual.Ex _ = _
  rw [← Finset.sum_range_reflect]
  apply Finset.sum_congr rfl
  intro k hk
  rw [Finset.mem_range] at hk
  rw [dual_Ex]
  apply Ex_congr
  intro l hl
  have hlen := (P.mem_ext.1 hl).length
  congr 1
  rw [List.take_reverse, List.toFinset_reverse, hlen, q4_dual_rho, q4_sdiff_drop hl]
  · congr 3; omega
  · intro x hx
    rw [List.mem_toFinset] at hx
    exact ((P.mem_ext.1 hl).2.1 x).1 (List.mem_of_mem_drop hx)

theorem q4_mem_take_iff_rk {l : List α} (hl : l ∈ P.ext) {x : α} (hx : x ∈ P.S) (c : ℕ) :
    x ∈ l.take c ↔ rk l x ≤ c := by
  have hxl : x ∈ l := ((P.mem_ext.1 hl).2.1 x).2 hx
  rw [List.mem_take_iff_idxOf_lt hxl]
  unfold rk; omega

theorem q4_dual_rho_sum {K : Finset α} (hK : K ⊆ P.S) (T : Finset α) :
    P.dual.rho K T = ∑ x ∈ T, P.pi x (P.S \ K) := by
  rw [Finset.sum_congr rfl (fun x _ => (q4_dual_rho hK x).symm)]
  unfold rho
  rw [s45_Pr_sum_disj (P := P.dual.restrict K) T
    (fun x l => ∃ y ∈ ({x} : Finset α), l.getLast? = some y)]
  · apply Pr_congr
    intro l _
    simp
  · intro l _ x _ y _ hx hy
    simp only [Finset.mem_singleton, exists_eq_left] at hx hy
    rw [hx] at hy
    exact Option.some.inj hy

/-- The slack of the dual at the cut left by the first `c` entries of an original extension. -/
theorem q4_dual_slack_cut {X : Finset α} (hX : X ⊆ P.S) {l : List α} (hl : l ∈ P.ext) (c : ℕ) :
    P.dual.slack X (l.drop c).toFinset =
      ∑ x ∈ P.S \ X, P.pi x (l.take c).toFinset -
      ∑ a ∈ X, max ((if a ∈ (l.take c).toFinset then 0 else P.pi a (P.S \ X)) -
        P.pi a (l.take c).toFinset) 0 := by
  have hK : (l.drop c).toFinset ⊆ P.S := by
    intro x hx
    rw [List.mem_toFinset] at hx
    exact ((P.mem_ext.1 hl).2.1 x).1 (List.mem_of_mem_drop hx)
  have hsd := q4_sdiff_drop hl c
  unfold slack
  rw [q4_dual_rho_sum hK, hsd]
  congr 1
  apply Finset.sum_congr rfl
  intro a ha
  rw [q4_dual_lam hX, q4_dual_rho hK, hsd]
  have hmem : a ∈ (l.drop c).toFinset ↔ a ∉ (l.take c).toFinset := by
    have h1 := Finset.ext_iff.1 hsd a
    rw [Finset.mem_sdiff] at h1
    have haS := hX ha
    constructor
    · intro hd ht; exact (h1.2 ht).2 hd
    · intro ht; by_contra hd; exact ht (h1.1 ⟨haS, hd⟩)
  by_cases h : a ∈ (l.take c).toFinset
  · rw [ite_eq_left h, ite_eq_right (fun hd => (hmem.1 hd) h)]
  · rw [ite_eq_right h, ite_eq_left (hmem.2 h)]

theorem q4_drop_dual_ideal {l : List α} (hl : l ∈ P.ext) (c : ℕ) :
    P.dual.IsIdeal (l.drop c).toFinset := by
  have hsd := q4_sdiff_drop hl c
  have hS : ∀ x, x ∈ (l.drop c).toFinset → x ∈ P.S := by
    intro x hx
    rw [List.mem_toFinset] at hx
    exact ((P.mem_ext.1 hl).2.1 x).1 (List.mem_of_mem_drop hx)
  have hmem : ∀ x ∈ P.S, x ∈ (l.drop c).toFinset ↔ c < rk l x := by
    intro x hx
    have h1 := Finset.ext_iff.1 hsd x
    simp only [Finset.mem_sdiff, List.mem_toFinset] at h1
    rw [q4_mem_take_iff_rk hl hx] at h1
    rw [List.mem_toFinset]
    constructor
    · intro hd
      by_contra hle
      exact (h1.2 (not_lt.1 hle)).2 hd
    · intro hlt
      by_contra hd
      have := h1.1 ⟨hx, hd⟩
      omega
  refine ⟨fun x hx => hS x hx, fun a ha z hz hza => ?_⟩
  have haS := hS a ha
  rw [hmem a haS] at ha
  rw [hmem z hz]
  have := P.rk_lt_rk hl haS hz hza
  omega

theorem q4_dual_Slk (X : Finset α) :
    P.dual.Slk X = ∑ c ∈ Finset.range P.S.card,
      P.Ex (fun l => P.dual.slack X (l.drop c).toFinset) := by
  unfold Slk
  show ∑ k ∈ Finset.range P.S.card, P.dual.Ex _ = _
  rw [← Finset.sum_range_reflect]
  apply Finset.sum_congr rfl
  intro k hk
  rw [Finset.mem_range] at hk
  rw [dual_Ex]
  apply Ex_congr
  intro l hl
  have hlen := (P.mem_ext.1 hl).length
  rw [List.take_reverse, List.toFinset_reverse, hlen]
  congr 3
  omega

theorem q4_dual_Su_le {b z : α} (hz : z ∈ P.below b) (l : List α) : P.dual.Su b l ≤ rk l z :=
  Finset.min'_le _ _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (by
    have := Finset.mem_filter.1 hz
    exact Finset.mem_filter.2 ⟨this.1, this.2⟩)))

omit [DecidableEq α] in
theorem q4_rk_ge_of_prefix [DecidableEq α] {u l : List α} {z : α} (hu : u <+: l) (hz : z ∉ u) :
    u.length + 1 ≤ rk l z := by
  obtain ⟨t, rfl⟩ := hu
  unfold rk
  rw [List.idxOf_append_of_notMem hz]
  omega

/-- The extensions starting with `12w` or `21w`, `w ∉ {j, k}`. -/
def Q4E3 (v1 v2 vj vk : α) (l : List α) : Prop :=
  ([v1, v2] <+: l ∧ ¬ [v1, v2, vj] <+: l ∧ ¬ [v1, v2, vk] <+: l) ∨
  ([v2, v1] <+: l ∧ ¬ [v2, v1, vj] <+: l ∧ ¬ [v2, v1, vk] <+: l)

theorem q4_pr_pi_le {u : List α} {x : α} (hx : x ∈ P.S) (hxu : x ∉ u) :
    P.Pr (fun l => u <+: l) * P.pi x u.toFinset ≤ P.Pr (fun l => u ++ [x] <+: l) := by
  by_cases hu : P.IsSeg u
  · exact le_of_eq (q4_Pr_app hu hx hxu).symm
  · have : P.Pr (fun l => u <+: l) = 0 := by
      rw [← P.Pr_false]
      apply Pr_congr
      intro l hl
      simp only [iff_false]
      intro h
      exact hu (P.pfx_isSeg_of_prefix hl h)
    rw [this, zero_mul]
    exact Pr_nonneg _ _

namespace Q4Cfg

variable {v1 v2 vj vk : α} (c : P.Q4Cfg v1 v2 vj vk)
include c

/-- The pointwise bound on the cuts of one extension. -/
theorem cut_pt {g : ℝ} (hg : 0 ≤ g) {l : List α} (hl : l ∈ P.ext) (cc : ℕ) :
    min g (P.pi vk (l.take cc).toFinset) ≤
      (if cc ∈ Finset.Ico (rk l v1) (rk l vk) then g else 0) -
      (if cc = 1 ∧ [v1] <+: l then g - P.pi vk {v1} else 0) -
      (if cc = 2 ∧ ([v1, v2] <+: l ∨ [v2, v1] <+: l) then g - P.pi vk {v1, v2} else 0) -
      (if cc = 2 ∧ [v1, vj] <+: l then g - P.pi vk {v1, vj} else 0) := by
  have h1k := P.rk_lt_rk hl c.s1 c.kS c.lt1k
  have hm1 := q4_mem_take_iff_rk hl c.s1 cc
  have hmk := q4_mem_take_iff_rk hl c.kS cc
  by_cases hin : cc ∈ Finset.Ico (rk l v1) (rk l vk)
  · rw [if_pos hin]
    rw [Finset.mem_Ico] at hin
    by_cases hc1 : cc = 1 ∧ [v1] <+: l
    · obtain ⟨rfl, hp⟩ := hc1
      obtain ⟨t, rfl⟩ := hp
      rw [if_pos ⟨rfl, ⟨t, rfl⟩⟩, if_neg (by omega), if_neg (by omega)]
      have : ([v1] ++ t).take 1 = [v1] := by simp
      rw [this, q4_tf1]
      have := min_le_right g (P.pi vk {v1})
      linarith
    rw [if_neg hc1]
    by_cases hc2 : cc = 2 ∧ ([v1, v2] <+: l ∨ [v2, v1] <+: l)
    · obtain ⟨rfl, hp⟩ := hc2
      have hnj : ¬ (2 = 2 ∧ [v1, vj] <+: l) := by
        rintro ⟨-, hj⟩
        rcases hp with hp | hp
        · exact c.j2.symm (by simpa using (q4_pfx_ne (i := 1) (a := v2) (b := vj) hp hj rfl rfl c.j2.symm).elim)
        · exact (q4_pfx_ne (i := 0) (a := v2) (b := v1) hp hj rfl rfl c.n12.symm).elim
      rw [if_pos ⟨rfl, hp⟩, if_neg hnj]
      have ht : (l.take 2).toFinset = {v1, v2} := by
        rcases hp with ⟨t, rfl⟩ | ⟨t, rfl⟩
        · simp
        · ext z; simp; tauto
      rw [ht]
      have := min_le_right g (P.pi vk {v1, v2})
      linarith
    rw [if_neg hc2]
    by_cases hc3 : cc = 2 ∧ [v1, vj] <+: l
    · obtain ⟨rfl, hp⟩ := hc3
      rw [if_pos ⟨rfl, hp⟩]
      have ht : (l.take 2).toFinset = {v1, vj} := by
        obtain ⟨t, rfl⟩ := hp; simp
      rw [ht]
      have := min_le_right g (P.pi vk {v1, vj})
      linarith
    rw [if_neg hc3]
    have := min_le_left g (P.pi vk (l.take cc).toFinset)
    linarith
  · rw [if_neg hin]
    rw [Finset.mem_Ico, not_and_or, not_le, not_lt] at hin
    have hz : P.pi vk (l.take cc).toFinset = 0 := by
      rcases hin with h | h
      · apply q4_pi_eq_zero
        rw [c.bk, Finset.singleton_subset_iff, List.mem_toFinset, hm1]
        omega
      · apply q4_pi_mem_zero
        rw [List.mem_toFinset, hmk]
        exact h
    rw [hz, min_eq_right hg]
    have e1 : ¬ (cc = 1 ∧ [v1] <+: l) := by
      rintro ⟨rfl, ⟨t, rfl⟩⟩
      have : rk ([v1] ++ t) v1 = 1 := by simp [rk]
      omega
    have e2 : ¬ (cc = 2 ∧ ([v1, v2] <+: l ∨ [v2, v1] <+: l)) := by
      rintro ⟨rfl, hp⟩
      have hk3 : 3 ≤ rk l vk := by
        rcases hp with ⟨t, rfl⟩ | ⟨t, rfl⟩
        · show 3 ≤ rk (v1 :: v2 :: t) vk
          rw [q4_rk_c2 c.k1.symm c.k2.symm]; have := rk_pos t vk; omega
        · show 3 ≤ rk (v2 :: v1 :: t) vk
          rw [q4_rk_c2 c.k2.symm c.k1.symm]; have := rk_pos t vk; omega
      have h12 : rk l v1 ≤ 2 := by
        rcases hp with ⟨t, rfl⟩ | ⟨t, rfl⟩
        · show rk (v1 :: v2 :: t) v1 ≤ 2; rw [q4_rk_c0]; omega
        · show rk (v2 :: v1 :: t) v1 ≤ 2; rw [q4_rk_c1 c.n12.symm]
      omega
    have e3 : ¬ (cc = 2 ∧ [v1, vj] <+: l) := by
      rintro ⟨rfl, ⟨t, rfl⟩⟩
      have hk3 : 3 ≤ rk ([v1, vj] ++ t) vk := by
        show 3 ≤ rk (v1 :: vj :: t) vk
        rw [q4_rk_c2 c.k1.symm c.njk]; have := rk_pos t vk; omega
      have : rk ([v1, vj] ++ t) v1 ≤ 2 := by
        show rk (v1 :: vj :: t) v1 ≤ 2; rw [q4_rk_c0]; omega
      omega
    rw [if_neg e1, if_neg e2, if_neg e3]
    norm_num

/-- §4.1.6: the cuts of the original extensions, with the four prefixes `1, 12, 21, 1j`. -/
theorem cut_bound {g : ℝ} (hg : 0 ≤ g) :
    ∑ cc ∈ Finset.range P.S.card, P.Ex (fun l => min g (P.pi vk (l.take cc).toFinset)) ≤
      g * (P.h vk - P.h v1 - P.Pr (fun l => [v1] <+: l) - P.Pr (fun l => [v1, v2] <+: l) -
        P.Pr (fun l => [v2, v1] <+: l) - P.Pr (fun l => [v1, vj] <+: l)) +
      P.Pr (fun l => [v1, vk] <+: l) + P.Pr (fun l => [v1, v2, vk] <+: l) +
      P.Pr (fun l => [v2, v1, vk] <+: l) + P.Pr (fun l => [v1, vj, vk] <+: l) := by
  have hn4 := c.card4
  rw [← P.Ex_sum]
  have hpt : ∀ l ∈ P.ext, ∑ cc ∈ Finset.range P.S.card, min g (P.pi vk (l.take cc).toFinset) ≤
      g * ((rk l vk : ℝ) - rk l v1) - (g - P.pi vk {v1}) * (if [v1] <+: l then 1 else 0) -
      (g - P.pi vk {v1, v2}) * ((if [v1, v2] <+: l then 1 else 0) +
        (if [v2, v1] <+: l then 1 else 0)) -
      (g - P.pi vk {v1, vj}) * (if [v1, vj] <+: l then 1 else 0) := by
    intro l hl
    have h1k := P.rk_lt_rk hl c.s1 c.kS c.lt1k
    have hkn := P.rk_le hl c.kS
    refine le_trans (Finset.sum_le_sum (fun cc _ => c.cut_pt hg hl cc)) (le_of_eq ?_)
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
      Finset.sum_ite_mem, Finset.inter_eq_right.2 (fun x hx => by
        rw [Finset.mem_Ico] at hx; rw [Finset.mem_range]; omega),
      Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
    simp only [ite_and]
    rw [Finset.sum_ite_eq' _ 1, Finset.sum_ite_eq' _ 2, Finset.sum_ite_eq' _ 2,
      if_pos (Finset.mem_range.2 (by omega)), if_pos (Finset.mem_range.2 (by omega)),
      if_pos (Finset.mem_range.2 (by omega)), Nat.cast_sub h1k.le]
    have hx : ¬ ([v1, v2] <+: l ∧ [v2, v1] <+: l) := fun h =>
      q4_pfx_ne (i := 0) (a := v1) (b := v2) h.1 h.2 rfl rfl c.n12
    by_cases h1 : [v1] <+: l <;> by_cases h2 : [v1, v2] <+: l <;>
      by_cases h3 : [v2, v1] <+: l <;> by_cases h4 : [v1, vj] <+: l <;>
      simp_all <;> ring
  calc P.Ex (fun l => ∑ cc ∈ Finset.range P.S.card, min g (P.pi vk (l.take cc).toFinset))
      ≤ P.Ex (fun l => g * ((rk l vk : ℝ) - rk l v1) -
          (g - P.pi vk {v1}) * (if [v1] <+: l then 1 else 0) -
          (g - P.pi vk {v1, v2}) * ((if [v1, v2] <+: l then 1 else 0) +
            (if [v2, v1] <+: l then 1 else 0)) -
          (g - P.pi vk {v1, vj}) * (if [v1, vj] <+: l then 1 else 0)) := P.Ex_mono hpt
    _ = _ := by
      rw [P.Ex_sub, P.Ex_sub, P.Ex_sub, P.Ex_const_mul, P.Ex_const_mul, P.Ex_const_mul,
        P.Ex_const_mul, P.Ex_add, P.Ex_sub, s45_Ex_ind, s45_Ex_ind, s45_Ex_ind, s45_Ex_ind,
        c.pr1k_eq, c.pr12k_eq, c.pr21k, c.pr12k_eq, c.pr21, c.pr1jk_eq]
      have e1 : P.Ex (fun l => (rk l vk : ℝ)) = P.h vk := rfl
      have e2 : P.Ex (fun l => (rk l v1 : ℝ)) = P.h v1 := rfl
      rw [e1, e2]
      ring

theorem cut_sum_eq {g : ℝ} {l : List α} (hl : l ∈ P.ext) :
    ∑ cc ∈ Finset.range P.S.card, ((if cc ∈ Finset.Ico (rk l v1) (rk l vk) then g else 0) -
      (if cc = 1 ∧ [v1] <+: l then g - P.pi vk {v1} else 0) -
      (if cc = 2 ∧ ([v1, v2] <+: l ∨ [v2, v1] <+: l) then g - P.pi vk {v1, v2} else 0) -
      (if cc = 2 ∧ [v1, vj] <+: l then g - P.pi vk {v1, vj} else 0)) =
    g * ((rk l vk : ℝ) - rk l v1) - (g - P.pi vk {v1}) * (if [v1] <+: l then 1 else 0) -
      (g - P.pi vk {v1, v2}) * ((if [v1, v2] <+: l then 1 else 0) +
        (if [v2, v1] <+: l then 1 else 0)) -
      (g - P.pi vk {v1, vj}) * (if [v1, vj] <+: l then 1 else 0) := by
  have hn4 := c.card4
  have h1k := P.rk_lt_rk hl c.s1 c.kS c.lt1k
  have hkn := P.rk_le hl c.kS
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
    Finset.sum_ite_mem, Finset.inter_eq_right.2 (fun x hx => by
      rw [Finset.mem_Ico] at hx; rw [Finset.mem_range]; omega),
    Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
  simp only [ite_and]
  rw [Finset.sum_ite_eq' _ 1, Finset.sum_ite_eq' _ 2, Finset.sum_ite_eq' _ 2,
    if_pos (Finset.mem_range.2 (by omega)), if_pos (Finset.mem_range.2 (by omega)),
    if_pos (Finset.mem_range.2 (by omega)), Nat.cast_sub h1k.le]
  have hx : ¬ ([v1, v2] <+: l ∧ [v2, v1] <+: l) := fun h =>
    q4_pfx_ne (i := 0) (a := v1) (b := v2) h.1 h.2 rfl rfl c.n12
  by_cases h1 : [v1] <+: l <;> by_cases h2 : [v1, v2] <+: l <;>
    by_cases h3 : [v2, v1] <+: l <;> by_cases h4 : [v1, vj] <+: l <;>
    simp_all <;> ring

/-- The cut after `12w` or `21w` (`w ∉ {j, k}`) is bounded by the first-place rate of `k`. -/
theorem cut_pt2 {g : ℝ} (hg : 0 ≤ g) {l : List α} (hl : l ∈ P.ext) (cc : ℕ) :
    min g (P.pi vk (l.take cc).toFinset) ≤
      (if cc ∈ Finset.Ico (rk l v1) (rk l vk) then g else 0) -
      (if cc = 1 ∧ [v1] <+: l then g - P.pi vk {v1} else 0) -
      (if cc = 2 ∧ ([v1, v2] <+: l ∨ [v2, v1] <+: l) then g - P.pi vk {v1, v2} else 0) -
      (if cc = 2 ∧ [v1, vj] <+: l then g - P.pi vk {v1, vj} else 0) -
      (if cc = 3 ∧ Q4E3 v1 v2 vj vk l then g - P.pi vk (l.take 3).toFinset else 0) := by
  by_cases h3 : cc = 3 ∧ Q4E3 v1 v2 vj vk l
  · obtain ⟨rfl, hE⟩ := h3
    have hr : rk l v1 ≤ 2 ∧ 4 ≤ rk l vk := by
      rcases hE with ⟨hp, -, hk⟩ | ⟨hp, -, hk⟩
      · have h1 : rk l v1 = 1 := by obtain ⟨t, rfl⟩ := hp; exact q4_rk_c0 _ _ _
        have h3 := q4_rk_ge_pfx hp (show vk ∉ [v1, v2] by simp [c.k1, c.k2])
        have h4 : rk l vk ≠ 3 := fun h => hk ((c.pfx2a hl c.kS c.k1 c.k2).2 ⟨hp, h⟩)
        simp at h3
        omega
      · have h1 : rk l v1 = 2 := by obtain ⟨t, rfl⟩ := hp; exact q4_rk_c1 c.n12.symm _
        have h3 := q4_rk_ge_pfx hp (show vk ∉ [v2, v1] by simp [c.k1, c.k2])
        have h4 : rk l vk ≠ 3 := fun h => hk ((c.pfx2a hl c.kS c.k2 c.k1).2 ⟨hp, h⟩)
        simp at h3
        omega
    rw [ite_eq_left (show 3 ∈ Finset.Ico (rk l v1) (rk l vk) by
        rw [Finset.mem_Ico]; omega),
      ite_eq_right (show ¬ (3 = 1 ∧ [v1] <+: l) from fun h => absurd h.1 (by norm_num)),
      ite_eq_right (show ¬ (3 = 2 ∧ ([v1, v2] <+: l ∨ [v2, v1] <+: l)) from
        fun h => absurd h.1 (by norm_num)),
      ite_eq_right (show ¬ (3 = 2 ∧ [v1, vj] <+: l) from fun h => absurd h.1 (by norm_num)),
      ite_eq_left (show 3 = 3 ∧ Q4E3 v1 v2 vj vk l from ⟨rfl, hE⟩)]
    have := min_le_right g (P.pi vk (l.take 3).toFinset)
    linarith
  · rw [ite_eq_right h3, sub_zero]
    exact c.cut_pt hg hl cc

theorem pr_E3 : P.Pr (Q4E3 v1 v2 vj vk) =
    2 * (P.Pr (fun l => [v1, v2] <+: l) - P.Pr (fun l => [v1, v2, vk] <+: l) -
      P.Pr (fun l => [v1, v2, vj] <+: l)) := by
  have hpart : ∀ x y : α, x ≠ vk → y ≠ vk →
      P.Pr (fun l => [x, y] <+: l ∧ ¬ [x, y, vj] <+: l ∧ ¬ [x, y, vk] <+: l) =
        P.Pr (fun l => [x, y] <+: l) - P.Pr (fun l => [x, y, vj] <+: l) -
          P.Pr (fun l => [x, y, vk] <+: l) := by
    intro x y _ _
    have e1 := P.Pr_and_add_and_not (fun l => [x, y] <+: l) (fun l => [x, y, vj] <+: l)
    have e2 := P.Pr_and_add_and_not (fun l => [x, y] <+: l ∧ ¬ [x, y, vj] <+: l)
      (fun l => [x, y, vk] <+: l)
    have e3 : P.Pr (fun l => [x, y] <+: l ∧ [x, y, vj] <+: l) =
        P.Pr (fun l => [x, y, vj] <+: l) :=
      P.Pr_congr (fun l _ => ⟨fun h => h.2, fun h =>
        ⟨(List.prefix_append [x, y] [vj]).trans h, h⟩⟩)
    have e4 : P.Pr (fun l => ([x, y] <+: l ∧ ¬ [x, y, vj] <+: l) ∧ [x, y, vk] <+: l) =
        P.Pr (fun l => [x, y, vk] <+: l) :=
      P.Pr_congr (fun l _ => ⟨fun h => h.2, fun h => ⟨⟨(List.prefix_append [x, y] [vk]).trans h,
        fun h' => q4_pfx_ne (i := 2) h h' rfl rfl c.njk.symm⟩, h⟩⟩)
    have e5 : P.Pr (fun l => ([x, y] <+: l ∧ ¬ [x, y, vj] <+: l) ∧ ¬ [x, y, vk] <+: l) =
        P.Pr (fun l => [x, y] <+: l ∧ ¬ [x, y, vj] <+: l ∧ ¬ [x, y, vk] <+: l) :=
      P.Pr_congr (fun l _ => and_assoc)
    linarith
  unfold Q4E3
  rw [P.Pr_or (fun l _ h => q4_pfx_ne (i := 0) h.1.1 h.2.1 rfl rfl c.n12),
    hpart v1 v2 c.k1.symm c.k2.symm, hpart v2 v1 c.k2.symm c.k1.symm, c.pr21, c.pr21j, c.pr21k]
  ring

/-- The cut `12w/21w` part of `Γ_0`: at most the masses of `12wk`, `21wk`. -/
theorem ex_E3_le : P.Ex (fun l => if Q4E3 v1 v2 vj vk l then P.pi vk (l.take 3).toFinset else 0) ≤
    ∑ w ∈ (P.S \ {v1, v2, vk}).erase vj, P.Pr (fun l => [v1, v2, w, vk] <+: l) +
      ∑ w ∈ (P.S \ {v2, v1, vk}).erase vj, P.Pr (fun l => [v2, v1, w, vk] <+: l) := by
  have hpt : ∀ l ∈ P.ext, (if Q4E3 v1 v2 vj vk l then P.pi vk (l.take 3).toFinset else 0) ≤
      ∑ w ∈ (P.S \ {v1, v2, vk}).erase vj,
        P.pi vk {v1, v2, w} * (if [v1, v2, w] <+: l then (1:ℝ) else 0) +
      ∑ w ∈ (P.S \ {v2, v1, vk}).erase vj,
        P.pi vk {v2, v1, w} * (if [v2, v1, w] <+: l then (1:ℝ) else 0) := by
    intro l hl
    have hnn : ∀ (x y w : α), 0 ≤ P.pi vk {x, y, w} * (if [x, y, w] <+: l then (1:ℝ) else 0) :=
      fun x y w => mul_nonneg (s45_pi_nonneg _ _) (by split_ifs <;> norm_num)
    have hS1 := Finset.sum_nonneg (fun w (_ : w ∈ (P.S \ {v1, v2, vk}).erase vj) => hnn v1 v2 w)
    have hS2 := Finset.sum_nonneg (fun w (_ : w ∈ (P.S \ {v2, v1, vk}).erase vj) => hnn v2 v1 w)
    by_cases hE : Q4E3 v1 v2 vj vk l
    · rw [ite_eq_left hE]
      have key : ∀ x y : α, [x, y] <+: l → ¬ [x, y, vj] <+: l → ¬ [x, y, vk] <+: l →
          ∃ w ∈ (P.S \ {x, y, vk}).erase vj, [x, y, w] <+: l ∧
            (l.take 3).toFinset = {x, y, w} := by
        intro x y hp hj hk
        obtain ⟨t, rfl⟩ := hp
        have hnd := (P.mem_ext.1 hl).1
        rcases t with _ | ⟨w, t⟩
        · have h2 := (P.mem_ext.1 hl).length
          have := c.card4
          simp only [List.append_nil, List.length_cons, List.length_nil] at h2
          omega
        · have hwS : w ∈ P.S := ((P.mem_ext.1 hl).2.1 w).1 (by simp)
          simp only [List.cons_append, List.nil_append, List.nodup_cons, List.mem_cons,
            not_or] at hnd
          refine ⟨w, ?_, ⟨t, rfl⟩, by simp⟩
          simp only [Finset.mem_erase, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton,
            not_or]
          refine ⟨fun h => hj ⟨t, by rw [h]; rfl⟩, hwS, fun h => hnd.1.2.1 h.symm,
            fun h => hnd.2.1.1 h.symm, fun h => hk ⟨t, by rw [h]; rfl⟩⟩
      rcases hE with ⟨hp, hj, hk⟩ | ⟨hp, hj, hk⟩
      · obtain ⟨w, hw, hpw, ht⟩ := key v1 v2 hp hj hk
        rw [ht]
        have := Finset.single_le_sum (f := fun w => P.pi vk {v1, v2, w} *
          (if [v1, v2, w] <+: l then (1:ℝ) else 0)) (fun w _ => hnn v1 v2 w) hw
        simp only [ite_eq_left hpw, mul_one] at this
        linarith
      · obtain ⟨w, hw, hpw, ht⟩ := key v2 v1 hp hj hk
        rw [ht]
        have := Finset.single_le_sum (f := fun w => P.pi vk {v2, v1, w} *
          (if [v2, v1, w] <+: l then (1:ℝ) else 0)) (fun w _ => hnn v2 v1 w) hw
        simp only [ite_eq_left hpw, mul_one] at this
        linarith
    · rw [ite_eq_right hE]
      linarith
  refine (P.Ex_mono hpt).trans ?_
  rw [P.Ex_add, P.Ex_sum, P.Ex_sum]
  simp only [P.Ex_const_mul, s45_Ex_ind]
  have hle : ∀ x y w : α, w ≠ vk → x ≠ vk → y ≠ vk →
      P.pi vk {x, y, w} * P.Pr (fun l => [x, y, w] <+: l) ≤ P.Pr (fun l => [x, y, w, vk] <+: l) := by
    intro x y w hw hx hy
    have := q4_pr_pi_le (P := P) (u := [x, y, w]) c.kS (by simp [hx.symm, hy.symm, hw.symm])
    rw [q4_tf3] at this
    simpa [mul_comm] using this
  apply add_le_add
  · apply Finset.sum_le_sum
    intro w hw
    exact hle v1 v2 w (by simp at hw; tauto) c.k1.symm c.k2.symm
  · apply Finset.sum_le_sum
    intro w hw
    exact hle v2 v1 w (by simp at hw; tauto) c.k2.symm c.k1.symm

/-- The prefixes `12wk`, `21wk` (`w ∉ {j, k}`), `1k`, `12k`, `21k` are disjoint and put `k` before
`j`. -/
theorem kj_count :
    ∑ w ∈ (P.S \ {v1, v2, vk}).erase vj, P.Pr (fun l => [v1, v2, w, vk] <+: l) +
      ∑ w ∈ (P.S \ {v2, v1, vk}).erase vj, P.Pr (fun l => [v2, v1, w, vk] <+: l) +
      P.Pr (fun l => [v1, vk] <+: l) + P.Pr (fun l => [v1, v2, vk] <+: l) +
      P.Pr (fun l => [v2, v1, vk] <+: l) ≤ P.prec vk vj := by
  have ne := fun {u u' l : List α} (hu : u <+: l) (hu' : u' <+: l) (i : ℕ) (a b : α)
    (ha : u[i]? = some a) (hb : u'[i]? = some b) (hab : a ≠ b) => q4_pfx_ne hu hu' ha hb hab
  rw [s45_Pr_sum_disj _ (fun w l => [v1, v2, w, vk] <+: l) (fun l _ w _ w' _ h h' => by
      by_contra hne; exact ne h h' 2 w w' rfl rfl hne),
    s45_Pr_sum_disj _ (fun w l => [v2, v1, w, vk] <+: l) (fun l _ w _ w' _ h h' => by
      by_contra hne; exact ne h h' 2 w w' rfl rfl hne)]
  have hwk : ∀ {x y : α}, ∀ w ∈ (P.S \ {x, y, vk}).erase vj, w ≠ vk := by
    intro x y w hw; simp only [Finset.mem_erase, Finset.mem_sdiff, Finset.mem_insert,
      Finset.mem_singleton, not_or] at hw; exact hw.2.2.2.2
  have hwj : ∀ {x y : α}, ∀ w ∈ (P.S \ {x, y, vk}).erase vj, w ≠ vj := by
    intro x y w hw; exact (Finset.mem_erase.1 hw).1
  have u1 := P.Pr_or (E := fun l => [v1, v2, vk] <+: l) (F := fun l => [v2, v1, vk] <+: l)
    (fun l _ h => ne h.1 h.2 0 v1 v2 rfl rfl c.n12)
  have u2 := P.Pr_or (E := fun l => [v1, vk] <+: l)
    (F := fun l => [v1, v2, vk] <+: l ∨ [v2, v1, vk] <+: l) (fun l _ h => by
      rcases h.2 with h2 | h2
      · exact ne h.1 h2 1 vk v2 rfl rfl c.k2
      · exact ne h.1 h2 0 v1 v2 rfl rfl c.n12)
  have u3 := P.Pr_or (E := fun l => ∃ w ∈ (P.S \ {v2, v1, vk}).erase vj, [v2, v1, w, vk] <+: l)
    (F := fun l => [v1, vk] <+: l ∨ ([v1, v2, vk] <+: l ∨ [v2, v1, vk] <+: l)) (fun l _ h => by
      obtain ⟨⟨w, hw, h1⟩, h2⟩ := h
      rcases h2 with h2 | h2 | h2
      · exact ne h1 h2 0 v2 v1 rfl rfl c.n12.symm
      · exact ne h1 h2 0 v2 v1 rfl rfl c.n12.symm
      · exact ne h1 h2 2 w vk rfl rfl (hwk w hw))
  have u4 := P.Pr_or (E := fun l => ∃ w ∈ (P.S \ {v1, v2, vk}).erase vj, [v1, v2, w, vk] <+: l)
    (F := fun l => (∃ w ∈ (P.S \ {v2, v1, vk}).erase vj, [v2, v1, w, vk] <+: l) ∨
      ([v1, vk] <+: l ∨ ([v1, v2, vk] <+: l ∨ [v2, v1, vk] <+: l))) (fun l _ h => by
      obtain ⟨⟨w, hw, h1⟩, h2⟩ := h
      rcases h2 with ⟨w', hw', h2⟩ | h2 | h2 | h2
      · exact ne h1 h2 0 v1 v2 rfl rfl c.n12
      · exact ne h1 h2 1 v2 vk rfl rfl c.k2.symm
      · exact ne h1 h2 2 w vk rfl rfl (hwk w hw)
      · exact ne h1 h2 0 v1 v2 rfl rfl c.n12)
  have u5 : P.Pr (fun l => (∃ w ∈ (P.S \ {v1, v2, vk}).erase vj, [v1, v2, w, vk] <+: l) ∨
      ((∃ w ∈ (P.S \ {v2, v1, vk}).erase vj, [v2, v1, w, vk] <+: l) ∨
      ([v1, vk] <+: l ∨ ([v1, v2, vk] <+: l ∨ [v2, v1, vk] <+: l)))) ≤ P.prec vk vj := by
    unfold prec
    apply P.Pr_mono
    intro l hl h
    rcases h with ⟨w, hw, h1⟩ | ⟨w, hw, h1⟩ | h1 | h1 | h1
    · exact q4_rk_lt_of_prefix h1 (by simp) (by simp [c.j1, c.j2, Ne.symm (hwj w hw), c.njk])
    · exact q4_rk_lt_of_prefix h1 (by simp) (by simp [c.j1, c.j2, Ne.symm (hwj w hw), c.njk])
    · exact q4_rk_lt_of_prefix h1 (by simp) (by simp [c.j1, c.njk])
    · exact q4_rk_lt_of_prefix h1 (by simp) (by simp [c.j1, c.j2, c.njk])
    · exact q4_rk_lt_of_prefix h1 (by simp) (by simp [c.j1, c.j2, c.njk])
  linarith

/-- §4.1.6: the cuts of the original extensions, with the four prefixes `1, 12, 21, 1j` and the
cut after `12w, 21w`. -/
theorem cut_bound2 {g : ℝ} (hg : 0 ≤ g) :
    ∑ cc ∈ Finset.range P.S.card, P.Ex (fun l => min g (P.pi vk (l.take cc).toFinset)) ≤
      g * (P.h vk - P.h v1 - P.Pr (fun l => [v1] <+: l) - P.Pr (fun l => [v1, v2] <+: l) -
        P.Pr (fun l => [v2, v1] <+: l) - P.Pr (fun l => [v1, vj] <+: l) -
        P.Pr (Q4E3 v1 v2 vj vk)) +
      P.Pr (fun l => [v1, vk] <+: l) + P.Pr (fun l => [v1, v2, vk] <+: l) +
      P.Pr (fun l => [v2, v1, vk] <+: l) + P.Pr (fun l => [v1, vj, vk] <+: l) +
      P.Ex (fun l => if Q4E3 v1 v2 vj vk l then P.pi vk (l.take 3).toFinset else 0) := by
  have hn4 := c.card4
  rw [← P.Ex_sum]
  have hpt : ∀ l ∈ P.ext, ∑ cc ∈ Finset.range P.S.card, min g (P.pi vk (l.take cc).toFinset) ≤
      (g * ((rk l vk : ℝ) - rk l v1) - (g - P.pi vk {v1}) * (if [v1] <+: l then 1 else 0) -
      (g - P.pi vk {v1, v2}) * ((if [v1, v2] <+: l then 1 else 0) +
        (if [v2, v1] <+: l then 1 else 0)) -
      (g - P.pi vk {v1, vj}) * (if [v1, vj] <+: l then 1 else 0)) -
      (g * (if Q4E3 v1 v2 vj vk l then (1:ℝ) else 0) -
        (if Q4E3 v1 v2 vj vk l then P.pi vk (l.take 3).toFinset else 0)) := by
    intro l hl
    refine le_trans (Finset.sum_le_sum (fun cc _ => c.cut_pt2 hg hl cc)) (le_of_eq ?_)
    rw [Finset.sum_sub_distrib, c.cut_sum_eq hl]
    congr 1
    simp only [ite_and]
    rw [Finset.sum_ite_eq' _ 3, if_pos (Finset.mem_range.2 (by omega))]
    split_ifs <;> ring
  have hold : P.Ex (fun l => g * ((rk l vk : ℝ) - rk l v1) -
      (g - P.pi vk {v1}) * (if [v1] <+: l then 1 else 0) -
      (g - P.pi vk {v1, v2}) * ((if [v1, v2] <+: l then 1 else 0) +
        (if [v2, v1] <+: l then 1 else 0)) -
      (g - P.pi vk {v1, vj}) * (if [v1, vj] <+: l then 1 else 0)) =
      g * (P.h vk - P.h v1 - P.Pr (fun l => [v1] <+: l) - P.Pr (fun l => [v1, v2] <+: l) -
        P.Pr (fun l => [v2, v1] <+: l) - P.Pr (fun l => [v1, vj] <+: l)) +
      P.Pr (fun l => [v1, vk] <+: l) + P.Pr (fun l => [v1, v2, vk] <+: l) +
      P.Pr (fun l => [v2, v1, vk] <+: l) + P.Pr (fun l => [v1, vj, vk] <+: l) := by
    rw [P.Ex_sub, P.Ex_sub, P.Ex_sub, P.Ex_const_mul, P.Ex_const_mul, P.Ex_const_mul,
      P.Ex_const_mul, P.Ex_add, P.Ex_sub, s45_Ex_ind, s45_Ex_ind, s45_Ex_ind, s45_Ex_ind,
      c.pr1k_eq, c.pr12k_eq, c.pr21k, c.pr12k_eq, c.pr21, c.pr1jk_eq]
    have e1 : P.Ex (fun l => (rk l vk : ℝ)) = P.h vk := rfl
    have e2 : P.Ex (fun l => (rk l v1 : ℝ)) = P.h v1 := rfl
    rw [e1, e2]
    ring
  refine (P.Ex_mono hpt).trans (le_of_eq ?_)
  rw [P.Ex_sub _ (fun l => g * (if Q4E3 v1 v2 vj vk l then (1:ℝ) else 0) -
      (if Q4E3 v1 v2 vj vk l then P.pi vk (l.take 3).toFinset else 0)), hold,
    P.Ex_sub (fun l => g * (if Q4E3 v1 v2 vj vk l then (1:ℝ) else 0)), P.Ex_const_mul,
    s45_Ex_ind]
  ring


/-- `g = ha/δ`: swapping `12jk` and `12kj`. -/
theorem g_eq : P.Pr (fun l => [v1, v2, vj] <+: l) * P.pi vk {v1, v2, vj} =
    P.Pr (fun l => [v1, v2, vk] <+: l) * P.pi vj {v1, v2, vk} := by
  have hkj : vk ∉ [v1, v2, vj] := by simp [c.k1, c.k2, c.njk.symm]
  have hjk : vj ∉ [v1, v2, vk] := by simp [c.j1, c.j2, c.njk]
  have e1 := q4_Pr_app c.seg12j c.kS hkj
  have e2 := q4_Pr_app c.seg12k c.jS hjk
  rw [q4_tf3] at e1 e2
  simp only [List.cons_append, List.nil_append] at e1 e2
  rw [← e1, ← e2]
  have hs1 : P.IsSeg [v1, v2, vj, vk] := by
    have := q4_seg_snoc c.seg12j c.kS hkj (B := {v1}) (by rw [c.bk]) (by simp)
    simpa using this
  have hs2 : P.IsSeg [v1, v2, vk, vj] := by
    have := q4_seg_snoc c.seg12k c.jS hjk (B := {v1}) (by rw [c.bj]) (by simp)
    simpa using this
  exact P.Pr_prefix_eq hs1 hs2 (by ext z; simp; tauto)

variable {s : ℝ}

/-! #### §4.1.6: the slack `𝒮` of the dual, at the cuts `14`, `134/143`, `124/142/214` -/

theorem lam_sum {X : Finset α} (hX : X ⊆ P.S) (hSX : P.S \ X = {v1, v2, vj}) :
    ∑ a ∈ X, P.pi a {v1, v2, vj} = 1 := by
  have hXe : X = P.S \ {v1, v2, vj} := by rw [← hSX, Finset.sdiff_sdiff_eq_self hX]
  rw [hXe]
  apply q4_pi_sum_eq_one
  exact ⟨vk, by simp [c.kS, c.k1, c.k2, Ne.symm c.njk]⟩

theorem k_mem_X {X : Finset α} (hX : X ⊆ P.S) (hSX : P.S \ X = {v1, v2, vj}) : vk ∈ X := by
  have hXe : X = P.S \ {v1, v2, vj} := by rw [← hSX, Finset.sdiff_sdiff_eq_self hX]
  rw [hXe]
  simp [c.kS, c.k1, c.k2, Ne.symm c.njk]

/-- The second sum of the slack at a cut `J ∋ k`. -/
theorem max_sum_le {X : Finset α} (hX : X ⊆ P.S) (hSX : P.S \ X = {v1, v2, vj}) {J : Finset α}
    (hkJ : vk ∈ J) (W : Finset α) (hWX : W ⊆ X) (hWJ : ∀ a ∈ W, a ∉ J) (b : α → ℝ)
    (hbl : ∀ a ∈ W, b a ≤ P.pi a {v1, v2, vj}) (hbJ : ∀ a ∈ W, b a ≤ P.pi a J) :
    ∑ a ∈ X, max ((if a ∈ J then 0 else P.pi a {v1, v2, vj}) - P.pi a J) 0 ≤
      1 - P.pi vk {v1, v2, vj} - ∑ a ∈ W, b a := by
  have hkX := c.k_mem_X hX hSX
  have hpt : ∀ a ∈ X, max ((if a ∈ J then 0 else P.pi a {v1, v2, vj}) - P.pi a J) 0 ≤
      (P.pi a {v1, v2, vj} - (if a ∈ J then P.pi a {v1, v2, vj} else 0)) -
        (if a ∈ W then b a else 0) := by
    intro a _
    have hπ := s45_pi_nonneg (P := P) a J
    have hlm := s45_pi_nonneg (P := P) a {v1, v2, vj}
    by_cases hW : a ∈ W
    · have haJ := hWJ a hW
      rw [ite_eq_right haJ, ite_eq_right haJ, ite_eq_left hW]
      have := hbl a hW
      have := hbJ a hW
      apply max_le <;> linarith
    · rw [ite_eq_right hW]
      by_cases haJ : a ∈ J
      · rw [ite_eq_left haJ, ite_eq_left haJ]; apply max_le <;> linarith
      · rw [ite_eq_right haJ, ite_eq_right haJ]; apply max_le <;> linarith
  refine (Finset.sum_le_sum hpt).trans ?_
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, c.lam_sum hX hSX, Finset.sum_ite_mem X W b,
    Finset.inter_eq_right.2 hWX]
  have hk : P.pi vk {v1, v2, vj} ≤ ∑ a ∈ X, (if a ∈ J then P.pi a {v1, v2, vj} else 0) := by
    have := Finset.single_le_sum (f := fun a => if a ∈ J then P.pi a {v1, v2, vj} else 0)
      (fun a _ => by split_ifs <;> simp [s45_pi_nonneg]) hkX
    simpa [hkJ] using this
  linarith

/-- The slack at a cut `J ∋ k`: at least `∑_{x ∈ {1,2,j}} π_x(J) - (1 - g)`. -/
theorem slack_ge {X : Finset α} (hX : X ⊆ P.S) (hSX : P.S \ X = {v1, v2, vj}) {l : List α}
    (hl : l ∈ P.ext) {cc : ℕ} {J : Finset α} (hJ : (l.take cc).toFinset = J) (hkJ : vk ∈ J) :
    P.pi v1 J + P.pi v2 J + P.pi vj J - (1 - P.pi vk {v1, v2, vj}) ≤
      P.dual.slack X (l.drop cc).toFinset := by
  rw [q4_dual_slack_cut hX hl, hJ, hSX]
  have h := c.max_sum_le hX hSX hkJ ∅ (Finset.empty_subset _) (by simp) (fun _ => 0)
    (by simp) (by simp)
  rw [Finset.sum_empty, sub_zero] at h
  rw [Finset.sum_insert (by simp [c.n12, c.j1.symm]), Finset.sum_insert (by simp [c.j2.symm]),
    Finset.sum_singleton]
  linarith

/-- The slack at the cut `{1,2,k}`: at least `a + g - h - δ`. -/
theorem slack_ge_12k (I : Inputs) {X : Finset α} (hX : X ⊆ P.S) (hSX : P.S \ X = {v1, v2, vj})
    {l : List α} (hl : l ∈ P.ext) {cc : ℕ} (hJ : (l.take cc).toFinset = {v1, v2, vk}) :
    P.pi vj {v1, v2, vk} + P.pi vk {v1, v2, vj} - P.pi vk {v1, v2} - P.pi vj {v1, v2} ≤
      P.dual.slack X (l.drop cc).toFinset := by
  have hXe : X = P.S \ {v1, v2, vj} := by rw [← hSX, Finset.sdiff_sdiff_eq_self hX]
  rw [q4_dual_slack_cut hX hl, hJ, hSX]
  have h := c.max_sum_le hX hSX (J := {v1, v2, vk}) (by simp) (Q4X P v1 v2 vj vk)
    (by
      intro x hx
      obtain ⟨hxS, hx1, hx2, hxj, -, -⟩ := c.mem_X.1 hx
      rw [hXe]; simp [hxS, hx1, hx2, hxj])
    (by
      intro x hx
      obtain ⟨-, hx1, hx2, -, hxk, -⟩ := c.mem_X.1 hx
      simp [hx1, hx2, hxk])
    (fun x => P.pi x {v1, v2})
    (by
      intro x hx
      obtain ⟨hxS, hx1, hx2, hxj, -, hxb⟩ := c.mem_X.1 hx
      exact (I.bc152 P {v1, v2} _ x c.id12 c.id12j (by intro y; simp; tauto) hxS
        (by simp [hx1, hx2, hxj]) hxb).1)
    (by
      intro x hx
      obtain ⟨hxS, hx1, hx2, -, hxk, hxb⟩ := c.mem_X.1 hx
      exact (I.bc152 P {v1, v2} _ x c.id12 c.id12k (by intro y; simp; tauto) hxS
        (by simp [hx1, hx2, hxk]) hxb).1)
  have hX12 := c.sum_X12
  rw [Finset.sum_insert (by simp [c.n12, c.j1.symm]), Finset.sum_insert (by simp [c.j2.symm]),
    Finset.sum_singleton, q4_pi_mem_zero (K := {v1, v2, vk}) (w := v1) (by simp),
    q4_pi_mem_zero (K := {v1, v2, vk}) (w := v2) (by simp)]
  linarith

theorem take2_of {l : List α} {x y : α} (h : [x, y] <+: l) : (l.take 2).toFinset = {x, y} := by
  obtain ⟨t, rfl⟩ := h; simp

theorem take3_of {l : List α} {x y z : α} (h : [x, y, z] <+: l) :
    (l.take 3).toFinset = {x, y, z} := by
  obtain ⟨t, rfl⟩ := h; simp

/-- The pointwise bound on the slacks of one extension. -/
theorem slack_pt (I : Inputs) {X : Finset α} (hX : X ⊆ P.S) (hSX : P.S \ X = {v1, v2, vj})
    (hXd : P.dual.IsIdeal X) {l : List α} (hl : l ∈ P.ext) :
    (P.pi v2 {v1, vk} + P.pi vj {v1, vk} - (1 - P.pi vk {v1, v2, vj})) *
        (if [v1, vk] <+: l then (1:ℝ) else 0) +
      (P.pi v2 {v1, vj, vk} - (1 - P.pi vk {v1, v2, vj})) *
        ((if [v1, vj, vk] <+: l then (1:ℝ) else 0) + (if [v1, vk, vj] <+: l then (1:ℝ) else 0)) +
      (P.pi vj {v1, v2, vk} + P.pi vk {v1, v2, vj} - P.pi vk {v1, v2} - P.pi vj {v1, v2}) *
        ((if [v1, v2, vk] <+: l then (1:ℝ) else 0) + (if [v1, vk, v2] <+: l then (1:ℝ) else 0) +
          (if [v2, v1, vk] <+: l then (1:ℝ) else 0)) ≤
    ∑ cc ∈ Finset.range P.S.card, P.dual.slack X (l.drop cc).toFinset := by
  have hn4 := c.card4
  have hXne : X.Nonempty := ⟨vk, c.k_mem_X hX hSX⟩
  have hnn : ∀ cc, 0 ≤ P.dual.slack X (l.drop cc).toFinset := fun cc =>
    P.dual.slack_nonneg I hXd hXne (q4_drop_dual_ideal hl cc)
  have h23 : P.dual.slack X (l.drop 2).toFinset + P.dual.slack X (l.drop 3).toFinset ≤
      ∑ cc ∈ Finset.range P.S.card, P.dual.slack X (l.drop cc).toFinset := by
    rw [← Finset.sum_pair (f := fun cc => P.dual.slack X (l.drop cc).toFinset)
      (show (2:ℕ) ≠ 3 by norm_num)]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rw [Finset.mem_range]; omega
    · intro i _ _; exact hnn i
  -- the cut after two entries
  have hA : (P.pi v2 {v1, vk} + P.pi vj {v1, vk} - (1 - P.pi vk {v1, v2, vj})) *
      (if [v1, vk] <+: l then (1:ℝ) else 0) ≤ P.dual.slack X (l.drop 2).toFinset := by
    by_cases h : [v1, vk] <+: l
    · rw [ite_eq_left h, mul_one]
      have h1 := c.slack_ge hX hSX hl (c.take2_of h) (by simp)
      rw [q4_pi_mem_zero (K := {v1, vk}) (w := v1) (by simp)] at h1
      have := hnn 2
      linarith
    · rw [ite_eq_right h, mul_zero]; exact hnn 2
  -- the cut after three entries
  have hB : (P.pi v2 {v1, vj, vk} - (1 - P.pi vk {v1, v2, vj})) *
        ((if [v1, vj, vk] <+: l then (1:ℝ) else 0) + (if [v1, vk, vj] <+: l then (1:ℝ) else 0)) +
      (P.pi vj {v1, v2, vk} + P.pi vk {v1, v2, vj} - P.pi vk {v1, v2} - P.pi vj {v1, v2}) *
        ((if [v1, v2, vk] <+: l then (1:ℝ) else 0) + (if [v1, vk, v2] <+: l then (1:ℝ) else 0) +
          (if [v2, v1, vk] <+: l then (1:ℝ) else 0)) ≤ P.dual.slack X (l.drop 3).toFinset := by
    have h3 := hnn 3
    have ne := fun {u u' : List α} (hu : u <+: l) (hu' : u' <+: l) (i : ℕ) (a b : α)
      (ha : u[i]? = some a) (hb : u'[i]? = some b) (hab : a ≠ b) =>
      q4_pfx_ne hu hu' ha hb hab
    by_cases h1 : [v1, vj, vk] <+: l
    · have e2 : ¬ [v1, vk, vj] <+: l := fun h => ne h1 h 1 vj vk rfl rfl c.njk
      have e3 : ¬ [v1, v2, vk] <+: l := fun h => ne h1 h 1 vj v2 rfl rfl c.j2
      have e4 : ¬ [v1, vk, v2] <+: l := fun h => ne h1 h 1 vj vk rfl rfl c.njk
      have e5 : ¬ [v2, v1, vk] <+: l := fun h => ne h1 h 0 v1 v2 rfl rfl c.n12
      rw [ite_eq_left h1, ite_eq_right e2, ite_eq_right e3, ite_eq_right e4, ite_eq_right e5]
      have h := c.slack_ge hX hSX hl (c.take3_of h1) (by simp)
      rw [q4_pi_mem_zero (K := {v1, vj, vk}) (w := v1) (by simp),
        q4_pi_mem_zero (K := {v1, vj, vk}) (w := vj) (by simp)] at h
      linarith
    by_cases h2 : [v1, vk, vj] <+: l
    · have e3 : ¬ [v1, v2, vk] <+: l := fun h => ne h2 h 1 vk v2 rfl rfl c.k2
      have e4 : ¬ [v1, vk, v2] <+: l := fun h => ne h2 h 2 vj v2 rfl rfl c.j2
      have e5 : ¬ [v2, v1, vk] <+: l := fun h => ne h2 h 0 v1 v2 rfl rfl c.n12
      rw [ite_eq_right h1, ite_eq_left h2, ite_eq_right e3, ite_eq_right e4, ite_eq_right e5]
      have ht : (l.take 3).toFinset = {v1, vj, vk} := by
        rw [c.take3_of h2]; ext z; simp; tauto
      have h := c.slack_ge hX hSX hl ht (by simp)
      rw [q4_pi_mem_zero (K := {v1, vj, vk}) (w := v1) (by simp),
        q4_pi_mem_zero (K := {v1, vj, vk}) (w := vj) (by simp)] at h
      linarith
    rw [ite_eq_right h1, ite_eq_right h2]
    by_cases h3' : [v1, v2, vk] <+: l
    · have e4 : ¬ [v1, vk, v2] <+: l := fun h => ne h3' h 1 v2 vk rfl rfl c.k2.symm
      have e5 : ¬ [v2, v1, vk] <+: l := fun h => ne h3' h 0 v1 v2 rfl rfl c.n12
      rw [ite_eq_left h3', ite_eq_right e4, ite_eq_right e5]
      have h := c.slack_ge_12k I hX hSX hl (c.take3_of h3')
      linarith
    by_cases h4 : [v1, vk, v2] <+: l
    · have e5 : ¬ [v2, v1, vk] <+: l := fun h => ne h4 h 0 v1 v2 rfl rfl c.n12
      rw [ite_eq_right h3', ite_eq_left h4, ite_eq_right e5]
      have ht : (l.take 3).toFinset = {v1, v2, vk} := by
        rw [c.take3_of h4]; ext z; simp; tauto
      have h := c.slack_ge_12k I hX hSX hl ht
      linarith
    by_cases h5 : [v2, v1, vk] <+: l
    · rw [ite_eq_right h3', ite_eq_right h4, ite_eq_left h5]
      have ht : (l.take 3).toFinset = {v1, v2, vk} := by
        rw [c.take3_of h5]; ext z; simp; tauto
      have h := c.slack_ge_12k I hX hSX hl ht
      linarith
    rw [ite_eq_right h3', ite_eq_right h4, ite_eq_right h5]
    linarith
  linarith

/-- §4.1.6: `𝒮 ≥ C + F - (1-g)β + 2(Ca - (1-g)F) + 3C(a + g - h - δ)` (unnormalized). -/
theorem slk_lb (I : Inputs) {X : Finset α} (hX : X ⊆ P.S) (hSX : P.S \ X = {v1, v2, vj})
    (hXd : P.dual.IsIdeal X) :
    (P.Pr (fun l => [v1, v2, vk] <+: l) + P.Pr (fun l => [v1, vj, vk] <+: l) -
        (1 - P.pi vk {v1, v2, vj}) * P.Pr (fun l => [v1, vk] <+: l)) +
      2 * (P.Pr (fun l => [v1, vj, vk, v2] <+: l) -
        (1 - P.pi vk {v1, v2, vj}) * P.Pr (fun l => [v1, vj, vk] <+: l)) +
      3 * P.Pr (fun l => [v1, v2, vk] <+: l) *
        (P.pi vj {v1, v2, vk} + P.pi vk {v1, v2, vj} - P.pi vk {v1, v2} - P.pi vj {v1, v2}) ≤
    P.dual.Slk X := by
  rw [q4_dual_Slk, ← P.Ex_sum]
  refine le_trans (le_of_eq ?_) (P.Ex_mono (fun l hl => c.slack_pt I hX hSX hXd hl))
  rw [P.Ex_add, P.Ex_add, P.Ex_const_mul, P.Ex_const_mul, P.Ex_const_mul, P.Ex_add, P.Ex_add,
    P.Ex_add, s45_Ex_ind, s45_Ex_ind, s45_Ex_ind, s45_Ex_ind, s45_Ex_ind, s45_Ex_ind]
  have e1 := q4_Pr_app c.seg1k c.s2 (by simp [c.n12.symm, c.k2.symm])
  have e2 := q4_Pr_app c.seg1k c.jS (by simp [c.j1, c.njk])
  have e3 := q4_Pr_app c.seg1jk c.s2 (by simp [c.n12.symm, c.j2.symm, c.k2.symm])
  simp only [List.cons_append, List.nil_append, q4_tf2, q4_tf3] at e1 e2 e3
  rw [c.pr1k2] at e1
  rw [c.pr1kj] at e2
  rw [c.pr1kj, c.pr1k2, c.pr21k]
  linear_combination e1 + e2 + 2 * e3

theorem pr1jk2_eq : P.Pr (fun l => [v1, vj, vk, v2] <+: l) =
    P.Pr (fun l => [v1, v2, vk] <+: l) * P.pi vj {v1, v2, vk} := by
  have hjk : vj ∉ [v1, v2, vk] := by simp [c.j1, c.j2, c.njk]
  have e := q4_Pr_app c.seg12k c.jS hjk
  rw [q4_tf3] at e
  simp only [List.cons_append, List.nil_append] at e
  rw [← e]
  have hs1 : P.IsSeg [v1, vj, vk, v2] := by
    have := q4_seg_snoc c.seg1jk c.s2 (by simp [c.n12.symm, c.j2.symm, c.k2.symm]) (B := ∅)
      (by rw [c.b2]) (by simp)
    simpa using this
  have hs2 : P.IsSeg [v1, v2, vk, vj] := by
    have := q4_seg_snoc c.seg12k c.jS hjk (B := {v1}) (by rw [c.bj]) (by simp)
    simpa using this
  exact P.Pr_prefix_eq hs1 hs2 (by ext z; simp; tauto)

theorem sumV_eq : ∑ w ∈ Q4V P v1 v2 vj vk, P.Pr (fun l => [v1, vj, vk, w] <+: l) =
    P.Pr (fun l => [v1, vj, vk] <+: l) * ∑ w ∈ Q4V P v1 v2 vj vk, P.pi w {v1, vj, vk} := by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro w hw
  obtain ⟨hwS, hw1, hw2, hwj, hwk, -⟩ := c.mem_V.1 hw
  have e := q4_Pr_app c.seg1jk hwS (by simp [hw1, hwj, hwk])
  rw [q4_tf3] at e
  simpa using e

/-! #### §4.1.6, (9b): the rank difference `B = (T_5 - f(4))_+` of the dual -/

theorem B_ge {b z : α} (hz : z ∈ P.below b) {l : List α} (hl : l ∈ P.ext) :
    (rk l z : ℝ) - rk l vk ≤ (rk l.reverse vk : ℝ) - P.dual.Su b l.reverse := by
  have hzS : z ∈ P.S := (Finset.mem_filter.1 hz).1
  have h1 := q4_dual_Su_le hz l.reverse
  rw [P.rk_reverse_of_ext hl hzS] at h1
  rw [P.rk_reverse_of_ext hl c.kS]
  have hz' := P.rk_le hl hzS
  have hk' := P.rk_le hl c.kS
  have h2 : (P.dual.Su b l.reverse : ℝ) ≤ ((P.S.card + 1 - rk l z : ℕ) : ℝ) := by exact_mod_cast h1
  rw [Nat.cast_sub (by omega)] at h2
  rw [Nat.cast_sub (by omega)]
  push_cast at h2 ⊢
  linarith

theorem B_gt {b z : α} (hz : z ∈ P.below b) {l : List α} (hl : l ∈ P.ext)
    (h2 : rk l vk + 2 ≤ rk l z) : P.dual.Su b l.reverse + 1 < rk l.reverse vk := by
  have hzS : z ∈ P.S := (Finset.mem_filter.1 hz).1
  have h1 := q4_dual_Su_le hz l.reverse
  rw [P.rk_reverse_of_ext hl hzS] at h1
  rw [P.rk_reverse_of_ext hl c.kS]
  have := P.rk_le hl hzS
  omega

theorem rk_k_1k {l : List α} (h : [v1, vk] <+: l) : rk l vk = 2 := by
  obtain ⟨t, rfl⟩ := h
  exact q4_rk_c1 c.k1.symm t

theorem rk_k_3 {l : List α} {x y : α} (hl : l ∈ P.ext) (h : [x, y, vk] <+: l) (hx : vk ≠ x)
    (hy : vk ≠ y) : rk l vk = 3 := by
  have h' : [x, y] ++ [vk] <+: l := by simpa using h
  exact ((c.q4_pfx_snoc_iff hl c.kS (by simp [hx, hy])).1 h').2

/-- (9b) when `2 ∈ D_5`: `E B ≥ 2Pr(1k) - Pr(12k)`, `Pr(B > 1) ≥ Pr(1k) - Pr(12k)`. -/
theorem b9_2 {b : α} (hz : v2 ∈ P.below b) :
    2 * P.Pr (fun l => [v1, vk] <+: l) - P.Pr (fun l => [v1, v2, vk] <+: l) +
        P.Pr (fun l => [v1, vj, vk] <+: l) ≤
      P.Ex (fun l => max ((rk l.reverse vk : ℝ) - P.dual.Su b l.reverse) 0) ∧
    P.Pr (fun l => [v1, vk] <+: l) - P.Pr (fun l => [v1, v2, vk] <+: l) ≤
      P.Pr (fun l => P.dual.Su b l.reverse + 1 < rk l.reverse vk) := by
  have hsplit := P.Pr_and_add_and_not (fun l => [v1, vk] <+: l) (fun l => [v1, vk, v2] <+: l)
  have hboth : P.Pr (fun l => [v1, vk] <+: l ∧ [v1, vk, v2] <+: l) =
      P.Pr (fun l => [v1, vk, v2] <+: l) :=
    P.Pr_congr (fun l _ => ⟨fun h => h.2, fun h => ⟨(List.prefix_append [v1, vk] [v2]).trans h, h⟩⟩)
  rw [hboth, c.pr1k2] at hsplit
  have hA : ∀ l ∈ P.ext, [v1, vk] <+: l → (1:ℝ) ≤ (rk l.reverse vk : ℝ) - P.dual.Su b l.reverse := by
    intro l hl h
    have h1 := c.B_ge hz hl
    have h2 := q4_rk_ge_of_prefix h (show v2 ∉ [v1, vk] by simp [c.n12.symm, c.k2.symm])
    rw [c.rk_k_1k h] at h1
    push_cast at h1
    have : (3:ℝ) ≤ rk l v2 := by exact_mod_cast h2
    linarith
  have hB2 : ∀ l ∈ P.ext, [v1, vk] <+: l → ¬ [v1, vk, v2] <+: l → rk l vk + 2 ≤ rk l v2 := by
    intro l hl h hn
    rw [c.rk_k_1k h]
    obtain ⟨t, rfl⟩ := h
    have hv2t : v2 ∈ t := by
      have := ((P.mem_ext.1 hl).2.1 v2).2 c.s2
      simp only [List.cons_append, List.nil_append, List.mem_cons] at this
      rcases this with h | h | h
      · exact absurd h c.n12.symm
      · exact absurd h c.k2.symm
      · exact h
    show 4 ≤ rk (v1 :: vk :: t) v2
    rw [q4_rk_c2 c.n12 c.k2]
    have h1 : rk t v2 ≠ 1 := fun h1 => hn (by
      obtain ⟨t', rfl⟩ := (q4_rk_one_iff hv2t).1 h1
      exact ⟨t', rfl⟩)
    have := rk_pos t v2
    omega
  constructor
  · have hle : P.Ex (fun l => (if [v1, vk] <+: l then (1:ℝ) else 0) +
        (if [v1, vk] <+: l ∧ ¬ [v1, vk, v2] <+: l then (1:ℝ) else 0) +
        (if [v1, vj, vk] <+: l then (1:ℝ) else 0)) ≤
        P.Ex (fun l => max ((rk l.reverse vk : ℝ) - P.dual.Su b l.reverse) 0) := by
      apply P.Ex_mono
      intro l hl
      by_cases hj : [v1, vj, vk] <+: l
      · have e1 : ¬ [v1, vk] <+: l := fun h => q4_pfx_ne (i := 1) hj h rfl rfl c.njk
        rw [ite_eq_right e1, ite_eq_right (fun h => e1 h.1), ite_eq_left hj]
        have h1 := c.B_ge hz hl
        have hk3 := c.rk_k_3 hl hj c.k1 (Ne.symm c.njk)
        have h2 := q4_rk_ge_pfx hj (show v2 ∉ [v1, vj, vk] by
          simp [c.n12.symm, c.j2.symm, c.k2.symm])
        simp only [List.length_cons, List.length_nil] at h2
        rw [hk3] at h1
        push_cast at h1
        have : (4:ℝ) ≤ rk l v2 := by exact_mod_cast h2
        have := le_max_left ((rk l.reverse vk : ℝ) - P.dual.Su b l.reverse) 0
        linarith
      rw [ite_eq_right hj, add_zero]
      by_cases h : [v1, vk] <+: l
      · rw [ite_eq_left h]
        by_cases hn : [v1, vk, v2] <+: l
        · rw [ite_eq_right (fun h' => h'.2 hn)]
          have := hA l hl h
          have := le_max_left ((rk l.reverse vk : ℝ) - P.dual.Su b l.reverse) 0
          linarith
        · rw [ite_eq_left ⟨h, hn⟩]
          have h1 := c.B_ge hz hl
          have h2 := hB2 l hl h hn
          have : (rk l vk : ℝ) + 2 ≤ rk l v2 := by exact_mod_cast h2
          have := le_max_left ((rk l.reverse vk : ℝ) - P.dual.Su b l.reverse) 0
          linarith
      · rw [ite_eq_right h, ite_eq_right (fun h' => h h'.1)]
        simp
    rw [P.Ex_add, P.Ex_add, s45_Ex_ind, s45_Ex_ind, s45_Ex_ind] at hle
    linarith
  · have hle : P.Pr (fun l => [v1, vk] <+: l ∧ ¬ [v1, vk, v2] <+: l) ≤
        P.Pr (fun l => P.dual.Su b l.reverse + 1 < rk l.reverse vk) :=
      P.Pr_mono (fun l hl h => c.B_gt hz hl (hB2 l hl h.1 h.2))
    linarith

/-- (9b) when `j ∈ D_5`: `E B ≥ Pr(1k) + 3Pr(12k)`, `Pr(B > 1) ≥ Pr(12k)`. -/
theorem b9_j {b : α} (hz : vj ∈ P.below b) :
    P.Pr (fun l => [v1, vk] <+: l) + 3 * P.Pr (fun l => [v1, v2, vk] <+: l) ≤
      P.Ex (fun l => max ((rk l.reverse vk : ℝ) - P.dual.Su b l.reverse) 0) ∧
    P.Pr (fun l => [v1, v2, vk] <+: l) ≤
      P.Pr (fun l => P.dual.Su b l.reverse + 1 < rk l.reverse vk) := by
  have hvj1 : ∀ l ∈ P.ext, [v1, vk] <+: l → rk l vk + 1 ≤ rk l vj := by
    intro l _ h
    rw [c.rk_k_1k h]
    exact q4_rk_ge_of_prefix h (show vj ∉ [v1, vk] by simp [c.j1, c.njk])
  have hvj2 : ∀ l ∈ P.ext, [v1, vk, v2] <+: l → rk l vk + 2 ≤ rk l vj := by
    intro l _ h
    rw [c.rk_k_1k ((List.prefix_append [v1, vk] [v2]).trans h)]
    exact q4_rk_ge_of_prefix h (show vj ∉ [v1, vk, v2] by simp [c.j1, c.njk, c.j2])
  have hvj3 : ∀ l ∈ P.ext, ∀ x y : α, vk ≠ x → vk ≠ y → vj ≠ x → vj ≠ y →
      [x, y, vk] <+: l → rk l vk + 1 ≤ rk l vj := by
    intro l hl x y hx hy hjx hjy h
    rw [c.rk_k_3 hl h hx hy]
    exact q4_rk_ge_of_prefix h (show vj ∉ [x, y, vk] by simp [hjx, hjy, c.njk])
  have ne := fun {u u' l : List α} (hu : u <+: l) (hu' : u' <+: l) (i : ℕ) (a b : α)
    (ha : u[i]? = some a) (hb : u'[i]? = some b) (hab : a ≠ b) => q4_pfx_ne hu hu' ha hb hab
  constructor
  · have hle : P.Ex (fun l => (if [v1, vk] <+: l then (1:ℝ) else 0) +
        (if [v1, vk, v2] <+: l then (1:ℝ) else 0) + (if [v1, v2, vk] <+: l then (1:ℝ) else 0) +
        (if [v2, v1, vk] <+: l then (1:ℝ) else 0)) ≤
        P.Ex (fun l => max ((rk l.reverse vk : ℝ) - P.dual.Su b l.reverse) 0) := by
      apply P.Ex_mono
      intro l hl
      have hm := le_max_left ((rk l.reverse vk : ℝ) - P.dual.Su b l.reverse) 0
      have hm0 := le_max_right ((rk l.reverse vk : ℝ) - P.dual.Su b l.reverse) 0
      have hB := c.B_ge hz hl
      by_cases h1 : [v1, vk] <+: l
      · have e3 : ¬ [v1, v2, vk] <+: l := fun h => ne h1 h 1 vk v2 rfl rfl c.k2
        have e4 : ¬ [v2, v1, vk] <+: l := fun h => ne h1 h 0 v1 v2 rfl rfl c.n12
        rw [ite_eq_left h1, ite_eq_right e3, ite_eq_right e4]
        by_cases h2 : [v1, vk, v2] <+: l
        · rw [ite_eq_left h2]
          have := hvj2 l hl h2
          have : (rk l vk : ℝ) + 2 ≤ rk l vj := by exact_mod_cast this
          linarith
        · rw [ite_eq_right h2]
          have := hvj1 l hl h1
          have : (rk l vk : ℝ) + 1 ≤ rk l vj := by exact_mod_cast this
          linarith
      · have e2 : ¬ [v1, vk, v2] <+: l := fun h => h1 ((List.prefix_append [v1, vk] [v2]).trans h)
        rw [ite_eq_right h1, ite_eq_right e2]
        by_cases h3 : [v1, v2, vk] <+: l
        · have e4 : ¬ [v2, v1, vk] <+: l := fun h => ne h3 h 0 v1 v2 rfl rfl c.n12
          rw [ite_eq_left h3, ite_eq_right e4]
          have := hvj3 l hl v1 v2 c.k1 c.k2 c.j1 c.j2 h3
          have : (rk l vk : ℝ) + 1 ≤ rk l vj := by exact_mod_cast this
          linarith
        · rw [ite_eq_right h3]
          by_cases h4 : [v2, v1, vk] <+: l
          · rw [ite_eq_left h4]
            have := hvj3 l hl v2 v1 c.k2 c.k1 c.j2 c.j1 h4
            have : (rk l vk : ℝ) + 1 ≤ rk l vj := by exact_mod_cast this
            linarith
          · rw [ite_eq_right h4]
            linarith
    rw [P.Ex_add, P.Ex_add, P.Ex_add, s45_Ex_ind, s45_Ex_ind, s45_Ex_ind, s45_Ex_ind,
      c.pr1k2, c.pr21k] at hle
    linarith
  · have hle : P.Pr (fun l => [v1, vk, v2] <+: l) ≤
        P.Pr (fun l => P.dual.Su b l.reverse + 1 < rk l.reverse vk) :=
      P.Pr_mono (fun l hl h => c.B_gt hz hl (hvj2 l hl h))
    rw [c.pr1k2] at hle
    exact hle

/-- `s` times the left side of (19d) is at most `h_k - 2`. -/
theorem sE_le (I : Inputs) :
    14 * P.Pr (fun l => [v1, v2] <+: l) -
        2 * P.Pr (fun l => [v1, v2, vk] <+: l) * G41 (∑ w ∈ P.above vk, P.pi w {v1, v2, vk}) +
      7 * P.Pr (fun l => [v1, vj] <+: l) - 6 * P.Pr (fun l => [v1, vj, vk] <+: l) -
      (P.Pr (fun l => [v1, vj, vk] <+: l) - P.Pr (Q4J v1 v2 vj vk 1) -
        P.Pr (fun l => [v1, v2, vk] <+: l) * P.pi vj {v1, v2, vk}) *
        G541 (∑ w ∈ Q4V P v1 v2 vj vk, P.pi w {v1, vj, vk}) -
      P.Pr (fun l => [v1, v2, vk] <+: l) * P.pi vj {v1, v2, vk} *
        G541 (∑ w ∈ P.above vk, P.pi w {v1, v2, vk}) ≤ P.h vk - 2 := by
  have mt := c.mean_total
  have mp12 := c.mean_part I (P.above vk) (subset_refl _) c.seg12k (Or.inl rfl) c.s1 c.s2
    c.k1.symm c.k2.symm
  have mp21 := c.mean_part I (P.above vk) (subset_refl _) c.seg21k (Or.inr rfl) c.s2 c.s1
    c.k2.symm c.k1.symm
  have mp1j := c.mean_part_1j I
  rw [c.pr21, c.pr21k, show ({v2, v1, vk} : Finset α) = {v1, v2, vk} from Finset.insert_comm _ _ _]
    at mp21
  rw [c.pr1jk2_eq, c.sumV_eq] at mp1j
  have hJ1v := c.Jev1_le
  have hv1 : ∑ w ∈ Q4V P v1 v2 vj vk, P.pi w {v1, vj, vk} ≤ 1 := q4_pi_sum_le _ _
  have hG5v : 0 ≤ G541 (∑ w ∈ Q4V P v1 v2 vj vk, P.pi w {v1, vj, vk}) := by
    unfold G541
    have : 0 ≤ 1 - ∑ w ∈ Q4V P v1 v2 vj vk, P.pi w {v1, vj, vk} := by linarith
    positivity
  have h2 := mul_le_mul_of_nonneg_right (show
    P.Pr (fun l => [v1, vj, vk] <+: l) -
        P.Pr (fun l => [v1, v2, vk] <+: l) * P.pi vj {v1, v2, vk} -
      P.Pr (fun l => [v1, vj, vk] <+: l) * ∑ w ∈ Q4V P v1 v2 vj vk, P.pi w {v1, vj, vk} ≤
    P.Pr (fun l => [v1, vj, vk] <+: l) - P.Pr (Q4J v1 v2 vj vk 1) -
      P.Pr (fun l => [v1, v2, vk] <+: l) * P.pi vj {v1, v2, vk} by linarith) hG5v
  linarith

theorem prxyk_app {x y w : α} (hsegk : P.IsSeg [x, y, vk]) (hwS : w ∈ P.S)
    (hw : w ∉ [x, y, vk]) (hset : ({x, y, vk} : Finset α) = {v1, v2, vk}) :
    P.Pr (fun l => [x, y, vk, w] <+: l) = P.Pr (fun l => [x, y, vk] <+: l) * P.pi w {v1, v2, vk} := by
  have e := q4_Pr_app hsegk hwS hw
  rw [q4_tf3, hset] at e
  simpa using e

theorem prxyjk_eq {x y : α} (hsegj : P.IsSeg [x, y, vj, vk]) (hsegk : P.IsSeg [x, y, vk])
    (hset : ({x, y, vk} : Finset α) = {v1, v2, vk}) (hjx : vj ∉ [x, y, vk]) :
    P.Pr (fun l => [x, y, vj, vk] <+: l) =
      P.Pr (fun l => [x, y, vk] <+: l) * P.pi vj {v1, v2, vk} := by
  have hs2 : P.IsSeg [x, y, vk, vj] := by
    have := q4_seg_snoc hsegk c.jS hjx (B := {v1}) (by rw [c.bj]) (by
      intro z hz; rw [Finset.mem_singleton] at hz; rw [hz]
      have : v1 ∈ ({x, y, vk} : Finset α) := by rw [hset]; simp
      simpa using this)
    simpa using this
  rw [P.Pr_prefix_eq hsegj hs2 (by ext z; simp; tauto)]
  exact c.prxyk_app hsegk c.jS hjx hset

/-- (19d) with the prefixes `12j, 21j, 1j2` at truncation `6`: `s` times the lower bound
`E + 3(CaS_5(u) - D)` of `J_*` is at most `h_k - 2`. -/
theorem sE2_le (I : Inputs) :
    14 * P.Pr (fun l => [v1, v2] <+: l) -
        2 * P.Pr (fun l => [v1, v2, vk] <+: l) * G41 (∑ w ∈ P.above vk, P.pi w {v1, v2, vk}) +
      7 * P.Pr (fun l => [v1, vj] <+: l) - 6 * P.Pr (fun l => [v1, vj, vk] <+: l) -
      (P.Pr (fun l => [v1, vj, vk] <+: l) - P.Pr (Q4J v1 v2 vj vk 1) -
        P.Pr (fun l => [v1, v2, vk] <+: l) * P.pi vj {v1, v2, vk}) *
        G541 (∑ w ∈ Q4V P v1 v2 vj vk, P.pi w {v1, vj, vk}) -
      P.Pr (fun l => [v1, v2, vk] <+: l) * P.pi vj {v1, v2, vk} *
        G541 (∑ w ∈ P.above vk, P.pi w {v1, v2, vk}) +
      3 * (P.Pr (fun l => [v1, v2, vk] <+: l) * P.pi vj {v1, v2, vk} *
          S541 (∑ w ∈ P.above vk, P.pi w {v1, v2, vk}) -
        P.Pr (fun l => [v1, v2, vj] <+: l)) ≤ P.h vk - 2 := by
  have mt := c.mean_total
  have hxy12 : ∀ z, z = v1 ∨ z = v2 ↔ z = v1 ∨ z = v2 := fun z => Iff.rfl
  have hxy21 : ∀ z, z = v2 ∨ z = v1 ↔ z = v1 ∨ z = v2 := fun z => or_comm
  have m12 := c.mean_split c.k1.symm c.k2.symm c.njk
    (fun m => c.atom_xyj I c.seg12jk hxy12 c.k1.symm c.k2.symm m)
    (fun m => c.atom_xyo I c.seg12 c.seg12k hxy12 c.k1.symm c.k2.symm m)
  have m21 := c.mean_split c.k2.symm c.k1.symm c.njk
    (fun m => c.atom_xyj I c.seg21jk hxy21 c.k2.symm c.k1.symm m)
    (fun m => c.atom_xyo I c.seg21 c.seg21k hxy21 c.k2.symm c.k1.symm m)
  have m1j := c.mean_split c.k1.symm c.njk c.k2.symm
    (fun m => c.atom_1j2 I m) (fun m => c.atom_1jo I m)
  rw [q4_G4_eq, ← q4_G541_eq] at m12 m21 m1j
  -- the masses
  have hset12 : ({v1, v2, vk} : Finset α) = {v1, v2, vk} := rfl
  have hset21 : ({v2, v1, vk} : Finset α) = {v1, v2, vk} := Finset.insert_comm _ _ _
  have hj12 : vj ∉ [v1, v2, vk] := by simp [c.j1, c.j2, c.njk]
  have hj21 : vj ∉ [v2, v1, vk] := by simp [c.j1, c.j2, c.njk]
  have a12 := c.prxyjk_eq c.seg12jk c.seg12k hset12 hj12
  have a21 := c.prxyjk_eq c.seg21jk c.seg21k hset21 hj21
  rw [c.pr21k] at a21
  have kj12 := c.prxyk_app c.seg12k c.jS hj12 hset12
  have kj21 := c.prxyk_app c.seg21k c.jS hj21 hset21
  rw [c.pr21k] at kj21
  have sA : ∀ {x y : α}, P.IsSeg [x, y, vk] → ({x, y, vk} : Finset α) = {v1, v2, vk} →
      (∀ w ∈ P.above vk, w ∉ [x, y, vk]) →
      ∑ w ∈ P.above vk, P.Pr (fun l => [x, y, vk, w] <+: l) =
        P.Pr (fun l => [x, y, vk] <+: l) * ∑ w ∈ P.above vk, P.pi w {v1, v2, vk} := by
    intro x y hsegk hset hW
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun w hw =>
      c.prxyk_app hsegk (Finset.mem_filter.1 hw).1 (hW w hw) hset)
  have sA12 := sA c.seg12k hset12 (fun w hw => by
    obtain ⟨hw1, hw2, -, hwk⟩ := c.above_ne hw; simp [hw1, hw2, hwk])
  have sA21 := sA c.seg21k hset21 (fun w hw => by
    obtain ⟨hw1, hw2, -, hwk⟩ := c.above_ne hw; simp [hw1, hw2, hwk])
  rw [c.pr21k] at sA21
  have y12 := c.sum_xyk hxy12
  have y21 := c.sum_xyk hxy21
  rw [c.pr21k] at y21
  have y1j := c.sum_1jk
  rw [c.pr1jk2_eq, c.sumV_eq] at y1j
  rw [c.pr21, c.pr21k, c.pr21j] at m21
  rw [c.pr1jk2_eq, c.pr1j2] at m1j
  rw [a12] at m12
  rw [a21] at m21
  have hJ1v := c.Jev1_le
  have hv1 : ∑ w ∈ Q4V P v1 v2 vj vk, P.pi w {v1, vj, vk} ≤ 1 := q4_pi_sum_le _ _
  have hu1 : ∑ w ∈ P.above vk, P.pi w {v1, v2, vk} ≤ 1 := q4_pi_sum_le _ _
  have hu0 : 0 ≤ ∑ w ∈ P.above vk, P.pi w {v1, v2, vk} :=
    Finset.sum_nonneg (fun w _ => s45_pi_nonneg _ _)
  set u := ∑ w ∈ P.above vk, P.pi w {v1, v2, vk}
  set v := ∑ w ∈ Q4V P v1 v2 vj vk, P.pi w {v1, vj, vk}
  set a := P.pi vj {v1, v2, vk}
  set Cs := P.Pr (fun l => [v1, v2, vk] <+: l)
  set Fs := P.Pr (fun l => [v1, vj, vk] <+: l)
  have hG5u : 0 ≤ G541 u := by
    unfold G541
    have : 0 ≤ 1 - u := by linarith
    positivity
  have hG5v : 0 ≤ G541 v := by
    unfold G541
    have : 0 ≤ 1 - v := by linarith
    positivity
  have hGC : Cs * G41 u = 6 * Cs + Cs * G541 u - Cs * u * G541 u := by
    rw [q4_G41_G541]; ring
  set Y12 := ∑ z ∈ (P.S \ {v1, v2, vk}).erase vj,
    (if P.below z ⊆ {v1, v2} then P.Pr (fun l => [v1, v2, vk, z] <+: l) else 0)
  set Y21 := ∑ z ∈ (P.S \ {v2, v1, vk}).erase vj,
    (if P.below z ⊆ {v1, v2} then P.Pr (fun l => [v2, v1, vk, z] <+: l) else 0)
  set Y1j := ∑ y ∈ (P.S \ {v1, vj, vk}).erase v2,
    (if P.below y ⊆ {v1, vj} then P.Pr (fun l => [v1, vj, vk, y] <+: l) else 0)
  have p12 : Y12 * G541 u ≤ (Cs - Cs * a - Cs * u) * G541 u :=
    mul_le_mul_of_nonneg_right (by linarith) hG5u
  have p21 : Y21 * G541 u ≤ (Cs - Cs * a - Cs * u) * G541 u :=
    mul_le_mul_of_nonneg_right (by linarith) hG5u
  have p1j : Y1j * G541 v ≤ (Fs - P.Pr (Q4J v1 v2 vj vk 1) - Cs * a) * G541 v :=
    mul_le_mul_of_nonneg_right (by linarith) hG5v
  linarith

/-- The hypotheses `Sec41Hyp` of the real-number part, from the counts of §4.1.1–4.1.2. -/
theorem hyp_of (I : Inputs) (sc : Q4Sc P v1 v2 vj vk s) (hh4 : P.h vk < 4782/1000) :
    Sec41Hyp (P.Pr (fun l => [v1, vj] <+: l) / s) (P.Pr (fun l => [v1, vk] <+: l) / s)
      (P.Pr (fun l => [v1, v2] <+: l) / s) (P.Pr (fun l => [v1, v2, vk] <+: l) / s)
      (P.Pr (fun l => [v1, v2, vj] <+: l) / s) (P.Pr (fun l => [v1, vj, vk] <+: l) / s)
      (P.pi vj {v1, v2, vk}) (∑ w ∈ P.above vk, P.pi w {v1, v2, vk})
      (∑ w ∈ Q4V P v1 v2 vj vk, P.pi w {v1, vj, vk})
      (P.Pr (Q4U v1 v2 vj vk 1) / s) (P.Pr (Q4J v1 v2 vj vk 1) / s)
      (P.Pr (Q4J v1 v2 vj vk 2) / s)
      ((∑ i ∈ Finset.range P.S.card, P.Pr (Q4U v1 v2 vj vk i)) / s) := by
  have hs0 : 0 < s := lt_of_lt_of_le (by norm_num) sc.hs
  have nm := c.norm_mul sc
  have hn4 := c.card4
  -- raw facts
  have hU0 : P.Pr (Q4U v1 v2 vj vk 0) = P.Pr (fun l => [v1, v2, vk] <+: l) := by
    rw [c.pr_Uev0, c.pr1k2]
  have hJ0 : P.Pr (Q4J v1 v2 vj vk 0) = P.Pr (fun l => [v1, vj, vk] <+: l) := by
    rw [c.pr_Jev0, c.pr1kj]
  have hUn : ∀ i, P.S.card ≤ i → P.Pr (Q4U v1 v2 vj vk i) = 0 := fun i hi => c.Uev_large hi
  have hsUJ := c.sum_UJ
  have hsJ : P.Pr (fun l => [v1, vj] <+: l) +
      ∑ i ∈ Finset.range P.S.card, P.Pr (Q4J v1 v2 vj vk i) ≤ 6141 / 20000 := by
    have := c.count_j2'
    rw [← c.sum_Jev] at this
    linarith [sc.hj2]
  have hF0 := c.J_ge_sum I 0
  rw [← Finset.range_eq_Ico] at hF0
  have hJ1a := c.J_ge_sum I 1
  have hJ2a := c.J_ge_sum I 2
  have hU1u := c.Uev1_le
  have hU1h := c.Uev_succ I 0
  have hsucc : ∀ i, P.Pr (Q4U v1 v2 vj vk (i + 1 + 1)) ≤
      P.pi vk {v1, v2} * P.Pr (Q4U v1 v2 vj vk (i + 1)) := fun i => c.Uev_succ I (i + 1)
  have hJ1v := c.Jev1_le
  have hh : P.pi vk {v1, v2} = P.Pr (fun l => [v1, v2, vk] <+: l) / P.Pr (fun l => [v1, v2] <+: l) := by
    rw [c.pr12k_eq]; field_simp [sc.hr0.ne']
  have hδ : P.pi vj {v1, v2} = P.Pr (fun l => [v1, v2, vj] <+: l) / P.Pr (fun l => [v1, v2] <+: l) := by
    rw [c.pr12j_eq]; field_simp [sc.hr0.ne']
  have hbc : P.pi vj {v1, v2} ≤ P.pi vj {v1, v2, vk} :=
    (I.bc152 P {v1, v2} _ vj c.id12 c.id12k (by intro z; simp; tauto) c.jS
      (by simp [c.j1, c.j2, c.njk]) (by rw [c.bj]; simp)).1
  have huh := c.u_le_h I
  have hau := c.a_add_u
  have hkj2 := c.kj_bound2
  have hv1 : ∑ w ∈ Q4V P v1 v2 vj vk, P.pi w {v1, vj, vk} ≤ 1 := q4_pi_sum_le _ _
  have hv0 : 0 ≤ ∑ w ∈ Q4V P v1 v2 vj vk, P.pi w {v1, vj, vk} :=
    Finset.sum_nonneg (fun w _ => s45_pi_nonneg _ _)
  have hu0 : 0 ≤ ∑ w ∈ P.above vk, P.pi w {v1, v2, vk} :=
    Finset.sum_nonneg (fun w _ => s45_pi_nonneg _ _)
  have ha1 : P.pi vj {v1, v2, vk} ≤ 1 := Pr_le_one _ _
  have base := c.base_of I sc
  have hkj := sc.hkj
  have hss := sc.hs
  have hE := c.sE_le I
  have hs1jk := c.sum_1jk
  rw [c.pr1jk2_eq, c.sumV_eq] at hs1jk
  have hY3 : 0 ≤ ∑ y ∈ (P.S \ {v1, vj, vk}).erase v2,
      (if P.below y ⊆ {v1, vj} then P.Pr (fun l => [v1, vj, vk, y] <+: l) else 0) :=
    Finset.sum_nonneg (fun y _ => by split_ifs <;> simp [Pr_nonneg])
  -- abbreviations
  set n := P.S.card with hn_def
  set Ua : ℕ → ℝ := fun i => P.Pr (Q4U v1 v2 vj vk i) with hUa
  set Ja : ℕ → ℝ := fun i => P.Pr (Q4J v1 v2 vj vk i) with hJa
  set a := P.pi vj {v1, v2, vk} with ha_def
  set u := ∑ w ∈ P.above vk, P.pi w {v1, v2, vk} with hu_def
  set v := ∑ w ∈ Q4V P v1 v2 vj vk, P.pi w {v1, vj, vk} with hv_def
  set Aj := P.Pr (fun l => [v1, vj] <+: l) with hAj
  set Ak := P.Pr (fun l => [v1, vk] <+: l) with hAk
  set R := P.Pr (fun l => [v1, v2] <+: l) with hR
  set Cs := P.Pr (fun l => [v1, v2, vk] <+: l) with hCs
  set Ds := P.Pr (fun l => [v1, v2, vj] <+: l) with hDs
  set Fs := P.Pr (fun l => [v1, vj, vk] <+: l) with hFs
  have hU0' : Ua 0 = Cs := hU0
  have hJ0' : Ja 0 = Fs := hJ0
  have hUn' : ∀ i, n ≤ i → Ua i = 0 := hUn
  have hF0' : a * ∑ i ∈ Finset.range n, Ua i ≤ Ja 0 := hF0
  have hJ1a' : a * ∑ t ∈ Finset.Ico 1 n, Ua t ≤ Ja 1 := hJ1a
  have hJ2a' : a * ∑ t ∈ Finset.Ico 2 n, Ua t ≤ Ja 2 := hJ2a
  have hsUJ' : ∑ i ∈ Finset.range n, Ua i + ∑ i ∈ Finset.range n, Ja i = Ak := hsUJ
  have hsJ' : Aj + ∑ i ∈ Finset.range n, Ja i ≤ 6141 / 20000 := hsJ
  have hU1u' : Ua 1 ≤ Cs * u := hU1u
  have hU1h' : Ua 1 ≤ P.pi vk {v1, v2} * Ua 0 := hU1h
  have hsucc' : ∀ i, Ua (i + 1 + 1) ≤ P.pi vk {v1, v2} * Ua (i + 1) := hsucc
  have hJ1v' : Ja 1 ≤ Fs * v := hJ1v
  have hUnn : ∀ i, 0 ≤ Ua i := fun i => Pr_nonneg _ _
  have hJnn : ∀ i, 0 ≤ Ja i := fun i => Pr_nonneg _ _
  have hR0 : ∑ i ∈ Finset.range n, Ua i = Ua 0 + ∑ t ∈ Finset.Ico 1 n, Ua t := by
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega)]
  have hR1 : ∑ t ∈ Finset.Ico 1 n, Ua t = Ua 1 + ∑ t ∈ Finset.Ico 2 n, Ua t :=
    Finset.sum_eq_sum_Ico_succ_bot (by omega) _
  have hJ012 : Ja 0 + Ja 1 + Ja 2 ≤ ∑ i ∈ Finset.range n, Ja i := by
    rw [← Finset.sum_range_add_sum_Ico _ (show 3 ≤ n by omega)]
    have : 0 ≤ ∑ i ∈ Finset.Ico 3 n, Ja i := Finset.sum_nonneg (fun i _ => hJnn i)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    linarith
  -- telescoping `U_{i+1} ≤ h U_i`
  have hU1L : (1 - Cs / R) * (∑ i ∈ Finset.range n, Ua i - Cs) ≤ Ua 1 := by
    have e1 := s45_sum_shift Ua n
    have e2 := s45_sum_shift (fun i => Ua (i + 1)) n
    have hle : ∑ i ∈ Finset.range n, Ua (i + 1 + 1) ≤ Cs / R * ∑ i ∈ Finset.range n, Ua (i + 1) := by
      rw [Finset.mul_sum, ← hh]
      exact Finset.sum_le_sum (fun i _ => hsucc' i)
    rw [hUn' n le_rfl, hU0'] at e1
    rw [hUn' (n + 1) (by omega)] at e2
    rw [e2, e1] at hle
    nlinarith
  -- apply the real-number lemma
  refine ⟨base, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_⟩
  · rw [div_div_div_cancel_right₀ hs0.ne', ← hδ]; exact hbc
  · exact ha1
  · exact hu0
  · rw [div_div_div_cancel_right₀ hs0.ne', ← hh]; exact huh
  · exact hau
  · apply q4_cancel hs0
    have e : s * (Ak / s + 2 * (Cs / s) * (2 - a - u)) = Ak + 2 * Cs + 2 * Cs * (1 - a - u) := by
      field_simp; ring
    rw [e]; linarith
  · exact div_nonneg (Finset.sum_nonneg (fun i _ => hUnn i)) hs0.le
  · exact div_nonneg (hUnn 1) hs0.le
  · exact div_nonneg (hJnn 1) hs0.le
  · exact div_nonneg (hJnn 2) hs0.le
  · rw [← mul_div_assoc]; apply div_le_div_of_nonneg_right _ hs0.le; rw [← hJ0']; exact hF0'
  · rw [← sub_div, ← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ hs0.le
    rw [hR0, hU0']
    have : Ua 0 + ∑ t ∈ Finset.Ico 1 n, Ua t - Ua 0 = ∑ t ∈ Finset.Ico 1 n, Ua t := by ring
    rw [← hU0', this]; exact hJ1a'
  · rw [← sub_div, ← sub_div, ← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ hs0.le
    rw [hR0, hR1]
    have : Ua 0 + (Ua 1 + ∑ t ∈ Finset.Ico 2 n, Ua t) - Cs - Ua 1 = ∑ t ∈ Finset.Ico 2 n, Ua t := by
      rw [hU0']; ring
    rw [this]; exact hJ2a'
  · rw [← add_div, ← add_div, ← sub_div]
    apply div_le_div_of_nonneg_right _ hs0.le
    rw [← hJ0']
    linarith
  · apply q4_cancel hs0
    rw [mul_add, nm, mul_sub, nm, nm]
    linarith
  · rw [div_mul_eq_mul_div]; exact div_le_div_of_nonneg_right hU1u' hs0.le
  · rw [div_div_div_cancel_right₀ hs0.ne', div_mul_eq_mul_div]
    apply div_le_div_of_nonneg_right _ hs0.le
    rw [← hh, ← hU0', mul_comm]; exact hU1h'
  · rw [div_div_div_cancel_right₀ hs0.ne', ← sub_div]
    apply q4_cancel hs0
    rw [nm, show s * ((1 - Cs / R) * ((∑ i ∈ Finset.range n, Ua i - Cs) / s)) =
      (1 - Cs / R) * (∑ i ∈ Finset.range n, Ua i - Cs) by field_simp]
    exact hU1L
  · exact hv0
  · exact hv1
  · rw [div_mul_eq_mul_div]; exact div_le_div_of_nonneg_right hJ1v' hs0.le
  · rw [div_mul_eq_mul_div, ← add_div]
    apply div_le_div_of_nonneg_right _ hs0.le
    linarith
  · refine lt_of_mul_lt_mul_left ?_ hs0.le
    have e : s * (14 * (R / s) - 2 * (Cs / s) * G41 u + 7 * (Aj / s) - 6 * (Fs / s) -
        (Fs / s - P.Pr (Q4J v1 v2 vj vk 1) / s - Cs / s * a) * G541 v - Cs / s * a * G541 u) =
        14 * R - 2 * Cs * G41 u + 7 * Aj - 6 * Fs -
          (Fs - P.Pr (Q4J v1 v2 vj vk 1) - Cs * a) * G541 v - Cs * a * G541 u := by
      field_simp
    rw [e]
    linarith


/-- §4.1.3–4.1.6, unnormalized: `h_k - 2 > 2.555 + 3ξ` (`ξ = Q - ρ`), the bounds on `h` and `ρ`,
and the bound on `F_0 - 𝒮` with the slack lower bound of `slk_lb` (with `g` for the first-place
rate of `k` after `12j`). -/
theorem main41f (I : Inputs) (sc : Q4Sc P v1 v2 vj vk s) (hh4 : P.h vk < 4782/1000) :
    2555/1000 + 3 * (6141/13859 - P.Pr (fun l => [v1, v2] <+: l) / s) < P.h vk - 2 ∧
    210/1000 < P.pi vk {v1, v2} ∧ P.pi vk {v1, v2} < 287/1000 ∧
    4245/10000 * s < P.Pr (fun l => [v1, v2] <+: l) ∧
    ∀ g Y : ℝ, 0 ≤ g →
      g * P.Pr (fun l => [v1, v2, vj] <+: l) =
        P.Pr (fun l => [v1, v2, vk] <+: l) * P.pi vj {v1, v2, vk} →
      s + P.Pr (fun l => [v1, v2] <+: l) ≤ 1 → 255/100 ≤ Y →
      g * (Y - (2 * P.Pr (fun l => [v1, v2] <+: l) + P.Pr (fun l => [v1, vj] <+: l))) +
          (P.Pr (fun l => [v1, vk] <+: l) + 2 * P.Pr (fun l => [v1, v2, vk] <+: l) +
            P.Pr (fun l => [v1, vj, vk] <+: l) -
            (2 * g * (P.Pr (fun l => [v1, v2] <+: l) - P.Pr (fun l => [v1, v2, vk] <+: l) -
              P.Pr (fun l => [v1, v2, vj] <+: l)) - 6141/13859 * s +
              P.Pr (fun l => [v1, vk] <+: l) + 2 * P.Pr (fun l => [v1, v2, vk] <+: l))) -
        ((P.Pr (fun l => [v1, v2, vk] <+: l) + P.Pr (fun l => [v1, vj, vk] <+: l) -
            (1 - g) * P.Pr (fun l => [v1, vk] <+: l)) +
          2 * (P.Pr (fun l => [v1, vj, vk, v2] <+: l) -
            (1 - g) * P.Pr (fun l => [v1, vj, vk] <+: l)) +
          3 * P.Pr (fun l => [v1, v2, vk] <+: l) *
            (P.pi vj {v1, v2, vk} + g - P.pi vk {v1, v2} - P.pi vj {v1, v2})) ≤
        281/1000 * Y + 22/1000 + 2 * (6141/13859 - P.Pr (fun l => [v1, v2] <+: l) / s) := by
  have hs0 : 0 < s := lt_of_lt_of_le (by norm_num) sc.hs
  have hss := sc.hs
  have H := c.hyp_of I sc hh4
  have hbd := sec41_bounds H
  have hJs := sec41_Jstar H
  have hE := c.sE2_le I
  have hρQ := H.base.ρ_le
  rw [c.pr1jk2_eq]
  have hh : P.pi vk {v1, v2} * P.Pr (fun l => [v1, v2] <+: l) =
      P.Pr (fun l => [v1, v2, vk] <+: l) := by rw [c.pr12k_eq]; ring
  have hδ : P.pi vj {v1, v2} * P.Pr (fun l => [v1, v2] <+: l) =
      P.Pr (fun l => [v1, v2, vj] <+: l) := by rw [c.pr12j_eq]; ring
  have hR0 := sc.hr0
  set u := ∑ w ∈ P.above vk, P.pi w {v1, v2, vk}
  set v := ∑ w ∈ Q4V P v1 v2 vj vk, P.pi w {v1, vj, vk}
  set a := P.pi vj {v1, v2, vk}
  set R := P.Pr (fun l => [v1, v2] <+: l)
  set Cs := P.Pr (fun l => [v1, v2, vk] <+: l)
  set Ds := P.Pr (fun l => [v1, v2, vj] <+: l)
  set Aj := P.Pr (fun l => [v1, vj] <+: l)
  set Ak := P.Pr (fun l => [v1, vk] <+: l)
  set Fs := P.Pr (fun l => [v1, vj, vk] <+: l)
  set J1 := P.Pr (Q4J v1 v2 vj vk 1)
  have hhR : Cs / s / (R / s) = P.pi vk {v1, v2} := by
    rw [div_div_div_cancel_right₀ hs0.ne', ← hh]; field_simp
  rw [hhR] at hbd
  obtain ⟨hb1, hb2, hb3⟩ := hbd
  refine ⟨?_, hb1, hb2, ?_, ?_⟩
  · have e : s * (14 * (R / s) - 2 * (Cs / s) * G41 u + 7 * (Aj / s) - 6 * (Fs / s) -
        (Fs / s - J1 / s - Cs / s * a) * G541 v - Cs / s * a * G541 u +
        3 * (Cs / s * a * S541 u - Ds / s)) =
        14 * R - 2 * Cs * G41 u + 7 * Aj - 6 * Fs - (Fs - J1 - Cs * a) * G541 v -
          Cs * a * G541 u + 3 * (Cs * a * S541 u - Ds) := by
      field_simp
    have h1 := mul_lt_mul_of_pos_left hJs hs0
    rw [e] at h1
    have hξ : 0 ≤ 6141/13859 - R / s := by linarith
    have h3 : 3 * (6141/13859 - R / s) ≤ s * (45/10 * (6141/13859 - R / s)) := by
      nlinarith [mul_nonneg (show (0:ℝ) ≤ s - 13859/20000 by linarith) hξ]
    nlinarith
  · rw [lt_div_iff₀ hs0] at hb3; linarith
  · intro g Y hg hgD hsR hY
    have hgD' : g * (Ds / s) = Cs / s * a := by
      rw [← mul_div_assoc, hgD]; ring
    have hs1 : s * (1 + R / s) ≤ 1 := by
      rw [mul_add, mul_one, mul_div_cancel₀ _ hs0.ne']; exact hsR
    have h := sec41_slack H hg hgD' hs0 hs1 hY
    have e : g * (Y - s * (2 * (R / s) + Aj / s)) + s * (Ak / s + 2 * (Cs / s) + Fs / s -
          (2 * g * (R / s - Cs / s - Ds / s) - 6141/13859 + Ak / s + 2 * (Cs / s))) -
        s * (Cs / s + Fs / s - (1 - g) * (Ak / s) + 2 * g * (Ds / s) - 2 * (1 - g) * (Fs / s) +
          3 * (Cs / s + Ds / s) * (g - Cs / s / (R / s))) =
        g * (Y - (2 * R + Aj)) +
          (Ak + 2 * Cs + Fs - (2 * g * (R - Cs - Ds) - 6141/13859 * s + Ak + 2 * Cs)) -
        ((Cs + Fs - (1 - g) * Ak) + 2 * g * Ds - 2 * (1 - g) * Fs +
          3 * (Cs + Ds) * (g - Cs / s / (R / s))) := by
      field_simp
    rw [e, hhR] at h
    have hCd : Cs * P.pi vj {v1, v2} = Ds * P.pi vk {v1, v2} := by rw [← hh, ← hδ]; ring
    nlinarith [h, hgD, hCd]

theorem w_eq : P.w vk = P.h vk - P.h v1 := by
  unfold w h
  rw [← P.Ex_sub]
  apply Ex_congr
  intro l _
  unfold T
  rw [c.bk, Finset.sup_singleton]

end Q4Cfg

section
variable {I : Inputs} {L : P.Lab}

/-- The dual labels `1, …, n-3` are the original labels `4, …, n`. -/
theorem q4_dual_cut (hn : 4 ≤ P.S.card) :
    ((Finset.range (P.S.card - 3)).image (fun j => L.dual.v (P.S.card - 3 - j))) ⊆ P.S ∧
    P.S \ (Finset.range (P.S.card - 3)).image (fun j => L.dual.v (P.S.card - 3 - j)) =
      {L.v 1, L.v 2, L.v 3} := by
  have hv : ∀ j, j < P.S.card - 3 → L.dual.v (P.S.card - 3 - j) = L.v (j + 4) := by
    intro j hj
    show L.v (P.S.card + 1 - (P.S.card - 3 - j)) = _
    congr 1; omega
  refine ⟨?_, ?_⟩
  · intro z hz
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hz
    rw [Finset.mem_range] at hj
    rw [hv j hj]; exact L.mem _ (by omega) (by omega)
  · ext z
    simp only [Finset.mem_sdiff, Finset.mem_image, Finset.mem_range, Finset.mem_insert,
      Finset.mem_singleton, not_exists, not_and]
    constructor
    · rintro ⟨hz, hzX⟩
      obtain ⟨i, hi1, hin, rfl⟩ := L.surj z hz
      by_contra hc
      have hi4 : 4 ≤ i := by
        by_contra h4
        apply hc
        interval_cases i <;> simp
      exact hzX (i - 4) (by omega) (by rw [hv _ (by omega)]; congr 1; omega)
    · intro hz
      have hz' : ∃ i, 1 ≤ i ∧ i ≤ 3 ∧ z = L.v i := by
        rcases hz with rfl | rfl | rfl
        · exact ⟨1, le_rfl, by norm_num, rfl⟩
        · exact ⟨2, by norm_num, by norm_num, rfl⟩
        · exact ⟨3, by norm_num, le_rfl, rfl⟩
      obtain ⟨i, hi1, hi3, rfl⟩ := hz'
      refine ⟨L.mem i hi1 (by omega), fun j hj he => ?_⟩
      rw [hv j hj] at he
      have := L.inj (by omega) (by omega) hi1 (by omega) he
      omega

set_option maxHeartbeats 1000000 in
theorem q4_sec4_two (hS : P.S45 I L) {j k : ℕ} (hjk : j < k) (hT : P.TL L = {j, k}) : False := by
  have hj : j ∈ P.TL L := by rw [hT]; simp
  have hk : k ∈ P.TL L := by rw [hT]; simp
  have hj3 := hS.TL_ge3 hj
  have hk3 := hS.TL_ge3 hk
  have c : P.Q4Cfg (L.v 1) (L.v 2) (L.v j) (L.v k) :=
    { m1 := hS.min1, m2 := hS.min2, hmin := hS.hmin, n12 := hS.v12_ne,
      jS := hS.TL_mem hj, kS := hS.TL_mem hk, bj := hS.TL_below hj, bk := hS.TL_below hk,
      njk := fun h => (ne_of_lt hjk) (hS.TL_inj hj hk h),
      avail := by
        intro x hx hb
        obtain ⟨m, hm1, hmn, rfl⟩ := L.surj x hx
        have hm : m ∈ P.TL L := Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨hm1, hmn⟩, hb⟩
        rw [hT] at hm
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr rfl }
  have ht := hS.t_le
  have ht0 : 0 < P.pf (L.v 2) := P.pf_pos c.s2
  have hsum := hS.sum_a
  rw [hT, Finset.sum_pair (ne_of_lt hjk)] at hsum
  have h17j := hS.eq17 hj
  have h17k := hS.eq17 hk
  have sc : Q4Sc P (L.v 1) (L.v 2) (L.v j) (L.v k) (1 - P.pf (L.v 2)) :=
    { hs := by linarith
      hPr1 := hS.Pr_one
      hsum := by unfold a1 at hsum; unfold r12 at hsum; linarith
      hAj0 := lt_of_lt_of_le (mul_pos (pow_pos (by linarith) 2) (P.pf_pos c.jS)) h17j.1
      hAk0 := lt_of_lt_of_le (mul_pos (pow_pos (by linarith) 2) (P.pf_pos c.kS)) h17k.1
      hr0 := lt_of_lt_of_le (mul_pos (by linarith) ht0) hS.r_ge
      haj := (hS.a_le hj).2
      hak := (hS.a_le hk).2
      hr := hS.r_le.trans ht
      hCge := h17k.2.2
      hFge := (hS.pair_jk hj hk (ne_of_lt hjk)).2
      hDge := h17j.2.2
      hkj := L.minority I hS.hHQ (i := j) (j := k) (by omega) hjk hk3.2
      hj2 := L.minority I hS.hHQ (i := 2) (j := j) (by norm_num) (by omega) hj3.2 }
  by_cases hk4 : k = 4
  swap
  · have hk5 : 5 ≤ k := by omega
    set x := if j = 3 then 4 else 3 with hx
    have hx3 : 3 ≤ x := by rw [hx]; split_ifs <;> omega
    have hxk : x < k := by rw [hx]; split_ifs <;> omega
    have hxj : x ≠ j := by rw [hx]; split_ifs <;> omega
    have hxn : x ≤ P.S.card := by omega
    have hne : ∀ y, 1 ≤ y → y ≤ P.S.card → y ≠ x → L.v x ≠ L.v y := fun y hy1 hyn hyx h =>
      hyx (L.inj (by omega) hxn hy1 hyn h).symm
    exact c.k5 I sc (hne 1 le_rfl (by omega) (by omega)) (hne 2 (by norm_num) (by omega) (by omega))
      (hne j (by omega) hj3.2 (Ne.symm hxj)) (hne k (by omega) hk3.2 (by omega))
      (L.minority I hS.hHQ (i := x) (j := k) (by omega) hxk hk3.2)
  subst hk4
  have hj3' : j = 3 := by omega
  subst hj3'
  have hn4 : 4 ≤ P.S.card := hk3.2
  -- heights
  have hH4 : L.H 4 = P.h (L.v 4) := L.H_of_le (by norm_num) hn4
  have hh4 : P.h (L.v 4) < 4782/1000 := by
    have := hS.h11 4 (by norm_num) hn4
    rw [hH4] at this
    have := (abs_lt.1 this).2
    push_cast at this
    linarith
  obtain ⟨f1, f2, f3, f4, f5⟩ := c.main41f I sc hh4
  have hH5 : L.H 5 < 5782/1000 := by
    rcases Nat.lt_or_ge P.S.card 5 with h | h
    · have hn : P.S.card = 4 := by omega
      have := L.H_top
      rw [hn] at this
      rw [show (5:ℕ) = 4 + 1 from rfl, this]; norm_num
    · have := hS.h11 5 (by norm_num) h
      have := (abs_lt.1 this).2
      push_cast at this
      linarith
  have hgap := ((L.gap I hS.hHQ 4 hn4).2.1 (by norm_num)).1
  have hw4 := c.w_eq
  have h15 := hS.eq15
  have hPr1 := hS.Pr_one
  have hr12 : P.r12 L = P.Pr (fun l => [L.v 1, L.v 2] <+: l) := rfl
  set s := 1 - P.pf (L.v 2) with hs_def
  have hs0 : 0 < s := by linarith
  set R := P.Pr (fun l => [L.v 1, L.v 2] <+: l) with hR_def
  have hRq : R ≤ 6141/20000 := sc.hr
  have hξ : 0 ≤ 6141/13859 - R / s := by
    have : R / s ≤ 6141/13859 := by rw [div_le_iff₀ hs0]; linarith
    linarith
  have hRs : 4245/10000 < R / s := by rw [lt_div_iff₀ hs0]; linarith
  -- `h_1 < 1.323`
  have hh1 : P.h (L.v 1) < 1326/1000 := by
    have h1 := h15.1
    have hts : P.pf (L.v 2) / s ≤ 6141/13859 := by rw [div_le_iff₀ hs0]; linarith
    have e : (P.pf (L.v 2) - P.r12 L) / (1 - P.pf (L.v 2)) = P.pf (L.v 2) / s - R / s := by
      rw [hr12, ← hs_def, sub_div]
    rw [e] at h1
    linarith
  have hh1' := h15.2.2.1
  have hw4' : P.w (L.v 4) = P.h (L.v 4) - P.h (L.v 1) := hw4
  -- the dual cut
  obtain ⟨hX, hSX⟩ := q4_dual_cut (L := L) hn4
  set X := (Finset.range (P.S.card - 3)).image (fun j => L.dual.v (P.S.card - 3 - j)) with hX_def
  have hXd : P.dual.IsIdeal X := L.dual.ideal_range (m := P.S.card - 3)
    (show P.S.card - 3 ≤ P.dual.S.card by show P.S.card - 3 ≤ P.S.card; omega)
  have hv4 : L.dual.v (P.S.card - 3) = L.v 4 := by
    show L.v (P.S.card + 1 - (P.S.card - 3)) = _
    congr 1; omega
  have hHdm : L.dual.H (P.S.card - 3) = P.S.card + 1 - L.H 4 := by
    rw [L.dual_H (by omega) (by omega), show P.S.card + 1 - (P.S.card - 3) = 4 by omega]
  have hHdm1 : L.dual.H (P.S.card - 3 - 1) = P.S.card + 1 - L.H 5 := by
    rcases Nat.lt_or_ge P.S.card 5 with h | h
    · have hn : P.S.card = 4 := by omega
      rw [hn, show 4 - 3 - 1 = 0 by rfl, L.dual.H_zero]
      have := L.H_top
      rw [hn] at this
      rw [show (5:ℕ) = 4 + 1 from rfl, this]; push_cast; ring
    · rw [L.dual_H (by omega) (by omega), show P.S.card + 1 - (P.S.card - 3 - 1) = 5 by omega]
  set g := P.pi (L.v 4) {L.v 1, L.v 2, L.v 3} with hg_def
  have hg0 : 0 ≤ g := s45_pi_nonneg _ _
  have hlam : P.dual.lam X (L.v 4) = g := by rw [q4_dual_lam hX, hSX]
  have hGam : P.dual.Gam X (L.v 4) = ∑ cc ∈ Finset.range P.S.card,
      P.Ex (fun l => min g (P.pi (L.v 4) (l.take cc).toFinset)) := by
    rw [q4_dual_Gam hX, hSX]
  have hcut := c.cut_bound2 hg0
  have hE3 := c.pr_E3
  have hEx := c.ex_E3_le
  have hkjc := c.kj_count
  have hkjq := sc.hkj
  rw [c.pr21k] at hkjc
  have hslk := c.slk_lb I hX hSX hXd
  have hgeq := c.g_eq
  -- real bounds for (9b)
  have hα := (sec41_alpha (c.base_of I sc)).2
  have hsum3 := sc.hsum
  have hhk : P.pi (L.v 4) {L.v 1, L.v 2} * R = P.Pr (fun l => [L.v 1, L.v 2, L.v 4] <+: l) := by
    rw [c.pr12k_eq]; ring
  have hR0 : 0 ≤ R := Pr_nonneg _ _
  have hCup : P.Pr (fun l => [L.v 1, L.v 2, L.v 4] <+: l) ≤ 287/1000 * R := by
    rw [← hhk]; nlinarith
  have hClo : 210/1000 * R ≤ P.Pr (fun l => [L.v 1, L.v 2, L.v 4] <+: l) := by
    rw [← hhk]; nlinarith
  have hAj : P.Pr (fun l => [L.v 1, L.v 3] <+: l) < 375/1000 * s := by
    rw [div_lt_iff₀ hs0] at hα; linarith
  have hα34 := (sec41_alpha (c.base_of I sc)).1
  have hAj34 : 34/100 * s < P.Pr (fun l => [L.v 1, L.v 3] <+: l) := by
    rw [lt_div_iff₀ hs0] at hα34; linarith
  have hFge := sc.hFge
  have hAk0 : 0 ≤ P.Pr (fun l => [L.v 1, L.v 4] <+: l) := Pr_nonneg _ _
  have hF34 : 34/100 * P.Pr (fun l => [L.v 1, L.v 4] <+: l) ≤
      P.Pr (fun l => [L.v 1, L.v 3, L.v 4] <+: l) := by
    have h1 : s * (34/100 * P.Pr (fun l => [L.v 1, L.v 4] <+: l)) ≤
        s * P.Pr (fun l => [L.v 1, L.v 3, L.v 4] <+: l) := by
      nlinarith [mul_le_mul_of_nonneg_right hAj34.le hAk0]
    exact le_of_mul_le_mul_left h1 hs0
  have hss := sc.hs
  have hqs : (6141:ℝ)/20000 ≤ 6141/13859 * s := by linarith
  have hRQ : R ≤ 6141/13859 * s := by
    have := hξ
    rw [sub_nonneg, div_le_iff₀ hs0] at this
    linarith
  have hRs' : 4245/10000 * s < R := by rw [lt_div_iff₀ hs0] at hRs; linarith
  -- the hypotheses of the local conclusion of Section 2 in the dual
  have hHQd := P.HQ_dual hS.hHQ
  apply P.dual.displacement_local_P I hHQd L.dual (m := P.S.card - 3) (by omega)
    (show P.S.card - 3 ≤ P.S.card by omega) ?_ (6141/13859 - R / s) hξ
  · rw [hHdm, Nat.cast_sub (by omega : 3 ≤ P.S.card), hH4]; push_cast; linarith
  · rw [hHdm, hHdm1, hH4]
    rw [hw4', hH4] at hgap
    simp only [show (4:ℕ) + 1 = 5 from rfl] at hgap
    linarith
  · rw [hv4, hGam, hHdm, Nat.cast_sub (by omega : 3 ≤ P.S.card), hH4]
    rw [hPr1, c.pr21, c.pr21k, hE3] at hcut
    have hrt : R ≤ P.pf (L.v 2) := hS.r_le
    have hgD : g * P.Pr (fun l => [L.v 1, L.v 2, L.v 3] <+: l) =
        P.Pr (fun l => [L.v 1, L.v 2, L.v 4] <+: l) * P.pi (L.v 3) {L.v 1, L.v 2, L.v 4} := by
      rw [mul_comm, hgeq]
    have hY : 255/100 ≤ 2 + (P.h (L.v 4) - 4) := by linarith
    have hf5 := f5 g _ hg0 hgD (by linarith) hY
    have hgY : g * (P.h (L.v 4) - P.h (L.v 1) - s) ≤ g * (2 + (P.h (L.v 4) - 4)) :=
      mul_le_mul_of_nonneg_left (by linarith) hg0
    push_cast
    linarith only [hgY, hcut, hslk, hf5, hEx, hkjc, hkjq, hqs]
  · intro hm1 hlam5
    have hn5 : 5 ≤ P.S.card := by omega
    have hv5 : L.dual.v (P.S.card - 3 - 1) = L.v 5 := by
      show L.v (P.S.card + 1 - (P.S.card - 3 - 1)) = _
      congr 1; omega
    rw [hv5, q4_dual_lam hX, hSX] at hlam5
    rw [hv4, hv5, dual_Ex, dual_Pr]
    have hb5 : P.below (L.v 5) ⊆ {L.v 1, L.v 2, L.v 3} := by
      by_contra hb
      rw [q4_pi_eq_zero hb] at hlam5
      exact lt_irrefl _ hlam5
    have h5S : L.v 5 ∈ P.S := L.mem 5 (by norm_num) hn5
    have hne : ∀ y, 1 ≤ y → y ≤ 2 → L.v 5 ≠ L.v y := fun y hy1 hy2 h =>
      absurd (L.inj (by norm_num) hn5 hy1 (by omega) h) (by omega)
    have hnmin : ¬ P.IsMin (L.v 5) := fun h => by
      rcases (hS.hmin _).1 h with h | h
      · exact hne 1 le_rfl (by norm_num) h
      · exact hne 2 (by norm_num) le_rfl h
    have hz : L.v 2 ∈ P.below (L.v 5) ∨ L.v 3 ∈ P.below (L.v 5) := by
      by_contra hcon
      push Not at hcon
      have hsub : P.below (L.v 5) ⊆ {L.v 1} := by
        intro z hz
        have := hb5 hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at this
        rcases this with h | h | h
        · rw [h]; exact Finset.mem_singleton_self _
        · rw [h] at hz; exact absurd hz hcon.1
        · rw [h] at hz; exact absurd hz hcon.2
      rcases Finset.subset_singleton_iff.1 hsub with he | he
      · apply hnmin
        refine ⟨h5S, fun z hz hlt => ?_⟩
        have : z ∈ P.below (L.v 5) := Finset.mem_filter.2 ⟨hz, hlt⟩
        rw [he] at this
        exact absurd this (Finset.notMem_empty _)
      · have h5T : 5 ∈ P.TL L := Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨by norm_num, hn5⟩, he⟩
        rw [hT] at h5T
        simp at h5T
    rcases hz with hz | hz
    · obtain ⟨b1, b2⟩ := c.b9_2 hz
      constructor
      · refine le_trans ?_ b1
        linarith only [hF34, hAj, hsum3, hCup, hRQ, hss]
      · refine le_trans ?_ b2
        linarith only [hAj, hsum3, hCup, hRQ, hss]
    · obtain ⟨b1, b2⟩ := c.b9_j hz
      constructor
      · refine le_trans ?_ b1
        linarith only [hClo, hRs', hAj, hsum3, hRQ, hss]
      · refine le_trans ?_ b2
        linarith only [hClo, hRs', hss]
  · intro i hi1 hi2
    change i ≤ P.S.card at hi2
    rw [L.dual_H hi1 hi2]
    have h := hS.h11 (P.S.card + 1 - i) (by omega) (by omega)
    have e : ((P.S.card + 1 - i : ℕ) : ℝ) = (P.S.card : ℝ) + 1 - i := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    rw [e] at h
    rw [show (P.S.card : ℝ) + 1 - L.H (P.S.card + 1 - i) - i =
      -(L.H (P.S.card + 1 - i) - ((P.S.card : ℝ) + 1 - i)) by ring, abs_neg]
    exact h

end

/-- Section 4.1. -/
theorem sec4_two {I : Inputs} {L : P.Lab} (hS : P.S45 I L) {j k : ℕ} (hjk : j < k)
    (hT : P.TL L = {j, k}) : False :=
  q4_sec4_two hS hjk hT

end FP

end OneThird
