import OneThird.Setup45
import OneThird.Sec2b
import OneThird.Sec4AuxB

/-!
# §4.1 of the proof (Section 6.1 of the paper): `|T| = 2`

`Q4Cfg` collects the configuration `T = {j, k}`; the counts of §4.1.1–4.1.2 (`count_kx` for
`k = 4`, `kj_bound2`, `J_ge_sum`, `Q4U_succ`, `Q4U1_le`, `Q4J1_le`, `mean_part`) feed the real-number
lemma `sec41_main` (`Sec4AuxB.lean`).  The final contradiction (4.1.6) uses the local conclusion of
Section 2 in the dual poset (`displacement_local_P` in `Sec2b.lean`): the dual `Γ_0`, `λ_0` are
written through the cuts of the original extensions (`q4_dual_Gam`, `q4_dual_lam`), and the four
cuts `1, 12, 21, 1j` are bounded in `Q4Cfg.cut_bound`.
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

theorem q4_trunc (r : ℕ) (hr : 3 ≤ r) :
    7 - ∑ m ∈ Finset.range 6, ((6:ℝ) - m) * (if r = m + 3 then 1 else 0) ≤ (r : ℝ) - 2 := by
  rcases Nat.lt_or_ge r 9 with h | h
  · interval_cases r <;> simp [Finset.sum_range_succ] <;> norm_num
  · rw [Finset.sum_eq_zero (fun m hm => by
      rw [ite_eq_right (by have := Finset.mem_range.1 hm; omega)]; ring)]
    have : (9:ℝ) ≤ r := by exact_mod_cast h
    linarith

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
  hs : 867 / 1250 ≤ s
  hPr1 : P.Pr (fun l => [v1] <+: l) = s
  hsum : P.Pr (fun l => [v1, vj] <+: l) + P.Pr (fun l => [v1, vk] <+: l) +
    P.Pr (fun l => [v1, v2] <+: l) = s
  hAj0 : 0 < P.Pr (fun l => [v1, vj] <+: l)
  hAk0 : 0 < P.Pr (fun l => [v1, vk] <+: l)
  hr0 : 0 < P.Pr (fun l => [v1, v2] <+: l)
  haj : P.Pr (fun l => [v1, vj] <+: l) ≤ 383 / 1250
  hak : P.Pr (fun l => [v1, vk] <+: l) ≤ 383 / 1250
  hr : P.Pr (fun l => [v1, v2] <+: l) ≤ 383 / 1250
  hCge : P.Pr (fun l => [v1, v2] <+: l) * P.Pr (fun l => [v1, vk] <+: l) ≤
    s * P.Pr (fun l => [v1, v2, vk] <+: l)
  hFge : P.Pr (fun l => [v1, vj] <+: l) * P.Pr (fun l => [v1, vk] <+: l) ≤
    s * P.Pr (fun l => [v1, vj, vk] <+: l)
  hDge : P.Pr (fun l => [v1, v2] <+: l) * P.Pr (fun l => [v1, vj] <+: l) ≤
    s * P.Pr (fun l => [v1, v2, vj] <+: l)
  hkj : P.prec vk vj ≤ 383 / 1250
  hj2 : P.prec vj v2 ≤ 383 / 1250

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
  have hq : (383:ℝ) / 1250 ≤ s * (383 / 867) := by linarith [sc.hs]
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
    (hxj : x ≠ vj) (hxk : x ≠ vk) (hkx : P.prec vk x ≤ 383 / 1250) : False := by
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

/-- §4.1.3–4.1.6, normalized: the conclusions of `sec41_main`. -/
theorem main41n (I : Inputs) (sc : Q4Sc P v1 v2 vj vk s) :
    273/100 * (1 + 383/867) < 14 * (P.Pr (fun l => [v1, v2] <+: l) / s) -
        2 * (P.Pr (fun l => [v1, v2, vk] <+: l) / s) *
          G41 (∑ w ∈ P.above vk, P.pi w {v1, v2, vk}) +
        7 * (P.Pr (fun l => [v1, vj] <+: l) / s) - P.Pr (fun l => [v1, vj, vk] <+: l) / s *
          G41 (∑ w ∈ Q4V P v1 v2 vj vk, P.pi w {v1, vj, vk}) ∧
      P.Pr (fun l => [v1, v2, vk] <+: l) / s * P.pi vj {v1, v2, vk} <
        261/1000 * (P.Pr (fun l => [v1, v2, vj] <+: l) / s) ∧
      P.Pr (fun l => [v1, vj, vk] <+: l) / s < 88/1000 ∧
      429/1000 < P.Pr (fun l => [v1, v2] <+: l) / s ∧
      P.Pr (fun l => [v1, vk] <+: l) / s + 2 * (P.Pr (fun l => [v1, v2, vk] <+: l) / s) +
          P.Pr (fun l => [v1, vj, vk] <+: l) / s -
        261/1000 * (2 * (P.Pr (fun l => [v1, v2] <+: l) / s) + P.Pr (fun l => [v1, vj] <+: l) / s) ≤
        14/100 * (1 + P.Pr (fun l => [v1, v2] <+: l) / s) := by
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
      ∑ i ∈ Finset.range P.S.card, P.Pr (Q4J v1 v2 vj vk i) ≤ 383 / 1250 := by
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
  have mt := c.mean_total
  have mp12 := c.mean_part I (P.above vk) (subset_refl _) c.seg12k (Or.inl rfl) c.s1 c.s2
    c.k1.symm c.k2.symm
  have mp21 := c.mean_part I (P.above vk) (subset_refl _) c.seg21k (Or.inr rfl) c.s2 c.s1
    c.k2.symm c.k1.symm
  have mp1j := c.mean_part I (Q4V P v1 v2 vj vk) (fun w hw => c.V_above hw) c.seg1jk (Or.inl rfl)
    c.s1 c.jS c.k1.symm c.njk
  rw [c.pr21, c.pr21k, show ({v2, v1, vk} : Finset α) = {v1, v2, vk} from Finset.insert_comm _ _ _]
    at mp21
  have base := c.base_of I sc
  have hkj := sc.hkj
  have hss := sc.hs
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
  have hsJ' : Aj + ∑ i ∈ Finset.range n, Ja i ≤ 383 / 1250 := hsJ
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
  apply sec41_main base (a := a) (u := u) (v := v) (U1 := Ua 1 / s) (J1 := Ja 1 / s)
    (J2 := Ja 2 / s) (SU := (∑ i ∈ Finset.range n, Ua i) / s)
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

/-- §4.1.3–4.1.6, unnormalized. -/
theorem main41f (I : Inputs) (sc : Q4Sc P v1 v2 vj vk s) :
    273/100 < P.h vk - 2 ∧
      P.Pr (fun l => [v1, v2, vk] <+: l) * P.pi vj {v1, v2, vk} <
        261/1000 * P.Pr (fun l => [v1, v2, vj] <+: l) ∧
      P.Pr (fun l => [v1, vj, vk] <+: l) < 88/1000 * s ∧
      429/1000 * s < P.Pr (fun l => [v1, v2] <+: l) ∧
      P.Pr (fun l => [v1, vk] <+: l) + 2 * P.Pr (fun l => [v1, v2, vk] <+: l) +
          P.Pr (fun l => [v1, vj, vk] <+: l) -
        261/1000 * (2 * P.Pr (fun l => [v1, v2] <+: l) + P.Pr (fun l => [v1, vj] <+: l)) ≤
        14/100 * (s + P.Pr (fun l => [v1, v2] <+: l)) := by
  have hs0 : 0 < s := lt_of_lt_of_le (by norm_num) sc.hs
  have hss := sc.hs
  obtain ⟨c1, c2, c3, c4, c5⟩ := c.main41n I sc
  have mt := c.mean_total
  have mp12 := c.mean_part I (P.above vk) (subset_refl _) c.seg12k (Or.inl rfl) c.s1 c.s2
    c.k1.symm c.k2.symm
  have mp21 := c.mean_part I (P.above vk) (subset_refl _) c.seg21k (Or.inr rfl) c.s2 c.s1
    c.k2.symm c.k1.symm
  have mp1j := c.mean_part I (Q4V P v1 v2 vj vk) (fun w hw => c.V_above hw) c.seg1jk (Or.inl rfl)
    c.s1 c.jS c.k1.symm c.njk
  rw [c.pr21, c.pr21k, show ({v2, v1, vk} : Finset α) = {v1, v2, vk} from Finset.insert_comm _ _ _]
    at mp21
  set u := ∑ w ∈ P.above vk, P.pi w {v1, v2, vk}
  set v := ∑ w ∈ Q4V P v1 v2 vj vk, P.pi w {v1, vj, vk}
  set R := P.Pr (fun l => [v1, v2] <+: l)
  set Cs := P.Pr (fun l => [v1, v2, vk] <+: l)
  set Ds := P.Pr (fun l => [v1, v2, vj] <+: l)
  set Aj := P.Pr (fun l => [v1, vj] <+: l)
  set Ak := P.Pr (fun l => [v1, vk] <+: l)
  set Fs := P.Pr (fun l => [v1, vj, vk] <+: l)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have e : s * (14 * (R / s) - 2 * (Cs / s) * G41 u + 7 * (Aj / s) - Fs / s * G41 v) =
        14 * R - 2 * Cs * G41 u + 7 * Aj - Fs * G41 v := by field_simp
    have h1 := mul_lt_mul_of_pos_left c1 hs0
    rw [e] at h1
    nlinarith
  · have h1 := mul_lt_mul_of_pos_left c2 hs0
    have e1 : s * (Cs / s * P.pi vj {v1, v2, vk}) = Cs * P.pi vj {v1, v2, vk} := by field_simp
    have e2 : s * (261/1000 * (Ds / s)) = 261/1000 * Ds := by field_simp
    rw [e1, e2] at h1; exact h1
  · rw [div_lt_iff₀ hs0] at c3; linarith
  · rw [lt_div_iff₀ hs0] at c4; linarith
  · have h1 := mul_le_mul_of_nonneg_left c5 hs0.le
    have e1 : s * (Ak / s + 2 * (Cs / s) + Fs / s - 261/1000 * (2 * (R / s) + Aj / s)) =
        Ak + 2 * Cs + Fs - 261/1000 * (2 * R + Aj) := by field_simp
    have e2 : s * (14/100 * (1 + R / s)) = 14/100 * (s + R) := by field_simp
    rw [e1, e2] at h1; exact h1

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
  obtain ⟨f1, f2, f3, f4, f5⟩ := c.main41f I sc
  have hn4 : 4 ≤ P.S.card := hk3.2
  -- heights
  have hH4 : L.H 4 = P.h (L.v 4) := L.H_of_le (by norm_num) hn4
  have hH5 : L.H 5 < 5812/1000 := by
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
  set s := 1 - P.pf (L.v 2) with hs_def
  have hs0 : 0 < s := by linarith
  have hh1 : P.h (L.v 1) ≤ 1250/867 := by
    have h1 := h15.2.1
    have : 1 / s ≤ 1250/867 := by rw [div_le_iff₀ hs0]; linarith
    linarith
  have hw4' : P.w (L.v 4) = P.h (L.v 4) - P.h (L.v 1) := hw4
  -- the dual cut
  obtain ⟨hX, hSX⟩ := q4_dual_cut (L := L) hn4
  set X := (Finset.range (P.S.card - 3)).image (fun j => L.dual.v (P.S.card - 3 - j)) with hX_def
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
  have hcut := c.cut_bound hg0
  have hgeq := c.g_eq
  have hD0 : 0 < P.Pr (fun l => [L.v 1, L.v 2, L.v 3] <+: l) := by
    have h1 := sc.hDge
    have := mul_pos sc.hr0 sc.hAj0
    nlinarith
  have hg261 : g < 261/1000 := by
    by_contra hc
    push Not at hc
    have := mul_le_mul_of_nonneg_left hc hD0.le
    rw [hgeq] at this
    linarith
  -- the hypotheses of the local conclusion of Section 2 in the dual
  have hHQd := P.HQ_dual hS.hHQ
  apply P.dual.displacement_local_P I hHQd L.dual (m := P.S.card - 3) (by omega)
    (show P.S.card - 3 ≤ P.S.card by omega)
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
  · rw [hHdm, Nat.cast_sub (by omega : 3 ≤ P.S.card), hH4]; push_cast; linarith
  · rw [hHdm, hHdm1, hH4]
    rw [hw4', hH4] at hgap
    simp only [show (4:ℕ) + 1 = 5 from rfl] at hgap
    linarith
  · rw [hv4, hlam, hGam, hHdm, hHdm1, Nat.cast_sub (by omega : 3 ≤ P.S.card), hH4]
    rw [hPr1, c.pr21, c.pr21k] at hcut
    have hrt : P.Pr (fun l => [L.v 1, L.v 2] <+: l) ≤ P.pf (L.v 2) := hS.r_le
    have hr1 := sc.hr
    have haj1 := sc.haj
    have hh1' := h15.2.2.1
    have hx1 : L.H 5 - P.h (L.v 4) - 8148/10000 ≤ 2672/10000 := by linarith
    have hY : 0 ≤ P.h (L.v 4) - P.h (L.v 1) - s - 2 * P.Pr (fun l => [L.v 1, L.v 2] <+: l) -
        P.Pr (fun l => [L.v 1, L.v 3] <+: l) - (29/100 + (L.H 5 - P.h (L.v 4) - 8148/10000)) := by
      linarith
    have hgY := mul_le_mul_of_nonneg_right hg261.le hY
    push_cast
    nlinarith [hgY, hcut, f5]

end

/-- Section 4.1. -/
theorem sec4_two {I : Inputs} {L : P.Lab} (hS : P.S45 I L) {j k : ℕ} (hjk : j < k)
    (hT : P.TL L = {j, k}) : False :=
  q4_sec4_two hS hjk hT

end FP

end OneThird
