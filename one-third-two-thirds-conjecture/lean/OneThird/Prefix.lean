import OneThird.Insert
import OneThird.Inputs

/-!
# Initial segments

Conditioning on an initial segment `u` leaves a uniform extension of `P` with `set(u)` deleted.
-/

open Finset

namespace OneThird

open scoped Classical

variable {α : Type} [DecidableEq α]

namespace FP

variable (P : FP α)

/-- `P` with the set `J` deleted. -/
def del (J : Finset α) : FP α := P.restrict (P.S \ J)

/-- `u` is a legal initial segment of an extension of `P`. -/
def IsSeg (u : List α) : Prop := P.IsIdeal u.toFinset ∧ (P.restrict u.toFinset).IsExt u

theorem pfx_append_mem {u v : List α} (hu : P.IsSeg u) (hv : v ∈ (P.del u.toFinset).ext) :
    u ++ v ∈ P.ext := by
  obtain ⟨⟨hsub, hdown⟩, hnd, hmem, hpw⟩ := hu
  obtain ⟨hnd', hmem', hpw'⟩ := (P.del u.toFinset).mem_ext.1 hv
  have hmem2 : ∀ x, x ∈ v ↔ x ∈ P.S ∧ x ∉ u := by
    intro x
    rw [hmem' x]
    show x ∈ P.S \ u.toFinset ↔ _
    simp
  apply P.mem_ext.2
  refine ⟨?_, ?_, ?_⟩
  · rw [List.nodup_append]
    refine ⟨hnd, hnd', ?_⟩
    rintro a ha b hb rfl
    exact ((hmem2 a).1 hb).2 ha
  · intro x
    rw [List.mem_append, hmem2]
    constructor
    · rintro (h | h)
      · exact hsub (List.mem_toFinset.2 h)
      · exact h.1
    · intro h
      by_cases hx : x ∈ u
      · exact Or.inl hx
      · exact Or.inr ⟨h, hx⟩
  · rw [List.pairwise_append]
    refine ⟨hpw, hpw', ?_⟩
    intro a ha b hb hba
    have := hdown a (List.mem_toFinset.2 ha) b ((hmem2 b).1 hb).1 hba
    exact ((hmem2 b).1 hb).2 (List.mem_toFinset.1 this)

theorem pfx_del_mem {u v : List α} (h : u ++ v ∈ P.ext) : v ∈ (P.del u.toFinset).ext := by
  obtain ⟨hnd, hmem, hpw⟩ := P.mem_ext.1 h
  rw [List.nodup_append] at hnd
  rw [List.pairwise_append] at hpw
  apply (P.del u.toFinset).mem_ext.2
  refine ⟨hnd.2.1, ?_, hpw.2.1⟩
  intro x
  show x ∈ v ↔ x ∈ P.S \ u.toFinset
  rw [Finset.mem_sdiff, List.mem_toFinset, ← hmem x, List.mem_append]
  constructor
  · intro hx
    exact ⟨Or.inr hx, fun hu => hnd.2.2 x hu x hx rfl⟩
  · rintro ⟨h1 | h1, h2⟩
    · exact absurd h1 h2
    · exact h1

theorem pfx_isSeg {u v : List α} (h : u ++ v ∈ P.ext) : P.IsSeg u := by
  obtain ⟨hnd, hmem, hpw⟩ := P.mem_ext.1 h
  rw [List.nodup_append] at hnd
  rw [List.pairwise_append] at hpw
  refine ⟨⟨?_, ?_⟩, hnd.1, ?_, hpw.1⟩
  · intro x hx
    exact (hmem x).1 (List.mem_append_left _ (List.mem_toFinset.1 hx))
  · intro a ha z hz hza
    rw [List.mem_toFinset] at ha ⊢
    have hzl := (hmem z).2 hz
    rw [List.mem_append] at hzl
    rcases hzl with hzl | hzl
    · exact hzl
    · exact absurd hza (hpw.2.2 a ha z hzl)
  · intro x
    show x ∈ u ↔ x ∈ u.toFinset
    simp

theorem pfx_isSeg_of_prefix {l u : List α} (hl : l ∈ P.ext) (h : u <+: l) : P.IsSeg u := by
  obtain ⟨v, rfl⟩ := h
  exact pfx_isSeg P hl

theorem sum_prefix {u : List α} (hu : P.IsSeg u) (F : List α → ℝ) :
    ∑ l ∈ P.ext.filter (fun l => u <+: l), F l = ∑ l' ∈ (P.del u.toFinset).ext, F (u ++ l') := by
  apply Finset.sum_nbij' (fun l => l.drop u.length) (fun l' => u ++ l')
  · intro l hl
    rw [Finset.mem_filter] at hl
    obtain ⟨hl, v, rfl⟩ := hl
    rw [List.drop_left]
    exact pfx_del_mem P hl
  · intro l' hl'
    rw [Finset.mem_filter]
    exact ⟨pfx_append_mem P hu hl', List.prefix_append _ _⟩
  · intro l hl
    rw [Finset.mem_filter] at hl
    obtain ⟨_, v, rfl⟩ := hl
    rw [List.drop_left]
  · intro l' _
    exact List.drop_left
  · intro l hl
    rw [Finset.mem_filter] at hl
    obtain ⟨_, v, rfl⟩ := hl
    rw [List.drop_left]

theorem Pr_prefix {u : List α} (hu : P.IsSeg u) :
    P.Pr (fun l => u <+: l) = ((P.del u.toFinset).e : ℝ) / P.e := by
  unfold Pr cnt
  congr 1
  have := sum_prefix P hu (fun _ => (1 : ℝ))
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at this
  unfold FP.e
  convert this using 3
  ext l
  simp only [Finset.mem_filter]

/-- Two initial segments with the same set have the same probability. -/
theorem Pr_prefix_eq {u u' : List α} (hu : P.IsSeg u) (hu' : P.IsSeg u')
    (h : u.toFinset = u'.toFinset) : P.Pr (fun l => u <+: l) = P.Pr (fun l => u' <+: l) := by
  rw [Pr_prefix P hu, Pr_prefix P hu', h]

omit [DecidableEq α] in
theorem pfx_head_iff (l : List α) (a : α) : l.head? = some a ↔ [a] <+: l := by
  cases l with
  | nil => simp
  | cons x t =>
    simp only [List.head?_cons, Option.some.injEq, List.cons_prefix_cons, List.nil_prefix,
      and_true]
    exact eq_comm

/-- `π_a(J) = e(P \ (J + a)) / e(P \ J)` for `a` available after the ideal `J`. -/
theorem pi_eq {J : Finset α} (hJ : P.IsIdeal J) {a : α} (ha : a ∈ P.S) (haJ : a ∉ J)
    (hb : P.below a ⊆ J) : P.pi a J = ((P.del (insert a J)).e : ℝ) / (P.del J).e := by
  have hseg : IsSeg (P.del J) [a] := by
    have h1 : ([a] : List α).toFinset = {a} := by simp
    rw [IsSeg, h1]
    refine ⟨⟨?_, ?_⟩, List.nodup_singleton a, ?_, List.pairwise_singleton _ _⟩
    · intro x hx
      rw [Finset.mem_singleton] at hx
      subst hx
      show x ∈ P.S \ J
      exact Finset.mem_sdiff.2 ⟨ha, haJ⟩
    · intro x hx z hz hzx
      rw [Finset.mem_singleton] at hx
      subst hx
      exfalso
      have hz' : z ∈ P.S \ J := hz
      rw [Finset.mem_sdiff] at hz'
      exact hz'.2 (hb (Finset.mem_filter.2 ⟨hz'.1, hzx⟩))
    · intro x
      show x ∈ [a] ↔ x ∈ ({a} : Finset α)
      simp
  unfold FP.pi
  have h2 := Pr_prefix (P.del J) hseg
  have h3 : (P.restrict (P.S \ J)).Pr (fun l => l.head? = some a) =
      (P.del J).Pr (fun l => [a] <+: l) := by
    apply FP.Pr_congr
    intro l _
    exact pfx_head_iff l a
  rw [h3, h2]
  congr 3
  show P.restrict ((P.S \ J) \ ([a] : List α).toFinset) = P.restrict (P.S \ insert a J)
  congr 1
  ext x
  simp only [Finset.mem_sdiff, List.mem_toFinset, List.mem_singleton, Finset.mem_insert]
  tauto

theorem pfx_isSeg_append {u : List α} (hu : P.IsSeg u) {a : α} (ha : a ∈ P.S)
    (hau : a ∉ u) (hb : P.below a ⊆ u.toFinset) : P.IsSeg (u ++ [a]) := by
  obtain ⟨⟨hsub, hdown⟩, hnd, hmem, hpw⟩ := hu
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · intro x hx
    rw [List.mem_toFinset, List.mem_append, List.mem_singleton] at hx
    rcases hx with hx | rfl
    · exact hsub (List.mem_toFinset.2 hx)
    · exact ha
  · intro x hx z hz hzx
    rw [List.mem_toFinset, List.mem_append, List.mem_singleton] at hx
    rw [List.mem_toFinset, List.mem_append]
    rcases hx with hx | rfl
    · exact Or.inl (List.mem_toFinset.1 (hdown x (List.mem_toFinset.2 hx) z hz hzx))
    · exact Or.inl (List.mem_toFinset.1 (hb (Finset.mem_filter.2 ⟨hz, hzx⟩)))
  · rw [List.nodup_append]
    refine ⟨hnd, List.nodup_singleton a, ?_⟩
    rintro x hx y hy rfl
    rw [List.mem_singleton] at hy
    exact hau (hy ▸ hx)
  · intro x
    show x ∈ u ++ [a] ↔ x ∈ (u ++ [a]).toFinset
    simp only [List.mem_toFinset]
  · rw [List.pairwise_append]
    refine ⟨hpw, List.pairwise_singleton _ _, ?_⟩
    intro x hx y hy hyx
    rw [List.mem_singleton] at hy
    subst hy
    exact hau (List.mem_toFinset.1 (hdown x (List.mem_toFinset.2 hx) y ha hyx))

/-- Chain rule for initial segments. -/
theorem Pr_prefix_append {u : List α} (hu : P.IsSeg u) {a : α} (ha : a ∈ P.S)
    (hau : a ∉ u) (hb : P.below a ⊆ u.toFinset) :
    P.Pr (fun l => u ++ [a] <+: l) = P.Pr (fun l => u <+: l) * P.pi a u.toFinset := by
  have hu' := pfx_isSeg_append P hu ha hau hb
  rw [Pr_prefix P hu', Pr_prefix P hu,
    pi_eq P hu.1 ha (fun h => hau (List.mem_toFinset.1 h)) hb]
  have h1 : (u ++ [a]).toFinset = insert a u.toFinset := by
    ext x
    simp only [List.mem_toFinset, List.mem_append, List.mem_singleton, Finset.mem_insert]
    tauto
  rw [h1]
  have h2 := (P.del u.toFinset).e_pos_real
  field_simp

theorem pfx_sum_ind (Q : FP α) (E : List α → Prop) [DecidablePred E] :
    ∑ l ∈ Q.ext, (if E l then (1 : ℝ) else 0) = Q.Pr E * Q.e := by
  rw [Q.Pr_eq_sum, div_mul_cancel₀ _ (ne_of_gt Q.e_pos_real)]
  apply Finset.sum_congr rfl
  intro l _
  by_cases h : E l <;> simp [h]

theorem pfx_length {l : List α} (hl : l ∈ P.ext) : l.length = P.S.card :=
  (P.mem_ext.1 hl).length

theorem pfx_isSeg_take {l : List α} (hl : l ∈ P.ext) (k : ℕ) : P.IsSeg (l.take k) := by
  apply pfx_isSeg P (v := l.drop k)
  rw [List.take_append_drop]
  exact hl

theorem pfx_cond {l u : List α} {a : α} (hl : l ∈ P.ext) (h : u ++ [a] <+: l) :
    a ∉ u ∧ P.below a ⊆ u.toFinset ∧ a ∈ P.S := by
  obtain ⟨r, rfl⟩ := h
  obtain ⟨hnd, hmem, hpw⟩ := P.mem_ext.1 hl
  have haS : a ∈ P.S := (hmem a).1 (by simp)
  refine ⟨?_, ?_, haS⟩
  · intro hau
    rw [List.append_assoc, List.nodup_append] at hnd
    exact hnd.2.2 a hau a (by simp) rfl
  · intro z hz
    simp only [FP.below, Finset.mem_filter] at hz
    rw [List.mem_toFinset]
    have hzl := (hmem z).2 hz.1
    rw [List.pairwise_append] at hpw
    simp only [List.mem_append, List.mem_singleton] at hzl
    rcases hzl with (hzl | rfl) | hzl
    · exact hzl
    · exact absurd hz.2 (P.irrefl _)
    · exact absurd hz.2 (hpw.2.2 a (by simp) z hzl)

omit [DecidableEq α] in
theorem pfx_next_iff {l u : List α} {a : α} {k : ℕ} (hlen : u.length = k) :
    (l.take k = u ∧ l[k]? = some a) ↔ u ++ [a] <+: l := by
  constructor
  · rintro ⟨h1, h2⟩
    rw [List.prefix_iff_eq_take]
    simp only [List.length_append, List.length_singleton, hlen]
    rw [List.take_add_one, h1, h2]
    rfl
  · rintro ⟨r, rfl⟩
    rw [List.append_assoc, List.take_left' hlen]
    refine ⟨rfl, ?_⟩
    rw [List.getElem?_append_right (by omega)]
    simp [hlen]

/-- The element after the first `k` entries: conditionally on the first `k` entries, it is
`a` with probability `π_a` of their set (or `0` if `a` is not available). -/
theorem sum_next (k : ℕ) (a : α) (G : List α → ℝ) :
    ∑ l ∈ P.ext, G (l.take k) * (if l[k]? = some a then 1 else 0) =
      ∑ l ∈ P.ext, G (l.take k) *
        (if a ∉ (l.take k) ∧ P.below a ⊆ (l.take k).toFinset ∧ a ∈ P.S
          then P.pi a (l.take k).toFinset else 0) := by
  by_cases hk : k < P.S.card
  swap
  · apply Finset.sum_congr rfl
    intro l hl
    have hlen := pfx_length P hl
    have h1 : l[k]? = none := List.getElem?_eq_none (by omega)
    have h2 : l.take k = l := List.take_of_length_le (by omega)
    have h3 : ¬ (a ∉ l.take k ∧ P.below a ⊆ (l.take k).toFinset ∧ a ∈ P.S) := by
      rintro ⟨h4, -, h5⟩
      rw [h2] at h4
      exact h4 (((P.mem_ext.1 hl).2.1 a).2 h5)
    rw [ite_eq_right h3, h1]
    simp
  have hfib : ∀ f : List α → ℝ, ∑ l ∈ P.ext, f l =
      ∑ u ∈ P.ext.image (fun l => l.take k), ∑ l ∈ P.ext with l.take k = u, f l :=
    fun f => (Finset.sum_fiberwise_of_maps_to (fun l hl => Finset.mem_image_of_mem _ hl) f).symm
  rw [hfib, hfib]
  apply Finset.sum_congr rfl
  intro u hu
  obtain ⟨l0, hl0, rfl⟩ := Finset.mem_image.1 hu
  have hseg : P.IsSeg (l0.take k) := pfx_isSeg_take P hl0 k
  have hlen : (l0.take k).length = k := by
    rw [List.length_take, pfx_length P hl0]
    omega
  generalize l0.take k = u at hseg hlen ⊢
  rw [Finset.sum_filter, Finset.sum_filter]
  have e1 : ∀ l ∈ P.ext, (if l.take k = u then G (l.take k) *
      (if l[k]? = some a then (1 : ℝ) else 0) else 0) =
      G u * (if u ++ [a] <+: l then 1 else 0) := by
    intro l _
    by_cases h : l.take k = u
    · rw [ite_eq_left h, h]
      have hiff : l[k]? = some a ↔ u ++ [a] <+: l := by
        rw [← pfx_next_iff hlen, h]
        simp
      by_cases h2 : u ++ [a] <+: l
      · rw [ite_eq_left (hiff.2 h2), ite_eq_left h2]
      · rw [ite_eq_right (mt hiff.1 h2), ite_eq_right h2]
    · rw [ite_eq_right h, ite_eq_right (fun h' => h ((pfx_next_iff hlen).2 h').1), mul_zero]
  have e2 : ∀ l ∈ P.ext, (if l.take k = u then G (l.take k) *
      (if a ∉ l.take k ∧ P.below a ⊆ (l.take k).toFinset ∧ a ∈ P.S
        then P.pi a (l.take k).toFinset else 0) else 0) =
      G u * (if a ∉ u ∧ P.below a ⊆ u.toFinset ∧ a ∈ P.S then P.pi a u.toFinset else 0) *
        (if u <+: l then 1 else 0) := by
    intro l _
    have hiff : l.take k = u ↔ u <+: l := by
      rw [List.prefix_iff_eq_take, hlen]
      exact eq_comm
    by_cases h : l.take k = u
    · rw [ite_eq_left h, ite_eq_left (hiff.1 h), h, mul_one]
    · rw [ite_eq_right h, ite_eq_right (mt hiff.2 h), mul_zero]
  rw [Finset.sum_congr rfl e1, Finset.sum_congr rfl e2, ← Finset.mul_sum, ← Finset.mul_sum]
  rw [pfx_sum_ind P (fun l => u ++ [a] <+: l), pfx_sum_ind P (fun l => u <+: l)]
  have key : P.Pr (fun l => u ++ [a] <+: l) = P.Pr (fun l => u <+: l) *
      (if a ∉ u ∧ P.below a ⊆ u.toFinset ∧ a ∈ P.S then P.pi a u.toFinset else 0) := by
    by_cases hc : a ∉ u ∧ P.below a ⊆ u.toFinset ∧ a ∈ P.S
    · rw [ite_eq_left hc]
      exact Pr_prefix_append P hseg hc.2.2 hc.1 hc.2.1
    · rw [ite_eq_right hc, mul_zero, ← P.Pr_false]
      apply P.Pr_congr
      intro l hl
      simp only [iff_false]
      intro h
      exact hc (pfx_cond P hl h)
  rw [key]
  ring

theorem pfx_toFinset_of_mem {J : Finset α} {w : List α} (hw : w ∈ (P.restrict J).ext) :
    w.toFinset = J := by
  ext x
  rw [List.mem_toFinset]
  exact ((P.restrict J).mem_ext.1 hw).2.1 x

/-- Conditionally on the first `k` entries and the remaining ordered suffix, the first `k`
entries form a uniform extension of their set; in particular the probability that the
`k`-th entry is `a` can be replaced by `ρ`. -/
theorem sum_rho (k : ℕ) (a : α) (G : Finset α → List α → ℝ) :
    ∑ l ∈ P.ext, G (l.take k).toFinset (l.drop k) * P.rho (l.take k).toFinset {a} =
      ∑ l ∈ P.ext, G (l.take k).toFinset (l.drop k) *
        (if (l.take k).getLast? = some a then 1 else 0) := by
  have hfib : ∀ f : List α → ℝ, ∑ l ∈ P.ext, f l =
      ∑ p ∈ P.ext.image (fun l => ((l.take k).toFinset, l.drop k)),
        ∑ l ∈ P.ext with ((l.take k).toFinset, l.drop k) = p, f l :=
    fun f => (Finset.sum_fiberwise_of_maps_to (fun l hl => Finset.mem_image_of_mem _ hl) f).symm
  rw [hfib, hfib]
  apply Finset.sum_congr rfl
  intro p hp
  obtain ⟨l0, hl0, rfl⟩ := Finset.mem_image.1 hp
  have hseg0 : P.IsSeg (l0.take k) := pfx_isSeg_take P hl0 k
  have hv0 : l0.drop k ∈ (P.del (l0.take k).toFinset).ext := by
    apply pfx_del_mem P
    rw [List.take_append_drop]
    exact hl0
  have hcard0 : (l0.take k).length = ((l0.take k).toFinset).card :=
    (List.toFinset_card_of_nodup hseg0.2.1).symm
  have hle0 : (l0.take k).length ≤ k := by
    rw [List.length_take]
    exact min_le_left _ _
  have hlt0 : (l0.take k).length < k → l0.drop k = [] := by
    intro h
    rw [List.length_take] at h
    apply List.drop_of_length_le
    omega
  have hJ0 := hseg0.1
  generalize (l0.take k).toFinset = J at hseg0 hv0 hcard0 hJ0
  generalize l0.drop k = v at hv0 hlt0
  generalize (l0.take k).length = m at hcard0 hle0 hlt0
  -- properties of `w ++ v` for `w` an extension of `J`
  have htk : ∀ w ∈ (P.restrict J).ext, (w ++ v).take k = w ∧ (w ++ v).drop k = v := by
    intro w hw
    have hwl : w.length = m := by
      rw [hcard0]
      exact ((P.restrict J).mem_ext.1 hw).length
    by_cases hm : m = k
    · exact ⟨List.take_left' (hwl.trans hm), List.drop_left' (hwl.trans hm)⟩
    · have hv : v = [] := hlt0 (by omega)
      subst hv
      rw [List.append_nil]
      exact ⟨List.take_of_length_le (by omega), List.drop_of_length_le (by omega)⟩
  have hmem : ∀ w ∈ (P.restrict J).ext, w ++ v ∈ P.ext := by
    intro w hw
    have hwJ := pfx_toFinset_of_mem P hw
    apply pfx_append_mem P
    · refine ⟨hwJ ▸ hJ0, ?_⟩
      rw [hwJ]
      exact (P.restrict J).mem_ext.1 hw
    · rw [hwJ]
      exact hv0
  have hbij : ∀ f : List α → ℝ,
      ∑ l ∈ P.ext with ((l.take k).toFinset, l.drop k) = (J, v), f l =
        ∑ w ∈ (P.restrict J).ext, f (w ++ v) := by
    intro f
    apply Finset.sum_nbij' (fun l => l.take k) (fun w => w ++ v)
    · intro l hl
      rw [Finset.mem_filter, Prod.mk.injEq] at hl
      obtain ⟨hl, hJ, -⟩ := hl
      have h2 := (pfx_isSeg_take P hl k).2
      rw [hJ] at h2
      exact (P.restrict J).mem_ext.2 h2
    · intro w hw
      rw [Finset.mem_filter, (htk w hw).1, (htk w hw).2, pfx_toFinset_of_mem P hw]
      exact ⟨hmem w hw, rfl⟩
    · intro l hl
      rw [Finset.mem_filter, Prod.mk.injEq] at hl
      obtain ⟨-, -, hv⟩ := hl
      show l.take k ++ v = l
      rw [← hv, List.take_append_drop]
    · intro w hw
      exact (htk w hw).1
    · intro l hl
      rw [Finset.mem_filter, Prod.mk.injEq] at hl
      obtain ⟨-, -, hv⟩ := hl
      show f l = f (l.take k ++ v)
      rw [← hv, List.take_append_drop]
  rw [hbij, hbij]
  have e1 : ∀ w ∈ (P.restrict J).ext,
      G ((w ++ v).take k).toFinset ((w ++ v).drop k) * P.rho ((w ++ v).take k).toFinset {a} =
        G J v * P.rho J {a} := by
    intro w hw
    rw [(htk w hw).1, (htk w hw).2, pfx_toFinset_of_mem P hw]
  have e2 : ∀ w ∈ (P.restrict J).ext,
      G ((w ++ v).take k).toFinset ((w ++ v).drop k) *
        (if ((w ++ v).take k).getLast? = some a then (1 : ℝ) else 0) =
        G J v * (if ∃ x ∈ ({a} : Finset α), w.getLast? = some x then 1 else 0) := by
    intro w hw
    rw [(htk w hw).1, (htk w hw).2, pfx_toFinset_of_mem P hw]
    simp only [Finset.mem_singleton, exists_eq_left]
  rw [Finset.sum_congr rfl e1, Finset.sum_congr rfl e2, Finset.sum_const, nsmul_eq_mul,
    ← Finset.mul_sum]
  rw [pfx_sum_ind (P.restrict J) (fun w => ∃ x ∈ ({a} : Finset α), w.getLast? = some x)]
  unfold FP.rho FP.e
  ring

theorem pfx_head_min {m : α} (hm : m ∈ P.S) (hmin : ∀ z ∈ P.S, z ≠ m → P.lt m z)
    {l : List α} (hl : l ∈ P.ext) : [m] <+: l := by
  obtain ⟨hnd, hmem, hpw⟩ := P.mem_ext.1 hl
  cases l with
  | nil =>
    have := (hmem m).2 hm
    simp at this
  | cons x t =>
    by_cases hx : x = m
    · subst hx
      exact List.prefix_append [x] t
    · exfalso
      have hxS : x ∈ P.S := (hmem x).1 (by simp)
      have hmt : m ∈ t := by
        have := (hmem m).2 hm
        rw [List.mem_cons] at this
        rcases this with h | h
        · exact absurd h.symm hx
        · exact h
      rw [List.pairwise_cons] at hpw
      exact hpw.1 m hmt (hmin x hxS hx)

theorem pfx_sum_min {m : α} (hm : m ∈ P.S) (hmin : ∀ z ∈ P.S, z ≠ m → P.lt m z)
    (F : List α → ℝ) :
    ∑ l ∈ P.ext, F l = ∑ l' ∈ (P.restrict (P.S.erase m)).ext, F (m :: l') := by
  obtain ⟨l0, hl0⟩ := P.ext_nonempty
  have hseg := pfx_isSeg_of_prefix P hl0 (pfx_head_min P hm hmin hl0)
  have h1 : P.ext.filter (fun l => [m] <+: l) = P.ext :=
    Finset.filter_true_of_mem (fun l hl => pfx_head_min P hm hmin hl)
  have h2 := sum_prefix P hseg F
  rw [h1] at h2
  rw [h2]
  have h3 : P.del ([m] : List α).toFinset = P.restrict (P.S.erase m) := by
    show P.restrict (P.S \ ([m] : List α).toFinset) = _
    congr 1
    ext x
    simp only [Finset.mem_sdiff, List.mem_toFinset, List.mem_singleton, Finset.mem_erase]
    tauto
  rw [h3]
  rfl

/-- Every element is above a unique minimal element `m`: the extensions are `m` followed by
extensions of `P - m`. -/
theorem prec_erase_unique_min {m : α} (hm : m ∈ P.S) (hmin : ∀ z ∈ P.S, z ≠ m → P.lt m z)
    {a b : α} (ha : a ∈ P.S.erase m) (hb : b ∈ P.S.erase m) :
    (P.restrict (P.S.erase m)).prec a b = P.prec a b := by
  have ham : a ≠ m := Finset.ne_of_mem_erase ha
  have hbm : b ≠ m := Finset.ne_of_mem_erase hb
  have he : (P.e : ℝ) = (P.restrict (P.S.erase m)).e := by
    have := pfx_sum_min P hm hmin (fun _ => (1 : ℝ))
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at this
    exact this
  unfold FP.prec
  rw [FP.Pr_eq_sum, FP.Pr_eq_sum, pfx_sum_min P hm hmin, he]
  congr 1
  apply Finset.sum_congr rfl
  intro l' _
  have h1 : rk (m :: l') a = rk l' a + 1 := by
    unfold rk
    rw [List.idxOf_cons_ne _ (fun h => ham h.symm)]
  have h2 : rk (m :: l') b = rk l' b + 1 := by
    unfold rk
    rw [List.idxOf_cons_ne _ (fun h => hbm h.symm)]
  rw [h1, h2]
  by_cases h : rk l' a < rk l' b
  · rw [ite_eq_left h, ite_eq_left (by omega)]
  · rw [ite_eq_right h, ite_eq_right (by omega)]

omit [DecidableEq α] in
theorem pfx_below_min {a : α} (ha : P.IsMin a) : P.below a = ∅ := by
  unfold FP.below
  rw [Finset.filter_eq_empty_iff]
  intro z hz
  exact ha.2 z hz

theorem pfx_T_min {a : α} (ha : P.IsMin a) (l : List α) : P.T a l = 0 := by
  unfold FP.T
  rw [pfx_below_min P ha]
  rfl

/-- For a minimal element, `p_a` is the first-place probability. -/
theorem pf_of_min {a : α} (ha : P.IsMin a) : P.pf a = P.Pr (fun l => l.head? = some a) := by
  unfold FP.pf
  apply P.Pr_congr
  intro l hl
  rw [pfx_T_min P ha, zero_add]
  have hal : a ∈ l := ((P.mem_ext.1 hl).2.1 a).2 ha.1
  cases l with
  | nil => simp at hal
  | cons x t =>
    unfold rk
    by_cases h : x = a
    · subst h
      simp
    · rw [List.idxOf_cons_ne _ h]
      simp [h]

theorem pi_empty (a : α) : P.pi a ∅ = P.Pr (fun l => l.head? = some a) := by
  unfold FP.pi
  rw [Finset.sdiff_empty]
  rfl

theorem pfx_Pr_rk_min {a : α} (ha : P.IsMin a) (j : ℕ) (hj : 1 ≤ j) :
    P.Pr (fun l => rk l a = j) =
      (∑ l' ∈ (P.er a).ext, if j - 1 ≤ P.hi a l' then (1 : ℝ) else 0) / P.e := by
  rw [P.Pr_eq_sum, P.sum_ext_insert ha.1]
  congr 1
  apply Finset.sum_congr rfl
  intro l' hl'
  have hlo : P.lo a l' = 0 := by
    unfold FP.lo
    rw [pfx_below_min P ha]
    rfl
  have ha' : a ∉ l' := by
    intro h
    have := (((P.er a).mem_ext.1 hl').2.1 a).1 h
    exact Finset.notMem_erase a P.S this
  calc _ = ∑ k ∈ Icc (P.lo a l') (P.hi a l'), if k = j - 1 then (1 : ℝ) else 0 := by
        apply Finset.sum_congr rfl
        intro k hk
        rw [FP.rk_insertIdx_self ha' (le_trans (Finset.mem_Icc.1 hk).2 (P.hi_le_length l'))]
        by_cases h : k = j - 1
        · rw [ite_eq_left (by omega), ite_eq_left h]
        · rw [ite_eq_right (by omega), ite_eq_right h]
    _ = _ := by
        rw [Finset.sum_ite_eq', hlo]
        simp only [Finset.mem_Icc, zero_le, true_and]

/-- The rank distribution of a minimal element is nonincreasing. -/
theorem min_rank_antitone {a : α} (ha : P.IsMin a) (k : ℕ) (hk : 1 ≤ k) :
    P.Pr (fun l => rk l a = k + 1) ≤ P.Pr (fun l => rk l a = k) := by
  rw [pfx_Pr_rk_min P ha (k + 1) (by omega), pfx_Pr_rk_min P ha k hk]
  apply div_le_div_of_nonneg_right _ (le_of_lt P.e_pos_real)
  apply Finset.sum_le_sum
  intro l' _
  by_cases h : k + 1 - 1 ≤ P.hi a l'
  · rw [ite_eq_left h, ite_eq_left (by omega)]
  · rw [ite_eq_right h]
    split_ifs <;> norm_num

/-- Moving a minimal element to the front: each rank of a minimal element has probability at
most its first-place probability. -/
theorem min_rank_le_first {a : α} (ha : P.IsMin a) (k : ℕ) (hk : 1 ≤ k) :
    P.Pr (fun l => rk l a = k) ≤ P.pf a := by
  have hpf : P.pf a = P.Pr (fun l => rk l a = 1) := by
    unfold FP.pf
    apply P.Pr_congr
    intro l _
    rw [pfx_T_min P ha]
  rw [hpf, pfx_Pr_rk_min P ha k hk, pfx_Pr_rk_min P ha 1 le_rfl]
  apply div_le_div_of_nonneg_right _ (le_of_lt P.e_pos_real)
  apply Finset.sum_le_sum
  intro l' _
  rw [ite_eq_left (by omega : 1 - 1 ≤ P.hi a l')]
  split_ifs <;> norm_num

end FP

end OneThird
