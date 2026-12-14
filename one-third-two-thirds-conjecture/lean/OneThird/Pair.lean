import OneThird.Insert
import OneThird.Inputs

/-!
# The rank difference of two elements (Bai–Chan §6, display (2))

For `x, y` put `D = f(y) - f(x)`, `b_j = Pr(D = j)`, `p = Pr(D < 0)`, `ℓ = p/b₁`, `R = 1 + 1/ℓ`.
-/

open Finset

namespace OneThird

open scoped Classical

variable {α : Type} [DecidableEq α]

namespace FP

variable (P : FP α)

/-- `b_j = Pr(f(y) - f(x) = j)`. -/
noncomputable def bj (x y : α) (j : ℤ) : ℝ := P.Pr (fun l => dif x y l = j)

/-- `p = Pr(f(y) < f(x))`. -/
noncomputable def pn (x y : α) : ℝ := P.Pr (fun l => dif x y l < 0)

/-- `ℓ = p / b₁`. -/
noncomputable def ell (x y : α) : ℝ := P.pn x y / P.bj x y 1

end FP

/-! ### Auxiliary list and sequence lemmas -/

theorem list_idxOf_map_inj {f : α → α} (hf : Function.Injective f) (l : List α) (a : α) :
    (l.map f).idxOf (f a) = l.idxOf a := by
  induction l with
  | nil => simp
  | cons b t ih =>
    by_cases h : b = a
    · subst h; simp
    · rw [List.map_cons, List.idxOf_cons_ne _ (fun h' => h (hf h')), List.idxOf_cons_ne _ h, ih]

theorem rk_map_swap (l : List α) (u v z : α) :
    rk (l.map (Equiv.swap u v)) z = rk l (Equiv.swap u v z) := by
  unfold rk
  conv_lhs => rw [← Equiv.swap_apply_self u v z]
  rw [list_idxOf_map_inj (Equiv.injective _)]

theorem map_swap_map_swap (l : List α) (u v : α) :
    (l.map (Equiv.swap u v)).map (Equiv.swap u v) = l := by
  rw [List.map_map]
  conv_rhs => rw [← List.map_id l]
  congr 1
  funext z
  simp

/-- The entry of rank `r` of `l` (default `d`). -/
noncomputable def atRk (l : List α) (r : ℕ) (d : α) : α := l.getD (r - 1) d

theorem sum_range_ind (a D : ℤ) (N : ℕ) :
    ∑ t ∈ Finset.range N, (if D = a + t then (1:ℝ) else 0) =
      if a ≤ D ∧ D < a + N then 1 else 0 := by
  induction N with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, Nat.cast_zero, add_zero]
    rw [ite_eq_right (by omega)]
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    split_ifs <;> (try norm_num) <;> omega

theorem sum_range_le_eq (D : ℤ) (M : ℕ) :
    ∑ k ∈ Finset.range M, (if (k:ℤ) + 1 ≤ D then (1:ℝ) else 0) = ((min (max D 0) M : ℤ) : ℝ) := by
  induction M with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, Nat.cast_zero]
    rw [min_eq_right (le_max_right _ _)]
    simp
  | succ M ih =>
    rw [Finset.sum_range_succ, ih]
    split_ifs with h
    · have : min (max D 0) ((M + 1 : ℕ) : ℤ) = min (max D 0) (M : ℤ) + 1 := by
        rw [min_def, min_def, max_def]; split_ifs <;> omega
      rw [this]; push_cast; ring
    · have : min (max D 0) ((M + 1 : ℕ) : ℤ) = min (max D 0) (M : ℤ) := by
        rw [min_def, min_def, max_def]; split_ifs <;> omega
      rw [this]; ring

/-! ### Log-concave sequences -/

theorem lc_step (c : ℕ → ℝ) (h0 : ∀ k, 0 ≤ c k)
    (hlc : ∀ k, 2 ≤ k → c (k - 1) * c (k + 1) ≤ c k ^ 2)
    (hnz : ∀ k, 1 ≤ k → c k = 0 → c (k + 1) = 0) {a : ℕ} (ha : 1 ≤ a) :
    ∀ b, a ≤ b → c a * c (b + 1) ≤ c (a + 1) * c b := by
  intro b hab
  induction b, hab using Nat.le_induction with
  | base => exact le_of_eq (by ring)
  | succ b hab ih =>
    rcases eq_or_lt_of_le (h0 (b + 1)) with h | h
    · rw [hnz (b + 1) (by omega) h.symm, ← h]
      simp
    · have hb : 0 < c b := by
        rcases eq_or_lt_of_le (h0 b) with h' | h'
        · exact absurd (hnz b (by omega) h'.symm) (ne_of_gt h)
        · exact h'
      have hk := hlc (b + 1) (by omega)
      simp only [Nat.add_sub_cancel] at hk
      have i1 := mul_le_mul_of_nonneg_left hk (h0 a)
      have i2 := mul_le_mul_of_nonneg_right ih (h0 (b + 1))
      have : c a * c (b + 1 + 1) * c b ≤ c (a + 1) * c (b + 1) * c b := by
        nlinarith
      exact le_of_mul_le_mul_right this hb

theorem lc_cross (c : ℕ → ℝ) (h0 : ∀ k, 0 ≤ c k)
    (hlc : ∀ k, 2 ≤ k → c (k - 1) * c (k + 1) ≤ c k ^ 2)
    (hnz : ∀ k, 1 ≤ k → c k = 0 → c (k + 1) = 0) :
    ∀ i j : ℕ, i ≤ j → c 1 * c (i + j + 1) ≤ c (i + 1) * c (j + 1) := by
  intro i
  induction i with
  | zero => intro j _; simp
  | succ i ih =>
    intro j hij
    have h1 := ih (j + 1) (by omega)
    have h2 := lc_step c h0 hlc hnz (a := i + 1) (by omega) (j + 1) (by omega)
    have e : i + 1 + j + 1 = i + (j + 1) + 1 := by ring
    rw [e]
    linarith

theorem lc_cross' (c : ℕ → ℝ) (h0 : ∀ k, 0 ≤ c k)
    (hlc : ∀ k, 2 ≤ k → c (k - 1) * c (k + 1) ≤ c k ^ 2)
    (hnz : ∀ k, 1 ≤ k → c k = 0 → c (k + 1) = 0) (k t : ℕ) (hk : 1 ≤ k) :
    c 1 * c (k + t) ≤ c k * c (1 + t) := by
  obtain ⟨i, rfl⟩ : ∃ i, k = i + 1 := ⟨k - 1, by omega⟩
  rcases le_total i t with h | h
  · have := lc_cross c h0 hlc hnz i t h
    rw [show i + 1 + t = i + t + 1 by ring, show 1 + t = t + 1 by ring]
    exact this
  · have := lc_cross c h0 hlc hnz t i h
    rw [show i + 1 + t = t + i + 1 by ring, show 1 + t = t + 1 by ring]
    linarith

namespace FP

variable (P : FP α)

/-! ### Adjacent transpositions of linear extensions -/

theorem ext_of_rk {l : List α} (hnd : l.Nodup) (hmem : ∀ x, x ∈ l ↔ x ∈ P.S)
    (h : ∀ a ∈ P.S, ∀ b ∈ P.S, P.lt a b → rk l a < rk l b) : l ∈ P.ext := by
  rw [P.mem_ext]
  refine ⟨hnd, hmem, P.pairwise_of_idxOf hnd ?_⟩
  intro a ha b hb hab
  have := h a ((hmem a).1 ha) b ((hmem b).1 hb) hab
  unfold rk at this
  omega

theorem swap_mem_ext {l : List α} (hl : l ∈ P.ext) {u v : α} (hu : u ∈ P.S) (hv : v ∈ P.S)
    (hadj : rk l v = rk l u + 1) (huv : ¬ P.lt u v) : l.map (Equiv.swap u v) ∈ P.ext := by
  have hE := P.mem_ext.1 hl
  have hsS : ∀ z, Equiv.swap u v z ∈ P.S ↔ z ∈ P.S := by
    intro z
    by_cases h1 : z = u
    · rw [h1, Equiv.swap_apply_left]; exact ⟨fun _ => hu, fun _ => hv⟩
    by_cases h2 : z = v
    · rw [h2, Equiv.swap_apply_right]; exact ⟨fun _ => hv, fun _ => hu⟩
    rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
  apply P.ext_of_rk (hE.1.map (Equiv.injective _))
  · intro z
    rw [List.mem_map]
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact (hsS w).2 ((hE.2.1 w).1 hw)
    · intro hz
      exact ⟨Equiv.swap u v z, (hE.2.1 _).2 ((hsS z).2 hz), Equiv.swap_apply_self _ _ _⟩
  · intro a ha b hb hab
    rw [rk_map_swap, rk_map_swap]
    have hr : ∀ c ∈ P.S, ∀ d ∈ P.S, c ≠ d → rk l c ≠ rk l d :=
      fun c hc d hd h e => h (P.rk_inj hl hc hd e)
    have hlt := P.rk_lt_rk hl ha hb hab
    have hab' : a ≠ b := fun h => P.irrefl a (h ▸ hab)
    by_cases hau : a = u
    · rw [hau] at hab hlt hab' ⊢
      by_cases hbv : b = v
      · rw [hbv] at hab; exact absurd hab huv
      rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hab'.symm hbv]
      have := hr b hb v hv hbv
      omega
    by_cases hav : a = v
    · rw [hav] at hab hlt hab' ⊢
      by_cases hbu : b = u
      · rw [hbu, Equiv.swap_apply_right, Equiv.swap_apply_left]; omega
      rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hbu hab'.symm]
      omega
    rw [Equiv.swap_apply_of_ne_of_ne hau hav]
    by_cases hbu : b = u
    · rw [hbu] at hlt ⊢
      rw [Equiv.swap_apply_left]
      omega
    by_cases hbv : b = v
    · rw [hbv] at hlt ⊢
      rw [Equiv.swap_apply_right]
      have := hr a ha u hu hau
      omega
    rw [Equiv.swap_apply_of_ne_of_ne hbu hbv]
    exact hlt

theorem atRk_spec {l : List α} (hl : l ∈ P.ext) {r : ℕ} (h1 : 1 ≤ r) (h2 : r ≤ P.S.card)
    (d : α) : atRk l r d ∈ P.S ∧ rk l (atRk l r d) = r := by
  have hE := P.mem_ext.1 hl
  have hlen := hE.length
  have hi : r - 1 < l.length := by omega
  unfold atRk
  rw [List.getD_eq_getElem _ _ hi]
  refine ⟨(hE.2.1 _).1 (List.getElem_mem hi), ?_⟩
  unfold rk
  rw [hE.1.idxOf_getElem]
  omega

theorem mem_filter_cl {E : List α → Prop} {l : List α} :
    l ∈ P.ext.filter E ↔ l ∈ P.ext ∧ E l := Finset.mem_filter

theorem cnt_pos_iff {E : List α → Prop} : 0 < P.cnt E ↔ ∃ l ∈ P.ext, E l := by
  unfold cnt
  rw [Finset.card_pos]
  constructor
  · rintro ⟨l, hl⟩
    exact ⟨l, (P.mem_filter_cl.1 hl).1, (P.mem_filter_cl.1 hl).2⟩
  · rintro ⟨l, hl, h⟩
    exact ⟨l, P.mem_filter_cl.2 ⟨hl, h⟩⟩

theorem disjoint_filter_cl {E F : List α → Prop} (h : ∀ l, E l → ¬ F l) :
    Disjoint (P.ext.filter E) (P.ext.filter F) :=
  Finset.disjoint_filter.2 (fun l _ => h l)

theorem dif_swap_neg (l : List α) (x y : α) : dif x y (l.map (Equiv.swap x y)) = - dif x y l := by
  unfold dif
  rw [rk_map_swap, rk_map_swap, Equiv.swap_apply_left, Equiv.swap_apply_right]
  ring

theorem cnt_neg_one_eq {x y : α} (h : P.Incomp x y) :
    P.cnt (fun l => dif x y l = -1) = P.cnt (fun l => dif x y l = 1) := by
  obtain ⟨hx, hy, hxy, hnxy, hnyx⟩ := h
  unfold cnt
  apply Finset.card_nbij' (fun l => l.map (Equiv.swap x y)) (fun l => l.map (Equiv.swap x y))
  · intro l hl
    simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hl ⊢
    refine ⟨?_, by simp [dif_swap_neg, hl.2]⟩
    have hadj : rk l x = rk l y + 1 := by have := hl.2; unfold dif at this; omega
    have := P.swap_mem_ext hl.1 hy hx hadj hnyx
    rwa [Equiv.swap_comm] at this
  · intro l hl
    simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hl ⊢
    refine ⟨?_, by simp [dif_swap_neg, hl.2]⟩
    have hadj : rk l y = rk l x + 1 := by have := hl.2; unfold dif at this; omega
    exact P.swap_mem_ext hl.1 hx hy hadj hnxy
  · intro l _
    exact map_swap_map_swap l x y
  · intro l _
    exact map_swap_map_swap l x y

theorem exists_dif_one {x y : α} (h : P.Incomp x y) : ∃ l ∈ P.ext, dif x y l = 1 := by
  obtain ⟨hx, hy, hxy, hnxy, hnyx⟩ := h
  obtain ⟨l0, hl0⟩ := P.ext_nonempty
  have hE := P.mem_ext.1 hl0
  set L1 := l0.filter (fun z => z ≠ x ∧ z ≠ y ∧ ¬ P.lt x z ∧ ¬ P.lt y z) with hL1
  set L2 := l0.filter (fun z => P.lt x z ∨ P.lt y z) with hL2
  have m1 : ∀ z, z ∈ L1 ↔ z ∈ l0 ∧ z ≠ x ∧ z ≠ y ∧ ¬ P.lt x z ∧ ¬ P.lt y z := by
    intro z; rw [hL1, List.mem_filter]; simp
  have m2 : ∀ z, z ∈ L2 ↔ z ∈ l0 ∧ (P.lt x z ∨ P.lt y z) := by
    intro z; rw [hL2, List.mem_filter]; simp
  have hxL1 : x ∉ L1 := fun h => ((m1 x).1 h).2.1 rfl
  have hyL1 : y ∉ L1 := fun h => ((m1 y).1 h).2.2.1 rfl
  have hxL2 : x ∉ L2 := by
    intro h
    rcases ((m2 x).1 h).2 with h' | h'
    · exact P.irrefl x h'
    · exact hnyx h'
  have hyL2 : y ∉ L2 := by
    intro h
    rcases ((m2 y).1 h).2 with h' | h'
    · exact hnxy h'
    · exact P.irrefl y h'
  refine ⟨L1 ++ x :: y :: L2, ?_, ?_⟩
  · rw [P.mem_ext]
    refine ⟨?_, ?_, ?_⟩
    · rw [List.nodup_append]
      refine ⟨hE.1.filter _, ?_, ?_⟩
      · rw [List.nodup_cons, List.nodup_cons]
        refine ⟨?_, hyL2, hE.1.filter _⟩
        rw [List.mem_cons]
        rintro (h | h)
        · exact hxy h
        · exact hxL2 h
      · intro a ha b hb hab
        rw [← hab] at hb
        rw [List.mem_cons, List.mem_cons] at hb
        obtain ⟨_, h1, h2, h3, h4⟩ := (m1 a).1 ha
        rcases hb with h | h | h
        · exact h1 h
        · exact h2 h
        · rcases ((m2 a).1 h).2 with h' | h'
          · exact h3 h'
          · exact h4 h'
    · intro z
      constructor
      · intro hz
        rw [List.mem_append, List.mem_cons, List.mem_cons] at hz
        rcases hz with h | h | h | h
        · exact (hE.2.1 z).1 ((m1 z).1 h).1
        · rw [h]; exact hx
        · rw [h]; exact hy
        · exact (hE.2.1 z).1 ((m2 z).1 h).1
      · intro hz
        have hz0 := (hE.2.1 z).2 hz
        rw [List.mem_append, List.mem_cons, List.mem_cons]
        by_cases h1 : z = x
        · exact Or.inr (Or.inl h1)
        by_cases h2 : z = y
        · exact Or.inr (Or.inr (Or.inl h2))
        by_cases h3 : P.lt x z ∨ P.lt y z
        · exact Or.inr (Or.inr (Or.inr ((m2 z).2 ⟨hz0, h3⟩)))
        · push Not at h3
          exact Or.inl ((m1 z).2 ⟨hz0, h1, h2, h3.1, h3.2⟩)
    · rw [List.pairwise_append]
      refine ⟨hE.2.2.filter _, ?_, ?_⟩
      · rw [List.pairwise_cons, List.pairwise_cons]
        refine ⟨?_, ⟨?_, hE.2.2.filter _⟩⟩
        · intro b hb hbx
          rw [List.mem_cons] at hb
          rcases hb with h | h
          · rw [h] at hbx; exact hnyx hbx
          · rcases ((m2 b).1 h).2 with h' | h'
            · exact P.irrefl x (P.trans h' hbx)
            · exact hnyx (P.trans h' hbx)
        · intro b hb hby
          rcases ((m2 b).1 hb).2 with h' | h'
          · exact hnxy (P.trans h' hby)
          · exact P.irrefl y (P.trans h' hby)
      · intro a ha b hb hba
        obtain ⟨_, _, _, h3, h4⟩ := (m1 a).1 ha
        rw [List.mem_cons, List.mem_cons] at hb
        rcases hb with h | h | h
        · rw [h] at hba; exact h3 hba
        · rw [h] at hba; exact h4 hba
        · rcases ((m2 b).1 h).2 with h' | h'
          · exact h3 (P.trans h' hba)
          · exact h4 (P.trans h' hba)
  · unfold dif rk
    rw [List.idxOf_append_of_notMem hxL1, List.idxOf_append_of_notMem hyL1,
      List.idxOf_cons_self, List.idxOf_cons_ne _ hxy, List.idxOf_cons_self]
    push_cast
    ring


theorem dif_pred_aux {x y : α} (hx : x ∈ P.S) (hy : y ∈ P.S) :
    ∀ k : ℕ, ∀ l ∈ P.ext, ∀ b ∈ P.S, rk l x < rk l b → rk l b < rk l y → ¬ P.lt x b →
      rk l b = rk l x + k → ∃ l' ∈ P.ext, dif x y l' = dif x y l - 1 := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro l hl b hb h1 h2 hxb hk
  have hxne : x ≠ b := by rintro rfl; omega
  have hyne : y ≠ b := by rintro rfl; omega
  have hxy : x ≠ y := by rintro rfl; omega
  by_cases hk1 : k = 1
  · refine ⟨l.map (Equiv.swap x b), P.swap_mem_ext hl hx hb (by omega) hxb, ?_⟩
    unfold dif
    rw [rk_map_swap, rk_map_swap, Equiv.swap_apply_of_ne_of_ne hxy.symm hyne,
      Equiv.swap_apply_left]
    omega
  · obtain ⟨ha, hra⟩ := P.atRk_spec hl (r := rk l b - 1) (by omega)
      (by have := P.rk_le hl hb; omega) x
    set a := atRk l (rk l b - 1) x
    have hxa : x ≠ a := by intro h; rw [← h] at hra; omega
    have hya : y ≠ a := by intro h; rw [← h] at hra; omega
    by_cases hxa' : P.lt x a
    · have hnab : ¬ P.lt a b := fun h => hxb (P.trans hxa' h)
      have hl' := P.swap_mem_ext hl ha hb (by omega) hnab
      have e1 : rk (l.map (Equiv.swap a b)) x = rk l x := by
        rw [rk_map_swap, Equiv.swap_apply_of_ne_of_ne hxa hxne]
      have e2 : rk (l.map (Equiv.swap a b)) y = rk l y := by
        rw [rk_map_swap, Equiv.swap_apply_of_ne_of_ne hya hyne]
      have e3 : rk (l.map (Equiv.swap a b)) b = rk l a := by
        rw [rk_map_swap, Equiv.swap_apply_right]
      obtain ⟨l'', hl'', hd⟩ :=
        ih (k - 1) (by omega) _ hl' b hb (by omega) (by omega) hxb (by omega)
      refine ⟨l'', hl'', ?_⟩
      rw [hd]
      unfold dif
      rw [e1, e2]
    · exact ih (k - 1) (by omega) l hl a ha (by omega) (by omega) hxa' (by omega)

theorem exists_dif_pred {x y : α} (hx : x ∈ P.S) (hy : y ∈ P.S) (hnxy : ¬ P.lt x y)
    {l : List α} (hl : l ∈ P.ext) (hj : 2 ≤ dif x y l) :
    ∃ l' ∈ P.ext, dif x y l' = dif x y l - 1 := by
  have hj' : rk l x + 2 ≤ rk l y := by unfold dif at hj; omega
  obtain ⟨he, hre⟩ := P.atRk_spec hl (r := rk l y - 1) (by omega)
    (by have := P.rk_le hl hy; omega) x
  set e := atRk l (rk l y - 1) x
  have hxy : x ≠ y := by rintro rfl; omega
  have hxe : x ≠ e := by intro h; rw [← h] at hre; omega
  by_cases hxe' : P.lt x e
  · have hey : ¬ P.lt e y := fun h => hnxy (P.trans hxe' h)
    refine ⟨l.map (Equiv.swap e y), P.swap_mem_ext hl he hy (by omega) hey, ?_⟩
    unfold dif
    rw [rk_map_swap, rk_map_swap, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hxe hxy]
    omega
  · exact P.dif_pred_aux hx hy (rk l e - rk l x) l hl e he (by omega) (by omega) hxe' (by omega)

theorem cnt_pos_pred' {x y : α} (hx : x ∈ P.S) (hy : y ∈ P.S) (hnxy : ¬ P.lt x y)
    {j : ℤ} (hj : 2 ≤ j) (h : 0 < P.cnt (fun l => dif x y l = j)) :
    0 < P.cnt (fun l => dif x y l = j - 1) := by
  obtain ⟨l, hl, hl2⟩ := P.cnt_pos_iff.1 h
  obtain ⟨l', hl', hd⟩ := P.exists_dif_pred hx hy hnxy hl (by rw [hl2]; exact hj)
  exact P.cnt_pos_iff.2 ⟨l', hl', by rw [hd, hl2]⟩

/-- The map used for `b₂ ≤ b₁ + b₃`. -/
noncomputable def mv2 (x y : α) (l : List α) : List α :=
  if ¬ P.lt x (atRk l (rk l x + 1) x) then l.map (Equiv.swap x (atRk l (rk l x + 1) x))
  else if 2 ≤ rk l x ∧ ¬ P.lt (atRk l (rk l x - 1) x) x then
    l.map (Equiv.swap (atRk l (rk l x - 1) x) x)
  else l.map (Equiv.swap (atRk l (rk l x + 1) x) y)

theorem mv2_cases {x y : α} (h : P.Incomp x y) {l : List α} (hl : l ∈ P.ext)
    (hd : dif x y l = 2) :
    (∃ c ∈ P.S, P.mv2 x y l = l.map (Equiv.swap x c) ∧ P.mv2 x y l ∈ P.ext ∧
        rk (P.mv2 x y l) c + 1 = rk (P.mv2 x y l) x ∧ ¬ P.lt c x ∧
        dif x y (P.mv2 x y l) = 1) ∨
    (∃ a ∈ P.S, P.mv2 x y l = l.map (Equiv.swap a x) ∧ P.mv2 x y l ∈ P.ext ∧
        rk (P.mv2 x y l) a = rk (P.mv2 x y l) x + 1 ∧ dif x y (P.mv2 x y l) = 3) ∨
    (∃ c ∈ P.S, P.mv2 x y l = l.map (Equiv.swap c y) ∧ P.mv2 x y l ∈ P.ext ∧
        rk (P.mv2 x y l) c = rk (P.mv2 x y l) x + 2 ∧ dif x y (P.mv2 x y l) = 1 ∧
        ∀ a ∈ P.S, rk (P.mv2 x y l) a + 1 = rk (P.mv2 x y l) x → P.lt a x) := by
  obtain ⟨hx, hy, hxy, hnxy, hnyx⟩ := h
  have hd' : rk l y = rk l x + 2 := by unfold dif at hd; omega
  have hyn := P.rk_le hl hy
  obtain ⟨hc, hrc⟩ := P.atRk_spec hl (r := rk l x + 1) (by omega) (by omega) x
  set c := atRk l (rk l x + 1) x with hcdef
  have hxc : x ≠ c := by intro h; rw [← h] at hrc; omega
  have hyc : y ≠ c := by intro h; rw [← h] at hrc; omega
  by_cases h1 : P.lt x c
  · by_cases h2 : 2 ≤ rk l x ∧ ¬ P.lt (atRk l (rk l x - 1) x) x
    · right; left
      obtain ⟨ha, hra⟩ := P.atRk_spec hl (r := rk l x - 1) (by omega)
        (by have := P.rk_le hl hx; omega) x
      set a := atRk l (rk l x - 1) x with hadef
      have hmv : P.mv2 x y l = l.map (Equiv.swap a x) := by
        unfold mv2; rw [← hcdef, ← hadef, ite_eq_right (not_not.2 h1), ite_eq_left h2]
      have hxa : x ≠ a := by intro h; rw [← h] at hra; omega
      have hya : y ≠ a := by intro h; rw [← h] at hra; omega
      refine ⟨a, ha, hmv, ?_, ?_, ?_⟩
      · rw [hmv]; exact P.swap_mem_ext hl ha hx (by omega) h2.2
      · rw [hmv, rk_map_swap, rk_map_swap, Equiv.swap_apply_left, Equiv.swap_apply_right]
        omega
      · rw [hmv]; unfold dif
        rw [rk_map_swap, rk_map_swap, Equiv.swap_apply_right,
          Equiv.swap_apply_of_ne_of_ne hya hxy.symm]
        omega
    · right; right
      have hmv : P.mv2 x y l = l.map (Equiv.swap c y) := by
        unfold mv2; rw [← hcdef, ite_eq_right (not_not.2 h1), ite_eq_right h2]
      have hcy : ¬ P.lt c y := fun h => hnxy (P.trans h1 h)
      refine ⟨c, hc, hmv, ?_, ?_, ?_, ?_⟩
      · rw [hmv]; exact P.swap_mem_ext hl hc hy (by omega) hcy
      · rw [hmv, rk_map_swap, rk_map_swap, Equiv.swap_apply_left,
          Equiv.swap_apply_of_ne_of_ne hxc hxy]
        omega
      · rw [hmv]; unfold dif
        rw [rk_map_swap, rk_map_swap, Equiv.swap_apply_right,
          Equiv.swap_apply_of_ne_of_ne hxc hxy]
        omega
      · intro a ha hra
        rw [hmv, rk_map_swap, rk_map_swap, Equiv.swap_apply_of_ne_of_ne hxc hxy] at hra
        have hac : a ≠ c := by intro h; rw [h, Equiv.swap_apply_left] at hra; omega
        have hay : a ≠ y := by intro h; rw [h, Equiv.swap_apply_right] at hra; omega
        rw [Equiv.swap_apply_of_ne_of_ne hac hay] at hra
        have := FP.rk_pos l a
        have h2' : P.lt (atRk l (rk l x - 1) x) x := by
          by_contra hn
          exact h2 ⟨by omega, hn⟩
        obtain ⟨ha2, hra2⟩ := P.atRk_spec hl (r := rk l x - 1) (by omega)
          (by have := P.rk_le hl hx; omega) x
        have : a = atRk l (rk l x - 1) x := P.rk_inj hl ha ha2 (by omega)
        rw [this]; exact h2'
  · left
    have hmv : P.mv2 x y l = l.map (Equiv.swap x c) := by
      unfold mv2; rw [← hcdef, ite_eq_left h1]
    refine ⟨c, hc, hmv, ?_, ?_, ?_, ?_⟩
    · rw [hmv]; exact P.swap_mem_ext hl hx hc (by omega) h1
    · rw [hmv, rk_map_swap, rk_map_swap, Equiv.swap_apply_right, Equiv.swap_apply_left]; omega
    · intro hcx; have := P.rk_lt_rk hl hc hx hcx; omega
    · rw [hmv]; unfold dif
      rw [rk_map_swap, rk_map_swap, Equiv.swap_apply_left,
        Equiv.swap_apply_of_ne_of_ne hxy.symm hyc]
      omega

theorem cnt_two_le {x y : α} (h : P.Incomp x y) :
    P.cnt (fun l => dif x y l = 2) ≤
      P.cnt (fun l => dif x y l = 1) + P.cnt (fun l => dif x y l = 3) := by
  unfold cnt
  rw [← Finset.card_union_of_disjoint]
  · apply Finset.card_le_card_of_injOn (P.mv2 x y)
    · intro l hl
      simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hl
      simp only [Finset.coe_union, Finset.coe_filter, Set.mem_union, Set.mem_ofPred_eq]
      rcases P.mv2_cases h hl.1 hl.2 with ⟨c, _, _, hm, _, _, hd⟩ | ⟨a, _, _, hm, _, hd⟩ |
          ⟨c, _, _, hm, _, hd, _⟩
      · exact Or.inl ⟨hm, hd⟩
      · exact Or.inr ⟨hm, hd⟩
      · exact Or.inl ⟨hm, hd⟩
    · intro l1 hl1 l2 hl2 heq
      simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hl1 hl2
      have c1 := P.mv2_cases h hl1.1 hl1.2
      have c2 := P.mv2_cases h hl2.1 hl2.2
      rw [heq] at c1
      generalize P.mv2 x y l2 = L at c1 c2
      rcases c1 with ⟨u1, hu1, e1, hm, r1, n1, d1⟩ | ⟨u1, hu1, e1, hm, r1, d1⟩ |
          ⟨u1, hu1, e1, hm, r1, d1, q1⟩ <;>
        rcases c2 with ⟨u2, hu2, e2, -, r2, n2, d2⟩ | ⟨u2, hu2, e2, -, r2, d2⟩ |
          ⟨u2, hu2, e2, -, r2, d2, q2⟩
      · have : u1 = u2 := P.rk_inj hm hu1 hu2 (by omega)
        rw [← map_swap_map_swap l1 x u1, ← e1, this, e2, map_swap_map_swap]
      · rw [d1] at d2; norm_num at d2
      · exact absurd (q2 u1 hu1 r1) n1
      · rw [d1] at d2; norm_num at d2
      · have : u1 = u2 := P.rk_inj hm hu1 hu2 (by omega)
        rw [← map_swap_map_swap l1 u1 x, ← e1, this, e2, map_swap_map_swap]
      · rw [d1] at d2; norm_num at d2
      · exact absurd (q1 u2 hu2 r2) n2
      · rw [d1] at d2; norm_num at d2
      · have : u1 = u2 := P.rk_inj hm hu1 hu2 (by omega)
        rw [← map_swap_map_swap l1 u1 y, ← e1, this, e2, map_swap_map_swap]
  · apply P.disjoint_filter_cl
    intro l h1 h2
    rw [h1] at h2
    norm_num at h2


theorem h_sub_h {x y : α} (hx : x ∈ P.S) (hy : y ∈ P.S) :
    P.h y - P.h x = P.Ex (fun l => (dif x y l : ℝ)) := by
  unfold h
  rw [← P.Ex_sub]
  apply P.Ex_congr
  intro l _
  unfold dif
  push_cast
  ring

theorem pn_eq_prec (x y : α) : P.pn x y = P.prec y x := by
  unfold pn prec
  apply P.Pr_congr
  intro l _
  unfold dif
  omega

theorem dif_ne_zero {l : List α} (hl : l ∈ P.ext) {x y : α} (hx : x ∈ P.S) (hy : y ∈ P.S)
    (hxy : x ≠ y) : dif x y l ≠ 0 := by
  intro h
  unfold dif at h
  exact hxy (P.rk_inj hl hx hy (by omega))

theorem bj_neg_one {x y : α} (h : P.Incomp x y) : P.bj x y (-1) = P.bj x y 1 := by
  unfold bj Pr
  rw [P.cnt_neg_one_eq h]

theorem bj_one_pos {x y : α} (h : P.Incomp x y) : 0 < P.bj x y 1 := by
  obtain ⟨l, hl, hd⟩ := P.exists_dif_one h
  unfold bj Pr
  apply div_pos _ P.e_pos_real
  exact_mod_cast P.cnt_pos_iff.2 ⟨l, hl, hd⟩

theorem bj_one_le_pn {x y : α} (h : P.Incomp x y) : P.bj x y 1 ≤ P.pn x y := by
  rw [← P.bj_neg_one h]
  unfold bj pn
  apply P.Pr_mono
  intro l _ h
  omega

theorem one_le_ell {x y : α} (h : P.Incomp x y) : 1 ≤ P.ell x y := by
  unfold ell
  rw [le_div_iff₀ (P.bj_one_pos h), one_mul]
  exact P.bj_one_le_pn h

/-- No internal zeros on the positive side. -/
theorem cnt_pos_pred {x y : α} (hx : x ∈ P.S) (hy : y ∈ P.S) (hxy : x ≠ y) (hyx : ¬ P.lt y x)
    (hxy' : ¬ P.lt x y) {j : ℤ} (hj : 2 ≤ j) (h : 0 < P.cnt (fun l => dif x y l = j)) :
    0 < P.cnt (fun l => dif x y l = j - 1) := by
  exact P.cnt_pos_pred' hx hy hxy' hj h

/-- From the proof of Bai–Chan Lemma 6.6: `b₂ ≤ b₁ + b₃`. -/
theorem b2_le {x y : α} (h : P.Incomp x y) : P.bj x y 2 ≤ P.bj x y 1 + P.bj x y 3 := by
  unfold bj Pr
  rw [← add_div]
  apply div_le_div_of_nonneg_right _ (le_of_lt P.e_pos_real)
  exact_mod_cast P.cnt_two_le h

/-! ### Log-concavity of the rank-difference distribution -/

omit [DecidableEq α] in
theorem incomp_symm {x y : α} (h : P.Incomp x y) : P.Incomp y x :=
  ⟨h.2.1, h.1, h.2.2.1.symm, h.2.2.2.2, h.2.2.2.1⟩

theorem Ex_ite (E : List α → Prop) [DecidablePred E] :
    P.Ex (fun l => if E l then (1 : ℝ) else 0) = P.Pr E := by
  rw [P.Pr_eq_sum]
  unfold Ex
  congr 1
  apply Finset.sum_congr rfl
  intro l _
  by_cases h : E l <;> simp [h]

theorem dif_lt {l : List α} (hl : l ∈ P.ext) {u v : α} (hu : u ∈ P.S) (hv : v ∈ P.S) :
    -(P.S.card : ℤ) < dif u v l ∧ dif u v l < P.S.card := by
  have := P.rk_le hl hu; have := P.rk_le hl hv; have := rk_pos l u; have := rk_pos l v
  unfold dif; omega

theorem bj_nonneg (u v : α) (j : ℤ) : 0 ≤ P.bj u v j := P.Pr_nonneg _

theorem bj_lc (I : Inputs) {u v : α} (h : P.Incomp u v) (k : ℕ) (hk : 2 ≤ k) :
    P.bj u v ((k - 1 : ℕ) : ℤ) * P.bj u v ((k + 1 : ℕ) : ℤ) ≤ P.bj u v (k : ℤ) ^ 2 := by
  obtain ⟨hu, hv, huv, hnuv, hnvu⟩ := h
  have hks := I.ks P u v hu hv huv hnvu (k : ℤ) (by exact_mod_cast hk)
  have e1 : ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 := by omega
  have e2 : ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 := by push_cast; ring
  unfold bj Pr
  rw [e1, e2, div_mul_div_comm, div_pow, ← pow_two]
  exact div_le_div_of_nonneg_right hks (by positivity)

theorem bj_nz {u v : α} (hu : u ∈ P.S) (hv : v ∈ P.S) (hnuv : ¬ P.lt u v) (k : ℕ) (hk : 1 ≤ k)
    (h0 : P.bj u v (k : ℤ) = 0) : P.bj u v ((k + 1 : ℕ) : ℤ) = 0 := by
  by_contra hne
  have hpos : 0 < P.cnt (fun l => dif u v l = ((k + 1 : ℕ) : ℤ)) := by
    rcases Nat.eq_zero_or_pos (P.cnt (fun l => dif u v l = ((k + 1 : ℕ) : ℤ))) with h | h
    · exfalso; apply hne; unfold bj Pr; rw [h]; simp
    · exact h
  have h2 := P.cnt_pos_pred' hu hv hnuv (j := ((k + 1 : ℕ) : ℤ)) (by push_cast; omega) hpos
  have e : ((k + 1 : ℕ) : ℤ) - 1 = (k : ℤ) := by push_cast; ring
  rw [e] at h2
  unfold bj Pr at h0
  rw [div_eq_zero_iff] at h0
  rcases h0 with h0 | h0
  · have : (0 : ℝ) < P.cnt (fun l => dif u v l = (k : ℤ)) := by exact_mod_cast h2
    linarith
  · exact absurd h0 (ne_of_gt P.e_pos_real)

theorem pos_sum_eq {u v : α} (hu : u ∈ P.S) (hv : v ∈ P.S) {l : List α} (hl : l ∈ P.ext) :
    max ((dif u v l : ℝ)) 0 = ∑ k ∈ range P.S.card, ∑ t ∈ range P.S.card,
      (if dif u v l = ((k + 1 + t : ℕ) : ℤ) then (1 : ℝ) else 0) := by
  obtain ⟨h1, h2⟩ := P.dif_lt hl hu hv
  have key : ∀ k : ℕ, ∑ t ∈ range P.S.card,
      (if dif u v l = ((k + 1 + t : ℕ) : ℤ) then (1 : ℝ) else 0)
      = if (k : ℤ) + 1 ≤ dif u v l then 1 else 0 := by
    intro k
    have := sum_range_ind ((k : ℤ) + 1) (dif u v l) P.S.card
    simp only [Nat.cast_add, Nat.cast_one]
    rw [this]
    split_ifs <;> first | rfl | (exfalso; omega)
  rw [Finset.sum_congr rfl (fun k _ => key k), sum_range_le_eq]
  rw [min_eq_left (by rw [max_def]; split_ifs <;> omega)]
  push_cast
  rfl

theorem Ex_pos_eq {u v : α} (hu : u ∈ P.S) (hv : v ∈ P.S) :
    P.Ex (fun l => max ((dif u v l : ℝ)) 0) =
      ∑ k ∈ range P.S.card, ∑ t ∈ range P.S.card, P.bj u v ((k + 1 + t : ℕ) : ℤ) := by
  rw [P.Ex_congr (fun l hl => P.pos_sum_eq hu hv hl), P.Ex_sum]
  apply Finset.sum_congr rfl; intro k _
  rw [P.Ex_sum]
  apply Finset.sum_congr rfl; intro t _
  rw [P.Ex_ite]; rfl

theorem Pr_pos_eq {u v : α} (hu : u ∈ P.S) (hv : v ∈ P.S) :
    P.Pr (fun l => 0 < dif u v l) = ∑ t ∈ range P.S.card, P.bj u v ((t + 1 : ℕ) : ℤ) := by
  have key : ∀ l ∈ P.ext, (if 0 < dif u v l then (1 : ℝ) else 0) =
      ∑ t ∈ range P.S.card, (if dif u v l = ((t + 1 : ℕ) : ℤ) then (1 : ℝ) else 0) := by
    intro l hl
    obtain ⟨h1, h2⟩ := P.dif_lt hl hu hv
    have := sum_range_ind 1 (dif u v l) P.S.card
    rw [Finset.sum_congr rfl (fun t _ => by rw [show ((t + 1 : ℕ) : ℤ) = 1 + (t : ℤ) by
      push_cast; ring]), this]
    split_ifs <;> first | rfl | (exfalso; omega)
  rw [← P.Ex_ite, P.Ex_congr key, P.Ex_sum]
  apply Finset.sum_congr rfl; intro t _
  rw [P.Ex_ite]; rfl

theorem posPart_le (I : Inputs) {u v : α} (h : P.Incomp u v) :
    P.bj u v 1 * P.Ex (fun l => max ((dif u v l : ℝ)) 0) ≤
      P.Pr (fun l => 0 < dif u v l) ^ 2 := by
  have hu := h.1; have hv := h.2.1
  set c : ℕ → ℝ := fun k => P.bj u v (k : ℤ) with hc
  have h0 : ∀ k, 0 ≤ c k := fun k => P.bj_nonneg u v k
  have hlc : ∀ k, 2 ≤ k → c (k - 1) * c (k + 1) ≤ c k ^ 2 := fun k hk => P.bj_lc I h k hk
  have hnz : ∀ k, 1 ≤ k → c k = 0 → c (k + 1) = 0 :=
    fun k hk h0 => P.bj_nz hu hv h.2.2.2.1 k hk h0
  have e1 : P.bj u v 1 = c 1 := by simp [hc]
  rw [P.Ex_pos_eq hu hv, P.Pr_pos_eq hu hv, e1, sq, Finset.sum_mul_sum, Finset.mul_sum]
  apply Finset.sum_le_sum; intro k _
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum; intro t _
  have := lc_cross' c h0 hlc hnz (k + 1) t (by omega)
  rw [add_comm 1 t] at this
  exact this

/-- `b_{i+1} ≤ b₁ R^i`. -/
theorem tail_bound_aux (I : Inputs) {x y : α} (h : P.Incomp x y) (i : ℕ) :
    P.bj x y ((i + 1 : ℕ) : ℤ) ≤ P.bj x y 1 * (1 + 1 / P.ell x y) ^ i := by
  set c : ℕ → ℝ := fun k => P.bj x y (k : ℤ) with hc
  have h0 : ∀ k, 0 ≤ c k := fun k => P.bj_nonneg x y k
  have hlc : ∀ k, 2 ≤ k → c (k - 1) * c (k + 1) ≤ c k ^ 2 := fun k hk => P.bj_lc I h k hk
  have hnz : ∀ k, 1 ≤ k → c k = 0 → c (k + 1) = 0 :=
    fun k hk h0 => P.bj_nz h.1 h.2.1 h.2.2.2.1 k hk h0
  have hb1 : 0 < P.bj x y 1 := P.bj_one_pos h
  have hp : P.bj x y 1 ≤ P.pn x y := P.bj_one_le_pn h
  have hppos : 0 < P.pn x y := lt_of_lt_of_le hb1 hp
  have hR : 1 + 1 / P.ell x y = 1 + P.bj x y 1 / P.pn x y := by
    unfold ell; field_simp
  set R := 1 + 1 / P.ell x y with hRdef
  have hR0 : 0 ≤ R := by rw [hR]; positivity
  have e1 : c 1 = P.bj x y 1 := by simp [hc]
  have e2 : c 2 = P.bj x y 2 := by simp [hc]
  have hbnd : P.pn x y * (P.bj x y 2 - P.bj x y 1) ≤ P.bj x y 1 ^ 2 := I.bnd P x y h
  have h2 : c 2 ≤ c 1 * R := by
    rw [hR, e1, e2]
    have : P.bj x y 2 - P.bj x y 1 ≤ P.bj x y 1 ^ 2 / P.pn x y := by
      rw [le_div_iff₀ hppos]; linarith [hbnd]
    calc P.bj x y 2 = P.bj x y 1 + (P.bj x y 2 - P.bj x y 1) := by ring
      _ ≤ P.bj x y 1 + P.bj x y 1 ^ 2 / P.pn x y := by linarith
      _ = P.bj x y 1 * (1 + P.bj x y 1 / P.pn x y) := by ring
  have hc1 : 0 < c 1 := by rw [e1]; exact hb1
  have hrat : ∀ b, 1 ≤ b → c (b + 1) ≤ R * c b := by
    intro b hb
    have h1 := lc_step c h0 hlc hnz (a := 1) le_rfl b hb
    have h3 := mul_le_mul_of_nonneg_right h2 (h0 b)
    have : c 1 * c (b + 1) ≤ c 1 * (R * c b) := by
      calc c 1 * c (b + 1) ≤ c (1 + 1) * c b := h1
        _ ≤ c 1 * R * c b := h3
        _ = c 1 * (R * c b) := by ring
    exact le_of_mul_le_mul_left this hc1
  induction i with
  | zero => simp
  | succ i ih =>
    have h3 := hrat (i + 1) (by omega)
    calc P.bj x y ((i + 1 + 1 : ℕ) : ℤ) = c (i + 1 + 1) := rfl
      _ ≤ R * c (i + 1) := h3
      _ ≤ R * (P.bj x y 1 * R ^ i) := mul_le_mul_of_nonneg_left ih hR0
      _ = P.bj x y 1 * R ^ (i + 1) := by ring

/-- (2), first part: `b_{i+1} ≤ p R^i / ℓ`. -/
theorem tail_bound (I : Inputs) {x y : α} (h : P.Incomp x y) (i : ℕ) :
    P.bj x y (i + 1) ≤ P.pn x y * (1 + 1 / P.ell x y) ^ i / P.ell x y := by
  have h1 := P.tail_bound_aux I h i
  have hb1 : 0 < P.bj x y 1 := P.bj_one_pos h
  have hppos : 0 < P.pn x y := lt_of_lt_of_le hb1 (P.bj_one_le_pn h)
  have e : ((i + 1 : ℕ) : ℤ) = (i : ℤ) + 1 := by push_cast; ring
  rw [e] at h1
  have e2 : P.pn x y * (1 + 1 / P.ell x y) ^ i / P.ell x y =
      P.bj x y 1 * (1 + 1 / P.ell x y) ^ i := by
    unfold ell; field_simp
  rw [e2]; exact h1

/-- `E(-D)_+ ≤ p ℓ`. -/
theorem negpart_bound (I : Inputs) {x y : α} (h : P.Incomp x y) :
    P.Ex (fun l => max (-(dif x y l : ℝ)) 0) ≤ P.pn x y * P.ell x y := by
  have h1 := P.posPart_le I (P.incomp_symm h)
  have hb1 : 0 < P.bj x y 1 := P.bj_one_pos h
  have e1 : P.bj y x 1 = P.bj x y 1 := by
    have : P.bj x y (-1) = P.bj x y 1 := by
      unfold bj Pr; rw [P.cnt_neg_one_eq h]
    rw [← this]; unfold bj; apply P.Pr_congr; intro l _; unfold dif; omega
  have e2 : P.Pr (fun l => 0 < dif y x l) = P.pn x y := by
    unfold pn; apply P.Pr_congr; intro l _; unfold dif; omega
  have e3 : P.Ex (fun l => max ((dif y x l : ℝ)) 0) =
      P.Ex (fun l => max (-(dif x y l : ℝ)) 0) := by
    apply P.Ex_congr; intro l _; unfold dif; push_cast; ring_nf
  rw [e1, e2, e3] at h1
  unfold ell
  rw [mul_div_assoc', le_div_iff₀ hb1]
  linarith

/-- (2), second part: `Pr(D ≤ i) ≤ p R^i`. -/
theorem cdf_bound (I : Inputs) {x y : α} (h : P.Incomp x y) (i : ℕ) :
    P.Pr (fun l => dif x y l ≤ i) ≤ P.pn x y * (1 + 1 / P.ell x y) ^ i := by
  induction i with
  | zero =>
    simp only [pow_zero, mul_one, Nat.cast_zero]
    apply le_of_eq; unfold pn; apply P.Pr_congr; intro l hl
    have := P.dif_ne_zero hl h.1 h.2.1 h.2.2.1
    omega
  | succ i ih =>
    have hsplit : P.Pr (fun l => dif x y l ≤ ((i + 1 : ℕ) : ℤ)) =
        P.Pr (fun l => dif x y l ≤ i) + P.bj x y (i + 1) := by
      unfold bj
      rw [← P.Pr_or]
      · apply P.Pr_congr; intro l _; push_cast; omega
      · intro l _ hh; omega
    rw [hsplit]
    have h2 := P.tail_bound I h i
    calc P.Pr (fun l => dif x y l ≤ i) + P.bj x y (i + 1)
        ≤ P.pn x y * (1 + 1 / P.ell x y) ^ i +
            P.pn x y * (1 + 1 / P.ell x y) ^ i / P.ell x y := add_le_add ih h2
      _ = P.pn x y * (1 + 1 / P.ell x y) ^ (i + 1) := by ring

/-- (2), third part: `E(i - D)_+ ≤ p ℓ R^i`. -/
theorem lowpart_bound (I : Inputs) {x y : α} (h : P.Incomp x y) (i : ℕ) :
    P.Ex (fun l => max ((i : ℝ) - dif x y l) 0) ≤
      P.pn x y * P.ell x y * (1 + 1 / P.ell x y) ^ i := by
  have hb1 : 0 < P.bj x y 1 := P.bj_one_pos h
  have hppos : 0 < P.pn x y := lt_of_lt_of_le hb1 (P.bj_one_le_pn h)
  have hell : 0 < P.ell x y := by unfold ell; positivity
  induction i with
  | zero =>
    simp only [pow_zero, mul_one, Nat.cast_zero, zero_sub]
    exact P.negpart_bound I h
  | succ i ih =>
    have hsplit : P.Ex (fun l => max (((i + 1 : ℕ) : ℝ) - dif x y l) 0) =
        P.Ex (fun l => max ((i : ℝ) - dif x y l) 0) + P.Pr (fun l => dif x y l ≤ i) := by
      rw [← P.Ex_ite, ← P.Ex_add]
      apply P.Ex_congr; intro l _
      by_cases hd : dif x y l ≤ i
      · have hd' : ((dif x y l : ℤ) : ℝ) ≤ (i : ℝ) := by exact_mod_cast hd
        rw [ite_eq_left hd, max_eq_left (by push_cast; linarith), max_eq_left (by linarith)]
        push_cast; ring
      · have hd' : (i : ℝ) + 1 ≤ ((dif x y l : ℤ) : ℝ) := by
          have : (i : ℤ) + 1 ≤ dif x y l := by omega
          exact_mod_cast this
        rw [ite_eq_right hd, max_eq_right (by push_cast; linarith), max_eq_right (by linarith)]
        ring
    rw [hsplit]
    have h2 := P.cdf_bound I h i
    calc P.Ex (fun l => max ((i : ℝ) - dif x y l) 0) + P.Pr (fun l => dif x y l ≤ i)
        ≤ P.pn x y * P.ell x y * (1 + 1 / P.ell x y) ^ i +
            P.pn x y * (1 + 1 / P.ell x y) ^ i := add_le_add ih h2
      _ = P.pn x y * P.ell x y * (1 + 1 / P.ell x y) ^ (i + 1) := by
        have hne : P.ell x y ≠ 0 := hell.ne'
        rw [pow_succ]; field_simp

end FP

end OneThird
