import Cerny.Basic

/-!
# The short word lemma (2) of Section 1 and its variant
-/

open Finset

namespace Cerny

/-! ### Stabilization of the spans of images of words under a linear action -/

section Stab

variable {α V : Type*} [AddCommGroup V] [Module ℚ V]

/-- The span of the vectors `f u` over all words `u` of length at most `i`. -/
def spanUpTo (f : List α → V) (i : ℕ) : Submodule ℚ V :=
  Submodule.span ℚ {x | ∃ u : List α, u.length ≤ i ∧ f u = x}

lemma spanUpTo_mono (f : List α → V) {i j : ℕ} (h : i ≤ j) : spanUpTo f i ≤ spanUpTo f j :=
  Submodule.span_mono (fun _ ⟨u, hu, hx⟩ => ⟨u, hu.trans h, hx⟩)

lemma mem_spanUpTo (f : List α → V) {u : List α} {i : ℕ} (h : u.length ≤ i) :
    f u ∈ spanUpTo f i :=
  Submodule.subset_span ⟨u, h, rfl⟩

lemma map_spanUpTo_le (f : List α → V) (L : α → V →ₗ[ℚ] V)
    (hf : ∀ u a, f (u ++ [a]) = L a (f u)) (a : α) (i : ℕ) :
    (spanUpTo f i).map (L a) ≤ spanUpTo f (i + 1) := by
  rw [spanUpTo, Submodule.map_span]
  apply Submodule.span_le.2
  rintro _ ⟨_, ⟨u, hu, rfl⟩, rfl⟩
  rw [← hf]
  exact mem_spanUpTo f (by simp; omega)

lemma spanUpTo_stable (f : List α → V) (L : α → V →ₗ[ℚ] V)
    (hf : ∀ u a, f (u ++ [a]) = L a (f u)) {i : ℕ}
    (h : spanUpTo f (i + 1) ≤ spanUpTo f i) : ∀ k, spanUpTo f (i + k) ≤ spanUpTo f i := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    apply Submodule.span_le.2
    rintro _ ⟨u, hu, rfl⟩
    rcases u.eq_nil_or_concat' with rfl | ⟨u', a, rfl⟩
    · exact mem_spanUpTo f (Nat.zero_le _)
    · rw [hf]
      have hu' : u'.length ≤ i + k := by simp at hu; omega
      have h1 : f u' ∈ spanUpTo f i := ih (mem_spanUpTo f hu')
      exact h (map_spanUpTo_le f L hf a i (Submodule.mem_map_of_mem h1))

/-- If a subspace `U` of dimension at most `d` contains `f u` for all words of length at most
`d`, it contains `f u` for all words. -/
lemma all_mem_of_finrank_le [FiniteDimensional ℚ V] (f : List α → V) (L : α → V →ₗ[ℚ] V)
    (hf : ∀ u a, f (u ++ [a]) = L a (f u)) (h0 : f [] ≠ 0) (U : Submodule ℚ V) (d : ℕ)
    (hU : Module.finrank ℚ U ≤ d) (hd : ∀ u : List α, u.length ≤ d → f u ∈ U) :
    ∀ u, f u ∈ U := by
  have hle : ∀ i ≤ d, spanUpTo f i ≤ U := fun i hi =>
    Submodule.span_le.2 (by rintro _ ⟨u, hu, rfl⟩; exact hd u (hu.trans hi))
  have key : ∃ i, i < d ∧ spanUpTo f (i + 1) ≤ spanUpTo f i := by
    by_contra hno
    push Not at hno
    have hrank : ∀ i ≤ d, i + 1 ≤ Module.finrank ℚ (spanUpTo f i) := by
      intro i
      induction i with
      | zero =>
        intro _
        rw [Nat.zero_add, Nat.one_le_iff_ne_zero, Ne, Submodule.finrank_eq_zero]
        intro h
        have hm := mem_spanUpTo f (u := []) (i := 0) le_rfl
        rw [h, Submodule.mem_bot] at hm
        exact h0 hm
      | succ i ih =>
        intro hi
        have hlt : spanUpTo f i < spanUpTo f (i + 1) :=
          lt_of_le_not_ge (spanUpTo_mono f (Nat.le_succ i)) (hno i (by omega))
        have h1 := Submodule.finrank_lt_finrank_of_lt hlt
        have h2 := ih (by omega)
        omega
    have h1 := hrank d le_rfl
    have h2 := Submodule.finrank_mono (hle d le_rfl)
    omega
  obtain ⟨i, hi, hst⟩ := key
  intro u
  have hm : f u ∈ spanUpTo f (i + u.length) := mem_spanUpTo f (by omega)
  exact hle i hi.le (spanUpTo_stable f L hf hst _ hm)

end Stab

/-! ### The counting vectors `z_u` -/

variable {Q α : Type*} [Fintype Q] [DecidableEq Q]

/-- `zvec δ A u q` is the number of points of `A` sent to `q` by `u`. -/
def zvec (δ : Q → α → Q) (A : Finset Q) (u : List α) : Q → ℚ :=
  fun q => ((A.filter (fun p => run δ p u = q)).card : ℚ)

/-- The linear action of a letter on counting vectors. -/
def letterMap (δ : Q → α → Q) (a : α) : (Q → ℚ) →ₗ[ℚ] (Q → ℚ) where
  toFun z := fun q => ∑ q' ∈ univ.filter (fun q' => δ q' a = q), z q'
  map_add' := by
    intro x y; funext q; simp only [Pi.add_apply, Finset.sum_add_distrib]
  map_smul' := by
    intro c x; funext q; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]

lemma zvec_append (δ : Q → α → Q) (A : Finset Q) (u : List α) (a : α) :
    zvec δ A (u ++ [a]) = letterMap δ a (zvec δ A u) := by
  funext q
  simp only [zvec, letterMap, LinearMap.coe_mk, AddHom.coe_mk]
  rw [← Nat.cast_sum, Finset.sum_card_fiberwise_eq_card_filter]
  congr 2
  apply Finset.filter_congr
  intro p _
  simp [run_concat]

omit [Fintype Q] in
lemma sum_zvec_eq_card_filter (δ : Q → α → Q) (A W : Finset Q) (u : List α) :
    ∑ q ∈ W, zvec δ A u q = ((A.filter (fun p => run δ p u ∈ W)).card : ℚ) := by
  simp only [zvec]
  rw [← Nat.cast_sum, Finset.sum_card_fiberwise_eq_card_filter]

lemma sum_zvec (δ : Q → α → Q) (A : Finset Q) (u : List α) :
    ∑ q, zvec δ A u q = (A.card : ℚ) := by
  rw [sum_zvec_eq_card_filter]
  congr 2
  exact Finset.filter_true_of_mem (fun _ _ => Finset.mem_univ _)

omit [Fintype Q] in
lemma zvec_nil_ne_zero (δ : Q → α → Q) {A : Finset Q} (hA : A.Nonempty) : zvec δ A [] ≠ 0 := by
  obtain ⟨q, hq⟩ := hA
  intro h
  have h1 := congr_fun h q
  change ((A.filter (fun p => run δ p [] = q)).card : ℚ) = 0 at h1
  have hpos : 0 < (A.filter (fun p => run δ p [] = q)).card :=
    Finset.card_pos.2 ⟨q, Finset.mem_filter.2 ⟨hq, rfl⟩⟩
  have h2 : (A.filter (fun p => run δ p [] = q)).card = 0 := by exact_mod_cast h1
  omega

omit [Fintype Q] [DecidableEq Q] in
/-- A reset word sends either all or none of the points of `A` into any given set. -/
lemma card_filter_reset_ne_one {δ : Q → α → Q} {w : List α} (hw : IsReset δ w) {A : Finset Q}
    (hA : 2 ≤ A.card) (P : Q → Prop) [DecidablePred P] :
    (A.filter (fun p => P (run δ p w))).card ≠ 1 := by
  obtain ⟨p0, hp0⟩ : A.Nonempty := Finset.card_pos.1 (by omega)
  by_cases h : P (run δ p0 w)
  · rw [Finset.filter_true_of_mem (fun p _ => by rw [hw p p0]; exact h)]
    omega
  · rw [Finset.filter_false_of_mem (fun p _ => by rw [hw p p0]; exact h)]
    simp

/-- The functional `z ↦ ∑_{q ∈ W} z_q - (∑_q z_q)/|A|`. -/
def phiW (A W : Finset Q) : (Q → ℚ) →ₗ[ℚ] ℚ where
  toFun z := ∑ q ∈ W, z q - (∑ q, z q) / A.card
  map_add' := by
    intro x y; simp only [Pi.add_apply, Finset.sum_add_distrib]; ring
  map_smul' := by
    intro c x; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, ← Finset.mul_sum]; ring

lemma phiW_zvec (δ : Q → α → Q) {A : Finset Q} (hA : A.Nonempty) (W : Finset Q) (u : List α) :
    phiW A W (zvec δ A u) = ((A.filter (fun p => run δ p u ∈ W)).card : ℚ) - 1 := by
  have hc : (A.card : ℚ) ≠ 0 := by exact_mod_cast (Finset.card_pos.2 hA).ne'
  simp only [phiW, LinearMap.coe_mk, AddHom.coe_mk]
  rw [sum_zvec_eq_card_filter, sum_zvec, div_self hc]

/-- The map `z ↦ (z_q - (∑_p z_p)/|A|)_{q ∈ X}`. -/
def psiX (A X : Finset Q) : (Q → ℚ) →ₗ[ℚ] (X → ℚ) where
  toFun z := fun x => z x - (∑ q, z q) / A.card
  map_add' := by
    intro x y; funext q; simp only [Pi.add_apply, Finset.sum_add_distrib]; ring
  map_smul' := by
    intro c x; funext q
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, ← Finset.mul_sum]; ring

lemma psiX_zvec (δ : Q → α → Q) {A : Finset Q} (hA : A.Nonempty) (X : Finset Q) (u : List α)
    (x : X) :
    psiX A X (zvec δ A u) x = ((A.filter (fun p => run δ p u = x)).card : ℚ) - 1 := by
  have hc : (A.card : ℚ) ≠ 0 := by exact_mod_cast (Finset.card_pos.2 hA).ne'
  simp only [psiX, LinearMap.coe_mk, AddHom.coe_mk]
  rw [sum_zvec, div_self hc]
  rfl

lemma psiX_surjective (A X : Finset Q) (hXQ : X ≠ univ) : Function.Surjective (psiX A X) := by
  obtain ⟨q', hq'⟩ : ∃ q', q' ∉ X := by
    by_contra h
    push Not at h
    exact hXQ (Finset.eq_univ_of_forall h)
  intro y
  let yt : Q → ℚ := fun q => if h : q ∈ X then y ⟨q, h⟩ else 0
  refine ⟨fun q => yt q - if q = q' then ∑ r, yt r else 0, ?_⟩
  have hsum : ∑ q, (yt q - if q = q' then ∑ r, yt r else 0) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_ite_eq' Finset.univ q']
    simp
  funext x
  have hx : (x : Q) ≠ q' := fun h => hq' (h ▸ x.2)
  simp only [psiX, LinearMap.coe_mk, AddHom.coe_mk]
  rw [hsum]
  simp [yt, hx]

/-- Short word lemma (2): for |A| ≥ 2 and any W, some word of length ≤ n-1 sends a number
of points of A different from 1 into W. -/
theorem short_word (δ : Q → α → Q) (hsync : Synchronizing δ) (A W : Finset Q)
    (hA : 2 ≤ A.card) :
    ∃ u : List α, u.length ≤ Fintype.card Q - 1 ∧
      (A.filter (fun p => run δ p u ∈ W)).card ≠ 1 := by
  by_contra hcon
  push Not at hcon
  obtain ⟨w, hw⟩ := hsync
  have hAne : A.Nonempty := Finset.card_pos.1 (by omega)
  have hwne : ((A.filter (fun p => run δ p w ∈ W)).card : ℚ) - 1 ≠ 0 := by
    rw [sub_ne_zero]
    exact_mod_cast card_filter_reset_ne_one hw hA (· ∈ W)
  have hker : LinearMap.ker (phiW A W) ≠ ⊤ := by
    intro htop
    have hm : zvec δ A w ∈ LinearMap.ker (phiW A W) := htop ▸ Submodule.mem_top
    rw [LinearMap.mem_ker, phiW_zvec δ hAne] at hm
    exact hwne hm
  have hU : Module.finrank ℚ (LinearMap.ker (phiW A W)) ≤ Fintype.card Q - 1 := by
    have := Submodule.finrank_lt hker
    rw [Module.finrank_fintype_fun_eq_card] at this
    omega
  have hall := all_mem_of_finrank_le (zvec δ A) (letterMap δ) (zvec_append δ A)
    (zvec_nil_ne_zero δ hAne) _ _ hU (fun u hu => by
      rw [LinearMap.mem_ker, phiW_zvec δ hAne, hcon u hu]; simp)
  have hm := hall w
  rw [LinearMap.mem_ker, phiW_zvec δ hAne] at hm
  exact hwne hm

/-- Variant: for ∅ ≠ X ≠ Q, some word of length ≤ n - |X| and some q ∈ X such that the number
of points of A sent to q is not 1. -/
theorem short_word_variant (δ : Q → α → Q) (hsync : Synchronizing δ) (A X : Finset Q)
    (hA : 2 ≤ A.card) (hX : X.Nonempty) (hXQ : X ≠ univ) :
    ∃ u : List α, u.length ≤ Fintype.card Q - X.card ∧
      ∃ q ∈ X, (A.filter (fun p => run δ p u = q)).card ≠ 1 := by
  by_contra hcon
  push Not at hcon
  obtain ⟨w, hw⟩ := hsync
  have hAne : A.Nonempty := Finset.card_pos.1 (by omega)
  have hU : Module.finrank ℚ (LinearMap.ker (psiX A X)) ≤ Fintype.card Q - X.card := by
    have := LinearMap.finrank_range_add_finrank_ker (psiX A X)
    rw [LinearMap.range_eq_top.2 (psiX_surjective A X hXQ), finrank_top,
      Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card,
      Fintype.card_coe] at this
    omega
  have hall := all_mem_of_finrank_le (zvec δ A) (letterMap δ) (zvec_append δ A)
    (zvec_nil_ne_zero δ hAne) _ _ hU (fun u hu => by
      rw [LinearMap.mem_ker]
      funext x
      rw [psiX_zvec δ hAne, hcon u hu x x.2]
      simp)
  obtain ⟨x0, hx0⟩ := hX
  have hm := hall w
  rw [LinearMap.mem_ker] at hm
  have h1 := congr_fun hm ⟨x0, hx0⟩
  rw [psiX_zvec δ hAne] at h1
  have h2 : (A.filter (fun p => run δ p w = x0)).card = 1 := by
    have : ((A.filter (fun p => run δ p w = x0)).card : ℚ) = 1 := by
      simpa [sub_eq_zero] using h1
    exact_mod_cast this
  exact card_filter_reset_ne_one hw hA (· = x0) h2

end Cerny
