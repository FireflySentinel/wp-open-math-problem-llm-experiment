import Mathlib

/-!
# Tensorization of entropy and of variance for indicator functions

Product probabilities on (∀ i, β i), where the product structure is taken over blocks bl : ι → κ
of coordinates.  For an indicator f of an event,
negMulLog (E f) ≤ ∑_k E[negMulLog (avg_k f)]  (inequality (12) of the proof of the `d² (log log d)²` bound, also used
over the blocks in §3.1), and E f (1 - E f) ≤ ∑_k E[avg_k f (1 - avg_k f)]  (the variance
inequality used in (15)).
-/

open Finset Real

set_option linter.unusedSectionVars false

noncomputable section
namespace SpherePack
namespace EntAux

section Merge
variable {ι κ : Type*} [DecidableEq κ] {β : ι → Type*} (bl : ι → κ)

/-- coordinates in the blocks of T taken from x, the others from ω -/
def mrg (T : Finset κ) (ω x : ∀ i, β i) : ∀ i, β i := fun i => if bl i ∈ T then x i else ω i

lemma mrg_invol (T : Finset κ) (x y : ∀ i, β i) :
    mrg bl T (mrg bl T x y) (mrg bl T y x) = x := by
  funext i; by_cases h : bl i ∈ T <;> simp [mrg, h]

lemma mrg_mrg (T U : Finset κ) (ω y x : ∀ i, β i) :
    mrg bl T (mrg bl U ω y) x = mrg bl (T ∪ U) ω (mrg bl T y x) := by
  funext i; by_cases h1 : bl i ∈ T <;> by_cases h2 : bl i ∈ U <;> simp [mrg, h1, h2]

lemma mrg_sub {T U : Finset κ} (hUT : U ⊆ T) (ω y x : ∀ i, β i) :
    mrg bl T (mrg bl U ω y) x = mrg bl T ω x := by
  funext i; by_cases h1 : bl i ∈ T
  · simp [mrg, h1]
  · have h2 : bl i ∉ U := fun h => h1 (hUT h)
    simp [mrg, h1, h2]

lemma mrg_self (T : Finset κ) (ω : ∀ i, β i) : mrg bl T ω ω = ω := by
  funext i; simp [mrg]

lemma mrg_empty (ω x : ∀ i, β i) : mrg bl (∅ : Finset κ) ω x = ω := by
  funext i; simp [mrg]

lemma mrg_univ [Fintype κ] (ω x : ∀ i, β i) : mrg bl (univ : Finset κ) ω x = x := by
  funext i; simp [mrg]

end Merge

section Measure
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq κ] {β : ι → Type*}
  [∀ i, Fintype (β i)] (bl : ι → κ)

/-- a probability on (∀ i, β i) which is a product over the blocks bl -/
structure IsProd (μ : (∀ i, β i) → ℝ) : Prop where
  nonneg : ∀ x, 0 ≤ μ x
  sum_one : ∑ x, μ x = 1
  swap : ∀ (T : Finset κ) (x y : ∀ i, β i), μ x * μ y = μ (mrg bl T x y) * μ (mrg bl T y x)

/-- conditional expectation over the blocks in T -/
def avg (μ : (∀ i, β i) → ℝ) (T : Finset κ) (F : (∀ i, β i) → ℝ) (ω : ∀ i, β i) : ℝ :=
  ∑ x, μ x * F (mrg bl T ω x)

/-- expectation -/
def ex (μ F : (∀ i, β i) → ℝ) : ℝ := ∑ x, μ x * F x

variable {bl}
variable {μ : (∀ i, β i) → ℝ}

lemma sum_mrg (hμ : IsProd bl μ) (T : Finset κ) (G : (∀ i, β i) → ℝ) :
    ∑ x, ∑ y, μ x * μ y * G (mrg bl T x y) = ∑ x, μ x * G x := by
  have hinv : Function.Involutive
      (fun p : (∀ i, β i) × (∀ i, β i) => (mrg bl T p.1 p.2, mrg bl T p.2 p.1)) := by
    intro p
    exact Prod.ext (mrg_invol bl T p.1 p.2) (mrg_invol bl T p.2 p.1)
  calc ∑ x, ∑ y, μ x * μ y * G (mrg bl T x y)
      = ∑ p : (∀ i, β i) × (∀ i, β i), μ p.1 * μ p.2 * G (mrg bl T p.1 p.2) :=
        (Fintype.sum_prod_type' (fun x y => μ x * μ y * G (mrg bl T x y))).symm
    _ = ∑ p : (∀ i, β i) × (∀ i, β i), μ p.1 * μ p.2 * G p.1 := by
        refine Fintype.sum_equiv (Function.Involutive.toPerm _ hinv) _ _ (fun p => ?_)
        simp only [Function.Involutive.coe_toPerm]
        rw [hμ.swap T p.1 p.2]
    _ = ∑ x, μ x * G x := by
        rw [Fintype.sum_prod_type' (fun x y => μ x * μ y * G x)]
        refine Finset.sum_congr rfl (fun x _ => ?_)
        calc ∑ y, μ x * μ y * G x = (μ x * G x) * ∑ y, μ y := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun y _ => by ring)
          _ = μ x * G x := by rw [hμ.sum_one, mul_one]

lemma ex_avg (hμ : IsProd bl μ) (T : Finset κ) (F : (∀ i, β i) → ℝ) :
    ex μ (avg bl μ T F) = ex μ F := by
  simp only [ex, avg]
  simp_rw [Finset.mul_sum, ← mul_assoc]
  exact sum_mrg hμ T F

lemma avg_avg (hμ : IsProd bl μ) (T U : Finset κ) (F : (∀ i, β i) → ℝ) :
    avg bl μ U (avg bl μ T F) = avg bl μ (T ∪ U) F := by
  funext ω
  simp only [avg]
  simp_rw [mrg_mrg, Finset.mul_sum, ← mul_assoc]
  exact sum_mrg hμ T (fun a => F (mrg bl (T ∪ U) ω a))

lemma avg_mrg {T U : Finset κ} (hUT : U ⊆ T) (F : (∀ i, β i) → ℝ) (ω y : ∀ i, β i) :
    avg bl μ T F (mrg bl U ω y) = avg bl μ T F ω := by
  simp only [avg]; simp_rw [mrg_sub bl hUT]

lemma avg_mul (T : Finset κ) (F G : (∀ i, β i) → ℝ) (hG : ∀ ω y, G (mrg bl T ω y) = G ω)
    (ω : ∀ i, β i) : avg bl μ T (fun x => F x * G x) ω = avg bl μ T F ω * G ω := by
  simp only [avg]; rw [Finset.sum_mul]
  refine Finset.sum_congr rfl (fun x _ => ?_); rw [hG]; ring

lemma ex_mul (hμ : IsProd bl μ) (T : Finset κ) (F G : (∀ i, β i) → ℝ)
    (hG : ∀ ω y, G (mrg bl T ω y) = G ω) :
    ex μ (fun x => F x * G x) = ex μ (fun x => avg bl μ T F x * G x) := by
  rw [← ex_avg hμ T (fun x => F x * G x)]
  simp only [ex]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [avg_mul T F G hG]

lemma avg_empty (hμ : IsProd bl μ) (F : (∀ i, β i) → ℝ) : avg bl μ ∅ F = F := by
  funext ω; simp only [avg, mrg_empty]; rw [← Finset.sum_mul, hμ.sum_one, one_mul]

lemma avg_univ [Fintype κ] (F : (∀ i, β i) → ℝ) (ω : ∀ i, β i) :
    avg bl μ univ F ω = ex μ F := by
  simp only [avg, ex, mrg_univ]

lemma ex_const (hμ : IsProd bl μ) (c : ℝ) : ex μ (fun _ => c) = c := by
  simp only [ex]; rw [← Finset.sum_mul, hμ.sum_one, one_mul]

lemma avg_nonneg (hμ : IsProd bl μ) (T : Finset κ) {F : (∀ i, β i) → ℝ} (hF : ∀ x, 0 ≤ F x)
    (ω : ∀ i, β i) : 0 ≤ avg bl μ T F ω :=
  Finset.sum_nonneg (fun x _ => mul_nonneg (hμ.nonneg x) (hF _))

lemma avg_le_one (hμ : IsProd bl μ) (T : Finset κ) {F : (∀ i, β i) → ℝ} (hF : ∀ x, F x ≤ 1)
    (ω : ∀ i, β i) : avg bl μ T F ω ≤ 1 := by
  calc avg bl μ T F ω ≤ ∑ x, μ x * 1 :=
        Finset.sum_le_sum (fun x _ => mul_le_mul_of_nonneg_left (hF _) (hμ.nonneg x))
    _ = 1 := by simp [hμ.sum_one]

lemma avg_pos (hμ : IsProd bl μ) (T : Finset κ) {F : (∀ i, β i) → ℝ} (hF0 : ∀ x, 0 ≤ F x)
    (ω : ∀ i, β i) (hω : μ ω ≠ 0) (hF : F ω = 1) : 0 < avg bl μ T F ω := by
  have h1 : μ ω * F (mrg bl T ω ω) ≤ avg bl μ T F ω :=
    Finset.single_le_sum (f := fun x => μ x * F (mrg bl T ω x))
      (fun x _ => mul_nonneg (hμ.nonneg x) (hF0 _)) (Finset.mem_univ ω)
  rw [mrg_self, hF, mul_one] at h1
  exact lt_of_lt_of_le (lt_of_le_of_ne (hμ.nonneg ω) (Ne.symm hω)) h1

/-- the two-factor step for the entropy -/
lemma ent_step (hμ : IsProd bl μ) (f : (∀ i, β i) → ℝ) (hf : ∀ x, f x = 0 ∨ f x = 1)
    (T : Finset κ) (k : κ) :
    ex μ (fun x => negMulLog (avg bl μ (insert k T) f x)) ≤
      ex μ (fun x => negMulLog (avg bl μ T f x)) + ex μ (fun x => negMulLog (avg bl μ {k} f x)) := by
  have f0 : ∀ x, 0 ≤ f x := fun x => by rcases hf x with h | h <;> simp [h]
  have key : ∀ U : Finset κ, ex μ (fun x => negMulLog (avg bl μ U f x)) =
      - ex μ (fun x => f x * Real.log (avg bl μ U f x)) := by
    intro U
    rw [ex_mul hμ U f (fun x => Real.log (avg bl μ U f x))
      (fun ω y => by rw [avg_mrg (subset_refl U)])]
    simp only [ex, negMulLog, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl (fun x _ => by ring)
  rw [key, key, key]
  have ht0 := avg_nonneg hμ T f0
  have hs0 := avg_nonneg hμ {k} f0
  have ha0 := avg_nonneg hμ (insert k T) f0
  have hpt : ∀ x, μ x * (f x * Real.log (avg bl μ T f x)) + μ x * (f x * Real.log (avg bl μ {k} f x))
      - μ x * (f x * Real.log (avg bl μ (insert k T) f x)) ≤
      μ x * (avg bl μ T f x * avg bl μ {k} f x / avg bl μ (insert k T) f x) - μ x * f x := by
    intro x
    by_cases hμx : μ x = 0
    · simp [hμx]
    rcases hf x with hfx | hfx
    · simp only [hfx, zero_mul, mul_zero, sub_zero, add_zero]
      exact mul_nonneg (hμ.nonneg x) (div_nonneg (mul_nonneg (ht0 x) (hs0 x)) (ha0 x))
    · have tp := avg_pos hμ T f0 x hμx hfx
      have sp := avg_pos hμ {k} f0 x hμx hfx
      have ap := avg_pos hμ (insert k T) f0 x hμx hfx
      have hl : Real.log (avg bl μ T f x) + Real.log (avg bl μ {k} f x)
          - Real.log (avg bl μ (insert k T) f x) ≤
          avg bl μ T f x * avg bl μ {k} f x / avg bl μ (insert k T) f x - 1 := by
        rw [← Real.log_mul tp.ne' sp.ne', ← Real.log_div (mul_pos tp sp).ne' ap.ne']
        exact Real.log_le_sub_one_of_pos (div_pos (mul_pos tp sp) ap)
      rw [hfx]
      have := mul_le_mul_of_nonneg_left hl (hμ.nonneg x)
      linarith
  have hE : ex μ (fun x => avg bl μ T f x * avg bl μ {k} f x / avg bl μ (insert k T) f x)
      ≤ ex μ f := by
    have h1 := ex_mul hμ T (avg bl μ {k} f)
      (fun x => avg bl μ T f x / avg bl μ (insert k T) f x)
      (fun ω y => by
        rw [avg_mrg (subset_refl T), avg_mrg (Finset.subset_insert k T)])
    have h2 : avg bl μ T (avg bl μ {k} f) = avg bl μ (insert k T) f := by
      rw [avg_avg hμ, ← Finset.insert_eq]
    rw [h2] at h1
    calc ex μ (fun x => avg bl μ T f x * avg bl μ {k} f x / avg bl μ (insert k T) f x)
        = ex μ (fun x => avg bl μ {k} f x * (avg bl μ T f x / avg bl μ (insert k T) f x)) := by
          simp only [ex]; exact Finset.sum_congr rfl (fun x _ => by ring)
      _ = ex μ (fun x => avg bl μ (insert k T) f x *
            (avg bl μ T f x / avg bl μ (insert k T) f x)) := h1
      _ ≤ ex μ (avg bl μ T f) := by
          simp only [ex]
          refine Finset.sum_le_sum (fun x _ => mul_le_mul_of_nonneg_left ?_ (hμ.nonneg x))
          by_cases hax : avg bl μ (insert k T) f x = 0
          · rw [hax]; simp only [div_zero, mul_zero]; exact ht0 x
          · field_simp
            exact le_refl _
      _ = ex μ f := ex_avg hμ T f
  have hsum := Finset.sum_le_sum (fun x (_ : x ∈ (univ : Finset (∀ i, β i))) => hpt x)
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib] at hsum
  simp only [ex] at hE ⊢
  linarith

/-- the two-factor step for the variance -/
lemma var_step (hμ : IsProd bl μ) (f : (∀ i, β i) → ℝ) (hf : ∀ x, f x = 0 ∨ f x = 1)
    (T : Finset κ) (k : κ) :
    ex μ (fun x => avg bl μ (insert k T) f x * (1 - avg bl μ (insert k T) f x)) ≤
      ex μ (fun x => avg bl μ T f x * (1 - avg bl μ T f x)) +
        ex μ (fun x => avg bl μ {k} f x * (1 - avg bl μ {k} f x)) := by
  have f0 : ∀ x, 0 ≤ f x := fun x => by rcases hf x with h | h <;> simp [h]
  have f1 : ∀ x, f x ≤ 1 := fun x => by rcases hf x with h | h <;> simp [h]
  have key : ∀ U : Finset κ, ex μ (fun x => avg bl μ U f x * (1 - avg bl μ U f x)) =
      ex μ f - ex μ (fun x => f x * avg bl μ U f x) := by
    intro U
    rw [ex_mul hμ U f (fun x => avg bl μ U f x) (fun ω y => by rw [avg_mrg (subset_refl U)])]
    rw [← ex_avg hμ U f]
    simp only [ex, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun x _ => by ring)
  rw [key, key, key]
  have ht1 := avg_le_one hμ T f1
  have hs1 := avg_le_one hμ {k} f1
  have hs0 := avg_nonneg hμ {k} f0
  have ht0 := avg_nonneg hμ T f0
  have hts : ex μ (fun x => avg bl μ T f x * avg bl μ {k} f x) =
      ex μ (fun x => f x * avg bl μ (insert k T) f x) := by
    have h1 := ex_mul hμ T (avg bl μ {k} f) (fun x => avg bl μ T f x)
      (fun ω y => by rw [avg_mrg (subset_refl T)])
    have h2 : avg bl μ T (avg bl μ {k} f) = avg bl μ (insert k T) f := by
      rw [avg_avg hμ, ← Finset.insert_eq]
    rw [h2] at h1
    have h3 := ex_mul hμ T f (fun x => avg bl μ (insert k T) f x)
      (fun ω y => by rw [avg_mrg (Finset.subset_insert k T)])
    calc ex μ (fun x => avg bl μ T f x * avg bl μ {k} f x)
        = ex μ (fun x => avg bl μ {k} f x * avg bl μ T f x) := by
          simp only [ex]; exact Finset.sum_congr rfl (fun x _ => by ring)
      _ = ex μ (fun x => avg bl μ (insert k T) f x * avg bl μ T f x) := h1
      _ = ex μ (fun x => avg bl μ T f x * avg bl μ (insert k T) f x) := by
          simp only [ex]; exact Finset.sum_congr rfl (fun x _ => by ring)
      _ = ex μ (fun x => f x * avg bl μ (insert k T) f x) := h3.symm
  have hpt : ∀ x, μ x * (f x * avg bl μ T f x) + μ x * (f x * avg bl μ {k} f x) ≤
      μ x * f x + μ x * (avg bl μ T f x * avg bl μ {k} f x) := by
    intro x
    have h1 : 0 ≤ f x * (1 - avg bl μ T f x) * (1 - avg bl μ {k} f x) :=
      mul_nonneg (mul_nonneg (f0 x) (by linarith [ht1 x])) (by linarith [hs1 x])
    have h2 : f x * (avg bl μ T f x * avg bl μ {k} f x) ≤ avg bl μ T f x * avg bl μ {k} f x := by
      have := mul_le_mul_of_nonneg_right (f1 x) (mul_nonneg (ht0 x) (hs0 x))
      linarith
    have h3 : f x * avg bl μ T f x + f x * avg bl μ {k} f x ≤
        f x + avg bl μ T f x * avg bl μ {k} f x := by nlinarith
    have := mul_le_mul_of_nonneg_left h3 (hμ.nonneg x)
    linarith
  have hsum := Finset.sum_le_sum (fun x (_ : x ∈ (univ : Finset (∀ i, β i))) => hpt x)
  simp only [Finset.sum_add_distrib] at hsum
  simp only [ex] at hts ⊢
  linarith

lemma tensor_gen (hμ : IsProd bl μ) (Φ : ℝ → ℝ) (f : (∀ i, β i) → ℝ)
    (hstep : ∀ (T : Finset κ) (k : κ), ex μ (fun x => Φ (avg bl μ (insert k T) f x)) ≤
      ex μ (fun x => Φ (avg bl μ T f x)) + ex μ (fun x => Φ (avg bl μ {k} f x)))
    (T : Finset κ) :
    ex μ (fun x => Φ (avg bl μ T f x)) ≤
      ex μ (fun x => Φ (f x)) + ∑ k ∈ T, ex μ (fun x => Φ (avg bl μ {k} f x)) := by
  induction T using Finset.induction_on with
  | empty => simp [avg_empty hμ]
  | @insert k T hk ih =>
    rw [Finset.sum_insert hk]
    linarith [hstep T k]

theorem ent_tensor [Fintype κ] (hμ : IsProd bl μ) (f : (∀ i, β i) → ℝ)
    (hf : ∀ x, f x = 0 ∨ f x = 1) :
    negMulLog (ex μ f) ≤ ∑ k, ex μ (fun x => negMulLog (avg bl μ {k} f x)) := by
  have h := tensor_gen hμ negMulLog f (ent_step hμ f hf) univ
  have h0 : ex μ (fun x => negMulLog (f x)) = 0 := by
    simp only [ex]; refine Finset.sum_eq_zero (fun x _ => ?_)
    rcases hf x with h | h <;> simp [h]
  have h1 : ex μ (fun x => negMulLog (avg bl μ univ f x)) = negMulLog (ex μ f) := by
    simp only [avg_univ]; exact ex_const hμ _
  rw [h1, h0, zero_add] at h; exact h

theorem var_tensor [Fintype κ] (hμ : IsProd bl μ) (f : (∀ i, β i) → ℝ)
    (hf : ∀ x, f x = 0 ∨ f x = 1) :
    ex μ f * (1 - ex μ f) ≤ ∑ k, ex μ (fun x => avg bl μ {k} f x * (1 - avg bl μ {k} f x)) := by
  have h := tensor_gen hμ (fun u => u * (1 - u)) f (var_step hμ f hf) univ
  have h0 : ex μ (fun x => f x * (1 - f x)) = 0 := by
    simp only [ex]; refine Finset.sum_eq_zero (fun x _ => ?_)
    rcases hf x with h | h <;> simp [h]
  have h1 : ex μ (fun x => avg bl μ univ f x * (1 - avg bl μ univ f x)) =
      ex μ f * (1 - ex μ f) := by
    simp only [avg_univ]; exact ex_const hμ _
  rw [h1, h0, zero_add] at h; exact h

end Measure

section ProdMeasure
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq κ] {β : ι → Type*}
  [∀ i, Fintype (β i)] [∀ i, DecidableEq (β i)]

/-- coordinatewise product of probabilities -/
def prodM (pr : ∀ i, β i → ℝ) (x : ∀ i, β i) : ℝ := ∏ i, pr i (x i)

lemma isProd_prodM (bl : ι → κ) (pr : ∀ i, β i → ℝ) (h0 : ∀ i v, 0 ≤ pr i v)
    (h1 : ∀ i, ∑ v, pr i v = 1) : IsProd bl (prodM pr) where
  nonneg x := Finset.prod_nonneg (fun i _ => h0 i _)
  sum_one := by
    simp only [prodM]; rw [← Fintype.prod_sum]; simp [h1]
  swap T x y := by
    simp only [prodM]; rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl (fun i _ => ?_)
    by_cases h : bl i ∈ T <;> simp [mrg, h, mul_comm]

lemma mrg_id_single (j : ι) (ω x : ∀ i, β i) :
    mrg (id : ι → ι) {j} ω x = Function.update ω j (x j) := by
  funext i; by_cases h : i = j
  · subst h; simp [mrg]
  · simp [mrg, h]

lemma sum_eq_sum_update (j : ι) (v₀ : β j) (F : (∀ i, β i) → ℝ) :
    ∑ x, F x = ∑ x ∈ univ.filter (fun x : ∀ i, β i => x j = v₀), ∑ v, F (Function.update x j v) := by
  rw [← Finset.sum_product']
  symm
  refine Finset.sum_nbij' (fun p => Function.update p.1 j p.2) (fun x => (Function.update x j v₀, x j))
    ?_ ?_ ?_ ?_ ?_
  · intro p _; exact Finset.mem_univ _
  · intro x _; simp
  · intro p hp
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and, and_true] at hp
    simp only [Function.update_idem, Function.update_self]
    rw [← hp, Function.update_eq_self]
  · intro x _; simp
  · intro p _; rfl

lemma prod_update (pr : ∀ i, β i → ℝ) (x : ∀ i, β i) (j : ι) (v : β j) :
    ∏ i, pr i (Function.update x j v i) = pr j v * ∏ i ∈ univ \ {j}, pr i (x i) := by
  have : ∀ i, pr i (Function.update x j v i) = Function.update (fun k => pr k (x k)) j (pr j v) i :=
    fun i => Function.apply_update (fun i => pr i) x j v i
  simp_rw [this]
  rw [Finset.prod_update_of_mem (Finset.mem_univ j)]

lemma sum_prodM_update (pr : ∀ i, β i → ℝ) (j : ι) (v₀ : β j) (F : (∀ i, β i) → ℝ) :
    ∑ x, prodM pr x * F x = ∑ x ∈ univ.filter (fun x : ∀ i, β i => x j = v₀),
      (∏ i ∈ univ \ {j}, pr i (x i)) * ∑ v, pr j v * F (Function.update x j v) := by
  rw [sum_eq_sum_update j v₀]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun v _ => ?_)
  simp only [prodM]; rw [prod_update]; ring

lemma nonempty_of_sum_one (pr : ∀ i, β i → ℝ) (j : ι) (h1 : ∑ v, pr j v = 1) : Nonempty (β j) := by
  by_contra h
  rw [not_nonempty_iff] at h
  simp [Finset.univ_eq_empty] at h1

lemma sum_prodM (pr : ∀ i, β i → ℝ) (h1 : ∀ i, ∑ v, pr i v = 1) : ∑ x, prodM pr x = 1 := by
  simp only [prodM]; rw [← Fintype.prod_sum]; simp [h1]

/-- conditional expectation along one coordinate of a product probability -/
lemma avg_prodM_single (pr : ∀ i, β i → ℝ) (h1 : ∀ i, ∑ v, pr i v = 1) (j : ι)
    (F : (∀ i, β i) → ℝ) (ω : ∀ i, β i) :
    avg (id : ι → ι) (prodM pr) {j} F ω = ∑ v, pr j v * F (Function.update ω j v) := by
  obtain ⟨v₀⟩ := nonempty_of_sum_one pr j (h1 j)
  simp only [avg, mrg_id_single]
  have hA := sum_prodM_update pr j v₀ (fun x => F (Function.update ω j (x j)))
  have hB := sum_prodM_update pr j v₀ (fun _ => (1 : ℝ))
  simp only [Function.update_self, mul_one] at hA hB
  rw [h1 j, sum_prodM pr h1] at hB
  simp only [mul_one] at hB
  rw [hA, ← Finset.sum_mul, ← hB, one_mul]

/-- expectations of a function not depending on coordinate j do not see the j-th factor -/
lemma ex_prodM_congr (pr pr2 : ∀ i, β i → ℝ) (j : ι) (hpr : ∀ i, i ≠ j → pr i = pr2 i)
    (h1 : ∑ v, pr j v = 1) (h1' : ∑ v, pr2 j v = 1) (G : (∀ i, β i) → ℝ)
    (hG : ∀ x v, G (Function.update x j v) = G x) : ex (prodM pr) G = ex (prodM pr2) G := by
  obtain ⟨v₀⟩ := nonempty_of_sum_one pr j h1
  simp only [ex]
  rw [sum_prodM_update pr j v₀, sum_prodM_update pr2 j v₀]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  simp only [hG, ← Finset.sum_mul, h1, h1', one_mul]
  congr 1
  refine Finset.prod_congr rfl (fun i hi => ?_)
  rw [hpr i (by simpa using hi)]

end ProdMeasure

end EntAux
end SpherePack
