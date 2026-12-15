import Mathlib

/-!
# Tensorization of entropy and of variance for indicator functions

Product probabilities on (∀ i, β i), where the product structure is taken over blocks bl : ι → κ
of coordinates.  For an indicator f of an event of probability p = E f, with p_k = avg_k f its
conditional probability given all blocks except k,
negMulLog p ≤ ∑_k E[negMulLog p_k]  and  p (1 - p) ≤ ∑_k E[p_k (1 - p_k)].

Both have one proof.  Let z_T = avg_T f be the conditional mean of f given the blocks outside T.
For each of the jointly convex functions L(x,y) = x log(x/y) and L(x,y) = (x-y)², conditional
Jensen gives E L(z_T, z_{T∪{k}}) ≤ E L(f, p_k), since z_{T∪{k}} = avg_T p_k.  With
h(x) = x log x or x², E L(X,Y) = E h(X) - E h(Y) whenever Y is a conditional mean of X, so
E h(z_T) - E h(z_{T∪{k}}) ≤ E h(f) - E h(p_k); summing over k and using f ∈ {0,1} gives both.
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

section Convex

/-- the domain of x log (x/y): 0 ≤ x, 0 ≤ y, and y = 0 only if x = 0 -/
def RDom : Set (ℝ × ℝ) := {q | 0 ≤ q.1 ∧ 0 ≤ q.2 ∧ (q.2 = 0 → q.1 = 0)}

/-- x log (x/y) is jointly convex -/
lemma convexOn_relEnt : ConvexOn ℝ RDom (fun q : ℝ × ℝ => q.1 * log (q.1 / q.2)) := by
  refine ⟨?_, ?_⟩
  · intro p hp q hq a b ha hb hab
    obtain ⟨hp1, hp2, hp⟩ := hp
    obtain ⟨hq1, hq2, hq⟩ := hq
    simp only [RDom, Set.mem_ofPred_eq, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul]
    refine ⟨by positivity, by positivity, fun h0 => ?_⟩
    have e1 : a * p.2 = 0 := by nlinarith [mul_nonneg ha hp2, mul_nonneg hb hq2]
    have e2 : b * q.2 = 0 := by nlinarith [mul_nonneg ha hp2, mul_nonneg hb hq2]
    have f1 : a * p.1 = 0 := by
      rcases mul_eq_zero.1 e1 with h | h
      · simp [h]
      · simp [hp h]
    have f2 : b * q.1 = 0 := by
      rcases mul_eq_zero.1 e2 with h | h
      · simp [h]
      · simp [hq h]
    linarith
  · intro p hp q hq a b ha hb hab
    obtain ⟨hp1, hp2, hp⟩ := hp
    obtain ⟨hq1, hq2, hq⟩ := hq
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    rcases hp2.eq_or_lt with h2 | h2
    · -- p = (0, 0)
      rw [hp h2.symm, ← h2]
      simp only [mul_zero, zero_add, zero_mul]
      rcases eq_or_ne b 0 with hb0 | hb0
      · simp [hb0]
      · rw [mul_div_mul_left _ _ hb0]; ring_nf; exact le_refl _
    rcases hq2.eq_or_lt with h2' | h2'
    · -- q = (0, 0)
      rw [hq h2'.symm, ← h2']
      simp only [mul_zero, add_zero, zero_mul]
      rcases eq_or_ne a 0 with ha0 | ha0
      · simp [ha0]
      · rw [mul_div_mul_left _ _ ha0]; ring_nf; exact le_refl _
    -- both second coordinates positive: the perspective of t log t
    have hY : 0 < a * p.2 + b * q.2 := by
      rcases ha.eq_or_lt with ha0 | ha0
      · rw [← ha0] at hab ⊢; rw [zero_add] at hab; rw [hab]; simpa using h2'
      · exact add_pos_of_pos_of_nonneg (mul_pos ha0 h2) (mul_nonneg hb hq2)
    have hw : a * p.2 / (a * p.2 + b * q.2) + b * q.2 / (a * p.2 + b * q.2) = 1 := by
      field_simp
    have key := convexOn_mul_log.2 (Set.mem_Ici.2 (div_nonneg hp1 h2.le))
      (Set.mem_Ici.2 (div_nonneg hq1 h2'.le)) (div_nonneg (mul_nonneg ha h2.le) hY.le)
      (div_nonneg (mul_nonneg hb h2'.le) hY.le) hw
    simp only [smul_eq_mul] at key
    have harg : a * p.2 / (a * p.2 + b * q.2) * (p.1 / p.2) +
        b * q.2 / (a * p.2 + b * q.2) * (q.1 / q.2) =
        (a * p.1 + b * q.1) / (a * p.2 + b * q.2) := by
      field_simp
    rw [harg] at key
    have key2 := mul_le_mul_of_nonneg_left key hY.le
    have e1 : (a * p.2 + b * q.2) * ((a * p.1 + b * q.1) / (a * p.2 + b * q.2) *
        log ((a * p.1 + b * q.1) / (a * p.2 + b * q.2))) =
        (a * p.1 + b * q.1) * log ((a * p.1 + b * q.1) / (a * p.2 + b * q.2)) := by
      field_simp
    have e2 : (a * p.2 + b * q.2) * (a * p.2 / (a * p.2 + b * q.2) * (p.1 / p.2 * log (p.1 / p.2)) +
        b * q.2 / (a * p.2 + b * q.2) * (q.1 / q.2 * log (q.1 / q.2))) =
        a * (p.1 * log (p.1 / p.2)) + b * (q.1 * log (q.1 / q.2)) := by
      field_simp
    rw [e1, e2] at key2
    exact key2

/-- (x - y)² is jointly convex -/
lemma convexOn_sqDiff : ConvexOn ℝ Set.univ (fun q : ℝ × ℝ => (q.1 - q.2) ^ 2) := by
  refine ⟨convex_univ, fun p _ q _ a b ha hb hab => ?_⟩
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  obtain rfl : b = 1 - a := by linarith
  nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (p.1 - p.2 - (q.1 - q.2)))]

end Convex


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

/-- a conditional mean vanishing at a point of positive mass forces a finer one to vanish there -/
lemma avg_eq_zero (hμ : IsProd bl μ) {U V : Finset κ} (hUV : U ⊆ V) {F : (∀ i, β i) → ℝ}
    (hF : ∀ x, 0 ≤ F x) (ω : ∀ i, β i) (hω : μ ω ≠ 0) (h0 : avg bl μ V F ω = 0) :
    avg bl μ U F ω = 0 := by
  have hV : avg bl μ V (avg bl μ U F) = avg bl μ V F := by
    rw [avg_avg hμ, Finset.union_eq_right.2 hUV]
  have h1 : μ ω * avg bl μ U F (mrg bl V ω ω) ≤ avg bl μ V (avg bl μ U F) ω :=
    Finset.single_le_sum (f := fun x => μ x * avg bl μ U F (mrg bl V ω x))
      (fun x _ => mul_nonneg (hμ.nonneg x) (avg_nonneg hμ U hF _)) (Finset.mem_univ ω)
  rw [mrg_self, hV, h0] at h1
  have hpos : 0 < μ ω := lt_of_le_of_ne (hμ.nonneg ω) (Ne.symm hω)
  have h2 := avg_nonneg hμ U hF ω
  nlinarith

/-- conditional Jensen inequality for a jointly convex L -/
lemma ex_jensen (hμ : IsProd bl μ) {D : Set (ℝ × ℝ)} {L : ℝ × ℝ → ℝ} (hL : ConvexOn ℝ D L)
    (T : Finset κ) (a b : (∀ i, β i) → ℝ) (hab : ∀ x, μ x ≠ 0 → (a x, b x) ∈ D) :
    ex μ (fun x => L (avg bl μ T a x, avg bl μ T b x)) ≤ ex μ (fun x => L (a x, b x)) := by
  classical
  rw [← ex_avg hμ T (fun x => L (a x, b x))]
  refine Finset.sum_le_sum (fun ω _ => ?_)
  by_cases hω : μ ω = 0
  · simp [hω]
  refine mul_le_mul_of_nonneg_left ?_ (hμ.nonneg ω)
  have hsplit : ∀ G : (∀ i, β i) → ℝ,
      avg bl μ T G ω = ∑ x ∈ univ.filter (fun x => μ x ≠ 0), μ x * G (mrg bl T ω x) := by
    intro G
    simp only [avg]
    exact (Finset.sum_filter_of_ne (fun x _ hx => left_ne_zero_of_mul hx)).symm
  have h1 : ∑ x ∈ univ.filter (fun x => μ x ≠ 0), μ x = 1 := by
    rw [Finset.sum_filter_ne_zero, hμ.sum_one]
  have hmem : ∀ x ∈ univ.filter (fun x => μ x ≠ 0),
      (a (mrg bl T ω x), b (mrg bl T ω x)) ∈ D := by
    intro x hx
    rw [Finset.mem_filter] at hx
    have hne : μ ω * μ x ≠ 0 := mul_ne_zero hω hx.2
    rw [hμ.swap T ω x] at hne
    exact hab _ (left_ne_zero_of_mul hne)
  have hJ := hL.map_sum_le (fun x _ => hμ.nonneg x) h1 hmem
  have hpt : (∑ x ∈ univ.filter (fun x => μ x ≠ 0),
      μ x • (a (mrg bl T ω x), b (mrg bl T ω x))) = (avg bl μ T a ω, avg bl μ T b ω) := by
    rw [hsplit a, hsplit b]
    ext <;> simp [Prod.fst_sum, Prod.snd_sum]
  rw [hpt] at hJ
  rw [hsplit (fun x => L (a x, b x))]
  simpa only [smul_eq_mul] using hJ

/-- if Y = avg_U X is a conditional mean of X and L(x,y) = h x - h y - g y (x - y) on D,
then E L(X,Y) = E h(X) - E h(Y) -/
lemma ex_cond_mean (hμ : IsProd bl μ) {D : Set (ℝ × ℝ)} {L : ℝ × ℝ → ℝ} (h g : ℝ → ℝ)
    (hLh : ∀ q ∈ D, L q = h q.1 - h q.2 - g q.2 * (q.1 - q.2))
    (U : Finset κ) (X : (∀ i, β i) → ℝ) (hD : ∀ x, μ x ≠ 0 → (X x, avg bl μ U X x) ∈ D) :
    ex μ (fun x => L (X x, avg bl μ U X x)) =
      ex μ (fun x => h (X x)) - ex μ (fun x => h (avg bl μ U X x)) := by
  -- conditioning on Y: E[X g(Y)] = E[Y g(Y)]
  have hc := ex_mul hμ U X (fun x => g (avg bl μ U X x))
    (fun ω y => by rw [avg_mrg (subset_refl U)])
  have hpt : ∀ x, μ x * L (X x, avg bl μ U X x) = μ x * h (X x) - μ x * h (avg bl μ U X x)
      - (μ x * (X x * g (avg bl μ U X x)) - μ x * (avg bl μ U X x * g (avg bl μ U X x))) := by
    intro x
    by_cases hx : μ x = 0
    · simp [hx]
    rw [hLh _ (hD x hx)]; ring
  simp only [ex] at hc ⊢
  rw [Finset.sum_congr rfl (fun x _ => hpt x)]
  simp only [Finset.sum_sub_distrib]
  rw [hc]; ring

/-- one coordinate: with z = avg_T f, z' = avg_{T∪{k}} f and p_k = avg_{k} f,
E h(z) - E h(z') ≤ E h(f) - E h(p_k) -/
lemma tensor_step (hμ : IsProd bl μ) {D : Set (ℝ × ℝ)} {L : ℝ × ℝ → ℝ} (hL : ConvexOn ℝ D L)
    (h g : ℝ → ℝ) (hLh : ∀ q ∈ D, L q = h q.1 - h q.2 - g q.2 * (q.1 - q.2))
    (f : (∀ i, β i) → ℝ)
    (hD : ∀ U V : Finset κ, U ⊆ V → ∀ x, μ x ≠ 0 → (avg bl μ U f x, avg bl μ V f x) ∈ D)
    (T : Finset κ) (k : κ) :
    ex μ (fun x => h (avg bl μ T f x)) - ex μ (fun x => h (avg bl μ (insert k T) f x)) ≤
      ex μ (fun x => h (f x)) - ex μ (fun x => h (avg bl μ {k} f x)) := by
  -- the k-th block is independent of the others: the conditional mean of p_k is z'
  have hp : avg bl μ T (avg bl μ {k} f) = avg bl μ (insert k T) f := by
    rw [avg_avg hμ, ← Finset.insert_eq]
  -- z' is the conditional mean of z
  have hz : avg bl μ {k} (avg bl μ T f) = avg bl μ (insert k T) f := by
    rw [avg_avg hμ, Finset.union_comm, ← Finset.insert_eq]
  have hfk : ∀ x, μ x ≠ 0 → (f x, avg bl μ {k} f x) ∈ D := by
    intro x hx
    have := hD ∅ {k} (Finset.empty_subset _) x hx
    rwa [avg_empty hμ] at this
  -- conditional Jensen: E L(z, z') ≤ E L(f, p_k)
  have hJ := ex_jensen hμ hL T f (avg bl μ {k} f) hfk
  rw [hp] at hJ
  have e1 := ex_cond_mean hμ h g hLh {k} (avg bl μ T f) (fun x hx => by
    rw [hz]; exact hD T (insert k T) (Finset.subset_insert k T) x hx)
  rw [hz] at e1
  have e2 := ex_cond_mean hμ h g hLh {k} f hfk
  linarith

/-- the common proof: summing the steps over the blocks -/
lemma tensor_common [Fintype κ] (hμ : IsProd bl μ) {D : Set (ℝ × ℝ)} {L : ℝ × ℝ → ℝ}
    (hL : ConvexOn ℝ D L) (h g : ℝ → ℝ) (hLh : ∀ q ∈ D, L q = h q.1 - h q.2 - g q.2 * (q.1 - q.2))
    (f : (∀ i, β i) → ℝ)
    (hD : ∀ U V : Finset κ, U ⊆ V → ∀ x, μ x ≠ 0 → (avg bl μ U f x, avg bl μ V f x) ∈ D) :
    ex μ (fun x => h (f x)) - h (ex μ f) ≤
      ∑ k, (ex μ (fun x => h (f x)) - ex μ (fun x => h (avg bl μ {k} f x))) := by
  have key : ∀ T : Finset κ, ex μ (fun x => h (f x)) - ex μ (fun x => h (avg bl μ T f x)) ≤
      ∑ k ∈ T, (ex μ (fun x => h (f x)) - ex μ (fun x => h (avg bl μ {k} f x))) := by
    intro T
    induction T using Finset.induction_on with
    | empty => simp [avg_empty hμ]
    | @insert k T hk ih =>
      rw [Finset.sum_insert hk]
      linarith [tensor_step hμ hL h g hLh f hD T k]
  have := key univ
  simp only [avg_univ, ex_const hμ] at this
  exact this

theorem ent_tensor [Fintype κ] (hμ : IsProd bl μ) (f : (∀ i, β i) → ℝ)
    (hf : ∀ x, f x = 0 ∨ f x = 1) :
    negMulLog (ex μ f) ≤ ∑ k, ex μ (fun x => negMulLog (avg bl μ {k} f x)) := by
  have f0 : ∀ x, 0 ≤ f x := fun x => by rcases hf x with h | h <;> simp [h]
  have hLh : ∀ q ∈ RDom, q.1 * log (q.1 / q.2) =
      q.1 * log q.1 - q.2 * log q.2 - log q.2 * (q.1 - q.2) := by
    intro q hq
    obtain ⟨_, _, h3⟩ := hq
    by_cases h1 : q.1 = 0
    · rw [h1]; ring_nf
    · have h2 : q.2 ≠ 0 := fun h => h1 (h3 h)
      rw [Real.log_div h1 h2]; ring
  have h : ex μ (fun x => f x * log (f x)) - ex μ f * log (ex μ f) ≤
      ∑ k, (ex μ (fun x => f x * log (f x)) -
        ex μ (fun x => avg bl μ {k} f x * log (avg bl μ {k} f x))) :=
    tensor_common hμ convexOn_relEnt (fun x => x * log x) log hLh f
      (fun U V hUV x hx => ⟨avg_nonneg hμ U f0 x, avg_nonneg hμ V f0 x,
        avg_eq_zero hμ hUV f0 x hx⟩)
  -- f ∈ {0,1}
  have e0 : ex μ (fun x => f x * log (f x)) = 0 := by
    simp only [ex]; refine Finset.sum_eq_zero (fun x _ => ?_)
    rcases hf x with h | h <;> simp [h]
  have hneg : ∀ k, ex μ (fun x => negMulLog (avg bl μ {k} f x)) =
      ex μ (fun x => f x * log (f x)) - ex μ (fun x => avg bl μ {k} f x * log (avg bl μ {k} f x)) := by
    intro k; rw [e0]; simp only [ex, negMulLog, zero_sub, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl (fun x _ => by ring)
  rw [Finset.sum_congr rfl (fun k _ => hneg k), negMulLog]
  rw [e0] at h ⊢
  linarith

theorem var_tensor [Fintype κ] (hμ : IsProd bl μ) (f : (∀ i, β i) → ℝ)
    (hf : ∀ x, f x = 0 ∨ f x = 1) :
    ex μ f * (1 - ex μ f) ≤ ∑ k, ex μ (fun x => avg bl μ {k} f x * (1 - avg bl μ {k} f x)) := by
  have h : ex μ (fun x => f x ^ 2) - ex μ f ^ 2 ≤
      ∑ k, (ex μ (fun x => f x ^ 2) - ex μ (fun x => avg bl μ {k} f x ^ 2)) :=
    tensor_common hμ convexOn_sqDiff (fun x => x ^ 2) (fun y => 2 * y)
      (fun q _ => by ring) f (fun _ _ _ _ _ => Set.mem_univ _)
  -- f ∈ {0,1}, and E p_k = E f
  have e0 : ex μ (fun x => f x ^ 2) = ex μ f := by
    simp only [ex]; refine Finset.sum_congr rfl (fun x _ => ?_)
    rcases hf x with h | h <;> simp [h]
  have hv : ∀ k, ex μ (fun x => avg bl μ {k} f x * (1 - avg bl μ {k} f x)) =
      ex μ (fun x => f x ^ 2) - ex μ (fun x => avg bl μ {k} f x ^ 2) := by
    intro k; rw [e0, ← ex_avg hμ {k} f]
    simp only [ex, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun x _ => by ring)
  rw [Finset.sum_congr rfl (fun k _ => hv k)]
  rw [e0] at h ⊢
  nlinarith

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
