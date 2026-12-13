module

public import Mathlib

@[expose] public section

/-!
# §5.1 of COUNTEREXAMPLE.md: grouping a vanishing signed sum of powers of two

"清分母展开，带正负号的二次幂项数小于 R*_2。按实际指数排序，在相邻差超过 2 log R*_2 处断开。
最低组的和若非零，要被下一组最小二次幂整除，但绝对值比它小。……逐组可知每组的和为零。
同组内指数差的绝对值小于 R*_3，其与常数的等式已列入关系，故整组在新赋值中只乘一个共同因数。"

* cut_sum_zero: the part of the sum below a clean cut vanishes.
* Linked: two terms are not separated by any clean cut.
* linked_dist_le: linked exponents differ by at most (number of terms) * g.
* group_transfer: if new real exponents x_i keep the differences of linked exponents, the new
  sum of a_i 2^{x_i} still vanishes.
-/

open Finset

namespace Scholz.S58

variable {ι : Type*}

/-- t is a clean cut for the exponents e on s with gap g: no exponent lies in [t - g, t). -/
def CleanCut (s : Finset ι) (e : ι → ℕ) (g t : ℕ) : Prop := ∀ k ∈ s, e k < t → e k + g < t

/-- The part of a vanishing sum below a clean cut vanishes. -/
theorem cut_sum_zero (s : Finset ι) (a : ι → ℤ) (e : ι → ℕ) (g t : ℕ)
    (hsum : ∑ i ∈ s, a i * 2 ^ e i = 0) (hA : ∑ i ∈ s, |a i| < 2 ^ g)
    (hcut : CleanCut s e g t) :
    ∑ i ∈ s.filter (fun i => e i < t), a i * 2 ^ e i = 0 := by
  classical
  set S := ∑ i ∈ s.filter (fun i => e i < t), a i * 2 ^ e i with hS
  by_cases hempty : s.filter (fun i => e i < t) = ∅
  · rw [hS, hempty]; simp
  obtain ⟨i0, hi0⟩ := Finset.nonempty_iff_ne_empty.mpr hempty
  have hi0' := Finset.mem_filter.mp hi0
  have hgt : g + 1 ≤ t := by have := hcut i0 hi0'.1 hi0'.2; omega
  have hsplit := Finset.sum_filter_add_sum_filter_not s (fun i => e i < t)
    (fun i => a i * 2 ^ e i)
  rw [hsum] at hsplit
  have hdvd : (2:ℤ) ^ t ∣ S := by
    have : S = -∑ i ∈ s.filter (fun i => ¬ e i < t), a i * 2 ^ e i := by linarith
    rw [this, dvd_neg]
    apply Finset.dvd_sum
    intro i hi
    have := (Finset.mem_filter.mp hi).2
    exact Dvd.dvd.mul_left (pow_dvd_pow 2 (by omega)) _
  have habs : |S| < 2 ^ t := by
    calc |S| ≤ ∑ i ∈ s.filter (fun i => e i < t), |a i * 2 ^ e i| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ s.filter (fun i => e i < t), |a i| * 2 ^ (t - 1 - g) := by
          apply Finset.sum_le_sum
          intro i hi
          have hi' := (Finset.mem_filter.mp hi)
          have hlt := hcut i hi'.1 hi'.2
          rw [abs_mul, abs_pow, abs_two]
          apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
          exact pow_le_pow_right₀ (by norm_num) (by omega)
      _ = (∑ i ∈ s.filter (fun i => e i < t), |a i|) * 2 ^ (t - 1 - g) := by
          rw [Finset.sum_mul]
      _ ≤ (∑ i ∈ s, |a i|) * 2 ^ (t - 1 - g) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun _ _ _ => abs_nonneg _)
      _ < 2 ^ g * 2 ^ (t - 1 - g) := by
          apply mul_lt_mul_of_pos_right hA (by positivity)
      _ = 2 ^ (g + (t - 1 - g)) := by rw [pow_add]
      _ ≤ 2 ^ t := pow_le_pow_right₀ (by norm_num) (by omega)
  exact Int.eq_zero_of_abs_lt_dvd hdvd habs

/-- Two terms are linked if no clean cut separates their exponents. -/
def Linked (s : Finset ι) (e : ι → ℕ) (g : ℕ) (i j : ι) : Prop :=
  ∀ t, CleanCut s e g t → (e i < t ↔ e j < t)

theorem cleanCut_mono {s s' : Finset ι} (h : s' ⊆ s) {e : ι → ℕ} {g t : ℕ}
    (hc : CleanCut s e g t) : CleanCut s' e g t := fun k hk => hc k (h hk)

theorem linked_of_subset {s s' : Finset ι} (h : s' ⊆ s) {e : ι → ℕ} {g : ℕ} {i j : ι}
    (hl : Linked s' e g i j) : Linked s e g i j := fun t ht => hl t (cleanCut_mono h ht)

/-- Linked exponents differ by at most (number of terms) * g. -/
theorem linked_dist_le (s : Finset ι) (e : ι → ℕ) (g : ℕ) {i j : ι}
    (hl : Linked s e g i j) (hij : e i ≤ e j) : e j - e i ≤ s.card * g := by
  classical
  -- every t in (e i, e j] is not a clean cut, hence covered by some (e k, e k + g]
  have hcover : Finset.Ioc (e i) (e j) ⊆ s.biUnion (fun k => Finset.Ioc (e k) (e k + g)) := by
    intro t ht
    rw [Finset.mem_Ioc] at ht
    have hnot : ¬ CleanCut s e g t := by
      intro hc
      have := (hl t hc).mpr
      have h1 : e i < t := ht.1
      have h2 : ¬ e j < t := by omega
      exact h2 (by have := (hl t hc).mp h1; exact this)
    unfold CleanCut at hnot
    push_neg at hnot
    obtain ⟨k, hk, hkt, hkg⟩ := hnot
    exact Finset.mem_biUnion.mpr ⟨k, hk, Finset.mem_Ioc.mpr ⟨hkt, hkg⟩⟩
  have := Finset.card_le_card hcover
  have h2 := Finset.card_biUnion_le (s := s) (t := fun k => Finset.Ioc (e k) (e k + g))
  simp only [Nat.card_Ioc] at this h2
  have h3 : ∑ k ∈ s, (e k + g - e k) = s.card * g := by
    simp
  omega

/-- Transfer: the vanishing of a signed sum of powers of two persists for new real exponents
x_i that keep the differences between linked exponents. -/
theorem group_transfer [DecidableEq ι] (a : ι → ℤ) (e : ι → ℕ) (g : ℕ) (x : ι → ℝ) :
    ∀ s : Finset ι, ∑ i ∈ s, a i * 2 ^ e i = 0 → ∑ i ∈ s, |a i| < 2 ^ g →
    (∀ i ∈ s, ∀ j ∈ s, Linked s e g i j → x i - x j = (e i : ℝ) - e j) →
    ∑ i ∈ s, (a i : ℝ) * (2:ℝ) ^ x i = 0 := by
  intro s
  induction s using Finset.strongInduction with
  | H s ih =>
  intro hsum hA hx
  rcases s.eq_empty_or_nonempty with hse | hne
  · simp [hse]
  classical
  -- the minimal exponent and the first clean cut above it
  set m0 := (s.image e).min' (hne.image e) with hm0
  have hm0le : ∀ i ∈ s, m0 ≤ e i := fun i hi => Finset.min'_le _ _ (Finset.mem_image_of_mem e hi)
  obtain ⟨i0, hi0s, hi0⟩ : ∃ i0 ∈ s, e i0 = m0 := by
    have := Finset.min'_mem (s.image e) (hne.image e)
    simpa [← hm0] using this
  set Mx := (s.image e).max' (hne.image e) with hMx
  have hMxge : ∀ i ∈ s, e i ≤ Mx := fun i hi => Finset.le_max' _ _ (Finset.mem_image_of_mem e hi)
  have hex : ∃ t, m0 < t ∧ CleanCut s e g t := by
    refine ⟨Mx + g + 1, by have := hMxge i0 hi0s; omega, ?_⟩
    intro k hk _; have := hMxge k hk; omega
  set tstar := Nat.find hex with htstar
  have htstar_spec := Nat.find_spec hex
  have htstar_min : ∀ t, t < tstar → ¬ (m0 < t ∧ CleanCut s e g t) := fun t ht =>
    Nat.find_min hex ht
  set L := s.filter (fun i => e i < tstar) with hL
  set Rr := s.filter (fun i => ¬ e i < tstar) with hRr
  have hLsum : ∑ i ∈ L, a i * 2 ^ e i = 0 := cut_sum_zero s a e g tstar hsum hA htstar_spec.2
  -- all elements of L are linked to i0
  have hlinkL : ∀ i ∈ L, Linked s e g i i0 := by
    intro i hi t ht
    have hi' := Finset.mem_filter.mp hi
    constructor
    · intro _; have := hm0le i hi'.1; rw [hi0]; omega
    · intro h0
      rw [hi0] at h0
      by_contra hnot
      have hti : t ≤ e i := by omega
      have : t < tstar := by omega
      exact htstar_min t this ⟨h0, ht⟩
  have hLreal : ∑ i ∈ L, (a i : ℝ) * (2:ℝ) ^ x i = 0 := by
    have hcongr : ∀ i ∈ L, (a i : ℝ) * (2:ℝ) ^ x i =
        (2:ℝ) ^ (x i0 - e i0) * ((a i : ℝ) * (2:ℝ) ^ (e i : ℝ)) := by
      intro i hi
      have := hx i (Finset.mem_filter.mp hi).1 i0 hi0s (hlinkL i hi)
      have hxi : x i = (x i0 - e i0) + e i := by linarith
      rw [hxi, Real.rpow_add (by norm_num)]
      ring
    rw [Finset.sum_congr rfl hcongr, ← Finset.mul_sum]
    have : ∑ i ∈ L, (a i : ℝ) * (2:ℝ) ^ (e i : ℝ) = 0 := by
      have := congrArg (fun z : ℤ => (z : ℝ)) hLsum
      simp only [Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, Int.cast_zero] at this
      rw [← this]
      apply Finset.sum_congr rfl
      intro i _
      rw [Real.rpow_natCast]
    rw [this, mul_zero]
  -- the rest
  have hRsub : Rr ⊂ s := by
    refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, ?_⟩
    intro heq
    have : i0 ∈ Rr := heq ▸ hi0s
    have := (Finset.mem_filter.mp this).2
    rw [hi0] at this
    exact this htstar_spec.1
  have hRsum : ∑ i ∈ Rr, a i * 2 ^ e i = 0 := by
    have := Finset.sum_filter_add_sum_filter_not s (fun i => e i < tstar) (fun i => a i * 2 ^ e i)
    rw [hsum, ← hL, ← hRr, hLsum, zero_add] at this
    exact this
  have hRA : ∑ i ∈ Rr, |a i| < 2 ^ g :=
    lt_of_le_of_lt (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun _ _ _ => abs_nonneg _)) hA
  have hRx : ∀ i ∈ Rr, ∀ j ∈ Rr, Linked Rr e g i j → x i - x j = (e i : ℝ) - e j := by
    intro i hi j hj hl
    exact hx i (Finset.mem_filter.mp hi).1 j (Finset.mem_filter.mp hj).1
      (linked_of_subset (Finset.filter_subset _ _) hl)
  have hRreal := ih Rr hRsub hRsum hRA hRx
  have := Finset.sum_filter_add_sum_filter_not s (fun i => e i < tstar)
    (fun i => (a i : ℝ) * (2:ℝ) ^ x i)
  rw [← this, ← hL, ← hRr, hLreal, hRreal, add_zero]

/-- In a vanishing sum, every term with positive coefficient is linked to a term with negative
coefficient: the group between the two neighbouring clean cuts sums to zero. -/
theorem exists_neg_linked [DecidableEq ι] (s : Finset ι) (a : ι → ℤ) (e : ι → ℕ) (g : ℕ)
    (hsum : ∑ i ∈ s, a i * 2 ^ e i = 0) (hA : ∑ i ∈ s, |a i| < 2 ^ g)
    {i0 : ι} (hi0 : i0 ∈ s) (hpos : 0 < a i0) :
    ∃ j ∈ s, a j < 0 ∧ Linked s e g i0 j := by
  classical
  have hex : ∃ t, e i0 < t ∧ CleanCut s e g t := by
    refine ⟨∑ k ∈ s, e k + g + e i0 + 1, by omega, ?_⟩
    intro k hk _
    have : e k ≤ ∑ k ∈ s, e k := Finset.single_le_sum (fun _ _ => Nat.zero_le _) hk
    omega
  set t2 := Nat.find hex with ht2
  have ht2s := Nat.find_spec hex
  have ht2min : ∀ t, t < t2 → ¬ (e i0 < t ∧ CleanCut s e g t) := fun t ht => Nat.find_min hex ht
  set S1 := (Finset.range (e i0 + 1)).filter (fun t => CleanCut s e g t) with hS1
  have hS1ne : S1.Nonempty := ⟨0, by
    simp only [hS1, Finset.mem_filter, Finset.mem_range]
    exact ⟨by omega, fun k _ h => absurd h (Nat.not_lt_zero _)⟩⟩
  set t1 := S1.max' hS1ne with ht1
  have ht1mem := Finset.max'_mem S1 hS1ne
  have ht1clean : CleanCut s e g t1 := (Finset.mem_filter.mp ht1mem).2
  have ht1le : t1 ≤ e i0 := by
    have := (Finset.mem_filter.mp ht1mem).1
    rw [Finset.mem_range] at this; omega
  have ht1max : ∀ t, t ≤ e i0 → CleanCut s e g t → t ≤ t1 := fun t ht hc =>
    Finset.le_max' S1 t (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hc⟩)
  have hlow2 := cut_sum_zero s a e g t2 hsum hA ht2s.2
  have hlow1 := cut_sum_zero s a e g t1 hsum hA ht1clean
  set W := s.filter (fun i => t1 ≤ e i ∧ e i < t2) with hW
  have ht12 : t1 < t2 := by have := ht2s.1; omega
  have hWsum : ∑ i ∈ W, a i * 2 ^ e i = 0 := by
    have hsplit : s.filter (fun i => e i < t2) =
        (s.filter (fun i => e i < t1)) ∪ W := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_union, hW]
      constructor
      · rintro ⟨hi, h⟩
        by_cases h1 : e i < t1
        · exact Or.inl ⟨hi, h1⟩
        · exact Or.inr ⟨hi, by omega, h⟩
      · rintro (⟨hi, h⟩ | ⟨hi, _, h⟩)
        · exact ⟨hi, by omega⟩
        · exact ⟨hi, h⟩
    have hdisj : Disjoint (s.filter (fun i => e i < t1)) W := by
      rw [Finset.disjoint_left]
      intro i h1 h2
      simp only [Finset.mem_filter, hW] at h1 h2
      omega
    rw [hsplit, Finset.sum_union hdisj, hlow1, zero_add] at hlow2
    exact hlow2
  have hi0W : i0 ∈ W := Finset.mem_filter.mpr ⟨hi0, ht1le, ht2s.1⟩
  have hlinkW : ∀ j ∈ W, Linked s e g i0 j := by
    intro j hj t ht
    have hjW := (Finset.mem_filter.mp hj).2
    constructor
    · intro h
      have : t2 ≤ t := by
        by_contra hlt2; push_neg at hlt2
        exact ht2min t hlt2 ⟨h, ht⟩
      omega
    · intro h
      by_contra hge
      push_neg at hge
      have := ht1max t hge ht
      omega
  by_contra hno
  push_neg at hno
  have hnn : ∀ j ∈ W, 0 ≤ a j * 2 ^ e j := by
    intro j hj
    by_contra h
    push_neg at h
    have hneg : a j < 0 := by
      by_contra h'
      push_neg at h'
      have : 0 ≤ a j * 2 ^ e j := mul_nonneg h' (by positivity)
      linarith
    exact hno j (Finset.mem_filter.mp hj).1 hneg (hlinkW j hj)
  have h1 := Finset.single_le_sum hnn hi0W
  rw [hWsum] at h1
  have : 0 < a i0 * 2 ^ e i0 := mul_pos hpos (by positivity)
  linarith

/-- The same with the signs exchanged. -/
theorem exists_pos_linked [DecidableEq ι] (s : Finset ι) (a : ι → ℤ) (e : ι → ℕ) (g : ℕ)
    (hsum : ∑ i ∈ s, a i * 2 ^ e i = 0) (hA : ∑ i ∈ s, |a i| < 2 ^ g)
    {i0 : ι} (hi0 : i0 ∈ s) (hneg : a i0 < 0) :
    ∃ j ∈ s, 0 < a j ∧ Linked s e g i0 j := by
  have h1 : ∑ i ∈ s, (-a i) * 2 ^ e i = 0 := by
    simp only [neg_mul, Finset.sum_neg_distrib, hsum, neg_zero]
  have h2 : ∑ i ∈ s, |(-a) i| < 2 ^ g := by simpa using hA
  obtain ⟨j, hj, hjn, hl⟩ := exists_neg_linked s (fun i => -a i) e g h1 h2 hi0 (by simpa using hneg)
  exact ⟨j, hj, by simpa using hjn, hl⟩

end Scholz.S58
