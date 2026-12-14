import SpherePack.AvgNT

/-!
# Functions on `∏_j ℤ/p_j` that are sum-zero in the coordinates of `J` and constant in the others
-/

open Finset
noncomputable section
set_option linter.unusedSectionVars false
namespace SpherePack
namespace AvgNT

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ι → ℕ) [hp : ∀ j, Fact (p j).Prime]

lemma eq_of_agree' {β : Type*} (J : Finset ι) (f : ((j : ι) → ZMod (p j)) → β)
    (hconst : ∀ t, ∀ j ∉ J, ∀ s, f (Function.update t j s) = f t) :
    ∀ t s, (∀ j ∈ J, t j = s j) → f t = f s := by
  intro t s h
  suffices H : ∀ D : Finset ι, ∀ t, (∀ j, j ∉ D → t j = s j) → (∀ j ∈ D, j ∉ J) → f t = f s by
    refine H (Finset.univ.filter (fun j => t j ≠ s j)) t (fun j hj => ?_)
      (fun j hj hjJ => (Finset.mem_filter.1 hj).2 (h j hjJ))
    by_contra hne
    exact hj (Finset.mem_filter.2 ⟨Finset.mem_univ _, hne⟩)
  intro D
  induction D using Finset.induction_on with
  | empty => intro t ht _; congr 1; funext j; exact ht j (by simp)
  | insert a D ha ih =>
    intro t ht hD
    rw [← hconst t a (hD a (Finset.mem_insert_self a D)) (s a)]
    apply ih
    · intro j hj
      by_cases hja : j = a
      · subst hja; simp
      · rw [Function.update_of_ne hja]; exact ht j (by simp [hja, hj])
    · intro j hj; exact hD j (Finset.mem_insert_of_mem hj)

/-- the points `s` with `s_j ≠ 0` exactly for `j ∈ J` -/
def TsJ (J : Finset ι) : Finset ((j : ι) → ZMod (p j)) :=
  Fintype.piFinset (fun j => Finset.univ.filter (fun x : ZMod (p j) => (j ∈ J ↔ x ≠ 0)))

lemma mem_TsJ (J : Finset ι) (s : (j : ι) → ZMod (p j)) : s ∈ TsJ p J ↔ ∀ j, (j ∈ J ↔ s j ≠ 0) := by
  simp [TsJ, Fintype.mem_piFinset]

lemma card_TsJ (J : Finset ι) : (TsJ p J).card = ∏ j ∈ J, (p j - 1) := by
  rw [TsJ, Fintype.card_piFinset]
  have : ∀ j, (Finset.univ.filter (fun x : ZMod (p j) => (j ∈ J ↔ x ≠ 0))).card =
      if j ∈ J then p j - 1 else 1 := by
    intro j
    by_cases hj : j ∈ J
    · simp only [hj, true_iff, ite_true]
      rw [Finset.filter_ne' Finset.univ (0 : ZMod (p j)), Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ, ZMod.card]
    · simp only [hj, false_iff, not_not, ite_false]
      rw [Finset.filter_eq' Finset.univ (0 : ZMod (p j))]
      simp
  simp_rw [this]
  rw [Finset.prod_ite_mem Finset.univ J, Finset.univ_inter]

lemma fun_eq_zero {R : Type*} [CommRing R] (J : Finset ι) (f : ((j : ι) → ZMod (p j)) → R)
    (hsum : ∀ t, ∀ j ∈ J, ∑ s, f (Function.update t j s) = 0)
    (hconst : ∀ t, ∀ j ∉ J, ∀ s, f (Function.update t j s) = f t)
    (hz : ∀ t, t ∈ TsJ p J → f t = 0) : ∀ t, f t = 0 := by
  have key : ∀ k : ℕ, ∀ t : (j : ι) → ZMod (p j), (∀ j ∉ J, t j = 0) →
      (J.filter (fun j => t j = 0)).card = k → f t = 0 := by
    intro k
    induction k with
    | zero =>
      intro t hoff hk
      apply hz
      rw [mem_TsJ]
      intro j
      by_cases hj : j ∈ J
      · simp only [hj, true_iff]
        intro h0
        have : j ∈ J.filter (fun j => t j = 0) := mem_filter.2 ⟨hj, h0⟩
        rw [card_eq_zero.1 hk] at this; simp at this
      · simp only [hj, false_iff, not_not]; exact hoff j hj
    | succ k ih =>
      intro t hoff hk
      obtain ⟨j, hjf⟩ : (J.filter (fun j => t j = 0)).Nonempty := by
        rw [← card_pos, hk]; omega
      have hj := (mem_filter.1 hjf).1
      have htj := (mem_filter.1 hjf).2
      have h := hsum t j hj
      rw [← Finset.add_sum_erase _ _ (mem_univ (0 : ZMod (p j)))] at h
      have ht0 : Function.update t j 0 = t := by rw [Function.update_eq_self_iff]; exact htj.symm
      rw [ht0] at h
      have hrest : ∑ x ∈ (univ : Finset (ZMod (p j))).erase 0, f (Function.update t j x) = 0 := by
        refine Finset.sum_eq_zero (fun x hx => ?_)
        have hx0 : x ≠ 0 := Finset.ne_of_mem_erase hx
        apply ih
        · intro j' hj'
          rw [Function.update_of_ne (by rintro rfl; exact hj' hj)]; exact hoff j' hj'
        · have : J.filter (fun j' => Function.update t j x j' = 0) =
              (J.filter (fun j' => t j' = 0)).erase j := by
            ext j'
            simp only [mem_filter, mem_erase]
            by_cases hjj : j' = j
            · subst hjj; simp [hx0]
            · rw [Function.update_of_ne hjj]; simp [hjj]
          rw [this, card_erase_of_mem hjf, hk]; rfl
      rw [hrest, add_zero] at h
      exact h
  intro t
  let t' : (j : ι) → ZMod (p j) := fun j => if j ∈ J then t j else 0
  have h1 : f t = f t' := eq_of_agree' p J f hconst t t' (fun j hj => by simp [t', hj])
  rw [h1]
  exact key _ t' (fun j hj => by simp [t', hj]) rfl

/-- `∏_{j ∈ J} (δ_{s_j} - δ_0)(t_j)` -/
def pfZ (J : Finset ι) (s t : (j : ι) → ZMod (p j)) : ℤ :=
  ∏ j ∈ J, ((if t j = s j then 1 else 0) - (if t j = 0 then 1 else 0))

lemma pfZ_update_of_not_mem (J : Finset ι) (s t : (j : ι) → ZMod (p j)) {j : ι} (hj : j ∉ J)
    (x : ZMod (p j)) : pfZ p J s (Function.update t j x) = pfZ p J s t := by
  unfold pfZ
  refine Finset.prod_congr rfl (fun j' hj' => ?_)
  rw [Function.update_of_ne (by rintro rfl; exact hj hj')]

lemma sum_pfZ_update (J : Finset ι) (s t : (j : ι) → ZMod (p j)) {j : ι} (hj : j ∈ J) :
    ∑ x, pfZ p J s (Function.update t j x) = 0 := by
  unfold pfZ
  have : ∀ x : ZMod (p j), ∏ j' ∈ J, ((if Function.update t j x j' = s j' then (1 : ℤ) else 0) -
      (if Function.update t j x j' = 0 then 1 else 0)) =
      ((if x = s j then 1 else 0) - (if x = 0 then 1 else 0)) *
        ∏ j' ∈ J.erase j, ((if t j' = s j' then (1 : ℤ) else 0) - (if t j' = 0 then 1 else 0)) := by
    intro x
    rw [← Finset.mul_prod_erase J _ hj, Function.update_self]
    congr 1
    refine Finset.prod_congr rfl (fun j' hj' => ?_)
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj')]
  simp_rw [this, ← Finset.sum_mul, Finset.sum_sub_distrib]
  simp

lemma pfZ_delta (J : Finset ι) {s s' : (j : ι) → ZMod (p j)} (hs : s ∈ TsJ p J) (hs' : s' ∈ TsJ p J) :
    pfZ p J s s' = if s' = s then 1 else 0 := by
  rw [mem_TsJ] at hs hs'
  unfold pfZ
  have : ∀ j ∈ J, ((if s' j = s j then (1 : ℤ) else 0) - (if s' j = 0 then 1 else 0)) =
      if s' j = s j then 1 else 0 := by
    intro j hj
    rw [if_neg ((hs' j).1 hj), sub_zero]
  rw [Finset.prod_congr rfl this, Finset.prod_boole]
  congr 1
  apply propext
  constructor
  · intro h
    funext j
    by_cases hj : j ∈ J
    · exact h j hj
    · rw [not_not.1 (fun h' => hj ((hs' j).2 h')), not_not.1 (fun h' => hj ((hs j).2 h'))]
  · intro h j _; rw [h]

lemma pow_mod_eq (J : Finset ι) {M : Type*} [Monoid M] {ω : M} (hω : ω ^ mJ p J = 1) {j : ι}
    (hj : j ∈ J) (x : ℕ) : ω ^ (mJ p J / p j * (x % p j)) = ω ^ (mJ p J / p j * x) := by
  conv_rhs => rw [← Nat.mod_add_div x (p j)]
  rw [mul_add, pow_add, show mJ p J / p j * (p j * (x / p j)) = (p j * (mJ p J / p j)) * (x / p j) by ring,
    mul_mJ_div p J hj, pow_mul ω (mJ p J), hω, one_pow, mul_one]

lemma pow_iota_add (J : Finset ι) {M : Type*} [CommMonoid M] {ω : M} (hω : ω ^ mJ p J = 1)
    (t s : (j : ι) → ZMod (p j)) : ω ^ iota p J (t + s) = ω ^ iota p J t * ω ^ iota p J s := by
  unfold iota
  rw [← pow_add, ← Finset.sum_add_distrib, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_congr rfl (fun j hj => ?_)
  rw [Pi.add_apply, ZMod.val_add, pow_mod_eq p J hω hj, mul_add]

lemma sum_pfZ_mul_pow {R : Type*} [CommRing R] (J : Finset ι) (ω : R) (s : (j : ι) → ZMod (p j)) :
    ∑ t, (pfZ p J s t : R) * ω ^ iota p J t =
      ∏ j, (if j ∈ J then ω ^ (mJ p J / p j * (s j).val) - 1 else (p j : R)) := by
  have hprod : ∀ t : (j : ι) → ZMod (p j), (pfZ p J s t : R) * ω ^ iota p J t =
      ∏ j, (if j ∈ J then (((if t j = s j then 1 else 0) - (if t j = 0 then 1 else 0)) *
        ω ^ (mJ p J / p j * (t j).val)) else 1) := by
    intro t
    rw [Finset.prod_ite_mem Finset.univ J, Finset.univ_inter, Finset.prod_mul_distrib, pfZ, iota,
      ← Finset.prod_pow_eq_pow_sum]
    push_cast
    rfl
  simp_rw [hprod]
  have hswap := Finset.prod_univ_sum (fun j : ι => (Finset.univ : Finset (ZMod (p j))))
    (fun j (y : ZMod (p j)) => if j ∈ J then (((if y = s j then (1 : R) else 0) -
      (if y = 0 then 1 else 0)) * ω ^ (mJ p J / p j * y.val)) else 1)
  rw [Fintype.piFinset_univ] at hswap
  rw [← hswap]
  refine Finset.prod_congr rfl (fun j _ => ?_)
  by_cases hj : j ∈ J
  · simp only [hj, ite_true]
    simp_rw [sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul]
    rw [Finset.sum_ite_eq' Finset.univ (s j), Finset.sum_ite_eq' Finset.univ 0]
    simp
  · simp only [hj, ite_false]
    simp [ZMod.card]

lemma totient_mJ (hinj : Function.Injective p) (J : Finset ι) :
    (mJ p J).totient = ∏ j ∈ J, (p j - 1) := by
  induction J using Finset.induction_on with
  | empty => simp [mJ]
  | insert a J ha ih =>
    have hcop : Nat.Coprime (p a) (mJ p J) := by
      unfold mJ
      refine Nat.Coprime.prod_right (fun j hj => ?_)
      rw [Nat.coprime_primes (hp a).out (hp j).out]
      intro h; exact ha (hinj h ▸ hj)
    rw [show mJ p (insert a J) = p a * mJ p J from Finset.prod_insert ha, Nat.totient_mul hcop,
      Nat.totient_prime (hp a).out, ih, Finset.prod_insert ha]

end AvgNT
end SpherePack
