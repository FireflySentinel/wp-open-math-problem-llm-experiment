module

public import Mathlib
public import GrahamPebbling.Sec3.HFacts
public import GrahamPebbling.Sec3.Concrete
public import GrahamPebbling.Sec4.Main

@[expose] public section

/-!
# From Sec4.sec4_main (Helpers form) to the hypothesis hS of Peb3.Concrete.pebblingNumber_H
-/

noncomputable section

namespace Peb3.HF

open PebblingLean Sec4 Finset

@[simp] lemma hfacts_x : hfacts.x = Vtx.x := rfl
@[simp] lemma hfacts_s : hfacts.s = Vtx.s := rfl

lemma le6_1 (a b c d e f : ℕ) : a ≤ a + b + c + d + e + f := by omega
lemma le6_2 (a b c d e f : ℕ) : b ≤ a + b + c + d + e + f := by omega
lemma le6_3 (a b c d e f : ℕ) : c ≤ a + b + c + d + e + f := by omega
lemma le6_4 (a b c d e f : ℕ) : d ≤ a + b + c + d + e + f := by omega
lemma le6_5 (a b c d e f : ℕ) : e ≤ a + b + c + d + e + f := by omega
lemma le6_6 (a b c d e f : ℕ) : f ≤ a + b + c + d + e + f := by omega

/-- a sum of singles, injective where nonzero, is below B -/
lemma G1 {ι : Type*} (s : Finset ι) (f : ι → Vtx P0) (c : ι → ℕ) (B : Vtx P0 → ℕ)
    (hinj : ∀ i ∈ s, ∀ i' ∈ s, c i ≠ 0 → c i' ≠ 0 → f i = f i' → i = i')
    (hle : ∀ i ∈ s, c i ≤ B (f i)) (u : Vtx P0) :
    (∑ i ∈ s, Pi.single (f i) (c i) : Vtx P0 → ℕ) u ≤ B u := by
  rw [Finset.sum_apply]
  by_cases h : ∃ i ∈ s, f i = u ∧ c i ≠ 0
  · obtain ⟨i0, hi0, hf, hc⟩ := h
    rw [Finset.sum_eq_single i0]
    · subst hf; simpa using hle i0 hi0
    · intro i hi hne
      rw [Pi.single_apply]
      split_ifs with hu
      · by_contra hci
        exact hne (hinj i hi i0 hi0 hci hc (hu.symm.trans hf.symm))
      · rfl
    · intro h; exact absurd hi0 h
  · push Not at h
    rw [Finset.sum_eq_zero]
    · exact Nat.zero_le _
    · intro i hi
      rw [Pi.single_apply]
      split_ifs with hu
      · exact h i hi hu.symm
      · rfl

lemma G1₂ {ι κ : Type*} (s : Finset ι) (t : Finset κ) (f : ι → κ → Vtx P0) (c : ι → κ → ℕ)
    (B : Vtx P0 → ℕ)
    (hinj : ∀ i ∈ s, ∀ j ∈ t, ∀ i' ∈ s, ∀ j' ∈ t, c i j ≠ 0 → c i' j' ≠ 0 →
      f i j = f i' j' → i = i' ∧ j = j')
    (hle : ∀ i ∈ s, ∀ j ∈ t, c i j ≤ B (f i j)) (u : Vtx P0) :
    (∑ i ∈ s, ∑ j ∈ t, Pi.single (f i j) (c i j) : Vtx P0 → ℕ) u ≤ B u := by
  rw [← Finset.sum_product']
  exact G1 (s ×ˢ t) (fun x => f x.1 x.2) (fun x => c x.1 x.2) B
    (fun x hx x' hx' h1 h2 h3 => by
      rw [Finset.mem_product] at hx hx'
      obtain ⟨e1, e2⟩ := hinj _ hx.1 _ hx.2 _ hx'.1 _ hx'.2 h1 h2 h3
      exact Prod.ext e1 e2)
    (fun x hx => by rw [Finset.mem_product] at hx; exact hle _ hx.1 _ hx.2) u

lemma G1₃ {ι κ μ : Type*} (s : Finset ι) (t : Finset κ) (r : Finset μ)
    (f : ι → κ → μ → Vtx P0) (c : ι → κ → μ → ℕ) (B : Vtx P0 → ℕ)
    (hinj : ∀ i ∈ s, ∀ j ∈ t, ∀ k ∈ r, ∀ i' ∈ s, ∀ j' ∈ t, ∀ k' ∈ r, c i j k ≠ 0 → c i' j' k' ≠ 0 →
      f i j k = f i' j' k' → i = i' ∧ j = j' ∧ k = k')
    (hle : ∀ i ∈ s, ∀ j ∈ t, ∀ k ∈ r, c i j k ≤ B (f i j k)) (u : Vtx P0) :
    (∑ i ∈ s, ∑ j ∈ t, ∑ k ∈ r, Pi.single (f i j k) (c i j k) : Vtx P0 → ℕ) u ≤ B u := by
  have e : (∑ i ∈ s, ∑ j ∈ t, ∑ k ∈ r, Pi.single (f i j k) (c i j k) : Vtx P0 → ℕ)
      = ∑ i ∈ s, ∑ x ∈ t ×ˢ r, Pi.single (f i x.1 x.2) (c i x.1 x.2) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    exact (Finset.sum_product' t r fun a b => (Pi.single (f i a b) (c i a b) : Vtx P0 → ℕ)).symm
  rw [e]
  exact G1₂ s (t ×ˢ r) (fun i x => f i x.1 x.2) (fun i x => c i x.1 x.2) B
    (fun i hi x hx i' hi' x' hx' h1 h2 h3 => by
      rw [Finset.mem_product] at hx hx'
      obtain ⟨e1, e2, e3⟩ := hinj _ hi _ hx.1 _ hx.2 _ hi' _ hx'.1 _ hx'.2 h1 h2 h3
      exact ⟨e1, Prod.ext e2 e3⟩)
    (fun i hi x hx => by rw [Finset.mem_product] at hx; exact hle _ hi _ hx.1 _ hx.2) u

lemma G2 {ι : Type*} (s : Finset ι) (f : ι → Vtx P0) (c : ι → ℕ) (i0 : ι) (hi0 : i0 ∈ s)
    (u : Vtx P0) (hu : f i0 = u) :
    c i0 ≤ (∑ i ∈ s, Pi.single (f i) (c i) : Vtx P0 → ℕ) u := by
  rw [Finset.sum_apply]
  have := Finset.single_le_sum (f := fun i => (Pi.single (f i) (c i) : Vtx P0 → ℕ) u)
    (fun _ _ => Nat.zero_le _) hi0
  subst hu
  simpa using this

lemma G2₂ {ι κ : Type*} (s : Finset ι) (t : Finset κ) (f : ι → κ → Vtx P0) (c : ι → κ → ℕ)
    (i0 : ι) (j0 : κ) (hi0 : i0 ∈ s) (hj0 : j0 ∈ t) (u : Vtx P0) (hu : f i0 j0 = u) :
    c i0 j0 ≤ (∑ i ∈ s, ∑ j ∈ t, Pi.single (f i j) (c i j) : Vtx P0 → ℕ) u := by
  rw [← Finset.sum_product']
  exact G2 (s ×ˢ t) (fun x => f x.1 x.2) (fun x => c x.1 x.2) (i0, j0)
    (Finset.mem_product.2 ⟨hi0, hj0⟩) u hu

lemma G2₃ {ι κ μ : Type*} (s : Finset ι) (t : Finset κ) (r : Finset μ)
    (f : ι → κ → μ → Vtx P0) (c : ι → κ → μ → ℕ) (i0 : ι) (j0 : κ) (k0 : μ)
    (hi0 : i0 ∈ s) (hj0 : j0 ∈ t) (hk0 : k0 ∈ r) (u : Vtx P0) (hu : f i0 j0 k0 = u) :
    c i0 j0 k0 ≤ (∑ i ∈ s, ∑ j ∈ t, ∑ k ∈ r, Pi.single (f i j k) (c i j k) : Vtx P0 → ℕ) u := by
  have e : (∑ i ∈ s, ∑ j ∈ t, ∑ k ∈ r, Pi.single (f i j k) (c i j k) : Vtx P0 → ℕ)
      = ∑ i ∈ s, ∑ x ∈ t ×ˢ r, Pi.single (f i x.1 x.2) (c i x.1 x.2) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    exact (Finset.sum_product' t r fun a b => (Pi.single (f i a b) (c i a b) : Vtx P0 → ℕ)).symm
  rw [e]
  exact G2₂ s (t ×ˢ r) (fun i x => f i x.1 x.2) (fun i x => c i x.1 x.2) i0 (j0, k0) hi0
    (Finset.mem_product.2 ⟨hj0, hk0⟩) u hu

lemma mass_add (A B : Vtx P0 → ℕ) : ∑ v, (A + B) v = ∑ v, A v + ∑ v, B v := by
  simp [Finset.sum_add_distrib]

lemma mass_sum {ι : Type*} (s : Finset ι) (A : ι → Vtx P0 → ℕ) :
    ∑ v, (∑ i ∈ s, A i) v = ∑ i ∈ s, ∑ v, A i v := by
  simp only [Finset.sum_apply]
  exact Finset.sum_comm

lemma mass_single (a : Vtx P0) (c : ℕ) : ∑ v, (Pi.single a c : Vtx P0 → ℕ) v = c := by
  simp

lemma mass_cfg (h : Helpers) : ∑ v : Vtx P0, hfacts.cfg h v = h.total := by
  simp only [HFacts.cfg, mass_add, mass_sum, mass_single, Helpers.total]

/-- The helpers of a distribution C. -/
def hv (C : Vtx P0 → ℕ) : Helpers where
  hP p := C (.one (.p (eN p)))
  hR q := C (.one (.q (eY q)))
  hZ v := C (.one (.z (eZ v)))
  huP p j := if 2 ≤ j ∧ j + 1 ≤ LL then C (lowV (.up (eN p)) j) else 0
  huZ v j := if 2 ≤ j ∧ j + 1 ≤ LL then C (lowV (.uz (eZ v)) j) else 0
  hk q p j := if 2 ≤ j ∧ j + 1 ≤ LL then C (lowV (.k (eY q) (eN p)) j) else 0
  supp_uP p j h := by by_contra hc; rw [if_neg hc] at h; exact h rfl
  supp_uZ v j h := by by_contra hc; rw [if_neg hc] at h; exact h rfl
  supp_kk q p j h := by by_contra hc; rw [if_neg hc] at h; exact h rfl

def kind : Vtx P0 → ℕ
  | .one (.p _) => 1
  | .one (.q _) => 2
  | .one (.z _) => 3
  | .low (.up _) _ => 4
  | .low (.uz _) _ => 5
  | .low (.k _ _) _ => 6
  | _ => 0

def part (C : Vtx P0 → ℕ) (k : ℕ) (u : Vtx P0) : ℕ := if kind u = k then C u else 0

lemma parts_le (C : Vtx P0 → ℕ) (u : Vtx P0) :
    part C 1 u + part C 2 u + part C 3 u + part C 4 u + part C 5 u + part C 6 u
      ≤ if u = .x then 0 else C u := by
  cases u with
  | x => simp [part, kind]
  | one b => cases b <;> simp [part, kind]
  | low l j => cases l <;> simp [part, kind]
  | high g j => simp [part, kind]
  | s => simp [part, kind]

lemma valid_of_ne {j a : ℕ} (h : (if 2 ≤ j ∧ j + 1 ≤ LL then a else 0) ≠ 0) :
    2 ≤ j ∧ j + 1 ≤ LL := by
  by_contra hc; rw [if_neg hc] at h; exact h rfl

lemma lowV_valid (l : Line P0) {j : ℕ} (hj : 2 ≤ j ∧ j + 1 ≤ LL) :
    lowV l j = .low l ⟨j - 2, by rw [hL] at hj; omega⟩ :=
  lowV_eq l j _

lemma lowV_inj {l l' : Line P0} {j j' : ℕ} (hj : 2 ≤ j ∧ j + 1 ≤ LL)
    (hj' : 2 ≤ j' ∧ j' + 1 ≤ LL) (h : lowV l j = lowV l' j') : l = l' ∧ j = j' := by
  rw [lowV_valid l hj, lowV_valid l' hj'] at h
  simp only [Vtx.low.injEq, Fin.mk.injEq] at h
  exact ⟨h.1, by omega⟩

lemma part_lowV (C : Vtx P0 → ℕ) (l : Line P0) (k : ℕ) (hk : kind (.low l ⟨0, by have := L3; omega⟩) = k)
    {j : ℕ} (hj : 2 ≤ j ∧ j + 1 ≤ LL) : part C k (lowV l j) = C (lowV l j) := by
  rw [lowV_valid l hj]
  unfold part
  rw [if_pos]
  rw [← hk]
  cases l <;> rfl

lemma cfg_le (C : Vtx P0 → ℕ) (u : Vtx P0) :
    hfacts.cfg (hv C) u ≤ if u = .x then 0 else C u := by
  refine le_trans ?_ (parts_le C u)
  simp only [HFacts.cfg, Pi.add_apply]
  refine add_le_add (add_le_add (add_le_add (add_le_add (add_le_add ?_ ?_) ?_) ?_) ?_) ?_
  · exact G1 univ (fun p => Vtx.one (.p (eN p))) (fun p => C (.one (.p (eN p)))) (part C 1)
      (fun p _ p' _ _ _ h => by simpa using h) (fun p _ => by simp [part, kind]) u
  · exact G1 univ (fun q => Vtx.one (.q (eY q))) (fun q => C (.one (.q (eY q)))) (part C 2)
      (fun p _ p' _ _ _ h => by simpa using h) (fun p _ => by simp [part, kind]) u
  · exact G1 univ (fun v => Vtx.one (.z (eZ v))) (fun v => C (.one (.z (eZ v)))) (part C 3)
      (fun p _ p' _ _ _ h => by simpa using h) (fun p _ => by simp [part, kind]) u
  · refine G1₂ univ (range LL) (fun p j => lowV (.up (eN p)) j) (fun p j => (hv C).huP p j)
      (part C 4) ?_ ?_ u
    · intro p _ j _ p' _ j' _ h1 h2 h3
      obtain ⟨e1, e2⟩ := lowV_inj (valid_of_ne h1) (valid_of_ne h2) h3
      exact ⟨eN.injective (Line.up.inj e1), e2⟩
    · intro p _ j _
      simp only [hv]
      split_ifs with hj
      · rw [part_lowV C _ 4 rfl hj]
      · exact Nat.zero_le _
  · refine G1₂ univ (range LL) (fun v j => lowV (.uz (eZ v)) j) (fun v j => (hv C).huZ v j)
      (part C 5) ?_ ?_ u
    · intro p _ j _ p' _ j' _ h1 h2 h3
      obtain ⟨e1, e2⟩ := lowV_inj (valid_of_ne h1) (valid_of_ne h2) h3
      exact ⟨eZ.injective (Line.uz.inj e1), e2⟩
    · intro p _ j _
      simp only [hv]
      split_ifs with hj
      · rw [part_lowV C _ 5 rfl hj]
      · exact Nat.zero_le _
  · refine G1₃ univ univ (range LL) (fun q p j => lowV (.k (eY q) (eN p)) j)
      (fun q p j => (hv C).hk q p j) (part C 6) ?_ ?_ u
    · intro q _ p _ j _ q' _ p' _ j' _ h1 h2 h3
      obtain ⟨e1, e2⟩ := lowV_inj (valid_of_ne h1) (valid_of_ne h2) h3
      obtain ⟨e3, e4⟩ := Line.k.inj e1
      exact ⟨eY.injective e3, eN.injective e4, e2⟩
    · intro q _ p _ j _
      simp only [hv]
      split_ifs with hj
      · rw [part_lowV C _ 6 rfl hj]
      · exact Nat.zero_le _

lemma lower (C : Vtx P0 → ℕ) (hlev : ∀ v, v ≠ Vtx.x → 0 < C v → v.lev ≤ P0.L - 2)
    (u : Vtx P0) (hu : u ≠ .x) : C u ≤ hfacts.cfg (hv C) u := by
  have h3 := L3
  have hLD := LD
  simp only [HFacts.cfg, Pi.add_apply]
  cases u with
  | x => exact absurd rfl hu
  | one b =>
    cases b with
    | p i =>
      refine le_trans ?_ (le6_1 _ _ _ _ _ _)
      have := G2 univ (fun p => Vtx.one (.p (eN p))) (fun p => (hv C).hP p)
        (eN.symm i) (mem_univ _) (.one (.p i)) (by simp)
      simpa [hv] using this
    | q i =>
      refine le_trans ?_ (le6_2 _ _ _ _ _ _)
      have := G2 univ (fun q => Vtx.one (.q (eY q))) (fun q => (hv C).hR q)
        (eY.symm i) (mem_univ _) (.one (.q i)) (by simp)
      simpa [hv] using this
    | z i =>
      refine le_trans ?_ (le6_3 _ _ _ _ _ _)
      have := G2 univ (fun v => Vtx.one (.z (eZ v))) (fun v => (hv C).hZ v)
        (eZ.symm i) (mem_univ _) (.one (.z i)) (by simp)
      simpa [hv] using this
  | low l j =>
    have hj := j.isLt
    have hv' : 2 ≤ j.val + 2 ∧ j.val + 2 + 1 ≤ LL := by rw [hL]; omega
    have hmem : j.val + 2 ∈ range LL := by rw [Finset.mem_range, hL]; omega
    have hlow : ∀ l', lowV l' (j.val + 2) = Vtx.low l' j := by
      intro l'; rw [lowV_valid l' hv']; congr 1
    cases l with
    | up i =>
      refine le_trans ?_ (le6_4 _ _ _ _ _ _)
      have := G2₂ univ (range LL) (fun p j => lowV (.up (eN p)) j) (fun p j => (hv C).huP p j)
        (eN.symm i) (j.val + 2) (mem_univ _) hmem (.low (.up i) j) (by simp [hlow])
      simp only [hv, if_pos hv', Equiv.apply_symm_apply, hlow] at this
      exact this
    | uz i =>
      refine le_trans ?_ (le6_5 _ _ _ _ _ _)
      have := G2₂ univ (range LL) (fun v j => lowV (.uz (eZ v)) j) (fun v j => (hv C).huZ v j)
        (eZ.symm i) (j.val + 2) (mem_univ _) hmem (.low (.uz i) j) (by simp [hlow])
      simp only [hv, if_pos hv', Equiv.apply_symm_apply, hlow] at this
      exact this
    | k q p =>
      refine le_trans ?_ (le6_6 _ _ _ _ _ _)
      have := G2₃ univ univ (range LL) (fun q p j => lowV (.k (eY q) (eN p)) j)
        (fun q p j => (hv C).hk q p j) (eY.symm q) (eN.symm p) (j.val + 2) (mem_univ _)
        (mem_univ _) hmem (.low (.k q p) j) (by simp [hlow])
      simp only [hv, if_pos hv', Equiv.apply_symm_apply, hlow] at this
      exact this
  | high g j =>
    by_contra hlt
    have := hlev _ hu (by omega)
    simp only [Vtx.lev] at this
    omega
  | s =>
    by_contra hlt
    have := hlev _ hu (by omega)
    simp only [Vtx.lev] at this
    omega

end Peb3.HF

namespace Peb3.Concrete

open PebblingLean Sec4 Finset PebblingNumberConjecture Peb3.HF

/-- The hypothesis hS of pebblingNumber_H for P0, from Sec4.sec4_main. -/
theorem hS_P0 (h56 : Sec56Result) :
    ∀ C : Vtx P0 → ℕ, ∑ v, C v = 2 ^ P0.D →
      ∑ v ∈ Finset.univ.erase Vtx.x, C v < 3 * Fintype.card (Vtx P0) ^ 2 →
      (∀ v, v ≠ Vtx.x → 0 < C v → v.lev ≤ P0.L - 2) → ∃ B, IsReachable (H P0) C B ∧ 1 ≤ B Vtx.s := by
  intro C hC hM hlev
  have hmass := mass_cfg (hv C)
  have hup : (hv C).total ≤ ∑ v ∈ univ.erase Vtx.x, C v := by
    rw [← hmass]
    calc ∑ v, hfacts.cfg (hv C) v ≤ ∑ v, (if v = Vtx.x then 0 else C v) :=
          Finset.sum_le_sum fun v _ => cfg_le C v
      _ = ∑ v ∈ univ.erase Vtx.x, C v := by
          rw [← Finset.add_sum_erase _ _ (mem_univ Vtx.x)]
          simp only [↓reduceIte, zero_add]
          refine Finset.sum_congr rfl fun v hv => ?_
          rw [if_neg (Finset.ne_of_mem_erase hv)]
  have hlo : ∑ v ∈ univ.erase Vtx.x, C v ≤ (hv C).total := by
    rw [← hmass]
    calc ∑ v ∈ univ.erase Vtx.x, C v ≤ ∑ v ∈ univ.erase Vtx.x, hfacts.cfg (hv C) v :=
          Finset.sum_le_sum fun v hv => lower C hlev v (Finset.ne_of_mem_erase hv)
      _ ≤ ∑ v, hfacts.cfg (hv C) v := Finset.sum_le_sum_of_subset (subset_univ _)
  have hCx : C Vtx.x + ∑ v ∈ univ.erase Vtx.x, C v = 2 ^ P0.D := by
    rw [Finset.add_sum_erase _ _ (mem_univ _), hC]
  have hcard := card_bound P0
  have hpow : 2 ^ (P0.L - 1) ≤ 2 ^ (P0.D - P0.L) :=
    Nat.pow_le_pow_right (by norm_num) (by rw [P0.hD]; omega)
  have hMb : (hv C).total < 2 ^ (DD - LL) := by
    rw [hD, hL]; omega
  have hCle : Pi.single hfacts.x (2 ^ DD - (hv C).total) + hfacts.cfg (hv C) ≤ C := by
    intro u
    simp only [Pi.add_apply]
    have hu := cfg_le C u
    by_cases hux : u = Vtx.x
    · subst hux
      simp only [↓reduceIte] at hu
      rw [Pi.single_eq_same, hD]
      omega
    · simp only [hux, ↓reduceIte] at hu
      rw [Pi.single_eq_of_ne hux]
      omega
  exact sec4_main hfacts (hv C) C hMb hCle h56

end Peb3.Concrete
