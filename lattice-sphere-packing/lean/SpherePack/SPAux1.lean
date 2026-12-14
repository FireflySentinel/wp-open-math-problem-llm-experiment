import SpherePack.SPAux0

/-!
# Canonical lines of `(ZMod p)^v`, fibres of the linear forms
-/

open Finset
noncomputable section
namespace SpherePack
namespace SPAux

open SPReg

variable {p : ℕ} [hp : Fact p.Prime]

lemma canonical_ne_zero {v : ℕ} {w : Fin v → ZMod p} (h : IsCanonical w) : w ≠ 0 := by
  obtain ⟨i, hi, _⟩ := h
  intro h0
  rw [h0] at hi
  simp at hi

/-- two canonical vectors that are proportional are equal -/
lemma canonical_smul_eq_one {v : ℕ} {w : Fin v → ZMod p} (hw : IsCanonical w) {μ : ZMod p}
    (hμw : IsCanonical (μ • w)) : μ = 1 := by
  obtain ⟨i, hi1, hi0⟩ := hw
  obtain ⟨j, hj1, hj0⟩ := hμw
  have hμ : μ ≠ 0 := by
    intro h; rw [h, zero_smul] at hj1; simp at hj1
  rcases lt_trichotomy i j with h | h | h
  · have := hj0 i h
    simp only [Pi.smul_apply, smul_eq_mul, hi1, mul_one] at this
    exact absurd this hμ
  · subst h
    simpa [hi1] using hj1
  · have := hi0 j h
    simp [this] at hj1

lemma eq_of_canonical_smul {v : ℕ} {w w' : Fin v → ZMod p} (hw : IsCanonical w)
    (hw' : IsCanonical w') {μ : ZMod p} (h : w' = μ • w) : w' = w := by
  have : μ = 1 := canonical_smul_eq_one hw (h ▸ hw')
  rw [h, this, one_smul]

lemma exists_canonical {v : ℕ} {w : Fin v → ZMod p} (hw : w ≠ 0) :
    ∃ ℓ : Fin v → ZMod p, IsCanonical ℓ ∧ ∃ μ : ZMod p, μ ≠ 0 ∧ w = μ • ℓ := by
  have hne : (univ.filter (fun i => w i ≠ 0)).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at h
    exact hw (funext fun i => by simpa using h (mem_univ i))
  set i := (univ.filter (fun i => w i ≠ 0)).min' hne with hi
  have hwi : w i ≠ 0 := (mem_filter.mp (Finset.min'_mem _ hne)).2
  refine ⟨(w i)⁻¹ • w, ⟨i, ?_, fun i' hi' => ?_⟩, w i, hwi, ?_⟩
  · simp [hwi]
  · have : w i' = 0 := by
      by_contra h
      have := Finset.min'_le _ i'
        (Finset.mem_filter.mpr ⟨Finset.mem_univ i', h⟩ : i' ∈ univ.filter (fun i => w i ≠ 0))
      rw [← hi] at this
      exact absurd hi' (not_lt.mpr this)
    simp [this]
  · rw [smul_smul, mul_inv_cancel₀ hwi, one_smul]

lemma card_ne_zero_zmod : (univ.filter (fun μ : ZMod p => μ ≠ 0)).card = p - 1 := by
  rw [Finset.filter_ne' univ (0 : ZMod p), card_erase_of_mem (mem_univ _), card_univ, ZMod.card]

/-- counting nonzero vectors by their lines -/
lemma card_nonzero_eq {v : ℕ} (Q : (Fin v → ZMod p) → Prop) [DecidablePred Q]
    (hQ : ∀ (w : Fin v → ZMod p) (μ : ZMod p), μ ≠ 0 → (Q (μ • w) ↔ Q w)) :
    (univ.filter (fun w : Fin v → ZMod p => w ≠ 0 ∧ Q w)).card =
      (univ.filter (fun ℓ : Line p v => Q ℓ.1)).card * (p - 1) := by
  rw [← card_ne_zero_zmod, ← card_product]
  symm
  refine Finset.card_nbij (fun q => q.2 • q.1.1) ?_ ?_ ?_
  · intro q hq
    simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_filter, Finset.mem_univ,
      true_and] at hq ⊢
    exact ⟨smul_ne_zero hq.2 (canonical_ne_zero q.1.2), (hQ _ _ hq.2).mpr hq.1⟩
  · intro q hq q' hq' h
    obtain ⟨ℓ, μ⟩ := q
    obtain ⟨ℓ', μ'⟩ := q'
    simp only [coe_product, Set.mem_prod, mem_coe, mem_filter, mem_univ, true_and] at hq hq' h
    have h1 : ℓ'.1 = (μ'⁻¹ * μ) • ℓ.1 := by
      rw [mul_smul, h, smul_smul, inv_mul_cancel₀ hq'.2, one_smul]
    have h2 := eq_of_canonical_smul ℓ.2 ℓ'.2 h1
    have h3 : ℓ' = ℓ := Subtype.ext h2
    have h4 := canonical_smul_eq_one ℓ.2 (h1 ▸ ℓ'.2)
    have hμ : μ = μ' := by
      have := congrArg (fun a => μ' * a) h4
      simp only [mul_one, ← mul_assoc, mul_inv_cancel₀ hq'.2, one_mul] at this
      exact this
    rw [h3, hμ]
  · intro w hw
    simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at hw
    obtain ⟨ℓ, hℓ, μ, hμ, rfl⟩ := exists_canonical hw.1
    refine ⟨(⟨ℓ, hℓ⟩, μ), ?_, rfl⟩
    simp only [coe_product, Set.mem_prod, mem_coe, mem_filter, mem_univ, true_and]
    exact ⟨(hQ _ _ hμ).mp hw.2, hμ⟩

lemma card_line_mul (v : ℕ) : Fintype.card (Line p v) * (p - 1) = p ^ v - 1 := by
  have h := card_nonzero_eq (v := v) (p := p) (fun _ => True) (fun _ _ _ => Iff.rfl)
  simp only [and_true] at h
  rw [Finset.filter_true_of_mem (fun _ _ => trivial)] at h
  rw [← card_univ, ← h, Finset.filter_ne' univ (0 : Fin v → ZMod p),
    card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin]

lemma dot_comm {v : ℕ} (l x : Fin v → ZMod p) : dot p v l x = dot p v x l := by
  simp [dot, mul_comm]

lemma dot_add_right {v : ℕ} (l x y : Fin v → ZMod p) : dot p v l (x + y) = dot p v l x + dot p v l y := by
  simp [dot, mul_add, Finset.sum_add_distrib]

lemma dot_smul_left {v : ℕ} (μ : ZMod p) (l x : Fin v → ZMod p) :
    dot p v (μ • l) x = μ * dot p v l x := by
  simp [dot, Finset.mul_sum, mul_assoc]

lemma dot_single {v : ℕ} (l : Fin v → ZMod p) (i : Fin v) (c : ZMod p) :
    dot p v l (Pi.single i c) = l i * c := by
  simp [dot, Pi.single_apply]

/-- equal fibres of an additive map translate into each other -/
lemma card_fiber_const {α β : Type*} [Fintype α] [DecidableEq β] [AddCommGroup α]
    (φ : α → β) (T : β → β → α) (hT : ∀ b b' a, φ a = b' → φ (a + T b b') = b)
    (hT' : ∀ b b' a, φ a = b → φ (a - T b b') = b') (b b' : β) :
    (univ.filter (fun a => φ a = b)).card = (univ.filter (fun a => φ a = b')).card := by
  refine Finset.card_nbij' (fun a => a - T b b') (fun a => a + T b b') ?_ ?_ ?_ ?_
  · intro a ha; simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at ha ⊢
    exact hT' b b' a ha
  · intro a ha; simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at ha ⊢
    exact hT b b' a ha
  · intro a _; simp
  · intro a _; simp

lemma canonical_first {v : ℕ} {ℓ : Fin v → ZMod p} (h : IsCanonical ℓ) : ∃ i, ℓ i = 1 :=
  let ⟨i, hi, _⟩ := h; ⟨i, hi⟩

lemma card_dot_fiber {v : ℕ} (ℓ : Line p v) (t : ZMod p) :
    (univ.filter (fun x : Fin v → ZMod p => dot p v ℓ.1 x = t)).card = p ^ (v - 1) := by
  obtain ⟨i, hi⟩ := canonical_first ℓ.2
  have hv : 1 ≤ v := by have := i.2; omega
  have heq : ∀ t', (univ.filter (fun x : Fin v → ZMod p => dot p v ℓ.1 x = t')).card =
      (univ.filter (fun x : Fin v → ZMod p => dot p v ℓ.1 x = t)).card := by
    intro t'
    refine card_fiber_const (fun x => dot p v ℓ.1 x) (fun b b' => Pi.single i (b - b')) ?_ ?_ t' t
    · intro b b' a ha; simp [dot_add_right, dot_single, hi, ha]
    · intro b b' a ha
      rw [sub_eq_add_neg, dot_add_right, ← Pi.single_neg, dot_single, hi, ha]; ring
  have hsum : ∑ t' : ZMod p, (univ.filter (fun x : Fin v → ZMod p => dot p v ℓ.1 x = t')).card =
      p ^ v := by
    rw [← Finset.card_eq_sum_card_fiberwise (fun x _ => mem_univ (dot p v ℓ.1 x))]
    simp [Fintype.card_fun]
  simp only [heq, sum_const, card_univ, ZMod.card, smul_eq_mul] at hsum
  have : p ^ v = p * p ^ (v - 1) := by rw [← pow_succ']; congr 1; omega
  rw [this] at hsum
  exact Nat.eq_of_mul_eq_mul_left hp.out.pos hsum

lemma sum_dot {v : ℕ} {R : Type*} [AddCommMonoid R] (ℓ : Line p v) (φ : ZMod p → R) :
    ∑ x : Fin v → ZMod p, φ (dot p v ℓ.1 x) = p ^ (v - 1) • ∑ t, φ t := by
  rw [← Finset.sum_fiberwise univ (fun x => dot p v ℓ.1 x)]
  rw [Finset.smul_sum]
  refine sum_congr rfl (fun t _ => ?_)
  rw [sum_congr rfl (fun x hx => by rw [(mem_filter.mp hx).2]), sum_const, card_dot_fiber]

/-- distinct canonical vectors have a nonzero `2 × 2` minor -/
lemma exists_minor {v : ℕ} {ℓ ℓ' : Line p v} (h : ℓ ≠ ℓ') :
    ∃ i j, ℓ.1 i * ℓ'.1 j - ℓ.1 j * ℓ'.1 i ≠ 0 := by
  by_contra hc
  push_neg at hc
  obtain ⟨i, hi⟩ := canonical_first ℓ.2
  have hprop : ℓ'.1 = ℓ'.1 i • ℓ.1 := by
    funext j
    have := hc i j
    rw [hi, one_mul, sub_eq_zero] at this
    simp [this, mul_comm]
  exact h (Subtype.ext (eq_of_canonical_smul ℓ.2 ℓ'.2 hprop).symm)

lemma card_dot2_fiber {v : ℕ} {ℓ ℓ' : Line p v} (h : ℓ ≠ ℓ') (s t : ZMod p) :
    (univ.filter (fun x : Fin v → ZMod p => (dot p v ℓ.1 x, dot p v ℓ'.1 x) = (s, t))).card =
      p ^ (v - 2) := by
  obtain ⟨i, j, hΔ⟩ := exists_minor h
  set Δ := ℓ.1 i * ℓ'.1 j - ℓ.1 j * ℓ'.1 i with hΔdef
  have hij : i ≠ j := by
    intro hij; subst hij; exact hΔ (by ring)
  have hv : 2 ≤ v := by
    have : (({i, j} : Finset (Fin v))).card ≤ Fintype.card (Fin v) := card_le_univ _
    rw [card_pair hij, Fintype.card_fin] at this; exact this
  -- solution vector for a target
  let sol : ZMod p × ZMod p → (Fin v → ZMod p) := fun q =>
    Pi.single i ((q.1 * ℓ'.1 j - q.2 * ℓ.1 j) / Δ) + Pi.single j ((q.2 * ℓ.1 i - q.1 * ℓ'.1 i) / Δ)
  have hsol : ∀ q, (dot p v ℓ.1 (sol q), dot p v ℓ'.1 (sol q)) = q := by
    rintro ⟨a, b⟩
    simp only [sol, dot_add_right, dot_single]
    ext
    · simp only; field_simp; ring
    · simp only; field_simp; ring
  let φ : (Fin v → ZMod p) → ZMod p × ZMod p := fun x => (dot p v ℓ.1 x, dot p v ℓ'.1 x)
  have hφadd : ∀ x y, φ (x + y) = φ x + φ y := fun x y =>
    Prod.ext (dot_add_right _ _ _) (dot_add_right _ _ _)
  have hφsub : ∀ x y, φ (x - y) = φ x - φ y := by
    intro x y
    have := hφadd (x - y) y
    rw [sub_add_cancel] at this
    rw [this]; abel
  have heq : ∀ q : ZMod p × ZMod p,
      (univ.filter (fun x : Fin v → ZMod p => φ x = q)).card =
      (univ.filter (fun x : Fin v → ZMod p => φ x = (s, t))).card := by
    intro q
    refine card_fiber_const φ (fun b b' => sol b - sol b') ?_ ?_ q (s, t)
    · intro b b' a ha
      rw [hφadd, hφsub, ha, show φ (sol b) = b from hsol b, show φ (sol b') = b' from hsol b']
      abel
    · intro b b' a ha
      rw [hφsub, hφsub, ha, show φ (sol b) = b from hsol b, show φ (sol b') = b' from hsol b']
      abel
  have hsum : ∑ q : ZMod p × ZMod p,
      (univ.filter (fun x : Fin v → ZMod p => φ x = q)).card = p ^ v := by
    rw [← Finset.card_eq_sum_card_fiberwise (fun x _ => mem_univ _)]
    simp [Fintype.card_fun]
  simp only [heq, sum_const, card_univ, Fintype.card_prod, ZMod.card, smul_eq_mul] at hsum
  have : p ^ v = (p * p) * p ^ (v - 2) := by
    rw [← pow_two, ← pow_add]; congr 1; omega
  rw [this] at hsum
  exact Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hp.out.pos hp.out.pos) hsum

lemma sum_dot2 {v : ℕ} {R : Type*} [AddCommMonoid R] {ℓ ℓ' : Line p v} (h : ℓ ≠ ℓ')
    (φ : ZMod p → ZMod p → R) :
    ∑ x : Fin v → ZMod p, φ (dot p v ℓ.1 x) (dot p v ℓ'.1 x) = p ^ (v - 2) • ∑ s, ∑ t, φ s t := by
  rw [← Finset.sum_fiberwise univ (fun x => (dot p v ℓ.1 x, dot p v ℓ'.1 x))]
  rw [Fintype.sum_prod_type, Finset.smul_sum]
  refine sum_congr rfl (fun s _ => ?_)
  rw [Finset.smul_sum]
  refine sum_congr rfl (fun t _ => ?_)
  rw [sum_congr rfl (fun x hx => by
    rw [show dot p v ℓ.1 x = s from (Prod.ext_iff.mp (mem_filter.mp hx).2).1,
      show dot p v ℓ'.1 x = t from (Prod.ext_iff.mp (mem_filter.mp hx).2).2]),
    sum_const, card_dot2_fiber h]

end SPAux
end SpherePack
