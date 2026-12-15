import SpherePack.SPAux26

/-!
# Proposition 5.3: the case `l ≥ 2` (summation)
-/

open Finset Module Submodule Real
noncomputable section
namespace SpherePack
namespace SPAux

open SPReg

variable {p k l u g s : ℕ} [hp : Fact p.Prime]

lemma log_card_line_le (k : ℕ) (hk : 1 ≤ k) :
    Real.log (Fintype.card (Line p k) : ℝ) ≤ k * Real.log p := by
  have h := card_line_real (p := p) k
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  have hN := card_line_pos (p := p) k hk
  rw [← Real.log_pow]
  apply Real.log_le_log hN
  have : (Fintype.card (Line p k) : ℝ) ≤ (Fintype.card (Line p k) : ℝ) * ((p : ℝ) - 1) := by
    have : (1 : ℝ) ≤ (p : ℝ) - 1 := by
      have : (2 : ℝ) ≤ p := by exact_mod_cast hp.out.two_le
      linarith
    nlinarith
  linarith

/-- the trivial-copy term of a graph piece -/
def phiG (p s : ℕ) (ee x : ℝ) : ℝ := Real.log p * ((2 * s - 1 / 4) * ee * (1 - x) + 1 / 4 * (1 - ee) * x)

lemma phiG_lip {s k : ℕ} (hs2 : 2 ≤ s) (h2s : 2 * s ≤ k) {ee : ℝ} (hee : ee = 0 ∨ ee = 1) (hlog : 0 ≤ Real.log p)
    (x t : ℝ) : phiG p s ee t - (k * Real.log p) * |x - t| ≤ phiG p s ee x := by
  have h2sk : (2 * s : ℝ) ≤ k := by exact_mod_cast h2s
  have habs := abs_nonneg (x - t)
  rcases hee with h0 | h0
  · subst h0
    have hxt : -(x - t) ≤ |x - t| := neg_le_abs _
    have e1 : Real.log p * (1 / 4) * (-(x - t)) ≤ Real.log p * (1 / 4) * |x - t| :=
      mul_le_mul_of_nonneg_left hxt (by positivity)
    have e2 : Real.log p * (1 / 4) * |x - t| ≤ (k * Real.log p) * |x - t| := by
      apply mul_le_mul_of_nonneg_right _ habs
      have : (1 : ℝ) / 4 ≤ k := by
        have : (4 : ℝ) ≤ k := by exact_mod_cast (show 4 ≤ k by omega)
        linarith
      nlinarith
    have e3 : phiG p s 0 x = phiG p s 0 t + Real.log p * (1 / 4) * (x - t) := by
      simp only [phiG]; ring
    linarith
  · subst h0
    have hxt : x - t ≤ |x - t| := le_abs_self _
    have hc0 : 0 ≤ 2 * (s : ℝ) - 1 / 4 := by
      have : (2 : ℝ) ≤ s := by exact_mod_cast hs2
      linarith
    have e1 : Real.log p * (2 * s - 1 / 4) * (x - t) ≤ Real.log p * (2 * s - 1 / 4) * |x - t| :=
      mul_le_mul_of_nonneg_left hxt (mul_nonneg hlog hc0)
    have e2 : Real.log p * (2 * s - 1 / 4) * |x - t| ≤ (k * Real.log p) * |x - t| := by
      apply mul_le_mul_of_nonneg_right _ habs
      nlinarith
    have e3 : phiG p s 1 x = phiG p s 1 t - Real.log p * (2 * s - 1 / 4) * (x - t) := by
      simp only [phiG]; ring
    linarith

set_option maxHeartbeats 1000000 in
open Classical in
theorem bound_lge2
    (h5 : ∀ w : ℕ, 2 ≤ w → w ≤ k → ∀ S : Finset (Ag p w), IsLineUnion p w S →
      let e : ℝ := if (0 : Ag p w) ∈ S then 1 else 0
      let t : ℝ := (S.card - e) / ((p : ℝ) ^ w - 1)
      Real.log p * ((2 * w - 1 / 4) * e * (1 - t) + 1 / 4 * (1 - e) * t) ≤ Hlam p w (w - 1 / 4) S)
    (hun : ∀ S : Finset (Ag p k), IsLineUnion p k S → (0 : Ag p k) ∉ S →
      let A : ℝ := (p : ℝ) ^ k - 1
      let t : ℝ := S.card / A
      A * (t * Real.log (1 / t)) ≤ HR p k S - k * Real.log p * t)
    (h : GoodL p k l u g s) (hl : l ≠ 1) (hkL : 1 ≤ (k : ℝ) * Real.log p)
    (𝓛 : Finset (Line p k)) (e : Bool) :
    rhs9A p k l u g s 4 𝓛 e ≤ HfibG p k u g (fibLatQ' p k l u g s) (fibScale' p k l u g s) 𝓛 e := by
  obtain ⟨hu, hk2, ⟨hl1, _⟩ | ⟨_, hs2, h2s, hg1, hcpu⟩⟩ := id h
  · exact absurd hl1 hl
  have hk1 : 1 ≤ k := by omega
  have hu0 : (u : ℝ) ≠ 0 := by exact_mod_cast (show u ≠ 0 by omega)
  have hrhs : rhs9A p k l u g s 4 𝓛 e =
      u * ((p : ℝ) ^ k - 1) * (((𝓛.card : ℝ) / (Fintype.card (Line p k) : ℝ)) *
        Real.log (1 / ((𝓛.card : ℝ) / (Fintype.card (Line p k) : ℝ)))) +
      ((u * g : ℕ) : ℝ) * phiG p s (if e = true then 1 else 0)
        ((𝓛.card : ℝ) / (Fintype.card (Line p k) : ℝ)) -
      4 * k * (hcp p k l u g s : ℝ) * ((p : ℝ) ^ k - 1) * Real.log p *
        min ((𝓛.card : ℝ) / (Fintype.card (Line p k) : ℝ))
          (1 - (𝓛.card : ℝ) / (Fintype.card (Line p k) : ℝ)) := by
    have hceil : (⌈(u * g : ℝ) / (p : ℝ) ^ (k - s)⌉₊ : ℝ) = hcp p k l u g s := by
      simp only [hcp, if_neg hl]
    simp only [rhs9A, if_neg hl, phiG, hceil]
    push_cast
    field_simp
    ring
  set N : ℝ := (Fintype.card (Line p k) : ℝ) with hN
  set t : ℝ := (𝓛.card : ℝ) / N with ht
  set X : ℝ := t * Real.log (1 / t) with hX
  set M : ℝ := min t (1 - t) with hM
  set A' : ℝ := (p : ℝ) ^ k - 1 with hA'
  set ee : ℝ := if e = true then 1 else 0 with hee
  set P : ℝ := (p : ℝ) ^ (k - s) with hP
  set hc : ℕ := hcp p k l u g s with hhc
  let φ : ℝ → ℝ := fun x => phiG p s ee x
  have hNpos : 0 < N := card_line_pos (p := p) k hk1
  have hmN : (𝓛.card : ℝ) ≤ N := by rw [hN]; exact_mod_cast card_le_univ 𝓛
  have ht0 : 0 ≤ t := div_nonneg (Nat.cast_nonneg _) hNpos.le
  have ht1 : t ≤ 1 := by rw [ht, div_le_one hNpos]; exact hmN
  have hM0 : 0 ≤ M := le_min ht0 (by linarith)
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  have hA'0 : 0 ≤ A' := by
    have : (1 : ℝ) ≤ (p : ℝ) ^ k := one_le_pow₀ hp1.le
    linarith
  have hPA : P ≤ A' := by
    have h1 : (p : ℝ) ^ (k - s) * p ≤ (p : ℝ) ^ k := by
      rw [← pow_succ]; exact pow_le_pow_right₀ hp1.le (by omega)
    have h2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.out.two_le
    have h3 : (1 : ℝ) ≤ (p : ℝ) ^ (k - s) := one_le_pow₀ hp1.le
    nlinarith
  have hXM : X ≤ (k * Real.log p) * M := by
    have := tlog_le 𝓛.card (Fintype.card (Line p k)) (card_le_univ 𝓛)
      (Nat.cast_pos.mp (card_line_pos (p := p) k hk1)) (k * Real.log p) hkL (log_card_line_le k hk1)
    simpa [hX, hM, ht, hN] using this
  have hlogp : 0 ≤ Real.log p := Real.log_nonneg hp1.le
  -- step 1: piece bounds
  let F : Fin u × PL p k s → ℝ := fun σ =>
    (if σ.2 = none then A' * X else 0) + (if isAtt p k l u g s σ.1 σ.2 then φ (tfr h 𝓛 σ) else 0)
  have hstep1 : ∑ σ ∈ Pcs p k l u g s, F σ ≤ ∑ σ ∈ Pcs p k l u g s, Hp p k l u g s h.hsk 𝓛 e σ := by
    refine Finset.sum_le_sum (fun σ hσ => ?_)
    obtain ⟨κ, pc⟩ := σ
    by_cases hpc : pc = none
    · subst hpc
      simp only [F, if_pos rfl, if_neg (not_isAtt_none hl κ), add_zero]
      exact Hp_unsplit_ge h hl hun 𝓛 e κ
    · simp only [F, if_neg hpc, zero_add]
      split_ifs with hA
      · obtain ⟨m, hm⟩ := hA
        have hform := attach_form (p := p) (k := k) (u := u) (g := g) (s := s) hl m
        rw [hm] at hform
        simp only [Prod.mk.injEq] at hform
        obtain ⟨-, rfl⟩ := hform
        exact Hp_graph_ge h hl h5 𝓛 e κ _ ⟨m, by rw [hm]⟩
      · exact Hp_natt_nonneg h5 h 𝓛 e hA (vdim_two h hl hpc)
  -- step 2: evaluate the sum of F
  have hcard_none : ((Pcs p k l u g s).filter (fun σ => σ.2 = none)).card = u - hc := by
    have : (Pcs p k l u g s).filter (fun σ => σ.2 = none) =
        (univ.filter (fun κ : Fin u => ¬ (κ : ℕ) < hc)).image (fun κ => (κ, (none : PL p k s))) := by
      ext ⟨κ, pc⟩
      simp only [mem_filter, mem_Pcs, valid, mem_image, mem_univ, true_and, Prod.mk.injEq, hhc]
      constructor
      · rintro ⟨hv, rfl⟩
        refine ⟨κ, ?_, rfl, rfl⟩
        intro hsp; rw [if_pos hsp] at hv; exact hv rfl
      · rintro ⟨κ', hκ', rfl, rfl⟩
        exact ⟨by rw [if_neg hκ'], rfl⟩
    rw [this, Finset.card_image_of_injective _ (fun a b hab => by simpa using hab)]
    have h1 := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin u)))
      (p := fun κ : Fin u => (κ : ℕ) < hc)
    rw [card_split hcpu, card_univ, Fintype.card_fin, ← hhc] at h1
    omega
  have hatt_img : (Pcs p k l u g s).filter (fun σ => isAtt p k l u g s σ.1 σ.2) =
      univ.image (attach p k l u g s) := by
    ext σ
    simp only [mem_filter, mem_Pcs, mem_image, mem_univ, true_and]
    constructor
    · rintro ⟨_, m, hm⟩; exact ⟨m, hm⟩
    · rintro ⟨m, rfl⟩; exact ⟨attach_valid h m, m, rfl⟩
  have hstep2 : ∑ σ ∈ Pcs p k l u g s, F σ =
      ((u - hc : ℕ) : ℝ) * (A' * X) + ∑ m : Fin (u * g), φ (tfr h 𝓛 (attach p k l u g s m)) := by
    simp only [F, Finset.sum_add_distrib]
    congr 1
    · rw [← Finset.sum_filter, Finset.sum_const, hcard_none, nsmul_eq_mul]
    · rw [← Finset.sum_filter, hatt_img, Finset.sum_image (fun a _ b _ hab => attach_injective h hab)]
  -- step 3: Lipschitz bound for φ
  have hφ : ∀ x, φ t - (k * Real.log p) * |x - t| ≤ φ x := by
    intro x
    have hee01 : ee = 0 ∨ ee = 1 := by rw [hee]; split_ifs <;> simp
    exact phiG_lip hs2 h2s hee01 hlogp x t
  -- step 4: deviation of the attached pieces
  let q : Fin (u * g) → Fin u × Fin (p ^ (k - s)) := fun m =>
    ((attach p k l u g s m).1, ⟨(m : ℕ) % p ^ (k - s), Nat.mod_lt _ (pow_pos hp.out.pos _)⟩)
  have hq_att : ∀ m, attach p k l u g s m = ((q m).1, some (some (q m).2)) := fun m => attach_form hl m
  have hq_inj : Function.Injective q := by
    intro m m' hmm
    apply attach_injective h
    rw [hq_att m, hq_att m', hmm]
  have hq_sub : univ.image q ⊆ (univ.filter (fun κ : Fin u => (κ : ℕ) < hc)) ×ˢ univ := by
    intro x hx
    obtain ⟨m, -, rfl⟩ := mem_image.mp hx
    have hv := attach_valid h m
    rw [hq_att m] at hv
    simp only [valid] at hv
    simp only [mem_product, mem_filter, mem_univ, true_and, and_true, hhc]
    by_contra hns
    rw [if_neg hns] at hv
    exact absurd hv (by simp)
  have hstep4 : ∑ m : Fin (u * g), |tfr h 𝓛 (attach p k l u g s m) - t| ≤ hc * (3 * P * M) := by
    calc ∑ m : Fin (u * g), |tfr h 𝓛 (attach p k l u g s m) - t|
        = ∑ m : Fin (u * g), |tfr h 𝓛 ((q m).1, some (some (q m).2)) - t| := by
          refine Finset.sum_congr rfl (fun m _ => ?_)
          rw [hq_att m]
      _ = ∑ x ∈ univ.image q, |tfr h 𝓛 (x.1, some (some x.2)) - t| :=
          (Finset.sum_image (f := fun x : Fin u × Fin (p ^ (k - s)) => |tfr h 𝓛 (x.1, some (some x.2)) - t|)
            (fun a _ b _ hab => hq_inj hab)).symm
      _ ≤ ∑ x ∈ (univ.filter (fun κ : Fin u => (κ : ℕ) < hc)) ×ˢ univ,
            |tfr h 𝓛 (x.1, some (some x.2)) - t| :=
          Finset.sum_le_sum_of_subset_of_nonneg hq_sub (fun _ _ _ => abs_nonneg _)
      _ = ∑ κ ∈ univ.filter (fun κ : Fin u => (κ : ℕ) < hc),
            ∑ c : Fin (p ^ (k - s)), |tfr h 𝓛 (κ, some (some c)) - t| := Finset.sum_product _ _ _
      _ ≤ ∑ κ ∈ univ.filter (fun κ : Fin u => (κ : ℕ) < hc), 3 * P * M :=
          Finset.sum_le_sum (fun κ hκ => graph_dev h hl (mem_filter.mp hκ).2 𝓛)
      _ = hc * (3 * P * M) := by rw [Finset.sum_const, card_split hcpu, nsmul_eq_mul]
  -- step 5: assemble
  rw [Hfib_decomp h]
  refine le_trans ?_ hstep1
  rw [hstep2, hrhs]
  have hsumφ : ∑ m : Fin (u * g), (φ t - (k * Real.log p) * |tfr h 𝓛 (attach p k l u g s m) - t|) ≤
      ∑ m : Fin (u * g), φ (tfr h 𝓛 (attach p k l u g s m)) := Finset.sum_le_sum (fun m _ => hφ _)
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul] at hsumφ
  have hhc0 : (0 : ℝ) ≤ hc := Nat.cast_nonneg _
  have hcast : ((u - hc : ℕ) : ℝ) = u - hc := Nat.cast_sub hcpu
  rw [hcast]
  have hkL0 : 0 ≤ (k : ℝ) * Real.log p := by linarith
  have e1 : (hc : ℝ) * (A' * X) ≤ hc * (A' * ((k * Real.log p) * M)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hXM hA'0) hhc0
  have e2 : (k * Real.log p) * (hc * (3 * P * M)) ≤ (k * Real.log p) * (hc * (3 * A' * M)) := by
    apply mul_le_mul_of_nonneg_left _ hkL0
    apply mul_le_mul_of_nonneg_left _ hhc0
    nlinarith
  have e3 : (k * Real.log p) * ∑ m : Fin (u * g), |tfr h 𝓛 (attach p k l u g s m) - t| ≤
      (k * Real.log p) * (hc * (3 * P * M)) := mul_le_mul_of_nonneg_left hstep4 hkL0
  have hφt : φ t = phiG p s ee t := rfl
  simp only [hφt] at hsumφ ⊢
  nlinarith

end SPAux
end SpherePack
