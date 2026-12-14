import SpherePack.SPXFAux14

/-!
# Inner products of the piece embeddings, and the decomposition of a section into pieces
-/

open Finset Module Submodule Real
noncomputable section
namespace SpherePack
namespace SPXFAux

open SPAux

open SPReg

variable {p k l u nt s : ℕ} [hp : Fact p.Prime] [NeZero u] {η : ℝ}

lemma inner_FibE (z z' : SPX.FibE p k u nt) : inner ℝ z z' = ∑ y, z y * z' y := by
  simp [PiLp.inner_apply, mul_comm]

lemma PhiL_ne_zero_inl (h : GoodL p k l u nt s) {σ : Fin u × PL p k s}
    (hσ : valid p k l u nt s σ.1 σ.2) (G : RE p (vdim p k s σ.2)) {ℓ : Line p k} {κ' : Fin u}
    {t : ZMod p} (hne : PhiL p k l u nt s η h.hsk σ G (Sum.inl (ℓ, κ', t)) ≠ 0) :
    κ' = σ.1 ∧ lab p k l u nt s κ' ℓ = σ.2 := by
  by_contra hc
  apply hne
  apply PhiL_inl_zero h hσ G _ t
  by_contra hc'
  push_neg at hc'
  exact hc ⟨hc'.1, hc'.2⟩

/-- sums over the line coordinates of a piece -/
lemma sum_piece (h : GoodL p k l u nt s) {σ : Fin u × PL p k s} (hσ : valid p k l u nt s σ.1 σ.2)
    (f : Line p k × Fin u × ZMod p → ℝ)
    (hf : ∀ ℓ κ' t, f (ℓ, κ', t) ≠ 0 → κ' = σ.1 ∧ lab p k l u nt s κ' ℓ = σ.2) :
    ∑ y, f y = ∑ ℓ' : Line p (vdim p k s σ.2), ∑ t, f (JL p k s h.hsk σ.2 ℓ', σ.1, t) := by
  classical
  let φ : Line p (vdim p k s σ.2) × ZMod p → Line p k × Fin u × ZMod p :=
    fun q => (JL p k s h.hsk σ.2 q.1, σ.1, q.2)
  have hφ : Function.Injective φ := by
    rintro ⟨a, t⟩ ⟨b, t'⟩ hab
    simp only [φ, Prod.mk.injEq] at hab
    exact Prod.ext (JL_injective h.hsk _ hab.1) hab.2.2
  rw [← Fintype.sum_prod_type', ← Finset.sum_image (fun a _ b _ hab => hφ hab)]
  symm
  refine Finset.sum_subset (subset_univ _) (fun y _ hy => ?_)
  by_contra hne
  obtain ⟨ℓ, κ', t⟩ := y
  obtain ⟨h1, h2⟩ := hf ℓ κ' t hne
  obtain ⟨pc, hpc, hvpc, ℓ', hℓ'⟩ := exists_JL h κ' ℓ
  apply hy
  rw [mem_image]
  refine ⟨(cast (by rw [← hpc, h2]) ℓ', t), mem_univ _, ?_⟩
  subst h1
  have : pc = σ.2 := hpc.symm.trans h2
  subst this
  simp [φ, hℓ']

open Classical in
/-- E3: inner product of two embedded vectors in the same piece -/
lemma inner_PhiL_same (h : GoodL p k l u nt s) {σ : Fin u × PL p k s}
    (hσ : valid p k l u nt s σ.1 σ.2) (G G' : RE p (vdim p k s σ.2)) :
    inner ℝ (PhiL p k l u nt s η h.hsk σ G) (PhiL p k l u nt s η h.hsk σ G') =
      (if isAtt p k l u nt s σ.1 σ.2 then sTriv p k l s η σ.2 ^ 2 else 0) *
          meanF (fun x => G x) * meanF (fun x => G' x) +
        sLine p k l u nt s η σ.1 σ.2 ^ 2 *
          ∑ ℓ', ∑ t, coefL ℓ' (fun x => G x) t * coefL ℓ' (fun x => G' x) t := by
  rw [inner_FibE, Fintype.sum_sum_type]
  rw [sum_piece h hσ (fun y => PhiL p k l u nt s η h.hsk σ G (Sum.inl y) *
      PhiL p k l u nt s η h.hsk σ G' (Sum.inl y)) (fun ℓ κ' t hne => by
        rcases mul_ne_zero_iff.mp hne with ⟨h1, _⟩
        exact PhiL_ne_zero_inl h hσ G h1)]
  simp only [PhiL_inl_JL h]
  have hr : ∑ m : Fin (nt), PhiL p k l u nt s η h.hsk σ G (Sum.inr m) *
      PhiL p k l u nt s η h.hsk σ G' (Sum.inr m) =
      (if isAtt p k l u nt s σ.1 σ.2 then sTriv p k l s η σ.2 ^ 2 else 0) *
          meanF (fun x => G x) * meanF (fun x => G' x) := by
    simp only [PhiL_inr]
    have : ∀ m : Fin (nt), (if attach p k l u nt s m = σ then sTriv p k l s η σ.2 * meanF (fun x => G x)
        else 0) * (if attach p k l u nt s m = σ then sTriv p k l s η σ.2 * meanF (fun x => G' x) else 0) =
        if attach p k l u nt s m = σ then sTriv p k l s η σ.2 ^ 2 * meanF (fun x => G x) *
          meanF (fun x => G' x) else 0 := by
      intro m; split_ifs <;> ring
    rw [Finset.sum_congr rfl (fun m _ => this m), ← Finset.sum_filter, sum_const, nsmul_eq_mul]
    have hc := card_attach_eq h σ.1 σ.2
    simp only [Prod.mk.eta] at hc
    rw [hc]
    split_ifs <;> ring
  rw [hr, Finset.mul_sum]
  simp only [Finset.mul_sum]
  ring_nf

/-- E3: embedded vectors of distinct pieces are orthogonal -/
lemma inner_PhiL_ne (h : GoodL p k l u nt s) {σ σ' : Fin u × PL p k s}
    (hσ : valid p k l u nt s σ.1 σ.2) (hσ' : valid p k l u nt s σ'.1 σ'.2) (hne : σ ≠ σ')
    (G : RE p (vdim p k s σ.2)) (G' : RE p (vdim p k s σ'.2)) :
    inner ℝ (PhiL p k l u nt s η h.hsk σ G) (PhiL p k l u nt s η h.hsk σ' G') = 0 := by
  rw [inner_FibE]
  refine Finset.sum_eq_zero (fun y _ => ?_)
  rcases y with ⟨ℓ, κ', t⟩ | m
  · by_contra hc
    rcases mul_ne_zero_iff.mp hc with ⟨h1, h2⟩
    obtain ⟨a1, a2⟩ := PhiL_ne_zero_inl h hσ G h1
    obtain ⟨b1, b2⟩ := PhiL_ne_zero_inl h hσ' G' h2
    exact hne (Prod.ext (a1.symm.trans b1) (a2.symm.trans b2))
  · simp only [PhiL_inr]
    split_ifs with h1 h2
    · exact absurd (h1.symm.trans h2) hne
    all_goals simp

end SPXFAux
end SpherePack
