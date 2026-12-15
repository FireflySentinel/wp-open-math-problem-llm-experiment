import SpherePack.SPXBAux11

/-!
# The section function of the scaled glued lattice (proof of Proposition 6.1)

With the scaling `μ` on the non-trivial coordinates and `p^{z/2}` on the trivial ones,
`Hsec(𝓛, e) = u |𝓛| (p - 1)(2ψ₀ + 2 log μ) + e v z log p + #Unt · r(𝓛) + hJ(e, 𝓛)`.
-/

open Module Real
noncomputable section
namespace SpherePack
namespace SPXBAux
open SPX LatGen Digit

variable {p k : ℕ} [Fact p.Prime]

/-- the Gram block of one line in Y-coordinates -/
def M0 (p : ℕ) [Fact p.Prime] : Matrix {t : ZMod p // t ≠ 0} {t : ZMod p // t ≠ 0} ℝ :=
  fun t t' => (if t = t' then 1 else 0) + 1

/-- the per-point share of the Gram determinant -/
def ψ0 (p : ℕ) [Fact p.Prime] : ℝ :=
  Real.log (M0 p).det / (2 * Fintype.card {t : ZMod p // t ≠ 0})

lemma card_ne0 : (Fintype.card {t : ZMod p // t ≠ 0} : ℝ) = (p : ℝ) - 1 := by
  rw [Fintype.card_subtype, SPAux.card_ne_zero_zmod]
  have : 1 ≤ p := (Fact.out : p.Prime).one_lt.le
  push_cast [Nat.cast_sub this]; ring

lemma card_Yc (𝓛 : Finset (Line p k)) : (Fintype.card (Yc p k 𝓛) : ℝ) = 𝓛.card * ((p : ℝ) - 1) := by
  have e : Yc p k 𝓛 ≃ (↥𝓛 × {t : ZMod p // t ≠ 0}) :=
    { toFun := fun q => (⟨q.1.1, q.2.1⟩, ⟨q.1.2, q.2.2⟩)
      invFun := fun x => ⟨(x.1.1, x.2.1), x.1.2, x.2.2⟩
      left_inv := fun q => rfl
      right_inv := fun x => rfl }
  rw [Fintype.card_congr e, Fintype.card_prod, Fintype.card_coe]
  push_cast
  rw [card_ne0]

lemma detLineF_eq {u v : ℕ} (ℓ : Line p k) (κ : Fin u) : detLineF p k u v ℓ κ = (M0 p).det := by
  unfold detLineF
  congr 1
  ext t t'
  simp only [Matrix.gram_apply, vF, inner_sub_left, inner_sub_right, EuclideanSpace.inner_single_left,
    EuclideanSpace.single_apply, M0]
  have h1 : (Sum.inl (ℓ, κ, t.1) : FibX p k u v) ≠ Sum.inl (ℓ, κ, 0) := by
    intro h; simp at h; exact t.2 h
  have h2 : (Sum.inl (ℓ, κ, t'.1) : FibX p k u v) ≠ Sum.inl (ℓ, κ, 0) := by
    intro h; simp at h; exact t'.2 h
  by_cases htt : t = t'
  · subst htt; simp [h1, Ne.symm t.2]
  · have h4 : t.1 ≠ t'.1 := fun h => htt (Subtype.ext h)
    simp [htt, h4, t.2, t'.2, Ne.symm t.2, Ne.symm t'.2]

lemma ψF_inl {u v : ℕ} (x : Line p k × Fin u × ZMod p) : ψF p k u v (Sum.inl x) = ψ0 p := by
  simp only [ψF, ψ0, detLineF_eq]

/-- the scaling -/
def sc (p k u v : ℕ) (μ z : ℝ) : FibX p k u v → ℝ
  | Sum.inl _ => μ
  | Sum.inr _ => (p : ℝ) ^ (z / 2)

/-- `r(𝓛) = 2 log covol(Rc 𝓛)` -/
def rr (𝓛 : Finset (Line p k)) : ℝ := 2 * Real.log (ZLattice.covolume (Rc (p := p) (k := k) 𝓛))

namespace BD
variable {u v s : ℕ} (B : BD p k u v s)

theorem Hsec_formula (μ z : ℝ) (hμ : 0 < μ) (𝓛 : Finset (Line p k)) (e : Bool) :
    Hsec p k u v (scaled p k u v B.Γ (sc p k u v μ z)) 𝓛 e =
      u * (𝓛.card * ((p : ℝ) - 1)) * (2 * ψ0 p + 2 * Real.log μ) +
        (if e then v * z * Real.log p else 0) + Fintype.card B.Unt * rr 𝓛 + B.hJ e 𝓛 := by
  have hpos : ∀ y, 0 < sc p k u v μ z y := by
    rintro (_ | _)
    · exact hμ
    · exact Real.rpow_pos_of_pos SPAux.p_pos' _
  rw [Hsec_decomp p k u v B.Γ _ B.sandw hpos (fun _ _ _ _ => rfl)]
  -- the covolume
  have hcov : Real.log (ZLattice.covolume (MF p k u v B.Γ 𝓛 e)) =
      Fintype.card B.Unt * Real.log (ZLattice.covolume (Rc (p := p) (k := k) 𝓛)) +
        Real.log (haveI := (B.Jw_lat e 𝓛).1; ZLattice.covolume (B.Jw e 𝓛)) := by
    haveI := (Rc_lat (p := p) (k := k) 𝓛).1; haveI := (Rc_lat (p := p) (k := k) 𝓛).2
    haveI := (B.Jw_lat e 𝓛).1; haveI := (B.Jw_lat e 𝓛).2
    have hR := ZLattice.covolume_pos (Rc (p := p) (k := k) 𝓛) MeasureTheory.volume
    have hJ := ZLattice.covolume_pos (B.Jw e 𝓛) MeasureTheory.volume
    haveI := (B.KJ_lat 𝓛).1; haveI := (B.KJ_lat 𝓛).2
    haveI := (B.PJ_lat 𝓛).1; haveI := (B.PJ_lat 𝓛).2
    cases e
    · have hJ' := ZLattice.covolume_pos (B.KJ 𝓛) MeasureTheory.volume
      show Real.log _ = _ + Real.log (ZLattice.covolume (B.KJ 𝓛) MeasureTheory.volume)
      rw [B.covol_MF_false, B.covol_NN 𝓛 (B.KJ 𝓛) (B.Jw_le false 𝓛) (B.Jw_pk false 𝓛),
        Real.log_mul (pow_pos hR _).ne' hJ'.ne', Real.log_pow]
    · have hJ' := ZLattice.covolume_pos (B.PJ 𝓛) MeasureTheory.volume
      show Real.log _ = _ + Real.log (ZLattice.covolume (B.PJ 𝓛) MeasureTheory.volume)
      rw [B.covol_MF_true, B.covol_NN 𝓛 (B.PJ 𝓛) (B.Jw_le true 𝓛) (B.Jw_pk true 𝓛),
        Real.log_mul (pow_pos hR _).ne' hJ'.ne', Real.log_pow]
  -- the sum over the Y-points
  have hsum : ∑ y : YF p k u v 𝓛 e, (ψF p k u v y.1 + Real.log (sc p k u v μ z y.1)) =
      u * (𝓛.card * ((p : ℝ) - 1)) * (ψ0 p + Real.log μ) +
        (if e then v * (z / 2 * Real.log p) else 0) := by
    have hlogp : Real.log ((p : ℝ) ^ (z / 2)) = z / 2 * Real.log p :=
      Real.log_rpow SPAux.p_pos' _
    have hcU : (Fintype.card (Fin u × Yc p k 𝓛) : ℝ) = u * (𝓛.card * ((p : ℝ) - 1)) := by
      rw [Fintype.card_prod, Fintype.card_fin]; push_cast; rw [card_Yc]
    cases e
    · have hF : ∀ x : Fin u × Yc p k 𝓛, ψF p k u v ((eFa u v 𝓛).symm x).1 +
          Real.log (sc p k u v μ z ((eFa u v 𝓛).symm x).1) = ψ0 p + Real.log μ := by
        intro x
        show ψF p k u v (Sum.inl _) + Real.log μ = _
        rw [ψF_inl]
      rw [← Fintype.sum_equiv (eFa u v 𝓛).symm _ _ (fun _ => rfl),
        Finset.sum_congr rfl (fun x _ => hF x), Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcU]
      simp
    · have hF1 : ∀ x : Fin u × Yc p k 𝓛, ψF p k u v ((eTr u v 𝓛).symm (Sum.inl x)).1 +
          Real.log (sc p k u v μ z ((eTr u v 𝓛).symm (Sum.inl x)).1) = ψ0 p + Real.log μ := by
        intro x
        show ψF p k u v (Sum.inl _) + Real.log μ = _
        rw [ψF_inl]
      have hF2 : ∀ m : Fin v, ψF p k u v ((eTr u v 𝓛).symm (Sum.inr m)).1 +
          Real.log (sc p k u v μ z ((eTr u v 𝓛).symm (Sum.inr m)).1) = z / 2 * Real.log p := by
        intro m
        show (0 : ℝ) + Real.log ((p : ℝ) ^ (z / 2)) = _
        rw [hlogp, zero_add]
      rw [← Fintype.sum_equiv (eTr u v 𝓛).symm _ _ (fun _ => rfl), Fintype.sum_sum_type,
        Finset.sum_congr rfl (fun x _ => hF1 x), Finset.sum_congr rfl (fun m _ => hF2 m),
        Finset.sum_const, Finset.sum_const, Finset.card_univ, Finset.card_univ, nsmul_eq_mul,
        nsmul_eq_mul, hcU, Fintype.card_fin]
      simp
  rw [hsum, hcov]
  unfold rr hJ
  cases e <;> simp <;> ring

end BD
end SPXBAux
end SpherePack
