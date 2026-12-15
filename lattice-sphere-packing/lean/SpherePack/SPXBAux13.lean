import SpherePack.SPXBAux12

/-!
# Values of the `J_*`-part section function (proof of Proposition 6.1)
-/

open Module Real
noncomputable section
namespace SpherePack
namespace SPXBAux
open SPX LatGen Digit

variable {p k : ℕ} [Fact p.Prime]

namespace BD
variable {u v s : ℕ} (B : BD p k u v s)

lemma hJ_ge (e : Bool) (𝓛 : Finset (Line p k)) : (B.nG * k : ℕ) * rr 𝓛 ≤ B.hJ e 𝓛 := by
  haveI := (B.Jw_lat e 𝓛).1; haveI := (B.Jw_lat e 𝓛).2
  haveI := (B.RJ_lat 𝓛).1; haveI := (B.RJ_lat 𝓛).2
  haveI := (Rc_lat (p := p) (k := k) 𝓛).1; haveI := (Rc_lat (p := p) (k := k) 𝓛).2
  have h1 := covol_le_of_le _ _ (B.Jw_le e 𝓛)
  rw [B.covol_RJ] at h1
  have hR := ZLattice.covolume_pos (Rc (p := p) (k := k) 𝓛) MeasureTheory.volume
  have h2 := Real.log_le_log (pow_pos hR _) h1
  rw [Real.log_pow] at h2
  unfold hJ rr
  push_cast at h2 ⊢
  nlinarith

lemma hJ_univ_true :
    B.hJ true Finset.univ = (B.nG * k : ℕ) * rr (Finset.univ : Finset (Line p k)) +
      2 * Real.log ((B.D.J.relIndex (Bk p k) : ℕ) ^ B.nG : ℕ) := by
  haveI := (B.PJ_lat Finset.univ).1; haveI := (B.PJ_lat Finset.univ).2
  haveI := (B.RJ_lat Finset.univ).1; haveI := (B.RJ_lat Finset.univ).2
  haveI := (Rc_lat (p := p) (k := k) (Finset.univ : Finset (Line p k))).1
  haveI := (Rc_lat (p := p) (k := k) (Finset.univ : Finset (Line p k))).2
  have h1 := covol_eq_mul_relIndex _ _ (B.PJ_le Finset.univ)
  rw [B.relIndex_PJ, B.covol_RJ] at h1
  have hpos := relIndex_pos _ _ (B.PJ_le Finset.univ)
  rw [B.relIndex_PJ] at hpos
  have hR := ZLattice.covolume_pos (Rc (p := p) (k := k) (Finset.univ : Finset (Line p k)))
    MeasureTheory.volume
  have hr : (0 : ℝ) < ((B.D.J.relIndex (Bk p k)) ^ B.nG : ℕ) := by exact_mod_cast hpos
  show 2 * Real.log (ZLattice.covolume (B.PJ Finset.univ)) = _
  rw [h1, Real.log_mul (pow_pos hR _).ne' hr.ne', Real.log_pow]
  unfold rr
  push_cast
  ring

lemma hJ_univ_false :
    B.hJ false Finset.univ = B.hJ true Finset.univ + 2 * (s * v) * Real.log p := by
  haveI := (B.PJ_lat Finset.univ).1; haveI := (B.PJ_lat Finset.univ).2
  haveI := (B.KJ_lat Finset.univ).1; haveI := (B.KJ_lat Finset.univ).2
  have h1 := covol_eq_mul_relIndex _ _ (B.KJ_le Finset.univ)
  rw [B.relIndex_KJ] at h1
  have hP := ZLattice.covolume_pos (B.PJ Finset.univ) MeasureTheory.volume
  have hps : (0 : ℝ) < (((p ^ s) ^ v : ℕ) : ℝ) := by
    have : 0 < (p ^ s) ^ v := pow_pos (pow_pos (Fact.out : p.Prime).pos s) v
    exact_mod_cast this
  show 2 * Real.log (ZLattice.covolume (B.KJ Finset.univ)) =
    2 * Real.log (ZLattice.covolume (B.PJ Finset.univ)) + _
  rw [h1, Real.log_mul hP.ne' hps.ne']
  push_cast
  rw [Real.log_pow, Real.log_pow]
  ring

end BD

lemma rr_eq (hk : 1 ≤ k) (𝓛 : Finset (Line p k)) :
    rr 𝓛 = SPReg.HR p k (SPAux.lineSet 𝓛 false) - 𝓛.card * Real.log (d1 p k) := by
  unfold rr
  exact logcov_Rc hk 𝓛

end SPXBAux
end SpherePack
