import SpherePack.SPXFAux18

/-!
# `H_fib = ∑_σ H_σ`
-/

open Finset Module Submodule Real
noncomputable section
namespace SpherePack
namespace SPXFAux

open SPAux

open SPReg

variable {p k l u nt s : ℕ} [hp : Fact p.Prime] [NeZero u] {η : ℝ}

lemma mem_of_map_subtype {W : Submodule ℝ (SPX.FibE p k u nt)} {S : Set W} {z : W}
    (hz : (z : SPX.FibE p k u nt) ∈ span ℝ (W.subtype '' S)) : z ∈ span ℝ S := by
  rw [← Submodule.map_span] at hz
  rw [← Submodule.comap_map_eq_of_injective (f := W.subtype) Subtype.val_injective (span ℝ S)]
  exact hz

lemma mem_of_map_subtypeZ {W : Submodule ℝ (SPX.FibE p k u nt)} {S : Set W} {z : W}
    (hz : (z : SPX.FibE p k u nt) ∈ span ℤ ((W.subtype.restrictScalars ℤ) '' S)) : z ∈ span ℤ S := by
  rw [← Submodule.map_span] at hz
  rw [← Submodule.comap_map_eq_of_injective (f := W.subtype.restrictScalars ℤ)
    Subtype.val_injective (span ℤ S)]
  exact hz

lemma two_mul_log (x : ℝ) : 2 * Real.log x = Real.log (x ^ 2) := by
  rw [Real.log_pow]; push_cast; ring

set_option maxHeartbeats 1000000 in
open Classical in
theorem Hfib_decomp (h : GoodL p k l u nt s) (𝓛 : Finset (Line p k)) (e : Bool) :
    HfibG p k u nt (fibLatQ' p k l u nt s) (fibScale' p k l u nt s η) 𝓛 e =
      ∑ σ ∈ Pcs p k l u nt s, Hp p k l u nt s η h.hsk 𝓛 e σ := by
  let β : (Σ σ : Pcs p k l u nt s, PIdx h 𝓛 e σ) → SPX.fibSec p k u nt 𝓛 e :=
    fun j => ⟨pVec (η := η) h 𝓛 e j, pVec_mem_sec h 𝓛 e j⟩
  have hβ : (SPX.fibSec p k u nt 𝓛 e).subtype ∘ β = pVec (η := η) h 𝓛 e := rfl
  have hblock : gram β = Matrix.blockDiagonal' (fun σ => gram (fun i => pVec (η := η) h 𝓛 e ⟨σ, i⟩)) := by
    ext ⟨σ, i⟩ ⟨σ', j⟩
    rw [Matrix.blockDiagonal'_apply']
    split_ifs with hσσ
    · subst hσσ
      simp [gram, β]
    · simp only [gram, Matrix.of_apply, β, Submodule.coe_inner]
      exact inner_PhiL_ne h (mem_Pcs.mp σ.2) (mem_Pcs.mp σ'.2) (fun h' => hσσ (Subtype.ext h')) _ _
  have hpos : ∀ σ : Pcs p k l u nt s, 0 < (gram (fun i => pVec (η := η) h 𝓛 e ⟨σ, i⟩)).det := fun σ =>
    piece_det_pos h 𝓛 e (mem_Pcs.mp σ.2) (pBasis h 𝓛 e σ)
  have hdet : (gram β).det = ∏ σ, (gram (fun i => pVec (η := η) h 𝓛 e ⟨σ, i⟩)).det := by
    rw [hblock, det_blockDiagonal'']
  have hdetpos : 0 < (gram β).det := by
    rw [hdet]; exact Finset.prod_pos (fun σ _ => hpos σ)
  have hli : LinearIndependent ℝ β :=
    Matrix.linearIndependent_of_det_gram_ne_zero (𝕜 := ℝ) (v := β) hdetpos.ne'
  have hspan : ⊤ ≤ span ℝ (Set.range β) := by
    rintro z -
    apply mem_of_map_subtype
    rw [← Set.range_comp, hβ]
    exact decomp_spanR h 𝓛 e z.2
  let B := Basis.mk hli hspan
  have hB : ∀ j, B j = β j := fun j => by simp [B]
  have hrB : Set.range B = Set.range β := by ext; simp [hB]
  have hΓ : (SPX.scaled p k u nt (fibLatQ' p k l u nt s) (fibScale' p k l u nt s η)).comap
      ((SPX.fibSec p k u nt 𝓛 e).subtype.restrictScalars ℤ) = span ℤ (Set.range B) := by
    rw [hrB]
    apply le_antisymm
    · intro z hz
      apply mem_of_map_subtypeZ
      rw [← Set.range_comp]
      exact decomp_spanZ h 𝓛 e z.2 hz
    · rw [span_le]
      rintro _ ⟨j, rfl⟩
      exact pVec_mem_lat h 𝓛 e j
  unfold HfibG
  rw [hΓ]
  have hcov := covol_span_sq B
  have hgB : gram B = gram β := by ext i j; simp [gram, hB]
  rw [hgB, hdet] at hcov
  rw [two_mul_log, hcov, Real.log_prod (fun σ _ => (hpos σ).ne'), ← Finset.sum_coe_sort (Pcs p k l u nt s)]
  refine Finset.sum_congr rfl (fun σ _ => ?_)
  exact piece_logdet h 𝓛 e (mem_Pcs.mp σ.2) (pBasis h 𝓛 e σ)

end SPXFAux
end SpherePack
