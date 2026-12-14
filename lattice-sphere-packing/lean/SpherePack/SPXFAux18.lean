import SpherePack.SPXFAux17

/-!
# `H_fib` is the sum of the section quantities of the pieces
-/

open Finset Module Submodule Real
noncomputable section
namespace SpherePack
namespace SPXFAux

open SPAux

open SPReg

variable {p k l u nt s : ℕ} [hp : Fact p.Prime] [NeZero u] {η : ℝ}

open Classical in
/-- the valid pieces -/
def Pcs (p k l u nt s : ℕ) [Fact p.Prime] [NeZero u] : Finset (Fin u × PL p k s) :=
  univ.filter (fun σ => valid p k l u nt s σ.1 σ.2)

lemma mem_Pcs {σ : Fin u × PL p k s} : σ ∈ Pcs p k l u nt s ↔ valid p k l u nt s σ.1 σ.2 := by
  classical
  simp [Pcs]

/-- index set of the chosen basis of a model section -/
abbrev PIdx (h : GoodL p k l u nt s) (𝓛 : Finset (Line p k)) (e : Bool) (σ : Pcs p k l u nt s) :=
  Module.Free.ChooseBasisIndex ℤ (ML (p := p) (secS p k l u nt s h.hsk 𝓛 e σ.1))

/-- the chosen basis of a model section -/
def pBasis (h : GoodL p k l u nt s) (𝓛 : Finset (Line p k)) (e : Bool) (σ : Pcs p k l u nt s) :
    Basis (PIdx h 𝓛 e σ) ℤ (ML (p := p) (secS p k l u nt s h.hsk 𝓛 e σ.1)) :=
  Module.Free.chooseBasis ℤ _

/-- the model basis vector as a function -/
def pModel (h : GoodL p k l u nt s) (𝓛 : Finset (Line p k)) (e : Bool) (σ : Pcs p k l u nt s)
    (i : PIdx h 𝓛 e σ) : RE p (vdim p k s σ.1.2) :=
  ((pBasis h 𝓛 e σ i : VS p (vdim p k s σ.1.2) (secS p k l u nt s h.hsk 𝓛 e σ.1)) :
    RE p (vdim p k s σ.1.2))

/-- the embedded basis vectors -/
def pVec (h : GoodL p k l u nt s) (𝓛 : Finset (Line p k)) (e : Bool)
    (j : Σ σ : Pcs p k l u nt s, PIdx h 𝓛 e σ) : SPX.FibE p k u nt :=
  PhiL p k l u nt s η h.hsk j.1.1 (pModel h 𝓛 e j.1 j.2)

lemma pModel_mem (h : GoodL p k l u nt s) (𝓛 : Finset (Line p k)) (e : Bool) (σ : Pcs p k l u nt s)
    (i : PIdx h 𝓛 e σ) : pModel h 𝓛 e σ i ∈ VS p _ (secS p k l u nt s h.hsk 𝓛 e σ.1) :=
  (pBasis h 𝓛 e σ i : VS p (vdim p k s σ.1.2) (secS p k l u nt s h.hsk 𝓛 e σ.1)).2

lemma pVec_mem_sec (h : GoodL p k l u nt s) (𝓛 : Finset (Line p k)) (e : Bool)
    (j : Σ σ : Pcs p k l u nt s, PIdx h 𝓛 e σ) : pVec (η := η) h 𝓛 e j ∈ SPX.fibSec p k u nt 𝓛 e :=
  PhiL_mem_sec_secS h.hsk 𝓛 e j.1.1 _ (pModel_mem h 𝓛 e j.1 j.2)

lemma pVec_mem_lat (h : GoodL p k l u nt s) (𝓛 : Finset (Line p k)) (e : Bool)
    (j : Σ σ : Pcs p k l u nt s, PIdx h 𝓛 e σ) :
    pVec (η := η) h 𝓛 e j ∈ SPX.scaled p k u nt (fibLatQ' p k l u nt s) (fibScale' p k l u nt s η) :=
  PhiL_mem_lat_secS h 𝓛 e (mem_Pcs.mp j.1.2) _ (pModel_mem h 𝓛 e j.1 j.2)
    (fun y => (pBasis h 𝓛 e j.1 j.2).2 y)

lemma isZL_piece (h : GoodL p k l u nt s) (𝓛 : Finset (Line p k)) (e : Bool) (σ : Pcs p k l u nt s) :
    IsZLattice ℝ (ML (p := p) (secS p k l u nt s h.hsk 𝓛 e σ.1)) := by
  classical
  unfold secS; exact isZLattice_ML (p := p) (vdim_pos h (mem_Pcs.mp σ.2)) _ _

/-- model functions of a piece lie in the real span of the basis -/
lemma model_mem_spanR (h : GoodL p k l u nt s) (𝓛 : Finset (Line p k)) (e : Bool) (σ : Pcs p k l u nt s)
    {G : RE p (vdim p k s σ.1.2)} (hG : G ∈ VS p _ (secS p k l u nt s h.hsk 𝓛 e σ.1)) :
    G ∈ span ℝ (Set.range (pModel h 𝓛 e σ)) := by
  haveI := isZL_piece h 𝓛 e σ
  let bR := (pBasis h 𝓛 e σ).ofZLatticeBasis ℝ (ML (p := p) (secS p k l u nt s h.hsk 𝓛 e σ.1))
  have h1 := Submodule.mem_map_of_mem (f := (VS p _ (secS p k l u nt s h.hsk 𝓛 e σ.1)).subtype)
    (bR.mem_span ⟨G, hG⟩)
  rw [Submodule.map_span, ← Set.range_comp] at h1
  convert h1 using 3
  all_goals first | rfl | (ext i; simp [bR, pModel])

/-- integer model functions lie in the integer span of the basis -/
lemma model_mem_spanZ (h : GoodL p k l u nt s) (𝓛 : Finset (Line p k)) (e : Bool) (σ : Pcs p k l u nt s)
    {G : RE p (vdim p k s σ.1.2)} (hG : G ∈ VS p _ (secS p k l u nt s h.hsk 𝓛 e σ.1))
    (hint : ⟨G, hG⟩ ∈ ML (p := p) (secS p k l u nt s h.hsk 𝓛 e σ.1)) :
    G ∈ span ℤ (Set.range (pModel h 𝓛 e σ)) := by
  have h0 := (pBasis h 𝓛 e σ).mem_span ⟨⟨G, hG⟩, hint⟩
  have h1 := Submodule.mem_map_of_mem (f := ((VS p _ (secS p k l u nt s h.hsk 𝓛 e σ.1)).subtype.restrictScalars ℤ).comp
    (ML (p := p) (secS p k l u nt s h.hsk 𝓛 e σ.1)).subtype) h0
  rw [Submodule.map_span, ← Set.range_comp] at h1
  convert h1 using 3
  all_goals first | rfl | (funext i; rfl)

lemma decomp_spanR (h : GoodL p k l u nt s) (𝓛 : Finset (Line p k)) (e : Bool) {z : SPX.FibE p k u nt}
    (hz : z ∈ SPX.fibSec p k u nt 𝓛 e) : z ∈ span ℝ (Set.range (pVec (η := η) h 𝓛 e)) := by
  classical
  have hd := decomp (l := l) (η := η) h hz
  change z = ∑ σ ∈ Pcs p k l u nt s, _ at hd
  rw [hd, ← Finset.sum_coe_sort (Pcs p k l u nt s)]
  refine Submodule.sum_mem _ (fun σ _ => ?_)
  have h1 := Submodule.mem_map_of_mem (f := PhiL p k l u nt s η h.hsk σ.1)
    (model_mem_spanR h 𝓛 e σ (Gdec_mem_secS (η := η) h.hsk hz σ.1))
  rw [Submodule.map_span, ← Set.range_comp] at h1
  refine span_mono ?_ h1
  rintro _ ⟨i, rfl⟩
  exact ⟨⟨σ, i⟩, rfl⟩

lemma decomp_spanZ (h : GoodL p k l u nt s) (𝓛 : Finset (Line p k)) (e : Bool) {z : SPX.FibE p k u nt}
    (hz : z ∈ SPX.fibSec p k u nt 𝓛 e)
    (hzL : z ∈ SPX.scaled p k u nt (fibLatQ' p k l u nt s) (fibScale' p k l u nt s η)) :
    z ∈ span ℤ (Set.range (pVec (η := η) h 𝓛 e)) := by
  classical
  have hd := decomp (l := l) (η := η) h hz
  change z = ∑ σ ∈ Pcs p k l u nt s, _ at hd
  rw [hd, ← Finset.sum_coe_sort (Pcs p k l u nt s)]
  refine Submodule.sum_mem _ (fun σ _ => ?_)
  have h1 := Submodule.mem_map_of_mem (f := (PhiL p k l u nt s η h.hsk σ.1).restrictScalars ℤ)
    (model_mem_spanZ h 𝓛 e σ (Gdec_mem_secS (η := η) h.hsk hz σ.1) (Gdec_int (η := η) h hzL (mem_Pcs.mp σ.2)))
  rw [Submodule.map_span, ← Set.range_comp] at h1
  refine span_mono ?_ h1
  rintro _ ⟨i, rfl⟩
  exact ⟨⟨σ, i⟩, rfl⟩

end SPXFAux
end SpherePack
