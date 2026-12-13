module

public import Mathlib
public import Scholz.S5_8.Vec18
public import Scholz.S9_12.GraphRank

@[expose] public section

/-!
# §6: the rank of {c̄ − ᾱ_a − β̄_b}, (22)

"将各漏掉标记的示性量乘相应 L_j 再相加，在 5.2 的第二份空间中把 L_j 理解为 ū_j − ū_{j−1}，由 (21) 和 (18)
得到所有 c̄ − ᾱ_a − β̄_b（a ∼ b）。它们的秩为 2m − 1。确实，关联二部图连通，……因此 |𝒫| ≥ 2m − 1."  (22)
-/

open Finset

namespace Scholz.S58

open Scholz.S9_12

/-- A fixed index in Fin (q²). -/
def t0q : Fin (q ^ 2) := ⟨0, by have := four_le_q; positivity⟩

theorem mem_IncPairs {a : PLab} {b : LLab} : (a, b) ∈ IncPairs ↔ Inc a.1 b.1 := by
  simp [IncPairs]

theorem incAdj {a : PLab} {b : LLab} (h : Inc a.1 b.1) :
    (bipGraph IncPairs).Adj (Sum.inl a) (Sum.inr b) := by
  refine ⟨Sum.inl_ne_inr, Or.inl ⟨a, b, rfl, rfl, mem_IncPairs.mpr h⟩⟩

theorem reach_ll (a a' : PLab) : (bipGraph IncPairs).Reachable (Sum.inl a) (Sum.inl a') := by
  obtain ⟨L, h1, h2⟩ := exists_line a.1 a'.1
  exact (incAdj (b := (L, t0q)) h1).reachable.trans (incAdj (b := (L, t0q)) h2).reachable.symm

theorem reach_lr (a : PLab) (b : LLab) : (bipGraph IncPairs).Reachable (Sum.inl a) (Sum.inr b) := by
  obtain ⟨P, h1, _⟩ := exists_point b.1 b.1
  exact (reach_ll a (P, t0q)).trans (incAdj (a := (P, t0q)) h1).reachable

theorem incGraph_reach (u v : PLab ⊕ LLab) : (bipGraph IncPairs).Reachable u v := by
  rcases u with a | b <;> rcases v with a' | b'
  · exact reach_ll a a'
  · exact reach_lr a b'
  · exact (reach_lr a' b).symm
  · obtain ⟨P, h1, _⟩ := exists_point b.1 b.1
    exact (reach_lr (P, t0q) b).symm.trans (reach_lr (P, t0q) b')

theorem card_incCC : Fintype.card (bipGraph IncPairs).ConnectedComponent ≤ 1 := by
  apply Fintype.card_le_one_iff.mpr
  intro C C'
  induction C using SimpleGraph.ConnectedComponent.ind with
  | h u =>
    induction C' using SimpleGraph.ConnectedComponent.ind with
    | h v => exact SimpleGraph.ConnectedComponent.sound (incGraph_reach u v)

theorem card_LLab : Fintype.card LLab = m := by
  simp [LLab, card_Ln, m]

/-- The edge vectors e_a + e_b of the incidence graph span a space of dimension ≥ 2m − 1. -/
theorem finrank_inc_edge : 2 * m - 1 ≤
    Module.finrank ℚ (Submodule.span ℚ (edgeVec '' (IncPairs : Set (PLab × LLab)))) := by
  have h := finrank_edgeVec_ge (A := PLab) (B := LLab) IncPairs
  have hc := card_incCC
  rw [Fintype.card_sum, card_PLab, card_LLab] at h
  omega

/-- The vectors c̄ − ᾱ_a − β̄_b. -/
def wInc (r : ℕ) (x : PLab × LLab) : Option (Sym2 r) → ℚ :=
  Pi.single (symC r) 1 - Pi.single (symA r x.1) 1 - Pi.single (symB r x.2) 1

/-- The map sending c̄ − ᾱ_a − β̄_b to e_a + e_b. -/
def psiInc (r : ℕ) : (Option (Sym2 r) → ℚ) →ₗ[ℚ] ((PLab ⊕ LLab) → ℚ) where
  toFun v := fun s => Sum.elim (fun a => -v (symA r a)) (fun b => -v (symB r b)) s
  map_add' v w := by funext s; rcases s with a | b <;> simp <;> ring
  map_smul' c v := by funext s; rcases s with a | b <;> simp

theorem psiInc_wInc (r : ℕ) (x : PLab × LLab) : psiInc r (wInc r x) = edgeVec x := by
  funext s
  rcases s with a | b
  · simp only [psiInc, LinearMap.coe_mk, AddHom.coe_mk, Sum.elim_inl, wInc, edgeVec, Pi.sub_apply,
      Pi.add_apply]
    rw [Pi.single_apply, Pi.single_apply, Pi.single_apply, Pi.single_apply, Pi.single_apply]
    have h1 : symA r a ≠ symC r := symA_ne_symC r a
    have h2 : symA r a ≠ symB r x.2 := symA_ne_symB r a x.2
    have h3 : (Sum.inl a : PLab ⊕ LLab) ≠ Sum.inr x.2 := Sum.inl_ne_inr
    rw [if_neg h1, if_neg h2, if_neg h3]
    by_cases ha : a = x.1
    · subst ha; simp
    · rw [if_neg (fun h => ha ((symA_injective r) h)), if_neg (fun h => ha (Sum.inl_injective h))]
      simp
  · simp only [psiInc, LinearMap.coe_mk, AddHom.coe_mk, Sum.elim_inr, wInc, edgeVec, Pi.sub_apply,
      Pi.add_apply]
    rw [Pi.single_apply, Pi.single_apply, Pi.single_apply, Pi.single_apply, Pi.single_apply]
    have h1 : symB r b ≠ symC r := symB_ne_symC r b
    have h2 : symB r b ≠ symA r x.1 := fun h => symA_ne_symB r x.1 b h.symm
    have h3 : (Sum.inr b : PLab ⊕ LLab) ≠ Sum.inl x.1 := Sum.inr_ne_inl
    rw [if_neg h1, if_neg h2, if_neg h3]
    by_cases hb : b = x.2
    · subst hb; simp
    · rw [if_neg (fun h => hb ((symB_injective r) h)), if_neg (fun h => hb (Sum.inr_injective h))]
      simp

/-- The vectors c̄ − ᾱ_a − β̄_b (a ∼ b) span a space of dimension ≥ 2m − 1. -/
theorem finrank_wInc (r : ℕ) : 2 * m - 1 ≤
    Module.finrank ℚ (Submodule.span ℚ (wInc r '' (IncPairs : Set (PLab × LLab)))) := by
  have h1 := finrank_inc_edge
  have hmap : Submodule.span ℚ (edgeVec '' (IncPairs : Set (PLab × LLab))) =
      (Submodule.span ℚ (wInc r '' (IncPairs : Set (PLab × LLab)))).map (psiInc r) := by
    rw [Submodule.map_span, ← Set.image_comp]
    congr 1
    apply Set.image_congr
    intro x _
    exact (psiInc_wInc r x).symm
  rw [hmap] at h1
  exact h1.trans (Submodule.finrank_map_le _ _)

/-- If every c̄ − ᾱ_a − β̄_b lies in the range of a linear map from ℚ^ι, then |ι| ≥ 2m − 1. -/
theorem card_ge_of_cover (r : ℕ) {ι : Type*} [Fintype ι]
    (Λ : (ι → ℚ) →ₗ[ℚ] (Option (Sym2 r) → ℚ))
    (hcov : ∀ x ∈ IncPairs, wInc r x ∈ LinearMap.range Λ) :
    2 * m - 1 ≤ Fintype.card ι := by
  have h1 := finrank_wInc r
  have hle : Submodule.span ℚ (wInc r '' (IncPairs : Set (PLab × LLab))) ≤ LinearMap.range Λ := by
    rw [Submodule.span_le]
    rintro _ ⟨x, hx, rfl⟩
    exact hcov x (Finset.mem_coe.mp hx)
  have h2 := Submodule.finrank_mono hle
  have h3 := LinearMap.finrank_range_le Λ
  rw [Module.finrank_fintype_fun_eq_card] at h3
  omega

end Scholz.S58
