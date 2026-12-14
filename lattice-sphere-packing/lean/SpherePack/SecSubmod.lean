import Mathlib
import SpherePack.SecSubmodAux
import SpherePack.SecSubmodAux2

/-!
# Submodularity of section covolumes and its symmetric consequence
(used in the back segment of Lemma 3, §2.4 of the proof with explicit constants)

`h(S) = 2 log covol(Λ ∩ V_S)` for an orthogonal decomposition `E = ⊕_i V_i` and a lattice `Λ` all of whose sections
are full rank is submodular: `h(S) + h(S') ≥ h(S ∪ S') + h(S ∩ S')` (extend a basis of the intersection section to bases
of the two sections; together they span a full-rank sublattice of the union section; project to the orthogonal
complement of the intersection). A submodular `h` with `h(∅) = 0` invariant under a transitive group action satisfies
`h(S) ≥ (|S|/|ι|) h(univ)` (increments along an ordering, averaged over the group).
-/

open Module Real
noncomputable section
namespace SpherePack
namespace SecSubmod

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- `V_S = ⨆_{i ∈ S} V_i` -/
def VSec {ι : Type*} (V : ι → Submodule ℝ E) (S : Finset ι) : Submodule ℝ E := ⨆ i ∈ S, V i

instance {ι : Type*} (V : ι → Submodule ℝ E) (S : Finset ι) : MeasureTheory.MeasureSpace (VSec V S) :=
  measureSpaceOfInnerProductSpace

/-- `h(S) = 2 log covol(Λ ∩ V_S)` -/
def hsec {ι : Type*} (Λ : Submodule ℤ E) (V : ι → Submodule ℝ E) (S : Finset ι) : ℝ :=
  2 * Real.log (ZLattice.covolume (E := ↥(VSec V S))
    (Λ.comap ((VSec V S).subtype.restrictScalars ℤ)) MeasureTheory.volume)

theorem hsec_submodular {ι : Type*} [DecidableEq ι] (Λ : Submodule ℤ E) [DiscreteTopology Λ]
    [IsZLattice ℝ Λ] (V : ι → Submodule ℝ E) (horth : Pairwise (fun i j => V i ⟂ V j))
    (hfull : ∀ S : Finset ι, Submodule.span ℝ ((Λ.comap ((VSec V S).subtype.restrictScalars ℤ) :
      Set (VSec V S))) = ⊤)
    (S S' : Finset ι) :
    hsec Λ V (S ∪ S') + hsec Λ V (S ∩ S') ≤ hsec Λ V S + hsec Λ V S' := by
  classical
  -- the three pieces
  set A := S ∩ S' with hA
  set B := S \ S' with hB
  set C := S' \ S with hC
  have hunion : ∀ X Y : Finset ι, VSec V (X ∪ Y) = VSec V X ⊔ VSec V Y := fun X Y => by
    unfold VSec; exact Finset.iSup_union
  have hmono : ∀ X Y : Finset ι, X ⊆ Y → VSec V X ≤ VSec V Y := fun X Y h => by
    unfold VSec; exact biSup_mono fun i hi => h hi
  have hortho : ∀ X Y : Finset ι, Disjoint X Y → VSec V X ⟂ VSec V Y := by
    intro X Y hXY
    unfold VSec
    rw [Submodule.isOrtho_iSup_left]; intro i
    rw [Submodule.isOrtho_iSup_left]; intro hi
    rw [Submodule.isOrtho_iSup_right]; intro j
    rw [Submodule.isOrtho_iSup_right]; intro hj
    exact horth (fun hij => Finset.disjoint_left.1 hXY hi (hij ▸ hj))
  have hSAB : S = A ∪ B := by ext x; simp [hA, hB]; tauto
  have hS'AC : S' = A ∪ C := by ext x; simp [hA, hC]; tauto
  have hUABC : S ∪ S' = A ∪ (B ∪ C) := by ext x; simp [hA, hB, hC]; tauto
  have hdAB : Disjoint A B := by
    rw [Finset.disjoint_left]; intro x; simp [hA, hB]; tauto
  have hdAC : Disjoint A C := by
    rw [Finset.disjoint_left]; intro x; simp [hA, hC]; tauto
  have hdBC : Disjoint B C := by
    rw [Finset.disjoint_left]; intro x; simp [hB, hC]; tauto
  have hAB := hortho A B hdAB
  have hAC := hortho A C hdAC
  have hBC := hortho B C hdBC
  have hVS : VSec V S = VSec V A ⊔ VSec V B := by rw [← hunion, ← hSAB]
  have hVS' : VSec V S' = VSec V A ⊔ VSec V C := by rw [← hunion, ← hS'AC]
  have hVU : VSec V (S ∪ S') = VSec V A ⊔ (VSec V B ⊔ VSec V C) := by
    rw [← hunion, ← hunion, ← hUABC]
  -- bases of the three section lattices
  obtain ⟨κA, _, _, bA, hbAW, hbAΛ, hbAli, hbAsp, hbAZ⟩ :=
    SecSubmodAux.family_of_lattice (VSec V A) Λ (hfull A)
  obtain ⟨κB, _, _, bB, hbBW, hbBΛ, hbBli, hbBsp, hbBZ⟩ :=
    SecSubmodAux.family_of_lattice (VSec V B) Λ (hfull B)
  obtain ⟨κC, _, _, bC, hbCW, hbCΛ, hbCli, hbCsp, hbCZ⟩ :=
    SecSubmodAux.family_of_lattice (VSec V C) Λ (hfull C)
  set gA := (Matrix.gram ℝ bA).det with hgA
  set gB := (Matrix.gram ℝ bB).det with hgB
  set gC := (Matrix.gram ℝ bC).det with hgC
  have gpos : ∀ {κ : Type u_1} [Fintype κ] [DecidableEq κ] (b : κ → E), LinearIndependent ℝ b →
      0 < (Matrix.gram ℝ b).det := fun b hb =>
    lt_of_le_of_ne (Matrix.posSemidef_gram ℝ b).det_nonneg
      (Matrix.det_gram_ne_zero_iff_linearIndependent.2 hb).symm
  have hgA0 : 0 < gA := gpos bA hbAli
  have hgB0 : 0 < gB := gpos bB hbBli
  have hgC0 : 0 < gC := gpos bC hbCli
  -- orthogonality of the families
  have oAB : ∀ i j, inner ℝ (bA i) (bB j) = 0 := fun i j => hAB.inner_eq (hbAW i) (hbBW j)
  have oAC : ∀ i j, inner ℝ (bA i) (bC j) = 0 := fun i j => hAC.inner_eq (hbAW i) (hbCW j)
  have oBC : ∀ i j, inner ℝ (bB i) (bC j) = 0 := fun i j => hBC.inner_eq (hbBW i) (hbCW j)
  have oA_BC : ∀ i j, inner ℝ (bA i) (Sum.elim bB bC j) = 0 := by
    intro i j; cases j with
    | inl j => exact oAB i j
    | inr j => exact oAC i j
  -- covolumes of the pieces
  have hcovX : ∀ (X : Finset ι) {κ : Type u_1} [Fintype κ] [DecidableEq κ] (b : κ → E),
      (∀ i, b i ∈ VSec V X) → (∀ i, b i ∈ Λ) → LinearIndependent ℝ b →
      VSec V X ≤ Submodule.span ℝ (Set.range b) →
      Submodule.span ℤ (Set.range b) = Λ ⊓ (VSec V X).restrictScalars ℤ →
      (ZLattice.covolume (Λ.comap ((VSec V X).subtype.restrictScalars ℤ)) MeasureTheory.volume) ^ 2 =
        (Matrix.gram ℝ b).det := by
    intro X κ _ _ b hbW hbΛ hbli hbsp hbZ
    have := SecSubmodAux.idx_lemma (VSec V X) Λ (hfull X) b hbW hbΛ hbli hbsp
    rwa [hbZ, AddSubgroup.relIndex_self, Nat.cast_one, mul_one] at this
  set cA := ZLattice.covolume (Λ.comap ((VSec V A).subtype.restrictScalars ℤ)) MeasureTheory.volume
    with hcA
  have hcA2 : cA ^ 2 = gA := hcovX A bA hbAW hbAΛ hbAli hbAsp hbAZ
  -- the three concatenated families
  set u₁ := Sum.elim bA bB with hu₁
  set u₂ := Sum.elim bA bC with hu₂
  set u := Sum.elim bA (Sum.elim bB bC) with hu
  have hg₁ : (Matrix.gram ℝ u₁).det = gA * gB := SecSubmodAux.det_gram_sum_elim bA bB oAB
  have hg₂ : (Matrix.gram ℝ u₂).det = gA * gC := SecSubmodAux.det_gram_sum_elim bA bC oAC
  have hg : (Matrix.gram ℝ u).det = gA * (gB * gC) := by
    rw [hu, SecSubmodAux.det_gram_sum_elim bA _ oA_BC, SecSubmodAux.det_gram_sum_elim bB bC oBC]
  have hli : ∀ {κ : Type u_1} [Fintype κ] [DecidableEq κ] (b : κ → E),
      0 < (Matrix.gram ℝ b).det → LinearIndependent ℝ b := fun b hb =>
    Matrix.det_gram_ne_zero_iff_linearIndependent.1 hb.ne'
  have hspZ₁ : Submodule.span ℤ (Set.range u₁) =
      (Λ ⊓ (VSec V A).restrictScalars ℤ) ⊔ (Λ ⊓ (VSec V B).restrictScalars ℤ) := by
    rw [hu₁, SecSubmodAux.span_sum_elim, hbAZ, hbBZ]
  have hspZ₂ : Submodule.span ℤ (Set.range u₂) =
      (Λ ⊓ (VSec V A).restrictScalars ℤ) ⊔ (Λ ⊓ (VSec V C).restrictScalars ℤ) := by
    rw [hu₂, SecSubmodAux.span_sum_elim, hbAZ, hbCZ]
  have hspZ : Submodule.span ℤ (Set.range u) =
      (Λ ⊓ (VSec V A).restrictScalars ℤ) ⊔
        ((Λ ⊓ (VSec V B).restrictScalars ℤ) ⊔ (Λ ⊓ (VSec V C).restrictScalars ℤ)) := by
    rw [hu, SecSubmodAux.span_sum_elim, SecSubmodAux.span_sum_elim, hbAZ, hbBZ, hbCZ]
  have hrange : ∀ {κ₁ κ₂ : Type u_1} (f : κ₁ → E) (g : κ₂ → E),
      Set.range f ⊆ Set.range (Sum.elim f g) ∧ Set.range g ⊆ Set.range (Sum.elim f g) := by
    intro κ₁ κ₂ f g
    rw [Set.Sum.elim_range]
    exact ⟨Set.subset_union_left, Set.subset_union_right⟩
  -- index identities
  have h1 := SecSubmodAux.idx_lemma (VSec V S) Λ (hfull S) u₁
    (by
      intro i; rw [hVS]; cases i with
      | inl i => exact Submodule.mem_sup_left (hbAW i)
      | inr i => exact Submodule.mem_sup_right (hbBW i))
    (by
      intro i; cases i with
      | inl i => exact hbAΛ i
      | inr i => exact hbBΛ i)
    (hli u₁ (by rw [hg₁]; positivity))
    (by
      rw [hVS]
      exact sup_le (hbAsp.trans (Submodule.span_mono (hrange bA bB).1))
        (hbBsp.trans (Submodule.span_mono (hrange bA bB).2)))
  have h2 := SecSubmodAux.idx_lemma (VSec V S') Λ (hfull S') u₂
    (by
      intro i; rw [hVS']; cases i with
      | inl i => exact Submodule.mem_sup_left (hbAW i)
      | inr i => exact Submodule.mem_sup_right (hbCW i))
    (by
      intro i; cases i with
      | inl i => exact hbAΛ i
      | inr i => exact hbCΛ i)
    (hli u₂ (by rw [hg₂]; positivity))
    (by
      rw [hVS']
      exact sup_le (hbAsp.trans (Submodule.span_mono (hrange bA bC).1))
        (hbCsp.trans (Submodule.span_mono (hrange bA bC).2)))
  have h3 := SecSubmodAux.idx_lemma (VSec V (S ∪ S')) Λ (hfull (S ∪ S')) u
    (by
      intro i; rw [hVU]; rcases i with i | i | i
      · exact Submodule.mem_sup_left (hbAW i)
      · exact Submodule.mem_sup_right (Submodule.mem_sup_left (hbBW i))
      · exact Submodule.mem_sup_right (Submodule.mem_sup_right (hbCW i)))
    (by
      intro i; rcases i with i | i | i
      · exact hbAΛ i
      · exact hbBΛ i
      · exact hbCΛ i)
    (hli u (by rw [hg]; positivity))
    (by
      rw [hVU]
      have hBC' : Set.range (Sum.elim bB bC) ⊆ Set.range u := (hrange bA (Sum.elim bB bC)).2
      exact sup_le (hbAsp.trans (Submodule.span_mono (hrange bA _).1))
        (sup_le (hbBsp.trans (Submodule.span_mono ((hrange bB bC).1.trans hBC')))
          (hbCsp.trans (Submodule.span_mono ((hrange bB bC).2.trans hBC')))))
  rw [hg₁] at h1
  rw [hg₂] at h2
  rw [hg] at h3
  set cS := ZLattice.covolume (Λ.comap ((VSec V S).subtype.restrictScalars ℤ)) MeasureTheory.volume
    with hcS
  set cS' := ZLattice.covolume (Λ.comap ((VSec V S').subtype.restrictScalars ℤ))
    MeasureTheory.volume with hcS'
  set cU := ZLattice.covolume (Λ.comap ((VSec V (S ∪ S')).subtype.restrictScalars ℤ))
    MeasureTheory.volume with hcU
  set i₁ := (Submodule.span ℤ (Set.range u₁)).toAddSubgroup.relIndex
    (Λ ⊓ (VSec V S).restrictScalars ℤ).toAddSubgroup with hi₁
  set i₂ := (Submodule.span ℤ (Set.range u₂)).toAddSubgroup.relIndex
    (Λ ⊓ (VSec V S').restrictScalars ℤ).toAddSubgroup with hi₂
  set i₃ := (Submodule.span ℤ (Set.range u)).toAddSubgroup.relIndex
    (Λ ⊓ (VSec V (S ∪ S')).restrictScalars ℤ).toAddSubgroup with hi₃
  -- the index inequality
  have hi₃0 : i₃ ≠ 0 := by
    intro h0
    rw [h0, Nat.cast_zero, mul_zero, zero_pow two_ne_zero] at h3
    have : 0 < gA * (gB * gC) := by positivity
    linarith
  have hidx : i₁ * i₂ ≤ i₃ := by
    apply SecSubmodAux.relIndex_mul_le
    · intro x hx
      simp only [Submodule.mem_toAddSubgroup, Submodule.mem_inf, Submodule.restrictScalars_mem] at hx ⊢
      exact ⟨hx.1, hmono S (S ∪ S') Finset.subset_union_left hx.2⟩
    · intro x hx
      simp only [Submodule.mem_toAddSubgroup, Submodule.mem_inf, Submodule.restrictScalars_mem] at hx ⊢
      exact ⟨hx.1, hmono S' (S ∪ S') Finset.subset_union_right hx.2⟩
    · intro x hx
      simp only [Submodule.mem_toAddSubgroup] at hx ⊢
      rw [hspZ₁] at hx; rw [hspZ]
      have hle : (Λ ⊓ (VSec V A).restrictScalars ℤ) ⊔ (Λ ⊓ (VSec V B).restrictScalars ℤ) ≤
          (Λ ⊓ (VSec V A).restrictScalars ℤ) ⊔
            ((Λ ⊓ (VSec V B).restrictScalars ℤ) ⊔ (Λ ⊓ (VSec V C).restrictScalars ℤ)) :=
        sup_le_sup_left le_sup_left _
      exact hle hx
    · intro x hx
      simp only [Submodule.mem_toAddSubgroup] at hx ⊢
      rw [hspZ₂] at hx; rw [hspZ]
      have hle : (Λ ⊓ (VSec V A).restrictScalars ℤ) ⊔ (Λ ⊓ (VSec V C).restrictScalars ℤ) ≤
          (Λ ⊓ (VSec V A).restrictScalars ℤ) ⊔
            ((Λ ⊓ (VSec V B).restrictScalars ℤ) ⊔ (Λ ⊓ (VSec V C).restrictScalars ℤ)) :=
        sup_le_sup_left le_sup_right _
      exact hle hx
    · intro x hx y hy hxy
      simp only [Submodule.mem_toAddSubgroup, Submodule.mem_inf, Submodule.restrictScalars_mem]
        at hx hy hxy ⊢
      rw [hspZ] at hxy
      rw [hspZ₁, hspZ₂]
      rw [hVS] at hx
      rw [hVS'] at hy
      exact SecSubmodAux.key_decomp hAB hAC hBC Λ hx.1 hx.2 hy.1 hy.2 hxy
    · exact hi₃0
  -- conclude
  have hc0 : ∀ c : ℝ, c ^ 2 > 0 → 0 ≤ c → 0 < c := fun c h hc =>
    lt_of_le_of_ne hc (fun h' => by rw [← h'] at h; simp at h)
  have nn : ∀ (W : Submodule ℝ E), 0 ≤ ZLattice.covolume
      (Λ.comap (W.subtype.restrictScalars ℤ)) MeasureTheory.volume := fun W => ENNReal.toReal_nonneg
  have hcA0 : 0 < cA := hc0 cA (by rw [hcA2]; exact hgA0) (nn _)
  have hi₁0 : (0 : ℝ) < i₁ := by
    rcases Nat.eq_zero_or_pos i₁ with h | h
    · rw [h, Nat.cast_zero, mul_zero, zero_pow two_ne_zero] at h1
      have : 0 < gA * gB := by positivity
      linarith
    · exact_mod_cast h
  have hi₂0 : (0 : ℝ) < i₂ := by
    rcases Nat.eq_zero_or_pos i₂ with h | h
    · rw [h, Nat.cast_zero, mul_zero, zero_pow two_ne_zero] at h2
      have : 0 < gA * gC := by positivity
      linarith
    · exact_mod_cast h
  have hcS0 : 0 < cS := by
    have : 0 < (cS * i₁) ^ 2 := by rw [h1]; positivity
    have h' : 0 < cS * i₁ := hc0 _ this (mul_nonneg (nn _) hi₁0.le)
    exact pos_of_mul_pos_left h' hi₁0.le
  have hcS'0 : 0 < cS' := by
    have : 0 < (cS' * i₂) ^ 2 := by rw [h2]; positivity
    have h' : 0 < cS' * i₂ := hc0 _ this (mul_nonneg (nn _) hi₂0.le)
    exact pos_of_mul_pos_left h' hi₂0.le
  have hcU0 : 0 < cU := by
    have hi₃0' : (0 : ℝ) < i₃ := by exact_mod_cast Nat.pos_of_ne_zero hi₃0
    have : 0 < (cU * i₃) ^ 2 := by rw [h3]; positivity
    have h' : 0 < cU * i₃ := hc0 _ this (mul_nonneg (nn _) hi₃0'.le)
    exact pos_of_mul_pos_left h' hi₃0'.le
  have hidxR : (i₁ : ℝ) * i₂ ≤ i₃ := by exact_mod_cast hidx
  have hmain : cU * cA ≤ cS * cS' := by
    have key : (cU * cA) ^ 2 * ((i₁ : ℝ) * i₂) ^ 2 ≤ (cS * cS') ^ 2 * ((i₁ : ℝ) * i₂) ^ 2 := by
      have e1 : (cS * cS') ^ 2 * ((i₁ : ℝ) * i₂) ^ 2 = (cS * i₁) ^ 2 * (cS' * i₂) ^ 2 := by ring
      have e2 : (cU * cA) ^ 2 * (i₃ : ℝ) ^ 2 = (cU * i₃) ^ 2 * cA ^ 2 := by ring
      rw [e1, h1, h2]
      have hsq : ((i₁ : ℝ) * i₂) ^ 2 ≤ (i₃ : ℝ) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hidxR 2
      calc (cU * cA) ^ 2 * ((i₁ : ℝ) * i₂) ^ 2 ≤ (cU * cA) ^ 2 * (i₃ : ℝ) ^ 2 :=
            mul_le_mul_of_nonneg_left hsq (by positivity)
        _ = (cU * i₃) ^ 2 * cA ^ 2 := e2
        _ = gA * gB * (gA * gC) := by rw [h3, hcA2]; ring
    have hpos : 0 < ((i₁ : ℝ) * i₂) ^ 2 := by positivity
    have := le_of_mul_le_mul_right key hpos
    exact (sq_le_sq₀ (by positivity) (by positivity)).1 this
  unfold hsec
  rw [← hcS, ← hcS', ← hcU, ← hcA]
  have := Real.log_le_log (by positivity) hmain
  rw [Real.log_mul hcU0.ne' hcA0.ne', Real.log_mul hcS0.ne' hcS'0.ne'] at this
  linarith

theorem submodular_symm {ι : Type*} [Fintype ι] [DecidableEq ι] {G : Type*} [Group G]
    [MulAction G ι] (hT : MulAction.IsPretransitive G ι) (h : Finset ι → ℝ) (h0 : h ∅ = 0)
    (hsub : ∀ S S', h (S ∪ S') + h (S ∩ S') ≤ h S + h S')
    (hinv : ∀ (g : G) S, h (S.image (g • ·)) = h S) (S : Finset ι) :
    (S.card : ℝ) / Fintype.card ι * h Finset.univ ≤ h S :=
  SecSubmodAux.submodular_symm_aux hT h h0 hsub hinv S

end SecSubmod
end SpherePack
