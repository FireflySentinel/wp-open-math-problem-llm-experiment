import Mathlib

/-!
# Auxiliary lemmas for `SecSubmod.lean`: submodular functions with a transitive symmetry
-/

open Module Real
noncomputable section
namespace SpherePack
namespace SecSubmodAux

variable {ι : Type*} [DecidableEq ι]

/-- Diminishing returns. -/
lemma dim_returns (h : Finset ι → ℝ) (hsub : ∀ S S', h (S ∪ S') + h (S ∩ S') ≤ h S + h S')
    {T U : Finset ι} (hTU : T ⊆ U) {a : ι} (ha : a ∉ U) :
    h (insert a U) - h U ≤ h (insert a T) - h T := by
  have h1 := hsub (insert a T) U
  have e1 : insert a T ∪ U = insert a U := by
    rw [Finset.insert_union, Finset.union_eq_right.2 hTU]
  have e2 : insert a T ∩ U = T := by
    ext x
    simp only [Finset.mem_inter, Finset.mem_insert]
    constructor
    · rintro ⟨rfl | hx, hxU⟩
      · exact absurd hxU ha
      · exact hx
    · intro hx; exact ⟨Or.inr hx, hTU hx⟩
  rw [e1, e2] at h1
  linarith

variable [Fintype ι]

/-- The increments along the ordering given by `e`. -/
def incr (h : Finset ι → ℝ) (e : ι ≃ Fin (Fintype.card ι)) (a : ι) : ℝ :=
  h (insert a (Finset.univ.filter fun j => e j < e a)) - h (Finset.univ.filter fun j => e j < e a)

lemma sum_incr_le (h : Finset ι → ℝ) (h0 : h ∅ = 0)
    (hsub : ∀ S S', h (S ∪ S') + h (S ∩ S') ≤ h S + h S') (e : ι ≃ Fin (Fintype.card ι))
    (U : Finset ι) : ∑ i ∈ U, incr h e i ≤ h U := by
  refine Finset.induction_on_max_value (fun i => e i) U (by simp [h0]) ?_
  intro a s ha hmax ih
  rw [Finset.sum_insert ha]
  have hsP : s ⊆ Finset.univ.filter fun j => e j < e a := by
    intro x hx
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, lt_of_le_of_ne (hmax x hx) ?_⟩
    intro hxa
    exact ha (e.injective hxa ▸ hx)
  have haP : a ∉ Finset.univ.filter fun j => e j < e a := by simp
  have h2 : incr h e a ≤ h (insert a s) - h s := dim_returns h hsub hsP haP
  linarith

lemma sum_incr_eq (h : Finset ι → ℝ) (h0 : h ∅ = 0) (e : ι ≃ Fin (Fintype.card ι)) :
    h Finset.univ = ∑ i, incr h e i := by
  have key : ∀ U : Finset ι, (∀ x ∈ U, ∀ y, e y < e x → y ∈ U) → h U = ∑ i ∈ U, incr h e i := by
    intro U
    refine Finset.induction_on_max_value (fun i => e i) U (by simp [h0]) ?_
    intro a s ha hmax ih hdown
    have hsP : s = Finset.univ.filter fun j => e j < e a := by
      ext y
      rw [Finset.mem_filter]
      constructor
      · intro hy
        refine ⟨Finset.mem_univ _, lt_of_le_of_ne (hmax y hy) ?_⟩
        intro hya
        exact ha (e.injective hya ▸ hy)
      · rintro ⟨_, hy⟩
        have := hdown a (Finset.mem_insert_self a s) y hy
        rcases Finset.mem_insert.1 this with rfl | h'
        · exact absurd hy (lt_irrefl _)
        · exact h'
    have hdown' : ∀ x ∈ s, ∀ y, e y < e x → y ∈ s := by
      intro x hx y hy
      have hya : e y < e a := lt_of_lt_of_le hy (hmax x hx)
      rw [hsP]; simp [hya]
    rw [Finset.sum_insert ha, ← ih hdown']
    unfold incr
    rw [← hsP]
    ring
  exact key Finset.univ (by simp)

/-- A submodular function with `h ∅ = 0`, invariant under a transitive action, satisfies
`h(S) ≥ (|S| / |ι|) h(univ)`. -/
theorem submodular_symm_aux {G : Type*} [Group G] [MulAction G ι]
    (hT : MulAction.IsPretransitive G ι) (h : Finset ι → ℝ) (h0 : h ∅ = 0)
    (hsub : ∀ S S', h (S ∪ S') + h (S ∩ S') ≤ h S + h S')
    (hinv : ∀ (g : G) S, h (S.image (g • ·)) = h S) (S : Finset ι) :
    (S.card : ℝ) / Fintype.card ι * h Finset.univ ≤ h S := by
  classical
  rcases S.eq_empty_or_nonempty with rfl | ⟨j₀, hj₀⟩
  · simp [h0]
  set e := Fintype.equivFin ι
  set Δ := incr h e with hΔ
  let φ := MulAction.toPermHom G ι
  let H := φ.range
  have hφ : ∀ (g : G) (x : ι), φ g x = g • x := fun g x => rfl
  set T : ι → ℝ := fun j => ∑ σ : H, Δ ((σ : Equiv.Perm ι) j) with hTdef
  have hTc : ∀ j, T j = T j₀ := by
    intro j
    obtain ⟨g, hg⟩ := hT.exists_smul_eq j₀ j
    let τ : H := ⟨φ g, g, rfl⟩
    have : T j = ∑ σ : H, Δ (((σ * τ : H) : Equiv.Perm ι) j₀) := by
      simp only [hTdef]
      apply Finset.sum_congr rfl
      intro σ _
      simp only [Subgroup.coe_mul, Equiv.Perm.mul_apply, τ, hφ, hg]
    rw [this]
    exact Fintype.sum_equiv (Equiv.mulRight τ) _ _ (fun σ => rfl)
  have hK : (0 : ℝ) < Fintype.card H := by exact_mod_cast Fintype.card_pos
  have hn : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos_iff.2 ⟨j₀⟩
  have sum1 : (Fintype.card ι : ℝ) * T j₀ = Fintype.card H * h Finset.univ := by
    have e1 : ∑ j, T j = (Fintype.card ι : ℝ) * T j₀ := by
      rw [Finset.sum_congr rfl (fun j _ => hTc j)]; simp
    rw [← e1, sum_incr_eq h h0 e]
    simp only [hTdef]
    rw [Finset.sum_comm]
    have : ∀ σ : H, ∑ j, Δ ((σ : Equiv.Perm ι) j) = ∑ i, Δ i :=
      fun σ => Equiv.sum_comp (σ : Equiv.Perm ι) Δ
    rw [Finset.sum_congr rfl (fun σ _ => this σ)]
    simp [hΔ]
  have sum2 : (S.card : ℝ) * T j₀ ≤ Fintype.card H * h S := by
    have e1 : ∑ j ∈ S, T j = (S.card : ℝ) * T j₀ := by
      rw [Finset.sum_congr rfl (fun j _ => hTc j)]; simp
    rw [← e1]
    simp only [hTdef]
    rw [Finset.sum_comm]
    have : ∀ σ : H, ∑ j ∈ S, Δ ((σ : Equiv.Perm ι) j) ≤ h S := by
      intro σ
      obtain ⟨g, hg⟩ := σ.2
      have himg : S.image (σ : Equiv.Perm ι) = S.image (g • ·) := by
        apply Finset.image_congr
        intro x _
        rw [← hg]; rfl
      calc ∑ j ∈ S, Δ ((σ : Equiv.Perm ι) j) = ∑ i ∈ S.image (σ : Equiv.Perm ι), Δ i := by
            rw [Finset.sum_image (fun x _ y _ hxy => (σ : Equiv.Perm ι).injective hxy)]
        _ ≤ h (S.image (σ : Equiv.Perm ι)) := sum_incr_le h h0 hsub e _
        _ = h S := by rw [himg, hinv]
    calc ∑ σ : H, ∑ j ∈ S, Δ ((σ : Equiv.Perm ι) j) ≤ ∑ σ : H, h S :=
          Finset.sum_le_sum fun σ _ => this σ
      _ = Fintype.card H * h S := by simp
  rw [div_mul_eq_mul_div, div_le_iff₀ hn]
  have : (Fintype.card H : ℝ) * ((S.card : ℝ) * h Finset.univ) ≤
      (Fintype.card H : ℝ) * (h S * Fintype.card ι) := by
    calc (Fintype.card H : ℝ) * ((S.card : ℝ) * h Finset.univ)
        = (S.card : ℝ) * ((Fintype.card ι : ℝ) * T j₀) := by rw [sum1]; ring
      _ = (Fintype.card ι : ℝ) * ((S.card : ℝ) * T j₀) := by ring
      _ ≤ (Fintype.card ι : ℝ) * (Fintype.card H * h S) :=
          mul_le_mul_of_nonneg_left sum2 hn.le
      _ = (Fintype.card H : ℝ) * (h S * Fintype.card ι) := by ring
  exact le_of_mul_le_mul_left this hK

end SecSubmodAux
end SpherePack
