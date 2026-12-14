import OneThird.Ext

/-!
# Transfer to the formulation with order-preserving bijections onto `{1, …, n}`

This is the formulation used for the 1/3–2/3 conjecture in google-deepmind/formal-conjectures
(`Wikipedia/conjecture_1_3_to_2_3.lean`): linear extensions are order homomorphisms
`σ : P →o ℕ` with range `{1, …, |P|}`.
-/

open Finset

namespace OneThird

open scoped Classical

section Aux

variable {β : Type} [PartialOrder β] [Fintype β] [DecidableEq β]

omit [DecidableEq β] in
theorem ofPO_card : (ofPO β).S.card = Nat.card β := by
  rw [Nat.card_eq_fintype_card]
  rfl

theorem length_ofPO {l : List β} (hl : l ∈ (ofPO β).ext) : l.length = Nat.card β := by
  rw [((ofPO β).mem_ext.1 hl).length, ofPO_card]

theorem rk_mono_ofPO {l : List β} (hl : l ∈ (ofPO β).ext) : Monotone (rk l) := by
  intro a b hab
  rcases eq_or_lt_of_le hab with h | h
  · rw [h]
  · exact le_of_lt ((ofPO β).rk_lt_rk hl (Finset.mem_univ _) (Finset.mem_univ _) h)

theorem range_rk_ofPO {l : List β} (hl : l ∈ (ofPO β).ext) :
    Set.range (rk l) = Set.Icc 1 (Nat.card β) := by
  have h := (ofPO β).mem_ext.1 hl
  have hlen := length_ofPO hl
  ext i
  simp only [Set.mem_range, Set.mem_Icc]
  constructor
  · rintro ⟨b, rfl⟩
    have hb : b ∈ l := (h.2.1 b).2 (Finset.mem_univ b)
    have := List.idxOf_lt_length_of_mem hb
    unfold rk
    omega
  · rintro ⟨h1, h2⟩
    refine ⟨l[i - 1]'(by omega), ?_⟩
    unfold rk
    rw [h.1.idxOf_getElem]
    omega

theorem rk_inj_ofPO {l₁ l₂ : List β} (h₁ : l₁ ∈ (ofPO β).ext) (h₂ : l₂ ∈ (ofPO β).ext)
    (h : rk l₁ = rk l₂) : l₁ = l₂ := by
  have e1 := (ofPO β).mem_ext.1 h₁
  have e2 := (ofPO β).mem_ext.1 h₂
  apply List.ext_getElem (by rw [length_ofPO h₁, length_ofPO h₂])
  intro i hi1 hi2
  have h3 : rk l₂ l₁[i] = i + 1 := by
    rw [← h]
    unfold rk
    rw [e1.1.idxOf_getElem]
  unfold rk at h3
  have h6 : l₂.idxOf l₂[i] = l₂.idxOf l₁[i] := by
    rw [e2.1.idxOf_getElem]
    omega
  exact ((List.idxOf_inj (List.getElem_mem hi2)).1 h6).symm

omit [DecidableEq β] in
theorem injective_of_range {σ : β →o ℕ} (hσ : Set.range σ = Set.Icc 1 (Nat.card β)) :
    Function.Injective σ := by
  have h1 : (Finset.univ.image σ) = Finset.Icc 1 (Nat.card β) := by
    apply Finset.coe_injective
    rw [Finset.coe_image, Finset.coe_univ, Set.image_univ, hσ, Finset.coe_Icc]
  have h2 : (Finset.univ.image σ).card = (Finset.univ : Finset β).card := by
    rw [h1, Nat.card_Icc, Finset.card_univ, Nat.card_eq_fintype_card]
    omega
  have h3 := Finset.card_image_iff.1 h2
  intro a b hab
  exact h3 (Finset.mem_coe.2 (Finset.mem_univ a)) (Finset.mem_coe.2 (Finset.mem_univ b)) hab

theorem exists_list_of_range {σ : β →o ℕ} (hσ : Set.range σ = Set.Icc 1 (Nat.card β)) :
    ∃ l ∈ (ofPO β).ext, rk l = σ := by
  have hinj := injective_of_range hσ
  have hσpos : ∀ b, 1 ≤ σ b ∧ σ b ≤ Nat.card β := by
    intro b
    have : σ b ∈ Set.Icc 1 (Nat.card β) := by
      rw [← hσ]
      exact ⟨b, rfl⟩
    exact this
  have hex : ∀ i : Fin (Nat.card β), ∃ b, σ b = i.1 + 1 := by
    intro i
    have : i.1 + 1 ∈ Set.range σ := by
      rw [hσ]
      exact ⟨by omega, by omega⟩
    exact this
  choose g hg using hex
  have hlen : (List.ofFn g).length = Nat.card β := List.length_ofFn
  have hgi : ∀ (i : ℕ) (h : i < (List.ofFn g).length), σ (List.ofFn g)[i] = i + 1 := by
    intro i h
    rw [List.getElem_ofFn]
    exact hg _
  have hnd : (List.ofFn g).Nodup := by
    rw [List.nodup_ofFn]
    intro i j hij
    have := congrArg σ hij
    rw [hg, hg] at this
    exact Fin.ext (by omega)
  have hget : ∀ b, ∃ h : σ b - 1 < (List.ofFn g).length, (List.ofFn g)[σ b - 1] = b := by
    intro b
    have hb := hσpos b
    have hi : σ b - 1 < (List.ofFn g).length := by omega
    exact ⟨hi, hinj (by rw [hgi]; omega)⟩
  have hidx : ∀ b, (List.ofFn g).idxOf b = σ b - 1 := by
    intro b
    obtain ⟨hi, h1⟩ := hget b
    conv_lhs => rw [← h1]
    exact hnd.idxOf_getElem _ _
  have hrk : rk (List.ofFn g) = σ := by
    funext b
    unfold rk
    rw [hidx]
    have := (hσpos b).1
    omega
  refine ⟨List.ofFn g, ?_, hrk⟩
  rw [(ofPO β).mem_ext]
  refine ⟨hnd, fun x => ⟨fun _ => Finset.mem_univ x, fun _ => ?_⟩, ?_⟩
  · obtain ⟨hi, h1⟩ := hget x
    rw [← h1]
    exact List.getElem_mem hi
  · rw [List.pairwise_iff_getElem]
    intro i j hi hj hij hlt
    have hlt' : (List.ofFn g)[j] < (List.ofFn g)[i] := hlt
    have h1 : σ (List.ofFn g)[j] < σ (List.ofFn g)[i] := by
      have hle := σ.monotone (le_of_lt hlt')
      have hne : σ (List.ofFn g)[j] ≠ σ (List.ofFn g)[i] := fun h => (ne_of_lt hlt') (hinj h)
      omega
    rw [hgi, hgi] at h1
    omega

theorem ncard_eq_card_filter (total_ext : Set (OrderHom β ℕ))
    (total_ext_def : ∀ σ, σ ∈ total_ext ↔ Set.range σ = Set.Icc 1 (Nat.card β))
    (R : (β → ℕ) → Prop) :
    {σ | σ ∈ total_ext ∧ R σ}.ncard = ((ofPO β).ext.filter (fun l => R (rk l))).card := by
  rw [← Set.ncard_coe_finset]
  symm
  refine Set.ncard_congr
    (fun l hl => (⟨rk l, rk_mono_ofPO (Finset.mem_filter.1 (Finset.mem_coe.1 hl)).1⟩ : β →o ℕ))
    ?_ ?_ ?_
  · intro l hl
    have h := Finset.mem_filter.1 (Finset.mem_coe.1 hl)
    exact ⟨(total_ext_def _).2 (range_rk_ofPO h.1), h.2⟩
  · intro l₁ l₂ h₁ h₂ h
    exact rk_inj_ofPO (Finset.mem_filter.1 (Finset.mem_coe.1 h₁)).1
      (Finset.mem_filter.1 (Finset.mem_coe.1 h₂)).1 (congrArg DFunLike.coe h)
  · intro σ hσ
    obtain ⟨l, hl, hrk⟩ := exists_list_of_range ((total_ext_def σ).1 hσ.1)
    refine ⟨l, Finset.mem_coe.2 (Finset.mem_filter.2 ⟨hl, by rw [hrk]; exact hσ.2⟩), ?_⟩
    apply OrderHom.ext
    exact hrk

end Aux

/-- `Pr(x ◁ y)` computed with lists equals the ratio computed with order homomorphisms. -/
theorem prec_eq_ratio {β : Type} [PartialOrder β] [Fintype β] [DecidableEq β]
    (total_ext : Set (OrderHom β ℕ))
    (total_ext_def : ∀ σ, σ ∈ total_ext ↔ Set.range σ = Set.Icc 1 (Nat.card β)) (x y : β) :
    (ofPO β).prec x y =
      ((({σ ∈ total_ext | σ x < σ y}.ncard / total_ext.ncard : ℚ)) : ℝ) := by
  have h1 := ncard_eq_card_filter total_ext total_ext_def (fun f => f x < f y)
  have h2 := ncard_eq_card_filter total_ext total_ext_def (fun _ => True)
  have h3 : {σ : β →o ℕ | σ ∈ total_ext ∧ True} = total_ext := by
    ext σ
    simp
  rw [h3] at h2
  rw [Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast, h1, h2]
  unfold FP.prec FP.Pr FP.cnt FP.e
  congr 2
  simp

theorem not_total_iff {β : Type} [PartialOrder β] :
    ¬ Std.Total (α := β) (· ≤ ·) ↔ ∃ a b : β, ¬ a ≤ b ∧ ¬ b ≤ a := by
  constructor
  · intro h
    by_contra h'
    push Not at h'
    exact h ⟨fun a b => by
      by_cases hab : a ≤ b
      · exact Or.inl hab
      · exact Or.inr (h' a b hab)⟩
  · rintro ⟨a, b, h1, h2⟩ ⟨ht⟩
    rcases ht a b with h | h
    · exact h1 h
    · exact h2 h

end OneThird
