module

public import GameColor.Embed
public import GameColor.Sec5

@[expose] public section

/-!
# 第 5 节接到全局局面

第 3 节布置完禁色后（中心色 `c₀`，`I` 中各组两点都已染，每种非 `c₀` 色都出现在某个组上），
若组色集 `grpCols F c₀ i`（`i ∈ I`）的每个匹配至多 `s - 2` 条边，且第一类块 `(I, k)` 全空，
则轮到 Bob 时 Bob 必胜。
-/

namespace GameColor.Sec5

open Finset

variable {s M h : ℕ}

theorem bobWins_typeI {n : ℕ} (hn : n = 2 * s + 2) (hs : 11 ≤ s) (hh : 2 * (2 * s + 1) < h)
    (F : Vtx s M h → Option (Fin n)) (c₀ : Fin n) (I : Finset (Fin M)) (hI : I.card = 2 * s + 1)
    (k : Fin h) (hp : F .ctr = some c₀) (hcol : ∀ i ∈ I, ∀ b, F (.pt i b) ≠ none)
    (hcov : ∀ c, c ≠ c₀ → ∃ i ∈ I, ∃ b, F (.pt i b) = some c)
    (hempty : ∀ a, F (emb1 I hI k a) = none)
    (hmatch : ∀ K : Finset {i // i ∈ I}, (∀ i ∈ K, (grpCols F c₀ i).card = 2) →
      (∀ i ∈ K, ∀ j ∈ K, i ≠ j → Disjoint (grpCols F c₀ i) (grpCols F c₀ j)) →
      K.card ≤ s - 2) :
    BobWins (graph s M h) n .bob F := by
  have hQ : (univ.erase c₀ : Finset (Fin n)).card = 2 * s + 1 := by
    rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
    omega
  have hEQ : ∀ i : {i // i ∈ I}, grpCols F c₀ i ⊆ univ.erase c₀ := by
    intro i c hc
    exact mem_erase.2 ⟨(mem_grpCols.1 hc).1, mem_univ _⟩
  have hE2 : ∀ i : {i // i ∈ I}, (grpCols F c₀ i).card ≤ 2 := by
    intro i
    have hsub : grpCols F c₀ i ⊆ (F (.pt i false)).toFinset ∪ (F (.pt i true)).toFinset := by
      intro c hc
      obtain ⟨-, b, hb⟩ := mem_grpCols.1 hc
      cases b
      · exact mem_union_left _ (by simp [hb])
      · exact mem_union_right _ (by simp [hb])
    have h1 : ∀ o : Option (Fin n), o.toFinset.card ≤ 1 := fun o => by cases o <;> simp
    have h2 := h1 (F (.pt i false))
    have h3 := h1 (F (.pt i true))
    have h4 := card_union_le (F (.pt i false)).toFinset (F (.pt i true)).toFinset
    have h5 := card_le_card hsub
    omega
  have hcov' : ∀ c ∈ (univ.erase c₀ : Finset (Fin n)), ∃ i : {i // i ∈ I}, c ∈ grpCols F c₀ i := by
    intro c hc
    obtain ⟨i, hi, b, hb⟩ := hcov c (ne_of_mem_erase hc)
    exact ⟨⟨i, hi⟩, mem_grpCols.2 ⟨ne_of_mem_erase hc, b, hb⟩⟩
  have hw := typeI_bob_wins (ι := {i // i ∈ I}) s h hs hh (univ.erase c₀) hQ
    (fun i => grpCols F c₀ i) hEQ hE2 hcov' hmatch
  exact bobWins_of_bwin (emb1_injective I hI k) (fun a b => (emb1_adj I hI k a b).symm) hw F
    (matches_emb1 I hI k F c₀ hp hcol hempty)

end GameColor.Sec5
