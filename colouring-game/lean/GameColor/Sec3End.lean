module

public import GameColor.PostSetup
public import GameColor.Embed
public import GameColor.Matching
public import GameColor.Sec5
public import GameColor.Sec4

@[expose] public section

/-!
# End of Section 3: entering a block

From the position after Bob's colour placement (`PostSetup`, Bob to move), Bob picks an
untouched copy of a block and plays the block strategy of Section 4 or Section 5, according to
the matching dichotomy `matching_split`.
-/

namespace GameColor

open Function

/-- If fewer than `h` vertices are coloured and the copies `g k` (`k : Fin h`) are pairwise
disjoint, some copy is entirely uncoloured. -/
theorem exists_untouched {V W : Type*} [Fintype V] [DecidableEq V] {h n : ℕ}
    (f : V → Option (Fin n)) (g : Fin h → W → V) (hg : ∀ k k' w w', g k w = g k' w' → k = k')
    (hfew : (Finset.univ.filter (fun v => f v ≠ none)).card < h) :
    ∃ k, ∀ w, f (g k w) = none := by
  by_contra hne
  push Not at hne
  choose w hw using hne
  have hinj : Injective (fun k => g k (w k)) := fun k k' hkk => hg k k' _ _ hkk
  have hsub : Finset.univ.image (fun k => g k (w k)) ⊆
      Finset.univ.filter (fun v => f v ≠ none) := by
    intro v hv
    simp only [Finset.mem_image, Finset.mem_univ, true_and] at hv
    obtain ⟨k, rfl⟩ := hv
    simpa using hw k
  have := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin] at this
  omega

theorem emb2_copy {s M h : ℕ} {D : Finset (Fin M)} {e : Fin M} {hD : D.card = s - 1} {he : e ∉ D}
    {k k' : Fin h} {w w' : W2 h} (hh : emb2 D e k hD he w = emb2 D e k' hD he w') : k = k' := by
  cases w <;> cases w' <;> simp only [emb2, reduceCtorEq] at hh <;>
    first
    | exact (Vtx.sp.inj hh).2.2.1
    | exact (Vtx.od.inj hh).2.2.1
    | exact (Vtx.ax.inj hh).2.2.1

/-- Section 3, last step, with the Section 4 block result as a hypothesis. -/
theorem bob_wins_of_postSetup_of
    (h4 : ∀ (x a b : Fin 102) (S3 Λo : Finset (Fin 102)),
      (∀ c, c ∈ S3 ↔ c = x ∨ c = a ∨ c = b) → x ≠ a → x ≠ b → a ≠ b → x ∉ Λo → a ∈ Λo →
      b ∈ Λo → Λo.card + 10 < 1000 →
      BWin (W2.Adj (h := 1000)) (W2.lam S3 Λo) (fun _ => none) true)
    {f : Vtx 50 100000 1000 → Option (Fin 102)} {c₀ : Fin 102} {I : Finset (Fin 100000)}
    (hF : PostSetup f c₀ I) : BobWins (graph 50 100000 1000) 102 .bob f := by
  have hQ : (Finset.univ.erase c₀ : Finset (Fin 102)).card = 2 * 50 + 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  have hEQ : ∀ i : {i // i ∈ I}, grpCols f c₀ i ⊆ Finset.univ.erase c₀ :=
    fun i => Finset.erase_subset_erase _ (Finset.subset_univ _)
  have hE2 : ∀ i : {i // i ∈ I}, (grpCols f c₀ i).card ≤ 2 := by
    intro i
    obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.1 (hF.hcol i i.2 false)
    obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.1 (hF.hcol i i.2 true)
    calc (grpCols f c₀ i).card ≤ ({x, y} : Finset (Fin 102)).card := by
          apply Finset.card_le_card
          intro c hc
          obtain ⟨_, b, hb⟩ := mem_grpCols.1 hc
          cases b
          · rw [hx] at hb; cases hb; simp
          · rw [hy] at hb; cases hb; simp
      _ ≤ 2 := Finset.card_le_two
  have hcov : ∀ c ∈ (Finset.univ.erase c₀ : Finset (Fin 102)),
      ∃ i : {i // i ∈ I}, c ∈ grpCols f c₀ i := by
    intro c hc
    have hc0 : c ≠ c₀ := Finset.ne_of_mem_erase hc
    obtain ⟨i, hi, b, hb⟩ := hF.hcov c hc0
    exact ⟨⟨i, hi⟩, mem_grpCols.2 ⟨hc0, b, hb⟩⟩
  have hfew : (Finset.univ.filter (fun v => f v ≠ none)).card < 1000 :=
    lt_of_le_of_lt hF.hfew (by norm_num)
  rcases matching_split 50 (by norm_num) _ hQ (fun i : {i // i ∈ I} => grpCols f c₀ i) hEQ hE2
      hcov with hmatch | ⟨D, e, x, a, b, hDc, heD, hS3, hxa, hxb, hab, hxe, hae, hbe⟩
  · -- Section 5: a first-kind block
    have hBW := Sec5.typeI_bob_wins 50 1000 (by norm_num) (by norm_num) _ hQ
      (fun i : {i // i ∈ I} => grpCols f c₀ i) hEQ hE2 hcov hmatch
    obtain ⟨k, hk⟩ := exists_untouched f (fun k a => emb1 I hF.hI k a)
      (fun k k' a a' hh => (Vtx.one.inj hh).2.1) hfew
    exact bobWins_of_bwin (emb1_injective I hF.hI k) (fun a b => (emb1_adj I hF.hI k a b).symm)
      hBW f (matches_emb1 I hF.hI k f c₀ hF.hp hF.hcol hk)
  · -- Section 4: a second-kind block
    have hD' : (liftS I D).card = 50 - 1 := by rw [liftS, Finset.card_map]; exact hDc
    have he' : (e : Fin 100000) ∉ liftS I D := by
      rw [mem_liftS]
      rintro ⟨y, hy, hye⟩
      exact heD (by rwa [← Subtype.ext hye])
    have hunion : (liftS I D).biUnion (grpCols f c₀) =
        D.biUnion (fun i : {i // i ∈ I} => grpCols f c₀ i) := by
      rw [liftS, Finset.map_eq_image, Finset.image_biUnion]
      rfl
    have hS3' : ∀ c, c ∈ (Finset.univ.erase c₀) \ (liftS I D).biUnion (grpCols f c₀) ↔
        c = x ∨ c = a ∨ c = b := by
      intro c
      rw [hunion, hS3]
      simp
    have hxQ : x ∈ (Finset.univ.erase c₀ : Finset (Fin 102)) :=
      (Finset.mem_sdiff.1 ((hS3' x).2 (Or.inl rfl))).1
    have haQ : a ∈ (Finset.univ.erase c₀ : Finset (Fin 102)) :=
      (Finset.mem_sdiff.1 ((hS3' a).2 (Or.inr (Or.inl rfl)))).1
    have hbQ : b ∈ (Finset.univ.erase c₀ : Finset (Fin 102)) :=
      (Finset.mem_sdiff.1 ((hS3' b).2 (Or.inr (Or.inr rfl)))).1
    have hxΛ : x ∉ (Finset.univ.erase c₀) \ grpCols f c₀ (e : Fin 100000) := by
      rw [Finset.mem_sdiff]; exact fun h => h.2 hxe
    have haΛ : a ∈ (Finset.univ.erase c₀) \ grpCols f c₀ (e : Fin 100000) :=
      Finset.mem_sdiff.2 ⟨haQ, hae⟩
    have hbΛ : b ∈ (Finset.univ.erase c₀) \ grpCols f c₀ (e : Fin 100000) :=
      Finset.mem_sdiff.2 ⟨hbQ, hbe⟩
    have hΛc : ((Finset.univ.erase c₀) \ grpCols f c₀ (e : Fin 100000)).card + 10 < 1000 := by
      have := Finset.card_le_card (Finset.sdiff_subset (s := Finset.univ.erase c₀)
        (t := grpCols f c₀ (e : Fin 100000)))
      omega
    have hBW := h4 x a b _ _ hS3' hxa hxb hab hxΛ haΛ hbΛ hΛc
    obtain ⟨k, hk⟩ := exists_untouched f (fun k w => emb2 (liftS I D) e k hD' he' w)
      (fun k k' w w' hh => emb2_copy hh) hfew
    have hcolD : ∀ i ∈ liftS I D, ∀ b, f (.pt i b) ≠ none :=
      fun i hi b => hF.hcol i (liftS_subset I D hi) b
    exact bobWins_of_bwin (emb2_injective (liftS I D) e k hD' he')
      (fun a b => (emb2_adj (liftS I D) e k hD' he' a b).symm) hBW f
      (matches_emb2 (liftS I D) e k hD' he' f c₀ hF.hp hcolD (fun b => hF.hcol e e.2 b) hk)

/-- Section 3, last step: from the position after the colour placement, Bob wins. -/
theorem bob_wins_of_postSetup {f : Vtx 50 100000 1000 → Option (Fin 102)} {c₀ : Fin 102}
    {I : Finset (Fin 100000)} (hF : PostSetup f c₀ I) :
    BobWins (graph 50 100000 1000) 102 .bob f :=
  bob_wins_of_postSetup_of
    (fun x a b S3 Λo h1 h2 h3 h4 h5 h6 h7 h8 =>
      Sec4.typeII_bob_wins 1000 x a b S3 Λo h1 h2 h3 h4 h5 h6 h7 h8) hF

end GameColor
