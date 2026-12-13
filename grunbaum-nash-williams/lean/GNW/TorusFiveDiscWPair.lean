module

public import GNW.DiscBasic

@[expose] public section

/-!
# 平行配对由不交叉决定（PROOF.md 5.5「不交性规定了从左端序列到右端序列按次序一一配对」）

配对 `Q`（`n` 个位置）不交叉。下段 `[l, l + h)` 的每个位置配到上段 `[w, w + h)`（`l + h ≤ w`），上段的每个位置
配到下段。则 `Q` 在下段上反序，于是 `Q.π i = l + w + h - 1 - i`（`ws_pair_eq`）。

`ws_leaves_le`：除下段、上段外只有三个位置且都是不动点，并且两段的配对在环上都不相邻时，叶数至多 3。
-/

namespace GNW.FiveW

/-- 下段两点 `i < i'` 都配到它们之上的位置，则配对反序。 -/
lemma ws_rev {n : ℕ} (Q : Pairing n) (hnc : Q.NonCrossing) {i i' : Fin n} (hii : i < i')
    (h1 : i' < Q.π i) : Q.π i' < Q.π i := by
  rcases lt_trichotomy (Q.π i') (Q.π i) with h | h | h
  · exact h
  · exfalso
    have := congrArg Q.π h
    rw [Q.invol, Q.invol] at this
    exact absurd this (ne_of_gt hii)
  · exact absurd h (fun h' => hnc i i' hii h1 h')

/-- 严格递减、值域在等长区间里的函数就是反序的那个。 -/
lemma ws_dec_eq (f : ℕ → ℕ) (l w h : ℕ)
    (hdec : ∀ i i', l ≤ i → i < i' → i' < l + h → f i' < f i)
    (hrange : ∀ i, l ≤ i → i < l + h → w ≤ f i ∧ f i < w + h) :
    ∀ i, l ≤ i → i < l + h → f i = l + w + h - 1 - i := by
  have hup : ∀ d, d < h → f (l + d) + d ≤ w + h - 1 := by
    intro d hd
    induction d with
    | zero => have := (hrange l le_rfl (by omega)).2; simp only [Nat.add_zero]; omega
    | succ d ih =>
      have h1 := ih (by omega)
      have h2 := hdec (l + d) (l + (d + 1)) (by omega) (by omega) (by omega)
      omega
  have hlo : ∀ d, d < h → w + d ≤ f (l + h - 1 - d) := by
    intro d hd
    induction d with
    | zero => have := (hrange (l + h - 1 - 0) (by omega) (by omega)).1; omega
    | succ d ih =>
      have h1 := ih (by omega)
      have h2 := hdec (l + h - 1 - (d + 1)) (l + h - 1 - d) (by omega) (by omega) (by omega)
      omega
  intro i hi1 hi2
  have a := hup (i - l) (by omega)
  have b := hlo (l + h - 1 - i) (by omega)
  rw [show l + (i - l) = i by omega] at a
  rw [show l + h - 1 - (l + h - 1 - i) = i by omega] at b
  omega

/-- **平行配对**：下段配到上段、上段配到下段，则 `Q.π i = l + w + h - 1 - i`（两段上）。 -/
theorem ws_pair_eq {n : ℕ} (Q : Pairing n) (hnc : Q.NonCrossing) (l w h : ℕ) (hlw : l + h ≤ w)
    (hlo : ∀ i : Fin n, l ≤ i.val → i.val < l + h → w ≤ (Q.π i).val ∧ (Q.π i).val < w + h)
    (hhi : ∀ i : Fin n, w ≤ i.val → i.val < w + h → l ≤ (Q.π i).val ∧ (Q.π i).val < l + h) :
    ∀ i : Fin n, ((l ≤ i.val ∧ i.val < l + h) ∨ (w ≤ i.val ∧ i.val < w + h)) →
      (Q.π i).val = l + w + h - 1 - i.val := by
  let f : ℕ → ℕ := fun i => if hi : i < n then (Q.π ⟨i, hi⟩).val else 0
  have hfv : ∀ i : Fin n, f i.val = (Q.π i).val := fun i => by simp [f, i.isLt]
  have hlow : ∀ i : Fin n, l ≤ i.val → i.val < l + h → (Q.π i).val = l + w + h - 1 - i.val := by
    intro i hi1 hi2
    have key := ws_dec_eq f l w h
      (fun a a' ha haa ha' => by
        have han : a' < n := by
          obtain ⟨h1', h2⟩ := hlo i hi1 hi2; have := (Q.π i).isLt; omega
        have hb := hlo ⟨a, by omega⟩ ha (by simp; omega)
        rw [hfv ⟨a, by omega⟩, hfv ⟨a', han⟩]
        exact ws_rev Q hnc (i := ⟨a, by omega⟩) (i' := ⟨a', han⟩) (by simp [Fin.lt_def]; omega)
          (by simp [Fin.lt_def]; omega))
      (fun a ha ha' => by
        have han : a < n := by
          obtain ⟨h1', h2⟩ := hlo i hi1 hi2; have := (Q.π i).isLt; omega
        rw [hfv ⟨a, han⟩]
        exact hlo ⟨a, han⟩ ha ha') i.val hi1 hi2
    rw [← hfv i]; exact key
  intro i hi
  rcases hi with ⟨hi1, hi2⟩ | ⟨hi1, hi2⟩
  · exact hlow i hi1 hi2
  · have h1 := hhi i hi1 hi2
    have h2 := hlow (Q.π i) h1.1 h1.2
    rw [Q.invol] at h2
    omega

/-- **平行配对（一般形式）**：下方的 `h` 个位置 `σ 0 < … < σ (h-1)` 都配到上方的位置 `τ 0 < … < τ (h-1)` 之一
（`σ` 全在 `τ` 之下）。则 `Q.π (σ k) = τ (h - 1 - k)`。 -/
theorem ws_pair_gen {N : ℕ} (Q : Pairing N) (hnc : Q.NonCrossing) (h : ℕ) (σ τ : ℕ → ℕ)
    (hσ : ∀ k k', k < k' → k' < h → σ k < σ k') (hτ : ∀ k k', k < k' → k' < h → τ k < τ k')
    (hστ : ∀ k k', k < h → k' < h → σ k < τ k') (hσN : ∀ k, k < h → σ k < N)
    (hmap : ∀ k (hk : k < h), ∃ k', k' < h ∧ (Q.π ⟨σ k, hσN k hk⟩).val = τ k') :
    ∀ k (hk : k < h), (Q.π ⟨σ k, hσN k hk⟩).val = τ (h - 1 - k) := by
  choose! g hg using hmap
  -- `g` 严格递减
  have hτr : ∀ k k', k < h → k' < h → τ k < τ k' → k < k' := by
    intro k k' hk hk' hlt
    by_contra hc
    rcases Nat.lt_or_ge k' k with h1 | h1
    · exact absurd (hτ k' k h1 hk) (by omega)
    · have : k = k' := by omega
      subst this; omega
  have hdec : ∀ i i', 0 ≤ i → i < i' → i' < 0 + h → g i' < g i := by
    intro i i' _ hii hi'
    have hi : i < h := by omega
    have h1 := (hg i hi).2
    have h2 := (hg i' (by omega)).2
    have hrev := ws_rev Q hnc (i := ⟨σ i, hσN i hi⟩) (i' := ⟨σ i', hσN i' (by omega)⟩)
      (by simp [Fin.lt_def]; exact hσ i i' hii (by omega))
      (by simp [Fin.lt_def]; rw [h1]; exact hστ i' (g i) (by omega) (hg i hi).1)
    simp only [Fin.lt_def] at hrev
    rw [h1, h2] at hrev
    exact hτr _ _ (hg i' (by omega)).1 (hg i hi).1 hrev
  have key := ws_dec_eq g 0 0 h hdec (fun i _ hi => ⟨Nat.zero_le _, by simpa using (hg i (by omega)).1⟩)
  intro k hk
  rw [(hg k hk).2, key k (Nat.zero_le _) (by omega)]
  congr 1
  omega

end GNW.FiveW
