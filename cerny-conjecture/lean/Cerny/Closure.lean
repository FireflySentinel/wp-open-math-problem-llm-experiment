import Cerny.Degree

/-!
# Section 4: the closed sets U_i(X)
-/

open Finset

namespace Cerny

variable {Q α : Type*} [Fintype Q] [DecidableEq Q]

namespace Setup

variable {δ : Q → α → Q} (Su : Setup δ)

/-- The rule (6) at layer i with base threshold t and count threshold b: U is closed if every y
which receives, along some word of length at most i, at least b starting points of R landing in
U on G_i-neighbours of y, already lies in U. -/
def ClosedAt (t b i : ℕ) (U : Finset Q) : Prop := by
  classical
  exact ∀ y : Q, (∃ w : List α, w.length ≤ i ∧ b ≤ (Su.R.filter (fun p => run δ p w ∈ U ∧
    run δ p w ≠ y ∧ ¬ Mergeable δ (t + Su.P - i) y (run δ p w))).card) → y ∈ U

/-- The least closed set containing X. -/
noncomputable def Ucl (t b i : ℕ) (X : Finset Q) : Finset Q := by
  classical
  exact univ.filter (fun y => ∀ U : Finset Q, X ⊆ U → Su.ClosedAt t b i U → y ∈ U)

variable {t b : ℕ}

lemma mem_Ucl {i : ℕ} {X : Finset Q} {y : Q} :
    y ∈ Su.Ucl t b i X ↔ ∀ U : Finset Q, X ⊆ U → Su.ClosedAt t b i U → y ∈ U := by
  classical
  unfold Ucl; simp

lemma subset_Ucl (i : ℕ) (X : Finset Q) : X ⊆ Su.Ucl t b i X := by
  intro y hy
  rw [mem_Ucl]
  intro U hXU _
  exact hXU hy

lemma Ucl_min {i : ℕ} {X U : Finset Q} (hXU : X ⊆ U) (hU : Su.ClosedAt t b i U) :
    Su.Ucl t b i X ⊆ U := by
  intro y hy
  exact (Su.mem_Ucl.1 hy) U hXU hU

lemma Ucl_closed (i : ℕ) (X : Finset Q) : Su.ClosedAt t b i (Su.Ucl t b i X) := by
  classical
  intro y ⟨w, hw, hb⟩
  rw [mem_Ucl]
  intro U hXU hU
  apply hU
  refine ⟨w, hw, hb.trans (card_le_card ?_)⟩
  intro p hp
  rw [mem_filter] at hp ⊢
  exact ⟨hp.1, Su.Ucl_min hXU hU hp.2.1, hp.2.2⟩

lemma Ucl_mono {i : ℕ} {X Y : Finset Q} (h : X ⊆ Y) : Su.Ucl t b i X ⊆ Su.Ucl t b i Y :=
  Su.Ucl_min (h.trans (Su.subset_Ucl i Y)) (Su.Ucl_closed i Y)

lemma Ucl_idem {i : ℕ} {X : Finset Q} : Su.Ucl t b i (Su.Ucl t b i X) = Su.Ucl t b i X :=
  Subset.antisymm (Su.Ucl_min (Subset.refl _) (Su.Ucl_closed i X)) (Su.subset_Ucl i _)

/-- Layers grow: closed at layer i+1 implies closed at layer i. -/
lemma ClosedAt.down {i : ℕ} {U : Finset Q} (hi : i + 1 ≤ Su.P) (h : Su.ClosedAt t b (i + 1) U) :
    Su.ClosedAt t b i U := by
  classical
  intro y ⟨w, hw, hb⟩
  apply h y
  refine ⟨w, by omega, hb.trans (card_le_card ?_)⟩
  intro p hp
  rw [mem_filter] at hp ⊢
  exact ⟨hp.1, hp.2.1, hp.2.2.1, fun hm => hp.2.2.2 (hm.mono (by omega))⟩

lemma Ucl_layer_mono {i : ℕ} (hi : i + 1 ≤ Su.P) (X : Finset Q) :
    Su.Ucl t b i X ⊆ Su.Ucl t b (i + 1) X :=
  Su.Ucl_min (Su.subset_Ucl (i + 1) X) (Setup.ClosedAt.down Su hi (Su.Ucl_closed (i + 1) X))

/-- Statement (7): a letter maps U_i(X) into U_{i+1}(Xa). -/
lemma Ucl_letter {i : ℕ} (hi : i < Su.P) (X : Finset Q) (a : α) :
    img δ (Su.Ucl t b i X) [a] ⊆ Su.Ucl t b (i + 1) (img δ X [a]) := by
  classical
  let U' : Finset Q := univ.filter (fun y => δ y a ∈ Su.Ucl t b (i + 1) (img δ X [a]))
  have hXU' : X ⊆ U' := by
    intro x hx
    simp only [U', mem_filter, mem_univ, true_and]
    exact Su.subset_Ucl (i + 1) _ (run_mem_img hx [a])
  have hU' : Su.ClosedAt t b i U' := by
    intro y ⟨w, hw, hb⟩
    simp only [U', mem_filter, mem_univ, true_and]
    apply Su.Ucl_closed (i + 1) (img δ X [a]) (δ y a)
    refine ⟨w ++ [a], by simp only [List.length_append, List.length_singleton]; omega,
      hb.trans (card_le_card ?_)⟩
    intro p hp
    simp only [U', mem_filter, mem_univ, true_and] at hp
    obtain ⟨hpR, hpU, hpy, hpm⟩ := hp
    rw [mem_filter, run_concat]
    refine ⟨hpR, hpU, ?_, ?_⟩
    · intro he
      apply hpm
      exact ⟨[a], by simp; omega, by simpa using he.symm⟩
    · intro ⟨w', hw', he⟩
      apply hpm
      refine ⟨a :: w', by simp only [List.length_cons]; omega, ?_⟩
      simpa [run_cons] using he
  intro z hz
  obtain ⟨y, hy, rfl⟩ := mem_img.1 hz
  have := Su.Ucl_min hXU' hU' hy
  simp only [U', mem_filter, mem_univ, true_and] at this
  simpa using this

/-- Starting points outnumber endpoints. -/
lemma card_le_card_filter_run (w : List α) (E : Finset Q) (hE : E ⊆ img δ Su.R w) :
    E.card ≤ (Su.R.filter (fun p => run δ p w ∈ E)).card := by
  classical
  have : E ⊆ img δ (Su.R.filter (fun p => run δ p w ∈ E)) w := by
    intro z hz
    obtain ⟨p, hp, rfl⟩ := mem_img.1 (hE hz)
    exact run_mem_img (mem_filter.2 ⟨hp, hz⟩) w
  exact (card_le_card this).trans (card_img_le _ _)

open Classical in
/-- The construction only uses G_i-edges with many distinct endpoints: a set closed under
"at least b - e distinct G_i-neighbours" contains U_i(X). -/
lemma Ucl_subset_of_closed {i : ℕ} (hi : i ≤ Su.P) {X Z : Finset Q} (hXZ : X ⊆ Z)
    (hZ : ∀ y, b - Su.e ≤ (Z.filter (fun z => z ≠ y ∧ ¬ Mergeable δ (t + Su.P - i) y z)).card →
      y ∈ Z) :
    Su.Ucl t b i X ⊆ Z := by
  classical
  apply Su.Ucl_min hXZ
  intro y ⟨w, hw, hb⟩
  apply hZ
  set Sp := Su.R.filter (fun p => run δ p w ∈ Z ∧ run δ p w ≠ y ∧
    ¬ Mergeable δ (t + Su.P - i) y (run δ p w)) with hSp
  have hsub : img δ Sp w ⊆ Z.filter (fun z => z ≠ y ∧ ¬ Mergeable δ (t + Su.P - i) y z) := by
    intro z hz
    obtain ⟨p, hp, rfl⟩ := mem_img.1 hz
    rw [hSp, mem_filter] at hp
    rw [mem_filter]
    exact ⟨hp.2.1, hp.2.2.1, hp.2.2.2⟩
  have h1 := card_le_card hsub
  have hSpR : Sp ⊆ Su.R := filter_subset _ _
  have h2 := card_img_le_add_sdiff (δ := δ) hSpR w
  have h3 := Su.Ru_loss w (hw.trans hi)
  have h4 : (Su.R \ Sp).card + Sp.card = Su.R.card := card_sdiff_add_card_eq_card hSpR
  simp only [m] at h3
  omega

open Classical in
/-- Same-class images: Y ⊆ U_i(X) when Y has large internal G_0-degrees and only few points of Y
have fewer than b G_0-neighbours in X. -/
lemma subset_Ucl_of_close {i : ℕ} (hi : i ≤ Su.P) {uX uY : List α} (huX : uX.length ≤ i)
    (huY : uY.length ≤ i) (θ ex : ℕ)
    (hdegY : ∀ y ∈ img δ Su.R uY, Su.m ≤ ((img δ Su.R uY).filter
      (fun z => z ≠ y ∧ ¬ Mergeable δ (t + Su.P) y z)).card + θ)
    (hfew : ((img δ Su.R uY).filter (fun y => ((img δ Su.R uX).filter
      (fun z => z ≠ y ∧ ¬ Mergeable δ (t + Su.P) y z)).card < b)).card ≤ ex)
    (hnum : b + ex + θ ≤ Su.m) :
    img δ Su.R uY ⊆ Su.Ucl t b i (img δ Su.R uX) := by
  classical
  set X := img δ Su.R uX
  set Y := img δ Su.R uY
  set Uc := Su.Ucl t b i X
  have hG : ∀ y z, ¬ Mergeable δ (t + Su.P) y z → ¬ Mergeable δ (t + Su.P - i) y z :=
    fun y z h hm => h (hm.mono (by omega))
  set Y1 := Y.filter (fun y => b ≤ (X.filter
    (fun z => z ≠ y ∧ ¬ Mergeable δ (t + Su.P) y z)).card) with hY1
  have hY1U : Y1 ⊆ Uc := by
    intro y hy
    rw [hY1, mem_filter] at hy
    apply Su.Ucl_closed i X y
    refine ⟨uX, huX, hy.2.trans ?_⟩
    have hE : X.filter (fun z => z ≠ y ∧ ¬ Mergeable δ (t + Su.P) y z) ⊆ img δ Su.R uX :=
      filter_subset _ _
    refine (Su.card_le_card_filter_run uX _ hE).trans (card_le_card ?_)
    intro p hp
    rw [mem_filter] at hp ⊢
    rw [mem_filter] at hp
    exact ⟨hp.1, Su.subset_Ucl i X hp.2.1, Ne.symm (Ne.symm hp.2.2.1), hG _ _ hp.2.2.2⟩
  intro y hy
  by_cases hy1 : y ∈ Y1
  · exact hY1U hy1
  · apply Su.Ucl_closed i X y
    refine ⟨uY, huY, ?_⟩
    have hYY1 : (Y \ Y1).card ≤ ex := by
      refine (card_le_card ?_).trans hfew
      intro z hz
      rw [mem_sdiff, hY1, mem_filter] at hz
      rw [mem_filter]
      refine ⟨hz.1, ?_⟩
      by_contra hc
      exact hz.2 ⟨hz.1, by omega⟩
    set E := Y1.filter (fun z => z ≠ y ∧ ¬ Mergeable δ (t + Su.P) y z)
    have hE1 : (Y.filter (fun z => z ≠ y ∧ ¬ Mergeable δ (t + Su.P) y z)).card ≤ E.card + ex := by
      have hsub : Y.filter (fun z => z ≠ y ∧ ¬ Mergeable δ (t + Su.P) y z) ⊆ E ∪ (Y \ Y1) := by
        intro z hz
        rw [mem_filter] at hz
        by_cases hz1 : z ∈ Y1
        · exact mem_union_left _ (mem_filter.2 ⟨hz1, hz.2⟩)
        · exact mem_union_right _ (mem_sdiff.2 ⟨hz.1, hz1⟩)
      have := card_le_card hsub
      have := card_union_le E (Y \ Y1)
      omega
    have hEY : E ⊆ img δ Su.R uY := fun z hz => (mem_filter.1 (mem_filter.1 hz).1).1
    have h1 := hdegY y hy
    refine le_trans ?_ ((Su.card_le_card_filter_run uY E hEY).trans (card_le_card ?_))
    · omega
    · intro p hp
      rw [mem_filter] at hp ⊢
      obtain ⟨hpR, hpE⟩ := hp
      rw [mem_filter] at hpE
      exact ⟨hpR, hY1U hpE.1, hpE.2.1, hG _ _ hpE.2.2⟩

end Setup

end Cerny
