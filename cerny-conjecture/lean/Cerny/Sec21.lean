import Cerny.Choose
import Cerny.Section45
import Cerny.Section6

/-!
# Section 2.1: the single step of the W_b iteration
-/

open Finset

namespace Cerny

variable {Q α : Type*} [Fintype Q] [DecidableEq Q] {δ : Q → α → Q}

/-- M(a): the maximal degree of the fast graph E_a. -/
noncomputable def Mdeg (δ : Q → α → Q) (a : ℕ) : ℕ := univ.sup (fun q => degE δ a univ q)

open Classical in
/-- W_a: points merged within a steps with some point of S. -/
noncomputable def Wset (δ : Q → α → Q) (S : Finset Q) (a : ℕ) : Finset Q :=
  univ.filter (fun y => ∃ x ∈ S, x ≠ y ∧ Mergeable δ a x y)

lemma Wset_mono (S : Finset Q) {a b : ℕ} (h : a ≤ b) : Wset δ S a ⊆ Wset δ S b := by
  classical
  intro y hy
  simp only [Wset, mem_filter, mem_univ, true_and] at hy ⊢
  obtain ⟨x, hx, hne, hm⟩ := hy
  exact ⟨x, hx, hne, hm.mono h⟩

lemma degE_le_Mdeg (a : ℕ) (q : Q) : degE δ a univ q ≤ Mdeg δ a :=
  Finset.le_sup (f := fun q => degE δ a univ q) (mem_univ q)

lemma Mdeg_mono {a b : ℕ} (h : a ≤ b) : Mdeg δ a ≤ Mdeg δ b :=
  Finset.sup_mono_fun (fun q _ => degE_mono h univ q)

/-- (i) every point has fast degree at least M(u) - D(l) in E_{u+l}. -/
lemma all_deg (hsc : StronglyConnected δ) [Nonempty Q] {u l Dl : ℕ}
    (hl : Fintype.card Q - 1 ≤ l) (hDl : ∀ w : List α, w.length ≤ l → defi δ w ≤ Dl) (p : Q) :
    Mdeg δ u ≤ degE δ (u + l) univ p + Dl := by
  classical
  obtain ⟨z, -, hz⟩ := Finset.exists_mem_eq_sup (univ : Finset Q) univ_nonempty
    (fun q => degE δ u univ q)
  obtain ⟨w, hw, hpw⟩ := hsc.short p z
  let N0 := univ.filter (fun y => y ≠ z ∧ Mergeable δ u z y)
  have hN0 : N0.card = Mdeg δ u := by unfold Mdeg; rw [hz]; unfold degE; rfl
  let N := N0 ∩ img δ univ w
  have hN : N0.card ≤ N.card + Dl := by
    have hsub : N0 ⊆ N ∪ (univ \ img δ univ w) := by
      intro y hy
      by_cases h : y ∈ img δ univ w
      · exact mem_union_left _ (mem_inter.2 ⟨hy, h⟩)
      · exact mem_union_right _ (mem_sdiff.2 ⟨mem_univ _, h⟩)
    have c1 := card_le_card hsub
    have c2 := card_union_le N (univ \ img δ univ w)
    have c3 : (univ \ img δ univ w).card = defi δ w := by
      rw [card_univ_diff]; rfl
    have := hDl w (hw.trans hl)
    omega
  have hpb := pullback (δ := δ) univ w u p N (by
    intro y hy
    rw [mem_inter, mem_filter] at hy
    rw [hpw]
    exact ⟨hy.2, hy.1.2.1, hy.1.2.2⟩)
  have hmono := degE_mono (δ := δ) (show w.length + u ≤ u + l by omega) univ p
  omega

open Classical in
/-- (ii) a point of W_l has few E_{u+2l}-neighbours in S. -/
lemma S_nbrs (hsc : StronglyConnected δ) [Nonempty Q] {S : Finset Q} {u l V Dl : ℕ}
    (hS : ∀ w : List α, w.length ≤ V → (img δ S w).card = S.card) (hV : u + 2 * l ≤ V)
    (hl : Fintype.card Q - 1 ≤ l) (hDl : ∀ w : List α, w.length ≤ l → defi δ w ≤ Dl)
    {y : Q} (hy : y ∈ Wset δ S l) :
    (S.filter (fun x => x ≠ y ∧ Mergeable δ (u + 2 * l) y x)).card + Mdeg δ u ≤
      Mdeg δ (u + 2 * l) + 2 * Dl := by
  classical
  simp only [Wset, mem_filter, mem_univ, true_and] at hy
  obtain ⟨x0, hx0, hx0y, w, hw, hwe⟩ := hy
  set z' := run δ y w with hz'
  have hdeg := all_deg (δ := δ) hsc (u := u) hl hDl z'
  let N0 := univ.filter (fun y' => y' ≠ z' ∧ Mergeable δ (u + l) z' y')
  have hN0 : N0.card = degE δ (u + l) univ z' := by unfold degE; rfl
  let N := N0 ∩ img δ univ w
  have hN : N0.card ≤ N.card + Dl := by
    have hsub : N0 ⊆ N ∪ (univ \ img δ univ w) := by
      intro y' hy'
      by_cases h : y' ∈ img δ univ w
      · exact mem_union_left _ (mem_inter.2 ⟨hy', h⟩)
      · exact mem_union_right _ (mem_sdiff.2 ⟨mem_univ _, h⟩)
    have c1 := card_le_card hsub
    have c2 := card_union_le N (univ \ img δ univ w)
    have c3 : (univ \ img δ univ w).card = defi δ w := by rw [card_univ_diff]; rfl
    have := hDl w hw
    omega
  -- preimages of N
  have hpre : ∀ y'' ∈ N, ∃ q : Q, run δ q w = y'' := by
    intro y'' hy''
    obtain ⟨q, -, hq⟩ := mem_img.1 (mem_inter.1 hy'').2
    exact ⟨q, hq⟩
  choose! qf hqf using hpre
  have hinj : Set.InjOn qf N := by
    intro a ha b hb h
    rw [← hqf a ha, ← hqf b hb, h]
  let Cm := N.image qf
  have hCm : Cm.card = N.card := card_image_of_injOn hinj
  -- the common neighbours are outside S and are neighbours of y
  have hCmS : Disjoint Cm (S.filter (fun x => x ≠ y ∧ Mergeable δ (u + 2 * l) y x)) := by
    rw [disjoint_left]
    intro q hq hqS
    obtain ⟨y'', hy'', rfl⟩ := mem_image.1 hq
    rw [mem_filter] at hqS
    have hy''N := hy''
    rw [mem_inter, mem_filter] at hy''N
    obtain ⟨w', hw', hw'e⟩ := hy''N.1.2.2
    have hne : x0 ≠ qf y'' := by
      intro h
      apply hy''N.1.2.1
      rw [← hqf y'' hy'', ← h, hwe]
    have hlt := card_img_lt_of_ne (δ := δ) (w := w ++ w') hx0 hqS.1 hne (by
      rw [run_append, run_append, hwe, hqf y'' hy'']
      exact hw'e)
    have := hS (w ++ w') (by simp only [List.length_append]; omega)
    omega
  have hCmN : Cm ∪ S.filter (fun x => x ≠ y ∧ Mergeable δ (u + 2 * l) y x) ⊆
      univ.filter (fun q => q ≠ y ∧ Mergeable δ (u + 2 * l) y q) := by
    intro q hq
    rw [mem_filter]
    refine ⟨mem_univ _, ?_⟩
    rcases mem_union.1 hq with hq | hq
    · obtain ⟨y'', hy'', rfl⟩ := mem_image.1 hq
      have hy''N := hy''
      rw [mem_inter, mem_filter] at hy''N
      obtain ⟨w', hw', hw'e⟩ := hy''N.1.2.2
      refine ⟨?_, ⟨w ++ w', by simp only [List.length_append]; omega, ?_⟩⟩
      · intro h
        apply hy''N.1.2.1
        rw [← hqf y'' hy'', h]
      · rw [run_append, run_append, hqf y'' hy'']
        exact hw'e
    · exact (mem_filter.1 hq).2
  have h1 := card_le_card hCmN
  rw [card_union_of_disjoint hCmS] at h1
  have h2 : (univ.filter (fun q => q ≠ y ∧ Mergeable δ (u + 2 * l) y q)).card ≤ Mdeg δ (u + 2 * l) := by
    have := degE_le_Mdeg (δ := δ) (u + 2 * l) y
    unfold degE at this
    convert this
  have h3 := Mdeg_mono (δ := δ) (show u ≤ u + l by omega)
  omega

open Classical in
/-- The single step of Section 2.1:
|S| (M(u) - D(l)) ≤ n (M(u+2l) - M(u) + 2 D(l)) + M(u+2l) |W_{u+2l} \ W_l|. -/
theorem step21 (hsc : StronglyConnected δ) [Nonempty Q] {S : Finset Q} {u l V Dl : ℕ}
    (hS : ∀ w : List α, w.length ≤ V → (img δ S w).card = S.card) (hV : u + 2 * l ≤ V)
    (hl : Fintype.card Q - 1 ≤ l) (hDl : ∀ w : List α, w.length ≤ l → defi δ w ≤ Dl) :
    S.card * Mdeg δ u ≤ S.card * Dl +
      Fintype.card Q * (Mdeg δ (u + 2 * l) + 2 * Dl - Mdeg δ u) +
      Mdeg δ (u + 2 * l) * (Wset δ S (u + 2 * l) \ Wset δ S l).card := by
  classical
  let r : Q → Q → Prop := fun x y => y ≠ x ∧ Mergeable δ (u + 2 * l) x y
  have hr : ∀ x y, r x y → r y x := fun x y h => ⟨Ne.symm h.1, h.2.symm⟩
  have hlow : S.card * Mdeg δ u ≤ S.card * Dl + ∑ x ∈ S, (univ.filter (r x)).card := by
    have key : ∀ x ∈ S, Mdeg δ u ≤ Dl + (univ.filter (r x)).card := by
      intro x _
      have h1 := all_deg hsc (u := u) hl hDl x
      have h2 := degE_mono (δ := δ) (show u + l ≤ u + 2 * l by omega) univ x
      have h3 : degE δ (u + 2 * l) univ x = (univ.filter (r x)).card := by
        unfold degE; rfl
      omega
    calc S.card * Mdeg δ u = ∑ x ∈ S, Mdeg δ u := by simp
      _ ≤ ∑ x ∈ S, (Dl + (univ.filter (r x)).card) := sum_le_sum key
      _ = S.card * Dl + ∑ x ∈ S, (univ.filter (r x)).card := by rw [sum_add_distrib]; simp
  have hdc := sum_card_filter_symm r hr S univ
  have hzero : ∀ y ∈ (univ : Finset Q), y ∉ Wset δ S (u + 2 * l) → (S.filter (r y)).card = 0 := by
    intro y _ hy
    rw [card_eq_zero, filter_eq_empty_iff]
    intro x hx hrx
    apply hy
    simp only [Wset, mem_filter, mem_univ, true_and]
    exact ⟨x, hx, hrx.1, hrx.2.symm⟩
  have hsum1 : ∑ y ∈ (univ : Finset Q), (S.filter (r y)).card =
      ∑ y ∈ Wset δ S (u + 2 * l), (S.filter (r y)).card :=
    (sum_subset (subset_univ _) hzero).symm
  have hWsub : Wset δ S l ⊆ Wset δ S (u + 2 * l) := Wset_mono S (by omega)
  have hsum2 := sum_sdiff (f := fun y => (S.filter (r y)).card) hWsub
  have hA : ∑ y ∈ Wset δ S l, (S.filter (r y)).card ≤
      (Wset δ S l).card * (Mdeg δ (u + 2 * l) + 2 * Dl - Mdeg δ u) := by
    calc ∑ y ∈ Wset δ S l, (S.filter (r y)).card ≤
          ∑ y ∈ Wset δ S l, (Mdeg δ (u + 2 * l) + 2 * Dl - Mdeg δ u) := by
          apply sum_le_sum
          intro y hy
          have := S_nbrs hsc hS hV hl hDl hy
          have e : S.filter (r y) = S.filter (fun x => x ≠ y ∧ Mergeable δ (u + 2 * l) y x) := rfl
          rw [e]
          omega
      _ = _ := by simp
  have hB : ∑ y ∈ Wset δ S (u + 2 * l) \ Wset δ S l, (S.filter (r y)).card ≤
      (Wset δ S (u + 2 * l) \ Wset δ S l).card * Mdeg δ (u + 2 * l) := by
    calc _ ≤ ∑ y ∈ Wset δ S (u + 2 * l) \ Wset δ S l, Mdeg δ (u + 2 * l) := by
          apply sum_le_sum
          intro y _
          have h1 := degE_le_Mdeg (δ := δ) (u + 2 * l) y
          have h2 : (S.filter (r y)).card ≤ degE δ (u + 2 * l) univ y := by
            unfold degE
            apply card_le_card
            intro x hx
            rw [mem_filter] at hx ⊢
            exact ⟨mem_univ _, hx.2⟩
          omega
      _ = _ := by simp
  have hWl : (Wset δ S l).card ≤ Fintype.card Q := card_le_univ _
  have hC : (Wset δ S l).card * (Mdeg δ (u + 2 * l) + 2 * Dl - Mdeg δ u) ≤
      Fintype.card Q * (Mdeg δ (u + 2 * l) + 2 * Dl - Mdeg δ u) := Nat.mul_le_mul_right _ hWl
  rw [mul_comm (Wset δ S (u + 2 * l) \ Wset δ S l).card] at hB
  omega

/-- E_a has at least a edges when a is below the compression time of a set S. -/
lemma edges_Mdeg (hsync : Synchronizing δ) [Nonempty Q] {S : Finset Q} (hk : 2 ≤ S.card) {V a : ℕ}
    (hS : ∀ w : List α, w.length ≤ V → (img δ S w).card = S.card) (ha : a ≤ V) :
    2 * a ≤ Fintype.card Q * Mdeg δ a := by
  classical
  have hcomp : ∃ w : List α, (img δ S w).card < S.card := by
    obtain ⟨w0, hw0⟩ := hsync
    obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.1 (by omega : 1 < S.card)
    exact ⟨w0, card_img_lt_of_ne hp hq hpq (hw0 p q)⟩
  obtain ⟨τ, -, ⟨w1, hw1l, hw1⟩, ⟨C⟩⟩ := exists_chain δ S hcomp
  have hτ : a ≤ τ := by
    by_contra h
    push Not at h
    have := hS w1 (by omega)
    omega
  have h1 := C.two_mul_le_pairsE a hτ
  have h2 := card_pairsE_le (δ := δ) a univ (Mdeg δ a) (fun y _ => degE_le_Mdeg a y)
  rw [card_univ] at h2
  omega

end Cerny
