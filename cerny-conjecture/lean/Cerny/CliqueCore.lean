import Cerny.Clique

/-!
# Section 3: the clique intersection argument (finitary core)
-/

open Finset

namespace Cerny

variable {Q α : Type*} [Fintype Q] [DecidableEq Q]

namespace Setup

variable {δ : Q → α → Q} (Su : Setup δ)

/-- Images of a slow clique under short products of return maps stay slow cliques. -/
lemma clique_img {T J : ℕ} {H : Finset Q} (hHR : H ⊆ Su.R) (hH : IsFClique δ (T + J * Su.B) H)
    {g : List α} (hg : g ∈ Su.RetSeq J) :
    img δ H g ⊆ Su.R ∧ (img δ H g).card = H.card ∧ IsFClique δ T (img δ H g) := by
  have hlen := Su.RetSeq_length hg
  refine ⟨Su.RetSeq_img_sub hg hHR, ?_, ?_⟩
  · rw [card_img_eq_iff]
    intro p hp q hq he
    by_contra hpq
    exact hH p hp q hq hpq ⟨g, by omega, he⟩
  · intro x hx y hy hxy hm
    obtain ⟨p, hp, rfl⟩ := mem_img.1 hx
    obtain ⟨q, hq, rfl⟩ := mem_img.1 hy
    obtain ⟨w, hw, he⟩ := hm
    have hpq : p ≠ q := by rintro rfl; exact hxy rfl
    exact hH p hp q hq hpq ⟨g ++ w, by simp only [List.length_append]; omega,
      by rw [run_append, run_append]; exact he⟩

/-! ### Admissible families and the numbers b_j -/

/-- Families of at most 2^j cliques H g (g a product of at most j return maps)
with nonempty intersection. -/
def Fam (H : Finset Q) (j : ℕ) : Set (Finset (Finset Q)) :=
  {𝒜 | 𝒜.Nonempty ∧ 𝒜.card ≤ 2 ^ j ∧ (∀ A ∈ 𝒜, ∃ g ∈ Su.RetSeq j, A = img δ H g) ∧
    (𝒜.inf id).Nonempty}

/-- b_j: the least size of such an intersection. -/
noncomputable def bval (H : Finset Q) (j : ℕ) : ℕ :=
  sInf {s | ∃ 𝒜 ∈ Su.Fam H j, (𝒜.inf id).card = s}

variable {H : Finset Q}

lemma single_mem_Fam (hH : H.Nonempty) (j : ℕ) : ({H} : Finset (Finset Q)) ∈ Su.Fam H j := by
  refine ⟨singleton_nonempty _, ?_, ?_, ?_⟩
  · simp only [card_singleton]; exact Nat.one_le_two_pow
  · intro A hA
    rw [mem_singleton] at hA
    exact ⟨[], Su.nil_mem_RetSeq j, by rw [hA, img_nil]⟩
  · simpa using hH

lemma bval_le {j : ℕ} {𝒜 : Finset (Finset Q)} (h : 𝒜 ∈ Su.Fam H j) :
    Su.bval H j ≤ (𝒜.inf id).card := Nat.sInf_le ⟨𝒜, h, rfl⟩

lemma bval_spec (hH : H.Nonempty) (j : ℕ) :
    ∃ 𝒜 ∈ Su.Fam H j, (𝒜.inf id).card = Su.bval H j :=
  Nat.sInf_mem (s := {s | ∃ 𝒜 ∈ Su.Fam H j, (𝒜.inf id).card = s})
    ⟨_, {H}, Su.single_mem_Fam hH j, rfl⟩

lemma Fam_mono {i j : ℕ} (h : i ≤ j) : Su.Fam H i ⊆ Su.Fam H j := by
  rintro 𝒜 ⟨h1, h2, h3, h4⟩
  refine ⟨h1, h2.trans (Nat.pow_le_pow_right (by norm_num) h), ?_, h4⟩
  intro A hA
  obtain ⟨g, hg, rfl⟩ := h3 A hA
  exact ⟨g, Su.RetSeq_mono h hg, rfl⟩

lemma bval_anti (hH : H.Nonempty) {i j : ℕ} (h : i ≤ j) : Su.bval H j ≤ Su.bval H i := by
  obtain ⟨𝒜, h𝒜, he⟩ := Su.bval_spec hH i
  rw [← he]
  exact Su.bval_le (Su.Fam_mono h h𝒜)

lemma bval_le_card (hH : H.Nonempty) (j : ℕ) : Su.bval H j ≤ H.card := by
  have := Su.bval_le (Su.single_mem_Fam hH j)
  simpa using this

/-- Hajnal's inequality gives the lower bound for b_J. -/
lemma bval_lower (hH : H.Nonempty) (hHR : H ⊆ Su.R) {T J d M : ℕ}
    (hHcl : IsFClique δ (T + J * Su.B) H)
    (hω : ∀ X : Finset Q, X ⊆ Su.R → IsFClique δ T X → X.card ≤ H.card + d)
    (hM : ∀ x ∈ Su.R, (NF δ T Su.R x).card ≤ M) :
    2 * H.card ≤ Su.bval H J + M + 2 ^ J * d := by
  classical
  obtain ⟨𝒜, ⟨hne, hcard, hform, hinter⟩, he⟩ := Su.bval_spec hH J
  have hcl : ∀ A ∈ 𝒜, A ⊆ Su.R ∧ (∀ x ∈ A, ∀ y ∈ A, x ≠ y → ¬ Mergeable δ T x y) ∧
      A.card = H.card := by
    intro A hA
    obtain ⟨g, hg, rfl⟩ := hform A hA
    obtain ⟨h1, h2, h3⟩ := Su.clique_img hHR hHcl hg
    exact ⟨h1, h3, h2⟩
  have hj := hajnal (fun x y => ¬ Mergeable δ T x y)
    (fun x y h hm => h hm.symm) Su.R H.card d hω 𝒜 hne hcl
  rw [Finset.inf'_eq_inf] at hj
  -- the union lies in a closed neighbourhood
  obtain ⟨x, hx⟩ := hinter
  have hxA : ∀ A ∈ 𝒜, x ∈ A := fun A hA => (Finset.inf_le hA : 𝒜.inf id ≤ id A) hx
  obtain ⟨A0, hA0⟩ := hne
  have hxR : x ∈ Su.R := (hcl A0 hA0).1 (hxA A0 hA0)
  have hsup : 𝒜.sup id ⊆ NF δ T Su.R x := by
    intro y hy
    rw [Finset.mem_sup] at hy
    obtain ⟨A, hA, hyA⟩ := hy
    rw [mem_NF]
    refine ⟨(hcl A hA).1 hyA, ?_⟩
    by_cases hyx : y = x
    · exact Or.inl hyx
    · exact Or.inr ((hcl A hA).2.1 x (hxA A hA) y hyA (Ne.symm hyx))
  have h1 := card_le_card hsup
  have h2 := hM x hxR
  have h3 : (𝒜.card - 1) * d ≤ 2 ^ J * d := Nat.mul_le_mul_right _ (by omega)
  rw [he] at hj
  omega

/-- Choose j with b_j - b_{j+2} small. -/
lemma exists_j (hH : H.Nonempty) (J : ℕ) (hJ : 2 ≤ J) :
    ∃ j, j + 2 ≤ J ∧ (J - 1) * (Su.bval H j - Su.bval H (j + 2)) ≤ 2 * H.card := by
  obtain ⟨i, hi, hdrop⟩ := exists_small_drop (fun i => Su.bval H i + Su.bval H (i + 1))
    (fun i => by
      have h1 : Su.bval H (i + 1) ≤ Su.bval H i := Su.bval_anti hH (by omega)
      have h2 : Su.bval H (i + 1 + 1) ≤ Su.bval H (i + 1) := Su.bval_anti hH (by omega)
      omega)
    (J - 1) (2 * H.card) (by omega)
    (by
      have h1 : Su.bval H 0 ≤ H.card := Su.bval_le_card hH 0
      have h2 : Su.bval H (0 + 1) ≤ H.card := Su.bval_le_card hH (0 + 1)
      omega)
  refine ⟨i, by omega, ?_⟩
  have e2 : Su.bval H (i + 1 + 1) = Su.bval H (i + 2) := rfl
  have e : Su.bval H i + Su.bval H (i + 1) - (Su.bval H (i + 1) + Su.bval H (i + 1 + 1)) =
      Su.bval H i - Su.bval H (i + 2) := by omega
  simpa only [e] using hdrop


/-- Double counting of closed neighbourhoods. -/
lemma sum_card_NF_inter (a : ℕ) {A : Finset Q} (hAR : A ⊆ Su.R) :
    ∑ y ∈ Su.R, (NF δ a Su.R y ∩ A).card = ∑ x ∈ A, (NF δ a Su.R x).card := by
  classical
  have h1 : ∀ y, (NF δ a Su.R y ∩ A).card = ∑ x ∈ A, if x ∈ NF δ a Su.R y then 1 else 0 := by
    intro y
    rw [← Finset.card_filter, inter_comm, ← Finset.filter_mem_eq_inter]
  simp_rw [h1]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x hx
  rw [← Finset.card_filter]
  congr 1
  ext y
  simp only [mem_filter, mem_NF]
  constructor
  · rintro ⟨hy, -, h⟩
    refine ⟨hy, ?_⟩
    rcases h with h | h
    · exact Or.inl h.symm
    · exact Or.inr (fun hm => h hm.symm)
  · rintro ⟨hy, h⟩
    refine ⟨hy, hAR hx, ?_⟩
    rcases h with h | h
    · exact Or.inl h.symm
    · exact Or.inr (fun hm => h hm.symm)

/-- The block argument of Section 3: under the numeric conditions, contradiction. -/
theorem block_contra (hsc : StronglyConnected δ) (hsync : Synchronizing δ)
    {T J M : ℕ} (hHR : H ⊆ Su.R) (hHcl : IsFClique δ (T + J * Su.B) H)
    (hM : ∀ x ∈ Su.R, (NF δ T Su.R x).card ≤ M)
    {j : ℕ} (hj : j + 2 ≤ J) (hH : H.Nonempty)
    (hE1 : 4 * Su.e ≤ Su.bval H (j + 2))
    (hE1' : Su.bval H j < 2 * (Su.bval H (j + 2) - 4 * Su.e))
    (hE2 : 5 * Su.e < Su.bval H (j + 2))
    (hE3 : Su.bval H j * M < Su.m * (Su.bval H (j + 2) - 4 * Su.e)) : False := by
  classical
  obtain ⟨𝒜, ⟨hne, hcard, hform, hinter⟩, he⟩ := Su.bval_spec hH j
  set A := 𝒜.inf id with hAdef
  have hAX : ∀ X ∈ 𝒜, A ⊆ X := fun X hX => (Finset.inf_le hX : 𝒜.inf id ≤ id X)
  have hJj : ∀ {g : List α}, g ∈ Su.RetSeq j → g ∈ Su.RetSeq J :=
    fun hg => Su.RetSeq_mono (by omega) hg
  have hXR : ∀ X ∈ 𝒜, X ⊆ Su.R := by
    intro X hX
    obtain ⟨g, hg, rfl⟩ := hform X hX
    exact (Su.clique_img hHR hHcl (hJj hg)).1
  obtain ⟨X0, hX0⟩ := hne
  obtain ⟨g0, hg0, hX0e⟩ := hform X0 hX0
  have hAR : A ⊆ Su.R := (hAX X0 hX0).trans (hXR X0 hX0)
  have hR2 : ∀ {g : List α}, g ∈ Su.RetSeq 2 → ∀ {g1 : List α}, g1 ∈ Su.RetSeq j →
      g1 ++ g ∈ Su.RetSeq J := by
    intro g hg g1 hg1
    exact Su.RetSeq_mono (by omega) (Su.RetSeq_append hg1 hg)
  let U : List α → Finset Q := fun g => img δ A g
  let I : List α → Finset Q := fun g => (𝒜.image (fun X => img δ X g)).inf id
  have mem_I : ∀ g y, y ∈ I g ↔ ∀ X ∈ 𝒜, y ∈ img δ X g := by
    intro g y
    simp only [I, Finset.mem_inf, Finset.mem_image, id]
    constructor
    · intro h X hX; exact h _ ⟨X, hX, rfl⟩
    · rintro h _ ⟨X, hX, rfl⟩; exact h X hX
  -- (D1) sizes
  have hU_card : ∀ {g : List α}, g ∈ Su.RetSeq 2 → (U g).card = A.card := by
    intro g hg
    have h1 := (Su.clique_img hHR hHcl (hR2 hg hg0)).2.1
    have h2 := (Su.clique_img hHR hHcl (hJj hg0)).2.1
    rw [img_append, ← hX0e] at h1
    rw [← hX0e] at h2
    have hinj : ∀ p ∈ X0, ∀ q ∈ X0, run δ p g = run δ q g → p = q :=
      card_img_eq_iff.1 (h1.trans h2.symm)
    exact card_img_eq_iff.2 (fun p hp q hq e => hinj p (hAX X0 hX0 hp) q (hAX X0 hX0 hq) e)
  -- (D4) cliques
  have hU_cl : ∀ {g : List α}, g ∈ Su.RetSeq 2 → U g ⊆ Su.R ∧ IsFClique δ T (U g) := by
    intro g hg
    obtain ⟨h1, -, h3⟩ := Su.clique_img hHR hHcl (hR2 hg hg0)
    have hsub : U g ⊆ img δ H (g0 ++ g) := by
      rw [img_append, ← hX0e]; exact img_mono (hAX X0 hX0) g
    exact ⟨hsub.trans h1, h3.subset hsub⟩
  -- (D2)
  have hUI : ∀ g, U g ⊆ I g := by
    intro g y hy
    rw [mem_I]
    intro X hX
    exact img_mono (hAX X hX) g hy
  -- (D3)
  have hIU : ∀ {g : List α}, g ∈ Su.RetSeq 2 → (I g \ U g).card ≤ 2 * Su.e := by
    intro g hg
    apply Su.RetSeq_multi hg
    intro y hy
    rw [mem_sdiff, mem_I] at hy
    obtain ⟨x0, hx0, hx0y⟩ := mem_img.1 (hy.1 X0 hX0)
    by_contra hno
    push Not at hno
    apply hy.2
    have hx0A : x0 ∈ A := by
      rw [hAdef, Finset.mem_inf]
      intro X hX
      obtain ⟨x, hx, hxy⟩ := mem_img.1 (hy.1 X hX)
      by_cases hxx : x = x0
      · exact hxx ▸ hx
      · exact absurd hx0y (by
          intro h
          exact hno x0 (hXR X0 hX0 hx0) x (hXR X hX hx) (Ne.symm hxx) h hxy |> fun h' => h'.elim)
    exact mem_img.2 ⟨x0, hx0A, hx0y⟩
  -- (D5) intersections of the U g are large
  have hD5 : ∀ {g g' : List α}, g ∈ Su.RetSeq 2 → g' ∈ Su.RetSeq 2 → (U g ∩ U g').Nonempty →
      Su.bval H (j + 2) ≤ (U g ∩ U g').card + 4 * Su.e := by
    intro g g' hg hg' hne'
    set 𝒜'' := 𝒜.image (fun X => img δ X g) ∪ 𝒜.image (fun X => img δ X g') with h𝒜''
    have hinf : 𝒜''.inf id = I g ∩ I g' := by
      rw [h𝒜'', Finset.inf_union, Finset.inf_eq_inter]
    have hmem : 𝒜'' ∈ Su.Fam H (j + 2) := by
      refine ⟨⟨img δ X0 g, mem_union_left _ (mem_image_of_mem _ hX0)⟩, ?_, ?_, ?_⟩
      · have h4 : 2 ^ (j + 2) = 4 * 2 ^ j := by ring
        calc 𝒜''.card ≤ (𝒜.image (fun X => img δ X g)).card +
              (𝒜.image (fun X => img δ X g')).card := card_union_le _ _
          _ ≤ 𝒜.card + 𝒜.card := add_le_add card_image_le card_image_le
          _ ≤ 2 ^ (j + 2) := by rw [h4]; linarith
      · intro B hB
        rcases mem_union.1 hB with hB | hB
        · obtain ⟨X, hX, rfl⟩ := mem_image.1 hB
          obtain ⟨g1, hg1, rfl⟩ := hform X hX
          exact ⟨g1 ++ g, Su.RetSeq_append hg1 hg, by rw [img_append]⟩
        · obtain ⟨X, hX, rfl⟩ := mem_image.1 hB
          obtain ⟨g1, hg1, rfl⟩ := hform X hX
          exact ⟨g1 ++ g', Su.RetSeq_append hg1 hg', by rw [img_append]⟩
      · rw [hinf]
        exact hne'.mono (inter_subset_inter (hUI g) (hUI g'))
    have h1 := Su.bval_le hmem
    rw [hinf] at h1
    have hsub : I g ∩ I g' ⊆ (U g ∩ U g') ∪ ((I g \ U g) ∪ (I g' \ U g')) := by
      intro y hy
      rw [mem_inter] at hy
      by_cases h1 : y ∈ U g
      · by_cases h2 : y ∈ U g'
        · exact mem_union_left _ (mem_inter.2 ⟨h1, h2⟩)
        · exact mem_union_right _ (mem_union_right _ (mem_sdiff.2 ⟨hy.2, h2⟩))
      · exact mem_union_right _ (mem_union_left _ (mem_sdiff.2 ⟨hy.1, h1⟩))
    have h2 := card_le_card hsub
    have h3 := card_union_le (U g ∩ U g') ((I g \ U g) ∪ (I g' \ U g'))
    have h4 := card_union_le (I g \ U g) (I g' \ U g')
    have h5 := hIU hg
    have h6 := hIU hg'
    omega
  have hA_card : A.card = Su.bval H j := he
  have hR12 : ∀ {g : List α}, g ∈ Su.RetSeq 1 → g ∈ Su.RetSeq 2 :=
    fun hg => Su.RetSeq_mono (by norm_num) hg
  have inter_trans : ∀ {g1 g2 g3 : List α}, g1 ∈ Su.RetSeq 2 → g2 ∈ Su.RetSeq 2 →
      g3 ∈ Su.RetSeq 2 → (U g1 ∩ U g2).Nonempty → (U g2 ∩ U g3).Nonempty →
      (U g1 ∩ U g3).Nonempty := by
    intro g1 g2 g3 h1 h2 h3 n12 n23
    by_contra hn
    have hd : Disjoint (U g1 ∩ U g2) (U g2 ∩ U g3) := by
      rw [disjoint_left]
      intro y hy hy'
      exact hn ⟨y, mem_inter.2 ⟨(mem_inter.1 hy).1, (mem_inter.1 hy').2⟩⟩
    have hsub : (U g1 ∩ U g2) ∪ (U g2 ∩ U g3) ⊆ U g2 :=
      union_subset inter_subset_right inter_subset_left
    have c1 := card_le_card hsub
    rw [card_union_of_disjoint hd, hU_card h2, hA_card] at c1
    have d1 := hD5 h1 h2 n12
    have d2 := hD5 h2 h3 n23
    omega
  have hA_ne : A.Nonempty := by
    rw [← card_pos, hA_card]
    have := Su.bval_anti hH (show j ≤ j + 2 by omega)
    omega
  have cover : ∀ y ∈ Su.R, ∃ g ∈ Su.RetSeq 1, y ∈ U g := by
    intro y hy
    obtain ⟨x, hx⟩ := hA_ne
    obtain ⟨u, hu, hxy⟩ := Su.ret_trans hsc x y hy
    exact ⟨u ++ Su.v, Su.ret_mem_RetSeq hu, mem_img.2 ⟨x, hx, hxy⟩⟩
  let rel : Q → Q → Prop := fun x y => ∃ g1 ∈ Su.RetSeq 1, ∃ g2 ∈ Su.RetSeq 1,
    x ∈ U g1 ∧ y ∈ U g2 ∧ (U g1 ∩ U g2).Nonempty
  have hU_nil : U [] = A := img_nil A
  by_cases hall : ∀ x ∈ Su.R, ∀ y ∈ Su.R, rel x y
  · -- a single block
    obtain ⟨x0, hx0⟩ := hA_ne
    have hy : ∀ y ∈ Su.R, Su.bval H (j + 2) - 4 * Su.e ≤ (NF δ T Su.R y ∩ A).card := by
      intro y hy
      obtain ⟨g1, hg1, g2, hg2, hy1, hx2, n12⟩ := hall y hy x0 (hAR hx0)
      have n2A : (U g2 ∩ U []).Nonempty := ⟨x0, mem_inter.2 ⟨hx2, by rw [hU_nil]; exact hx0⟩⟩
      have n1A := inter_trans (hR12 hg1) (hR12 hg2) (Su.nil_mem_RetSeq 2) n12 n2A
      have d := hD5 (hR12 hg1) (Su.nil_mem_RetSeq 2) n1A
      rw [hU_nil] at d
      have hsub : U g1 ∩ A ⊆ NF δ T Su.R y ∩ A :=
        inter_subset_inter ((hU_cl (hR12 hg1)).2.subset_NF (hU_cl (hR12 hg1)).1 hy1) le_rfl
      have := card_le_card hsub
      omega
    have hsum1 : Su.m * (Su.bval H (j + 2) - 4 * Su.e) ≤ ∑ y ∈ Su.R, (NF δ T Su.R y ∩ A).card := by
      calc Su.m * (Su.bval H (j + 2) - 4 * Su.e) = ∑ y ∈ Su.R, (Su.bval H (j + 2) - 4 * Su.e) := by
            simp [m, mul_comm]
        _ ≤ _ := sum_le_sum hy
    have hsum2 : ∑ x ∈ A, (NF δ T Su.R x).card ≤ A.card * M := by
      calc _ ≤ ∑ x ∈ A, M := sum_le_sum (fun x hx => hM x (hAR hx))
        _ = A.card * M := by simp
    rw [Su.sum_card_NF_inter T hAR] at hsum1
    rw [hA_card] at hsum2
    linarith
  · -- at least two blocks: contradiction with Section 2
    push Not at hall
    obtain ⟨x1, hx1, y1, hy1, hxy1⟩ := hall
    apply Su.no_perm_partition hsc hsync rel
    · intro x hx
      obtain ⟨g, hg, hxg⟩ := cover x hx
      exact ⟨g, hg, g, hg, hxg, hxg, ⟨x, mem_inter.2 ⟨hxg, hxg⟩⟩⟩
    · rintro x _ y _ ⟨g1, hg1, g2, hg2, h1, h2, n⟩
      exact ⟨g2, hg2, g1, hg1, h2, h1, by rwa [inter_comm]⟩
    · rintro x _ y _ z _ ⟨g1, hg1, g2, hg2, h1, h2, n12⟩ ⟨g3, hg3, g4, hg4, h3, h4, n34⟩
      have n23 : (U g2 ∩ U g3).Nonempty := ⟨y, mem_inter.2 ⟨h2, h3⟩⟩
      have n13 := inter_trans (hR12 hg1) (hR12 hg2) (hR12 hg3) n12 n23
      have n14 := inter_trans (hR12 hg1) (hR12 hg3) (hR12 hg4) n13 n34
      exact ⟨g1, hg1, g4, hg4, h1, h4, n14⟩
    · exact ⟨x1, hx1, y1, hy1, hxy1⟩
    · intro u hu x hx y hy
      have hf1 : u ++ Su.v ∈ Su.RetSeq 1 := Su.ret_mem_RetSeq hu
      have hUf : ∀ g, U (g ++ (u ++ Su.v)) = img δ (U g) (u ++ Su.v) :=
        fun g => img_append A g (u ++ Su.v)
      constructor
      · rintro ⟨g1, hg1, g2, hg2, h1, h2, ⟨z, hz⟩⟩
        have hg1f := Su.RetSeq_append hg1 hf1
        have hg2f := Su.RetSeq_append hg2 hf1
        have hxf : run δ x (u ++ Su.v) ∈ U (g1 ++ (u ++ Su.v)) := by
          rw [hUf]; exact run_mem_img h1 _
        have hyf : run δ y (u ++ Su.v) ∈ U (g2 ++ (u ++ Su.v)) := by
          rw [hUf]; exact run_mem_img h2 _
        have nf : (U (g1 ++ (u ++ Su.v)) ∩ U (g2 ++ (u ++ Su.v))).Nonempty :=
          ⟨run δ z (u ++ Su.v), mem_inter.2 ⟨by rw [hUf]; exact run_mem_img (mem_inter.1 hz).1 _,
            by rw [hUf]; exact run_mem_img (mem_inter.1 hz).2 _⟩⟩
        obtain ⟨g3, hg3, hx3⟩ := cover _ (Su.run_ret_mem x u)
        obtain ⟨g4, hg4, hy4⟩ := cover _ (Su.run_ret_mem y u)
        have n3 : (U g3 ∩ U (g1 ++ (u ++ Su.v))).Nonempty := ⟨_, mem_inter.2 ⟨hx3, hxf⟩⟩
        have n4 : (U (g2 ++ (u ++ Su.v)) ∩ U g4).Nonempty := ⟨_, mem_inter.2 ⟨hyf, hy4⟩⟩
        have a1 := inter_trans (hR12 hg3) hg1f hg2f n3 nf
        have a2 := inter_trans (hR12 hg3) hg2f (hR12 hg4) a1 n4
        exact ⟨g3, hg3, g4, hg4, hx3, hy4, a2⟩
      · rintro ⟨g3, hg3, g4, hg4, h3, h4, n34⟩
        by_contra hnrel
        obtain ⟨g1, hg1, hx1'⟩ := cover x hx
        obtain ⟨g2, hg2, hy2⟩ := cover y hy
        have hdisj : Disjoint (U g1) (U g2) := by
          rw [Finset.disjoint_iff_inter_eq_empty]
          by_contra hne2
          exact hnrel ⟨g1, hg1, g2, hg2, hx1', hy2, nonempty_iff_ne_empty.2 hne2⟩
        have hg1f := Su.RetSeq_append hg1 hf1
        have hg2f := Su.RetSeq_append hg2 hf1
        have hxf : run δ x (u ++ Su.v) ∈ U (g1 ++ (u ++ Su.v)) := by
          rw [hUf]; exact run_mem_img hx1' _
        have hyf : run δ y (u ++ Su.v) ∈ U (g2 ++ (u ++ Su.v)) := by
          rw [hUf]; exact run_mem_img hy2 _
        have n13 : (U (g1 ++ (u ++ Su.v)) ∩ U g3).Nonempty := ⟨_, mem_inter.2 ⟨hxf, h3⟩⟩
        have n42 : (U g4 ∩ U (g2 ++ (u ++ Su.v))).Nonempty := ⟨_, mem_inter.2 ⟨h4, hyf⟩⟩
        have a1 := inter_trans hg1f (hR12 hg3) (hR12 hg4) n13 n34
        have a2 := inter_trans hg1f (hR12 hg4) hg2f a1 n42
        have d := hD5 hg1f hg2f a2
        rw [hUf, hUf] at d
        have hc := card_inter_img_disjoint (δ := δ) (hU_cl (hR12 hg1)).1 (hU_cl (hR12 hg2)).1
          hdisj (u ++ Su.v)
        have hl := Su.ret_loss u hu
        simp only [m] at hl
        omega


/-! ### Clique numbers of the slow graphs on R and the top-level argument -/

/-- Clique number of the slow graph F_a restricted to R. -/
noncomputable def omegaR (a : ℕ) : ℕ := by
  classical
  exact ((Su.R.powerset).filter (fun X => IsFClique δ a X)).sup card

lemma le_omegaR {a : ℕ} {X : Finset Q} (hXR : X ⊆ Su.R) (hX : IsFClique δ a X) :
    X.card ≤ Su.omegaR a := by
  classical
  unfold omegaR
  exact Finset.le_sup (f := card) (mem_filter.2 ⟨mem_powerset.2 hXR, hX⟩)

lemma exists_omegaR (a : ℕ) : ∃ X, X ⊆ Su.R ∧ IsFClique δ a X ∧ X.card = Su.omegaR a := by
  classical
  unfold omegaR
  obtain ⟨X, hX, he⟩ := Finset.exists_mem_eq_sup
    ((Su.R.powerset).filter (fun X => IsFClique δ a X))
    ⟨∅, mem_filter.2 ⟨empty_mem_powerset _, fun x hx => by simp at hx⟩⟩ card
  rw [mem_filter, mem_powerset] at hX
  exact ⟨X, hX.1, hX.2, he.symm⟩

lemma omegaR_anti {a b : ℕ} (h : a ≤ b) : Su.omegaR b ≤ Su.omegaR a := by
  obtain ⟨X, hXR, hX, he⟩ := Su.exists_omegaR b
  rw [← he]
  exact Su.le_omegaR hXR (hX.anti h)

lemma omegaR_le_m (a : ℕ) : Su.omegaR a ≤ Su.m := by
  obtain ⟨X, hXR, -, he⟩ := Su.exists_omegaR a
  rw [← he]; exact card_le_card hXR

/-- The clique intersection argument of Section 3, finitary form: a uniform bound M on the
closed slow neighbourhoods in R (for all thresholds a ≥ T0) is impossible when the
numeric conditions hold. -/
theorem clique_core (hsc : StronglyConnected δ) (hsync : Synchronizing δ) (S : Finset Q)
    (t' T0 J Nint M : ℕ)
    (hS : ∀ w : List α, w.length ≤ t' → (img δ S w).card = S.card)
    (hroom : T0 + Nint * (J * Su.B) + Su.L ≤ t') (hNint : 1 ≤ Nint) (hJ : 2 ≤ J)
    (hM : ∀ a, T0 ≤ a → ∀ x ∈ Su.R, (NF δ a Su.R x).card ≤ M)
    (hC1 : 8 * (Su.e : ℝ) + 2 * (Fintype.card Q : ℝ) / ((J : ℝ) - 1) <
      2 * (S.card : ℝ) - M - 2 ^ J * (Fintype.card Q : ℝ) / Nint)
    (hC3 : 4 * (Su.e : ℝ) * Su.m + 2 * (Fintype.card Q : ℝ) / ((J : ℝ) - 1) * M <
      (2 * (S.card : ℝ) - M - 2 ^ J * (Fintype.card Q : ℝ) / Nint) * ((Su.m : ℝ) - M)) :
    False := by
  classical
  set nR : ℝ := (Fintype.card Q : ℝ) with hnR
  have hJ1 : (1 : ℝ) ≤ (J : ℝ) - 1 := by
    have : (2 : ℝ) ≤ J := by exact_mod_cast hJ
    linarith
  have hNintR : (1 : ℝ) ≤ Nint := by exact_mod_cast hNint
  have hnR0 : 0 ≤ nR := Nat.cast_nonneg _
  have hX0 : 0 ≤ 2 * nR / ((J : ℝ) - 1) := by positivity
  have hY0 : 0 ≤ 2 ^ J * nR / (Nint : ℝ) := by positivity
  -- S is nonempty
  have hSpos : 0 < S.card := by
    by_contra h0
    push Not at h0
    have : (S.card : ℝ) = 0 := by exact_mod_cast Nat.le_zero.1 h0
    have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg _
    have he0 : (0 : ℝ) ≤ Su.e := Nat.cast_nonneg _
    linarith
  obtain ⟨s0, hs0⟩ := card_pos.1 hSpos
  haveI : Nonempty Q := ⟨s0⟩
  -- the clique Sv
  have hLt' : Su.L ≤ t' := by omega
  set Sv := img δ S Su.v with hSvdef
  have hSv_card : Sv.card = S.card := hS Su.v (Su.hv.trans hLt')
  have hSvR : Sv ⊆ Su.R := img_mono (subset_univ S) Su.v
  have hSv_cl : ∀ a, a + Su.L ≤ t' → IsFClique δ a Sv := by
    intro a ha x hx y hy hxy ⟨w, hw, he⟩
    obtain ⟨p, hp, rfl⟩ := mem_img.1 hx
    obtain ⟨q, hq, rfl⟩ := mem_img.1 hy
    have hpq : p ≠ q := by rintro rfl; exact hxy rfl
    have hlt := card_img_lt_of_ne (δ := δ) (w := Su.v ++ w) hp hq hpq
      (by rw [run_append, run_append]; exact he)
    have := hS (Su.v ++ w) (by simp only [List.length_append]; have := Su.hv; omega)
    omega
  -- choose the interval
  let f : ℕ → ℕ := fun i => Su.omegaR (T0 + i * (J * Su.B))
  obtain ⟨i, hi, hdrop⟩ := exists_small_drop f
    (fun i => Su.omegaR_anti (by nlinarith)) Nint (Fintype.card Q) hNint
    (by
      have := Su.omegaR_le_m (T0 + 0 * (J * Su.B))
      have := Su.m_le_card
      simp only [f]; omega)
  set T := T0 + i * (J * Su.B) with hT
  have hTJ : T + J * Su.B = T0 + (i + 1) * (J * Su.B) := by rw [hT]; ring
  have hTJle : T + J * Su.B + Su.L ≤ t' := by
    rw [hTJ]
    have : (i + 1) * (J * Su.B) ≤ Nint * (J * Su.B) := Nat.mul_le_mul_right _ (by omega)
    omega
  obtain ⟨H, hHR, hHcl, hHcard⟩ := Su.exists_omegaR (T + J * Su.B)
  have hHS : S.card ≤ H.card := by
    rw [hHcard, ← hSv_card]
    exact Su.le_omegaR hSvR (hSv_cl _ hTJle)
  have hH : H.Nonempty := card_pos.1 (by omega)
  have hfi1 : f (i + 1) = H.card := by simp only [f]; rw [hHcard, hTJ]
  set d := f i - f (i + 1) with hd
  have hω : ∀ X : Finset Q, X ⊆ Su.R → IsFClique δ T X → X.card ≤ H.card + d := by
    intro X hXR hX
    have h1 := Su.le_omegaR hXR hX
    have h2 : f (i + 1) ≤ f i := Su.omegaR_anti (by nlinarith)
    simp only [f] at h2
    have : Su.omegaR T = f i := rfl
    omega
  have hMT : ∀ x ∈ Su.R, (NF δ T Su.R x).card ≤ M := hM T (by omega)
  have hlow := Su.bval_lower (J := J) hH hHR hHcl hω hMT
  obtain ⟨j, hj, hjdrop⟩ := Su.exists_j hH J hJ
  have hb2J : Su.bval H J ≤ Su.bval H (j + 2) := Su.bval_anti hH hj
  have hbj2 : Su.bval H (j + 2) ≤ Su.bval H j := Su.bval_anti hH (by omega)
  have hHm : H.card ≤ Fintype.card Q := card_le_univ H
  -- real-number estimates
  have hdR : (d : ℝ) ≤ nR / Nint := by
    rw [le_div_iff₀ (by linarith)]
    have : (Nint * d : ℕ) ≤ Fintype.card Q := hdrop
    have h' : ((Nint * d : ℕ) : ℝ) ≤ nR := by rw [hnR]; exact_mod_cast this
    push_cast at h'
    linarith
  have hb2R : 2 * (S.card : ℝ) - M - 2 ^ J * nR / Nint ≤ Su.bval H (j + 2) := by
    have h1 : (2 * H.card : ℝ) ≤ Su.bval H J + M + 2 ^ J * d := by exact_mod_cast hlow
    have h2 : (Su.bval H J : ℝ) ≤ Su.bval H (j + 2) := by exact_mod_cast hb2J
    have h3 : (S.card : ℝ) ≤ H.card := by exact_mod_cast hHS
    have h4 : (2 : ℝ) ^ J * d ≤ 2 ^ J * nR / Nint := by
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left hdR (by positivity)
    linarith
  have hbjR : (Su.bval H j : ℝ) ≤ Su.bval H (j + 2) + 2 * nR / ((J : ℝ) - 1) := by
    have h1 : (((J - 1) * (Su.bval H j - Su.bval H (j + 2)) : ℕ) : ℝ) ≤ 2 * H.card := by
      exact_mod_cast hjdrop
    push_cast [Nat.cast_sub (by omega : 1 ≤ J), Nat.cast_sub hbj2] at h1
    have h2 : (H.card : ℝ) ≤ nR := by rw [hnR]; exact_mod_cast hHm
    have h3 : ((Su.bval H j : ℝ) - Su.bval H (j + 2)) ≤ 2 * nR / ((J : ℝ) - 1) := by
      rw [le_div_iff₀ (by linarith)]
      nlinarith
    linarith
  set blow := 2 * (S.card : ℝ) - M - 2 ^ J * nR / Nint with hblow
  have he0 : (0 : ℝ) ≤ Su.e := Nat.cast_nonneg _
  have hb2gt : 8 * (Su.e : ℝ) + 2 * nR / ((J : ℝ) - 1) < Su.bval H (j + 2) := by linarith
  have hE1 : 4 * Su.e ≤ Su.bval H (j + 2) := by
    have : (4 * Su.e : ℝ) ≤ Su.bval H (j + 2) := by linarith
    exact_mod_cast this
  have hE1' : Su.bval H j < 2 * (Su.bval H (j + 2) - 4 * Su.e) := by
    have : (Su.bval H j : ℝ) < 2 * ((Su.bval H (j + 2) : ℝ) - 4 * Su.e) := by linarith
    have h' : ((Su.bval H (j + 2) - 4 * Su.e : ℕ) : ℝ) = (Su.bval H (j + 2) : ℝ) - 4 * Su.e := by
      push_cast [Nat.cast_sub hE1]; ring
    have : (Su.bval H j : ℝ) < ((2 * (Su.bval H (j + 2) - 4 * Su.e) : ℕ) : ℝ) := by
      push_cast; rw [h']; linarith
    exact_mod_cast this
  have hE2 : 5 * Su.e < Su.bval H (j + 2) := by
    have : (5 * Su.e : ℝ) < Su.bval H (j + 2) := by linarith
    exact_mod_cast this
  have hE3 : Su.bval H j * M < Su.m * (Su.bval H (j + 2) - 4 * Su.e) := by
    have hmM : (M : ℝ) < Su.m := by
      by_contra hcon
      push Not at hcon
      have hbl : 0 < blow := by linarith
      have : blow * ((Su.m : ℝ) - M) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hbl.le (by linarith)
      have : (0 : ℝ) ≤ 4 * (Su.e : ℝ) * Su.m + 2 * nR / ((J : ℝ) - 1) * M := by positivity
      linarith
    have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg _
    have k1 : (Su.bval H j : ℝ) * M ≤ (Su.bval H (j + 2) + 2 * nR / ((J : ℝ) - 1)) * M :=
      mul_le_mul_of_nonneg_right hbjR hM0
    have k2 : blow * ((Su.m : ℝ) - M) ≤ (Su.bval H (j + 2) : ℝ) * ((Su.m : ℝ) - M) :=
      mul_le_mul_of_nonneg_right hb2R (by linarith)
    have k3 : (Su.bval H j : ℝ) * M < Su.m * ((Su.bval H (j + 2) : ℝ) - 4 * Su.e) := by
      nlinarith
    have h' : ((Su.bval H (j + 2) - 4 * Su.e : ℕ) : ℝ) = (Su.bval H (j + 2) : ℝ) - 4 * Su.e := by
      push_cast [Nat.cast_sub hE1]; ring
    have : ((Su.bval H j * M : ℕ) : ℝ) < ((Su.m * (Su.bval H (j + 2) - 4 * Su.e) : ℕ) : ℝ) := by
      push_cast; rw [h']; exact k3
    exact_mod_cast this
  exact Su.block_contra hsc hsync hHR hHcl hMT hj hH hE1 hE1' hE2 hE3

end Setup

end Cerny
