module

public import Mathlib
public import GrahamPebbling.Sec56.Select

@[expose] public section

/-!
# 分层等量选行的平均论证（第 5.1 节第三种情形所用）

把行集 S 按标签 g（即 k_q）分层。标签为 k 的层大小记为 nk k；层不小于阈值 τ 时在其中取
mk k = ⌊0.35·nk k⌋ 行，否则不取。所有这样的取法组成有限族 fam。
对每个列 p 给定行集 Dp p ⊆ S。证明族中存在一个成员 I，使被 I 碰到的列数 h 满足
2h ≤ |U| + 0.175 Σ_p |Dp p|。
-/

open Finset

namespace Pebbling.Sec56.Strata

set_option linter.unusedSectionVars false

variable {α β : Type*} [DecidableEq α] [DecidableEq β]
variable (S : Finset β) (g : β → ℕ) (N τ : ℕ)

def nk (k : ℕ) : ℕ := (S.filter (fun q => g q = k)).card

def mk (k : ℕ) : ℕ := if τ ≤ nk S g k then 35 * nk S g k / 100 else 0

open Classical in
noncomputable def fam : Finset (Finset β) :=
  S.powerset.filter (fun I => ∀ k ∈ range (N + 1), (I.filter (fun q => g q = k)).card = mk S g τ k)

lemma mk_le (k : ℕ) : mk S g τ k ≤ nk S g k := by
  unfold mk; split_ifs <;> omega

lemma mk_le_q (k : ℕ) : (mk S g τ k : ℚ) ≤ 35 / 100 * nk S g k := by
  unfold mk; split_ifs
  · calc ((35 * nk S g k / 100 : ℕ) : ℚ) ≤ ((35 * nk S g k : ℕ) : ℚ) / (100 : ℕ) := Nat.cast_div_le
      _ = 35 / 100 * nk S g k := by push_cast; ring
  · simp

lemma mk_ge_q (k : ℕ) : 35 / 100 * (nk S g k : ℚ) - (35 / 100 * τ + 1) ≤ mk S g τ k := by
  unfold mk; split_ifs with h
  · have h1 := Nat.div_add_mod (35 * nk S g k) 100
    have h2 := Nat.mod_lt (35 * nk S g k) (show 100 > 0 by norm_num)
    have h3 : ((35 * nk S g k : ℕ) : ℚ) ≤ 100 * ((35 * nk S g k / 100 : ℕ) : ℚ) + 99 := by
      have : 35 * nk S g k ≤ 100 * (35 * nk S g k / 100) + 99 := by omega
      exact_mod_cast this
    push_cast at h3
    have : (0 : ℚ) ≤ τ := by positivity
    linarith
  · push_neg at h
    have : (nk S g k : ℚ) ≤ τ := by exact_mod_cast h.le
    simp; linarith

variable {S g N τ}

lemma mem_fam {I : Finset β} :
    I ∈ fam S g N τ ↔ I ⊆ S ∧ ∀ k ∈ range (N + 1), (I.filter (fun q => g q = k)).card = mk S g τ k := by
  simp [fam]

lemma fam_nonempty : (fam S g N τ).Nonempty := by
  have : ∀ k, ∃ u ⊆ S.filter (fun q => g q = k), u.card = mk S g τ k :=
    fun k => exists_subset_card_eq (mk_le S g τ k)
  choose u hu hcard using this
  refine ⟨(range (N + 1)).biUnion u, ?_⟩
  rw [mem_fam]
  constructor
  · intro z hz
    obtain ⟨k, -, hzk⟩ := mem_biUnion.1 hz
    exact (mem_filter.1 (hu k hzk)).1
  · intro k hk
    have : ((range (N + 1)).biUnion u).filter (fun q => g q = k) = u k := by
      ext z
      simp only [mem_filter, mem_biUnion]
      constructor
      · rintro ⟨⟨k', -, hz⟩, hgz⟩
        have h1 : g z = k' := (mem_filter.1 (hu k' hz)).2
        have hk' : k' = k := h1.symm.trans hgz
        subst hk'; exact hz
      · intro hz
        exact ⟨⟨k, hk, hz⟩, (mem_filter.1 (hu k hz)).2⟩
    rw [this, hcard]

/-- 族中成员上的按标签加权和是常数。 -/
lemma sum_fam (hN : ∀ q ∈ S, g q ≤ N) {I : Finset β} (hI : I ∈ fam S g N τ) (φ : ℕ → ℚ) :
    ∑ q ∈ I, φ (g q) = ∑ k ∈ range (N + 1), (mk S g τ k : ℚ) * φ k := by
  rw [mem_fam] at hI
  rw [← sum_fiberwise_of_maps_to (s := I) (t := range (N + 1)) (g := g)
    (fun q hq => mem_range.2 (Nat.lt_succ_of_le (hN q (hI.1 hq))))]
  refine sum_congr rfl fun k hk => ?_
  rw [← hI.2 k hk]
  rw [sum_congr rfl (fun q hq => by rw [(mem_filter.1 hq).2]), sum_const, nsmul_eq_mul]

lemma sum_S (hN : ∀ q ∈ S, g q ≤ N) (φ : ℕ → ℚ) :
    ∑ q ∈ S, φ (g q) = ∑ k ∈ range (N + 1), (nk S g k : ℚ) * φ k := by
  rw [← sum_fiberwise_of_maps_to (s := S) (t := range (N + 1)) (g := g)
    (fun q hq => mem_range.2 (Nat.lt_succ_of_le (hN q hq)))]
  refine sum_congr rfl fun k _ => ?_
  rw [sum_congr rfl (fun q hq => by rw [(mem_filter.1 hq).2]), sum_const, nsmul_eq_mul]
  rfl

/-! ## 对称性 -/

lemma g_swap {x a : β} (h : g a = g x) (w : β) : g (Equiv.swap x a w) = g w := by
  rw [Equiv.swap_apply_def]
  split_ifs with h1 h2
  · rw [h, h1]
  · rw [← h, h2]
  · rfl

lemma image_swap_mem {x a : β} (hx : x ∈ S) (ha : a ∈ S) (h : g a = g x) {I : Finset β}
    (hI : I ∈ fam S g N τ) : I.image (Equiv.swap x a) ∈ fam S g N τ := by
  rw [mem_fam] at hI ⊢
  constructor
  · intro z hz
    obtain ⟨w, hw, rfl⟩ := mem_image.1 hz
    rw [Equiv.swap_apply_def]
    split_ifs
    · exact ha
    · exact hx
    · exact hI.1 hw
  · intro k hk
    have : (I.image (Equiv.swap x a)).filter (fun q => g q = k) =
        (I.filter (fun q => g q = k)).image (Equiv.swap x a) := by
      ext z
      simp only [mem_filter, mem_image]
      constructor
      · rintro ⟨⟨w, hw, rfl⟩, hg⟩
        exact ⟨w, ⟨hw, by rwa [g_swap h] at hg⟩, rfl⟩
      · rintro ⟨w, ⟨hw, hg⟩, rfl⟩
        exact ⟨⟨w, hw, rfl⟩, by rwa [g_swap h]⟩
    rw [this, card_image_of_injective _ (Equiv.injective _), hI.2 k hk]

lemma swap_count (Dset : Finset β) {x a : β} (hx : x ∈ S) (ha : a ∈ S) (h : g a = g x)
    (hxD : x ∉ Dset) (haD : a ∉ Dset) :
    ((fam S g N τ).filter (fun I => Disjoint I Dset ∧ x ∈ I)).card =
      ((fam S g N τ).filter (fun I => Disjoint I Dset ∧ a ∈ I)).card := by
  set σ := Equiv.swap x a
  have hσσ : ∀ I : Finset β, (I.image σ).image σ = I := by
    intro I; rw [image_image]
    have : (σ ∘ σ) = id := by ext w; simp [σ]
    rw [this, image_id]
  have hdisj : ∀ I : Finset β, Disjoint I Dset → Disjoint (I.image σ) Dset := by
    intro I hI
    rw [disjoint_left] at hI ⊢
    intro z hz hzD
    obtain ⟨w, hw, rfl⟩ := mem_image.1 hz
    simp only [σ, Equiv.swap_apply_def] at hzD
    split_ifs at hzD
    · exact haD hzD
    · exact hxD hzD
    · exact hI hw hzD
  refine card_nbij' (fun I => I.image σ) (fun I => I.image σ) ?_ ?_ ?_ ?_
  · intro I hI
    simp only [coe_filter, Set.mem_setOf_eq] at hI ⊢
    refine ⟨image_swap_mem hx ha h hI.1, hdisj I hI.2.1, ?_⟩
    exact mem_image.2 ⟨x, hI.2.2, by simp [σ]⟩
  · intro I hI
    simp only [coe_filter, Set.mem_setOf_eq] at hI ⊢
    refine ⟨image_swap_mem hx ha h hI.1, hdisj I hI.2.1, ?_⟩
    exact mem_image.2 ⟨a, hI.2.2, by simp [σ]⟩
  · intro I _; exact hσσ I
  · intro I _; exact hσσ I

lemma count_mem (hN : ∀ q ∈ S, g q ≤ N) (Dset : Finset β) {x : β} (hx : x ∈ S) (hxD : x ∉ Dset) :
    ((S.filter (fun q => g q = g x)) \ Dset).card *
        ((fam S g N τ).filter (fun I => Disjoint I Dset ∧ x ∈ I)).card =
      mk S g τ (g x) * ((fam S g N τ).filter (fun I => Disjoint I Dset)).card := by
  set A := (S.filter (fun q => g q = g x)) \ Dset
  set B := (fam S g N τ).filter (fun I => Disjoint I Dset)
  have hcount : ∀ a ∈ A, (B.filter (fun I => a ∈ I)).card =
      ((fam S g N τ).filter (fun I => Disjoint I Dset ∧ x ∈ I)).card := by
    intro a ha
    simp only [A, mem_sdiff, mem_filter] at ha
    rw [show B.filter (fun I => a ∈ I) = (fam S g N τ).filter (fun I => Disjoint I Dset ∧ a ∈ I) by
      simp [B, filter_filter]]
    exact (swap_count Dset hx ha.1.1 ha.1.2 hxD ha.2).symm
  have hsum := sum_card_inter hcount
  have hinter : ∀ I ∈ B, (A ∩ I).card = mk S g τ (g x) := by
    intro I hI
    simp only [B, mem_filter] at hI
    have hI' := (mem_fam.1 hI.1)
    have : A ∩ I = I.filter (fun q => g q = g x) := by
      ext z
      simp only [A, mem_inter, mem_sdiff, mem_filter]
      constructor
      · rintro ⟨⟨⟨-, hg⟩, -⟩, hz⟩; exact ⟨hz, hg⟩
      · rintro ⟨hz, hg⟩
        exact ⟨⟨⟨hI'.1 hz, hg⟩, fun hzD => (disjoint_left.1 hI.2) hz hzD⟩, hz⟩
    rw [this]
    exact hI'.2 (g x) (mem_range.2 (Nat.lt_succ_of_le (hN x hx)))
  rw [sum_congr rfl hinter, sum_const, smul_eq_mul] at hsum
  rw [← hsum, mul_comm]

/-! ## 逐个去掉行时族的下界 -/

lemma disj_lower (hτ : 2000 ≤ τ) (hN : ∀ q ∈ S, g q ≤ N) :
    ∀ Dset : Finset β, Dset ⊆ S → Dset.card ≤ 5 →
      (649 / 1000 : ℚ) ^ Dset.card * (fam S g N τ).card ≤
        ((fam S g N τ).filter (fun I => Disjoint I Dset)).card := by
  intro Dset
  induction Dset using Finset.induction_on with
  | empty => intro _ _; simp
  | @insert x D' hxD' ih =>
    intro hsub hcard
    rw [card_insert_of_notMem hxD'] at hcard ⊢
    have hxS : x ∈ S := hsub (mem_insert_self _ _)
    have ih' := ih ((subset_insert _ _).trans hsub) (by omega)
    set F' := (fam S g N τ).filter (fun I => Disjoint I D')
    have hsplit : (F'.filter (fun I => x ∈ I)).card + (F'.filter (fun I => x ∉ I)).card = F'.card :=
      card_filter_add_card_filter_not _
    have heq : (fam S g N τ).filter (fun I => Disjoint I (insert x D')) = F'.filter (fun I => x ∉ I) := by
      simp only [F', filter_filter, disjoint_insert_right]
      apply filter_congr; intro I _; tauto
    have hX : (F'.filter (fun I => x ∈ I)) = (fam S g N τ).filter (fun I => Disjoint I D' ∧ x ∈ I) := by
      simp [F', filter_filter]
    have hcm := count_mem (τ := τ) hN D' hxS hxD'
    rw [← hX] at hcm
    set Acard := ((S.filter (fun q => g q = g x)) \ D').card
    set X := (F'.filter (fun I => x ∈ I)).card
    -- |A| ≥ nk - 4 and |A| ≥ 1
    have hA1 : nk S g (g x) ≤ Acard + 4 := by
      have := card_sdiff_add_card_inter (S.filter (fun q => g q = g x)) D'
      have h2 : ((S.filter (fun q => g q = g x)) ∩ D').card ≤ D'.card := card_le_card inter_subset_right
      unfold nk; omega
    have hA2 : 1 ≤ Acard := by
      apply card_pos.2
      exact ⟨x, mem_sdiff.2 ⟨mem_filter.2 ⟨hxS, rfl⟩, hxD'⟩⟩
    have hXle : (X : ℚ) ≤ 351 / 1000 * F'.card := by
      have hcmq : (Acard : ℚ) * X = mk S g τ (g x) * F'.card := by exact_mod_cast hcm
      unfold mk at hcmq
      split_ifs at hcmq with hτk
      · have hmk := mk_le_q S g τ (g x)
        unfold mk at hmk; rw [if_pos hτk] at hmk
        have hA1q : (nk S g (g x) : ℚ) ≤ Acard + 4 := by exact_mod_cast hA1
        have hnk : (2000 : ℚ) ≤ nk S g (g x) := by exact_mod_cast hτ.trans hτk
        have hX0 : (0 : ℚ) ≤ X := by positivity
        have hF0 : (0 : ℚ) ≤ F'.card := by positivity
        nlinarith
      · simp at hcmq
        rcases hcmq with h | h
        · exfalso
          have h' : Acard = 0 := by exact_mod_cast h
          omega
        · have h' : (X : ℚ) = 0 := by exact_mod_cast h
          rw [h']; positivity
    rw [heq]
    have hsplitq : (X : ℚ) + (F'.filter (fun I => x ∉ I)).card = F'.card := by exact_mod_cast hsplit
    rw [pow_succ]
    have : (0 : ℚ) ≤ (649 / 1000 : ℚ) ^ D'.card * (fam S g N τ).card := by positivity
    nlinarith

/-! ## 主结论 -/

theorem exists_member (hτ : 2000 ≤ τ) (hN : ∀ q ∈ S, g q ≤ N) (U : Finset α) (Dp : α → Finset β)
    (hDp : ∀ p ∈ U, Dp p ⊆ S) :
    ∃ I ∈ fam S g N τ,
      2 * ((U.filter (fun p => ¬ Disjoint I (Dp p))).card : ℚ) ≤
        U.card + 7 / 40 * ∑ p ∈ U, ((Dp p).card : ℚ) := by
  set F := fam S g N τ
  have hF : F.Nonempty := fam_nonempty
  have hFpos : (0 : ℚ) < F.card := by exact_mod_cast card_pos.2 hF
  -- 双重计数
  have hdc : ∑ I ∈ F, ((U.filter (fun p => ¬ Disjoint I (Dp p))).card : ℚ) =
      ∑ p ∈ U, ((F.filter (fun I => ¬ Disjoint I (Dp p))).card : ℚ) := by
    simp only [card_filter]
    push_cast
    rw [sum_comm]
  -- 每列的界
  have hcol : ∀ p ∈ U, 2 * ((F.filter (fun I => ¬ Disjoint I (Dp p))).card : ℚ) ≤
      (1 + 7 / 40 * (Dp p).card) * F.card := by
    intro p hp
    have hsplit : (F.filter (fun I => Disjoint I (Dp p))).card +
        (F.filter (fun I => ¬ Disjoint I (Dp p))).card = F.card :=
      card_filter_add_card_filter_not _
    have hsplitq : ((F.filter (fun I => Disjoint I (Dp p))).card : ℚ) +
        (F.filter (fun I => ¬ Disjoint I (Dp p))).card = F.card := by exact_mod_cast hsplit
    by_cases hd : (Dp p).card ≤ 5
    · have hl := disj_lower hτ hN (Dp p) (hDp p hp) hd
      have key : 2 * (1 - (649 / 1000 : ℚ) ^ (Dp p).card) ≤ 1 + 7 / 40 * (Dp p).card := by
        interval_cases (Dp p).card <;> norm_num
      have hF0 : (0 : ℚ) ≤ F.card := by positivity
      have := mul_le_mul_of_nonneg_right key hF0
      nlinarith
    · push_neg at hd
      have hd' : (6 : ℚ) ≤ (Dp p).card := by exact_mod_cast hd
      have h0 : (0 : ℚ) ≤ (F.filter (fun I => Disjoint I (Dp p))).card := by positivity
      nlinarith
  have htot : 2 * ∑ I ∈ F, ((U.filter (fun p => ¬ Disjoint I (Dp p))).card : ℚ) ≤
      (U.card + 7 / 40 * ∑ p ∈ U, ((Dp p).card : ℚ)) * F.card := by
    rw [hdc, mul_sum]
    calc ∑ p ∈ U, 2 * ((F.filter (fun I => ¬ Disjoint I (Dp p))).card : ℚ)
        ≤ ∑ p ∈ U, (1 + 7 / 40 * ((Dp p).card : ℚ)) * F.card := sum_le_sum hcol
      _ = (U.card + 7 / 40 * ∑ p ∈ U, ((Dp p).card : ℚ)) * F.card := by
          rw [← sum_mul, sum_add_distrib, ← mul_sum]; simp
  obtain ⟨I, hI, hle⟩ := Pebbling.Sec56.exists_le_avg F hF
    (fun I => ((U.filter (fun p => ¬ Disjoint I (Dp p))).card : ℚ))
  refine ⟨I, hI, ?_⟩
  have : (F.card : ℚ) * (2 * ((U.filter (fun p => ¬ Disjoint I (Dp p))).card : ℚ)) ≤
      F.card * (U.card + 7 / 40 * ∑ p ∈ U, ((Dp p).card : ℚ)) := by nlinarith
  exact le_of_mul_le_mul_left this hFpos

end Pebbling.Sec56.Strata
