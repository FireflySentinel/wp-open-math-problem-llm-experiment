module

public import Scholz.S2_4.Sec3a

@[expose] public section

/-!
# 3.1 节（二）：冲突门、去掉的门、坏层与干净的门

阈值 10。F = F(10)。
* Cf：(sp j, j) 内有别的 F 门的 F 门，|Cf| ≤ 2^{18} K（按链序秩的奇偶配成互不相交的对，用 pairs_le）；
* Short：跨度 ≤ 20 的 F 门；Rm = Cf ∪ Short，|Rm| ≤ 2^{19} K；Rem = F ∖ Rm；
* Rem 中 j < j' ⇒ j ≤ sp j'，故 h(j) ≤ h(sp j')（层区间首尾相接）；
* 坏层 Bd = {B 的头层} ∪ {Rm 的头层与小父层} ∪ {0, H}；
* 干净的门 Cl：在 Rem 中且层区间 [h(sp j), h(j)] 与每个坏层相距超过 30；
  Rem 中不干净的门 ≤ 4|Bd|。
-/

namespace Scholz.Setting

open Finset

variable (P : Setting)

/-- (sp j, j) 内有别的 F 门。 -/
def IsCf (j : ℕ) : Prop := ∃ f ∈ P.C.Fset 10, P.C.sp j < f ∧ f < j

open Classical in
noncomputable def Cf : Finset ℕ := (P.C.Fset 10).filter (fun j => P.IsCf j)

open Classical in
/-- 链序中位于 j 之前的 F 门个数。 -/
noncomputable def rk (j : ℕ) : ℕ := ((P.C.Fset 10).filter (· < j)).card

open Classical in
/-- 链序中 j 的前一个 F 门。 -/
noncomputable def pr (j : ℕ) : ℕ :=
  if h : ((P.C.Fset 10).filter (· < j)).Nonempty then ((P.C.Fset 10).filter (· < j)).max' h else 0

lemma pr_spec {j : ℕ} (h : ((P.C.Fset 10).filter (· < j)).Nonempty) :
    P.pr j ∈ P.C.Fset 10 ∧ P.pr j < j ∧ ∀ f ∈ P.C.Fset 10, f < j → f ≤ P.pr j := by
  classical
  have hm := Finset.max'_mem _ h
  simp only [Finset.mem_filter] at hm
  unfold pr; rw [dif_pos h]
  exact ⟨hm.1, hm.2, fun f hf hfj => Finset.le_max' _ _ (Finset.mem_filter.mpr ⟨hf, hfj⟩)⟩

lemma Cf_spec {j : ℕ} (hj : j ∈ P.Cf) :
    j ∈ P.C.Fset 10 ∧ P.pr j ∈ P.C.Fset 10 ∧ P.C.sp j < P.pr j ∧ P.pr j < j := by
  classical
  unfold Cf at hj
  rw [Finset.mem_filter] at hj
  obtain ⟨f, hf, h1, h2⟩ := hj.2
  have hne : ((P.C.Fset 10).filter (· < j)).Nonempty := ⟨f, Finset.mem_filter.mpr ⟨hf, h2⟩⟩
  obtain ⟨hp1, hp2, hp3⟩ := P.pr_spec hne
  exact ⟨hj.1, hp1, lt_of_lt_of_le h1 (hp3 f hf h2), hp2⟩

lemma rk_pr {j : ℕ} (hj : j ∈ P.Cf) : P.rk (P.pr j) + 1 = P.rk j := by
  classical
  obtain ⟨hjF, hpF, -, hpj⟩ := P.Cf_spec hj
  unfold Cf at hj; rw [Finset.mem_filter] at hj
  obtain ⟨f, hf, h1, h2⟩ := hj.2
  have hne : ((P.C.Fset 10).filter (· < j)).Nonempty := ⟨f, Finset.mem_filter.mpr ⟨hf, h2⟩⟩
  have hmax := (P.pr_spec hne).2.2
  unfold rk
  have e : (P.C.Fset 10).filter (· < j) = insert (P.pr j) ((P.C.Fset 10).filter (· < P.pr j)) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_insert]
    constructor
    · rintro ⟨hx, hxj⟩
      rcases lt_or_eq_of_le (hmax x hx hxj) with h | h
      · exact Or.inr ⟨hx, h⟩
      · exact Or.inl h
    · rintro (rfl | ⟨hx, hxp⟩)
      · exact ⟨hpF, hpj⟩
      · exact ⟨hx, lt_trans hxp hpj⟩
  rw [e, Finset.card_insert_of_notMem (by simp)]

lemma pr_inj {j j' : ℕ} (hj : j ∈ P.Cf) (hj' : j' ∈ P.Cf) (he : P.pr j = P.pr j') : j = j' := by
  classical
  obtain ⟨hjF, -, -, hpj⟩ := P.Cf_spec hj
  obtain ⟨hj'F, -, -, hpj'⟩ := P.Cf_spec hj'
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · -- j < j'：pr j' ≥ j > pr j
    unfold Cf at hj'; rw [Finset.mem_filter] at hj'
    obtain ⟨f, hf, -, h2⟩ := hj'.2
    have hne' : ((P.C.Fset 10).filter (· < j')).Nonempty := ⟨f, Finset.mem_filter.mpr ⟨hf, h2⟩⟩
    have := (P.pr_spec hne').2.2 j hjF h
    omega
  · unfold Cf at hj; rw [Finset.mem_filter] at hj
    obtain ⟨f, hf, -, h2⟩ := hj.2
    have hne' : ((P.C.Fset 10).filter (· < j)).Nonempty := ⟨f, Finset.mem_filter.mpr ⟨hf, h2⟩⟩
    have := (P.pr_spec hne').2.2 j' hj'F h
    omega

/-- 同奇偶的冲突门给出互不相交的对，个数 ≤ 2^{17} K。 -/
lemma card_Cf_parity (e : ℕ) :
    (((P.Cf.filter (fun j => P.rk j % 2 = e)).card : ℕ) : ℝ) ≤ 2 ^ 17 * P.K := by
  classical
  set T := P.Cf.filter (fun j => P.rk j % 2 = e)
  set Q : List (ℕ × ℕ) := T.toList.map (fun j => (P.pr j, j)) with hQ
  have hlen : Q.length = T.card := by rw [hQ, List.length_map, Finset.length_toList]
  have hTCf : ∀ j ∈ T.toList, j ∈ P.Cf := by
    intro j hj; rw [Finset.mem_toList] at hj; exact (Finset.mem_filter.mp hj).1
  have hTpar : ∀ j ∈ T.toList, P.rk j % 2 = e := by
    intro j hj; rw [Finset.mem_toList] at hj; exact (Finset.mem_filter.mp hj).2
  have hpe : pairElems Q = T.toList.flatMap (fun j => [P.pr j, j]) := by
    unfold pairElems; rw [hQ, List.flatMap_map]
  have hnd : (pairElems Q).Nodup := by
    rw [hpe, List.nodup_flatMap]
    refine ⟨fun j hj => ?_, ?_⟩
    · have := (P.Cf_spec (hTCf j hj)).2.2.2
      simp only [List.nodup_cons, List.mem_singleton, List.not_mem_nil, not_false_eq_true,
        List.nodup_nil, and_true]
      omega
    · apply List.Pairwise.imp_of_mem _ (Finset.nodup_toList T)
      intro a b ha hb hab
      have ra := P.rk_pr (hTCf a ha)
      have rb := P.rk_pr (hTCf b hb)
      have pa := hTpar a ha
      have pb := hTpar b hb
      show List.Disjoint [P.pr a, a] [P.pr b, b]
      rw [List.disjoint_left]
      intro x hx hx'
      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hx hx'
      rcases hx with rfl | rfl <;> rcases hx' with h | h
      · exact hab (P.pr_inj (hTCf a ha) (hTCf b hb) h)
      · rw [h] at ra; omega
      · rw [← h] at rb; omega
      · exact hab h
  have hsub : ∀ x ∈ pairElems Q, x ∈ P.C.Fset 10 := by
    intro x hx
    rw [hpe, List.mem_flatMap] at hx
    obtain ⟨j, hj, hx⟩ := hx
    have := P.Cf_spec (hTCf j hj)
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact this.2.1
    · exact this.1
  have hfeas : ∀ S ∈ (P.C.Fset 10).powerset, P.C.ec 10 S P.C.N ≠ 0 →
      Avoids Q (fun _ => (true, true)) S := by
    intro S _ hS p hp
    rw [hQ, List.mem_map] at hp
    obtain ⟨j, hj, rfl⟩ := hp
    obtain ⟨hjF, hpF, hsp, hpj⟩ := P.Cf_spec (hTCf j hj)
    intro heq
    simp only [Prod.mk.injEq, decide_eq_true_eq] at heq
    apply hS
    exact P.C.cnt_zero_of_jump hjF heq.2 heq.1 hsp hpj P.C.N
      ((P.C.mem_Fset).mp hjF).1.2 le_rfl
  have := P.pairs_le Q _ hnd hsub hfeas
  rw [hlen] at this
  exact this

/-- |Cf| ≤ 2^{18} K。 -/
lemma card_Cf : ((P.Cf.card : ℕ) : ℝ) ≤ 2 ^ 18 * P.K := by
  classical
  have h0 := P.card_Cf_parity 0
  have h1 := P.card_Cf_parity 1
  have hsplit : P.Cf.card ≤ (P.Cf.filter (fun j => P.rk j % 2 = 0)).card +
      (P.Cf.filter (fun j => P.rk j % 2 = 1)).card := by
    rw [← Finset.card_union_of_disjoint]
    · apply Finset.card_le_card
      intro j hj
      rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
      have := Nat.mod_two_eq_zero_or_one (P.rk j)
      tauto
    · rw [Finset.disjoint_filter]; intro j _ h; omega
  have : ((P.Cf.card : ℕ) : ℝ) ≤ (((P.Cf.filter (fun j => P.rk j % 2 = 0)).card : ℕ) : ℝ) +
      (((P.Cf.filter (fun j => P.rk j % 2 = 1)).card : ℕ) : ℝ) := by exact_mod_cast hsplit
  linarith

lemma _root_.Scholz.logb_le_twenty (y : ℝ) (hy : 0 < y) : Real.logb 2 y ≤ 20 + y / 2 ^ 19 := by
  have h := logb_le_shift y hy 20
  have e : (2 : ℝ) * (y / 2 ^ 20) = y / 2 ^ 19 := by ring
  have e2 : ((20 : ℕ) : ℝ) = 20 := by norm_num
  rw [e, e2] at h
  exact h

open Classical in
/-- 跨度 ≤ 20 的 F 门。 -/
noncomputable def Short : Finset ℕ := (P.C.Fset 10).filter (fun j => P.C.l 10 j ≤ 20)

lemma card_Short : ((P.Short.card : ℕ) : ℝ) ≤ 2 ^ 18 * P.K := by
  have h := P.count_l_le 20 (by norm_num)
  have hsub : P.Short ⊆ (P.C.Fset 10).filter (fun j => (P.C.l 10 j : ℝ) ≤ 20) := by
    intro j hj; unfold Short at hj; rw [Finset.mem_filter] at hj ⊢
    exact ⟨hj.1, by exact_mod_cast hj.2⟩
  have hc : ((P.Short.card : ℕ) : ℝ) ≤
      (((P.C.Fset 10).filter (fun j => (P.C.l 10 j : ℝ) ≤ 20)).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub
  have hK := P.K_ge
  have h1 := le_trans hc h
  have hl : Real.logb 2 ((20 : ℝ) + 2 ^ 17 * P.K) ≤ 20 + P.K := by
    have h2 := logb_le_twenty ((20 : ℝ) + 2 ^ 17 * P.K) (by positivity)
    have h3 : ((20 : ℝ) + 2 ^ 17 * P.K) / 2 ^ 19 ≤ P.K := by
      rw [div_le_iff₀ (by norm_num)]; nlinarith
    exact le_trans h2 (add_le_add le_rfl h3)
  have h4 : (2 : ℝ) ^ 17 * P.K + 2 * (20 + P.K) ≤ 2 ^ 18 * P.K := by nlinarith
  calc ((P.Short.card : ℕ) : ℝ) ≤ 2 ^ 17 * P.K + 2 * Real.logb 2 (20 + 2 ^ 17 * P.K) := h1
    _ ≤ 2 ^ 17 * P.K + 2 * (20 + P.K) := by linarith
    _ ≤ 2 ^ 18 * P.K := h4

/-- 去掉的门。 -/
noncomputable def Rm : Finset ℕ := P.Cf ∪ P.Short

lemma card_Rm : ((P.Rm.card : ℕ) : ℝ) ≤ 2 ^ 19 * P.K := by
  classical
  have h1 := P.card_Cf
  have h2 := P.card_Short
  have : ((P.Rm.card : ℕ) : ℝ) ≤ ((P.Cf.card : ℕ) : ℝ) + ((P.Short.card : ℕ) : ℝ) := by
    exact_mod_cast Finset.card_union_le _ _
  linarith

lemma Rm_sub : P.Rm ⊆ P.C.Fset 10 := by
  classical
  intro j hj; unfold Rm Cf Short at hj
  rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter] at hj
  rcases hj with h | h <;> exact h.1

/-- 余下的门。 -/
noncomputable def Rem : Finset ℕ := P.C.Fset 10 \ P.Rm

lemma mem_Rem {j : ℕ} : j ∈ P.Rem ↔ j ∈ P.C.Fset 10 ∧ ¬ P.IsCf j ∧ 20 < P.C.l 10 j := by
  classical
  unfold Rem Rm Cf Short
  simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_filter, not_or, not_and, not_le]
  constructor
  · rintro ⟨hF, h1, h2⟩; exact ⟨hF, h1 hF, h2 hF⟩
  · rintro ⟨hF, h1, h2⟩; exact ⟨hF, fun _ => h1, fun _ => h2⟩

/-- 余下的门按链序：前面的 F 门不晚于后面门的小父。 -/
lemma le_sp_of_Rem {j j' : ℕ} (hj : j ∈ P.C.Fset 10) (hj' : j' ∈ P.Rem) (hjj : j < j') :
    j ≤ P.C.sp j' := by
  by_contra h; rw [not_le] at h
  exact ((P.mem_Rem).mp hj').2.1 ⟨j, hj, h, hjj⟩

lemma h_le_h_sp_of_Rem {j j' : ℕ} (hj : j ∈ P.C.Fset 10) (hj' : j' ∈ P.Rem) (hjj : j < j') :
    P.C.h 10 j ≤ P.C.h 10 (P.C.sp j') :=
  P.C.h_mono 10 (P.le_sp_of_Rem hj hj' hjj)

/-- 坏层。 -/
noncomputable def Bd : Finset ℕ :=
  (P.C.Bset 10).image (P.C.h 10) ∪ P.Rm.image (P.C.h 10) ∪
    P.Rm.image (fun j => P.C.h 10 (P.C.sp j)) ∪ {0, P.C.H 10}

lemma card_Bd : ((P.Bd.card : ℕ) : ℝ) ≤ P.C.nB 10 + 2 * 2 ^ 19 * P.K + 2 := by
  classical
  have h1 := Finset.card_image_le (s := P.C.Bset 10) (f := P.C.h 10)
  have h2 := Finset.card_image_le (s := P.Rm) (f := P.C.h 10)
  have h3 := Finset.card_image_le (s := P.Rm) (f := fun j => P.C.h 10 (P.C.sp j))
  have h4 : ({0, P.C.H 10} : Finset ℕ).card ≤ 2 := Finset.card_le_two
  have hu : P.Bd.card ≤ (P.C.Bset 10).card + P.Rm.card + P.Rm.card + 2 := by
    unfold Bd
    calc _ ≤ ((P.C.Bset 10).image (P.C.h 10) ∪ P.Rm.image (P.C.h 10) ∪
          P.Rm.image (fun j => P.C.h 10 (P.C.sp j))).card + ({0, P.C.H 10} : Finset ℕ).card :=
          Finset.card_union_le _ _
      _ ≤ ((P.C.Bset 10).image (P.C.h 10) ∪ P.Rm.image (P.C.h 10)).card +
          (P.Rm.image (fun j => P.C.h 10 (P.C.sp j))).card + 2 := by
          have := Finset.card_union_le ((P.C.Bset 10).image (P.C.h 10) ∪ P.Rm.image (P.C.h 10))
            (P.Rm.image (fun j => P.C.h 10 (P.C.sp j)))
          omega
      _ ≤ _ := by
          have := Finset.card_union_le ((P.C.Bset 10).image (P.C.h 10)) (P.Rm.image (P.C.h 10))
          omega
  have hR := P.card_Rm
  have : ((P.Bd.card : ℕ) : ℝ) ≤ ((P.C.Bset 10).card : ℝ) + P.Rm.card + P.Rm.card + 2 := by
    exact_mod_cast hu
  unfold Chain.nB
  linarith

/-- 干净的门：在 Rem 中，层区间与每个坏层相距超过 30。 -/
def Cl (j : ℕ) : Prop :=
  j ∈ P.Rem ∧ ∀ x ∈ P.Bd, x + 30 < P.C.h 10 (P.C.sp j) ∨ P.C.h 10 j + 30 < x

/-- 两两相差至少 21 的、落在长 60 的区间内的自然数至多 3 个。 -/
lemma card_sep_le {T : Finset ℕ} {a : ℕ} (hT : ∀ t ∈ T, a ≤ t ∧ t ≤ a + 60)
    (hsep : ∀ t ∈ T, ∀ t' ∈ T, t < t' → t + 21 ≤ t') : T.card ≤ 3 := by
  have : T.card ≤ (Finset.range 3).card := by
    apply Finset.card_le_card_of_injOn (fun t => (t - a) / 21)
    · intro t ht
      have := hT t ht
      simp only [Finset.coe_range, Set.mem_Iio]
      omega
    · intro t ht t' ht' he
      simp only at he
      by_contra hne
      rcases lt_or_gt_of_ne hne with h | h
      · have := hsep t ht t' ht' h; have := hT t ht; have := hT t' ht'; omega
      · have := hsep t' ht' t ht h; have := hT t ht; have := hT t' ht'; omega
  simpa using this

open Classical in
/-- 与坏层 x 相距不超过 30 的余下门至多 4 个。 -/
lemma card_near_le (x : ℕ) :
    (P.Rem.filter (fun j => P.C.h 10 (P.C.sp j) ≤ x + 30 ∧ x ≤ P.C.h 10 j + 30)).card ≤ 4 := by
  set T := P.Rem.filter (fun j => P.C.h 10 (P.C.sp j) ≤ x + 30 ∧ x ≤ P.C.h 10 j + 30)
  by_cases hne : T.Nonempty
  · set j0 := T.min' hne
    have hj0 := Finset.min'_mem T hne
    have key : (T.erase j0).card ≤ 3 := by
      have hinj : Set.InjOn (fun j => P.C.h 10 (P.C.sp j)) (T.erase j0 : Set ℕ) := by
        intro j hj j' hj' he
        simp only [Finset.coe_erase, Set.mem_diff, Finset.mem_coe, Set.mem_singleton_iff] at hj hj'
        have hjR := (Finset.mem_filter.mp hj.1).1
        have hj'R := (Finset.mem_filter.mp hj'.1).1
        by_contra hne'
        rcases lt_or_gt_of_ne hne' with h | h
        · have := P.h_le_h_sp_of_Rem ((P.mem_Rem).mp hjR).1 hj'R h
          have := ((P.mem_Rem).mp hjR).2.2
          unfold Chain.l at this; simp only at he; omega
        · have := P.h_le_h_sp_of_Rem ((P.mem_Rem).mp hj'R).1 hjR h
          have := ((P.mem_Rem).mp hj'R).2.2
          unfold Chain.l at this; simp only at he; omega
      rw [← Finset.card_image_of_injOn hinj]
      apply card_sep_le (a := x - 30)
      · intro t ht
        rw [Finset.mem_image] at ht
        obtain ⟨j, hj, rfl⟩ := ht
        rw [Finset.mem_erase] at hj
        have hjT := Finset.mem_filter.mp hj.2
        have hlt : j0 < j := lt_of_le_of_ne (Finset.min'_le T j hj.2) (Ne.symm hj.1)
        have hj0T := Finset.mem_filter.mp hj0
        have := P.h_le_h_sp_of_Rem ((P.mem_Rem).mp hj0T.1).1 hjT.1 hlt
        omega
      · intro t ht t' ht' htt
        rw [Finset.mem_image] at ht ht'
        obtain ⟨j, hj, rfl⟩ := ht
        obtain ⟨j', hj', rfl⟩ := ht'
        have hjR := (Finset.mem_filter.mp (Finset.mem_erase.mp hj).2).1
        have hj'R := (Finset.mem_filter.mp (Finset.mem_erase.mp hj').2).1
        have hjj : j < j' := by
          by_contra hc; rw [not_lt] at hc
          rcases lt_or_eq_of_le hc with h | h
          · have := P.h_le_h_sp_of_Rem ((P.mem_Rem).mp hj'R).1 hjR h
            have := ((P.mem_Rem).mp hj'R).2.2
            have := P.C.h_mono 10 ((P.C.sp_le_bp j' (by have := ((P.C.mem_Fset).mp ((P.mem_Rem).mp hj'R).1).1; omega) ((P.C.mem_Fset).mp ((P.mem_Rem).mp hj'R).1).1.2).trans (le_of_lt (P.C.bp_lt j' (((P.C.mem_Fset).mp ((P.mem_Rem).mp hj'R).1).1.1) ((P.C.mem_Fset).mp ((P.mem_Rem).mp hj'R).1).1.2)))
            unfold Chain.l at *; omega
          · rw [h] at htt; omega
        have := P.h_le_h_sp_of_Rem ((P.mem_Rem).mp hjR).1 hj'R hjj
        have := ((P.mem_Rem).mp hjR).2.2
        unfold Chain.l at this
        omega
    have h5 : (T.erase j0).card + 1 = T.card := Finset.card_erase_add_one hj0
    omega
  · rw [Finset.not_nonempty_iff_eq_empty] at hne; rw [hne]; simp

open Classical in
/-- Rem 中不干净的门 ≤ 4|Bd|。 -/
lemma card_not_Cl : (P.Rem.filter (fun j => ¬ P.Cl j)).card ≤ 4 * P.Bd.card := by
  have hsub : P.Rem.filter (fun j => ¬ P.Cl j) ⊆ P.Bd.biUnion (fun x =>
      P.Rem.filter (fun j => P.C.h 10 (P.C.sp j) ≤ x + 30 ∧ x ≤ P.C.h 10 j + 30)) := by
    intro j hj
    rw [Finset.mem_filter] at hj
    rw [Finset.mem_biUnion]
    unfold Cl at hj
    push_neg at hj
    obtain ⟨x, hx, h1, h2⟩ := hj.2 hj.1
    exact ⟨x, hx, Finset.mem_filter.mpr ⟨hj.1, by omega, by omega⟩⟩
  calc _ ≤ _ := Finset.card_le_card hsub
    _ ≤ ∑ x ∈ P.Bd, (P.Rem.filter
          (fun j => P.C.h 10 (P.C.sp j) ≤ x + 30 ∧ x ≤ P.C.h 10 j + 30)).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ x ∈ P.Bd, 4 := Finset.sum_le_sum (fun x _ => P.card_near_le x)
    _ = 4 * P.Bd.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]

end Scholz.Setting
