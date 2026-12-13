module

public import Scholz.S2_4.Sec33b

@[expose] public section

/-!
# 3.3（续）：例外计数

非普通位置（¬Ord）不超过 2^{300} K 个。
-/

namespace Scholz.Setting

open Finset Chain

variable (P : Setting)

open Classical in
/-- 例外下标。 -/
noncomputable def ExcPos : Finset ℕ := (Finset.range (P.C.nF 10)).filter (fun i => P.Exc i)

lemma card_ExcPos : (P.ExcPos.card : ℝ) ≤ 2 ^ 140 * P.K := by
  classical
  unfold ExcPos; convert P.card_exc_le

lemma l_gap {j : ℕ} (hj : j + 1 < P.C.nF 10) (h0 : ¬ P.Exc j) (h1 : ¬ P.Exc (j + 1)) :
    P.C.l 10 (P.gate j) + 100 < P.C.l 10 (P.gate (j + 1)) := by
  have hg := P.l_growth hj h0 h1
  have hL := P.l_large h0
  have hK := P.K_ge
  have : ((P.C.l 10 (P.gate j) + 100 : ℕ) : ℝ) < P.C.l 10 (P.gate (j + 1)) := by
    push_cast
    have : (2 : ℝ) ^ 99 * 2 ^ 20 ≤ 2 ^ 99 * P.K := mul_le_mul_of_nonneg_left hK (by positivity)
    norm_num at hL this ⊢
    linarith
  exact_mod_cast this

/-- 跨度相近的门所在位置邻近例外。 -/
lemma close_near_exc {j : ℕ} (hj : j < P.C.nF 10) (hc : P.CloseF (P.gate j)) :
    P.Exc j ∨ (j + 1 < P.C.nF 10 ∧ P.Exc (j + 1)) ∨ (1 ≤ j ∧ P.Exc (j - 1)) := by
  obtain ⟨f', hf', hne, h1, h2⟩ := hc
  obtain ⟨j', hj', rfl⟩ := P.gate_surj hf'
  have hjj : j' ≠ j := fun h => hne (by rw [h])
  by_contra hno
  push_neg at hno
  obtain ⟨n0, n1, n2⟩ := hno
  rcases lt_or_gt_of_ne hjj with hlt | hgt
  · have hj1 : 1 ≤ j := by omega
    have hm : j - 1 + 1 = j := by omega
    have hgap := P.l_gap (j := j - 1) (by omega) (n2 hj1) (by rw [hm]; exact n0)
    rw [hm] at hgap
    have hmono := P.gate_l_mono (i := j') (i' := j - 1) (by omega) (by omega)
    omega
  · have hgap := P.l_gap (j := j) (by omega) n0 (n1 (by omega))
    have hmono := P.gate_l_mono (i := j + 1) (i' := j') (by omega) hj'
    omega

open Classical in
/-- 跨度与另一个 F 门相近的门。 -/
noncomputable def CloseG : Finset ℕ := (P.C.Fset 10).filter (fun f => P.CloseF f)

lemma card_CloseG : (P.CloseG.card : ℝ) ≤ 3 * (2 ^ 140 * P.K) := by
  classical
  have hsub : P.CloseG ⊆ (P.ExcPos ∪ P.ExcPos.image (· - 1) ∪ P.ExcPos.image (· + 1)).image P.gate := by
    intro f hf
    unfold CloseG at hf; rw [Finset.mem_filter] at hf
    obtain ⟨j, hj, rfl⟩ := P.gate_surj hf.1
    rw [Finset.mem_image]
    refine ⟨j, ?_, rfl⟩
    simp only [Finset.mem_union, Finset.mem_image]
    unfold ExcPos
    rcases P.close_near_exc hj hf.2 with h | ⟨h1, h⟩ | ⟨h1, h⟩
    · left; left; exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj, h⟩
    · left; right; exact ⟨j + 1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr h1, h⟩, by omega⟩
    · right; exact ⟨j - 1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), h⟩, by omega⟩
  have h1 := Finset.card_le_card hsub
  have h2 := Finset.card_image_le (s := P.ExcPos ∪ P.ExcPos.image (· - 1) ∪ P.ExcPos.image (· + 1))
    (f := P.gate)
  have h3 := Finset.card_union_le (P.ExcPos ∪ P.ExcPos.image (· - 1)) (P.ExcPos.image (· + 1))
  have h4 := Finset.card_union_le P.ExcPos (P.ExcPos.image (· - 1))
  have h5 := Finset.card_image_le (s := P.ExcPos) (f := (· - 1))
  have h6 := Finset.card_image_le (s := P.ExcPos) (f := (· + 1))
  have : P.CloseG.card ≤ 3 * P.ExcPos.card := by omega
  have h7 := P.card_ExcPos
  have : (P.CloseG.card : ℝ) ≤ 3 * (P.ExcPos.card : ℝ) := by exact_mod_cast this
  linarith

open Classical in
/-- 不干净的 F 门。 -/
noncomputable def NC : Finset ℕ := P.C.Fset 10 \ P.ClSet

lemma card_NC : (P.NC.card : ℝ) ≤ 2 ^ 23 * P.K := by
  classical
  have hsub : P.NC ⊆ P.Rm ∪ P.Rem.filter (fun j => ¬ P.Cl j) := by
    intro g hg
    unfold NC at hg
    rw [Finset.mem_sdiff, P.mem_ClSet] at hg
    rw [Finset.mem_union, Finset.mem_filter]
    by_cases hr : g ∈ P.Rm
    · exact Or.inl hr
    · right; refine ⟨?_, hg.2⟩
      unfold Rem; exact Finset.mem_sdiff.mpr ⟨hg.1, hr⟩
  have h1 := Finset.card_le_card hsub
  have h2 := Finset.card_union_le P.Rm (P.Rem.filter (fun j => ¬ P.Cl j))
  have h3 := P.card_not_Cl
  have h4 := P.card_Rm
  have h5 := P.card_Bd
  have h6 := P.nB_le' 10 le_rfl
  have hK : (1048576 : ℝ) ≤ P.K := by
    have h := P.K_ge
    calc (1048576 : ℝ) = 2 ^ 20 := by norm_num
      _ ≤ P.K := h
  have : (P.NC.card : ℝ) ≤ P.Rm.card + 4 * P.Bd.card := by
    have : P.NC.card ≤ P.Rm.card + 4 * P.Bd.card := by omega
    exact_mod_cast this
  norm_num at h6 h5 h4 ⊢
  linarith

open Classical in
/-- 例外门集合 X = NC ∪ Dead ∪ Forc。 -/
noncomputable def XS : Finset ℕ := P.NC ∪ (P.Dead ∪ P.Forc)

lemma card_XS : (P.XS.card : ℝ) ≤ 2 ^ 24 * P.K := by
  classical
  have h1 := Finset.card_union_le P.NC (P.Dead ∪ P.Forc)
  have h2 := Finset.card_union_le P.Dead P.Forc
  have h3 := P.card_NC
  have h4 := P.card_Dead
  have h5 := P.card_Forc
  have : (P.XS.card : ℝ) ≤ P.NC.card + P.Dead.card + P.Forc.card := by
    have : P.XS.card ≤ P.NC.card + P.Dead.card + P.Forc.card := by unfold XS; omega
    exact_mod_cast this
  have hK : (0 : ℝ) ≤ P.K := Nat.cast_nonneg _
  linarith

lemma mem_XS_of_eps0 {g : ℕ} (hgF : g ∈ P.C.Fset 10) (he : P.epsv g = 0) : g ∈ P.XS := by
  classical
  unfold XS
  rw [Finset.mem_union, Finset.mem_union]
  by_cases hc : P.Cl g
  · right
    by_cases hn : P.HasNext g
    · right; unfold Forc; rw [Finset.mem_filter, P.mem_ClSet]; exact ⟨hc, he, hn⟩
    · left; unfold Dead; rw [Finset.mem_filter, P.mem_ClSet]; exact ⟨hc, he, hn⟩
  · left; unfold NC; rw [Finset.mem_sdiff, P.mem_ClSet]; exact ⟨hgF, hc⟩

/-- 入口不读 U 时 U ∈ X。 -/
lemma entry_fail_mem {g : ℕ} (hg : P.Cl g) (h : P.C.bp (P.C.sp g + 1) ≠ P.C.sp g) :
    P.C.sp g ∈ P.XS := by
  obtain ⟨hb, -⟩ := P.U1_par hg
  rcases hb with hb | ⟨hb, hUF⟩
  · exact absurd hb h
  apply P.mem_XS_of_eps0 hUF
  have hspan := P.Cl_span hg
  have hje := P.Cl_j_eq hg
  have hjN := (P.Cl_pos hg).2
  have hs := P.C.sp_le_bp (P.C.sp g + 1) (by omega) (by omega)
  obtain ⟨⟨hU0, -⟩, -⟩ := (P.C.mem_Fset).mp hUF
  unfold epsv
  rw [if_neg h, if_neg (by omega)]

lemma notGood_cases {j : ℕ} (hj : j < P.C.nF 10) (h : ¬ P.Good j) :
    P.gate j ∈ P.XS ∨ (P.Cl (P.gate j) ∧ P.C.sp (P.gate j) ∈ P.XS) ∨
      (P.Cl (P.gate j) ∧ P.Cl (P.C.sp (P.gate j)) ∧ P.C.sp (P.C.sp (P.gate j)) ∈ P.XS) ∨
      (P.HasNext (P.gate j) ∧ P.nxt (P.gate j) ∈ P.XS) := by
  classical
  have hgF := P.gate_mem hj
  by_cases hc : P.Cl (P.gate j)
  swap
  · left; unfold XS NC; rw [Finset.mem_union, Finset.mem_sdiff, P.mem_ClSet]; exact Or.inl ⟨hgF, hc⟩
  by_cases he : P.epsv (P.gate j) = 0
  · left; exact P.mem_XS_of_eps0 hgF he
  by_cases hent : P.C.bp (P.C.sp (P.gate j) + 1) = P.C.sp (P.gate j)
  swap
  · right; left; exact ⟨hc, P.entry_fail_mem hc hent⟩
  by_cases hL : P.C.sp (P.gate j) ∈ P.C.Fset 10 →
      P.Cl (P.C.sp (P.gate j)) ∧
        P.C.bp (P.C.sp (P.C.sp (P.gate j)) + 1) = P.C.sp (P.C.sp (P.gate j))
  swap
  · push_neg at hL
    obtain ⟨hUF, hU⟩ := hL
    by_cases hUc : P.Cl (P.C.sp (P.gate j))
    · right; right; left; exact ⟨hc, hUc, P.entry_fail_mem hUc (hU hUc)⟩
    · right; left
      refine ⟨hc, ?_⟩
      unfold XS NC; rw [Finset.mem_union, Finset.mem_sdiff, P.mem_ClSet]; exact Or.inl ⟨hUF, hUc⟩
  by_cases hR : P.HasNext (P.gate j) → P.Cl (P.nxt (P.gate j)) ∧ 1 ≤ P.epsv (P.nxt (P.gate j))
  · exact absurd ⟨hj, hc, by omega, hent, hL, hR⟩ h
  · push_neg at hR
    obtain ⟨hn, hR⟩ := hR
    right; right; right
    refine ⟨hn, ?_⟩
    have hRF := ((P.mem_Rem).mp (P.nxt_spec hn).1).1
    by_cases hRc : P.Cl (P.nxt (P.gate j))
    · exact P.mem_XS_of_eps0 hRF (by have := hR hRc; omega)
    · unfold XS NC; rw [Finset.mem_union, Finset.mem_sdiff, P.mem_ClSet]; exact Or.inl ⟨hRF, hRc⟩

/-- 一般的计数：位置经单射映到 T 中。 -/
lemma card_filter_le_of_inj {Q : ℕ → Prop} [DecidablePred Q] (f : ℕ → ℕ) (T : Finset ℕ)
    (hmap : ∀ j, j < P.C.nF 10 → Q j → f j ∈ T)
    (hinj : ∀ a b, a < P.C.nF 10 → b < P.C.nF 10 → Q a → Q b → f a = f b → a = b) :
    ((Finset.range (P.C.nF 10)).filter Q).card ≤ T.card := by
  apply Finset.card_le_card_of_injOn f
  · intro j hj
    rw [Finset.coe_filter] at hj
    obtain ⟨h1, h2⟩ := hj
    exact hmap j (Finset.mem_range.mp h1) h2
  · intro a ha b hb hab
    rw [Finset.coe_filter] at ha hb
    exact hinj a b (Finset.mem_range.mp ha.1) (Finset.mem_range.mp hb.1) ha.2 hb.2 hab

open Classical in
lemma card_notGood :
    ((Finset.range (P.C.nF 10)).filter (fun j => ¬ P.Good j)).card ≤ 4 * P.XS.card := by
  classical
  have hsub : (Finset.range (P.C.nF 10)).filter (fun j => ¬ P.Good j) ⊆
      (Finset.range (P.C.nF 10)).filter (fun j => P.gate j ∈ P.XS) ∪
      (Finset.range (P.C.nF 10)).filter (fun j => P.Cl (P.gate j) ∧ P.C.sp (P.gate j) ∈ P.XS) ∪
      (Finset.range (P.C.nF 10)).filter (fun j => P.Cl (P.gate j) ∧ P.Cl (P.C.sp (P.gate j)) ∧
        P.C.sp (P.C.sp (P.gate j)) ∈ P.XS) ∪
      (Finset.range (P.C.nF 10)).filter (fun j => P.HasNext (P.gate j) ∧ P.nxt (P.gate j) ∈ P.XS) := by
    intro j hj
    rw [Finset.mem_filter, Finset.mem_range] at hj
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_range]
    rcases P.notGood_cases hj.1 hj.2 with h | h | h | h
    · exact Or.inl (Or.inl (Or.inl ⟨hj.1, h⟩))
    · exact Or.inl (Or.inl (Or.inr ⟨hj.1, h⟩))
    · exact Or.inl (Or.inr ⟨hj.1, h⟩)
    · exact Or.inr ⟨hj.1, h⟩
  have c1 := P.card_filter_le_of_inj (Q := fun j => P.gate j ∈ P.XS) P.gate P.XS
    (fun j _ h => h) (fun a b ha hb _ _ h => P.gate_inj ha hb h)
  have c2 := P.card_filter_le_of_inj (Q := fun j => P.Cl (P.gate j) ∧ P.C.sp (P.gate j) ∈ P.XS)
    (fun j => P.C.sp (P.gate j)) P.XS (fun j _ h => h.2)
    (fun a b ha hb qa qb h => P.gate_inj ha hb (P.next_unique qa.1.1 qb.1.1 h rfl))
  have c3 := P.card_filter_le_of_inj (Q := fun j => P.Cl (P.gate j) ∧ P.Cl (P.C.sp (P.gate j)) ∧
        P.C.sp (P.C.sp (P.gate j)) ∈ P.XS)
    (fun j => P.C.sp (P.C.sp (P.gate j))) P.XS (fun j _ h => h.2.2)
    (fun a b ha hb qa qb h => by
      have h1 : P.C.sp (P.gate a) = P.C.sp (P.gate b) := P.next_unique qa.2.1.1 qb.2.1.1 h rfl
      exact P.gate_inj ha hb (P.next_unique qa.1.1 qb.1.1 h1 rfl))
  have c4 := P.card_filter_le_of_inj (Q := fun j => P.HasNext (P.gate j) ∧ P.nxt (P.gate j) ∈ P.XS)
    (fun j => P.nxt (P.gate j)) P.XS (fun j _ h => h.2)
    (fun a b ha hb qa qb h => by
      have e1 := (P.nxt_spec qa.1).2
      have e2 := (P.nxt_spec qb.1).2
      rw [h] at e1
      exact P.gate_inj ha hb (e1.symm.trans e2))
  have u := Finset.card_le_card hsub
  have u1 := Finset.card_union_le
    ((Finset.range (P.C.nF 10)).filter (fun j => P.gate j ∈ P.XS) ∪
      (Finset.range (P.C.nF 10)).filter (fun j => P.Cl (P.gate j) ∧ P.C.sp (P.gate j) ∈ P.XS) ∪
      (Finset.range (P.C.nF 10)).filter (fun j => P.Cl (P.gate j) ∧ P.Cl (P.C.sp (P.gate j)) ∧
        P.C.sp (P.C.sp (P.gate j)) ∈ P.XS))
    ((Finset.range (P.C.nF 10)).filter (fun j => P.HasNext (P.gate j) ∧ P.nxt (P.gate j) ∈ P.XS))
  have u2 := Finset.card_union_le
    ((Finset.range (P.C.nF 10)).filter (fun j => P.gate j ∈ P.XS) ∪
      (Finset.range (P.C.nF 10)).filter (fun j => P.Cl (P.gate j) ∧ P.C.sp (P.gate j) ∈ P.XS))
    ((Finset.range (P.C.nF 10)).filter (fun j => P.Cl (P.gate j) ∧ P.Cl (P.C.sp (P.gate j)) ∧
        P.C.sp (P.C.sp (P.gate j)) ∈ P.XS))
  have u3 := Finset.card_union_le
    ((Finset.range (P.C.nF 10)).filter (fun j => P.gate j ∈ P.XS))
    ((Finset.range (P.C.nF 10)).filter (fun j => P.Cl (P.gate j) ∧ P.C.sp (P.gate j) ∈ P.XS))
  omega

open Classical in
lemma card_goodNear :
    ((Finset.range (P.C.nF 10)).filter (fun j => P.Good j ∧ P.Near j)).card ≤ 2 * P.CloseG.card := by
  classical
  have hsub : (Finset.range (P.C.nF 10)).filter (fun j => P.Good j ∧ P.Near j) ⊆
      (Finset.range (P.C.nF 10)).filter (fun j => P.Cl (P.gate j) ∧ P.C.sp (P.gate j) ∈ P.CloseG) ∪
      (Finset.range (P.C.nF 10)).filter (fun j => P.HasNext (P.gate j) ∧
        P.nxt (P.gate j) ∈ P.CloseG) := by
    intro j hj
    rw [Finset.mem_filter, Finset.mem_range] at hj
    obtain ⟨hjn, hG, hN⟩ := hj
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_range]
    unfold CloseG
    rcases hN with ⟨hF, hc⟩ | ⟨hn, hc⟩
    · left; exact ⟨hjn, hG.2.1, Finset.mem_filter.mpr ⟨hF, hc⟩⟩
    · right; exact ⟨hjn, hn, Finset.mem_filter.mpr ⟨((P.mem_Rem).mp (P.nxt_spec hn).1).1, hc⟩⟩
  have c1 := P.card_filter_le_of_inj (Q := fun j => P.Cl (P.gate j) ∧ P.C.sp (P.gate j) ∈ P.CloseG)
    (fun j => P.C.sp (P.gate j)) P.CloseG (fun j _ h => h.2)
    (fun a b ha hb qa qb h => P.gate_inj ha hb (P.next_unique qa.1.1 qb.1.1 h rfl))
  have c2 := P.card_filter_le_of_inj (Q := fun j => P.HasNext (P.gate j) ∧ P.nxt (P.gate j) ∈ P.CloseG)
    (fun j => P.nxt (P.gate j)) P.CloseG (fun j _ h => h.2)
    (fun a b ha hb qa qb h => by
      have e1 := (P.nxt_spec qa.1).2
      have e2 := (P.nxt_spec qb.1).2
      rw [h] at e1
      exact P.gate_inj ha hb (e1.symm.trans e2))
  have u := Finset.card_le_card hsub
  have u1 := Finset.card_union_le
    ((Finset.range (P.C.nF 10)).filter (fun j => P.Cl (P.gate j) ∧ P.C.sp (P.gate j) ∈ P.CloseG))
    ((Finset.range (P.C.nF 10)).filter (fun j => P.HasNext (P.gate j) ∧ P.nxt (P.gate j) ∈ P.CloseG))
  omega

open Classical in
/-- 坏位置。 -/
noncomputable def BadPos : Finset ℕ :=
  (Finset.range (P.C.nF 10)).filter (fun j => P.Exc j ∨ ¬ P.Good j ∨ (P.Good j ∧ P.Near j))

lemma card_BadPos : (P.BadPos.card : ℝ) ≤ 2 ^ 143 * P.K := by
  classical
  have hsub : P.BadPos ⊆ P.ExcPos ∪ (Finset.range (P.C.nF 10)).filter (fun j => ¬ P.Good j) ∪
      (Finset.range (P.C.nF 10)).filter (fun j => P.Good j ∧ P.Near j) := by
    intro j hj
    unfold BadPos at hj; unfold ExcPos
    simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_range] at hj ⊢
    rcases hj.2 with h | h | h
    · exact Or.inl (Or.inl ⟨hj.1, h⟩)
    · exact Or.inl (Or.inr ⟨hj.1, h⟩)
    · exact Or.inr ⟨hj.1, h⟩
  have u := Finset.card_le_card hsub
  have u1 := Finset.card_union_le (P.ExcPos ∪ (Finset.range (P.C.nF 10)).filter (fun j => ¬ P.Good j))
    ((Finset.range (P.C.nF 10)).filter (fun j => P.Good j ∧ P.Near j))
  have u2 := Finset.card_union_le P.ExcPos ((Finset.range (P.C.nF 10)).filter (fun j => ¬ P.Good j))
  have c1 := P.card_notGood
  have c2 := P.card_goodNear
  have r1 := P.card_ExcPos
  have r2 := P.card_XS
  have r3 := P.card_CloseG
  have : (P.BadPos.card : ℝ) ≤ P.ExcPos.card + 4 * P.XS.card + 2 * P.CloseG.card := by
    have : P.BadPos.card ≤ P.ExcPos.card + 4 * P.XS.card + 2 * P.CloseG.card := by omega
    exact_mod_cast this
  have hK : (0 : ℝ) ≤ P.K := Nat.cast_nonneg _
  norm_num at r1 r2 r3 ⊢
  linarith

lemma notCert_cases {p : ℕ} (hp : p < P.C.nF 10) (h : ¬ P.Cert p) :
    p < 19 ∨ P.C.nF 10 ≤ p + 1 ∨ ∃ j ∈ P.BadPos, j ≤ p + 1 ∧ p ≤ j + 19 := by
  classical
  by_contra hno
  push_neg at hno
  obtain ⟨h19, hlt, hbad⟩ := hno
  have good : ∀ k, k ≤ 20 → ¬ P.Exc (p - 19 + k) ∧ P.Good (p - 19 + k) ∧ ¬ P.Near (p - 19 + k) := by
    intro k hk
    have hnot : p - 19 + k ∉ P.BadPos := by
      intro hm
      have := hbad _ hm (by omega)
      omega
    unfold BadPos at hnot
    rw [Finset.mem_filter, Finset.mem_range] at hnot
    push_neg at hnot
    obtain ⟨h1, h2, h3⟩ := hnot (by omega)
    exact ⟨h1, h2, h3 h2⟩
  apply h
  refine ⟨h19, ⟨by omega, fun k hk => (good k (by omega)).2.1.2.1, fun k hk => (good k hk).1⟩,
    fun j hj => ⟨(good j (by omega)).2.1, (good j (by omega)).2.2⟩⟩

open Classical in
lemma card_notCert :
    (((Finset.range (P.C.nF 10)).filter (fun p => ¬ P.Cert p)).card : ℝ) ≤ 2 ^ 148 * P.K := by
  classical
  have hsub : (Finset.range (P.C.nF 10)).filter (fun p => ¬ P.Cert p) ⊆
      Finset.range 19 ∪ {P.C.nF 10 - 1} ∪ P.BadPos.biUnion (fun j => Finset.Icc (j - 1) (j + 19)) := by
    intro p hp
    rw [Finset.mem_filter, Finset.mem_range] at hp
    simp only [Finset.mem_union, Finset.mem_range, Finset.mem_singleton, Finset.mem_biUnion,
      Finset.mem_Icc]
    rcases P.notCert_cases hp.1 hp.2 with h | h | ⟨j, hj, h1, h2⟩
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr (by omega))
    · exact Or.inr ⟨j, hj, by omega, h2⟩
  have u := Finset.card_le_card hsub
  have u1 := Finset.card_union_le (Finset.range 19 ∪ {P.C.nF 10 - 1})
    (P.BadPos.biUnion (fun j => Finset.Icc (j - 1) (j + 19)))
  have u2 := Finset.card_union_le (Finset.range 19) {P.C.nF 10 - 1}
  have u3 := Finset.card_biUnion_le (s := P.BadPos) (t := fun j => Finset.Icc (j - 1) (j + 19))
  have u4 : ∑ j ∈ P.BadPos, (Finset.Icc (j - 1) (j + 19)).card ≤ ∑ j ∈ P.BadPos, 21 := by
    apply Finset.sum_le_sum; intro j _; rw [Nat.card_Icc]; omega
  rw [Finset.sum_const, smul_eq_mul] at u4
  simp only [Finset.card_range, Finset.card_singleton] at u2
  have hb := P.card_BadPos
  have hK : (1048576 : ℝ) ≤ P.K := by
    have h := P.K_ge
    calc (1048576 : ℝ) = 2 ^ 20 := by norm_num
      _ ≤ P.K := h
  have : (((Finset.range (P.C.nF 10)).filter (fun p => ¬ P.Cert p)).card : ℝ) ≤
      20 + 21 * P.BadPos.card := by
    have : ((Finset.range (P.C.nF 10)).filter (fun p => ¬ P.Cert p)).card ≤
        20 + 21 * P.BadPos.card := by omega
    exact_mod_cast this
  norm_num at hb ⊢
  linarith

open Classical in
/-- 以 q 为物理邻居的位置至多两个。 -/
lemma card_partners (q : ℕ) :
    ((Finset.range (P.C.nF 10)).filter (fun p =>
      (P.gate q = P.C.sp (P.gate p) ∧ P.Cl (P.gate p)) ∨
        (P.HasNext (P.gate p) ∧ P.gate q = P.nxt (P.gate p)))).card ≤ 2 := by
  classical
  rw [Finset.filter_or]
  have h1 : ((Finset.range (P.C.nF 10)).filter (fun p =>
      P.gate q = P.C.sp (P.gate p) ∧ P.Cl (P.gate p))).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro a ha b hb
    rw [Finset.mem_filter, Finset.mem_range] at ha hb
    exact P.gate_inj ha.1 hb.1 (P.next_unique ha.2.2.1 hb.2.2.1 ha.2.1.symm hb.2.1.symm)
  have h2 : ((Finset.range (P.C.nF 10)).filter (fun p =>
      P.HasNext (P.gate p) ∧ P.gate q = P.nxt (P.gate p))).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro a ha b hb
    rw [Finset.mem_filter, Finset.mem_range] at ha hb
    have e1 := (P.nxt_spec ha.2.1).2
    have e2 := (P.nxt_spec hb.2.1).2
    rw [← ha.2.2] at e1; rw [← hb.2.2] at e2
    exact P.gate_inj ha.1 hb.1 (e1.symm.trans e2)
  have := Finset.card_union_le ((Finset.range (P.C.nF 10)).filter (fun p =>
      P.gate q = P.C.sp (P.gate p) ∧ P.Cl (P.gate p)))
    ((Finset.range (P.C.nF 10)).filter (fun p =>
      P.HasNext (P.gate p) ∧ P.gate q = P.nxt (P.gate p)))
  omega

open Classical in
/-- 第 3 节的计数：非普通位置不超过 2^{300} K 个。 -/
theorem card_not_Ord :
    (((Finset.range (P.C.nF 10)).filter (fun p => ¬ P.Ord p)).card : ℝ) ≤ 2 ^ 300 * P.K := by
  classical
  set NCt := (Finset.range (P.C.nF 10)).filter (fun p => ¬ P.Cert p) with hNCt
  have hsub : (Finset.range (P.C.nF 10)).filter (fun p => ¬ P.Ord p) ⊆
      NCt ∪ NCt.biUnion (fun q => (Finset.range (P.C.nF 10)).filter (fun p =>
        (P.gate q = P.C.sp (P.gate p) ∧ P.Cl (P.gate p)) ∨
          (P.HasNext (P.gate p) ∧ P.gate q = P.nxt (P.gate p)))) := by
    intro p hp
    rw [Finset.mem_filter, Finset.mem_range] at hp
    rw [Finset.mem_union, Finset.mem_biUnion]
    by_cases hc : P.Cert p
    · right
      have hS : ¬ P.StructOK p := fun hs => hp.2 ⟨hc, hs⟩
      obtain ⟨q, hq, hnq, hrel⟩ := P.charge hc hS
      exact ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hq, hnq⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hp.1, hrel⟩⟩
    · left; exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hp.1, hc⟩
  have u := Finset.card_le_card hsub
  have u1 := Finset.card_union_le NCt (NCt.biUnion (fun q => (Finset.range (P.C.nF 10)).filter
    (fun p => (P.gate q = P.C.sp (P.gate p) ∧ P.Cl (P.gate p)) ∨
      (P.HasNext (P.gate p) ∧ P.gate q = P.nxt (P.gate p)))))
  have u2 := Finset.card_biUnion_le (s := NCt) (t := fun q => (Finset.range (P.C.nF 10)).filter
    (fun p => (P.gate q = P.C.sp (P.gate p) ∧ P.Cl (P.gate p)) ∨
      (P.HasNext (P.gate p) ∧ P.gate q = P.nxt (P.gate p))))
  have u3 : ∑ q ∈ NCt, ((Finset.range (P.C.nF 10)).filter (fun p =>
      (P.gate q = P.C.sp (P.gate p) ∧ P.Cl (P.gate p)) ∨
        (P.HasNext (P.gate p) ∧ P.gate q = P.nxt (P.gate p)))).card ≤ ∑ q ∈ NCt, 2 :=
    Finset.sum_le_sum (fun q _ => P.card_partners q)
  rw [Finset.sum_const, smul_eq_mul] at u3
  have hc := P.card_notCert
  rw [← hNCt] at hc
  have hK := P.K_ge
  have : (((Finset.range (P.C.nF 10)).filter (fun p => ¬ P.Ord p)).card : ℝ) ≤ 3 * NCt.card := by
    have : ((Finset.range (P.C.nF 10)).filter (fun p => ¬ P.Ord p)).card ≤ 3 * NCt.card := by omega
    exact_mod_cast this
  have hK0 : (0 : ℝ) ≤ P.K := Nat.cast_nonneg _
  have e1 : (3 : ℝ) * 2 ^ 148 ≤ 2 ^ 150 := by norm_num
  have e2 : (2 : ℝ) ^ 150 ≤ 2 ^ 300 := pow_le_pow_right₀ (by norm_num) (by norm_num)
  calc (((Finset.range (P.C.nF 10)).filter (fun p => ¬ P.Ord p)).card : ℝ)
      ≤ 3 * NCt.card := this
    _ ≤ 3 * (2 ^ 148 * P.K) := by linarith
    _ = (3 * 2 ^ 148) * P.K := by ring
    _ ≤ 2 ^ 150 * P.K := mul_le_mul_of_nonneg_right e1 hK0
    _ ≤ 2 ^ 300 * P.K := mul_le_mul_of_nonneg_right e2 hK0

/-- 普通位置的性质：好位置、结构上无相互作用、(8)。 -/
theorem Ord_spec {p : ℕ} (h : P.Ord p) :
    P.Good p ∧ P.StructOK p ∧ P.Lf p * P.Rf p = 1 ∧ P.Rval p = (1 / 2 : ℝ) ^ P.wexp p ∧
      P.Rval (p + 1) = ((1 / 2 : ℝ) ^ P.wexp p) ^ 2 :=
  ⟨P.Cert_good h.1, h.2, (P.eight h.1).1, (P.eight h.1).2.1, (P.eight h.1).2.2⟩

end Scholz.Setting
