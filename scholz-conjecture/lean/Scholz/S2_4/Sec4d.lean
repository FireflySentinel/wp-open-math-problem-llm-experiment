module

public import Scholz.S2_4.Sec4c
public import Scholz.S2_4.Alt13Proof

@[expose] public section

/-!
# 第 4.1 节：骨架路径数界、普通段宽度翻倍与 (13)

* `NonOrdF`：非普通 F 门集合，大小不超过 `2^{300} K`。
* `BranchSet`：压缩图中的分叉节点（不在普通段内部、非段顶、两父不同），大小不超过 `2^{302} K`。
* `card_Skel_N`：骨架路径数 `|Skel N| ≤ 2^{2^{302} K} < 2^{2^{330} K}`。
* `two_mul_wOf_le`、`wexp_succ_of_Ord`：普通段宽度两两至少差一倍，连续普通段依次翻倍。
* `alt_bound_run`：将 `Alt13.statement_holds` 应用于 `eq12`，得每条骨架路径沿连续普通段的交替次数上界 (13)。
-/

namespace Scholz.Setting

open Finset Chain

variable (P : Setting)

section BranchAndCount

open Classical in
/-- 非普通 F 门集合。 -/
noncomputable def NonOrdF : Finset ℕ := P.C.Fset 10 \ P.OrdGates

lemma mem_NonOrdF {g : ℕ} : g ∈ P.NonOrdF ↔ g ∈ P.C.Fset 10 ∧ ¬ P.OrdG g := by
  classical
  simp [NonOrdF, mem_OrdGates]

open Classical in
lemma card_NonOrdF_eq :
    P.NonOrdF.card = ((Finset.range (P.C.nF 10)).filter (fun p => ¬ P.Ord p)).card := by
  classical
  have hsub : P.NonOrdF = ((Finset.range (P.C.nF 10)).filter (fun p => ¬ P.Ord p)).image P.gate := by
    ext g
    simp only [mem_NonOrdF, Finset.mem_image, Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨hgF, hng⟩
      obtain ⟨p, hp, rfl⟩ := P.gate_surj hgF
      exact ⟨p, ⟨hp, fun ho => hng ⟨p, hp, rfl, ho⟩⟩, rfl⟩
    · rintro ⟨p, ⟨hp, hno⟩, rfl⟩
      refine ⟨P.gate_mem hp, ?_⟩
      rintro ⟨p', hp', he, ho'⟩
      have := P.gate_inj hp' hp he
      subst this; exact hno ho'
  rw [hsub, Finset.card_image_of_injOn]
  intro a ha b hb he
  simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_range] at ha hb
  exact P.gate_inj ha.1 hb.1 he

lemma card_NonOrdF_le_real : (P.NonOrdF.card : ℝ) ≤ 2 ^ 300 * P.K := by
  rw [P.card_NonOrdF_eq]
  exact P.card_not_Ord

lemma card_NonOrdF_le : P.NonOrdF.card ≤ 2 ^ 300 * P.K := by
  have h := P.card_NonOrdF_le_real
  exact_mod_cast h

open Classical in
/-- 压缩图中的分叉节点：非普通段内部、非段顶、两父不同。 -/
noncomputable def BranchSet : Finset ℕ :=
  (Finset.Icc 1 P.C.N).filter (fun u => ¬ P.Inner u ∧ ¬ P.IsTop u ∧ P.C.bp u ≠ P.C.sp u)

lemma mem_BranchSet {u : ℕ} :
    u ∈ P.BranchSet ↔ 1 ≤ u ∧ u ≤ P.C.N ∧ ¬ P.Inner u ∧ ¬ P.IsTop u ∧ P.C.bp u ≠ P.C.sp u := by
  classical
  simp [BranchSet, and_assoc]

lemma mem_F_or_B_or_G {u : ℕ} (h1 : 1 ≤ u) (hN : u ≤ P.C.N) :
    u ∈ P.C.Fset 10 ∨ u ∈ P.C.Bset 10 ∨ u ∈ P.C.Gset 10 := by
  by_cases hg : (10 : ℝ) ≤ P.C.g u
  · left; exact (P.C.mem_Fset).mpr ⟨⟨by omega, hN⟩, hg⟩
  · push Not at hg
    by_cases hδ : (1 / 4 : ℝ) ≤ P.C.δ u
    · right; left; exact (P.C.mem_Bset).mpr ⟨⟨by omega, hN⟩, hg, hδ⟩
    · push Not at hδ
      right; right; exact (P.C.mem_Gset).mpr ⟨⟨by omega, hN⟩, hg, hδ⟩

lemma BranchSet_subset :
    P.BranchSet ⊆ (P.NonOrdF ∪ P.C.Bset 10) ∪ (P.NonOrdF ∪ P.C.Bset 10).image (· + 1) := by
  classical
  intro u hu
  obtain ⟨h1, hN, hI, hT, hne⟩ := (P.mem_BranchSet).mp hu
  rcases P.mem_F_or_B_or_G h1 hN with hF | hB | hG
  · apply Finset.mem_union_left
    apply Finset.mem_union_left
    refine (P.mem_NonOrdF).mpr ⟨hF, fun ho => ?_⟩
    rcases P.OrdG_eps ho with he | he
    · apply hI
      refine ⟨u, ho, P.sp_lt_g ho, ?_⟩
      simp [topOf, he]
    · apply hT
      refine ⟨u, ho, ?_⟩
      simp [topOf, he]
  · exact Finset.mem_union_left _ (Finset.mem_union_right _ hB)
  · apply Finset.mem_union_right
    have hsp_le := P.C.sp_le_bp u (by omega) hN
    have hbp_lt := P.C.bp_lt u (by omega) hN
    have hsp_lt : P.C.sp u < u - 1 := by omega
    have hu1 : 1 ≤ u - 1 := by omega
    have hu_eq : (u - 1) + 1 = u := by omega
    refine Finset.mem_image.mpr ⟨u - 1, ?_, hu_eq⟩
    rcases P.mem_F_or_B_or_G hu1 (by omega) with hF' | hB' | hG'
    · apply Finset.mem_union_left
      refine (P.mem_NonOrdF).mpr ⟨hF', fun ho => ?_⟩
      rcases P.OrdG_eps ho with he | he
      · apply hT
        refine ⟨u - 1, ho, ?_⟩
        simp [topOf, he, hu_eq]
      · obtain ⟨hbT, -, hT2⟩ := P.top_par ho
        rw [hu_eq] at hbT hT2
        exact hne (hbT.trans (hT2 he).symm)
    · exact Finset.mem_union_right _ hB'
    · exfalso
      have hlayer1 := P.C.G_sp_layer hG
      have hlayer2 := P.C.h_of_mem_G hG
      have hlt := P.C.G_lt_layer hG' hsp_lt
      omega

lemma card_BranchSet_le : P.BranchSet.card ≤ 2 ^ 302 * P.K := by
  classical
  have hsub := Finset.card_le_card P.BranchSet_subset
  set S := P.NonOrdF ∪ P.C.Bset 10
  have h1 := Finset.card_union_le S (S.image (· + 1))
  have h2 := Finset.card_image_le (s := S) (f := (· + 1))
  have h3 : S.card ≤ P.NonOrdF.card + (P.C.Bset 10).card := Finset.card_union_le _ _
  have hNO := P.card_NonOrdF_le
  have hB_real := P.nB_le' 10 le_rfl
  have hK := P.hK
  have hB_le : (P.C.Bset 10).card ≤ 2 ^ 10 * P.K := by
    change P.C.nB 10 ≤ 2 ^ 10 * P.K
    have : (P.C.nB 10 : ℝ) ≤ (2 ^ 10 * P.K : ℕ) := by
      have hKr : (2 ^ 20 : ℝ) ≤ P.K := by exact_mod_cast hK
      push_cast at hB_real ⊢
      linarith
    exact_mod_cast this
  have h4 : P.BranchSet.card ≤ 2 * (P.NonOrdF.card + (P.C.Bset 10).card) := by omega
  have hpow : 2 * (2 ^ 300 + 2 ^ 10) ≤ 2 ^ 302 := by
    have h10 : 2 ^ 10 ≤ 2 ^ 300 := Nat.pow_le_pow_right (by norm_num) (by norm_num)
    calc 2 * (2 ^ 300 + 2 ^ 10) ≤ 2 * (2 ^ 300 + 2 ^ 300) :=
          Nat.mul_le_mul_left 2 (Nat.add_le_add_left h10 _)
      _ = 2 ^ 300 * 2 ^ 2 := by ring
      _ = 2 ^ 302 := by rw [← pow_add]
  calc P.BranchSet.card ≤ 2 * (P.NonOrdF.card + (P.C.Bset 10).card) := h4
    _ ≤ 2 * (2 ^ 300 * P.K + 2 ^ 10 * P.K) := Nat.mul_le_mul_left 2 (Nat.add_le_add hNO hB_le)
    _ = (2 * (2 ^ 300 + 2 ^ 10)) * P.K := by ring
    _ ≤ 2 ^ 302 * P.K := Nat.mul_le_mul_right P.K hpow

lemma card_Skel_le_pow_branch :
    ∀ u, u ≤ P.C.N → ¬ P.Inner u → (P.Skel u).card ≤ 2 ^ (P.BranchSet.filter (· ≤ u)).card := by
  classical
  intro u
  induction u using Nat.strong_induction_on with
  | _ u ih =>
    intro huN hI
    by_cases h0 : u = 0
    · subst h0; rw [P.Skel_zero, Finset.card_singleton]; exact Nat.one_le_two_pow
    by_cases ht : P.IsTop u
    · obtain ⟨hg, -⟩ := P.segOf_spec ht
      have hlt := P.segOf_lt ht
      rw [P.Skel_top h0 ht, Finset.card_image_of_injective _ (fun _ _ h => List.cons_injective h)]
      calc (P.Skel (P.C.sp (P.segOf u))).card
          ≤ 2 ^ (P.BranchSet.filter (· ≤ P.C.sp (P.segOf u))).card :=
            ih _ hlt (by omega) (P.not_inner_sp hg)
        _ ≤ 2 ^ (P.BranchSet.filter (· ≤ u)).card := by
            apply Nat.pow_le_pow_right (by omega)
            apply Finset.card_le_card
            intro x hx
            simp only [Finset.mem_filter] at hx ⊢
            exact ⟨hx.1, by omega⟩
    · have hu0 : 0 < u := Nat.pos_of_ne_zero h0
      obtain ⟨hIb, hIs⟩ := P.not_inner_parents hu0 huN hI ht
      have hbp := P.C.bp_lt u hu0 huN
      have hsp := P.C.sp_lt hu0 huN
      rw [P.Skel_norm h0 ht huN, Finset.card_image_of_injective _ (fun _ _ h => List.cons_injective h)]
      by_cases hbs : P.C.bp u = P.C.sp u
      · rw [hbs, Finset.union_self]
        calc (P.Skel (P.C.sp u)).card
            ≤ 2 ^ (P.BranchSet.filter (· ≤ P.C.sp u)).card := ih _ hsp (by omega) hIs
          _ ≤ 2 ^ (P.BranchSet.filter (· ≤ u)).card := by
              apply Nat.pow_le_pow_right (by omega)
              apply Finset.card_le_card
              intro x hx
              simp only [Finset.mem_filter] at hx ⊢
              exact ⟨hx.1, by omega⟩
      · have huB : u ∈ P.BranchSet.filter (· ≤ u) :=
          Finset.mem_filter.mpr ⟨(P.mem_BranchSet).mpr ⟨by omega, huN, hI, ht, hbs⟩, le_rfl⟩
        have hcard_lt : ∀ v, v < u →
            (P.BranchSet.filter (· ≤ v)).card + 1 ≤ (P.BranchSet.filter (· ≤ u)).card := by
          intro v hv
          have hsub : P.BranchSet.filter (· ≤ v) ⊆ (P.BranchSet.filter (· ≤ u)).erase u := by
            intro x hx
            simp only [Finset.mem_filter, Finset.mem_erase] at hx ⊢
            exact ⟨by omega, hx.1, by omega⟩
          have hc := Finset.card_le_card hsub
          rw [Finset.card_erase_of_mem huB] at hc
          have hpos : 1 ≤ (P.BranchSet.filter (· ≤ u)).card := Finset.card_pos.mpr ⟨u, huB⟩
          omega
        set k := (P.BranchSet.filter (· ≤ u)).card
        have hk1 : 1 ≤ k := Finset.card_pos.mpr ⟨u, huB⟩
        have hb1 : (P.Skel (P.C.bp u)).card ≤ 2 ^ (k - 1) :=
          le_trans (ih _ hbp (by omega) hIb)
            (Nat.pow_le_pow_right (by omega) (by have := hcard_lt _ hbp; omega))
        have hs1 : (P.Skel (P.C.sp u)).card ≤ 2 ^ (k - 1) :=
          le_trans (ih _ hsp (by omega) hIs)
            (Nat.pow_le_pow_right (by omega) (by have := hcard_lt _ hsp; omega))
        have hu_le := Finset.card_union_le (P.Skel (P.C.bp u)) (P.Skel (P.C.sp u))
        have hpow : 2 ^ (k - 1) + 2 ^ (k - 1) = 2 ^ k := by
          have : k = (k - 1) + 1 := by omega
          conv_rhs => rw [this, pow_succ]
          omega
        omega

/-- 骨架路径数上界：`|Skel N| ≤ 2^{2^{302} K}`。 -/
theorem card_Skel_N : (P.Skel P.C.N).card ≤ 2 ^ (2 ^ 302 * P.K) := by
  calc (P.Skel P.C.N).card
      ≤ 2 ^ (P.BranchSet.filter (· ≤ P.C.N)).card := P.card_Skel_le_pow_branch P.C.N le_rfl P.not_inner_N
    _ ≤ 2 ^ P.BranchSet.card := Nat.pow_le_pow_right (by omega) (Finset.card_filter_le _ _)
    _ ≤ 2 ^ (2 ^ 302 * P.K) := Nat.pow_le_pow_right (by omega) P.card_BranchSet_le

theorem card_Skel_N_lt : (P.Skel P.C.N).card < 2 ^ (2 ^ 330 * P.K) := by
  have h := P.card_Skel_N
  have hKpos : 0 < P.K := lt_of_lt_of_le (by positivity) P.hK
  have hlt : 2 ^ 302 * P.K < 2 ^ 330 * P.K :=
    Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_right (by norm_num) (by norm_num)) hKpos
  exact lt_of_le_of_lt h (Nat.pow_lt_pow_right (by norm_num) hlt)

lemma Skel_nonempty : ∀ u, u ≤ P.C.N → ¬ P.Inner u → (P.Skel u).Nonempty := by
  intro u
  induction u using Nat.strong_induction_on with
  | _ u ih =>
    intro huN hI
    by_cases h0 : u = 0
    · subst h0; rw [P.Skel_zero]; exact Finset.singleton_nonempty _
    by_cases ht : P.IsTop u
    · obtain ⟨hg, -⟩ := P.segOf_spec ht
      have hlt := P.segOf_lt ht
      rw [P.Skel_top h0 ht]
      exact (ih _ hlt (by omega) (P.not_inner_sp hg)).image _
    · have hu0 : 0 < u := Nat.pos_of_ne_zero h0
      obtain ⟨hIb, -⟩ := P.not_inner_parents hu0 huN hI ht
      have hbp := P.C.bp_lt u hu0 huN
      rw [P.Skel_norm h0 ht huN]
      exact ((ih _ hbp (by omega) hIb).mono Finset.subset_union_left).image _

end BranchAndCount

section WidthsAndAlt13

lemma wOf_gate (p : ℕ) : P.wOf (P.gate p) = P.wexp p := rfl

lemma one_le_wOf {g : ℕ} (hg : P.OrdG g) : 1 ≤ P.wOf g := by
  have hc := P.OrdG_Cl hg
  have hspan := P.Cl_span hc
  have he := P.epsv_le_two g
  unfold wOf Chain.l
  omega

lemma Yi_mono {i j : ℕ} (hij : i ≤ j) : P.Yi i ≤ P.Yi j := by
  unfold Yi Chain.Ycnt
  apply Finset.sum_le_sum_of_subset
  apply Finset.powerset_mono.mpr
  intro g hg
  unfold Iset at hg ⊢
  rw [Finset.mem_image] at hg ⊢
  obtain ⟨k, hk, rfl⟩ := hg
  exact ⟨k, Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp hk) hij), rfl⟩

lemma Rval_anti {i j : ℕ} (hij : i ≤ j) : P.Rval j ≤ P.Rval i := by
  unfold Rval
  have h := P.Yi_mono hij
  have h2n : (0 : ℝ) < 2 ^ P.n := by positivity
  have hdiv : (P.Yi i : ℝ) / 2 ^ P.n ≤ (P.Yi j : ℝ) / 2 ^ P.n :=
    div_le_div_of_nonneg_right (by exact_mod_cast h) h2n.le
  linarith

lemma Rval_nF : P.Rval (P.C.nF 10) = (1 / 2 : ℝ) ^ P.n := by
  unfold Rval Yi Chain.Ycnt
  rw [P.Iset_full, ← P.C.a_N_eq_sum 10, P.hY]
  have h1 : 1 ≤ 2 ^ P.n := Nat.one_le_two_pow
  rw [Nat.cast_sub h1]
  push_cast
  rw [one_div_pow]
  have h2n : (2 : ℝ) ^ P.n ≠ 0 := by positivity
  field_simp
  ring

lemma half_pow_le_iff {a b : ℕ} : (1 / 2 : ℝ) ^ a ≤ (1 / 2 : ℝ) ^ b ↔ b ≤ a := by
  rw [one_div_pow, one_div_pow, one_div_le_one_div (by positivity) (by positivity)]
  constructor
  · intro h
    by_contra hlt; push Not at hlt
    have : (2 : ℝ) ^ a < (2 : ℝ) ^ b := pow_lt_pow_right₀ (by norm_num) hlt
    linarith
  · intro h
    exact pow_le_pow_right₀ (by norm_num) h

lemma half_pow_eq_iff {a b : ℕ} : (1 / 2 : ℝ) ^ a = (1 / 2 : ℝ) ^ b ↔ a = b := by
  constructor
  · intro h
    have h1 := half_pow_le_iff.mp h.le
    have h2 := half_pow_le_iff.mp h.symm.le
    omega
  · rintro rfl; rfl

/-- 普通段宽度：严格较晚者至少是较早者的两倍。 -/
lemma two_mul_wexp_le {p p' : ℕ} (hlt : p < p') (ho : P.Ord p) (ho' : P.Ord p') :
    2 * P.wexp p ≤ P.wexp p' := by
  have h1 := (P.Ord_spec ho).2.2.2.2
  have h2 := (P.Ord_spec ho').2.2.2.1
  have hanti := P.Rval_anti (show p + 1 ≤ p' by omega)
  rw [h1, h2, ← pow_mul, mul_comm (P.wexp p) 2] at hanti
  exact half_pow_le_iff.mp hanti

/-- 连续两个普通段：后一宽度恰为前一宽度的两倍。 -/
lemma wexp_succ_of_Ord {p : ℕ} (ho : P.Ord p) (ho1 : P.Ord (p + 1)) :
    P.wexp (p + 1) = 2 * P.wexp p := by
  have h1 := (P.Ord_spec ho).2.2.2.2
  have h2 := (P.Ord_spec ho1).2.2.2.1
  rw [h2, ← pow_mul, mul_comm (P.wexp p) 2] at h1
  exact half_pow_eq_iff.mp h1

/-- 不同普通段的宽度两两至少相差一倍。 -/
lemma two_mul_wOf_le {g g' : ℕ} (hg : P.OrdG g) (hg' : P.OrdG g') (hne : g ≠ g') :
    2 * P.wOf g ≤ P.wOf g' ∨ 2 * P.wOf g' ≤ P.wOf g := by
  obtain ⟨p, -, rfl, ho⟩ := hg
  obtain ⟨p', -, rfl, ho'⟩ := hg'
  have hpne : p ≠ p' := fun h => hne (by rw [h])
  rcases lt_or_gt_of_ne hpne with hlt | hgt
  · left; exact P.two_mul_wexp_le hlt ho ho'
  · right; exact P.two_mul_wexp_le hgt ho' ho

lemma mem_passG_iff {π : List ℕ} {g : ℕ} (hg : P.OrdG g) :
    g ∈ P.passG π ↔ P.topOf g ∈ π := by
  classical
  simp [passG, mem_OrdGates, hg]

/-- (13)：在任意连续普通段 `[a, b)` 上，每条骨架路径经过/不经过的交替次数受 `(10 P₀)^{2J+10}` 控制。 -/
theorem alt_bound_run {a b : ℕ} (hab : a < b) (hb : b ≤ P.C.nF 10)
    (hord : ∀ k, a ≤ k → k < b → P.Ord k) {π : List ℕ} (hπ : π ∈ P.Skel P.C.N) :
    ((Finset.range (b - a - 1)).filter
        (fun k => ¬ ((P.gate (a + k) ∈ P.passG π) ↔ (P.gate (a + k + 1) ∈ P.passG π)))).card <
      (10 * (1000 * ((P.Skel P.C.N).card + 1))) ^ (2 * (P.Skel P.C.N).card + 10) := by
  classical
  let ι := {p : List ℕ // p ∈ P.Skel P.C.N}
  let S := {g : ℕ // g ∈ P.OrdGates}
  let aF : ι → ℕ := fun p => P.dbl p.1
  let IF : ι → Finset S := fun p => (P.passG p.1).subtype (· ∈ P.OrdGates)
  let wF : S → ℕ := fun s => P.wOf s.1
  have hw1 : ∀ s : S, 1 ≤ wF s := fun s => P.one_le_wOf ((P.mem_OrdGates).mp s.2)
  have hw2 : ∀ s s' : S, s ≠ s' → 2 * wF s ≤ wF s' ∨ 2 * wF s' ≤ wF s := by
    intro s s' hne
    exact P.two_mul_wOf_le ((P.mem_OrdGates).mp s.2) ((P.mem_OrdGates).mp s'.2)
      (fun h => hne (Subtype.ext h))
  have hsum : ∑ p : ι, 2 ^ aF p * ∏ s ∈ IF p, (2 ^ wF s + 1) = 2 ^ P.n - 1 := by
    rw [← P.eq12]
    rw [← Finset.sum_coe_sort (P.Skel P.C.N) (fun p => 2 ^ P.dbl p * ∏ g ∈ P.passG p, (2 ^ P.wOf g + 1))]
    apply Finset.sum_congr rfl
    intro p _
    congr 1
    dsimp only [IF, wF]
    refine Finset.prod_nbij (fun s => s.1) ?_ ?_ ?_ ?_
    · intro s hs; exact (Finset.mem_subtype.mp hs)
    · intro s1 _ s2 _ h; exact Subtype.ext h
    · intro g hg
      have hgO : g ∈ P.OrdGates := (Finset.mem_filter.mp hg).1
      exact ⟨⟨g, hgO⟩, Finset.mem_subtype.mpr hg, rfl⟩
    · intro _ _; rfl
  let L := b - a
  have ha_mem : P.gate a ∈ P.OrdGates := (P.mem_OrdGates).mpr ⟨a, by omega, rfl, hord a le_rfl hab⟩
  let run : ℕ → S := fun k =>
    if hk : k < L then ⟨P.gate (a + k), (P.mem_OrdGates).mpr ⟨a + k, by omega, rfl, hord (a + k) (by omega) (by omega)⟩⟩
    else ⟨P.gate a, ha_mem⟩
  have hrun : ∀ k, k + 1 < L → wF (run (k + 1)) = 2 * wF (run k) := by
    intro k hk
    have hk0 : k < L := by omega
    have hr1 : (run (k + 1)).1 = P.gate (a + (k + 1)) := by simp [run, hk]
    have hr0 : (run k).1 = P.gate (a + k) := by simp [run, hk0]
    dsimp only [wF]
    rw [hr1, hr0]
    exact P.wexp_succ_of_Ord (hord (a + k) (by omega) (by omega))
      (hord (a + k + 1) (by omega) (by omega))
  have h13 := Scholz.Alt13.statement_holds ι S aF IF wF P.n hw1 hw2 hsum L run hrun ⟨π, hπ⟩
  have hcard_eq : Fintype.card ι = (P.Skel P.C.N).card := Fintype.card_coe (P.Skel P.C.N)
  rw [hcard_eq] at h13
  have hfilt : (Finset.range (b - a - 1)).filter
      (fun k => ¬ ((P.gate (a + k) ∈ P.passG π) ↔ (P.gate (a + k + 1) ∈ P.passG π))) =
      (Finset.range (L - 1)).filter
        (fun k => ¬ ((run k ∈ IF ⟨π, hπ⟩) ↔ (run (k + 1) ∈ IF ⟨π, hπ⟩))) := by
    apply Finset.filter_congr
    intro k hk
    rw [Finset.mem_range] at hk
    have hk0 : k < L := by omega
    have hk1 : k + 1 < L := by omega
    have hr0 : (run k).1 = P.gate (a + k) := by simp [run, hk0]
    have hr1 : (run (k + 1)).1 = P.gate (a + (k + 1)) := by simp [run, hk1]
    have hm0 : run k ∈ IF ⟨π, hπ⟩ ↔ P.gate (a + k) ∈ P.passG π := by
      dsimp only [IF]
      rw [Finset.mem_subtype, hr0]
    have hm1 : run (k + 1) ∈ IF ⟨π, hπ⟩ ↔ P.gate (a + k + 1) ∈ P.passG π := by
      dsimp only [IF]
      rw [Finset.mem_subtype, hr1, Nat.add_assoc]
    rw [hm0, hm1]
  rw [hfilt]
  exact h13

end WidthsAndAlt13

end Scholz.Setting
