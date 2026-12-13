module

public import Scholz.S2_4.Sec4f
public import Scholz.S2_4.Avoid

@[expose] public section

/-!
# 第 6.1–6.2 节（链上部分）：付费门 `𝒫`、(23)、自由门交叠与跨度界、`𝓛` 可达性与 (24)

本文件在压缩图和原链上证明正文第 6 节的全部链上计数结论：
* `sum_cnt_sdiff` 与 `nu_cnt_sdiff_le`：删去短跨度自由门集 `W` 后的广义 `(1)` 上界；
* `bigSkel`：沿大父走的骨架路径，经过全部普通门，不用任何非普通 F 小槽；
* `P_set`：第 6 节的付费门集合 `𝒫 ⊆ NonOrdF ∩ Fset q`，跨越任意长串标记的非普通 F 均属 `𝒫`；
* `nu_YnoP_ge`：不取 `𝒫` 的路径权重至少 `2^{c-1}`；
* 在 `(22)`（`2m - 1 ≤ |𝒫|`）假设下：
  - `(23)`：`nB 10 ≤ 40 q^3`，`J(10) ≤ 2^9 q^3`，`|Free| ≤ c + 2^{11} q^3`，`|𝒫| ≤ K + 2^{12} q^3`；
  - `Wshort`（跨度 ≤ 20 的自由门）少于 `2^{15} q^3` 个；
  - `Cf_free`（冲突自由门）少于 `2^{17} q^3` 个；`ExcFree = Wshort ∪ Cf_free` 至多 `2^{20} q^3` 个；
  - `FreeRem = Free \ ExcFree` 链区间互不相交且跨度大于 `20`；
  - 对任意截断 `k₀`，头不在 `OnLFull k₀` 上的自由门 `NonOnLFree k₀` 少于 `2^{28} q^3` 个；
  - `(24)`：`D_set k₀ = 𝒫 ∪ ExcFree ∪ NonOnLFree k₀` 的大小至多 `2m + 2^{30} q^3`；
  - `Xh_set k₀ = ExcFree ∪ NonOnLFree k₀ ∪ Bset 10 ∪ NonBigG` 的大小至多 `2^{29} q^3`。
-/

namespace Scholz

open Finset

/-! ## 一、广义 `cnt` 求和与上界（6.1 节短跨度自由门） -/

namespace Chain

variable (C : Chain)

/-- 删去 `W ⊆ Φ` 后的 `cnt` 等于对 `T ⊆ W ∩ [0, u]` 的 `cnt` 之和。 -/
theorem sum_cnt_sdiff {Φ W S₀ : Finset ℕ} (hW : W ⊆ Φ) (hΦ : ∀ x ∈ Φ, 0 < x)
    (hS₀ : S₀ ⊆ Φ \ W) :
    ∀ u, u ≤ C.N →
      ∑ T ∈ (W.filter (· ≤ u)).powerset, C.cnt Φ (S₀ ∪ T) 0 u = C.cnt (Φ \ W) S₀ 0 u := by
  classical
  intro u
  induction u using Nat.strong_induction_on with
  | _ u ih =>
    intro huN
    rcases Nat.eq_zero_or_pos u with rfl | hu0
    · have hW0 : W.filter (· ≤ 0) = ∅ := by
        ext x; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
        intro hx hx0; have := hΦ x (hW hx); omega
      rw [hW0]; simp [C.cnt_self]
    have hbp := C.bp_lt u hu0 huN
    have hsp := C.sp_lt hu0 huN
    have hWle_sub : ∀ p, p < u → W.filter (· ≤ p) ⊆ W.filter (· ≤ u) := by
      intro p hp x hx; simp only [Finset.mem_filter] at hx ⊢; exact ⟨hx.1, by omega⟩
    have hWlt_sub : ∀ p, p < u → W.filter (· ≤ p) ⊆ W.filter (· < u) := by
      intro p hp x hx; simp only [Finset.mem_filter] at hx ⊢; exact ⟨hx.1, by omega⟩
    have hdisj_iff : ∀ p, p < u → ∀ T ∈ (W.filter (· ≤ u)).powerset,
        u ∉ T → (Disjoint (S₀ ∪ T) (Ioo p u) ↔
          Disjoint S₀ (Ioo p u) ∧ T ∈ (W.filter (· ≤ p)).powerset) := by
      intro p hp T hT huT
      rw [Finset.mem_powerset] at hT ⊢
      rw [Finset.disjoint_union_left]
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨h1, fun x hx => ?_⟩
        have hxW := Finset.mem_filter.mp (hT hx)
        refine Finset.mem_filter.mpr ⟨hxW.1, ?_⟩
        by_contra hgt; push Not at hgt
        have hxu : x < u := by
          rcases lt_or_eq_of_le hxW.2 with h | rfl
          · exact h
          · exact absurd hx huT
        exact Finset.disjoint_left.mp h2 hx (Finset.mem_Ioo.mpr ⟨hgt, hxu⟩)
      · rintro ⟨h1, h2⟩
        refine ⟨h1, ?_⟩
        rw [Finset.disjoint_left]
        intro x hx hxI
        have hxW := Finset.mem_filter.mp (h2 hx)
        have := (Finset.mem_Ioo.mp hxI).1
        omega
    have hsum_restrict : ∀ p (hp : p < u) (A : Finset (Finset ℕ)),
        (W.filter (· ≤ p)).powerset ⊆ A →
        (∑ T ∈ A, if T ∈ (W.filter (· ≤ p)).powerset then
            (if Disjoint S₀ (Ioo p u) then C.cnt Φ (S₀ ∪ T) 0 p else 0) else 0) =
          if Disjoint S₀ (Ioo p u) then C.cnt (Φ \ W) S₀ 0 p else 0 := by
      intro p hp A hA
      rw [← Finset.sum_filter]
      have hfilt : A.filter (fun T => T ∈ (W.filter (· ≤ p)).powerset) =
          (W.filter (· ≤ p)).powerset := by
        ext T; simp only [Finset.mem_filter]; exact ⟨fun h => h.2, fun h => ⟨hA h, h⟩⟩
      rw [hfilt]
      by_cases hd : Disjoint S₀ (Ioo p u)
      · simp only [hd, ↓reduceIte]
        exact ih p hp (by omega)
      · simp [hd]
    rw [C.cnt_unfold hu0 huN]
    simp_rw [C.cnt_unfold (Φ := Φ) (w := 0) hu0 huN]
    rw [Finset.sum_add_distrib]
    by_cases huW : u ∈ W
    · have huΦ : u ∈ Φ := hW huW
      have huΦ' : u ∉ Φ \ W := fun h => (Finset.mem_sdiff.mp h).2 huW
      have huS₀ : u ∉ S₀ := fun h => huΦ' (hS₀ h)
      have hWu : W.filter (· ≤ u) = insert u (W.filter (· < u)) := by
        ext x; simp only [Finset.mem_filter, Finset.mem_insert]; constructor
        · rintro ⟨hx, hxu⟩; rcases eq_or_lt_of_le hxu with rfl | hlt
          · exact Or.inl rfl
          · exact Or.inr ⟨hx, hlt⟩
        · rintro (rfl | ⟨hx, hlt⟩)
          · exact ⟨huW, le_rfl⟩
          · exact ⟨hx, hlt.le⟩
      have hu_nmem : u ∉ W.filter (· < u) := by simp
      congr 1
      · have hb' : C.bterm (Φ \ W) S₀ 0 u =
            if Disjoint S₀ (Ioo (C.bp u) u) then C.cnt (Φ \ W) S₀ 0 (C.bp u) else 0 := by
          unfold bterm; rw [if_neg (fun h => huΦ' h.1)]
        rw [hb', ← hsum_restrict (C.bp u) hbp (W.filter (· ≤ u)).powerset
          (Finset.powerset_mono.mpr (hWle_sub _ hbp))]
        apply Finset.sum_congr rfl
        intro T hT
        unfold bterm
        by_cases huT : u ∈ T
        · have hnot : T ∉ (W.filter (· ≤ C.bp u)).powerset := by
            rw [Finset.mem_powerset]; intro hsub
            have := (Finset.mem_filter.mp (hsub huT)).2; omega
          rw [if_pos ⟨huΦ, Finset.mem_union_right _ huT⟩, if_neg hnot]
        · have hne : ¬ (u ∈ Φ ∧ u ∈ S₀ ∪ T) := fun h => by
            rcases Finset.mem_union.mp h.2 with h1 | h1
            · exact huS₀ h1
            · exact huT h1
          rw [if_neg hne]
          simp only [hdisj_iff _ hbp T hT huT]
          by_cases h1 : Disjoint S₀ (Ioo (C.bp u) u) <;>
            by_cases h2 : T ∈ (W.filter (· ≤ C.bp u)).powerset <;> simp [h1, h2]
      · have hs' : C.sterm (Φ \ W) S₀ 0 u =
            if Disjoint S₀ (Ioo (C.sp u) u) then C.cnt (Φ \ W) S₀ 0 (C.sp u) else 0 := by
          unfold sterm; rw [if_neg (fun h => huΦ' h.1)]
        rw [hs', hWu, Finset.powerset_insert]
        have hdisjP : Disjoint (W.filter (· < u)).powerset
            ((W.filter (· < u)).powerset.image (insert u)) := by
          rw [Finset.disjoint_left]
          intro T h1 h2
          obtain ⟨T', -, rfl⟩ := Finset.mem_image.mp h2
          exact hu_nmem ((Finset.mem_powerset.mp h1) (Finset.mem_insert_self u T'))
        rw [Finset.sum_union hdisjP]
        have hzero : ∑ T ∈ (W.filter (· < u)).powerset, C.sterm Φ (S₀ ∪ T) 0 u = 0 := by
          apply Finset.sum_eq_zero; intro T hT
          have huT : u ∉ T := fun h => hu_nmem ((Finset.mem_powerset.mp hT) h)
          have hnot : u ∉ S₀ ∪ T := by simp [huS₀, huT]
          unfold sterm; rw [if_pos ⟨huΦ, hnot⟩]
        rw [hzero, zero_add]
        rw [Finset.sum_image (by
          intro A hA B hB heq
          have huA : u ∉ A := fun h => hu_nmem ((Finset.mem_powerset.mp hA) h)
          have huB : u ∉ B := fun h => hu_nmem ((Finset.mem_powerset.mp hB) h)
          have := congrArg (fun X => X.erase u) heq
          simpa [Finset.erase_insert huA, Finset.erase_insert huB] using this)]
        rw [← hsum_restrict (C.sp u) hsp (W.filter (· < u)).powerset
          (Finset.powerset_mono.mpr (hWlt_sub _ hsp))]
        apply Finset.sum_congr rfl
        intro T hT
        have huT : u ∉ T := fun h => hu_nmem ((Finset.mem_powerset.mp hT) h)
        have hTu : T ∈ (W.filter (· ≤ u)).powerset := by
          rw [Finset.mem_powerset] at hT ⊢
          intro x hx; have hx' := Finset.mem_filter.mp (hT hx)
          exact Finset.mem_filter.mpr ⟨hx'.1, hx'.2.le⟩
        have hcongr : C.cnt Φ (S₀ ∪ insert u T) 0 (C.sp u) = C.cnt Φ (S₀ ∪ T) 0 (C.sp u) := by
          apply C.cnt_congr
          intro x hx
          simp only [Finset.mem_union, Finset.mem_insert]
          have hne : x ≠ u := by omega
          tauto
        have hd_eq : Disjoint (S₀ ∪ insert u T) (Ioo (C.sp u) u) ↔
            Disjoint (S₀ ∪ T) (Ioo (C.sp u) u) := by
          simp only [Finset.disjoint_left, Finset.mem_union, Finset.mem_insert, Finset.mem_Ioo]
          constructor
          · intro h x hx hxI
            exact h (by rcases hx with h1 | h1 <;> [exact Or.inl h1; exact Or.inr (Or.inr h1)]) hxI
          · intro h x hx hxI
            rcases hx with h1 | rfl | h1
            · exact h (Or.inl h1) hxI
            · omega
            · exact h (Or.inr h1) hxI
        unfold sterm
        rw [if_neg (by simp)]
        simp only [hd_eq, hcongr, hdisj_iff _ hsp T hTu huT]
        by_cases h1 : Disjoint S₀ (Ioo (C.sp u) u) <;>
          by_cases h2 : T ∈ (W.filter (· ≤ C.sp u)).powerset <;> simp [h1, h2]
    · have hu_iff : u ∈ Φ ↔ u ∈ Φ \ W := by simp [Finset.mem_sdiff, huW]
      have huT_all : ∀ T ∈ (W.filter (· ≤ u)).powerset, u ∉ T := by
        intro T hT huT
        exact huW (Finset.mem_filter.mp ((Finset.mem_powerset.mp hT) huT)).1
      congr 1
      · by_cases hcond : u ∈ Φ \ W ∧ u ∈ S₀
        · unfold bterm; rw [if_pos hcond]
          apply Finset.sum_eq_zero; intro T _
          rw [if_pos ⟨hu_iff.mpr hcond.1, Finset.mem_union_left _ hcond.2⟩]
        · unfold bterm; rw [if_neg hcond]
          rw [← hsum_restrict (C.bp u) hbp (W.filter (· ≤ u)).powerset
            (Finset.powerset_mono.mpr (hWle_sub _ hbp))]
          apply Finset.sum_congr rfl
          intro T hT
          have huT := huT_all T hT
          have hcond' : ¬ (u ∈ Φ ∧ u ∈ S₀ ∪ T) := fun h => hcond ⟨hu_iff.mp h.1, by
            rcases Finset.mem_union.mp h.2 with h1 | h1
            · exact h1
            · exact absurd h1 huT⟩
          rw [if_neg hcond']
          simp only [hdisj_iff _ hbp T hT huT]
          by_cases h1 : Disjoint S₀ (Ioo (C.bp u) u) <;>
            by_cases h2 : T ∈ (W.filter (· ≤ C.bp u)).powerset <;> simp [h1, h2]
      · by_cases hcond : u ∈ Φ \ W ∧ u ∉ S₀
        · unfold sterm; rw [if_pos hcond]
          apply Finset.sum_eq_zero; intro T hT
          have huT := huT_all T hT
          rw [if_pos ⟨hu_iff.mpr hcond.1, by simp [hcond.2, huT]⟩]
        · unfold sterm; rw [if_neg hcond]
          rw [← hsum_restrict (C.sp u) hsp (W.filter (· ≤ u)).powerset
            (Finset.powerset_mono.mpr (hWle_sub _ hsp))]
          apply Finset.sum_congr rfl
          intro T hT
          have huT := huT_all T hT
          have hcond' : ¬ (u ∈ Φ ∧ u ∉ S₀ ∪ T) := fun h => hcond ⟨hu_iff.mp h.1, fun hs =>
            h.2 (Finset.mem_union_left _ hs)⟩
          rw [if_neg hcond']
          simp only [hdisj_iff _ hsp T hT huT]
          by_cases h1 : Disjoint S₀ (Ioo (C.sp u) u) <;>
            by_cases h2 : T ∈ (W.filter (· ≤ C.sp u)).powerset <;> simp [h1, h2]

section SdiffUpper

variable (W S₀ : Finset ℕ)

/-- 边界 `b` 被 `B(10)` 或 `W` 的边跨过，或第 `b - 1` 层含 `B(10) ∪ W`。 -/
def Wdirty (b : ℕ) : Prop :=
  C.Bdirty 10 b ∨ ∃ j ∈ W, (C.h 10 (C.sp j) < b ∧ b ≤ C.h 10 j) ∨ C.h 10 j + 1 = b

/-- 广义干净边界。 -/
def CleanW (b : ℕ) : Prop := ¬ C.Scross 10 S₀ b ∧ ¬ C.Wdirty W b

/-- 广义因数 2 的边界。 -/
def TwoW (b : ℕ) : Prop := C.CleanW W S₀ b ∧ ∀ g ∈ C.Gset 10, C.h 10 g = b →
  C.bterm (C.Fset 10 \ W) S₀ 0 g ≠ 0 ∧ C.sterm (C.Fset 10 \ W) S₀ 0 g ≠ 0

open Classical in
/-- 广义二选一势能。 -/
noncomputable def MpotW (u : ℕ) : ℕ :=
  cntP (C.Wdirty W) (C.h 10 u) + ((C.Bset 10 ∪ W).filter (· ≤ u)).card

lemma MpotW_mono {p u : ℕ} (h : p ≤ u) : C.MpotW W p ≤ C.MpotW W u := by
  classical
  unfold MpotW
  have h1 := cntP_mono (C.Wdirty W) (C.h_mono 10 h)
  have h2 : ((C.Bset 10 ∪ W).filter (· ≤ p)).card ≤ ((C.Bset 10 ∪ W).filter (· ≤ u)).card := by
    apply Finset.card_le_card
    intro x hx; simp only [Finset.mem_filter] at hx ⊢; exact ⟨hx.1, by omega⟩
  omega

lemma MpotW_BW {p u : ℕ} (hu : u ∈ C.Bset 10 ∪ W) (h : p < u) :
    C.MpotW W p + 1 ≤ C.MpotW W u := by
  classical
  unfold MpotW
  have h1 := cntP_mono (C.Wdirty W) (C.h_mono 10 h.le)
  have h2 : ((C.Bset 10 ∪ W).filter (· ≤ p)).card < ((C.Bset 10 ∪ W).filter (· ≤ u)).card := by
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_of_subset]
    · exact ⟨u, by simp [hu], by simp; omega⟩
    · intro x hx; simp only [Finset.mem_filter] at hx ⊢; exact ⟨hx.1, by omega⟩
  omega

lemma MpotW_Gdirty {p u : ℕ} (hd : C.Wdirty W (C.h 10 u)) (hp : C.h 10 p < C.h 10 u)
    (h : p ≤ u) : C.MpotW W p + 1 ≤ C.MpotW W u := by
  classical
  unfold MpotW
  have h1 := cntP_succ_le_of (C.Wdirty W) hp le_rfl hd
  have h2 : ((C.Bset 10 ∪ W).filter (· ≤ p)).card ≤ ((C.Bset 10 ∪ W).filter (· ≤ u)).card := by
    apply Finset.card_le_card
    intro x hx; simp only [Finset.mem_filter] at hx ⊢; exact ⟨hx.1, by omega⟩
  omega

lemma layer_zero_or_sdiff (hS₀ : S₀ ⊆ C.Fset 10 \ W) {k : ℕ}
    (hnoBW : ∀ j ∈ C.Bset 10 ∪ W, C.h 10 j ≠ k) {t : ℕ} (ht : C.h 10 t = k)
    (ht' : t ∈ S₀ ∨ ∀ x, x ≤ C.N → C.h 10 x = k → t ≤ x)
    (hlast : ∀ j ∈ S₀, C.h 10 j = k → j ≤ t) :
    ∀ p, p ≤ C.N → C.h 10 p = k → t ≤ p →
      C.cnt (C.Fset 10 \ W) S₀ 0 p = 0 ∨ C.cnt (C.Fset 10 \ W) S₀ 0 p = C.cnt (C.Fset 10 \ W) S₀ 0 t := by
  classical
  intro p
  induction p using Nat.strong_induction_on with
  | _ p ih =>
    intro hpN hpk htp
    rcases lt_or_eq_of_le htp with hlt | heq
    · have hp0 : 0 < p := by omega
      have hpF : p ∈ C.Fset 10 := by
        rcases C.trichotomy 10 hp0 hpN with h | h | h
        · exact h
        · exact absurd hpk (hnoBW p (Finset.mem_union_left _ h))
        · have := C.G_eq_of_same_layer h (show C.h 10 t = C.h 10 p by omega); omega
      have hpW : p ∉ W := fun h => hnoBW p (Finset.mem_union_right _ h) hpk
      have hpΦ : p ∈ C.Fset 10 \ W := Finset.mem_sdiff.mpr ⟨hpF, hpW⟩
      have hpS : p ∉ S₀ := fun h => by have := hlast p h hpk; omega
      have hbp := C.F_bp_layer (by norm_num) hpF
      have hbplt := C.bp_lt p hp0 hpN
      rw [C.cnt_unfold hp0 hpN]
      unfold bterm sterm
      rw [if_neg (fun h => hpS h.2), if_pos (And.intro hpΦ hpS), Nat.add_zero]
      by_cases hd : Disjoint S₀ (Ioo (C.bp p) p)
      · rw [if_pos hd]
        by_cases htb : t ≤ C.bp p
        · exact ih _ hbplt (by omega) (by omega) htb
        · rw [not_le] at htb
          rcases ht' with htS | htmin
          · exact absurd (Finset.mem_Ioo.mpr ⟨htb, hlt⟩) (Finset.disjoint_left.mp hd htS)
          · have := htmin (C.bp p) (by omega) (by omega); omega
      · rw [if_neg hd]; exact Or.inl rfl
    · rw [← heq]; exact Or.inr rfl

/-- 广义 `(b)` 上界：对 `Φ' = F(10) \ W` 同样有 `cnt = 2^e · r`，`r ≤ 2^{MpotW}`。 -/
theorem cnt_sdiff_upper (hW : W ⊆ C.Fset 10) (hS₀ : S₀ ⊆ C.Fset 10 \ W) :
    ∀ u, u ≤ C.N → C.Adm S₀ u →
      ∃ r, C.cnt (C.Fset 10 \ W) S₀ 0 u = 2 ^ cntP (C.TwoW W S₀) (C.h 10 u) * r ∧
        r ≤ 2 ^ C.MpotW W u := by
  classical
  have hS₀F : S₀ ⊆ C.Fset 10 := hS₀.trans Finset.sdiff_subset
  intro u
  induction u using Nat.strong_induction_on with
  | _ u ih =>
    intro huN hadm
    rcases Nat.eq_zero_or_pos u with rfl | hu0
    · refine ⟨1, ?_, Nat.one_le_two_pow⟩
      rw [C.h_zero, cntP_zero]; simp [C.cnt_self]
    have hbplt := C.bp_lt u hu0 huN
    have hsplt := C.sp_lt hu0 huN
    have hbpN : C.bp u ≤ C.N := by omega
    have hspN : C.sp u ≤ C.N := by omega
    have hspbp := C.sp_le_bp u hu0 huN
    rw [C.cnt_unfold hu0 huN]
    have single : ∀ p, p < u → (u ∈ S₀ → p = C.sp u) →
        cntP (C.TwoW W S₀) (C.h 10 u) = cntP (C.TwoW W S₀) (C.h 10 p) →
        Disjoint S₀ (Ioo p u) →
        ∃ r, C.cnt (C.Fset 10 \ W) S₀ 0 p = 2 ^ cntP (C.TwoW W S₀) (C.h 10 u) * r ∧
          r ≤ 2 ^ C.MpotW W p := by
      intro p hp hsp he hd
      obtain ⟨r, hr1, hr2⟩ := ih p hp (by omega) (C.adm_parent S₀ hadm hp hd hsp)
      exact ⟨r, by rw [he]; exact hr1, hr2⟩
    rcases C.trichotomy 10 hu0 huN with hF | hB | hG
    · by_cases huW : u ∈ W
      · have huΦ' : u ∉ C.Fset 10 \ W := fun h => (Finset.mem_sdiff.mp h).2 huW
        have huS : u ∉ S₀ := fun h => huΦ' (hS₀ h)
        have hbW : C.bterm (C.Fset 10 \ W) S₀ 0 u =
            if Disjoint S₀ (Ioo (C.bp u) u) then C.cnt (C.Fset 10 \ W) S₀ 0 (C.bp u) else 0 := by
          unfold bterm; rw [if_neg (fun h => huΦ' h.1)]
        have hsW : C.sterm (C.Fset 10 \ W) S₀ 0 u =
            if Disjoint S₀ (Ioo (C.sp u) u) then C.cnt (C.Fset 10 \ W) S₀ 0 (C.sp u) else 0 := by
          unfold sterm; rw [if_neg (fun h => huΦ' h.1)]
        rw [hbW, hsW]
        have two_of : ∀ p, p < u → C.h 10 (C.sp u) ≤ C.h 10 p →
            ∃ r, (if Disjoint S₀ (Ioo p u) then C.cnt (C.Fset 10 \ W) S₀ 0 p else 0) =
              2 ^ cntP (C.TwoW W S₀) (C.h 10 u) * r ∧ 2 * r ≤ 2 ^ C.MpotW W u := by
          intro p hp hpl
          apply term_form
          intro hd
          have he : cntP (C.TwoW W S₀) (C.h 10 u) = cntP (C.TwoW W S₀) (C.h 10 p) :=
            cntP_eq_of_none _ (C.h_mono 10 hp.le) (fun b hb1 hb2 hT =>
              hT.1.2 (Or.inr ⟨u, huW, Or.inl ⟨by omega, hb2⟩⟩))
          obtain ⟨r, hr1, hr2⟩ := single p hp (fun h => absurd h huS) he hd
          refine ⟨r, hr1, ?_⟩
          have := C.MpotW_BW W (Finset.mem_union_right _ huW) hp
          calc 2 * r ≤ 2 * 2 ^ C.MpotW W p := by omega
            _ = 2 ^ (C.MpotW W p + 1) := by rw [pow_succ]; ring
            _ ≤ 2 ^ C.MpotW W u := Nat.pow_le_pow_right (by norm_num) this
        obtain ⟨r1, e1, b1⟩ := two_of _ hbplt (C.h_mono 10 hspbp)
        obtain ⟨r2, e2, b2⟩ := two_of _ hsplt le_rfl
        exact ⟨r1 + r2, by rw [e1, e2]; ring, by omega⟩
      · have huΦ' : u ∈ C.Fset 10 \ W := Finset.mem_sdiff.mpr ⟨hF, huW⟩
        by_cases huS : u ∈ S₀
        · have hbS : C.bterm (C.Fset 10 \ W) S₀ 0 u = 0 := by
            unfold bterm; rw [if_pos ⟨huΦ', huS⟩]
          have hsS : C.sterm (C.Fset 10 \ W) S₀ 0 u =
              if Disjoint S₀ (Ioo (C.sp u) u) then C.cnt (C.Fset 10 \ W) S₀ 0 (C.sp u) else 0 := by
            unfold sterm; rw [if_neg (fun h => h.2 huS)]
          rw [hbS, hsS, Nat.zero_add]
          have he : cntP (C.TwoW W S₀) (C.h 10 u) = cntP (C.TwoW W S₀) (C.h 10 (C.sp u)) :=
            cntP_eq_of_none _ (C.h_mono 10 hsplt.le) (fun b hb1 hb2 hT =>
              hT.1.1 ⟨u, huS, hb1, hb2⟩)
          split_ifs with hd
          · obtain ⟨r, hr1, hr2⟩ := single _ hsplt (fun _ => rfl) he hd
            exact ⟨r, hr1, le_trans hr2 (Nat.pow_le_pow_right (by norm_num)
              (C.MpotW_mono W hsplt.le))⟩
          · exact ⟨0, by simp, by simp⟩
        · have hbS : C.bterm (C.Fset 10 \ W) S₀ 0 u =
              if Disjoint S₀ (Ioo (C.bp u) u) then C.cnt (C.Fset 10 \ W) S₀ 0 (C.bp u) else 0 := by
            unfold bterm; rw [if_neg (fun h => huS h.2)]
          have hsS : C.sterm (C.Fset 10 \ W) S₀ 0 u = 0 := by
            unfold sterm; rw [if_pos ⟨huΦ', huS⟩]
          rw [hbS, hsS, Nat.add_zero]
          have he : cntP (C.TwoW W S₀) (C.h 10 u) = cntP (C.TwoW W S₀) (C.h 10 (C.bp u)) := by
            rw [C.F_bp_layer (by norm_num) hF]
          split_ifs with hd
          · obtain ⟨r, hr1, hr2⟩ := single _ hbplt (fun h => absurd h huS) he hd
            exact ⟨r, hr1, le_trans hr2 (Nat.pow_le_pow_right (by norm_num)
              (C.MpotW_mono W hbplt.le))⟩
          · exact ⟨0, by simp, by simp⟩
    · have huΦ' : u ∉ C.Fset 10 \ W := fun h => C.F_not_B (Finset.mem_sdiff.mp h).1 hB
      have huS : u ∉ S₀ := fun h => huΦ' (hS₀ h)
      have hbB : C.bterm (C.Fset 10 \ W) S₀ 0 u =
          if Disjoint S₀ (Ioo (C.bp u) u) then C.cnt (C.Fset 10 \ W) S₀ 0 (C.bp u) else 0 := by
        unfold bterm; rw [if_neg (fun h => huΦ' h.1)]
      have hsB : C.sterm (C.Fset 10 \ W) S₀ 0 u =
          if Disjoint S₀ (Ioo (C.sp u) u) then C.cnt (C.Fset 10 \ W) S₀ 0 (C.sp u) else 0 := by
        unfold sterm; rw [if_neg (fun h => huΦ' h.1)]
      rw [hbB, hsB]
      have two_of : ∀ p, p < u → C.h 10 (C.sp u) ≤ C.h 10 p →
          ∃ r, (if Disjoint S₀ (Ioo p u) then C.cnt (C.Fset 10 \ W) S₀ 0 p else 0) =
            2 ^ cntP (C.TwoW W S₀) (C.h 10 u) * r ∧ 2 * r ≤ 2 ^ C.MpotW W u := by
        intro p hp hpl
        apply term_form
        intro hd
        have he : cntP (C.TwoW W S₀) (C.h 10 u) = cntP (C.TwoW W S₀) (C.h 10 p) :=
          cntP_eq_of_none _ (C.h_mono 10 hp.le) (fun b hb1 hb2 hT =>
            hT.1.2 (Or.inl ⟨u, hB, Or.inl ⟨by omega, hb2⟩⟩))
        obtain ⟨r, hr1, hr2⟩ := single p hp (fun h => absurd h huS) he hd
        refine ⟨r, hr1, ?_⟩
        have := C.MpotW_BW W (Finset.mem_union_left _ hB) hp
        calc 2 * r ≤ 2 * 2 ^ C.MpotW W p := by omega
          _ = 2 ^ (C.MpotW W p + 1) := by rw [pow_succ]; ring
          _ ≤ 2 ^ C.MpotW W u := Nat.pow_le_pow_right (by norm_num) this
      obtain ⟨r1, e1, b1⟩ := two_of _ hbplt (C.h_mono 10 hspbp)
      obtain ⟨r2, e2, b2⟩ := two_of _ hsplt le_rfl
      exact ⟨r1 + r2, by rw [e1, e2]; ring, by omega⟩
    · have huΦ' : u ∉ C.Fset 10 \ W := fun h => C.F_not_G (Finset.mem_sdiff.mp h).1 hG
      have huS : u ∉ S₀ := fun h => huΦ' (hS₀ h)
      have hb := C.G_bp_layer hG
      have hs := C.G_sp_layer hG
      set k := C.h 10 (C.bp u) with hk
      have hu_eq : C.h 10 u = k + 1 := by omega
      have hbG : C.bterm (C.Fset 10 \ W) S₀ 0 u =
          if Disjoint S₀ (Ioo (C.bp u) u) then C.cnt (C.Fset 10 \ W) S₀ 0 (C.bp u) else 0 := by
        unfold bterm; rw [if_neg (fun h => huΦ' h.1)]
      have hsG : C.sterm (C.Fset 10 \ W) S₀ 0 u =
          if Disjoint S₀ (Ioo (C.sp u) u) then C.cnt (C.Fset 10 \ W) S₀ 0 (C.sp u) else 0 := by
        unfold sterm; rw [if_neg (fun h => huΦ' h.1)]
      rw [hbG, hsG]
      by_cases hc : C.CleanW W S₀ (k + 1)
      · have hnoBW : ∀ j ∈ C.Bset 10 ∪ W, C.h 10 j ≠ k := by
          intro j hj hjk
          apply hc.2
          rcases Finset.mem_union.mp hj with h | h
          · exact Or.inl ⟨j, h, Or.inr (by omega)⟩
          · exact Or.inr ⟨j, h, Or.inr (by omega)⟩
        have tex : ∃ t, t ≤ C.N ∧ t < u ∧ C.h 10 t = k ∧
            (t ∈ S₀ ∨ ∀ x, x ≤ C.N → C.h 10 x = k → t ≤ x) ∧
            (∀ j ∈ S₀, C.h 10 j = k → j ≤ t) := by
          by_cases hSk : (S₀.filter (fun j => C.h 10 j = k)).Nonempty
          · have htm := Finset.max'_mem _ hSk
            have hle : ∀ j ∈ S₀, C.h 10 j = k → j ≤ (S₀.filter (fun j => C.h 10 j = k)).max' hSk :=
              fun j hj hjk => Finset.le_max' _ _ (Finset.mem_filter.mpr ⟨hj, hjk⟩)
            generalize (S₀.filter (fun j => C.h 10 j = k)).max' hSk = t at htm hle
            simp only [Finset.mem_filter] at htm
            have htF := (C.mem_Fset).mp (hS₀F htm.1)
            refine ⟨t, htF.1.2, ?_, htm.2, Or.inl htm.1, hle⟩
            by_contra h; rw [not_lt] at h
            have := C.h_mono 10 h; omega
          · have hex : ∃ x, x ≤ C.N ∧ C.h 10 x = k := ⟨C.bp u, hbpN, rfl⟩
            refine ⟨Nat.find hex, (Nat.find_spec hex).1, ?_, (Nat.find_spec hex).2,
              Or.inr (fun x hx hxk => Nat.find_min' hex ⟨hx, hxk⟩), ?_⟩
            · have := Nat.find_min' hex ⟨hbpN, rfl⟩; omega
            · intro j hj hjk
              exact absurd ⟨j, Finset.mem_filter.mpr ⟨hj, hjk⟩⟩ hSk
        obtain ⟨t, htN, htu, htk, ht', hlast⟩ := tex
        have hadmt : C.Adm S₀ t := by
          intro j hj htj
          by_contra hcon; rw [not_le] at hcon
          have hjk : k ≤ C.h 10 j := htk ▸ C.h_mono 10 htj.le
          rcases lt_or_eq_of_le hjk with hlt | heq
          · have := C.h_mono 10 hcon.le
            exact hc.1 ⟨j, hj, by omega, by omega⟩
          · have := hlast j hj heq.symm; omega
        obtain ⟨r, hr1, hr2⟩ := ih t htu htN hadmt
        rw [htk] at hr1
        have hterm : ∀ p, p < u → C.h 10 p = k →
            (if Disjoint S₀ (Ioo p u) then C.cnt (C.Fset 10 \ W) S₀ 0 p else 0) = 0 ∨
            (if Disjoint S₀ (Ioo p u) then C.cnt (C.Fset 10 \ W) S₀ 0 p else 0) =
              C.cnt (C.Fset 10 \ W) S₀ 0 t := by
          intro p hpu hpk
          by_cases htp : t ≤ p
          · have hd : Disjoint S₀ (Ioo p u) := by
              rw [Finset.disjoint_left]
              intro x hx hx2
              rw [Finset.mem_Ioo] at hx2
              have := C.layer_between hG hx2.1.le hx2.2 (by omega : C.h 10 p + 1 = C.h 10 u)
              have := hlast x hx (by omega); omega
            rw [if_pos hd]
            exact C.layer_zero_or_sdiff W S₀ hS₀ hnoBW htk ht' hlast p (by omega) hpk htp
          · rw [not_le] at htp
            rcases ht' with htS | htmin
            · left
              have : ¬ Disjoint S₀ (Ioo p u) := fun hd =>
                Finset.disjoint_left.mp hd htS (Finset.mem_Ioo.mpr ⟨htp, htu⟩)
              rw [if_neg this]
            · have := htmin p (by omega) hpk; omega
        have tb := hterm _ hbplt rfl
        have ts := hterm _ hsplt (by omega)
        have hMt : r ≤ 2 ^ C.MpotW W u :=
          le_trans hr2 (Nat.pow_le_pow_right (by norm_num) (C.MpotW_mono W htu.le))
        rw [hu_eq, cntP_succ]
        by_cases hT : C.TwoW W S₀ (k + 1)
        · rw [if_pos hT]
          obtain ⟨hnb, hns⟩ := hT.2 u hG hu_eq
          rw [hbG] at hnb; rw [hsG] at hns
          have e1 := tb.resolve_left hnb
          have e2 := ts.resolve_left hns
          exact ⟨r, by rw [e1, e2, hr1, pow_succ]; ring, hMt⟩
        · rw [if_neg hT, Nat.add_zero]
          have hzero : (if Disjoint S₀ (Ioo (C.bp u) u) then C.cnt (C.Fset 10 \ W) S₀ 0 (C.bp u) else 0) = 0 ∨
              (if Disjoint S₀ (Ioo (C.sp u) u) then C.cnt (C.Fset 10 \ W) S₀ 0 (C.sp u) else 0) = 0 := by
            by_contra hcon
            push Not at hcon
            apply hT
            refine ⟨hc, fun g hg hgk => ?_⟩
            have := C.G_unique 10 hg hG (by omega)
            subst this
            rw [hbG, hsG]
            exact hcon
          rcases hzero with h0 | h0 <;> rw [h0]
          · rcases ts with h | h <;> rw [h]
            · exact ⟨0, by simp, by simp⟩
            · exact ⟨r, by rw [hr1]; ring, hMt⟩
          · rcases tb with h | h <;> rw [h]
            · exact ⟨0, by simp, by simp⟩
            · exact ⟨r, by rw [hr1]; ring, hMt⟩
      · have hnS := C.G_not_Scross 10 S₀ hS₀F hG hadm
        rw [hu_eq] at hnS
        have hWd : C.Wdirty W (k + 1) := by by_contra h; exact hc ⟨hnS, h⟩
        have he : ∀ p, C.h 10 p = k →
            cntP (C.TwoW W S₀) (C.h 10 u) = cntP (C.TwoW W S₀) (C.h 10 p) := by
          intro p hpk
          rw [hu_eq, hpk, cntP_succ, if_neg (fun hT => hc hT.1)]; simp
        have two_of : ∀ p, p < u → C.h 10 p = k →
            ∃ r, (if Disjoint S₀ (Ioo p u) then C.cnt (C.Fset 10 \ W) S₀ 0 p else 0) =
              2 ^ cntP (C.TwoW W S₀) (C.h 10 u) * r ∧ 2 * r ≤ 2 ^ C.MpotW W u := by
          intro p hp hpk
          apply term_form
          intro hd
          obtain ⟨r, hr1, hr2⟩ := single p hp (fun h => absurd h huS) (he p hpk) hd
          refine ⟨r, hr1, ?_⟩
          have := C.MpotW_Gdirty W (hu_eq ▸ hWd) (by omega) hp.le
          calc 2 * r ≤ 2 * 2 ^ C.MpotW W p := by omega
            _ = 2 ^ (C.MpotW W p + 1) := by rw [pow_succ]; ring
            _ ≤ 2 ^ C.MpotW W u := Nat.pow_le_pow_right (by norm_num) this
        obtain ⟨r1, e1, b1⟩ := two_of _ hbplt rfl
        obtain ⟨r2, e2, b2⟩ := two_of _ hsplt (by omega)
        exact ⟨r1 + r2, by rw [e1, e2]; ring, by omega⟩

theorem nu_cnt_sdiff_le (hW : W ⊆ C.Fset 10) (hWl : ∀ j ∈ W, C.l 10 j ≤ 20)
    (hS₀ : S₀ ⊆ C.Fset 10 \ W) :
    nu (C.cnt (C.Fset 10 \ W) S₀ 0 C.N) ≤ 24 * C.nB 10 + 22 * W.card + 1 := by
  classical
  have hS₀F : S₀ ⊆ C.Fset 10 := hS₀.trans Finset.sdiff_subset
  obtain ⟨r, hr1, hr2⟩ := C.cnt_sdiff_upper W S₀ hW hS₀ C.N le_rfl (C.adm_N 10 S₀ hS₀F)
  have hM : C.MpotW W C.N ≤ 24 * C.nB 10 + 22 * W.card := by
    unfold MpotW
    have h1 : cntP (C.Wdirty W) (C.H 10) ≤ 23 * C.nB 10 + 21 * W.card := by
      unfold cntP
      have hsub : (Icc 1 (C.H 10)).filter (C.Wdirty W) ⊆
          (Icc 1 (C.H 10)).filter (C.Bdirty 10) ∪
          W.biUnion (fun j => Ioc (C.h 10 (C.sp j)) (C.h 10 j) ∪ {C.h 10 j + 1}) := by
        intro b hb
        simp only [Finset.mem_filter] at hb
        rcases hb.2 with hB | ⟨j, hjW, hjb⟩
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hb.1, hB⟩)
        · apply Finset.mem_union_right
          rw [Finset.mem_biUnion]
          refine ⟨j, hjW, ?_⟩
          rw [Finset.mem_union, Finset.mem_Ioc, Finset.mem_singleton]
          rcases hjb with h | h
          · exact Or.inl h
          · exact Or.inr h.symm
      have hB := C.cntP_Bdirty_le 10 (C.H 10)
      unfold cntP at hB
      have hWc : (W.biUnion (fun j => Ioc (C.h 10 (C.sp j)) (C.h 10 j) ∪ {C.h 10 j + 1})).card ≤
          21 * W.card := by
        calc (W.biUnion (fun j => Ioc (C.h 10 (C.sp j)) (C.h 10 j) ∪ {C.h 10 j + 1})).card
            ≤ ∑ j ∈ W, (Ioc (C.h 10 (C.sp j)) (C.h 10 j) ∪ {C.h 10 j + 1}).card :=
              Finset.card_biUnion_le
          _ ≤ ∑ j ∈ W, 21 := by
              apply Finset.sum_le_sum; intro j hj
              have hl := hWl j hj
              unfold Chain.l at hl
              calc (Ioc (C.h 10 (C.sp j)) (C.h 10 j) ∪ {C.h 10 j + 1}).card
                  ≤ (Ioc (C.h 10 (C.sp j)) (C.h 10 j)).card + ({C.h 10 j + 1} : Finset ℕ).card :=
                    Finset.card_union_le _ _
                _ ≤ 21 := by rw [Nat.card_Ioc, Finset.card_singleton]; omega
          _ = 21 * W.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      have hu := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      omega
    have h2 : ((C.Bset 10 ∪ W).filter (· ≤ C.N)).card ≤ C.nB 10 + W.card := by
      calc ((C.Bset 10 ∪ W).filter (· ≤ C.N)).card
          ≤ (C.Bset 10 ∪ W).card := Finset.card_filter_le _ _
        _ ≤ C.nB 10 + W.card := Finset.card_union_le _ _
    change cntP (C.Wdirty W) (C.H 10) + ((C.Bset 10 ∪ W).filter (· ≤ C.N)).card ≤ _
    omega
  exact nu_le_of_eq_two_pow_mul hr1 (le_trans hr2 (Nat.pow_le_pow_right (by norm_num) hM))

end SdiffUpper

end Chain

/-! ## 二、`bigSkel`、`OnLFull` 与辅助引理 -/

lemma nu_prod_two_pow_add_one {ι : Type*} (s : Finset ι) (f : ι → ℕ) :
    nu (∏ g ∈ s, (2 ^ f g + 1)) ≤ 2 ^ s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [nu]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, pow_succ]
    have hmul : (2 ^ f a + 1) * ∏ g ∈ s, (2 ^ f g + 1) =
        2 ^ f a * (∏ g ∈ s, (2 ^ f g + 1)) + ∏ g ∈ s, (2 ^ f g + 1) := by ring
    rw [hmul]
    calc nu (2 ^ f a * (∏ g ∈ s, (2 ^ f g + 1)) + ∏ g ∈ s, (2 ^ f g + 1))
        ≤ nu (2 ^ f a * (∏ g ∈ s, (2 ^ f g + 1))) + nu (∏ g ∈ s, (2 ^ f g + 1)) :=
          nu_add_le _ _
      _ = nu (∏ g ∈ s, (2 ^ f g + 1)) + nu (∏ g ∈ s, (2 ^ f g + 1)) := by
          rw [nu_two_pow_mul]
      _ ≤ 2 ^ s.card * 2 := by omega

namespace Setting

open Chain

variable (P : Setting)

lemma Fset_bp_ne_sp {u : ℕ} (hF : u ∈ P.C.Fset 10) : P.C.bp u ≠ P.C.sp u := by
  obtain ⟨⟨hu0, huN⟩, hg⟩ := (P.C.mem_Fset).mp hF
  have h1 := (P.C.g_ge_iff hu0 huN).mp hg
  have hsv := P.C.sv_pos hu0 huN
  intro heq
  have : P.C.bv u = P.C.sv u := by unfold bv sv; rw [heq]
  omega

open Classical in
/-- 沿大父走的骨架路径（遇普通段则跨段顶到段底，其余走大父）。 -/
noncomputable def bigSkel (u : ℕ) : List ℕ :=
  if h0 : u = 0 then [0]
  else if ht : P.IsTop u then
    have : P.C.sp (P.segOf u) < u := P.segOf_lt ht
    u :: bigSkel (P.C.sp (P.segOf u))
  else if hN : u ≤ P.C.N then
    have : P.C.bp u < u := P.C.bp_lt u (Nat.pos_of_ne_zero h0) hN
    u :: bigSkel (P.C.bp u)
  else [u]
termination_by u

lemma bigSkel_mem_Skel : ∀ u, u ≤ P.C.N → ¬ P.Inner u → P.bigSkel u ∈ P.Skel u := by
  classical
  intro u
  induction u using Nat.strong_induction_on with
  | _ u ih =>
    intro huN hI
    rw [bigSkel]
    by_cases h0 : u = 0
    · subst h0; simp [P.Skel_zero]
    · by_cases ht : P.IsTop u
      · simp only [h0, ht, ↓reduceDIte]
        rw [P.Skel_top h0 ht, Finset.mem_image]
        obtain ⟨hg, -⟩ := P.segOf_spec ht
        have hlt := P.segOf_lt ht
        exact ⟨_, ih _ hlt (by omega) (P.not_inner_sp hg), rfl⟩
      · simp only [h0, ht, huN, ↓reduceDIte]
        rw [P.Skel_norm h0 ht huN, Finset.mem_image]
        have hu0 : 0 < u := Nat.pos_of_ne_zero h0
        have hlt := P.C.bp_lt u hu0 huN
        have hIb := (P.not_inner_parents hu0 huN hI ht).1
        exact ⟨_, Finset.mem_union_left _ (ih _ hlt (by omega) hIb), rfl⟩

lemma bigSkel_passNonOrdF : ∀ u, u ≤ P.C.N → ¬ P.Inner u → P.passNonOrdF (P.bigSkel u) = ∅ := by
  classical
  intro u
  induction u using Nat.strong_induction_on with
  | _ u ih =>
    intro huN hI
    rw [bigSkel]
    by_cases h0 : u = 0
    · subst h0; simp [passNonOrdF]
    · by_cases ht : P.IsTop u
      · simp only [h0, ht, ↓reduceDIte]
        obtain ⟨hg, -⟩ := P.segOf_spec ht
        have hlt := P.segOf_lt ht
        have hmem := P.bigSkel_mem_Skel _ (by omega) (P.not_inner_sp hg)
        rw [P.passNonOrdF_cons_of_mem hmem]
        simp [ht, ih _ hlt (by omega) (P.not_inner_sp hg)]
      · simp only [h0, ht, huN, ↓reduceDIte]
        have hu0 : 0 < u := Nat.pos_of_ne_zero h0
        have hlt := P.C.bp_lt u hu0 huN
        have hIb := (P.not_inner_parents hu0 huN hI ht).1
        have hmem := P.bigSkel_mem_Skel _ (by omega) hIb
        rw [P.passNonOrdF_cons_of_mem hmem, ih _ hlt (by omega) hIb, Finset.union_empty]
        split_ifs with h
        · exfalso; exact P.Fset_bp_ne_sp ((P.mem_NonOrdF).mp h.2.1).1 h.2.2
        · rfl

lemma bigSkel_passG : ∀ u, u ≤ P.C.N → ¬ P.Inner u →
    ∀ g ∈ P.OrdGates, P.topOf g ≤ u → g ∈ P.passG (P.bigSkel u) := by
  classical
  intro u
  induction u using Nat.strong_induction_on with
  | _ u ih =>
    intro huN hI g hg hle
    have hg' : P.OrdG g := (P.mem_OrdGates).mp hg
    have hsp_lt := P.sp_lt_g hg'
    have htop_ge := P.top_ge hg'
    have h0 : u ≠ 0 := by omega
    rw [bigSkel, dif_neg h0]
    by_cases heq : P.topOf g = u
    · by_cases ht : P.IsTop u
      · rw [dif_pos ht]
        exact Finset.mem_filter.mpr ⟨hg, heq ▸ List.mem_cons_self⟩
      · exact absurd ⟨g, hg', heq⟩ ht
    · have hlt : P.topOf g < u := lt_of_le_of_ne hle heq
      by_cases ht : P.IsTop u
      · rw [dif_pos ht]
        obtain ⟨hg2, htop2⟩ := P.segOf_spec ht
        have hne : g ≠ P.segOf u := fun h => heq (h ▸ htop2)
        have hglt : g < P.segOf u := by
          by_contra hge; push Not at hge
          have hgt : P.segOf u < g := lt_of_le_of_ne hge (Ne.symm hne)
          have hdisj := P.seg_disjoint hg2 hg' hgt
          have := P.sp_lt_g hg'
          omega
        have hdisj := P.seg_disjoint hg' hg2 hglt
        have hlt_seg := P.segOf_lt ht
        have hih := ih _ hlt_seg (by omega) (P.not_inner_sp hg2) g hg hdisj
        exact Finset.mem_filter.mpr ⟨hg, List.mem_cons_of_mem _ (Finset.mem_filter.mp hih).2⟩
      · rw [dif_neg ht, dif_pos huN]
        have hu0 : 0 < u := Nat.pos_of_ne_zero h0
        have hbp_lt := P.C.bp_lt u hu0 huN
        have hIb := (P.not_inner_parents hu0 huN hI ht).1
        have hbp_ge : P.topOf g ≤ P.C.bp u := by
          by_contra hbp_small; push Not at hbp_small
          have hnot_in := (P.seg_isolated hg' hu0 huN (Or.inr hlt)).1
          have hbp_le_sp : P.C.bp u ≤ P.C.sp g := by omega
          have hw_eq := P.w_eq_h hg'
          have hmono1 := P.C.h_mono 10 hbp_le_sp
          have hmono2 := P.C.h_mono 10 hle
          have hbpl := P.C.bp_layer_le 10 hu0 huN
          have hl20 : 20 < P.C.l 10 g := ((P.mem_Rem).mp (P.OrdG_Cl hg').1).2.2
          have heps := P.OrdG_eps hg'
          unfold wOf at hw_eq
          omega
        have hih := ih _ hbp_lt (by omega) hIb g hg hbp_ge
        exact Finset.mem_filter.mpr ⟨hg, List.mem_cons_of_mem _ (Finset.mem_filter.mp hih).2⟩

lemma bigSkel_passes_all_OrdGates : ∀ g ∈ P.OrdGates, g ∈ P.passG (P.bigSkel P.C.N) := by
  intro g hg
  exact P.bigSkel_passG P.C.N le_rfl P.not_inner_N g hg (P.top_le_N ((P.mem_OrdGates).mp hg))

lemma not_IsTop_of_NonOrdF {u : ℕ} (hu : u ∈ P.NonOrdF) : ¬ P.IsTop u := by
  rintro ⟨g, hg, rfl⟩
  have hF := ((P.mem_NonOrdF).mp hu).1
  have hng := ((P.mem_NonOrdF).mp hu).2
  unfold topOf at hF hng
  rcases P.OrdG_eps hg with he | he
  · rw [if_neg (by omega)] at hF
    have htop := (P.Cl_top (P.OrdG_Cl hg)).2.2
    exact P.C.F_not_G hF htop
  · rw [if_pos he] at hng
    exact hng hg

/-- 在截断 `k₀` 下，从链尾 `N` 只用 `𝓛`-允许边反向可达的节点。 -/
inductive OnLFull (k₀ : ℕ) : ℕ → Prop
  | top : OnLFull k₀ P.C.N
  | bp {x : ℕ} : 0 < x → x ≤ P.C.N → OnLFull k₀ x → OnLFull k₀ (P.C.bp x)
  | sp {x : ℕ} : 0 < x → x ≤ P.C.N → OnLFull k₀ x →
      x ∉ P.NonOrdF \ P.Iset k₀ → OnLFull k₀ (P.C.sp x)

lemma OnLFull_le_N {k₀ u : ℕ} (h : P.OnLFull k₀ u) : u ≤ P.C.N := by
  induction h with
  | top => exact le_rfl
  | bp hx0 hxN _ _ => have := P.C.bp_lt _ hx0 hxN; omega
  | sp hx0 hxN _ _ _ => have := P.C.sp_lt hx0 hxN; omega

lemma mem_bigWalkList_OnLFull {k₀ : ℕ} :
    ∀ u, u ≤ P.C.N → P.OnLFull k₀ u → ∀ v ∈ P.bigWalkList u, P.OnLFull k₀ v := by
  intro u
  induction u using Nat.strong_induction_on with
  | _ u ih =>
    intro huN hLu v hv
    rw [bigWalkList] at hv
    by_cases hu0 : 0 < u
    · simp only [hu0, huN, and_self, ↓reduceDIte, List.mem_cons] at hv
      rcases hv with rfl | hv'
      · exact hLu
      · have hlt := P.C.bp_lt u hu0 huN
        exact ih _ hlt (by omega) (OnLFull.bp hu0 huN hLu) v hv'
    · have hcond : ¬ (0 < u ∧ u ≤ P.C.N) := fun h => hu0 h.1
      rw [dif_neg hcond, List.mem_singleton] at hv
      rwa [hv]

lemma mem_BigWalk_OnLFull {k₀ u : ℕ} (hu : u ∈ P.BigWalk) : P.OnLFull k₀ u := by
  unfold BigWalk at hu
  rw [List.mem_toFinset] at hu
  exact P.mem_bigWalkList_OnLFull P.C.N le_rfl OnLFull.top u hu

/-- 6.2 节核心引理：若 `u ∈ S`，集合 `A` 无法被 `A` 外的 `S`-可行边读入，则对 `x > u ∧ ¬ A x` 有 `cnt = 0`。 -/
lemma cnt_zero_of_blocked {Φ S : Finset ℕ} {u : ℕ} (huS : u ∈ S) (A : ℕ → Prop)
    (huA : A u)
    (hblock : ∀ x, u < x → x ≤ P.C.N → ¬ A x →
      (A (P.C.bp x) → x ∈ Φ ∧ x ∈ S) ∧
      (A (P.C.sp x) → x ∈ Φ ∧ x ∉ S)) :
    ∀ x, u < x → x ≤ P.C.N → ¬ A x → P.C.cnt Φ S 0 x = 0 := by
  intro x
  induction x using Nat.strong_induction_on with
  | _ x ih =>
    intro hux hxN hxA
    have hx0 : 0 < x := by omega
    rw [P.C.cnt_unfold hx0 hxN]
    have hbp := P.C.bp_lt x hx0 hxN
    have hsp := P.C.sp_lt hx0 hxN
    obtain ⟨hbA, hsA⟩ := hblock x hux hxN hxA
    have hterm : ∀ p, p < x → ¬ A p → Disjoint S (Ioo p x) → P.C.cnt Φ S 0 p = 0 := by
      intro p hpx hpA hd
      rcases lt_trichotomy p u with hlt | rfl | hgt
      · exfalso; exact Finset.disjoint_left.mp hd huS (Finset.mem_Ioo.mpr ⟨hlt, hux⟩)
      · exact absurd huA hpA
      · exact ih p hpx hgt (by omega) hpA
    have hbt : P.C.bterm Φ S 0 x = 0 := by
      unfold bterm
      by_cases hA : A (P.C.bp x)
      · rw [if_pos (hbA hA)]
      · split_ifs with h1 h2
        · rfl
        · exact hterm _ hbp hA h2
        · rfl
    have hst : P.C.sterm Φ S 0 x = 0 := by
      unfold sterm
      by_cases hA : A (P.C.sp x)
      · rw [if_pos (hsA hA)]
      · split_ifs with h1 h2
        · rfl
        · exact hterm _ hsp hA h2
        · rfl
    rw [hbt, hst]

/-- 贪心抽取至少一半互不相交的有向配对 `(u, w u)`（当 `u < w u` 且 `w` 单射）。 -/
lemma extract_disj_pairs (R : Finset ℕ) (w : ℕ → ℕ)
    (hlt : ∀ u ∈ R, u < w u) (hinj : Set.InjOn w (R : Set ℕ)) :
    ∃ Q : List (ℕ × ℕ),
      (pairElems Q).Nodup ∧
      (∀ p ∈ Q, p.1 ∈ R ∧ p.2 = w p.1) ∧
      R.card ≤ 2 * Q.length := by
  classical
  induction hcard : R.card using Nat.strong_induction_on generalizing R with
  | _ n ih =>
    rcases R.eq_empty_or_nonempty with rfl | hne
    · exact ⟨[], by simp [pairElems], by simp, by simp [← hcard]⟩
    · let u := R.min' hne
      have huR : u ∈ R := R.min'_mem hne
      have hmin : ∀ x ∈ R, u ≤ x := fun x hx => R.min'_le x hx
      let R' := (R.erase u).erase (w u)
      have hsub : R' ⊆ R := (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
      have hcard_lt : R'.card < n := by
        have h1 : R'.card ≤ (R.erase u).card := Finset.card_erase_le
        have h2 : (R.erase u).card + 1 = R.card := Finset.card_erase_add_one huR
        omega
      have hcard_ge : R.card ≤ R'.card + 2 := by
        have h1 : (R.erase u).card ≤ R'.card + 1 := by
          by_cases hw : w u ∈ R.erase u
          · have h2 := Finset.card_erase_add_one hw
            dsimp only [R']
            omega
          · dsimp only [R']
            rw [Finset.erase_eq_of_notMem hw]
            omega
        have h2 : R.card = (R.erase u).card + 1 := (Finset.card_erase_add_one huR).symm
        omega
      obtain ⟨Q', hnd', hmem', hlen'⟩ := ih R'.card hcard_lt R'
        (fun x hx => hlt x (hsub hx))
        (hinj.mono (Finset.coe_subset.mpr hsub)) rfl
      refine ⟨(u, w u) :: Q', ?_, ?_, ?_⟩
      · simp only [pairElems, List.flatMap_cons, List.cons_append, List.nil_append,
          List.nodup_cons, List.mem_cons]
        have hu_lt_w : u < w u := hlt u huR
        have hu_not_Q' : u ∉ pairElems Q' := by
          intro h
          rw [pairElems, List.mem_flatMap] at h
          obtain ⟨p, hpQ, hup⟩ := h
          obtain ⟨hp1, hp2⟩ := hmem' p hpQ
          simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hup
          rcases hup with hup | hup
          · exact (Finset.mem_erase.mp (Finset.mem_erase.mp hp1).2).1 hup.symm
          · have h1 := hmin p.1 (hsub hp1)
            have h2 := hlt p.1 (hsub hp1)
            omega
        have hw_not_Q' : w u ∉ pairElems Q' := by
          intro h
          rw [pairElems, List.mem_flatMap] at h
          obtain ⟨p, hpQ, hwp⟩ := h
          obtain ⟨hp1, hp2⟩ := hmem' p hpQ
          simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hwp
          rcases hwp with hwp | hwp
          · exact (Finset.mem_erase.mp hp1).1 hwp.symm
          · rw [hp2] at hwp
            have heq := hinj (Finset.mem_coe.mpr huR) (Finset.mem_coe.mpr (hsub hp1)) hwp
            exact (Finset.mem_erase.mp (Finset.mem_erase.mp hp1).2).1 heq.symm
        refine ⟨?_, hw_not_Q', hnd'⟩
        rintro (h | h)
        · omega
        · exact hu_not_Q' h
      · intro p hp
        rcases List.mem_cons.mp hp with rfl | hp'
        · exact ⟨huR, rfl⟩
        · obtain ⟨h1, h2⟩ := hmem' p hp'
          exact ⟨hsub h1, h2⟩
      · simp only [List.length_cons]; omega

/-- 存在第 `s` 层的 `G` 门（当 `1 ≤ s ≤ H 10`）。 -/
lemma exists_G_of_layer {s : ℕ} (hs1 : 1 ≤ s) (hsH : s ≤ P.C.H 10) :
    ∃ g ∈ P.C.Gset 10, P.C.h 10 g = s := by
  have hex : ∃ u, u ≤ P.C.N ∧ s ≤ P.C.h 10 u := ⟨P.C.N, le_rfl, hsH⟩
  let g := Nat.find hex
  have hgN : g ≤ P.C.N := (Nat.find_spec hex).1
  have hgs : s ≤ P.C.h 10 g := (Nat.find_spec hex).2
  have hg0 : 0 < g := by
    by_contra h; have : g = 0 := by omega
    rw [this, P.C.h_zero] at hgs; omega
  have hprev : P.C.h 10 (g - 1) < s := by
    by_contra h; push Not at h
    have := Nat.find_min' hex ⟨by omega, h⟩; omega
  have hgG : g ∈ P.C.Gset 10 := by
    by_contra hnot
    have := P.C.h_of_not_mem_G hg0 hnot
    omega
  have hge := P.C.h_of_mem_G hgG
  exact ⟨g, hgG, by omega⟩

/-! ## 三、长串上的 `mkGate`、`P_set`、权重下界与 (23)/(24) -/

namespace LongStr

variable {P : Setting} (LS : P.LongStr)

lemma haIdx_lt_bIdx (j : ℕ) (hj1 : 1 ≤ j) (hjr : j ≤ LS.r) : LS.aIdx j < LS.bIdx j := by
  rw [LS.hbIdx_eq j hj1 hjr]
  exact P.strEnd_gt ((P.mem_Starts).mp (LS.haIdx_mem j hj1 hjr)).1

/-- 标记 `j` 的普通门（长串 `j` 的最后一个普通位置）。 -/
noncomputable def mkGate (j : ℕ) : ℕ := P.gate (LS.bIdx j - 1)

/-- 标记 `j` 的左端（小父）。 -/
noncomputable def mkL (j : ℕ) : ℕ := P.C.sp (LS.mkGate j)

/-- 标记 `j` 的右端（段顶）。 -/
noncomputable def mkR (j : ℕ) : ℕ := P.topOf (LS.mkGate j)

lemma mkGate_OrdG {j : ℕ} (hj1 : 1 ≤ j) (hjr : j ≤ LS.r) : P.OrdG (LS.mkGate j) := by
  have h1 := LS.haIdx_lt_bIdx j hj1 hjr
  have h2 := LS.hbIdx_le_nF j hj1 hjr
  have h3 := LS.haIdx_mem j hj1 hjr
  have h4 := LS.hbIdx_eq j hj1 hjr
  refine ⟨LS.bIdx j - 1, by omega, rfl, P.ord_of_mem_str h3 (by omega) (by omega)⟩

lemma mkGate_mem_OrdGates {j : ℕ} (hj1 : 1 ≤ j) (hjr : j ≤ LS.r) :
    LS.mkGate j ∈ P.OrdGates :=
  (P.mem_OrdGates).mpr (LS.mkGate_OrdG hj1 hjr)

lemma two_mul_wOf_mkGate {j : ℕ} (hj1 : 1 ≤ j) (hjr : j ≤ LS.r) :
    2 * P.wOf (LS.mkGate j) = LS.Bi j := by
  have h1 := LS.haIdx_lt_bIdx j hj1 hjr
  have haM := LS.haIdx_mem j hj1 hjr
  have hbE := LS.hbIdx_eq j hj1 hjr
  have hL := LS.hL_eq j hj1 hjr
  have hAi := LS.hAi_eq j hj1 hjr
  have hBi := LS.hBi_eq j hj1 hjr
  have hw := P.wexp_of_str haM (k := LS.bIdx j - 1) (by omega) (by omega)
  change 2 * P.wexp (LS.bIdx j - 1) = LS.Bi j
  rw [hw, hBi, hAi]
  have hsub : LS.bIdx j - 1 - LS.aIdx j + 1 = LS.L j := by omega
  rw [← mul_assoc, ← pow_succ', hsub]

lemma mk_span_eq {j : ℕ} (hj1 : 1 ≤ j) (hjr : j ≤ LS.r) :
    2 * (P.C.h 10 (LS.mkR j) - P.C.h 10 (LS.mkL j)) = LS.Bi j := by
  rw [mkR, mkL, ← P.w_eq_h (LS.mkGate_OrdG hj1 hjr)]
  exact LS.two_mul_wOf_mkGate hj1 hjr

lemma mkL_lt_mkR {j : ℕ} (hj1 : 1 ≤ j) (hjr : j ≤ LS.r) : LS.mkL j < LS.mkR j := by
  have hg := LS.mkGate_OrdG hj1 hjr
  have := P.sp_lt_g hg
  have := P.top_ge hg
  unfold mkL mkR; omega

lemma mk_disj {j j' : ℕ} (hj1 : 1 ≤ j) (hjr : j ≤ LS.r)
    (hj1' : 1 ≤ j') (hjr' : j' ≤ LS.r) (hne : j ≠ j') :
    LS.mkR j ≤ LS.mkL j' ∨ LS.mkR j' ≤ LS.mkL j := by
  have hga := LS.mkGate_OrdG hj1 hjr
  have hgb := LS.mkGate_OrdG hj1' hjr'
  have h1 := LS.haIdx_lt_bIdx j hj1 hjr
  have h2 := LS.haIdx_lt_bIdx j' hj1' hjr'
  have hne_idx : LS.bIdx j - 1 ≠ LS.bIdx j' - 1 := by
    intro heq
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have h3 := LS.hbIdx_le_next j hj1 (by omega)
      have h4 : LS.aIdx (j + 1) ≤ LS.aIdx j' := by
        rcases eq_or_lt_of_le (show j + 1 ≤ j' by omega) with he | hlt'
        · rw [he]
        · exact (LS.haIdx_strict (j + 1) j' (by omega) hlt' hjr').le
      omega
    · have h3 := LS.hbIdx_le_next j' hj1' (by omega)
      have h4 : LS.aIdx (j' + 1) ≤ LS.aIdx j := by
        rcases eq_or_lt_of_le (show j' + 1 ≤ j by omega) with he | hlt'
        · rw [he]
        · exact (LS.haIdx_strict (j' + 1) j (by omega) hlt' hjr).le
      omega
  have hne_g : LS.mkGate j ≠ LS.mkGate j' := fun h => hne_idx (P.gate_inj
    (by have := LS.hbIdx_le_nF j hj1 hjr; omega)
    (by have := LS.hbIdx_le_nF j' hj1' hjr'; omega) h)
  rcases lt_or_gt_of_ne hne_g with hlt | hlt
  · exact Or.inl (P.seg_disjoint hga hgb hlt)
  · exact Or.inr (P.seg_disjoint hgb hga hlt)

/-- 经过全部 `r` 条长串标记。 -/
def AllMark (p : List ℕ) : Prop :=
  ∀ j, 1 ≤ j → j ≤ LS.r → P.gate (LS.aIdx j) ∈ P.passG p

open Classical in
/-- 第 6 节的付费门集合 `𝒫`。 -/
noncomputable def P_set : Finset ℕ :=
  (P.C.Fset Scholz.q).filter (fun g =>
    ∀ p ∈ P.Skel P.C.N, LS.AllMark p → g ∉ P.passNonOrdF p ∧ g ∉ P.passG p)

open Classical in
lemma P_set_sub_Fq : LS.P_set ⊆ P.C.Fset Scholz.q := Finset.filter_subset _ _

lemma ten_le_q : 10 ≤ Scholz.q := by
  have hC : 4 ≤ Scholz.C := le_trans (by norm_num) eight_le_C
  have h1 : 10 < 2 ^ (Scholz.C ^ 2) := by
    calc 10 < 2 ^ 4 := by norm_num
      _ ≤ 2 ^ (Scholz.C ^ 2) := Nat.pow_le_pow_right (by norm_num) (by nlinarith only [hC])
  have := q_gt
  omega

lemma P_set_sub_F10 : LS.P_set ⊆ P.C.Fset 10 :=
  LS.P_set_sub_Fq.trans (P.C.Fset_anti ten_le_q)

lemma P_set_sub_NonOrdF : LS.P_set ⊆ P.NonOrdF := by
  classical
  intro g hg
  have hF10 := LS.P_set_sub_F10 hg
  refine (P.mem_NonOrdF).mpr ⟨hF10, fun hord => ?_⟩
  have hcond := (Finset.mem_filter.mp hg).2
  have hbig := P.bigSkel_mem_Skel P.C.N le_rfl P.not_inner_N
  have hall : LS.AllMark (P.bigSkel P.C.N) := by
    intro j hj1 hjr
    have ha := LS.haIdx_mem j hj1 hjr
    obtain ⟨h1, h2, -⟩ := (P.mem_Starts).mp ha
    exact P.bigSkel_passes_all_OrdGates _ ((P.mem_OrdGates).mpr ⟨LS.aIdx j, h1, rfl, h2⟩)
  exact (hcond _ hbig hall).2 (P.bigSkel_passes_all_OrdGates g ((P.mem_OrdGates).mpr hord))

/-- 路径经过 `g ∈ NonOrdF` 的小槽则不会经过严格落在 `(sp g, g)` 内的任何节点。 -/
lemma passNonOrdF_skips_between : ∀ u, u ≤ P.C.N → ¬ P.Inner u →
    ∀ p ∈ P.Skel u, ∀ g ∈ P.passNonOrdF p, ∀ v ∈ p, ¬ (P.C.sp g < v ∧ v < g) := by
  classical
  intro u
  induction u using Nat.strong_induction_on with
  | _ u ih =>
    intro huN hI p hp g hg v hv
    by_cases h0 : u = 0
    · subst h0; rw [P.Skel_zero, Finset.mem_singleton] at hp; subst hp
      simp [passNonOrdF] at hg
    by_cases ht : P.IsTop u
    · rw [P.Skel_top h0 ht, Finset.mem_image] at hp
      obtain ⟨q, hq, rfl⟩ := hp
      obtain ⟨hg0, -⟩ := P.segOf_spec ht
      have hlt := P.segOf_lt ht
      rw [P.passNonOrdF_cons_of_mem hq] at hg
      simp only [ht, not_true_eq_false, false_and, ↓reduceIte, Finset.empty_union] at hg
      rcases List.mem_cons.mp hv with rfl | hv'
      · -- u = v，而 g ∈ passNonOrdF q ⇒ g ≤ sp (segOf u) < u
        obtain ⟨t, hqt, hqlt⟩ := P.Skel_lt _ q hq
        have hgq : g ∈ q := by
          have : ∀ w, ∀ r ∈ P.Skel w, ∀ x ∈ P.passNonOrdF r, x ∈ r := by
            intro w
            induction w using Nat.strong_induction_on with
            | _ w ihw =>
              intro r hr x hx
              by_cases hw0 : w = 0
              · subst hw0; rw [P.Skel_zero, Finset.mem_singleton] at hr; subst hr
                simp [passNonOrdF] at hx
              by_cases hwt : P.IsTop w
              · rw [P.Skel_top hw0 hwt, Finset.mem_image] at hr
                obtain ⟨r', hr', rfl⟩ := hr
                rw [P.passNonOrdF_cons_of_mem hr'] at hx
                simp only [hwt, not_true_eq_false, false_and, ↓reduceIte, Finset.empty_union] at hx
                exact List.mem_cons_of_mem _ (ihw _ (P.segOf_lt hwt) r' hr' x hx)
              by_cases hwN : w ≤ P.C.N
              · rw [P.Skel_norm hw0 hwt hwN, Finset.mem_image] at hr
                obtain ⟨r', hr', rfl⟩ := hr
                have hstep : ∀ z, z < w → r' ∈ P.Skel z → x ∈ w :: r' := by
                  intro z hzw hr'z
                  rw [P.passNonOrdF_cons_of_mem hr'z] at hx
                  rcases Finset.mem_union.mp hx with h1 | h1
                  · split_ifs at h1
                    · rw [Finset.mem_singleton] at h1; subst h1; exact List.mem_cons_self
                    · simp at h1
                  · exact List.mem_cons_of_mem _ (ihw z hzw r' hr'z x h1)
                rcases Finset.mem_union.mp hr' with h1 | h1
                · exact hstep _ (P.C.bp_lt w (Nat.pos_of_ne_zero hw0) hwN) h1
                · exact hstep _ (P.C.sp_lt (Nat.pos_of_ne_zero hw0) hwN) h1
              · rw [Skel] at hr; simp [hw0, hwt, hwN] at hr
          exact this _ q hq g hg
        rw [hqt, List.mem_cons] at hgq
        rcases hgq with rfl | hgq'
        · omega
        · have := hqlt g hgq'; omega
      · exact ih _ hlt (by omega) (P.not_inner_sp hg0) q hq g hg v hv'
    · have hu0 : 0 < u := Nat.pos_of_ne_zero h0
      obtain ⟨hIb, hIs⟩ := P.not_inner_parents hu0 huN hI ht
      rw [P.Skel_norm h0 ht huN, Finset.mem_image] at hp
      obtain ⟨q, hq, rfl⟩ := hp
      have hstep : ∀ z, z < u → ¬ P.Inner z → q ∈ P.Skel z →
          ¬ (P.C.sp g < v ∧ v < g) := by
        intro z hzu hIz hqz
        rw [P.passNonOrdF_cons_of_mem hqz] at hg
        rcases Finset.mem_union.mp hg with h1 | h1
        · split_ifs at h1 with hc
          · rw [Finset.mem_singleton] at h1; subst h1
            obtain ⟨-, -, hzq⟩ := hc
            rcases List.mem_cons.mp hv with rfl | hv'
            · omega
            · obtain ⟨t, hqt, hqlt⟩ := P.Skel_lt _ q hqz
              rw [hqt, List.mem_cons] at hv'
              rcases hv' with rfl | hv''
              · omega
              · have := hqlt v hv''; omega
          · simp at h1
        · rcases List.mem_cons.mp hv with rfl | hv'
          · obtain ⟨t, hqt, hqlt⟩ := P.Skel_lt _ q hqz
            -- g ∈ passNonOrdF q ⇒ g ≤ z < u
            have hgle : g ≤ z := by
              have hmem : ∀ w, ∀ r ∈ P.Skel w, ∀ x ∈ P.passNonOrdF r, x ≤ w := by
                intro w
                induction w using Nat.strong_induction_on with
                | _ w ihw =>
                  intro r hr x hx
                  by_cases hw0 : w = 0
                  · subst hw0; rw [P.Skel_zero, Finset.mem_singleton] at hr; subst hr
                    simp [passNonOrdF] at hx
                  by_cases hwt : P.IsTop w
                  · rw [P.Skel_top hw0 hwt, Finset.mem_image] at hr
                    obtain ⟨r', hr', rfl⟩ := hr
                    rw [P.passNonOrdF_cons_of_mem hr'] at hx
                    simp only [hwt, not_true_eq_false, false_and, ↓reduceIte, Finset.empty_union] at hx
                    have := ihw _ (P.segOf_lt hwt) r' hr' x hx
                    have := P.segOf_lt hwt; omega
                  by_cases hwN : w ≤ P.C.N
                  · rw [P.Skel_norm hw0 hwt hwN, Finset.mem_image] at hr
                    obtain ⟨r', hr', rfl⟩ := hr
                    have hst : ∀ z', z' < w → r' ∈ P.Skel z' → x ≤ w := by
                      intro z' hz' hr'z
                      rw [P.passNonOrdF_cons_of_mem hr'z] at hx
                      rcases Finset.mem_union.mp hx with h2 | h2
                      · split_ifs at h2
                        · rw [Finset.mem_singleton] at h2; omega
                        · simp at h2
                      · have := ihw z' hz' r' hr'z x h2; omega
                    rcases Finset.mem_union.mp hr' with h2 | h2
                    · exact hst _ (P.C.bp_lt w (Nat.pos_of_ne_zero hw0) hwN) h2
                    · exact hst _ (P.C.sp_lt (Nat.pos_of_ne_zero hw0) hwN) h2
                  · rw [Skel] at hr; simp [hw0, hwt, hwN] at hr
              exact hmem z q hqz g h1
            omega
          · exact ih z hzu (by omega) hIz q hqz g h1 v hv'
      rcases Finset.mem_union.mp hq with hq' | hq'
      · exact hstep _ (P.C.bp_lt u hu0 huN) hIb hq'
      · exact hstep _ (P.C.sp_lt hu0 huN) hIs hq'

/-- 跨越整段标记 `j` 的非普通 F 门必属 `𝒫`。 -/
theorem cross_mem_P_set {g j : ℕ} (hg : g ∈ P.NonOrdF) (hj1 : 1 ≤ j) (hjr : j ≤ LS.r)
    (h1 : P.C.sp g ≤ LS.mkL j) (h2 : LS.mkR j ≤ g) : g ∈ LS.P_set := by
  classical
  have hgF := ((P.mem_NonOrdF).mp hg).1
  obtain ⟨⟨hg0, hgN⟩, -⟩ := (P.C.mem_Fset).mp hgF
  have hmkOrd := LS.mkGate_OrdG hj1 hjr
  have hmk_lt := LS.mkL_lt_mkR hj1 hjr
  -- 1. g ∈ Fset q：l 10 g ≥ Bi j / 2 ≥ 2^(Gstar - 1) ≥ 4 * q + 2 ⇒ 2^q * sv g ≤ bv g
  have hgq : g ∈ P.C.Fset Scholz.q := by
    have hsp_eq := LS.mk_span_eq hj1 hjr
    have hl_ge : LS.Bi j / 2 ≤ P.C.l 10 g := by
      have hm1 := P.C.h_mono 10 h1
      have hm2 := P.C.h_mono 10 h2
      unfold Chain.l
      omega
    have hBi_ge : 2 ^ LS.Gstar ≤ LS.Bi j := by
      rw [LS.hBi_eq j hj1 hjr]
      have hL := LS.hL_ge j hj1 hjr
      have hAp := LS.hAi_pos j hj1 (by omega)
      calc 2 ^ LS.Gstar ≤ 2 ^ LS.L j := Nat.pow_le_pow_right (by norm_num) hL
        _ ≤ 2 ^ LS.L j * LS.Ai j := Nat.le_mul_of_pos_right _ hAp
    have hG_ge : 4 * Scholz.q + 4 ≤ LS.Gstar := by
      have hqD0 : 4 * Scholz.q + 4 < Scholz.D0 := by
        rw [Scholz.D0_def]
        have hq4 := four_le_q
        have h1 : 4 * Scholz.q + 4 < Scholz.q ^ 10 := by
          have hq3 : Scholz.q ^ 3 ≤ Scholz.q ^ 10 := Nat.pow_le_pow_right (by omega) (by norm_num)
          have hq2 : 16 ≤ Scholz.q ^ 2 := by nlinarith only [hq4]
          have hq3_ge : 16 * Scholz.q ≤ Scholz.q ^ 3 := by
            rw [show Scholz.q ^ 3 = Scholz.q ^ 2 * Scholz.q by ring]; nlinarith only [hq2, hq4]
          omega
        exact lt_trans h1 (lt_trans Nat.lt_two_pow_self Nat.lt_two_pow_self)
      have hDF := LS.D0_le_F
      have hFG : LS.F < LS.Gstar := by
        rw [← LS.Rs_zero, ← LS.Rs_20]; exact LS.Rs_lt (by norm_num)
      omega
    have h4q : 4 * Scholz.q + 2 ≤ P.C.l 10 g := by
      have h1 : 2 ^ (LS.Gstar - 1) ≤ LS.Bi j / 2 := by
        have hG1 : 1 ≤ LS.Gstar := by omega
        have heq : 2 ^ LS.Gstar = 2 * 2 ^ (LS.Gstar - 1) := by
          rw [← pow_succ', Nat.sub_add_cancel hG1]
        omega
      have h2 : LS.Gstar - 1 < 2 ^ (LS.Gstar - 1) := Nat.lt_two_pow_self
      omega
    have hgr := P.C.growth 10 (P.C.sp_lt hg0 hgN).le hgN
    have hsum := P.C.bv_add_sv hg0 hgN
    have hsv_le := P.C.sv_le_bv hg0 hgN
    have ha_le : P.C.a g ≤ 2 * P.C.bv g := by omega
    have ha4 : P.C.a g ^ 4 ≤ 16 * P.C.bv g ^ 4 := by
      have := Nat.pow_le_pow_left ha_le 4
      rw [mul_pow] at this; norm_num at this; exact this
    have h8_ge : 16 * (2 ^ Scholz.q) ^ 4 ≤ 8 ^ P.C.l 10 g := by
      have e1 : 16 * (2 ^ Scholz.q) ^ 4 = 2 ^ (4 * Scholz.q + 4) := by
        rw [← pow_mul, show (16 : ℕ) = 2 ^ 4 by norm_num, ← pow_add]; ring_nf
      have e2 : 8 ^ P.C.l 10 g = 2 ^ (3 * P.C.l 10 g) := by
        rw [show (8 : ℕ) = 2 ^ 3 by norm_num, ← pow_mul]
      rw [e1, e2]
      exact Nat.pow_le_pow_right (by norm_num) (by omega)
    have h16 : 16 * (2 ^ Scholz.q * P.C.sv g) ^ 4 ≤ 16 * P.C.bv g ^ 4 := by
      calc 16 * (2 ^ Scholz.q * P.C.sv g) ^ 4
          = (16 * (2 ^ Scholz.q) ^ 4) * P.C.sv g ^ 4 := by rw [mul_pow]; ring
        _ ≤ 8 ^ P.C.l 10 g * P.C.sv g ^ 4 := Nat.mul_le_mul_right _ h8_ge
        _ ≤ P.C.a g ^ 4 := hgr
        _ ≤ 16 * P.C.bv g ^ 4 := ha4
    have hpow4 : (2 ^ Scholz.q * P.C.sv g) ^ 4 ≤ P.C.bv g ^ 4 := by omega
    have hbv : 2 ^ Scholz.q * P.C.sv g ≤ P.C.bv g :=
      (Nat.pow_le_pow_iff_left (by norm_num : 4 ≠ 0)).mp hpow4
    exact (P.C.mem_Fset).mpr ⟨⟨hg0, hgN⟩, (P.C.g_ge_iff hg0 hgN).mpr hbv⟩
  -- 2. 任何经过全部标记的骨架路径都不能取 g
  refine Finset.mem_filter.mpr ⟨hgq, fun p hp hall => ⟨?_, ?_⟩⟩
  · intro hg_pass
    have hne : LS.mkR j ≠ g := fun heq => P.not_IsTop_of_NonOrdF hg ⟨LS.mkGate j, hmkOrd, heq⟩
    have hstrict : LS.mkR j < g := lt_of_le_of_ne h2 hne
    have hmk_pass : LS.mkGate j ∈ P.passG p := by
      have hmemA := hall j hj1 hjr
      have haM := LS.haIdx_mem j hj1 hjr
      have hbE := LS.hbIdx_eq j hj1 hjr
      have h1' := LS.haIdx_lt_bIdx j hj1 hjr
      have hcp := P.passG_const_of_str haM (k := LS.bIdx j - 1) (by omega) (by omega) hp
      exact hcp.mpr hmemA
    have htop_in : LS.mkR j ∈ p := (Finset.mem_filter.mp hmk_pass).2
    exact passNonOrdF_skips_between (P := P) P.C.N le_rfl P.not_inner_N p hp g hg_pass
      (LS.mkR j) htop_in ⟨by omega, hstrict⟩
  · intro hg_pass
    exact ((P.mem_NonOrdF).mp hg).2 ((P.mem_OrdGates).mp (Finset.mem_filter.mp hg_pass).1)

open Classical in
/-- 避开 `𝒫` 的权函数。 -/
noncomputable def xP (u : ℕ) : ℕ := if u ∈ LS.P_set then 0 else 1

lemma W_xP_eq_q : ∀ u, u ≤ P.C.N →
    P.C.W (P.C.Fset Scholz.q) LS.xP u = P.C.W (P.C.Fset 10) LS.xP u := by
  intro u
  induction u using Nat.strong_induction_on with
  | _ u ih =>
    intro huN
    rcases Nat.eq_zero_or_pos u with rfl | hu0
    · simp [P.C.W_zero]
    have hbp := P.C.bp_lt u hu0 huN
    have hsp := P.C.sp_lt hu0 huN
    rw [P.C.W_unfold _ _ hu0 huN, P.C.W_unfold _ _ hu0 huN,
      ih _ hbp (by omega), ih _ hsp (by omega)]
    by_cases huP : u ∈ LS.P_set
    · have hq : u ∈ P.C.Fset Scholz.q := LS.P_set_sub_Fq huP
      have h10 : u ∈ P.C.Fset 10 := LS.P_set_sub_F10 huP
      simp [hq, h10]
    · have hx1 : LS.xP u = 1 := by simp [xP, huP]
      simp [hx1]

lemma wt_xP_eq : ∀ u, u ≤ P.C.N → ¬ P.Inner u →
    ∀ p ∈ P.Skel u, P.wt LS.xP p =
      if Disjoint (P.passNonOrdF p) LS.P_set then P.wt (fun _ => 1) p else 0 := by
  classical
  intro u
  induction u using Nat.strong_induction_on with
  | _ u ih =>
    intro huN hI p hp
    by_cases h0 : u = 0
    · subst h0; rw [P.Skel_zero, Finset.mem_singleton] at hp; subst hp
      simp [wt, passNonOrdF]
    by_cases ht : P.IsTop u
    · rw [P.Skel_top h0 ht, Finset.mem_image] at hp
      obtain ⟨q, hq, rfl⟩ := hp
      obtain ⟨hg, -⟩ := P.segOf_spec ht
      have hlt := P.segOf_lt ht
      rw [P.wt_cons_of_mem hq, P.wt_cons_of_mem hq, P.passNonOrdF_cons_of_mem hq,
        ih _ hlt (by omega) (P.not_inner_sp hg) q hq]
      have hnotP : P.segOf u ∉ LS.P_set := fun h =>
        ((P.mem_NonOrdF).mp (LS.P_set_sub_NonOrdF h)).2 hg
      have hx1 : LS.xP (P.segOf u) = 1 := by simp [xP, hnotP]
      unfold stepW
      simp only [ht, not_true_eq_false, false_and, ↓reduceIte, Finset.empty_union, hx1]
      split_ifs <;> ring
    · have hu0 : 0 < u := Nat.pos_of_ne_zero h0
      obtain ⟨hIb, hIs⟩ := P.not_inner_parents hu0 huN hI ht
      rw [P.Skel_norm h0 ht huN, Finset.mem_image] at hp
      obtain ⟨q, hq, rfl⟩ := hp
      have hstep : ∀ z, z < u → ¬ P.Inner z → q ∈ P.Skel z →
          (z = P.C.bp u ∨ z = P.C.sp u) →
          P.wt LS.xP (u :: q) =
            if Disjoint (P.passNonOrdF (u :: q)) LS.P_set then P.wt (fun _ => 1) (u :: q) else 0 := by
        intro z hzu hIz hqz hzpar
        rw [P.wt_cons_of_mem hqz, P.wt_cons_of_mem hqz, P.passNonOrdF_cons_of_mem hqz,
          ih z hzu (by omega) hIz q hqz]
        unfold stepW edge wsp
        simp only [ht, ↓reduceIte, not_false_eq_true, true_and]
        by_cases huP : u ∈ LS.P_set
        · have huNO : u ∈ P.NonOrdF := LS.P_set_sub_NonOrdF huP
          have huF : u ∈ P.C.Fset 10 := ((P.mem_NonOrdF).mp huNO).1
          have hne : P.C.bp u ≠ P.C.sp u := P.Fset_bp_ne_sp huF
          have hx0 : LS.xP u = 0 := by simp [xP, huP]
          rcases hzpar with rfl | rfl
          · have hnb : ¬ (P.C.bp u = P.C.sp u) := hne
            have hnb' : ¬ (P.C.sp u = P.C.bp u) := Ne.symm hne
            simp only [huNO, hnb, hnb', and_false, ↓reduceIte, Finset.empty_union, huF, hx0]
            split_ifs <;> ring
          · have hnb : ¬ (P.C.bp u = P.C.sp u) := hne
            have hnd : ¬ Disjoint (({u} : Finset ℕ) ∪ P.passNonOrdF q) LS.P_set := by
              intro hd; exact Finset.disjoint_left.mp hd (by simp) huP
            simp only [huNO, hnb, hnd, and_self, ↓reduceIte, huF, hx0, zero_mul]
            simp
        · have hx1 : LS.xP u = 1 := by simp [xP, huP]
          have hdisj_eq : Disjoint ((if u ∈ P.NonOrdF ∧ z = P.C.sp u then {u} else ∅) ∪
              P.passNonOrdF q) LS.P_set ↔ Disjoint (P.passNonOrdF q) LS.P_set := by
            rw [Finset.disjoint_union_left]
            have h1 : Disjoint (if u ∈ P.NonOrdF ∧ z = P.C.sp u then ({u} : Finset ℕ) else ∅)
                LS.P_set := by
              split_ifs <;> simp [huP]
            exact ⟨fun h => h.2, fun h => ⟨h1, h⟩⟩
          simp only [hdisj_eq, hx1]
          split_ifs <;> ring
      rcases Finset.mem_union.mp hq with hq' | hq'
      · exact hstep _ (P.C.bp_lt u hu0 huN) hIb hq' (Or.inl rfl)
      · exact hstep _ (P.C.sp_lt hu0 huN) hIs hq' (Or.inr rfl)

lemma W_xP_eq_sum_ec {z : ℕ} (hsub : LS.P_set ⊆ P.C.Fset z) :
    P.C.W (P.C.Fset z) LS.xP P.C.N =
      ∑ S ∈ (P.C.Fset z \ LS.P_set).powerset, P.C.ec z S P.C.N := by
  classical
  have hW := P.C.sum_weighted (P.C.Fset z) (fun x hx => ((P.C.mem_Fset).mp hx).1.1)
    LS.xP P.C.N le_rfl
  rw [Chain.Φle_Fset_N] at hW
  rw [← hW]
  have hprod : ∀ S : Finset ℕ, ∏ i ∈ S, LS.xP i = if Disjoint S LS.P_set then 1 else 0 := by
    intro S
    by_cases hd : Disjoint S LS.P_set
    · rw [if_pos hd]
      apply Finset.prod_eq_one; intro i hi
      simp [xP, Finset.disjoint_left.mp hd hi]
    · rw [if_neg hd]
      rw [Finset.not_disjoint_iff] at hd
      obtain ⟨i, hiS, hiP⟩ := hd
      exact Finset.prod_eq_zero hiS (by simp [xP, hiP])
  simp_rw [hprod, ite_mul, one_mul, zero_mul]
  rw [← Finset.sum_filter]
  congr 1
  ext S
  simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_sdiff]

/-- 6.1 节核心权重下界：不取 `𝒫` 的路径权重至少 `2^{c - 1}`。 -/
theorem nu_YnoP_ge (hc : P.c = Scholz.c) (hK : P.K = Scholz.K) :
    2 ^ (P.c - 1) ≤ nu (P.C.W (P.C.Fset 10) LS.xP P.C.N) := by
  classical
  have ha_eq : P.C.a P.C.N = ∑ p ∈ P.Skel P.C.N, P.wt (fun _ => 1) p := by
    rw [← P.skel_sum (fun _ => 1) P.C.N le_rfl P.not_inner_N]
    exact (P.C.W_one (P.C.Fset 10) P.C.N le_rfl).symm
  have hY_eq : P.C.W (P.C.Fset 10) LS.xP P.C.N = ∑ p ∈ P.Skel P.C.N, P.wt LS.xP p :=
    P.skel_sum LS.xP P.C.N le_rfl P.not_inner_N
  let BadSkel := (P.Skel P.C.N).filter (fun p => ¬ LS.AllMark p)
  have hle_sum : P.C.a P.C.N = P.C.W (P.C.Fset 10) LS.xP P.C.N +
      ∑ p ∈ BadSkel, (P.wt (fun _ => 1) p - P.wt LS.xP p) := by
    rw [ha_eq, hY_eq,
      ← Finset.sum_filter_add_sum_filter_not (P.Skel P.C.N) (fun p => LS.AllMark p),
      ← Finset.sum_filter_add_sum_filter_not (P.Skel P.C.N) (fun p => LS.AllMark p)]
    have hgood_eq : ∀ p ∈ (P.Skel P.C.N).filter (fun p => LS.AllMark p),
        P.wt (fun _ => 1) p = P.wt LS.xP p := by
      intro p hp
      obtain ⟨hpS, hall⟩ := Finset.mem_filter.mp hp
      rw [LS.wt_xP_eq P.C.N le_rfl P.not_inner_N p hpS, if_pos]
      rw [Finset.disjoint_right]
      intro g hgP
      exact ((Finset.mem_filter.mp hgP).2 p hpS hall).1
    have hle_wt : ∀ p ∈ BadSkel, P.wt LS.xP p ≤ P.wt (fun _ => 1) p := by
      intro p hp
      have hpS := (Finset.mem_filter.mp hp).1
      rw [LS.wt_xP_eq P.C.N le_rfl P.not_inner_N p hpS]
      split_ifs <;> omega
    rw [Finset.sum_congr rfl hgood_eq]
    have hadd : ∑ p ∈ BadSkel, P.wt (fun _ => 1) p =
        ∑ p ∈ BadSkel, P.wt LS.xP p + ∑ p ∈ BadSkel, (P.wt (fun _ => 1) p - P.wt LS.xP p) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro p hp; have := hle_wt p hp; omega
    change _ + ∑ p ∈ BadSkel, P.wt (fun _ => 1) p = _
    rw [hadd, ← add_assoc]
  -- 每条 BadSkel 路径的贡献 ≤ 2^{nF 10 - Gstar}
  have hnu_bad : ∀ p ∈ BadSkel,
      nu (P.wt (fun _ => 1) p - P.wt LS.xP p) ≤ 2 ^ (P.C.nF 10 - LS.Gstar) := by
    intro p hp
    obtain ⟨hpS, hnotAll⟩ := Finset.mem_filter.mp hp
    have hval : P.wt (fun _ => 1) p - P.wt LS.xP p = 0 ∨
        P.wt (fun _ => 1) p - P.wt LS.xP p = P.wt (fun _ => 1) p := by
      rw [LS.wt_xP_eq P.C.N le_rfl P.not_inner_N p hpS]
      split_ifs <;> simp
    rcases hval with h0 | h1
    · rw [h0, nu_zero]; exact Nat.zero_le _
    · rw [h1, P.wt_one P.C.N p hpS, nu_two_pow_mul]
      refine le_trans (nu_prod_two_pow_add_one _ _) (Nat.pow_le_pow_right (by norm_num) ?_)
      unfold AllMark at hnotAll; push Not at hnotAll
      obtain ⟨j, hj1, hjr, hmiss⟩ := hnotAll
      let Mj := (Finset.Ico (LS.aIdx j) (LS.bIdx j)).image P.gate
      have hsub1 : P.passG p ⊆ P.C.Fset 10 := fun g hg =>
        P.OrdG_F ((P.mem_OrdGates).mp (Finset.mem_filter.mp hg).1)
      have hsub2 : Mj ⊆ P.C.Fset 10 := by
        intro g hg
        obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hg
        have hqI := Finset.mem_Ico.mp hq
        have hbN := LS.hbIdx_le_nF j hj1 hjr
        exact P.gate_mem (by omega)
      have hdisj : Disjoint (P.passG p) Mj := by
        rw [Finset.disjoint_left]
        intro g hg1 hg2
        obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hg2
        have hqI := Finset.mem_Ico.mp hq
        have haM := LS.haIdx_mem j hj1 hjr
        have hbE := LS.hbIdx_eq j hj1 hjr
        have hcp := P.passG_const_of_str haM hqI.1 (by omega) hpS
        exact hmiss (hcp.mp hg1)
      have hcardMj : Mj.card = LS.L j := by
        rw [Finset.card_image_of_injOn (fun a ha b hb he => by
          have ha' := Finset.mem_Ico.mp (Finset.mem_coe.mp ha)
          have hb' := Finset.mem_Ico.mp (Finset.mem_coe.mp hb)
          have hbN := LS.hbIdx_le_nF j hj1 hjr
          exact P.gate_inj (by omega) (by omega) he), Nat.card_Ico, LS.hL_eq j hj1 hjr]
      have hcard_sum : (P.passG p).card + Mj.card ≤ P.C.nF 10 := by
        rw [← Finset.card_union_of_disjoint hdisj]
        exact Finset.card_le_card (Finset.union_subset hsub1 hsub2)
      have hLG : LS.Gstar ≤ Mj.card := hcardMj.symm ▸ LS.hL_ge j hj1 hjr
      exact Nat.le_sub_of_add_le (le_trans (Nat.add_le_add_left hLG _) hcard_sum)
  have hnF10_le : P.C.nF 10 ≤ P.c + 2 * P.K := by
    have h1 := P.nF_le 10
    have h2 := P.J_le 10 le_rfl
    have hD0 := P.C.Dsum_nonneg 10
    have hKge := P.K_ge
    have hreal : (P.C.nF 10 : ℝ) ≤ (P.c + 2 * P.K : ℕ) := by
      push_cast; linarith
    exact_mod_cast hreal
  have hbad_lt : ∑ p ∈ BadSkel, nu (P.wt (fun _ => 1) p - P.wt LS.xP p) < 2 ^ (P.c - 1) := by
    have hcard_bad : BadSkel.card ≤ 2 ^ (2 ^ 302 * P.K) := by
      calc BadSkel.card ≤ (P.Skel P.C.N).card := Finset.card_filter_le _ _
        _ ≤ 2 ^ (2 ^ 302 * P.K) := by
            have h1 := P.card_Skel_le_pow_branch P.C.N le_rfl P.not_inner_N
            have h2 : (P.BranchSet.filter (· ≤ P.C.N)).card ≤ 2 ^ 302 * P.K :=
              le_trans (Finset.card_filter_le _ _) P.card_BranchSet_le
            exact le_trans h1 (Nat.pow_le_pow_right (by norm_num) h2)
    have hsum_le : ∑ p ∈ BadSkel, nu (P.wt (fun _ => 1) p - P.wt LS.xP p) ≤
        2 ^ (2 ^ 302 * P.K) * 2 ^ (P.C.nF 10 - LS.Gstar) := by
      calc ∑ p ∈ BadSkel, nu (P.wt (fun _ => 1) p - P.wt LS.xP p)
          ≤ ∑ _p ∈ BadSkel, 2 ^ (P.C.nF 10 - LS.Gstar) := Finset.sum_le_sum hnu_bad
        _ = BadSkel.card * 2 ^ (P.C.nF 10 - LS.Gstar) := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ 2 ^ (2 ^ 302 * P.K) * 2 ^ (P.C.nF 10 - LS.Gstar) := Nat.mul_le_mul_right _ hcard_bad
    have hKG : 2 ^ 302 * P.K + 2 * P.K + 2 < LS.Gstar := by
      have h1 : 2 ^ 302 * P.K + 2 * P.K + 2 ≤ 2 ^ 320 * P.K := by
        have hKp := P.hK
        have h302 : 2 ^ 302 + 3 ≤ 2 ^ 320 := by
          have h1' : 3 ≤ 2 ^ 302 := by
            have : 2 ^ 2 ≤ 2 ^ 302 := Nat.pow_le_pow_right (by norm_num) (by norm_num)
            omega
          have h2' : 2 ^ 320 = 2 ^ 302 * 2 ^ 18 := by rw [← pow_add]
          have h3' : 2 ^ 302 * 2 ≤ 2 ^ 302 * 2 ^ 18 :=
            Nat.mul_le_mul_left _ (by norm_num)
          omega
        calc 2 ^ 302 * P.K + 2 * P.K + 2 ≤ 2 ^ 302 * P.K + 3 * P.K := by omega
          _ = (2 ^ 302 + 3) * P.K := by ring
          _ ≤ 2 ^ 320 * P.K := Nat.mul_le_mul_right P.K h302
      have h2 : 2 ^ 320 * P.K < Scholz.D0 := by
        rw [hK]
        have hd : Scholz.q ^ 10 < Scholz.D0 := by
          rw [Scholz.D0_def]; exact lt_trans Nat.lt_two_pow_self Nat.lt_two_pow_self
        exact lt_trans two_pow_320_mul_K_lt_q10 hd
      have h3 : LS.F < LS.Gstar := by
        rw [← LS.Rs_zero, ← LS.Rs_20]; exact LS.Rs_lt (by norm_num)
      have h4 := LS.D0_le_F
      omega
    have hGc : LS.Gstar < P.c := hc.symm ▸ LS.Gstar_lt_c
    rw [← pow_add] at hsum_le
    have hexp : 2 ^ 302 * P.K + (P.C.nF 10 - LS.Gstar) < P.c - 1 := by omega
    exact lt_of_le_of_lt hsum_le (Nat.pow_lt_pow_right (by norm_num) hexp)
  have hnu_a : P.n = nu (P.C.a P.C.N) := P.nu_Y.symm
  have hsub : P.n ≤ nu (P.C.W (P.C.Fset 10) LS.xP P.C.N) +
      ∑ p ∈ BadSkel, nu (P.wt (fun _ => 1) p - P.wt LS.xP p) := by
    rw [hnu_a, hle_sum]
    exact le_trans (nu_add_le _ _) (Nat.add_le_add_left (nu_sum_le _ _) _)
  have hc1 : 1 ≤ P.c := by have : LS.Gstar < P.c := hc.symm ▸ LS.Gstar_lt_c; omega
  have h2c : 2 ^ P.c = 2 ^ (P.c - 1) + 2 ^ (P.c - 1) := by
    have : 2 ^ P.c = 2 * 2 ^ (P.c - 1) := by rw [← pow_succ', Nat.sub_add_cancel hc1]
    omega
  have hn := P.hn
  omega

/-! ## 四、(23)、自由门交叠与短跨度界、`NonOnLFree` 与 (24) -/

open Classical in
/-- 自由 F 门：`Fset 10 \ 𝒫`。 -/
noncomputable def Free : Finset ℕ := P.C.Fset 10 \ LS.P_set

open Classical in
/-- 跨度不超过 20 的自由门。 -/
noncomputable def Wshort : Finset ℕ := LS.Free.filter (fun g => P.C.l 10 g ≤ 20)

/-- 自由门内部冲突：`(sp j, j)` 内有别的自由门。 -/
def IsCfFree (j : ℕ) : Prop := ∃ f ∈ LS.Free, P.C.sp j < f ∧ f < j

open Classical in
/-- 冲突自由门集合。 -/
noncomputable def Cf_free : Finset ℕ := LS.Free.filter (fun j => LS.IsCfFree j)

open Classical in
/-- 6.1 节例外自由门：`Wshort ∪ Cf_free`。 -/
noncomputable def ExcFree : Finset ℕ := LS.Wshort ∪ LS.Cf_free

open Classical in
/-- 剩余自由门：`Free \ ExcFree`。 -/
noncomputable def FreeRem : Finset ℕ := LS.Free \ LS.ExcFree

open Classical in
/-- 头不在 `OnLFull k₀` 上的剩余自由门。 -/
noncomputable def NonOnLFree (k₀ : ℕ) : Finset ℕ :=
  LS.FreeRem.filter (fun g => ¬ P.OnLFull k₀ g)

open Classical in
/-- 6.2 节的集合 `𝒟`（含 `𝒫`、交叠/短跨度例外与头不在 `𝓛` 的剩余自由门）。 -/
noncomputable def D_set (k₀ : ℕ) : Finset ℕ :=
  LS.P_set ∪ LS.ExcFree ∪ LS.NonOnLFree k₀

open Classical in
/-- 10.2 节的例外头集合 `Xh`（自由门例外、不在 `𝓛` 的自由门、B 门、不在 `𝓛` 的 G 门）。 -/
noncomputable def Xh_set (k₀ : ℕ) : Finset ℕ :=
  LS.ExcFree ∪ LS.NonOnLFree k₀ ∪ P.C.Bset 10 ∪ P.NonBigG

lemma FreeRem_sub_Free : LS.FreeRem ⊆ LS.Free := Finset.sdiff_subset

lemma Free_sub_F10 : LS.Free ⊆ P.C.Fset 10 := Finset.sdiff_subset

lemma mem_FreeRem {j : ℕ} :
    j ∈ LS.FreeRem ↔ j ∈ LS.Free ∧ ¬ LS.IsCfFree j ∧ 20 < P.C.l 10 j := by
  classical
  unfold FreeRem ExcFree Wshort Cf_free
  simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_filter, not_or, not_and, not_le]
  constructor
  · rintro ⟨hF, h1, h2⟩; exact ⟨hF, h2 hF, h1 hF⟩
  · rintro ⟨hF, h1, h2⟩; exact ⟨hF, fun _ => h2, fun _ => h1⟩

lemma FreeRem_disj {j j' : ℕ} (hj : j ∈ LS.Free) (hj' : j' ∈ LS.FreeRem) (hjj : j < j') :
    j ≤ P.C.sp j' := by
  by_contra h; push Not at h
  exact ((LS.mem_FreeRem).mp hj').2.1 ⟨j, hj, h, hjj⟩

lemma FreeRem_layer_lt {j j' : ℕ} (hj : j ∈ LS.FreeRem) (hj' : j' ∈ LS.FreeRem) (hjj : j < j') :
    P.C.h 10 (P.C.sp j) < P.C.h 10 j ∧ P.C.h 10 j ≤ P.C.h 10 (P.C.sp j') ∧
      P.C.h 10 (P.C.sp j') < P.C.h 10 j' := by
  have hl1 := ((LS.mem_FreeRem).mp hj).2.2
  have hl2 := ((LS.mem_FreeRem).mp hj').2.2
  have hdisj := LS.FreeRem_disj (LS.FreeRem_sub_Free hj) hj' hjj
  have hm := P.C.h_mono 10 hdisj
  unfold Chain.l at hl1 hl2
  omega

lemma FreeRem_h_inj : Set.InjOn (P.C.h 10) (LS.FreeRem : Set ℕ) := by
  intro a ha b hb heq
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · have := LS.FreeRem_layer_lt (Finset.mem_coe.mp ha) (Finset.mem_coe.mp hb) h; omega
  · have := LS.FreeRem_layer_lt (Finset.mem_coe.mp hb) (Finset.mem_coe.mp ha) h; omega

lemma FreeRem_hsp_inj : Set.InjOn (fun j => P.C.h 10 (P.C.sp j)) (LS.FreeRem : Set ℕ) := by
  intro a ha b hb heq
  dsimp only at heq
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · obtain ⟨h1, h2, _⟩ := LS.FreeRem_layer_lt (Finset.mem_coe.mp ha) (Finset.mem_coe.mp hb) h; omega
  · obtain ⟨h1, h2, _⟩ := LS.FreeRem_layer_lt (Finset.mem_coe.mp hb) (Finset.mem_coe.mp ha) h; omega

private lemma q_pow_bounds :
    1 ≤ Scholz.q ^ 3 ∧ Scholz.q + 7 ≤ Scholz.q ^ 3 ∧ 20 ≤ Scholz.q ^ 4 := by
  have hq4 : 4 ≤ Scholz.q := four_le_q
  have hq2 : 16 ≤ Scholz.q ^ 2 := by nlinarith only [hq4]
  have hq3_1 : 1 ≤ Scholz.q ^ 3 := Nat.one_le_pow 3 Scholz.q (by omega)
  have hq3_ge : 16 * Scholz.q ≤ Scholz.q ^ 3 := by
    rw [show Scholz.q ^ 3 = Scholz.q ^ 2 * Scholz.q by ring]; nlinarith only [hq2, hq4]
  have hq4_ge : 4 ^ 4 ≤ Scholz.q ^ 4 := Nat.pow_le_pow_left hq4 4
  exact ⟨hq3_1, by omega, by omega⟩

section UnderEq22

variable (hc : P.c = Scholz.c) (hK : P.K = Scholz.K) (hP22 : 2 * Scholz.m - 1 ≤ LS.P_set.card)
include hc hK hP22

lemma K_sub_P22 : P.K - LS.P_set.card ≤ Scholz.q ^ 3 := by
  have hKe : Scholz.K = 2 * Scholz.m + Scholz.v * (Scholz.q - 1) := K_eq
  have hq3 : 1 ≤ Scholz.q ^ 3 := q_pow_bounds.1
  have hvq : Scholz.v * (Scholz.q - 1) = Scholz.q ^ 3 - 1 := by
    unfold Scholz.v
    have hq1 : 1 ≤ Scholz.q := four_le_q.trans' (by norm_num)
    zify [hq1, hq3]
    ring
  have hm1 := one_le_m
  omega

lemma K_sub_P22_real : (P.K : ℝ) - LS.P_set.card ≤ (Scholz.q : ℝ) ^ 3 := by
  have hKe : Scholz.K = 2 * Scholz.m + Scholz.v * (Scholz.q - 1) := K_eq
  have hq3 : 1 ≤ Scholz.q ^ 3 := q_pow_bounds.1
  have hvq : Scholz.v * (Scholz.q - 1) = Scholz.q ^ 3 - 1 := by
    unfold Scholz.v
    have hq1 : 1 ≤ Scholz.q := four_le_q.trans' (by norm_num)
    zify [hq1, hq3]
    ring
  have hm1 := one_le_m
  have hnat : P.K ≤ LS.P_set.card + Scholz.q ^ 3 := by omega
  have hr : (P.K : ℝ) ≤ (LS.P_set.card : ℝ) + (Scholz.q : ℝ) ^ 3 := by exact_mod_cast hnat
  linarith

lemma q_gt_2pow20 : 2 ^ 20 < Scholz.q := by
  have h1 : 20 < Scholz.C ^ 2 := by nlinarith [eight_le_C]
  exact lt_trans (Nat.pow_lt_pow_right (by norm_num) h1) q_gt

lemma Jq_lt_one : P.C.Jsum Scholz.q ≤ 1 := by
  have h1 := P.J_le Scholz.q ten_le_q
  have hKlt : P.K < 3 * Scholz.q ^ 4 := hK ▸ K_lt
  have hq20 := LS.q_gt_2pow20 hc hK hP22
  have hnum : (2 : ℝ) ^ 8 * (P.K + Scholz.q + 20) ≤ (2 : ℝ) ^ Scholz.q := by
    have hnat : 2 ^ 8 * (P.K + Scholz.q + 20) ≤ 2 ^ Scholz.q := by
      have ha : 2 ^ 8 * (P.K + Scholz.q + 20) ≤ Scholz.q ^ 6 := by
        have hq4 : 4 ≤ Scholz.q := four_le_q
        have h256 : 2 ^ 8 * 4 ≤ Scholz.q ^ 2 := by nlinarith only [hq20]
        have hsum : P.K + Scholz.q + 20 ≤ 4 * Scholz.q ^ 4 := by
          have hq14 : Scholz.q ≤ Scholz.q ^ 4 := Nat.le_self_pow (by norm_num) _
          have h20 : 20 ≤ Scholz.q ^ 4 := q_pow_bounds.2.2
          have hq2_16 : 16 ≤ Scholz.q ^ 2 := by nlinarith only [hq4]
          have hq4_ge : 16 * Scholz.q ≤ Scholz.q ^ 4 := by
            have hq3_ge := q_pow_bounds.2.1
            have : Scholz.q ^ 3 ≤ Scholz.q ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
            have hq3_16 : 16 * Scholz.q ≤ Scholz.q ^ 3 := by
              rw [show Scholz.q ^ 3 = Scholz.q ^ 2 * Scholz.q by ring]; nlinarith only [hq2_16, hq4]
            omega
          omega
        calc 2 ^ 8 * (P.K + Scholz.q + 20)
            ≤ 2 ^ 8 * (4 * Scholz.q ^ 4) := Nat.mul_le_mul_left _ hsum
          _ = (2 ^ 8 * 4) * Scholz.q ^ 4 := by ring
          _ ≤ Scholz.q ^ 2 * Scholz.q ^ 4 := Nat.mul_le_mul_right _ h256
          _ = Scholz.q ^ 6 := by rw [← pow_add]
      have hb : Scholz.q ^ 6 ≤ 2 ^ Scholz.q := by
        have hl : Nat.log 2 Scholz.q + 1 ≤ Scholz.q / 6 := by
          have h2log : 2 ^ Nat.log 2 Scholz.q ≤ Scholz.q := Nat.pow_log_le_self 2 (by omega)
          have h12 : ∀ t, 6 * (t + 1) ≤ 2 ^ t ∨ t < 6 := by
            intro t; induction t with
            | zero => right; omega
            | succ k ih =>
              rcases ih with h | h
              · left; rw [pow_succ]; omega
              · by_cases hk : k = 5
                · subst hk; left; norm_num
                · right; omega
          rcases h12 (Nat.log 2 Scholz.q) with h | h
          · omega
          · omega
        have hlt := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) Scholz.q
        calc Scholz.q ^ 6 ≤ (2 ^ (Nat.log 2 Scholz.q + 1)) ^ 6 := Nat.pow_le_pow_left hlt.le 6
          _ = 2 ^ ((Nat.log 2 Scholz.q + 1) * 6) := (pow_mul 2 _ 6).symm
          _ ≤ 2 ^ Scholz.q := Nat.pow_le_pow_right (by norm_num) (by omega)
      exact le_trans ha hb
    exact_mod_cast hnat
  have hpos : (0 : ℝ) < (2 : ℝ) ^ Scholz.q := by positivity
  have hdiv : (2 : ℝ) ^ 8 * (P.K + Scholz.q + 20) / (2 : ℝ) ^ Scholz.q ≤ 1 := by
    rw [div_le_one hpos]; exact hnum
  linarith

/-- (23) 核心：`D(q) ≤ 10 q^3`。 -/
theorem Dsum_q_le : P.C.Dsum Scholz.q ≤ 10 * (Scholz.q : ℝ) ^ 3 := by
  classical
  have hYge := LS.nu_YnoP_ge hc hK
  rw [← LS.W_xP_eq_q P.C.N le_rfl, LS.W_xP_eq_sum_ec LS.P_set_sub_Fq] at hYge
  have hcard_sdiff : (P.C.Fset Scholz.q \ LS.P_set).card = P.C.nF Scholz.q - LS.P_set.card := by
    rw [Finset.card_sdiff_of_subset LS.P_set_sub_Fq]; rfl
  have hYle : nu (∑ S ∈ (P.C.Fset Scholz.q \ LS.P_set).powerset, P.C.ec Scholz.q S P.C.N) ≤
      ((2 * Scholz.q + 4) * P.C.nB Scholz.q + 1) * 2 ^ (P.C.nF Scholz.q - LS.P_set.card) := by
    calc nu (∑ S ∈ (P.C.Fset Scholz.q \ LS.P_set).powerset, P.C.ec Scholz.q S P.C.N)
        ≤ ∑ S ∈ (P.C.Fset Scholz.q \ LS.P_set).powerset, nu (P.C.ec Scholz.q S P.C.N) :=
          nu_sum_le _ _
      _ ≤ ∑ _S ∈ (P.C.Fset Scholz.q \ LS.P_set).powerset,
            ((2 * Scholz.q + 4) * P.C.nB Scholz.q + 1) :=
          Finset.sum_le_sum (fun S hS => P.C.nu_ec_le Scholz.q (by have := four_le_q; omega) S
            ((Finset.mem_powerset.mp hS).trans Finset.sdiff_subset))
      _ = ((2 * Scholz.q + 4) * P.C.nB Scholz.q + 1) * 2 ^ (P.C.nF Scholz.q - LS.P_set.card) := by
          rw [Finset.sum_const, Finset.card_powerset, hcard_sdiff, smul_eq_mul, mul_comm]
  have hcomb : 2 ^ (P.c - 1) ≤
      ((2 * Scholz.q + 4) * P.C.nB Scholz.q + 1) * 2 ^ (P.C.nF Scholz.q - LS.P_set.card) :=
    le_trans hYge hYle
  have hreal : (2 : ℝ) ^ (P.c - 1) ≤
      ((2 * (Scholz.q : ℝ) + 4) * P.C.nB Scholz.q + 1) *
        (2 : ℝ) ^ (P.C.nF Scholz.q - LS.P_set.card) := by exact_mod_cast hcomb
  have hlog := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) hreal
  rw [Real.logb_mul (by positivity) (by positivity), Real.logb_pow, Real.logb_pow,
    Real.logb_self_eq_one (by norm_num), mul_one, mul_one] at hlog
  have hP_le_nFq : LS.P_set.card ≤ P.C.nF Scholz.q := Finset.card_le_card LS.P_set_sub_Fq
  have hc1 : 1 ≤ P.c := by have : LS.Gstar < P.c := hc.symm ▸ LS.Gstar_lt_c; omega
  have hcast1 : ((P.c - 1 : ℕ) : ℝ) = (P.c : ℝ) - 1 := by rw [Nat.cast_sub hc1]; norm_num
  have hcast2 : ((P.C.nF Scholz.q - LS.P_set.card : ℕ) : ℝ) =
      (P.C.nF Scholz.q : ℝ) - LS.P_set.card := Nat.cast_sub hP_le_nFq
  rw [hcast1, hcast2] at hlog
  have hnFq := P.nF_le Scholz.q
  have hJq := LS.Jq_lt_one hc hK hP22
  have hKP := LS.K_sub_P22_real hc hK hP22
  have hB := P.C.nB_le_four_D Scholz.q
  have hD0 := P.C.Dsum_nonneg Scholz.q
  have hlog_bd : Real.logb 2 ((2 * (Scholz.q : ℝ) + 4) * P.C.nB Scholz.q + 1) ≤
      P.C.Dsum Scholz.q / 2 + (Scholz.q : ℝ) + 5 := by
    have h1 : (2 * (Scholz.q : ℝ) + 4) * P.C.nB Scholz.q + 1 ≤
        1 + (8 * (Scholz.q : ℝ) + 16) * P.C.Dsum Scholz.q := by
      have : (0 : ℝ) ≤ 2 * Scholz.q + 4 := by positivity
      nlinarith
    exact le_trans (Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) h1)
      (logb_one_add_mul_le Scholz.q (P.C.Dsum Scholz.q) hD0)
  have hq_le_q3 : (Scholz.q : ℝ) + 7 ≤ (Scholz.q : ℝ) ^ 3 := by
    exact_mod_cast q_pow_bounds.2.1
  linarith

theorem nB_10_le : (P.C.nB 10 : ℝ) ≤ 40 * (Scholz.q : ℝ) ^ 3 := by
  have hDq := LS.Dsum_q_le hc hK hP22
  have hDmono : P.C.Dsum 10 ≤ P.C.Dsum Scholz.q := by
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_Icc] at hj ⊢
      have hq10 : (10 : ℝ) ≤ Scholz.q := by exact_mod_cast ten_le_q
      exact ⟨hj.1, lt_of_lt_of_le hj.2 hq10⟩
    · intro j hj _
      simp only [Finset.mem_filter, Finset.mem_Icc] at hj
      exact P.C.δ_nonneg (by omega) hj.1.2
  have hB := P.C.nB_le_four_D 10
  linarith

theorem Jsum_10_le : P.C.Jsum 10 ≤ 2 ^ 9 * (Scholz.q : ℝ) ^ 3 := by
  classical
  have hDq := LS.Dsum_q_le hc hK hP22
  have hJq := LS.Jq_lt_one hc hK hP22
  have hsub : P.C.Fset Scholz.q ⊆ P.C.Fset 10 := P.C.Fset_anti ten_le_q
  have hsplit : P.C.Jsum 10 = P.C.Jsum Scholz.q +
      ∑ j ∈ P.C.Fset 10 \ P.C.Fset Scholz.q, Real.logb 2 ((P.C.a j : ℝ) / P.C.bv j) := by
    unfold Jsum
    rw [← Finset.sum_sdiff hsub, add_comm]
  have hmid_sub : P.C.Fset 10 \ P.C.Fset Scholz.q ⊆
      (Icc 1 P.C.N).filter (fun j => P.C.g j < Scholz.q) := by
    intro j hj
    obtain ⟨hj10, hjnq⟩ := Finset.mem_sdiff.mp hj
    obtain ⟨⟨h0, hN⟩, -⟩ := (P.C.mem_Fset).mp hj10
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hN⟩, ?_⟩
    by_contra hge; push Not at hge
    exact hjnq ((P.C.mem_Fset).mpr ⟨⟨h0, hN⟩, hge⟩)
  have hmid_le : ∑ j ∈ P.C.Fset 10 \ P.C.Fset Scholz.q,
      Real.logb 2 ((P.C.a j : ℝ) / P.C.bv j) ≤ 2 * P.C.Dsum Scholz.q := by
    have h1 : ∀ j ∈ P.C.Fset 10 \ P.C.Fset Scholz.q,
        Real.logb 2 ((P.C.a j : ℝ) / P.C.bv j) ≤ 2 * P.C.δ j := by
      intro j hj
      have hj10 := (Finset.mem_sdiff.mp hj).1
      obtain ⟨⟨h0, hN⟩, -⟩ := (P.C.mem_Fset).mp hj10
      have hfl := P.C.le_fl_of_F hj10
      have hJle := P.C.Jterm_le h0 hN
      have hδge := P.C.F_δ_ge hj10
      have hp10 : (1 / 2 : ℝ) ^ P.C.fl j ≤ (1 / 2 : ℝ) ^ 10 :=
        pow_le_pow_of_le_one (by positivity) (by norm_num) hfl
      have hJsmall : Real.logb 2 ((P.C.a j : ℝ) / P.C.bv j) ≤ 1 / 4 := by
        have : (2 : ℝ) * (1 / 2 : ℝ) ^ 10 ≤ 1 / 4 := by norm_num
        linarith
      linarith
    calc ∑ j ∈ P.C.Fset 10 \ P.C.Fset Scholz.q, Real.logb 2 ((P.C.a j : ℝ) / P.C.bv j)
        ≤ ∑ j ∈ P.C.Fset 10 \ P.C.Fset Scholz.q, 2 * P.C.δ j := Finset.sum_le_sum h1
      _ = 2 * ∑ j ∈ P.C.Fset 10 \ P.C.Fset Scholz.q, P.C.δ j := (Finset.mul_sum ..).symm
      _ ≤ 2 * P.C.Dsum Scholz.q := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          apply Finset.sum_le_sum_of_subset_of_nonneg hmid_sub
          intro j hj _; simp only [Finset.mem_filter, Finset.mem_Icc] at hj
          exact P.C.δ_nonneg (by omega) hj.1.2
  have hq4 : (1 : ℝ) ≤ (Scholz.q : ℝ) ^ 3 := by exact_mod_cast q_pow_bounds.1
  linarith

/-- (23) 第一式：`b - |𝒫| ≤ c + 2^{11} q^3`。 -/
theorem card_Free_le : (LS.Free.card : ℝ) ≤ P.c + 2 ^ 11 * (Scholz.q : ℝ) ^ 3 := by
  have hcard : LS.Free.card = P.C.nF 10 - LS.P_set.card := by
    unfold Free; rw [Finset.card_sdiff_of_subset LS.P_set_sub_F10]; rfl
  have hPle : LS.P_set.card ≤ P.C.nF 10 := Finset.card_le_card LS.P_set_sub_F10
  have hcast : (LS.Free.card : ℝ) = (P.C.nF 10 : ℝ) - LS.P_set.card := by
    rw [hcard]; exact Nat.cast_sub hPle
  have hnF := P.nF_le 10
  have hD0 := P.C.Dsum_nonneg 10
  have hJ := LS.Jsum_10_le hc hK hP22
  have hKP := LS.K_sub_P22_real hc hK hP22
  have hq0 : (0 : ℝ) ≤ (Scholz.q : ℝ) ^ 3 := by positivity
  linarith

/-- (23) 第二式：`|𝒫| ≤ K + 2^{12} q^3`。 -/
theorem card_P_set_le : (LS.P_set.card : ℝ) ≤ P.K + 2 ^ 12 * (Scholz.q : ℝ) ^ 3 := by
  classical
  have hYge := LS.nu_YnoP_ge hc hK
  rw [LS.W_xP_eq_sum_ec LS.P_set_sub_F10] at hYge
  have hYle : nu (∑ S ∈ LS.Free.powerset, P.C.ec 10 S P.C.N) ≤
      (24 * P.C.nB 10 + 1) * 2 ^ LS.Free.card := by
    calc nu (∑ S ∈ LS.Free.powerset, P.C.ec 10 S P.C.N)
        ≤ ∑ S ∈ LS.Free.powerset, nu (P.C.ec 10 S P.C.N) := nu_sum_le _ _
      _ ≤ ∑ _S ∈ LS.Free.powerset, (24 * P.C.nB 10 + 1) :=
          Finset.sum_le_sum (fun S hS => P.C.nu_ec_le 10 (by norm_num) S
            ((Finset.mem_powerset.mp hS).trans LS.Free_sub_F10))
      _ = (24 * P.C.nB 10 + 1) * 2 ^ LS.Free.card := by
          rw [Finset.sum_const, Finset.card_powerset, smul_eq_mul, mul_comm]
  have hreal : (2 : ℝ) ^ (P.c - 1) ≤ (24 * (P.C.nB 10 : ℝ) + 1) * (2 : ℝ) ^ LS.Free.card := by
    exact_mod_cast le_trans hYge hYle
  have hlog := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) hreal
  rw [Real.logb_mul (by positivity) (by positivity), Real.logb_pow, Real.logb_pow,
    Real.logb_self_eq_one (by norm_num), mul_one, mul_one] at hlog
  have hc1 : 1 ≤ P.c := by have : LS.Gstar < P.c := hc.symm ▸ LS.Gstar_lt_c; omega
  have hcast1 : ((P.c - 1 : ℕ) : ℝ) = (P.c : ℝ) - 1 := by rw [Nat.cast_sub hc1]; norm_num
  have hPle : LS.P_set.card ≤ P.C.nF 10 := Finset.card_le_card LS.P_set_sub_F10
  have hcastF : (LS.Free.card : ℝ) = (P.C.nF 10 : ℝ) - LS.P_set.card := by
    have : LS.Free.card = P.C.nF 10 - LS.P_set.card := by
      unfold Free; rw [Finset.card_sdiff_of_subset LS.P_set_sub_F10]; rfl
    rw [this]; exact Nat.cast_sub hPle
  rw [hcast1, hcastF] at hlog
  have hnF := P.nF_le 10
  have hD0 := P.C.Dsum_nonneg 10
  have hJ := LS.Jsum_10_le hc hK hP22
  have hB := LS.nB_10_le hc hK hP22
  have hq1 : (1 : ℝ) ≤ (Scholz.q : ℝ) ^ 3 := by exact_mod_cast q_pow_bounds.1
  have hlogB : Real.logb 2 (24 * (P.C.nB 10 : ℝ) + 1) ≤ 2 ^ 10 * (Scholz.q : ℝ) ^ 3 := by
    have h1 := logb_one_add_le (24 * (P.C.nB 10 : ℝ)) (by positivity)
    rw [add_comm] at h1
    linarith
  linarith

/-- 在自由门中避开一批互不相交的二元组时，二元组个数 ≤ 2^{15} q^3。 -/
theorem free_pairs_le (Q : List (ℕ × ℕ)) (pat : ℕ × ℕ → Bool × Bool)
    (hnd : (pairElems Q).Nodup) (hsub : ∀ x ∈ pairElems Q, x ∈ LS.Free)
    (hfeas : ∀ S ∈ LS.Free.powerset, P.C.ec 10 S P.C.N ≠ 0 → Avoids Q pat S) :
    (Q.length : ℝ) ≤ 2 ^ 15 * (Scholz.q : ℝ) ^ 3 := by
  classical
  set mQ := Q.length
  have hYge := LS.nu_YnoP_ge hc hK
  rw [LS.W_xP_eq_sum_ec LS.P_set_sub_F10] at hYge
  have hYle : nu (∑ S ∈ LS.Free.powerset, P.C.ec 10 S P.C.N) ≤
      (24 * P.C.nB 10 + 1) * (LS.Free.powerset.filter (fun S => P.C.ec 10 S P.C.N ≠ 0)).card := by
    calc nu (∑ S ∈ LS.Free.powerset, P.C.ec 10 S P.C.N)
        ≤ ∑ S ∈ LS.Free.powerset, nu (P.C.ec 10 S P.C.N) := nu_sum_le _ _
      _ = ∑ S ∈ LS.Free.powerset.filter (fun S => P.C.ec 10 S P.C.N ≠ 0), nu (P.C.ec 10 S P.C.N) := by
          rw [Finset.sum_filter_of_ne]
          intro S _ hS hz0; rw [hz0, nu_zero] at hS; exact hS rfl
      _ ≤ ∑ _S ∈ LS.Free.powerset.filter (fun S => P.C.ec 10 S P.C.N ≠ 0), (24 * P.C.nB 10 + 1) :=
          Finset.sum_le_sum (fun S hS => P.C.nu_ec_le 10 (by norm_num) S
            ((Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1).trans LS.Free_sub_F10))
      _ = _ := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have hsubF : LS.Free.powerset.filter (fun S => P.C.ec 10 S P.C.N ≠ 0) ⊆
      LS.Free.powerset.filter (fun S => Avoids Q pat S) := by
    intro S hS; rw [Finset.mem_filter] at hS ⊢; exact ⟨hS.1, hfeas S hS.1 hS.2⟩
  have hcard := card_avoid Q LS.Free pat hnd hsub
  have h1 : 2 ^ (P.c - 1) * 4 ^ mQ ≤ (24 * P.C.nB 10 + 1) * (3 ^ mQ * 2 ^ LS.Free.card) := by
    calc 2 ^ (P.c - 1) * 4 ^ mQ
        ≤ (24 * P.C.nB 10 + 1) * (LS.Free.powerset.filter (fun S => P.C.ec 10 S P.C.N ≠ 0)).card *
            4 ^ mQ := Nat.mul_le_mul_right _ (le_trans hYge hYle)
      _ ≤ (24 * P.C.nB 10 + 1) * (LS.Free.powerset.filter (fun S => Avoids Q pat S)).card *
            4 ^ mQ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Finset.card_le_card hsubF))
      _ = (24 * P.C.nB 10 + 1) * (3 ^ mQ * 2 ^ LS.Free.card) := by rw [mul_assoc, hcard]
  have h2 : (2 : ℝ) ^ (P.c - 1) * 4 ^ mQ ≤
      (24 * (P.C.nB 10 : ℝ) + 1) * (3 ^ mQ * (2 : ℝ) ^ LS.Free.card) := by exact_mod_cast h1
  have h3 := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) h2
  rw [Real.logb_mul (by positivity) (by positivity), Real.logb_mul (by positivity) (by positivity),
    Real.logb_mul (by positivity) (by positivity), Real.logb_pow, Real.logb_pow, Real.logb_pow,
    Real.logb_pow, Real.logb_self_eq_one (by norm_num)] at h3
  have h4 : Real.logb 2 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.logb_pow, Real.logb_self_eq_one (by norm_num)]; ring
  have h5 : Real.logb 2 3 ≤ 8 / 5 := by
    have : (3 : ℝ) ^ 5 ≤ 2 ^ 8 := by norm_num
    have := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) this
    rw [Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one (by norm_num)] at this
    push_cast at this; linarith
  rw [h4] at h3
  have hc1 : 1 ≤ P.c := by have : LS.Gstar < P.c := hc.symm ▸ LS.Gstar_lt_c; omega
  have hcast1 : ((P.c - 1 : ℕ) : ℝ) = (P.c : ℝ) - 1 := by rw [Nat.cast_sub hc1]; norm_num
  rw [hcast1] at h3
  have hF := LS.card_Free_le hc hK hP22
  have hB := LS.nB_10_le hc hK hP22
  have hq1 : (1 : ℝ) ≤ (Scholz.q : ℝ) ^ 3 := by exact_mod_cast q_pow_bounds.1
  have hlogB : Real.logb 2 (24 * (P.C.nB 10 : ℝ) + 1) ≤ 2 ^ 10 * (Scholz.q : ℝ) ^ 3 := by
    have h1' := logb_one_add_le (24 * (P.C.nB 10 : ℝ)) (by positivity)
    rw [add_comm] at h1'
    linarith
  have hm0 : (0 : ℝ) ≤ mQ := Nat.cast_nonneg _
  nlinarith

/-- 在自由门中凡禁用单门集合 `A ⊆ Free` 必满足 `|A| ≤ 2^{13} q^3`。 -/
theorem free_singletons_le (A : Finset ℕ) (hA : A ⊆ LS.Free)
    (hfeas : ∀ S ∈ LS.Free.powerset, P.C.ec 10 S P.C.N ≠ 0 → Disjoint S A) :
    (A.card : ℝ) ≤ 2 ^ 13 * (Scholz.q : ℝ) ^ 3 := by
  classical
  have hYge := LS.nu_YnoP_ge hc hK
  rw [LS.W_xP_eq_sum_ec LS.P_set_sub_F10] at hYge
  have hsub : LS.Free.powerset.filter (fun S => P.C.ec 10 S P.C.N ≠ 0) ⊆ (LS.Free \ A).powerset := by
    intro S hS
    obtain ⟨hSp, hne⟩ := Finset.mem_filter.mp hS
    rw [Finset.mem_powerset, Finset.subset_sdiff]
    exact ⟨Finset.mem_powerset.mp hSp, hfeas S hSp hne⟩
  have hYle : nu (∑ S ∈ LS.Free.powerset, P.C.ec 10 S P.C.N) ≤
      (24 * P.C.nB 10 + 1) * 2 ^ (LS.Free.card - A.card) := by
    calc nu (∑ S ∈ LS.Free.powerset, P.C.ec 10 S P.C.N)
        ≤ ∑ S ∈ LS.Free.powerset, nu (P.C.ec 10 S P.C.N) := nu_sum_le _ _
      _ = ∑ S ∈ LS.Free.powerset.filter (fun S => P.C.ec 10 S P.C.N ≠ 0), nu (P.C.ec 10 S P.C.N) := by
          rw [Finset.sum_filter_of_ne]
          intro S _ hS hz0; rw [hz0, nu_zero] at hS; exact hS rfl
      _ ≤ ∑ _S ∈ LS.Free.powerset.filter (fun S => P.C.ec 10 S P.C.N ≠ 0), (24 * P.C.nB 10 + 1) :=
          Finset.sum_le_sum (fun S hS => P.C.nu_ec_le 10 (by norm_num) S
            ((Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1).trans LS.Free_sub_F10))
      _ = (24 * P.C.nB 10 + 1) * (LS.Free.powerset.filter (fun S => P.C.ec 10 S P.C.N ≠ 0)).card := by
          rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ (24 * P.C.nB 10 + 1) * (LS.Free \ A).powerset.card :=
          Nat.mul_le_mul_left _ (Finset.card_le_card hsub)
      _ = (24 * P.C.nB 10 + 1) * 2 ^ (LS.Free.card - A.card) := by
          rw [Finset.card_powerset, Finset.card_sdiff_of_subset hA]
  have hreal : (2 : ℝ) ^ (P.c - 1) ≤
      (24 * (P.C.nB 10 : ℝ) + 1) * (2 : ℝ) ^ (LS.Free.card - A.card) := by
    exact_mod_cast le_trans hYge hYle
  have hlog := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) hreal
  rw [Real.logb_mul (by positivity) (by positivity), Real.logb_pow, Real.logb_pow,
    Real.logb_self_eq_one (by norm_num), mul_one, mul_one] at hlog
  have hc1 : 1 ≤ P.c := by have : LS.Gstar < P.c := hc.symm ▸ LS.Gstar_lt_c; omega
  have hcast1 : ((P.c - 1 : ℕ) : ℝ) = (P.c : ℝ) - 1 := by rw [Nat.cast_sub hc1]; norm_num
  have hAle : A.card ≤ LS.Free.card := Finset.card_le_card hA
  have hcast2 : ((LS.Free.card - A.card : ℕ) : ℝ) = (LS.Free.card : ℝ) - A.card := Nat.cast_sub hAle
  rw [hcast1, hcast2] at hlog
  have hF := LS.card_Free_le hc hK hP22
  have hB := LS.nB_10_le hc hK hP22
  have hq1 : (1 : ℝ) ≤ (Scholz.q : ℝ) ^ 3 := by exact_mod_cast q_pow_bounds.1
  have hlogB : Real.logb 2 (24 * (P.C.nB 10 : ℝ) + 1) ≤ 2 ^ 10 * (Scholz.q : ℝ) ^ 3 := by
    have h1' := logb_one_add_le (24 * (P.C.nB 10 : ℝ)) (by positivity)
    rw [add_comm] at h1'
    linarith
  linarith

/-- 6.1 节：短跨度自由门个数 `w < 2^{15} q^3`。 -/
theorem card_Wshort_lt : (LS.Wshort.card : ℝ) < 2 ^ 15 * (Scholz.q : ℝ) ^ 3 := by
  classical
  let W := LS.Wshort
  have hW_sub_Free : W ⊆ LS.Free := Finset.filter_subset _ _
  have hW_sub_F10 : W ⊆ P.C.Fset 10 := hW_sub_Free.trans LS.Free_sub_F10
  have hW_le_N : W.filter (· ≤ P.C.N) = W := by
    ext x; simp only [Finset.mem_filter, and_iff_left_iff_imp]
    intro hx; exact ((P.C.mem_Fset).mp (hW_sub_F10 hx)).1.2
  have hsum_split : ∑ S ∈ LS.Free.powerset, P.C.ec 10 S P.C.N =
      ∑ S₀ ∈ (LS.Free \ W).powerset, ∑ T ∈ W.powerset, P.C.ec 10 (S₀ ∪ T) P.C.N := by
    rw [← Finset.sum_product']
    apply Finset.sum_nbij' (fun S => (S \ W, S ∩ W)) (fun p => p.1 ∪ p.2)
    · intro S hS
      rw [Finset.mem_powerset] at hS
      refine Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr (Finset.sdiff_subset_sdiff hS Subset.rfl),
        Finset.mem_powerset.mpr Finset.inter_subset_right⟩
    · intro p hp
      obtain ⟨h1, h2⟩ := Finset.mem_product.mp hp
      rw [Finset.mem_powerset] at h1 h2 ⊢
      exact Finset.union_subset (h1.trans Finset.sdiff_subset) (h2.trans hW_sub_Free)
    · intro S _
      exact Finset.sdiff_union_inter S W
    · intro p hp
      obtain ⟨h1, h2⟩ := Finset.mem_product.mp hp
      rw [Finset.mem_powerset] at h1 h2
      have hdisj : Disjoint p.1 W := Finset.disjoint_of_subset_left h1 Finset.sdiff_disjoint
      ext x
      · simp only [Finset.mem_sdiff, Finset.mem_union]
        constructor
        · rintro ⟨h | h, hnw⟩
          · exact h
          · exact absurd (h2 h) hnw
        · intro hx; exact ⟨Or.inl hx, Finset.disjoint_left.mp hdisj hx⟩
      · simp only [Finset.mem_inter, Finset.mem_union]
        constructor
        · rintro ⟨h | h, hw⟩
          · exact absurd hw (Finset.disjoint_left.mp hdisj h)
          · exact h
        · intro hx; exact ⟨Or.inr hx, h2 hx⟩
    · intro S _; rw [Finset.sdiff_union_inter]
  have hYge := LS.nu_YnoP_ge hc hK
  rw [LS.W_xP_eq_sum_ec LS.P_set_sub_F10] at hYge
  change 2 ^ (P.c - 1) ≤ nu (∑ S ∈ LS.Free.powerset, P.C.ec 10 S P.C.N) at hYge
  rw [hsum_split] at hYge
  have hYle : nu (∑ S₀ ∈ (LS.Free \ W).powerset, ∑ T ∈ W.powerset, P.C.ec 10 (S₀ ∪ T) P.C.N) ≤
      (24 * P.C.nB 10 + 22 * W.card + 1) * 2 ^ (LS.Free.card - W.card) := by
    calc nu (∑ S₀ ∈ (LS.Free \ W).powerset, ∑ T ∈ W.powerset, P.C.ec 10 (S₀ ∪ T) P.C.N)
        ≤ ∑ S₀ ∈ (LS.Free \ W).powerset, nu (∑ T ∈ W.powerset, P.C.ec 10 (S₀ ∪ T) P.C.N) :=
          nu_sum_le _ _
      _ ≤ ∑ _S₀ ∈ (LS.Free \ W).powerset, (24 * P.C.nB 10 + 22 * W.card + 1) := by
          apply Finset.sum_le_sum; intro S₀ hS₀
          have hS₀' : S₀ ⊆ P.C.Fset 10 \ W :=
            (Finset.mem_powerset.mp hS₀).trans (Finset.sdiff_subset_sdiff LS.Free_sub_F10 Subset.rfl)
          have hsum_eq := P.C.sum_cnt_sdiff hW_sub_F10
            (fun x hx => ((P.C.mem_Fset).mp hx).1.1) hS₀' P.C.N le_rfl
          rw [hW_le_N] at hsum_eq
          rw [show (∑ T ∈ W.powerset, P.C.ec 10 (S₀ ∪ T) P.C.N) =
              P.C.cnt (P.C.Fset 10 \ W) S₀ 0 P.C.N from hsum_eq]
          exact P.C.nu_cnt_sdiff_le W S₀ hW_sub_F10 (fun j hj => (Finset.mem_filter.mp hj).2) hS₀'
      _ = (24 * P.C.nB 10 + 22 * W.card + 1) * 2 ^ (LS.Free.card - W.card) := by
          rw [Finset.sum_const, Finset.card_powerset, Finset.card_sdiff_of_subset hW_sub_Free,
            smul_eq_mul, mul_comm]
  have hreal : (2 : ℝ) ^ (P.c - 1) ≤
      (24 * (P.C.nB 10 : ℝ) + 22 * W.card + 1) * (2 : ℝ) ^ (LS.Free.card - W.card) := by
    exact_mod_cast le_trans hYge hYle
  have hlog := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) hreal
  rw [Real.logb_mul (by positivity) (by positivity), Real.logb_pow, Real.logb_pow,
    Real.logb_self_eq_one (by norm_num), mul_one, mul_one] at hlog
  have hc1 : 1 ≤ P.c := by have : LS.Gstar < P.c := hc.symm ▸ LS.Gstar_lt_c; omega
  have hcast1 : ((P.c - 1 : ℕ) : ℝ) = (P.c : ℝ) - 1 := by rw [Nat.cast_sub hc1]; norm_num
  have hWle : W.card ≤ LS.Free.card := Finset.card_le_card hW_sub_Free
  have hcast2 : ((LS.Free.card - W.card : ℕ) : ℝ) = (LS.Free.card : ℝ) - W.card := Nat.cast_sub hWle
  rw [hcast1, hcast2] at hlog
  have hF := LS.card_Free_le hc hK hP22
  have hB := LS.nB_10_le hc hK hP22
  have hl := logb_le_twenty (24 * (P.C.nB 10 : ℝ) + 22 * W.card + 1) (by positivity)
  have hq1 : (1 : ℝ) ≤ (Scholz.q : ℝ) ^ 3 := by exact_mod_cast q_pow_bounds.1
  linarith

/-- 6.1 节：冲突自由门个数 `< 2^{17} q^3`（镜像 `Sec3b.card_Cf`）。 -/
theorem card_Cf_free_lt : (LS.Cf_free.card : ℝ) < 2 ^ 17 * (Scholz.q : ℝ) ^ 3 := by
  classical
  let rkF : ℕ → ℕ := fun j => (LS.Free.filter (· < j)).card
  let prF : ℕ → ℕ := fun j =>
    if h : (LS.Free.filter (· < j)).Nonempty then (LS.Free.filter (· < j)).max' h else 0
  have prF_spec : ∀ j, (LS.Free.filter (· < j)).Nonempty →
      prF j ∈ LS.Free ∧ prF j < j ∧ ∀ f ∈ LS.Free, f < j → f ≤ prF j := by
    intro j h
    have hm := Finset.max'_mem _ h
    simp only [Finset.mem_filter] at hm
    simp only [prF, dif_pos h]
    exact ⟨hm.1, hm.2, fun f hf hfj => Finset.le_max' _ _ (Finset.mem_filter.mpr ⟨hf, hfj⟩)⟩
  have Cf_spec : ∀ j ∈ LS.Cf_free,
      j ∈ LS.Free ∧ prF j ∈ LS.Free ∧ P.C.sp j < prF j ∧ prF j < j := by
    intro j hj
    obtain ⟨hjF, f, hf, h1, h2⟩ := Finset.mem_filter.mp hj
    have hne : (LS.Free.filter (· < j)).Nonempty := ⟨f, Finset.mem_filter.mpr ⟨hf, h2⟩⟩
    obtain ⟨hp1, hp2, hp3⟩ := prF_spec j hne
    exact ⟨hjF, hp1, lt_of_lt_of_le h1 (hp3 f hf h2), hp2⟩
  have rkF_pr : ∀ j ∈ LS.Cf_free, rkF (prF j) + 1 = rkF j := by
    intro j hj
    obtain ⟨_, hpF, -, hpj⟩ := Cf_spec j hj
    obtain ⟨_, f, hf, -, h2⟩ := Finset.mem_filter.mp hj
    have hmax := (prF_spec j ⟨f, Finset.mem_filter.mpr ⟨hf, h2⟩⟩).2.2
    have e : LS.Free.filter (· < j) = insert (prF j) (LS.Free.filter (· < prF j)) := by
      ext x; simp only [Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro ⟨hx, hxj⟩
        rcases lt_or_eq_of_le (hmax x hx hxj) with h | h
        · exact Or.inr ⟨hx, h⟩
        · exact Or.inl h
      · rintro (rfl | ⟨hx, hxp⟩)
        · exact ⟨hpF, hpj⟩
        · exact ⟨hx, lt_trans hxp hpj⟩
    change (LS.Free.filter (· < prF j)).card + 1 = (LS.Free.filter (· < j)).card
    rw [e, Finset.card_insert_of_notMem (by simp)]
  have prF_inj : ∀ j ∈ LS.Cf_free, ∀ j' ∈ LS.Cf_free, prF j = prF j' → j = j' := by
    intro j hj j' hj' he
    obtain ⟨hjF, -, -, hpj⟩ := Cf_spec j hj
    obtain ⟨hj'F, -, -, hpj'⟩ := Cf_spec j' hj'
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · obtain ⟨_, f, hf, -, h2⟩ := Finset.mem_filter.mp hj'
      have := (prF_spec j' ⟨f, Finset.mem_filter.mpr ⟨hf, h2⟩⟩).2.2 j hjF h; omega
    · obtain ⟨_, f, hf, -, h2⟩ := Finset.mem_filter.mp hj
      have := (prF_spec j ⟨f, Finset.mem_filter.mpr ⟨hf, h2⟩⟩).2.2 j' hj'F h; omega
  have hparity : ∀ e, ((LS.Cf_free.filter (fun j => rkF j % 2 = e)).card : ℝ) ≤
      2 ^ 15 * (Scholz.q : ℝ) ^ 3 := by
    intro e
    set T := LS.Cf_free.filter (fun j => rkF j % 2 = e)
    set Q : List (ℕ × ℕ) := T.toList.map (fun j => (prF j, j)) with hQ
    have hlen : Q.length = T.card := by rw [hQ, List.length_map, Finset.length_toList]
    have hTCf : ∀ j ∈ T.toList, j ∈ LS.Cf_free := fun j hj =>
      (Finset.mem_filter.mp (Finset.mem_toList.mp hj)).1
    have hTpar : ∀ j ∈ T.toList, rkF j % 2 = e := fun j hj =>
      (Finset.mem_filter.mp (Finset.mem_toList.mp hj)).2
    have hpe : pairElems Q = T.toList.flatMap (fun j => [prF j, j]) := by
      unfold pairElems; rw [hQ, List.flatMap_map]
    have hnd : (pairElems Q).Nodup := by
      rw [hpe, List.nodup_flatMap]
      refine ⟨fun j hj => ?_, ?_⟩
      · have := (Cf_spec j (hTCf j hj)).2.2.2
        simp only [List.nodup_cons, List.mem_singleton, List.not_mem_nil, not_false_eq_true,
          List.nodup_nil, and_true]; omega
      · apply List.Pairwise.imp_of_mem _ (Finset.nodup_toList T)
        intro a b ha hb hab
        have ra := rkF_pr a (hTCf a ha)
        have rb := rkF_pr b (hTCf b hb)
        have pa := hTpar a ha
        have pb := hTpar b hb
        show List.Disjoint [prF a, a] [prF b, b]
        rw [List.disjoint_left]
        intro x hx hx'
        simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hx hx'
        rcases hx with rfl | rfl <;> rcases hx' with h | h
        · exact hab (prF_inj a (hTCf a ha) b (hTCf b hb) h)
        · rw [h] at ra; omega
        · rw [← h] at rb; omega
        · exact hab h
    have hsub : ∀ x ∈ pairElems Q, x ∈ LS.Free := by
      intro x hx
      rw [hpe, List.mem_flatMap] at hx
      obtain ⟨j, hj, hx⟩ := hx
      have := Cf_spec j (hTCf j hj)
      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl; exact this.2.1; exact this.1
    have hfeas : ∀ S ∈ LS.Free.powerset, P.C.ec 10 S P.C.N ≠ 0 →
        Avoids Q (fun _ => (true, true)) S := by
      intro S _ hS p hp
      rw [hQ, List.mem_map] at hp
      obtain ⟨j, hj, rfl⟩ := hp
      obtain ⟨hjF, -, hsp, hpj⟩ := Cf_spec j (hTCf j hj)
      intro heq
      simp only [Prod.mk.injEq, decide_eq_true_eq] at heq
      apply hS
      have hjF10 := LS.Free_sub_F10 hjF
      exact P.C.cnt_zero_of_jump hjF10 heq.2 heq.1 hsp hpj P.C.N
        ((P.C.mem_Fset).mp hjF10).1.2 le_rfl
    have hle := LS.free_pairs_le hc hK hP22 Q _ hnd hsub hfeas
    rwa [hlen] at hle
  have h0 := hparity 0
  have h1 := hparity 1
  have hsplit : LS.Cf_free.card ≤
      (LS.Cf_free.filter (fun j => rkF j % 2 = 0)).card +
      (LS.Cf_free.filter (fun j => rkF j % 2 = 1)).card := by
    rw [← Finset.card_union_of_disjoint]
    · apply Finset.card_le_card; intro j hj
      rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
      have := Nat.mod_two_eq_zero_or_one (rkF j); tauto
    · rw [Finset.disjoint_filter]; intro j _ h; omega
  have hcast : (LS.Cf_free.card : ℝ) ≤
      ((LS.Cf_free.filter (fun j => rkF j % 2 = 0)).card : ℝ) +
      ((LS.Cf_free.filter (fun j => rkF j % 2 = 1)).card : ℝ) := by exact_mod_cast hsplit
  have hqpos : (0 : ℝ) < (Scholz.q : ℝ) ^ 3 := by
    have : 0 < Scholz.q := by have := four_le_q; omega
    positivity
  linarith

theorem card_ExcFree_le : (LS.ExcFree.card : ℝ) ≤ 2 ^ 20 * (Scholz.q : ℝ) ^ 3 := by
  classical
  have h1 := LS.card_Wshort_lt hc hK hP22
  have h2 := LS.card_Cf_free_lt hc hK hP22
  have hu : (LS.ExcFree.card : ℝ) ≤ LS.Wshort.card + LS.Cf_free.card := by
    exact_mod_cast Finset.card_union_le LS.Wshort LS.Cf_free
  linarith

open Classical in
/-- 6.2 节坏层中心集合。 -/
private noncomputable def BadPtsSet : Finset ℕ :=
  LS.ExcFree.image (P.C.h 10) ∪
  LS.ExcFree.image (fun j => P.C.h 10 (P.C.sp j)) ∪
  (P.C.Bset 10).image (P.C.h 10) ∪
  (P.C.Bset 10).image (fun j => P.C.h 10 (P.C.bp j)) ∪
  (P.C.Bset 10).image (fun j => P.C.h 10 (P.C.sp j)) ∪
  P.NonBigG.image (P.C.h 10) ∪
  {P.C.H 10}

open Classical in
/-- 6.2 节坏层及其邻层集合。 -/
private noncomputable def MarkedSet : Finset ℕ :=
  (LS.BadPtsSet).biUnion (fun s => {s - 1, s, s + 1})

private lemma card_MarkedSet_lt :
    ((LS.MarkedSet).card : ℝ) < 2 ^ 23 * (Scholz.q : ℝ) ^ 3 := by
  classical
  have hExc := LS.card_ExcFree_le hc hK hP22
  have hB := LS.nB_10_le hc hK hP22
  have hNBG : P.NonBigG.card ≤ P.C.nB 10 := P.card_NonBigG_le
  have hBad : LS.BadPtsSet.card ≤ 2 * LS.ExcFree.card + 4 * P.C.nB 10 + 1 := by
    unfold BadPtsSet
    have c1 := Finset.card_image_le (s := LS.ExcFree) (f := P.C.h 10)
    have c2 := Finset.card_image_le (s := LS.ExcFree) (f := fun j => P.C.h 10 (P.C.sp j))
    have c3 := Finset.card_image_le (s := P.C.Bset 10) (f := P.C.h 10)
    have c4 := Finset.card_image_le (s := P.C.Bset 10) (f := fun j => P.C.h 10 (P.C.bp j))
    have c5 := Finset.card_image_le (s := P.C.Bset 10) (f := fun j => P.C.h 10 (P.C.sp j))
    have c6 := Finset.card_image_le (s := P.NonBigG) (f := P.C.h 10)
    have u1 := Finset.card_union_le
      (LS.ExcFree.image (P.C.h 10) ∪ LS.ExcFree.image (fun j => P.C.h 10 (P.C.sp j)) ∪
        (P.C.Bset 10).image (P.C.h 10) ∪ (P.C.Bset 10).image (fun j => P.C.h 10 (P.C.bp j)) ∪
        (P.C.Bset 10).image (fun j => P.C.h 10 (P.C.sp j)) ∪ P.NonBigG.image (P.C.h 10))
      {P.C.H 10}
    have u2 := Finset.card_union_le
      (LS.ExcFree.image (P.C.h 10) ∪ LS.ExcFree.image (fun j => P.C.h 10 (P.C.sp j)) ∪
        (P.C.Bset 10).image (P.C.h 10) ∪ (P.C.Bset 10).image (fun j => P.C.h 10 (P.C.bp j)) ∪
        (P.C.Bset 10).image (fun j => P.C.h 10 (P.C.sp j))) (P.NonBigG.image (P.C.h 10))
    have u3 := Finset.card_union_le
      (LS.ExcFree.image (P.C.h 10) ∪ LS.ExcFree.image (fun j => P.C.h 10 (P.C.sp j)) ∪
        (P.C.Bset 10).image (P.C.h 10) ∪ (P.C.Bset 10).image (fun j => P.C.h 10 (P.C.bp j)))
      ((P.C.Bset 10).image (fun j => P.C.h 10 (P.C.sp j)))
    have u4 := Finset.card_union_le
      (LS.ExcFree.image (P.C.h 10) ∪ LS.ExcFree.image (fun j => P.C.h 10 (P.C.sp j)) ∪
        (P.C.Bset 10).image (P.C.h 10))
      ((P.C.Bset 10).image (fun j => P.C.h 10 (P.C.bp j)))
    have u5 := Finset.card_union_le
      (LS.ExcFree.image (P.C.h 10) ∪ LS.ExcFree.image (fun j => P.C.h 10 (P.C.sp j)))
      ((P.C.Bset 10).image (P.C.h 10))
    have u6 := Finset.card_union_le
      (LS.ExcFree.image (P.C.h 10)) (LS.ExcFree.image (fun j => P.C.h 10 (P.C.sp j)))
    have hs1 : ({P.C.H 10} : Finset ℕ).card = 1 := Finset.card_singleton _
    have hBcard : (P.C.Bset 10).card = P.C.nB 10 := rfl
    omega
  have hM3 : LS.MarkedSet.card ≤ 3 * LS.BadPtsSet.card := by
    unfold MarkedSet
    calc (LS.BadPtsSet.biUnion (fun s => {s - 1, s, s + 1})).card
        ≤ ∑ s ∈ LS.BadPtsSet, ({s - 1, s, s + 1} : Finset ℕ).card := Finset.card_biUnion_le
      _ ≤ ∑ _s ∈ LS.BadPtsSet, 3 := Finset.sum_le_sum (fun s _ => Finset.card_le_three)
      _ = 3 * LS.BadPtsSet.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have hM_real : (LS.MarkedSet.card : ℝ) ≤ 3 * (2 * LS.ExcFree.card + 4 * P.C.nB 10 + 1) := by
    have : LS.MarkedSet.card ≤ 3 * (2 * LS.ExcFree.card + 4 * P.C.nB 10 + 1) := by omega
    exact_mod_cast this
  have hq1 : (1 : ℝ) ≤ (Scholz.q : ℝ) ^ 3 := by exact_mod_cast q_pow_bounds.1
  linarith

private lemma clean_nonOnL_key (k₀ : ℕ) {u : ℕ}
    (huNO : u ∈ LS.NonOnLFree k₀) (hnotM : P.C.h 10 u ∉ LS.MarkedSet)
    {S : Finset ℕ} (hSp : S ∈ LS.Free.powerset) (huS : u ∈ S)
    (hnoW : ∀ w ∈ LS.FreeRem, P.C.h 10 (P.C.sp w) = P.C.h 10 u → w ∉ S) :
    P.C.ec 10 S P.C.N = 0 := by
  classical
  obtain ⟨huFR, huNotL⟩ := Finset.mem_filter.mp huNO
  have huF := LS.Free_sub_F10 (LS.FreeRem_sub_Free huFR)
  have hS_sub : S ⊆ LS.Free := Finset.mem_powerset.mp hSp
  set s := P.C.h 10 u
  have hnot_mem_Bad : ∀ b ∈ LS.BadPtsSet, ¬ (s + 1 = b ∨ s = b ∨ b = s + 1) := by
    intro b hb hrel
    apply hnotM
    unfold MarkedSet
    rw [Finset.mem_biUnion]
    refine ⟨b, hb, ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  have hs_lt_H : s < P.C.H 10 := by
    have hle := P.C.h_mono 10 ((P.C.mem_Fset).mp huF).1.2
    have hne : s ≠ P.C.H 10 := fun h =>
      hnot_mem_Bad (P.C.H 10) (by unfold BadPtsSet; exact Finset.mem_union_right _ (Finset.mem_singleton_self _))
        (Or.inr (Or.inl h))
    change s ≤ P.C.H 10 at hle
    omega
  obtain ⟨gN, hgNG, hgNh⟩ := P.exists_G_of_layer (s := s + 1) (by omega) (by omega)
  have hgN_OnL : P.OnLFull k₀ gN := by
    apply P.mem_BigWalk_OnLFull
    by_contra hnb
    have hmem : gN ∈ P.NonBigG := Finset.mem_sdiff.mpr ⟨hgNG, hnb⟩
    have hb : s + 1 ∈ LS.BadPtsSet := by
      unfold BadPtsSet
      apply Finset.mem_union_left; apply Finset.mem_union_right
      exact Finset.mem_image.mpr ⟨gN, hmem, hgNh⟩
    exact hnot_mem_Bad (s + 1) hb (Or.inl rfl)
  let A : ℕ → Prop := fun x => P.C.h 10 x = s ∧ ¬ P.OnLFull k₀ x
  have huA : A u := ⟨rfl, huNotL⟩
  have hNA : ¬ A P.C.N := fun h => by have := h.1; change P.C.H 10 = s at this; omega
  have hu_lt_N : u < P.C.N := by
    have hle := ((P.C.mem_Fset).mp huF).1.2
    by_contra hge
    have heq : u = P.C.N := by omega
    rw [heq] at huNotL; exact huNotL OnLFull.top
  apply P.cnt_zero_of_blocked huS A huA _ P.C.N hu_lt_N le_rfl hNA
  intro x hux hxN hxA
  have hx0 : 0 < x := by omega
  constructor
  · rintro ⟨hbph, hbpNotL⟩
    exfalso
    have hbp_le := P.C.bp_layer_le 10 hx0 hxN
    have hxm := P.C.h_mono 10 (P.C.bp_lt x hx0 hxN).le
    rcases eq_or_lt_of_le (show s ≤ P.C.h 10 x by omega) with hxs | hxs
    · have hxL : P.OnLFull k₀ x := by
        by_contra h; exact hxA ⟨hxs.symm, h⟩
      exact hbpNotL (OnLFull.bp hx0 hxN hxL)
    · have hx_eq : P.C.h 10 x = s + 1 := by omega
      rcases P.C.trichotomy 10 hx0 hxN with hxF | hxB | hxG
      · have := P.C.F_bp_layer (by norm_num) hxF; omega
      · have hb : s ∈ LS.BadPtsSet := by
          unfold BadPtsSet
          apply Finset.mem_union_left; apply Finset.mem_union_left
          apply Finset.mem_union_left; apply Finset.mem_union_right
          exact Finset.mem_image.mpr ⟨x, hxB, hbph⟩
        exact hnot_mem_Bad s hb (Or.inr (Or.inl rfl))
      · have heq : x = gN := P.C.G_unique 10 hxG hgNG (by omega)
        subst heq
        exact hbpNotL (OnLFull.bp hx0 hxN hgN_OnL)
  · rintro ⟨hsph, hspNotL⟩
    rcases P.C.trichotomy 10 hx0 hxN with hxF | hxB | hxG
    · refine ⟨hxF, ?_⟩
      intro hxS
      have hxFree : x ∈ LS.Free := hS_sub hxS
      have hxNotExc : x ∉ LS.ExcFree := by
        intro hxE
        have hb : s ∈ LS.BadPtsSet := by
          unfold BadPtsSet
          apply Finset.mem_union_left; apply Finset.mem_union_left
          apply Finset.mem_union_left; apply Finset.mem_union_left
          apply Finset.mem_union_left; apply Finset.mem_union_right
          exact Finset.mem_image.mpr ⟨x, hxE, hsph⟩
        exact hnot_mem_Bad s hb (Or.inr (Or.inl rfl))
      have hxFR : x ∈ LS.FreeRem := Finset.mem_sdiff.mpr ⟨hxFree, hxNotExc⟩
      exact hnoW x hxFR hsph hxS
    · exfalso
      have hb : s ∈ LS.BadPtsSet := by
        unfold BadPtsSet
        apply Finset.mem_union_left; apply Finset.mem_union_left
        apply Finset.mem_union_right
        exact Finset.mem_image.mpr ⟨x, hxB, hsph⟩
      exact hnot_mem_Bad s hb (Or.inr (Or.inl rfl))
    · exfalso
      have hx_eq : P.C.h 10 x = s + 1 := by have := P.C.G_sp_layer hxG; omega
      have heq : x = gN := P.C.G_unique 10 hxG hgNG (by omega)
      have hx_not_NO : x ∉ P.NonOrdF \ P.Iset k₀ := fun h =>
        P.C.F_not_G ((P.mem_NonOrdF).mp (Finset.mem_sdiff.mp h).1).1 hxG
      have hx_OnL : P.OnLFull k₀ x := heq ▸ hgN_OnL
      exact hspNotL (OnLFull.sp hx0 hxN hx_OnL hx_not_NO)

/-- 6.2 节：头不在 `OnLFull k₀` 上的剩余自由门少于 `2^{28} q^3` 个。 -/
theorem card_NonOnLFree_lt (k₀ : ℕ) :
    ((LS.NonOnLFree k₀).card : ℝ) < 2 ^ 28 * (Scholz.q : ℝ) ^ 3 := by
  classical
  have hMarked_card : ((LS.MarkedSet).card : ℝ) < 2 ^ 23 * (Scholz.q : ℝ) ^ 3 :=
    LS.card_MarkedSet_lt hc hK hP22
  have hclean_M : ∀ {u : ℕ}, u ∈ LS.NonOnLFree k₀ → P.C.h 10 u ∉ LS.MarkedSet →
      ∀ {S : Finset ℕ}, S ∈ LS.Free.powerset → u ∈ S →
      (∀ w ∈ LS.FreeRem, P.C.h 10 (P.C.sp w) = P.C.h 10 u → w ∉ S) →
      P.C.ec 10 S P.C.N = 0 :=
    fun {_} hu hnotM {_} hSp huS hnoW => LS.clean_nonOnL_key hc hK hP22 k₀ hu hnotM hSp huS hnoW
  generalize LS.MarkedSet = M at hMarked_card hclean_M
  let S_mark := (LS.NonOnLFree k₀).filter (fun u => P.C.h 10 u ∈ M)
  let S_clean := (LS.NonOnLFree k₀).filter (fun u => P.C.h 10 u ∉ M)
  let HasSucc : ℕ → Prop := fun u => ∃ w ∈ LS.FreeRem, P.C.h 10 (P.C.sp w) = P.C.h 10 u
  let S_sing := S_clean.filter (fun u => ¬ HasSucc u)
  let S_pair := S_clean.filter (fun u => HasSucc u)
  have hcard_mark : S_mark.card ≤ M.card := by
    apply Finset.card_le_card_of_injOn (P.C.h 10)
    · intro u hu; exact Finset.mem_coe.mpr (Finset.mem_filter.mp (Finset.mem_coe.mp hu)).2
    · exact LS.FreeRem_h_inj.mono (by
        intro u hu
        exact Finset.mem_coe.mpr (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hu)).1).1)
  have hcard_sing : (S_sing.card : ℝ) ≤ 2 ^ 13 * (Scholz.q : ℝ) ^ 3 := by
    apply LS.free_singletons_le hc hK hP22 S_sing
    · intro u hu
      exact LS.FreeRem_sub_Free (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hu).1).1).1
    · intro S hSp hne
      rw [Finset.disjoint_right]
      intro u huS_sing huS
      obtain ⟨huC, hno⟩ := Finset.mem_filter.mp huS_sing
      obtain ⟨huNO, hnotM⟩ := Finset.mem_filter.mp huC
      exact hne (hclean_M huNO hnotM hSp huS (fun w hw hwsp _ => hno ⟨w, hw, hwsp⟩))
  have hcard_pair : (S_pair.card : ℝ) ≤ 2 ^ 16 * (Scholz.q : ℝ) ^ 3 := by
    let wOf : ℕ → ℕ := fun u =>
      if h : HasSucc u then h.choose else 0
    have hwOf_spec : ∀ u ∈ S_pair, wOf u ∈ LS.FreeRem ∧ P.C.h 10 (P.C.sp (wOf u)) = P.C.h 10 u := by
      intro u hu
      have h : HasSucc u := (Finset.mem_filter.mp hu).2
      simp only [wOf, dif_pos h]
      exact h.choose_spec
    have hwOf_gt : ∀ u ∈ S_pair, u < wOf u := by
      intro u hu
      obtain ⟨hwFR, hwsp⟩ := hwOf_spec u hu
      have huFR : u ∈ LS.FreeRem :=
        (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hu).1).1).1
      have hlw : 20 < P.C.l 10 (wOf u) := ((LS.mem_FreeRem).mp hwFR).2.2
      unfold Chain.l at hlw
      by_contra hle; push Not at hle
      have := P.C.h_mono 10 hle
      omega
    have hwOf_inj : Set.InjOn wOf (S_pair : Set ℕ) := by
      intro u hu v hv heq
      have hu' := Finset.mem_coe.mp hu
      have hv' := Finset.mem_coe.mp hv
      have huFR : u ∈ LS.FreeRem :=
        (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hu').1).1).1
      have hvFR : v ∈ LS.FreeRem :=
        (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hv').1).1).1
      have h1 := (hwOf_spec u hu').2
      have h2 := (hwOf_spec v hv').2
      rw [heq] at h1
      exact LS.FreeRem_h_inj (Finset.mem_coe.mpr huFR) (Finset.mem_coe.mpr hvFR) (h1.symm.trans h2)
    obtain ⟨Q, hnd, hmemQ, hcardQ⟩ := extract_disj_pairs S_pair wOf hwOf_gt hwOf_inj
    have hsubQ : ∀ x ∈ pairElems Q, x ∈ LS.Free := by
      intro x hx
      rw [pairElems, List.mem_flatMap] at hx
      obtain ⟨p, hpQ, hxp⟩ := hx
      obtain ⟨hp1, hp2⟩ := hmemQ p hpQ
      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hxp
      rcases hxp with rfl | rfl
      · exact LS.FreeRem_sub_Free (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp1).1).1).1
      · rw [hp2]; exact LS.FreeRem_sub_Free (hwOf_spec p.1 hp1).1
    have hfeasQ : ∀ S ∈ LS.Free.powerset, P.C.ec 10 S P.C.N ≠ 0 →
        Avoids Q (fun _ => (true, false)) S := by
      intro S hSp hne p hpQ heq
      obtain ⟨hp1, hp2⟩ := hmemQ p hpQ
      simp only [Prod.mk.injEq, decide_eq_true_eq, decide_eq_false_iff_not] at heq
      have hpC : p.1 ∈ S_clean := (Finset.mem_filter.mp hp1).1
      obtain ⟨hpNO, hnotM⟩ := Finset.mem_filter.mp hpC
      obtain ⟨hwFR, hwsp⟩ := hwOf_spec p.1 hp1
      apply hne
      apply hclean_M hpNO hnotM hSp heq.1
      intro w hwFR' hwsp'
      have hweq : w = wOf p.1 := LS.FreeRem_hsp_inj (Finset.mem_coe.mpr hwFR')
        (Finset.mem_coe.mpr hwFR) (hwsp'.trans hwsp.symm)
      rw [hweq, ← hp2]
      exact heq.2
    have hQle := LS.free_pairs_le hc hK hP22 Q _ hnd hsubQ hfeasQ
    have hcast : (S_pair.card : ℝ) ≤ 2 * (Q.length : ℝ) := by exact_mod_cast hcardQ
    linarith
  -- 合并三类
  have hcover : LS.NonOnLFree k₀ ⊆ S_mark ∪ S_sing ∪ S_pair := by
    intro u hu
    by_cases hm : P.C.h 10 u ∈ M
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hu, hm⟩))
    · have hc' : u ∈ S_clean := Finset.mem_filter.mpr ⟨hu, hm⟩
      by_cases hs : HasSucc u
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hc', hs⟩)
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hc', hs⟩))
  have htot : (LS.NonOnLFree k₀).card ≤ S_mark.card + S_sing.card + S_pair.card := by
    calc (LS.NonOnLFree k₀).card
        ≤ (S_mark ∪ S_sing ∪ S_pair).card := Finset.card_le_card hcover
      _ ≤ (S_mark ∪ S_sing).card + S_pair.card := Finset.card_union_le _ _
      _ ≤ S_mark.card + S_sing.card + S_pair.card := by
          have := Finset.card_union_le S_mark S_sing; omega
  have htotR : ((LS.NonOnLFree k₀).card : ℝ) ≤ S_mark.card + S_sing.card + S_pair.card := by
    exact_mod_cast htot
  have hmarkR : (S_mark.card : ℝ) ≤ M.card := by exact_mod_cast hcard_mark
  linarith

/-- (24)：`|𝒟| ≤ 2m + 2^{30} q^3`。 -/
theorem card_D_set_le (k₀ : ℕ) :
    ((LS.D_set k₀).card : ℝ) ≤ 2 * Scholz.m + 2 ^ 30 * (Scholz.q : ℝ) ^ 3 := by
  classical
  have hP := LS.card_P_set_le hc hK hP22
  have hE := LS.card_ExcFree_le hc hK hP22
  have hN := LS.card_NonOnLFree_lt hc hK hP22 k₀
  have hKe : (P.K : ℝ) ≤ 2 * Scholz.m + (Scholz.q : ℝ) ^ 3 := by
    have hnat : P.K ≤ 2 * Scholz.m + Scholz.q ^ 3 := by
      have h1 : Scholz.K = 2 * Scholz.m + Scholz.v * (Scholz.q - 1) := K_eq
      have hq3 : 1 ≤ Scholz.q ^ 3 := q_pow_bounds.1
      have h2 : Scholz.v * (Scholz.q - 1) = Scholz.q ^ 3 - 1 := by
        unfold Scholz.v
        have hq1 : 1 ≤ Scholz.q := four_le_q.trans' (by norm_num)
        zify [hq1, hq3]
        ring
      omega
    exact_mod_cast hnat
  have hu : ((LS.D_set k₀).card : ℝ) ≤ LS.P_set.card + LS.ExcFree.card + (LS.NonOnLFree k₀).card := by
    have h1 : (LS.D_set k₀).card ≤ LS.P_set.card + LS.ExcFree.card + (LS.NonOnLFree k₀).card := by
      unfold D_set
      calc (LS.P_set ∪ LS.ExcFree ∪ LS.NonOnLFree k₀).card
          ≤ (LS.P_set ∪ LS.ExcFree).card + (LS.NonOnLFree k₀).card := Finset.card_union_le _ _
        _ ≤ LS.P_set.card + LS.ExcFree.card + (LS.NonOnLFree k₀).card := by
            have := Finset.card_union_le LS.P_set LS.ExcFree; omega
    exact_mod_cast h1
  linarith

/-- 10.2 节例外头界：`|Xh| ≤ 2^{29} q^3`。 -/
theorem card_Xh_set_le (k₀ : ℕ) :
    ((LS.Xh_set k₀).card : ℝ) ≤ 2 ^ 29 * (Scholz.q : ℝ) ^ 3 := by
  classical
  have hE := LS.card_ExcFree_le hc hK hP22
  have hN := LS.card_NonOnLFree_lt hc hK hP22 k₀
  have hB := LS.nB_10_le hc hK hP22
  have hNBG : (P.NonBigG.card : ℝ) ≤ P.C.nB 10 := by exact_mod_cast P.card_NonBigG_le
  have hu : ((LS.Xh_set k₀).card : ℝ) ≤
      LS.ExcFree.card + (LS.NonOnLFree k₀).card + P.C.nB 10 + P.NonBigG.card := by
    have h1 : (LS.Xh_set k₀).card ≤
        LS.ExcFree.card + (LS.NonOnLFree k₀).card + P.C.nB 10 + P.NonBigG.card := by
      unfold Xh_set
      have u1 := Finset.card_union_le (LS.ExcFree ∪ LS.NonOnLFree k₀ ∪ P.C.Bset 10) P.NonBigG
      have u2 := Finset.card_union_le (LS.ExcFree ∪ LS.NonOnLFree k₀) (P.C.Bset 10)
      have u3 := Finset.card_union_le LS.ExcFree (LS.NonOnLFree k₀)
      have hBcard : (P.C.Bset 10).card = P.C.nB 10 := rfl
      omega
    exact_mod_cast h1
  linarith

end UnderEq22

end LongStr

end Setting

end Scholz
