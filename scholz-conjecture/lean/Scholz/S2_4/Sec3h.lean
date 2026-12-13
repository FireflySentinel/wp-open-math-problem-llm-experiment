module

public import Scholz.S2_4.Sec3g

@[expose] public section

/-!
# 3.1 节（五）：ε = 0 的干净门

干净门 g 的顶点 T = g + 1 两个父槽都不读 g（ε = 0）时：
* 若没有余下门以 g 为小父，则 g 的小槽永不可用（死槽）；
* 否则恰有一个这样的门 u，取 g 的小槽就必须取 u 的小槽（强制对）。
可行取法都避开死槽，故死槽个数 ≤ 2^{17} K；强制对按秩的奇偶配成互不相交的对，个数 ≤ 2^{18} K。
-/

namespace Scholz.Setting

open Finset Chain

variable (P : Setting)

/-- 可行取法都避开集合 Dd ⊆ F 时，|Dd| ≤ 2^{17} K。 -/
theorem singles_le (Dd : Finset ℕ) (hD : Dd ⊆ P.C.Fset 10)
    (hfeas : ∀ S ∈ (P.C.Fset 10).powerset, P.C.ec 10 S P.C.N ≠ 0 → Disjoint S Dd) :
    ((Dd.card : ℕ) : ℝ) ≤ 2 ^ 17 * P.K := by
  classical
  set d := Dd.card
  have hw := P.C.weight_le 10 (by norm_num)
  rw [P.nu_Y] at hw
  have hsub : (P.C.Fset 10).powerset.filter (fun S => P.C.ec 10 S P.C.N ≠ 0) ⊆
      (P.C.Fset 10 \ Dd).powerset := by
    intro S hS
    rw [Finset.mem_filter, Finset.mem_powerset] at hS
    rw [Finset.mem_powerset]
    intro x hx
    rw [Finset.mem_sdiff]
    exact ⟨hS.1 hx, fun hxD => Finset.disjoint_left.mp (hfeas S (Finset.mem_powerset.mpr hS.1) hS.2) hx hxD⟩
  have hc := Finset.card_le_card hsub
  rw [Finset.card_powerset, Finset.card_sdiff_of_subset hD] at hc
  have h1 : P.n * 2 ^ d ≤ ((2 * 10 + 4) * P.C.nB 10 + 1) * 2 ^ P.C.nF 10 := by
    have hdle : d ≤ P.C.nF 10 := Finset.card_le_card hD
    calc P.n * 2 ^ d ≤ ((2 * 10 + 4) * P.C.nB 10 + 1) *
          ((P.C.Fset 10).powerset.filter (fun S => P.C.ec 10 S P.C.N ≠ 0)).card * 2 ^ d :=
          Nat.mul_le_mul_right _ hw
      _ ≤ ((2 * 10 + 4) * P.C.nB 10 + 1) * 2 ^ (P.C.nF 10 - d) * 2 ^ d := by
          apply Nat.mul_le_mul_right; apply Nat.mul_le_mul_left; exact hc
      _ = ((2 * 10 + 4) * P.C.nB 10 + 1) * 2 ^ P.C.nF 10 := by
          rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hdle]
  have hn := P.hn
  have h2 : (2 : ℝ) ^ P.c * 2 ^ d < ((24 : ℝ) * P.C.nB 10 + 1) * 2 ^ P.C.nF 10 := by
    have : ((2 ^ P.c * 2 ^ d : ℕ) : ℝ) < (((2 * 10 + 4) * P.C.nB 10 + 1) * 2 ^ P.C.nF 10 : ℕ) := by
      exact_mod_cast lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hn (by positivity)) h1
    push_cast at this; linarith
  have h3 := Real.logb_lt_logb (b := 2) (by norm_num) (by positivity) h2
  rw [Real.logb_mul (by positivity) (by positivity), Real.logb_mul (by positivity) (by positivity),
    Real.logb_pow, Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one (by norm_num)] at h3
  have hB := P.nB_le' 10 le_rfl
  have hK := P.K_ge
  have hbc := P.b_le_c
  have hl := logb_le_twenty ((24 : ℝ) * P.C.nB 10 + 1) (by positivity)
  have hBK : ((24 : ℝ) * P.C.nB 10 + 1) / 2 ^ 19 ≤ P.K := by
    rw [div_le_iff₀ (by norm_num)]; push_cast at hB; nlinarith
  push_cast at h3
  nlinarith

/-- 一般的配对计数：Q 中每个 g 配一个链序紧接其后的 F 门 nx g，可行取法都避开 (g, nx g) 的同一种取法，
则 |Q| ≤ 2^{18} K。 -/
theorem card_pairs_le (Q : Finset ℕ) (nx : ℕ → ℕ) (pat : Bool × Bool)
    (hQF : ∀ g ∈ Q, g ∈ P.C.Fset 10 ∧ nx g ∈ P.C.Fset 10)
    (hrk : ∀ g ∈ Q, P.rk (nx g) = P.rk g + 1)
    (hinj : ∀ g ∈ Q, ∀ g' ∈ Q, nx g = nx g' → g = g')
    (hfeas : ∀ S ∈ (P.C.Fset 10).powerset, P.C.ec 10 S P.C.N ≠ 0 →
      ∀ g ∈ Q, (decide (g ∈ S), decide (nx g ∈ S)) ≠ pat) :
    ((Q.card : ℕ) : ℝ) ≤ 2 ^ 18 * P.K := by
  classical
  have part : ∀ e, (((Q.filter (fun g => P.rk g % 2 = e)).card : ℕ) : ℝ) ≤ 2 ^ 17 * P.K := by
    intro e
    set T := Q.filter (fun g => P.rk g % 2 = e)
    set L : List (ℕ × ℕ) := T.toList.map (fun g => (g, nx g)) with hL
    have hlen : L.length = T.card := by rw [hL, List.length_map, Finset.length_toList]
    have hTQ : ∀ g ∈ T.toList, g ∈ Q := by
      intro g hg; rw [Finset.mem_toList] at hg; exact (Finset.mem_filter.mp hg).1
    have hTpar : ∀ g ∈ T.toList, P.rk g % 2 = e := by
      intro g hg; rw [Finset.mem_toList] at hg; exact (Finset.mem_filter.mp hg).2
    have hpe : pairElems L = T.toList.flatMap (fun g => [g, nx g]) := by
      unfold pairElems; rw [hL, List.flatMap_map]
    have hnd : (pairElems L).Nodup := by
      rw [hpe, List.nodup_flatMap]
      refine ⟨fun g hg => ?_, ?_⟩
      · have := hrk g (hTQ g hg)
        simp only [List.nodup_cons, List.mem_singleton, List.not_mem_nil, not_false_eq_true,
          List.nodup_nil, and_true]
        intro h; rw [← h] at this; omega
      · apply List.Pairwise.imp_of_mem _ (Finset.nodup_toList T)
        intro a b ha hb hab
        have ra := hrk a (hTQ a ha)
        have rb := hrk b (hTQ b hb)
        have pa := hTpar a ha
        have pb := hTpar b hb
        show List.Disjoint [a, nx a] [b, nx b]
        rw [List.disjoint_left]
        intro x hx hx'
        simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hx hx'
        rcases hx with rfl | rfl <;> rcases hx' with h | h
        · exact hab h
        · rw [← h] at rb; omega
        · rw [h] at ra; omega
        · exact hab (hinj a (hTQ a ha) b (hTQ b hb) h)
    have hsub : ∀ y ∈ pairElems L, y ∈ P.C.Fset 10 := by
      intro y hy
      rw [hpe, List.mem_flatMap] at hy
      obtain ⟨g, hg, hy⟩ := hy
      have := hQF g (hTQ g hg)
      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl
      · exact this.1
      · exact this.2
    have hf : ∀ S ∈ (P.C.Fset 10).powerset, P.C.ec 10 S P.C.N ≠ 0 →
        Avoids L (fun _ => pat) S := by
      intro S hS hne p hp
      rw [hL, List.mem_map] at hp
      obtain ⟨g, hg, rfl⟩ := hp
      exact hfeas S hS hne g (hTQ g hg)
    have := P.pairs_le L _ hnd hsub hf
    rw [hlen] at this; exact this
  have h0 := part 0
  have h1 := part 1
  have hsplit : Q.card ≤ (Q.filter (fun g => P.rk g % 2 = 0)).card +
      (Q.filter (fun g => P.rk g % 2 = 1)).card := by
    rw [← Finset.card_union_of_disjoint]
    · apply Finset.card_le_card
      intro g hg
      rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
      have := Nat.mod_two_eq_zero_or_one (P.rk g)
      tauto
    · rw [Finset.disjoint_filter]; intro g _ h; omega
  have : ((Q.card : ℕ) : ℝ) ≤ (((Q.filter (fun g => P.rk g % 2 = 0)).card : ℕ) : ℝ) +
      (((Q.filter (fun g => P.rk g % 2 = 1)).card : ℕ) : ℝ) := by exact_mod_cast hsplit
  linarith

/-- 若 g < u 都是 F 门且 (g, u) 内没有 F 门，则 rk u = rk g + 1。 -/
lemma rk_succ_of_next {g u : ℕ} (hg : g ∈ P.C.Fset 10) (hgu : g < u)
    (hnone : ∀ f ∈ P.C.Fset 10, ¬ (g < f ∧ f < u)) : P.rk u = P.rk g + 1 := by
  classical
  unfold rk
  have e : (P.C.Fset 10).filter (· < u) = insert g ((P.C.Fset 10).filter (· < g)) := by
    ext f
    simp only [Finset.mem_filter, Finset.mem_insert]
    constructor
    · rintro ⟨hf, hfu⟩
      rcases lt_trichotomy f g with h | h | h
      · exact Or.inr ⟨hf, h⟩
      · exact Or.inl h
      · exact absurd ⟨h, hfu⟩ (hnone f hf)
    · rintro (rfl | ⟨hf, hfg⟩)
      · exact ⟨hg, hgu⟩
      · exact ⟨hf, lt_trans hfg hgu⟩
  rw [e, Finset.card_insert_of_notMem (by simp)]

end Scholz.Setting
