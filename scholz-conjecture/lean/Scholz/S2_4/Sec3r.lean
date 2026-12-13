module

public import Mathlib

@[expose] public section

/-!
# 3.2 节的代数部分（与链无关）

* 系数分离：X ≥ 2，X²A − XB + C = 0，|A|,|B|,|C| < X/2 ⇒ A = B = C = 0；
* 由 (Xβ_a − β_{a+1})(Xβ_d − β_{d+1}) = (Xβ_b − β_{b+1})(Xβ_c − β_{c+1}) 与 |β| ≤ Bm、8Bm² < X 得
  三条系数等式；β 为正时比值 ρ_s = β_{s+1}/β_s 满足 {ρ_a, ρ_d} = {ρ_b, ρ_c}；
* 依赖位：f 定义在 range d 的子集上，π 是 range d 上的单射；若对 |π p − π q| ≥ 2 的 p、q 与不含它们的 T，
  {f T, f(T∪{p,q})} = {f(T∪{p}), f(T∪{q})}，则使 f 依赖的位至多 3 个。
-/

namespace Scholz

open Finset

/-- 系数分离。 -/
lemma coeff_zero {X A B C : ℤ} (hX : 2 ≤ X) (h : X ^ 2 * A - X * B + C = 0)
    (hA : 2 * |A| < X) (hB : 2 * |B| < X) (hC : 2 * |C| < X) : A = 0 ∧ B = 0 ∧ C = 0 := by
  have hC0 : C = 0 := by
    have hdvd : X ∣ C := ⟨B - X * A, by linarith⟩
    obtain ⟨k, hk⟩ := hdvd
    rw [hk] at hC
    rw [abs_mul, abs_of_pos (by omega : (0 : ℤ) < X)] at hC
    have : |k| < 1 := by
      by_contra hc; push_neg at hc; nlinarith
    have : k = 0 := by rw [abs_lt] at this; omega
    rw [hk, this, mul_zero]
  rw [hC0, add_zero] at h
  have hB' : B = X * A := by
    have : X * (X * A - B) = 0 := by linarith
    rcases mul_eq_zero.mp this with h1 | h1
    · omega
    · linarith
  have hA0 : A = 0 := by
    rw [hB', abs_mul, abs_of_pos (by omega : (0 : ℤ) < X)] at hB
    have : |A| < 1 := by by_contra hc; push_neg at hc; nlinarith
    rw [abs_lt] at this; omega
  exact ⟨hA0, by rw [hB', hA0, mul_zero], hC0⟩

/-- 三条系数等式。 -/
lemma three_eqs {X ba ba1 bb bb1 bc bc1 bd bd1 Bm : ℤ} (hX : 2 ≤ X) (hBm : 8 * Bm ^ 2 < X)
    (h : (X * ba - ba1) * (X * bd - bd1) = (X * bb - bb1) * (X * bc - bc1))
    (h1 : |ba| ≤ Bm) (h2 : |ba1| ≤ Bm) (h3 : |bb| ≤ Bm) (h4 : |bb1| ≤ Bm)
    (h5 : |bc| ≤ Bm) (h6 : |bc1| ≤ Bm) (h7 : |bd| ≤ Bm) (h8 : |bd1| ≤ Bm) :
    ba * bd = bb * bc ∧ ba1 * bd1 = bb1 * bc1 ∧ ba * bd1 + ba1 * bd = bb * bc1 + bb1 * bc := by
  have hBm0 : 0 ≤ Bm := le_trans (abs_nonneg _) h1
  have key : X ^ 2 * (ba * bd - bb * bc) - X * (ba * bd1 + ba1 * bd - bb * bc1 - bb1 * bc) +
      (ba1 * bd1 - bb1 * bc1) = 0 := by linear_combination h
  have pm : ∀ u v : ℤ, |u| ≤ Bm → |v| ≤ Bm → |u * v| ≤ Bm ^ 2 := by
    intro u v hu hv; rw [abs_mul, sq]; exact mul_le_mul hu hv (abs_nonneg _) hBm0
  have hA : 2 * |ba * bd - bb * bc| < X := by
    have := abs_sub (ba * bd) (bb * bc)
    have := pm _ _ h1 h7; have := pm _ _ h3 h5; linarith
  have hB : 2 * |ba * bd1 + ba1 * bd - bb * bc1 - bb1 * bc| < X := by
    have e1 := abs_add_le (ba * bd1 + ba1 * bd - bb * bc1) (-(bb1 * bc))
    have e2 := abs_add_le (ba * bd1 + ba1 * bd) (-(bb * bc1))
    have e3 := abs_add_le (ba * bd1) (ba1 * bd)
    rw [abs_neg] at e1 e2
    have := pm _ _ h1 h8; have := pm _ _ h2 h7; have := pm _ _ h3 h6; have := pm _ _ h4 h5
    have : |ba * bd1 + ba1 * bd - bb * bc1 - bb1 * bc| =
        |ba * bd1 + ba1 * bd - bb * bc1 + -(bb1 * bc)| := by ring_nf
    have : |ba * bd1 + ba1 * bd - bb * bc1| = |ba * bd1 + ba1 * bd + -(bb * bc1)| := by ring_nf
    linarith
  have hC : 2 * |ba1 * bd1 - bb1 * bc1| < X := by
    have := abs_sub (ba1 * bd1) (bb1 * bc1)
    have := pm _ _ h2 h8; have := pm _ _ h4 h6; linarith
  obtain ⟨e1, e2, e3⟩ := coeff_zero hX key hA hB hC
  exact ⟨by linarith, by linarith, by linarith⟩

/-- 由三条等式得多重集相等：ρ_a = ρ_b 且 ρ_d = ρ_c，或 ρ_a = ρ_c 且 ρ_d = ρ_b。 -/
lemma multiset_eq {ba ba1 bb bb1 bc bc1 bd bd1 : ℝ} (ha : 0 < ba) (hb : 0 < bb) (hc : 0 < bc)
    (hd : 0 < bd) (e1 : ba * bd = bb * bc) (e2 : ba1 * bd1 = bb1 * bc1)
    (e3 : ba * bd1 + ba1 * bd = bb * bc1 + bb1 * bc) :
    (ba1 / ba = bb1 / bb ∧ bd1 / bd = bc1 / bc) ∨ (ba1 / ba = bc1 / bc ∧ bd1 / bd = bb1 / bb) := by
  set ra := ba1 / ba; set rb := bb1 / bb; set rc := bc1 / bc; set rd := bd1 / bd
  have hprod : ra * rd = rb * rc := by
    simp only [ra, rb, rc, rd]
    rw [div_mul_div_comm, div_mul_div_comm, div_eq_div_iff (by positivity) (by positivity)]
    linear_combination (bb * bc) * e2 - (bb1 * bc1) * e1
  have hsum : ra + rd = rb + rc := by
    simp only [ra, rb, rc, rd]
    rw [div_add_div _ _ ha.ne' hd.ne', div_add_div _ _ hb.ne' hc.ne', e1]
    congr 1; linarith
  have hfac : (ra - rb) * (ra - rc) = 0 := by linear_combination (-1) * hprod + ra * hsum
  rcases mul_eq_zero.mp hfac with h | h
  · left; constructor <;> linarith
  · right; constructor <;> linarith

/-- 依赖位至多 3 个。 -/
theorem dep_bits_le (d : ℕ) (f : Finset ℕ → ℝ) (hf : ∀ T, 0 < f T) (π : ℕ → ℕ)
    (hπ : Set.InjOn π (Finset.range d))
    (hms : ∀ p < d, ∀ q < d, p ≠ q → 2 ≤ Int.natAbs ((π p : ℤ) - π q) →
      ∀ T ⊆ Finset.range d, p ∉ T → q ∉ T →
        (f T = f (insert p T) ∧ f (insert p (insert q T)) = f (insert q T)) ∨
        (f T = f (insert q T) ∧ f (insert p (insert q T)) = f (insert p T))) :
    ((Finset.range d).filter (fun j => ∃ T ⊆ Finset.range d, j ∉ T ∧ f T ≠ f (insert j T))).card
      ≤ 3 := by
  classical
  set Inf := (Finset.range d).filter (fun j => ∃ T ⊆ Finset.range d, j ∉ T ∧ f T ≠ f (insert j T))
  -- 混合乘积：分离的 p、q
  have hprod : ∀ p < d, ∀ q < d, p ≠ q → 2 ≤ Int.natAbs ((π p : ℤ) - π q) →
      ∀ T ⊆ Finset.range d, p ∉ T → q ∉ T →
        f (insert p (insert q T)) / f (insert q T) = f (insert p T) / f T := by
    intro p hp q hq hpq hsep T hT hpT hqT
    have hpos := hf T; have hpos2 := hf (insert q T)
    rcases hms p hp q hq hpq hsep T hT hpT hqT with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h2, ← h1, div_self hpos2.ne', div_self hpos.ne']
    · rw [h2, ← h1]
  -- Δ_p 只依赖邻位
  set Nb : ℕ → Finset ℕ := fun p =>
    (Finset.range d).filter (fun t => t ≠ p ∧ Int.natAbs ((π t : ℤ) - π p) ≤ 1)
  have hdelta : ∀ p < d, ∀ T ⊆ Finset.range d, p ∉ T →
      f (insert p T) / f T = f (insert p (T ∩ Nb p)) / f (T ∩ Nb p) := by
    intro p hp T hT hpT
    -- 对 T ∖ Nb p 归纳
    have key : ∀ O : Finset ℕ, O ⊆ Finset.range d → p ∉ O → Disjoint O (Nb p) →
        ∀ A ⊆ Nb p, f (insert p (A ∪ O)) / f (A ∪ O) = f (insert p A) / f A := by
      intro O
      induction O using Finset.induction_on with
      | empty => intro _ _ _ A _; simp
      | insert q O hqO ih =>
        intro hO hpO hdis A hA
        have hq : q < d := Finset.mem_range.mp (hO (Finset.mem_insert_self q O))
        have hqp : q ≠ p := fun h => hpO (h ▸ Finset.mem_insert_self q O)
        have hqN : q ∉ Nb p := fun h => Finset.disjoint_left.mp hdis (Finset.mem_insert_self q O) h
        have hsep : 2 ≤ Int.natAbs ((π p : ℤ) - π q) := by
          by_contra hc; push_neg at hc
          apply hqN; simp only [Nb, Finset.mem_filter, Finset.mem_range]
          refine ⟨hq, hqp, ?_⟩
          rw [show ((π q : ℤ) - π p) = -((π p : ℤ) - π q) by ring, Int.natAbs_neg]; omega
        have hAO : A ∪ insert q O = insert q (A ∪ O) := by
          ext x; simp only [Finset.mem_union, Finset.mem_insert]; tauto
        rw [hAO]
        have hsub : A ∪ O ⊆ Finset.range d := by
          intro x hx; rw [Finset.mem_union] at hx
          rcases hx with hx | hx
          · exact (Finset.mem_filter.mp (hA hx)).1
          · exact hO (Finset.mem_insert_of_mem hx)
        have hpAO : p ∉ A ∪ O := by
          rw [Finset.mem_union]; rintro (h | h)
          · exact (Finset.mem_filter.mp (hA h)).2.1 rfl
          · exact hpO (Finset.mem_insert_of_mem h)
        have hqAO : q ∉ A ∪ O := by
          rw [Finset.mem_union]; rintro (h | h)
          · exact hqN (hA h)
          · exact hqO h
        rw [hprod p hp q hq (Ne.symm hqp) hsep _ hsub hpAO hqAO]
        exact ih (fun x hx => hO (Finset.mem_insert_of_mem hx))
          (fun h => hpO (Finset.mem_insert_of_mem h))
          (Finset.disjoint_of_subset_left (Finset.subset_insert q O) hdis) A hA
    have hsplit : T = (T ∩ Nb p) ∪ (T \ Nb p) := by
      ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
    conv_lhs => rw [hsplit]
    exact key (T \ Nb p) (fun x hx => hT (Finset.mem_sdiff.mp hx).1)
      (fun h => hpT (Finset.mem_sdiff.mp h).1) Finset.sdiff_disjoint _ Finset.inter_subset_right
  -- 两个依赖位的 π 距离 ≤ 2
  have hclose : ∀ p ∈ Inf, ∀ q ∈ Inf, Int.natAbs ((π p : ℤ) - π q) ≤ 2 := by
    intro p hpI q hqI
    by_contra hfar; push_neg at hfar
    obtain ⟨hp, Tp, hTp, hpTp, hfp⟩ := Finset.mem_filter.mp hpI
    obtain ⟨hq, Tq, hTq, hqTq, hfq⟩ := Finset.mem_filter.mp hqI
    rw [Finset.mem_range] at hp hq
    have hpq : p ≠ q := by intro h; subst h; simp at hfar
    -- 邻位集互不相交，且互不含对方
    have hdisN : Disjoint (Nb p) (Nb q) := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      simp only [Nb, Finset.mem_filter] at hx1 hx2
      have := hx1.2.2; have := hx2.2.2; omega
    have hpNq : p ∉ Nb q := by
      simp only [Nb, Finset.mem_filter, not_and]; intro _ _; omega
    have hqNp : q ∉ Nb p := by
      simp only [Nb, Finset.mem_filter, not_and]; intro _ _
      rw [show ((π q : ℤ) - π p) = -((π p : ℤ) - π q) by ring, Int.natAbs_neg]; omega
    set T := (Tp ∩ Nb p) ∪ (Tq ∩ Nb q)
    have hTsub : T ⊆ Finset.range d := by
      intro x hx; simp only [T, Finset.mem_union, Finset.mem_inter] at hx
      rcases hx with ⟨h, _⟩ | ⟨h, _⟩ <;> [exact hTp h; exact hTq h]
    have hpT : p ∉ T := by
      simp only [T, Finset.mem_union, Finset.mem_inter, not_or, not_and]
      exact ⟨fun _ h => (Finset.mem_filter.mp h).2.1 rfl, fun _ h => hpNq h⟩
    have hqT : q ∉ T := by
      simp only [T, Finset.mem_union, Finset.mem_inter, not_or, not_and]
      exact ⟨fun _ h => hqNp h, fun _ h => (Finset.mem_filter.mp h).2.1 rfl⟩
    have hTp' : T ∩ Nb p = Tp ∩ Nb p := by
      ext x; simp only [T, Finset.mem_union, Finset.mem_inter]
      constructor
      · rintro ⟨(⟨h1, h2⟩ | ⟨_, h2⟩), h3⟩
        · exact ⟨h1, h2⟩
        · exact absurd h3 (Finset.disjoint_right.mp hdisN h2)
      · rintro ⟨h1, h2⟩; exact ⟨Or.inl ⟨h1, h2⟩, h2⟩
    have hTq' : T ∩ Nb q = Tq ∩ Nb q := by
      ext x; simp only [T, Finset.mem_union, Finset.mem_inter]
      constructor
      · rintro ⟨(⟨_, h2⟩ | ⟨h1, h2⟩), h3⟩
        · exact absurd h3 (Finset.disjoint_left.mp hdisN h2)
        · exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩; exact ⟨Or.inr ⟨h1, h2⟩, h2⟩
    have dp : f (insert p T) / f T ≠ 1 := by
      rw [hdelta p hp T hTsub hpT, hTp', ← hdelta p hp Tp hTp hpTp]
      intro h; rw [div_eq_one_iff_eq (hf Tp).ne'] at h; exact hfp h.symm
    have dq : f (insert q T) / f T ≠ 1 := by
      rw [hdelta q hq T hTsub hqT, hTq', ← hdelta q hq Tq hTq hqTq]
      intro h; rw [div_eq_one_iff_eq (hf Tq).ne'] at h; exact hfq h.symm
    rcases hms p hp q hq hpq (by omega) T hTsub hpT hqT with ⟨h1, _⟩ | ⟨h1, _⟩
    · apply dp; rw [← h1, div_self (hf T).ne']
    · apply dq; rw [← h1, div_self (hf T).ne']
  -- π 在 Inf 上单射，像的直径 ≤ 2，故至多 3 个
  by_cases hne : Inf.Nonempty
  · set m := (Inf.image π).min' (hne.image π)
    have hmin : ∀ p ∈ Inf, m ≤ π p := fun p hp => Finset.min'_le _ _ (Finset.mem_image_of_mem π hp)
    obtain ⟨p0, hp0, hp0m⟩ := Finset.mem_image.mp (Finset.min'_mem (Inf.image π) (hne.image π))
    have hrange : ∀ p ∈ Inf, π p ≤ m + 2 := by
      intro p hp
      have := hclose p hp p0 hp0
      rw [hp0m] at this; omega
    calc Inf.card = (Inf.image π).card := by
          rw [Finset.card_image_of_injOn]
          exact hπ.mono (fun x hx => Finset.mem_coe.mpr (Finset.mem_filter.mp hx).1)
      _ ≤ (Finset.Icc m (m + 2)).card := by
          apply Finset.card_le_card
          intro y hy; obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hy
          rw [Finset.mem_Icc]; exact ⟨hmin p hp, hrange p hp⟩
      _ = 3 := by rw [Nat.card_Icc]; omega
  · rw [Finset.not_nonempty_iff_eq_empty] at hne; rw [hne]; simp

end Scholz
