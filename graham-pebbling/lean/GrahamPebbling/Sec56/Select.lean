module

public import Mathlib

@[expose] public section

/-! 通用的选取引理：取权重最大（或最小）的 k 个元素，并给出平均数不等式。 -/

open Finset

namespace Pebbling.Sec56

variable {α : Type*} [DecidableEq α]

/-- 取权重最大的 k 个元素：u 中每个元素的权重不小于 s \ u 中每个元素的权重。 -/
theorem exists_top (s : Finset α) (f : α → ℚ) {k : ℕ} (hk : k ≤ s.card) :
    ∃ u ⊆ s, u.card = k ∧ ∀ a ∈ u, ∀ b ∈ s \ u, f b ≤ f a := by
  induction k with
  | zero => exact ⟨∅, empty_subset _, rfl, by simp⟩
  | succ k ih =>
    obtain ⟨u, hus, huc, hu⟩ := ih (by omega)
    have hne : (s \ u).Nonempty := by
      rw [← card_pos, card_sdiff_of_subset hus]; omega
    obtain ⟨b0, hb0, hmax⟩ := (s \ u).exists_max_image f hne
    have hb0' := mem_sdiff.1 hb0
    refine ⟨insert b0 u, insert_subset hb0'.1 hus, ?_, ?_⟩
    · rw [card_insert_of_notMem hb0'.2, huc]
    · intro a ha b hb
      have hb' := mem_sdiff.1 hb
      have hbu : b ∉ u := fun h => hb'.2 (mem_insert_of_mem h)
      have hbsu : b ∈ s \ u := mem_sdiff.2 ⟨hb'.1, hbu⟩
      rcases mem_insert.1 ha with rfl | ha
      · exact hmax b hbsu
      · exact hu a ha b hbsu

/-- 阈值性质给出平均数不等式。 -/
theorem top_avg {s u : Finset α} (f : α → ℚ) (hus : u ⊆ s)
    (htop : ∀ a ∈ u, ∀ b ∈ s \ u, f b ≤ f a) :
    (u.card : ℚ) * ∑ x ∈ s, f x ≤ s.card * ∑ x ∈ u, f x := by
  have hs : ∑ x ∈ s, f x = ∑ x ∈ u, f x + ∑ x ∈ s \ u, f x := by
    rw [add_comm, sum_sdiff hus]
  have hc : (s.card : ℚ) = u.card + (s \ u).card := by
    rw [card_sdiff_of_subset hus, Nat.cast_sub (card_le_card hus)]; ring
  have key : (u.card : ℚ) * ∑ x ∈ s \ u, f x ≤ (s \ u).card * ∑ x ∈ u, f x := by
    calc (u.card : ℚ) * ∑ x ∈ s \ u, f x = ∑ a ∈ u, ∑ b ∈ s \ u, f b := by
          rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ a ∈ u, ∑ b ∈ s \ u, f a :=
          sum_le_sum fun a ha => sum_le_sum fun b hb => htop a ha b hb
      _ = ∑ a ∈ u, ((s \ u).card : ℚ) * f a := by
          simp [sum_const, nsmul_eq_mul]
      _ = (s \ u).card * ∑ x ∈ u, f x := by rw [mul_sum]
  rw [hs, hc]; nlinarith [key]

/-- 取 k 个，其总权重不小于平均。 -/
theorem exists_sub_avg_ge (s : Finset α) (f : α → ℚ) {k : ℕ} (hk : k ≤ s.card) :
    ∃ u ⊆ s, u.card = k ∧ (k : ℚ) * ∑ x ∈ s, f x ≤ s.card * ∑ x ∈ u, f x := by
  obtain ⟨u, hus, huc, htop⟩ := exists_top s f hk
  exact ⟨u, hus, huc, by simpa [huc] using top_avg f hus htop⟩

/-- 取 k 个，其总权重不大于平均。 -/
theorem exists_sub_avg_le (s : Finset α) (f : α → ℚ) {k : ℕ} (hk : k ≤ s.card) :
    ∃ u ⊆ s, u.card = k ∧ (s.card : ℚ) * ∑ x ∈ u, f x ≤ k * ∑ x ∈ s, f x := by
  obtain ⟨u, hus, huc, htop⟩ := exists_top s (fun x => -f x) hk
  have h := top_avg (fun x => -f x) hus htop
  refine ⟨u, hus, huc, ?_⟩
  simp only [sum_neg_distrib] at h
  rw [huc] at h; linarith

/-- 有限族中存在不超过平均值的成员。 -/
theorem exists_le_avg {ι : Type*} (F : Finset ι) (hF : F.Nonempty) (g : ι → ℚ) :
    ∃ I ∈ F, (F.card : ℚ) * g I ≤ ∑ J ∈ F, g J := by
  obtain ⟨I, hI, hmin⟩ := F.exists_min_image g hF
  refine ⟨I, hI, ?_⟩
  calc (F.card : ℚ) * g I = ∑ _J ∈ F, g I := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ J ∈ F, g J := sum_le_sum fun J hJ => hmin J hJ

end Pebbling.Sec56
