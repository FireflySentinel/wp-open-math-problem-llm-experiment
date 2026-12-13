module

public import GNW.TorusCylDisc
public import GNW.TorusLevel

@[expose] public section

/-!
# 平行配对与盘边面高的算术（PROOF.md 3.3）

* `svNat K e1 i`：盘边第 `i` 段的面高相对常数 `β` 的降量；`hStep K e1 i`：端点 `i` 处的跳。
* `StrQ K e1 u i`：端点 `i` 是高 `u` 的那条水平线与盘边的交点。
* `CylDisc.pairing` 的不交叉、叶区、不动点与高低两侧的互换。
-/

set_option linter.unusedSectionVars false

namespace GNW

def svNat (K e1 i : ℕ) : ℕ :=
  if i < K then i + 1 else if i < K + e1 then K else if i < 2 * K + e1 then 2 * K + e1 - 1 - i else 0

def hStep (K e1 i : ℕ) : ℤ :=
  (if i < K then 1 else 0) - (if K + e1 ≤ i ∧ i < 2 * K + e1 then 1 else 0)

def StrQ (K e1 : ℕ) (u : ℤ) (i : ℕ) : Prop :=
  (i < K ∧ u = i) ∨ (K + e1 ≤ i ∧ i < 2 * K + e1 ∧ u = ((2 * K + e1 - 1 - i : ℕ) : ℤ))

instance instDecidableStrQ (K e1 : ℕ) (u : ℤ) (i : ℕ) : Decidable (StrQ K e1 u i) := by
  unfold StrQ; infer_instance

lemma svNat_zero (K e1 : ℕ) : (svNat K e1 0 : ℤ) = hStep K e1 0 := by
  unfold svNat hStep
  split_ifs <;> omega

lemma svNat_succ (K e1 i : ℕ) : (svNat K e1 (i + 1) : ℤ) = svNat K e1 i + hStep K e1 (i + 1) := by
  unfold svNat hStep
  split_ifs <;> omega

lemma isStep_sv_iff {K e1 e2 : ℕ} (he1 : e1 ≤ 1) (he2 : e2 ≤ 1) {i : ℕ} (hi : i < 2 * K + e1 + e2)
    (β t : ℤ) :
    Disc.IsStep t (β - svNat K e1 ((i + (2 * K + e1 + e2) - 1) % (2 * K + e1 + e2)))
      (β - svNat K e1 i) ↔ StrQ K e1 (β - t) i := by
  rcases Nat.eq_zero_or_pos i with rfl | hpos
  · have hp : (0 + (2 * K + e1 + e2) - 1) % (2 * K + e1 + e2) = 2 * K + e1 + e2 - 1 := by
      rw [Nat.zero_add]; exact Nat.mod_eq_of_lt (by omega)
    rw [hp]
    unfold Disc.IsStep StrQ svNat
    split_ifs <;> omega
  · have hp : (i + (2 * K + e1 + e2) - 1) % (2 * K + e1 + e2) = i - 1 := by
      rw [show i + (2 * K + e1 + e2) - 1 = (i - 1) + (2 * K + e1 + e2) by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
    rw [hp]
    unfold Disc.IsStep StrQ svNat
    split_ifs <;> omega

lemma card_strQ {K e1 e2 n : ℕ} (hn : n = 2 * K + e1 + e2) (u : ℤ) :
    (Finset.univ.filter fun i : Fin n => StrQ K e1 u i).card = 0 ∨
      (Finset.univ.filter fun i : Fin n => StrQ K e1 u i).card = 2 := by
  by_cases hu : 0 ≤ u ∧ u < K
  · right
    obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hu.1
    have hk : k < K := by omega
    rw [Finset.card_eq_two]
    refine ⟨⟨k, by omega⟩, ⟨2 * K + e1 - 1 - k, by omega⟩, ?_, ?_⟩
    · intro h
      rw [Fin.mk.injEq] at h
      omega
    · ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, Fin.ext_iff]
      unfold StrQ
      omega
  · left
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro i _
    unfold StrQ
    omega

lemma strQ_pair {K e1 i : ℕ} (h : stripNat K e1 i ≠ i) :
    ∃ u : ℤ, StrQ K e1 u i ∧ StrQ K e1 u (stripNat K e1 i) := by
  by_cases h1 : i < K
  · have hs : stripNat K e1 i = 2 * K + e1 - 1 - i := by
      unfold stripNat; simp [h1]
    refine ⟨i, ?_, ?_⟩
    · unfold StrQ; omega
    · rw [hs]; unfold StrQ; omega
  · have h2 : K + e1 ≤ i ∧ i < 2 * K + e1 := by
      unfold stripNat at h; split_ifs at h <;> omega
    have hs : stripNat K e1 i = 2 * K + e1 - 1 - i := by
      unfold stripNat; split_ifs <;> omega
    refine ⟨((2 * K + e1 - 1 - i : ℕ) : ℤ), ?_, ?_⟩
    · unfold StrQ; omega
    · rw [hs]; unfold StrQ; omega

lemma hStep_of_fix {K e1 i : ℕ} (h : stripNat K e1 i = i) : hStep K e1 i = 0 := by
  unfold stripNat at h
  unfold hStep
  split_ifs at h ⊢ <;> omega

namespace CMap

variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D} {n : ℕ} {S : M.VFCurve n}

namespace CylDisc

variable {CA : CylArc S} (CD : CylDisc CA)

lemma pairing_val_strip (j : Fin (CD.m' + 1)) :
    (CD.pairing.π j).val = stripNat CD.Kk CD.e1 j.val := rfl

theorem pairing_noncrossing' : CD.pairing.NonCrossing := by
  intro i j h1 h2 h3
  rw [Fin.lt_def, pairing_val_strip] at h2
  rw [Fin.lt_def, pairing_val_strip, pairing_val_strip] at h3
  rw [Fin.lt_def] at h1
  unfold stripNat at h2 h3
  split_ifs at h2 h3 <;> omega

theorem pairing_leaves' : CD.pairing.leaves.card ≤ 3 := by
  have hsub : CD.pairing.leaves.map Fin.valEmbedding ⊆ {CD.Kk - 1, CD.Kk, CD.m'} := by
    intro x hx
    simp only [Finset.mem_map, Pairing.leaves, Finset.mem_filter, Finset.mem_univ, true_and,
      Fin.valEmbedding_apply] at hx
    obtain ⟨i, hi, rfl⟩ := hx
    simp only [Finset.mem_insert, Finset.mem_singleton]
    have hil := i.isLt
    have hn := CD.hn
    have he1 := CD.he1
    have he2 := CD.he2
    by_cases hlast : i.val = CD.m'
    · exact Or.inr (Or.inr hlast)
    · have hmod : (i.val + 1) % (CD.m' + 1) = i.val + 1 := Nat.mod_eq_of_lt (by omega)
      simp only [Fin.ext_iff, pairing_val_strip, hmod] at hi
      unfold stripNat at hi
      split_ifs at hi <;> omega
  calc CD.pairing.leaves.card = (CD.pairing.leaves.map Fin.valEmbedding).card :=
        (Finset.card_map _).symm
    _ ≤ ({CD.Kk - 1, CD.Kk, CD.m'} : Finset ℕ).card := Finset.card_le_card hsub
    _ ≤ 3 := Finset.card_le_three

theorem pairing_fix_iff' (j : Fin (CD.m' + 1)) :
    CD.pairing.π j = j ↔ (CD.Kk ≤ j.val ∧ j.val < CD.Kk + CD.e1) ∨ 2 * CD.Kk + CD.e1 ≤ j.val := by
  rw [Fin.ext_iff, pairing_val_strip]
  unfold stripNat
  split_ifs <;> omega

theorem pairing_high_low' (j : Fin (CD.m' + 1)) (hj : j.val < CD.Kk) :
    CD.Kk + CD.e1 ≤ (CD.pairing.π j).val ∧ (CD.pairing.π j).val < 2 * CD.Kk + CD.e1 := by
  rw [pairing_val_strip]
  unfold stripNat
  simp only [hj, ite_true]
  omega

theorem pairing_low_high' (j : Fin (CD.m' + 1)) (hj1 : CD.Kk + CD.e1 ≤ j.val)
    (hj2 : j.val < 2 * CD.Kk + CD.e1) : (CD.pairing.π j).val < CD.Kk := by
  rw [pairing_val_strip]
  unfold stripNat
  split_ifs <;> omega

end CylDisc
end CMap
end GNW
