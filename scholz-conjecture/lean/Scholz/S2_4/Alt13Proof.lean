module

public import Scholz.S2_4.Alt13

@[expose] public section

/-!
# (13) 的证明

按 `COUNTEREXAMPLE.md` 第 4.1 节证明 `Scholz.Alt13.Statement`：
1. 翻倍权重引理（子集和分离、小于 `X` 的和 `< X`、窗口内外划分）；
2. 窗口收缩归纳：至多 `J` 步后得到 `[lo, mid, hi]`，所有未全取路径在 `[lo, mid)` 漏掉至少 `P₀` 位，
   且指定路径 `π₀` 在 `[mid, hi)` 取至少 `P₀` 位；
3. 全取路径的带结构：在距带端点超过 `R/4` 的 `P` 位分块上，每条全取路径给出的基 `Z = 2^P` 数字恒定；
4. 选出 `π₀` 的一位 `x₀`，距 `0`、`n` 及所有全取路径带端点均超 `R/4`；
5. 未全取路径在 `[x₀ - R/4, x₀ + R/4]` 内触及的块极少，左右各有空块（左侧连续两空块，右侧空块）；
6. 基 `Z = 2^P` 进位矛盾。
-/

namespace Scholz.Alt13

open Finset

section DoublingWeights

variable {S : Type} [DecidableEq S] {w : S → ℕ}

lemma sum_two_pow_range (P : ℕ) : ∑ r ∈ range P, 2 ^ r = 2 ^ P - 1 := by
  induction P with
  | zero => simp
  | succ P ih =>
    rw [sum_range_succ, ih, pow_succ]
    have : 1 ≤ 2 ^ P := Nat.one_le_pow _ _ (by omega)
    omega

lemma mul_div_add_mod' (x P : ℕ) : (x / P) * P + x % P = x := by
  rw [mul_comm]; exact Nat.div_add_mod x P

lemma mod_sub_of_ge_lt {x P : ℕ} (h1 : P ≤ x) (h2 : x < 2 * P) : x % P = x - P := by
  have h1' : x = (x - P) + P := by omega
  conv_lhs => rw [h1']
  rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

lemma sum_lt_of_two_mul_le (hw2 : ∀ s s', s ≠ s' → 2 * w s ≤ w s' ∨ 2 * w s' ≤ w s)
    (A : Finset S) (X : ℕ) (hX : 1 ≤ X) (hA : ∀ s ∈ A, 2 * w s ≤ X) :
    ∑ s ∈ A, w s < X := by
  induction hn : A.card using Nat.strong_induction_on generalizing A X with
  | _ n ih =>
    rcases A.eq_empty_or_nonempty with rfl | hne
    · simp; omega
    · obtain ⟨m, hmA, hmax⟩ := A.exists_max_image w hne
      have hsub : ∀ s ∈ A.erase m, 2 * w s ≤ w m := by
        intro s hs
        have hne' : s ≠ m := (mem_erase.mp hs).1
        have hsA : s ∈ A := (mem_erase.mp hs).2
        have hle : w s ≤ w m := hmax s hsA
        rcases hw2 s m hne' with h1 | h1
        · exact h1
        · omega
      have hcard : (A.erase m).card < n := by
        rw [← hn]; exact card_erase_lt_of_mem hmA
      by_cases hwm : 1 ≤ w m
      · have hlt := ih _ hcard (A.erase m) (w m) hwm hsub rfl
        have hsum : ∑ s ∈ A, w s = ∑ s ∈ A.erase m, w s + w m := (sum_erase_add A w hmA).symm
        have h2m : 2 * w m ≤ X := hA m hmA
        omega
      · have hwm0 : w m = 0 := by omega
        have hzero : ∀ s ∈ A, w s = 0 := fun s hs => by have := hmax s hs; omega
        rw [sum_eq_zero hzero]; omega

lemma sum_add_le_of_ge_le (hw2 : ∀ s s', s ≠ s' → 2 * w s ≤ w s' ∨ 2 * w s' ≤ w s)
    (A : Finset S) (X Y : ℕ) (hXY : X ≤ Y) (hA : ∀ s ∈ A, X ≤ w s ∧ 2 * w s ≤ Y) :
    ∑ s ∈ A, w s + X ≤ Y := by
  induction hn : A.card using Nat.strong_induction_on generalizing A Y with
  | _ n ih =>
    rcases A.eq_empty_or_nonempty with rfl | hne
    · simp; exact hXY
    · obtain ⟨m, hmA, hmax⟩ := A.exists_max_image w hne
      have hsub : ∀ s ∈ A.erase m, X ≤ w s ∧ 2 * w s ≤ w m := by
        intro s hs
        have hne' : s ≠ m := (mem_erase.mp hs).1
        have hsA : s ∈ A := (mem_erase.mp hs).2
        have hle : w s ≤ w m := hmax s hsA
        refine ⟨(hA s hsA).1, ?_⟩
        rcases hw2 s m hne' with h1 | h1
        · exact h1
        · omega
      have hcard : (A.erase m).card < n := by
        rw [← hn]; exact card_erase_lt_of_mem hmA
      have h1 := ih _ hcard (A.erase m) (w m) (hA m hmA).1 hsub rfl
      have hsum : ∑ s ∈ A, w s = ∑ s ∈ A.erase m, w s + w m := (sum_erase_add A w hmA).symm
      have h2m : 2 * w m ≤ Y := (hA m hmA).2
      omega

lemma sum_sep_of_ge (hw2 : ∀ s s', s ≠ s' → 2 * w s ≤ w s' ∨ 2 * w s' ≤ w s)
    {T₁ T₂ : Finset S} {X : ℕ} (hne : T₁ ≠ T₂)
    (h1 : ∀ s ∈ T₁, X ≤ w s) (h2 : ∀ s ∈ T₂, X ≤ w s) :
    ∑ s ∈ T₁, w s + X ≤ ∑ s ∈ T₂, w s ∨ ∑ s ∈ T₂, w s + X ≤ ∑ s ∈ T₁, w s := by
  set D := (T₁ \ T₂) ∪ (T₂ \ T₁) with hD
  have hDne : D.Nonempty := by
    by_contra hE
    rw [not_nonempty_iff_eq_empty] at hE
    apply hne
    ext s
    constructor
    · intro hs
      by_contra hs2
      have : s ∈ D := mem_union_left _ (mem_sdiff.mpr ⟨hs, hs2⟩)
      rw [hE] at this; exact notMem_empty s this
    · intro hs
      by_contra hs1
      have : s ∈ D := mem_union_right _ (mem_sdiff.mpr ⟨hs, hs1⟩)
      rw [hE] at this; exact notMem_empty s this
  obtain ⟨m, hmD, hmax⟩ := D.exists_max_image w hDne
  have hd1 : Disjoint (T₁ ∩ T₂) (T₁ \ T₂) :=
    disjoint_left.mpr (fun s h1 h2 => (mem_sdiff.mp h2).2 (mem_inter.mp h1).2)
  have hd2 : Disjoint (T₁ ∩ T₂) (T₂ \ T₁) :=
    disjoint_left.mpr (fun s h1 h2 => (mem_sdiff.mp h2).2 (mem_inter.mp h1).1)
  have hsplit₁ : ∑ s ∈ T₁, w s = ∑ s ∈ T₁ ∩ T₂, w s + ∑ s ∈ T₁ \ T₂, w s := by
    have hu : T₁ ∩ T₂ ∪ T₁ \ T₂ = T₁ := by ext s; simp; tauto
    rw [← sum_union hd1, hu]
  have hsplit₂ : ∑ s ∈ T₂, w s = ∑ s ∈ T₁ ∩ T₂, w s + ∑ s ∈ T₂ \ T₁, w s := by
    have hu : T₁ ∩ T₂ ∪ T₂ \ T₁ = T₂ := by ext s; simp; tauto
    rw [← sum_union hd2, hu]
  rcases mem_union.mp hmD with hm1 | hm2
  · right
    have hmT1 : m ∈ T₁ := (mem_sdiff.mp hm1).1
    have hsub : ∀ s ∈ T₂ \ T₁, X ≤ w s ∧ 2 * w s ≤ w m := by
      intro s hs
      have hs2 : s ∈ T₂ := (mem_sdiff.mp hs).1
      have hs1 : s ∉ T₁ := (mem_sdiff.mp hs).2
      have hsm : s ≠ m := fun h => hs1 (h ▸ hmT1)
      have hle : w s ≤ w m := hmax s (mem_union_right _ hs)
      refine ⟨h2 s hs2, ?_⟩
      rcases hw2 s m hsm with h | h
      · exact h
      · omega
    have hle := sum_add_le_of_ge_le hw2 (T₂ \ T₁) X (w m) (h1 m hmT1) hsub
    have hwm : w m ≤ ∑ s ∈ T₁ \ T₂, w s := single_le_sum (fun _ _ => Nat.zero_le _) hm1
    omega
  · left
    have hmT2 : m ∈ T₂ := (mem_sdiff.mp hm2).1
    have hsub : ∀ s ∈ T₁ \ T₂, X ≤ w s ∧ 2 * w s ≤ w m := by
      intro s hs
      have hs1 : s ∈ T₁ := (mem_sdiff.mp hs).1
      have hs2 : s ∉ T₂ := (mem_sdiff.mp hs).2
      have hsm : s ≠ m := fun h => hs2 (h ▸ hmT2)
      have hle : w s ≤ w m := hmax s (mem_union_left _ hs)
      refine ⟨h1 s hs1, ?_⟩
      rcases hw2 s m hsm with h | h
      · exact h
      · omega
    have hle := sum_add_le_of_ge_le hw2 (T₁ \ T₂) X (w m) (h2 m hmT2) hsub
    have hwm : w m ≤ ∑ s ∈ T₂ \ T₁, w s := single_le_sum (fun _ _ => Nat.zero_le _) hm2
    omega

lemma sum_inj (hw1 : ∀ s, 1 ≤ w s) (hw2 : ∀ s s', s ≠ s' → 2 * w s ≤ w s' ∨ 2 * w s' ≤ w s)
    {T₁ T₂ : Finset S} (h : ∑ s ∈ T₁, w s = ∑ s ∈ T₂, w s) : T₁ = T₂ := by
  by_contra hne
  rcases sum_sep_of_ge hw2 (X := 1) hne (fun s _ => hw1 s) (fun s _ => hw1 s) with h1 | h1 <;>
    omega

lemma prod_two_pow_add_one (A : Finset S) :
    ∏ s ∈ A, (2 ^ w s + 1) = ∑ T ∈ A.powerset, 2 ^ (∑ s ∈ T, w s) := by
  induction A using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [prod_insert ha, ih, powerset_insert, sum_union]
    · rw [sum_image]
      · rw [add_mul, one_mul, mul_sum, add_comm]
        congr 1
        apply sum_congr rfl
        intro T hT
        have haT : a ∉ T := fun h => ha (mem_powerset.mp hT h)
        rw [sum_insert haT, pow_add]
      · intro T₁ hT₁ T₂ hT₂ heq
        have ha1 : a ∉ T₁ := fun h => ha (mem_powerset.mp hT₁ h)
        have ha2 : a ∉ T₂ := fun h => ha (mem_powerset.mp hT₂ h)
        ext x
        by_cases hxa : x = a
        · subst hxa; simp [ha1, ha2]
        · have := congr_arg (x ∈ ·) heq
          simpa [mem_insert, hxa] using this
    · rw [disjoint_left]
      intro T hT1 hT2
      have haT : a ∉ T := fun h => ha (mem_powerset.mp hT1 h)
      obtain ⟨T', -, rfl⟩ := mem_image.mp hT2
      exact haT (mem_insert_self a T')

omit [DecidableEq S] in
lemma run_pow {L : ℕ} {run : ℕ → S}
    (hrun : ∀ k, k + 1 < L → w (run (k + 1)) = 2 * w (run k))
    {lo d : ℕ} (h : lo + d < L) :
    w (run (lo + d)) = 2 ^ d * w (run lo) := by
  induction d with
  | zero => simp
  | succ d ih =>
    have h1 : lo + d + 1 < L := by omega
    rw [show lo + (d + 1) = lo + d + 1 by omega, hrun _ h1, ih (by omega), pow_succ]
    ring

lemma mem_run_of_between (hw2 : ∀ s s', s ≠ s' → 2 * w s ≤ w s' ∨ 2 * w s' ≤ w s)
    {L : ℕ} {run : ℕ → S}
    (hrun : ∀ k, k + 1 < L → w (run (k + 1)) = 2 * w (run k))
    {lo hi : ℕ} (hlo : lo < hi) (hhi : hi ≤ L)
    {s : S} (h1 : w (run lo) ≤ w s) (h2 : w s < 2 * w (run (hi - 1))) :
    ∃ k, lo ≤ k ∧ k < hi ∧ s = run k := by
  set K := (Ico lo hi).filter (fun k => w (run k) ≤ w s)
  have hKne : K.Nonempty := ⟨lo, mem_filter.mpr ⟨mem_Ico.mpr ⟨le_rfl, hlo⟩, h1⟩⟩
  obtain ⟨k, hkK, hkmax⟩ := K.exists_max_image id hKne
  have hkIco := (mem_filter.mp hkK).1
  have hkle := (mem_filter.mp hkK).2
  have hklo := (mem_Ico.mp hkIco).1
  have hkhi := (mem_Ico.mp hkIco).2
  by_cases hs : s = run k
  · exact ⟨k, hklo, hkhi, hs⟩
  · exfalso
    have h2k : 2 * w (run k) ≤ w s := by
      rcases hw2 (run k) s (Ne.symm hs) with h | h
      · exact h
      · omega
    by_cases hkl : k + 1 < hi
    · have hk1 : k + 1 ∈ K := by
        rw [mem_filter, mem_Ico]
        refine ⟨⟨by omega, hkl⟩, ?_⟩
        rw [hrun k (by omega)]; exact h2k
      have := hkmax (k + 1) hk1
      simp only [id_eq] at this; omega
    · have hkeq : k = hi - 1 := by omega
      rw [hkeq] at h2k; omega

lemma run_subset_sum (hw1 : ∀ s, 1 ≤ w s)
    {L : ℕ} {run : ℕ → S}
    (hrun : ∀ k, k + 1 < L → w (run (k + 1)) = 2 * w (run k))
    {lo hi : ℕ} (hhi : hi ≤ L)
    {m : ℕ} (hm : m < 2 ^ (hi - lo)) :
    ∃ T ⊆ (Ico lo hi).image run, ∑ s ∈ T, w s = m * w (run lo) := by
  set P := w (run lo)
  set idx := (range (hi - lo)).filter (fun j => m.testBit j)
  refine ⟨idx.image (fun j => run (lo + j)), ?_, ?_⟩
  · intro s hs
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hs
    have hjr := mem_range.mp (mem_filter.mp hj).1
    exact mem_image.mpr ⟨lo + j, mem_Ico.mpr ⟨by omega, by omega⟩, rfl⟩
  · have hinj : Set.InjOn (fun j => run (lo + j)) (idx : Set ℕ) := by
      intro j₁ hj₁ j₂ hj₂ heq
      have h1 : lo + j₁ < L := by
        have := mem_range.mp (mem_filter.mp hj₁).1; omega
      have h2 : lo + j₂ < L := by
        have := mem_range.mp (mem_filter.mp hj₂).1; omega
      have hw : w (run (lo + j₁)) = w (run (lo + j₂)) := congr_arg w heq
      rw [run_pow hrun h1, run_pow hrun h2] at hw
      have hP : 0 < w (run lo) := hw1 _
      have hpow : 2 ^ j₁ = 2 ^ j₂ := Nat.eq_of_mul_eq_mul_right hP hw
      exact Nat.pow_right_injective (by omega : 2 ≤ 2) hpow
    rw [sum_image hinj]
    have hterm : ∑ j ∈ idx, w (run (lo + j)) = ∑ j ∈ idx, 2 ^ j * P := by
      apply sum_congr rfl
      intro j hj
      have hjr := mem_range.mp (mem_filter.mp hj).1
      exact run_pow hrun (by omega)
    rw [hterm, ← sum_mul]
    congr 1
    have hbin : ∀ d m, m < 2 ^ d → ∑ j ∈ (range d).filter (fun j => m.testBit j), 2 ^ j = m := by
      intro d
      induction d with
      | zero => intro m hm; simp at hm ⊢; omega
      | succ d ih =>
        intro m hm
        have hdiv : m / 2 < 2 ^ d := by rw [pow_succ'] at hm; omega
        have hsplit : (range (d + 1)).filter (fun j => m.testBit j) =
            (if m.testBit 0 then {0} else ∅) ∪
              ((range d).filter (fun j => (m / 2).testBit j)).image (· + 1) := by
          ext j
          simp only [mem_filter, mem_range, mem_union, mem_image]
          cases j with
          | zero =>
            simp only [Nat.zero_lt_succ, true_and, Nat.add_eq_zero_iff, one_ne_zero, and_false,
              exists_false, or_false]
            split_ifs with h0 <;> simp [h0]
          | succ j =>
            have hnot0 : j + 1 ∉ (if m.testBit 0 then ({0} : Finset ℕ) else ∅) := by
              split_ifs <;> simp
            simp only [hnot0, false_or, Nat.add_lt_add_iff_right, add_left_inj, exists_eq_right]
            rw [Nat.testBit_div_two]
        rw [hsplit, sum_union]
        · rw [sum_image (fun a _ b _ h => by omega)]
          have hsh : ∑ j ∈ (range d).filter (fun j => (m / 2).testBit j), 2 ^ (j + 1) =
              2 * ∑ j ∈ (range d).filter (fun j => (m / 2).testBit j), 2 ^ j := by
            rw [mul_sum]
            apply sum_congr rfl; intro j _; rw [pow_succ']
          rw [hsh, ih (m / 2) hdiv]
          rcases Nat.mod_two_eq_zero_or_one m with hm0 | hm1
          · have htb : m.testBit 0 = false := by
              rw [Nat.testBit_zero]; simp [hm0]
            rw [htb]; simp; omega
          · have htb : m.testBit 0 = true := by
              rw [Nat.testBit_zero]; simp [hm1]
            rw [htb]; simp; omega
        · rw [disjoint_left]
          intro x hx1 hx2
          obtain ⟨j, -, rfl⟩ := mem_image.mp hx2
          split_ifs at hx1 <;> simp at hx1
    exact hbin (hi - lo) m hm

end DoublingWeights

section BaseZCarry

/-- 基 `Z` 进位序列。 -/
def carrySeq (Z : ℕ) (S : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => (carrySeq Z S k + S k) / Z

lemma carrySeq_sum (Z : ℕ) (S : ℕ → ℕ) (k : ℕ) :
    ∑ j ∈ range k, S j * Z ^ j =
      (∑ j ∈ range k, ((carrySeq Z S j + S j) % Z) * Z ^ j) + carrySeq Z S k * Z ^ k := by
  induction k with
  | zero => simp [carrySeq]
  | succ k ih =>
    rw [sum_range_succ, sum_range_succ, ih]
    have hdm : carrySeq Z S k + S k = (carrySeq Z S k + S k) % Z + Z * ((carrySeq Z S k + S k) / Z) :=
      (Nat.mod_add_div _ _).symm
    change _ = _ + ((carrySeq Z S k + S k) / Z) * Z ^ (k + 1)
    have hmul : (carrySeq Z S k + S k) * Z ^ k =
        ((carrySeq Z S k + S k) % Z) * Z ^ k + ((carrySeq Z S k + S k) / Z) * Z ^ (k + 1) := by
      calc (carrySeq Z S k + S k) * Z ^ k
          = ((carrySeq Z S k + S k) % Z + Z * ((carrySeq Z S k + S k) / Z)) * Z ^ k := by rw [← hdm]
        _ = ((carrySeq Z S k + S k) % Z) * Z ^ k + ((carrySeq Z S k + S k) / Z) * (Z * Z ^ k) := by ring
        _ = ((carrySeq Z S k + S k) % Z) * Z ^ k + ((carrySeq Z S k + S k) / Z) * Z ^ (k + 1) := by
          rw [pow_succ']
    linarith

lemma sum_digits_lt (Z : ℕ) (d : ℕ → ℕ) (hd : ∀ j, d j < Z) (k : ℕ) :
    ∑ j ∈ range k, d j * Z ^ j < Z ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ]
    have hdk : d k + 1 ≤ Z := hd k
    calc (∑ j ∈ range k, d j * Z ^ j) + d k * Z ^ k
        < Z ^ k + d k * Z ^ k := Nat.add_lt_add_right ih _
      _ = (d k + 1) * Z ^ k := by ring
      _ ≤ Z * Z ^ k := Nat.mul_le_mul_right _ hdk
      _ = Z ^ (k + 1) := (pow_succ' Z k).symm

lemma carrySeq_mod_eq (Z : ℕ) (hZ : 2 ≤ Z) (S : ℕ → ℕ) (M N : ℕ)
    (hsum : ∑ j ∈ range M, S j * Z ^ j = N) (k : ℕ) (hk : k < M) :
    (carrySeq Z S k + S k) % Z = (N / Z ^ k) % Z := by
  have hZpos : 0 < Z := by omega
  have hZkpos : 0 < Z ^ k := pow_pos hZpos k
  have hdecomp : N = (∑ j ∈ range k, S j * Z ^ j) +
      Z ^ k * (S k + Z * ∑ j ∈ Ico (k + 1) M, S j * Z ^ (j - (k + 1))) := by
    rw [← hsum]
    have hr : range M = range k ∪ Ico k M := by
      ext j; simp only [mem_range, mem_union, mem_Ico]; omega
    have hdisj : Disjoint (range k) (Ico k M) := by
      rw [disjoint_left]; intro j h1 h2; simp only [mem_range, mem_Ico] at h1 h2; omega
    rw [hr, sum_union hdisj]
    congr 1
    have hr2 : Ico k M = insert k (Ico (k + 1) M) := by
      ext j; simp only [mem_Ico, mem_insert]; omega
    have hnk : k ∉ Ico (k + 1) M := by simp
    rw [hr2, sum_insert hnk, mul_add, mul_comm (Z ^ k) (S k)]
    congr 1
    rw [← mul_assoc, mul_sum]
    apply sum_congr rfl
    intro j hj
    have hj1 : k + 1 ≤ j := (mem_Ico.mp hj).1
    have hpow : Z ^ j = Z ^ k * Z * Z ^ (j - (k + 1)) := by
      rw [← pow_succ, ← pow_add, show k + 1 + (j - (k + 1)) = j by omega]
    rw [hpow]; ring
  rw [carrySeq_sum Z S k] at hdecomp
  set low := ∑ j ∈ range k, ((carrySeq Z S j + S j) % Z) * Z ^ j
  have hlow : low < Z ^ k :=
    sum_digits_lt Z _ (fun j => Nat.mod_lt _ hZpos) k
  have hN : N = low + Z ^ k * (carrySeq Z S k + S k +
      Z * ∑ j ∈ Ico (k + 1) M, S j * Z ^ (j - (k + 1))) := by
    linarith
  have hdiv : N / Z ^ k = carrySeq Z S k + S k +
      Z * ∑ j ∈ Ico (k + 1) M, S j * Z ^ (j - (k + 1)) := by
    rw [hN, add_comm, Nat.mul_add_div hZkpos, Nat.div_eq_of_lt hlow, add_zero]
  rw [hdiv, Nat.add_mul_mod_self_left]

lemma two_pow_sub_one_digit (P n k : ℕ) (hP : 1 ≤ P) (hk : (k + 1) * P ≤ n) :
    ((2 ^ n - 1) / (2 ^ P) ^ k) % (2 ^ P) = 2 ^ P - 1 := by
  set Z := 2 ^ P
  have hZ : 2 ≤ Z := by
    have : 2 ^ 1 ≤ 2 ^ P := Nat.pow_le_pow_right (by omega) hP
    simpa using this
  have hZk : Z ^ k = 2 ^ (k * P) := by rw [← pow_mul, mul_comm]
  have hkP : k * P + P ≤ n := by linarith
  have h1 : 1 ≤ 2 ^ (n - k * P) := Nat.one_le_pow _ _ (by omega)
  have h2 : 2 ^ n = 2 ^ (k * P) * 2 ^ (n - k * P) := by
    rw [← pow_add, Nat.add_sub_of_le (by omega)]
  have hdiv : (2 ^ n - 1) / 2 ^ (k * P) = 2 ^ (n - k * P) - 1 := by
    have hpos : 0 < 2 ^ (k * P) := pow_pos (by omega) _
    have heq : 2 ^ n - 1 = (2 ^ (k * P) - 1) + 2 ^ (k * P) * (2 ^ (n - k * P) - 1) := by
      have : 2 ^ (k * P) * 2 ^ (n - k * P) =
          2 ^ (k * P) + 2 ^ (k * P) * (2 ^ (n - k * P) - 1) := by
        rw [← mul_one_add, Nat.add_sub_of_le h1]
      omega
    rw [heq, add_comm, Nat.mul_add_div hpos, Nat.div_eq_of_lt (by omega), add_zero]
  rw [hZk, hdiv]
  have hP2 : P ≤ n - k * P := by omega
  have h3 : 2 ^ (n - k * P) = Z * 2 ^ (n - k * P - P) := by
    change 2 ^ (n - k * P) = 2 ^ P * 2 ^ (n - k * P - P)
    rw [← pow_add, Nat.add_sub_of_le hP2]
  have h4 : 1 ≤ 2 ^ (n - k * P - P) := Nat.one_le_pow _ _ (by omega)
  have heq2 : 2 ^ (n - k * P) - 1 = (Z - 1) + Z * (2 ^ (n - k * P - P) - 1) := by
    have : Z * 2 ^ (n - k * P - P) = Z + Z * (2 ^ (n - k * P - P) - 1) := by
      rw [← mul_one_add, Nat.add_sub_of_le h4]
    omega
  rw [heq2, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]

lemma carrySeq_le (Z J : ℕ) (hZ : 1 ≤ Z) (S : ℕ → ℕ)
    (hS : ∀ k, S k ≤ J * (Z - 1)) (k : ℕ) : carrySeq Z S k ≤ J := by
  induction k with
  | zero => simp [carrySeq]
  | succ k ih =>
    change (carrySeq Z S k + S k) / Z ≤ J
    have h1 : carrySeq Z S k + S k ≤ J * Z := by
      have hSk := hS k
      have : J + J * (Z - 1) = J * Z := by
        calc J + J * (Z - 1) = J * (1 + (Z - 1)) := by ring
          _ = J * Z := by rw [Nat.add_sub_of_le hZ]
      omega
    exact Nat.div_le_of_le_mul (by linarith)

lemma carry_contradiction {Z D : ℕ} {S : ℕ → ℕ} {bL b0 bR : ℕ}
    (hZ : 2 ≤ Z)
    (hord : bL + 1 < b0 ∧ b0 < bR)
    (hc_lt : ∀ k, bL ≤ k → k ≤ bR → carrySeq Z S k < Z)
    (heq : ∀ k, bL ≤ k → k ≤ bR → carrySeq Z S k + S k = Z * carrySeq Z S (k + 1) + (Z - 1))
    (hge : ∀ k, bL ≤ k → k ≤ bR → D ≤ S k)
    (hL0 : S bL = D) (hL1 : S (bL + 1) = D) (hR0 : S bR = D)
    (h0 : D + 1 ≤ S b0) : False := by
  have uniq : ∀ k k', bL ≤ k → k ≤ bR → bL ≤ k' → k' ≤ bR → S k = D → S k' = D →
      carrySeq Z S k = carrySeq Z S k' := by
    intro k k' hk1 hk2 hk1' hk2' hSk hSk'
    have e1 := heq k hk1 hk2
    have e2 := heq k' hk1' hk2'
    rw [hSk] at e1; rw [hSk'] at e2
    have hlt1 := hc_lt k hk1 hk2
    have hlt2 := hc_lt k' hk1' hk2'
    have hmod1 : (carrySeq Z S k + D) % Z = Z - 1 := by
      rw [e1, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    have hmod2 : (carrySeq Z S k' + D) % Z = Z - 1 := by
      rw [e2, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    have hmod : carrySeq Z S k % Z = carrySeq Z S k' % Z := by
      have h1 : (carrySeq Z S k : ℤ) ≡ (carrySeq Z S k' : ℤ) [ZMOD (Z : ℤ)] := by
        rw [Int.ModEq]
        have hdiff : ((carrySeq Z S k : ℤ) + D - ((carrySeq Z S k' : ℤ) + D)) % (Z : ℤ) = 0 := by
          rw [Int.sub_emod, show ((carrySeq Z S k : ℤ) + D) % (Z : ℤ) = (Z - 1 : ℕ) by exact_mod_cast hmod1,
              show ((carrySeq Z S k' : ℤ) + D) % (Z : ℤ) = (Z - 1 : ℕ) by exact_mod_cast hmod2,
              sub_self, Int.zero_emod]
        have hsub : ((carrySeq Z S k : ℤ) - carrySeq Z S k') % (Z : ℤ) = 0 := by
          simpa using hdiff
        have hdv := Int.dvd_of_emod_eq_zero hsub
        exact (Int.modEq_iff_dvd.mpr (by simpa using hdv)).symm
      have : (carrySeq Z S k : ℤ) % (Z : ℤ) = (carrySeq Z S k' : ℤ) % (Z : ℤ) := h1
      exact_mod_cast this
    rw [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at hmod
    exact hmod
  set u := carrySeq Z S (bL + 1)
  have huL : carrySeq Z S bL = u := uniq bL (bL + 1) le_rfl (by omega) (by omega) (by omega) hL0 hL1
  have huR : carrySeq Z S bR = u := uniq bR (bL + 1) (by omega) le_rfl (by omega) (by omega) hR0 hL1
  have huEq : u + D = Z * u + (Z - 1) := by
    have e := heq bL le_rfl (by omega)
    rw [huL, hL0] at e
    exact e
  have hstep : ∀ k, bL + 1 ≤ k → k ≤ bR → u ≤ carrySeq Z S k → u ≤ carrySeq Z S (k + 1) := by
    intro k hk1 hk2 hgeu
    have e := heq k (by omega) hk2
    have hSk := hge k (by omega) hk2
    have : Z * u + (Z - 1) ≤ Z * carrySeq Z S (k + 1) + (Z - 1) := by omega
    nlinarith
  have hstrict : ∀ k, bL + 1 ≤ k → k ≤ bR →
      (u + 1 ≤ carrySeq Z S k ∨ (u ≤ carrySeq Z S k ∧ D + 1 ≤ S k)) →
      u + 1 ≤ carrySeq Z S (k + 1) := by
    intro k hk1 hk2 hcond
    have e := heq k (by omega) hk2
    have hSk := hge k (by omega) hk2
    have : Z * u + (Z - 1) + 1 ≤ Z * carrySeq Z S (k + 1) + (Z - 1) := by
      rcases hcond with h | ⟨h1, h2⟩ <;> omega
    nlinarith
  have hge_b0 : ∀ d, bL + 1 + d ≤ b0 → u ≤ carrySeq Z S (bL + 1 + d) := by
    intro d
    induction d with
    | zero => intro _; simp [u]
    | succ d ih =>
      intro hd
      rw [show bL + 1 + (d + 1) = (bL + 1 + d) + 1 by omega]
      exact hstep _ (by omega) (by omega) (ih (by omega))
  have hb0 : u ≤ carrySeq Z S b0 := by
    have := hge_b0 (b0 - (bL + 1)) (by omega)
    rwa [show bL + 1 + (b0 - (bL + 1)) = b0 by omega] at this
  have hb01 : u + 1 ≤ carrySeq Z S (b0 + 1) :=
    hstrict b0 (by omega) (by omega) (Or.inr ⟨hb0, h0⟩)
  have hge_bR : ∀ d, b0 + 1 + d ≤ bR → u + 1 ≤ carrySeq Z S (b0 + 1 + d) := by
    intro d
    induction d with
    | zero => intro _; simpa using hb01
    | succ d ih =>
      intro hd
      rw [show b0 + 1 + (d + 1) = (b0 + 1 + d) + 1 by omega]
      exact hstrict _ (by omega) (by omega) (Or.inl (ih (by omega)))
  have hbR : u + 1 ≤ carrySeq Z S bR := by
    have := hge_bR (bR - (b0 + 1)) (by omega)
    rwa [show b0 + 1 + (bR - (b0 + 1)) = bR by omega] at this
  omega

end BaseZCarry

section WindowShrink

variable {ι S : Type} [Fintype ι] [DecidableEq S]

/-- `π₀` 在 `[lo, hi)` 内部的交替下标（`k ∈ [lo, hi - 1)`）。 -/
def altSet (I : ι → Finset S) (run : ℕ → S) (π₀ : ι) (lo hi : ℕ) : Finset ℕ :=
  (Ico lo (hi - 1)).filter (fun k => ¬ ((run k ∈ I π₀) ↔ (run (k + 1) ∈ I π₀)))

/-- 在 `[lo, hi)` 全取的路径集合。 -/
def fullSet (I : ι → Finset S) (run : ℕ → S) (lo hi : ℕ) : Finset ι :=
  Finset.univ.filter (fun π => ∀ k ∈ Ico lo hi, run k ∈ I π)

lemma mem_fullSet {I : ι → Finset S} {run : ℕ → S} {lo hi : ℕ} {π : ι} :
    π ∈ fullSet I run lo hi ↔ ∀ k, lo ≤ k → k < hi → run k ∈ I π := by
  simp [fullSet, mem_Ico]

lemma fullSet_anti (I : ι → Finset S) (run : ℕ → S) {lo lo' hi hi' : ℕ}
    (hlo : lo ≤ lo') (hhi : hi' ≤ hi) :
    fullSet I run lo hi ⊆ fullSet I run lo' hi' := by
  intro π hπ
  rw [mem_fullSet] at hπ ⊢
  intro k hk1 hk2
  exact hπ k (by omega) (by omega)

lemma not_mem_fullSet_of_alt (I : ι → Finset S) (run : ℕ → S) (π₀ : ι) {lo hi : ℕ}
    (h : 1 ≤ (altSet I run π₀ lo hi).card) : π₀ ∉ fullSet I run lo hi := by
  intro hm
  rw [mem_fullSet] at hm
  obtain ⟨k, hk⟩ := card_pos.mp (by omega : 0 < (altSet I run π₀ lo hi).card)
  simp only [altSet, mem_filter, mem_Ico] at hk
  have h1 : run k ∈ I π₀ := hm k hk.1.1 (by omega)
  have h2 : run (k + 1) ∈ I π₀ := hm (k + 1) (by omega) (by omega)
  exact hk.2 (iff_of_true h1 h2)

omit [Fintype ι] in
lemma split_altSet (I : ι → Finset S) (run : ℕ → S) (π₀ : ι) {lo hi : ℕ}
    (hh : 4 ≤ (altSet I run π₀ lo hi).card) :
    ∃ mid, lo < mid ∧ mid < hi ∧
      (altSet I run π₀ lo hi).card / 2 - 1 ≤ (altSet I run π₀ lo mid).card ∧
      (altSet I run π₀ lo hi).card / 2 ≤ (altSet I run π₀ mid hi).card := by
  set A := altSet I run π₀ lo hi
  set h := A.card
  set m := h / 2
  have hm : m < A.card := by omega
  have hm1 : 1 ≤ m := by omega
  set e := A.orderEmbOfFin rfl
  have he_mem : ∀ j : Fin A.card, e j ∈ A := fun j => orderEmbOfFin_mem A rfl j
  set mid := e ⟨m, hm⟩
  have hmidA : mid ∈ A := he_mem ⟨m, hm⟩
  have hmid_lo : lo < mid := by
    have h0A : e ⟨0, by omega⟩ ∈ A := he_mem ⟨0, by omega⟩
    have h0lo : lo ≤ e ⟨0, by omega⟩ := (mem_Ico.mp (mem_filter.mp h0A).1).1
    have hlt : e ⟨0, by omega⟩ < mid := e.strictMono (by show (0 : ℕ) < m; omega)
    omega
  have hmid_hi : mid < hi := by
    have h1 := (mem_Ico.mp (mem_filter.mp hmidA).1).2
    omega
  refine ⟨mid, hmid_lo, hmid_hi, ?_, ?_⟩
  · have hlt_card : (A.filter (· < mid)).card = m := by
      have hbi : A.filter (· < mid) = (range m).image (fun i => if hi' : i < h then e ⟨i, hi'⟩ else 0) := by
        ext x
        simp only [mem_filter, mem_image, mem_range]
        constructor
        · rintro ⟨hxA, hxlt⟩
          obtain ⟨⟨i, hi'⟩, rfl⟩ := (range_orderEmbOfFin A rfl ▸ hxA : x ∈ Set.range e)
          have hi'' : i < h := hi'
          refine ⟨i, ?_, by simp only [hi'', ↓reduceDIte]; rfl⟩
          by_contra hge
          have : mid ≤ e ⟨i, hi'⟩ := e.monotone (by show m ≤ i; omega)
          change e ⟨i, hi'⟩ < mid at hxlt
          omega
        · rintro ⟨i, him, rfl⟩
          have hi' : i < h := by omega
          simp only [hi', ↓reduceDIte]
          exact ⟨he_mem ⟨i, hi'⟩, e.strictMono (by show i < m; omega)⟩
      rw [hbi, card_image_of_injOn, card_range]
      intro a ha b hb heq
      have ha' : a < h := by have := mem_range.mp ha; omega
      have hb' : b < h := by have := mem_range.mp hb; omega
      simp only [ha', hb', ↓reduceDIte] at heq
      exact Fin.mk.inj (e.injective heq)
    have hsub : A.filter (· < mid) ⊆ altSet I run π₀ lo mid ∪ {mid - 1} := by
      intro k hk
      rw [mem_filter] at hk
      rw [mem_union, mem_singleton]
      by_cases hkm : k = mid - 1
      · exact Or.inr hkm
      · left
        simp only [altSet, mem_filter, mem_Ico]
        have hkA := mem_filter.mp hk.1
        have hkIco := mem_Ico.mp hkA.1
        exact ⟨⟨hkIco.1, by omega⟩, hkA.2⟩
    have hc1 := card_le_card hsub
    have hc2 := card_union_le (altSet I run π₀ lo mid) {mid - 1}
    rw [hlt_card] at hc1
    rw [card_singleton] at hc2
    omega
  · have hge_card : (A.filter (mid ≤ ·)).card = h - m := by
      have hbi : A.filter (mid ≤ ·) = (Ico m h).image (fun i => if hi' : i < h then e ⟨i, hi'⟩ else 0) := by
        ext x
        simp only [mem_filter, mem_image, mem_Ico]
        constructor
        · rintro ⟨hxA, hxge⟩
          obtain ⟨⟨i, hi'⟩, rfl⟩ := (range_orderEmbOfFin A rfl ▸ hxA : x ∈ Set.range e)
          have hi'' : i < h := hi'
          refine ⟨i, ⟨?_, hi''⟩, by simp only [hi'', ↓reduceDIte]; rfl⟩
          by_contra hlt
          have : e ⟨i, hi'⟩ < mid := e.strictMono (by show i < m; omega)
          change mid ≤ e ⟨i, hi'⟩ at hxge
          omega
        · rintro ⟨i, ⟨him, hi'⟩, rfl⟩
          simp only [hi', ↓reduceDIte]
          exact ⟨he_mem ⟨i, hi'⟩, e.monotone (by show m ≤ i; omega)⟩
      rw [hbi, card_image_of_injOn, Nat.card_Ico]
      intro a ha b hb heq
      have ha' : a < h := (mem_Ico.mp ha).2
      have hb' : b < h := (mem_Ico.mp hb).2
      simp only [ha', hb', ↓reduceDIte] at heq
      exact Fin.mk.inj (e.injective heq)
    have hsub : A.filter (mid ≤ ·) ⊆ altSet I run π₀ mid hi := by
      intro k hk
      rw [mem_filter] at hk
      simp only [altSet, mem_filter, mem_Ico]
      have hkA := mem_filter.mp hk.1
      have hkIco := mem_Ico.mp hkA.1
      exact ⟨⟨hk.2, hkIco.2⟩, hkA.2⟩
    have hc := card_le_card hsub
    rw [hge_card] at hc
    omega

omit [Fintype ι] in
lemma shrink_one_step (I : ι → Finset S) (run : ℕ → S) (π₀ : ι) {lo mid P0 : ℕ}
    (hlo : 1 ≤ lo) (hlomid : lo < mid) (_hP0 : 1 ≤ P0)
    {π : ι} (hM : ((Ico lo mid).filter (fun k => run k ∉ I π)).card < P0) :
    ∃ a b, lo ≤ a ∧ b ≤ mid ∧
      (∀ k, a ≤ k → k < b → run k ∈ I π) ∧
      (altSet I run π₀ lo mid).card ≤ 2 * P0 + P0 * (altSet I run π₀ a b).card := by
  set M := (Ico lo mid).filter (fun k => run k ∉ I π)
  set r := M.card
  set e := M.orderEmbOfFin rfl
  have he_mem : ∀ j : Fin r, e j ∈ M := fun j => orderEmbOfFin_mem M rfl j
  let a : ℕ → ℕ := fun i => if h : i = 0 then lo else if h' : i - 1 < r then e ⟨i - 1, h'⟩ + 1 else mid
  let b : ℕ → ℕ := fun i => if h : i < r then e ⟨i, h⟩ else mid
  have ha_ge : ∀ i, i < r + 1 → lo ≤ a i := by
    intro i hi
    dsimp [a]
    split_ifs with h0 h'
    · exact le_rfl
    · have hm : e ⟨i - 1, h'⟩ ∈ M := he_mem ⟨i - 1, h'⟩
      have := (mem_Ico.mp (mem_filter.mp hm).1).1
      omega
    · omega
  have hb_le : ∀ i, i < r + 1 → b i ≤ mid := by
    intro i hi
    dsimp [b]
    split_ifs with h'
    · have hm : e ⟨i, h'⟩ ∈ M := he_mem ⟨i, h'⟩
      have := (mem_Ico.mp (mem_filter.mp hm).1).2
      omega
    · exact le_rfl
  have hfree : ∀ i, i < r + 1 → ∀ k, a i ≤ k → k < b i → run k ∈ I π := by
    intro i hi k hk1 hk2
    by_contra hnot
    have hkM : k ∈ M := mem_filter.mpr ⟨mem_Ico.mpr ⟨le_trans (ha_ge i hi) hk1, lt_of_lt_of_le hk2 (hb_le i hi)⟩, hnot⟩
    obtain ⟨⟨j, hjr⟩, hjk⟩ := (range_orderEmbOfFin M rfl ▸ hkM : k ∈ Set.range e)
    have hjk' : e ⟨j, hjr⟩ = k := hjk
    by_cases hji : j < i
    · have hi0 : i ≠ 0 := by omega
      have hi1 : i - 1 < r := by omega
      have hai : a i = e ⟨i - 1, hi1⟩ + 1 := by simp [a, hi0, hi1]
      have hle : e ⟨j, hjr⟩ ≤ e ⟨i - 1, hi1⟩ := e.monotone (by show j ≤ i - 1; omega)
      omega
    · have hir : i < r := by omega
      have hbi : b i = e ⟨i, hir⟩ := by simp [b, hir]
      have hle : e ⟨i, hir⟩ ≤ e ⟨j, hjr⟩ := e.monotone (by show i ≤ j; omega)
      omega
  have hcov : altSet I run π₀ lo mid ⊆
      M ∪ M.image (· - 1) ∪ (range (r + 1)).biUnion (fun i => altSet I run π₀ (a i) (b i)) := by
    intro k hk
    rw [mem_union, mem_union]
    by_cases hkM : k ∈ M
    · exact Or.inl (Or.inl hkM)
    by_cases hk1M : k + 1 ∈ M
    · left; right
      exact mem_image.mpr ⟨k + 1, hk1M, by omega⟩
    right
    rw [mem_biUnion]
    set i := (M.filter (· < k)).card
    have hir1 : i < r + 1 := by
      have : i ≤ M.card := card_filter_le _ _
      omega
    refine ⟨i, mem_range.mpr hir1, ?_⟩
    have hkA := mem_filter.mp hk
    have hkIco := mem_Ico.mp hkA.1
    have hlt_iff : ∀ (j : ℕ) (hjr : j < r), e ⟨j, hjr⟩ < k ↔ j < i := by
      intro j hjr
      constructor
      · intro hjk
        have hsub : (range (j + 1)).image (fun t => if ht : t < r then e ⟨t, ht⟩ else 0) ⊆ M.filter (· < k) := by
          intro x hx
          obtain ⟨t, ht, rfl⟩ := mem_image.mp hx
          have htj : t ≤ j := by have := mem_range.mp ht; omega
          have htr : t < r := by omega
          simp only [htr, ↓reduceDIte]
          rw [mem_filter]
          refine ⟨he_mem ⟨t, htr⟩, ?_⟩
          have : e ⟨t, htr⟩ ≤ e ⟨j, hjr⟩ := e.monotone (by show t ≤ j; omega)
          omega
        have hc := card_le_card hsub
        rw [card_image_of_injOn, card_range] at hc
        · omega
        · intro u hu v hv heq
          have hu' : u < r := by have := mem_range.mp hu; omega
          have hv' : v < r := by have := mem_range.mp hv; omega
          simp only [hu', hv', ↓reduceDIte] at heq
          exact Fin.mk.inj (e.injective heq)
      · intro hji
        by_contra hge
        have hsub : M.filter (· < k) ⊆ (range j).image (fun t => if ht : t < r then e ⟨t, ht⟩ else 0) := by
          intro x hx
          rw [mem_filter] at hx
          obtain ⟨⟨t, htr⟩, htx⟩ := (range_orderEmbOfFin M rfl ▸ hx.1 : x ∈ Set.range e)
          have htx' : e ⟨t, htr⟩ = x := htx
          have htr' : t < r := htr
          rw [mem_image]
          refine ⟨t, mem_range.mpr ?_, by simp only [htr', ↓reduceDIte, htx']⟩
          by_contra htj
          have : e ⟨j, hjr⟩ ≤ e ⟨t, htr⟩ := e.monotone (by show j ≤ t; omega)
          have : e ⟨t, htr⟩ < k := htx'.symm ▸ hx.2
          omega
        have hc := le_trans (card_le_card hsub)
          (card_image_le (s := range j) (f := fun t => if ht : t < r then e ⟨t, ht⟩ else 0))
        rw [card_range] at hc
        omega
    have hak : a i ≤ k := by
      dsimp [a]
      split_ifs with h0 h1
      · exact hkIco.1
      · have := (hlt_iff (i - 1) h1).mpr (by omega)
        omega
      · omega
    have hkb : k < b i - 1 := by
      dsimp [b]
      split_ifs with h1
      · have hnotlt : ¬ (e ⟨i, h1⟩ < k) := by
          intro h; have := (hlt_iff i h1).mp h; omega
        have hne0 : e ⟨i, h1⟩ ≠ k := fun heq => hkM (heq ▸ he_mem ⟨i, h1⟩)
        have hne1 : e ⟨i, h1⟩ ≠ k + 1 := fun heq => hk1M (heq ▸ he_mem ⟨i, h1⟩)
        omega
      · exact hkIco.2
    exact mem_filter.mpr ⟨mem_Ico.mpr ⟨hak, hkb⟩, hkA.2⟩
  have hc0 := card_le_card hcov
  have hc1 := card_union_le (M ∪ M.image (· - 1))
    ((range (r + 1)).biUnion (fun i => altSet I run π₀ (a i) (b i)))
  have hc2 := card_union_le M (M.image (· - 1))
  have hc3 := card_image_le (s := M) (f := (· - 1))
  have hc4 := card_biUnion_le (s := range (r + 1)) (t := fun i => altSet I run π₀ (a i) (b i))
  have hne : (range (r + 1)).Nonempty := ⟨0, mem_range.mpr (by omega)⟩
  obtain ⟨i, hi, hmax⟩ := (range (r + 1)).exists_max_image
    (fun i => (altSet I run π₀ (a i) (b i)).card) hne
  have hsum_le : ∑ j ∈ range (r + 1), (altSet I run π₀ (a j) (b j)).card ≤
      (r + 1) * (altSet I run π₀ (a i) (b i)).card := by
    calc ∑ j ∈ range (r + 1), (altSet I run π₀ (a j) (b j)).card
        ≤ ∑ _j ∈ range (r + 1), (altSet I run π₀ (a i) (b i)).card :=
          sum_le_sum (fun j hj => hmax j hj)
      _ = (r + 1) * (altSet I run π₀ (a i) (b i)).card := by rw [sum_const, card_range, smul_eq_mul]
  have hir1 : i < r + 1 := mem_range.mp hi
  have hrP0 : r + 1 ≤ P0 := hM
  have hmul : (r + 1) * (altSet I run π₀ (a i) (b i)).card ≤
      P0 * (altSet I run π₀ (a i) (b i)).card := Nat.mul_le_mul_right _ hrP0
  refine ⟨a i, b i, ha_ge i hir1, hb_le i hir1, hfree i hir1, ?_⟩
  omega

lemma shrink_window (I : ι → Finset S) (run : ℕ → S) (π₀ : ι) (L : ℕ)
    (lo hi : ℕ) (hlo : 1000 * (Fintype.card ι + 1) ≤ lo) (hhi : hi ≤ L)
    (halt : (10 * (1000 * (Fintype.card ι + 1))) ^
      (Fintype.card ι + 2 - (fullSet I run lo hi).card) ≤ (altSet I run π₀ lo hi).card) :
    ∃ lo' mid hi', 1000 * (Fintype.card ι + 1) ≤ lo' ∧ lo' < mid ∧ mid < hi' ∧ hi' ≤ L ∧
      (∀ π, π ∉ fullSet I run lo' hi' →
        1000 * (Fintype.card ι + 1) ≤ ((Ico lo' mid).filter (fun k => run k ∉ I π)).card) ∧
      2 * (1000 * (Fintype.card ι + 1)) ≤ (altSet I run π₀ mid hi').card ∧
      1 ≤ (altSet I run π₀ lo' hi').card := by
  set J := Fintype.card ι
  set P0 := 1000 * (J + 1)
  have hP0 : 1000 ≤ P0 := by dsimp [P0]; omega
  induction hk : J - (fullSet I run lo hi).card using Nat.strong_induction_on generalizing lo hi with
  | _ d ih =>
    have halt1 : 1 ≤ (altSet I run π₀ lo hi).card := by
      have : 1 ≤ (10 * P0) ^ (J + 2 - (fullSet I run lo hi).card) := Nat.one_le_pow _ _ (by omega)
      omega
    have hnotfull0 : π₀ ∉ fullSet I run lo hi := not_mem_fullSet_of_alt I run π₀ halt1
    have hcard_lt : (fullSet I run lo hi).card < J := by
      have hss : fullSet I run lo hi ⊂ Finset.univ := by
        rw [ssubset_iff_subset_ne]
        refine ⟨subset_univ _, fun h => hnotfull0 (h ▸ mem_univ π₀)⟩
      exact card_lt_card hss
    have hpow_ge : 10 * P0 ≤ (altSet I run π₀ lo hi).card := by
      have h1 : (10 * P0) ^ 1 ≤ (10 * P0) ^ (J + 2 - (fullSet I run lo hi).card) :=
        Nat.pow_le_pow_right (by omega) (by omega)
      simp at h1; omega
    obtain ⟨mid, hlomid, hmidhi, hbot, htop⟩ :=
      split_altSet I run π₀ (lo := lo) (hi := hi) (by omega)
    by_cases hgood : ∀ π, π ∉ fullSet I run lo hi →
        P0 ≤ ((Ico lo mid).filter (fun k => run k ∉ I π)).card
    · refine ⟨lo, mid, hi, hlo, hlomid, hmidhi, hhi, hgood, ?_, halt1⟩
      have h5 : 5 * P0 ≤ (altSet I run π₀ lo hi).card / 2 :=
        (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr (by linarith)
      linarith
    · have hex : ∃ π, π ∉ fullSet I run lo hi ∧
          ((Ico lo mid).filter (fun k => run k ∉ I π)).card < P0 := by
        by_contra hall
        apply hgood
        intro π hπ
        by_contra hlt
        exact hall ⟨π, hπ, Nat.lt_of_not_le hlt⟩
      obtain ⟨π, hπnot, hM⟩ := hex
      obtain ⟨a, b, hloa, hbmid, hfree, hbound⟩ :=
        shrink_one_step I run π₀ (by omega) hlomid (by omega) hM
      have hsub : fullSet I run lo hi ⊆ fullSet I run a b :=
        fullSet_anti I run hloa (by omega)
      have hπin : π ∈ fullSet I run a b := mem_fullSet.mpr hfree
      have hcard_inc : (fullSet I run lo hi).card + 1 ≤ (fullSet I run a b).card := by
        have hss : fullSet I run lo hi ⊂ fullSet I run a b :=
          Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun h => hπnot (h ▸ hπin)⟩
        exact card_lt_card hss
      set e := J + 2 - (fullSet I run lo hi).card
      have he1 : e - 1 + 1 = e := by omega
      have hprev : (10 * P0) ^ (e - 1) ≤ (altSet I run π₀ a b).card := by
        set X := (10 * P0) ^ (e - 1)
        have hstep1 : 10 * P0 * X ≤ (altSet I run π₀ lo hi).card := by
          dsimp [X]; rw [mul_comm, ← pow_succ, he1]; exact halt
        have hge1 : 1 ≤ X := Nat.one_le_pow _ _ (by omega)
        have h10 : 10 * P0 * X = 2 * (5 * P0 * X) := by ring
        have h5 : 5 * P0 * X = 4 * P0 * X + P0 * X := by ring
        have hdiv : 5 * P0 * X ≤ (altSet I run π₀ lo hi).card / 2 :=
          (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr (by linarith)
        have hbot' : (altSet I run π₀ lo hi).card / 2 ≤ (altSet I run π₀ lo mid).card + 1 :=
          Nat.sub_le_iff_le_add.mp hbot
        have h4 : 4 * P0 ≤ 4 * P0 * X := by nlinarith
        have h2 : P0 * X ≤ P0 * (altSet I run π₀ a b).card := by linarith
        exact Nat.le_of_mul_le_mul_left h2 (by omega)
      have hpow_ab : (10 * P0) ^ (J + 2 - (fullSet I run a b).card) ≤ (altSet I run π₀ a b).card := by
        have hle : J + 2 - (fullSet I run a b).card ≤ e - 1 := by omega
        exact le_trans (Nat.pow_le_pow_right (by omega) hle) hprev
      exact ih (J - (fullSet I run a b).card) (by omega) a b (by omega) (by omega) hpow_ab rfl

omit [Fintype ι] in
lemma card_take_ge_half_alt (I : ι → Finset S) (run : ℕ → S) (π₀ : ι) (mid hi : ℕ) :
    (altSet I run π₀ mid hi).card ≤ 2 * ((Ico mid hi).filter (fun k => run k ∈ I π₀)).card := by
  set A := altSet I run π₀ mid hi
  set T := (Ico mid hi).filter (fun k => run k ∈ I π₀)
  have hsub : A ⊆ T ∪ T.image (· - 1) := by
    intro k hk
    simp only [A, altSet, mem_filter, mem_Ico] at hk
    rw [mem_union, mem_image]
    by_cases h1 : run k ∈ I π₀
    · left; exact mem_filter.mpr ⟨mem_Ico.mpr ⟨hk.1.1, by omega⟩, h1⟩
    · right
      have h2 : run (k + 1) ∈ I π₀ := by
        by_contra h2; exact hk.2 (iff_of_false h1 h2)
      exact ⟨k + 1, mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega, by omega⟩, h2⟩, by omega⟩
  have h1 := card_le_card hsub
  have h2 := card_union_le T (T.image (· - 1))
  have h3 := card_image_le (s := T) (f := (· - 1))
  omega

end WindowShrink

section BlockAnalysis

variable {ι S : Type} [Fintype ι] [DecidableEq S]

/-- 一条路径的 1-位集合。 -/
def pathBits (a : ι → ℕ) (I : ι → Finset S) (w : S → ℕ) (π : ι) : Finset ℕ :=
  (I π).powerset.image (fun T => a π + ∑ s ∈ T, w s)

/-- 基 `2^P` 的第 `k` 位数字。 -/
def pathDigit (a : ι → ℕ) (I : ι → Finset S) (w : S → ℕ) (P : ℕ) (π : ι) (k : ℕ) : ℕ :=
  ∑ x ∈ (pathBits a I w π).filter (fun x => x / P = k), 2 ^ (x % P)

omit [Fintype ι] [DecidableEq S] in
lemma pathDigit_lt (a : ι → ℕ) (I : ι → Finset S) (w : S → ℕ) {P : ℕ} (hP : 1 ≤ P) (π : ι) (k : ℕ) :
    pathDigit a I w P π k < 2 ^ P := by
  dsimp [pathDigit]
  have hsub : ((pathBits a I w π).filter (fun x => x / P = k)).image (· % P) ⊆ range P := by
    intro r hr
    obtain ⟨x, -, rfl⟩ := mem_image.mp hr
    exact mem_range.mpr (Nat.mod_lt x hP)
  have hinj : Set.InjOn (· % P) (((pathBits a I w π).filter (fun x => x / P = k)) : Set ℕ) := by
    intro x hx y hy heq
    have hx' := (mem_filter.mp hx).2
    have hy' := (mem_filter.mp hy).2
    have h1 := Nat.div_add_mod x P
    have h2 := Nat.div_add_mod y P
    rw [hx'] at h1; rw [hy'] at h2
    have heq' : x % P = y % P := heq
    omega
  calc ∑ x ∈ (pathBits a I w π).filter (fun x => x / P = k), 2 ^ (x % P)
      = ∑ r ∈ ((pathBits a I w π).filter (fun x => x / P = k)).image (· % P), 2 ^ r :=
        (sum_image hinj).symm
    _ ≤ ∑ r ∈ range P, 2 ^ r := sum_le_sum_of_subset hsub
    _ = 2 ^ P - 1 := sum_two_pow_range P
    _ < 2 ^ P := by have : 1 ≤ 2 ^ P := Nat.one_le_pow _ _ (by omega); omega

omit [Fintype ι] in
lemma val_eq_sum_pathDigit (a : ι → ℕ) (I : ι → Finset S) (w : S → ℕ)
    (hw1 : ∀ s, 1 ≤ w s) (hw2 : ∀ s s', s ≠ s' → 2 * w s ≤ w s' ∨ 2 * w s' ≤ w s)
    {P M : ℕ} (π : ι) (hlt : ∀ x ∈ pathBits a I w π, x / P < M) :
    2 ^ a π * ∏ s ∈ I π, (2 ^ w s + 1) = ∑ k ∈ range M, pathDigit a I w P π k * (2 ^ P) ^ k := by
  have hval_bits : 2 ^ a π * ∏ s ∈ I π, (2 ^ w s + 1) = ∑ x ∈ pathBits a I w π, 2 ^ x := by
    dsimp [pathBits]
    rw [prod_two_pow_add_one, mul_sum, sum_image]
    · apply sum_congr rfl; intro T _; rw [pow_add]
    · intro T₁ _ T₂ _ heq
      exact sum_inj hw1 hw2 (Nat.add_left_cancel heq)
  rw [hval_bits]
  have hpart : pathBits a I w π =
      (range M).biUnion (fun k => (pathBits a I w π).filter (fun x => x / P = k)) := by
    ext x
    simp only [mem_biUnion, mem_range, mem_filter]
    exact ⟨fun hx => ⟨x / P, hlt x hx, hx, rfl⟩, fun ⟨_, _, hx, _⟩ => hx⟩
  have hdisj : Set.PairwiseDisjoint (range M : Set ℕ)
      (fun k => (pathBits a I w π).filter (fun x => x / P = k)) := by
    intro k₁ _ k₂ _ hne
    change Disjoint _ _
    rw [disjoint_left]
    intro x h1 h2
    rw [mem_filter] at h1 h2; exact hne (h1.2.symm.trans h2.2)
  conv_lhs => rw [hpart]
  rw [sum_biUnion hdisj]
  apply sum_congr rfl
  intro k _
  dsimp [pathDigit]
  rw [sum_mul]
  apply sum_congr rfl
  intro x hx
  have hxk := (mem_filter.mp hx).2
  have hx_eq : x = x % P + P * k := by
    have := Nat.div_add_mod x P; rw [hxk] at this; omega
  rw [← pow_mul, ← pow_add, ← hx_eq]

/-- 全取路径在带内部或带外部的基 `2^P` 数字。 -/
lemma full_pathDigit_eq {a : ι → ℕ} {I : ι → Finset S} {w : S → ℕ}
    (hw1 : ∀ s, 1 ≤ w s) (hw2 : ∀ s s', s ≠ s' → 2 * w s ≤ w s' ∨ 2 * w s' ≤ w s)
    {L : ℕ} {run : ℕ → S} (hrun : ∀ k, k + 1 < L → w (run (k + 1)) = 2 * w (run k))
    {lo hi : ℕ} (hlohi : lo < hi) (hhiL : hi ≤ L)
    {π : ι} (hπFull : π ∈ fullSet I run lo hi) (b : ℕ) :
    let P := w (run lo)
    let Q := 2 * w (run (hi - 1))
    let I_lo := (I π).filter (fun s => w s < P)
    let I_hi := (I π).filter (fun s => Q ≤ w s)
    let LowSet := I_lo.powerset.image (fun T => ∑ s ∈ T, w s)
    (∀ T ∈ I_hi.powerset,
      (a π + ∑ s ∈ T, w s) + P ≤ b * P ∧ (b + 1) * P ≤ (a π + ∑ s ∈ T, w s) + Q →
      pathDigit a I w P π b = ∑ r ∈ LowSet, 2 ^ (((a π + ∑ s ∈ T, w s) % P + r) % P)) ∧
    ((∀ T ∈ I_hi.powerset,
      (a π + ∑ s ∈ T, w s) + Q ≤ b * P ∨ (b + 1) * P ≤ a π + ∑ s ∈ T, w s) →
      pathDigit a I w P π b = 0) := by
  intro P Q I_lo I_hi LowSet
  have hP_pos : 1 ≤ P := hw1 _
  have hQ_eq : Q = 2 ^ (hi - lo) * P := by
    have := run_pow hrun (lo := lo) (d := hi - 1 - lo) (by omega)
    rw [show lo + (hi - 1 - lo) = hi - 1 by omega] at this
    dsimp [Q]; rw [this, ← mul_assoc, ← pow_succ', show hi - 1 - lo + 1 = hi - lo by omega]
  have hLow_lt : ∀ r ∈ LowSet, r < P := by
    intro r hr
    obtain ⟨T, hT, rfl⟩ := mem_image.mp hr
    apply sum_lt_of_two_mul_le hw2 T P hP_pos
    intro s hs
    have hsP : w s < P := (mem_filter.mp (mem_powerset.mp hT hs)).2
    have hne : s ≠ run lo := fun h => by rw [h] at hsP; exact lt_irrefl _ hsP
    rcases hw2 s (run lo) hne with h | h
    · exact h
    · omega
  have hImid : (I π).filter (fun s => P ≤ w s ∧ w s < Q) = (Ico lo hi).image run := by
    ext s
    simp only [mem_filter, mem_image, mem_Ico]
    constructor
    · rintro ⟨_, h1, h2⟩
      obtain ⟨k, hk1, hk2, rfl⟩ := mem_run_of_between hw2 hrun hlohi hhiL h1 h2
      exact ⟨k, ⟨hk1, hk2⟩, rfl⟩
    · rintro ⟨k, ⟨hk1, hk2⟩, rfl⟩
      have hkIn : run k ∈ I π := mem_fullSet.mp hπFull k hk1 hk2
      have hwk : w (run k) = 2 ^ (k - lo) * P := by
        have := run_pow hrun (lo := lo) (d := k - lo) (by omega)
        rwa [show lo + (k - lo) = k by omega] at this
      refine ⟨hkIn, ?_, ?_⟩
      · have : 1 ≤ 2 ^ (k - lo) := Nat.one_le_pow _ _ (by omega)
        rw [hwk]; nlinarith
      · rw [hwk, hQ_eq]
        have : 2 ^ (k - lo) < 2 ^ (hi - lo) := Nat.pow_lt_pow_right (by omega) (by omega)
        nlinarith
  have hbits_decomp : ∀ x ∈ pathBits a I w π,
      ∃ T_hi ∈ I_hi.powerset, ∃ m < 2 ^ (hi - lo), ∃ r ∈ LowSet,
        x = (a π + ∑ s ∈ T_hi, w s) + m * P + r := by
    intro x hx
    obtain ⟨T, hT, rfl⟩ := mem_image.mp hx
    have hTI : T ⊆ I π := mem_powerset.mp hT
    set T_hi := T.filter (fun s => Q ≤ w s)
    set T_mid := T.filter (fun s => P ≤ w s ∧ w s < Q)
    set T_lo := T.filter (fun s => w s < P)
    have hpart : T = T_hi ∪ (T_mid ∪ T_lo) := by
      ext s; simp only [T_hi, T_mid, T_lo, mem_union, mem_filter]
      constructor
      · intro hs; by_cases h1 : Q ≤ w s
        · exact Or.inl ⟨hs, h1⟩
        · by_cases h2 : P ≤ w s
          · exact Or.inr (Or.inl ⟨hs, h2, by omega⟩)
          · exact Or.inr (Or.inr ⟨hs, by omega⟩)
      · rintro (⟨hs, _⟩ | ⟨hs, _⟩ | ⟨hs, _⟩) <;> exact hs
    have hd1 : Disjoint T_hi (T_mid ∪ T_lo) := by
      rw [disjoint_left]; intro s h1 h2
      simp only [T_hi, T_mid, T_lo, mem_union, mem_filter] at h1 h2
      have hPQ : P ≤ Q := by
        rw [hQ_eq]; have : 1 ≤ 2 ^ (hi - lo) := Nat.one_le_pow _ _ (by omega); nlinarith
      rcases h2 with ⟨_, _, h⟩ | ⟨_, h⟩ <;> omega
    have hd2 : Disjoint T_mid T_lo := by
      rw [disjoint_left]; intro s h1 h2
      simp only [T_mid, T_lo, mem_filter] at h1 h2; omega
    have hsumT : ∑ s ∈ T, w s = ∑ s ∈ T_hi, w s + ∑ s ∈ T_mid, w s + ∑ s ∈ T_lo, w s := by
      conv_lhs => rw [hpart]
      rw [sum_union hd1, sum_union hd2]; ring
    have hTmid_div : P ∣ ∑ s ∈ T_mid, w s := by
      apply Finset.dvd_sum
      intro s hs
      have hs1 := (mem_filter.mp hs).2
      obtain ⟨k, hk1, hk2, rfl⟩ := mem_run_of_between hw2 hrun hlohi hhiL hs1.1 hs1.2
      have hwk : w (run k) = 2 ^ (k - lo) * P := by
        have := run_pow hrun (lo := lo) (d := k - lo) (by omega)
        rwa [show lo + (k - lo) = k by omega] at this
      exact ⟨2 ^ (k - lo), by rw [hwk, mul_comm]⟩
    obtain ⟨m, hm_eq⟩ := hTmid_div
    have hm_lt : m < 2 ^ (hi - lo) := by
      have hQ_pos : 1 ≤ Q := by have := hw1 (run (hi - 1)); dsimp [Q]; omega
      have hsum_lt : ∑ s ∈ T_mid, w s < Q := by
        apply sum_lt_of_two_mul_le hw2 T_mid Q hQ_pos
        intro s hs
        have hs1 := (mem_filter.mp hs).2
        obtain ⟨k, hk1, hk2, rfl⟩ := mem_run_of_between hw2 hrun hlohi hhiL hs1.1 hs1.2
        have hwk : w (run k) = 2 ^ (k - lo) * P := by
          have := run_pow hrun (lo := lo) (d := k - lo) (by omega)
          rwa [show lo + (k - lo) = k by omega] at this
        rw [hwk, hQ_eq]
        have : 2 * 2 ^ (k - lo) ≤ 2 ^ (hi - lo) := by
          rw [← pow_succ']; exact Nat.pow_le_pow_right (by omega) (by omega)
        nlinarith
      rw [hm_eq, hQ_eq] at hsum_lt
      nlinarith
    refine ⟨T_hi, mem_powerset.mpr (fun s hs => mem_filter.mpr ⟨hTI (mem_filter.mp hs).1, (mem_filter.mp hs).2⟩),
      m, hm_lt, ∑ s ∈ T_lo, w s,
      mem_image.mpr ⟨T_lo, mem_powerset.mpr (fun s hs => mem_filter.mpr ⟨hTI (mem_filter.mp hs).1, (mem_filter.mp hs).2⟩), rfl⟩, ?_⟩
    rw [hsumT, hm_eq]; ring
  constructor
  · intro T hT ⟨hL, hU⟩
    change a π + ∑ s ∈ T, w s + P ≤ b * P at hL
    change (b + 1) * P ≤ a π + ∑ s ∈ T, w s + Q at hU
    set s0 := a π + ∑ s ∈ T, w s
    set rem := s0 % P
    set q0 := s0 / P
    have hs0 : s0 = q0 * P + rem := (mul_div_add_mod' s0 P).symm
    have hrem : rem < P := Nat.mod_lt s0 hP_pos
    have hq1 : q0 + 1 ≤ b := by
      have : (q0 + 1) * P ≤ b * P := by linarith
      exact Nat.le_of_mul_le_mul_right this hP_pos
    have hq2 : b + 1 ≤ q0 + 2 ^ (hi - lo) := by
      have : (b + 1) * P < (q0 + 2 ^ (hi - lo) + 1) * P := by
        rw [hQ_eq] at hU; nlinarith
      have := Nat.lt_of_mul_lt_mul_right this
      omega
    let f : ℕ → ℕ := fun r => b * P + (rem + r) % P
    have hf_eq : (pathBits a I w π).filter (fun x => x / P = b) = LowSet.image f := by
      ext x
      simp only [mem_filter, mem_image]
      constructor
      · rintro ⟨hxB, hxb⟩
        obtain ⟨T', hT', m, hm, r, hr, rfl⟩ := hbits_decomp x hxB
        have hrP : r < P := hLow_lt r hr
        have hx_in : b * P ≤ (a π + ∑ s ∈ T', w s) + m * P + r ∧
            (a π + ∑ s ∈ T', w s) + m * P + r < (b + 1) * P := by
          have h1 := mul_div_add_mod' ((a π + ∑ s ∈ T', w s) + m * P + r) P
          have h2 := Nat.mod_lt ((a π + ∑ s ∈ T', w s) + m * P + r) hP_pos
          have hbp : (b + 1) * P = b * P + P := by ring
          rw [hxb] at h1; constructor <;> omega
        have hTeq : T' = T := by
          by_contra hne
          rcases sum_sep_of_ge hw2 (X := Q) hne
            (fun s hs => (mem_filter.mp (mem_powerset.mp hT' hs)).2)
            (fun s hs => (mem_filter.mp (mem_powerset.mp hT hs)).2) with hsep | hsep
          · have hmQ : m * P + r < Q := by rw [hQ_eq]; nlinarith
            omega
          · omega
        subst hTeq
        refine ⟨r, hr, ?_⟩
        dsimp [f]
        have hmod : (s0 + m * P + r) % P = (rem + r) % P := by
          rw [show s0 + m * P + r = (s0 + r) + m * P by ring, Nat.add_mul_mod_self_right,
              Nat.add_mod s0 r, show s0 % P = rem from rfl, Nat.mod_eq_of_lt hrP]
        have hdm := mul_div_add_mod' (s0 + m * P + r) P
        rw [hxb, hmod] at hdm
        exact hdm
      · rintro ⟨r, hr, rfl⟩
        have hrP : r < P := hLow_lt r hr
        obtain ⟨T_lo, hTlo, rfl⟩ := mem_image.mp hr
        set m := if rem + ∑ s ∈ T_lo, w s < P then b - q0 else b - q0 - 1
        have hm_lt : m < 2 ^ (hi - lo) := by dsimp [m]; split_ifs <;> omega
        obtain ⟨T_mid, hTmid_sub, hTmid_sum⟩ := run_subset_sum hw1 hrun hhiL hm_lt
        have hTmid_I : T_mid ⊆ (I π).filter (fun s => P ≤ w s ∧ w s < Q) := by
          rw [hImid]; exact hTmid_sub
        have hd_hm : Disjoint T T_mid := by
          rw [disjoint_left]; intro s h1 h2
          have hs1 := (mem_filter.mp (mem_powerset.mp hT h1)).2
          have hs2 := (mem_filter.mp (hTmid_I h2)).2.2
          omega
        have hd_hl : Disjoint T T_lo := by
          rw [disjoint_left]; intro s h1 h2
          have hs1 := (mem_filter.mp (mem_powerset.mp hT h1)).2
          have hs2 := (mem_filter.mp (mem_powerset.mp hTlo h2)).2
          have hPQ : P ≤ Q := by rw [hQ_eq]; have : 1 ≤ 2 ^ (hi - lo) := Nat.one_le_pow _ _ (by omega); nlinarith
          omega
        have hd_ml : Disjoint T_mid T_lo := by
          rw [disjoint_left]; intro s h1 h2
          have hs1 := (mem_filter.mp (hTmid_I h1)).2.1
          have hs2 := (mem_filter.mp (mem_powerset.mp hTlo h2)).2
          omega
        have hTunion : T ∪ (T_mid ∪ T_lo) ⊆ I π := by
          intro s hs
          rcases mem_union.mp hs with h1 | h2
          · exact (mem_filter.mp (mem_powerset.mp hT h1)).1
          · rcases mem_union.mp h2 with h2 | h3
            · exact (mem_filter.mp (hTmid_I h2)).1
            · exact (mem_filter.mp (mem_powerset.mp hTlo h3)).1
        have hsum_all : a π + ∑ s ∈ T ∪ (T_mid ∪ T_lo), w s = f (∑ s ∈ T_lo, w s) := by
          rw [sum_union (disjoint_union_right.mpr ⟨hd_hm, hd_hl⟩), sum_union hd_ml, hTmid_sum]
          rw [show a π + (∑ x ∈ T, w x + (m * w (run lo) + ∑ x ∈ T_lo, w x)) =
              s0 + m * P + ∑ s ∈ T_lo, w s by dsimp [s0, P]; ring]
          dsimp only [f, m]
          split_ifs with hlt
          · rw [Nat.mod_eq_of_lt hlt]
            have : (b - q0) * P + q0 * P = b * P := by rw [← add_mul, show b - q0 + q0 = b by omega]
            linarith
          · rw [mod_sub_of_ge_lt (by omega) (by omega)]
            have h1 : (b - q0 - 1) * P + (q0 + 1) * P = b * P := by
              rw [← add_mul, show b - q0 - 1 + (q0 + 1) = b by omega]
            have h2 : (q0 + 1) * P = q0 * P + P := by ring
            have h3 : rem + ∑ s ∈ T_lo, w s - P + P = rem + ∑ s ∈ T_lo, w s :=
              Nat.sub_add_cancel (by omega)
            linarith
        refine ⟨mem_image.mpr ⟨T ∪ (T_mid ∪ T_lo), mem_powerset.mpr hTunion, hsum_all⟩, ?_⟩
        dsimp [f]
        rw [mul_comm b P, Nat.mul_add_div hP_pos, Nat.div_eq_of_lt (Nat.mod_lt _ hP_pos), add_zero]
    dsimp [pathDigit]
    rw [hf_eq, sum_image]
    · apply sum_congr rfl
      intro r _
      dsimp [f]
      rw [mul_comm b P, Nat.mul_add_mod, Nat.mod_mod]
    · intro r₁ hr₁ r₂ hr₂ heq
      have h1 : r₁ < P := hLow_lt r₁ hr₁
      have h2 : r₂ < P := hLow_lt r₂ hr₂
      have hmod : (rem + r₁) % P = (rem + r₂) % P := Nat.add_left_cancel heq
      by_cases c1 : rem + r₁ < P <;> by_cases c2 : rem + r₂ < P
      · rw [Nat.mod_eq_of_lt c1, Nat.mod_eq_of_lt c2] at hmod; omega
      · rw [Nat.mod_eq_of_lt c1, mod_sub_of_ge_lt (by omega) (by omega)] at hmod; omega
      · rw [mod_sub_of_ge_lt (by omega) (by omega), Nat.mod_eq_of_lt c2] at hmod; omega
      · rw [mod_sub_of_ge_lt (by omega) (by omega), mod_sub_of_ge_lt (by omega) (by omega)] at hmod; omega
  · intro hall
    dsimp [pathDigit]
    apply sum_eq_zero
    intro x hx
    exfalso
    rw [mem_filter] at hx
    obtain ⟨T', hT', m, hm, r, hr, rfl⟩ := hbits_decomp x hx.1
    have hrP : r < P := hLow_lt r hr
    have hmQ : m * P + r < Q := by rw [hQ_eq]; nlinarith
    have hdm := mul_div_add_mod' ((a π + ∑ s ∈ T', w s) + m * P + r) P
    have hmod := Nat.mod_lt ((a π + ∑ s ∈ T', w s) + m * P + r) hP_pos
    rw [hx.2] at hdm
    have hT'alt := hall T' hT'
    change a π + ∑ s ∈ T', w s + Q ≤ b * P ∨ (b + 1) * P ≤ a π + ∑ s ∈ T', w s at hT'alt
    have hbp : (b + 1) * P = b * P + P := by ring
    rcases hT'alt with h1 | h2 <;> omega

lemma two_pow_gt_linear (J : ℕ) : 1600 * (J + 1) < 2 ^ (1000 * (J + 1)) := by
  have h1 : 1000 * (J + 1) ≥ 11 + J := by omega
  have h2 : 2 ^ (11 + J) ≤ 2 ^ (1000 * (J + 1)) := Nat.pow_le_pow_right (by omega) h1
  have h3 : 2048 * (J + 1) ≤ 2 ^ (11 + J) := by
    rw [pow_add]
    have : J + 1 ≤ 2 ^ J := Nat.lt_two_pow_self
    have h11 : 2 ^ 11 = 2048 := by norm_num
    rw [h11]; nlinarith
  omega

/-- 选取 `π₀` 的一个 1-位 `x₀`，远离 `0`、`n` 及所有全取路径的带端点。 -/
lemma pick_x0 {a : ι → ℕ} {I : ι → Finset S} {w : S → ℕ} {n : ℕ}
    (hw1 : ∀ s, 1 ≤ w s) (hw2 : ∀ s s', s ≠ s' → 2 * w s ≤ w s' ∨ 2 * w s' ≤ w s)
    (hbits_lt : ∀ π, ∀ x ∈ pathBits a I w π, x < n)
    {L : ℕ} {run : ℕ → S} (hrun : ∀ k, k + 1 < L → w (run (k + 1)) = 2 * w (run k))
    {lo mid hi : ℕ} (hlomid : lo < mid) (hmidhi : mid < hi) (hhiL : hi ≤ L)
    (π₀ : ι) (htop : 1000 * (Fintype.card ι + 1) ≤ ((Ico mid hi).filter (fun k => run k ∈ I π₀)).card) :
    let R := w (run mid)
    let Q := 2 * w (run (hi - 1))
    ∃ x0 ∈ pathBits a I w π₀,
      R / 4 < x0 ∧ x0 + R / 4 < n ∧
      (∀ π ∈ fullSet I run lo hi, ∀ T ∈ ((I π).filter (fun s => Q ≤ w s)).powerset,
        ((a π + ∑ s ∈ T, w s) + R / 4 < x0 ∨ x0 + R / 4 < a π + ∑ s ∈ T, w s) ∧
        ((a π + ∑ s ∈ T, w s + Q) + R / 4 < x0 ∨ x0 + R / 4 < a π + ∑ s ∈ T, w s + Q)) := by
  intro R Q
  set J := Fintype.card ι
  set P0 := 1000 * (J + 1)
  set P := w (run lo)
  have hP_pos : 1 ≤ P := hw1 _
  have hR_eq : R = 2 ^ (mid - lo) * P := by
    have := run_pow hrun (lo := lo) (d := mid - lo) (by omega)
    rwa [show lo + (mid - lo) = mid by omega] at this
  have hQ_eq : Q = 2 ^ (hi - lo) * P := by
    have := run_pow hrun (lo := lo) (d := hi - 1 - lo) (by omega)
    rw [show lo + (hi - 1 - lo) = hi - 1 by omega] at this
    dsimp [Q]; rw [this, ← mul_assoc, ← pow_succ', show hi - 1 - lo + 1 = hi - lo by omega]
  have h2R_le_Q : 2 * R ≤ Q := by
    rw [hQ_eq, hR_eq]
    have : 2 * 2 ^ (mid - lo) ≤ 2 ^ (hi - lo) := by
      rw [← pow_succ']; exact Nat.pow_le_pow_right (by omega) (by omega)
    nlinarith
  have hP_le_R : P ≤ R := by
    rw [hR_eq]; have : 1 ≤ 2 ^ (mid - lo) := Nat.one_le_pow _ _ (by omega); nlinarith
  set I_top0 := (I π₀).filter (fun s => R ≤ w s ∧ w s < Q)
  have hItop0_card : P0 ≤ I_top0.card := by
    have hsub : ((Ico mid hi).filter (fun k => run k ∈ I π₀)).image run ⊆ I_top0 := by
      intro s hs
      obtain ⟨k, hk, rfl⟩ := mem_image.mp hs
      have hkIco := mem_Ico.mp (mem_filter.mp hk).1
      have hkI := (mem_filter.mp hk).2
      rw [mem_filter]
      refine ⟨hkI, ?_, ?_⟩
      · have hwk : w (run k) = 2 ^ (k - mid) * R := by
          have := run_pow hrun (lo := mid) (d := k - mid) (by omega)
          rwa [show mid + (k - mid) = k by omega] at this
        have : 1 ≤ 2 ^ (k - mid) := Nat.one_le_pow _ _ (by omega)
        rw [hwk]; nlinarith
      · have hwk : w (run k) = 2 ^ (k - lo) * P := by
          have := run_pow hrun (lo := lo) (d := k - lo) (by omega)
          rwa [show lo + (k - lo) = k by omega] at this
        rw [hwk, hQ_eq]
        have : 2 ^ (k - lo) < 2 ^ (hi - lo) := Nat.pow_lt_pow_right (by omega) (by omega)
        nlinarith
    have hinj : Set.InjOn run (((Ico mid hi).filter (fun k => run k ∈ I π₀)) : Set ℕ) := by
      intro k₁ hk₁ k₂ hk₂ heq
      have h1 := mem_Ico.mp (mem_filter.mp hk₁).1
      have h2 := mem_Ico.mp (mem_filter.mp hk₂).1
      have hw : w (run k₁) = w (run k₂) := congr_arg w heq
      have e1 := run_pow hrun (lo := lo) (d := k₁ - lo) (by omega)
      have e2 := run_pow hrun (lo := lo) (d := k₂ - lo) (by omega)
      rw [show lo + (k₁ - lo) = k₁ by omega] at e1
      rw [show lo + (k₂ - lo) = k₂ by omega] at e2
      rw [e1, e2] at hw
      have hpow := Nat.eq_of_mul_eq_mul_right hP_pos hw
      have := Nat.pow_right_injective (by omega : 2 ≤ 2) hpow
      omega
    have hc1 := card_le_card hsub
    rw [card_image_of_injOn hinj] at hc1
    exact le_trans htop hc1
  set Cands := I_top0.powerset.image (fun T => a π₀ + ∑ s ∈ T, w s)
  have hCands_sub : Cands ⊆ pathBits a I w π₀ := by
    intro x hx
    obtain ⟨T, hT, rfl⟩ := mem_image.mp hx
    exact mem_image.mpr ⟨T, mem_powerset.mpr (subset_trans (mem_powerset.mp hT) (filter_subset _ _)), rfl⟩
  have hCands_card : 2 ^ P0 ≤ Cands.card := by
    rw [card_image_of_injOn]
    · rw [card_powerset]; exact Nat.pow_le_pow_right (by omega) hItop0_card
    · intro T₁ _ T₂ _ heq
      exact sum_inj hw1 hw2 (Nat.add_left_cancel heq)
  have hCands_sep : ∀ x ∈ Cands, ∀ y ∈ Cands, x ≠ y → x + R ≤ y ∨ y + R ≤ x := by
    intro x hx y hy hne
    obtain ⟨T₁, hT₁, rfl⟩ := mem_image.mp hx
    obtain ⟨T₂, hT₂, rfl⟩ := mem_image.mp hy
    have hTne : T₁ ≠ T₂ := fun h => hne (by rw [h])
    rcases sum_sep_of_ge hw2 (X := R) hTne
      (fun s hs => (mem_filter.mp (mem_powerset.mp hT₁ hs)).2.1)
      (fun s hs => (mem_filter.mp (mem_powerset.mp hT₂ hs)).2.1) with h | h
    · left; omega
    · right; omega
  have hCands_rng : ∀ x ∈ Cands, a π₀ ≤ x ∧ x < a π₀ + Q := by
    intro x hx
    obtain ⟨T, hT, rfl⟩ := mem_image.mp hx
    refine ⟨Nat.le_add_right _ _, ?_⟩
    have hlt : ∑ s ∈ T, w s < Q := by
      apply sum_lt_of_two_mul_le hw2 T Q (by omega)
      intro s hs
      have hs1 := (mem_filter.mp (mem_powerset.mp hT hs)).2
      obtain ⟨k, hk1, hk2, rfl⟩ := mem_run_of_between hw2 hrun (by omega) hhiL (by omega) hs1.2
      have hwk : w (run k) = 2 ^ (k - lo) * P := by
        have := run_pow hrun (lo := lo) (d := k - lo) (by omega)
        rwa [show lo + (k - lo) = k by omega] at this
      rw [hwk, hQ_eq]
      have : 2 * 2 ^ (k - lo) ≤ 2 ^ (hi - lo) := by
        rw [← pow_succ']; exact Nat.pow_le_pow_right (by omega) (by omega)
      nlinarith
    omega
  have hnear_one : ∀ e : ℕ, (Cands.filter (fun x => x ≤ e + R / 4 ∧ e ≤ x + R / 4)).card ≤ 1 := by
    intro e
    rw [card_le_one]
    intro x hx y hy
    rw [mem_filter] at hx hy
    by_contra hne
    rcases hCands_sep x hx.1 y hy.1 hne with h | h <;> omega
  have hnear_end : ∀ (π : ι) (shift : ℕ),
      (Cands.filter (fun x => ∃ T ∈ ((I π).filter (fun s => Q ≤ w s)).powerset,
        x ≤ (a π + ∑ s ∈ T, w s + shift) + R / 4 ∧
        (a π + ∑ s ∈ T, w s + shift) ≤ x + R / 4)).card ≤ 2 := by
    intro π shift
    by_contra hgt
    have h3 : 2 < (Cands.filter (fun x => ∃ T ∈ ((I π).filter (fun s => Q ≤ w s)).powerset,
        x ≤ (a π + ∑ s ∈ T, w s + shift) + R / 4 ∧
        (a π + ∑ s ∈ T, w s + shift) ≤ x + R / 4)).card := Nat.lt_of_not_le hgt
    set B := Cands.filter (fun x => ∃ T ∈ ((I π).filter (fun s => Q ≤ w s)).powerset,
      x ≤ (a π + ∑ s ∈ T, w s + shift) + R / 4 ∧
      (a π + ∑ s ∈ T, w s + shift) ≤ x + R / 4)
    obtain ⟨x₁, hx₁⟩ := card_pos.mp (by omega : 0 < B.card)
    have hc1 : 1 < (B.erase x₁).card := by rw [card_erase_of_mem hx₁]; omega
    obtain ⟨x₂, hx₂e⟩ := card_pos.mp (by omega : 0 < (B.erase x₁).card)
    have hc2 : 0 < ((B.erase x₁).erase x₂).card := by rw [card_erase_of_mem hx₂e]; omega
    obtain ⟨x₃, hx₃e⟩ := card_pos.mp hc2
    have hx₂ : x₂ ∈ B := (mem_erase.mp hx₂e).2
    have h12 : x₂ ≠ x₁ := (mem_erase.mp hx₂e).1
    have hx₃ : x₃ ∈ B := (mem_erase.mp (mem_erase.mp hx₃e).2).2
    have h13 : x₃ ≠ x₁ := (mem_erase.mp (mem_erase.mp hx₃e).2).1
    have h23 : x₃ ≠ x₂ := (mem_erase.mp hx₃e).1
    obtain ⟨hx₁C, T₁, hT₁, h1a, h1b⟩ := mem_filter.mp hx₁
    obtain ⟨hx₂C, T₂, hT₂, h2a, h2b⟩ := mem_filter.mp hx₂
    obtain ⟨hx₃C, T₃, hT₃, h3a, h3b⟩ := mem_filter.mp hx₃
    let g := fun T => a π + ∑ s ∈ T, w s + shift
    have hTne : ∀ {x y : ℕ} {Tx Ty : Finset S}, x ∈ Cands → y ∈ Cands → x ≠ y →
        x ≤ g Tx + R / 4 → g Tx ≤ x + R / 4 →
        y ≤ g Ty + R / 4 → g Ty ≤ y + R / 4 → Tx ≠ Ty := by
      intro x y Tx Ty hx hy hne ha1 hb1 ha2 hb2 heq
      rw [heq] at ha1 hb1
      rcases hCands_sep x hx y hy hne with h | h <;> omega
    have hT12 : T₁ ≠ T₂ := hTne hx₁C hx₂C (Ne.symm h12) h1a h1b h2a h2b
    have hT13 : T₁ ≠ T₃ := hTne hx₁C hx₃C (Ne.symm h13) h1a h1b h3a h3b
    have hT23 : T₂ ≠ T₃ := hTne hx₂C hx₃C (Ne.symm h23) h2a h2b h3a h3b
    have hsep : ∀ {Tx Ty}, Tx ∈ ((I π).filter (fun s => Q ≤ w s)).powerset →
        Ty ∈ ((I π).filter (fun s => Q ≤ w s)).powerset → Tx ≠ Ty →
        g Tx + Q ≤ g Ty ∨ g Ty + Q ≤ g Tx := by
      intro Tx Ty hTx hTy hne
      rcases sum_sep_of_ge hw2 (X := Q) hne
        (fun s hs => (mem_filter.mp (mem_powerset.mp hTx hs)).2)
        (fun s hs => (mem_filter.mp (mem_powerset.mp hTy hs)).2) with h | h
      · left; dsimp [g]; omega
      · right; dsimp [g]; omega
    have hrg1 := hCands_rng x₁ hx₁C
    have hrg2 := hCands_rng x₂ hx₂C
    have hrg3 := hCands_rng x₃ hx₃C
    rcases hsep hT₁ hT₂ hT12 with h12g | h12g <;>
    rcases hsep hT₁ hT₃ hT13 with h13g | h13g <;>
    rcases hsep hT₂ hT₃ hT23 with h23g | h23g <;>
    · dsimp only [g] at h12g h13g h23g; omega
  set Full := fullSet I run lo hi
  set BadCands := Cands.filter (fun x => x ≤ R / 4) ∪
    Cands.filter (fun x => n ≤ x + R / 4) ∪
    Full.biUnion (fun π =>
      Cands.filter (fun x => ∃ T ∈ ((I π).filter (fun s => Q ≤ w s)).powerset,
        x ≤ (a π + ∑ s ∈ T, w s) + R / 4 ∧ (a π + ∑ s ∈ T, w s) ≤ x + R / 4) ∪
      Cands.filter (fun x => ∃ T ∈ ((I π).filter (fun s => Q ≤ w s)).powerset,
        x ≤ (a π + ∑ s ∈ T, w s + Q) + R / 4 ∧ (a π + ∑ s ∈ T, w s + Q) ≤ x + R / 4))
  have hBad_card : BadCands.card ≤ 2 + 4 * J := by
    have h0 : (Cands.filter (fun x => x ≤ R / 4)).card ≤ 1 := by
      have : Cands.filter (fun x => x ≤ R / 4) ⊆ Cands.filter (fun x => x ≤ 0 + R / 4 ∧ 0 ≤ x + R / 4) := by
        intro x hx; rw [mem_filter] at hx ⊢; exact ⟨hx.1, by omega, by omega⟩
      exact le_trans (card_le_card this) (hnear_one 0)
    have hn1 : (Cands.filter (fun x => n ≤ x + R / 4)).card ≤ 1 := by
      have : Cands.filter (fun x => n ≤ x + R / 4) ⊆ Cands.filter (fun x => x ≤ n + R / 4 ∧ n ≤ x + R / 4) := by
        intro x hx; rw [mem_filter] at hx ⊢
        have hlt := hbits_lt π₀ x (hCands_sub hx.1)
        exact ⟨hx.1, by omega, hx.2⟩
      exact le_trans (card_le_card this) (hnear_one n)
    have hu1 := card_union_le
      (Cands.filter (fun x => x ≤ R / 4) ∪ Cands.filter (fun x => n ≤ x + R / 4))
      (Full.biUnion (fun π =>
        Cands.filter (fun x => ∃ T ∈ ((I π).filter (fun s => Q ≤ w s)).powerset,
          x ≤ (a π + ∑ s ∈ T, w s) + R / 4 ∧ (a π + ∑ s ∈ T, w s) ≤ x + R / 4) ∪
        Cands.filter (fun x => ∃ T ∈ ((I π).filter (fun s => Q ≤ w s)).powerset,
          x ≤ (a π + ∑ s ∈ T, w s + Q) + R / 4 ∧ (a π + ∑ s ∈ T, w s + Q) ≤ x + R / 4)))
    have hu2 := card_union_le (Cands.filter (fun x => x ≤ R / 4))
      (Cands.filter (fun x => n ≤ x + R / 4))
    have hu3 := card_biUnion_le (s := Full) (t := fun π =>
      Cands.filter (fun x => ∃ T ∈ ((I π).filter (fun s => Q ≤ w s)).powerset,
        x ≤ (a π + ∑ s ∈ T, w s) + R / 4 ∧ (a π + ∑ s ∈ T, w s) ≤ x + R / 4) ∪
      Cands.filter (fun x => ∃ T ∈ ((I π).filter (fun s => Q ≤ w s)).powerset,
        x ≤ (a π + ∑ s ∈ T, w s + Q) + R / 4 ∧ (a π + ∑ s ∈ T, w s + Q) ≤ x + R / 4))
    have hsum4 : ∑ π ∈ Full,
        (Cands.filter (fun x => ∃ T ∈ ((I π).filter (fun s => Q ≤ w s)).powerset,
          x ≤ (a π + ∑ s ∈ T, w s) + R / 4 ∧ (a π + ∑ s ∈ T, w s) ≤ x + R / 4) ∪
        Cands.filter (fun x => ∃ T ∈ ((I π).filter (fun s => Q ≤ w s)).powerset,
          x ≤ (a π + ∑ s ∈ T, w s + Q) + R / 4 ∧ (a π + ∑ s ∈ T, w s + Q) ≤ x + R / 4)).card ≤
        4 * Full.card := by
      calc _ ≤ ∑ _π ∈ Full, 4 := by
            apply sum_le_sum; intro π _
            have := card_union_le
              (Cands.filter (fun x => ∃ T ∈ ((I π).filter (fun s => Q ≤ w s)).powerset,
                x ≤ (a π + ∑ s ∈ T, w s) + R / 4 ∧ (a π + ∑ s ∈ T, w s) ≤ x + R / 4))
              (Cands.filter (fun x => ∃ T ∈ ((I π).filter (fun s => Q ≤ w s)).powerset,
                x ≤ (a π + ∑ s ∈ T, w s + Q) + R / 4 ∧ (a π + ∑ s ∈ T, w s + Q) ≤ x + R / 4))
            have h1 := hnear_end π 0
            simp only [add_zero] at h1
            have h2 := hnear_end π Q
            omega
        _ = 4 * Full.card := by rw [sum_const, smul_eq_mul, mul_comm]
    have hFullJ : Full.card ≤ J := card_le_univ _
    change BadCands.card ≤ _ at hu1
    omega
  have hGood_ne : (Cands \ BadCands).Nonempty := by
    have hlt : BadCands.card < Cands.card := by
      have := two_pow_gt_linear J
      dsimp [P0] at hCands_card; omega
    exact sdiff_nonempty.mpr (fun hsub => by have := card_le_card hsub; omega)
  obtain ⟨x0, hx0_mem⟩ := hGood_ne
  have hx0_Cands : x0 ∈ Cands := (mem_sdiff.mp hx0_mem).1
  have hx0_notBad : x0 ∉ BadCands := (mem_sdiff.mp hx0_mem).2
  refine ⟨x0, hCands_sub hx0_Cands, ?_, ?_, ?_⟩
  · by_contra h
    exact hx0_notBad (mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hx0_Cands, Nat.le_of_not_lt h⟩)))
  · by_contra h
    exact hx0_notBad (mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hx0_Cands, Nat.le_of_not_lt h⟩)))
  · intro π hπ T hT
    constructor
    · by_contra h; push Not at h
      exact hx0_notBad (mem_union_right _ (mem_biUnion.mpr ⟨π, hπ,
        mem_union_left _ (mem_filter.mpr ⟨hx0_Cands, T, hT, h.1, h.2⟩)⟩))
    · by_contra h; push Not at h
      exact hx0_notBad (mem_union_right _ (mem_biUnion.mpr ⟨π, hπ,
        mem_union_right _ (mem_filter.mpr ⟨hx0_Cands, T, hT, h.1, h.2⟩)⟩))

omit [Fintype ι] in
/-- 单条未全取路径在 `Win` 中触及块数的上界。 -/
lemma touched_bound_one {a : ι → ℕ} {I : ι → Finset S} {w : S → ℕ}
    (hw1 : ∀ s, 1 ≤ w s) (hw2 : ∀ s s', s ≠ s' → 2 * w s ≤ w s' ∨ 2 * w s' ≤ w s)
    {L : ℕ} {run : ℕ → S} (hrun : ∀ k, k + 1 < L → w (run (k + 1)) = 2 * w (run k))
    {lo mid hi P0 x0 : ℕ} (hlomid : lo < mid) (hmidhi : mid < hi) (hhiL : hi ≤ L)
    (hP0 : 2 ≤ P0) (hmid_lo : P0 ≤ mid - lo)
    {Win : Finset ℕ}
    (hWin : ∀ b ∈ Win, x0 + w (run lo) ≤ b * w (run lo) + w (run mid) / 4 ∧
      (b + 1) * w (run lo) ≤ x0 + w (run mid) / 4)
    {π : ι} (hmiss : P0 ≤ ((Ico lo mid).filter (fun k => run k ∉ I π)).card) :
    2 ^ P0 * (Win.filter (fun b => pathDigit a I w (w (run lo)) π b ≠ 0)).card ≤
      16 * 2 ^ (mid - lo - 2) := by
  set P := w (run lo)
  set R := w (run mid)
  set Q := 2 * w (run (hi - 1))
  set K_blk := 2 ^ (mid - lo - 2)
  have hP_pos : 1 ≤ P := hw1 _
  have hR_pos : 1 ≤ R := hw1 _
  have hR_eq : R = 2 ^ (mid - lo) * P := by
    have := run_pow hrun (lo := lo) (d := mid - lo) (by omega)
    rwa [show lo + (mid - lo) = mid by omega] at this
  have hQ_eq : Q = 2 ^ (hi - lo) * P := by
    have := run_pow hrun (lo := lo) (d := hi - 1 - lo) (by omega)
    rw [show lo + (hi - 1 - lo) = hi - 1 by omega] at this
    dsimp [Q]; rw [this, ← mul_assoc, ← pow_succ', show hi - 1 - lo + 1 = hi - lo by omega]
  have hR_lt_Q : R < Q := by
    rw [hR_eq, hQ_eq]
    have : 2 ^ (mid - lo) < 2 ^ (hi - lo) := Nat.pow_lt_pow_right (by omega) (by omega)
    nlinarith
  set I_lo := (I π).filter (fun s => w s < P)
  set I_geR := (I π).filter (fun s => R ≤ w s)
  set I_bot := (I π).filter (fun s => P ≤ w s ∧ w s < R)
  have hlo_lt : ∀ T ∈ I_lo.powerset, ∑ s ∈ T, w s < P := by
    intro T hT
    apply sum_lt_of_two_mul_le hw2 T P hP_pos
    intro s hs
    have hsP : w s < P := (mem_filter.mp (mem_powerset.mp hT hs)).2
    have hne : s ≠ run lo := fun h => by rw [h] at hsP; exact lt_irrefl _ hsP
    rcases hw2 s (run lo) hne with h | h
    · exact h
    · omega
  set RelGe := I_geR.powerset.filter (fun T =>
    ∃ b ∈ Win, ∃ x ∈ pathBits a I w π, x / P = b ∧
      ∃ T_bot ∈ I_bot.powerset, ∃ T_lo ∈ I_lo.powerset,
        x = (a π + ∑ s ∈ T, w s) + ∑ s ∈ T_bot, w s + ∑ s ∈ T_lo, w s)
  have hRelGe_card : RelGe.card ≤ 2 := by
    by_contra hgt
    have h3 : 2 < RelGe.card := Nat.lt_of_not_le hgt
    obtain ⟨T₁, hT₁⟩ := card_pos.mp (by omega : 0 < RelGe.card)
    have hc1 : 1 < (RelGe.erase T₁).card := by rw [card_erase_of_mem hT₁]; omega
    obtain ⟨T₂, hT₂e⟩ := card_pos.mp (by omega : 0 < (RelGe.erase T₁).card)
    have hc2 : 0 < ((RelGe.erase T₁).erase T₂).card := by rw [card_erase_of_mem hT₂e]; omega
    obtain ⟨T₃, hT₃e⟩ := card_pos.mp hc2
    have hT₂ : T₂ ∈ RelGe := (mem_erase.mp hT₂e).2
    have h12 : T₂ ≠ T₁ := (mem_erase.mp hT₂e).1
    have hT₃ : T₃ ∈ RelGe := (mem_erase.mp (mem_erase.mp hT₃e).2).2
    have h13 : T₃ ≠ T₁ := (mem_erase.mp (mem_erase.mp hT₃e).2).1
    have h23 : T₃ ≠ T₂ := (mem_erase.mp hT₃e).1
    have hbound_u : ∀ T ∈ RelGe, x0 < (a π + ∑ s ∈ T, w s) + R + R / 4 ∧
        a π + ∑ s ∈ T, w s ≤ x0 + R / 4 := by
      intro T hT
      obtain ⟨_, b, hb, x, _, hxb, T_bot, hTb, T_lo, hTl, rfl⟩ := mem_filter.mp hT
      have hbB := hWin b hb
      change x0 + P ≤ b * P + R / 4 ∧ (b + 1) * P ≤ x0 + R / 4 at hbB
      have hdm := mul_div_add_mod' ((a π + ∑ s ∈ T, w s) + ∑ s ∈ T_bot, w s + ∑ s ∈ T_lo, w s) P
      have hmod := Nat.mod_lt ((a π + ∑ s ∈ T, w s) + ∑ s ∈ T_bot, w s + ∑ s ∈ T_lo, w s) hP_pos
      rw [hxb] at hdm
      have hltR : ∑ s ∈ T_bot, w s + ∑ s ∈ T_lo, w s < R := by
        have hd : Disjoint T_bot T_lo := by
          rw [disjoint_left]; intro s h1 h2
          have hs1 := (mem_filter.mp (mem_powerset.mp hTb h1)).2.1
          have hs2 := (mem_filter.mp (mem_powerset.mp hTl h2)).2
          omega
        rw [← sum_union hd]
        apply sum_lt_of_two_mul_le hw2 (T_bot ∪ T_lo) R hR_pos
        intro s hs
        have hsR : w s < R := by
          rcases mem_union.mp hs with h1 | h2
          · exact (mem_filter.mp (mem_powerset.mp hTb h1)).2.2
          · have hP_le_R : P ≤ R := by rw [hR_eq]; have : 1 ≤ 2 ^ (mid - lo) := Nat.one_le_pow _ _ (by omega); nlinarith
            have := (mem_filter.mp (mem_powerset.mp hTl h2)).2; omega
        have hne : s ≠ run mid := fun h => by rw [h] at hsR; exact lt_irrefl _ hsR
        rcases hw2 s (run mid) hne with h | h
        · exact h
        · omega
      have hbp : (b + 1) * P = b * P + P := by ring
      constructor <;> omega
    have hb1 := hbound_u T₁ hT₁
    have hb2 := hbound_u T₂ hT₂
    have hb3 := hbound_u T₃ hT₃
    have hsep : ∀ {Tx Ty}, Tx ∈ RelGe → Ty ∈ RelGe → Tx ≠ Ty →
        (a π + ∑ s ∈ Tx, w s) + R ≤ a π + ∑ s ∈ Ty, w s ∨
        (a π + ∑ s ∈ Ty, w s) + R ≤ a π + ∑ s ∈ Tx, w s := by
      intro Tx Ty hTx hTy hne
      rcases sum_sep_of_ge hw2 (X := R) hne
        (fun s hs => (mem_filter.mp (mem_powerset.mp (mem_filter.mp hTx).1 hs)).2)
        (fun s hs => (mem_filter.mp (mem_powerset.mp (mem_filter.mp hTy).1 hs)).2) with h | h
      · left; omega
      · right; omega
    rcases hsep hT₁ hT₂ (Ne.symm h12) with h1 | h1 <;>
    rcases hsep hT₁ hT₃ (Ne.symm h13) with h2 | h2 <;>
    rcases hsep hT₂ hT₃ (Ne.symm h23) with h3 | h3 <;> omega
  set Touched := Win.filter (fun b => pathDigit a I w P π b ≠ 0)
  have hcov : Touched ⊆ (RelGe ×ˢ I_bot.powerset).biUnion (fun p =>
      {((a π + ∑ s ∈ p.1, w s) + ∑ s ∈ p.2, w s) / P,
       ((a π + ∑ s ∈ p.1, w s) + ∑ s ∈ p.2, w s) / P + 1}) := by
    intro b hb
    rw [mem_filter] at hb
    have hne : ((pathBits a I w π).filter (fun x => x / P = b)).Nonempty := by
      by_contra hE
      rw [not_nonempty_iff_eq_empty] at hE
      exact hb.2 (by dsimp [pathDigit]; rw [hE, sum_empty])
    obtain ⟨x, hx⟩ := hne
    rw [mem_filter] at hx
    obtain ⟨T, hT, rfl⟩ := mem_image.mp hx.1
    have hTI := mem_powerset.mp hT
    set T_ge := T.filter (fun s => R ≤ w s)
    set T_bot := T.filter (fun s => P ≤ w s ∧ w s < R)
    set T_lo := T.filter (fun s => w s < P)
    have hpart : T = T_ge ∪ (T_bot ∪ T_lo) := by
      ext s; simp only [T_ge, T_bot, T_lo, mem_union, mem_filter]
      constructor
      · intro hs; by_cases h1 : R ≤ w s
        · exact Or.inl ⟨hs, h1⟩
        · by_cases h2 : P ≤ w s
          · exact Or.inr (Or.inl ⟨hs, h2, by omega⟩)
          · exact Or.inr (Or.inr ⟨hs, by omega⟩)
      · rintro (⟨hs, _⟩ | ⟨hs, _⟩ | ⟨hs, _⟩) <;> exact hs
    have hd1 : Disjoint T_ge (T_bot ∪ T_lo) := by
      rw [disjoint_left]; intro s h1 h2
      simp only [T_ge, T_bot, T_lo, mem_union, mem_filter] at h1 h2
      have hP_le_R : P ≤ R := by rw [hR_eq]; have : 1 ≤ 2 ^ (mid - lo) := Nat.one_le_pow _ _ (by omega); nlinarith
      rcases h2 with ⟨_, _, h⟩ | ⟨_, h⟩ <;> omega
    have hd2 : Disjoint T_bot T_lo := by
      rw [disjoint_left]; intro s h1 h2
      simp only [T_bot, T_lo, mem_filter] at h1 h2; omega
    have hsumT : a π + ∑ s ∈ T, w s =
        (a π + ∑ s ∈ T_ge, w s) + ∑ s ∈ T_bot, w s + ∑ s ∈ T_lo, w s := by
      conv_lhs => rw [hpart]
      rw [sum_union hd1, sum_union hd2]; ring
    have hTge_mem : T_ge ∈ I_geR.powerset :=
      mem_powerset.mpr (fun s hs => mem_filter.mpr ⟨hTI (mem_filter.mp hs).1, (mem_filter.mp hs).2⟩)
    have hTbot_mem : T_bot ∈ I_bot.powerset :=
      mem_powerset.mpr (fun s hs => mem_filter.mpr ⟨hTI (mem_filter.mp hs).1, (mem_filter.mp hs).2⟩)
    have hTlo_mem : T_lo ∈ I_lo.powerset :=
      mem_powerset.mpr (fun s hs => mem_filter.mpr ⟨hTI (mem_filter.mp hs).1, (mem_filter.mp hs).2⟩)
    have hTge_rel : T_ge ∈ RelGe :=
      mem_filter.mpr ⟨hTge_mem, b, hb.1, a π + ∑ s ∈ T, w s, hx.1, hx.2,
        T_bot, hTbot_mem, T_lo, hTlo_mem, hsumT⟩
    have hlo_lt' : ∑ s ∈ T_lo, w s < P := hlo_lt T_lo hTlo_mem
    rw [mem_biUnion]
    refine ⟨(T_ge, T_bot), mem_product.mpr ⟨hTge_rel, hTbot_mem⟩, ?_⟩
    simp only [mem_insert, mem_singleton]
    set base := (a π + ∑ s ∈ T_ge, w s) + ∑ s ∈ T_bot, w s
    have hxb : (base + ∑ s ∈ T_lo, w s) / P = b := by rw [← hsumT]; exact hx.2
    have hge_b : base / P ≤ b := by
      rw [← hxb]
      exact Nat.div_le_div_right (Nat.le_add_right base _)
    have hle_b : b ≤ base / P + 1 := by
      have hdm1 := mul_div_add_mod' base P
      have hmod1 := Nat.mod_lt base hP_pos
      have hlt : base + ∑ s ∈ T_lo, w s < (base / P + 2) * P := by linarith
      have hlt2 : (base + ∑ s ∈ T_lo, w s) / P < base / P + 2 :=
        (Nat.div_lt_iff_lt_mul hP_pos).mpr hlt
      omega
    omega
  have hc_cov : Touched.card ≤ 2 * (RelGe.card * I_bot.powerset.card) := by
    have h1 := card_le_card hcov
    have h2 := card_biUnion_le (s := RelGe ×ˢ I_bot.powerset) (t := fun p =>
      {((a π + ∑ s ∈ p.1, w s) + ∑ s ∈ p.2, w s) / P,
       ((a π + ∑ s ∈ p.1, w s) + ∑ s ∈ p.2, w s) / P + 1})
    have h3 : ∑ p ∈ RelGe ×ˢ I_bot.powerset,
        ({((a π + ∑ s ∈ p.1, w s) + ∑ s ∈ p.2, w s) / P,
          ((a π + ∑ s ∈ p.1, w s) + ∑ s ∈ p.2, w s) / P + 1} : Finset ℕ).card ≤
        2 * (RelGe ×ˢ I_bot.powerset).card := by
      calc _ ≤ ∑ _p ∈ RelGe ×ˢ I_bot.powerset, 2 := by
            apply sum_le_sum; intro p _
            exact le_trans (card_insert_le _ _) (by simp)
        _ = 2 * (RelGe ×ˢ I_bot.powerset).card := by rw [sum_const, smul_eq_mul, mul_comm]
    rw [card_product] at h3; omega
  have hIbot_card : I_bot.card + P0 ≤ mid - lo := by
    have hsub : I_bot ⊆ ((Ico lo mid).filter (fun k => run k ∈ I π)).image run := by
      intro s hs
      rw [mem_filter] at hs
      have hltQ : w s < Q := by omega
      obtain ⟨k, hk1, hk2, rfl⟩ := mem_run_of_between hw2 hrun (by omega) hhiL hs.2.1 hltQ
      have hklt : k < mid := by
        by_contra hge
        have hge' : mid ≤ k := Nat.le_of_not_lt hge
        have hwk : w (run k) = 2 ^ (k - mid) * R := by
          have := run_pow hrun (lo := mid) (d := k - mid) (by omega)
          rwa [show mid + (k - mid) = k by omega] at this
        have : 1 ≤ 2 ^ (k - mid) := Nat.one_le_pow _ _ (by omega)
        have := hs.2.2; nlinarith
      exact mem_image.mpr ⟨k, mem_filter.mpr ⟨mem_Ico.mpr ⟨hk1, hklt⟩, hs.1⟩, rfl⟩
    have h1 := card_le_card hsub
    have h2 := card_image_le (s := (Ico lo mid).filter (fun k => run k ∈ I π)) (f := run)
    have hpart := Finset.card_filter_add_card_filter_not (s := Ico lo mid) (p := fun k => run k ∈ I π)
    rw [Nat.card_Ico] at hpart
    omega
  have hpow_bot : 2 ^ P0 * I_bot.powerset.card ≤ 4 * K_blk := by
    rw [card_powerset, ← pow_add]
    have h4K : 4 * K_blk = 2 ^ (mid - lo) := by
      have : 4 * K_blk = 2 ^ 2 * 2 ^ (mid - lo - 2) := rfl
      rw [this, ← pow_add, show 2 + (mid - lo - 2) = mid - lo by omega]
    rw [h4K]
    exact Nat.pow_le_pow_right (by omega) (by omega)
  calc 2 ^ P0 * Touched.card
      ≤ 2 ^ P0 * (2 * (RelGe.card * I_bot.powerset.card)) := Nat.mul_le_mul_left _ hc_cov
    _ ≤ 2 ^ P0 * (2 * (2 * I_bot.powerset.card)) := by
        apply Nat.mul_le_mul_left; apply Nat.mul_le_mul_left
        exact Nat.mul_le_mul_right _ hRelGe_card
    _ = 4 * (2 ^ P0 * I_bot.powerset.card) := by ring
    _ ≤ 4 * (4 * K_blk) := Nat.mul_le_mul_left _ hpow_bot
    _ = 16 * K_blk := by ring

end BlockAnalysis

section MainProof

/-- (13) 成立。 -/
theorem statement_holds : Statement := by
  intro ι S _ _ a I w n hw1 hw2 hsum L run hrun π₀
  by_contra hcontra_not
  have hcontra : (10 * (1000 * (Fintype.card ι + 1))) ^ (2 * Fintype.card ι + 10) ≤
      ((range (L - 1)).filter (fun k => ¬ ((run k ∈ I π₀) ↔ (run (k + 1) ∈ I π₀)))).card :=
    Nat.le_of_not_lt hcontra_not
  set J := Fintype.card ι
  set P0 := 1000 * (J + 1)
  have hJ1 : 1 ≤ J := Fintype.card_pos_iff.mpr ⟨π₀⟩
  have hP0_ge : 2000 ≤ P0 := by dsimp [P0]; omega
  have hL_gt : P0 + 1 < L := by
    have h1 : ((range (L - 1)).filter (fun k => ¬ ((run k ∈ I π₀) ↔ (run (k + 1) ∈ I π₀)))).card ≤
        (range (L - 1)).card := card_filter_le _ _
    rw [card_range] at h1
    have h2 : P0 + 1 < (10 * P0) ^ (2 * J + 10) := by
      have : (10 * P0) ^ 1 ≤ (10 * P0) ^ (2 * J + 10) := Nat.pow_le_pow_right (by omega) (by omega)
      simp at this; omega
    omega
  have halt_init : (10 * P0) ^ (J + 2 - (fullSet I run P0 L).card) ≤ (altSet I run π₀ P0 L).card := by
    have hsub : (range (L - 1)).filter (fun k => ¬ ((run k ∈ I π₀) ↔ (run (k + 1) ∈ I π₀))) ⊆
        range P0 ∪ altSet I run π₀ P0 L := by
      intro k hk
      rw [mem_filter, mem_range] at hk
      simp only [mem_union, mem_range, altSet, mem_filter, mem_Ico]
      by_cases hkP : k < P0
      · exact Or.inl hkP
      · exact Or.inr ⟨⟨by omega, hk.1⟩, hk.2⟩
    have hc := card_le_card hsub
    have hu := card_union_le (range P0) (altSet I run π₀ P0 L)
    rw [card_range] at hu
    have hexp : J + 2 - (fullSet I run P0 L).card + 1 ≤ 2 * J + 10 := by omega
    have hpow : (10 * P0) ^ (J + 2 - (fullSet I run P0 L).card) * (10 * P0) ≤
        (10 * P0) ^ (2 * J + 10) := by
      rw [← pow_succ]; exact Nat.pow_le_pow_right (by omega) hexp
    have hge1 : 1 ≤ (10 * P0) ^ (J + 2 - (fullSet I run P0 L).card) := Nat.one_le_pow _ _ (by omega)
    have hmul : (10 * P0) ^ (J + 2 - (fullSet I run P0 L).card) + P0 ≤
        (10 * P0) ^ (J + 2 - (fullSet I run P0 L).card) * (10 * P0) := by nlinarith
    change (10 * P0) ^ (2 * J + 10) ≤ _ at hcontra
    linarith
  obtain ⟨lo, mid, hi, hlo_P0, hlomid, hmidhi, hhiL, hmiss, htop_alt, halt_win⟩ :=
    shrink_window I run π₀ L P0 L le_rfl le_rfl halt_init
  set Full := fullSet I run lo hi
  have hπ0_not_full : π₀ ∉ Full := not_mem_fullSet_of_alt I run π₀ halt_win
  set P := w (run lo)
  set R := w (run mid)
  set Q := 2 * w (run (hi - 1))
  have hmid_lo : P0 ≤ mid - lo := by
    have h1 := hmiss π₀ hπ0_not_full
    change P0 ≤ _ at h1
    have h2 := card_filter_le (Ico lo mid) (fun k => run k ∉ I π₀)
    rw [Nat.card_Ico] at h2
    exact le_trans h1 h2
  have htop_take : P0 ≤ ((Ico mid hi).filter (fun k => run k ∈ I π₀)).card := by
    have h1 := card_take_ge_half_alt I run π₀ mid hi
    change 2 * P0 ≤ _ at htop_alt
    exact Nat.le_of_mul_le_mul_left (le_trans htop_alt h1) (by decide)
  have hP_ge : 2 ^ P0 ≤ P := by
    have := run_pow hrun (lo := 0) (d := lo) (by omega)
    simp only [zero_add] at this
    have h0 := hw1 (run 0)
    have h2 : 2 ^ P0 ≤ 2 ^ lo := Nat.pow_le_pow_right (by omega) hlo_P0
    have : 2 ^ lo ≤ w (run lo) := by rw [this]; nlinarith
    exact le_trans h2 this
  have hP_pos : 1 ≤ P := hw1 _
  set K_blk := 2 ^ (mid - lo - 2)
  have hK_blk_ge : 2 ^ (P0 - 2) ≤ K_blk := Nat.pow_le_pow_right (by omega) (by omega)
  have hR_eq : R = 2 ^ (mid - lo) * P := by
    have := run_pow hrun (lo := lo) (d := mid - lo) (by omega)
    rwa [show lo + (mid - lo) = mid by omega] at this
  have hR_K : R = 4 * K_blk * P := by
    rw [hR_eq]
    have : 2 ^ (mid - lo) = 4 * 2 ^ (mid - lo - 2) := by
      have : 2 ^ (mid - lo) = 2 ^ 2 * 2 ^ (mid - lo - 2) := by
        rw [← pow_add, show 2 + (mid - lo - 2) = mid - lo by omega]
      simpa using this
    rw [this]
  have hR4 : R / 4 = K_blk * P := by
    rw [hR_K, show 4 * K_blk * P = 4 * (K_blk * P) by ring, Nat.mul_div_right _ (by omega)]
  have hbits_lt_n : ∀ π, ∀ x ∈ pathBits a I w π, x < n := by
    intro π x hx
    have hval_bits : 2 ^ a π * ∏ s ∈ I π, (2 ^ w s + 1) = ∑ y ∈ pathBits a I w π, 2 ^ y := by
      dsimp [pathBits]
      rw [prod_two_pow_add_one, mul_sum, sum_image]
      · apply sum_congr rfl; intro T _; rw [pow_add]
      · intro T₁ _ T₂ _ heq; exact sum_inj hw1 hw2 (Nat.add_left_cancel heq)
    have h1 : 2 ^ x ≤ 2 ^ a π * ∏ s ∈ I π, (2 ^ w s + 1) := by
      rw [hval_bits]; exact single_le_sum (fun _ _ => Nat.zero_le _) hx
    have h2 : 2 ^ a π * ∏ s ∈ I π, (2 ^ w s + 1) ≤
        ∑ π', 2 ^ a π' * ∏ s ∈ I π', (2 ^ w s + 1) :=
      single_le_sum (f := fun π' => 2 ^ a π' * ∏ s ∈ I π', (2 ^ w s + 1))
        (fun _ _ => Nat.zero_le _) (mem_univ π)
    have hpos : 1 ≤ 2 ^ n := Nat.one_le_pow _ _ (by omega)
    have h3 : 2 ^ x < 2 ^ n := by omega
    exact (Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).mp h3
  -- 选取 x₀
  obtain ⟨x0, hx0_bits, hx0_gt, hx0_lt_n, hx0_far⟩ :=
    pick_x0 hw1 hw2 hbits_lt_n hrun hlomid hmidhi hhiL π₀ htop_take
  change R / 4 < x0 at hx0_gt
  change x0 + R / 4 < n at hx0_lt_n
  change ∀ π ∈ Full, ∀ T ∈ ((I π).filter (fun s => Q ≤ w s)).powerset,
    ((a π + ∑ s ∈ T, w s) + R / 4 < x0 ∨ x0 + R / 4 < a π + ∑ s ∈ T, w s) ∧
    ((a π + ∑ s ∈ T, w s + Q) + R / 4 < x0 ∨ x0 + R / 4 < a π + ∑ s ∈ T, w s + Q) at hx0_far
  set b0 := x0 / P
  have hb0_ge : K_blk ≤ b0 := by
    have h1 : K_blk * P < x0 := by rw [← hR4]; exact hx0_gt
    have h2 := mul_div_add_mod' x0 P
    change b0 * P + x0 % P = x0 at h2
    have h3 := Nat.mod_lt x0 hP_pos
    have : K_blk * P < (b0 + 1) * P := by linarith
    have := Nat.lt_of_mul_lt_mul_right this
    omega
  have hK_blk_10 : 10 ≤ K_blk := by
    have : 2 ^ 4 ≤ 2 ^ (P0 - 2) := Nat.pow_le_pow_right (by omega) (by omega)
    norm_num at this; omega
  set Win := Ico (b0 - K_blk + 2) (b0 + K_blk - 2)
  have hWin_bounds : ∀ b ∈ Win, x0 + P ≤ b * P + R / 4 ∧ (b + 1) * P ≤ x0 + R / 4 := by
    intro b hb
    rw [mem_Ico] at hb
    have hb1 : b0 + 2 ≤ b + K_blk := by omega
    have hb2 : b + 2 ≤ b0 + K_blk := by omega
    have hmul1 : (b0 + 2) * P ≤ (b + K_blk) * P := Nat.mul_le_mul_right P hb1
    have hmul2 : (b + 2) * P ≤ (b0 + K_blk) * P := Nat.mul_le_mul_right P hb2
    have hdm := mul_div_add_mod' x0 P
    change b0 * P + x0 % P = x0 at hdm
    have hmod := Nat.mod_lt x0 hP_pos
    have he1 : (b0 + 2) * P = b0 * P + 2 * P := by ring
    have he2 : (b + K_blk) * P = b * P + K_blk * P := by ring
    have he3 : (b + 2) * P = b * P + 2 * P := by ring
    have he4 : (b0 + K_blk) * P = b0 * P + K_blk * P := by ring
    have he5 : (b + 1) * P = b * P + P := by ring
    rw [hR4]
    constructor <;> omega
  -- 全取路径在 Win 上数字恒定
  set D := ∑ π ∈ Full, pathDigit a I w P π b0
  have hFull_const : ∀ b ∈ Win, ∑ π ∈ Full, pathDigit a I w P π b = D := by
    intro b hb
    apply sum_congr rfl
    intro π hπ
    have hbWin := hWin_bounds b hb
    have hb0Win : b0 ∈ Win := mem_Ico.mpr ⟨by omega, by omega⟩
    have hb0B := hWin_bounds b0 hb0Win
    by_cases hex : ∃ T ∈ ((I π).filter (fun s => Q ≤ w s)).powerset,
        a π + ∑ s ∈ T, w s ≤ x0 ∧ x0 < a π + ∑ s ∈ T, w s + Q
    · obtain ⟨T, hT, h1, h2⟩ := hex
      have hs1 : a π + ∑ s ∈ T, w s + R / 4 < x0 := by
        rcases (hx0_far π hπ T hT).1 with h | h
        · exact h
        · omega
      have hs2 : x0 + R / 4 < a π + ∑ s ∈ T, w s + Q := by
        rcases (hx0_far π hπ T hT).2 with h | h
        · omega
        · exact h
      rw [(full_pathDigit_eq hw1 hw2 hrun (by omega) hhiL hπ b).1 T hT
            ⟨by change _ + P ≤ b * P; omega, by change (b + 1) * P ≤ _ + Q; omega⟩,
          (full_pathDigit_eq hw1 hw2 hrun (by omega) hhiL hπ b0).1 T hT
            ⟨by change _ + P ≤ b0 * P; omega, by change (b0 + 1) * P ≤ _ + Q; omega⟩]
    · push Not at hex
      have hall : ∀ b' ∈ Win, ∀ T ∈ ((I π).filter (fun s => Q ≤ w s)).powerset,
          a π + ∑ s ∈ T, w s + 2 * w (run (hi - 1)) ≤ b' * w (run lo) ∨
          (b' + 1) * w (run lo) ≤ a π + ∑ s ∈ T, w s := by
        intro b' hb' T hT
        have hb'B := hWin_bounds b' hb'
        by_cases h1 : a π + ∑ s ∈ T, w s ≤ x0
        · have h2 := hex T hT h1
          have h3 : a π + ∑ s ∈ T, w s + Q + R / 4 < x0 := by
            rcases (hx0_far π hπ T hT).2 with h | h
            · exact h
            · omega
          left; change a π + ∑ s ∈ T, w s + Q ≤ b' * P; omega
        · have h3 : x0 + R / 4 < a π + ∑ s ∈ T, w s := by
            rcases (hx0_far π hπ T hT).1 with h | h
            · omega
            · exact h
          right; change (b' + 1) * P ≤ a π + ∑ s ∈ T, w s; omega
      rw [(full_pathDigit_eq hw1 hw2 hrun (by omega) hhiL hπ b).2 (hall b hb),
          (full_pathDigit_eq hw1 hw2 hrun (by omega) hhiL hπ b0).2 (hall b0 hb0Win)]
  -- 未全取路径触及的块总数极少
  let _ : DecidableEq ι := Classical.decEq ι
  let Touched : ι → Finset ℕ := fun π => Win.filter (fun b => pathDigit a I w P π b ≠ 0)
  set AllTouched := (Finset.univ \ Full).biUnion Touched
  have hAll_bound : 100 * AllTouched.card < K_blk := by
    have h1 : 2 ^ P0 * AllTouched.card ≤ 16 * J * K_blk := by
      have hu := card_biUnion_le (s := Finset.univ \ Full) (t := Touched)
      calc 2 ^ P0 * AllTouched.card
          ≤ 2 ^ P0 * ∑ π ∈ Finset.univ \ Full, (Touched π).card := Nat.mul_le_mul_left _ hu
        _ = ∑ π ∈ Finset.univ \ Full, 2 ^ P0 * (Touched π).card := mul_sum _ _ _
        _ ≤ ∑ _π ∈ Finset.univ \ Full, 16 * K_blk := sum_le_sum (fun π hπ =>
            touched_bound_one hw1 hw2 hrun hlomid hmidhi hhiL (by omega) hmid_lo
              hWin_bounds (hmiss π (mem_sdiff.mp hπ).2))
        _ = (Finset.univ \ Full).card * (16 * K_blk) := by rw [sum_const, smul_eq_mul]
        _ ≤ J * (16 * K_blk) := Nat.mul_le_mul_right _ (card_le_univ _)
        _ = 16 * J * K_blk := by ring
    have h2 : 1600 * J < 2 ^ P0 := by
      have := two_pow_gt_linear J; dsimp [P0]; omega
    have h3 : 2 ^ P0 * (100 * AllTouched.card) < 2 ^ P0 * K_blk := by
      have hKpos : 0 < K_blk := by omega
      calc 2 ^ P0 * (100 * AllTouched.card) = 100 * (2 ^ P0 * AllTouched.card) := by rw [mul_left_comm]
        _ ≤ 100 * (16 * J * K_blk) := Nat.mul_le_mul_left _ h1
        _ = (1600 * J) * K_blk := by ring
        _ < 2 ^ P0 * K_blk := Nat.mul_lt_mul_of_pos_right h2 hKpos
    exact Nat.lt_of_mul_lt_mul_left h3
  -- 找 (bL, bL+1) 和 bR
  have hex_bL : ∃ bL ∈ Ico (b0 - K_blk + 2) (b0 - 1), bL ∉ AllTouched ∧ bL + 1 ∉ AllTouched := by
    set Lcand := Ico (b0 - K_blk + 2) (b0 - 1)
    set Lbad := AllTouched ∪ AllTouched.image (· - 1)
    have hlt : Lbad.card < Lcand.card := by
      have h1 : Lbad.card ≤ AllTouched.card + (AllTouched.image (· - 1)).card :=
        card_union_le AllTouched (AllTouched.image (· - 1))
      have h2 := card_image_le (s := AllTouched) (f := (· - 1))
      have h3 : Lcand.card = K_blk - 3 := by rw [Nat.card_Ico]; omega
      omega
    have hneL : (Lcand \ Lbad).Nonempty :=
      sdiff_nonempty.mpr (fun hsub => by have := card_le_card hsub; omega)
    obtain ⟨bL, hbL⟩ := hneL
    rw [mem_sdiff] at hbL
    refine ⟨bL, hbL.1, fun h => hbL.2 (mem_union_left _ h), fun h => hbL.2 (mem_union_right _ ?_)⟩
    exact mem_image.mpr ⟨bL + 1, h, by omega⟩
  obtain ⟨bL, hbL_mem, hbL0, hbL1⟩ := hex_bL
  have hex_bR : ∃ bR ∈ Ico (b0 + 1) (b0 + K_blk - 2), bR ∉ AllTouched := by
    set Rcand := Ico (b0 + 1) (b0 + K_blk - 2)
    have hlt : AllTouched.card < Rcand.card := by
      have : Rcand.card = K_blk - 3 := by rw [Nat.card_Ico]; omega
      omega
    have hneR : (Rcand \ AllTouched).Nonempty :=
      sdiff_nonempty.mpr (fun hsub => by have := card_le_card hsub; omega)
    obtain ⟨bR, hbR⟩ := hneR
    rw [mem_sdiff] at hbR
    exact ⟨bR, hbR.1, hbR.2⟩
  obtain ⟨bR, hbR_mem, hbR0⟩ := hex_bR
  -- 基 Z = 2^P 进位矛盾
  set Z := 2 ^ P
  have hZ_gt_J : J < Z := by
    have h1 : J < P0 := by dsimp [P0]; omega
    have h2 : P0 < 2 ^ P0 := Nat.lt_two_pow_self
    have h3 : P < 2 ^ P := Nat.lt_two_pow_self
    omega
  have hZ2 : 2 ≤ Z := by omega
  set M := n / P + 1
  let Sseq : ℕ → ℕ := fun k => ∑ π : ι, pathDigit a I w P π k
  have hS_sum : ∑ k ∈ range M, Sseq k * Z ^ k = 2 ^ n - 1 := by
    rw [← hsum]
    calc ∑ k ∈ range M, Sseq k * Z ^ k
        = ∑ k ∈ range M, ∑ π : ι, pathDigit a I w P π k * Z ^ k := by
          apply sum_congr rfl; intro k _; dsimp [Sseq]; rw [sum_mul]
      _ = ∑ π : ι, ∑ k ∈ range M, pathDigit a I w P π k * Z ^ k := sum_comm
      _ = ∑ π : ι, 2 ^ a π * ∏ s ∈ I π, (2 ^ w s + 1) := by
          apply sum_congr rfl; intro π _
          exact (val_eq_sum_pathDigit a I w hw1 hw2 π (fun x hx => by
            have := Nat.div_le_div_right (c := P) (le_of_lt (hbits_lt_n π x hx))
            dsimp [M]; omega)).symm
  have hS_le : ∀ k, Sseq k ≤ J * (Z - 1) := by
    intro k
    calc Sseq k = ∑ π : ι, pathDigit a I w P π k := rfl
      _ ≤ ∑ _π : ι, (Z - 1) := sum_le_sum (fun π _ => Nat.le_sub_one_of_lt (pathDigit_lt a I w hP_pos π k))
      _ = J * (Z - 1) := by rw [sum_const, card_univ, smul_eq_mul]
  have hWin_sub : ∀ k, bL ≤ k → k ≤ bR → k ∈ Win := by
    intro k hk1 hk2; rw [mem_Ico] at hbL_mem hbR_mem ⊢; omega
  have hk_n : ∀ k, bL ≤ k → k ≤ bR → (k + 1) * P ≤ n := by
    intro k hk1 hk2; have := (hWin_bounds k (hWin_sub k hk1 hk2)).2; omega
  have hk_M : ∀ k, bL ≤ k → k ≤ bR → k < M := by
    intro k hk1 hk2
    have hkn := hk_n k hk1 hk2
    have h1 : k + 1 ≤ n / P := (Nat.le_div_iff_mul_le hP_pos).mpr hkn
    dsimp [M]; omega
  have hcarry_eq : ∀ k, bL ≤ k → k ≤ bR →
      carrySeq Z Sseq k + Sseq k = Z * carrySeq Z Sseq (k + 1) + (Z - 1) := by
    intro k hk1 hk2
    have hmod := carrySeq_mod_eq Z hZ2 Sseq M (2 ^ n - 1) hS_sum k (hk_M k hk1 hk2)
    have hdig := two_pow_sub_one_digit P n k hP_pos (hk_n k hk1 hk2)
    change (carrySeq Z Sseq k + Sseq k) % Z = ((2 ^ n - 1) / Z ^ k) % Z at hmod
    rw [hdig] at hmod
    have hdm := Nat.div_add_mod (carrySeq Z Sseq k + Sseq k) Z
    change Z * carrySeq Z Sseq (k + 1) + (carrySeq Z Sseq k + Sseq k) % Z = carrySeq Z Sseq k + Sseq k at hdm
    rw [hmod] at hdm; exact hdm.symm
  have hS_split : ∀ k, Sseq k = (∑ π ∈ Full, pathDigit a I w P π k) +
      (∑ π ∈ Finset.univ \ Full, pathDigit a I w P π k) := by
    intro k; dsimp [Sseq]
    rw [← sum_union disjoint_sdiff, union_sdiff_of_subset (subset_univ Full)]
  have hnotTouched_zero : ∀ k ∈ Win, k ∉ AllTouched → Sseq k = D := by
    intro k hkWin hnot
    rw [hS_split k, hFull_const k hkWin]
    have h0 : ∑ π ∈ Finset.univ \ Full, pathDigit a I w P π k = 0 := by
      apply sum_eq_zero; intro π hπ; by_contra hne
      exact hnot (mem_biUnion.mpr ⟨π, hπ, mem_filter.mpr ⟨hkWin, hne⟩⟩)
    omega
  have hb0_ge_D : D + 1 ≤ Sseq b0 := by
    have hb0Win : b0 ∈ Win := hWin_sub b0 (by rw [mem_Ico] at hbL_mem; omega)
      (by rw [mem_Ico] at hbR_mem; omega)
    rw [hS_split b0, hFull_const b0 hb0Win]
    have hpos : 1 ≤ pathDigit a I w P π₀ b0 := by
      have hx_mem : x0 ∈ (pathBits a I w π₀).filter (fun x => x / P = b0) :=
        mem_filter.mpr ⟨hx0_bits, rfl⟩
      have h1 : 2 ^ (x0 % P) ≤ pathDigit a I w P π₀ b0 :=
        single_le_sum (f := fun x => 2 ^ (x % P)) (fun _ _ => Nat.zero_le _) hx_mem
      have h2 : 1 ≤ 2 ^ (x0 % P) := Nat.one_le_pow _ _ (by omega)
      omega
    have hπ0_sdiff : π₀ ∈ Finset.univ \ Full := mem_sdiff.mpr ⟨mem_univ _, hπ0_not_full⟩
    have hle : pathDigit a I w P π₀ b0 ≤ ∑ π ∈ Finset.univ \ Full, pathDigit a I w P π b0 :=
      single_le_sum (f := fun π => pathDigit a I w P π b0) (fun _ _ => Nat.zero_le _) hπ0_sdiff
    omega
  exact carry_contradiction hZ2
    ⟨by rw [mem_Ico] at hbL_mem; omega, by rw [mem_Ico] at hbR_mem; omega⟩
    (fun k _ _ => lt_of_le_of_lt (carrySeq_le Z J (by omega) Sseq hS_le k) hZ_gt_J)
    hcarry_eq
    (fun k hk1 hk2 => by rw [hS_split k, hFull_const k (hWin_sub k hk1 hk2)]; omega)
    (hnotTouched_zero bL (hWin_sub bL le_rfl (by rw [mem_Ico] at hbL_mem hbR_mem; omega)) hbL0)
    (hnotTouched_zero (bL + 1) (hWin_sub (bL + 1) (by omega) (by rw [mem_Ico] at hbL_mem hbR_mem; omega)) hbL1)
    (hnotTouched_zero bR (hWin_sub bR (by rw [mem_Ico] at hbL_mem hbR_mem; omega) le_rfl) hbR0)
    hb0_ge_D

end MainProof

end Scholz.Alt13
