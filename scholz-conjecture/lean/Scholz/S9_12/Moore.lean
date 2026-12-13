module

public import Mathlib

@[expose] public section

/-!
# 第 12.3 节：没有四环、六环的二部图的边数上界

行侧点集 `A`、列侧点集 `B`、边集 `E ⊆ α × β`。若没有四环和六环，则
`e³ ≤ 8 V⁴`，其中 `e` 为 `A`、`B` 之间的边数，`V = |A| + |B|`。等价地 `e ≤ 2 V^{4/3}`。

证明照正文：反复删去度数小于 `e / V` 的顶点，留下最小度数至少 `t = e / V` 的非空子图；
从其中一个顶点出发，不立即折返的长度为三的路径到达互不相同的顶点。
-/

namespace Scholz.S9_12

open Finset

section Moore

variable {α β : Type*} [DecidableEq α] [DecidableEq β]

/-- 没有四环。 -/
def NoC4 (E : Finset (α × β)) : Prop :=
  ∀ a₁ a₂ : α, ∀ b₁ b₂ : β, a₁ ≠ a₂ → b₁ ≠ b₂ →
    (a₁, b₁) ∈ E → (a₁, b₂) ∈ E → (a₂, b₁) ∈ E → (a₂, b₂) ∈ E → False

/-- 没有六环：`a₁ b₁ a₂ b₂ a₃ b₃ a₁`。 -/
def NoC6 (E : Finset (α × β)) : Prop :=
  ∀ a₁ a₂ a₃ : α, ∀ b₁ b₂ b₃ : β, a₁ ≠ a₂ → a₁ ≠ a₃ → a₂ ≠ a₃ →
    b₁ ≠ b₂ → b₁ ≠ b₃ → b₂ ≠ b₃ →
    (a₁, b₁) ∈ E → (a₂, b₁) ∈ E → (a₂, b₂) ∈ E → (a₃, b₂) ∈ E →
    (a₃, b₃) ∈ E → (a₁, b₃) ∈ E → False

/-- 行侧顶点 `a` 在 `B` 中的邻点。 -/
def nbA (E : Finset (α × β)) (B : Finset β) (a : α) : Finset β := B.filter fun b => (a, b) ∈ E

/-- 列侧顶点 `b` 在 `A` 中的邻点。 -/
def nbB (E : Finset (α × β)) (A : Finset α) (b : β) : Finset α := A.filter fun a => (a, b) ∈ E

/-- `A`、`B` 之间的边数。 -/
def eCnt (E : Finset (α × β)) (A : Finset α) (B : Finset β) : ℕ := ∑ a ∈ A, (nbA E B a).card

lemma eCnt_eq_sum_B (E : Finset (α × β)) (A : Finset α) (B : Finset β) :
    eCnt E A B = ∑ b ∈ B, (nbB E A b).card := by
  unfold eCnt nbA nbB
  simp only [Finset.card_filter]
  exact Finset.sum_comm

lemma eCnt_erase_A (E : Finset (α × β)) (A : Finset α) (B : Finset β) {a : α} (ha : a ∈ A) :
    eCnt E A B = eCnt E (A.erase a) B + (nbA E B a).card := by
  unfold eCnt
  rw [← Finset.sum_erase_add _ _ ha]

lemma eCnt_erase_B (E : Finset (α × β)) (A : Finset α) (B : Finset β) {b : β} (hb : b ∈ B) :
    eCnt E A B = eCnt E A (B.erase b) + (nbB E A b).card := by
  rw [eCnt_eq_sum_B, eCnt_eq_sum_B, ← Finset.sum_erase_add _ _ hb]

lemma eCnt_empty_A (E : Finset (α × β)) (B : Finset β) : eCnt E ∅ B = 0 := by
  simp [eCnt]

/-- 删去度数小于 `t` 的顶点后留下最小度数至少 `t` 的非空子图。 -/
lemma exists_minDeg (E : Finset (α × β)) (t : ℝ) (ht : 0 ≤ t) :
    ∀ (k : ℕ) (A : Finset α) (B : Finset β), A.card + B.card = k →
      t * k ≤ eCnt E A B → 0 < eCnt E A B →
      ∃ A' ⊆ A, ∃ B' ⊆ B, 0 < eCnt E A' B' ∧
        (∀ a ∈ A', t ≤ (nbA E B' a).card) ∧ (∀ b ∈ B', t ≤ (nbB E A' b).card) := by
  intro k
  induction k with
  | zero =>
    intro A B hk _ hpos
    have hA : A = ∅ := Finset.card_eq_zero.mp (by omega)
    subst hA
    simp [eCnt_empty_A] at hpos
  | succ k ih =>
    intro A B hk hle hpos
    by_cases hA : ∃ a ∈ A, ((nbA E B a).card : ℝ) < t
    · obtain ⟨a, ha, hlt⟩ := hA
      have key := eCnt_erase_A E A B ha
      have hcard : (A.erase a).card + B.card = k := by
        rw [Finset.card_erase_of_mem ha]
        have : 1 ≤ A.card := Finset.card_pos.mpr ⟨a, ha⟩
        omega
      have hlt' : t * (k : ℝ) < eCnt E (A.erase a) B := by
        have h1 : (eCnt E A B : ℝ) = eCnt E (A.erase a) B + (nbA E B a).card := by
          exact_mod_cast key
        push_cast at hle
        nlinarith
      have hpos' : 0 < eCnt E (A.erase a) B := by
        have : (0 : ℝ) < eCnt E (A.erase a) B := lt_of_le_of_lt (by positivity) hlt'
        exact_mod_cast this
      obtain ⟨A', hA', B', hB', h⟩ := ih (A.erase a) B hcard hlt'.le hpos'
      exact ⟨A', hA'.trans (Finset.erase_subset _ _), B', hB', h⟩
    · push Not at hA
      by_cases hB : ∃ b ∈ B, ((nbB E A b).card : ℝ) < t
      · obtain ⟨b, hb, hlt⟩ := hB
        have key := eCnt_erase_B E A B hb
        have hcard : A.card + (B.erase b).card = k := by
          rw [Finset.card_erase_of_mem hb]
          have : 1 ≤ B.card := Finset.card_pos.mpr ⟨b, hb⟩
          omega
        have hlt' : t * (k : ℝ) < eCnt E A (B.erase b) := by
          have h1 : (eCnt E A B : ℝ) = eCnt E A (B.erase b) + (nbB E A b).card := by
            exact_mod_cast key
          push_cast at hle
          nlinarith
        have hpos' : 0 < eCnt E A (B.erase b) := by
          have : (0 : ℝ) < eCnt E A (B.erase b) := lt_of_le_of_lt (by positivity) hlt'
          exact_mod_cast this
        obtain ⟨A', hA', B', hB', h⟩ := ih A (B.erase b) hcard hlt'.le hpos'
        exact ⟨A', hA', B', hB'.trans (Finset.erase_subset _ _), h⟩
      · push Not at hB
        exact ⟨A, subset_refl _, B, subset_refl _, hpos, hA, hB⟩

/-- 从最小度数至少 `t ≥ 1` 的子图中一个行侧顶点出发数深度三的顶点。 -/
lemma depth_three_count (E : Finset (α × β)) (h4 : NoC4 E) (h6 : NoC6 E)
    (A : Finset α) (B : Finset β) (t : ℝ) (ht : 1 ≤ t)
    (hA : ∀ a ∈ A, t ≤ (nbA E B a).card) (hB : ∀ b ∈ B, t ≤ (nbB E A b).card)
    (x : α) (hx : x ∈ A) :
    t * (t - 1) * (t - 1) ≤ B.card := by
  classical
  set P : Finset (Σ _ : β, α) := (nbA E B x).sigma (fun y => (nbB E A y).erase x) with hP
  set F : (Σ _ : β, α) → Finset β := fun p => (nbA E B p.2).erase p.1 with hF
  have hmemP : ∀ p ∈ P, p.1 ∈ B ∧ (x, p.1) ∈ E ∧ p.2 ∈ A ∧ (p.2, p.1) ∈ E ∧ p.2 ≠ x := by
    intro p hp
    simp only [hP, Finset.mem_sigma, nbA, nbB, Finset.mem_filter, Finset.mem_erase] at hp
    exact ⟨hp.1.1, hp.1.2, hp.2.2.1, hp.2.2.2, hp.2.1⟩
  have hdisj : ∀ p ∈ P, ∀ p' ∈ P, p ≠ p' → Disjoint (F p) (F p') := by
    intro p hp p' hp' hne
    rw [Finset.disjoint_left]
    intro w hw hw'
    obtain ⟨y, z⟩ := p
    obtain ⟨y', z'⟩ := p'
    obtain ⟨hyB, hxy, hzA, hzy, hzx⟩ := hmemP _ hp
    obtain ⟨hyB', hxy', hzA', hzy', hzx'⟩ := hmemP _ hp'
    simp only [hF, nbA, Finset.mem_erase, Finset.mem_filter] at hw hw'
    obtain ⟨hwy, hwB, hzw⟩ := hw
    obtain ⟨hwy', hwB', hzw'⟩ := hw'
    simp only at hwy hzw hwy' hzw' hyB hxy hzA hzy hzx hyB' hxy' hzA' hzy' hzx'
    by_cases hyy : y = y'
    · subst hyy
      by_cases hzz : z = z'
      · subst hzz; exact hne rfl
      · exact h4 z z' y w hzz (Ne.symm hwy) hzy hzw hzy' hzw'
    · by_cases hzz : z = z'
      · subst hzz
        exact h4 x z y y' (Ne.symm hzx) hyy hxy hxy' hzy hzy'
      · exact h6 x z z' y w y' (Ne.symm hzx) (Ne.symm hzx') hzz (Ne.symm hwy) hyy hwy'
          hxy hzy hzw hzw' hzy' hxy'
  have hsub : P.biUnion F ⊆ B := by
    intro w hw
    simp only [Finset.mem_biUnion, hF, nbA, Finset.mem_erase, Finset.mem_filter] at hw
    obtain ⟨_, _, _, hwB, _⟩ := hw
    exact hwB
  have hsum : ∑ p ∈ P, (F p).card ≤ B.card := by
    rw [← Finset.card_biUnion hdisj]
    exact Finset.card_le_card hsub
  have hFp : ∀ p ∈ P, t - 1 ≤ ((F p).card : ℝ) := by
    intro p hp
    obtain ⟨hyB, _, hzA, hzy, _⟩ := hmemP p hp
    have hmem : p.1 ∈ nbA E B p.2 := by
      simp only [nbA, Finset.mem_filter]; exact ⟨hyB, hzy⟩
    have : (F p).card = (nbA E B p.2).card - 1 := Finset.card_erase_of_mem hmem
    have hpos : 1 ≤ (nbA E B p.2).card := Finset.card_pos.mpr ⟨_, hmem⟩
    rw [this, Nat.cast_sub hpos]
    have := hA p.2 hzA
    push_cast
    linarith
  have hPcard : t * (t - 1) ≤ (P.card : ℝ) := by
    rw [hP, Finset.card_sigma]
    push_cast
    have hy : ∀ y ∈ nbA E B x, t - 1 ≤ (((nbB E A y).erase x).card : ℝ) := by
      intro y hy
      simp only [nbA, Finset.mem_filter] at hy
      have hmem : x ∈ nbB E A y := by
        simp only [nbB, Finset.mem_filter]; exact ⟨hx, hy.2⟩
      have hpos : 1 ≤ (nbB E A y).card := Finset.card_pos.mpr ⟨_, hmem⟩
      rw [Finset.card_erase_of_mem hmem, Nat.cast_sub hpos]
      have := hB y hy.1
      push_cast
      linarith
    calc t * (t - 1) ≤ ((nbA E B x).card : ℝ) * (t - 1) := by
          apply mul_le_mul_of_nonneg_right (hA x hx) (by linarith)
      _ = ∑ y ∈ nbA E B x, (t - 1) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ y ∈ nbA E B x, (((nbB E A y).erase x).card : ℝ) := Finset.sum_le_sum hy
  calc t * (t - 1) * (t - 1) ≤ (P.card : ℝ) * (t - 1) :=
        mul_le_mul_of_nonneg_right hPcard (by linarith)
    _ = ∑ p ∈ P, (t - 1) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ p ∈ P, ((F p).card : ℝ) := Finset.sum_le_sum hFp
    _ ≤ B.card := by exact_mod_cast hsum

/-- 第 12.3 节：没有四环、六环的二部图满足 `e³ ≤ 8 V⁴`。 -/
theorem moore_bound (E : Finset (α × β)) (h4 : NoC4 E) (h6 : NoC6 E)
    (A : Finset α) (B : Finset β) :
    (eCnt E A B : ℝ) ^ 3 ≤ 8 * ((A.card + B.card : ℕ) : ℝ) ^ 4 := by
  set V : ℕ := A.card + B.card with hV
  set e : ℕ := eCnt E A B with he
  rcases Nat.eq_zero_or_pos e with h0 | hpos
  · rw [h0]; simp
  have hVpos : 0 < V := by
    by_contra hV0
    have hA : A = ∅ := Finset.card_eq_zero.mp (by omega)
    rw [he, hA, eCnt_empty_A] at hpos
    exact lt_irrefl 0 hpos
  have hVr : (0 : ℝ) < V := by exact_mod_cast hVpos
  set t : ℝ := (e : ℝ) / V with ht
  have htV : t * V = e := by rw [ht]; field_simp
  have ht0 : 0 ≤ t := by positivity
  obtain ⟨A', hA', B', hB', hpos', hdA, hdB⟩ :=
    exists_minDeg E t ht0 V A B hV.symm (by rw [htV]) hpos
  have htcube : t ^ 3 ≤ 8 * V := by
    by_cases ht2 : t ≤ 2
    · have : t ^ 3 ≤ 2 ^ 3 := pow_le_pow_left₀ ht0 ht2 3
      have hV1 : (1 : ℝ) ≤ V := by exact_mod_cast hVpos
      nlinarith
    · push Not at ht2
      obtain ⟨x, hx, _⟩ : ∃ x ∈ A', (nbA E B' x).card ≠ 0 := by
        by_contra hcon
        push Not at hcon
        have : eCnt E A' B' = 0 := Finset.sum_eq_zero hcon
        omega
      have hcnt := depth_three_count E h4 h6 A' B' t (by linarith) hdA hdB x hx
      have hB'le : (B'.card : ℝ) ≤ V := by
        have : B'.card ≤ B.card := Finset.card_le_card hB'
        have : B'.card ≤ V := by omega
        exact_mod_cast this
      have h1 : t ^ 3 < 4 * (t * (t - 1) * (t - 1)) := by
        have := mul_pos (mul_pos (by linarith : (0:ℝ) < t) (by linarith : (0:ℝ) < t - 2))
          (by linarith : (0:ℝ) < 3 * t - 2)
        nlinarith
      nlinarith
  have : (e : ℝ) ^ 3 = t ^ 3 * (V : ℝ) ^ 3 := by rw [← htV]; ring
  rw [this]
  have hV3 : (0 : ℝ) ≤ (V : ℝ) ^ 3 := by positivity
  calc t ^ 3 * (V : ℝ) ^ 3 ≤ (8 * V) * (V : ℝ) ^ 3 := mul_le_mul_of_nonneg_right htcube hV3
    _ = 8 * (V : ℝ) ^ 4 := by ring

/-- 所有边都在 `A × B` 中时，`eCnt` 就是边数。 -/
lemma eCnt_eq_card (E : Finset (α × β)) (A : Finset α) (B : Finset β)
    (hE : ∀ x ∈ E, x.1 ∈ A ∧ x.2 ∈ B) : eCnt E A B = E.card := by
  classical
  unfold eCnt
  rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (t := A) (fun x hx => (hE x hx).1)]
  apply Finset.sum_congr rfl
  intro a _
  symm
  apply Finset.card_bij (fun x _ => x.2)
  · intro x hx
    simp only [Finset.mem_filter] at hx
    simp only [nbA, Finset.mem_filter]
    refine ⟨(hE x hx.1).2, ?_⟩
    have : x = (a, x.2) := Prod.ext hx.2 rfl
    rw [← this]; exact hx.1
  · intro x hx y hy hxy
    simp only [Finset.mem_filter] at hx hy
    exact Prod.ext (hx.2.trans hy.2.symm) hxy
  · intro b hb
    simp only [nbA, Finset.mem_filter] at hb
    exact ⟨(a, b), by simp [hb.2], rfl⟩

end Moore

end Scholz.S9_12
