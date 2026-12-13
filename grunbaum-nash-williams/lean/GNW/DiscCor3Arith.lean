module

public import GNW.DiscCor3

@[expose] public section

/-!
# 推论 3 的配对算术

无略过点的平行列 `p_1, …, p_K, q_K, …, q_1`（`p_i = t (i-1)`、`q_i = t (2K-i)`）上：

* `strip K 0 0` 就是 `direct K`，`stripFold K 0 0 1 K` 就是 `fold K`；
* 旋转一位（新第 `j` 个端点是原第 `j+1` 个）后，最外一对 `q_1, p_1` 落在末尾两位，
  其余是 `K-1` 对的平行列，折返段编号减一；
* 旋转 `K` 位把内外对调：`stripFold s e` 变成 `stripFold (K+1-e) (K+1-s)`；
* 略过点：`s_T`（末位）直接去掉；`s_B`（第 `K` 位）先旋转 `K+1` 位使它落在末位再去掉，
  剩下的是内外对调的平行列。
-/

open Classical

namespace GNW

namespace C3

/-- 无略过点时的折返段配对。 -/
abbrev sfold (K s e : ℕ) (hs : 1 ≤ s) (hse : s < e) (heK : e ≤ K) : Pairing (2 * K) :=
  Pairing.stripFold K 0 0 (Nat.zero_le 1) (Nat.zero_le 1) s e hs hse heK

/-! ## 值的分段描述 -/

/-- 平行列配对的值按段写出。 -/
private lemma stripNat_cases (K e1 j : ℕ) :
    (j < K ∧ stripNat K e1 j = 2 * K + e1 - 1 - j) ∨
    (K ≤ j ∧ j < K + e1 ∧ stripNat K e1 j = j) ∨
    (K + e1 ≤ j ∧ j < 2 * K + e1 ∧ stripNat K e1 j = 2 * K + e1 - 1 - j) ∨
    (2 * K + e1 ≤ j ∧ stripNat K e1 j = j) := by
  unfold stripNat
  split_ifs <;> omega

/-- 折返段配对的值按段写出（段外与平行列相同）。 -/
private lemma stripFoldNat_cases (K e1 s e j : ℕ) (hs : 1 ≤ s) (hse : s < e) (heK : e ≤ K) :
    (j + 1 = s ∧ stripFoldNat K e1 s e j = s) ∨
    (j = s ∧ stripFoldNat K e1 s e j = s - 1) ∨
    (s + 1 ≤ j ∧ j + 1 ≤ e ∧ stripFoldNat K e1 s e j = 2 * K + e1 + 1 - j) ∨
    (j + e = 2 * K + e1 + 1 ∧ stripFoldNat K e1 s e j = 2 * K + e1 - e) ∨
    (j + e = 2 * K + e1 ∧ stripFoldNat K e1 s e j = 2 * K + e1 - e + 1) ∨
    (2 * K + e1 + 2 ≤ j + e ∧ j + s ≤ 2 * K + e1 ∧
      stripFoldNat K e1 s e j = 2 * K + e1 + 1 - j) ∨
    ((j + 2 ≤ s ∨ (e ≤ j ∧ j + e < 2 * K + e1) ∨ 2 * K + e1 < j + s) ∧
      stripFoldNat K e1 s e j = stripNat K e1 j) := by
  unfold stripFoldNat
  split_ifs
  all_goals first
    | exact Or.inl ⟨by omega, rfl⟩
    | exact Or.inr (Or.inl ⟨by omega, rfl⟩)
    | exact Or.inr (Or.inr (Or.inl ⟨by omega, by omega, rfl⟩))
    | exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, rfl⟩)))
    | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, rfl⟩))))
    | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega, rfl⟩)))))
    | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, rfl⟩)))))

private lemma directNat_eq (k j : ℕ) : directNat k j = 2 * k - 1 - j := rfl

private lemma mod_cases_two (x m : ℕ) (h : x < 2 * m) :
    (x < m ∧ x % m = x) ∨ (m ≤ x ∧ x % m = x - m) := by
  by_cases hx : x < m
  · exact Or.inl ⟨hx, Nat.mod_eq_of_lt hx⟩
  · right
    refine ⟨by omega, ?_⟩
    rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]

/-- 末尾加一对后的值（`ℕ` 上的公式）。 -/
private def extNat (m : ℕ) (f : ℕ → ℕ) (x : ℕ) : ℕ :=
  if x < m then f x else if x = m then m + 1 else m

private lemma extNat_cases (m : ℕ) (f : ℕ → ℕ) (x : ℕ) :
    (x < m ∧ extNat m f x = f x) ∨ (x = m ∧ extNat m f x = m + 1) ∨
    (m < x ∧ extNat m f x = m) := by
  unfold extNat
  split_ifs <;> omega

private lemma extendLast_val {m : ℕ} (P : Pairing m) (f : ℕ → ℕ)
    (hf : ∀ i : Fin m, (P.π i : ℕ) = f i) (i : Fin (m + 2)) :
    (P.extendLast.π i : ℕ) = extNat m f i := by
  unfold extNat
  split_ifs with h h'
  · rw [← hf ⟨i, h⟩]
    simp [Pairing.extendLast, h]
  · simp [Pairing.extendLast, h']
  · simp [Pairing.extendLast, h, h']

/-- 旋转后的值：用 `ℕ` 上的公式核对。 -/
private lemma rot_val {n : ℕ} (P : Pairing n) (k j : Fin n) (f : ℕ → ℕ) (x c y : ℕ)
    (hf : ∀ i : Fin n, (P.π i : ℕ) = f i) (hx : (j : ℕ) = x) (hk : (k : ℕ) = c) (hy : y < n)
    (h : ∀ a b : ℕ, a < n → b < n → x < n → (a = x + c ∨ a + n = x + c) →
      (b = y + c ∨ b + n = y + c) → f a = b) :
    ((P.rotate k).π j : ℕ) = y := by
  have e : (P.rotate k).π j = ⟨y, hy⟩ := by
    rw [Pairing.rotate_π_eq_iff, Fin.ext_iff, hf]
    have h1 := Pairing.rot_val_cases k j
    have h2 := Pairing.rot_val_cases k ⟨y, hy⟩
    have hj := j.isLt
    dsimp only at h2
    exact h _ _ (Fin.isLt _) (Fin.isLt _) (by omega) (by omega) (by omega)
  rw [e]

private lemma rot_eq {n : ℕ} (P Q : Pairing n) (k j : Fin n) (f g : ℕ → ℕ) (x c : ℕ)
    (hf : ∀ i : Fin n, (P.π i : ℕ) = f i) (hg : (Q.π j : ℕ) = g x) (hx : (j : ℕ) = x)
    (hk : (k : ℕ) = c)
    (h : ∀ a b : ℕ, a < n → b < n → x < n → g x < n → (a = x + c ∨ a + n = x + c) →
      (b = g x + c ∨ b + n = g x + c) → f a = b) :
    (P.rotate k).π j = Q.π j := by
  have hy : g x < n := by rw [← hg]; exact (Q.π j).isLt
  apply Fin.ext
  rw [hg]
  exact rot_val P k j f x c (g x) hf hx hk hy (fun a b ha hb hx' => h a b ha hb hx' hy)

/-! ## 无略过点时 -/

lemma strip00_π (K : ℕ) (j : Fin (2 * K)) :
    (Pairing.strip K 0 0 (Nat.zero_le 1) (Nat.zero_le 1)).π j = (Pairing.direct K).π j := by
  apply Fin.ext
  show stripNat K 0 j = directNat K j
  have hj := j.isLt
  have h1 := stripNat_cases K 0 j
  have h2 := directNat_eq K j
  omega

lemma sfold_full_π (K : ℕ) (hK : 2 ≤ K) (j : Fin (2 * K)) :
    (sfold K 1 K le_rfl (by omega) le_rfl).π j = (Pairing.fold K hK).π j := by
  apply Fin.ext
  show stripFoldNat K 0 1 K j = foldNat K j
  have hj := j.isLt
  have h1 := stripFoldNat_cases K 0 1 K j le_rfl (by omega) le_rfl
  have h2 := stripNat_cases K 0 j
  unfold foldNat
  split_ifs <;> omega

/-! ## 旋转一位 -/

lemma rot1_direct_π (K' : ℕ) (hK : 1 ≤ K') (j : Fin (2 * K' + 2)) :
    ((Pairing.direct (K' + 1)).rotate ⟨1, by omega⟩).π j =
      ((Pairing.direct K').extendLast).π j := by
  refine rot_eq _ _ _ _ (directNat (K' + 1)) (extNat (2 * K') (directNat K')) (j : ℕ) 1
    ?_ ?_ ?_ ?_ ?_
  · intro i; rfl
  · refine extendLast_val _ _ ?_ j
    intro i; rfl
  · rfl
  · rfl
  · intro a b ha hb hx _ h1 h2
    have h3 := extNat_cases (2 * K') (directNat K') j
    have h4 := directNat_eq (K' + 1) a
    have h5 := directNat_eq K' j
    omega

lemma rot1_sfold_π (K' s e : ℕ) (hs : 2 ≤ s) (hse : s < e) (heK : e ≤ K' + 1)
    (j : Fin (2 * K' + 2)) :
    ((sfold (K' + 1) s e (by omega) hse heK).rotate ⟨1, by omega⟩).π j =
      ((sfold K' (s - 1) (e - 1) (by omega) (by omega) (by omega)).extendLast).π j := by
  refine rot_eq _ _ _ _ (stripFoldNat (K' + 1) 0 s e)
    (extNat (2 * K') (stripFoldNat K' 0 (s - 1) (e - 1))) (j : ℕ) 1 ?_ ?_ ?_ ?_ ?_
  · intro i; rfl
  · refine extendLast_val _ _ ?_ j
    intro i; rfl
  · rfl
  · rfl
  · intro a b ha hb hx _ h1 h2
    have A := stripFoldNat_cases (K' + 1) 0 s e a (by omega) hse heK
    have B := stripNat_cases (K' + 1) 0 a
    have C := stripFoldNat_cases K' 0 (s - 1) (e - 1) j (by omega) (by omega) (by omega)
    have D := stripNat_cases K' 0 j
    have E := extNat_cases (2 * K') (stripFoldNat K' 0 (s - 1) (e - 1)) j
    omega

lemma rot1_inBlock (K' s e : ℕ) (hs : 2 ≤ s) (hse : s < e) (heK : e ≤ K' + 1) (j : ℕ)
    (hj : j < 2 * K') :
    InBlock (K' + 1) 0 s e ((j + 1) % (2 * K' + 2)) ↔ InBlock K' 0 (s - 1) (e - 1) j := by
  rw [Nat.mod_eq_of_lt (by omega : j + 1 < 2 * K' + 2)]
  unfold InBlock
  constructor <;> intro h <;> omega

/-- 最外一对（`q_1` 在第 `2K-1` 位、`p_1` 在第 `0` 位）不在折返段中（`s ≥ 2`）。 -/
lemma outer_notInBlock (K s e : ℕ) (hs : 2 ≤ s) (hse : s < e) (heK : e ≤ K) :
    ¬ InBlock K 0 s e (2 * K - 1) ∧ ¬ InBlock K 0 s e 0 := by
  unfold InBlock
  constructor <;> omega

/-! ## 旋转 `K` 位（内外对调） -/

lemma rotK_direct_π (K : ℕ) (hK : 1 ≤ K) (j : Fin (2 * K)) :
    ((Pairing.direct K).rotate ⟨K, by omega⟩).π j = (Pairing.direct K).π j := by
  refine rot_eq _ _ _ _ (directNat K) (directNat K) (j : ℕ) K ?_ ?_ ?_ ?_ ?_
  · intro i; rfl
  · rfl
  · rfl
  · rfl
  · intro a b ha hb hx _ h1 h2
    have h3 := directNat_eq K a
    have h4 := directNat_eq K j
    omega

lemma rotK_sfold_π (K s e : ℕ) (hs : 1 ≤ s) (hse : s < e) (heK : e ≤ K) (j : Fin (2 * K)) :
    ((sfold K s e hs hse heK).rotate ⟨K, by omega⟩).π j =
      (sfold K (K + 1 - e) (K + 1 - s) (by omega) (by omega) (by omega)).π j := by
  refine rot_eq _ _ _ _ (stripFoldNat K 0 s e) (stripFoldNat K 0 (K + 1 - e) (K + 1 - s))
    (j : ℕ) K ?_ ?_ ?_ ?_ ?_
  · intro i; rfl
  · rfl
  · rfl
  · rfl
  · intro a b ha hb hx _ h1 h2
    have A := stripFoldNat_cases K 0 s e a hs hse heK
    have B := stripNat_cases K 0 a
    have C := stripFoldNat_cases K 0 (K + 1 - e) (K + 1 - s) j (by omega) (by omega) (by omega)
    have D := stripNat_cases K 0 j
    omega

lemma rotK_inBlock (K s e : ℕ) (hs : 1 ≤ s) (hse : s < e) (heK : e ≤ K) (j : ℕ) (hj : j < 2 * K) :
    InBlock K 0 s e ((j + K) % (2 * K)) ↔ InBlock K 0 (K + 1 - e) (K + 1 - s) j := by
  rcases mod_cases_two (j + K) (2 * K) (by omega) with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
    rw [h2] <;> unfold InBlock <;> constructor <;> intro h <;> omega

/-! ## 略过点 `s_T`（末位） -/

lemma strip_sT (K e1 : ℕ) (he1 : e1 ≤ 1) :
    (Pairing.strip K e1 1 he1 le_rfl).π ⟨2 * K + e1, by omega⟩ = ⟨2 * K + e1, by omega⟩ := by
  apply Fin.ext
  show stripNat K e1 (2 * K + e1) = 2 * K + e1
  have h1 := stripNat_cases K e1 (2 * K + e1)
  omega

lemma sfold_sT (K e1 s e : ℕ) (he1 : e1 ≤ 1) (hs : 1 ≤ s) (hse : s < e) (heK : e ≤ K) :
    (Pairing.stripFold K e1 1 he1 le_rfl s e hs hse heK).π ⟨2 * K + e1, by omega⟩ =
      ⟨2 * K + e1, by omega⟩ := by
  apply Fin.ext
  show stripFoldNat K e1 s e (2 * K + e1) = 2 * K + e1
  have A := stripFoldNat_cases K e1 s e (2 * K + e1) hs hse heK
  have B := stripNat_cases K e1 (2 * K + e1)
  omega

lemma strip_dropT_π (K e1 : ℕ) (he1 : e1 ≤ 1) (j : Fin (2 * K + e1)) :
    ((Pairing.strip K e1 1 he1 le_rfl).dropSelf (strip_sT K e1 he1)).π j =
      (Pairing.strip K e1 0 he1 (Nat.zero_le 1)).π j :=
  Fin.ext rfl

lemma sfold_dropT_π (K e1 s e : ℕ) (he1 : e1 ≤ 1) (hs : 1 ≤ s) (hse : s < e) (heK : e ≤ K)
    (j : Fin (2 * K + e1)) :
    ((Pairing.stripFold K e1 1 he1 le_rfl s e hs hse heK).dropSelf
        (sfold_sT K e1 s e he1 hs hse heK)).π j =
      (Pairing.stripFold K e1 0 he1 (Nat.zero_le 1) s e hs hse heK).π j :=
  Fin.ext rfl

/-! ## 略过点 `s_B`（第 `K` 位；`e2 = 0` 时先旋转 `K+1` 位） -/

lemma strip_sB (K : ℕ) (hK : 1 ≤ K) :
    ((Pairing.strip K 1 0 le_rfl (Nat.zero_le 1)).rotate ⟨K + 1, by omega⟩).π ⟨2 * K, by omega⟩ =
      ⟨2 * K, by omega⟩ := by
  apply Fin.ext
  refine rot_val _ _ _ (stripNat K 1) (2 * K) (K + 1) (2 * K) ?_ ?_ ?_ ?_ ?_
  · intro i; rfl
  · rfl
  · rfl
  · omega
  · intro a b ha hb hx h1 h2
    have h3 := stripNat_cases K 1 a
    omega

lemma sfold_sB (K s e : ℕ) (hs : 1 ≤ s) (hse : s < e) (heK : e ≤ K) :
    ((Pairing.stripFold K 1 0 le_rfl (Nat.zero_le 1) s e hs hse heK).rotate
        ⟨K + 1, by omega⟩).π ⟨2 * K, by omega⟩ = ⟨2 * K, by omega⟩ := by
  apply Fin.ext
  refine rot_val _ _ _ (stripFoldNat K 1 s e) (2 * K) (K + 1) (2 * K) ?_ ?_ ?_ ?_ ?_
  · intro i; rfl
  · rfl
  · rfl
  · omega
  · intro a b ha hb hx h1 h2
    have A := stripFoldNat_cases K 1 s e a hs hse heK
    have B := stripNat_cases K 1 a
    omega

lemma strip_dropB_π (K : ℕ) (hK : 1 ≤ K) (j : Fin (2 * K)) :
    (((Pairing.strip K 1 0 le_rfl (Nat.zero_le 1)).rotate ⟨K + 1, by omega⟩).dropSelf
        (strip_sB K hK)).π j = (Pairing.direct K).π j := by
  apply Fin.ext
  refine (Pairing.dropSelf_π _ _ j).trans ?_
  have hj := j.isLt
  have h0 := directNat_eq K j
  refine rot_val _ _ _ (stripNat K 1) (j : ℕ) (K + 1) (directNat K j) ?_ ?_ ?_ ?_ ?_
  · intro i; rfl
  · rfl
  · rfl
  · omega
  · intro a b ha hb hx h1 h2
    have h3 := stripNat_cases K 1 a
    omega

lemma sfold_dropB_π (K s e : ℕ) (hs : 1 ≤ s) (hse : s < e) (heK : e ≤ K) (j : Fin (2 * K)) :
    (((Pairing.stripFold K 1 0 le_rfl (Nat.zero_le 1) s e hs hse heK).rotate
        ⟨K + 1, by omega⟩).dropSelf (sfold_sB K s e hs hse heK)).π j =
      (sfold K (K + 1 - e) (K + 1 - s) (by omega) (by omega) (by omega)).π j := by
  apply Fin.ext
  refine (Pairing.dropSelf_π _ _ j).trans ?_
  have hj := j.isLt
  have C := stripFoldNat_cases K 0 (K + 1 - e) (K + 1 - s) j (by omega) (by omega) (by omega)
  have D := stripNat_cases K 0 j
  refine rot_val _ _ _ (stripFoldNat K 1 s e) (j : ℕ) (K + 1)
    (stripFoldNat K 0 (K + 1 - e) (K + 1 - s) j) ?_ ?_ ?_ ?_ ?_
  · intro i; rfl
  · rfl
  · rfl
  · generalize stripFoldNat K 0 (K + 1 - e) (K + 1 - s) (j : ℕ) = v3 at C ⊢
    generalize stripNat K 0 (j : ℕ) = v4 at C D
    omega
  · intro a b ha hb hx h1 h2
    have A := stripFoldNat_cases K 1 s e a hs hse heK
    have B := stripNat_cases K 1 a
    generalize stripFoldNat K 1 s e a = v1 at A ⊢
    generalize stripNat K 1 a = v2 at A B
    generalize stripFoldNat K 0 (K + 1 - e) (K + 1 - s) (j : ℕ) = v3 at C h2
    generalize stripNat K 0 (j : ℕ) = v4 at C D
    omega

lemma rotB_inBlock (K s e : ℕ) (hs : 1 ≤ s) (hse : s < e) (heK : e ≤ K) (j : ℕ) (hj : j < 2 * K) :
    InBlock K 1 s e ((j + (K + 1)) % (2 * K + 1)) ↔ InBlock K 0 (K + 1 - e) (K + 1 - s) j := by
  rcases mod_cases_two (j + (K + 1)) (2 * K + 1) (by omega) with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
    rw [h2] <;> unfold InBlock <;> constructor <;> intro h <;> omega

end C3

end GNW
