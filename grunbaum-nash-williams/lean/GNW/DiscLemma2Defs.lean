module

public import GNW.DiscBasic

@[expose] public section

/-!
# 引理 2 与推论 3 的配对（PROOF.md 2.4）

端点按盘边次序为 `p_1, …, p_k, q_k, …, q_1`，即 `p_i = t (i-1)`、`q_i = t (2k-i)`。

* 直连 `Pairing.direct k`：`p_i q_i`，即 `j ↔ 2k-1-j`。
* 折返 `Pairing.fold k`：`p_1 p_2`、`p_{i+2} q_i`（`1 ≤ i ≤ k-2`）、`q_{k-1} q_k`。
* 平行列 `Pairing.strip`、其中一段改成折返 `Pairing.stripFold`（见 GNW/DiscLemma2.lean 文件头）。
-/

open Classical

namespace GNW

/-- 直连配对（`ℕ` 上的公式）。 -/
def directNat (k j : ℕ) : ℕ := 2 * k - 1 - j

/-- 折返配对（`ℕ` 上的公式）。 -/
def foldNat (k j : ℕ) : ℕ :=
  if j = 0 then 1 else if j = 1 then 0 else if j < k then 2 * k + 1 - j
  else if j = k then k + 1 else if j = k + 1 then k else 2 * k + 1 - j

/-- 直连配对 `p_i q_i`。 -/
def Pairing.direct (k : ℕ) : Pairing (2 * k) where
  π j := ⟨directNat k j, by unfold directNat; omega⟩
  invol j := by
    apply Fin.ext
    have := j.isLt
    show directNat k (directNat k j) = j
    unfold directNat; omega

/-- 折返配对。 -/
lemma foldNat_lt {k j : ℕ} (hk : 2 ≤ k) (hj : j < 2 * k) : foldNat k j < 2 * k := by
  unfold foldNat; split_ifs <;> omega

lemma foldNat_foldNat {k j : ℕ} (hk : 2 ≤ k) (hj : j < 2 * k) : foldNat k (foldNat k j) = j := by
  generalize hy : foldNat k j = y
  unfold foldNat at hy ⊢
  split_ifs at hy <;> split_ifs <;> omega

def Pairing.fold (k : ℕ) (hk : 2 ≤ k) : Pairing (2 * k) where
  π j := ⟨foldNat k j, foldNat_lt hk j.isLt⟩
  invol j := Fin.ext (foldNat_foldNat hk j.isLt)

/-- 平行列（`ℕ` 上的公式）。 -/
def stripNat (K e1 j : ℕ) : ℕ :=
  if j < K then 2 * K + e1 - 1 - j
  else if j < K + e1 then j
  else if j < 2 * K + e1 then 2 * K + e1 - 1 - j
  else j

/-- 平行列中第 `s` 到第 `e` 对改成折返（`ℕ` 上的公式）。 -/
def stripFoldNat (K e1 s e j : ℕ) : ℕ :=
  if j = s - 1 then s
  else if j = s then s - 1
  else if s + 1 ≤ j ∧ j ≤ e - 1 then 2 * K + e1 + 1 - j
  else if j = 2 * K + e1 - e + 1 then 2 * K + e1 - e
  else if j = 2 * K + e1 - e then 2 * K + e1 - e + 1
  else if 2 * K + e1 - e + 2 ≤ j ∧ j ≤ 2 * K + e1 - s then 2 * K + e1 + 1 - j
  else stripNat K e1 j

/-- 平行列配对。 -/
lemma stripNat_lt {K e1 e2 j : ℕ} (hj : j < 2 * K + e1 + e2) : stripNat K e1 j < 2 * K + e1 + e2 := by
  unfold stripNat; split_ifs <;> omega

lemma stripNat_stripNat {K e1 e2 j : ℕ} (hj : j < 2 * K + e1 + e2) :
    stripNat K e1 (stripNat K e1 j) = j := by
  generalize hy : stripNat K e1 j = y
  unfold stripNat at hy ⊢
  split_ifs at hy <;> split_ifs <;> omega

def Pairing.strip (K e1 e2 : ℕ) (he1 : e1 ≤ 1) (he2 : e2 ≤ 1) : Pairing (2 * K + e1 + e2) where
  π j := ⟨stripNat K e1 j, stripNat_lt j.isLt⟩
  invol j := Fin.ext (stripNat_stripNat j.isLt)

/-- 平行列中一段改成折返。 -/
lemma stripFoldNat_lt {K e1 e2 s e j : ℕ} (hs : 1 ≤ s) (hse : s < e) (heK : e ≤ K)
    (hj : j < 2 * K + e1 + e2) : stripFoldNat K e1 s e j < 2 * K + e1 + e2 := by
  unfold stripFoldNat stripNat; split_ifs <;> omega

set_option maxHeartbeats 4000000 in
lemma stripFoldNat_stripFoldNat {K e1 e2 s e j : ℕ} (hs : 1 ≤ s) (hse : s < e) (heK : e ≤ K)
    (hj : j < 2 * K + e1 + e2) : stripFoldNat K e1 s e (stripFoldNat K e1 s e j) = j := by
  generalize hy : stripFoldNat K e1 s e j = y
  unfold stripFoldNat stripNat at hy ⊢
  split_ifs at hy <;> split_ifs <;> omega

def Pairing.stripFold (K e1 e2 : ℕ) (he1 : e1 ≤ 1) (he2 : e2 ≤ 1) (s e : ℕ) (hs : 1 ≤ s)
    (hse : s < e) (heK : e ≤ K) : Pairing (2 * K + e1 + e2) where
  π j := ⟨stripFoldNat K e1 s e j, stripFoldNat_lt hs hse heK j.isLt⟩
  invol j := Fin.ext (stripFoldNat_stripFoldNat hs hse heK j.isLt)

/-- 第 `j` 个端点属于被改动的那段（是某个 `p_i` 或 `q_i`，`s ≤ i ≤ e`）。 -/
def InBlock (K e1 s e j : ℕ) : Prop :=
  (s ≤ j + 1 ∧ j + 1 ≤ e) ∨ (2 * K + e1 - e ≤ j ∧ j ≤ 2 * K + e1 - s)

end GNW
