module

public import GNW.TorusLevel
public import GNW.TorusFoldDiscCore
public import GNW.DiscPublic

@[expose] public section

/-!
# 盘上的一次折返（PROOF.md 4.1 的盘内部分）

设盘 `K` 的端点按 GNW/DiscLemma2.lean 的平行列次序编号：`p_1, …, p_K, [s_B], q_K, …, q_1, [s_T]`。
`F` 是平行列配对的接线，`f` 是它的面高：盘边各段的值为 `c + stripVal K e1 j`（`p` 链上第 `i` 端之后的
段为 `c + i`，`q` 链同样），`F` 中的半边恰是两侧 `f` 值不同的盘内半边。

把第 `s` 到第 `e` 对改成折返（PROOF.md (5)）：`p` 链第 `i` 段改为 `i − 2·[i ≥ s]`，`q` 链第 `j` 段改为
`j − 2·[j ≥ e]`。只要跨两侧的距离条件（`s ≤ i ≤ j < e` 时 `p[i]` 与 `q[j]` 的面距至少 `j − i + 2`）成立，
延拓后夹在 `f − 2·[f ≥ c+s]` 与 `f − 2·[f ≥ c+e]` 之间，得面高 `g`；段外各对的原路保留，段内各对取 `g` 的层中
（去掉原路以后）的路，得到折返配对的接线，段外的路与原来相同。再由推论 3 得 Tutte 接线。
-/

open Equiv Function

namespace GNW

/-! `CMap.fReach_of_parity`、`stripVal`、`foldVal` 与证明在 GNW/TorusFoldDiscCore.lean。 -/

namespace Disc

variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D} (K : Disc M)

/-- **盘上的折返见证**（PROOF.md 4.1，盘内部分）。 -/
theorem exists_fold_witness {Kk e1 e2 s e : ℕ} (he1 : e1 ≤ 1) (he2 : e2 ≤ 1) (hs : 1 ≤ s)
    (hse : s < e) (heK : e ≤ Kk) (hn : K.n = 2 * Kk + e1 + e2) (P P' : Pairing K.n)
    (hP : ∀ j : Fin K.n, (P.π j : ℕ) = stripNat Kk e1 j)
    (hP' : ∀ j : Fin K.n, (P'.π j : ℕ) = stripFoldNat Kk e1 s e j)
    (F : Finset D) (hF : K.IsLinkage P F) (f : M.Face → ℤ) (hf : K.IsLip f) (c : ℤ)
    (hgap : ∀ j : Fin K.n, f (K.gap j) = c + stripVal Kk e1 j)
    (hFf : ∀ d, M.vert d ≠ K.ω → M.head d ≠ K.ω → (d ∈ F ↔ f (M.face d) ≠ f (M.face (M.α d))))
    (hdist : ∀ (i j : ℕ) (hi : i - 1 < K.n) (hj : 2 * Kk + e1 - 1 - j < K.n), s ≤ i → i ≤ j → j < e →
      (j : ℤ) - i + 2 ≤ K.faceDist (K.gap ⟨i - 1, hi⟩) (K.gap ⟨2 * Kk + e1 - 1 - j, hj⟩)) :
    ∃ F', K.IsLinkage P' F' ∧ ∀ j : Fin K.n, ¬ InBlock Kk e1 s e j → ∀ d,
      (d ∈ F ∧ M.FReach F (K.t j) (M.vert d)) ↔ (d ∈ F' ∧ M.FReach F' (K.t j) (M.vert d)) :=
  K.fd_exists_fold_witness he1 he2 hs hse heK hn P P' hP hP' F hF f hf c hgap hFf hdist

/-- **盘上的折返**：加上推论 3，得到折返配对的 Tutte 接线。 -/
theorem exists_fold_tutte {Kk e1 e2 s e : ℕ} (he1 : e1 ≤ 1) (he2 : e2 ≤ 1) (hs : 1 ≤ s)
    (hse : s < e) (heK : e ≤ Kk) (hn : K.n = 2 * Kk + e1 + e2) (P P' : Pairing K.n)
    (hP : ∀ j : Fin K.n, (P.π j : ℕ) = stripNat Kk e1 j)
    (hP' : ∀ j : Fin K.n, (P'.π j : ℕ) = stripFoldNat Kk e1 s e j)
    (F : Finset D) (hF : K.IsLinkage P F) (f : M.Face → ℤ) (hf : K.IsLip f) (c : ℤ)
    (hgap : ∀ j : Fin K.n, f (K.gap j) = c + stripVal Kk e1 j)
    (hFf : ∀ d, M.vert d ≠ K.ω → M.head d ≠ K.ω → (d ∈ F ↔ f (M.face d) ≠ f (M.face (M.α d))))
    (hdist : ∀ (i j : ℕ) (hi : i - 1 < K.n) (hj : 2 * Kk + e1 - 1 - j < K.n), s ≤ i → i ≤ j → j < e →
      (j : ℤ) - i + 2 ≤ K.faceDist (K.gap ⟨i - 1, hi⟩) (K.gap ⟨2 * Kk + e1 - 1 - j, hj⟩)) :
    ∃ F'', K.IsLinkage P' F'' ∧ K.IsTutte F'' := by
  obtain ⟨F', hF', hsame⟩ := K.exists_fold_witness he1 he2 hs hse heK hn P P' hP hP' F hF f hf c
    hgap hFf hdist
  exact K.cor3 he1 he2 hs hse heK hn P P' hP hP' F F' hF hF' hsame

end Disc

end GNW
