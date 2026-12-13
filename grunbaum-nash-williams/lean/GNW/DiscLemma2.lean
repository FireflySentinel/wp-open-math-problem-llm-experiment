module

public import GNW.DiscL2Top
public import GNW.DiscCor3Main

@[expose] public section

/-!
# 引理 2 与推论 3（PROOF.md 2.4）

端点按盘边次序为 `p_1, …, p_k, q_k, …, q_1`，即 `p_i = t (i-1)`、`q_i = t (2k-i)`。

* 直连 `Pairing.direct k`：`p_i q_i`，即 `j ↔ 2k-1-j`。
* 折返 `Pairing.fold k`：`p_1 p_2`、`p_{i+2} q_i`（`1 ≤ i ≤ k-2`）、`q_{k-1} q_k`，即
  `0 ↔ 1`、`j ↔ 2k+1-j`（`2 ≤ j ≤ k-1`）、`k ↔ k+1`。
* `T` = `q_1, p_1` 之间的外沿 = 第 `2k-1` 段；`B` = `p_k, q_k` 之间的外沿 = 第 `k-1` 段。

推论 3 的一般平行列（两头各至多一个略过点）：`Pairing.strip K e1 e2` 的端点次序为
`p_1, …, p_K, [s_B], q_K, …, q_1, [s_T]`（`e1, e2 ∈ {0,1}` 表示两个略过点是否存在），
`p_i = t (i-1)`、`s_B = t K`、`q_i = t (2K+e1-i)`、`s_T = t (2K+e1)`，配对 `p_i q_i`，略过点自配。
`Pairing.stripFold … s e`：把第 `s` 到第 `e` 对（`1 ≤ s < e ≤ K`）改成折返：
`p_s p_{s+1}`、`p_{i+2} q_i`（`s ≤ i ≤ e-2`）、`q_{e-1} q_e`，其余不变。
-/

open Classical

namespace GNW

namespace PDisc

variable {V : Type*}

/-- **引理 2**：直连与折返都有接线（彼此不要求不交），则折返有 Tutte 接线，同时控制 `T` 与 `B`，
且没有遗漏分支在二者上都露出。 -/
theorem lemma2 {k : ℕ} (hk : 2 ≤ k) (D : PDisc V (2 * k)) (Ld : D.Linkage (Pairing.direct k))
    (Lf : D.Linkage (Pairing.fold k hk)) :
    ∃ L : D.Linkage (Pairing.fold k hk), L.IsTutte ∧ L.Ctrl ⟨2 * k - 1, by omega⟩ ∧
      L.Ctrl ⟨k - 1, by omega⟩ ∧
      ∀ u ∈ D.Γ.verts \ L.S, (∃ w ∈ D.Γ.comp L.S u, w ∈ D.seg ⟨2 * k - 1, by omega⟩) →
        (∃ w ∈ D.Γ.comp L.S u, w ∈ D.seg ⟨k - 1, by omega⟩) → False := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
  obtain ⟨L, hT, hC1, hC2⟩ := lemma2_aux j D Ld Lf
  exact ⟨L, hT, hC1, hC2, noCommon (by omega) D Ld L hT⟩

/-- **推论 3**：平行列（两头各至多一个略过点）与把其中连续一段改成折返的配对都有见证，
且段外的路在两套见证中相同，则新配对有 Tutte 接线。 -/
theorem cor3 {K e1 e2 s e : ℕ} (he1 : e1 ≤ 1) (he2 : e2 ≤ 1) (hs : 1 ≤ s) (hse : s < e)
    (heK : e ≤ K) (D : PDisc V (2 * K + e1 + e2))
    (Lp : D.Linkage (Pairing.strip K e1 e2 he1 he2))
    (Lf : D.Linkage (Pairing.stripFold K e1 e2 he1 he2 s e hs hse heK))
    (hsame : ∀ j : Fin (2 * K + e1 + e2), ¬ InBlock K e1 s e j → Lp.path j = Lf.path j) :
    ∃ L : D.Linkage (Pairing.stripFold K e1 e2 he1 he2 s e hs hse heK), L.IsTutte :=
  cor3_main he1 he2 hs hse heK D Lp Lf hsame

end PDisc

end GNW
