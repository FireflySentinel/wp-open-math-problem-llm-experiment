module

public import GNW.TorusTightVertexPf

@[expose] public section

/-!
# 紧围线：顶点处的角高与 `g`（证明在 `GNW/TorusTightVertexPf.lean`）
-/

open Equiv Function

namespace GNW.CMap.TorusCoords.TightSetup

variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D} {τ : M.TorusCoords}
  (T : τ.TightSetup)

/-- **顶点结构**：`o ∈ A` 所在顶点处，`σ` 的轨道恰为 `o, σ o, …, σ^(L-1) o`（两两不同），
`σ^m o = α (rowPrev o)`（入半边的反向，`0 < m < L`）；前 `m` 个角（高侧）高为 `lev + 1`，
其余（低侧）高为 `lev`。 -/
theorem vertex_struct {o : D} (ho : o ∈ T.A) : ∃ m L : ℕ, 0 < m ∧ m < L ∧
    (M.σ ^ L) o = o ∧ (M.σ ^ m) o = M.α (M.rowPrev T.A o) ∧
    (∀ i j, i < L → j < L → (M.σ ^ i) o = (M.σ ^ j) o → i = j) ∧
    (∀ c, M.vert c = M.vert o → ∃ j < L, (M.σ ^ j) o = c) ∧
    (∀ j, j < L → ∀ z, T.H ((M.σ ^ j) o, z) = if j < m then T.lev o z + 1 else T.lev o z) :=
  T.vertex_struct_pf ho

/-- 同一顶点两个角的高相差至多一；升一时该点在 `A` 上，且低的那个角高为该行层号。 -/
theorem H_step {c c' : D} (h : M.vert c = M.vert c') (z : ℤ × ℤ) :
    T.H (c', z) ≤ T.H (c, z) + 1 ∧
    (T.H (c', z) = T.H (c, z) + 1 → ∃ o ∈ T.A, M.vert o = M.vert c ∧ T.H (c, z) = T.lev o z) :=
  T.H_step_pf h z

/-- 行上层号不变。 -/
theorem lev_rowNext {o : D} (ho : o ∈ T.A) (z : ℤ × ℤ) :
    T.lev (M.rowNext T.A o) (z + τ.ω o) = T.lev o z :=
  T.lev_rowNext_pf ho z

/-- 左侧点（`hi ≤ 0`）的边都不碰右侧点。 -/
theorem not_g_of_hi {q : D × ℤ × ℤ} (h : T.hi q ≤ 0) : ¬ T.g q :=
  T.not_g_of_hi_pf h

theorem g_of_lo {q : D × ℤ × ℤ} (h : 0 < T.lo q) : T.g q :=
  T.g_of_lo_pf h

theorem g_α (q : D × ℤ × ℤ) : T.g (τ.cover.α q) ↔ T.g q :=
  T.g_α_pf q

/-- 分界点处：出边碰右侧点，入边（反向）不碰。 -/
theorem g_out {o : D} {z : ℤ × ℤ} (hx : T.IsX o z) : T.g (o, z) :=
  T.g_out_pf hx

theorem not_g_in {o : D} {z : ℤ × ℤ} (hx : T.IsX o z) : ¬ T.g (M.α (M.rowPrev T.A o), z) :=
  T.not_g_in_pf hx

end GNW.CMap.TorusCoords.TightSetup
