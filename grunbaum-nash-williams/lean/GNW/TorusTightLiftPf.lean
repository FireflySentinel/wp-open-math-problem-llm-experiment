module

public import GNW.TorusTightVertex

@[expose] public section

/-!
# 紧围线：每个整数都是某行的层号（证明）

取一条类为 `Y` 的曲线，把它提升到普覆：在第 `k` 个顶点处的位置 `z k` 由面势的位移累加得到，
`z (n+1) = Y`。沿提升看进角的高 `a k`：每步至多升一（`H_step`），走一圈升 `N = det (cls A) Y`
（`H_shift`）；升一的那一步给出一个层号为 `a k` 的 `A` 半边。由离散介值，`[a 0, a 0 + N)` 中
每个整数都是层号；再按 `Y` 平移（层号加 `N` 的倍数）得到全部整数。
-/

open Equiv Function
open Fin.NatCast

namespace GNW.CMap.TorusCoords.TightSetup

variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D} {τ : M.TorusCoords}
  (T : τ.TightSetup)

/-- 离散介值：每步至多升一的整数列，`a 0 ≤ u < a m` 时，存在 `k < m` 使 `a k = u` 且这一步升一。 -/
private lemma liftPf_ivt (a : ℕ → ℤ) (ha : ∀ k, a (k + 1) ≤ a k + 1) (u : ℤ) (h0 : a 0 ≤ u) :
    ∀ m, u < a m → ∃ k < m, a k = u ∧ a (k + 1) = a k + 1 := by
  intro m
  induction m with
  | zero => intro h; omega
  | succ m ih =>
    intro h
    by_cases hm : u < a m
    · obtain ⟨k, hk, h1, h2⟩ := ih hm
      exact ⟨k, by omega, h1, h2⟩
    · have := ha m
      exact ⟨m, by omega, by omega, by omega⟩

private lemma liftPf_det_smul (x y : ℤ × ℤ) (s : ℤ) : det x (s • y) = s * det x y := by
  simp only [det, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring

/-- 每个整数都是某个 `A` 半边（某位置）的层号。 -/
theorem exists_lev_pf (v : ℤ) : ∃ o ∈ T.A, ∃ z : ℤ × ℤ, T.lev o z = v := by
  obtain ⟨n, S, hS⟩ := T.hsurj
  have hN : 0 < det (τ.cls T.A) T.Y := T.hN
  -- 曲线的角，下标取自然数（模 `n + 1`）
  obtain ⟨inN, hinN⟩ : ∃ f : ℕ → D, ∀ k, f k = S.inC (k : Fin (n + 1)) := ⟨_, fun _ => rfl⟩
  obtain ⟨outN, houtN⟩ : ∃ f : ℕ → D, ∀ k, f k = S.outC (k : Fin (n + 1)) := ⟨_, fun _ => rfl⟩
  -- 提升后第 `k` 个顶点的位置
  obtain ⟨z, hz⟩ : ∃ f : ℕ → ℤ × ℤ, ∀ k, f k = ∑ j ∈ Finset.range k,
      (T.G (M.σ (inN (j + 1))) - T.G (M.σ (outN j))) := ⟨_, fun _ => rfl⟩
  have hz0 : z 0 = 0 := by rw [hz]; simp
  have hzs : ∀ k, z (k + 1) = z k + (T.G (M.σ (inN (k + 1))) - T.G (M.σ (outN k))) := by
    intro k; rw [hz, hz, Finset.sum_range_succ]
  have hzY : z (n + 1) = T.Y := by
    rw [← hS, τ.curveCls_eq_sumG S T.hG, hz, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [hinN, houtN, Nat.cast_add, Nat.cast_one, Fin.cast_val_eq_self]
  have hin0 : inN (n + 1) = inN 0 := by
    rw [hinN, hinN, Fin.natCast_self, Nat.cast_zero]
  have hvert : ∀ k, M.vert (inN k) = M.vert (outN k) := fun k => by
    rw [hinN, houtN]; exact (M.vert_eq_iff _ _).2 (S.same_vertex _)
  have hface : ∀ k, T.H (outN k, z k) = T.H (inN (k + 1), z (k + 1)) := by
    intro k
    apply T.H_face
    · have h := S.same_face (k : Fin (n + 1))
      rw [hinN, houtN, Nat.cast_succ]
      exact h
    · rw [hzs]; abel
  -- 进角的高
  obtain ⟨a, ha⟩ : ∃ f : ℕ → ℤ, ∀ k, f k = T.H (inN k, z k) := ⟨_, fun _ => rfl⟩
  have hstep : ∀ k, a (k + 1) ≤ a k + 1 := by
    intro k
    rw [ha, ha, ← hface]
    exact (T.H_step (hvert k) (z k)).1
  have hrise : ∀ k, a (k + 1) = a k + 1 → ∃ o ∈ T.A, T.lev o (z k) = a k := by
    intro k hk
    rw [ha, ha, ← hface] at hk
    obtain ⟨o, ho, -, he⟩ := (T.H_step (hvert k) (z k)).2 hk
    exact ⟨o, ho, by rw [ha, he]⟩
  have hwrap : a (n + 1) = a 0 + det (τ.cls T.A) T.Y := by
    rw [ha, ha, hin0, hzY, hz0, ← T.H_shift, zero_add]
  -- `[a 0, a 0 + N)` 中每个整数都是层号
  have hall : ∀ u, a 0 ≤ u → u < a 0 + det (τ.cls T.A) T.Y →
      ∃ o ∈ T.A, ∃ w : ℤ × ℤ, T.lev o w = u := by
    intro u h0 h1
    obtain ⟨k, -, hk1, hk2⟩ := liftPf_ivt a hstep u h0 (n + 1) (by rw [hwrap]; exact h1)
    obtain ⟨o, ho, hl⟩ := hrise k hk2
    exact ⟨o, ho, z k, hl.trans hk1⟩
  -- 一般的 `v`：按 `Y` 平移
  have hr0 := Int.emod_nonneg (v - a 0) hN.ne'
  have hr1 := Int.emod_lt_of_pos (v - a 0) hN
  obtain ⟨o, ho, w, hw⟩ := hall (a 0 + (v - a 0) % det (τ.cls T.A) T.Y)
    (by linarith) (by linarith)
  refine ⟨o, ho, w + ((v - a 0) / det (τ.cls T.A) T.Y) • T.Y, ?_⟩
  rw [T.lev_shift, liftPf_det_smul, hw]
  have := Int.emod_def (v - a 0) (det (τ.cls T.A) T.Y)
  linear_combination this

end GNW.CMap.TorusCoords.TightSetup
