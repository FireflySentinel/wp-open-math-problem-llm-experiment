module

public import GNW.TorusTightStrip

@[expose] public section

/-!
# 紧围线：类为 `Y`、经过 `N` 个顶点的曲线（证明）

`N = det (cls A) Y`。第 `s` 层唯一的分界点记 `q s`；`q (s + N)` 是 `q s` 按 `Y` 平移。
相邻两层分界点由带上的握手连成同一个普覆面，取 `s = 0, …, N - 1` 这 `N` 段连成曲线。
-/

open Equiv Function

namespace GNW.CMap.TorusCoords.TightSetup

variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D} {τ : M.TorusCoords}
  (T : τ.TightSetup)

private lemma curvePf_det_smul (x y : ℤ × ℤ) (t : ℤ) : det x (t • y) = t * det x y := by
  simp only [det, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring

private lemma curvePf_det_smul_left (x y : ℤ × ℤ) (t : ℤ) : det (t • x) y = t * det x y := by
  simp only [det, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring

/-- 有类为 `Y`、恰好经过 `det (cls A) Y` 个顶点的曲线，它的顶点恰是各分界点所在的顶点：
第 `i` 个顶点是某个分界点 `(o, z)` 的顶点 `vert o`，每个分界点的顶点都是曲线的某个顶点。 -/
theorem exists_curve_X_pf : ∃ n, ∃ S : M.VFCurve n, τ.curveCls S = T.Y ∧
    ((n + 1 : ℕ) : ℤ) = det (τ.cls T.A) T.Y ∧
    (∀ i, ∃ o z, T.IsX o z ∧ S.vertex i = M.vert o) ∧
    (∀ o z, T.IsX o z → ∃ i, S.vertex i = M.vert o) := by
  -- 各层的分界点
  have hX : ∀ v : ℤ, ∃ q : D × ℤ × ℤ, T.IsX q.1 q.2 ∧ T.lev q.1 q.2 = v :=
    fun v => (T.existsUnique_X v).exists
  choose q hqX hqL using hX
  -- 周期
  have hper : ∀ s : ℤ, q (s + det (τ.cls T.A) T.Y) = ((q s).1, (q s).2 + T.Y) := by
    intro s
    refine (T.existsUnique_X (s + det (τ.cls T.A) T.Y)).unique ⟨hqX _, hqL _⟩ ⟨?_, ?_⟩
    · exact T.isX_shiftY.2 (hqX s)
    · show T.lev (q s).1 ((q s).2 + T.Y) = s + det (τ.cls T.A) T.Y
      rw [T.lev_shift, hqL s]
  -- 带上的握手
  choose c c' hcv hcH hc'v hc'H hface hcG using
    fun s : ℤ => T.exists_strip (hqX s) (hqL s) (hqX (s + 1)) (hqL (s + 1))
  -- 顶点数
  obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le T.hN.le
  have hm1 : 1 ≤ m := by have := T.hN; omega
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  have hqN : q ((n : ℤ) + 1) = ((q 0).1, (q 0).2 + T.Y) := by
    have e : (n : ℤ) + 1 = 0 + det (τ.cls T.A) T.Y := by omega
    rw [e, hper 0]
  -- 进入角
  have hin : ∀ i : Fin (n + 1),
      M.vert (c' (((i - 1 : Fin (n + 1)) : ℕ) : ℤ)) = M.vert (q ((i : ℕ) : ℤ)).1 ∧
      T.H (c' (((i - 1 : Fin (n + 1)) : ℕ) : ℤ), (q ((i : ℕ) : ℤ)).2) = ((i : ℕ) : ℤ) := by
    intro i
    rw [Fin.coe_sub_one]
    split_ifs with h0
    · subst h0
      have h3 := hc'v (n : ℤ)
      have h4 := hc'H (n : ℤ)
      rw [hqN] at h3 h4
      dsimp only at h3 h4
      rw [T.H_shift] at h4
      simp only [Fin.val_zero, Nat.cast_zero]
      refine ⟨h3, ?_⟩
      omega
    · have hi : (i : ℕ) ≠ 0 := fun h => h0 (Fin.ext h)
      have e : (((i : ℕ) - 1 : ℕ) : ℤ) + 1 = ((i : ℕ) : ℤ) := by omega
      have h3 := hc'v (((i : ℕ) - 1 : ℕ) : ℤ)
      have h4 := hc'H (((i : ℕ) - 1 : ℕ) : ℤ)
      rw [e] at h3 h4
      exact ⟨h3, h4⟩
  -- 每段的位移
  have hterm : ∀ s : ℤ, T.G (M.σ (c' s)) - T.G (M.σ (c s)) = (q (s + 1)).2 - (q s).2 := by
    intro s
    have e := hcG s
    calc T.G (M.σ (c' s)) - T.G (M.σ (c s))
        = ((q s).2 - T.G (M.σ (c s))) - ((q s).2 - T.G (M.σ (c' s))) := by abel
      _ = ((q (s + 1)).2 - T.G (M.σ (c' s))) - ((q s).2 - T.G (M.σ (c' s))) := by rw [e]
      _ = (q (s + 1)).2 - (q s).2 := by abel
  have hsum : ∑ i : Fin (n + 1), ((q (((i : ℕ) : ℤ) + 1)).2 - (q ((i : ℕ) : ℤ)).2) =
      (q ((n : ℤ) + 1)).2 - (q 0).2 := by
    rw [Fin.sum_univ_eq_sum_range (fun k : ℕ => (q ((k : ℤ) + 1)).2 - (q (k : ℤ)).2) (n + 1)]
    have h2 := Finset.sum_range_sub (fun k : ℕ => (q (k : ℤ)).2) (n + 1)
    push_cast at h2
    exact h2
  -- 曲线
  let S : M.VFCurve n :=
    { inC := fun i => c' (((i - 1 : Fin (n + 1)) : ℕ) : ℤ)
      outC := fun i => c ((i : ℕ) : ℤ)
      same_vertex := fun i => (M.vert_eq_iff _ _).1 ((hin i).1.trans (hcv _).symm)
      ne := fun i h => by
        have h' : c' (((i - 1 : Fin (n + 1)) : ℕ) : ℤ) = c ((i : ℕ) : ℤ) := h
        have h1 := (hin i).2
        have h2 := hcH ((i : ℕ) : ℤ)
        rw [h'] at h1
        omega
      same_face := fun i => by
        show M.face (M.σ (c ((i : ℕ) : ℤ))) =
          M.face (M.σ (c' (((i + 1 - 1 : Fin (n + 1)) : ℕ) : ℤ)))
        rw [add_sub_cancel_right]
        exact hface _ }
  refine ⟨n, S, ?_, hm.symm, fun i => ⟨(q ((i : ℕ) : ℤ)).1, (q ((i : ℕ) : ℤ)).2,
    hqX _, (hin i).1⟩, ?_⟩
  swap
  · intro o z hx
    set N : ℤ := det (τ.cls T.A) T.Y with hNdef
    have hNpos : 0 < N := T.hN
    set v := T.lev o z with hv
    set r := v % N with hr
    set t := v / N with ht
    have hr0 : 0 ≤ r := Int.emod_nonneg _ hNpos.ne'
    have hrN : r < N := Int.emod_lt_of_pos _ hNpos
    have hvrt : v = r + N * t := (Int.emod_add_mul_ediv v N).symm
    have hqr : q r = (o, z + (-t) • T.Y) := by
      refine (T.existsUnique_X r).unique ⟨hqX r, hqL r⟩ ⟨?_, ?_⟩
      · obtain ⟨hoA, hlo, hhi⟩ := hx
        refine ⟨hoA, ?_, ?_⟩
        · show T.lo (o, z + (-t) • T.Y) ≤ 0
          rw [T.lo_shift, curvePf_det_smul_left, det_self, mul_zero, add_zero]; exact hlo
        · show 0 < T.hi (o, z + (-t) • T.Y)
          rw [T.hi_shift, curvePf_det_smul_left, det_self, mul_zero, add_zero]; exact hhi
      · show T.lev o (z + (-t) • T.Y) = r
        rw [T.lev_shift, curvePf_det_smul, ← hv, ← hNdef]
        linarith
    obtain ⟨rn, hrn⟩ := Int.eq_ofNat_of_zero_le hr0
    have hrn' : rn < n + 1 := by omega
    refine ⟨⟨rn, hrn'⟩, ?_⟩
    show M.vert (S.inC ⟨rn, hrn'⟩) = M.vert o
    rw [(hin ⟨rn, hrn'⟩).1]
    show M.vert (q ((rn : ℕ) : ℤ)).1 = M.vert o
    rw [← hrn, hqr]
  rw [τ.curveCls_eq_sumG S T.hG]
  calc ∑ i : Fin (n + 1), (T.G (M.σ (S.inC (i + 1))) - T.G (M.σ (S.outC i)))
      = ∑ i : Fin (n + 1), ((q (((i : ℕ) : ℤ) + 1)).2 - (q ((i : ℕ) : ℤ)).2) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        show T.G (M.σ (c' (((i + 1 - 1 : Fin (n + 1)) : ℕ) : ℤ))) - T.G (M.σ (c ((i : ℕ) : ℤ))) = _
        rw [add_sub_cancel_right]
        exact hterm _
    _ = (q ((n : ℤ) + 1)).2 - (q 0).2 := hsum
    _ = T.Y := by rw [hqN]; exact add_sub_cancel_left _ _

/-- 有类为 `Y`、恰好经过 `det (cls A) Y` 个顶点的曲线。 -/
theorem exists_curve_pf : ∃ n, ∃ S : M.VFCurve n, τ.curveCls S = T.Y ∧
    ((n + 1 : ℕ) : ℤ) = det (τ.cls T.A) T.Y := by
  obtain ⟨n, S, h1, h2, -, -⟩ := T.exists_curve_X_pf
  exact ⟨n, S, h1, h2⟩

end GNW.CMap.TorusCoords.TightSetup
