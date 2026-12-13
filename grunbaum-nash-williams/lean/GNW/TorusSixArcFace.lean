module

public import GNW.TorusSixArcHole

@[expose] public section

/-!
# 第 6.2 节：可用面（GNW/TorusSixArc.lean 用）

`exists_avail`：有条带 0 中的面 `F`，`f F = g F = hQ F`，以及 `F` 的一个顶点 `u`，`u` 处有面 `X₁` 使
`f X₁ = f F - 1`，且 `u` 处所有面的 `g` 都不小于 `f F`。

证法（沿层圈走）：取 `Q` 在 `S` 第 `0` 个顶点扇区里的出边 `o₀`，提升到 `(o₀, sPos 0)`（与 `(outC 0, sPos 0)`
同一条带顶点，在条带 0 中），沿 `famNext` 走：`p (k+1) = (famNext Q (p k).1, (cover.α (p k)).2)`，直到第一次
到达 `S` 的顶点（它是 `R` 份，因为 `Q` 的入边反向不在扇区里）。途中各顶点不在 `S` 上，故每步在条带中可达。
记 `H k = sface (cover.α (p k))`（高侧）、`Low k = sface (p k)`（低侧）：由 `hQlev`，两侧 `h = hQ`，且
`hQ (H k) = hQ (Low k) + 1`（`IsHeight.rot`，`o ∈ Q`）。终点 `R` 份处（`rcopy_vals`）`g (H last) = h (H last)`；
取第一个 `g (H k) = h (H k)` 的 `k`：
* `k = 0`：起点 `L` 份（`lcopy_vals`）给出 `f (H 0) = h (H 0)`，`u = p 0`，`X₁ = L` 间隙 `scf (outC, ·)`。
* `k ≥ 1`：在 `p k` 处 `H (k-1)`、`Low (k-1)`、`H k`、`Low k` 共点，`hQ (H (k-1)) = hQ (H k) = c`；
  `g (H (k-1)) > c` 使该点所有面 `g ≥ c`，于是 `f (Low (k-1)) = c - 1`，`f (H k) = c`。取 `F = H k`、
  `u = p k`、`X₁ = Low (k-1)`。

辅助：`q_α`（`Q` 的半边两侧 `hQ` 差一，由 `IsHeight.rot`）、`avail_start`（`k = 0`）、`avail_step`（`k ≥ 1`）、
`avail_stop`（终点 `R` 份处 `g = h`）。
-/

open Equiv Function

set_option linter.unusedSectionVars false

namespace GNW.CMap.TorusCoords

variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D} {τ : M.TorusCoords}

namespace SixData

variable {E : SixData τ}

namespace ArcCtx

variable (C : E.ArcCtx)
include C

/-- `Q` 的半边 `q` 两侧：反向半边左侧（高侧）的 `hQ` 比 `q` 左侧（低侧）大一。 -/
lemma q_α {q : D × ℤ × ℤ} (hq : q.1 ∈ C.Q) :
    C.hQ (τ.sface E.S (τ.cover.α q)).1 = C.hQ (τ.sface E.S q).1 + 1 := by
  obtain ⟨d, z⟩ := q
  have hd : d ∈ C.Q := hq
  have h : C.hQ (τ.cover.cornerFace (M.σ (M.σ.symm d), z)) =
      C.hQ (τ.cover.cornerFace (M.σ.symm d, z)) + M.flow C.Q (M.σ (M.σ.symm d)) :=
    C.hQh.rot (M.σ.symm d, z)
  rw [Equiv.apply_symm_apply] at h
  have e1 : τ.cover.cornerFace (d, z) = (τ.sface E.S (τ.cover.α (d, z))).1 :=
    τ.cover.cornerFace_eq (d, z)
  have e2 : τ.cover.cornerFace (M.σ.symm d, z) = (τ.sface E.S (d, z)).1 := by
    show τ.cover.face (M.σ (M.σ.symm d), z) = τ.cover.face (d, z)
    rw [Equiv.apply_symm_apply]
  have e3 : M.flow C.Q d = 1 := by
    simp [CMap.flow, hd, C.hQf.α_not_mem d hd]
  rw [e1, e2, e3] at h
  exact h

/-- 起点（`L` 份）处已有 `g = h`：取高侧面。 -/
lemma avail_start {r : D × ℤ × ℤ} (hr : τ.InStripD E.S r) {i : Fin (E.n + 1)}
    (hi : r.1 ∈ E.S.sector i) (hrQ : r.1 ∈ C.Q)
    (hP : τ.gR E.S E.a (τ.sface E.S (τ.cover.α r)) = τ.hR E.S E.a (τ.sface E.S (τ.cover.α r))) :
    ∃ (F X₁ : τ.SFace E.S) (u : D × ℤ × ℤ), τ.InStrip E.S F ∧
      τ.gR E.S E.a F = τ.fL E.S F ∧ C.hQ F.1 = τ.fL E.S F ∧ τ.AtV E.S F u ∧ τ.AtV E.S X₁ u ∧
      τ.fL E.S X₁ = τ.fL E.S F - 1 ∧ ∀ Y, τ.AtV E.S Y u → τ.fL E.S F ≤ τ.gR E.S E.a Y := by
  obtain ⟨k, hscf, -, hv⟩ := C.lcopy_vals hr hi
  have hHu : τ.AtV E.S (τ.sface E.S (τ.cover.α r)) r := ⟨r, sameSV_refl r, Or.inr rfl⟩
  have hLu : τ.AtV E.S (τ.sface E.S r) r := atV_sface r
  have hX : τ.AtV E.S (τ.lGap E.S k) r := by
    have h1 : τ.AtV E.S (τ.scf E.S (E.S.outC i, r.2)) (E.S.outC i, r.2) := atV_scf _
    rw [hscf] at h1
    exact AtV.congr (u := (E.S.outC i, r.2))
      (sameSV_of_cut_vert rfl ((VFCurve.cut_vert_eq_outC_iff E.hS i r.1).2 hi).symm) h1
  obtain ⟨hfH, hgH, hqH⟩ := hv _ hHu
  obtain ⟨-, -, hqL⟩ := hv _ hLu
  have hα := C.q_α hrQ
  have hlev := (C.hQlev r hrQ (hr.inStrip E.hS)).2
  have hmin := min_le_left (τ.fL E.S (τ.sface E.S (τ.cover.α r)))
    (τ.gR E.S E.a (τ.sface E.S (τ.cover.α r)))
  change τ.gR E.S E.a _ = min _ _ at hP
  change min _ _ = _ at hlev
  rw [← hP] at hlev hmin
  have hq1 : C.hQ (τ.sface E.S (τ.cover.α r)).1 = k + 1 := by
    rcases hqH with h | h <;> rcases hqL with h' | h' <;> omega
  have hf : τ.fL E.S (τ.sface E.S (τ.cover.α r)) = k + 1 := by
    rcases hfH with h | h <;> omega
  refine ⟨τ.sface E.S (τ.cover.α r), τ.lGap E.S k, r, hr.α.inStrip E.hS, by omega, by omega, hHu,
    hX, ?_, fun Y hY => ?_⟩
  · rw [C.f_lGap]; omega
  · have := (hv Y hY).2.1
    omega

/-- 终点（`R` 份）处 `g = h`。 -/
lemma avail_stop {r : D × ℤ × ℤ} (hr : τ.InStripD E.S r) (hrQ : r.1 ∈ C.Q) {i : Fin (E.n + 1)}
    (hi : M.head r.1 = E.S.vertex i) :
    τ.gR E.S E.a (τ.sface E.S (τ.cover.α r)) = τ.hR E.S E.a (τ.sface E.S (τ.cover.α r)) := by
  have hn : (τ.cover.α r).1 ∉ E.S.sector i :=
    (C.hQf.of_flow_sum_one (K := E.S.sector i) (v := E.S.vertex i)
      (fun d hd => VFCurve.mem_sector_vert hd) (C.hQpos i)).2 _ hrQ hi
  have hv' : M.vert (τ.cover.α r).1 = E.S.vertex i := hi
  obtain ⟨k, -, -, hv⟩ := C.rcopy_vals hr.α hv' hn
  obtain ⟨hg, hf, -⟩ := hv _ (atV_sface (τ.cover.α r))
  have hle : τ.gR E.S E.a (τ.sface E.S (τ.cover.α r)) ≤ τ.fL E.S (τ.sface E.S (τ.cover.α r)) := by
    rcases hg with h | h <;> omega
  show _ = min _ _
  rw [min_eq_right hle]

/-- 沿 `Q` 走一步：前一个顶点的高侧面 `g ≠ h`、这一个的高侧面 `g = h`。 -/
lemma avail_step {a u : D × ℤ × ℤ} (ha : τ.InStripD E.S a) (haQ : a.1 ∈ C.Q)
    (hu : τ.InStripD E.S u) (huQ : u.1 ∈ C.Q) (hau : SameSV E.S (τ.cover.α a) u)
    (hPa : τ.gR E.S E.a (τ.sface E.S (τ.cover.α a)) ≠ τ.hR E.S E.a (τ.sface E.S (τ.cover.α a)))
    (hPu : τ.gR E.S E.a (τ.sface E.S (τ.cover.α u)) = τ.hR E.S E.a (τ.sface E.S (τ.cover.α u))) :
    ∃ (F X₁ : τ.SFace E.S) (u : D × ℤ × ℤ), τ.InStrip E.S F ∧
      τ.gR E.S E.a F = τ.fL E.S F ∧ C.hQ F.1 = τ.fL E.S F ∧ τ.AtV E.S F u ∧ τ.AtV E.S X₁ u ∧
      τ.fL E.S X₁ = τ.fL E.S F - 1 ∧ ∀ Y, τ.AtV E.S Y u → τ.fL E.S F ≤ τ.gR E.S E.a Y := by
  have hH'u : τ.AtV E.S (τ.sface E.S (τ.cover.α a)) u := AtV.congr hau (atV_sface _)
  have hL'u : τ.AtV E.S (τ.sface E.S a) u := AtV.congr hau (atV_sface_α a)
  have hHu : τ.AtV E.S (τ.sface E.S (τ.cover.α u)) u := ⟨u, sameSV_refl u, Or.inr rfl⟩
  have hH's : τ.InStrip E.S (τ.sface E.S (τ.cover.α a)) := ha.α.inStrip E.hS
  have hL's : τ.InStrip E.S (τ.sface E.S a) := ha.inStrip E.hS
  obtain ⟨hlevL, hlevH⟩ := C.hQlev a haQ hL's
  have hlevU := (C.hQlev u huQ (hu.inStrip E.hS)).2
  have hα := C.q_α haQ
  have hfg : τ.fL E.S (τ.sface E.S (τ.cover.α a)) < τ.gR E.S E.a (τ.sface E.S (τ.cover.α a)) := by
    by_contra hc
    push Not at hc
    exact hPa (min_eq_right hc).symm
  have hhH' : τ.hR E.S E.a (τ.sface E.S (τ.cover.α a)) = τ.fL E.S (τ.sface E.S (τ.cover.α a)) :=
    min_eq_left hfg.le
  rw [hhH'] at hlevH
  have hgY : ∀ Y, τ.AtV E.S Y u → τ.fL E.S (τ.sface E.S (τ.cover.α a)) ≤ τ.gR E.S E.a Y := by
    intro Y hY
    obtain ⟨h1, h2⟩ := abs_le.1 (C.g_atV hH's hH'u hY)
    omega
  have hL' : τ.fL E.S (τ.sface E.S a) = τ.fL E.S (τ.sface E.S (τ.cover.α a)) - 1 := by
    have hgL := hgY _ hL'u
    change min (τ.fL E.S (τ.sface E.S a)) (τ.gR E.S E.a (τ.sface E.S a)) = _ at hlevL
    rcases min_choice (τ.fL E.S (τ.sface E.S a)) (τ.gR E.S E.a (τ.sface E.S a)) with h | h <;>
      rw [h] at hlevL <;> omega
  have hgH := hgY _ hHu
  obtain ⟨hf1, hf2⟩ := abs_le.1 (C.f_atV hL's hL'u hHu)
  have hmH := min_le_left (τ.fL E.S (τ.sface E.S (τ.cover.α u)))
    (τ.gR E.S E.a (τ.sface E.S (τ.cover.α u)))
  change _ = min _ _ at hPu
  change min _ _ = _ at hlevU
  rw [← hPu] at hmH hlevU
  refine ⟨τ.sface E.S (τ.cover.α u), τ.sface E.S a, u, hu.α.inStrip E.hS, by omega, by omega, hHu,
    hL'u, by omega, fun Y hY => ?_⟩
  have := hgY Y hY
  omega

/-- **可用面**。 -/
theorem exists_avail : ∃ (F X₁ : τ.SFace E.S) (u : D × ℤ × ℤ), τ.InStrip E.S F ∧
    τ.gR E.S E.a F = τ.fL E.S F ∧ C.hQ F.1 = τ.fL E.S F ∧ τ.AtV E.S F u ∧ τ.AtV E.S X₁ u ∧
    τ.fL E.S X₁ = τ.fL E.S F - 1 ∧ ∀ Y, τ.AtV E.S Y u → τ.fL E.S F ≤ τ.gR E.S E.a Y := by
  -- `Q` 在 `S` 第 `0` 个经过点扇区里的出边
  obtain ⟨o₀, ho₀s, ho₀Q⟩ : ∃ o ∈ E.S.sector (sIdx E.n 0), o ∈ C.Q := by
    by_contra hcon
    push Not at hcon
    have h1 : ∑ d ∈ E.S.sector (sIdx E.n 0), M.flow C.Q d = 1 := C.hQpos (sIdx E.n 0)
    have h2 : ∑ d ∈ E.S.sector (sIdx E.n 0), M.flow C.Q d ≤
        ∑ d ∈ E.S.sector (sIdx E.n 0), (0 : ℤ) :=
      Finset.sum_le_sum fun d hd => by
        have hd' := hcon d hd
        unfold CMap.flow
        split_ifs <;> simp_all
    rw [Finset.sum_const_zero] at h2
    omega
  -- 沿 `Q` 的提升
  obtain ⟨p, hp0, hpS⟩ : ∃ p : ℕ → D × ℤ × ℤ, p 0 = (o₀, τ.sPos E.S 0) ∧
      ∀ k, p (k + 1) = (M.famNext C.Q (p k).1, (τ.cover.α (p k)).2) :=
    ⟨fun k => (fun q : D × ℤ × ℤ => (M.famNext C.Q q.1, (τ.cover.α q).2))^[k]
      (o₀, τ.sPos E.S 0), rfl, fun k => Function.iterate_succ_apply' _ _ _⟩
  have hpQ : ∀ k, (p k).1 ∈ C.Q := by
    intro k
    induction k with
    | zero => rw [hp0]; exact ho₀Q
    | succ k ih => rw [hpS]; exact C.hQf.famNext_mem ih
  have hp1 : ∀ k, (p k).1 = (M.famNext C.Q)^[k] o₀ := by
    intro k
    induction k with
    | zero => rw [hp0]; rfl
    | succ k ih => rw [hpS, Function.iterate_succ_apply', ← ih]
  -- 第一次到达 `S` 的顶点
  have hex : ∃ k, ∃ i, M.head (p k).1 = E.S.vertex i := by
    obtain ⟨N, hN0, hN⟩ := C.hQf.famNext_exists_period
    obtain ⟨N', rfl⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by omega⟩
    refine ⟨N', sIdx E.n 0, ?_⟩
    have h1 := hN o₀ ho₀Q
    rw [Function.iterate_succ_apply', ← hp1] at h1
    rw [← C.hQf.vert_famNext (hpQ N'), h1]
    exact VFCurve.mem_sector_vert ho₀s
  obtain ⟨K, ⟨iK, hiK⟩, hKmin⟩ : ∃ K, (∃ i, M.head (p K).1 = E.S.vertex i) ∧
      ∀ j < K, ¬ ∃ i, M.head (p j).1 = E.S.vertex i := by
    classical
    exact ⟨Nat.find hex, Nat.find_spec hex, fun j hj => Nat.find_min hex hj⟩
  have hstep : ∀ j < K, SameSV E.S (τ.cover.α (p j)) (p (j + 1)) := by
    intro j hj
    have hn : ∀ i, M.vert (M.α (p j).1) ≠ E.S.vertex i := fun i h => hKmin j hj ⟨i, h⟩
    rw [hpS]
    exact sameSV_of_cut_vert rfl
      ((VFCurve.cut_vert_eq_iff_of_not hn _).2 (C.hQf.vert_famNext (hpQ j)).symm)
  -- 条带 0 中
  have hD0 : τ.InStripD E.S (p 0) := by
    have h0 : τ.InStripD E.S (τ.sBase E.S) := Relation.ReflTransGen.refl
    have h1 : τ.InStripD E.S (τ.cover.α (τ.cover.α (E.S.outC (sIdx E.n 0), τ.sPos E.S 0))) :=
      h0.α
    rw [τ.cover.α_α] at h1
    rw [hp0]
    exact h1.cylReach (cylReach_of_sameSV (sameSV_of_cut_vert rfl
      ((VFCurve.cut_vert_eq_outC_iff E.hS (sIdx E.n 0) o₀).2 ho₀s).symm))
  have hD : ∀ k ≤ K, τ.InStripD E.S (p k) := by
    intro k
    induction k with
    | zero => intro _; exact hD0
    | succ k ih =>
      intro hk
      exact (ih (by omega)).α.cylReach (cylReach_of_sameSV (hstep k (by omega)))
  -- 第一个 `g = h` 的高侧面
  have hPK := C.avail_stop (hD K le_rfl) (hpQ K) hiK
  obtain ⟨k0, hk0, hk0min⟩ : ∃ k0, τ.gR E.S E.a (τ.sface E.S (τ.cover.α (p k0))) =
      τ.hR E.S E.a (τ.sface E.S (τ.cover.α (p k0))) ∧ ∀ j < k0,
      τ.gR E.S E.a (τ.sface E.S (τ.cover.α (p j))) ≠
        τ.hR E.S E.a (τ.sface E.S (τ.cover.α (p j))) := by
    classical
    have hex' : ∃ k, τ.gR E.S E.a (τ.sface E.S (τ.cover.α (p k))) =
        τ.hR E.S E.a (τ.sface E.S (τ.cover.α (p k))) := ⟨K, hPK⟩
    exact ⟨Nat.find hex', Nat.find_spec hex', fun j hj => Nat.find_min hex' hj⟩
  have hk0K : k0 ≤ K := by
    by_contra h
    exact hk0min K (by omega) hPK
  rcases Nat.eq_zero_or_pos k0 with h0 | hpos
  · subst h0
    have h0D := hD0
    rw [hp0] at h0D hk0
    exact C.avail_start h0D ho₀s ho₀Q hk0
  · obtain ⟨j, rfl⟩ : ∃ j, k0 = j + 1 := ⟨k0 - 1, by omega⟩
    exact C.avail_step (hD j (by omega)) (hpQ j) (hD (j + 1) hk0K) (hpQ (j + 1))
      (hstep j (by omega)) (hk0min j (by omega)) hk0

end ArcCtx

end SixData

end GNW.CMap.TorusCoords
