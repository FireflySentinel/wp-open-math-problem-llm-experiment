module

public import GNW.TorusSixLevelLift

@[expose] public section

/-!
# 第 6 节：层圈 `Q`（PROOF.md 6.1，用奇偶性代替“界边是一条简单路”）

`h = hR E.S E.a = min (f, g)` 是条带 0 上的函数（GNW/TorusStripHeight.lean）。按 `Γ` 平移它加 `N = n + 1`，
所以每个原半边 `d` 的“层”在模 `N` 下良定：取 `d` 在条带 0 中的一个提升 `p`，若 `p` 两侧面的 `h` 是
`{t - 1, t}`，`d` 在第 `t mod N` 层。在环面 `M` 上，第 `r` 层的半边在 `S` 的第 `r` 个顶点（`L` 份，两侧间隙
`h` 为 `r - 1`、`r`）与第 `r - 1` 个顶点（`R` 份，两侧间隙 `h` 为 `r - 1`、`r`）处度数为奇，其余顶点处为偶
（不同层不共用顶点，因为一个顶点各扇区的 `h` 相差至多一）。握手给出第 `r` 层里从 `s_r` 到 `s_{r-1}` 的简单路
`P_r`，各层的路点不交；按方向（从 `s_r` 出发）拼起来是经过全部 `S` 顶点的单个有向圈 `Q`。

`Q` 的面高 `h_Q`（`exists_height`）规范化为 `h_Q (L[k]) = k`；`[cls Q, a] = 1` 给出 `h_Q (R_a[k]) = k + 1`。
`Q` 的每条半边在条带 0 中的提升两侧，`h` 与 `h_Q` 相等（沿一条层路两侧的 `h_Q` 是常数，起点处由 `L` 间隙定下）。
-/

open Equiv Function

set_option linter.unusedSectionVars false

namespace GNW.CMap.TorusCoords

variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D} {τ : M.TorusCoords}

lemma det_smul_right' (x y : ℤ × ℤ) (t : ℤ) : det x (t • y) = t * det x y := by
  unfold det
  simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

lemma det_Na_sub_a {a Γ : ℤ × ℤ} {N : ℤ} (h : det a Γ = 1) : det (N • a - Γ) a = 1 := by
  obtain ⟨a1, a2⟩ := a
  obtain ⟨g1, g2⟩ := Γ
  simp only [det, Prod.smul_mk, Prod.mk_sub_mk, smul_eq_mul] at h ⊢
  linear_combination h

lemma det_Na_sub_Γ {a Γ : ℤ × ℤ} {N : ℤ} (h : det a Γ = 1) : det (N • a - Γ) Γ = N := by
  obtain ⟨a1, a2⟩ := a
  obtain ⟨g1, g2⟩ := Γ
  simp only [det, Prod.smul_mk, Prod.mk_sub_mk, smul_eq_mul] at h ⊢
  linear_combination N * h

namespace SixData

variable (E : SixData τ)

/-- **层圈**：`Q` 是经过 `S` 全部顶点、在每个经过点正向穿过的单个有向圈；它的面高 `h_Q` 在 `L[k]` 上取 `k`，
在 `R_a[k]` 上取 `k + 1`；`Q` 的半边在条带 0 中的提升两侧 `h = h_Q`。 -/
theorem exists_levelCycle (hτ : τ.IsGood) (hZ : τ.ZeroClassBd) (hM : M.IsTorus) :
    ∃ (Q : Finset D) (hQ : τ.cover.Face → ℤ),
      M.IsFamily Q ∧ M.famCycles Q = {Q} ∧ PosCross E.S Q ∧ τ.IsHeight Q hQ ∧
      (∀ k, hQ (τ.lGap E.S k).1 = k) ∧ (∀ k, hQ (τ.rGap E.S E.a k).1 = k + 1) ∧
      ∀ p : D × ℤ × ℤ, p.1 ∈ Q → τ.InStrip E.S (τ.sface E.S p) →
        τ.hR E.S E.a (τ.sface E.S p) = hQ (τ.sface E.S p).1 ∧
        τ.hR E.S E.a (τ.sface E.S (τ.cover.α p)) = hQ (τ.sface E.S (τ.cover.α p)).1 := by
  choose m e he using fun r : ℤ => exists_dpath (E.sv_ne r) (E.flow_Lay_sum hτ hZ r)
  have hQf := isFamily_Q hτ hZ he
  have hpos := posCross_Q hτ hZ he
  obtain ⟨ψ, hψ, hψL⟩ : ∃ ψ : τ.cover.Face → ℤ, τ.IsHeight (E.Qset m e) ψ ∧
      ∀ k, ψ (τ.lGap E.S k).1 = k := by
    obtain ⟨ψ₀, hrot, hshift⟩ := exists_height hτ (E.Qset m e) hQf.balanced
    have hψ₀ : τ.IsHeight (E.Qset m e) ψ₀ := ⟨hrot, hshift⟩
    refine ⟨fun F => ψ₀ F + -ψ₀ (τ.lGap E.S 0).1, hψ₀.add_const _, ?_⟩
    intro k
    induction k using Int.induction_on with
    | zero => simp
    | succ i ih =>
      have := hψ₀.lGap_succ E.hS hpos i
      simp only at ih ⊢
      rw [this]
      linarith
    | pred i ih =>
      have := hψ₀.lGap_succ E.hS hpos (-(i : ℤ) - 1)
      rw [sub_add_cancel] at this
      simp only at ih ⊢
      linarith
  have hcls := cls_Q hτ hZ he hψ hψL
  have hdetA : det (τ.cls (E.Qset m e)) E.a = 1 := by
    rw [hcls]; exact det_Na_sub_a E.ha
  have hdetΓ : det (τ.cls (E.Qset m e)) (τ.curveCls E.S) = (E.n : ℤ) + 1 := by
    rw [hcls]; exact det_Na_sub_Γ E.ha
  refine ⟨E.Qset m e, ψ, hQf, famCycles_Q hτ hZ he, hpos, hψ, hψL, ?_, ?_⟩
  · intro k
    rw [hψ.rGap, hψL, hdetA]
  · intro p hpQ hpin
    obtain ⟨i, hi, t, ht, hpe⟩ := mem_Qset.1 hpQ
    have hpD : τ.InStripD E.S p := inStripD_of_inStrip E.hS hpin
    obtain ⟨hL, h1, h2, h3, h4⟩ := lift_spec hτ hZ he hψ hψL hi t ht
    have hpD' : τ.InStripD E.S (e i t, p.2) := by rw [hpe]; exact hpD
    obtain ⟨k, hk⟩ := E.eq_shift_dart hτ hZ hL hpD'
    have hp : p = (e i t, E.lpos e i t + k • τ.curveCls E.S) := Prod.ext hpe.symm hk
    have hshF : ∀ q : D × ℤ × ℤ, ψ (τ.cover.face (q.1, q.2 + k • τ.curveCls E.S)) =
        ψ (τ.cover.face q) + k * ((E.n : ℤ) + 1) := by
      intro q
      have e1 : τ.cover.face (q.1, q.2 + k • τ.curveCls E.S) =
          τ.shiftFace (k • τ.curveCls E.S) (τ.cover.face q) := by
        rw [shiftFace_face]; rfl
      rw [e1, hψ.shift, det_smul_right', hdetΓ]
    subst hp
    constructor
    · show E.ht _ = ψ (τ.cover.face _)
      rw [E.ht_shift_dart hτ hL k, hshF (e i t, E.lpos e i t), h1, h3]
    · show E.ht _ = ψ (τ.cover.face _)
      have e2 : τ.cover.α (e i t, E.lpos e i t + k • τ.curveCls E.S) =
          ((τ.cover.α (e i t, E.lpos e i t)).1,
            (τ.cover.α (e i t, E.lpos e i t)).2 + k • τ.curveCls E.S) := by
        simp only [cover_α_apply, Prod.mk.injEq, true_and]
        exact add_right_comm _ _ _
      rw [E.ht_shift_dart_α hτ hL k, e2, hshF, h2, h4]

end SixData

end GNW.CMap.TorusCoords
