module

public import GNW.TorusSixArcBase

@[expose] public section

/-!
# 第 6.2 节：洞里的面与 `S` 的两份（GNW/TorusSixArc.lean 用）

* `lGap_of_hOut`、`rGap_of_hIn`：条带 0 中圆柱面是洞 `hOut`（`hIn`）的面都是 `L`（`R`）间隙。
  证法：取条带 0 中的半边 `p`（`inStrip_iff`），沿原面走到锚角 `α (outC i)`（`α (inC (i+1))`），条带面不变
  （`sr_reach_anchor`）；间隙本身也在条带 0 中（`inStrip_lGap`、`inStrip_rGap`），同样走到同一个锚角；两个锚角
  的提升相差 `Γ` 的整数倍（`InStripD.eq_shift`），再用 `lGap_add_zsmul`、`rGap_add_zsmul`。
* `lcopy`、`rcopy`：`S` 的第 `i` 个顶点的 `L` 份（扇区 `S.sector i` 那份）处，切口角 `outC i` 两侧的条带面是
  相邻两个 `L` 间隙 `L[k]`（`scf`）、`L[k+1]`（`ccf`）；`R` 份处切口角 `inC i` 两侧是 `R[k+1]`（`scf`）、`R[k]`
  （`ccf`）。`hQ` 的差由 `PosCross` 与 `sum_sectorOf_eq` 得到。
* `lcopy_vals`、`rcopy_vals`：这两份处所有面的 `f`、`g`、`hQ` 的取值范围。
* 辅助：`sah_anchor`（沿 `S` 经过的面走到锚角）、`sah_shift`（第一分量相同的两个条带 0 半边，条带面相差
  `Γ` 的整数倍平移）、`sah_corner`（`hQ` 在角 `outC i` 处比 `inC i` 处大一）。
-/

open Equiv Function

set_option linter.unusedSectionVars false

namespace GNW.CMap.TorusCoords

variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D} {τ : M.TorusCoords}

namespace SixData

variable {E : SixData τ}

/-! ## 辅助：沿 `S` 经过的面走到锚角 -/

section Aux

variable {n : ℕ} {S : M.VFCurve n}

/-- 条带 0 中的半边 `p` 在 `S` 经过的第 `i` 个面里，沿面走到锚角 `x`（途中不碰另一个角 `y`）：得到条带 0 中
普覆面相同、第一分量是 `x` 的半边。 -/
lemma sah_anchor (hS : S.IsSimple) {p : D × ℤ × ℤ} (hp : τ.InStripD S p) {i : Fin (n + 1)}
    {x y : D} (hxy : (x = M.α (S.outC i) ∧ y = M.α (S.inC (i + 1))) ∨
      (x = M.α (S.inC (i + 1)) ∧ y = M.α (S.outC i)))
    (hi : M.face p.1 = S.face i)
    (hex : ∃ m : ℕ, (M.φ ^ m) p.1 = x ∧ ∀ k < m, (M.φ ^ k) p.1 ≠ y) :
    ∃ p' : D × ℤ × ℤ, τ.InStripD S p' ∧ p'.1 = x ∧ τ.cover.face p' = τ.cover.face p := by
  obtain ⟨m, hm, hr⟩ := sr_reach_anchor (τ := τ) hS hxy hi hex
  exact ⟨(τ.cover.φ ^ m) p, hp.cylReach hr, (sr_cover_φ_pow_fst m p).trans hm,
    sr_cover_face_pow m p⟩

end Aux

namespace ArcCtx

variable (C : E.ArcCtx)
include C

/-- 条带 0 中第一分量相同的两个半边，条带面相差 `Γ` 的整数倍平移。 -/
lemma sah_shift {p q : D × ℤ × ℤ} (hp : τ.InStripD E.S p) (hq : τ.InStripD E.S q)
    (h : p.1 = q.1) :
    ∃ t : ℤ, τ.sface E.S q = τ.sshift E.S (t • τ.curveCls E.S) (τ.sface E.S p) := by
  obtain ⟨t, ht⟩ := InStripD.eq_shift C.hτ C.hZ E.hS E.hA.balanced E.hB.balanced E.det_cls_A_B
    E.ha hp hq h
  refine ⟨t, ?_⟩
  have e : q = shift (t • τ.curveCls E.S) p := Prod.ext h.symm ht
  rw [e]
  rfl

/-- 绕 `S` 的第 `i` 个顶点的扇区：`hQ` 在角 `outC i` 处比在角 `inC i` 处大一（`PosCross`）。 -/
lemma sah_corner (i : Fin (E.n + 1)) (z : ℤ × ℤ) :
    C.hQ (τ.cover.cornerFace (E.S.outC i, z)) = C.hQ (τ.cover.cornerFace (E.S.inC i, z)) + 1 := by
  have hP := potential_pow' (π := M.σ) (G := fun c => C.hQ (τ.cover.cornerFace (c, z)))
    (h := M.flow C.Q) (fun c => C.hQh.rot (c, z)) (E.S.sectorLen i) (E.S.inC i)
  rw [E.S.pow_sectorLen i, ← E.S.sum_sector (M.flow C.Q) i, C.hQpos i] at hP
  exact hP

/-- 条带 0 中圆柱面是洞 `hOut` 的面都是 `L` 间隙。 -/
theorem lGap_of_hOut {X : τ.SFace E.S} (hX : τ.InStrip E.S X) (h : X.2 = E.S.hOut) :
    ∃ k, X = τ.lGap E.S k := by
  obtain ⟨p, hp, rfl⟩ := (inStrip_iff E.hS X).1 hX
  have hc : E.S.cut.face p.1 = E.S.cut.cornerFace (E.S.outC 0) := h
  obtain ⟨i, hi⟩ : ∃ i, M.face p.1 = E.S.face i := by
    by_contra hno
    push Not at hno
    exact (VFCurve.cut_face_ne_new_of_not_mem hno).2 hc
  obtain ⟨p', hp', hp'1, hp'f⟩ := sah_anchor E.hS hp (Or.inl ⟨rfl, rfl⟩) hi
    ((VFCurve.cut_face_eq_outC_iff E.hS hi).1 hc)
  have hsf : τ.sface E.S p' = τ.sface E.S p := by
    refine Prod.ext hp'f ?_
    show E.S.cut.face p'.1 = E.S.cut.face p.1
    rw [hc, hp'1, ← VFCurve.cut_cornerFace_outC E.hS i 0, E.S.cut.cornerFace_eq]
    rfl
  have hq : τ.InStripD E.S
      (τ.cover.α (E.S.outC (sIdx E.n ((i : ℕ) : ℤ)), τ.sPos E.S ((i : ℕ) : ℤ))) :=
    sr_cylReach_lgap E.hS (τ.sPos_succ E.S) _
  rw [sIdx_fin] at hq
  obtain ⟨t, ht⟩ := C.sah_shift hq hp' hp'1.symm
  refine ⟨((i : ℕ) : ℤ) + t * (E.n + 1), ?_⟩
  rw [lGap_add_zsmul, ← hsf, ht]
  unfold lGap
  rw [sIdx_fin]

/-- 条带 0 中圆柱面是洞 `hIn` 的面都是 `R` 间隙。 -/
theorem rGap_of_hIn {X : τ.SFace E.S} (hX : τ.InStrip E.S X) (h : X.2 = E.S.hIn) :
    ∃ k, X = τ.rGap E.S E.a k := by
  obtain ⟨p, hp, rfl⟩ := (inStrip_iff E.hS X).1 hX
  have hc : E.S.cut.face p.1 = E.S.cut.cornerFace (E.S.inC 0) := h
  obtain ⟨i, hi⟩ : ∃ i, M.face p.1 = E.S.face i := by
    by_contra hno
    push Not at hno
    exact (VFCurve.cut_face_ne_new_of_not_mem hno).1 hc
  obtain ⟨p', hp', hp'1, hp'f⟩ := sah_anchor E.hS hp (Or.inr ⟨rfl, rfl⟩) hi
    ((VFCurve.cut_face_eq_inC_iff E.hS hi).1 hc)
  have hcx : E.S.cut.face (M.α (E.S.inC (i + 1))) = E.S.cut.cornerFace (E.S.inC 0) := by
    rw [← VFCurve.cut_cornerFace_inC E.hS (i + 1) 0, E.S.cut.cornerFace_eq]
    rfl
  have hsf : τ.sface E.S p' = τ.sface E.S p := by
    refine Prod.ext hp'f ?_
    show E.S.cut.face p'.1 = E.S.cut.face p.1
    rw [hc, hp'1, hcx]
  -- `R[i]` 的半边
  have hq : τ.InStripD E.S (M.σ (E.S.outC i), τ.sPos E.S ((i : ℕ) : ℤ) + E.a) := by
    have := srg_inStripD_rGap C.hτ E.hS E.hA E.tight_A E.hAa E.ha ((i : ℕ) : ℤ)
    rwa [sIdx_fin] at this
  have hqR : τ.sface E.S (M.σ (E.S.outC i), τ.sPos E.S ((i : ℕ) : ℤ) + E.a) =
      τ.rGap E.S E.a ((i : ℕ) : ℤ) := by
    unfold rGap
    rw [sIdx_fin]
  have hqi : M.face (M.σ (E.S.outC i)) = E.S.face i := rfl
  have hqc : E.S.cut.face (M.σ (E.S.outC i)) = E.S.cut.cornerFace (E.S.inC 0) := by
    rw [← VFCurve.cut_cornerFace_inC_eq_face E.hS i, VFCurve.cut_cornerFace_inC E.hS i 0]
  obtain ⟨q', hq', hq'1, hq'f⟩ := sah_anchor E.hS hq (Or.inr ⟨rfl, rfl⟩) hqi
    ((VFCurve.cut_face_eq_inC_iff E.hS hqi).1 hqc)
  have hqsf : τ.sface E.S q' = τ.sface E.S (M.σ (E.S.outC i), τ.sPos E.S ((i : ℕ) : ℤ) + E.a) := by
    refine Prod.ext hq'f ?_
    show E.S.cut.face q'.1 = E.S.cut.face (M.σ (E.S.outC i))
    rw [hqc, hq'1, hcx]
  obtain ⟨t, ht⟩ := C.sah_shift hq' hp' (hq'1.trans hp'1.symm)
  refine ⟨((i : ℕ) : ℤ) + t * (E.n + 1), ?_⟩
  rw [rGap_add_zsmul, ← hsf, ht, hqsf, hqR]

/-- `L` 份：切口角 `outC i` 两侧是相邻两个 `L` 间隙。 -/
theorem lcopy {r : D × ℤ × ℤ} (hr : τ.InStripD E.S r) {i : Fin (E.n + 1)}
    (hi : r.1 ∈ E.S.sector i) :
    SameSV E.S r (E.S.outC i, r.2) ∧ ∃ k, τ.scf E.S (E.S.outC i, r.2) = τ.lGap E.S k ∧
      τ.ccf E.S (E.S.outC i, r.2) = τ.lGap E.S (k + 1) := by
  have hsv : SameSV E.S r (E.S.outC i, r.2) :=
    sameSV_of_cut_vert rfl ((VFCurve.cut_vert_eq_outC_iff E.hS i r.1).2 hi)
  refine ⟨hsv, ?_⟩
  have hu : τ.InStripD E.S (E.S.outC i, r.2) := hr.cylReach (cylReach_of_sameSV hsv)
  have hout : E.S.cut.cornerFace (E.S.outC i) = E.S.hOut := VFCurve.cut_cornerFace_outC E.hS i 0
  obtain ⟨k, hk⟩ := C.lGap_of_hOut (AtV.inStrip E.hS hu (atV_scf _)) ((scf_snd _).trans hout)
  obtain ⟨k', hk'⟩ := C.lGap_of_hOut (AtV.inStrip E.hS hu (atV_ccf _)) ((ccf_snd _).trans hout)
  have e1 : (τ.scf E.S (E.S.outC i, r.2)).1 = τ.cover.cornerFace (E.S.inC i, r.2) := by
    rw [scf_fst]
    show τ.cover.face (E.S.cut.σ (E.S.outC i), r.2) = τ.cover.face (M.σ (E.S.inC i), r.2)
    rw [VFCurve.cut_σ_outC E.hS]
  have e2 : (τ.ccf E.S (E.S.outC i, r.2)).1 = τ.cover.cornerFace (E.S.outC i, r.2) := ccf_fst _
  have h1 := C.sah_corner i r.2
  rw [← e1, ← e2, hk, hk', C.hQL k, C.hQL k'] at h1
  exact ⟨k, hk, by rw [hk', h1]⟩

/-- `R` 份：切口角 `inC i` 两侧是相邻两个 `R` 间隙。 -/
theorem rcopy {r : D × ℤ × ℤ} (hr : τ.InStripD E.S r) {i : Fin (E.n + 1)}
    (hv : M.vert r.1 = E.S.vertex i) (hi : r.1 ∉ E.S.sector i) :
    SameSV E.S r (E.S.inC i, r.2) ∧ ∃ k, τ.scf E.S (E.S.inC i, r.2) = τ.rGap E.S E.a (k + 1) ∧
      τ.ccf E.S (E.S.inC i, r.2) = τ.rGap E.S E.a k := by
  have hsv : SameSV E.S r (E.S.inC i, r.2) :=
    sameSV_of_cut_vert rfl ((VFCurve.cut_vert_eq_inC_iff E.hS i r.1).2 ⟨hv, hi⟩)
  refine ⟨hsv, ?_⟩
  have hu : τ.InStripD E.S (E.S.inC i, r.2) := hr.cylReach (cylReach_of_sameSV hsv)
  have hin : E.S.cut.cornerFace (E.S.inC i) = E.S.hIn := VFCurve.cut_cornerFace_inC E.hS i 0
  obtain ⟨ka, hka⟩ := C.rGap_of_hIn (AtV.inStrip E.hS hu (atV_scf _)) ((scf_snd _).trans hin)
  obtain ⟨kb, hkb⟩ := C.rGap_of_hIn (AtV.inStrip E.hS hu (atV_ccf _)) ((ccf_snd _).trans hin)
  have e1 : (τ.scf E.S (E.S.inC i, r.2)).1 = τ.cover.cornerFace (E.S.outC i, r.2) := by
    rw [scf_fst]
    show τ.cover.face (E.S.cut.σ (E.S.inC i), r.2) = τ.cover.face (M.σ (E.S.outC i), r.2)
    rw [VFCurve.cut_σ_inC E.hS]
  have e2 : (τ.ccf E.S (E.S.inC i, r.2)).1 = τ.cover.cornerFace (E.S.inC i, r.2) := ccf_fst _
  have h1 := C.sah_corner i r.2
  rw [← e1, ← e2, hka, hkb, C.hQR ka, C.hQR kb] at h1
  have hab : ka = kb + 1 := by linarith
  exact ⟨kb, by rw [hka, hab], hkb⟩

/-- `L` 份处各面的取值。 -/
theorem lcopy_vals {r : D × ℤ × ℤ} (hr : τ.InStripD E.S r) {i : Fin (E.n + 1)}
    (hi : r.1 ∈ E.S.sector i) : ∃ k,
    τ.scf E.S (E.S.outC i, r.2) = τ.lGap E.S k ∧ τ.ccf E.S (E.S.outC i, r.2) = τ.lGap E.S (k + 1) ∧
    ∀ X, τ.AtV E.S X r → (τ.fL E.S X = k ∨ τ.fL E.S X = k + 1) ∧ k + 1 ≤ τ.gR E.S E.a X ∧
      (C.hQ X.1 = k ∨ C.hQ X.1 = k + 1) := by
  obtain ⟨hsv, k, hk, hk'⟩ := C.lcopy hr hi
  refine ⟨k, hk, hk', fun X hX => ?_⟩
  have hA : τ.AtV E.S (τ.lGap E.S k) r := by
    rw [← hk]; exact (atV_scf _).congr hsv.symm
  have hB : τ.AtV E.S (τ.lGap E.S (k + 1)) r := by
    rw [← hk']; exact (atV_ccf _).congr hsv.symm
  have f1 := C.f_atV (inStrip_lGap E.hS k) hA hX
  have f2 := C.f_atV (inStrip_lGap E.hS (k + 1)) hB hX
  have g2 := C.g_atV (inStrip_lGap E.hS (k + 1)) hB hX
  have q1 := C.q_atV hA hX
  have q2 := C.q_atV hB hX
  rw [C.f_lGap k] at f1
  rw [C.f_lGap (k + 1)] at f2
  rw [C.hQL k] at q1
  rw [C.hQL (k + 1)] at q2
  have g0 := C.g_lGap (k + 1)
  rw [abs_le] at f1 f2 g2 q1 q2
  refine ⟨by omega, by omega, by omega⟩

/-- `R` 份处各面的取值。 -/
theorem rcopy_vals {r : D × ℤ × ℤ} (hr : τ.InStripD E.S r) {i : Fin (E.n + 1)}
    (hv : M.vert r.1 = E.S.vertex i) (hi : r.1 ∉ E.S.sector i) : ∃ k,
    τ.scf E.S (E.S.inC i, r.2) = τ.rGap E.S E.a (k + 1) ∧
    τ.ccf E.S (E.S.inC i, r.2) = τ.rGap E.S E.a k ∧
    ∀ X, τ.AtV E.S X r → (τ.gR E.S E.a X = k + 1 ∨ τ.gR E.S E.a X = k + 2) ∧
      k + 2 ≤ τ.fL E.S X ∧ (C.hQ X.1 = k + 1 ∨ C.hQ X.1 = k + 2) := by
  obtain ⟨hsv, k, hk, hk'⟩ := C.rcopy hr hv hi
  refine ⟨k, hk, hk', fun X hX => ?_⟩
  have hA : τ.AtV E.S (τ.rGap E.S E.a (k + 1)) r := by
    rw [← hk]; exact (atV_scf _).congr hsv.symm
  have hB : τ.AtV E.S (τ.rGap E.S E.a k) r := by
    rw [← hk']; exact (atV_ccf _).congr hsv.symm
  have g1 := C.g_atV (C.hR0 (k + 1)) hA hX
  have g2 := C.g_atV (C.hR0 k) hB hX
  have f1 := C.f_atV (C.hR0 (k + 1)) hA hX
  have q1 := C.q_atV hA hX
  have q2 := C.q_atV hB hX
  rw [C.g_rGap (k + 1)] at g1
  rw [C.g_rGap k] at g2
  rw [C.hQR (k + 1)] at q1
  rw [C.hQR k] at q2
  have f0 := C.f_rGap (k + 1)
  rw [abs_le] at g1 g2 f1 q1 q2
  refine ⟨by omega, by omega, by omega⟩

end ArcCtx

end SixData

end GNW.CMap.TorusCoords
