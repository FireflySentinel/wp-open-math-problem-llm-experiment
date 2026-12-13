module

public import GNW.TorusStripHeight
public import GNW.TorusStripReachAux

@[expose] public section

/-!
# 条带 0 中的半边与条带面（`CylReach` 与 `stripGraph` 的对应）

* `sBase`：`L[0]` 的那个半边，`sface (sBase) = lGap 0`。`InStripD p`：半边 `p` 在条带 0 中（从 `sBase` 经
  `CylReach` 可达）。
* `cylReach_symm`、`cylReach_of_sameSV`、`InStripD.cylReach`、`InStripD.α`：可达的基本性质。
* `inStrip_iff`：条带面在条带 0 中当且仅当它是条带 0 中某个半边的 `sface`。
* `InStripD.shift`：条带 0 按 `curveCls S` 的整数倍平移不变。
* `InStripD.eq_shift`：条带 0 中同一原半边的两个提升相差 `curveCls S` 的整数倍（要 `ZeroClassBd` 与两个类线性
  无关的平衡圈组，以及某个 `a` 有 `[a, curveCls S] = 1`）。
* `inStrip_sface_eq_shift`：条带 0 中两个不在洞里的条带面若圆柱面相同，则相差 `curveCls S` 的整数倍的平移。
-/

open Equiv Function

set_option linter.unusedSectionVars false

namespace GNW.CMap.TorusCoords

variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D} (τ : M.TorusCoords) {n : ℕ}
  (S : M.VFCurve n)

/-- 条带 0 的基准半边：`L[0]` 的那个半边。 -/
noncomputable def sBase : D × ℤ × ℤ := τ.cover.α (S.outC (sIdx n 0), τ.sPos S 0)

lemma sface_sBase : τ.sface S (τ.sBase S) = τ.lGap S 0 := rfl

/-- 半边在条带 0 中。 -/
def InStripD (p : D × ℤ × ℤ) : Prop := τ.CylReach S (τ.sBase S) p

variable {τ S}

lemma cylReach_symm {p q : D × ℤ × ℤ} (h : τ.CylReach S p q) : τ.CylReach S q p :=
  sr_cylReach_symm h

lemma cylReach_of_sameSV {p q : D × ℤ × ℤ} (h : SameSV S p q) : τ.CylReach S p q :=
  sr_cylReach_of_sameSV h

lemma InStripD.cylReach {p q : D × ℤ × ℤ} (hp : τ.InStripD S p) (h : τ.CylReach S p q) :
    τ.InStripD S q :=
  Relation.ReflTransGen.trans hp h

lemma InStripD.α {p : D × ℤ × ℤ} (hp : τ.InStripD S p) : τ.InStripD S (τ.cover.α p) :=
  Relation.ReflTransGen.tail hp (Or.inr rfl)

lemma InStripD.inStrip (hS : S.IsSimple) {p : D × ℤ × ℤ} (hp : τ.InStripD S p) :
    τ.InStrip S (τ.sface S p) :=
  sr_reachable_of_cylReach hp

theorem inStrip_iff (hS : S.IsSimple) (X : τ.SFace S) :
    τ.InStrip S X ↔ ∃ p, τ.InStripD S p ∧ τ.sface S p = X := by
  constructor
  · intro hX
    have hX' : Relation.ReflTransGen (τ.stripGraph S).Adj (τ.lGap S 0) X :=
      (SimpleGraph.reachable_iff_reflTransGen _ _).1 hX
    clear hX
    induction hX' with
    | refl => exact ⟨τ.sBase S, Relation.ReflTransGen.refl, rfl⟩
    | tail _ hadj ih =>
      obtain ⟨p, hp, rfl⟩ := ih
      obtain ⟨-, p', q', hpq', hX', hY'⟩ := hadj
      have hp' : τ.InStripD S p' := by
        rcases hX' with h | h
        · exact hp.cylReach (sr_cylReach_of_sface_eq hS h)
        · have h1 := (hp.cylReach (sr_cylReach_of_sface_eq hS h)).α
          rwa [τ.cover.α_α] at h1
      have hq' := hp'.cylReach (cylReach_of_sameSV hpq')
      rcases hY' with h | h
      · exact ⟨q', hq', h.symm⟩
      · exact ⟨τ.cover.α q', hq'.α, h.symm⟩
  · rintro ⟨p, hp, rfl⟩
    exact hp.inStrip hS

/-- 条带 0 按 `curveCls S` 的整数倍平移不变。 -/
theorem InStripD.shift (hS : S.IsSimple) {p : D × ℤ × ℤ} (hp : τ.InStripD S p) (k : ℤ) :
    τ.InStripD S (p.1, p.2 + k • τ.curveCls S) := by
  have h1 : τ.CylReach S (τ.sBase S) ((τ.sBase S).1, (τ.sBase S).2 + k • τ.curveCls S) :=
    sr_cylReach_zsmul_of (sr_cylReach_base_shift hS (τ.sPos_succ S) (τ.sPos_add S 0)) k
  exact Relation.ReflTransGen.trans h1 (sr_cylReach_shift _ hp)

/-- 条带 0 中同一原半边的两个提升相差 `curveCls S` 的整数倍。 -/
theorem InStripD.eq_shift (hτ : τ.IsGood) (hZ : τ.ZeroClassBd) (hS : S.IsSimple)
    {C₁ C₂ : Finset D} (h₁ : M.Balanced C₁) (h₂ : M.Balanced C₂)
    (hdet : det (τ.cls C₁) (τ.cls C₂) ≠ 0) {a : ℤ × ℤ} (ha : det a (τ.curveCls S) = 1)
    {p q : D × ℤ × ℤ} (hp : τ.InStripD S p) (hq : τ.InStripD S q) (hpq : p.1 = q.1) :
    ∃ k : ℤ, q.2 = p.2 + k • τ.curveCls S := by
  have hr : τ.CylReach S p q := Relation.ReflTransGen.trans (cylReach_symm hp) hq
  have h0 : det (q.2 - p.2) (τ.curveCls S) = 0 := by
    exact cylReach_same_dart hτ hZ hS h₁ h₂ hdet hr hpq
  refine ⟨det a (q.2 - p.2), ?_⟩
  rw [← sr_eq_smul_of_det ha h0]
  abel

/-- 条带 0 中两个不在洞里的条带面，圆柱面相同则相差 `curveCls S` 的整数倍的平移。 -/
theorem inStrip_sface_eq_shift (hτ : τ.IsGood) (hZ : τ.ZeroClassBd) (hS : S.IsSimple)
    {C₁ C₂ : Finset D} (h₁ : M.Balanced C₁) (h₂ : M.Balanced C₂)
    (hdet : det (τ.cls C₁) (τ.cls C₂) ≠ 0) {a : ℤ × ℤ} (ha : det a (τ.curveCls S) = 1)
    {X Y : τ.SFace S} (hX : τ.InStrip S X) (hY : τ.InStrip S Y) (hXY : X.2 = Y.2)
    (hin : X.2 ≠ S.cut.cornerFace (S.inC 0)) (hout : X.2 ≠ S.cut.cornerFace (S.outC 0)) :
    ∃ k : ℤ, Y = τ.sshift S (k • τ.curveCls S) X := by
  obtain ⟨p, hp, rfl⟩ := (inStrip_iff hS X).1 hX
  obtain ⟨q, hq, rfl⟩ := (inStrip_iff hS Y).1 hY
  have hXY' : S.cut.face p.1 = S.cut.face q.1 := hXY
  have hnv : ∀ i, M.face p.1 ≠ S.face i := by
    intro i hi
    rcases VFCurve.cut_face_of_mem hS hi with h | h
    · exact hin h
    · exact hout h
  have hMf : M.face p.1 = M.face q.1 := (VFCurve.cut_face_eq_iff_of_not_mem hnv q.1).1 hXY'
  obtain ⟨m, hm⟩ := ((M.face_eq_iff _ _).1 hMf).exists_nat_pow_eq
  have hr : τ.CylReach S p ((τ.cover.φ ^ m) p) := sr_cylReach_cover_φ_pow fun j _ =>
    sr_cut_φ_of_not_mem fun i hi => hnv i (by
      rw [← hi]; exact (M.face_eq_iff _ _).2 (sameCycle_pow_apply _ _ j))
  have hr1 : ((τ.cover.φ ^ m) p).1 = q.1 := by rw [sr_cover_φ_pow_fst, hm]
  obtain ⟨k, hk⟩ := InStripD.eq_shift hτ hZ hS h₁ h₂ hdet ha (hp.cylReach hr) hq hr1
  refine ⟨k, ?_⟩
  have hq_eq : q = shift (k • τ.curveCls S) ((τ.cover.φ ^ m) p) := Prod.ext hr1.symm hk
  show (τ.cover.face q, S.cut.face q.1) =
    (τ.shiftFace (k • τ.curveCls S) (τ.cover.face p), S.cut.face p.1)
  rw [← hXY', hq_eq, ← shiftFace_face, sr_cover_face_pow]

end GNW.CMap.TorusCoords
