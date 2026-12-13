module

public import GNW.TorusSixLevel
public import GNW.TorusCylArcSector

@[expose] public section

/-!
# 第 6.2 节的公共设定（GNW/TorusSixArc.lean 用）

* `CylArc.QUp`、`CylArc.QDown`：截弧在一个顶点处升、降（原样从 GNW/TorusSixArc.lean 移来）。
* `AtV X u`：条带面 `X` 在条带顶点 `u`（`u` 是该顶点的一个半边）处。`scf q`：圆柱角 `q`（从 `q` 转到
  `S.cut.σ q`）里的条带面；`ccf q`：普覆角 `q`（从 `q` 转到 `σ q`）里的条带面。两者在不是切口角的 `q` 处相同。
* `SixData.ArcCtx E`：`exists_peakArc` 的假设打包（层圈 `Q` 与面高 `hQ`）。`f = fL`、`g = gR a`、`h = hR a`、
  `hQ` 的 1-Lipschitz、平移、间隙上的取值；条带 0 中投影相同的面、顶点相差 `Γ = curveCls S` 的整数倍平移。
* `SixData.StripArc C`：条带中的先升后降截弧（面 `Z 0..m+1`，顶点 `V 0..m`），投影到圆柱后是简单截弧所需的
  全部性质。`ArcCtx.exists_stripArc`（GNW/TorusSixArcStrip.lean）给出它，`StripArc.exists_cylArc`
  （GNW/TorusSixArcProj.lean）把它变成 `CylArc`。
-/

open Equiv Function

set_option linter.unusedSectionVars false

namespace GNW.CMap

variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D} {n : ℕ} {S : M.VFCurve n}

namespace CylArc

variable (CA : CylArc S) (Q : Finset D)

/-- 截弧在第 `k` 个顶点处升：`Q` 有出边在弧的扇区里，`Q` 的入边反向后都不在。 -/
def QUp (k : Fin (CA.m + 1)) : Prop :=
  (∃ o ∈ Q, o ∈ CA.sector k) ∧ ∀ e ∈ Q, M.α e ∉ CA.sector k

/-- 截弧在第 `k` 个顶点处降：`Q` 的出边都不在弧的扇区里，有入边反向后在。 -/
def QDown (k : Fin (CA.m + 1)) : Prop :=
  (∀ o ∈ Q, o ∉ CA.sector k) ∧ ∃ e ∈ Q, M.α e ∈ CA.sector k

end CylArc

namespace TorusCoords

variable {τ : M.TorusCoords}

/-! ## 条带顶点处的面 -/

section Vertex

variable (τ S) in
/-- 条带面 `X` 在条带顶点 `u` 处（`u` 是该顶点的一个半边）。 -/
def AtV (X : τ.SFace S) (u : D × ℤ × ℤ) : Prop := ∃ r, SameSV S u r ∧ τ.SAt S X r

variable (τ S) in
/-- 圆柱角 `q`（从 `q.1` 转到 `S.cut.σ q.1`）里的条带面。 -/
def scf (q : D × ℤ × ℤ) : τ.SFace S := τ.sface S (S.cut.σ q.1, q.2)

variable (τ S) in
/-- 普覆角 `q`（从 `q.1` 转到 `M.σ q.1`）里的条带面。 -/
def ccf (q : D × ℤ × ℤ) : τ.SFace S := τ.sface S (τ.cover.α q)

lemma sameSV_refl (p : D × ℤ × ℤ) : SameSV S p p := ⟨rfl, Perm.SameCycle.refl _ _⟩

lemma SameSV.trans {p q r : D × ℤ × ℤ} (h1 : SameSV S p q) (h2 : SameSV S q r) : SameSV S p r :=
  ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩

lemma SameSV.cut_vert {p q : D × ℤ × ℤ} (h : SameSV S p q) : S.cut.vert p.1 = S.cut.vert q.1 :=
  (S.cut.vert_eq_iff _ _).2 h.2

lemma SameSV.vert {p q : D × ℤ × ℤ} (h : SameSV S p q) : M.vert p.1 = M.vert q.1 :=
  VFCurve.vert_eq_of_cut_vert_eq h.cut_vert

lemma sameSV_cut_σ (p : D × ℤ × ℤ) : SameSV S p (S.cut.σ p.1, p.2) :=
  ⟨rfl, (Perm.SameCycle.refl _ _).apply_right⟩

lemma sameSV_of_cut_vert {p q : D × ℤ × ℤ} (h2 : p.2 = q.2) (h : S.cut.vert p.1 = S.cut.vert q.1) :
    SameSV S p q :=
  ⟨h2, (S.cut.vert_eq_iff _ _).1 h⟩

lemma AtV.congr {X : τ.SFace S} {u v : D × ℤ × ℤ} (h : SameSV S u v) (hX : τ.AtV S X u) :
    τ.AtV S X v := by
  obtain ⟨r, hr, hX⟩ := hX
  exact ⟨r, h.symm.trans hr, hX⟩

lemma atV_sface (p : D × ℤ × ℤ) : τ.AtV S (τ.sface S p) p := ⟨p, sameSV_refl p, Or.inl rfl⟩

lemma atV_ccf (q : D × ℤ × ℤ) : τ.AtV S (τ.ccf S q) q := ⟨q, sameSV_refl q, Or.inr rfl⟩

lemma atV_scf (q : D × ℤ × ℤ) : τ.AtV S (τ.scf S q) q :=
  ⟨(S.cut.σ q.1, q.2), sameSV_cut_σ q, Or.inl rfl⟩

lemma atV_sface_α (p : D × ℤ × ℤ) : τ.AtV S (τ.sface S p) (τ.cover.α p) :=
  ⟨τ.cover.α p, sameSV_refl _, Or.inr (by rw [τ.cover.α_α])⟩

lemma scf_snd (q : D × ℤ × ℤ) : (τ.scf S q).2 = S.cut.cornerFace q.1 := rfl

lemma ccf_snd (q : D × ℤ × ℤ) : (τ.ccf S q).2 = S.cut.cornerFace q.1 := by
  show S.cut.face (M.α q.1) = _
  rw [S.cut.cornerFace_eq]
  rfl

lemma ccf_fst (q : D × ℤ × ℤ) : (τ.ccf S q).1 = τ.cover.cornerFace q :=
  (τ.cover.cornerFace_eq q).symm

lemma scf_fst (q : D × ℤ × ℤ) : (τ.scf S q).1 = τ.cover.face (S.cut.σ q.1, q.2) := rfl

/-- 不是切口角处，两种角面相同。 -/
lemma scf_eq_ccf {q : D × ℤ × ℤ} (hq : ∀ i, q.1 ≠ S.inC i ∧ q.1 ≠ S.outC i) :
    τ.scf S q = τ.ccf S q := by
  refine Prod.ext ?_ ((scf_snd q).trans (ccf_snd q).symm)
  rw [scf_fst, ccf_fst, VFCurve.cut_σ_of_ne hq]
  rfl

/-- 顶点处的面要么是某个角的 `scf`，要么是某个角的 `ccf`。 -/
lemma AtV.cases {X : τ.SFace S} {u : D × ℤ × ℤ} (h : τ.AtV S X u) :
    ∃ q, SameSV S u q ∧ (X = τ.scf S q ∨ X = τ.ccf S q) := by
  obtain ⟨r, hr, hX | hX⟩ := h
  · refine ⟨(S.cut.σ.symm r.1, r.2), hr.trans ⟨rfl, ⟨-1, by rw [zpow_neg_one]; rfl⟩⟩, Or.inl ?_⟩
    · rw [hX]
      show _ = τ.sface S (S.cut.σ (S.cut.σ.symm r.1), r.2)
      rw [Equiv.apply_symm_apply]
  · exact ⟨r, hr, Or.inr hX⟩

/-- 同一顶点处的两个不同面相邻。 -/
lemma AtV.adj {X Y : τ.SFace S} {u : D × ℤ × ℤ} (hX : τ.AtV S X u) (hY : τ.AtV S Y u)
    (hne : X ≠ Y) : (τ.stripGraph S).Adj X Y := by
  obtain ⟨r, hr, hX⟩ := hX
  obtain ⟨r', hr', hY⟩ := hY
  exact ⟨hne, r, r', hr.symm.trans hr', hX, hY⟩

lemma exists_atV_of_adj {X Y : τ.SFace S} (h : (τ.stripGraph S).Adj X Y) :
    ∃ u, τ.AtV S X u ∧ τ.AtV S Y u := by
  obtain ⟨-, p, q, hpq, hX, hY⟩ := h
  exact ⟨p, ⟨p, sameSV_refl p, hX⟩, ⟨q, hpq, hY⟩⟩

/-- 条带 0 中的面所在的顶点在条带 0 中。 -/
lemma AtV.inStripD (hS : S.IsSimple) {X : τ.SFace S} {u : D × ℤ × ℤ} (hX : τ.InStrip S X)
    (h : τ.AtV S X u) : τ.InStripD S u := by
  obtain ⟨p, hp, rfl⟩ := (inStrip_iff hS X).1 hX
  obtain ⟨r, hr, hX | hX⟩ := h
  · exact (hp.cylReach (sr_cylReach_of_sface_eq hS hX)).cylReach
      (cylReach_of_sameSV hr.symm)
  · have h1 := (hp.cylReach (sr_cylReach_of_sface_eq hS hX)).α
    rw [τ.cover.α_α] at h1
    exact h1.cylReach (cylReach_of_sameSV hr.symm)

/-- 条带 0 中顶点处的面在条带 0 中。 -/
lemma AtV.inStrip (hS : S.IsSimple) {X : τ.SFace S} {u : D × ℤ × ℤ} (hu : τ.InStripD S u)
    (h : τ.AtV S X u) : τ.InStrip S X := by
  obtain ⟨r, hr, rfl | rfl⟩ := h
  · exact (hu.cylReach (cylReach_of_sameSV hr)).inStrip hS
  · exact (hu.cylReach (cylReach_of_sameSV hr)).α.inStrip hS

lemma AtV.translate {X : τ.SFace S} {u : D × ℤ × ℤ} (w : ℤ × ℤ) (h : τ.AtV S X u) :
    τ.AtV S (τ.sshift S w X) (u.1, u.2 + w) := by
  obtain ⟨r, hr, hX⟩ := h
  refine ⟨(r.1, r.2 + w), ⟨by rw [hr.1], hr.2⟩, ?_⟩
  rcases hX with rfl | rfl
  · exact Or.inl rfl
  · refine Or.inr ?_
    show _ = τ.sface S (τ.cover.α (TorusCoords.shift w r))
    rw [strip_cover_α_shift]
    rfl

/-! ## 平移 -/

lemma shiftFace_add (w w' : ℤ × ℤ) (F : τ.cover.Face) :
    τ.shiftFace w (τ.shiftFace w' F) = τ.shiftFace (w' + w) F := by
  obtain ⟨p, rfl⟩ := τ.cover.face_surjective F
  rw [shiftFace_face, shiftFace_face, shiftFace_face]
  congr 1
  refine Prod.ext rfl ?_
  show p.2 + w' + w = p.2 + (w' + w)
  abel

lemma sshift_add (w w' : ℤ × ℤ) (X : τ.SFace S) :
    τ.sshift S w (τ.sshift S w' X) = τ.sshift S (w' + w) X :=
  Prod.ext (shiftFace_add w w' X.1) rfl

lemma sshift_zero (X : τ.SFace S) : τ.sshift S 0 X = X := by
  obtain ⟨p, hp⟩ := τ.cover.face_surjective X.1
  refine Prod.ext ?_ rfl
  show τ.shiftFace 0 X.1 = X.1
  rw [← hp, shiftFace_face]
  congr 1
  exact Prod.ext rfl (add_zero _)

/-- 条带 0 按 `curveCls S` 的整数倍平移不变（面）。 -/
lemma InStrip.sshift_zsmul (hS : S.IsSimple) {X : τ.SFace S} (hX : τ.InStrip S X) (t : ℤ) :
    τ.InStrip S (τ.sshift S (t • τ.curveCls S) X) := by
  obtain ⟨p, hp, rfl⟩ := (inStrip_iff hS X).1 hX
  exact (hp.shift hS t).inStrip hS

lemma lGap_add_zsmul (k t : ℤ) :
    τ.lGap S (k + t * (n + 1)) = τ.sshift S (t • τ.curveCls S) (τ.lGap S k) := by
  induction t using Int.induction_on with
  | zero => simp [sshift_zero]
  | succ t ih =>
    rw [show k + (↑t + 1) * ((n : ℤ) + 1) = (k + ↑t * (n + 1)) + (n + 1) by ring, lGap_add, ih,
      sshift_add, add_smul, one_smul]
  | pred t ih =>
    have e := lGap_add (τ := τ) (S := S) (k + (-↑t - 1) * (n + 1))
    rw [show k + (-↑t - 1) * ((n : ℤ) + 1) + (n + 1) = k + -↑t * (n + 1) by ring, ih] at e
    have e2 := congrArg (τ.sshift S (-τ.curveCls S)) e
    rw [sshift_add, sshift_add, add_neg_cancel, sshift_zero] at e2
    rw [← e2]
    congr 1
    rw [sub_smul, neg_smul, one_smul]
    abel

lemma rGap_add_zsmul (T : ℤ × ℤ) (k t : ℤ) :
    τ.rGap S T (k + t * (n + 1)) = τ.sshift S (t • τ.curveCls S) (τ.rGap S T k) := by
  induction t using Int.induction_on with
  | zero => simp [sshift_zero]
  | succ t ih =>
    rw [show k + (↑t + 1) * ((n : ℤ) + 1) = (k + ↑t * (n + 1)) + (n + 1) by ring, rGap_add, ih,
      sshift_add, add_smul, one_smul]
  | pred t ih =>
    have e := rGap_add (τ := τ) (S := S) T (k + (-↑t - 1) * (n + 1))
    rw [show k + (-↑t - 1) * ((n : ℤ) + 1) + (n + 1) = k + -↑t * (n + 1) by ring, ih] at e
    have e2 := congrArg (τ.sshift S (-τ.curveCls S)) e
    rw [sshift_add, sshift_add, add_neg_cancel, sshift_zero] at e2
    rw [← e2]
    congr 1
    rw [sub_smul, neg_smul, one_smul]
    abel

end Vertex

namespace SixData

variable (E : SixData τ)

/-- `exists_peakArc` 的假设：层圈 `Q` 与它的面高 `hQ`。 -/
structure ArcCtx where
  hτ : τ.IsGood
  hZ : τ.ZeroClassBd
  Q : Finset D
  hQ : τ.cover.Face → ℤ
  hQf : M.IsFamily Q
  hQ1 : M.famCycles Q = {Q}
  hQpos : PosCross E.S Q
  hQh : τ.IsHeight Q hQ
  hQL : ∀ k, hQ (τ.lGap E.S k).1 = k
  hQR : ∀ k, hQ (τ.rGap E.S E.a k).1 = k + 1
  hQlev : ∀ p : D × ℤ × ℤ, p.1 ∈ Q → τ.InStrip E.S (τ.sface E.S p) →
    τ.hR E.S E.a (τ.sface E.S p) = hQ (τ.sface E.S p).1 ∧
    τ.hR E.S E.a (τ.sface E.S (τ.cover.α p)) = hQ (τ.sface E.S (τ.cover.α p)).1

/-- 条带中的先升后降截弧：面 `Z 0, …, Z (m+1)`（`Z 0` 是 `L` 间隙，`Z (m+1)` 是 `R` 间隙），第 `k` 个顶点
`V k`（`k ≤ m`）处从 `Z k` 走到 `Z (k+1)`；`hQ` 在 `k ≤ p` 处升一、`k > p` 处降一。内部面投影两两不同且不是洞，
顶点投影两两不同，内部顶点不在 `S` 上；起点若在 `S` 上则是 `L` 份（在扇区里），终点若在 `S` 上则是 `R` 份。 -/
structure StripArc (C : E.ArcCtx) where
  m : ℕ
  p : ℕ
  hp : p < m
  Z : ℕ → τ.SFace E.S
  V : ℕ → D × ℤ × ℤ
  inStrip : ∀ k ≤ m + 1, τ.InStrip E.S (Z k)
  atL : ∀ k ≤ m, τ.AtV E.S (Z k) (V k)
  atR : ∀ k ≤ m, τ.AtV E.S (Z (k + 1)) (V k)
  up : ∀ k ≤ p, C.hQ (Z (k + 1)).1 = C.hQ (Z k).1 + 1
  down : ∀ k, p < k → k ≤ m → C.hQ (Z (k + 1)).1 = C.hQ (Z k).1 - 1
  start : ∃ j, Z 0 = τ.lGap E.S j
  stop : ∃ j, Z (m + 1) = τ.rGap E.S E.a j
  hole : ∀ k, 1 ≤ k → k ≤ m → (Z k).2 ≠ E.S.hOut ∧ (Z k).2 ≠ E.S.hIn
  face_inj : ∀ k k', 1 ≤ k → k ≤ m → 1 ≤ k' → k' ≤ m → (Z k).2 = (Z k').2 → k = k'
  vert_inj : ∀ k k', k ≤ m → k' ≤ m → E.S.cut.vert (V k).1 = E.S.cut.vert (V k').1 → k = k'
  inner : ∀ k, 0 < k → k < m → ∀ i, M.vert (V k).1 ≠ E.S.vertex i
  startS : ∀ i, M.vert (V 0).1 = E.S.vertex i → (V 0).1 ∈ E.S.sector i
  stopS : ∀ i, M.vert (V m).1 = E.S.vertex i → (V m).1 ∉ E.S.sector i

variable {E}

namespace ArcCtx

variable (C : E.ArcCtx)
include C

/-! ## `hQ`、`f`、`g`、`h` 的基本性质 -/

lemma q_lip : τ.SLip E.S C.hQ := C.hQh.sLip C.hQf

lemma hR0 : ∀ k, τ.InStrip E.S (τ.rGap E.S E.a k) := E.inStrip_rGap C.hτ

lemma φ_lip : τ.SLip E.S (fun F => C.hQ F - 1) := fun X Y h => by
  show |C.hQ X.1 - 1 - (C.hQ Y.1 - 1)| ≤ 1
  rw [show C.hQ X.1 - 1 - (C.hQ Y.1 - 1) = C.hQ X.1 - C.hQ Y.1 by ring]
  exact C.q_lip X Y h

lemma φR : ∀ k, (fun F => C.hQ F - 1) (τ.rGap E.S E.a k).1 = k := fun k => by
  show C.hQ (τ.rGap E.S E.a k).1 - 1 = k
  rw [C.hQR]
  ring

lemma f_lip {X Y : τ.SFace E.S} (hX : τ.InStrip E.S X) (h : (τ.stripGraph E.S).Adj X Y) :
    |τ.fL E.S X - τ.fL E.S Y| ≤ 1 :=
  fL_lip E.hS C.q_lip C.hQL hX h

lemma g_lip {X Y : τ.SFace E.S} (hX : τ.InStrip E.S X) (h : (τ.stripGraph E.S).Adj X Y) :
    |τ.gR E.S E.a X - τ.gR E.S E.a Y| ≤ 1 :=
  gR_lip E.hS C.hR0 C.φ_lip C.φR hX h

lemma h_lip {X Y : τ.SFace E.S} (hX : τ.InStrip E.S X) (h : (τ.stripGraph E.S).Adj X Y) :
    |τ.hR E.S E.a X - τ.hR E.S E.a Y| ≤ 1 := by
  have h1 := C.f_lip hX h
  have h2 := C.g_lip hX h
  unfold hR
  exact (abs_min_sub_min_le_max _ _ _ _).trans (max_le h1 h2)

lemma q_adj {X Y : τ.SFace E.S} (h : (τ.stripGraph E.S).Adj X Y) : |C.hQ X.1 - C.hQ Y.1| ≤ 1 :=
  C.q_lip X Y h

/-- 同一顶点处两面的 `f` 至多差一。 -/
lemma f_atV {X Y : τ.SFace E.S} {u : D × ℤ × ℤ} (hX : τ.InStrip E.S X) (hXu : τ.AtV E.S X u)
    (hYu : τ.AtV E.S Y u) : |τ.fL E.S X - τ.fL E.S Y| ≤ 1 := by
  by_cases h : X = Y
  · rw [h, sub_self, abs_zero]; exact zero_le_one
  · exact C.f_lip hX (hXu.adj hYu h)

lemma g_atV {X Y : τ.SFace E.S} {u : D × ℤ × ℤ} (hX : τ.InStrip E.S X) (hXu : τ.AtV E.S X u)
    (hYu : τ.AtV E.S Y u) : |τ.gR E.S E.a X - τ.gR E.S E.a Y| ≤ 1 := by
  by_cases h : X = Y
  · rw [h, sub_self, abs_zero]; exact zero_le_one
  · exact C.g_lip hX (hXu.adj hYu h)

lemma h_atV {X Y : τ.SFace E.S} {u : D × ℤ × ℤ} (hX : τ.InStrip E.S X) (hXu : τ.AtV E.S X u)
    (hYu : τ.AtV E.S Y u) : |τ.hR E.S E.a X - τ.hR E.S E.a Y| ≤ 1 := by
  by_cases h : X = Y
  · rw [h, sub_self, abs_zero]; exact zero_le_one
  · exact C.h_lip hX (hXu.adj hYu h)

lemma q_atV {X Y : τ.SFace E.S} {u : D × ℤ × ℤ} (hXu : τ.AtV E.S X u) (hYu : τ.AtV E.S Y u) :
    |C.hQ X.1 - C.hQ Y.1| ≤ 1 := by
  by_cases h : X = Y
  · rw [h, sub_self, abs_zero]; exact zero_le_one
  · exact C.q_adj (hXu.adj hYu h)

lemma f_lGap (k : ℤ) : τ.fL E.S (τ.lGap E.S k) = k := fL_lGap E.hS C.q_lip C.hQL k

lemma g_rGap (k : ℤ) : τ.gR E.S E.a (τ.rGap E.S E.a k) = k + 1 :=
  gR_rGap E.hS C.hR0 C.φ_lip C.φR k

/-- `L` 间隙上 `g > f`。 -/
lemma g_lGap (k : ℤ) : k + 1 ≤ τ.gR E.S E.a (τ.lGap E.S k) := by
  obtain ⟨ψ, hψ, hψL, hψR⟩ := E.exists_heightA C.hτ
  exact (fL_lt_gR_lGap E.hS C.hR0 (hψ.sLip E.hA) hψL hψR k).2

/-- `R` 间隙上 `f > g`。 -/
lemma f_rGap (k : ℤ) : k + 2 ≤ τ.fL E.S (τ.rGap E.S E.a k) := by
  obtain ⟨ψ, hψ, hψL, hψR⟩ := E.exists_heightB C.hτ
  refine (gR_lt_fL_rGap E.hS C.hR0 C.φ_lip C.φR (hψ.sLip E.hB) hψL (fun k => ?_) k).2
  rw [hψR]
  have h1 : (2 : ℤ) ≤ ((E.n + 1 : ℕ) : ℤ) := by have := E.hn; push_cast; omega
  have h2 := E.he
  nlinarith

lemma h_lGap (k : ℤ) : τ.hR E.S E.a (τ.lGap E.S k) = k := by
  unfold hR
  rw [C.f_lGap]
  exact min_eq_left (by linarith [C.g_lGap k])

lemma h_rGap (k : ℤ) : τ.hR E.S E.a (τ.rGap E.S E.a k) = k + 1 := by
  unfold hR
  rw [C.g_rGap]
  exact min_eq_right (by linarith [C.f_rGap k])

lemma q_le_h {X : τ.SFace E.S} (hX : τ.InStrip E.S X) : C.hQ X.1 ≤ τ.hR E.S E.a X :=
  le_hR E.hS C.hR0 C.q_lip C.hQL C.hQR hX

lemma lGap_inj {k k' : ℤ} (h : τ.lGap E.S k = τ.lGap E.S k') : k = k' := by
  have := congrArg (τ.fL E.S) h
  rwa [C.f_lGap, C.f_lGap] at this

lemma rGap_inj {k k' : ℤ} (h : τ.rGap E.S E.a k = τ.rGap E.S E.a k') : k = k' := by
  have := congrArg (τ.gR E.S E.a) h
  rw [C.g_rGap, C.g_rGap] at this
  linarith

lemma lGap_ne_rGap (k k' : ℤ) : τ.lGap E.S k ≠ τ.rGap E.S E.a k' := by
  intro h
  have h1 := C.g_lGap k
  have h2 := C.f_rGap k'
  rw [h, C.g_rGap] at h1
  rw [← h, C.f_lGap] at h2
  linarith

/-- `Q` 与 `curveCls S` 的行列式是 `n + 1`。 -/
lemma det_Q : det (τ.cls C.Q) (τ.curveCls E.S) = E.n + 1 := by
  have h1 := C.hQh.shift (τ.lGap E.S 0).1 (τ.curveCls E.S)
  have h2 := C.hQL (0 + (E.n + 1))
  rw [lGap_add] at h2
  rw [C.hQL] at h1
  change C.hQ (τ.shiftFace (τ.curveCls E.S) (τ.lGap E.S 0).1) = _ at h2
  rw [h1] at h2
  linarith

lemma q_shift (X : τ.SFace E.S) (t : ℤ) :
    C.hQ (τ.sshift E.S (t • τ.curveCls E.S) X).1 = C.hQ X.1 + t * (E.n + 1) := by
  show C.hQ (τ.shiftFace (t • τ.curveCls E.S) X.1) = _
  rw [C.hQh.shift, ← C.det_Q]
  congr 1
  simp only [det, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

lemma f_shift {X : τ.SFace E.S} (hX : τ.InStrip E.S X) (t : ℤ) :
    τ.fL E.S (τ.sshift E.S (t • τ.curveCls E.S) X) = τ.fL E.S X + t * (E.n + 1) := by
  induction t using Int.induction_on with
  | zero => simp [sshift_zero]
  | succ t ih =>
    rw [add_smul, one_smul, ← sshift_add,
      fL_shift E.hS C.q_lip C.hQL (InStrip.sshift_zsmul E.hS hX t), ih]
    ring
  | pred t ih =>
    have h1 := fL_shift E.hS C.q_lip C.hQL (InStrip.sshift_zsmul E.hS hX (-↑t - 1))
    rw [sshift_add, show (-↑t - 1) • τ.curveCls E.S + τ.curveCls E.S = (-↑t : ℤ) • τ.curveCls E.S by
      rw [sub_smul, one_smul]; abel, ih] at h1
    linarith

lemma g_shift {X : τ.SFace E.S} (hX : τ.InStrip E.S X) (t : ℤ) :
    τ.gR E.S E.a (τ.sshift E.S (t • τ.curveCls E.S) X) = τ.gR E.S E.a X + t * (E.n + 1) := by
  induction t using Int.induction_on with
  | zero => simp [sshift_zero]
  | succ t ih =>
    rw [add_smul, one_smul, ← sshift_add,
      gR_shift E.hS C.hR0 C.φ_lip C.φR E.ha (InStrip.sshift_zsmul E.hS hX t), ih]
    ring
  | pred t ih =>
    have h1 := gR_shift E.hS C.hR0 C.φ_lip C.φR E.ha (InStrip.sshift_zsmul E.hS hX (-↑t - 1))
    rw [sshift_add, show (-↑t - 1) • τ.curveCls E.S + τ.curveCls E.S = (-↑t : ℤ) • τ.curveCls E.S by
      rw [sub_smul, one_smul]; abel, ih] at h1
    linarith

lemma h_shift {X : τ.SFace E.S} (hX : τ.InStrip E.S X) (t : ℤ) :
    τ.hR E.S E.a (τ.sshift E.S (t • τ.curveCls E.S) X) = τ.hR E.S E.a X + t * (E.n + 1) := by
  unfold hR
  rw [C.f_shift hX, C.g_shift hX, min_add_add_right]

/-! ## 投影相同的面、顶点 -/

/-- 条带 0 中两个不在洞里的面，圆柱面相同则相差 `Γ` 的整数倍平移。 -/
lemma sface_eq_shift {X Y : τ.SFace E.S} (hX : τ.InStrip E.S X) (hY : τ.InStrip E.S Y)
    (h : X.2 = Y.2) (hin : X.2 ≠ E.S.hIn) (hout : X.2 ≠ E.S.hOut) :
    ∃ t : ℤ, Y = τ.sshift E.S (t • τ.curveCls E.S) X :=
  inStrip_sface_eq_shift C.hτ C.hZ E.hS E.hA.balanced E.hB.balanced E.det_cls_A_B E.ha hX hY h hin
    hout

/-- 条带 0 中两个顶点投影到圆柱的同一顶点，则相差 `Γ` 的整数倍平移。 -/
lemma vert_shift {u v : D × ℤ × ℤ} (hu : τ.InStripD E.S u) (hv : τ.InStripD E.S v)
    (h : E.S.cut.vert u.1 = E.S.cut.vert v.1) :
    ∃ t : ℤ, SameSV E.S (u.1, u.2 + t • τ.curveCls E.S) v := by
  have hw : SameSV E.S v (u.1, v.2) := sameSV_of_cut_vert rfl h.symm
  have hw' : τ.InStripD E.S (u.1, v.2) := hv.cylReach (cylReach_of_sameSV hw)
  obtain ⟨t, ht⟩ := InStripD.eq_shift C.hτ C.hZ E.hS E.hA.balanced E.hB.balanced E.det_cls_A_B
    E.ha hu hw' rfl
  refine ⟨t, ?_⟩
  have e : (u.1, u.2 + t • τ.curveCls E.S) = (u.1, v.2) := Prod.ext rfl ht.symm
  rw [e]
  exact hw.symm

end ArcCtx

end SixData

end TorusCoords

end GNW.CMap
