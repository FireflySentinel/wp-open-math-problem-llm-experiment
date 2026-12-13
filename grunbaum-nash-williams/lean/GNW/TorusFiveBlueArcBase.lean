module

public import GNW.TorusSixArcHole
public import GNW.TorusCylArcSector

@[expose] public section

/-!
# PROOF.md 4.2 的蓝弧（下降截弧）：公共设定

`BlueCtx τ`：紧围线 `S`（简单，`n + 1 = [cls A, Γ]`，`Γ = curveCls S`）、圈组 `A` 及其规范化面高 `ψ`
（`ψ L[k] = k`，于是 `ψ R_T[k] = k + [cls A, T]`）、横向平移 `T`（`[T, Γ] = 1`，各 `R_T` 间隙在条带 0 中）、
另一个平衡圈组 `B`（`[cls A, cls B] ≠ 0`，只用来说条带 0 中投影相同的面、顶点相差 `Γ` 的整数倍）。

* `ψ_adj`、`ψ_atV`：`ψ` 在条带上 1-Lipschitz，同一条带顶点处的两面 `ψ` 至多差一。
* `ψ_sshift`：按 `t Γ` 平移加 `t (n + 1)`；`ψ_rGap`：`ψ R_T[k] = k + [cls A, T]`。
* `corner`：`S` 的第 `i` 个顶点处 `ψ` 在 `outC` 角比 `inC` 角大一。
* `lGap_of_hOut`、`rGap_of_hIn`：条带 0 中圆柱面是 `hOut`（`hIn`）的面是 `L`（`R_T`）间隙。
* `lcopy_vals`、`rcopy_vals`：`L` 份、`R` 份处，相邻两面（`ψ` 差一）的 `ψ` 就是切口角两侧面的 `ψ`。
* `exists_noncut`：面 `X` 在顶点 `u` 处，且 `u` 处圆柱角面为 `X.2` 的角都不是切口角，则 `X` 是某个非切口角的
  `scf` 与 `ccf`。
* `face_shift`、`vert_shift`：投影相同的面、顶点相差 `Γ` 的整数倍平移。
-/

open Equiv Function

set_option linter.unusedSectionVars false

namespace GNW.CMap.TorusCoords

variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D}

/-- 蓝弧的设定。 -/
structure BlueCtx (τ : M.TorusCoords) where
  hτ : τ.IsGood
  hZ : τ.ZeroClassBd
  n : ℕ
  S : M.VFCurve n
  hS : S.IsSimple
  A : Finset D
  hA : M.IsFamily A
  hSA : ((n + 1 : ℕ) : ℤ) = det (τ.cls A) (τ.curveCls S)
  B : Finset D
  hB : M.Balanced B
  hAB : det (τ.cls A) (τ.cls B) ≠ 0
  T : ℤ × ℤ
  hT : det T (τ.curveCls S) = 1
  hR : ∀ k, τ.InStrip S (τ.rGap S T k)
  ψ : τ.cover.Face → ℤ
  hψ : τ.IsHeight A ψ
  hψL : ∀ k, ψ (τ.lGap S k).1 = k

namespace BlueCtx

variable {τ : M.TorusCoords} (C : BlueCtx τ)

/-! ## `ψ` 的基本性质 -/

lemma ψ_adj {X Y : τ.SFace C.S} (h : (τ.stripGraph C.S).Adj X Y) : |C.ψ X.1 - C.ψ Y.1| ≤ 1 :=
  C.hψ.sLip C.hA X Y h

/-- 同一条带顶点处两面的 `ψ` 至多差一。 -/
lemma ψ_atV {X Y : τ.SFace C.S} {u : D × ℤ × ℤ} (hX : τ.AtV C.S X u) (hY : τ.AtV C.S Y u) :
    |C.ψ X.1 - C.ψ Y.1| ≤ 1 := by
  by_cases h : X = Y
  · rw [h, sub_self, abs_zero]; exact zero_le_one
  · exact C.ψ_adj (hX.adj hY h)

lemma ψ_rGap (k : ℤ) : C.ψ (τ.rGap C.S C.T k).1 = k + det (τ.cls C.A) C.T := by
  rw [C.hψ.rGap (S := C.S) C.T k, C.hψL]

lemma ψ_sshift (X : τ.SFace C.S) (t : ℤ) :
    C.ψ (τ.sshift C.S (t • τ.curveCls C.S) X).1 = C.ψ X.1 + t * (C.n + 1) := by
  show C.ψ (τ.shiftFace (t • τ.curveCls C.S) X.1) = _
  rw [C.hψ.shift]
  have h := C.hSA
  push_cast at h
  rw [h]
  simp only [det, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

lemma lGap_inj {k k' : ℤ} (h : τ.lGap C.S k = τ.lGap C.S k') : k = k' := by
  have := congrArg (fun X : τ.SFace C.S => C.ψ X.1) h
  simpa only [C.hψL] using this

lemma rGap_inj {k k' : ℤ} (h : τ.rGap C.S C.T k = τ.rGap C.S C.T k') : k = k' := by
  have := congrArg (fun X : τ.SFace C.S => C.ψ X.1) h
  simp only [C.ψ_rGap] at this
  linarith

/-- `S` 的第 `i` 个顶点处 `ψ` 在 `outC` 角比 `inC` 角大一。 -/
lemma corner (i : Fin (C.n + 1)) (z : ℤ × ℤ) :
    C.ψ (τ.cover.cornerFace (C.S.outC i, z)) = C.ψ (τ.cover.cornerFace (C.S.inC i, z)) + 1 := by
  have h : C.ψ (τ.cover.cornerFace (C.S.outC i, z)) - C.ψ (τ.cover.cornerFace (C.S.inC i, z)) = 1 :=
    potential_tight C.hτ C.hA (Q := fun c => C.ψ (τ.cover.cornerFace (c, z)))
      (fun c => C.hψ.rot (c, z)) C.S C.hSA i
  linarith

/-! ## 切口角 -/

lemma sameSV_outC {u : D × ℤ × ℤ} {i : Fin (C.n + 1)} (hu : u.1 ∈ C.S.sector i) :
    SameSV C.S u (C.S.outC i, u.2) :=
  sameSV_of_cut_vert rfl ((VFCurve.cut_vert_eq_outC_iff C.hS i u.1).2 hu)

lemma sameSV_inC {u : D × ℤ × ℤ} {i : Fin (C.n + 1)} (hv : M.vert u.1 = C.S.vertex i)
    (hu : u.1 ∉ C.S.sector i) : SameSV C.S u (C.S.inC i, u.2) :=
  sameSV_of_cut_vert rfl ((VFCurve.cut_vert_eq_inC_iff C.hS i u.1).2 ⟨hv, hu⟩)

/-- 与切口角 `inC j` 同一条带顶点的是 `R` 份。 -/
lemma inC_corner {u q : D × ℤ × ℤ} (hq : SameSV C.S u q) {j : Fin (C.n + 1)}
    (h : q.1 = C.S.inC j) : M.vert u.1 = C.S.vertex j ∧ u.1 ∉ C.S.sector j :=
  (VFCurve.cut_vert_eq_inC_iff C.hS j u.1).1 (by rw [← h]; exact hq.cut_vert)

/-- 与切口角 `outC j` 同一条带顶点的是 `L` 份。 -/
lemma outC_corner {u q : D × ℤ × ℤ} (hq : SameSV C.S u q) {j : Fin (C.n + 1)}
    (h : q.1 = C.S.outC j) : u.1 ∈ C.S.sector j :=
  (VFCurve.cut_vert_eq_outC_iff C.hS j u.1).1 (by rw [← h]; exact hq.cut_vert)

lemma scf_outC_fst (z : ℤ × ℤ) (i : Fin (C.n + 1)) :
    (τ.scf C.S (C.S.outC i, z)).1 = τ.cover.cornerFace (C.S.inC i, z) := by
  rw [scf_fst]
  show τ.cover.face (C.S.cut.σ (C.S.outC i), z) = τ.cover.face (M.σ (C.S.inC i), z)
  rw [VFCurve.cut_σ_outC C.hS]

lemma scf_inC_fst (z : ℤ × ℤ) (i : Fin (C.n + 1)) :
    (τ.scf C.S (C.S.inC i, z)).1 = τ.cover.cornerFace (C.S.outC i, z) := by
  rw [scf_fst]
  show τ.cover.face (C.S.cut.σ (C.S.inC i), z) = τ.cover.face (M.σ (C.S.outC i), z)
  rw [VFCurve.cut_σ_inC C.hS]

lemma ccf_outC_snd (z : ℤ × ℤ) (i : Fin (C.n + 1)) :
    (τ.ccf C.S (C.S.outC i, z)).2 = C.S.hOut :=
  (ccf_snd _).trans (VFCurve.cut_cornerFace_outC C.hS i 0)

lemma ccf_inC_snd (z : ℤ × ℤ) (i : Fin (C.n + 1)) :
    (τ.ccf C.S (C.S.inC i, z)).2 = C.S.hIn :=
  (ccf_snd _).trans (VFCurve.cut_cornerFace_inC C.hS i 0)

/-- `L` 份处：相邻两面 `X`、`Y`（`ψ Y = ψ X + 1`）的 `ψ` 就是切口角 `outC i` 两侧面的 `ψ`。 -/
lemma lcopy_vals {u : D × ℤ × ℤ} {i : Fin (C.n + 1)} (hu : u.1 ∈ C.S.sector i)
    {X Y : τ.SFace C.S} (hX : τ.AtV C.S X u) (hY : τ.AtV C.S Y u) (hXY : C.ψ Y.1 = C.ψ X.1 + 1) :
    C.ψ (τ.scf C.S (C.S.outC i, u.2)).1 = C.ψ X.1 ∧
      C.ψ (τ.ccf C.S (C.S.outC i, u.2)).1 = C.ψ Y.1 := by
  have hsv := C.sameSV_outC hu
  have hA : τ.AtV C.S (τ.scf C.S (C.S.outC i, u.2)) u := (atV_scf _).congr hsv.symm
  have hB : τ.AtV C.S (τ.ccf C.S (C.S.outC i, u.2)) u := (atV_ccf _).congr hsv.symm
  have hc := C.corner i u.2
  rw [← C.scf_outC_fst, ← ccf_fst (τ := τ) (S := C.S)] at hc
  have h1 := C.ψ_atV hA hX
  have h2 := C.ψ_atV hA hY
  have h3 := C.ψ_atV hB hX
  have h4 := C.ψ_atV hB hY
  rw [abs_le] at h1 h2 h3 h4
  constructor <;> omega

/-- `R` 份处：相邻两面 `X`、`Y`（`ψ Y = ψ X + 1`）的 `ψ` 就是切口角 `inC i` 两侧面的 `ψ`。 -/
lemma rcopy_vals {u : D × ℤ × ℤ} {i : Fin (C.n + 1)} (hv : M.vert u.1 = C.S.vertex i)
    (hu : u.1 ∉ C.S.sector i) {X Y : τ.SFace C.S} (hX : τ.AtV C.S X u) (hY : τ.AtV C.S Y u)
    (hXY : C.ψ Y.1 = C.ψ X.1 + 1) :
    C.ψ (τ.scf C.S (C.S.inC i, u.2)).1 = C.ψ Y.1 ∧
      C.ψ (τ.ccf C.S (C.S.inC i, u.2)).1 = C.ψ X.1 := by
  have hsv := C.sameSV_inC hv hu
  have hA : τ.AtV C.S (τ.scf C.S (C.S.inC i, u.2)) u := (atV_scf _).congr hsv.symm
  have hB : τ.AtV C.S (τ.ccf C.S (C.S.inC i, u.2)) u := (atV_ccf _).congr hsv.symm
  have hc := C.corner i u.2
  rw [← C.scf_inC_fst, ← ccf_fst (τ := τ) (S := C.S)] at hc
  have h1 := C.ψ_atV hA hX
  have h2 := C.ψ_atV hA hY
  have h3 := C.ψ_atV hB hX
  have h4 := C.ψ_atV hB hY
  rw [abs_le] at h1 h2 h3 h4
  constructor <;> omega

/-- 面 `X` 在顶点 `u` 处，且 `u` 处圆柱角面为 `X.2` 的角都不是切口角，则 `X` 是某个非切口角的 `scf` 与 `ccf`。 -/
lemma exists_noncut {X : τ.SFace C.S} {u : D × ℤ × ℤ} (hX : τ.AtV C.S X u)
    (hnc : ∀ q : D × ℤ × ℤ, SameSV C.S u q → C.S.cut.cornerFace q.1 = X.2 →
      ∀ j, q.1 ≠ C.S.inC j ∧ q.1 ≠ C.S.outC j) :
    ∃ q, SameSV C.S u q ∧ (∀ j, q.1 ≠ C.S.inC j ∧ q.1 ≠ C.S.outC j) ∧
      τ.scf C.S q = X ∧ τ.ccf C.S q = X := by
  obtain ⟨q, hq, hXq⟩ := hX.cases
  have hc : C.S.cut.cornerFace q.1 = X.2 := by
    rcases hXq with h | h
    · rw [h]; exact (scf_snd q).symm
    · rw [h]; exact (ccf_snd q).symm
  have hn := hnc q hq hc
  have he : τ.scf C.S q = τ.ccf C.S q := scf_eq_ccf hn
  rcases hXq with h | h
  · exact ⟨q, hq, hn, h.symm, he.symm.trans h.symm⟩
  · exact ⟨q, hq, hn, he.trans h.symm, h.symm⟩

/-! ## 洞里的面 -/

/-- 条带 0 中第一分量相同的两个半边，条带面相差 `Γ` 的整数倍平移。 -/
lemma sah_shift {p q : D × ℤ × ℤ} (hp : τ.InStripD C.S p) (hq : τ.InStripD C.S q)
    (h : p.1 = q.1) :
    ∃ t : ℤ, τ.sface C.S q = τ.sshift C.S (t • τ.curveCls C.S) (τ.sface C.S p) := by
  obtain ⟨t, ht⟩ := InStripD.eq_shift C.hτ C.hZ C.hS C.hA.balanced C.hB C.hAB C.hT hp hq h
  refine ⟨t, ?_⟩
  have e : q = shift (t • τ.curveCls C.S) p := Prod.ext h.symm ht
  rw [e]
  rfl

/-- 条带 0 中圆柱面是洞 `hOut` 的面都是 `L` 间隙。 -/
theorem lGap_of_hOut {X : τ.SFace C.S} (hX : τ.InStrip C.S X) (h : X.2 = C.S.hOut) :
    ∃ k, X = τ.lGap C.S k := by
  obtain ⟨p, hp, rfl⟩ := (inStrip_iff C.hS X).1 hX
  have hc : C.S.cut.face p.1 = C.S.cut.cornerFace (C.S.outC 0) := h
  obtain ⟨i, hi⟩ : ∃ i, M.face p.1 = C.S.face i := by
    by_contra hno
    push_neg at hno
    exact (VFCurve.cut_face_ne_new_of_not_mem hno).2 hc
  obtain ⟨p', hp', hp'1, hp'f⟩ := SixData.sah_anchor C.hS hp (Or.inl ⟨rfl, rfl⟩) hi
    ((VFCurve.cut_face_eq_outC_iff C.hS hi).1 hc)
  have hsf : τ.sface C.S p' = τ.sface C.S p := by
    refine Prod.ext hp'f ?_
    show C.S.cut.face p'.1 = C.S.cut.face p.1
    rw [hc, hp'1, ← VFCurve.cut_cornerFace_outC C.hS i 0, C.S.cut.cornerFace_eq]
    rfl
  have hq : τ.InStripD C.S
      (τ.cover.α (C.S.outC (sIdx C.n ((i : ℕ) : ℤ)), τ.sPos C.S ((i : ℕ) : ℤ))) :=
    sr_cylReach_lgap C.hS (τ.sPos_succ C.S) _
  rw [sIdx_fin] at hq
  obtain ⟨t, ht⟩ := C.sah_shift hq hp' hp'1.symm
  refine ⟨((i : ℕ) : ℤ) + t * (C.n + 1), ?_⟩
  rw [lGap_add_zsmul, ← hsf, ht]
  unfold lGap
  rw [sIdx_fin]

/-- 条带 0 中圆柱面是洞 `hIn` 的面都是 `R_T` 间隙。 -/
theorem rGap_of_hIn {X : τ.SFace C.S} (hX : τ.InStrip C.S X) (h : X.2 = C.S.hIn) :
    ∃ k, X = τ.rGap C.S C.T k := by
  obtain ⟨p, hp, rfl⟩ := (inStrip_iff C.hS X).1 hX
  have hc : C.S.cut.face p.1 = C.S.cut.cornerFace (C.S.inC 0) := h
  obtain ⟨i, hi⟩ : ∃ i, M.face p.1 = C.S.face i := by
    by_contra hno
    push_neg at hno
    exact (VFCurve.cut_face_ne_new_of_not_mem hno).1 hc
  obtain ⟨p', hp', hp'1, hp'f⟩ := SixData.sah_anchor C.hS hp (Or.inr ⟨rfl, rfl⟩) hi
    ((VFCurve.cut_face_eq_inC_iff C.hS hi).1 hc)
  have hcx : C.S.cut.face (M.α (C.S.inC (i + 1))) = C.S.cut.cornerFace (C.S.inC 0) := by
    rw [← VFCurve.cut_cornerFace_inC C.hS (i + 1) 0, C.S.cut.cornerFace_eq]
    rfl
  have hsf : τ.sface C.S p' = τ.sface C.S p := by
    refine Prod.ext hp'f ?_
    show C.S.cut.face p'.1 = C.S.cut.face p.1
    rw [hc, hp'1, hcx]
  -- `R_T[i]` 的半边
  have hqR : τ.sface C.S (M.σ (C.S.outC i), τ.sPos C.S ((i : ℕ) : ℤ) + C.T) =
      τ.rGap C.S C.T ((i : ℕ) : ℤ) := by
    unfold rGap
    rw [sIdx_fin]
  have hq : τ.InStripD C.S (M.σ (C.S.outC i), τ.sPos C.S ((i : ℕ) : ℤ) + C.T) := by
    obtain ⟨r, hr, hr'⟩ := (inStrip_iff C.hS _).1 (C.hR ((i : ℕ) : ℤ))
    rw [← hqR] at hr'
    exact hr.cylReach (sr_cylReach_of_sface_eq C.hS hr')
  have hqi : M.face (M.σ (C.S.outC i)) = C.S.face i := rfl
  have hqc : C.S.cut.face (M.σ (C.S.outC i)) = C.S.cut.cornerFace (C.S.inC 0) := by
    rw [← VFCurve.cut_cornerFace_inC_eq_face C.hS i, VFCurve.cut_cornerFace_inC C.hS i 0]
  obtain ⟨q', hq', hq'1, hq'f⟩ := SixData.sah_anchor C.hS hq (Or.inr ⟨rfl, rfl⟩) hqi
    ((VFCurve.cut_face_eq_inC_iff C.hS hqi).1 hqc)
  have hqsf : τ.sface C.S q' =
      τ.sface C.S (M.σ (C.S.outC i), τ.sPos C.S ((i : ℕ) : ℤ) + C.T) := by
    refine Prod.ext hq'f ?_
    show C.S.cut.face q'.1 = C.S.cut.face (M.σ (C.S.outC i))
    rw [hqc, hq'1, hcx]
  obtain ⟨t, ht⟩ := C.sah_shift hq' hp' (hq'1.trans hp'1.symm)
  refine ⟨((i : ℕ) : ℤ) + t * (C.n + 1), ?_⟩
  rw [rGap_add_zsmul, ← hsf, ht, hqsf, hqR]

/-! ## 投影相同的面、顶点 -/

/-- 条带 0 中两个不在洞里的面，圆柱面相同则相差 `Γ` 的整数倍平移。 -/
lemma face_shift {X Y : τ.SFace C.S} (hX : τ.InStrip C.S X) (hY : τ.InStrip C.S Y)
    (h : X.2 = Y.2) (hin : X.2 ≠ C.S.hIn) (hout : X.2 ≠ C.S.hOut) :
    ∃ t : ℤ, Y = τ.sshift C.S (t • τ.curveCls C.S) X :=
  inStrip_sface_eq_shift C.hτ C.hZ C.hS C.hA.balanced C.hB C.hAB C.hT hX hY h hin hout

/-- 条带 0 中两个顶点投影到圆柱的同一顶点，则相差 `Γ` 的整数倍平移。 -/
lemma vert_shift {u v : D × ℤ × ℤ} (hu : τ.InStripD C.S u) (hv : τ.InStripD C.S v)
    (h : C.S.cut.vert u.1 = C.S.cut.vert v.1) :
    ∃ t : ℤ, SameSV C.S (u.1, u.2 + t • τ.curveCls C.S) v := by
  have hw : SameSV C.S v (u.1, v.2) := sameSV_of_cut_vert rfl h.symm
  have hw' : τ.InStripD C.S (u.1, v.2) := hv.cylReach (cylReach_of_sameSV hw)
  obtain ⟨t, ht⟩ := InStripD.eq_shift C.hτ C.hZ C.hS C.hA.balanced C.hB C.hAB C.hT hu hw' rfl
  refine ⟨t, ?_⟩
  have e : (u.1, u.2 + t • τ.curveCls C.S) = (u.1, v.2) := Prod.ext rfl ht.symm
  rw [e]
  exact hw.symm

end BlueCtx

end GNW.CMap.TorusCoords
