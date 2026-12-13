module

public import GNW.TorusHomologyBasic
public import GNW.TorusHomologyRadial
public import GNW.TorusHomologyWalk
public import GNW.TorusHomologyTreeBFS
public import GNW.TorusHomologyTree

@[expose] public section

/-!
# 环面地图的 `ℤ²` 坐标、同调类、交数与面高（PROOF.md 3.1、3.2 用到的部分）

接口（定义在 `GNW/TorusHomologyBasic.lean`）：

* `GNW.det x y = x.1 * y.2 - x.2 * y.1`。
* `CMap.TorusCoords`（`ω`，`ω_α`，`ω_face`），`CMap.flow`，`CMap.Balanced`，`TorusCoords.cls`。
* `VFCurve.sector`，`VFCurve.crossing`，`TorusCoords.curveCls`。
* `TorusCoords.cover`，`TorusCoords.shift`，`TorusCoords.shiftFace`。

本文件的主要定理：

* `CMap.exists_torusCoords`：环面地图有坐标 `τ`，使每条只在顶点处碰图的闭曲线 `S` 与每个平衡的
  有向圈组 `C` 的交数为 `det (τ.cls C) (τ.curveCls S)`，并且每个非零整向量都是某条这种曲线的类。
* `CMap.exists_torusCoords_height`：同时还有普覆上的整数面高。
* `CMap.exists_torusCoords_full`：同时还有“类为零的闭链是面边界的整数组合”。
* `TorusCoords.exists_good`：有满足 `τ.IsGood`（三条性质合在一起）的 `τ`；
  `TorusCoords.exists_good_zero`：同一个 `τ` 还满足 `τ.ZeroClassBd`。
* `TorusCoords.exists_height`：对满足 `τ.IsGood` 的 `τ` 给出面高。
* `TorusCoords.flow_eq_faceBd`、`TorusCoords.flowN_eq_faceBd`：对满足 `τ.ZeroClassBd` 的 `τ`，
  类为零的闭链是面边界的整数组合。

以上存在定理都要求半边集合非空（`[Nonempty D]`）：空地图满足 `IsTorus` 但没有任何曲线。
-/

open Equiv Function

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace GNW

namespace TorusHomologyAux

/-- 置换下不变的函数在同一轨道上取值相同。 -/
lemma sameCycle_const_of_invariant {X : Type*} {π : Perm X} {v : X → ℤ} (hv : ∀ x, v (π x) = v x)
    {x y : X} (h : π.SameCycle x y) : v x = v y := by
  obtain ⟨i, rfl⟩ := h
  induction i using Int.induction_on with
  | zero => simp
  | succ i ih =>
    rw [add_comm, zpow_add, zpow_one, Perm.mul_apply, hv]
    exact ih
  | pred i ih =>
    have hinv : ∀ y, v (π⁻¹ y) = v y := fun y => by
      rw [← hv (π⁻¹ y)]; simp
    rw [show -(i : ℤ) - 1 = -1 + -(i : ℤ) by ring, zpow_add, zpow_neg_one, Perm.mul_apply, hinv]
    exact ih

/-- 第二个坐标取反。 -/
def flipV (u : ℤ × ℤ) : ℤ × ℤ := (u.1, -u.2)

/-- `flipV` 作为加法同态。 -/
def flipHom : ℤ × ℤ →+ ℤ × ℤ where
  toFun := flipV
  map_zero' := by simp [flipV]
  map_add' x y := by
    simp only [flipV, Prod.fst_add, Prod.snd_add]
    ext <;> simp; ring

@[simp] lemma flipHom_apply (u : ℤ × ℤ) : flipHom u = flipV u := rfl

@[simp] lemma flipV_flipV (u : ℤ × ℤ) : flipV (flipV u) = u := by simp [flipV]

lemma det_flipV (x y : ℤ × ℤ) : det (flipV x) (flipV y) = - det x y := by
  simp only [det, flipV]; ring

lemma flipV_ne_zero {u : ℤ × ℤ} (hu : u ≠ 0) : flipV u ≠ 0 := by
  intro h; apply hu
  rw [← flipV_flipV u, h]
  ext <;> simp [flipV]

end TorusHomologyAux

open TorusHomologyAux

namespace CMap

variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D}

/-! ## 角函数沿曲线之和 -/

namespace VFCurve

variable {n : ℕ} (S : M.VFCurve n)

/-- 角函数 `g` 沿曲线之和 `∑_i (g (outC i) - g (inC i))`。 -/
def radSum {A : Type*} [AddCommGroup A] (g : D → A) : A := ∑ i, (g (S.outC i) - g (S.inC i))

/-- 交数用 `σ` 势写出：若 `Q (σ c) = Q c + f (σ c)`，则 `S.crossingN f = S.radSum Q`。 -/
lemma crossingN_eq_radSum {f Q : D → ℤ} (hQ : ∀ c, Q (M.σ c) = Q c + f (M.σ c)) :
    S.crossingN f = S.radSum Q := by
  unfold crossingN radSum
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [S.sum_sector, ← S.pow_sectorLen i, potential_pow' hQ]
  ring

lemma sum_inC_succ {A : Type*} [AddCommMonoid A] (g : D → A) :
    ∑ i, g (S.inC (i + 1)) = ∑ i, g (S.inC i) :=
  Equiv.sum_comp (Equiv.addRight (1 : Fin (n + 1))) (fun i => g (S.inC i))

/-- 顶点函数加面函数沿曲线之和为零。 -/
lemma radSum_vert_face (a : M.Vertex → ℤ) (b : M.Face → ℤ) :
    S.radSum (fun d => a (M.vert d) + b (M.cornerFace d)) = 0 := by
  unfold radSum
  have hv : ∀ i, M.vert (S.outC i) = M.vert (S.inC i) := fun i =>
    ((M.vert_eq_iff _ _).2 (S.same_vertex i)).symm
  calc ∑ i, ((a (M.vert (S.outC i)) + b (M.cornerFace (S.outC i))) -
          (a (M.vert (S.inC i)) + b (M.cornerFace (S.inC i))))
      = ∑ i, (b (M.cornerFace (S.inC (i + 1))) - b (M.cornerFace (S.inC i))) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hv i, S.same_face i]; ring
    _ = 0 := by
        rw [Finset.sum_sub_distrib, S.sum_inC_succ (fun d => b (M.cornerFace d)), sub_self]

end VFCurve

namespace TorusCoords

variable (τ : M.TorusCoords) {n : ℕ}

/-- 曲线的类用面势写出：若 `G (φ d) = G d + ω d`，则 `curveCls S = radSum (- G ∘ σ)`。 -/
lemma curveCls_eq_radSum (S : M.VFCurve n) {G : D → ℤ × ℤ}
    (hG : ∀ d, G (M.φ d) = G d + τ.ω d) :
    τ.curveCls S = S.radSum (fun d => -G (M.σ d)) := by
  unfold curveCls segDisp VFCurve.radSum
  have h1 : ∀ i, ∑ j ∈ Finset.range (S.segLen i), τ.ω ((M.φ ^ j) (M.σ (S.outC i))) =
      G (M.σ (S.inC (i + 1))) - G (M.σ (S.outC i)) := by
    intro i
    rw [← S.pow_segLen i, potential_pow hG]
    abel
  simp only [h1]
  rw [Finset.sum_sub_distrib, S.sum_inC_succ (fun d => G (M.σ d)), ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  abel

/-! ## 角上势的分解 `RD s` 与交数公式 -/

/-- 分解性质：任何闭链的 `σ` 势 `Q` 都等于面函数减顶点函数减 `s • [pairN m, G ∘ σ]`。 -/
def RD (s : ℤ) : Prop :=
  ∀ G : D → ℤ × ℤ, (∀ d, G (M.φ d) = G d + τ.ω d) → ∀ m : D → ℤ, M.BalancedN m → ∀ Q : D → ℤ,
    (∀ c, Q (M.σ c) = Q c + M.flowN m (M.σ c)) →
    ∃ (a : M.Vertex → ℤ) (b : M.Face → ℤ), ∀ d,
      Q d + s * det (τ.pairN m) (G (M.σ d)) + a (M.vert d) = b (M.cornerFace d)

variable {τ}

/-- 由分解得交数公式：`crossingN (flowN m) = s * [pairN m, curveCls S]`。 -/
lemma RD.crossingN {s : ℤ} (hRD : τ.RD s) {m : D → ℤ} (hm : M.BalancedN m)
    (S : M.VFCurve n) :
    S.crossingN (M.flowN m) = s * det (τ.pairN m) (τ.curveCls S) := by
  obtain ⟨Q, hQ⟩ := M.exists_sigmaPotential hm
  obtain ⟨G, hG⟩ := τ.exists_facePotential
  obtain ⟨a, b, hab⟩ := hRD G hG m hm Q hQ
  rw [S.crossingN_eq_radSum hQ, τ.curveCls_eq_radSum S hG]
  set p := τ.pairN m
  have hQ' : ∀ d, Q d = (-a (M.vert d) + b (M.cornerFace d)) - s * det p (G (M.σ d)) := by
    intro d; have := hab d; linarith
  have h0 : ∑ i, ((-a (M.vert (S.outC i)) + b (M.cornerFace (S.outC i))) -
      (-a (M.vert (S.inC i)) + b (M.cornerFace (S.inC i)))) = 0 :=
    S.radSum_vert_face (fun v => -a v) b
  unfold VFCurve.radSum
  simp only [hQ']
  rw [det_sum_right, Finset.mul_sum]
  have e : ∀ i, ((-a (M.vert (S.outC i)) + b (M.cornerFace (S.outC i))) -
        s * det p (G (M.σ (S.outC i)))) -
      ((-a (M.vert (S.inC i)) + b (M.cornerFace (S.inC i))) - s * det p (G (M.σ (S.inC i)))) =
      ((-a (M.vert (S.outC i)) + b (M.cornerFace (S.outC i))) -
        (-a (M.vert (S.inC i)) + b (M.cornerFace (S.inC i)))) +
      s * det p (-G (M.σ (S.outC i)) - -G (M.σ (S.inC i))) := by
    intro i
    rw [det_sub_right, det_neg_right, det_neg_right]
    ring
  rw [Finset.sum_congr rfl (fun i _ => e i), Finset.sum_add_distrib, h0, zero_add]

/-! ## 翻转第二个坐标 -/

variable (τ)

/-- 把 `ω` 的第二个坐标取反得到的坐标。 -/
def flip : M.TorusCoords where
  ω d := flipV (τ.ω d)
  ω_α d := by
    rw [τ.ω_α]; simp [flipV]
  ω_face F := by
    show ∑ d ∈ _, flipHom (τ.ω d) = 0
    rw [← map_sum, τ.ω_face, map_zero]

@[simp] lemma flip_ω (d : D) : τ.flip.ω d = flipV (τ.ω d) := rfl

lemma flip_pairN (m : D → ℤ) : τ.flip.pairN m = flipV (τ.pairN m) := by
  unfold pairN
  simp only [flip_ω]
  rw [← flipHom_apply, map_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [map_zsmul, flipHom_apply]

lemma flip_cls (C : Finset D) : τ.flip.cls C = flipV (τ.cls C) := by
  rw [cls_eq_pairN, cls_eq_pairN, flip_pairN]

lemma flip_curveCls (S : M.VFCurve n) : τ.flip.curveCls S = flipV (τ.curveCls S) := by
  unfold curveCls segDisp
  simp only [flip_ω]
  rw [← flipHom_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_sum]
  rfl

variable {τ}

lemma RD.flip {s : ℤ} (hRD : τ.RD s) : τ.flip.RD (-s) := by
  intro G' hG' m hm Q hQ
  have hG : ∀ d, flipV (G' (M.φ d)) = flipV (G' d) + τ.ω d := by
    intro d
    rw [hG', ← flipHom_apply, map_add, flipHom_apply, flipHom_apply, flip_ω, flipV_flipV]
  obtain ⟨a, b, hab⟩ := hRD (fun d => flipV (G' d)) hG m hm Q hQ
  refine ⟨a, b, fun d => ?_⟩
  rw [← hab d, τ.flip_pairN]
  have : det (τ.pairN m) (flipV (G' (M.σ d))) = - det (flipV (τ.pairN m)) (G' (M.σ d)) := by
    rw [← det_flipV, flipV_flipV]
  simp only [this]
  ring

/-! ## 三条性质 -/

variable (τ)

/-- 交数公式。 -/
def CrossingFormula : Prop :=
  ∀ n (S : M.VFCurve n) (C : Finset D), M.Balanced C → S.crossing C = det (τ.cls C) (τ.curveCls S)

/-- 每个非零整向量都是某条曲线的类。 -/
def CurveSurj : Prop :=
  ∀ Y : ℤ × ℤ, Y ≠ 0 → ∃ n, ∃ S : M.VFCurve n, τ.curveCls S = Y

/-- 普覆上的整数面高：绕顶点转过半边 `σ d` 时面高增加 `flow C (σ d)`，按 `w` 平移时面高增加
`[cls C, w]`。 -/
def HasHeights : Prop :=
  ∀ C : Finset D, M.Balanced C → ∃ h : τ.cover.Face → ℤ,
    (∀ p : D × ℤ × ℤ, h (τ.cover.cornerFace (M.σ p.1, p.2)) =
      h (τ.cover.cornerFace p) + M.flow C (M.σ p.1)) ∧
    ∀ (F : τ.cover.Face) (w : ℤ × ℤ), h (τ.shiftFace w F) = h F + det (τ.cls C) w

/-- 三条性质合在一起：交数公式、曲线的类取遍非零向量、面高。 -/
def IsGood : Prop := τ.CrossingFormula ∧ τ.CurveSurj ∧ τ.HasHeights

variable {τ}

lemma RD.crossingFormula (hRD : τ.RD 1) : τ.CrossingFormula := by
  intro n S C hC
  rw [S.crossing_eq_crossingN, M.flow_eq_flowN,
    hRD.crossingN ((M.balanced_iff_balancedN C).1 hC) S, cls_eq_pairN, one_mul]

lemma RD.hasHeights (hRD : τ.RD 1) : τ.HasHeights := by
  intro C hC
  have hm : M.BalancedN (ind C) := (M.balanced_iff_balancedN C).1 hC
  obtain ⟨Q, hQ⟩ := M.exists_sigmaPotential hm
  obtain ⟨G, hG⟩ := τ.exists_facePotential
  obtain ⟨a, b, hab⟩ := hRD G hG (ind C) hm Q hQ
  set p := τ.pairN (ind C) with hp
  let v : D × ℤ × ℤ → ℤ := fun q => b (M.face q.1) + det p (q.2 - G q.1)
  have hv : ∀ q, v (τ.cover.φ q) = v q := by
    rintro ⟨e, z⟩
    simp only [v, cover_φ_apply, M.face_φ, hG]
    congr 2
    abel
  let h : τ.cover.Face → ℤ := Quotient.lift v (fun q q' hqq => sameCycle_const_of_invariant hv hqq)
  refine ⟨h, ?_, ?_⟩
  · rintro ⟨d, z⟩
    show v (τ.cover.σ (M.σ d, z)) = v (τ.cover.σ (d, z)) + M.flow C (M.σ d)
    simp only [v, cover_σ_apply]
    have e1 := hab d
    have e2 := hab (M.σ d)
    rw [M.vert_σ] at e2
    have e3 := hQ d
    unfold cornerFace at e1 e2
    rw [det_sub_right, det_sub_right, M.flow_eq_flowN]
    linarith
  · intro F w
    induction F using Quotient.inductionOn with
    | h q =>
      rcases q with ⟨e, z⟩
      show v (shift w (e, z)) = v (e, z) + det (τ.cls C) w
      rw [τ.cls_eq_pairN, ← hp]
      simp only [v, shift_apply]
      rw [show z + w - G e = (z - G e) + w by abel, det_add_right]
      ring

/-- 有对偶基、曲线能实现每个非零交数对、且分解系数非零时，曲线的类取遍所有非零整向量。 -/
lemma curveSurj_of_basis (B : τ.Basis) (hW : τ.WalkSurj) {s : ℤ} (hs0 : s ≠ 0)
    (hRD : τ.RD s) : τ.CurveSurj := by
  intro Y hY
  have ht : ((s * Y.2, -(s * Y.1)) : ℤ × ℤ) ≠ 0 := by
    intro h
    apply hY
    have h1 : s * Y.2 = 0 := congrArg Prod.fst h
    have h2 : -(s * Y.1) = 0 := congrArg Prod.snd h
    have a1 : Y.2 = 0 := (mul_eq_zero.1 h1).resolve_left hs0
    have a2 : Y.1 = 0 := (mul_eq_zero.1 (neg_eq_zero.1 h2)).resolve_left hs0
    exact Prod.ext a2 a1
  obtain ⟨n, S, hS⟩ := hW _ ht
  refine ⟨n, S, ?_⟩
  have hx := hS B.nx
  have hy := hS B.ny
  rw [hRD.crossingN B.nx_bal S, B.pair_x] at hx
  rw [hRD.crossingN B.ny_bal S, B.pair_y] at hy
  simp only [det] at hx hy
  have a1 : (τ.curveCls S).2 = Y.2 := by
    apply mul_left_cancel₀ hs0
    linear_combination hx
  have a2 : (τ.curveCls S).1 = Y.1 := by
    apply mul_left_cancel₀ hs0
    linear_combination -hy
  exact Prod.ext a2 a1

lemma flip_curveSurj (h : τ.CurveSurj) : τ.flip.CurveSurj := by
  intro Y hY
  obtain ⟨n, S, hS⟩ := h (flipV Y) (flipV_ne_zero hY)
  exact ⟨n, S, by rw [flip_curveCls, hS, flipV_flipV]⟩

lemma flip_zeroClassBd (h : τ.ZeroClassBd) : τ.flip.ZeroClassBd := by
  intro n hn h0
  apply h n hn
  rw [flip_pairN] at h0
  rw [← flipV_flipV (τ.pairN n), h0]
  ext <;> simp [flipV]

/-- 带三条性质、并且类为零的闭链是面边界的坐标存在（半边非空）。 -/
theorem exists_good_zero (h : M.IsTorus) [Nonempty D] :
    ∃ τ : M.TorusCoords, τ.IsGood ∧ τ.ZeroClassBd := by
  obtain ⟨τ, ⟨B⟩, hW, hZ⟩ := M.exists_torusCoords_basis h
  obtain ⟨s, hs⟩ := B.exists_radial
  have hRD : τ.RD s := hs
  obtain ⟨n, S, hS⟩ := hW (1, 0) (by simp)
  have hcf := hRD.crossingN B.nx_bal S
  rw [hS B.nx, B.pair_x] at hcf
  simp only [det] at hcf
  have hs1 : s * (τ.curveCls S).2 = 1 := by linear_combination -hcf
  have hs1' : s = 1 ∨ s = -1 := Int.eq_one_or_neg_one_of_mul_eq_one hs1
  have hs0 : s ≠ 0 := by rcases hs1' with rfl | rfl <;> norm_num
  have hsurj := curveSurj_of_basis B hW hs0 hRD
  rcases hs1' with rfl | rfl
  · exact ⟨τ, ⟨hRD.crossingFormula, hsurj, hRD.hasHeights⟩, hZ⟩
  · have hRD' : τ.flip.RD 1 := by simpa using hRD.flip
    exact ⟨τ.flip, ⟨hRD'.crossingFormula, flip_curveSurj hsurj, hRD'.hasHeights⟩,
      flip_zeroClassBd hZ⟩

/-- 带三条性质的坐标存在（半边非空）。 -/
theorem exists_good (h : M.IsTorus) [Nonempty D] : ∃ τ : M.TorusCoords, τ.IsGood := by
  obtain ⟨τ, hτ, -⟩ := exists_good_zero h
  exact ⟨τ, hτ⟩

/-- 对满足 `IsGood` 的坐标，每个平衡的有向圈组在普覆上有整数面高。 -/
theorem exists_height (hτ : τ.IsGood) (C : Finset D) (hC : M.Balanced C) :
    ∃ h : τ.cover.Face → ℤ,
      (∀ p : D × ℤ × ℤ, h (τ.cover.cornerFace (M.σ p.1, p.2)) =
        h (τ.cover.cornerFace p) + M.flow C (M.σ p.1)) ∧
      ∀ (F : τ.cover.Face) (w : ℤ × ℤ), h (τ.shiftFace w F) = h F + det (τ.cls C) w :=
  hτ.2.2 C hC

/-- 对满足 `ZeroClassBd` 的坐标，类为零的闭链（重数表示）是面边界的整数组合。 -/
theorem flowN_eq_faceBd (hZ : τ.ZeroClassBd) (n : D → ℤ) (hn : M.BalancedN n)
    (h0 : τ.pairN n = 0) :
    ∃ b : M.Face → ℤ, ∀ d, M.flowN n d = b (M.face d) - b (M.face (M.α d)) :=
  hZ n hn h0

/-- 对满足 `ZeroClassBd` 的坐标，类为零的平衡有向圈组是面边界的整数组合。 -/
theorem flow_eq_faceBd (hZ : τ.ZeroClassBd) (C : Finset D) (hC : M.Balanced C)
    (h0 : τ.cls C = 0) :
    ∃ b : M.Face → ℤ, ∀ d, M.flow C d = b (M.face d) - b (M.face (M.α d)) := by
  rw [cls_eq_pairN] at h0
  exact hZ (ind C) ((M.balanced_iff_balancedN C).1 hC) h0

end TorusCoords

variable (M)

/-- **环面坐标**：环面地图（半边非空）有 `ℤ²` 坐标 `τ`，使只在顶点处碰图的闭曲线 `S` 与平衡的
有向圈组 `C` 的交数为 `[cls C, curveCls S]`，并且每个非零整向量都是某条这种曲线的类。 -/
theorem exists_torusCoords (h : M.IsTorus) [Nonempty D] : ∃ τ : M.TorusCoords,
    (∀ n (S : M.VFCurve n) (C : Finset D), M.Balanced C →
      S.crossing C = det (τ.cls C) (τ.curveCls S)) ∧
    (∀ Y : ℤ × ℤ, Y ≠ 0 → ∃ n, ∃ S : M.VFCurve n, τ.curveCls S = Y) := by
  obtain ⟨τ, hτ⟩ := TorusCoords.exists_good h
  exact ⟨τ, hτ.1, hτ.2.1⟩

/-- 同上，并且每个平衡的有向圈组在普覆上有整数面高（PROOF.md 3.2）。 -/
theorem exists_torusCoords_height (h : M.IsTorus) [Nonempty D] : ∃ τ : M.TorusCoords,
    (∀ n (S : M.VFCurve n) (C : Finset D), M.Balanced C →
      S.crossing C = det (τ.cls C) (τ.curveCls S)) ∧
    (∀ Y : ℤ × ℤ, Y ≠ 0 → ∃ n, ∃ S : M.VFCurve n, τ.curveCls S = Y) ∧
    (∀ C : Finset D, M.Balanced C → ∃ hgt : τ.cover.Face → ℤ,
      (∀ p : D × ℤ × ℤ, hgt (τ.cover.cornerFace (M.σ p.1, p.2)) =
        hgt (τ.cover.cornerFace p) + M.flow C (M.σ p.1)) ∧
      ∀ (F : τ.cover.Face) (w : ℤ × ℤ), hgt (τ.shiftFace w F) = hgt F + det (τ.cls C) w) := by
  obtain ⟨τ, hτ⟩ := TorusCoords.exists_good h
  exact ⟨τ, hτ.1, hτ.2.1, hτ.2.2⟩

/-- 同上，并且类为零的平衡有向圈组与类为零的闭链都是面边界的整数组合。 -/
theorem exists_torusCoords_full (h : M.IsTorus) [Nonempty D] : ∃ τ : M.TorusCoords,
    (∀ n (S : M.VFCurve n) (C : Finset D), M.Balanced C →
      S.crossing C = det (τ.cls C) (τ.curveCls S)) ∧
    (∀ Y : ℤ × ℤ, Y ≠ 0 → ∃ n, ∃ S : M.VFCurve n, τ.curveCls S = Y) ∧
    (∀ C : Finset D, M.Balanced C → ∃ hgt : τ.cover.Face → ℤ,
      (∀ p : D × ℤ × ℤ, hgt (τ.cover.cornerFace (M.σ p.1, p.2)) =
        hgt (τ.cover.cornerFace p) + M.flow C (M.σ p.1)) ∧
      ∀ (F : τ.cover.Face) (w : ℤ × ℤ), hgt (τ.shiftFace w F) = hgt F + det (τ.cls C) w) ∧
    (∀ C : Finset D, M.Balanced C → τ.cls C = 0 →
      ∃ b : M.Face → ℤ, ∀ d, M.flow C d = b (M.face d) - b (M.face (M.α d))) ∧
    (∀ n : D → ℤ, M.BalancedN n → τ.pairN n = 0 →
      ∃ b : M.Face → ℤ, ∀ d, M.flowN n d = b (M.face d) - b (M.face (M.α d))) := by
  obtain ⟨τ, hτ, hZ⟩ := TorusCoords.exists_good_zero h
  exact ⟨τ, hτ.1, hτ.2.1, hτ.2.2, fun C hC h0 => TorusCoords.flow_eq_faceBd hZ C hC h0, hZ⟩

end CMap

end GNW
