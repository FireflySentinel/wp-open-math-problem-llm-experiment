module

public import Mathlib

@[expose] public section

/-!
# 环面部分的整数格引理（PROOF.md 3.1、3.3、4.2、5.1、6 开头）

只涉及整数格 `ℤ × ℤ` 与整数，不碰图。

* `det x y = x.1*y.2 - x.2*y.1`（同调交数 `[x,y]`），本原向量 `Primitive`。
* 有限集 `W ⊆ ℤ²`（`NegClosed W`：`W = -W`；`Spans W`：含两个线性无关向量）上的
  `sMax W Γ = max_{X∈W} det X Γ`（PROOF.md 的 `ρ(Γ)`），边法向 `IsEdgeNormal`，
  `sMax` 最大的边法向 `IsMaxEdgeNormal`，以及打包的 `EdgeSetup W`：
  PROOF.md 3.1、3.3 的 `Γ, A, B, d, k, a, ℓ, b, Γ'` 及其全部性质。
* 保持 `det` 的坐标变换 `DetEquiv`（把 `a` 变成 `(1,0)`：`exists_detEquiv_primitive`、
  `EdgeSetup.map`、`exists_normalized`）；镜像 `mirror` 与换端 `EdgeSetup.swap`。
* 第 1 条的坐标形式：`EdgeSetup.coords`。第 2 条：`EdgeSetup.exists_T`、`EdgeSetup.A_eq_T`、
  `EdgeSetup.B_eq_T` 及坐标形式。第 3 条：`a0_le_N_sub_k`。第 4 条：`EdgeSetup.k_eq_gcd_σ`、
  `EdgeSetup.ℓ_eq_gcd_σ`、`gcd_coprime_succ`、`gcd_mul_gcd_dvd`、`choose_end_int`、
  `EdgeSetup.choose_end`、`sigma_zero_of_gcd_eq`、`EdgeSetup.sigma_zero`。
-/

namespace GNW.Lattice

/-! ## 行列式与本原向量 -/

/-- 行列式（环面同调上的交数 `[x,y]`）。 -/
def det (x y : ℤ × ℤ) : ℤ := x.1 * y.2 - x.2 * y.1

/-- 本原向量：两坐标的 gcd 为 1。 -/
def Primitive (x : ℤ × ℤ) : Prop := Int.gcd x.1 x.2 = 1

section detLemmas

variable (x y z : ℤ × ℤ) (t : ℤ)

@[simp] lemma det_self : det x x = 0 := by unfold det; ring

lemma det_comm : det y x = -det x y := by unfold det; ring

@[simp] lemma det_add_left : det (x + y) z = det x z + det y z := by
  simp only [det, Prod.fst_add, Prod.snd_add]; ring

@[simp] lemma det_add_right : det x (y + z) = det x y + det x z := by
  simp only [det, Prod.fst_add, Prod.snd_add]; ring

@[simp] lemma det_sub_left : det (x - y) z = det x z - det y z := by
  simp only [det, Prod.fst_sub, Prod.snd_sub]; ring

@[simp] lemma det_sub_right : det x (y - z) = det x y - det x z := by
  simp only [det, Prod.fst_sub, Prod.snd_sub]; ring

@[simp] lemma det_neg_left : det (-x) y = -det x y := by
  simp only [det, Prod.fst_neg, Prod.snd_neg]; ring

@[simp] lemma det_neg_right : det x (-y) = -det x y := by
  simp only [det, Prod.fst_neg, Prod.snd_neg]; ring

@[simp] lemma det_smul_left : det (t • x) y = t * det x y := by
  simp only [det, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring

@[simp] lemma det_smul_right : det x (t • y) = t * det x y := by
  simp only [det, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring

@[simp] lemma det_zero_left : det 0 x = 0 := by simp [det]

@[simp] lemma det_zero_right : det x 0 = 0 := by simp [det]

end detLemmas

/-- 二维的 Plücker 恒等式。 -/
lemma plucker (u v g w : ℤ × ℤ) :
    det u v * det g w + det v g * det u w + det g u * det v w = 0 := by
  unfold det; ring

/-- 若 `det T Γ = 1`，则 `(T, Γ)` 是 `ℤ²` 的基：`X = det X Γ • T + det T X • Γ`。 -/
lemma decomp {T Γ : ℤ × ℤ} (h : det T Γ = 1) (X : ℤ × ℤ) :
    X = det X Γ • T + det T X • Γ := by
  unfold det at h ⊢
  ext
  · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
    linear_combination (-X.1) * h
  · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
    linear_combination (-X.2) * h

lemma bezout {Γ : ℤ × ℤ} (h : Primitive Γ) : ∃ α β : ℤ, Γ.1 * α + Γ.2 * β = 1 := by
  refine ⟨Γ.1.gcdA Γ.2, Γ.1.gcdB Γ.2, ?_⟩
  have h1 := Int.gcd_eq_gcd_ab Γ.1 Γ.2
  have h2 : Int.gcd Γ.1 Γ.2 = 1 := h
  rw [h2, Nat.cast_one] at h1
  exact h1.symm

/-- 本原向量可补成行列式 1 的基。 -/
lemma exists_det_eq_one {Γ : ℤ × ℤ} (h : Primitive Γ) : ∃ E, det Γ E = 1 := by
  obtain ⟨α, β, hb⟩ := bezout h
  exact ⟨(-β, α), by simp only [det]; linear_combination hb⟩

/-- 与本原向量平行（`det V Γ = 0`）的整向量是它的整数倍。 -/
lemma eq_smul_of_det_eq_zero {Γ V : ℤ × ℤ} (h : Primitive Γ) (hV : det V Γ = 0) :
    ∃ t : ℤ, V = t • Γ := by
  obtain ⟨α, β, hb⟩ := bezout h
  unfold det at hV
  refine ⟨α * V.1 + β * V.2, ?_⟩
  ext
  · simp only [Prod.smul_fst, smul_eq_mul]
    linear_combination (-V.1) * hb + β * hV
  · simp only [Prod.smul_snd, smul_eq_mul]
    linear_combination (-V.2) * hb - α * hV

lemma Primitive.ne_zero {Γ : ℤ × ℤ} (h : Primitive Γ) : Γ ≠ 0 := by
  rintro rfl
  have : Int.gcd (0 : ℤ) 0 = 1 := h
  simp at this

@[simp] lemma primitive_neg {Γ : ℤ × ℤ} : Primitive (-Γ) ↔ Primitive Γ := by
  simp only [Primitive, Prod.fst_neg, Prod.snd_neg, Int.neg_gcd, Int.gcd_neg]

lemma eq_zero_of_smul_eq_zero {t : ℤ} {Γ : ℤ × ℤ} (hΓ : Γ ≠ 0) (h : t • Γ = 0) : t = 0 := by
  have h1 : t * Γ.1 = 0 := by
    have := congrArg Prod.fst h
    rwa [Prod.smul_fst, smul_eq_mul, Prod.fst_zero] at this
  have h2 : t * Γ.2 = 0 := by
    have := congrArg Prod.snd h
    rwa [Prod.smul_snd, smul_eq_mul, Prod.snd_zero] at this
  by_contra ht
  apply hΓ
  have e1 : Γ.1 = 0 := (mul_eq_zero.mp h1).resolve_left ht
  have e2 : Γ.2 = 0 := (mul_eq_zero.mp h2).resolve_left ht
  exact Prod.ext e1 e2

lemma smul_cancel {t t' : ℤ} {Γ : ℤ × ℤ} (hΓ : Γ ≠ 0) (h : t • Γ = t' • Γ) : t = t' := by
  have : (t - t') • Γ = 0 := by rw [sub_smul, h, sub_self]
  linarith [eq_zero_of_smul_eq_zero hΓ this]

/-- 非零整向量 = 它的 gcd 乘一个本原向量。 -/
lemma exists_primitive {V : ℤ × ℤ} (hV : V ≠ 0) :
    ∃ g : ℤ, 0 < g ∧ g = (Int.gcd V.1 V.2 : ℤ) ∧ ∃ P, Primitive P ∧ V = g • P := by
  have hpos : 0 < Int.gcd V.1 V.2 := by
    rw [Int.gcd_pos_iff]
    by_contra hc
    push Not at hc
    exact hV (Prod.ext hc.1 hc.2)
  refine ⟨Int.gcd V.1 V.2, by exact_mod_cast hpos, rfl,
    (V.1 / Int.gcd V.1 V.2, V.2 / Int.gcd V.1 V.2), Int.gcd_div_gcd_div_gcd hpos, ?_⟩
  ext
  · simp only [Prod.smul_fst, smul_eq_mul]
    exact (Int.mul_ediv_cancel' (Int.gcd_dvd_left V.1 V.2)).symm
  · simp only [Prod.smul_snd, smul_eq_mul]
    exact (Int.mul_ediv_cancel' (Int.gcd_dvd_right V.1 V.2)).symm

lemma gcd_smul_primitive {g : ℤ} (hg : 0 ≤ g) {P : ℤ × ℤ} (hP : Primitive P) :
    (Int.gcd (g • P).1 (g • P).2 : ℤ) = g := by
  have hP' : Int.gcd P.1 P.2 = 1 := hP
  simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Int.gcd_mul_left, hP', mul_one]
  exact Int.natAbs_of_nonneg hg

/-! ## gcd 在可逆整线性变换下不变 -/

lemma gcd_dvd_gcd_map (f : ℤ × ℤ →+ ℤ × ℤ) (X : ℤ × ℤ) :
    Int.gcd X.1 X.2 ∣ Int.gcd (f X).1 (f X).2 := by
  obtain ⟨P, hP⟩ : ∃ P : ℤ × ℤ, X = (Int.gcd X.1 X.2 : ℤ) • P :=
    ⟨(X.1 / Int.gcd X.1 X.2, X.2 / Int.gcd X.1 X.2), by
      ext
      · simp only [Prod.smul_fst, smul_eq_mul]
        exact (Int.mul_ediv_cancel' (Int.gcd_dvd_left X.1 X.2)).symm
      · simp only [Prod.smul_snd, smul_eq_mul]
        exact (Int.mul_ediv_cancel' (Int.gcd_dvd_right X.1 X.2)).symm⟩
  have hfX : f X = (Int.gcd X.1 X.2 : ℤ) • f P := (congrArg f hP).trans (map_zsmul f _ P)
  apply Int.dvd_gcd
  · rw [hfX, Prod.smul_fst, smul_eq_mul]; exact dvd_mul_right _ _
  · rw [hfX, Prod.smul_snd, smul_eq_mul]; exact dvd_mul_right _ _

lemma gcd_map_eq (f g : ℤ × ℤ →+ ℤ × ℤ) (h : ∀ X, g (f X) = X) (X : ℤ × ℤ) :
    Int.gcd (f X).1 (f X).2 = Int.gcd X.1 X.2 := by
  apply Nat.dvd_antisymm
  · have := gcd_dvd_gcd_map g (f X)
    rwa [h] at this
  · exact gcd_dvd_gcd_map f X

/-- 基 `(T, Γ)` 下的坐标 `X ↦ (det X Γ, det T X)`。 -/
def coordHom (T Γ : ℤ × ℤ) : ℤ × ℤ →+ ℤ × ℤ :=
  AddMonoidHom.mk' (fun X => (det X Γ, det T X)) (by intro X Y; ext <;> simp)

/-- 坐标还原 `Y ↦ Y.1 • T + Y.2 • Γ`。 -/
def combHom (T Γ : ℤ × ℤ) : ℤ × ℤ →+ ℤ × ℤ :=
  AddMonoidHom.mk' (fun Y => Y.1 • T + Y.2 • Γ) (by
    intro X Y; simp only [Prod.fst_add, Prod.snd_add, add_smul]; abel)

/-- `det T Γ = 1` 时，`X` 两坐标的 gcd 等于它在基 `(T, Γ)` 下两坐标的 gcd。 -/
lemma gcd_eq_gcd_det {T Γ : ℤ × ℤ} (h : det T Γ = 1) (X : ℤ × ℤ) :
    Int.gcd X.1 X.2 = Int.gcd (det X Γ) (det T X) := by
  have := gcd_map_eq (coordHom T Γ) (combHom T Γ)
    (fun X => by
      simp only [coordHom, combHom, AddMonoidHom.mk'_apply]
      exact (decomp h X).symm) X
  simpa [coordHom] using this.symm

/-! ## 保持行列式的坐标变换 -/

/-- 保持行列式的 `ℤ²` 自同构（行列式 1 的坐标变换）。 -/
structure DetEquiv where
  e : (ℤ × ℤ) ≃+ (ℤ × ℤ)
  det_map : ∀ x y, det (e x) (e y) = det x y

/-- 由 `det T Γ = 1` 的基 `(T, Γ)` 给出的坐标变换 `X ↦ (det X Γ, det T X)`；
它把 `T` 变成 `(1,0)`，把 `Γ` 变成 `(0,1)`。 -/
def DetEquiv.ofBasis (T Γ : ℤ × ℤ) (h : det T Γ = 1) : DetEquiv where
  e :=
    { toFun := fun X => (det X Γ, det T X)
      invFun := fun Y => Y.1 • T + Y.2 • Γ
      left_inv := fun X => (decomp h X).symm
      right_inv := fun Y => by
        ext <;> simp only [det_add_left, det_add_right, det_smul_left, det_smul_right, det_self,
          h, mul_one, mul_zero, add_zero, zero_add]
      map_add' := fun X Y => by ext <;> simp }
  det_map := fun x y => by
    show det (det x Γ, det T x) (det y Γ, det T y) = det x y
    simp only [det] at h ⊢
    linear_combination (x.1 * y.2 - x.2 * y.1) * h

@[simp] lemma DetEquiv.ofBasis_apply (T Γ : ℤ × ℤ) (h : det T Γ = 1) (X : ℤ × ℤ) :
    (DetEquiv.ofBasis T Γ h).e X = (det X Γ, det T X) := rfl

/-- 本原向量 `a` 可以由某个保持 `det` 的坐标变换变成 `(1,0)`。 -/
theorem exists_detEquiv_primitive {a : ℤ × ℤ} (ha : Primitive a) :
    ∃ φ : DetEquiv, φ.e a = (1, 0) := by
  obtain ⟨E, hE⟩ := exists_det_eq_one ha
  exact ⟨DetEquiv.ofBasis a E hE, by rw [DetEquiv.ofBasis_apply, hE, det_self]⟩

namespace DetEquiv

variable (φ : DetEquiv)

lemma gcd_map (X : ℤ × ℤ) : Int.gcd (φ.e X).1 (φ.e X).2 = Int.gcd X.1 X.2 := by
  have := gcd_map_eq φ.e.toAddMonoidHom φ.e.symm.toAddMonoidHom (fun X => by simp) X
  simpa using this

lemma primitive_iff (X : ℤ × ℤ) : Primitive (φ.e X) ↔ Primitive X := by
  unfold Primitive; rw [φ.gcd_map]

end DetEquiv

/-! ## 支撑函数、边法向 -/

/-- `sMax W Γ = max_{X∈W} det X Γ`（`W` 空时取 0）。 -/
def sMax (W : Finset (ℤ × ℤ)) (Γ : ℤ × ℤ) : ℤ :=
  if h : W.Nonempty then W.sup' h (fun X => det X Γ) else 0

lemma le_sMax {W : Finset (ℤ × ℤ)} {X : ℤ × ℤ} (hX : X ∈ W) (Γ : ℤ × ℤ) :
    det X Γ ≤ sMax W Γ := by
  have hW : W.Nonempty := ⟨X, hX⟩
  rw [sMax, dif_pos hW]
  exact Finset.le_sup' (fun X => det X Γ) hX

lemma exists_eq_sMax {W : Finset (ℤ × ℤ)} (h : W.Nonempty) (Γ : ℤ × ℤ) :
    ∃ X ∈ W, det X Γ = sMax W Γ := by
  rw [sMax, dif_pos h]
  obtain ⟨X, hX, he⟩ := Finset.exists_mem_eq_sup' h (fun X => det X Γ)
  exact ⟨X, hX, he.symm⟩

lemma sMax_eq_of {W : Finset (ℤ × ℤ)} {Γ : ℤ × ℤ} {s : ℤ}
    (hle : ∀ X ∈ W, det X Γ ≤ s) (hex : ∃ X ∈ W, det X Γ = s) : sMax W Γ = s := by
  obtain ⟨X, hX, hXs⟩ := hex
  obtain ⟨Y, hY, hYs⟩ := exists_eq_sMax ⟨X, hX⟩ Γ
  have h1 := le_sMax hX Γ
  have h2 := hle Y hY
  omega

/-- `W = -W`。 -/
def NegClosed (W : Finset (ℤ × ℤ)) : Prop := ∀ X ∈ W, -X ∈ W

/-- `W` 含两个线性无关的向量。 -/
def Spans (W : Finset (ℤ × ℤ)) : Prop := ∃ X ∈ W, ∃ Y ∈ W, det X Y ≠ 0

lemma exists_det_ne_zero {W : Finset (ℤ × ℤ)} (hsp : Spans W) {Γ : ℤ × ℤ} (hΓ : Γ ≠ 0) :
    ∃ X ∈ W, det X Γ ≠ 0 := by
  obtain ⟨X, hX, Y, hY, hXY⟩ := hsp
  by_contra hc
  push Not at hc
  have h1 := hc X hX
  have h2 := hc Y hY
  apply hΓ
  unfold det at h1 h2 hXY
  have e1 : (X.1 * Y.2 - X.2 * Y.1) * Γ.1 = 0 := by linear_combination Y.1 * h1 - X.1 * h2
  have e2 : (X.1 * Y.2 - X.2 * Y.1) * Γ.2 = 0 := by linear_combination Y.2 * h1 - X.2 * h2
  exact Prod.ext ((mul_eq_zero.mp e1).resolve_left hXY) ((mul_eq_zero.mp e2).resolve_left hXY)

/-- 非零方向上的 `sMax` 为正。 -/
lemma sMax_pos {W : Finset (ℤ × ℤ)} (hn : NegClosed W) (hsp : Spans W) {Γ : ℤ × ℤ}
    (hΓ : Γ ≠ 0) : 0 < sMax W Γ := by
  obtain ⟨X, hX, hne⟩ := exists_det_ne_zero hsp hΓ
  rcases lt_or_gt_of_ne hne with h | h
  · have := le_sMax (hn X hX) Γ
    rw [det_neg_left] at this
    linarith
  · linarith [le_sMax hX Γ]

/-- 边法向：本原，且 `W` 中至少两点达到 `sMax W Γ`。 -/
def IsEdgeNormal (W : Finset (ℤ × ℤ)) (Γ : ℤ × ℤ) : Prop :=
  Primitive Γ ∧ ∃ X ∈ W, ∃ Y ∈ W, X ≠ Y ∧ det X Γ = sMax W Γ ∧ det Y Γ = sMax W Γ

/-- `sMax` 在全体边法向中最大的边法向（PROOF.md 3.1 所选的边）。 -/
def IsMaxEdgeNormal (W : Finset (ℤ × ℤ)) (Γ : ℤ × ℤ) : Prop :=
  IsEdgeNormal W Γ ∧ ∀ Δ, IsEdgeNormal W Δ → sMax W Δ ≤ sMax W Γ

/-- 边法向与 `W` 中两点之差平行。 -/
theorem IsEdgeNormal.parallel {W : Finset (ℤ × ℤ)} {Γ : ℤ × ℤ} (h : IsEdgeNormal W Γ) :
    ∃ X ∈ W, ∃ Y ∈ W, X ≠ Y ∧ ∃ t : ℤ, t ≠ 0 ∧ X - Y = t • Γ := by
  obtain ⟨hp, X, hX, Y, hY, hXY, hXm, hYm⟩ := h
  obtain ⟨t, ht⟩ := eq_smul_of_det_eq_zero hp
    (show det (X - Y) Γ = 0 by rw [det_sub_left, hXm, hYm, sub_self])
  refine ⟨X, hX, Y, hY, hXY, t, ?_, ht⟩
  rintro rfl
  apply hXY
  rw [zero_smul, sub_eq_zero] at ht
  exact ht

/-- 边法向只有有限个。 -/
theorem isEdgeNormal_finite (W : Finset (ℤ × ℤ)) : {Γ | IsEdgeNormal W Γ}.Finite := by
  set M : ℤ := ∑ X ∈ W, (|X.1| + |X.2|) with hMdef
  have hM : ∀ X ∈ W, |X.1| ≤ M ∧ |X.2| ≤ M := by
    intro X hX
    have := Finset.single_le_sum (f := fun X : ℤ × ℤ => |X.1| + |X.2|)
      (fun Y _ => by positivity) hX
    constructor <;> linarith [abs_nonneg X.1, abs_nonneg X.2]
  apply (Finset.Icc (-(2 * M)) (2 * M) ×ˢ Finset.Icc (-(2 * M)) (2 * M) :
    Finset (ℤ × ℤ)).finite_toSet.subset
  intro Γ hΓ
  obtain ⟨X, hX, Y, hY, -, t, ht0, ht⟩ := IsEdgeNormal.parallel hΓ
  have ht1 : 1 ≤ |t| := Int.one_le_abs ht0
  have c1 : X.1 - Y.1 = t * Γ.1 := by
    have := congrArg Prod.fst ht
    rwa [Prod.fst_sub, Prod.smul_fst, smul_eq_mul] at this
  have c2 : X.2 - Y.2 = t * Γ.2 := by
    have := congrArg Prod.snd ht
    rwa [Prod.snd_sub, Prod.smul_snd, smul_eq_mul] at this
  have b1 : |Γ.1| ≤ 2 * M := by
    have e : |Γ.1| ≤ |X.1 - Y.1| := by
      rw [c1, abs_mul]; exact le_mul_of_one_le_left (abs_nonneg _) ht1
    have hx := abs_le.mp (hM X hX).1
    have hy := abs_le.mp (hM Y hY).1
    have : |X.1 - Y.1| ≤ 2 * M := abs_le.mpr ⟨by linarith, by linarith⟩
    linarith
  have b2 : |Γ.2| ≤ 2 * M := by
    have e : |Γ.2| ≤ |X.2 - Y.2| := by
      rw [c2, abs_mul]; exact le_mul_of_one_le_left (abs_nonneg _) ht1
    have hx := abs_le.mp (hM X hX).2
    have hy := abs_le.mp (hM Y hY).2
    have : |X.2 - Y.2| ≤ 2 * M := abs_le.mpr ⟨by linarith, by linarith⟩
    linarith
  simp only [Finset.coe_product, Finset.coe_Icc, Set.mem_prod, Set.mem_Icc]
  exact ⟨abs_le.mp b1, abs_le.mp b2⟩

/-! ## 顶点处的另一条边 -/

lemma det_trans {U V X Γ : ℤ × ℤ} (hU : 0 < det Γ U) (hV : det V Γ < 0) (hX : 0 < det Γ X)
    (h1 : det U V ≤ 0) (h2 : det V X ≤ 0) : det U X ≤ 0 := by
  have hp := plucker U V Γ X
  by_contra hc
  push Not at hc
  have a1 : 0 ≤ -det U V * det Γ X := mul_nonneg (by linarith) hX.le
  have a2 : 0 ≤ det Γ U * -det V X := mul_nonneg hU.le (by linarith)
  have a3 : det V Γ * det U X < 0 := mul_neg_of_neg_of_pos hV hc
  linarith

/-- 开半平面 `det · Γ < 0` 中的有限非空集有“角度最大”的元素。 -/
lemma exists_extremal (Γ : ℤ × ℤ) (S : Finset (ℤ × ℤ)) (hS : S.Nonempty)
    (hneg : ∀ V ∈ S, det V Γ < 0) : ∃ V ∈ S, ∀ U ∈ S, det U V ≤ 0 := by
  classical
  induction S using Finset.induction_on with
  | empty => exact (Finset.not_nonempty_empty hS).elim
  | @insert x S hx ih =>
    have hxΓ : det x Γ < 0 := hneg x (Finset.mem_insert_self x S)
    rcases S.eq_empty_or_nonempty with h | h
    · refine ⟨x, Finset.mem_insert_self x S, fun U hU => ?_⟩
      rw [h] at hU
      have : U = x := by simpa using hU
      rw [this, det_self]
    · obtain ⟨V, hV, hmax⟩ := ih h (fun V hV => hneg V (Finset.mem_insert_of_mem hV))
      by_cases hxV : det x V ≤ 0
      · refine ⟨V, Finset.mem_insert_of_mem hV, fun U hU => ?_⟩
        rcases Finset.mem_insert.mp hU with rfl | hU
        · exact hxV
        · exact hmax U hU
      · push Not at hxV
        refine ⟨x, Finset.mem_insert_self x S, fun U hU => ?_⟩
        rcases Finset.mem_insert.mp hU with rfl | hU
        · rw [det_self]
        · have hVx : det V x ≤ 0 := by rw [det_comm]; linarith
          have hUΓ := hneg U (Finset.mem_insert_of_mem hU)
          have hVΓ := hneg V (Finset.mem_insert_of_mem hV)
          exact det_trans (by rw [det_comm]; linarith) hVΓ (by rw [det_comm]; linarith)
            (hmax U hU) hVx

/-- 顶点处的另一条边：`A` 在方向 `Γ` 上取最大，且是最大值线段在 `+Γ` 方向的端点，
`W` 不全在这条线上，则有本原 `Γ'`，`det Γ Γ' < 0`，`A` 在 `W` 上使 `det · Γ'` 取最小值，
且最小值点至少两个。 -/
theorem exists_other_edge {W : Finset (ℤ × ℤ)} {A Γ : ℤ × ℤ}
    (hmax : ∀ X ∈ W, det X Γ ≤ det A Γ)
    (hend : ∀ X ∈ W, det X Γ = det A Γ → ∃ t : ℤ, t ≤ 0 ∧ X - A = t • Γ)
    (hlow : ∃ X ∈ W, det X Γ < det A Γ) :
    ∃ Γ', Primitive Γ' ∧ det Γ Γ' < 0 ∧ (∀ X ∈ W, det A Γ' ≤ det X Γ') ∧
      ∃ C ∈ W, C ≠ A ∧ det C Γ' = det A Γ' := by
  classical
  set H := (W.image (fun X => X - A)).filter (fun V => det V Γ < 0) with hH
  have hmemH : ∀ V, V ∈ H ↔ (∃ X ∈ W, X - A = V) ∧ det V Γ < 0 := fun V => by
    rw [hH, Finset.mem_filter, Finset.mem_image]
  have hHne : H.Nonempty := by
    obtain ⟨X, hX, hXlt⟩ := hlow
    exact ⟨X - A, (hmemH _).mpr ⟨⟨X, hX, rfl⟩, by rw [det_sub_left]; linarith⟩⟩
  obtain ⟨V, hVH, hVmax⟩ := exists_extremal Γ H hHne (fun V hV => ((hmemH V).mp hV).2)
  obtain ⟨⟨X₀, hX₀, rfl⟩, hVΓ⟩ := (hmemH _).mp hVH
  have hV0 : X₀ - A ≠ 0 := by
    intro h0; rw [h0, det_zero_left] at hVΓ; exact lt_irrefl _ hVΓ
  obtain ⟨g, hg, -, P, hP, hVP⟩ := exists_primitive hV0
  have hPΓ : det P Γ < 0 := by
    have : det (X₀ - A) Γ = g * det P Γ := by rw [hVP, det_smul_left]
    nlinarith
  refine ⟨-P, primitive_neg.mpr hP, ?_, ?_, X₀, hX₀, ?_, ?_⟩
  · rw [det_neg_right, det_comm]; linarith
  · intro X hX
    rw [det_neg_right, det_neg_right, neg_le_neg_iff]
    have key : det (X - A) P ≤ 0 := by
      rcases lt_trichotomy (det (X - A) Γ) 0 with hlt | heq | hgt
      · have h1 := hVmax (X - A) ((hmemH _).mpr ⟨⟨X, hX, rfl⟩, hlt⟩)
        rw [hVP, det_smul_right] at h1
        nlinarith
      · obtain ⟨t, ht, htX⟩ := hend X hX (by rw [det_sub_left] at heq; linarith)
        rw [htX, det_smul_left, det_comm P Γ]
        nlinarith [mul_nonneg (neg_nonneg.mpr ht) (le_of_lt (neg_pos.mpr hPΓ))]
      · exfalso
        rw [det_sub_left] at hgt
        linarith [hmax X hX]
    rw [det_sub_left] at key
    linarith
  · intro hC; apply hV0; rw [hC, sub_self]
  · rw [det_neg_right, det_neg_right, neg_inj]
    have : det (X₀ - A) P = 0 := by rw [hVP, det_smul_left, det_self, mul_zero]
    rw [det_sub_left] at this
    linarith

/-- 边法向存在。 -/
theorem exists_isEdgeNormal {W : Finset (ℤ × ℤ)} (hn : NegClosed W) (hsp : Spans W) :
    ∃ Γ, IsEdgeNormal W Γ := by
  classical
  have hne : W.Nonempty := by obtain ⟨X, hX, -⟩ := hsp; exact ⟨X, hX⟩
  obtain ⟨A₀, hA₀, hA₀max⟩ := W.exists_max_image (fun X => X.1) hne
  have hA₀max' : ∀ X ∈ W, X.1 ≤ A₀.1 := fun X hX => hA₀max X hX
  set W₁ := W.filter (fun X => X.1 = A₀.1) with hW₁
  have hmemW₁ : ∀ X, X ∈ W₁ ↔ X ∈ W ∧ X.1 = A₀.1 := fun X => by
    rw [hW₁, Finset.mem_filter]
  have hW₁ne : W₁.Nonempty := ⟨A₀, (hmemW₁ A₀).mpr ⟨hA₀, rfl⟩⟩
  obtain ⟨A, hAW₁, hAmax⟩ := W₁.exists_max_image (fun X => X.2) hW₁ne
  obtain ⟨hA, hA1⟩ := (hmemW₁ A).mp hAW₁
  have hAmax' : ∀ X ∈ W, X.1 = A₀.1 → X.2 ≤ A.2 :=
    fun X hX hX1 => hAmax X ((hmemW₁ X).mpr ⟨hX, hX1⟩)
  have hdet : ∀ X : ℤ × ℤ, det X (0, 1) = X.1 := fun X => by simp [det]
  have hlow : ∃ X ∈ W, det X (0, 1) < det A (0, 1) := by
    obtain ⟨Z, hZ, hZ1⟩ : ∃ Z ∈ W, Z.1 ≠ 0 := by
      obtain ⟨X, hX, Y, hY, hXY⟩ := hsp
      by_contra hc
      push Not at hc
      apply hXY
      simp [det, hc X hX, hc Y hY]
    have h1 := hA₀max' Z hZ
    have h2 := hA₀max' (-Z) (hn Z hZ)
    rw [Prod.fst_neg] at h2
    rcases lt_or_gt_of_ne hZ1 with h | h
    · exact ⟨Z, hZ, by rw [hdet, hdet, hA1]; linarith⟩
    · exact ⟨-Z, hn Z hZ, by rw [hdet, hdet, hA1, Prod.fst_neg]; linarith⟩
  obtain ⟨Γ', hprim, -, hmin, C, hC, hCA, hCdet⟩ := exists_other_edge (Γ := (0, 1))
    (fun X hX => by rw [hdet, hdet, hA1]; exact hA₀max' X hX)
    (fun X hX hXA => by
      rw [hdet, hdet] at hXA
      have hX2 : X.2 ≤ A.2 := hAmax' X hX (by rw [hXA, hA1])
      refine ⟨X.2 - A.2, by linarith, ?_⟩
      ext
      · simp [hXA]
      · simp)
    hlow
  have hs : sMax W (-Γ') = -det A Γ' := by
    apply sMax_eq_of
    · intro X hX; rw [det_neg_right, neg_le_neg_iff]; exact hmin X hX
    · exact ⟨A, hA, by rw [det_neg_right]⟩
  refine ⟨-Γ', primitive_neg.mpr hprim, A, hA, C, hC, hCA.symm, ?_, ?_⟩
  · rw [hs, det_neg_right]
  · rw [hs, det_neg_right, hCdet]

/-- `sMax` 最大的边法向存在。 -/
theorem exists_isMaxEdgeNormal {W : Finset (ℤ × ℤ)} (hn : NegClosed W) (hsp : Spans W) :
    ∃ Γ, IsMaxEdgeNormal W Γ := by
  obtain ⟨Γ₀, hΓ₀⟩ := exists_isEdgeNormal hn hsp
  have hfin := isEdgeNormal_finite W
  have hF : hfin.toFinset.Nonempty := ⟨Γ₀, hfin.mem_toFinset.mpr hΓ₀⟩
  obtain ⟨Γ, hΓF, hΓmax⟩ := hfin.toFinset.exists_max_image (sMax W) hF
  exact ⟨Γ, hfin.mem_toFinset.mp hΓF, fun Δ hΔ => hΓmax Δ (hfin.mem_toFinset.mpr hΔ)⟩

/-! ## 所选的边及其两端（PROOF.md 3.1、3.3） -/

/-- PROOF.md 3.1、3.3 的全部整数格数据：`Γ` 为 `sMax` 最大的边法向，`N = sMax W Γ`；
最大值点都在线段 `[B, A]` 上，`A - B = d • Γ`，`d > 0`；`A = k • a`、`B = ℓ • b`
（`a, b` 本原，`k, ℓ > 0`）；`Γ'` 是 `A` 处另一条边的（取最小值的）本原法向。 -/
structure EdgeSetup (W : Finset (ℤ × ℤ)) where
  Γ : ℤ × ℤ
  A : ℤ × ℤ
  B : ℤ × ℤ
  d : ℤ
  k : ℤ
  a : ℤ × ℤ
  ℓ : ℤ
  b : ℤ × ℤ
  Γ' : ℤ × ℤ
  negClosed : NegClosed W
  spans : Spans W
  maxEdge : IsMaxEdgeNormal W Γ
  A_mem : A ∈ W
  B_mem : B ∈ W
  A_max : det A Γ = sMax W Γ
  B_max : det B Γ = sMax W Γ
  seg : ∀ X ∈ W, det X Γ = sMax W Γ → ∃ t : ℤ, 0 ≤ t ∧ t ≤ d ∧ X = A - t • Γ
  A_sub_B : A - B = d • Γ
  d_pos : 0 < d
  k_pos : 0 < k
  a_prim : Primitive a
  A_eq : A = k • a
  ℓ_pos : 0 < ℓ
  b_prim : Primitive b
  B_eq : B = ℓ • b
  Γ'_prim : Primitive Γ'
  Γ'_min : ∀ X ∈ W, det A Γ' ≤ det X Γ'
  Γ'_two : ∃ C ∈ W, C ≠ A ∧ det C Γ' = det A Γ'
  B_gt : det A Γ' < det B Γ'
  sMax_neg_Γ' : sMax W (-Γ') = -det A Γ'
  sMax_neg_Γ'_le : sMax W (-Γ') ≤ sMax W Γ

namespace EdgeSetup

/-- 任何 `sMax` 最大的边法向 `Γ` 都给出一套 `EdgeSetup`。 -/
theorem exists_of_max {W : Finset (ℤ × ℤ)} (hn : NegClosed W) (hsp : Spans W)
    {Γ : ℤ × ℤ} (hΓ : IsMaxEdgeNormal W Γ) : ∃ S : EdgeSetup W, S.Γ = Γ := by
  classical
  obtain ⟨hprim, X₁, hX₁, Y₁, hY₁, hXY, hX₁m, hY₁m⟩ := hΓ.1
  have hΓ0 : Γ ≠ 0 := hprim.ne_zero
  have hNpos : 0 < sMax W Γ := sMax_pos hn hsp hΓ0
  obtain ⟨E, hE⟩ := exists_det_eq_one hprim
  set M := W.filter (fun X => det X Γ = sMax W Γ) with hM
  have hmemM : ∀ X, X ∈ M ↔ X ∈ W ∧ det X Γ = sMax W Γ := fun X => by
    rw [hM, Finset.mem_filter]
  have hMne : M.Nonempty := ⟨X₁, (hmemM X₁).mpr ⟨hX₁, hX₁m⟩⟩
  obtain ⟨A, hAM, hAmax⟩ := M.exists_max_image (fun X => det X E) hMne
  obtain ⟨B, hBM, hBmin⟩ := M.exists_min_image (fun X => det X E) hMne
  obtain ⟨hA, hAN⟩ := (hmemM A).mp hAM
  obtain ⟨hB, hBN⟩ := (hmemM B).mp hBM
  have hAmax' : ∀ X ∈ W, det X Γ = sMax W Γ → det X E ≤ det A E :=
    fun X hX hXN => hAmax X ((hmemM X).mpr ⟨hX, hXN⟩)
  have hBmin' : ∀ X ∈ W, det X Γ = sMax W Γ → det B E ≤ det X E :=
    fun X hX hXN => hBmin X ((hmemM X).mpr ⟨hX, hXN⟩)
  have hline : ∀ X ∈ W, det X Γ = sMax W Γ → X = A - (det A E - det X E) • Γ := by
    intro X hX hXN
    obtain ⟨t, ht⟩ := eq_smul_of_det_eq_zero hprim
      (show det (X - A) Γ = 0 by rw [det_sub_left, hXN, hAN, sub_self])
    have htE : det X E - det A E = t := by
      have := congrArg (fun V => det V E) ht
      simp only [det_sub_left, det_smul_left, hE, mul_one] at this
      exact this
    have h' : det A E - det X E = -t := by linarith
    rw [h', neg_smul, sub_neg_eq_add, ← ht]
    abel
  have hBA : B = A - (det A E - det B E) • Γ := hline B hB hBN
  have hd0 : 0 ≤ det A E - det B E := by have := hBmin' A hA hAN; linarith
  have hdpos : 0 < det A E - det B E := by
    rcases hd0.lt_or_eq with h | h
    · exact h
    · exfalso
      apply hXY
      have a1 := hAmax' X₁ hX₁ hX₁m
      have a2 := hAmax' Y₁ hY₁ hY₁m
      have b1 := hBmin' X₁ hX₁ hX₁m
      have b2 := hBmin' Y₁ hY₁ hY₁m
      have c1 : det A E - det X₁ E = 0 := by linarith
      have c2 : det A E - det Y₁ E = 0 := by linarith
      have e1 : X₁ = A := by
        have := hline X₁ hX₁ hX₁m
        rwa [c1, zero_smul, sub_zero] at this
      have e2 : Y₁ = A := by
        have := hline Y₁ hY₁ hY₁m
        rwa [c2, zero_smul, sub_zero] at this
      rw [e1, e2]
  have hA0 : A ≠ 0 := by
    intro h0; rw [h0, det_zero_left] at hAN; linarith
  have hB0 : B ≠ 0 := by
    intro h0; rw [h0, det_zero_left] at hBN; linarith
  obtain ⟨k, hk, -, a, ha, hAa⟩ := exists_primitive hA0
  obtain ⟨ℓ, hℓ, -, b, hb, hBb⟩ := exists_primitive hB0
  obtain ⟨Γ', hprim', hΓΓ', hmin', C, hC, hCA, hCdet⟩ := exists_other_edge
    (fun X hX => by rw [hAN]; exact le_sMax hX Γ)
    (fun X hX hXA => by
      rw [hAN] at hXA
      refine ⟨-(det A E - det X E), by linarith [hAmax' X hX hXA], ?_⟩
      conv_lhs => rw [hline X hX hXA]
      rw [neg_smul]
      abel)
    ⟨-A, hn A hA, by rw [det_neg_left, hAN]; linarith⟩
  have hsneg : sMax W (-Γ') = -det A Γ' := by
    apply sMax_eq_of
    · intro X hX; rw [det_neg_right, neg_le_neg_iff]; exact hmin' X hX
    · exact ⟨A, hA, by rw [det_neg_right]⟩
  have hedge' : IsEdgeNormal W (-Γ') := by
    refine ⟨primitive_neg.mpr hprim', A, hA, C, hC, hCA.symm, ?_, ?_⟩
    · rw [hsneg, det_neg_right]
    · rw [hsneg, det_neg_right, hCdet]
  refine ⟨{ Γ := Γ, A := A, B := B, d := det A E - det B E, k := k, a := a, ℓ := ℓ, b := b,
            Γ' := Γ', negClosed := hn, spans := hsp, maxEdge := hΓ, A_mem := hA,
            B_mem := hB, A_max := hAN, B_max := hBN, seg := ?_, A_sub_B := ?_,
            d_pos := hdpos, k_pos := hk, a_prim := ha, A_eq := hAa, ℓ_pos := hℓ,
            b_prim := hb, B_eq := hBb, Γ'_prim := hprim', Γ'_min := hmin',
            Γ'_two := ⟨C, hC, hCA, hCdet⟩, B_gt := ?_, sMax_neg_Γ' := hsneg,
            sMax_neg_Γ'_le := hΓ.2 _ hedge' }, rfl⟩
  · intro X hX hXN
    exact ⟨det A E - det X E, by linarith [hAmax' X hX hXN], by linarith [hBmin' X hX hXN],
      hline X hX hXN⟩
  · conv_lhs => rw [hBA]
    abel
  · rw [hBA, det_sub_left, det_smul_left]
    nlinarith [mul_neg_of_pos_of_neg hdpos hΓΓ']

/-- 只要 `W = -W` 且含两个线性无关向量，就有 `EdgeSetup W`。 -/
theorem nonempty {W : Finset (ℤ × ℤ)} (hn : NegClosed W) (hsp : Spans W) :
    Nonempty (EdgeSetup W) := by
  obtain ⟨Γ, hΓ⟩ := exists_isMaxEdgeNormal hn hsp
  obtain ⟨S, -⟩ := exists_of_max hn hsp hΓ
  exact ⟨S⟩

variable {W : Finset (ℤ × ℤ)} (S : EdgeSetup W)

lemma Γ_prim : Primitive S.Γ := S.maxEdge.1.1

lemma Γ_ne_zero : S.Γ ≠ 0 := S.Γ_prim.ne_zero

/-- `N = sMax W Γ > 0`。 -/
lemma N_pos : 0 < sMax W S.Γ := sMax_pos S.negClosed S.spans S.Γ_ne_zero

lemma k_eq_gcd : S.k = (Int.gcd S.A.1 S.A.2 : ℤ) := by
  rw [S.A_eq, gcd_smul_primitive S.k_pos.le S.a_prim]

lemma ℓ_eq_gcd : S.ℓ = (Int.gcd S.B.1 S.B.2 : ℤ) := by
  rw [S.B_eq, gcd_smul_primitive S.ℓ_pos.le S.b_prim]

lemma B_eq_A_sub : S.B = S.A - S.d • S.Γ := by
  rw [← S.A_sub_B]; abel

lemma negΓ'_edge : IsEdgeNormal W (-S.Γ') := by
  obtain ⟨C, hC, hCA, hCd⟩ := S.Γ'_two
  refine ⟨primitive_neg.mpr S.Γ'_prim, S.A, S.A_mem, C, hC, hCA.symm, ?_, ?_⟩
  · rw [S.sMax_neg_Γ', det_neg_right]
  · rw [S.sMax_neg_Γ', det_neg_right, hCd]

/-- `δ = det Γ' Γ > 0`。 -/
lemma δ_pos : 0 < det S.Γ' S.Γ := by
  have h := S.B_gt
  rw [S.B_eq_A_sub, det_sub_left, det_smul_left, det_comm S.Γ' S.Γ] at h
  nlinarith [S.d_pos]

/-- `det A Γ' < 0`（即 `k q > 0`）。 -/
lemma det_A_Γ'_neg : det S.A S.Γ' < 0 := by
  have := sMax_pos S.negClosed S.spans (neg_ne_zero.mpr S.Γ'_prim.ne_zero)
  rw [S.sMax_neg_Γ'] at this
  linarith

/-- `ρ(Γ') = -det A Γ' ≤ N`。 -/
lemma neg_det_A_Γ'_le : -det S.A S.Γ' ≤ sMax W S.Γ := by
  have := S.sMax_neg_Γ'_le; rwa [S.sMax_neg_Γ'] at this

/-! ### 端点的唯一性 -/

lemma A_unique {A' : ℤ × ℤ} (hA' : A' ∈ W) (hmax : det A' S.Γ = sMax W S.Γ)
    (hext : ∀ X ∈ W, det X S.Γ = sMax W S.Γ → ∃ t : ℤ, 0 ≤ t ∧ X = A' - t • S.Γ) :
    A' = S.A := by
  obtain ⟨t₁, ht₁, -, h₁⟩ := S.seg A' hA' hmax
  obtain ⟨t₂, ht₂, h₂⟩ := hext S.A S.A_mem S.A_max
  have e1 : t₁ • S.Γ = S.A - A' := by rw [h₁]; abel
  have e2 : t₂ • S.Γ = A' - S.A := by rw [h₂]; abel
  have e : (t₁ + t₂) • S.Γ = 0 := by rw [add_smul, e1, e2]; abel
  have h0 := eq_zero_of_smul_eq_zero S.Γ_ne_zero e
  have ht : t₁ = 0 := by linarith
  rw [h₁, ht, zero_smul, sub_zero]

lemma B_unique {B' : ℤ × ℤ} (hB' : B' ∈ W) (hmax : det B' S.Γ = sMax W S.Γ)
    (hext : ∀ X ∈ W, det X S.Γ = sMax W S.Γ → ∃ t : ℤ, 0 ≤ t ∧ X = B' + t • S.Γ) :
    B' = S.B := by
  obtain ⟨t₁, -, ht₁, h₁⟩ := S.seg B' hB' hmax
  obtain ⟨t₂, ht₂, h₂⟩ := hext S.B S.B_mem S.B_max
  have hB := S.B_eq_A_sub
  have e1 : S.d • S.Γ = S.A - S.B := by rw [hB]; abel
  have e2 : t₁ • S.Γ = S.A - B' := by rw [h₁]; abel
  have e3 : t₂ • S.Γ = S.B - B' := by rw [h₂]; abel
  have e : (S.d - t₁ + t₂) • S.Γ = 0 := by
    rw [add_smul, sub_smul, e1, e2, e3]; abel
  have h0 := eq_zero_of_smul_eq_zero S.Γ_ne_zero e
  have ht : t₂ = 0 := by linarith
  rw [h₂, ht, zero_smul, add_zero]

/-! ### 第 1 条的坐标形式（`a = (1,0)`） -/

lemma A_coords (ha : S.a = (1, 0)) : S.A = (S.k, 0) := by
  rw [S.A_eq, ha]; ext <;> simp

/-- 在 `a = (1,0)` 的坐标下写 `Γ = (s₀, r)`、`Γ' = (p, -q)`：`A = (k, 0)`，`N = k r`，
`r > 0`，`q > 0`，`δ = det Γ' Γ = p r + q s₀ > 0`，`k q ≤ N`。 -/
theorem coords (ha : S.a = (1, 0)) {s₀ r p q : ℤ} (hΓ : S.Γ = (s₀, r))
    (hΓ' : S.Γ' = (p, -q)) :
    S.A = (S.k, 0) ∧ sMax W S.Γ = S.k * r ∧ 0 < r ∧ 0 < q ∧
      det S.Γ' S.Γ = p * r + q * s₀ ∧ 0 < p * r + q * s₀ ∧ S.k * q ≤ sMax W S.Γ := by
  have hA := S.A_coords ha
  have hN : sMax W S.Γ = S.k * r := by
    rw [← S.A_max, hA, hΓ]; simp [det]
  have hδ : det S.Γ' S.Γ = p * r + q * s₀ := by
    rw [hΓ, hΓ']; simp only [det]; ring
  have hAΓ' : det S.A S.Γ' = -(S.k * q) := by
    rw [hA, hΓ']; simp only [det]; ring
  have hkq : S.k * q ≤ sMax W S.Γ := by
    have := S.neg_det_A_Γ'_le; rw [hAΓ'] at this; linarith
  have hq : 0 < q := by
    have := S.det_A_Γ'_neg; rw [hAΓ'] at this; nlinarith [S.k_pos]
  have hr : 0 < r := by
    have := S.N_pos; rw [hN] at this; nlinarith [S.k_pos]
  have hδpos : 0 < p * r + q * s₀ := by rw [← hδ]; exact S.δ_pos
  exact ⟨hA, hN, hr, hq, hδ, hδpos, hkq⟩

/-! ### 第 2 条：横向平移 `T` -/

/-- 若 `det T Γ = 1`，记 `σ = det A T`，则 `A = N • T - σ • Γ`。 -/
theorem A_eq_T {T : ℤ × ℤ} (hT : det T S.Γ = 1) :
    S.A = sMax W S.Γ • T - det S.A T • S.Γ := by
  conv_lhs => rw [decomp hT S.A]
  rw [S.A_max, det_comm S.A T, neg_smul, sub_eq_add_neg]

/-- 若 `det T Γ = 1`，记 `σ = det A T`，则 `B = N • T - (σ + d) • Γ`。 -/
theorem B_eq_T {T : ℤ × ℤ} (hT : det T S.Γ = 1) :
    S.B = sMax W S.Γ • T - (det S.A T + S.d) • S.Γ := by
  conv_lhs => rw [S.B_eq_A_sub]
  conv_lhs => rw [S.A_eq_T hT]
  rw [add_smul]
  abel

/-- 存在 `T`，`det T Γ = 1` 且 `0 ≤ σ = det A T < N`。 -/
theorem exists_T : ∃ T, det T S.Γ = 1 ∧ 0 ≤ det S.A T ∧ det S.A T < sMax W S.Γ := by
  obtain ⟨E, hE⟩ := exists_det_eq_one S.Γ_prim
  have hN := S.N_pos
  have h1 : det E S.Γ = -1 := by rw [det_comm S.Γ E, hE]
  have key : det S.A (-E - (det S.A (-E) / sMax W S.Γ) • S.Γ) =
      det S.A (-E) % sMax W S.Γ := by
    rw [det_sub_right, det_smul_right, S.A_max, Int.emod_def]; ring
  refine ⟨-E - (det S.A (-E) / sMax W S.Γ) • S.Γ, ?_, ?_, ?_⟩
  · rw [det_sub_left, det_neg_left, det_smul_left, det_self, mul_zero, sub_zero, h1, neg_neg]
  · rw [key]; exact Int.emod_nonneg _ hN.ne'
  · rw [key]; exact Int.emod_lt_of_pos _ hN

/-- 坐标下 `σ = det A (u, v) = k v`。 -/
lemma σ_coords (ha : S.a = (1, 0)) (u v : ℤ) : det S.A (u, v) = S.k * v := by
  rw [S.A_coords ha]; simp [det]

/-- 坐标下：存在 `T = (u, v)`，`det T Γ = 1`，`0 ≤ v < r`。 -/
theorem exists_T_coords (ha : S.a = (1, 0)) {s₀ r : ℤ} (hΓ : S.Γ = (s₀, r)) :
    ∃ u v : ℤ, det (u, v) S.Γ = 1 ∧ 0 ≤ v ∧ v < r := by
  obtain ⟨T, hT, h0, hlt⟩ := S.exists_T
  have hN : sMax W S.Γ = S.k * r := by
    rw [← S.A_max, S.A_coords ha, hΓ]; simp [det]
  have hσ := S.σ_coords ha T.1 T.2
  have hk := S.k_pos
  refine ⟨T.1, T.2, hT, ?_, ?_⟩
  · rw [hσ] at h0; nlinarith
  · rw [hσ, hN] at hlt; nlinarith

/-- 坐标下的第 2 条：`det (u,v) Γ = 1` 时，`σ = k v`，
`A = N • (u,v) - σ • Γ`，`B = N • (u,v) - (σ + d) • Γ`。 -/
theorem AB_coords (ha : S.a = (1, 0)) {u v : ℤ} (hT : det (u, v) S.Γ = 1) :
    S.A = sMax W S.Γ • (u, v) - (S.k * v) • S.Γ ∧
      S.B = sMax W S.Γ • (u, v) - (S.k * v + S.d) • S.Γ := by
  have h := S.σ_coords ha u v
  constructor
  · rw [← h]; exact S.A_eq_T hT
  · rw [← h]; exact S.B_eq_T hT

/-! ### 第 4 条：`k = gcd N σ`，`ℓ = gcd N (σ + d)` -/

theorem k_eq_gcd_σ {T : ℤ × ℤ} (hT : det T S.Γ = 1) :
    S.k = (Int.gcd (sMax W S.Γ) (det S.A T) : ℤ) := by
  rw [S.k_eq_gcd, gcd_eq_gcd_det hT S.A, S.A_max, det_comm S.A T, Int.gcd_neg]

theorem ℓ_eq_gcd_σ {T : ℤ × ℤ} (hT : det T S.Γ = 1) :
    S.ℓ = (Int.gcd (sMax W S.Γ) (det S.A T + S.d) : ℤ) := by
  rw [S.ℓ_eq_gcd, gcd_eq_gcd_det hT S.B, S.B_max, S.B_eq_A_sub, det_sub_right,
    det_smul_right, hT, mul_one, det_comm S.A T,
    show -det S.A T - S.d = -(det S.A T + S.d) by ring, Int.gcd_neg]

end EdgeSetup

/-! ## 第 3 条：`(2) ⇒ (4)` -/

/-- PROOF.md 3.3 的 `(2) ⇒ (4)`：`N = k r`，`r ≥ 2`，`k > 0`，`q > 0`，
`δ = p r + q s₀ > 0`，`k q ≤ N`（不需要 `q > 0`），整数 `a₀ ≥ 0` 满足 `a₀ δ ≤ k q`，则 `a₀ ≤ N - k`。 -/
theorem a0_le_N_sub_k {N k r p q s₀ a₀ : ℤ} (hN : N = k * r) (hk : 0 < k)
    (hδ : 0 < p * r + q * s₀) (hkq : k * q ≤ N) (hr : 2 ≤ r) (ha₀ : 0 ≤ a₀)
    (h : a₀ * (p * r + q * s₀) ≤ k * q) : a₀ ≤ N - k := by
  subst hN
  rcases (show p * r + q * s₀ = 1 ∨ 2 ≤ p * r + q * s₀ by omega) with h1 | h2
  · have hqr : q ≤ r := by nlinarith
    have hqr' : q ≠ r := by
      rintro rfl
      have e : q * (p + s₀) = 1 := by linear_combination h1
      rcases Int.eq_one_or_neg_one_of_mul_eq_one e with e1 | e1 <;> omega
    have hq1 : q ≤ r - 1 := by omega
    rw [h1, mul_one] at h
    nlinarith
  · nlinarith [mul_nonneg ha₀ (by linarith : (0:ℤ) ≤ p * r + q * s₀ - 2),
      mul_nonneg hk.le (by linarith : (0:ℤ) ≤ r - 2)]

/-- `EdgeSetup` 形式的第 3 条（坐标 `a = (1,0)`，`Γ = (s₀, r)`，`Γ' = (p, -q)`）。 -/
theorem EdgeSetup.a0_le {W : Finset (ℤ × ℤ)} (S : EdgeSetup W) (ha : S.a = (1, 0))
    {s₀ r p q : ℤ} (hΓ : S.Γ = (s₀, r)) (hΓ' : S.Γ' = (p, -q)) (hr : 2 ≤ r) {a₀ : ℤ}
    (ha₀ : 0 ≤ a₀) (h : a₀ * det S.Γ' S.Γ ≤ S.k * q) : a₀ ≤ sMax W S.Γ - S.k := by
  obtain ⟨-, hN, -, -, hδ, hδpos, hkq⟩ := S.coords ha hΓ hΓ'
  rw [hδ] at h
  exact a0_le_N_sub_k hN S.k_pos hδpos hkq hr ha₀ h

/-! ## 第 4 条：整数部分 -/

theorem gcd_coprime_succ (N σ : ℤ) :
    IsCoprime (Int.gcd N σ : ℤ) (Int.gcd N (σ + 1) : ℤ) := by
  rw [Int.isCoprime_iff_gcd_eq_one]
  have h1 : (Int.gcd (Int.gcd N σ : ℤ) (Int.gcd N (σ + 1) : ℤ) : ℤ) ∣ σ :=
    (Int.gcd_dvd_left _ _).trans (Int.gcd_dvd_right N σ)
  have h2 : (Int.gcd (Int.gcd N σ : ℤ) (Int.gcd N (σ + 1) : ℤ) : ℤ) ∣ σ + 1 :=
    (Int.gcd_dvd_right _ _).trans (Int.gcd_dvd_right N (σ + 1))
  have h3 : (Int.gcd (Int.gcd N σ : ℤ) (Int.gcd N (σ + 1) : ℤ) : ℤ) ∣ 1 := by
    have := dvd_sub h2 h1
    rwa [add_sub_cancel_left] at this
  have h4 : Int.gcd (Int.gcd N σ : ℤ) (Int.gcd N (σ + 1) : ℤ) ∣ 1 := by exact_mod_cast h3
  exact Nat.dvd_one.mp h4

theorem gcd_mul_gcd_dvd (N σ : ℤ) : (Int.gcd N σ : ℤ) * Int.gcd N (σ + 1) ∣ N :=
  (gcd_coprime_succ N σ).mul_dvd (Int.gcd_dvd_left N σ) (Int.gcd_dvd_left N (σ + 1))

/-- `k, ℓ ≥ 2`、`k ℓ ∣ N`、`N > 0` 时 `N ≥ k ℓ ≥ 2 (m + n)`，`m = k - 1`，`n = ℓ - 1`。 -/
theorem le_and_two_mul_le {N k ℓ : ℤ} (hN : 0 < N) (hk : 2 ≤ k) (hℓ : 2 ≤ ℓ)
    (h : k * ℓ ∣ N) : k * ℓ ≤ N ∧ 2 * ((k - 1) + (ℓ - 1)) ≤ k * ℓ :=
  ⟨Int.le_of_dvd hN h, by nlinarith⟩

/-- 换端时 `σ ↦ N - σ - 1`，`k`、`ℓ` 互换。 -/
theorem gcd_swap (N σ : ℤ) :
    Int.gcd N (N - σ - 1) = Int.gcd N (σ + 1) ∧ Int.gcd N (N - σ - 1 + 1) = Int.gcd N σ := by
  constructor
  · rw [show N - σ - 1 = N - (σ + 1) by ring, Int.gcd_self_sub_right]
  · rw [show N - σ - 1 + 1 = N - σ by ring, Int.gcd_self_sub_right]

/-- PROOF.md (6)：`0 ≤ σ < N`，`k = gcd N σ ≥ 2`，`ℓ = gcd N (σ+1) ≥ 2`。
两端中可选一端，使 `N - σ ≥ k + ℓ - 1` 且 `σ ≥ k`（另一端的 `σ' = N - σ - 1`，
重数为 `ℓ`，对应地 `N - σ' ≥ ℓ + k - 1` 且 `σ' ≥ ℓ`）。 -/
theorem choose_end_int {N σ : ℤ} (hσ : 0 ≤ σ) (hσN : σ < N)
    (hk : 2 ≤ (Int.gcd N σ : ℤ)) (hℓ : 2 ≤ (Int.gcd N (σ + 1) : ℤ)) :
    ((Int.gcd N σ : ℤ) + Int.gcd N (σ + 1) - 1 ≤ N - σ ∧ (Int.gcd N σ : ℤ) ≤ σ) ∨
      ((Int.gcd N (σ + 1) : ℤ) + Int.gcd N σ - 1 ≤ N - (N - σ - 1) ∧
        (Int.gcd N (σ + 1) : ℤ) ≤ N - σ - 1) := by
  have hN : 0 < N := by omega
  have hkl : (Int.gcd N σ : ℤ) * Int.gcd N (σ + 1) ≤ N :=
    Int.le_of_dvd hN (gcd_mul_gcd_dvd N σ)
  have hprod : 2 * ((Int.gcd N σ : ℤ) + Int.gcd N (σ + 1)) - 4 ≤
      (Int.gcd N σ : ℤ) * Int.gcd N (σ + 1) := by nlinarith
  have hσk : (Int.gcd N σ : ℤ) ≤ σ := by
    have hdvd : (Int.gcd N σ : ℤ) ∣ σ := Int.gcd_dvd_right N σ
    rcases hσ.lt_or_eq with h | h
    · exact Int.le_of_dvd h hdvd
    · exfalso
      subst h
      have : Int.gcd N (0 + 1) = 1 := by simp
      rw [this] at hℓ
      norm_num at hℓ
  have hσℓ : (Int.gcd N (σ + 1) : ℤ) ≤ N - σ - 1 := by
    have hdvd : (Int.gcd N (σ + 1) : ℤ) ∣ N - σ - 1 := by
      rw [show N - σ - 1 = N - (σ + 1) by ring]
      exact dvd_sub (Int.gcd_dvd_left N (σ + 1)) (Int.gcd_dvd_right N (σ + 1))
    rcases (show 0 < N - σ - 1 ∨ N - σ - 1 = 0 by omega) with h | h
    · exact Int.le_of_dvd h hdvd
    · exfalso
      have h1 : (Int.gcd N σ : ℤ) ∣ N - σ :=
        dvd_sub (Int.gcd_dvd_left N σ) (Int.gcd_dvd_right N σ)
      rw [show N - σ = 1 by omega] at h1
      have := Int.le_of_dvd one_pos h1
      omega
  by_cases h1 : (Int.gcd N σ : ℤ) + Int.gcd N (σ + 1) - 1 ≤ N - σ
  · exact Or.inl ⟨h1, hσk⟩
  · push Not at h1
    exact Or.inr ⟨by linarith, hσℓ⟩

/-- PROOF.md 第 6 节开头：`k = gcd N σ = N`、`ℓ = gcd N (σ + d) = N ≥ 2`、`0 ≤ σ < N`、
`d > 0`，则 `σ = 0`，`N ∣ d`，`d ≥ 2`。 -/
theorem sigma_zero_of_gcd_eq {N σ d : ℤ} (hN : 2 ≤ N) (hσ : 0 ≤ σ) (hσN : σ < N)
    (hd : 0 < d) (hk : (Int.gcd N σ : ℤ) = N) (hℓ : (Int.gcd N (σ + d) : ℤ) = N) :
    σ = 0 ∧ N ∣ d ∧ 2 ≤ d := by
  have h1 : N ∣ σ := by
    have := Int.gcd_dvd_right N σ
    rwa [hk] at this
  have hσ0 : σ = 0 := Int.eq_zero_of_dvd_of_nonneg_of_lt hσ hσN h1
  have h2 : N ∣ σ + d := by
    have := Int.gcd_dvd_right N (σ + d)
    rwa [hℓ] at this
  rw [hσ0, zero_add] at h2
  exact ⟨hσ0, h2, le_trans hN (Int.le_of_dvd hd h2)⟩

namespace EdgeSetup

variable {W : Finset (ℤ × ℤ)} (S : EdgeSetup W)

/-- `d = 1` 时：`k = gcd N σ`，`ℓ = gcd N (σ+1)`，二者互素，`k ℓ ∣ N`。 -/
theorem d_one (hd : S.d = 1) {T : ℤ × ℤ} (hT : det T S.Γ = 1) :
    S.k = (Int.gcd (sMax W S.Γ) (det S.A T) : ℤ) ∧
      S.ℓ = (Int.gcd (sMax W S.Γ) (det S.A T + 1) : ℤ) ∧
      IsCoprime S.k S.ℓ ∧ S.k * S.ℓ ∣ sMax W S.Γ := by
  have hk := S.k_eq_gcd_σ hT
  have hℓ := S.ℓ_eq_gcd_σ hT
  rw [hd] at hℓ
  refine ⟨hk, hℓ, ?_, ?_⟩
  · rw [hk, hℓ]; exact gcd_coprime_succ _ _
  · rw [hk, hℓ]; exact gcd_mul_gcd_dvd _ _

/-- `d = 1`、`k, ℓ ≥ 2` 时 `N ≥ k ℓ ≥ 2 (m + n)`。 -/
theorem d_one_bound (hd : S.d = 1) (hk : 2 ≤ S.k) (hℓ : 2 ≤ S.ℓ) :
    S.k * S.ℓ ≤ sMax W S.Γ ∧ 2 * ((S.k - 1) + (S.ℓ - 1)) ≤ S.k * S.ℓ := by
  obtain ⟨T, hT, -, -⟩ := S.exists_T
  exact le_and_two_mul_le S.N_pos hk hℓ (S.d_one hd hT).2.2.2

/-- 第 6 节开头：`k = ℓ = N ≥ 2` 时 `σ = 0`，`N ∣ d`，`d ≥ 2`。 -/
theorem sigma_zero (hk : S.k = sMax W S.Γ) (hℓ : S.ℓ = sMax W S.Γ) (hN : 2 ≤ sMax W S.Γ)
    {T : ℤ × ℤ} (hT : det T S.Γ = 1) (hσ0 : 0 ≤ det S.A T) (hσN : det S.A T < sMax W S.Γ) :
    det S.A T = 0 ∧ sMax W S.Γ ∣ S.d ∧ 2 ≤ S.d :=
  sigma_zero_of_gcd_eq hN hσ0 hσN S.d_pos ((S.k_eq_gcd_σ hT).symm.trans hk)
    ((S.ℓ_eq_gcd_σ hT).symm.trans hℓ)

end EdgeSetup

/-! ## 保持 `det` 的坐标变换下的搬运 -/

namespace DetEquiv

variable (φ : DetEquiv)

lemma sMax_image (W : Finset (ℤ × ℤ)) (Γ : ℤ × ℤ) :
    sMax (W.image φ.e) (φ.e Γ) = sMax W Γ := by
  classical
  rcases W.eq_empty_or_nonempty with rfl | hW
  · simp [sMax]
  · apply sMax_eq_of
    · intro X' hX'
      obtain ⟨X, hX, rfl⟩ := Finset.mem_image.mp hX'
      rw [φ.det_map]; exact le_sMax hX Γ
    · obtain ⟨X, hX, hXe⟩ := exists_eq_sMax hW Γ
      exact ⟨φ.e X, Finset.mem_image_of_mem _ hX, by rw [φ.det_map, hXe]⟩

lemma isEdgeNormal_image {W : Finset (ℤ × ℤ)} {Γ : ℤ × ℤ} :
    IsEdgeNormal (W.image φ.e) (φ.e Γ) ↔ IsEdgeNormal W Γ := by
  unfold IsEdgeNormal
  rw [φ.primitive_iff, φ.sMax_image]
  constructor
  · rintro ⟨hp, X', hX', Y', hY', hne, hX'm, hY'm⟩
    obtain ⟨X, hX, rfl⟩ := Finset.mem_image.mp hX'
    obtain ⟨Y, hY, rfl⟩ := Finset.mem_image.mp hY'
    rw [φ.det_map] at hX'm hY'm
    exact ⟨hp, X, hX, Y, hY, fun h => hne (by rw [h]), hX'm, hY'm⟩
  · rintro ⟨hp, X, hX, Y, hY, hne, hXm, hYm⟩
    exact ⟨hp, φ.e X, Finset.mem_image_of_mem _ hX, φ.e Y, Finset.mem_image_of_mem _ hY,
      fun h => hne (φ.e.injective h), by rw [φ.det_map, hXm], by rw [φ.det_map, hYm]⟩

lemma isMaxEdgeNormal_image {W : Finset (ℤ × ℤ)} {Γ : ℤ × ℤ} (h : IsMaxEdgeNormal W Γ) :
    IsMaxEdgeNormal (W.image φ.e) (φ.e Γ) := by
  refine ⟨φ.isEdgeNormal_image.mpr h.1, fun Δ hΔ => ?_⟩
  obtain ⟨Δ₀, rfl⟩ : ∃ Δ₀, Δ = φ.e Δ₀ := ⟨φ.e.symm Δ, (φ.e.apply_symm_apply Δ).symm⟩
  rw [φ.sMax_image, φ.sMax_image]
  exact h.2 _ (φ.isEdgeNormal_image.mp hΔ)

lemma negClosed_image {W : Finset (ℤ × ℤ)} (h : NegClosed W) : NegClosed (W.image φ.e) := by
  intro X' hX'
  obtain ⟨X, hX, rfl⟩ := Finset.mem_image.mp hX'
  rw [show -φ.e X = φ.e (-X) from (map_neg φ.e X).symm]
  exact Finset.mem_image_of_mem _ (h X hX)

lemma spans_image {W : Finset (ℤ × ℤ)} (h : Spans W) : Spans (W.image φ.e) := by
  obtain ⟨X, hX, Y, hY, hXY⟩ := h
  exact ⟨φ.e X, Finset.mem_image_of_mem _ hX, φ.e Y, Finset.mem_image_of_mem _ hY,
    by rwa [φ.det_map]⟩

end DetEquiv

/-- 把一套 `EdgeSetup` 用保持 `det` 的坐标变换 `φ` 搬过去。 -/
def EdgeSetup.map {W : Finset (ℤ × ℤ)} (S : EdgeSetup W) (φ : DetEquiv) :
    EdgeSetup (W.image φ.e) where
  Γ := φ.e S.Γ
  A := φ.e S.A
  B := φ.e S.B
  d := S.d
  k := S.k
  a := φ.e S.a
  ℓ := S.ℓ
  b := φ.e S.b
  Γ' := φ.e S.Γ'
  negClosed := φ.negClosed_image S.negClosed
  spans := φ.spans_image S.spans
  maxEdge := φ.isMaxEdgeNormal_image S.maxEdge
  A_mem := Finset.mem_image_of_mem _ S.A_mem
  B_mem := Finset.mem_image_of_mem _ S.B_mem
  A_max := by rw [φ.det_map, φ.sMax_image, S.A_max]
  B_max := by rw [φ.det_map, φ.sMax_image, S.B_max]
  seg := by
    intro X' hX' hX'm
    obtain ⟨X, hX, rfl⟩ := Finset.mem_image.mp hX'
    rw [φ.det_map, φ.sMax_image] at hX'm
    obtain ⟨t, ht0, htd, hXt⟩ := S.seg X hX hX'm
    exact ⟨t, ht0, htd, by rw [hXt, map_sub, map_zsmul]⟩
  A_sub_B := by rw [← map_sub, S.A_sub_B, map_zsmul]
  d_pos := S.d_pos
  k_pos := S.k_pos
  a_prim := (φ.primitive_iff _).mpr S.a_prim
  A_eq := by rw [S.A_eq, map_zsmul]
  ℓ_pos := S.ℓ_pos
  b_prim := (φ.primitive_iff _).mpr S.b_prim
  B_eq := by rw [S.B_eq, map_zsmul]
  Γ'_prim := (φ.primitive_iff _).mpr S.Γ'_prim
  Γ'_min := by
    intro X' hX'
    obtain ⟨X, hX, rfl⟩ := Finset.mem_image.mp hX'
    rw [φ.det_map, φ.det_map]; exact S.Γ'_min X hX
  Γ'_two := by
    obtain ⟨C, hC, hCA, hCd⟩ := S.Γ'_two
    exact ⟨φ.e C, Finset.mem_image_of_mem _ hC, fun h => hCA (φ.e.injective h),
      by rw [φ.det_map, φ.det_map, hCd]⟩
  B_gt := by rw [φ.det_map, φ.det_map]; exact S.B_gt
  sMax_neg_Γ' := by
    rw [show -φ.e S.Γ' = φ.e (-S.Γ') from (map_neg φ.e S.Γ').symm, φ.sMax_image,
      S.sMax_neg_Γ', φ.det_map]
  sMax_neg_Γ'_le := by
    rw [show -φ.e S.Γ' = φ.e (-S.Γ') from (map_neg φ.e S.Γ').symm, φ.sMax_image,
      φ.sMax_image]
    exact S.sMax_neg_Γ'_le

/-- 每套 `EdgeSetup` 都可以换到 `a = (1,0)` 的坐标。 -/
theorem EdgeSetup.normalize {W : Finset (ℤ × ℤ)} (S : EdgeSetup W) :
    ∃ φ : DetEquiv, (S.map φ).a = (1, 0) :=
  exists_detEquiv_primitive S.a_prim

/-- 只要 `W = -W` 且含两个线性无关向量，就有一个坐标变换 `φ` 和像集上的一套
`EdgeSetup`，其 `a = (1,0)`。 -/
theorem exists_normalized {W : Finset (ℤ × ℤ)} (hn : NegClosed W) (hsp : Spans W) :
    ∃ φ : DetEquiv, ∃ S : EdgeSetup (W.image φ.e), S.a = (1, 0) := by
  obtain ⟨S⟩ := EdgeSetup.nonempty hn hsp
  obtain ⟨φ, hφ⟩ := S.normalize
  exact ⟨φ, S.map φ, hφ⟩

/-! ## 镜像与换端（PROOF.md 3.1 “反转坐标取向并把 Γ 换成 -Γ 时，可以交换 A,B”，5.1） -/

/-- 镜像 `(x, y) ↦ (x, -y)`，反转 `det` 的符号。 -/
def mirror : (ℤ × ℤ) ≃+ (ℤ × ℤ) where
  toFun X := (X.1, -X.2)
  invFun X := (X.1, -X.2)
  left_inv X := by simp
  right_inv X := by simp
  map_add' X Y := by ext <;> simp only [Prod.fst_add, Prod.snd_add]; ring

@[simp] lemma mirror_apply (X : ℤ × ℤ) : mirror X = (X.1, -X.2) := rfl

lemma det_mirror (x y : ℤ × ℤ) : det (mirror x) (mirror y) = -det x y := by
  simp only [mirror_apply, det]; ring

lemma det_mirror_neg (x y : ℤ × ℤ) : det (mirror x) (mirror (-y)) = det x y := by
  rw [det_mirror, det_neg_right, neg_neg]

lemma primitive_mirror (x : ℤ × ℤ) : Primitive (mirror x) ↔ Primitive x := by
  simp only [Primitive, mirror_apply, Int.gcd_neg]

lemma sMax_mirror (W : Finset (ℤ × ℤ)) (Δ : ℤ × ℤ) :
    sMax (W.image mirror) (mirror (-Δ)) = sMax W Δ := by
  classical
  rcases W.eq_empty_or_nonempty with rfl | hW
  · simp [sMax]
  · apply sMax_eq_of
    · intro X' hX'
      obtain ⟨X, hX, rfl⟩ := Finset.mem_image.mp hX'
      rw [det_mirror_neg]; exact le_sMax hX Δ
    · obtain ⟨X, hX, hXe⟩ := exists_eq_sMax hW Δ
      exact ⟨mirror X, Finset.mem_image_of_mem _ hX, by rw [det_mirror_neg, hXe]⟩

lemma isEdgeNormal_mirror {W : Finset (ℤ × ℤ)} {Δ : ℤ × ℤ} :
    IsEdgeNormal (W.image mirror) (mirror (-Δ)) ↔ IsEdgeNormal W Δ := by
  unfold IsEdgeNormal
  rw [primitive_mirror, primitive_neg, sMax_mirror]
  constructor
  · rintro ⟨hp, X', hX', Y', hY', hne, hX'm, hY'm⟩
    obtain ⟨X, hX, rfl⟩ := Finset.mem_image.mp hX'
    obtain ⟨Y, hY, rfl⟩ := Finset.mem_image.mp hY'
    rw [det_mirror_neg] at hX'm hY'm
    exact ⟨hp, X, hX, Y, hY, fun h => hne (by rw [h]), hX'm, hY'm⟩
  · rintro ⟨hp, X, hX, Y, hY, hne, hXm, hYm⟩
    exact ⟨hp, mirror X, Finset.mem_image_of_mem _ hX, mirror Y,
      Finset.mem_image_of_mem _ hY, fun h => hne (mirror.injective h),
      by rw [det_mirror_neg, hXm], by rw [det_mirror_neg, hYm]⟩

lemma isMaxEdgeNormal_mirror {W : Finset (ℤ × ℤ)} {Δ : ℤ × ℤ} (h : IsMaxEdgeNormal W Δ) :
    IsMaxEdgeNormal (W.image mirror) (mirror (-Δ)) := by
  refine ⟨isEdgeNormal_mirror.mpr h.1, fun Δ' hΔ' => ?_⟩
  obtain ⟨Δ₀, rfl⟩ : ∃ Δ₀, Δ' = mirror (-Δ₀) :=
    ⟨-mirror Δ', by rw [neg_neg]; exact (mirror.apply_symm_apply Δ').symm⟩
  rw [sMax_mirror, sMax_mirror]
  exact h.2 _ (isEdgeNormal_mirror.mp hΔ')

lemma negClosed_mirror {W : Finset (ℤ × ℤ)} (h : NegClosed W) :
    NegClosed (W.image mirror) := by
  intro X' hX'
  obtain ⟨X, hX, rfl⟩ := Finset.mem_image.mp hX'
  rw [show -mirror X = mirror (-X) from (map_neg mirror X).symm]
  exact Finset.mem_image_of_mem _ (h X hX)

lemma spans_mirror {W : Finset (ℤ × ℤ)} (h : Spans W) : Spans (W.image mirror) := by
  obtain ⟨X, hX, Y, hY, hXY⟩ := h
  exact ⟨mirror X, Finset.mem_image_of_mem _ hX, mirror Y, Finset.mem_image_of_mem _ hY,
    by rw [det_mirror]; exact neg_ne_zero.mpr hXY⟩

namespace EdgeSetup

variable {W : Finset (ℤ × ℤ)} (S : EdgeSetup W)

/-- 换端：在镜像后的 `W` 上，以 `mirror (-Γ)` 为所选边法向，两端对换，`d` 不变，
`k`、`ℓ` 对换。 -/
theorem swap : ∃ S' : EdgeSetup (W.image mirror), S'.Γ = mirror (-S.Γ) ∧
    S'.A = mirror S.B ∧ S'.B = mirror S.A ∧ S'.d = S.d ∧ S'.k = S.ℓ ∧ S'.ℓ = S.k := by
  classical
  obtain ⟨S', hS'⟩ := exists_of_max (negClosed_mirror S.negClosed) (spans_mirror S.spans)
    (isMaxEdgeNormal_mirror S.maxEdge)
  have hA' : S'.A = mirror S.B := by
    symm
    apply S'.A_unique (Finset.mem_image_of_mem _ S.B_mem)
    · rw [hS', det_mirror_neg, sMax_mirror, S.B_max]
    · intro X' hX' hX'm
      obtain ⟨X, hX, rfl⟩ := Finset.mem_image.mp hX'
      rw [hS', det_mirror_neg, sMax_mirror] at hX'm
      obtain ⟨t, ht0, htd, hXt⟩ := S.seg X hX hX'm
      refine ⟨S.d - t, by linarith, ?_⟩
      rw [hS', hXt, show S.A = S.B + S.d • S.Γ by rw [S.B_eq_A_sub]; abel]
      simp only [map_add, map_sub, map_neg, map_zsmul, sub_smul, smul_neg]
      abel
  have hB' : S'.B = mirror S.A := by
    symm
    apply S'.B_unique (Finset.mem_image_of_mem _ S.A_mem)
    · rw [hS', det_mirror_neg, sMax_mirror, S.A_max]
    · intro X' hX' hX'm
      obtain ⟨X, hX, rfl⟩ := Finset.mem_image.mp hX'
      rw [hS', det_mirror_neg, sMax_mirror] at hX'm
      obtain ⟨t, ht0, -, hXt⟩ := S.seg X hX hX'm
      refine ⟨t, ht0, ?_⟩
      rw [hS', hXt]
      simp only [map_sub, map_neg, map_zsmul, smul_neg]
      abel
  have hm : mirror (-S.Γ) ≠ 0 := hS' ▸ S'.Γ_ne_zero
  have hd' : S'.d = S.d := by
    have h1 := S'.A_sub_B
    rw [hA', hB', hS'] at h1
    have h2 : mirror S.B - mirror S.A = S.d • mirror (-S.Γ) := by
      rw [← map_sub, ← map_zsmul, smul_neg, ← S.A_sub_B, neg_sub]
    exact smul_cancel hm (h1.symm.trans h2)
  have hk' : S'.k = S.ℓ := by
    rw [S'.k_eq_gcd, hA', S.ℓ_eq_gcd, mirror_apply]
    simp only [Int.gcd_neg]
  have hℓ' : S'.ℓ = S.k := by
    rw [S'.ℓ_eq_gcd, hB', S.k_eq_gcd, mirror_apply]
    simp only [Int.gcd_neg]
  exact ⟨S', hS', hA', hB', hd', hk', hℓ'⟩

/-- 换端后的横向平移 `T' = mirror (T - Γ)`：`det T' (mirror (-Γ)) = 1`，
新的 `σ' = det (mirror B) T' = N - σ - d`（`d = 1` 时为 `N - σ - 1`）。 -/
theorem swap_σ {T : ℤ × ℤ} (hT : det T S.Γ = 1) :
    det (mirror (T - S.Γ)) (mirror (-S.Γ)) = 1 ∧
      det (mirror S.B) (mirror (T - S.Γ)) = sMax W S.Γ - det S.A T - S.d := by
  constructor
  · rw [det_mirror_neg, det_sub_left, det_self, sub_zero, hT]
  · rw [det_mirror, det_sub_right, S.B_max, S.B_eq_A_sub, det_sub_left, det_smul_left,
      det_comm T S.Γ, hT]
    ring

/-- PROOF.md (6)：`d = 1`、`k, ℓ ≥ 2` 时，可选定端点（必要时镜像换端），
使所选一端的 `σ = det A T` 满足 `σ ≥ k`、`β = N - σ ≥ k + ℓ - 1`（`k` 为所选一端的重数）。 -/
theorem choose_end (hd : S.d = 1) (hk : 2 ≤ S.k) (hℓ : 2 ≤ S.ℓ) :
    ∃ W' : Finset (ℤ × ℤ), ∃ S' : EdgeSetup W', ∃ T : ℤ × ℤ,
      (W' = W ∨ W' = W.image mirror) ∧ sMax W' S'.Γ = sMax W S.Γ ∧ S'.d = 1 ∧
      ((S'.k = S.k ∧ S'.ℓ = S.ℓ) ∨ (S'.k = S.ℓ ∧ S'.ℓ = S.k)) ∧
      det T S'.Γ = 1 ∧ S'.k ≤ det S'.A T ∧
      S'.k + S'.ℓ - 1 ≤ sMax W' S'.Γ - det S'.A T := by
  obtain ⟨T, hT, h0, hlt⟩ := S.exists_T
  obtain ⟨hkg, hℓg, -, -⟩ := S.d_one hd hT
  rcases choose_end_int h0 hlt (hkg ▸ hk) (hℓg ▸ hℓ) with h | h
  · refine ⟨W, S, T, Or.inl rfl, rfl, hd, Or.inl ⟨rfl, rfl⟩, hT, ?_, ?_⟩
    · rw [hkg]; exact h.2
    · rw [hkg, hℓg]; exact h.1
  · obtain ⟨S', hΓ, hA, -, hd', hk', hℓ'⟩ := S.swap
    obtain ⟨hT', hσ'⟩ := S.swap_σ hT
    have hN' : sMax (W.image mirror) S'.Γ = sMax W S.Γ := by rw [hΓ, sMax_mirror]
    refine ⟨W.image mirror, S', mirror (T - S.Γ), Or.inr rfl, hN', hd'.trans hd,
      Or.inr ⟨hk', hℓ'⟩, by rw [hΓ]; exact hT', ?_, ?_⟩
    · rw [hA, hσ', hk', hℓg, hd]; exact h.2
    · rw [hA, hσ', hk', hℓ', hN', hd, hkg, hℓg]; linarith [h.1]

end EdgeSetup

end GNW.Lattice
