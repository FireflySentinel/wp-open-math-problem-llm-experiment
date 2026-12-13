module

public import GNW.TorusFamilyDefs
public import GNW.TorusHomology

@[expose] public section

/-!
# 环面地图的定向反转（镜像）

PROOF.md 第 5 节的论证只对一个端写，另一端在镜像地图上用。本文件把要用的东西搬到镜像上。

* `CMap.reverse M`：`σ ↦ σ⁻¹`，`α` 不变；`SimpleGraph.RotationSystem.reverse`，
  `ρ.reverse.toCMap = ρ.toCMap.reverse`。
* 顶点一一对应 `M.vertEquiv : M.Vertex ≃ M.reverse.Vertex`（`vert`、`head` 对应）；边相同；
  面一一对应 `M.faceEquiv : M.reverse.Face ≃ M.Face`，`M.reverse.face c ↦ M.cornerFace c`
  （`M.reverse.φ = α φ⁻¹ α⁻¹`）。面数、Euler 数、连通性相同，`IsTorus` 保持。
* `IsFamily`、`Balanced`、`famNext`、`famCycles`、`IsCyc` 在两边相同（半边集合不变）。
* 坐标 `τ.mirror : M.reverse.TorusCoords`，`ω' d = Lattice.mirror (τ.ω d)`；`cls' = mirror ∘ cls`；
  `IsParFamily` 相同；`famW τ.mirror = (famW τ).image mirror`。
* 曲线：`M` 的角 `c`（`c` 与 `σ c` 之间）是 `M.reverse` 的角 `σ c`。`S.reverse`：同样的顶点、
  同样的顺序，`inC' = σ ∘ inC`，`outC' = σ ∘ outC`；`VFCurve.ofReverse` 是逆映射。
  平衡链的交数变号，`curveCls' (S.reverse) = mirror (curveCls S)`，`IsSimple` 保持。
* `TorusCoords.IsGood.mirror`：`τ.IsGood → τ.mirror.IsGood`。
-/

open Equiv Function

set_option linter.unusedSectionVars false

namespace GNW

namespace TorusMirrorAux

lemma perm_apply_inv {X : Type*} (f : Perm X) (x : X) : f (f⁻¹ x) = x := f.apply_symm_apply x

lemma perm_inv_apply {X : Type*} (f : Perm X) (x : X) : f⁻¹ (f x) = x := f.symm_apply_apply x

/-- 置换下不变的函数在同一轨道上取值相同。 -/
lemma sameCycle_const {X : Type*} {π : Perm X} {v : X → ℤ} (hv : ∀ x, v (π x) = v x)
    {x y : X} (h : π.SameCycle x y) : v x = v y := by
  obtain ⟨i, rfl⟩ := h
  induction i using Int.induction_on with
  | zero => simp
  | succ i ih =>
    rw [add_comm, zpow_add, zpow_one, Perm.mul_apply, hv]
    exact ih
  | pred i ih =>
    have hinv : ∀ y, v (π⁻¹ y) = v y := fun y => by
      rw [← hv (π⁻¹ y), perm_apply_inv]
    rw [show -(i : ℤ) - 1 = -1 + -(i : ℤ) by ring, zpow_add, zpow_neg_one, Perm.mul_apply, hinv]
    exact ih

/-- 谓词相同时 `Classical.choose` 相同。 -/
lemma choose_congr {X : Sort*} {P Q : X → Prop} (hPQ : P = Q) (h1 : ∃ x, P x) (h2 : ∃ x, Q x) :
    Classical.choose h1 = Classical.choose h2 := by
  subst hPQ
  rfl

/-! ## 格的镜像 -/

@[simp] lemma lmirror_mirror (x : ℤ × ℤ) : Lattice.mirror (Lattice.mirror x) = x := by
  simp [Lattice.mirror_apply]

lemma det_lmirror (x y : ℤ × ℤ) : det (Lattice.mirror x) (Lattice.mirror y) = -det x y := by
  simp only [det, Lattice.mirror_apply]; ring

lemma lmirror_ne_zero {x : ℤ × ℤ} (hx : x ≠ 0) : Lattice.mirror x ≠ 0 := by
  intro h
  apply hx
  rw [← lmirror_mirror x, h, map_zero]

lemma α_inv_apply {D : Type*} (M : CMap D) (d : D) : M.α⁻¹ d = M.α d := M.α_symm_apply d

end TorusMirrorAux

open TorusMirrorAux

namespace CMap

variable {D : Type*} (M : CMap D)

/-! ## 定向反转 -/

/-- 定向反转：`σ ↦ σ⁻¹`，`α` 不变。 -/
def reverse : CMap D where
  σ := M.σ⁻¹
  α := M.α
  α_α := M.α_α
  α_ne := M.α_ne

@[simp] lemma reverse_σ : M.reverse.σ = M.σ⁻¹ := rfl

@[simp] lemma reverse_α : M.reverse.α = M.α := rfl

lemma reverse_reverse : M.reverse.reverse = M := by
  cases M
  simp [reverse]

/-- `M.reverse` 的面置换 `σ⁻¹ α` 是 `φ⁻¹` 在 `α` 下的共轭。 -/
lemma reverse_φ : M.reverse.φ = M.α * M.φ⁻¹ * M.α⁻¹ := by
  ext d
  simp only [reverse_σ, reverse_α, Perm.mul_apply, φ, mul_inv_rev, α_inv_apply, α_α']

/-! ### 顶点 -/

/-- `σ⁻¹` 与 `σ` 的轨道相同，顶点一一对应。 -/
def vertEquiv : M.Vertex ≃ M.reverse.Vertex :=
  Quotient.congr (Equiv.refl D) fun a b => by
    show M.σ.SameCycle a b ↔ M.σ⁻¹.SameCycle a b
    exact Perm.sameCycle_inv.symm

@[simp] lemma vertEquiv_vert (d : D) : M.vertEquiv (M.vert d) = M.reverse.vert d := rfl

lemma reverse_vert (d : D) : M.reverse.vert d = M.vertEquiv (M.vert d) := rfl

lemma reverse_head (d : D) : M.reverse.head d = M.vertEquiv (M.head d) := rfl

lemma reverse_vert_eq_iff (d e : D) :
    M.reverse.vert d = M.reverse.vert e ↔ M.vert d = M.vert e := by
  rw [reverse_vert, reverse_vert, Equiv.apply_eq_iff_eq]

lemma reverse_vert_eq_iff' (d : D) (v : M.reverse.Vertex) :
    M.reverse.vert d = v ↔ M.vert d = M.vertEquiv.symm v := by
  rw [reverse_vert]
  exact M.vertEquiv.eq_symm_apply.symm

lemma reverse_head_eq_iff' (d : D) (v : M.reverse.Vertex) :
    M.reverse.head d = v ↔ M.head d = M.vertEquiv.symm v :=
  M.reverse_vert_eq_iff' (M.α d) v

/-! ### 面 -/

/-- 面一一对应：`M.reverse.face c ↦ M.face (α c) = M.cornerFace c`。 -/
def faceEquiv : M.reverse.Face ≃ M.Face :=
  Quotient.congr M.α fun a b => by
    show M.reverse.φ.SameCycle a b ↔ M.φ.SameCycle (M.α a) (M.α b)
    rw [reverse_φ, Perm.sameCycle_conj, Perm.sameCycle_inv, α_inv_apply, α_inv_apply]

@[simp] lemma faceEquiv_face (c : D) : M.faceEquiv (M.reverse.face c) = M.face (M.α c) := rfl

/-- `M.reverse` 的面 `face' c` 对应 `M` 的 `cornerFace c`。 -/
lemma faceEquiv_face' (c : D) : M.faceEquiv (M.reverse.face c) = M.cornerFace c :=
  (M.cornerFace_eq c).symm

lemma faceEquiv_cornerFace (c : D) :
    M.faceEquiv (M.reverse.cornerFace c) = M.cornerFace (M.σ⁻¹ c) :=
  M.faceEquiv_face' (M.σ⁻¹ c)

/-- `M` 的角 `c`（`c` 与 `σ c` 之间）是 `M.reverse` 的角 `σ c`。 -/
lemma faceEquiv_cornerFace_σ (c : D) :
    M.faceEquiv (M.reverse.cornerFace (M.σ c)) = M.cornerFace c := by
  rw [faceEquiv_cornerFace, perm_inv_apply]

/-! ### 计数与连通 -/

lemma reverse_numV : M.reverse.numV = M.numV := Nat.card_congr M.vertEquiv.symm

lemma reverse_numE : M.reverse.numE = M.numE := rfl

lemma reverse_numF : M.reverse.numF = M.numF := Nat.card_congr M.faceEquiv

lemma reverse_euler : M.reverse.euler = M.euler := by
  unfold euler
  rw [reverse_numV, reverse_numE, reverse_numF]

variable {M} in
lemma Connected.reverse [Finite D] (h : M.Connected) : M.reverse.Connected := by
  have hstep : ∀ x : D, Relation.ReflTransGen
      (fun x y => y = M.reverse.σ x ∨ y = M.reverse.α x) x (M.σ x) := by
    intro x
    have hs : (M.σ⁻¹).SameCycle x (M.σ x) :=
      Perm.sameCycle_inv.2 (Perm.sameCycle_apply_right.2 (Perm.SameCycle.refl _ _))
    obtain ⟨k, hk⟩ := hs.exists_nat_pow_eq
    rw [← hk]
    clear hk
    induction k with
    | zero => exact Relation.ReflTransGen.refl
    | succ k ih =>
      refine ih.tail (Or.inl ?_)
      rw [pow_succ', Perm.mul_apply]
      rfl
  unfold Connected at h ⊢
  intro d e
  induction h d e with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih =>
    rcases hbc with rfl | rfl
    · exact ih.trans (hstep _)
    · exact ih.tail (Or.inr rfl)

lemma reverse_connected_iff [Finite D] : M.reverse.Connected ↔ M.Connected := by
  constructor
  · intro h
    have := h.reverse
    rwa [reverse_reverse] at this
  · exact Connected.reverse

lemma reverse_isTorus_iff [Finite D] : M.reverse.IsTorus ↔ M.IsTorus := by
  unfold IsTorus
  rw [reverse_connected_iff, reverse_euler]

/-! ## 圈组 -/

section Finite

variable {M} [Fintype D] [DecidableEq D]

lemma reverse_filter_vert (A : Finset D) (v : M.reverse.Vertex) :
    (A.filter fun d => M.reverse.vert d = v) = A.filter fun d => M.vert d = M.vertEquiv.symm v :=
  Finset.filter_congr fun d _ => M.reverse_vert_eq_iff' d v

lemma reverse_filter_head (A : Finset D) (v : M.reverse.Vertex) :
    (A.filter fun d => M.reverse.head d = v) = A.filter fun d => M.head d = M.vertEquiv.symm v :=
  Finset.filter_congr fun d _ => M.reverse_head_eq_iff' d v

lemma reverse_isFamily_iff (A : Finset D) : M.reverse.IsFamily A ↔ M.IsFamily A := by
  constructor
  · intro h
    refine ⟨fun v => ?_, fun v => ?_, h.α_not_mem⟩
    · have := h.out_le (M.vertEquiv v)
      rwa [reverse_filter_vert, Equiv.symm_apply_apply] at this
    · have := h.in_eq_out (M.vertEquiv v)
      rwa [reverse_filter_vert, reverse_filter_head, Equiv.symm_apply_apply] at this
  · intro h
    refine ⟨fun v => ?_, fun v => ?_, h.α_not_mem⟩
    · rw [reverse_filter_vert]
      exact h.out_le _
    · rw [reverse_filter_vert, reverse_filter_head]
      exact h.in_eq_out _

lemma reverse_balanced_iff (C : Finset D) : M.reverse.Balanced C ↔ M.Balanced C := by
  constructor
  · intro h v
    have := h (M.vertEquiv v)
    rwa [reverse_filter_vert, reverse_filter_head, Equiv.symm_apply_apply] at this
  · intro h v
    rw [reverse_filter_vert, reverse_filter_head]
    exact h _

@[simp] lemma reverse_flow (C : Finset D) : M.reverse.flow C = M.flow C := rfl

@[simp] lemma reverse_flowN (n : D → ℤ) : M.reverse.flowN n = M.flowN n := rfl

lemma reverse_famNext (A : Finset D) : M.reverse.famNext A = M.famNext A := by
  funext d
  have hiff : (∃ e ∈ A, M.reverse.vert e = M.reverse.head d) ↔ (∃ e ∈ A, M.vert e = M.head d) :=
    exists_congr fun e => and_congr_right' (M.reverse_vert_eq_iff e (M.α d))
  unfold famNext
  by_cases h : ∃ e ∈ A, M.vert e = M.head d
  · rw [dite_eq_left (hiff.2 h), dite_eq_left h]
    refine choose_congr ?_ _ _
    funext e
    exact propext (and_congr_right' (M.reverse_vert_eq_iff e (M.α d)))
  · rw [dite_eq_right (mt hiff.1 h), dite_eq_right h]

lemma reverse_famCycle (A : Finset D) : M.reverse.famCycle A = M.famCycle A := by
  funext d
  unfold famCycle
  rw [reverse_famNext]

lemma reverse_famCycles (A : Finset D) : M.reverse.famCycles A = M.famCycles A := by
  unfold famCycles
  rw [reverse_famCycle]

lemma reverse_isCyc_iff (C : Finset D) : M.reverse.IsCyc C ↔ M.IsCyc C := by
  unfold IsCyc
  rw [reverse_isFamily_iff, reverse_famCycles]

/-! ## 曲线 -/

namespace VFCurve

variable {n : ℕ}

/-- 同一条曲线在 `M.reverse` 中：同样的顶点、同样的顺序，`M` 的角 `c` 换成 `M.reverse` 的角 `σ c`。 -/
def reverse (S : M.VFCurve n) : M.reverse.VFCurve n where
  inC i := M.σ (S.inC i)
  outC i := M.σ (S.outC i)
  same_vertex i := by
    show (M.σ⁻¹).SameCycle (M.σ (S.inC i)) (M.σ (S.outC i))
    rw [Perm.sameCycle_inv, Perm.sameCycle_apply_left, Perm.sameCycle_apply_right]
    exact S.same_vertex i
  ne i h := S.ne i (M.σ.injective h)
  same_face i := by
    show M.reverse.cornerFace (M.σ (S.outC i)) = M.reverse.cornerFace (M.σ (S.inC (i + 1)))
    apply M.faceEquiv.injective
    rw [faceEquiv_cornerFace_σ, faceEquiv_cornerFace_σ]
    exact S.same_face i

@[simp] lemma reverse_inC (S : M.VFCurve n) (i : Fin (n + 1)) : S.reverse.inC i = M.σ (S.inC i) :=
  rfl

@[simp] lemma reverse_outC (S : M.VFCurve n) (i : Fin (n + 1)) :
    S.reverse.outC i = M.σ (S.outC i) := rfl

/-- 逆映射：`M.reverse` 的曲线来自 `M` 的曲线。 -/
def ofReverse (S : M.reverse.VFCurve n) : M.VFCurve n where
  inC i := M.σ⁻¹ (S.inC i)
  outC i := M.σ⁻¹ (S.outC i)
  same_vertex i := by
    show M.σ.SameCycle (M.σ⁻¹ (S.inC i)) (M.σ⁻¹ (S.outC i))
    rw [← Perm.sameCycle_inv, Perm.sameCycle_apply_left, Perm.sameCycle_apply_right]
    exact S.same_vertex i
  ne i h := S.ne i ((M.σ⁻¹).injective h)
  same_face i := by
    show M.cornerFace (M.σ⁻¹ (S.outC i)) = M.cornerFace (M.σ⁻¹ (S.inC (i + 1)))
    rw [← faceEquiv_cornerFace, ← faceEquiv_cornerFace, S.same_face i]

lemma reverse_ofReverse (S : M.reverse.VFCurve n) : (ofReverse S).reverse = S := by
  cases S
  simp only [reverse, ofReverse, perm_apply_inv]

lemma ofReverse_reverse (S : M.VFCurve n) : ofReverse S.reverse = S := by
  cases S
  simp only [reverse, ofReverse, perm_inv_apply]

/-- `M.reverse` 的每条曲线都是某条 `M` 的曲线的反转。 -/
lemma exists_reverse (S : M.reverse.VFCurve n) : ∃ S₀ : M.VFCurve n, S₀.reverse = S :=
  ⟨ofReverse S, reverse_ofReverse S⟩

lemma reverse_injective : Injective (reverse : M.VFCurve n → M.reverse.VFCurve n) := by
  intro S S' h
  rw [← ofReverse_reverse S, h, ofReverse_reverse]

lemma reverse_vertex (S : M.VFCurve n) (i : Fin (n + 1)) :
    S.reverse.vertex i = M.vertEquiv (S.vertex i) := by
  show M.reverse.vert (M.σ (S.inC i)) = M.reverse.vert (S.inC i)
  rw [reverse_vert_eq_iff, vert_σ]

lemma faceEquiv_reverse_face (S : M.VFCurve n) (i : Fin (n + 1)) :
    M.faceEquiv (S.reverse.face i) = S.face i :=
  M.faceEquiv_cornerFace_σ (S.outC i)

lemma reverse_isSimple_iff (S : M.VFCurve n) : S.reverse.IsSimple ↔ S.IsSimple := by
  have hv : S.reverse.vertex = M.vertEquiv ∘ S.vertex := funext S.reverse_vertex
  have hf : S.reverse.face = M.faceEquiv.symm ∘ S.face := funext fun i =>
    M.faceEquiv.eq_symm_apply.2 (S.faceEquiv_reverse_face i)
  unfold IsSimple
  rw [hv, hf, Equiv.comp_injective, Equiv.comp_injective]

/-- 平衡链与反转曲线的交数变号（`M.reverse` 的扇区是 `M` 的扇区在顶点处的补）。 -/
lemma reverse_crossing (S : M.VFCurve n) {C : Finset D} (hC : M.Balanced C) :
    S.reverse.crossing C = -S.crossing C := by
  have hm : M.BalancedN (ind C) := (M.balanced_iff_balancedN C).1 hC
  obtain ⟨Q, hQ⟩ := M.exists_sigmaPotential hm
  obtain ⟨Q', hQ'def⟩ : ∃ Q' : D → ℤ, ∀ e, Q' e = -Q e + M.flowN (ind C) e :=
    ⟨_, fun _ => rfl⟩
  have hQ' : ∀ c, Q' (M.reverse.σ c) = Q' c + M.flowN (ind C) (M.reverse.σ c) := by
    intro c
    have := hQ (M.σ⁻¹ c)
    rw [perm_apply_inv] at this
    rw [hQ'def, hQ'def, reverse_σ]
    linarith
  rw [S.reverse.crossing_eq_crossingN C, S.crossing_eq_crossingN C, reverse_flow, M.flow_eq_flowN,
    S.reverse.crossingN_eq_radSum hQ', S.crossingN_eq_radSum hQ]
  unfold radSum
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [reverse_outC, reverse_inC, hQ'def, hQ'def, hQ, hQ]
  ring

end VFCurve

/-! ## 坐标 -/

namespace TorusCoords

variable (τ : M.TorusCoords)

/-- 镜像坐标：`ω' d = mirror (ω d)`。 -/
def mirror : M.reverse.TorusCoords where
  ω d := Lattice.mirror (τ.ω d)
  ω_α d := by
    show Lattice.mirror (τ.ω (M.α d)) = -Lattice.mirror (τ.ω d)
    rw [τ.ω_α, map_neg]
  ω_face F := by
    show ∑ d ∈ Finset.univ.filter (fun d => M.reverse.face d = F), Lattice.mirror (τ.ω d) = 0
    have h1 : (Finset.univ.filter fun d => M.reverse.face d = F) =
        Finset.univ.filter fun d => M.face (M.α d) = M.faceEquiv F := by
      apply Finset.filter_congr
      intro d _
      rw [← faceEquiv_face, Equiv.apply_eq_iff_eq]
    have h2 : ∑ d ∈ Finset.univ.filter (fun d => M.face (M.α d) = M.faceEquiv F), τ.ω d =
        -∑ e ∈ Finset.univ.filter (fun e => M.face e = M.faceEquiv F), τ.ω e := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_nbij' (fun d => M.α d) (fun e => M.α e)
      · intro d hd
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd ⊢
        exact hd
      · intro e he
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, α_α'] at he ⊢
        exact he
      · intro d _
        exact M.α_α' d
      · intro e _
        exact M.α_α' e
      · intro d _
        simp [τ.ω_α]
    rw [h1, ← map_sum, h2, τ.ω_face, neg_zero, map_zero]

@[simp] lemma mirror_ω (d : D) : τ.mirror.ω d = Lattice.mirror (τ.ω d) := rfl

lemma mirror_cls (C : Finset D) : τ.mirror.cls C = Lattice.mirror (τ.cls C) := by
  unfold cls
  rw [map_sum]
  rfl

lemma mirror_pairN (m : D → ℤ) : τ.mirror.pairN m = Lattice.mirror (τ.pairN m) := by
  unfold pairN
  rw [map_sum]
  simp only [mirror_ω, map_zsmul]

/-- 曲线的类在镜像下：`curveCls' (S.reverse) = mirror (curveCls S)`。 -/
lemma mirror_curveCls {n : ℕ} (S : M.VFCurve n) :
    τ.mirror.curveCls S.reverse = Lattice.mirror (τ.curveCls S) := by
  obtain ⟨G, hG⟩ := τ.exists_facePotential
  obtain ⟨G', hG'def⟩ : ∃ G' : D → ℤ × ℤ, ∀ e, G' e = Lattice.mirror (G (M.σ e)) :=
    ⟨_, fun _ => rfl⟩
  have hG' : ∀ d, G' (M.reverse.φ d) = G' d + τ.mirror.ω d := by
    intro d
    have h1 := hG (M.α d)
    rw [φ_apply, α_α', τ.ω_α] at h1
    rw [hG'def, hG'def, φ_apply, reverse_σ, reverse_α, perm_apply_inv, mirror_ω, ← map_add,
      h1]
    congr 1
    abel
  rw [τ.mirror.curveCls_eq_radSum S.reverse hG', τ.curveCls_eq_radSum S hG]
  unfold VFCurve.radSum
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [VFCurve.reverse_outC, VFCurve.reverse_inC, reverse_σ, perm_inv_apply, hG'def,
    map_sub, map_neg]

/-- 普覆的面在镜像下的对应：`M.reverse` 普覆中沿面走一步，对应 `M` 普覆中同一个角所在的面。 -/
lemma cover_cornerFace_mirror (d : D) (z : ℤ × ℤ) :
    τ.cover.cornerFace (M.reverse.φ d, Lattice.mirror (z + τ.mirror.ω d)) =
      τ.cover.cornerFace (d, Lattice.mirror z) := by
  unfold cornerFace
  simp only [cover_σ_apply, φ_apply, reverse_σ, reverse_α, perm_apply_inv, map_add, mirror_ω,
    lmirror_mirror]
  rw [← τ.cover.face_φ (M.α d, Lattice.mirror z + τ.ω d)]
  congr 1
  simp [τ.ω_α]

variable {τ}

/-- **镜像保持三条性质**：交数公式、曲线的类取遍非零向量、普覆上的整数面高。 -/
theorem IsGood.mirror (hτ : τ.IsGood) : τ.mirror.IsGood := by
  refine ⟨?_, ?_, ?_⟩
  · intro n S' C hC
    obtain ⟨S, rfl⟩ := VFCurve.exists_reverse S'
    have hC' : M.Balanced C := (reverse_balanced_iff C).1 hC
    rw [S.reverse_crossing hC', hτ.1 n S C hC', mirror_cls, mirror_curveCls, det_lmirror]
  · intro Y hY
    obtain ⟨n, S, hS⟩ := hτ.2.1 (Lattice.mirror Y) (lmirror_ne_zero hY)
    exact ⟨n, S.reverse, by rw [mirror_curveCls, hS, lmirror_mirror]⟩
  · intro C hC
    have hC' : M.Balanced C := (reverse_balanced_iff C).1 hC
    obtain ⟨h, h1, h2⟩ := hτ.2.2 C hC'
    obtain ⟨v, hvdef⟩ : ∃ v : D × ℤ × ℤ → ℤ,
        ∀ q, v q = -h (τ.cover.cornerFace (q.1, Lattice.mirror q.2)) := ⟨_, fun _ => rfl⟩
    have hv : ∀ q, v (τ.mirror.cover.φ q) = v q := by
      rintro ⟨d, z⟩
      simp only [hvdef, cover_φ_apply]
      rw [τ.cover_cornerFace_mirror d z]
    let h' : τ.mirror.cover.Face → ℤ :=
      Quotient.lift v (fun q q' hqq => sameCycle_const hv hqq)
    refine ⟨h', ?_, ?_⟩
    · rintro ⟨c, z⟩
      show v (τ.mirror.cover.σ (M.reverse.σ c, z)) =
        v (τ.mirror.cover.σ (c, z)) + M.reverse.flow C (M.reverse.σ c)
      simp only [hvdef, cover_σ_apply, reverse_flow, reverse_σ]
      have := h1 (M.σ⁻¹ (M.σ⁻¹ c), Lattice.mirror z)
      simp only [perm_apply_inv] at this
      linarith
    · intro F w
      induction F using Quotient.inductionOn with
      | h q =>
        rcases q with ⟨d, z⟩
        show v (shift w (d, z)) = v (d, z) + det (τ.mirror.cls C) w
        simp only [hvdef, shift_apply, mirror_cls, map_add]
        have := h2 (τ.cover.cornerFace (d, Lattice.mirror z)) (Lattice.mirror w)
        have e : τ.shiftFace (Lattice.mirror w) (τ.cover.cornerFace (d, Lattice.mirror z)) =
            τ.cover.cornerFace (d, Lattice.mirror z + Lattice.mirror w) := rfl
        rw [e] at this
        rw [this]
        simp only [det, Lattice.mirror_apply]
        ring

variable (τ)

/-! ## 平行圈组与类集 `W` -/

lemma mirror_isParFamily_iff (A : Finset D) : τ.mirror.IsParFamily A ↔ τ.IsParFamily A := by
  unfold IsParFamily
  rw [reverse_isFamily_iff, reverse_famCycles]
  simp only [mirror_cls, EmbeddingLike.apply_eq_iff_eq]

lemma famW_mirror : famW τ.mirror = (famW τ).image Lattice.mirror := by
  ext X
  simp only [famW, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
    mirror_isParFamily_iff, mirror_cls]
  constructor
  · rintro ⟨A, hA, rfl⟩
    exact ⟨_, ⟨A, hA, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨A, hA, rfl⟩, rfl⟩
    exact ⟨A, hA, rfl⟩

lemma sMax_famW_mirror (Δ : ℤ × ℤ) :
    Lattice.sMax (famW τ.mirror) (Lattice.mirror (-Δ)) = Lattice.sMax (famW τ) Δ := by
  rw [famW_mirror, Lattice.sMax_mirror]

end TorusCoords

end Finite

end CMap

end GNW

/-! ## 旋转系统的反转 -/

namespace SimpleGraph.RotationSystem

open GNW GNW.TorusMirrorAux

variable {V : Type*} {G : SimpleGraph V} (ρ : G.RotationSystem)

/-- 反向的旋转系统：`σ ↦ σ⁻¹`。 -/
def reverse : G.RotationSystem where
  σ := ρ.σ⁻¹
  fst_σ d := by
    have := ρ.fst_σ (ρ.σ⁻¹ d)
    rw [perm_apply_inv] at this
    exact this.symm
  sameCycle d e h := Perm.sameCycle_inv.2 (ρ.sameCycle d e h)

lemma reverse_toCMap : ρ.reverse.toCMap = ρ.toCMap.reverse := rfl

lemma reverse_numFaces : ρ.reverse.numFaces = ρ.numFaces := by
  unfold numFaces
  rw [reverse_toCMap, GNW.CMap.reverse_numF]

lemma reverse_euler : ρ.reverse.euler = ρ.euler := by
  unfold euler
  rw [reverse_numFaces]

end SimpleGraph.RotationSystem
