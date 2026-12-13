module

public import GNW.TorusStrip

@[expose] public section

/-!
# 条带中路径的交数（PROOF.md 3.1 末）

* `crossingN_faceBd`：面边界（`b (face d) - b (face (α d))`）与闭曲线的交数为零。
* `crossingN_balancedN`：交数公式对整系数闭链成立（只要有两个类线性无关的平衡圈组）。
* `secInd_cut_σ`：在圆柱中绕顶点转一格不改变“是否在扇区里”。
* `cylReach_walk`：条带中的一条路（`CylReach p q`）给出整系数链 `m`（沿边走过的半边计数）：
  顶点处流量差是 `[v = 起点] - [v = 终点]`，类是位置差 `q.2 - p.2`，与 `S` 的交数是
  `secInd p.1 - secInd q.1`。
* `cylReach_same_dart`：条带中同一个原半边的两个提升，位置差与 `curveCls S` 的行列式为零。
-/

open Equiv Function

set_option linter.unusedSectionVars false

namespace GNW.CMap

variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D}

/-! ## 辅助：扇区在圆柱旋转下封闭、扇区两两不交、交数的线性 -/

namespace VFCurve

variable {n : ℕ} {S : M.VFCurve n}

lemma strip_mem_sector_vert {i : Fin (n + 1)} {d : D} (hd : d ∈ S.sector i) :
    M.vert d = S.vertex i := by
  unfold VFCurve.sector at hd
  obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hd
  exact (M.vert_eq_iff _ _).2 (Equiv.Perm.sameCycle_pow_left.2 (Equiv.Perm.SameCycle.refl _ _))

lemma strip_pow_inC_ne_inC {i : Fin (n + 1)} {t : ℕ} (ht0 : 0 < t) (htL : t ≤ S.sectorLen i) :
    (M.σ ^ t) (S.inC i) ≠ S.inC i := by
  intro h
  have hL := S.pow_sectorLen i
  have h2 : (M.σ ^ S.sectorLen i) (S.inC i) = (M.σ ^ (S.sectorLen i - t)) (S.inC i) := by
    conv_lhs => rw [show S.sectorLen i = (S.sectorLen i - t) + t by omega, pow_add, Perm.mul_apply, h]
  rw [h2] at hL
  by_cases h0 : S.sectorLen i - t = 0
  · rw [h0, pow_zero, Perm.one_apply] at hL; exact S.ne i hL
  · exact S.sectorLen_min i (by omega) (by omega) hL

lemma strip_inC_not_mem_sector (i : Fin (n + 1)) : S.inC i ∉ S.sector i := by
  intro h
  unfold VFCurve.sector at h
  obtain ⟨j, hj, hj'⟩ := Finset.mem_image.1 h
  rw [Finset.mem_range] at hj
  exact strip_pow_inC_ne_inC (S := S) (Nat.succ_pos j) (by omega) hj'

lemma strip_pow_mem_sector {i : Fin (n + 1)} {t : ℕ} (ht0 : 0 < t) (htL : t ≤ S.sectorLen i) :
    (M.σ ^ t) (S.inC i) ∈ S.sector i := by
  unfold VFCurve.sector
  exact Finset.mem_image.2 ⟨t - 1, by rw [Finset.mem_range]; omega, by rw [Nat.sub_add_cancel ht0]⟩

lemma strip_not_corner_of_mem_sector (hS : S.IsSimple) {i : Fin (n + 1)} {x : D}
    (hx : x ∈ S.sector i) (hxe : x ≠ S.outC i) : ∀ j, x ≠ S.inC j ∧ x ≠ S.outC j := by
  intro j
  by_cases hij : j = i
  · subst hij; exact ⟨fun h => strip_inC_not_mem_sector (S := S) j (h ▸ hx), hxe⟩
  · have hv : M.vert x ≠ S.vertex j := by
      rw [strip_mem_sector_vert hx]; exact fun h => hij (hS.1 h).symm
    exact ⟨fun h => hv (by rw [h]; rfl), fun h => hv (by rw [h]; exact VFCurve.vert_outC S j)⟩

/-- 扇区对圆柱的旋转封闭。 -/
lemma strip_cut_σ_mem_sector (hS : S.IsSimple) {i : Fin (n + 1)} {x : D} (hx : x ∈ S.sector i) :
    S.cut.σ x ∈ S.sector i := by
  by_cases hxe : x = S.outC i
  · rw [hxe, VFCurve.cut_σ_outC hS]
    simpa using strip_pow_mem_sector (S := S) (i := i) (t := 1) one_pos (S.sectorLen_pos i)
  · rw [VFCurve.cut_σ_of_ne (S := S) (strip_not_corner_of_mem_sector hS hx hxe)]
    unfold VFCurve.sector at hx
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hx
    rw [Finset.mem_range] at hj
    have hj1 : j + 1 < S.sectorLen i := by
      by_contra hcon
      apply hxe
      rw [show j + 1 = S.sectorLen i by omega]; exact S.pow_sectorLen i
    rw [← Perm.mul_apply, ← pow_succ']
    exact strip_pow_mem_sector (by omega) (by omega)

lemma strip_cut_σ_pow_mem_sector (hS : S.IsSimple) {i : Fin (n + 1)} {x : D}
    (hx : x ∈ S.sector i) (k : ℕ) : (S.cut.σ ^ k) x ∈ S.sector i := by
  induction k with
  | zero => simpa using hx
  | succ k ih => rw [pow_succ', Perm.mul_apply]; exact strip_cut_σ_mem_sector hS ih

/-- 扇区对圆柱旋转的逆也封闭。 -/
lemma strip_mem_sector_of_cut_σ (hS : S.IsSimple) {i : Fin (n + 1)} {x : D}
    (hx : S.cut.σ x ∈ S.sector i) : x ∈ S.sector i := by
  obtain ⟨k, hk⟩ := ((Equiv.Perm.SameCycle.refl S.cut.σ x).apply_left).exists_nat_pow_eq
  rw [← hk]
  exact strip_cut_σ_pow_mem_sector hS hx k

/-- 简单曲线的扇区两两不交。 -/
lemma strip_sector_disjoint (hS : S.IsSimple) {i j : Fin (n + 1)} {d : D} (hi : d ∈ S.sector i)
    (hj : d ∈ S.sector j) : i = j :=
  hS.1 ((strip_mem_sector_vert hi).symm.trans (strip_mem_sector_vert hj))

lemma inSec_cut_σ_iff (hS : S.IsSimple) (d : D) : S.InSec (S.cut.σ d) ↔ S.InSec d :=
  ⟨fun ⟨i, hi⟩ => ⟨i, strip_mem_sector_of_cut_σ hS hi⟩,
    fun ⟨i, hi⟩ => ⟨i, strip_cut_σ_mem_sector hS hi⟩⟩

/-- 单个半边的示性函数与曲线的交数就是扇区示性。 -/
lemma crossingN_single (hS : S.IsSimple) (e : D) :
    S.crossingN (fun d => if d = e then 1 else 0) = S.secInd e := by
  unfold crossingN secInd
  simp only [Finset.sum_ite_eq']
  by_cases h : S.InSec e
  · rw [if_pos h]
    obtain ⟨i0, hi0⟩ := h
    rw [Finset.sum_eq_single i0]
    · rw [if_pos hi0]
    · intro j _ hj
      rw [if_neg]
      intro hej
      exact hj (strip_sector_disjoint hS hej hi0)
    · intro h; exact absurd (Finset.mem_univ i0) h
  · rw [if_neg h]
    refine Finset.sum_eq_zero fun i _ => if_neg fun h' => h ⟨i, h'⟩

lemma crossingN_add (f g : D → ℤ) :
    S.crossingN (fun d => f d + g d) = S.crossingN f + S.crossingN g := by
  unfold crossingN
  simp only [Finset.sum_add_distrib]

lemma crossingN_sub (f g : D → ℤ) :
    S.crossingN (fun d => f d - g d) = S.crossingN f - S.crossingN g := by
  unfold crossingN
  simp only [Finset.sum_sub_distrib]

lemma crossingN_comb (a b c : ℤ) (f g h : D → ℤ) :
    S.crossingN (fun d => a * f d - b * g d - c * h d) =
      a * S.crossingN f - b * S.crossingN g - c * S.crossingN h := by
  unfold crossingN
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum]

/-- 在圆柱中转一格不改变原顶点。 -/
lemma strip_vert_prod_swap (l : List (Fin (n + 1))) (z : D) :
    M.vert ((l.map fun i => swap (S.inC i) (S.outC i)).prod z) = M.vert z := by
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.prod_cons, Perm.mul_apply]
    rw [← ih]
    generalize (l.map fun i => swap (S.inC i) (S.outC i)).prod z = w
    by_cases h1 : w = S.inC i
    · rw [h1, swap_apply_left, S.vert_outC, S.vert_inC]
    by_cases h2 : w = S.outC i
    · rw [h2, swap_apply_right, S.vert_inC, S.vert_outC]
    rw [swap_apply_of_ne_of_ne h1 h2]

lemma strip_vert_cut_σ (d : D) : M.vert (S.cut.σ d) = M.vert d := by
  rw [VFCurve.cut_σ, Perm.mul_apply, M.vert_σ, strip_vert_prod_swap]

end VFCurve

namespace TorusCoords

variable (τ : M.TorusCoords) {n : ℕ} (S : M.VFCurve n)

/-- 置换下不变的函数在同一轨道上取值相同（任意值域）。 -/
lemma strip_sameCycle_invariant {X Y : Type*} {π : Perm X} {v : X → Y} (hv : ∀ x, v (π x) = v x)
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

lemma pairN_comb (a b c : ℤ) (m₁ m₂ m₃ : D → ℤ) :
    τ.pairN (fun d => a * m₁ d - b * m₂ d - c * m₃ d) =
      a • τ.pairN m₁ - b • τ.pairN m₂ - c • τ.pairN m₃ := by
  unfold pairN
  simp only [sub_smul, mul_smul, Finset.sum_sub_distrib, ← Finset.smul_sum]

/-- 面边界与闭曲线的交数为零。 -/
theorem crossingN_faceBd (b : M.Face → ℤ) :
    S.crossingN (fun d => b (M.face d) - b (M.face (M.α d))) = 0 := by
  have hQ : ∀ c, (fun c => -b (M.cornerFace c)) (M.σ c) =
      (fun c => -b (M.cornerFace c)) c +
        (fun d => b (M.face d) - b (M.face (M.α d))) (M.σ c) := by
    intro c
    simp only [CMap.cornerFace]
    rw [M.face_α_eq_face_σ (M.σ c)]
    ring
  rw [S.crossingN_eq_radSum (f := fun d => b (M.face d) - b (M.face (M.α d)))
    (Q := fun c => -b (M.cornerFace c)) hQ]
  have h0 := S.radSum_vert_face (fun _ => (0 : ℤ)) (fun F => -b F)
  simpa only [zero_add] using h0

variable {τ}

/-- 整系数闭链的交数公式：有两个类线性无关的平衡圈组时成立。 -/
theorem crossingN_balancedN (hτ : τ.IsGood) (hZ : τ.ZeroClassBd) {C₁ C₂ : Finset D}
    (h₁ : M.Balanced C₁) (h₂ : M.Balanced C₂) (hdet : det (τ.cls C₁) (τ.cls C₂) ≠ 0)
    {m : D → ℤ} (hm : M.BalancedN m) :
    S.crossingN (M.flowN m) = det (τ.pairN m) (τ.curveCls S) := by
  have hb₁ := (M.balanced_iff_balancedN C₁).1 h₁
  have hb₂ := (M.balanced_iff_balancedN C₂).1 h₂
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = det (τ.cls C₁) (τ.cls C₂) := ⟨_, rfl⟩
  obtain ⟨x, hx⟩ : ∃ x, x = det (τ.pairN m) (τ.cls C₂) := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = det (τ.cls C₁) (τ.pairN m) := ⟨_, rfl⟩
  set m' : D → ℤ := fun d => δ * m d - x * ind C₁ d - y * ind C₂ d with hm'
  have hfl : ∀ d, M.flowN m' d =
      δ * M.flowN m d - x * M.flowN (ind C₁) d - y * M.flowN (ind C₂) d := by
    intro d; simp only [flowN, hm']; ring
  have hbal : M.BalancedN m' := by
    intro v
    simp only [hfl, Finset.sum_sub_distrib, ← Finset.mul_sum, hm v, hb₁ v, hb₂ v]
    ring
  have hpair : τ.pairN m' = 0 := by
    rw [hm', pairN_comb, ← cls_eq_pairN, ← cls_eq_pairN, hδ, hx, hy]
    ext <;> simp [det] <;> ring
  obtain ⟨b, hb⟩ := hZ m' hbal hpair
  have h0 : S.crossingN (M.flowN m') = 0 := by
    rw [show M.flowN m' = fun d => b (M.face d) - b (M.face (M.α d)) from funext hb]
    exact crossingN_faceBd S b
  have hlin : S.crossingN (M.flowN m') =
      δ * S.crossingN (M.flowN m) - x * S.crossingN (M.flowN (ind C₁)) -
        y * S.crossingN (M.flowN (ind C₂)) := by
    rw [show M.flowN m' = fun d =>
      δ * M.flowN m d - x * M.flowN (ind C₁) d - y * M.flowN (ind C₂) d from funext hfl]
    exact VFCurve.crossingN_comb _ _ _ _ _ _
  have e₁ : S.crossingN (M.flowN (ind C₁)) = det (τ.cls C₁) (τ.curveCls S) := by
    rw [← M.flow_eq_flowN, ← S.crossing_eq_crossingN]; exact hτ.1 n S C₁ h₁
  have e₂ : S.crossingN (M.flowN (ind C₂)) = det (τ.cls C₂) (τ.curveCls S) := by
    rw [← M.flow_eq_flowN, ← S.crossing_eq_crossingN]; exact hτ.1 n S C₂ h₂
  rw [hlin, e₁, e₂] at h0
  have hδ0 : δ ≠ 0 := by rw [hδ]; exact hdet
  apply mul_left_cancel₀ hδ0
  rw [hδ, hx, hy] at h0
  rw [hδ]
  unfold det at h0 ⊢
  linear_combination h0

variable {S}

/-- 在圆柱中绕顶点转一格不改变扇区示性。 -/
lemma secInd_cut_σ (hS : S.IsSimple) (d : D) : S.secInd (S.cut.σ d) = S.secInd d := by
  rw [VFCurve.secInd, VFCurve.secInd]
  by_cases h : S.InSec d
  · rw [if_pos ((VFCurve.inSec_cut_σ_iff hS d).2 h), if_pos h]
  · rw [if_neg (fun h' => h ((VFCurve.inSec_cut_σ_iff hS d).1 h')), if_neg h]

variable (τ)

/-- 条带中的一条路给出的整系数链。 -/
theorem cylReach_walk (hS : S.IsSimple) {p q : D × ℤ × ℤ} (h : τ.CylReach S p q) :
    ∃ m : D → ℤ,
      (∀ v : M.Vertex, ∑ d ∈ Finset.univ.filter (fun d => M.vert d = v), M.flowN m d =
        (if v = M.vert p.1 then 1 else 0) - (if v = M.vert q.1 then 1 else 0)) ∧
      τ.pairN m = q.2 - p.2 ∧
      S.crossingN (M.flowN m) = S.secInd p.1 - S.secInd q.1 := by
  induction h with
  | refl =>
    refine ⟨0, fun v => ?_, ?_, ?_⟩
    · simp [flowN]
    · simp [pairN]
    · simp [VFCurve.crossingN, flowN]
  | @tail x y _ hxy ih =>
    obtain ⟨m, hv, hp, hc⟩ := ih
    rcases hxy with rfl | rfl
    · refine ⟨m, fun v => ?_, hp, ?_⟩
      · rw [hv v]
        show _ = (if v = M.vert p.1 then 1 else 0) - (if v = M.vert (S.cut.σ x.1) then 1 else 0)
        rw [VFCurve.strip_vert_cut_σ]
      · rw [hc]
        show _ = S.secInd p.1 - S.secInd (S.cut.σ x.1)
        rw [secInd_cut_σ hS]
    · have hαiff : ∀ d, (M.α d = x.1) ↔ (d = M.α x.1) := fun d =>
        ⟨fun h => by rw [← h, M.α_α'], fun h => by rw [h, M.α_α']⟩
      have hfl : ∀ d, M.flowN (fun d => m d + if d = x.1 then 1 else 0) d =
          M.flowN m d + ((if d = x.1 then 1 else 0) - (if d = M.α x.1 then 1 else 0)) := by
        intro d
        simp only [flowN]
        rw [if_congr (hαiff d) rfl rfl]
        ring
      refine ⟨fun d => m d + if d = x.1 then 1 else 0, fun v => ?_, ?_, ?_⟩
      · simp only [hfl, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq',
          Finset.mem_filter, Finset.mem_univ, true_and, hv v]
        show _ = (if v = M.vert p.1 then 1 else 0) - (if v = M.vert (M.α x.1) then 1 else 0)
        simp only [@eq_comm _ (M.vert x.1) v, @eq_comm _ (M.vert (M.α x.1)) v]
        ring
      · unfold pairN at hp ⊢
        simp only [add_smul, Finset.sum_add_distrib, ite_smul, one_smul, zero_smul,
          Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hp]
        show _ = (x.2 + τ.ω x.1) - p.2
        abel
      · rw [show M.flowN (fun d => m d + if d = x.1 then 1 else 0) = fun d =>
            M.flowN m d + ((if d = x.1 then 1 else 0) - (if d = M.α x.1 then 1 else 0)) from
            funext hfl, VFCurve.crossingN_add, VFCurve.crossingN_sub,
          VFCurve.crossingN_single hS, VFCurve.crossingN_single hS, hc]
        show _ = S.secInd p.1 - S.secInd (M.α x.1)
        ring

variable {τ}

/-- 条带中同一原半边的两个提升：位置差与 `curveCls S` 的行列式为零。 -/
theorem cylReach_same_dart (hτ : τ.IsGood) (hZ : τ.ZeroClassBd) (hS : S.IsSimple)
    {C₁ C₂ : Finset D} (h₁ : M.Balanced C₁) (h₂ : M.Balanced C₂)
    (hdet : det (τ.cls C₁) (τ.cls C₂) ≠ 0)
    {p q : D × ℤ × ℤ} (h : τ.CylReach S p q) (hd : p.1 = q.1) :
    det (q.2 - p.2) (τ.curveCls S) = 0 := by
  obtain ⟨m, hv, hp, hc⟩ := cylReach_walk τ hS h
  have hbal : M.BalancedN m := fun v => by rw [hv v, hd, sub_self]
  have := crossingN_balancedN S hτ hZ h₁ h₂ hdet hbal
  rw [hc, hd, sub_self, hp] at this
  exact this.symm

end TorusCoords

end GNW.CMap
