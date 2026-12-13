module

public import GNW.TorusCylBasic

@[expose] public section

/-!
# 截弧：扇区的比较与圈组流量的 σ 势（GNW/TorusCylArc.lean 用）

* `sectorOf_eq_image`、`sectorOf_congr`、`sum_sectorOf_eq`：一般地图里的扇区 `sectorOf`。
* `IsFamily.flow_sum_bounds`、`of_flow_sum_one`、`of_flow_sum_zero`：圈组在一个顶点处的流量。
* `IsFamily.potential_*`：圈组流量的 σ 势在一个顶点处只取相邻两个值；紧围线的进角取低值、出角取高值。
* `VFCurve.cut_sectorOf_*`：`Z = S.cut` 中各份上的扇区写成 `M` 中的扇区。
-/

open Equiv Function

set_option linter.unusedSectionVars false

namespace GNW.CMap

variable {D : Type*} [Fintype D] [DecidableEq D]

/-! ## 一般地图里的扇区 -/

/-- 扇区里的半边与起点同顶点。 -/
lemma vert_of_mem_sectorOf (N : CMap D) {c e d : D} (hd : d ∈ N.sectorOf c e) :
    N.vert d = N.vert c := by
  classical
  unfold sectorOf at hd
  rw [Finset.mem_filter] at hd
  obtain ⟨j, -, rfl, -⟩ := hd.2
  exact (N.vert_eq_iff _ _).2 (Equiv.Perm.sameCycle_pow_left.2 (Equiv.Perm.SameCycle.refl _ _))

/-- 同一 `σ` 轨道上，从 `x` 出发第一次（正步数）到达 `y` 的时刻。 -/
lemma exists_first_pos_arrival (N : CMap D) {x y : D} (hxy : N.σ.SameCycle x y) :
    ∃ T, 0 < T ∧ (N.σ ^ T) x = y ∧ ∀ t, 0 < t → t < T → (N.σ ^ t) x ≠ y := by
  classical
  obtain ⟨k, hk⟩ := hxy.exists_nat_pow_eq
  have hex : ∃ t, 0 < t ∧ (N.σ ^ t) x = y := by
    refine ⟨k + orderOf N.σ, by have := orderOf_pos N.σ; omega, ?_⟩
    rw [pow_add, pow_orderOf_eq_one, mul_one, hk]
  exact ⟨Nat.find hex, (Nat.find_spec hex).1, (Nat.find_spec hex).2,
    fun t ht0 htT h => Nat.find_min hex htT ⟨ht0, h⟩⟩

/-- 首次到达之前经过的半边两两不同。 -/
lemma pow_succ_injOn_of_first (N : CMap D) {x y : D} {T : ℕ} (hTy : (N.σ ^ T) x = y)
    (hmin : ∀ t, 0 < t → t < T → (N.σ ^ t) x ≠ y) :
    Set.InjOn (fun j => (N.σ ^ (j + 1)) x) (Finset.range T : Set ℕ) := by
  have key : ∀ a b, a < b → b < T → (N.σ ^ (a + 1)) x = (N.σ ^ (b + 1)) x → False := by
    intro a b hab hb heq
    obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_lt hab
    have h1 : (N.σ ^ (p + 1)) x = x := by
      have : (N.σ ^ (a + 1)) ((N.σ ^ (p + 1)) x) = (N.σ ^ (a + 1)) x := by
        rw [← Perm.mul_apply, ← pow_add, heq]; congr 2; omega
      exact (N.σ ^ (a + 1)).injective this
    have h2 : (N.σ ^ (T - (p + 1))) x = y := by
      have : (N.σ ^ T) x = (N.σ ^ (T - (p + 1))) ((N.σ ^ (p + 1)) x) := by
        rw [← Perm.mul_apply, ← pow_add]; congr 2; omega
      rw [h1] at this; rw [← this]; exact hTy
    exact hmin (T - (p + 1)) (by omega) (by omega) h2
  intro a ha b hb hab
  simp only [Finset.coe_range, Set.mem_Iio] at ha hb
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact key a b hlt hb hab
  · exact key b a hlt ha hab.symm

/-- 由首次到达的时刻给出扇区。 -/
lemma sectorOf_eq_image (N : CMap D) {x y : D} {T : ℕ} (hT : 0 < T) (hTy : (N.σ ^ T) x = y)
    (hmin : ∀ t, 0 < t → t < T → (N.σ ^ t) x ≠ y) :
    N.sectorOf x y = (Finset.range T).image fun j => (N.σ ^ (j + 1)) x := by
  classical
  ext d
  simp only [sectorOf, Finset.mem_image, Finset.mem_range, Finset.mem_filter,
    Finset.mem_univ, true_and]
  constructor
  · rintro ⟨J, hJ0, rfl, hJ⟩
    by_cases hJL : J ≤ T
    · exact ⟨J - 1, by omega, by rw [Nat.sub_add_cancel hJ0]⟩
    · exact absurd hTy (hJ _ hT (by omega))
  · rintro ⟨j, hj, rfl⟩
    exact ⟨j + 1, Nat.succ_pos _, rfl, fun j' hj'0 hj'j => hmin j' hj'0 (by omega)⟩

/-- 两个地图的旋转在 `c` 的 `N`-轨道上除一点 `z` 外一致，且 `z` 是起点 `c` 或终点 `e`，起步
`N.σ c = N'.σ c'`，则 `N` 中从 `c` 到 `e` 的扇区等于 `N'` 中从 `c'` 到 `e` 的扇区。 -/
lemma sectorOf_congr (N N' : CMap D) {c c' e z : D} (hc : N.σ c = N'.σ c')
    (hreach : N.σ.SameCycle c e) (hz : c = z ∨ e = z)
    (hagree : ∀ x, N.σ.SameCycle c x → x ≠ z → N.σ x = N'.σ x) :
    N.sectorOf c e = N'.sectorOf c' e := by
  obtain ⟨T, hT, hTy, hmin⟩ := N.exists_first_pos_arrival hreach
  have hne : ∀ t, 0 < t → t < T → (N.σ ^ t) c ≠ z := by
    intro t ht0 htT h
    rcases hz with hcz | hez
    · subst hcz
      apply hmin (T - t) (by omega) (by omega)
      rw [← hTy]
      conv_rhs => rw [show T = (T - t) + t by omega, pow_add, Perm.mul_apply, h]
    · exact hmin t ht0 htT (h.trans hez.symm)
  have heq : ∀ t, 0 < t → t ≤ T → (N.σ ^ t) c = (N'.σ ^ t) c' := by
    intro t ht0 htT
    induction t with
    | zero => omega
    | succ t ih =>
      rcases Nat.eq_zero_or_pos t with rfl | ht
      · simpa using hc
      · rw [pow_succ', Perm.mul_apply, pow_succ', Perm.mul_apply, ← ih ht (by omega)]
        exact hagree _ (sameCycle_pow_apply _ _ _) (hne t ht (by omega))
  have hTy' : (N'.σ ^ T) c' = e := by rw [← heq T hT le_rfl]; exact hTy
  have hmin' : ∀ t, 0 < t → t < T → (N'.σ ^ t) c' ≠ e := fun t ht0 htT => by
    rw [← heq t ht0 htT.le]; exact hmin t ht0 htT
  rw [N.sectorOf_eq_image hT hTy hmin, N'.sectorOf_eq_image hT hTy' hmin']
  refine Finset.image_congr fun j hj => ?_
  simp only [Finset.coe_range, Set.mem_Iio] at hj
  exact heq (j + 1) (Nat.succ_pos _) (by omega)

/-- σ 势沿扇区求和。 -/
lemma sum_sectorOf_eq (N : CMap D) {f Q : D → ℤ} (hQ : ∀ c, Q (N.σ c) = Q c + f (N.σ c))
    {x y : D} (hxy : N.σ.SameCycle x y) : ∑ d ∈ N.sectorOf x y, f d = Q y - Q x := by
  obtain ⟨T, hT, hTy, hmin⟩ := N.exists_first_pos_arrival hxy
  rw [N.sectorOf_eq_image hT hTy hmin, Finset.sum_image (N.pow_succ_injOn_of_first hTy hmin)]
  have := potential_pow' (π := N.σ) (h := f) (G := Q) hQ T x
  rw [hTy] at this
  linarith

/-! ## 圈组在一个顶点处的流量 -/

variable {M : CMap D}

/-- 流量之和 = 出边数 − 入边反向数。 -/
lemma flow_sum_eq_card_sub (A K : Finset D) :
    ∑ d ∈ K, M.flow A d = ((K.filter (· ∈ A)).card : ℤ) - (K.filter fun d => M.α d ∈ A).card := by
  simp only [CMap.flow, Finset.sum_sub_distrib, Finset.sum_boole]

lemma IsFamily.card_filter_out_le {A : Finset D} (hA : M.IsFamily A) {K : Finset D}
    {v : M.Vertex} (hK : ∀ d ∈ K, M.vert d = v) : (K.filter (· ∈ A)).card ≤ 1 := by
  refine le_trans (Finset.card_le_card ?_) (hA.out_le v)
  intro d hd
  rw [Finset.mem_filter] at hd ⊢
  exact ⟨hd.2, hK d hd.1⟩

lemma IsFamily.card_filter_in_le {A : Finset D} (hA : M.IsFamily A) {K : Finset D}
    {v : M.Vertex} (hK : ∀ d ∈ K, M.vert d = v) : (K.filter fun d => M.α d ∈ A).card ≤ 1 := by
  refine Finset.card_le_one.2 fun d1 h1 d2 h2 => ?_
  rw [Finset.mem_filter] at h1 h2
  have : M.α d1 = M.α d2 := hA.in_unique h1.2 h2.2 (by
    show M.vert (M.α (M.α d1)) = M.vert (M.α (M.α d2))
    rw [M.α_α', M.α_α', hK d1 h1.1, hK d2 h2.1])
  exact M.α.injective this

/-- 一个顶点处的半边集上，圈组的流量之和在 `-1` 与 `1` 之间。 -/
lemma IsFamily.flow_sum_bounds {A : Finset D} (hA : M.IsFamily A) {K : Finset D} {v : M.Vertex}
    (hK : ∀ d ∈ K, M.vert d = v) :
    -1 ≤ ∑ d ∈ K, M.flow A d ∧ ∑ d ∈ K, M.flow A d ≤ 1 := by
  rw [flow_sum_eq_card_sub]
  have h1 := hA.card_filter_out_le hK
  have h2 := hA.card_filter_in_le hK
  constructor <;> omega

/-- 流量之和为 `1` 时，该顶点处的出边都在里面，入边反向都不在里面。 -/
lemma IsFamily.of_flow_sum_one {A : Finset D} (hA : M.IsFamily A) {K : Finset D} {v : M.Vertex}
    (hK : ∀ d ∈ K, M.vert d = v) (h1 : ∑ d ∈ K, M.flow A d = 1) :
    (∀ d ∈ A, M.vert d = v → d ∈ K) ∧ (∀ e ∈ A, M.head e = v → M.α e ∉ K) := by
  rw [flow_sum_eq_card_sub] at h1
  have ha := hA.card_filter_out_le hK
  have hb0 : (K.filter fun d => M.α d ∈ A).card = 0 := by omega
  obtain ⟨d0, hd0⟩ := Finset.card_pos.1 (by omega : 0 < (K.filter (· ∈ A)).card)
  rw [Finset.mem_filter] at hd0
  refine ⟨fun d hd hdv => ?_, fun e he _ hαe => ?_⟩
  · have : d = d0 := hA.out_unique hd hd0.2 (hdv.trans (hK d0 hd0.1).symm)
    rw [this]; exact hd0.1
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hb0
    exact hb0 hαe (by rw [M.α_α']; exact he)

/-- 不含出边、流量之和为 `0` 时，入边反向都不在里面。 -/
lemma of_flow_sum_zero {A K : Finset D} (hKA : ∀ d ∈ K, d ∉ A)
    (h0 : ∑ d ∈ K, M.flow A d = 0) : ∀ e ∈ A, M.α e ∉ K := by
  rw [flow_sum_eq_card_sub] at h0
  have ha : (K.filter (· ∈ A)).card = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; exact hKA
  rw [ha] at h0
  have hb0 : (K.filter fun d => M.α d ∈ A).card = 0 := by omega
  intro e he hαe
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hb0
  exact hb0 hαe (by rw [M.α_α']; exact he)

/-- 圈组流量的 σ 势在同一顶点处至多相差 `1`。 -/
lemma IsFamily.potential_diff_bounds {A : Finset D} (hA : M.IsFamily A) {Q : D → ℤ}
    (hQ : ∀ c, Q (M.σ c) = Q c + M.flow A (M.σ c)) {x y : D} (hxy : M.vert x = M.vert y) :
    -1 ≤ Q y - Q x ∧ Q y - Q x ≤ 1 := by
  have hs := M.sum_sectorOf_eq (f := M.flow A) hQ ((M.vert_eq_iff _ _).1 hxy)
  have hb := hA.flow_sum_bounds (K := M.sectorOf x y) (v := M.vert x)
    (fun d hd => M.vert_of_mem_sectorOf hd)
  rw [hs] at hb
  exact hb

/-- 同一顶点处两对“低、高”（各差 `1`）：低值相同，高值相同。 -/
lemma IsFamily.potential_top_bot {A : Finset D} (hA : M.IsFamily A) {Q : D → ℤ}
    (hQ : ∀ c, Q (M.σ c) = Q c + M.flow A (M.σ c)) {x1 y1 x2 y2 : D}
    (h12 : M.vert x1 = M.vert x2) (hy1 : M.vert x1 = M.vert y1) (hy2 : M.vert x1 = M.vert y2)
    (h1 : Q y1 - Q x1 = 1) (h2 : Q y2 - Q x2 = 1) : Q x1 = Q x2 ∧ Q y1 = Q y2 := by
  have b1 := hA.potential_diff_bounds hQ (h12.symm.trans hy1)
  have b2 := hA.potential_diff_bounds hQ hy2
  constructor <;> omega

/-- 紧围线：`A` 流量的 σ 势在 `S` 的每个顶点处从进角到出角升 `1`。 -/
lemma TorusCoords.potential_tight {τ : M.TorusCoords} (hτ : τ.IsGood) {A : Finset D}
    (hA : M.IsFamily A) {Q : D → ℤ} (hQ : ∀ c, Q (M.σ c) = Q c + M.flow A (M.σ c))
    {n : ℕ} (S : M.VFCurve n) (hSN : ((n + 1 : ℕ) : ℤ) = det (τ.cls A) (τ.curveCls S))
    (i : Fin (n + 1)) : Q (S.outC i) - Q (S.inC i) = 1 := by
  obtain ⟨⟨d0, hd0A, hd0s⟩, -, hin⟩ := TorusCoords.tight_local hτ hA S hSN i
  have hK : ∀ d ∈ S.sector i, M.vert d = S.vertex i := fun d hd => VFCurve.mem_sector_vert hd
  have ha1 := hA.card_filter_out_le hK
  have ha0 : 0 < ((S.sector i).filter (· ∈ A)).card :=
    Finset.card_pos.2 ⟨d0, Finset.mem_filter.2 ⟨hd0s, hd0A⟩⟩
  have hb0 : ((S.sector i).filter fun d => M.α d ∈ A).card = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro d hd hαd
    have hhead : M.head (M.α d) = S.vertex i := by
      show M.vert (M.α (M.α d)) = S.vertex i
      rw [M.α_α']; exact hK d hd
    exact hin (M.α d) hαd hhead (by rw [M.α_α']; exact hd)
  have hsum : ∑ d ∈ S.sector i, M.flow A d = 1 := by
    rw [flow_sum_eq_card_sub, hb0]; omega
  rw [VFCurve.sector_eq_sectorOf, M.sum_sectorOf_eq (f := M.flow A) hQ (S.same_vertex i)] at hsum
  exact hsum

/-! ## 圆柱各份上的扇区 -/

namespace VFCurve

variable {n : ℕ} {S : M.VFCurve n}

/-- 不在 `S` 上的顶点处的半边不是切口角。 -/
lemma not_corner_of_vert_ne_all {x : D} (hx : ∀ i, M.vert x ≠ S.vertex i) :
    ∀ i, x ≠ S.inC i ∧ x ≠ S.outC i :=
  fun i => ⟨fun h => hx i (by rw [h]; rfl), fun h => hx i (by rw [h]; exact VFCurve.vert_outC S i)⟩

/-- `inC i` 那一份里除 `inC i` 外的半边不是切口角。 -/
lemma not_corner_of_inC_part (hS : S.IsSimple) {i : Fin (n + 1)} {w : D}
    (hwv : M.vert w = S.vertex i) (hws : w ∉ S.sector i) (hwi : w ≠ S.inC i) :
    ∀ j, w ≠ S.inC j ∧ w ≠ S.outC j := by
  intro j
  by_cases hij : j = i
  · subst hij
    exact ⟨hwi, fun h => hws (by rw [h]; exact outC_mem_sector (S := S) j)⟩
  · have hv : M.vert w ≠ S.vertex j := by
      rw [hwv]; exact fun h => hij (hS.1 h).symm
    exact ⟨fun h => hv (by rw [h]; rfl), fun h => hv (by rw [h]; exact VFCurve.vert_outC S j)⟩

/-- 不在 `S` 上的顶点处，`Z` 的扇区就是 `M` 的扇区。 -/
lemma cut_sectorOf_of_not {x y : D} (hx : ∀ i, M.vert x ≠ S.vertex i) (hxy : M.vert x = M.vert y) :
    S.cut.sectorOf x y = M.sectorOf x y := by
  have hnc : ∀ w, M.vert w = M.vert x → S.cut.σ w = M.σ w := fun w hw =>
    cut_σ_of_ne (S := S) (not_corner_of_vert_ne_all (fun i => by rw [hw]; exact hx i))
  refine sectorOf_congr S.cut M (hnc x rfl) ?_ (Or.inl rfl) (fun w hw _ => hnc w ?_)
  · exact (S.cut.vert_eq_iff _ _).1 ((cut_vert_eq_iff_of_not hx y).2 hxy)
  · exact (vert_eq_of_cut_vert_eq ((S.cut.vert_eq_iff _ _).2 hw)).symm

/-- `outC i` 那一份：从切口角出发的扇区。 -/
lemma cut_sectorOf_outC_left (hS : S.IsSimple) (i : Fin (n + 1)) {x : D} (hx : x ∈ S.sector i) :
    S.cut.sectorOf (S.outC i) x = M.sectorOf (S.inC i) x := by
  refine sectorOf_congr S.cut M (cut_σ_outC hS i) ?_ (Or.inl rfl) (fun w hw hwo => ?_)
  · exact ((S.cut.vert_eq_iff _ _).1 ((cut_vert_eq_outC_iff hS i x).2 hx)).symm
  · have hws : w ∈ S.sector i :=
      (cut_vert_eq_outC_iff hS i w).1 ((S.cut.vert_eq_iff _ _).2 hw).symm
    exact cut_σ_of_ne (not_corner_of_mem_sector hS hws hwo)

/-- `inC i` 那一份：从切口角出发的扇区。 -/
lemma cut_sectorOf_inC_left (hS : S.IsSimple) (i : Fin (n + 1)) {x : D}
    (hxv : M.vert x = S.vertex i) (hx : x ∉ S.sector i) :
    S.cut.sectorOf (S.inC i) x = M.sectorOf (S.outC i) x := by
  refine sectorOf_congr S.cut M (cut_σ_inC hS i) ?_ (Or.inl rfl) (fun w hw hwi => ?_)
  · exact ((S.cut.vert_eq_iff _ _).1 ((cut_vert_eq_inC_iff hS i x).2 ⟨hxv, hx⟩)).symm
  · obtain ⟨hwv, hws⟩ := (cut_vert_eq_inC_iff hS i w).1 ((S.cut.vert_eq_iff _ _).2 hw).symm
    exact cut_σ_of_ne (not_corner_of_inC_part hS hwv hws hwi)

/-- `outC i` 那一份：到切口角为止的扇区。 -/
lemma cut_sectorOf_outC_right (hS : S.IsSimple) (i : Fin (n + 1)) {x : D} (hx : x ∈ S.sector i)
    (hxo : x ≠ S.outC i) : S.cut.sectorOf x (S.outC i) = M.sectorOf x (S.outC i) := by
  have hxo' : S.cut.vert x = S.cut.vert (S.outC i) := (cut_vert_eq_outC_iff hS i x).2 hx
  refine sectorOf_congr S.cut M (cut_σ_of_ne (not_corner_of_mem_sector hS hx hxo))
    ((S.cut.vert_eq_iff _ _).1 hxo') (Or.inr rfl) (fun w hw hwo => ?_)
  have hws : w ∈ S.sector i :=
    (cut_vert_eq_outC_iff hS i w).1 (((S.cut.vert_eq_iff _ _).2 hw).symm.trans hxo')
  exact cut_σ_of_ne (not_corner_of_mem_sector hS hws hwo)

/-- `inC i` 那一份：到切口角为止的扇区。 -/
lemma cut_sectorOf_inC_right (hS : S.IsSimple) (i : Fin (n + 1)) {x : D}
    (hxv : M.vert x = S.vertex i) (hx : x ∉ S.sector i) (hxi : x ≠ S.inC i) :
    S.cut.sectorOf x (S.inC i) = M.sectorOf x (S.inC i) := by
  have hxi' : S.cut.vert x = S.cut.vert (S.inC i) := (cut_vert_eq_inC_iff hS i x).2 ⟨hxv, hx⟩
  refine sectorOf_congr S.cut M (cut_σ_of_ne (not_corner_of_inC_part hS hxv hx hxi))
    ((S.cut.vert_eq_iff _ _).1 hxi') (Or.inr rfl) (fun w hw hwi => ?_)
  obtain ⟨hwv, hws⟩ :=
    (cut_vert_eq_inC_iff hS i w).1 (((S.cut.vert_eq_iff _ _).2 hw).symm.trans hxi')
  exact cut_σ_of_ne (not_corner_of_inC_part hS hwv hws hwi)

end VFCurve

end GNW.CMap
