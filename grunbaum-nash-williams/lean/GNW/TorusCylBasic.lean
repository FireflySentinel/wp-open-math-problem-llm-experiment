module

public import GNW.TorusFamily
public import GNW.EmbeddingCylinder
public import GNW.EmbeddingArc
public import GNW.EmbeddingPGraph
public import GNW.EmbeddingGlue

@[expose] public section

/-!
# 圆柱：沿紧围线切开（PROOF.md 3.3 的通用部分，第一层）

接口由 br-gnw-lean-d 定下。`S : M.VFCurve n` 是环面地图上的简单闭曲线，`Z = S.cut` 是切开得到的
圆柱（两个洞 `S.hIn`、`S.hOut`：所有 `inC` 角所在的新面、所有 `outC` 角所在的新面）。

* `CMap.sectorOf N c e`：顶点处从 `σ c` 沿 `σ` 走到 `e`（含两端）经过的半边；
  `S.sector i = M.sectorOf (S.inC i) (S.outC i)`。
* `Z` 的顶点：第 `i` 个曲线顶点在 `Z` 中劈成两份，`outC i` 那份恰是扇区 `S.sector i`，
  `inC i` 那份是其余；不在曲线上的顶点不变。
* 紧（`n + 1 = [cls A, cls S]`）：`A` 在每个曲线顶点处从扇区外进、从扇区内出（`tight_local`）；
  由此 `Z` 连通，是球面地图。
* `CylArc S`：圆柱里从一个洞到另一个洞的简单截弧，内部顶点不在 `S` 上，端点若落在 `S` 的
  顶点（的一份）上，则从（到）该份在洞里的那个角 `S.inC i` 或 `S.outC i` 出发（到达）。
  `CylArc.sector k`：弧在第 `k` 个顶点处的扇区（`Z` 中）。`CylArc.Split d`：`d` 所在的原顶点
  在 `S` 上或是弧经过的顶点；`High d`、`Low d`：`d` 在（所有相关的）扇区内、外。
  `CylArc.APos A`：`A` 在弧的每个顶点处从扇区外进、从扇区内出，且经过弧上每个不在 `S` 上的顶点。
-/

open Equiv Function

set_option linter.unusedSectionVars false

namespace GNW.CMap

variable {D : Type*} [Fintype D] [DecidableEq D]

open Classical in
/-- 顶点处的角区间：从 `σ c` 起沿 `σ` 走，到 `e` 为止（含两端）经过的半边。`e` 不在 `c` 的轨道上时
是整条轨道。 -/
noncomputable def sectorOf (N : CMap D) (c e : D) : Finset D :=
  Finset.univ.filter fun d => ∃ j : ℕ, 0 < j ∧ (N.σ ^ j) c = d ∧
    ∀ j' : ℕ, 0 < j' → j' < j → (N.σ ^ j') c ≠ e

variable {M : CMap D}

namespace VFCurve

variable {n : ℕ} (S : M.VFCurve n)

lemma sector_eq_sectorOf (i : Fin (n + 1)) : S.sector i = M.sectorOf (S.inC i) (S.outC i) := by
  classical
  ext d
  simp only [VFCurve.sector, sectorOf, Finset.mem_image, Finset.mem_range, Finset.mem_filter,
    Finset.mem_univ, true_and]
  constructor
  · rintro ⟨j, hj, rfl⟩
    exact ⟨j + 1, Nat.succ_pos _, rfl, fun j' hj'0 hj'j => S.sectorLen_min i (by omega) hj'0⟩
  · rintro ⟨J, hJ0, rfl, hJ⟩
    by_cases hJL : J ≤ S.sectorLen i
    · exact ⟨J - 1, by omega, by rw [Nat.sub_add_cancel hJ0]⟩
    · exact absurd (S.pow_sectorLen i) (hJ _ (S.sectorLen_pos i) (by omega))

/-- 所有 `inC` 角所在的洞。 -/
def hIn : S.cut.Face := S.cut.cornerFace (S.inC 0)

/-- 所有 `outC` 角所在的洞。 -/
def hOut : S.cut.Face := S.cut.cornerFace (S.outC 0)

variable {S}

/-- 扇区里的半边都在该顶点。 -/
lemma mem_sector_vert {i : Fin (n + 1)} {d : D} (hd : d ∈ S.sector i) : M.vert d = S.vertex i := by
  unfold VFCurve.sector at hd
  obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hd
  exact (M.vert_eq_iff _ _).2 (Equiv.Perm.sameCycle_pow_left.2 (Equiv.Perm.SameCycle.refl _ _))

lemma pow_inC_ne_inC {i : Fin (n + 1)} {t : ℕ} (ht0 : 0 < t) (htL : t ≤ S.sectorLen i) :
    (M.σ ^ t) (S.inC i) ≠ S.inC i := by
  intro h
  have hL := S.pow_sectorLen i
  have h2 : (M.σ ^ S.sectorLen i) (S.inC i) = (M.σ ^ (S.sectorLen i - t)) (S.inC i) := by
    conv_lhs => rw [show S.sectorLen i = (S.sectorLen i - t) + t by omega, pow_add, Perm.mul_apply, h]
  rw [h2] at hL
  by_cases h0 : S.sectorLen i - t = 0
  · rw [h0, pow_zero, Perm.one_apply] at hL; exact S.ne i hL
  · exact S.sectorLen_min i (by omega) (by omega) hL

lemma inC_not_mem_sector (i : Fin (n + 1)) : S.inC i ∉ S.sector i := by
  intro h
  unfold VFCurve.sector at h
  obtain ⟨j, hj, hj'⟩ := Finset.mem_image.1 h
  rw [Finset.mem_range] at hj
  exact pow_inC_ne_inC (S := S) (Nat.succ_pos j) (by omega) hj'

lemma outC_mem_sector (i : Fin (n + 1)) : S.outC i ∈ S.sector i := by
  have hpos := S.sectorLen_pos i
  unfold VFCurve.sector
  refine Finset.mem_image.2 ⟨S.sectorLen i - 1, by rw [Finset.mem_range]; omega, ?_⟩
  rw [Nat.sub_add_cancel hpos]; exact S.pow_sectorLen i

lemma pow_mem_sector {i : Fin (n + 1)} {t : ℕ} (ht0 : 0 < t) (htL : t ≤ S.sectorLen i) :
    (M.σ ^ t) (S.inC i) ∈ S.sector i := by
  unfold VFCurve.sector
  exact Finset.mem_image.2 ⟨t - 1, by rw [Finset.mem_range]; omega, by rw [Nat.sub_add_cancel ht0]⟩

/-- 扇区里除 outC 外的半边不是任何角对的端。 -/
lemma not_corner_of_mem_sector (hS : S.IsSimple) {i : Fin (n + 1)} {x : D} (hx : x ∈ S.sector i)
    (hxe : x ≠ S.outC i) : ∀ j, x ≠ S.inC j ∧ x ≠ S.outC j := by
  intro j
  by_cases hij : j = i
  · subst hij; exact ⟨fun h => inC_not_mem_sector (S := S) j (h ▸ hx), hxe⟩
  · have hv : M.vert x ≠ S.vertex j := by
      rw [mem_sector_vert hx]; exact fun h => hij (hS.1 h).symm
    exact ⟨fun h => hv (by rw [h]; rfl), fun h => hv (by rw [h]; exact VFCurve.vert_outC S j)⟩

lemma cut_σ_pow_outC (hS : S.IsSimple) (i : Fin (n + 1)) :
    ∀ t, 1 ≤ t → t ≤ S.sectorLen i → (S.cut.σ ^ t) (S.outC i) = (M.σ ^ t) (S.inC i) := by
  intro t ht1 htL
  induction t with
  | zero => omega
  | succ t ih =>
    rcases Nat.eq_zero_or_pos t with rfl | ht0
    · simp [VFCurve.cut_σ_outC hS]
    · rw [pow_succ', Perm.mul_apply, ih ht0 (by omega), pow_succ' M.σ t, Perm.mul_apply]
      have hmem : (M.σ ^ t) (S.inC i) ∈ S.sector i := pow_mem_sector ht0 (by omega)
      have hne : (M.σ ^ t) (S.inC i) ≠ S.outC i := S.sectorLen_min i (by omega) ht0
      exact VFCurve.cut_σ_of_ne (S := S) (not_corner_of_mem_sector hS hmem hne)

/-- 扇区对 `Z` 的旋转封闭。 -/
lemma cut_σ_mem_sector (hS : S.IsSimple) {i : Fin (n + 1)} {x : D} (hx : x ∈ S.sector i) :
    S.cut.σ x ∈ S.sector i := by
  by_cases hxe : x = S.outC i
  · rw [hxe, VFCurve.cut_σ_outC hS]
    simpa using pow_mem_sector (S := S) (i := i) (t := 1) one_pos (S.sectorLen_pos i)
  · rw [VFCurve.cut_σ_of_ne (S := S) (not_corner_of_mem_sector hS hx hxe)]
    unfold VFCurve.sector at hx
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hx
    rw [Finset.mem_range] at hj
    have hj1 : j + 1 < S.sectorLen i := by
      by_contra hcon
      apply hxe
      rw [show j + 1 = S.sectorLen i by omega]; exact S.pow_sectorLen i
    rw [← Perm.mul_apply, ← pow_succ']
    exact pow_mem_sector (by omega) (by omega)

/-- 第 `i` 个曲线顶点的 `outC` 那一份恰是扇区。 -/
theorem cut_vert_eq_outC_iff (hS : S.IsSimple) (i : Fin (n + 1)) (d : D) :
    S.cut.vert d = S.cut.vert (S.outC i) ↔ d ∈ S.sector i := by
  rw [CMap.vert_eq_iff]
  constructor
  · intro h
    obtain ⟨k, hk⟩ := sameCycle_iff_nat.1 h.symm
    rw [← hk]
    clear hk
    induction k with
    | zero => simpa using outC_mem_sector (S := S) i
    | succ k ih =>
      rw [pow_succ', Perm.mul_apply]
      exact cut_σ_mem_sector hS ih
  · intro hd
    unfold VFCurve.sector at hd
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hd
    rw [Finset.mem_range] at hj
    exact (sameCycle_iff_nat.2 ⟨j + 1, cut_σ_pow_outC hS i (j + 1) (by omega) (by omega)⟩).symm

/-- 第 `i` 个曲线顶点的 `inC` 那一份是该顶点处扇区以外的半边。 -/
theorem cut_vert_eq_inC_iff (hS : S.IsSimple) (i : Fin (n + 1)) (d : D) :
    S.cut.vert d = S.cut.vert (S.inC i) ↔ M.vert d = S.vertex i ∧ d ∉ S.sector i := by
  constructor
  · intro h
    refine ⟨?_, fun hd => ?_⟩
    · have h' := h
      rw [CMap.vert_eq_iff] at h'
      exact (M.vert_eq_iff _ _).2 (M.sameCycle_of_splitCorners S.pairs S.pairsAtVertices h')
    · have h1 := (cut_vert_eq_outC_iff hS i d).2 hd
      exact inC_not_mem_sector (S := S) i ((cut_vert_eq_outC_iff hS i (S.inC i)).1 (h.symm.trans h1))
  · rintro ⟨hdv, hds⟩
    -- 与只劈第 i 个顶点的地图比较
    set Mi := M.splitCorners [(S.inC i, S.outC i)] with hMi
    have hpair : M.PairsAtVertices [(S.inC i, S.outC i)] := by
      intro p hp; simp only [List.mem_singleton] at hp; subst hp; exact S.same_vertex i
    have hagree : ∀ w, M.vert w = S.vertex i → S.cut.σ w = Mi.σ w := by
      intro w hw
      by_cases h1 : w = S.inC i
      · rw [h1, VFCurve.cut_σ_inC hS]; simp [hMi]
      by_cases h2 : w = S.outC i
      · rw [h2, VFCurve.cut_σ_outC hS]; simp [hMi]
      rw [VFCurve.cut_σ_of_ne (S := S) (fun j => ?_)]
      · simp [hMi, splitCorners, Perm.mul_apply, swap_apply_of_ne_of_ne h1 h2]
      · by_cases hij : j = i
        · subst hij; exact ⟨h1, h2⟩
        · have hv : M.vert w ≠ S.vertex j := by rw [hw]; exact fun h => hij (hS.1 h).symm
          exact ⟨fun h => hv (by rw [h]; rfl), fun h => hv (by rw [h]; exact VFCurve.vert_outC S j)⟩
    have hequiv : ∀ z, M.vert z = S.vertex i → ∀ w,
        (S.cut.vert z = S.cut.vert w ↔ Mi.vert z = Mi.vert w) := by
      intro z hz w
      rw [CMap.vert_eq_iff, CMap.vert_eq_iff]
      refine sameCycle_iff_of_agree (fun w' hw' => hagree w' ?_) w
      have := M.sameCycle_of_splitCorners _ hpair hw'
      rw [← hz]; exact ((M.vert_eq_iff _ _).2 this).symm
    have hcv : M.vert d = M.vert (S.inC i) := hdv
    rcases M.splitCorners_single_vert_cases (S.ne i) (S.same_vertex i) hcv with h | h
    · exact (hequiv d hdv _).2 h
    · exfalso
      have h' := (hequiv d hdv _).2 h
      exact hds ((cut_vert_eq_outC_iff hS i d).1 h')

/-- 不在曲线上的顶点不变。 -/
theorem cut_vert_eq_iff_of_not {d : D} (hd : ∀ i, M.vert d ≠ S.vertex i) (d' : D) :
    S.cut.vert d = S.cut.vert d' ↔ M.vert d = M.vert d' := by
  rw [CMap.vert_eq_iff, CMap.vert_eq_iff]
  refine sameCycle_iff_of_agree (fun w hw => ?_) d'
  have hwv : M.vert w = M.vert d := ((M.vert_eq_iff _ _).2 hw).symm
  refine VFCurve.cut_σ_of_ne (S := S) (fun i => ⟨fun h => hd i ?_, fun h => hd i ?_⟩)
  · rw [← hwv, h]; rfl
  · rw [← hwv, h]; exact VFCurve.vert_outC S i

/-- `Z` 的顶点投影到原顶点。 -/
theorem vert_eq_of_cut_vert_eq {d d' : D} (h : S.cut.vert d = S.cut.vert d') :
    M.vert d = M.vert d' := by
  rw [CMap.vert_eq_iff] at h ⊢
  exact M.sameCycle_of_splitCorners S.pairs S.pairsAtVertices h

end VFCurve

/-- 同一 `σ` 轨道上的半边互相可达。 -/
private lemma reach_of_sameCycle_aux (K : CMap D) {a b : D} (h : K.σ.SameCycle a b) :
    Relation.ReflTransGen (fun x y => y = K.σ x ∨ y = K.α x) a b := by
  obtain ⟨k, rfl⟩ := h.exists_nat_pow_eq
  clear h
  induction k with
  | zero => exact Relation.ReflTransGen.refl
  | succ k ih =>
    rw [pow_succ', Perm.mul_apply]
    exact ih.tail (Or.inl rfl)

/-- 地图里沿 `σ`、`α` 的可达关系对称。 -/
private lemma reach_symm_aux (K : CMap D) {a b : D}
    (h : Relation.ReflTransGen (fun x y => y = K.σ x ∨ y = K.α x) a b) :
    Relation.ReflTransGen (fun x y => y = K.σ x ∨ y = K.α x) b a := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | @tail x y _ hxy ih =>
    rcases hxy with rfl | rfl
    · exact (reach_of_sameCycle_aux K
        (Equiv.Perm.sameCycle_apply_left.2 (Equiv.Perm.SameCycle.refl _ _))).trans ih
    · have h1 : Relation.ReflTransGen (fun x y => y = K.σ x ∨ y = K.α x) (K.α x) x :=
        Relation.ReflTransGen.single (Or.inr (K.α_α' x).symm)
      exact h1.trans ih

/-! ## 紧围线处的局部交 -/

namespace TorusCoords

variable {τ : M.TorusCoords}

/-- **紧围线的局部结构**：`n + 1 = [cls A, cls S]` 时，`A` 在每个曲线顶点处都有出边且出边在扇区内，
入边反向后不在扇区内。 -/
theorem tight_local (hτ : τ.IsGood) {A : Finset D} (hA : M.IsFamily A) {n : ℕ} (S : M.VFCurve n)
    (hSN : ((n + 1 : ℕ) : ℤ) = det (τ.cls A) (τ.curveCls S)) (i : Fin (n + 1)) :
    (∃ d ∈ A, d ∈ S.sector i) ∧ (∀ d ∈ A, M.vert d = S.vertex i → d ∈ S.sector i) ∧
      ∀ e ∈ A, M.head e = S.vertex i → M.α e ∉ S.sector i := by
  classical
  -- 扇区里的半边都在该顶点
  have hsec : ∀ j, ∀ d ∈ S.sector j, M.vert d = S.vertex j := by
    intro j d hd
    unfold VFCurve.sector at hd
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hd
    exact (M.vert_eq_iff _ _).2 (Equiv.Perm.sameCycle_pow_left.2 (Equiv.Perm.SameCycle.refl _ _))
  set a : Fin (n + 1) → ℕ := fun j => ((S.sector j).filter (· ∈ A)).card with ha
  set b : Fin (n + 1) → ℕ := fun j => ((S.sector j).filter (fun d => M.α d ∈ A)).card with hb
  have hflow : ∀ j, ∑ d ∈ S.sector j, M.flow A d = (a j : ℤ) - b j := by
    intro j
    simp only [CMap.flow, Finset.sum_sub_distrib, Finset.sum_boole, ha, hb]
  have ha1 : ∀ j, a j ≤ 1 := by
    intro j
    refine le_trans (Finset.card_le_card ?_) (hA.out_le (S.vertex j))
    intro d hd
    rw [Finset.mem_filter] at hd ⊢
    exact ⟨hd.2, hsec j d hd.1⟩
  have hsum : ∑ j, ((a j : ℤ) - b j) = n + 1 := by
    have h1 := hτ.1 n S A hA.balanced
    unfold VFCurve.crossing at h1
    simp only [hflow] at h1
    rw [h1, ← hSN]; push_cast; ring
  have hone : ∀ j, (a j : ℤ) - b j = 1 := by
    have hnn : ∀ j ∈ (Finset.univ : Finset (Fin (n + 1))), 0 ≤ 1 - ((a j : ℤ) - b j) := by
      intro j _; have := ha1 j; omega
    have hz : ∑ j, (1 - ((a j : ℤ) - b j)) = 0 := by
      rw [Finset.sum_sub_distrib, hsum]; simp
    intro j
    have := (Finset.sum_eq_zero_iff_of_nonneg hnn).1 hz j (Finset.mem_univ _)
    linarith
  have hai : a i = 1 := by have := hone i; have := ha1 i; omega
  have hbi : b i = 0 := by have := hone i; have := ha1 i; omega
  obtain ⟨d0, hd0⟩ : ((S.sector i).filter (· ∈ A)).Nonempty := by
    rw [← Finset.card_pos]; change 0 < a i; omega
  rw [Finset.mem_filter] at hd0
  refine ⟨⟨d0, hd0.2, hd0.1⟩, fun d hd hdv => ?_, fun e he hev hαe => ?_⟩
  · have : d = d0 := hA.out_unique hd hd0.2 (hdv.trans (hsec i d0 hd0.1).symm)
    rw [this]; exact hd0.1
  · have : M.α e ∈ (S.sector i).filter (fun d => M.α d ∈ A) := by
      rw [Finset.mem_filter]; exact ⟨hαe, by rw [M.α_α]; exact he⟩
    have hb0 : 0 < b i := Finset.card_pos.2 ⟨_, this⟩
    omega

/-- 紧围线切开后连通。 -/
theorem cut_connected_of_tight (hM : M.Connected) (hτ : τ.IsGood) {A : Finset D}
    (hA : M.IsFamily A) {n : ℕ} {S : M.VFCurve n} (hS : S.IsSimple)
    (hSN : ((n + 1 : ℕ) : ℤ) = det (τ.cls A) (τ.curveCls S)) : S.cut.Connected := by
  classical
  have hsymm : ∀ a b, Relation.ReflTransGen (fun x y => y = S.cut.σ x ∨ y = S.cut.α x) a b →
      Relation.ReflTransGen (fun x y => y = S.cut.σ x ∨ y = S.cut.α x) b a :=
    fun a b h => reach_symm_aux S.cut h
  have hα : ∀ a, Relation.ReflTransGen (fun x y => y = S.cut.σ x ∨ y = S.cut.α x) a (M.α a) :=
    fun a => Relation.ReflTransGen.single (Or.inr rfl)
  have hvert : ∀ a b, S.cut.vert a = S.cut.vert b →
      Relation.ReflTransGen (fun x y => y = S.cut.σ x ∨ y = S.cut.α x) a b :=
    fun a b h => reach_of_sameCycle_aux S.cut ((S.cut.vert_eq_iff a b).1 h)
  have hface : ∀ a b, S.cut.φ.SameCycle a b →
      Relation.ReflTransGen (fun x y => y = S.cut.σ x ∨ y = S.cut.α x) a b :=
    fun a b h => reach_of_face_eq S.cut ((S.cut.face_eq_iff a b).2 h)
  have hin : ∀ i j, Relation.ReflTransGen (fun x y => y = S.cut.σ x ∨ y = S.cut.α x)
      (S.inC i) (S.inC j) := fun i j =>
    (hα _).trans ((hface _ _ (VFCurve.cut_sameCycle_inC hS i j)).trans (hsymm _ _ (hα _)))
  have hout : ∀ i j, Relation.ReflTransGen (fun x y => y = S.cut.σ x ∨ y = S.cut.α x)
      (S.outC i) (S.outC j) := fun i j =>
    (hα _).trans ((hface _ _ (VFCurve.cut_sameCycle_outC hS i j)).trans (hsymm _ _ (hα _)))
  -- 沿 `A` 从 `outC 0` 那一份走到某个 `inC` 那一份
  have key : ∃ j, Relation.ReflTransGen (fun x y => y = S.cut.σ x ∨ y = S.cut.α x)
      (S.outC 0) (S.inC j) := by
    obtain ⟨d0, hd0A, hd0s⟩ := (tight_local hτ hA S hSN 0).1
    have hd0v : M.vert d0 = S.vertex 0 := VFCurve.mem_sector_vert hd0s
    have hR0 : Relation.ReflTransGen (fun x y => y = S.cut.σ x ∨ y = S.cut.α x) (S.outC 0) d0 :=
      hvert _ _ ((VFCurve.cut_vert_eq_outC_iff hS 0 d0).2 hd0s).symm
    have hhit : ∀ d ∈ A, Relation.ReflTransGen (fun x y => y = S.cut.σ x ∨ y = S.cut.α x)
        (S.outC 0) d → ∀ j, M.head d = S.vertex j →
        Relation.ReflTransGen (fun x y => y = S.cut.σ x ∨ y = S.cut.α x) (S.outC 0) (S.inC j) := by
      intro d hdA hRd j hj
      have h3 := (tight_local hτ hA S hSN j).2.2 d hdA hj
      have hv : M.vert (M.α d) = S.vertex j := by rw [← hj]; rfl
      exact (hRd.trans (hα d)).trans (hvert _ _ ((VFCurve.cut_vert_eq_inC_iff hS j _).2 ⟨hv, h3⟩))
    by_contra hno
    push_neg at hno
    have hstep : ∀ d ∈ A, Relation.ReflTransGen (fun x y => y = S.cut.σ x ∨ y = S.cut.α x)
        (S.outC 0) d →
        Relation.ReflTransGen (fun x y => y = S.cut.σ x ∨ y = S.cut.α x) (S.outC 0)
          (M.famNext A d) ∧ ∀ j, M.head d ≠ S.vertex j := by
      intro d hdA hRd
      have hnot : ∀ j, M.head d ≠ S.vertex j := fun j hj => hno j (hhit d hdA hRd j hj)
      refine ⟨?_, hnot⟩
      have hv : M.vert (M.α d) = M.head d := rfl
      have hcv : S.cut.vert (M.α d) = S.cut.vert (M.famNext A d) :=
        (VFCurve.cut_vert_eq_iff_of_not (by rw [hv]; exact hnot) _).2
          (by rw [hv, hA.vert_famNext hdA])
      exact (hRd.trans (hα d)).trans (hvert _ _ hcv)
    have hall : ∀ t, Relation.ReflTransGen (fun x y => y = S.cut.σ x ∨ y = S.cut.α x)
        (S.outC 0) ((M.famNext A)^[t] d0) := by
      intro t
      induction t with
      | zero => exact hR0
      | succ t ih =>
        rw [Function.iterate_succ_apply']
        exact (hstep _ (hA.famNext_iterate_mem hd0A t) ih).1
    obtain ⟨N, hN0, hN⟩ := hA.famNext_exists_period
    have heA : (M.famNext A)^[N - 1] d0 ∈ A := hA.famNext_iterate_mem hd0A _
    have hfe : M.famNext A ((M.famNext A)^[N - 1] d0) = d0 := by
      have h := hN d0 hd0A
      rw [show N = N - 1 + 1 by omega, Function.iterate_succ_apply'] at h
      exact h
    apply (hstep _ heA (hall _)).2 0
    rw [← hA.vert_famNext heA, hfe, hd0v]
  obtain ⟨j0, hj0⟩ := key
  have hio : ∀ i, Relation.ReflTransGen (fun x y => y = S.cut.σ x ∨ y = S.cut.α x)
      (S.outC i) (S.inC i) := fun i => (hout i 0).trans (hj0.trans (hin j0 i))
  have step : ∀ x y, (y = M.σ x ∨ y = M.α x) →
      Relation.ReflTransGen (fun x y => y = S.cut.σ x ∨ y = S.cut.α x) x y := by
    rintro x y (rfl | rfl)
    · by_cases hx : ∃ i, x = S.inC i ∨ x = S.outC i
      · obtain ⟨i, rfl | rfl⟩ := hx
        · rw [← VFCurve.cut_σ_outC hS i]
          exact (hsymm _ _ (hio i)).trans (Relation.ReflTransGen.single (Or.inl rfl))
        · rw [← VFCurve.cut_σ_inC hS i]
          exact (hio i).trans (Relation.ReflTransGen.single (Or.inl rfl))
      · push_neg at hx
        exact Relation.ReflTransGen.single (Or.inl (VFCurve.cut_σ_of_ne hx).symm)
    · exact Relation.ReflTransGen.single (Or.inr rfl)
  intro d e
  induction hM d e with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hxy ih => exact ih.trans (step _ _ hxy)

/-- 紧围线切开后是球面地图（圆柱）。 -/
theorem cut_isSphere_of_tight (hM : M.IsTorus) (hτ : τ.IsGood) {A : Finset D}
    (hA : M.IsFamily A) {n : ℕ} {S : M.VFCurve n} (hS : S.IsSimple)
    (hSN : ((n + 1 : ℕ) : ℤ) = det (τ.cls A) (τ.curveCls S)) : S.cut.IsSphere :=
  VFCurve.cut_isSphere hM hS (cut_connected_of_tight hM.1 hτ hA hS hSN)

end TorusCoords

/-! ## 截弧 -/

variable {n : ℕ} (S : M.VFCurve n)

/-- 圆柱 `S.cut` 里从一个洞到另一个洞的截弧。 -/
structure CylArc where
  /-- 弧经过 `m + 1` 个顶点。 -/
  m : ℕ
  bL : S.cut.Face
  bR : S.cut.Face
  arc : S.cut.VFArc bL bR m
  simple : arc.IsSimple
  holes : (bL = S.hOut ∧ bR = S.hIn) ∨ (bL = S.hIn ∧ bR = S.hOut)
  /-- 内部顶点不在 `S` 上。 -/
  inner : ∀ k : Fin (m + 1), 0 < k.val → k.val < m → ∀ i, M.vert (arc.inC k) ≠ S.vertex i
  /-- 起点若在 `S` 的顶点上，从该份在洞里的切口角（`S.inC i` 或 `S.outC i`）出发；只经过一个顶点
（`m = 0`）时，也可以是终点的角是切口角（该份经另一个角挨着另一个洞）。 -/
  start : ∀ i, M.vert (arc.inC 0) = S.vertex i →
    arc.inC 0 = S.inC i ∨ arc.inC 0 = S.outC i ∨
      (m = 0 ∧ (arc.outC (Fin.last m) = S.inC i ∨ arc.outC (Fin.last m) = S.outC i))
  /-- 终点若在 `S` 的顶点上，到达该份在洞里的切口角；`m = 0` 时也可以是起点的角是切口角。 -/
  stop : ∀ i, M.vert (arc.outC (Fin.last m)) = S.vertex i →
    arc.outC (Fin.last m) = S.inC i ∨ arc.outC (Fin.last m) = S.outC i ∨
      (m = 0 ∧ (arc.inC 0 = S.inC i ∨ arc.inC 0 = S.outC i))

namespace CylArc

variable {S} (CA : CylArc S)

/-- 弧在第 `k` 个顶点处的扇区（在 `Z = S.cut` 中，从 `σ (inC k)` 到 `outC k`）。 -/
noncomputable def sector (k : Fin (CA.m + 1)) : Finset D := S.cut.sectorOf (CA.arc.inC k) (CA.arc.outC k)

/-- `d` 所在的原顶点被切开：在 `S` 上，或是弧经过的顶点。 -/
def Split (d : D) : Prop :=
  (∃ i, M.vert d = S.vertex i) ∨ ∃ k, S.cut.vert d = CA.arc.vertex k

/-- `d` 在所有相关扇区之内。 -/
def High (d : D) : Prop :=
  (∀ i, M.vert d = S.vertex i → d ∈ S.sector i) ∧
    ∀ k, S.cut.vert d = CA.arc.vertex k → d ∈ CA.sector k

/-- `d` 在所有相关扇区之外。 -/
def Low (d : D) : Prop :=
  (∀ i, M.vert d = S.vertex i → d ∉ S.sector i) ∧
    ∀ k, S.cut.vert d = CA.arc.vertex k → d ∉ CA.sector k

/-- `A` 正向穿过弧：在弧的每个顶点处出边在扇区内、入边反向后在扇区外，且经过弧上每个不在 `S` 上的
顶点。 -/
def APos (A : Finset D) : Prop :=
  (∀ k, ∀ d ∈ A, S.cut.vert d = CA.arc.vertex k → d ∈ CA.sector k) ∧
  (∀ k, ∀ e ∈ A, S.cut.head e = CA.arc.vertex k → M.α e ∉ CA.sector k) ∧
  ∀ k, (∀ i, M.vert (CA.arc.inC k) ≠ S.vertex i) → ∃ d ∈ A, S.cut.vert d = CA.arc.vertex k

/-- 沿弧切开得到的盘（球面地图，一个边界面）。 -/
abbrev disc : CMap D := CA.arc.cut

/-- 盘的顶点投影到原顶点。 -/
theorem vert_eq_of_disc_vert_eq {d d' : D} (h : CA.disc.vert d = CA.disc.vert d') : M.vert d = M.vert d' := by
  apply VFCurve.vert_eq_of_cut_vert_eq (S := S)
  rw [CMap.vert_eq_iff] at h ⊢
  exact S.cut.sameCycle_of_splitCorners CA.arc.pairs (VFArc.pairsAtVertices CA.arc) h

/-- 没被切开的原顶点在盘中仍是一个顶点。 -/
theorem disc_vert_eq_of_not_split {d d' : D} (hd : ¬ CA.Split d) (h : M.vert d = M.vert d') :
    CA.disc.vert d = CA.disc.vert d' := by
  have hS0 : ∀ i, M.vert d ≠ S.vertex i := fun i hi => hd (Or.inl ⟨i, hi⟩)
  have hA0 : ∀ k, S.cut.vert d ≠ CA.arc.vertex k := fun k hk => hd (Or.inr ⟨k, hk⟩)
  have hcut : S.cut.vert d = S.cut.vert d' := (VFCurve.cut_vert_eq_iff_of_not hS0 d').2 h
  rw [CMap.vert_eq_iff] at hcut ⊢
  refine (sameCycle_iff_of_agree (f := S.cut.σ) (g := CA.disc.σ) (fun w hw => ?_) d').2 hcut
  have hwv : S.cut.vert w = S.cut.vert d := ((S.cut.vert_eq_iff _ _).2 hw).symm
  refine VFArc.cut_σ_of_ne (A := CA.arc) (fun k => ⟨fun hk => hA0 k ?_, fun hk => hA0 k ?_⟩)
  · rw [← hwv, hk]; rfl
  · rw [← hwv, hk]; exact (S.cut.vert_eq_iff _ _).2 (CA.arc.same_vertex k).symm

/-- 被切开与否只看原顶点。 -/
theorem split_iff_of_vert_eq {d d' : D} (h : M.vert d = M.vert d') : CA.Split d ↔ CA.Split d' := by
  by_cases hS0 : ∃ i, M.vert d = S.vertex i
  · obtain ⟨i, hi⟩ := hS0
    exact ⟨fun _ => Or.inl ⟨i, h ▸ hi⟩, fun _ => Or.inl ⟨i, hi⟩⟩
  · push_neg at hS0
    have hcut : S.cut.vert d = S.cut.vert d' := (VFCurve.cut_vert_eq_iff_of_not hS0 d').2 h
    unfold Split
    constructor
    · rintro (⟨i, hi⟩ | ⟨k, hk⟩)
      · exact absurd hi (hS0 i)
      · exact Or.inr ⟨k, hcut.symm.trans hk⟩
    · rintro (⟨i, hi⟩ | ⟨k, hk⟩)
      · exact absurd (h.trans hi) (hS0 i)
      · exact Or.inr ⟨k, hcut.trans hk⟩

/-- 圆柱是球面地图时，盘是球面地图。 -/
theorem disc_isSphere (hZ : S.cut.IsSphere) : CA.disc.IsSphere := VFArc.cut_isSphere hZ CA.simple

/-- 原图简单时盘简单。 -/
theorem disc_isSimple (hMs : M.IsSimple) : CA.disc.IsSimple := by
  refine ⟨fun d h => ?_, fun d e hv hh => ?_⟩
  · exact hMs.head_ne d (CA.vert_eq_of_disc_vert_eq h)
  · exact hMs.eq_of_vert_head d e (CA.vert_eq_of_disc_vert_eq hv) (CA.vert_eq_of_disc_vert_eq hh)

end CylArc

end GNW.CMap
