module

public import GNW.TorusSixLevelBase

@[expose] public section

/-!
# 第 6 节：层的流量与层号（GNW/TorusSixLevel.lean 用）

记 `N = n + 1`，`s_k = S.vertex (sIdx n k)`（`E.sv k`），`h = E.ht`。

* `sector_lift`：第 `k` 个经过点扇区里的半边 `d`，提升 `(d, sPos k)` 在条带 0 中，两侧面的 `h` 属于 `{k-1, k}`
  （该条带顶点处有 `L[k-1]`、`L[k]`）。`R_lift`：该点扇区外的半边 `d`，提升 `(d, sPos k + a)` 在条带 0 中，
  两侧面的 `h` 属于 `{k, k+1}`（有 `R[k-1]`、`R[k]`）。
* 层号：同一圆柱顶点处的层号模 `N` 相同（`lay_level`）；扇区里是 `k`（`lay_sector`），扇区外是 `k+1`（`lay_R`）；
  上行边的反向不是上行边（`α_not_mem_Lay`）。
* 流量：`flow (Lay r) d = ⌊(h 后 - r)/N⌋ - ⌊(h 前 - r)/N⌋`（`flow_Lay_eq`）；绕顶点求和时望远镜相消，只剩切口处
  两个间隙的差，于是顶点 `v` 处流量和是 `[v = s_r] - [v = s_{r-1}]`（`flow_Lay_sum`）。
-/

open Equiv Function

set_option linter.unusedSectionVars false

namespace GNW.CMap.TorusCoords

variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D} {τ : M.TorusCoords}

/-! ## 整数除法的一步 -/

/-- `x = y + 1` 时 `⌊x/N⌋ - ⌊y/N⌋ = [N ∣ x]`。 -/
lemma six_ediv_step {N : ℤ} (hN : 0 < N) (x y : ℤ) (hxy : x = y + 1) :
    x / N - y / N = if N ∣ x then 1 else 0 := by
  subst hxy
  have h1 := Int.emod_add_mul_ediv y N
  have h2 := Int.emod_nonneg y hN.ne'
  have h3 := Int.emod_lt_of_pos y hN
  generalize y % N = s at h1 h2 h3
  generalize y / N = q at h1 h2 h3 ⊢
  subst h1
  by_cases hs : s + 1 = N
  · have e : (s + N * q + 1) / N = q + 1 ∧ (s + N * q + 1) % N = 0 :=
      (Int.ediv_emod_unique hN).2 ⟨by linear_combination -hs, le_refl _, hN⟩
    rw [ite_eq_left (Int.dvd_iff_emod_eq_zero.2 e.2), e.1]
    ring
  · have e : (s + N * q + 1) / N = q ∧ (s + N * q + 1) % N = s + 1 :=
      (Int.ediv_emod_unique hN).2 ⟨by ring, by omega, by omega⟩
    rw [ite_eq_right (by rw [Int.dvd_iff_emod_eq_zero, e.2]; omega), e.1]
    ring

/-- 相邻两面的 `h` 相差至多一时，`[A = B + 1 ∧ N ∣ A - r] - [B = A + 1 ∧ N ∣ B - r] = ⌊(A-r)/N⌋ - ⌊(B-r)/N⌋`。 -/
lemma six_flow_arith {N : ℤ} (hN : 0 < N) {A B r : ℤ} (h : |B - A| ≤ 1) :
    ((if A = B + 1 ∧ N ∣ A - r then 1 else 0) - (if B = A + 1 ∧ N ∣ B - r then 1 else 0) : ℤ) =
      (A - r) / N - (B - r) / N := by
  rw [abs_le] at h
  rcases (by omega : A = B ∨ A = B + 1 ∨ B = A + 1) with e | e | e
  · have i1 : (if A = B + 1 ∧ N ∣ A - r then (1 : ℤ) else 0) = 0 :=
      ite_eq_right (fun h' => absurd h'.1 (by omega))
    have i2 : (if B = A + 1 ∧ N ∣ B - r then (1 : ℤ) else 0) = 0 :=
      ite_eq_right (fun h' => absurd h'.1 (by omega))
    rw [i1, i2, e]
    ring
  · have i1 : (if A = B + 1 ∧ N ∣ A - r then (1 : ℤ) else 0) = if N ∣ A - r then 1 else 0 :=
      if_congr ⟨fun h' => h'.2, fun h' => ⟨e, h'⟩⟩ rfl rfl
    have i2 : (if B = A + 1 ∧ N ∣ B - r then (1 : ℤ) else 0) = 0 :=
      ite_eq_right (fun h' => absurd h'.1 (by omega))
    rw [i1, i2, six_ediv_step hN (A - r) (B - r) (by omega)]
    ring
  · have i1 : (if A = B + 1 ∧ N ∣ A - r then (1 : ℤ) else 0) = 0 :=
      ite_eq_right (fun h' => absurd h'.1 (by omega))
    have i2 : (if B = A + 1 ∧ N ∣ B - r then (1 : ℤ) else 0) = if N ∣ B - r then 1 else 0 :=
      if_congr ⟨fun h' => h'.2, fun h' => ⟨e, h'⟩⟩ rfl rfl
    rw [i1, i2, ← six_ediv_step hN (B - r) (A - r) (by omega)]
    ring

lemma six_sIdx_eq_iff (n : ℕ) (x y : ℤ) : sIdx n x = sIdx n y ↔ ((n : ℤ) + 1) ∣ x - y := by
  rw [Fin.ext_iff, ← Nat.cast_inj (R := ℤ), sIdx_val, sIdx_val,
    Int.emod_eq_emod_iff_emod_sub_eq_zero, ← Int.dvd_iff_emod_eq_zero]

lemma six_sIdx_natCast (n : ℕ) (i : Fin (n + 1)) : sIdx n ((i : ℕ) : ℤ) = i := by
  apply Fin.ext
  have h1 := sIdx_val n ((i : ℕ) : ℤ)
  have h2 : ((i : ℕ) : ℤ) % ((n : ℤ) + 1) = ((i : ℕ) : ℤ) :=
    Int.emod_eq_of_lt (by omega) (by have := i.isLt; omega)
  rw [h2] at h1
  exact_mod_cast h1

namespace SixData

variable (E : SixData τ)

/-- 第 `k` 个经过点。 -/
abbrev sv (k : ℤ) : M.Vertex := E.S.vertex (sIdx E.n k)

lemma sv_eq_iff (x y : ℤ) : E.sv x = E.sv y ↔ ((E.n : ℤ) + 1) ∣ x - y := by
  rw [← six_sIdx_eq_iff]
  exact E.hS.1.eq_iff

/-- `N ≥ 2` 时相邻两个经过点不同。 -/
lemma sv_ne (r : ℤ) : E.sv r ≠ E.sv (r - 1) := by
  rw [Ne, sv_eq_iff, show r - (r - 1) = 1 by ring]
  intro h
  have := Int.le_of_dvd one_pos h
  have := E.N_two
  omega

lemma Lay_congr {r r' : ℤ} (h : ((E.n : ℤ) + 1) ∣ r - r') : E.Lay r = E.Lay r' := by
  classical
  ext d
  unfold Lay
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  refine exists_congr fun z => and_congr_right fun _ => and_congr_right fun _ => ?_
  constructor
  · intro h1
    have := dvd_add h1 h
    rwa [show E.ht (τ.sface E.S (τ.cover.α (d, z))) - r + (r - r') =
      E.ht (τ.sface E.S (τ.cover.α (d, z))) - r' by ring] at this
  · intro h1
    have := dvd_sub h1 h
    rwa [show E.ht (τ.sface E.S (τ.cover.α (d, z))) - r' - (r - r') =
      E.ht (τ.sface E.S (τ.cover.α (d, z))) - r by ring] at this

/-- 扇区里的半边在位置 `sPos k` 的提升在条带 0 中，两侧面的 `h` 属于 `{k-1, k}`。 -/
lemma sector_lift (hτ : τ.IsGood) {k : ℤ} {d : D} (hd : d ∈ E.S.sector (sIdx E.n k)) :
    τ.InStripD E.S (d, τ.sPos E.S k) ∧
      ∀ X, τ.SAt E.S X (d, τ.sPos E.S k) → E.ht X = k - 1 ∨ E.ht X = k := by
  have h0 := inStripD_outC (τ := τ) E.hS k
  have hsv : SameSV E.S (E.S.outC (sIdx E.n k), τ.sPos E.S k) (d, τ.sPos E.S k) :=
    ⟨rfl, (CMap.vert_eq_iff _ _ _).1 ((VFCurve.cut_vert_eq_outC_iff E.hS _ d).2 hd).symm⟩
  have hp : τ.InStripD E.S (d, τ.sPos E.S k) := h0.cylReach (cylReach_of_sameSV hsv)
  refine ⟨hp, fun X hX => ?_⟩
  have h1 := E.ht_near hτ hp hsv.symm hX (Or.inr rfl : τ.SAt E.S (τ.lGap E.S k) _)
  have hq : SameSV E.S (d, τ.sPos E.S k) (M.σ (E.S.inC (sIdx E.n k)), τ.sPos E.S k) := by
    refine ⟨rfl, hsv.2.symm.trans ?_⟩
    rw [← VFCurve.cut_σ_outC E.hS]
    exact (Perm.SameCycle.refl _ _).apply_right
  have e := sface_σ_inC (τ := τ) E.hS (k - 1)
  rw [sub_add_cancel] at e
  have h2 := E.ht_near hτ hp hq hX (Or.inl e.symm)
  rw [E.ht_lGap hτ] at h1 h2
  rw [abs_le] at h1 h2
  omega

/-- 经过点处扇区外的半边在位置 `sPos k + a` 的提升在条带 0 中，两侧面的 `h` 属于 `{k, k+1}`。 -/
lemma R_lift (hτ : τ.IsGood) {k : ℤ} {d : D} (hv : M.vert d = E.sv k)
    (hd : d ∉ E.S.sector (sIdx E.n k)) :
    τ.InStripD E.S (d, τ.sPos E.S k + E.a) ∧
      ∀ X, τ.SAt E.S X (d, τ.sPos E.S k + E.a) → E.ht X = k ∨ E.ht X = k + 1 := by
  have h0 := E.inStripD_inC hτ k
  have hsv : SameSV E.S (E.S.inC (sIdx E.n k), τ.sPos E.S k + E.a) (d, τ.sPos E.S k + E.a) :=
    ⟨rfl, (CMap.vert_eq_iff _ _ _).1 ((VFCurve.cut_vert_eq_inC_iff E.hS _ d).2 ⟨hv, hd⟩).symm⟩
  have hp : τ.InStripD E.S (d, τ.sPos E.S k + E.a) := h0.cylReach (cylReach_of_sameSV hsv)
  refine ⟨hp, fun X hX => ?_⟩
  have hq : SameSV E.S (d, τ.sPos E.S k + E.a) (M.σ (E.S.outC (sIdx E.n k)), τ.sPos E.S k + E.a) := by
    refine ⟨rfl, hsv.2.symm.trans ?_⟩
    rw [← VFCurve.cut_σ_inC E.hS]
    exact (Perm.SameCycle.refl _ _).apply_right
  have h1 := E.ht_near hτ hp hq hX (Or.inl rfl : τ.SAt E.S (τ.rGap E.S E.a k) _)
  have e := sface_α_inC (τ := τ) E.hS E.a (k - 1)
  rw [sub_add_cancel] at e
  have h2 := E.ht_near hτ hp hsv.symm hX (Or.inr e.symm)
  rw [E.ht_rGap hτ] at h1 h2
  rw [abs_le] at h1 h2
  omega

/-! ## 层号 -/

lemma lift_of_mem {d : D} {r : ℤ} (hd : d ∈ E.Lay r) : ∃ z, τ.InStripD E.S (d, z) := by
  classical
  unfold Lay at hd
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd
  obtain ⟨z, hz, -⟩ := hd
  exact ⟨z, hz⟩

lemma lift_of_mem_or {d : D} {r : ℤ} (hd : d ∈ E.Lay r ∨ M.α d ∈ E.Lay r) :
    ∃ z, τ.InStripD E.S (d, z) := by
  rcases hd with hd | hd
  · exact E.lift_of_mem hd
  · obtain ⟨z, hz⟩ := E.lift_of_mem hd
    have := hz.α
    simp only [cover_α_apply, CMap.α_α'] at this
    exact ⟨_, this⟩

/-- 层里半边（或其反向）在条带 0 中的提升两侧，`h` 是 `{t - 1, t}`，`t ≡ r`。 -/
lemma lay_pair (hτ : τ.IsGood) (hZ : τ.ZeroClassBd) {d : D} {z : ℤ × ℤ}
    (hp : τ.InStripD E.S (d, z)) {r : ℤ} (hd : d ∈ E.Lay r ∨ M.α d ∈ E.Lay r) :
    ∃ t, ((E.n : ℤ) + 1) ∣ t - r ∧
      ((E.ht (τ.sface E.S (τ.cover.α (d, z))) = t ∧ E.ht (τ.sface E.S (d, z)) = t - 1) ∨
        (E.ht (τ.sface E.S (τ.cover.α (d, z))) = t - 1 ∧ E.ht (τ.sface E.S (d, z)) = t)) := by
  rcases hd with hd | hd
  · obtain ⟨h1, h2⟩ := (E.mem_Lay_iff hτ hZ hp r).1 hd
    exact ⟨_, h2, Or.inl ⟨rfl, by omega⟩⟩
  · obtain ⟨h1, h2⟩ := (E.α_mem_Lay_iff hτ hZ hp r).1 hd
    exact ⟨_, h2, Or.inr ⟨by omega, rfl⟩⟩

/-- 同一圆柱顶点处的层号模 `N` 相同。 -/
theorem lay_level (hτ : τ.IsGood) (hZ : τ.ZeroClassBd) {d d' : D}
    (h : E.S.cut.vert d = E.S.cut.vert d') {r r' : ℤ}
    (hd : d ∈ E.Lay r ∨ M.α d ∈ E.Lay r) (hd' : d' ∈ E.Lay r' ∨ M.α d' ∈ E.Lay r') :
    ((E.n : ℤ) + 1) ∣ r - r' := by
  obtain ⟨z, hp⟩ := E.lift_of_mem_or hd
  have hsv : SameSV E.S (d, z) (d', z) := ⟨rfl, (CMap.vert_eq_iff _ _ _).1 h⟩
  have hp' : τ.InStripD E.S (d', z) := hp.cylReach (cylReach_of_sameSV hsv)
  obtain ⟨t, ht1, ht2⟩ := E.lay_pair hτ hZ hp hd
  obtain ⟨t', ht1', ht2'⟩ := E.lay_pair hτ hZ hp' hd'
  have a1 := E.ht_near hτ hp hsv (Or.inl rfl : τ.SAt E.S (τ.sface E.S (d, z)) _)
    (Or.inl rfl : τ.SAt E.S (τ.sface E.S (d', z)) _)
  have a2 := E.ht_near hτ hp hsv (Or.inl rfl : τ.SAt E.S (τ.sface E.S (d, z)) _)
    (Or.inr rfl : τ.SAt E.S (τ.sface E.S (τ.cover.α (d', z))) _)
  have a3 := E.ht_near hτ hp hsv (Or.inr rfl : τ.SAt E.S (τ.sface E.S (τ.cover.α (d, z))) _)
    (Or.inl rfl : τ.SAt E.S (τ.sface E.S (d', z)) _)
  have a4 := E.ht_near hτ hp hsv (Or.inr rfl : τ.SAt E.S (τ.sface E.S (τ.cover.α (d, z))) _)
    (Or.inr rfl : τ.SAt E.S (τ.sface E.S (τ.cover.α (d', z))) _)
  rw [abs_le] at a1 a2 a3 a4
  have htt : t = t' := by omega
  subst htt
  have := dvd_sub ht1' ht1
  rwa [show t - r' - (t - r) = r - r' by ring] at this

/-- 扇区里的层号是 `k`。 -/
theorem lay_sector (hτ : τ.IsGood) (hZ : τ.ZeroClassBd) {k : ℤ} {d : D}
    (hd : d ∈ E.S.sector (sIdx E.n k)) {r : ℤ} (h : d ∈ E.Lay r ∨ M.α d ∈ E.Lay r) :
    ((E.n : ℤ) + 1) ∣ r - k := by
  obtain ⟨hp, hX⟩ := E.sector_lift hτ hd
  obtain ⟨t, ht1, ht2⟩ := E.lay_pair hτ hZ hp h
  have b1 := hX _ (Or.inl rfl)
  have b2 := hX _ (Or.inr rfl)
  have htk : t = k := by omega
  subst htk
  exact dvd_sub_comm.1 ht1

/-- 经过点处扇区外的层号是 `k + 1`。 -/
theorem lay_R (hτ : τ.IsGood) (hZ : τ.ZeroClassBd) {k : ℤ} {d : D} (hv : M.vert d = E.sv k)
    (hd : d ∉ E.S.sector (sIdx E.n k)) {r : ℤ} (h : d ∈ E.Lay r ∨ M.α d ∈ E.Lay r) :
    ((E.n : ℤ) + 1) ∣ r - (k + 1) := by
  obtain ⟨hp, hX⟩ := E.R_lift hτ hv hd
  obtain ⟨t, ht1, ht2⟩ := E.lay_pair hτ hZ hp h
  have b1 := hX _ (Or.inl rfl)
  have b2 := hX _ (Or.inr rfl)
  have htk : t = k + 1 := by omega
  subst htk
  exact dvd_sub_comm.1 ht1

/-- 上行边的反向不是上行边。 -/
theorem α_not_mem_Lay (hτ : τ.IsGood) (hZ : τ.ZeroClassBd) {d : D} {r r' : ℤ}
    (hd : d ∈ E.Lay r) : M.α d ∉ E.Lay r' := by
  intro h'
  obtain ⟨z, hp⟩ := E.lift_of_mem hd
  have h1 := ((E.mem_Lay_iff hτ hZ hp r).1 hd).1
  have h2 := ((E.α_mem_Lay_iff hτ hZ hp r').1 h').1
  omega

/-! ## 流量 -/

/-- 单条半边的流量。 -/
lemma flow_Lay_eq (hτ : τ.IsGood) (hZ : τ.ZeroClassBd) {d : D} {z : ℤ × ℤ}
    (hp : τ.InStripD E.S (d, z)) (r : ℤ) :
    M.flow (E.Lay r) d = (E.ht (τ.sface E.S (τ.cover.α (d, z))) - r) / ((E.n : ℤ) + 1) -
      (E.ht (τ.sface E.S (d, z)) - r) / ((E.n : ℤ) + 1) := by
  have hN : (0 : ℤ) < (E.n : ℤ) + 1 := by have := E.N_two; omega
  have hn := E.ht_near hτ hp ⟨rfl, Perm.SameCycle.refl _ _⟩
    (Or.inl rfl : τ.SAt E.S (τ.sface E.S (d, z)) _)
    (Or.inr rfl : τ.SAt E.S (τ.sface E.S (τ.cover.α (d, z))) _)
  unfold CMap.flow
  simp only [E.mem_Lay_iff hτ hZ hp r, E.α_mem_Lay_iff hτ hZ hp r]
  exact six_flow_arith hN hn

/-- `S.cut.σ` 不改变原顶点。 -/
lemma vert_cut_σ (d : D) : M.vert (E.S.cut.σ d) = M.vert d :=
  VFCurve.vert_eq_of_cut_vert_eq (E.S.cut.vert_σ d)

/-- `α (d, z)` 左侧的条带面：普覆面是 `(σ d, z)` 的，圆柱面是 `S.cut.σ d` 的。 -/
lemma sface_cover_α (d : D) (z : ℤ × ℤ) :
    τ.sface E.S (τ.cover.α (d, z)) = (τ.cover.face (M.σ d, z), E.S.cut.face (E.S.cut.σ d)) := by
  refine Prod.ext ?_ ?_
  · show τ.cover.face (τ.cover.α (d, z)) = τ.cover.face (M.σ d, z)
    rw [← τ.cover.face_φ (τ.cover.α (d, z)), CMap.φ_apply, τ.cover.α_α']
    rfl
  · show E.S.cut.face (M.α d) = E.S.cut.face (E.S.cut.σ d)
    rw [← E.S.cut.face_φ (M.α d), CMap.φ_apply, VFCurve.cut_α, M.α_α']

/-- 绕顶点求和的望远镜：前面的面换成 `S.cut.σ` 下一条的前面的面（提升位置在圆柱顶点上不变）。 -/
lemma sum_tele (v : M.Vertex) (z : D → ℤ × ℤ)
    (hzσ : ∀ d, M.vert d = v → z (E.S.cut.σ d) = z d) (G : τ.SFace E.S → ℤ) :
    ∑ d ∈ Finset.univ.filter (fun d => M.vert d = v),
        (G (τ.sface E.S (τ.cover.α (d, z d))) - G (τ.sface E.S (d, z d))) =
      ∑ d ∈ Finset.univ.filter (fun d => M.vert d = v),
        (G (τ.sface E.S (τ.cover.α (d, z d))) - G (τ.sface E.S (E.S.cut.σ d, z d))) := by
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib]
  congr 1
  symm
  refine Finset.sum_equiv E.S.cut.σ (fun d => ?_) (fun d hd => ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, E.vert_cut_σ]
  · rw [hzσ d (Finset.mem_filter.1 hd).2]

/-- **顶点处的流量和**：`[v = s_r] - [v = s_{r-1}]`。 -/
theorem flow_Lay_sum (hτ : τ.IsGood) (hZ : τ.ZeroClassBd) (r : ℤ) (v : M.Vertex) :
    ∑ d ∈ Finset.univ.filter (fun d => M.vert d = v), M.flow (E.Lay r) d =
      (if v = E.sv r then 1 else 0) - (if v = E.sv (r - 1) then 1 else 0) := by
  classical
  have hN : (0 : ℤ) < (E.n : ℤ) + 1 := by have := E.N_two; omega
  have tele : ∀ z : D → ℤ × ℤ, (∀ d, M.vert d = v → τ.InStripD E.S (d, z d)) →
      (∀ d, M.vert d = v → z (E.S.cut.σ d) = z d) →
      ∑ d ∈ Finset.univ.filter (fun d => M.vert d = v), M.flow (E.Lay r) d =
        ∑ d ∈ Finset.univ.filter (fun d => M.vert d = v),
          ((E.ht (τ.sface E.S (τ.cover.α (d, z d))) - r) / ((E.n : ℤ) + 1) -
            (E.ht (τ.sface E.S (E.S.cut.σ d, z d)) - r) / ((E.n : ℤ) + 1)) := by
    intro z hz hzσ
    rw [Finset.sum_congr rfl (fun d hd =>
      E.flow_Lay_eq hτ hZ (hz d (Finset.mem_filter.1 hd).2) r)]
    exact E.sum_tele v z hzσ (fun X => (E.ht X - r) / ((E.n : ℤ) + 1))
  have hzero : ∀ c (w : ℤ × ℤ), E.S.cut.σ c = M.σ c →
      τ.sface E.S (τ.cover.α (c, w)) = τ.sface E.S (E.S.cut.σ c, w) := by
    intro c w h
    rw [E.sface_cover_α]
    show _ = (τ.cover.face (E.S.cut.σ c, w), E.S.cut.face (E.S.cut.σ c))
    rw [h]
  by_cases hv : ∃ i, v = E.S.vertex i
  · obtain ⟨i, rfl⟩ := hv
    obtain ⟨k, rfl⟩ : ∃ k : ℤ, sIdx E.n k = i := ⟨_, six_sIdx_natCast E.n i⟩
    set i := sIdx E.n k with hi
    let z : D → ℤ × ℤ := fun d => if d ∈ E.S.sector i then τ.sPos E.S k else τ.sPos E.S k + E.a
    have hz : ∀ d, M.vert d = E.S.vertex i → τ.InStripD E.S (d, z d) := by
      intro d hd
      by_cases hs : d ∈ E.S.sector i
      · simp only [z, ite_eq_left hs]
        exact (E.sector_lift hτ hs).1
      · simp only [z, ite_eq_right hs]
        exact (E.R_lift hτ hd hs).1
    have hzσ : ∀ d, M.vert d = E.S.vertex i → z (E.S.cut.σ d) = z d := by
      intro d _
      by_cases hs : d ∈ E.S.sector i
      · simp only [z, ite_eq_left hs, ite_eq_left (VFCurve.cut_σ_mem_sector E.hS hs)]
      · have hs' : E.S.cut.σ d ∉ E.S.sector i := by
          intro h
          apply hs
          rw [← VFCurve.cut_vert_eq_outC_iff E.hS] at h ⊢
          rw [← h, E.S.cut.vert_σ]
        simp only [z, ite_eq_right hs, ite_eq_right hs']
    have hσc : ∀ c, M.vert c = E.S.vertex i → c ≠ E.S.outC i → c ≠ E.S.inC i →
        E.S.cut.σ c = M.σ c := by
      intro c hc h1 h2
      refine VFCurve.cut_σ_of_ne (fun j => ⟨fun h => ?_, fun h => ?_⟩)
      · have hj : j = i :=
          E.hS.1 ((VFCurve.vert_inC E.S j).symm.trans ((congrArg M.vert h).symm.trans hc))
        subst hj
        exact h2 h
      · have hj : j = i :=
          E.hS.1 ((VFCurve.vert_outC E.S j).symm.trans ((congrArg M.vert h).symm.trans hc))
        subst hj
        exact h1 h
    rw [tele z hz hzσ, Finset.sum_eq_add (E.S.outC i) (E.S.inC i) (E.S.ne i).symm ?_ ?_ ?_]
    · have zo : z (E.S.outC i) = τ.sPos E.S k := ite_eq_left (VFCurve.outC_mem_sector i)
      have zi : z (E.S.inC i) = τ.sPos E.S k + E.a := ite_eq_right (VFCurve.inC_not_mem_sector i)
      rw [zo, zi, VFCurve.cut_σ_outC E.hS, VFCurve.cut_σ_inC E.hS]
      have e1 : τ.sface E.S (τ.cover.α (E.S.outC i, τ.sPos E.S k)) = τ.lGap E.S k := rfl
      have e2 : τ.sface E.S (M.σ (E.S.inC i), τ.sPos E.S k) = τ.lGap E.S (k - 1) := by
        have := sface_σ_inC (τ := τ) E.hS (k - 1)
        rwa [sub_add_cancel] at this
      have e3 : τ.sface E.S (τ.cover.α (E.S.inC i, τ.sPos E.S k + E.a)) =
          τ.rGap E.S E.a (k - 1) := by
        have := sface_α_inC (τ := τ) E.hS E.a (k - 1)
        rwa [sub_add_cancel] at this
      have e4 : τ.sface E.S (M.σ (E.S.outC i), τ.sPos E.S k + E.a) = τ.rGap E.S E.a k := rfl
      rw [e1, e2, e3, e4, E.ht_lGap hτ, E.ht_lGap hτ, E.ht_rGap hτ, E.ht_rGap hτ, sub_add_cancel]
      have c1 : (k - r) / ((E.n : ℤ) + 1) - (k - 1 - r) / ((E.n : ℤ) + 1) =
          if E.S.vertex i = E.sv r then 1 else 0 := by
        rw [six_ediv_step hN (k - r) (k - 1 - r) (by ring)]
        exact if_congr (E.sv_eq_iff k r).symm rfl rfl
      have c2 : (k + 1 - r) / ((E.n : ℤ) + 1) - (k - r) / ((E.n : ℤ) + 1) =
          if E.S.vertex i = E.sv (r - 1) then 1 else 0 := by
        rw [six_ediv_step hN (k + 1 - r) (k - r) (by ring)]
        refine if_congr ?_ rfl rfl
        rw [E.sv_eq_iff, show k - (r - 1) = k + 1 - r by ring]
      rw [← c1, ← c2]
      ring
    · intro c hc hne
      have hcv := (Finset.mem_filter.1 hc).2
      rw [hzero c (z c) (hσc c hcv hne.1 hne.2), sub_self]
    · intro h
      exact (h (Finset.mem_filter.2 ⟨Finset.mem_univ _, VFCurve.vert_outC E.S i⟩)).elim
    · intro h
      exact (h (Finset.mem_filter.2 ⟨Finset.mem_univ _, VFCurve.vert_inC E.S i⟩)).elim
  · push Not at hv
    rw [ite_eq_right (hv _), ite_eq_right (hv _), sub_self]
    have hσc : ∀ c, M.vert c = v → E.S.cut.σ c = M.σ c := by
      intro c hc
      refine VFCurve.cut_σ_of_ne (fun j => ⟨fun h => hv j ?_, fun h => hv j ?_⟩)
      · rw [← hc, h]; rfl
      · rw [← hc, h]; exact VFCurve.vert_outC E.S j
    by_cases hex : ∃ d0 z0, M.vert d0 = v ∧ τ.InStripD E.S (d0, z0)
    · obtain ⟨d0, z0, hd0, hp0⟩ := hex
      have hz : ∀ d, M.vert d = v → τ.InStripD E.S (d, z0) := by
        intro d hd
        have hc : E.S.cut.vert d0 = E.S.cut.vert d :=
          (VFCurve.cut_vert_eq_iff_of_not (fun i h => hv i (hd0.symm.trans h)) d).2
            (hd0.trans hd.symm)
        exact hp0.cylReach (cylReach_of_sameSV ⟨rfl, (CMap.vert_eq_iff _ _ _).1 hc⟩)
      rw [tele (fun _ => z0) hz (fun _ _ => rfl)]
      refine Finset.sum_eq_zero fun d hd => ?_
      rw [hzero d z0 (hσc d (Finset.mem_filter.1 hd).2), sub_self]
    · push Not at hex
      refine Finset.sum_eq_zero fun d hd => ?_
      have hdv := (Finset.mem_filter.1 hd).2
      have h1 : d ∉ E.Lay r := fun h => by
        obtain ⟨z, hz⟩ := E.lift_of_mem h
        exact hex d z hdv hz
      have h2 : M.α d ∉ E.Lay r := fun h => by
        obtain ⟨z, hz⟩ := E.lift_of_mem_or (Or.inr h)
        exact hex d z hdv hz
      simp [CMap.flow, h1, h2]

end SixData

end GNW.CMap.TorusCoords
