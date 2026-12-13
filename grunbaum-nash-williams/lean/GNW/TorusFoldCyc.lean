module

public import GNW.TorusFamily

@[expose] public section

/-!
# 紧围线上相邻顶点属于不同的圈（PROOF.md 4.1「槽号模 k 就是原圈号」）

`A` 是圈组，各圈同类 `a`，共 `k` 个圈；闭曲线 `S` 经过 `n + 1` 个顶点，与 `A` 的交数为 `n + 1`
（紧围线）。则

* `S` 的每个扇区上 `A` 的流量和恰为 `1`（每个经过的顶点都在 `A` 上，且同向穿过）；
* 若 `S` 的第 `i`、`j` 个顶点在 `A` 的同一个圈上，则 `k ∣ i − j`。

后者的证明：对圈 `C`，`A − k·C` 的类为零，普覆面高 `h_A − k·h_C` 是周期的，即 `M` 上的面函数 `ψ`；
沿 `C` 的一侧 `ψ` 不变；沿 `S` 每过一个顶点 `ψ` 加 `1 − k·[该点在 C 上]`，模 `k` 加一。
-/

open Equiv Function

set_option linter.unusedSectionVars false

namespace GNW.CMap.TorusCoords

variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D} {τ : M.TorusCoords}

namespace FoldCyc

open FamHeight

/-- 扇区里的半边都在曲线的第 `i` 个顶点处。 -/
lemma vert_of_mem_sector {n : ℕ} (S : M.VFCurve n) (i : Fin (n + 1)) {d : D}
    (hd : d ∈ S.sector i) : M.vert d = M.vert (S.inC i) := by
  obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hd
  exact vert_pow _ _

lemma mem_sector {n : ℕ} (S : M.VFCurve n) (i : Fin (n + 1)) {j : ℕ} (hj : j < S.sectorLen i) :
    (M.σ ^ (j + 1)) (S.inC i) ∈ S.sector i :=
  Finset.mem_image.2 ⟨j, Finset.mem_range.2 hj, rfl⟩

lemma sum_ind_le_one {A : Finset D} (hA : M.IsFamily A) {n : ℕ} (S : M.VFCurve n)
    (i : Fin (n + 1)) : ∑ d ∈ S.sector i, (if d ∈ A then (1 : ℤ) else 0) ≤ 1 := by
  calc ∑ d ∈ S.sector i, (if d ∈ A then (1 : ℤ) else 0)
      = (((S.sector i).filter (· ∈ A)).card : ℤ) := by rw [Finset.sum_boole]
    _ ≤ ((A.filter fun d => M.vert d = M.vert (S.inC i)).card : ℤ) := by
        exact_mod_cast Finset.card_le_card fun d hd => by
          rw [Finset.mem_filter] at hd ⊢
          exact ⟨hd.2, vert_of_mem_sector S i hd.1⟩
    _ ≤ 1 := by exact_mod_cast hA.out_le _

lemma sum_flow_eq (A : Finset D) {n : ℕ} (S : M.VFCurve n) (i : Fin (n + 1)) :
    ∑ d ∈ S.sector i, M.flow A d = ∑ d ∈ S.sector i, (if d ∈ A then (1 : ℤ) else 0) -
      ∑ d ∈ S.sector i, (if M.α d ∈ A then (1 : ℤ) else 0) := by
  unfold flow
  rw [Finset.sum_sub_distrib]

/-- 圈组在每个扇区上的流量和至多为 `1`。 -/
lemma sector_flow_le_one {A : Finset D} (hA : M.IsFamily A) {n : ℕ} (S : M.VFCurve n)
    (i : Fin (n + 1)) : ∑ d ∈ S.sector i, M.flow A d ≤ 1 := by
  rw [sum_flow_eq]
  have h1 := sum_ind_le_one hA S i
  have h2 : 0 ≤ ∑ d ∈ S.sector i, (if M.α d ∈ A then (1 : ℤ) else 0) :=
    Finset.sum_nonneg fun d _ => by split_ifs <;> norm_num
  linarith

/-- 流量和为 `1` 的扇区里没有 `A` 的入半边的反向。 -/
lemma α_not_mem_of_sector {A : Finset D} (hA : M.IsFamily A) {n : ℕ} (S : M.VFCurve n)
    (i : Fin (n + 1)) (h1 : ∑ d ∈ S.sector i, M.flow A d = 1) {d : D} (hd : d ∈ S.sector i) :
    M.α d ∉ A := by
  intro hαd
  rw [sum_flow_eq] at h1
  have h2 := sum_ind_le_one hA S i
  have h3 : (if M.α d ∈ A then (1 : ℤ) else 0) ≤
      ∑ x ∈ S.sector i, (if M.α x ∈ A then (1 : ℤ) else 0) :=
    Finset.single_le_sum (f := fun x => if M.α x ∈ A then (1 : ℤ) else 0)
      (fun x _ => by split_ifs <;> norm_num) hd
  simp only [hαd, ↓reduceIte] at h3
  linarith

/-- 流量和为 `1` 的扇区里有 `A` 的半边。 -/
lemma exists_mem_sector {A : Finset D} {n : ℕ} (S : M.VFCurve n) (i : Fin (n + 1))
    (h1 : ∑ d ∈ S.sector i, M.flow A d = 1) : ∃ d ∈ S.sector i, d ∈ A := by
  by_contra hne
  have h0 : ∑ d ∈ S.sector i, M.flow A d ≤ 0 := by
    refine Finset.sum_nonpos fun d hd => ?_
    have : d ∉ A := fun hdA => hne ⟨d, hd, hdA⟩
    unfold flow
    simp only [this, ↓reduceIte]
    split_ifs <;> norm_num
  linarith

end FoldCyc

open FoldCyc FamHeight

/-- 紧围线的每个扇区上 `A` 的流量和为 `1`。 -/
theorem sector_flow_eq_one (hτ : τ.IsGood) {A : Finset D} (hA : M.IsFamily A) {n : ℕ}
    (S : M.VFCurve n) (hSA : ((n + 1 : ℕ) : ℤ) = det (τ.cls A) (τ.curveCls S)) (i : Fin (n + 1)) :
    ∑ d ∈ S.sector i, M.flow A d = 1 := by
  have hcr := hτ.1 n S A hA.balanced
  unfold VFCurve.crossing at hcr
  rw [← hSA] at hcr
  have hle : ∀ j ∈ (Finset.univ : Finset (Fin (n + 1))), 0 ≤ 1 - ∑ d ∈ S.sector j, M.flow A d :=
    fun j _ => sub_nonneg.2 (sector_flow_le_one hA S j)
  have h0 : ∑ j, (1 - ∑ d ∈ S.sector j, M.flow A d) = 0 := by
    rw [Finset.sum_sub_distrib, hcr]
    simp
  have := (Finset.sum_eq_zero_iff_of_nonneg hle).1 h0 i (Finset.mem_univ _)
  linarith

/-- 紧围线经过的每个顶点都在 `A` 上。 -/
theorem exists_mem_vertex (hτ : τ.IsGood) {A : Finset D} (hA : M.IsFamily A) {n : ℕ}
    (S : M.VFCurve n) (hSA : ((n + 1 : ℕ) : ℤ) = det (τ.cls A) (τ.curveCls S)) (i : Fin (n + 1)) :
    ∃ d ∈ A, M.vert d = S.vertex i := by
  obtain ⟨d, hd, hdA⟩ := exists_mem_sector S i (sector_flow_eq_one hτ hA S hSA i)
  exact ⟨d, hdA, vert_of_mem_sector S i hd⟩

/-- **同一个圈上的两个顶点，下标模 `k` 同余。** -/
theorem dvd_sub_of_mem_cyc (hτ : τ.IsGood) {A : Finset D} (hA : M.IsFamily A) {a : ℤ × ℤ}
    (hcyc : ∀ C ∈ M.famCycles A, τ.cls C = a) {k : ℕ} (hk : (M.famCycles A).card = k) {n : ℕ}
    (S : M.VFCurve n) (hSA : ((n + 1 : ℕ) : ℤ) = det (τ.cls A) (τ.curveCls S))
    {C : Finset D} (hC : C ∈ M.famCycles A) {i j : Fin (n + 1)}
    (hi : ∃ d ∈ C, M.vert d = S.vertex i) (hj : ∃ d ∈ C, M.vert d = S.vertex j) :
    (k : ℤ) ∣ (i : ℤ) - (j : ℤ) := by
  classical
  obtain ⟨hCcyc, hCA⟩ := hA.mem_famCycles hC
  have hCf : M.IsFamily C := hCcyc.isFamily
  -- `cls A = k • a`
  have hclsA : τ.cls A = k • a := by
    rw [cls_eq_sum_famCycles hA, Finset.sum_congr rfl hcyc, Finset.sum_const, hk]
  have hdetA : ∀ w, det (τ.cls A) w = (k : ℤ) * det (τ.cls C) w := by
    intro w
    rw [hclsA, hcyc C hC]
    unfold det
    rw [Prod.smul_fst, Prod.smul_snd, nsmul_eq_mul, nsmul_eq_mul]
    ring
  -- 两个面高
  obtain ⟨hgA, hσA, hshA⟩ := exists_height hτ A hA.balanced
  obtain ⟨hgC, hσC, hshC⟩ := exists_height hτ C hCf.balanced
  obtain ⟨PA, hPA⟩ : ∃ P : D → ℤ, ∀ d, P d = hgA (τ.cover.face (d, 0)) := ⟨_, fun _ => rfl⟩
  obtain ⟨PC, hPC⟩ : ∃ P : D → ℤ, ∀ d, P d = hgC (τ.cover.face (d, 0)) := ⟨_, fun _ => rfl⟩
  have hPAσ : ∀ x, PA (M.σ x) = PA x + M.flow A x := by
    intro x; rw [hPA, hPA]; exact hgt_σ hσA x
  have hPCσ : ∀ x, PC (M.σ x) = PC x + M.flow C x := by
    intro x; rw [hPC, hPC]; exact hgt_σ hσC x
  have hPAφ : ∀ d, PA d = PA (M.σ (M.α d)) + det (τ.cls A) (τ.ω d) := by
    intro d; rw [hPA, hPA]; exact hgt_φ hshA d
  have hPCφ : ∀ d, PC d = PC (M.σ (M.α d)) + det (τ.cls C) (τ.ω d) := by
    intro d; rw [hPC, hPC]; exact hgt_φ hshC d
  -- `Ψ = P_A - k P_C` 是 `M` 上的面函数
  obtain ⟨f, hfdef⟩ : ∃ f : D → ℤ, ∀ x, f x = M.flow A x - (k : ℤ) * M.flow C x :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨Ψ, hΨ⟩ : ∃ Ψ : D → ℤ, ∀ d, Ψ d = PA d - (k : ℤ) * PC d := ⟨_, fun _ => rfl⟩
  have hΨσ : ∀ x, Ψ (M.σ x) = Ψ x + f x := by
    intro x; rw [hΨ, hΨ, hPAσ, hPCσ, hfdef]; ring
  have hΨφ : ∀ d, Ψ (M.φ d) = Ψ d := by
    intro d
    have e1 := hPAφ d
    have e2 := hPCφ d
    rw [hdetA] at e1
    rw [hΨ, hΨ, M.φ_apply]
    linear_combination -e1 + (k : ℤ) * e2
  have hΨface : ∀ x y, M.face x = M.face y → Ψ x = Ψ y := fun x y h =>
    sameCycle_const hΨφ ((M.face_eq_iff x y).1 h)
  -- 沿 `C` 的一侧 `Ψ` 不变
  have hΨnext : ∀ d ∈ C, Ψ (M.famNext C d) = Ψ d := by
    intro d hd
    have e1 := walk hA hPAσ (hCA hd)
    have e2 := walk hCf hPCσ hd
    have e3 := hA.famNext_of_subset hCf hCA hd
    rw [← hΨφ d, M.φ_apply, hΨ, hΨ, e2, e3, e1]
  obtain ⟨d₀, hd₀C, hd₀v⟩ := hi
  have hΨC : ∀ d ∈ C, Ψ d = Ψ d₀ := by
    intro d hd
    obtain ⟨t, rfl⟩ := hCcyc.exists_iterate hd₀C hd
    clear hd
    induction t with
    | zero => rfl
    | succ t ih =>
      rw [Function.iterate_succ_apply', hΨnext _ (hCf.famNext_iterate_mem hd₀C t), ih]
  -- 角上的值 `Φ c = Ψ (σ c)`
  obtain ⟨Φ, hΦdef⟩ : ∃ Φ : D → ℤ, ∀ c, Φ c = Ψ (M.σ c) := ⟨_, fun _ => rfl⟩
  have hΦ : ∀ c, Φ (M.σ c) = Φ c + f (M.σ c) := by
    intro c; rw [hΦdef, hΦdef, hΨσ]
  have hsec : ∀ i, Φ (S.outC i) = Φ (S.inC i) + ∑ d ∈ S.sector i, f d := by
    intro i
    rw [S.sum_sector f i, ← S.pow_sectorLen i, potential_pow' hΦ]
  -- 沿 `S` 每过一个顶点，`Φ` 模 `k` 加一
  have hstep : ∀ i : Fin (n + 1), (k : ℤ) ∣ Φ (S.inC (i + 1)) - Φ (S.inC i) - 1 := by
    intro i
    have e1 : Φ (S.outC i) = Φ (S.inC (i + 1)) := by
      rw [hΦdef, hΦdef]
      exact hΨface _ _ (S.same_face i)
    have e2 := hsec i
    have e3 : ∑ d ∈ S.sector i, f d =
        ∑ d ∈ S.sector i, M.flow A d - (k : ℤ) * ∑ d ∈ S.sector i, M.flow C d := by
      simp only [hfdef]
      rw [Finset.sum_sub_distrib, Finset.mul_sum]
    rw [sector_flow_eq_one hτ hA S hSA i] at e3
    refine ⟨-∑ d ∈ S.sector i, M.flow C d, ?_⟩
    rw [← e1, e2, e3]
    ring
  have hind : ∀ i : Fin (n + 1), (k : ℤ) ∣ Φ (S.inC i) - Φ (S.inC 0) - ((i : ℕ) : ℤ) := by
    intro i
    induction i using Fin.induction with
    | zero => simp
    | succ i ih =>
      have h1 := hstep i.castSucc
      rw [Fin.coeSucc_eq_succ] at h1
      have h2 := dvd_add h1 ih
      convert h2 using 1
      simp only [Fin.val_succ, Fin.val_castSucc]
      push_cast
      ring
  -- `C` 上的顶点处 `Φ (inC i)` 取同一值
  have hon : ∀ i : Fin (n + 1), (∃ d ∈ C, M.vert d = S.vertex i) → Φ (S.inC i) = Ψ d₀ := by
    rintro i ⟨o, hoC, hov⟩
    have hs1 := sector_flow_eq_one hτ hA S hSA i
    obtain ⟨o', ho'sec, ho'A⟩ := exists_mem_sector S i hs1
    have hoo' : o' = o :=
      hA.out_unique ho'A (hCA hoC) ((vert_of_mem_sector S i ho'sec).trans hov.symm)
    have ho'C : o' ∈ C := hoo' ▸ hoC
    obtain ⟨r, hr, hro⟩ := Finset.mem_image.1 ho'sec
    have hrm : r < S.sectorLen i := Finset.mem_range.1 hr
    have hex : ∃ r, (M.σ ^ (r + 1)) (S.inC i) = o' := ⟨r, hro⟩
    have hr₀spec : (M.σ ^ (Nat.find hex + 1)) (S.inC i) = o' := Nat.find_spec hex
    have hr₀le : Nat.find hex ≤ r := Nat.find_min' hex hro
    have hz : ∀ j ∈ Finset.range (Nat.find hex), f ((M.σ ^ (j + 1)) (S.inC i)) = 0 := by
      intro j hj
      have hj' := Finset.mem_range.1 hj
      have hxsec : (M.σ ^ (j + 1)) (S.inC i) ∈ S.sector i := mem_sector S i (by omega)
      have hαx : M.α ((M.σ ^ (j + 1)) (S.inC i)) ∉ A := α_not_mem_of_sector hA S i hs1 hxsec
      have hxo : (M.σ ^ (j + 1)) (S.inC i) ≠ o' := Nat.find_min hex hj'
      have hxA : (M.σ ^ (j + 1)) (S.inC i) ∉ A := fun hxA => hxo (hA.out_unique hxA ho'A
        ((vert_of_mem_sector S i hxsec).trans (vert_of_mem_sector S i ho'sec).symm))
      have hxC : (M.σ ^ (j + 1)) (S.inC i) ∉ C := fun h => hxA (hCA h)
      have hαxC : M.α ((M.σ ^ (j + 1)) (S.inC i)) ∉ C := fun h => hαx (hCA h)
      rw [hfdef]
      simp [flow, hxA, hαx, hxC, hαxC]
    have hfo : f o' = 1 - k := by
      rw [hfdef]
      simp [flow, ho'A, hA.α_not_mem _ ho'A, ho'C, hCf.α_not_mem _ ho'C]
    have e1 := potential_pow' hΦ (Nat.find hex + 1) (S.inC i)
    rw [Finset.sum_range_succ, Finset.sum_eq_zero hz, hr₀spec, hfo] at e1
    have e2 : Φ o' = Ψ o' + f o' := by rw [hΦdef, hΨσ]
    rw [hfo] at e2
    rw [← hΨC o' ho'C]
    linarith
  have hYi := hon i ⟨d₀, hd₀C, hd₀v⟩
  have hYj := hon j hj
  have h := dvd_sub (hind j) (hind i)
  convert h using 1
  rw [hYi, hYj]
  ring

end GNW.CMap.TorusCoords
