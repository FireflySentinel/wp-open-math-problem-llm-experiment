module

public import GNW.Embedding

@[expose] public section

/-!
# 环面地图的 `ℤ²` 坐标、同调类与交数：定义与基本引理

* `GNW.det x y = x.1 * y.2 - x.2 * y.1`，即 `[x, y]`。
* `CMap.TorusCoords`：半边上的 `ℤ²` 值 `ω`，`ω (α d) = - ω d`，每个面上之和为零
  （即普覆中沿半边走一步的位移）。
* 有向圈组 `C : Finset D`：`flow C d = [d ∈ C] - [α d ∈ C]`，`Balanced C` 为每点入出相等，
  `τ.cls C = ∑ d ∈ C, ω d`。一般的整系数链用重数 `n : D → ℤ` 表示：`flowN n d = n d - n (α d)`。
* 只在顶点处碰图的闭曲线 `S : M.VFCurve n` 的扇区 `S.sector i`（从 `σ (inC i)` 沿 `σ` 走到
  `outC i`，含两端）、交数 `S.crossing C`，以及曲线的类 `τ.curveCls S`。
* 普覆 `τ.cover : CMap (D × ℤ × ℤ)` 与平移 `τ.shiftFace`。
* 置换轨道上的势：若 `h` 在 `π` 的每条轨道上和为零，则有 `G` 使 `G (π d) = G d + h d`。
-/

open Equiv Function

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace GNW

/-- 二维整向量的行列式 `[x, y]`。 -/
def det (x y : ℤ × ℤ) : ℤ := x.1 * y.2 - x.2 * y.1

lemma det_add_right (x y z : ℤ × ℤ) : det x (y + z) = det x y + det x z := by
  simp only [det, Prod.fst_add, Prod.snd_add]; ring

lemma det_add_left (x y z : ℤ × ℤ) : det (x + y) z = det x z + det y z := by
  simp only [det, Prod.fst_add, Prod.snd_add]; ring

lemma det_neg_right (x y : ℤ × ℤ) : det x (-y) = - det x y := by
  simp only [det, Prod.fst_neg, Prod.snd_neg]; ring

lemma det_neg_left (x y : ℤ × ℤ) : det (-x) y = - det x y := by
  simp only [det, Prod.fst_neg, Prod.snd_neg]; ring

lemma det_sub_right (x y z : ℤ × ℤ) : det x (y - z) = det x y - det x z := by
  simp only [det, Prod.fst_sub, Prod.snd_sub]; ring

lemma det_zero_right (x : ℤ × ℤ) : det x 0 = 0 := by simp [det]

lemma det_zero_left (x : ℤ × ℤ) : det 0 x = 0 := by simp [det]

lemma det_sum_right {ι : Type*} (s : Finset ι) (x : ℤ × ℤ) (f : ι → ℤ × ℤ) :
    det x (∑ i ∈ s, f i) = ∑ i ∈ s, det x (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [det_zero_right]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, det_add_right, ih]

lemma det_self (x : ℤ × ℤ) : det x x = 0 := by simp only [det]; ring

/-! ## 置换轨道上的势 -/

section Potential

variable {D : Type*} [Fintype D] [DecidableEq D] {A : Type*} [AddCommGroup A]

omit [Fintype D] [DecidableEq D] in
/-- 势沿 `π` 走 `k` 步：`G (π^k d) = G d + ∑_{j<k} h (π^j d)`。 -/
lemma potential_pow {π : Perm D} {h G : D → A} (hG : ∀ d, G (π d) = G d + h d) (k : ℕ)
    (d : D) : G ((π ^ k) d) = G d + ∑ j ∈ Finset.range k, h ((π ^ j) d) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Perm.mul_apply, hG, ih, Finset.sum_range_succ, add_assoc]

omit [Fintype D] [DecidableEq D] in
/-- 势沿 `π` 走 `k` 步的另一种写法：`G (π^k d) = G d + ∑_{j<k} h (π^(j+1) d)`，
其中 `G (π d) = G d + h (π d)`。 -/
lemma potential_pow' {π : Perm D} {h G : D → A} (hG : ∀ d, G (π d) = G d + h (π d)) (k : ℕ)
    (d : D) : G ((π ^ k) d) = G d + ∑ j ∈ Finset.range k, h ((π ^ (j + 1)) d) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Perm.mul_apply, hG, ih, Finset.sum_range_succ, add_assoc, ← Perm.mul_apply,
      ← pow_succ']

/-- 置换轨道上的势：若 `h` 在 `π` 的每条轨道上和为零，则有 `G` 使 `G (π d) = G d + h d`。 -/
theorem exists_potential (π : Perm D) (h : D → A)
    (hsum : ∀ d, ∑ x ∈ Finset.univ.filter (fun x => π.SameCycle d x), h x = 0) :
    ∃ G : D → A, ∀ d, G (π d) = G d + h d := by
  classical
  -- 每条轨道取一个基点
  let b : D → D := fun d => (Quotient.mk (Perm.SameCycle.setoid π) d).out
  have hb : ∀ d, π.SameCycle (b d) d := fun d =>
    Quotient.exact (Quotient.out_eq (Quotient.mk (Perm.SameCycle.setoid π) d))
  have hbπ : ∀ d, b (π d) = b d := by
    intro d
    show (Quotient.mk (Perm.SameCycle.setoid π) (π d)).out =
      (Quotient.mk (Perm.SameCycle.setoid π) d).out
    congr 1
    exact Quotient.sound (Perm.SameCycle.refl π d).apply_right.symm
  have hex : ∀ d, ∃ k : ℕ, (π ^ k) (b d) = d := fun d => (hb d).exists_nat_pow_eq
  let k : D → ℕ := fun d => Nat.find (hex d)
  have hk : ∀ d, (π ^ k d) (b d) = d := fun d => Nat.find_spec (hex d)
  have hkmin : ∀ d m, m < k d → (π ^ m) (b d) ≠ d := fun d m hm => Nat.find_min (hex d) hm
  refine ⟨fun d => ∑ j ∈ Finset.range (k d), h ((π ^ j) (b d)), fun d => ?_⟩
  simp only
  rw [hbπ]
  set β := b d with hβ
  set K := k d with hK
  by_cases hd : π d = β
  · -- 走完一整圈
    have hk0 : k (π d) = 0 := by
      apply Nat.eq_zero_of_le_zero
      apply Nat.find_min' (hex (π d))
      show (π ^ 0) (b (π d)) = π d
      rw [pow_zero, Perm.one_apply, hbπ, hd]
    rw [hk0, Finset.sum_range_zero]
    have hper : (π ^ (K + 1)) β = β := by
      rw [pow_succ', Perm.mul_apply, hk d, hd]
    -- 轨道恰为 `π^j β`，`j ≤ K`
    have hinj : Set.InjOn (fun j => (π ^ j) β) (Finset.range (K + 1) : Set ℕ) := by
      intro i hi j hj hij
      simp only [Finset.coe_range, Set.mem_Iio] at hi hj
      by_contra hne
      have key : ∀ i j, i < j → j < K + 1 → (π ^ i) β = (π ^ j) β → False := by
        intro i j hij' hj' heq
        obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_lt hij'
        have h1 : (π ^ (p + 1)) β = β := by
          have : (π ^ i) ((π ^ (p + 1)) β) = (π ^ i) β := by
            have e : i + (p + 1) = i + p + 1 := by omega
            rw [← Perm.mul_apply, ← pow_add, e, ← heq]
          exact (π ^ i).injective this
        have h2 : (π ^ (K - (p + 1))) β = d := by
          have : (π ^ K) β = (π ^ (K - (p + 1))) ((π ^ (p + 1)) β) := by
            rw [← Perm.mul_apply, ← pow_add]; congr 2; omega
          rw [h1] at this; rw [← this]; exact hk d
        exact hkmin d _ (by omega) h2
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · exact key i j hlt hj hij
      · exact key j i hlt hi hij.symm
    have himage : (Finset.range (K + 1)).image (fun j => (π ^ j) β) =
        Finset.univ.filter (fun x => π.SameCycle d x) := by
      ext x
      simp only [Finset.mem_image, Finset.mem_range, Finset.mem_filter, Finset.mem_univ,
        true_and]
      constructor
      · rintro ⟨j, -, rfl⟩
        exact (hb d).symm.trans ⟨j, by simp [hβ]⟩
      · intro hx
        obtain ⟨m, hm⟩ := ((hb d).trans hx).exists_nat_pow_eq
        refine ⟨m % (K + 1), Nat.mod_lt _ (Nat.succ_pos _), ?_⟩
        rw [← hm]
        conv_rhs => rw [← Nat.div_add_mod m (K + 1)]
        rw [pow_add, Perm.mul_apply, pow_mul]
        have : ∀ q : ℕ, ((π ^ (K + 1)) ^ q) ((π ^ (m % (K + 1))) β) = (π ^ (m % (K + 1))) β := by
          intro q
          induction q with
          | zero => simp
          | succ q ihq =>
            rw [pow_succ, Perm.mul_apply]
            have : (π ^ (K + 1)) ((π ^ (m % (K + 1))) β) = (π ^ (m % (K + 1))) β := by
              rw [← Perm.mul_apply, ← pow_add, add_comm, pow_add, Perm.mul_apply, hper]
            rw [this, ihq]
        rw [this]
    have hsum' := hsum d
    rw [← himage, Finset.sum_image hinj] at hsum'
    rw [← hsum', Finset.sum_range_succ, hk d]
  · -- 还没走完一圈
    have hk1 : k (π d) = K + 1 := by
      rw [Nat.find_eq_iff]
      refine ⟨by rw [hbπ, pow_succ', Perm.mul_apply, hk d], fun m hm => ?_⟩
      rw [hbπ]
      rcases m with _ | m
      · simpa [← hβ] using Ne.symm hd
      · intro hm'
        rw [pow_succ', Perm.mul_apply] at hm'
        exact hkmin d m (by omega) (π.injective hm')
    rw [hk1, Finset.sum_range_succ, hk d]

end Potential

namespace CMap

variable {D : Type*} [Fintype D] [DecidableEq D] (M : CMap D)

/-! ## 环面坐标 -/

/-- 环面坐标：每个半边的 `ℤ²` 位移 `ω`，反向取负，每个面（`φ` 轨道）上之和为零。 -/
structure TorusCoords where
  /-- 半边的位移。 -/
  ω : D → ℤ × ℤ
  ω_α : ∀ d, ω (M.α d) = -ω d
  ω_face : ∀ F : M.Face, ∑ d ∈ Finset.univ.filter (fun d => M.face d = F), ω d = 0

/-- 有向圈组 `C` 在半边 `d` 上的流量（`ℤ` 值）。 -/
def flow (C : Finset D) (d : D) : ℤ :=
  (if d ∈ C then 1 else 0) - (if M.α d ∈ C then 1 else 0)

/-- 每个顶点处，`C` 中尾为 `v` 的半边数等于头为 `v` 的半边数。 -/
def Balanced (C : Finset D) : Prop :=
  ∀ v : M.Vertex, (C.filter fun d => M.vert d = v).card = (C.filter fun d => M.head d = v).card

/-! ### 整系数链（用重数表示） -/

/-- 重数 `n` 表示的链在半边 `d` 上的流量。 -/
def flowN (n : D → ℤ) (d : D) : ℤ := n d - n (M.α d)

/-- 链是闭的：每个顶点处流量之和为零。 -/
def BalancedN (n : D → ℤ) : Prop :=
  ∀ v : M.Vertex, ∑ d ∈ Finset.univ.filter (fun d => M.vert d = v), M.flowN n d = 0

/-- 上闭链：反对称，且每个面上之和为零。 -/
def IsCocycle (η : D → ℤ) : Prop :=
  (∀ d, η (M.α d) = -η d) ∧ ∀ F : M.Face, ∑ d ∈ Finset.univ.filter (fun d => M.face d = F), η d = 0

/-- 有限集的示性函数。 -/
def ind (C : Finset D) (d : D) : ℤ := if d ∈ C then 1 else 0

lemma flow_eq_flowN (C : Finset D) : M.flow C = M.flowN (ind C) := rfl

lemma flowN_α (n : D → ℤ) (d : D) : M.flowN n (M.α d) = - M.flowN n d := by
  simp [flowN]

lemma balanced_iff_balancedN (C : Finset D) : M.Balanced C ↔ M.BalancedN (ind C) := by
  have key : ∀ v : M.Vertex, ∑ d ∈ Finset.univ.filter (fun d => M.vert d = v), M.flowN (ind C) d =
      ((C.filter fun d => M.vert d = v).card : ℤ) - (C.filter fun d => M.head d = v).card := by
    intro v
    have e1 : ∑ d ∈ Finset.univ.filter (fun d => M.vert d = v), ind C d =
        ((C.filter fun d => M.vert d = v).card : ℤ) := by
      rw [Finset.sum_filter, Finset.card_filter, Nat.cast_sum,
        ← Finset.sum_subset (Finset.subset_univ C)]
      · refine Finset.sum_congr rfl fun d hd => ?_
        by_cases h : M.vert d = v <;> simp [h, hd, ind]
      · intro d _ hd
        by_cases h : M.vert d = v <;> simp [h, hd, ind]
    have e2 : ∑ d ∈ Finset.univ.filter (fun d => M.vert d = v), ind C (M.α d) =
        ((C.filter fun d => M.head d = v).card : ℤ) := by
      rw [Finset.sum_filter, ← Equiv.sum_comp M.α]
      simp only [M.α_α']
      rw [Finset.card_filter, Nat.cast_sum, ← Finset.sum_subset (Finset.subset_univ C)]
      · refine Finset.sum_congr rfl fun d hd => ?_
        by_cases h : M.head d = v
        · have : M.vert (M.α d) = v := h
          simp [this, h, hd, ind]
        · have : M.vert (M.α d) ≠ v := h
          simp [this, h, hd, ind]
      · intro d _ hd
        by_cases h : M.vert (M.α d) = v <;> simp [h, hd, ind]
    simp only [flowN, Finset.sum_sub_distrib, e1, e2]
  constructor
  · intro h v; rw [key, h v, sub_self]
  · intro h v
    have := key v
    rw [h v] at this
    omega

/-- `BalancedN` 的轨道形式：`π = σ` 的每条轨道上流量之和为零。 -/
lemma balancedN_orbit {n : D → ℤ} (hn : M.BalancedN n) (d : D) :
    ∑ x ∈ Finset.univ.filter (fun x => M.σ.SameCycle d x), M.flowN n x = 0 := by
  have := hn (M.vert d)
  convert this using 2
  ext x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, M.vert_eq_iff]
  exact ⟨fun h => h.symm, fun h => h.symm⟩

/-- 闭链的 `σ` 势：`Q (σ c) = Q c + flowN n (σ c)`。 -/
lemma exists_sigmaPotential {n : D → ℤ} (hn : M.BalancedN n) :
    ∃ Q : D → ℤ, ∀ c, Q (M.σ c) = Q c + M.flowN n (M.σ c) := by
  obtain ⟨G, hG⟩ := exists_potential M.σ (M.flowN n) (M.balancedN_orbit hn)
  refine ⟨fun c => G c + M.flowN n c, fun c => ?_⟩
  simp only [hG]

namespace TorusCoords

variable {M} (τ : M.TorusCoords)

/-- 有向圈组的同调类 `∑_{d ∈ C} ω d`。 -/
def cls (C : Finset D) : ℤ × ℤ := ∑ d ∈ C, τ.ω d

/-- 重数 `n` 的链的同调类 `∑_d n d • ω d`。 -/
def pairN (n : D → ℤ) : ℤ × ℤ := ∑ d, n d • τ.ω d

lemma cls_eq_pairN (C : Finset D) : τ.cls C = τ.pairN (ind C) := by
  unfold cls pairN
  rw [← Finset.sum_subset (Finset.subset_univ C)]
  · refine Finset.sum_congr rfl fun d hd => ?_
    simp [ind, hd]
  · intro d _ hd
    simp [ind, hd]

/-- `ω` 在每条面轨道上和为零（轨道形式）。 -/
lemma ω_orbit (d : D) :
    ∑ x ∈ Finset.univ.filter (fun x => M.φ.SameCycle d x), τ.ω x = 0 := by
  have := τ.ω_face (M.face d)
  convert this using 2
  ext x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, M.face_eq_iff]
  exact ⟨fun h => h.symm, fun h => h.symm⟩

/-- 面势：`G (φ d) = G d + ω d`。 -/
lemma exists_facePotential : ∃ G : D → ℤ × ℤ, ∀ d, G (M.φ d) = G d + τ.ω d :=
  exists_potential M.φ τ.ω τ.ω_orbit

end TorusCoords

/-! ## 曲线的扇区、交数与类 -/

namespace VFCurve

variable {M} {n : ℕ} (S : M.VFCurve n)

lemma exists_sectorLen (i : Fin (n + 1)) : ∃ m, 0 < m ∧ (M.σ ^ m) (S.inC i) = S.outC i := by
  obtain ⟨k, hk⟩ := (S.same_vertex i).exists_nat_pow_eq
  refine ⟨k, Nat.pos_of_ne_zero ?_, hk⟩
  rintro rfl
  exact S.ne i (by simpa using hk)

/-- 扇区长度：从 `inC i` 沿 `σ` 走到 `outC i` 的最少步数（`≥ 1`）。 -/
def sectorLen (i : Fin (n + 1)) : ℕ := Nat.find (S.exists_sectorLen i)

lemma sectorLen_pos (i : Fin (n + 1)) : 0 < S.sectorLen i := (Nat.find_spec (S.exists_sectorLen i)).1

lemma pow_sectorLen (i : Fin (n + 1)) : (M.σ ^ S.sectorLen i) (S.inC i) = S.outC i :=
  (Nat.find_spec (S.exists_sectorLen i)).2

lemma sectorLen_min (i : Fin (n + 1)) {m : ℕ} (hm : m < S.sectorLen i) (hm0 : 0 < m) :
    (M.σ ^ m) (S.inC i) ≠ S.outC i := fun h => Nat.find_min (S.exists_sectorLen i) hm ⟨hm0, h⟩

/-- 第 `i` 个顶点处曲线一侧的扇区：从 `σ (inC i)` 起沿 `σ` 走到 `outC i` 为止经过的半边
（含两端）。 -/
def sector (i : Fin (n + 1)) : Finset D :=
  (Finset.range (S.sectorLen i)).image fun j => (M.σ ^ (j + 1)) (S.inC i)

lemma sector_injOn (i : Fin (n + 1)) :
    Set.InjOn (fun j => (M.σ ^ (j + 1)) (S.inC i)) (Finset.range (S.sectorLen i) : Set ℕ) := by
  set c := S.inC i
  set m := S.sectorLen i
  have key : ∀ a b, a < b → b < m → (M.σ ^ (a + 1)) c = (M.σ ^ (b + 1)) c → False := by
    intro a b hab hb heq
    obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_lt hab
    have h1 : (M.σ ^ (p + 1)) c = c := by
      have : (M.σ ^ (a + 1)) ((M.σ ^ (p + 1)) c) = (M.σ ^ (a + 1)) c := by
        rw [← Perm.mul_apply, ← pow_add, heq]; congr 2; omega
      exact (M.σ ^ (a + 1)).injective this
    have h2 : (M.σ ^ (m - (p + 1))) c = S.outC i := by
      have : (M.σ ^ m) c = (M.σ ^ (m - (p + 1))) ((M.σ ^ (p + 1)) c) := by
        rw [← Perm.mul_apply, ← pow_add]; congr 2; omega
      rw [h1] at this; rw [← this]; exact S.pow_sectorLen i
    exact S.sectorLen_min i (m := m - (p + 1)) (by omega) (by omega) h2
  intro a ha b hb hab
  simp only [Finset.coe_range, Set.mem_Iio] at ha hb
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact key a b hlt hb hab
  · exact key b a hlt ha hab.symm

lemma sum_sector {A : Type*} [AddCommMonoid A] (g : D → A) (i : Fin (n + 1)) :
    ∑ d ∈ S.sector i, g d = ∑ j ∈ Finset.range (S.sectorLen i), g ((M.σ ^ (j + 1)) (S.inC i)) :=
  Finset.sum_image (S.sector_injOn i)

/-- 曲线与重数为 `f` 的链（按半边给值）的交数。 -/
def crossingN (f : D → ℤ) : ℤ := ∑ i, ∑ d ∈ S.sector i, f d

/-- 曲线与有向圈组 `C` 的交数：各扇区上 `flow C` 之和。 -/
def crossing (C : Finset D) : ℤ := ∑ i, ∑ d ∈ S.sector i, M.flow C d

lemma crossing_eq_crossingN (C : Finset D) : S.crossing C = S.crossingN (M.flow C) := rfl

lemma exists_segLen (i : Fin (n + 1)) :
    ∃ k, (M.φ ^ k) (M.σ (S.outC i)) = M.σ (S.inC (i + 1)) := by
  have h := S.same_face i
  unfold cornerFace at h
  rw [M.face_eq_iff] at h
  exact h.exists_nat_pow_eq

/-- 第 `i` 段在面内沿 `φ` 从 `σ (outC i)` 走到 `σ (inC (i+1))` 的步数。 -/
def segLen (i : Fin (n + 1)) : ℕ := Nat.find (S.exists_segLen i)

lemma pow_segLen (i : Fin (n + 1)) :
    (M.φ ^ S.segLen i) (M.σ (S.outC i)) = M.σ (S.inC (i + 1)) :=
  Nat.find_spec (S.exists_segLen i)

end VFCurve

namespace TorusCoords

variable {M} (τ : M.TorusCoords) {n : ℕ}

/-- 第 `i` 段的位移：沿 `φ` 从 `σ (outC i)` 走到 `σ (inC (i+1))` 所经各半边的 `ω` 之和。 -/
def segDisp (S : M.VFCurve n) (i : Fin (n + 1)) : ℤ × ℤ :=
  ∑ j ∈ Finset.range (S.segLen i), τ.ω ((M.φ ^ j) (M.σ (S.outC i)))

/-- 曲线的类：各段位移之和。 -/
def curveCls (S : M.VFCurve n) : ℤ × ℤ := ∑ i, τ.segDisp S i

/-! ## 普覆与平移 -/

/-- 普覆：`σ (d, z) = (σ d, z)`，`α (d, z) = (α d, z + ω d)`。 -/
def cover : CMap (D × ℤ × ℤ) where
  σ := Equiv.prodCongr M.σ (Equiv.refl _)
  α :=
    { toFun := fun p => (M.α p.1, p.2 + τ.ω p.1)
      invFun := fun p => (M.α p.1, p.2 + τ.ω p.1)
      left_inv := fun p => by
        rcases p with ⟨d, z⟩
        simp [τ.ω_α]
      right_inv := fun p => by
        rcases p with ⟨d, z⟩
        simp [τ.ω_α] }
  α_α := fun p => by
    rcases p with ⟨d, z⟩
    simp [τ.ω_α]
  α_ne := fun p h => by
    rcases p with ⟨d, z⟩
    exact M.α_ne d (congrArg Prod.fst h)

@[simp] lemma cover_σ_apply (p : D × ℤ × ℤ) : τ.cover.σ p = (M.σ p.1, p.2) := rfl

@[simp] lemma cover_α_apply (p : D × ℤ × ℤ) : τ.cover.α p = (M.α p.1, p.2 + τ.ω p.1) := rfl

@[simp] lemma cover_φ_apply (p : D × ℤ × ℤ) : τ.cover.φ p = (M.φ p.1, p.2 + τ.ω p.1) := rfl

/-- 平移 `(d, z) ↦ (d, z + w)`。 -/
def shift (w : ℤ × ℤ) : Perm (D × ℤ × ℤ) where
  toFun p := (p.1, p.2 + w)
  invFun p := (p.1, p.2 - w)
  left_inv p := by simp
  right_inv p := by simp

@[simp] lemma shift_apply (w : ℤ × ℤ) (p : D × ℤ × ℤ) : shift (D := D) w p = (p.1, p.2 + w) := rfl

lemma cover_φ_conj_shift (w : ℤ × ℤ) :
    shift (D := D) w * τ.cover.φ * (shift w)⁻¹ = τ.cover.φ := by
  refine Equiv.ext fun p => ?_
  rcases p with ⟨d, z⟩
  show (shift w) (τ.cover.φ ((shift w).symm (d, z))) = τ.cover.φ (d, z)
  simp only [shift, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk, cover_φ_apply]
  congr 1
  abel

lemma sameCycle_shift (w : ℤ × ℤ) {p q : D × ℤ × ℤ} (h : τ.cover.φ.SameCycle p q) :
    τ.cover.φ.SameCycle (shift w p) (shift w q) := by
  rw [← τ.cover_φ_conj_shift w, Perm.sameCycle_conj]
  simp only [Perm.inv_def, Equiv.symm_apply_apply]
  exact h

/-- 平移在普覆面上的作用。 -/
def shiftFace (w : ℤ × ℤ) : τ.cover.Face → τ.cover.Face :=
  Quotient.map (shift w) (fun _ _ h => τ.sameCycle_shift w h)

@[simp] lemma shiftFace_face (w : ℤ × ℤ) (p : D × ℤ × ℤ) :
    τ.shiftFace w (τ.cover.face p) = τ.cover.face (shift w p) := rfl

/-! ## 坐标的“基” -/

/-- `τ` 的一组对偶基：两个闭链 `nx, ny`，`⟨ω, nx⟩ = (1,0)`，`⟨ω, ny⟩ = (0,1)`，
并且每个整上闭链都是 `ω` 两个分量的整数组合加一个上边缘，组合系数就是它在 `nx, ny` 上的值。 -/
structure Basis where
  nx : D → ℤ
  ny : D → ℤ
  nx_bal : M.BalancedN nx
  ny_bal : M.BalancedN ny
  pair_x : τ.pairN nx = (1, 0)
  pair_y : τ.pairN ny = (0, 1)
  decomp : ∀ η : D → ℤ, M.IsCocycle η → ∃ a : M.Vertex → ℤ, ∀ d,
    η d = (∑ e, nx e * η e) * (τ.ω d).1 + (∑ e, ny e * η e) * (τ.ω d).2 +
      (a (M.head d) - a (M.vert d))

end TorusCoords

end CMap

end GNW
