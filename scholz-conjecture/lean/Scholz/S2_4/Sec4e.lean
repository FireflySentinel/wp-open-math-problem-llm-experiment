module

public import Scholz.S2_4.Sec4d
public import Scholz.S1.Facts

@[expose] public section

/-!
# 第 4.1–4.2 节：常量经过串划分、鸽笼选取尺度 `F, R_a^*, G_*` 与 (14)

* 塔式函数 `E, D, D0, T` 的单调性与阶乘/幂上界（`pow_lt_E`, `fact_mul_pow_lt_E`）。
* 将普通位置 `OrdPos` 划分为极大常量经过普通串 `[a, strEnd a)`（`a ∈ Starts`），由 (13) 给出
  `10 * (Starts.card + NonOrdF.card + 1) < D0`。
* 鸽笼原理给出 `jF < D0`，使无串长落在 `(D jF, D (jF + 1))` 内，记 `F = D jF`,
  `R_a^* = E^[a] F`, `G_* = D (jF + 1) = R_20^*`。
* 排序长串 `1..r`，建立 `LongStr` 结构并证明 (14) 全部不等式。
-/

namespace Scholz

section TowerArithmetic

lemma E_mono {x y : ℕ} (h : x ≤ y) : E x ≤ E y :=
  Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_left h 20)

lemma E_strictMono {x y : ℕ} (h : x < y) : E x < E y :=
  Nat.pow_lt_pow_right (by norm_num) (Nat.pow_lt_pow_left h (by norm_num))

lemma lt_E (x : ℕ) : x < E x := by
  unfold E
  by_cases h0 : x = 0
  · subst h0; norm_num
  · have hpow : x ≤ x ^ 20 := Nat.le_self_pow (by norm_num) x
    exact lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_right (by norm_num) hpow)

lemma E_iter_mono (k : ℕ) {x y : ℕ} (h : x ≤ y) : E^[k] x ≤ E^[k] y := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact E_mono ih

lemma E_iter_strictMono (k : ℕ) {x y : ℕ} (h : x < y) : E^[k] x < E^[k] y := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact E_strictMono ih

lemma le_E_iter (k x : ℕ) : x ≤ E^[k] x := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact le_trans ih (le_of_lt (lt_E _))

lemma lt_E_iter {k : ℕ} (hk : 1 ≤ k) (x : ℕ) : x < E^[k] x := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [Function.iterate_succ_apply']
  exact lt_of_le_of_lt (le_E_iter m x) (lt_E _)

lemma E_iter_add (a b x : ℕ) : E^[a + b] x = E^[a] (E^[b] x) :=
  Function.iterate_add_apply E a b x

lemma E_iter_le_of_le {a b x : ℕ} (h : a ≤ b) : E^[a] x ≤ E^[b] x := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [add_comm, E_iter_add]
  exact le_E_iter d (E^[a] x)

lemma E_iter_lt_of_lt {a b x : ℕ} (h : a < b) : E^[a] x < E^[b] x := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  have : a + 1 + d = (d + 1) + a := by omega
  rw [this, E_iter_add]
  exact lt_E_iter (by omega) (E^[a] x)

lemma D_mono {i j : ℕ} (h : i ≤ j) : D i ≤ D j := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  clear h
  induction d with
  | zero => exact le_rfl
  | succ d ih =>
    rw [← Nat.add_assoc, D_succ]
    exact le_trans ih (le_E_iter 20 _)

lemma D_strictMono {i j : ℕ} (h : i < j) : D i < D j := by
  have h1 : D i < D (i + 1) := by
    rw [D_succ]
    exact lt_E_iter (by norm_num) (D i)
  exact lt_of_lt_of_le h1 (D_mono h)

lemma D0_le_D (i : ℕ) : D0 ≤ D i := by
  rw [← D_zero]
  exact D_mono (Nat.zero_le i)

lemma sixteen_le_D0 : 16 ≤ D0 := by
  rw [D0_def]
  have hq : 4 ≤ q := four_le_q
  have hq1 : 2 ≤ q ^ 10 := by
    calc 2 ≤ 4 := by norm_num
      _ ≤ q := hq
      _ ≤ q ^ 10 := Nat.le_self_pow (by norm_num) q
  have h1 : 4 ≤ 2 ^ (q ^ 10) := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ (q ^ 10) := Nat.pow_le_pow_right (by norm_num) hq1
  calc 16 = 2 ^ 4 := by norm_num
    _ ≤ 2 ^ 2 ^ (q ^ 10) := Nat.pow_le_pow_right (by norm_num) h1

lemma two_pow_320_mul_K_lt_q10 : 2 ^ 320 * K < q ^ 10 := by
  have hK := K_lt
  have hq4 := four_le_q
  have h2_322 : 2 ^ 322 < q := by
    have h322_C : 322 < C := by
      rw [C_def]
      calc 322 < 2 ^ 9 := by norm_num
        _ ≤ 2 ^ (10 ^ 6) := Nat.pow_le_pow_right (by norm_num) (by norm_num)
    have hC_sq : C ≤ C ^ 2 := Nat.le_self_pow (by norm_num) C
    exact lt_trans (Nat.pow_lt_pow_right (by norm_num) (lt_of_lt_of_le h322_C hC_sq)) q_gt
  have h3 : 2 ^ 320 * 3 < 2 ^ 322 := by
    rw [show (322 : ℕ) = 320 + 2 by norm_num, pow_add]
    exact Nat.mul_lt_mul_of_pos_left (by norm_num) (Nat.two_pow_pos 320)
  have hq5 : q ^ 5 ≤ q ^ 10 := Nat.pow_le_pow_right (by omega) (by norm_num)
  calc 2 ^ 320 * K < 2 ^ 320 * (3 * q ^ 4) := Nat.mul_lt_mul_of_pos_left hK (Nat.two_pow_pos _)
    _ = (2 ^ 320 * 3) * q ^ 4 := by ring
    _ < 2 ^ 322 * q ^ 4 := Nat.mul_lt_mul_of_pos_right h3 (by positivity)
    _ < q * q ^ 4 := Nat.mul_lt_mul_of_pos_right h2_322 (by positivity)
    _ = q ^ 5 := by ring
    _ ≤ q ^ 10 := hq5

lemma q_lt_D0 : q < D0 := by
  rw [D0_def]
  have h1 : q ≤ q ^ 10 := Nat.le_self_pow (by norm_num) q
  have h2 : q < 2 ^ (q ^ 10) := lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_right (by norm_num) h1)
  exact lt_trans h2 Nat.lt_two_pow_self

lemma K_lt_D0 : K < D0 := by
  have hKlt : K < q ^ 10 :=
    lt_of_le_of_lt (Nat.le_mul_of_pos_left K (Nat.two_pow_pos 320)) two_pow_320_mul_K_lt_q10
  rw [D0_def]
  exact lt_trans (lt_trans hKlt Nat.lt_two_pow_self) Nat.lt_two_pow_self

lemma m_lt_D0 : m < D0 := lt_of_le_of_lt m_le_K K_lt_D0

lemma IncPairs_card_lt_D0 : IncPairs.card < D0 := by
  rw [card_IncPairs]
  have hq := four_le_q
  have hm : m ≤ K := m_le_K
  have h1 : m * ((q + 1) * q ^ 2) < q ^ 10 := by
    have hK3 := K_lt
    have hq1 : q + 1 ≤ 2 * q := by omega
    have h3 : 3 * 2 < q ^ 3 := by
      have : 4 ^ 3 ≤ q ^ 3 := Nat.pow_le_pow_left hq 3
      omega
    calc m * ((q + 1) * q ^ 2) ≤ K * ((2 * q) * q ^ 2) :=
          Nat.mul_le_mul hm (Nat.mul_le_mul_right _ hq1)
      _ < (3 * q ^ 4) * ((2 * q) * q ^ 2) :=
          Nat.mul_lt_mul_of_pos_right hK3 (by positivity)
      _ = (3 * 2) * q ^ 7 := by ring
      _ < q ^ 3 * q ^ 7 := Nat.mul_lt_mul_of_pos_right h3 (by positivity)
      _ = q ^ 10 := by ring
  rw [D0_def]
  exact lt_trans (lt_trans h1 Nat.lt_two_pow_self) Nat.lt_two_pow_self

/-- 通用塔式界：`x ≥ 16`, `a ≤ x^10`, `b ≤ x^9` 时 `a^b < E x`。 -/
lemma pow_lt_E {x a b : ℕ} (hx : 16 ≤ x) (ha : a ≤ x ^ 10) (hb : b ≤ x ^ 9) :
    a ^ b < E x := by
  unfold E
  have hx2 : x < 2 ^ x := Nat.lt_two_pow_self
  have ha2 : a ≤ 2 ^ (10 * x) := by
    calc a ≤ x ^ 10 := ha
      _ ≤ (2 ^ x) ^ 10 := Nat.pow_le_pow_left (le_of_lt hx2) 10
      _ = 2 ^ (x * 10) := (pow_mul 2 x 10).symm
      _ = 2 ^ (10 * x) := by rw [mul_comm]
  have hexp : 10 * x * b < x ^ 20 := by
    have hx1 : 10 < x := by omega
    have hpow : x ^ 11 ≤ x ^ 20 := Nat.pow_le_pow_right (by omega) (by norm_num)
    calc 10 * x * b ≤ 10 * x * x ^ 9 := Nat.mul_le_mul_left _ hb
      _ = 10 * x ^ 10 := by ring
      _ < x * x ^ 10 := Nat.mul_lt_mul_of_pos_right hx1 (by positivity)
      _ = x ^ 11 := by ring
      _ ≤ x ^ 20 := hpow
  calc a ^ b ≤ (2 ^ (10 * x)) ^ b := Nat.pow_le_pow_left ha2 b
    _ = 2 ^ (10 * x * b) := (pow_mul 2 (10 * x) b).symm
    _ < 2 ^ (x ^ 20) := Nat.pow_lt_pow_right (by norm_num) hexp

/-- 通用阶乘塔式界：`x ≥ 16`, `d ≤ x^4`, `R ≤ x^4` 时 `d! * R^d < E x`。 -/
lemma fact_mul_pow_lt_E {x d R : ℕ} (hx : 16 ≤ x) (hd : d ≤ x ^ 4) (hR : R ≤ x ^ 4) :
    d.factorial * R ^ d < E x := by
  have h1 : d.factorial ≤ d ^ d := Nat.factorial_le_pow d
  have h2 : d.factorial * R ^ d ≤ (d * R) ^ d := by
    rw [mul_pow]
    exact Nat.mul_le_mul_right _ h1
  have ha : d * R ≤ x ^ 10 := by
    calc d * R ≤ x ^ 4 * x ^ 4 := Nat.mul_le_mul hd hR
      _ = x ^ 8 := by ring
      _ ≤ x ^ 10 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have hb : d ≤ x ^ 9 := le_trans hd (Nat.pow_le_pow_right (by omega) (by norm_num))
  exact lt_of_le_of_lt h2 (pow_lt_E hx ha hb)

lemma two_pow_lt_E {x e : ℕ} (he : e < x ^ 20) : 2 ^ e < E x :=
  Nat.pow_lt_pow_right (by norm_num) he

lemma D_succ_succ_le_T {j : ℕ} (hj : j < D0) : D (j + 2) ≤ T := by
  rw [T_def]
  exact D_mono (by omega)

lemma E_D_succ_lt_T {j : ℕ} (hj : j < D0) : E (D (j + 1)) < T := by
  have h1 : E (D (j + 1)) < D (j + 2) := by
    conv_rhs => rw [D_succ]
    change E^[1] (D (j + 1)) < E^[20] (D (j + 1))
    exact E_iter_lt_of_lt (by norm_num : 1 < 20)
  exact lt_of_lt_of_le h1 (D_succ_succ_le_T hj)

lemma T_lt_c : T < c := by
  rw [c]
  have hT2 : 2 ≤ T := by
    rw [T_def]
    have := sixteen_le_D0
    have := D0_le_D (D0 + 20)
    omega
  have hm := one_le_m
  calc T = T ^ 1 := (pow_one T).symm
    _ < T ^ (2 * m + 1) := Nat.pow_lt_pow_right (by omega) (by omega)

end TowerArithmetic

namespace Setting

open Finset Chain

variable (P : Setting)

section ConstPassStrings

/-- 位置 `k` 与 `k + 1` 被每条骨架路径的经过情况相同。 -/
def SamePass (k : ℕ) : Prop :=
  ∀ π ∈ P.Skel P.C.N, (P.gate k ∈ P.passG π) ↔ (P.gate (k + 1) ∈ P.passG π)

/-- 串起点条件：首位、前一位非普通、或前一位与本位经过情况不同。 -/
def IsCut (k : ℕ) : Prop :=
  k = 0 ∨ ¬ P.Ord (k - 1) ∨ ¬ P.SamePass (k - 1)

open Classical in
/-- 所有普通位置下标。 -/
noncomputable def OrdPos : Finset ℕ := (Finset.range (P.C.nF 10)).filter P.Ord

open Classical in
/-- 常量经过普通串的起点集合。 -/
noncomputable def Starts : Finset ℕ :=
  (Finset.range (P.C.nF 10)).filter (fun k => P.Ord k ∧ P.IsCut k)

open Classical in
/-- 非普通位置、串起点与总终点 `nF 10` 的集合。 -/
noncomputable def BadOrCut : Finset ℕ :=
  insert (P.C.nF 10) ((Finset.range (P.C.nF 10)).filter (fun k => ¬ P.Ord k ∨ P.IsCut k))

open Classical in
/-- 串终点：严格大于 `a` 的最小 `BadOrCut` 元素。 -/
noncomputable def strEnd (a : ℕ) : ℕ :=
  if h : (P.BadOrCut.filter (a < ·)).Nonempty then (P.BadOrCut.filter (a < ·)).min' h
  else P.C.nF 10

lemma mem_Starts {a : ℕ} : a ∈ P.Starts ↔ a < P.C.nF 10 ∧ P.Ord a ∧ P.IsCut a := by
  classical
  simp [Starts]

lemma mem_BadOrCut {b : ℕ} :
    b ∈ P.BadOrCut ↔ b = P.C.nF 10 ∨ (b < P.C.nF 10 ∧ (¬ P.Ord b ∨ P.IsCut b)) := by
  classical
  simp [BadOrCut]

lemma strEnd_nonempty {a : ℕ} (ha : a < P.C.nF 10) :
    (P.BadOrCut.filter (a < ·)).Nonempty :=
  ⟨P.C.nF 10, Finset.mem_filter.mpr ⟨(P.mem_BadOrCut).mpr (Or.inl rfl), ha⟩⟩

lemma strEnd_mem_BadOrCut {a : ℕ} (ha : a < P.C.nF 10) : P.strEnd a ∈ P.BadOrCut := by
  classical
  have hne := P.strEnd_nonempty ha
  simp only [strEnd, hne, ↓reduceDIte]
  exact (Finset.mem_filter.mp (Finset.min'_mem _ hne)).1

lemma strEnd_gt {a : ℕ} (ha : a < P.C.nF 10) : a < P.strEnd a := by
  classical
  have hne := P.strEnd_nonempty ha
  simp only [strEnd, hne, ↓reduceDIte]
  exact (Finset.mem_filter.mp (Finset.min'_mem _ hne)).2

lemma strEnd_le_of_mem_BadOrCut {a b : ℕ} (ha : a < P.C.nF 10)
    (hb : b ∈ P.BadOrCut) (hab : a < b) : P.strEnd a ≤ b := by
  classical
  have hne := P.strEnd_nonempty ha
  simp only [strEnd, hne, ↓reduceDIte]
  exact Finset.min'_le _ b (Finset.mem_filter.mpr ⟨hb, hab⟩)

lemma strEnd_le {a : ℕ} (ha : a < P.C.nF 10) : P.strEnd a ≤ P.C.nF 10 :=
  P.strEnd_le_of_mem_BadOrCut ha ((P.mem_BadOrCut).mpr (Or.inl rfl)) ha

lemma strEnd_le_of_lt {a a' : ℕ} (ha : a ∈ P.Starts) (ha' : a' ∈ P.Starts) (hlt : a < a') :
    P.strEnd a ≤ a' := by
  obtain ⟨haN, -, -⟩ := (P.mem_Starts).mp ha
  obtain ⟨ha'N, -, hcut'⟩ := (P.mem_Starts).mp ha'
  exact P.strEnd_le_of_mem_BadOrCut haN ((P.mem_BadOrCut).mpr (Or.inr ⟨ha'N, Or.inr hcut'⟩)) hlt

lemma ord_of_mem_str {a k : ℕ} (ha : a ∈ P.Starts) (h1 : a ≤ k) (h2 : k < P.strEnd a) :
    P.Ord k := by
  obtain ⟨haN, haOrd, -⟩ := (P.mem_Starts).mp ha
  rcases eq_or_lt_of_le h1 with rfl | hlt
  · exact haOrd
  · by_contra hno
    have hkN : k < P.C.nF 10 := lt_of_lt_of_le h2 (P.strEnd_le haN)
    have hle := P.strEnd_le_of_mem_BadOrCut haN ((P.mem_BadOrCut).mpr (Or.inr ⟨hkN, Or.inl hno⟩)) hlt
    omega

lemma samePass_of_mem_str {a k : ℕ} (ha : a ∈ P.Starts) (h1 : a ≤ k) (h2 : k + 1 < P.strEnd a) :
    P.SamePass k := by
  obtain ⟨haN, -, -⟩ := (P.mem_Starts).mp ha
  by_contra hns
  have hkN : k + 1 < P.C.nF 10 := lt_of_lt_of_le h2 (P.strEnd_le haN)
  have hcut : P.IsCut (k + 1) := Or.inr (Or.inr (by simpa using hns))
  have hle := P.strEnd_le_of_mem_BadOrCut haN ((P.mem_BadOrCut).mpr (Or.inr ⟨hkN, Or.inr hcut⟩)) (by omega)
  omega

lemma passG_const_of_str {a k : ℕ} (ha : a ∈ P.Starts) (h1 : a ≤ k) (h2 : k < P.strEnd a)
    {π : List ℕ} (hπ : π ∈ P.Skel P.C.N) :
    (P.gate k ∈ P.passG π) ↔ (P.gate a ∈ P.passG π) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h1
  induction d with
  | zero => simp
  | succ d ih =>
    have hsp := P.samePass_of_mem_str ha (by omega : a ≤ a + d) (by omega) π hπ
    rw [← Nat.add_assoc, ← hsp]
    exact ih (by omega) (by omega)

lemma wexp_of_str {a k : ℕ} (ha : a ∈ P.Starts) (h1 : a ≤ k) (h2 : k < P.strEnd a) :
    P.wexp k = 2 ^ (k - a) * P.wexp a := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h1
  rw [Nat.add_sub_cancel_left]
  induction d with
  | zero => simp
  | succ d ih =>
    have ho1 := P.ord_of_mem_str ha (by omega : a ≤ a + d) (by omega)
    have ho2 := P.ord_of_mem_str ha (by omega : a ≤ a + d + 1) (by omega)
    rw [← Nat.add_assoc, P.wexp_succ_of_Ord ho1 ho2, ih (by omega) (by omega)]
    rw [pow_succ']
    ring

lemma Rval_strEnd {a : ℕ} (ha : a ∈ P.Starts) :
    P.Rval (P.strEnd a) = (1 / 2 : ℝ) ^ (2 ^ (P.strEnd a - a) * P.wexp a) := by
  obtain ⟨haN, -, -⟩ := (P.mem_Starts).mp ha
  have hgt := P.strEnd_gt haN
  set k := P.strEnd a - 1 with hk_def
  have hk_eq : k + 1 = P.strEnd a := by omega
  have ho : P.Ord k := P.ord_of_mem_str (k := k) ha (by omega) (by omega)
  have hw := P.wexp_of_str (k := k) ha (by omega) (by omega)
  have hR := (P.Ord_spec ho).2.2.2.2
  rw [hk_eq] at hR
  rw [hR, ← pow_mul, hw]
  congr 1
  have hsub : P.strEnd a - a = (k - a) + 1 := by omega
  rw [hsub, pow_succ']
  ring

lemma exists_unique_start_of_Ord {p : ℕ} (hpN : p < P.C.nF 10) (hord : P.Ord p) :
    ∃! a, a ∈ P.Starts ∧ a ≤ p ∧ p < P.strEnd a := by
  classical
  let S := P.Starts.filter (· ≤ p)
  have hSne : S.Nonempty := by
    let T := (Finset.range (p + 1)).filter (fun t =>
      (∀ u, t ≤ u → u ≤ p → P.Ord u) ∧ (∀ u, t ≤ u → u < p → P.SamePass u))
    have hpT : p ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
      ⟨fun u h1 h2 => by
        have hu : u = p := by omega
        rw [hu]; exact hord,
       fun u h1 h2 => by omega⟩⟩
    let j := T.min' ⟨p, hpT⟩
    have hjT : j ∈ T := Finset.min'_mem T ⟨p, hpT⟩
    obtain ⟨hjR, hjOrd, hjSP⟩ := Finset.mem_filter.mp hjT
    have hjp : j ≤ p := by rw [Finset.mem_range] at hjR; omega
    have hjCut : P.IsCut j := by
      by_cases hj0 : j = 0
      · exact Or.inl hj0
      · by_contra hnc
        have h1 : P.Ord (j - 1) := by
          by_contra hno; exact hnc (Or.inr (Or.inl hno))
        have h2 : P.SamePass (j - 1) := by
          by_contra hns; exact hnc (Or.inr (Or.inr hns))
        have hjmT : j - 1 ∈ T := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ⟨?_, ?_⟩⟩
          · intro u hu1 hu2
            by_cases hu : u = j - 1
            · rw [hu]; exact h1
            · exact hjOrd u (by omega) hu2
          · intro u hu1 hu2
            by_cases hu : u = j - 1
            · rw [hu]; exact h2
            · exact hjSP u (by omega) hu2
        have hle := Finset.min'_le T (j - 1) hjmT
        omega
    refine ⟨j, Finset.mem_filter.mpr ⟨(P.mem_Starts).mpr ⟨by omega, hjOrd j le_rfl hjp, hjCut⟩, hjp⟩⟩
  let a := S.max' hSne
  have haS : a ∈ S := Finset.max'_mem S hSne
  obtain ⟨haSt, hap⟩ := Finset.mem_filter.mp haS
  have haN : a < P.C.nF 10 := ((P.mem_Starts).mp haSt).1
  have hlt : p < P.strEnd a := by
    by_contra hge
    push Not at hge
    set b := P.strEnd a with hb_def
    have hb_gt : a < b := P.strEnd_gt haN
    have hbN : b < P.C.nF 10 := lt_of_le_of_lt hge hpN
    have hbBC : b ∈ P.BadOrCut := P.strEnd_mem_BadOrCut haN
    have hno_contra : ¬ P.Ord b → False := by
      intro hno
      let U := (Finset.Ioc b p).filter (fun t => ∀ u, t ≤ u → u ≤ p → P.Ord u)
      have hpne : p ≠ b := fun h => hno (by rw [← h]; exact hord)
      have hpU : p ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by omega, le_rfl⟩,
        fun u h1 h2 => by
          have hu : u = p := by omega
          rw [hu]; exact hord⟩
      let j := U.min' ⟨p, hpU⟩
      have hjU := Finset.min'_mem U ⟨p, hpU⟩
      obtain ⟨hjI, hjOrd⟩ := Finset.mem_filter.mp hjU
      obtain ⟨hjb, hjp⟩ := Finset.mem_Ioc.mp hjI
      have hno' : ¬ P.Ord (j - 1) := by
        intro ho'
        by_cases hje : j - 1 = b
        · exact hno (by rw [← hje]; exact ho')
        · have hjmU : j - 1 ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by omega, by omega⟩,
            fun u hu1 hu2 => by
              by_cases hu : u = j - 1
              · rw [hu]; exact ho'
              · exact hjOrd u (by omega) hu2⟩
          have hle := Finset.min'_le U (j - 1) hjmU
          omega
      have hjS : j ∈ S := Finset.mem_filter.mpr
        ⟨(P.mem_Starts).mpr ⟨by omega, hjOrd j le_rfl hjp, Or.inr (Or.inl hno')⟩, hjp⟩
      have hle := Finset.le_max' S j hjS
      omega
    rcases (P.mem_BadOrCut).mp hbBC with hbM | ⟨-, hno | hcut⟩
    · omega
    · exact hno_contra hno
    · by_cases hbo : P.Ord b
      · have hbS : b ∈ S := Finset.mem_filter.mpr ⟨(P.mem_Starts).mpr ⟨hbN, hbo, hcut⟩, hge⟩
        have hle := Finset.le_max' S b hbS
        omega
      · exact hno_contra hbo
  refine ⟨a, ⟨haSt, hap, hlt⟩, ?_⟩
  rintro a' ⟨ha'St, ha'p, hlt'⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with h1 | h1
  · have := P.strEnd_le_of_lt ha'St haSt h1; omega
  · have := P.strEnd_le_of_lt haSt ha'St h1; omega

/-- 串起点总数由 (13) 与非普通门数控制。 -/
theorem card_Starts_le :
    P.Starts.card ≤ (1 + P.NonOrdF.card) *
      (1 + (P.Skel P.C.N).card *
        (10 * (1000 * ((P.Skel P.C.N).card + 1))) ^ (2 * (P.Skel P.C.N).card + 10)) := by
  classical
  set M := P.C.nF 10
  set J := (P.Skel P.C.N).card
  set B := (10 * (1000 * (J + 1))) ^ (2 * J + 10)
  let RunSt := (Finset.range M).filter (fun k => P.Ord k ∧ (k = 0 ∨ ¬ P.Ord (k - 1)))
  let NonOrdP := (Finset.range M).filter (fun k => ¬ P.Ord k)
  have hNonOrdP : NonOrdP.card = P.NonOrdF.card := P.card_NonOrdF_eq.symm
  have hRunSt_le : RunSt.card ≤ 1 + P.NonOrdF.card := by
    have hsub : RunSt ⊆ insert 0 (NonOrdP.image (· + 1)) := by
      intro k hk
      obtain ⟨hkR, -, hk0 | hno⟩ := Finset.mem_filter.mp hk
      · subst hk0; exact Finset.mem_insert_self _ _
      · apply Finset.mem_insert_of_mem
        rw [Finset.mem_image]
        have hkN : k < M := Finset.mem_range.mp hkR
        by_cases hk0' : k = 0
        · exfalso; subst hk0'; exact absurd (Finset.mem_filter.mp hk).2.1 hno
        · exact ⟨k - 1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hno⟩, by omega⟩
    calc RunSt.card ≤ (insert 0 (NonOrdP.image (· + 1))).card := Finset.card_le_card hsub
      _ ≤ 1 + (NonOrdP.image (· + 1)).card := by
          have := Finset.card_insert_le 0 (NonOrdP.image (· + 1)); omega
      _ ≤ 1 + NonOrdP.card := Nat.add_le_add_left Finset.card_image_le 1
      _ = 1 + P.NonOrdF.card := by rw [hNonOrdP]
  let Bad := insert M NonOrdP
  let rEnd : ℕ → ℕ := fun a =>
    if h : (Bad.filter (a < ·)).Nonempty then (Bad.filter (a < ·)).min' h else M
  have hrEnd_spec : ∀ a ∈ RunSt,
      a < rEnd a ∧ rEnd a ≤ M ∧ (∀ k, a ≤ k → k < rEnd a → P.Ord k) := by
    intro a ha
    have haN : a < M := Finset.mem_range.mp (Finset.mem_filter.mp ha).1
    have haOrd : P.Ord a := (Finset.mem_filter.mp ha).2.1
    have hne : (Bad.filter (a < ·)).Nonempty :=
      ⟨M, Finset.mem_filter.mpr ⟨Finset.mem_insert_self _ _, haN⟩⟩
    have hmem := Finset.min'_mem _ hne
    have hgt : a < rEnd a := by
      simp only [rEnd, hne, ↓reduceDIte]; exact (Finset.mem_filter.mp hmem).2
    have hle : rEnd a ≤ M := by
      simp only [rEnd, hne, ↓reduceDIte]
      exact Finset.min'_le _ M (Finset.mem_filter.mpr ⟨Finset.mem_insert_self _ _, haN⟩)
    refine ⟨hgt, hle, fun k hk1 hk2 => ?_⟩
    rcases eq_or_lt_of_le hk1 with rfl | hlt
    · exact haOrd
    · by_contra hno
      have hkBad : k ∈ Bad := Finset.mem_insert_of_mem
        (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hno⟩)
      have hkmin : rEnd a ≤ k := by
        simp only [rEnd, hne, ↓reduceDIte]
        exact Finset.min'_le _ k (Finset.mem_filter.mpr ⟨hkBad, hlt⟩)
      omega
  have hcover : P.Starts ⊆ RunSt.biUnion (fun a => P.Starts.filter (fun s => a ≤ s ∧ s < rEnd a)) := by
    intro s hs
    obtain ⟨hsN, hsOrd, -⟩ := (P.mem_Starts).mp hs
    let U := (Finset.range (s + 1)).filter (fun t => ∀ u, t ≤ u → u ≤ s → P.Ord u)
    have hsU : s ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
      fun u h1 h2 => by
        have hu : u = s := by omega
        rw [hu]; exact hsOrd⟩
    let a := U.min' ⟨s, hsU⟩
    have haU := Finset.min'_mem U ⟨s, hsU⟩
    obtain ⟨haR, haOrd⟩ := Finset.mem_filter.mp haU
    have has : a ≤ s := by rw [Finset.mem_range] at haR; omega
    have haRun : a ∈ RunSt := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), haOrd a le_rfl has, ?_⟩
      by_cases ha0 : a = 0
      · exact Or.inl ha0
      · right; intro ho'
        have hamU : a - 1 ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
          fun u hu1 hu2 => by
            by_cases hu : u = a - 1
            · rw [hu]; exact ho'
            · exact haOrd u (by omega) hu2⟩
        have := Finset.min'_le U (a - 1) hamU
        omega
    refine Finset.mem_biUnion.mpr ⟨a, haRun, Finset.mem_filter.mpr ⟨hs, has, ?_⟩⟩
    by_contra hge
    push Not at hge
    have haN : a < M := by omega
    have hne : (Bad.filter (a < ·)).Nonempty :=
      ⟨M, Finset.mem_filter.mpr ⟨Finset.mem_insert_self _ _, haN⟩⟩
    have hmem : rEnd a ∈ Bad := by
      simp only [rEnd, hne, ↓reduceDIte]; exact (Finset.mem_filter.mp (Finset.min'_mem _ hne)).1
    have hgt := (hrEnd_spec a haRun).1
    rcases Finset.mem_insert.mp hmem with hM | hNO
    · omega
    · exact (Finset.mem_filter.mp hNO).2 (haOrd (rEnd a) (le_of_lt hgt) hge)
  have hper_run : ∀ a ∈ RunSt, (P.Starts.filter (fun s => a ≤ s ∧ s < rEnd a)).card ≤ 1 + J * B := by
    intro a ha
    obtain ⟨hab, hbM, hord⟩ := hrEnd_spec a ha
    let Alt : List ℕ → Finset ℕ := fun π =>
      (Finset.range (rEnd a - a - 1)).filter
        (fun k => ¬ ((P.gate (a + k) ∈ P.passG π) ↔ (P.gate (a + k + 1) ∈ P.passG π)))
    let Ualt := (P.Skel P.C.N).biUnion (fun π => (Alt π).image (fun k => a + k + 1))
    have hsub : P.Starts.filter (fun s => a ≤ s ∧ s < rEnd a) ⊆ insert a Ualt := by
      intro s hs
      obtain ⟨hsSt, has, hsb⟩ := Finset.mem_filter.mp hs
      by_cases hsa : s = a
      · subst hsa; exact Finset.mem_insert_self _ _
      · apply Finset.mem_insert_of_mem
        obtain ⟨-, -, hcut⟩ := (P.mem_Starts).mp hsSt
        have hns : ¬ P.SamePass (s - 1) := by
          rcases hcut with h0 | hno | hns
          · omega
          · exfalso; exact hno (hord (s - 1) (by omega) (by omega))
          · exact hns
        unfold SamePass at hns
        push Not at hns
        obtain ⟨π, hπ, hdiff⟩ := hns
        refine Finset.mem_biUnion.mpr ⟨π, hπ, Finset.mem_image.mpr ⟨s - 1 - a, ?_, by omega⟩⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩
        rw [show a + (s - 1 - a) = s - 1 by omega]
        tauto
    have hAlt_lt : ∀ π ∈ P.Skel P.C.N, (Alt π).card < B := fun π hπ =>
      P.alt_bound_run hab hbM hord hπ
    calc (P.Starts.filter (fun s => a ≤ s ∧ s < rEnd a)).card
        ≤ (insert a Ualt).card := Finset.card_le_card hsub
      _ ≤ 1 + Ualt.card := by have := Finset.card_insert_le a Ualt; omega
      _ ≤ 1 + ∑ π ∈ P.Skel P.C.N, ((Alt π).image (fun k => a + k + 1)).card :=
          Nat.add_le_add_left Finset.card_biUnion_le 1
      _ ≤ 1 + ∑ π ∈ P.Skel P.C.N, B := by
          apply Nat.add_le_add_left
          apply Finset.sum_le_sum
          intro π hπ
          exact le_trans Finset.card_image_le (le_of_lt (hAlt_lt π hπ))
      _ = 1 + J * B := by rw [Finset.sum_const, smul_eq_mul]
  calc P.Starts.card
      ≤ (RunSt.biUnion (fun a => P.Starts.filter (fun s => a ≤ s ∧ s < rEnd a))).card :=
        Finset.card_le_card hcover
    _ ≤ ∑ a ∈ RunSt, (P.Starts.filter (fun s => a ≤ s ∧ s < rEnd a)).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ _a ∈ RunSt, (1 + J * B) := Finset.sum_le_sum hper_run
    _ = RunSt.card * (1 + J * B) := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ (1 + P.NonOrdF.card) * (1 + J * B) := Nat.mul_le_mul_right _ hRunSt_le

/-- 当 `P.K = Scholz.K` 时，串起点与非普通门数之和远小于 `D0`。 -/
theorem card_Starts_add_NonOrdF_lt (hK_eq : P.K = Scholz.K) :
    10 * (P.Starts.card + P.NonOrdF.card + 1) < Scholz.D0 := by
  set J := (P.Skel P.C.N).card
  set K := P.K
  have hK : 2 ^ 20 ≤ K := P.hK
  have hKpos : 0 < K := lt_of_lt_of_le (by positivity) hK
  have hJ1 : 1 ≤ J := Finset.card_pos.mpr (P.Skel_nonempty P.C.N le_rfl P.not_inner_N)
  have hJle : J ≤ 2 ^ (2 ^ 302 * K) := P.card_Skel_N
  have hNO : P.NonOrdF.card ≤ 2 ^ 300 * K := P.card_NonOrdF_le
  have hSt := P.card_Starts_le
  -- 令 X_m = 2^m * K（不让 linarith/omega 碰 2^300 等大幂字面量）
  have hmul_pow : ∀ a b, 2 ^ (a + b) * K = 2 ^ b * (2 ^ a * K) := by
    intro a b; rw [pow_add]; ring
  -- 上界 10 * (1000 * (J + 1)) ≤ 2 ^ (2 ^ 304 * K)
  have hbase : 10 * (1000 * (J + 1)) ≤ 2 ^ (2 ^ 304 * K) := by
    have h1 : 10 * (1000 * (J + 1)) ≤ 2 ^ 15 * J := by
      have hpow : (2 ^ 15 : ℕ) = 32768 := by norm_num
      rw [hpow]
      nlinarith only [hJ1]
    have h15 : 15 + 2 ^ 302 * K ≤ 2 ^ 304 * K := by
      have h15' : 15 ≤ 2 ^ 302 * K :=
        le_trans (le_trans (by norm_num : 15 ≤ 2 ^ 4)
          (Nat.pow_le_pow_right (by norm_num) (by norm_num : 4 ≤ 302)))
          (Nat.le_mul_of_pos_right _ hKpos)
      have h4 : 2 ^ 304 * K = 4 * (2 ^ 302 * K) := by
        simpa [show (302 + 2 : ℕ) = 304 by norm_num] using hmul_pow 302 2
      rw [h4]; omega
    calc 10 * (1000 * (J + 1)) ≤ 2 ^ 15 * J := h1
      _ ≤ 2 ^ 15 * 2 ^ (2 ^ 302 * K) := Nat.mul_le_mul_left _ hJle
      _ = 2 ^ (15 + 2 ^ 302 * K) := (pow_add 2 _ _).symm
      _ ≤ 2 ^ (2 ^ 304 * K) := Nat.pow_le_pow_right (by norm_num) h15
  -- 上界 2 * J + 10 ≤ 2 ^ (2 ^ 303 * K)
  have hexp : 2 * J + 10 ≤ 2 ^ (2 ^ 303 * K) := by
    have h1 : 2 * J + 10 ≤ 2 ^ 4 * J := by omega
    have h4 : 4 + 2 ^ 302 * K ≤ 2 ^ 303 * K := by
      have h4' : 4 ≤ 2 ^ 302 * K :=
        le_trans (le_trans (by norm_num : 4 ≤ 2 ^ 2)
          (Nat.pow_le_pow_right (by norm_num) (by norm_num : 2 ≤ 302)))
          (Nat.le_mul_of_pos_right _ hKpos)
      have h2 : 2 ^ 303 * K = 2 * (2 ^ 302 * K) := by
        simpa [show (302 + 1 : ℕ) = 303 by norm_num] using hmul_pow 302 1
      rw [h2]; omega
    calc 2 * J + 10 ≤ 2 ^ 4 * J := h1
      _ ≤ 2 ^ 4 * 2 ^ (2 ^ 302 * K) := Nat.mul_le_mul_left _ hJle
      _ = 2 ^ (4 + 2 ^ 302 * K) := (pow_add 2 _ _).symm
      _ ≤ 2 ^ (2 ^ 303 * K) := Nat.pow_le_pow_right (by norm_num) h4
  -- (10 * P0) ^ (2 * J + 10) ≤ 2 ^ (2 ^ (2 ^ 305 * K))
  set B := (10 * (1000 * (J + 1))) ^ (2 * J + 10)
  have hB : B ≤ 2 ^ (2 ^ (2 ^ 305 * K)) := by
    have hmul : 2 ^ 304 * K * 2 ^ (2 ^ 303 * K) ≤ 2 ^ (2 ^ 305 * K) := by
      have hKpow : 2 ^ 304 * K ≤ 2 ^ (304 + K) := by
        rw [pow_add]
        exact Nat.mul_le_mul_left _ (le_of_lt Nat.lt_two_pow_self)
      have hsum : 304 + K + 2 ^ 303 * K ≤ 2 ^ 305 * K := by
        have h304 : 304 ≤ 2 ^ 303 * K :=
          le_trans (le_trans (by norm_num : 304 ≤ 2 ^ 9)
            (Nat.pow_le_pow_right (by norm_num) (by norm_num : 9 ≤ 303)))
            (Nat.le_mul_of_pos_right _ hKpos)
        have hK303 : K ≤ 2 ^ 303 * K := Nat.le_mul_of_pos_left K (Nat.two_pow_pos _)
        have h4 : 2 ^ 305 * K = 4 * (2 ^ 303 * K) := by
          simpa [show (303 + 2 : ℕ) = 305 by norm_num] using hmul_pow 303 2
        rw [h4]; omega
      calc 2 ^ 304 * K * 2 ^ (2 ^ 303 * K)
          ≤ 2 ^ (304 + K) * 2 ^ (2 ^ 303 * K) := Nat.mul_le_mul_right _ hKpow
        _ = 2 ^ (304 + K + 2 ^ 303 * K) := (pow_add 2 _ _).symm
        _ ≤ 2 ^ (2 ^ 305 * K) := Nat.pow_le_pow_right (by norm_num) hsum
    calc B ≤ (2 ^ (2 ^ 304 * K)) ^ (2 * J + 10) := Nat.pow_le_pow_left hbase _
      _ ≤ (2 ^ (2 ^ 304 * K)) ^ (2 ^ (2 ^ 303 * K)) :=
          Nat.pow_le_pow_right (Nat.two_pow_pos _) hexp
      _ = 2 ^ (2 ^ 304 * K * 2 ^ (2 ^ 303 * K)) := (pow_mul 2 _ _).symm
      _ ≤ 2 ^ (2 ^ (2 ^ 305 * K)) := Nat.pow_le_pow_right (by norm_num) hmul
  -- 合并上界：10 * (Starts + NonOrdF + 1) ≤ 2 ^ (2 ^ (2 ^ 310 * K))
  have h1B : 1 ≤ B := Nat.one_le_pow _ _ (by omega)
  have htotal : 10 * (P.Starts.card + P.NonOrdF.card + 1) ≤ 2 ^ (2 ^ (2 ^ 310 * K)) := by
    have hA : 10 * (P.Starts.card + P.NonOrdF.card + 1) ≤ 2 ^ 6 * (1 + P.NonOrdF.card) * J * B := by
      have h1 : P.Starts.card ≤ (1 + P.NonOrdF.card) * (2 * J * B) := by
        have : 1 + J * B ≤ 2 * J * B := by nlinarith
        exact le_trans hSt (Nat.mul_le_mul_left _ this)
      have h2 : P.NonOrdF.card + 1 ≤ (1 + P.NonOrdF.card) * (J * B) := by
        have : 1 ≤ J * B := by nlinarith
        nlinarith
      nlinarith
    have h6 : 2 ^ 6 * (1 + P.NonOrdF.card) ≤ 2 ^ (308 + K) := by
      have h1 : 1 + P.NonOrdF.card ≤ 2 ^ 301 * K := by
        have hpos : 1 ≤ 2 ^ 300 * K :=
          le_trans (Nat.one_le_two_pow) (Nat.le_mul_of_pos_right _ hKpos)
        have h2 : 2 ^ 301 * K = 2 * (2 ^ 300 * K) := by
          simpa [show (300 + 1 : ℕ) = 301 by norm_num] using hmul_pow 300 1
        rw [h2]; omega
      calc 2 ^ 6 * (1 + P.NonOrdF.card) ≤ 2 ^ 6 * (2 ^ 301 * K) := Nat.mul_le_mul_left _ h1
        _ = 2 ^ 307 * K := by rw [← mul_assoc, ← pow_add]
        _ ≤ 2 ^ 308 * 2 ^ K := Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) (by norm_num))
            (le_of_lt Nat.lt_two_pow_self)
        _ = 2 ^ (308 + K) := (pow_add 2 _ _).symm
    have hexp_sum : (308 + K) + 2 ^ 302 * K + 2 ^ (2 ^ 305 * K) ≤ 2 ^ (2 ^ 310 * K) := by
      have h1 : 308 + K + 2 ^ 302 * K ≤ 2 ^ (2 ^ 305 * K) := by
        have h308 : 308 ≤ 2 ^ 302 * K :=
          le_trans (le_trans (by norm_num : 308 ≤ 2 ^ 9)
            (Nat.pow_le_pow_right (by norm_num) (by norm_num : 9 ≤ 302)))
            (Nat.le_mul_of_pos_right _ hKpos)
        have hK302 : K ≤ 2 ^ 302 * K := Nat.le_mul_of_pos_left K (Nat.two_pow_pos _)
        have h8 : 2 ^ 305 * K = 8 * (2 ^ 302 * K) := by
          simpa [show (302 + 3 : ℕ) = 305 by norm_num] using hmul_pow 302 3
        have hle : 308 + K + 2 ^ 302 * K ≤ 2 ^ 305 * K := by rw [h8]; omega
        exact le_trans hle (le_of_lt Nat.lt_two_pow_self)
      have h2 : 2 ^ 305 * K + 1 ≤ 2 ^ 310 * K := by
        have h305 : 1 ≤ 2 ^ 305 * K :=
          le_trans (Nat.one_le_two_pow) (Nat.le_mul_of_pos_right _ hKpos)
        have h32 : 2 ^ 310 * K = 32 * (2 ^ 305 * K) := by
          simpa [show (305 + 5 : ℕ) = 310 by norm_num] using hmul_pow 305 5
        rw [h32]; omega
      calc (308 + K) + 2 ^ 302 * K + 2 ^ (2 ^ 305 * K)
          ≤ 2 ^ (2 ^ 305 * K) + 2 ^ (2 ^ 305 * K) := Nat.add_le_add_right h1 _
        _ = 2 ^ (2 ^ 305 * K + 1) := by rw [pow_succ]; ring
        _ ≤ 2 ^ (2 ^ 310 * K) := Nat.pow_le_pow_right (by norm_num) h2
    calc 10 * (P.Starts.card + P.NonOrdF.card + 1)
        ≤ 2 ^ 6 * (1 + P.NonOrdF.card) * J * B := hA
      _ ≤ 2 ^ (308 + K) * 2 ^ (2 ^ 302 * K) * 2 ^ (2 ^ (2 ^ 305 * K)) :=
          Nat.mul_le_mul (Nat.mul_le_mul h6 hJle) hB
      _ = 2 ^ ((308 + K) + 2 ^ 302 * K + 2 ^ (2 ^ 305 * K)) := by rw [← pow_add, ← pow_add]
      _ ≤ 2 ^ (2 ^ (2 ^ 310 * K)) := Nat.pow_le_pow_right (by norm_num) hexp_sum
  have hlt : 2 ^ 310 * K < Scholz.q ^ 10 := by
    rw [show K = Scholz.K from hK_eq]
    have hle : 2 ^ 310 * Scholz.K ≤ 2 ^ 320 * Scholz.K :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) (by norm_num))
    exact lt_of_le_of_lt hle two_pow_320_mul_K_lt_q10
  rw [D0_def]
  exact lt_of_le_of_lt htotal
    (Nat.pow_lt_pow_right (by norm_num) (Nat.pow_lt_pow_right (by norm_num) hlt))

end ConstPassStrings

section SvalBounds

lemma not_Exc_of_Ord {p : ℕ} (ho : P.Ord p) : ¬ P.Exc p := by
  obtain ⟨⟨h19, hwin, -⟩, -⟩ := ho
  have h := hwin.nex 19 (by norm_num)
  rwa [show p - 19 + 19 = p by omega] at h

lemma Sval_succ_le_nat {i : ℕ} (hi : i < P.C.nF 10) : P.Sval (i + 1) ≤ 4 * P.Sval i := by
  have h := P.S_succ_le hi
  exact_mod_cast h

lemma Sval_add_le {u d : ℕ} (h : u + d ≤ P.C.nF 10) : P.Sval (u + d) ≤ 4 ^ d * P.Sval u := by
  induction d with
  | zero => simp
  | succ d ih =>
    have h1 := P.Sval_succ_le_nat (show u + d < P.C.nF 10 by omega)
    have h2 := ih (by omega)
    rw [← Nat.add_assoc, pow_succ']
    exact le_trans h1 (by nlinarith)

lemma Sval_le_pow_nat {m : ℕ} (hm : m ≤ P.C.nF 10) : P.Sval m ≤ 4 ^ m * (2 ^ 20 * P.K) := by
  have h := P.S_le_pow m hm
  exact_mod_cast h

lemma n_le_Sval_full : P.n ≤ P.Sval (P.C.nF 10) := by
  have h := P.S_full_ge
  exact_mod_cast h

lemma wexp_le_two_Sval_of_Ord {p : ℕ} (hp : p < P.C.nF 10) (ho : P.Ord p) :
    P.wexp p ≤ 2 * P.Sval p := by
  have hne := P.not_Exc_of_Ord ho
  have htb := (P.t_bounds hne).2
  have hS := (P.nonexc_bounds hne).1
  have hK := P.K_ge
  have heps : P.epsv (P.gate p) = 1 ∨ P.epsv (P.gate p) = 2 := P.OrdG_eps ⟨p, hp, rfl, ho⟩
  have hw : P.wexp p ≤ P.C.l 10 (P.gate p) + 1 := by
    unfold wexp; omega
  have hreal : (P.wexp p : ℝ) ≤ (2 * P.Sval p : ℕ) := by
    have hw' : (P.wexp p : ℝ) ≤ P.C.l 10 (P.gate p) + 1 := by exact_mod_cast hw
    have hS10 : (10 : ℝ) ≤ P.Sval p := by
      have : (2 : ℝ) ^ 100 * P.K ≥ 10 := by
        have : (2 : ℝ) ^ 20 ≤ P.K := hK
        have : (1 : ℝ) ≤ 2 ^ 100 := one_le_pow₀ (by norm_num)
        nlinarith
      linarith
    have hhalf : (1 / 2 : ℝ) ^ 100 ≤ 1 / 2 := by
      calc (1 / 2 : ℝ) ^ 100 ≤ (1 / 2) ^ 1 := pow_le_pow_of_le_one (by positivity) (by norm_num) (by norm_num)
        _ = 1 / 2 := pow_one _
    push_cast
    nlinarith
  exact_mod_cast hreal

lemma Sval_le_two_wexp_of_Ord {p : ℕ} (hp : p < P.C.nF 10) (ho : P.Ord p) :
    P.Sval p ≤ 2 * P.wexp p := by
  have hne := P.not_Exc_of_Ord ho
  have htb := (P.t_bounds hne).1
  have heps : P.epsv (P.gate p) = 1 ∨ P.epsv (P.gate p) = 2 := P.OrdG_eps ⟨p, hp, rfl, ho⟩
  have hw : P.C.l 10 (P.gate p) ≤ P.wexp p := by
    unfold wexp; omega
  have hreal : (P.Sval p : ℝ) ≤ (2 * P.wexp p : ℕ) := by
    have hw' : (P.C.l 10 (P.gate p) : ℝ) ≤ P.wexp p := by exact_mod_cast hw
    have hhalf : (1 / 2 : ℝ) ^ 100 ≤ 1 / 2 := by
      calc (1 / 2 : ℝ) ^ 100 ≤ (1 / 2) ^ 1 := pow_le_pow_of_le_one (by positivity) (by norm_num) (by norm_num)
        _ = 1 / 2 := pow_one _
    have hS0 : (0 : ℝ) ≤ P.Sval p := Nat.cast_nonneg _
    push_cast
    nlinarith
  exact_mod_cast hreal

end SvalBounds

section LongStringsAndEq14

open Classical in
/-- 第 4.1–4.2 节选出的长串与尺度数据，附带 (14) 全部性质。 -/
structure LongStr (P : Setting) where
  jF : ℕ
  hjF : jF < Scholz.D0
  hgap : ∀ a ∈ P.Starts, P.strEnd a - a ≤ Scholz.D jF ∨ Scholz.D (jF + 1) ≤ P.strEnd a - a
  r : ℕ
  aIdx : ℕ → ℕ
  bIdx : ℕ → ℕ
  L : ℕ → ℕ
  Ai : ℕ → ℕ
  Bi : ℕ → ℕ
  hbIdx_eq : ∀ i, 1 ≤ i → i ≤ r → bIdx i = P.strEnd (aIdx i)
  hL_eq : ∀ i, 1 ≤ i → i ≤ r → L i = bIdx i - aIdx i
  hAi_eq : ∀ i, 1 ≤ i → i ≤ r → Ai i = P.wexp (aIdx i)
  hAi_top : Ai (r + 1) = P.n
  hBi_eq : ∀ i, 1 ≤ i → i ≤ r → Bi i = 2 ^ (L i) * Ai i
  haIdx_mem : ∀ i, 1 ≤ i → i ≤ r → aIdx i ∈ P.Starts
  haIdx_strict : ∀ i j, 1 ≤ i → i < j → j ≤ r → aIdx i < aIdx j
  hlong_iff : ∀ a ∈ P.Starts, Scholz.D (jF + 1) ≤ P.strEnd a - a ↔ ∃ i, 1 ≤ i ∧ i ≤ r ∧ aIdx i = a
  hbIdx_le_next : ∀ i, 1 ≤ i → i < r → bIdx i ≤ aIdx (i + 1)
  hbIdx_le_nF : ∀ i, 1 ≤ i → i ≤ r → bIdx i ≤ P.C.nF 10
  hL_ge : ∀ i, 1 ≤ i → i ≤ r → Scholz.D (jF + 1) ≤ L i
  hr_pos : 1 ≤ r
  hr_lt : r < Scholz.D jF
  hAi_pos : ∀ i, 1 ≤ i → i ≤ r + 1 → 0 < Ai i
  hAi1_lt : Ai 1 < Scholz.E (Scholz.D jF)
  hBi_le_Ai : ∀ i, 1 ≤ i → i ≤ r → Bi i ≤ Ai (i + 1)
  hAi_le_Rs1_Bi : ∀ i, 1 ≤ i → i ≤ r → Ai (i + 1) ≤ Scholz.E (Scholz.D jF) * Bi i
  hRval_a : ∀ i, 1 ≤ i → i ≤ r → P.Rval (aIdx i) = (1 / 2 : ℝ) ^ (Ai i)
  hRval_b : ∀ i, 1 ≤ i → i ≤ r → P.Rval (bIdx i) = (1 / 2 : ℝ) ^ (Bi i)
  hsum_L : |((∑ i ∈ Finset.Icc 1 r, L i : ℕ) : ℤ) - (P.c : ℤ)| ≤ ((Scholz.D jF) ^ 3 : ℕ)
  hnonlong_card : ((Finset.range (P.C.nF 10)).filter
      (fun p => ∀ i, 1 ≤ i → i ≤ r → ¬ (aIdx i ≤ p ∧ p < bIdx i))).card < (Scholz.D jF) ^ 2
  hsmall : 10 * (P.Starts.card + P.NonOrdF.card + 1) < Scholz.D jF

namespace LongStr

variable {P : Setting} (LS : P.LongStr)

/-- 尺度 `F = D_{jF}`。 -/
def F : ℕ := Scholz.D LS.jF

/-- 塔式尺度 `R_a^* = E^{∘a}(F)`。 -/
def Rs (a : ℕ) : ℕ := Scholz.E^[a] LS.F

/-- 长串长度下界 `G_* = D_{jF+1} = R_{20}^*`。 -/
def Gstar : ℕ := Scholz.D (LS.jF + 1)

lemma D0_le_F : Scholz.D0 ≤ LS.F := D0_le_D LS.jF
lemma sixteen_le_F : 16 ≤ LS.F := le_trans sixteen_le_D0 LS.D0_le_F
lemma Rs_zero : LS.Rs 0 = LS.F := by unfold Rs; simp
lemma Rs_succ (a : ℕ) : LS.Rs (a + 1) = Scholz.E (LS.Rs a) := Function.iterate_succ_apply' _ _ _
lemma Rs_20 : LS.Rs 20 = LS.Gstar := (D_succ LS.jF).symm
lemma Rs_mono {a b : ℕ} (h : a ≤ b) : LS.Rs a ≤ LS.Rs b := E_iter_le_of_le h
lemma Rs_lt {a b : ℕ} (h : a < b) : LS.Rs a < LS.Rs b := E_iter_lt_of_lt h
lemma sixteen_le_Rs (a : ℕ) : 16 ≤ LS.Rs a := by
  have h0 : LS.Rs 0 ≤ LS.Rs a := LS.Rs_mono (Nat.zero_le a)
  rw [LS.Rs_zero] at h0
  exact le_trans LS.sixteen_le_F h0
lemma E_Gstar_lt_T : Scholz.E LS.Gstar < Scholz.T := E_D_succ_lt_T LS.hjF
lemma Gstar_lt_T : LS.Gstar < Scholz.T := lt_trans (lt_E _) LS.E_Gstar_lt_T
lemma Gstar_lt_c : LS.Gstar < Scholz.c := lt_trans LS.Gstar_lt_T T_lt_c

end LongStr

/-- 存在满足 (14) 全部性质的长串与尺度分解 `LongStr`。 -/
theorem exists_LongStr (hn : P.n = Scholz.n) (hc : P.c = Scholz.c) (hK : P.K = Scholz.K) :
    Nonempty P.LongStr := by
  classical
  have hsmall0 : 10 * (P.Starts.card + P.NonOrdF.card + 1) < Scholz.D0 :=
    P.card_Starts_add_NonOrdF_lt hK
  -- 鸽笼选取 jF < D0
  have hex_jF : ∃ j < Scholz.D0,
      ∀ a ∈ P.Starts, P.strEnd a - a ≤ Scholz.D j ∨ Scholz.D (j + 1) ≤ P.strEnd a - a := by
    let BadJ := (Finset.range Scholz.D0).filter (fun j =>
      ∃ a ∈ P.Starts, Scholz.D j < P.strEnd a - a ∧ P.strEnd a - a < Scholz.D (j + 1))
    have hBadJ_lt : BadJ.card < Scholz.D0 := by
      have hex_a : ∀ j ∈ BadJ, ∃ a ∈ P.Starts,
          Scholz.D j < P.strEnd a - a ∧ P.strEnd a - a < Scholz.D (j + 1) :=
        fun j hj => (Finset.mem_filter.mp hj).2
      choose f hf using hex_a
      have hinj : Set.InjOn (fun j => if h : j ∈ BadJ then f j h else 0) (BadJ : Set ℕ) := by
        intro j1 hj1 j2 hj2 heq
        have hj1' : j1 ∈ BadJ := Finset.mem_coe.mp hj1
        have hj2' : j2 ∈ BadJ := Finset.mem_coe.mp hj2
        simp only [hj1', hj2', ↓reduceDIte] at heq
        have h1 := (hf j1 hj1').2
        have h2 := (hf j2 hj2').2
        rw [heq] at h1
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hlt
        · have : Scholz.D (j1 + 1) ≤ Scholz.D j2 := D_mono hlt
          omega
        · have : Scholz.D (j2 + 1) ≤ Scholz.D j1 := D_mono hlt
          omega
      have hcard := Finset.card_le_card_of_injOn (fun j => if h : j ∈ BadJ then f j h else 0)
        (fun j hj => by
          have hj' : j ∈ BadJ := Finset.mem_coe.mp hj
          simp only [hj', ↓reduceDIte]
          exact Finset.mem_coe.mpr (hf j hj').1) hinj
      omega
    have hne : (Finset.range Scholz.D0 \ BadJ).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hem
      have hsub : Finset.range Scholz.D0 ⊆ BadJ := Finset.sdiff_eq_empty_iff_subset.mp hem
      have := Finset.card_le_card hsub
      rw [Finset.card_range] at this
      omega
    obtain ⟨j, hj⟩ := hne
    obtain ⟨hjR, hjN⟩ := Finset.mem_sdiff.mp hj
    refine ⟨j, Finset.mem_range.mp hjR, fun a ha => ?_⟩
    by_contra hno
    push Not at hno
    exact hjN (Finset.mem_filter.mpr ⟨hjR, a, ha, hno.1, hno.2⟩)
  obtain ⟨jF, hjF, hgap⟩ := hex_jF
  -- 用不透明变量 F, Gstar, EF 避免 tactic 对 D / E^[20] 做 whnf 展开
  obtain ⟨F, hF_eq⟩ : ∃ F, F = Scholz.D jF := ⟨_, rfl⟩
  obtain ⟨Gstar, hGstar_eq⟩ : ∃ Gstar, Gstar = Scholz.D (jF + 1) := ⟨_, rfl⟩
  obtain ⟨EF, hEF_eq⟩ : ∃ EF, EF = Scholz.E F := ⟨_, rfl⟩
  have hD0_F : Scholz.D0 ≤ F := by rw [hF_eq]; exact D0_le_D jF
  have h16_F : 16 ≤ F := le_trans sixteen_le_D0 hD0_F
  have hsmall : 10 * (P.Starts.card + P.NonOrdF.card + 1) < F := lt_of_lt_of_le hsmall0 hD0_F
  have h2F3_lt_EF : 2 ^ (F ^ 3) < EF := by
    rw [hEF_eq]
    exact two_pow_lt_E (Nat.pow_lt_pow_right (by omega) (by norm_num : 3 < 20))
  have hF3_lt_c : F ^ 3 < Scholz.c := by
    have h1 : F ^ 3 < EF := lt_trans Nat.lt_two_pow_self h2F3_lt_EF
    have h2 : EF ≤ Gstar := by
      rw [hEF_eq, hGstar_eq, hF_eq, D_succ]
      change Scholz.E^[1] (Scholz.D jF) ≤ Scholz.E^[20] (Scholz.D jF)
      exact E_iter_le_of_le (by norm_num : 1 ≤ 20)
    have h3 : Gstar < Scholz.T := by
      rw [hGstar_eq]
      exact lt_trans (lt_E _) (E_D_succ_lt_T hjF)
    exact lt_trans (lt_of_lt_of_le h1 h2) (lt_trans h3 T_lt_c)
  -- 排序长串起点
  let LongSt := P.Starts.filter (fun a => Gstar ≤ P.strEnd a - a)
  obtain ⟨r, hr_eq⟩ : ∃ r, r = LongSt.card := ⟨_, rfl⟩
  let emb : Fin r ↪o ℕ := LongSt.orderEmbOfFin hr_eq.symm
  let aIdx : ℕ → ℕ := fun i =>
    if h : 1 ≤ i ∧ i ≤ r then emb ⟨i - 1, Nat.sub_lt_left_of_lt_add h.1 (Nat.add_comm r 1 ▸ Nat.lt_succ_of_le h.2)⟩ else 0
  let bIdx : ℕ → ℕ := fun i => P.strEnd (aIdx i)
  let L : ℕ → ℕ := fun i => bIdx i - aIdx i
  let Ai : ℕ → ℕ := fun i => if i = r + 1 then P.n else P.wexp (aIdx i)
  let Bi : ℕ → ℕ := fun i => 2 ^ (L i) * Ai i
  have haIdx_in_Long : ∀ i, 1 ≤ i → i ≤ r → aIdx i ∈ LongSt := by
    intro i hi1 hir
    have hcond : 1 ≤ i ∧ i ≤ r := ⟨hi1, hir⟩
    simp only [aIdx, hcond]
    exact Finset.orderEmbOfFin_mem LongSt hr_eq.symm _
  have haIdx_mem : ∀ i, 1 ≤ i → i ≤ r → aIdx i ∈ P.Starts := fun i h1 h2 =>
    (Finset.mem_filter.mp (haIdx_in_Long i h1 h2)).1
  have hL_ge : ∀ i, 1 ≤ i → i ≤ r → Gstar ≤ L i := fun i h1 h2 =>
    (Finset.mem_filter.mp (haIdx_in_Long i h1 h2)).2
  have haIdx_strict : ∀ i j, 1 ≤ i → i < j → j ≤ r → aIdx i < aIdx j := by
    intro i j hi1 hij hjr
    have hc1 : 1 ≤ i ∧ i ≤ r := ⟨hi1, by omega⟩
    have hc2 : 1 ≤ j ∧ j ≤ r := ⟨by omega, hjr⟩
    simp only [aIdx, hc1, hc2]
    exact emb.strictMono (show (⟨i - 1, _⟩ : Fin r) < ⟨j - 1, _⟩ by
      simp only [Fin.mk_lt_mk]; omega)
  have haIdx_lt_bIdx : ∀ i, 1 ≤ i → i ≤ r → aIdx i < bIdx i := fun i hi1 hir =>
    P.strEnd_gt ((P.mem_Starts).mp (haIdx_mem i hi1 hir)).1
  have hlong_iff : ∀ a ∈ P.Starts, Gstar ≤ P.strEnd a - a ↔ ∃ i, 1 ≤ i ∧ i ≤ r ∧ aIdx i = a := by
    intro a ha
    constructor
    · intro hG
      have haL : a ∈ LongSt := Finset.mem_filter.mpr ⟨ha, hG⟩
      have hrng : a ∈ Set.range emb := by
        rw [Finset.range_orderEmbOfFin LongSt hr_eq.symm]
        exact haL
      obtain ⟨k, hk⟩ := hrng
      refine ⟨k.1 + 1, by omega, by omega, ?_⟩
      have hc : 1 ≤ k.1 + 1 ∧ k.1 + 1 ≤ r := ⟨by omega, by omega⟩
      simp only [aIdx, hc]
      simpa using hk
    · rintro ⟨i, hi1, hir, rfl⟩
      exact hL_ge i hi1 hir
  have hbIdx_le_next : ∀ i, 1 ≤ i → i < r → bIdx i ≤ aIdx (i + 1) := fun i hi1 hir =>
    P.strEnd_le_of_lt (haIdx_mem i hi1 (by omega)) (haIdx_mem (i + 1) (by omega) (by omega))
      (haIdx_strict i (i + 1) hi1 (by omega) (by omega))
  have hbIdx_le_aIdx_of_lt : ∀ i j, 1 ≤ i → i < j → j ≤ r → bIdx i ≤ aIdx j := by
    intro i j hi1 hij hjr
    have h1 := hbIdx_le_next i hi1 (by omega)
    rcases eq_or_lt_of_le (show i + 1 ≤ j by omega) with rfl | hlt
    · exact h1
    · exact le_trans h1 (le_of_lt (haIdx_strict (i + 1) j (by omega) hlt hjr))
  have hbIdx_le_nF : ∀ i, 1 ≤ i → i ≤ r → bIdx i ≤ P.C.nF 10 := fun i hi1 hir =>
    P.strEnd_le ((P.mem_Starts).mp (haIdx_mem i hi1 hir)).1
  have hr_lt : r < F := by
    have : r ≤ P.Starts.card := by rw [hr_eq]; exact Finset.card_filter_le _ _
    omega
  -- 非长串位置总数 < F^2
  let NonLong := (Finset.range (P.C.nF 10)).filter
    (fun p => ∀ i, 1 ≤ i → i ≤ r → ¬ (aIdx i ≤ p ∧ p < bIdx i))
  have hmem_NonLong : ∀ p, p ∈ NonLong ↔
      p < P.C.nF 10 ∧ ∀ i, 1 ≤ i → i ≤ r → ¬ (aIdx i ≤ p ∧ p < bIdx i) := by
    intro p; simp only [NonLong, Finset.mem_filter, Finset.mem_range]
  have hnonlong_card : NonLong.card < F ^ 2 := by
    let ShortSt := P.Starts.filter (fun a => P.strEnd a - a ≤ F)
    let NonOrdP := (Finset.range (P.C.nF 10)).filter (fun p => ¬ P.Ord p)
    have hsub : NonLong ⊆ NonOrdP ∪ ShortSt.biUnion (fun a => Finset.Ico a (P.strEnd a)) := by
      intro p hp
      obtain ⟨hpN, hpNL⟩ := (hmem_NonLong p).mp hp
      have hpR : p ∈ Finset.range (P.C.nF 10) := Finset.mem_range.mpr hpN
      by_cases ho : P.Ord p
      · apply Finset.mem_union_right
        obtain ⟨a, ⟨haSt, hap, hpa⟩, -⟩ := P.exists_unique_start_of_Ord hpN ho
        refine Finset.mem_biUnion.mpr ⟨a, Finset.mem_filter.mpr ⟨haSt, ?_⟩,
          Finset.mem_Ico.mpr ⟨hap, hpa⟩⟩
        rcases hgap a haSt with hsh | hlg
        · rwa [← hF_eq] at hsh
        · exfalso
          rw [← hGstar_eq] at hlg
          obtain ⟨i, hi1, hir, rfl⟩ := (hlong_iff a haSt).mp hlg
          exact hpNL i hi1 hir ⟨hap, hpa⟩
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hpR, ho⟩)
    have hNO : NonOrdP.card = P.NonOrdF.card := P.card_NonOrdF_eq.symm
    have h1 := Finset.card_le_card hsub
    have h2 := Finset.card_union_le NonOrdP (ShortSt.biUnion (fun a => Finset.Ico a (P.strEnd a)))
    have h3 : (ShortSt.biUnion (fun a => Finset.Ico a (P.strEnd a))).card ≤ P.Starts.card * F := by
      calc (ShortSt.biUnion (fun a => Finset.Ico a (P.strEnd a))).card
          ≤ ∑ a ∈ ShortSt, (Finset.Ico a (P.strEnd a)).card := Finset.card_biUnion_le
        _ ≤ ∑ _a ∈ ShortSt, F := Finset.sum_le_sum (fun a ha => by
            rw [Nat.card_Ico]; exact (Finset.mem_filter.mp ha).2)
        _ = ShortSt.card * F := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ P.Starts.card * F := Nat.mul_le_mul_right F (Finset.card_filter_le _ _)
    have h4 : NonLong.card ≤ P.NonOrdF.card + P.Starts.card * F := by omega
    nlinarith only [h4, hsmall, h16_F]
  -- 每个间隙子集都包含于 NonLong
  have hgap_sub_init : ∀ h1 : 1 ≤ r, Finset.range (aIdx 1) ⊆ NonLong := by
    intro h1 p hp
    have hpa : p < aIdx 1 := Finset.mem_range.mp hp
    have haN : aIdx 1 < P.C.nF 10 := ((P.mem_Starts).mp (haIdx_mem 1 le_rfl h1)).1
    refine (hmem_NonLong p).mpr ⟨by omega, fun i hi1 hir ⟨hle, _⟩ => ?_⟩
    by_cases hi : i = 1
    · subst hi; omega
    · have := haIdx_strict 1 i le_rfl (by omega) hir; omega
  have hgap_sub_mid : ∀ i, 1 ≤ i → i < r → Finset.Ico (bIdx i) (aIdx (i + 1)) ⊆ NonLong := by
    intro i hi1 hir p hp
    obtain ⟨hbp, hpa⟩ := Finset.mem_Ico.mp hp
    have haN : aIdx (i + 1) < P.C.nF 10 :=
      ((P.mem_Starts).mp (haIdx_mem (i + 1) (by omega) (by omega))).1
    refine (hmem_NonLong p).mpr ⟨by omega, fun j hj1 hjr ⟨hj1p, hj2p⟩ => ?_⟩
    rcases lt_or_ge i j with hlt | hge
    · by_cases hj : j = i + 1
      · subst hj; omega
      · have := haIdx_strict (i + 1) j (by omega) (by omega) hjr; omega
    · by_cases hj : j = i
      · subst hj; omega
      · have := hbIdx_le_aIdx_of_lt j i hj1 (by omega) (by omega)
        have := haIdx_lt_bIdx i hi1 (by omega)
        omega
  have hgap_sub_end : ∀ h1 : 1 ≤ r, Finset.Ico (bIdx r) (P.C.nF 10) ⊆ NonLong := by
    intro h1 p hp
    obtain ⟨hbp, hpN⟩ := Finset.mem_Ico.mp hp
    refine (hmem_NonLong p).mpr ⟨hpN, fun j hj1 hjr ⟨_, hj2p⟩ => ?_⟩
    by_cases hj : j = r
    · subst hj; omega
    · have := hbIdx_le_aIdx_of_lt j r hj1 (by omega) le_rfl
      have := haIdx_lt_bIdx r h1 le_rfl
      omega
  -- 证明 1 ≤ r
  have hK_lt_F : P.K < F := by rw [hK]; exact lt_of_lt_of_le K_lt_D0 hD0_F
  have hr_pos : 1 ≤ r := by
    by_contra hr0
    have hr_eq0 : r = 0 := by omega
    have hM_lt : P.C.nF 10 < F ^ 2 := by
      have hsub : Finset.range (P.C.nF 10) ⊆ NonLong := by
        intro p hp
        exact (hmem_NonLong p).mpr ⟨Finset.mem_range.mp hp, fun i hi1 hir => by omega⟩
      have := Finset.card_le_card hsub
      rw [Finset.card_range] at this
      omega
    have hn_le : P.n ≤ 4 ^ (P.C.nF 10) * (2 ^ 20 * P.K) :=
      le_trans P.n_le_Sval_full (P.Sval_le_pow_nat le_rfl)
    have hbound : 4 ^ (P.C.nF 10) * (2 ^ 20 * P.K) < 2 ^ (F ^ 3) := by
      have h4 : 4 ^ (P.C.nF 10) ≤ 2 ^ (2 * F ^ 2) := by
        calc 4 ^ (P.C.nF 10) = (2 ^ 2) ^ (P.C.nF 10) := by norm_num
          _ = 2 ^ (2 * P.C.nF 10) := (pow_mul 2 2 _).symm
          _ ≤ 2 ^ (2 * F ^ 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have hKF : 2 ^ 20 * P.K < 2 ^ (20 + F) := by
        rw [pow_add]
        exact Nat.mul_lt_mul_of_pos_left (lt_trans hK_lt_F Nat.lt_two_pow_self) (Nat.two_pow_pos _)
      have hexp : 2 * F ^ 2 + (20 + F) ≤ F ^ 3 := by nlinarith only [h16_F]
      calc 4 ^ (P.C.nF 10) * (2 ^ 20 * P.K)
          ≤ 2 ^ (2 * F ^ 2) * (2 ^ 20 * P.K) := Nat.mul_le_mul_right _ h4
        _ < 2 ^ (2 * F ^ 2) * 2 ^ (20 + F) :=
            Nat.mul_lt_mul_of_pos_left hKF (Nat.two_pow_pos _)
        _ = 2 ^ (2 * F ^ 2 + (20 + F)) := (pow_add 2 _ _).symm
        _ ≤ 2 ^ (F ^ 3) := Nat.pow_le_pow_right (by norm_num) hexp
    have h2c : 2 ^ Scholz.c < P.n := by rw [hn]; exact two_pow_c_lt_n
    have h2lt : 2 ^ (F ^ 3) < 2 ^ Scholz.c := Nat.pow_lt_pow_right (by norm_num) hF3_lt_c
    omega
  -- 以下 1 ≤ r，证各 Rval、Ai、Bi 关系与转移上界
  have hAi_eq : ∀ i, 1 ≤ i → i ≤ r → Ai i = P.wexp (aIdx i) := fun i _ hir => by
    have hne : i ≠ r + 1 := by omega
    simp [Ai, hne]
  have hAi_top : Ai (r + 1) = P.n := by simp [Ai]
  have hRval_a : ∀ i, 1 ≤ i → i ≤ r → P.Rval (aIdx i) = (1 / 2 : ℝ) ^ (Ai i) := by
    intro i hi1 hir
    have ho : P.Ord (aIdx i) := ((P.mem_Starts).mp (haIdx_mem i hi1 hir)).2.1
    rw [hAi_eq i hi1 hir]
    exact (P.Ord_spec ho).2.2.2.1
  have hRval_b : ∀ i, 1 ≤ i → i ≤ r → P.Rval (bIdx i) = (1 / 2 : ℝ) ^ (Bi i) := by
    intro i hi1 hir
    dsimp only [Bi, L, bIdx]
    rw [hAi_eq i hi1 hir]
    exact P.Rval_strEnd (haIdx_mem i hi1 hir)
  have hAi_pos : ∀ i, 1 ≤ i → i ≤ r + 1 → 0 < Ai i := by
    intro i hi1 hir
    by_cases htop : i = r + 1
    · rw [htop, hAi_top, hn]
      exact lt_trans (Nat.two_pow_pos Scholz.c) two_pow_c_lt_n
    · rw [hAi_eq i hi1 (by omega)]
      obtain ⟨haN, haOrd, -⟩ := (P.mem_Starts).mp (haIdx_mem i hi1 (by omega))
      exact P.one_le_wOf ⟨aIdx i, haN, rfl, haOrd⟩
  have hBi_le_Ai : ∀ i, 1 ≤ i → i ≤ r → Bi i ≤ Ai (i + 1) := by
    intro i hi1 hir
    by_cases hlast : i = r
    · rw [hlast]
      have hanti := P.Rval_anti (hbIdx_le_nF r hr_pos le_rfl)
      rw [P.Rval_nF, hRval_b r hr_pos le_rfl] at hanti
      rw [hAi_top]
      exact half_pow_le_iff.mp hanti
    · have hanti := P.Rval_anti (hbIdx_le_next i hi1 (by omega))
      rw [hRval_a (i + 1) (by omega) (by omega), hRval_b i hi1 hir] at hanti
      exact half_pow_le_iff.mp hanti
  -- Sval (bIdx i) ≤ 4 * Bi i
  have hSval_b : ∀ i, 1 ≤ i → i ≤ r → P.Sval (bIdx i) ≤ 4 * Bi i := by
    intro i hi1 hir
    have haSt := haIdx_mem i hi1 hir
    have hgt := haIdx_lt_bIdx i hi1 hir
    have hbN := hbIdx_le_nF i hi1 hir
    set p := bIdx i - 1 with hp_def
    have hb_eq : bIdx i = P.strEnd (aIdx i) := rfl
    have hp_eq : p + 1 = bIdx i := by omega
    have hpOrd : P.Ord p := P.ord_of_mem_str (k := p) haSt (by omega) (by omega)
    have hS1 : P.Sval (bIdx i) ≤ 4 * P.Sval p := by
      rw [← hp_eq]; exact P.Sval_succ_le_nat (by omega)
    have hS2 : P.Sval p ≤ 2 * P.wexp p := P.Sval_le_two_wexp_of_Ord (by omega) hpOrd
    have hw : P.wexp p = 2 ^ (p - aIdx i) * P.wexp (aIdx i) :=
      P.wexp_of_str (k := p) haSt (by omega) (by omega)
    have h2w : 2 * P.wexp p = Bi i := by
      dsimp only [Bi, L]
      rw [hw, hAi_eq i hi1 hir]
      have hsub : bIdx i - aIdx i = (p - aIdx i) + 1 := by omega
      rw [hsub, pow_succ']; ring
    calc P.Sval (bIdx i) ≤ 4 * P.Sval p := hS1
      _ ≤ 4 * (2 * P.wexp p) := Nat.mul_le_mul_left 4 hS2
      _ = 4 * Bi i := by rw [h2w]
  -- 精确转移界
  have hAi1_exact : Ai 1 ≤ 2 * (4 ^ (aIdx 1) * (2 ^ 20 * P.K)) := by
    obtain ⟨haN, haOrd, -⟩ := (P.mem_Starts).mp (haIdx_mem 1 le_rfl hr_pos)
    rw [hAi_eq 1 le_rfl hr_pos]
    exact le_trans (P.wexp_le_two_Sval_of_Ord haN haOrd)
      (Nat.mul_le_mul_left 2 (P.Sval_le_pow_nat (le_of_lt haN)))
  have hmid_exact : ∀ i, 1 ≤ i → i < r →
      Ai (i + 1) ≤ 8 * 4 ^ (aIdx (i + 1) - bIdx i) * Bi i := by
    intro i hi1 hir
    obtain ⟨haN, haOrd, -⟩ := (P.mem_Starts).mp (haIdx_mem (i + 1) (by omega) (by omega))
    have hle := hbIdx_le_next i hi1 hir
    have hSadd : P.Sval (aIdx (i + 1)) ≤ 4 ^ (aIdx (i + 1) - bIdx i) * P.Sval (bIdx i) := by
      have := P.Sval_add_le (u := bIdx i) (d := aIdx (i + 1) - bIdx i) (by omega)
      rwa [show bIdx i + (aIdx (i + 1) - bIdx i) = aIdx (i + 1) by omega] at this
    have hSb := hSval_b i hi1 (by omega)
    have hw := P.wexp_le_two_Sval_of_Ord haN haOrd
    rw [hAi_eq (i + 1) (by omega) (by omega)]
    calc P.wexp (aIdx (i + 1)) ≤ 2 * P.Sval (aIdx (i + 1)) := hw
      _ ≤ 2 * (4 ^ (aIdx (i + 1) - bIdx i) * P.Sval (bIdx i)) := Nat.mul_le_mul_left 2 hSadd
      _ ≤ 2 * (4 ^ (aIdx (i + 1) - bIdx i) * (4 * Bi i)) :=
          Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left _ hSb)
      _ = 8 * 4 ^ (aIdx (i + 1) - bIdx i) * Bi i := by ring
  have hlast_exact : Ai (r + 1) ≤ 4 * 4 ^ (P.C.nF 10 - bIdx r) * Bi r := by
    have hbN := hbIdx_le_nF r hr_pos le_rfl
    have hSadd : P.Sval (P.C.nF 10) ≤ 4 ^ (P.C.nF 10 - bIdx r) * P.Sval (bIdx r) := by
      have := P.Sval_add_le (u := bIdx r) (d := P.C.nF 10 - bIdx r) (by omega)
      rwa [show bIdx r + (P.C.nF 10 - bIdx r) = P.C.nF 10 by omega] at this
    have hSb := hSval_b r hr_pos le_rfl
    rw [hAi_top]
    calc P.n ≤ P.Sval (P.C.nF 10) := P.n_le_Sval_full
      _ ≤ 4 ^ (P.C.nF 10 - bIdx r) * P.Sval (bIdx r) := hSadd
      _ ≤ 4 ^ (P.C.nF 10 - bIdx r) * (4 * Bi r) := Nat.mul_le_mul_left _ hSb
      _ = 4 * 4 ^ (P.C.nF 10 - bIdx r) * Bi r := by ring
  -- 各段间隙长度之和 < F^2
  have ha1_lt : aIdx 1 < F ^ 2 := by
    have := Finset.card_le_card (hgap_sub_init hr_pos)
    rw [Finset.card_range] at this
    omega
  have hmid_lt : ∀ i, 1 ≤ i → i < r → aIdx (i + 1) - bIdx i < F ^ 2 := by
    intro i hi1 hir
    have := Finset.card_le_card (hgap_sub_mid i hi1 hir)
    rw [Nat.card_Ico] at this
    omega
  have hlast_lt : P.C.nF 10 - bIdx r < F ^ 2 := by
    have := Finset.card_le_card (hgap_sub_end hr_pos)
    rw [Nat.card_Ico] at this
    omega
  have hsum_gaps : aIdx 1 + (∑ i ∈ Finset.Ico 1 r, (aIdx (i + 1) - bIdx i)) +
      (P.C.nF 10 - bIdx r) < F ^ 2 := by
    let U0 := Finset.range (aIdx 1)
    let Umid := (Finset.Ico 1 r).biUnion (fun i => Finset.Ico (bIdx i) (aIdx (i + 1)))
    let Uend := Finset.Ico (bIdx r) (P.C.nF 10)
    have hsub : U0 ∪ Umid ∪ Uend ⊆ NonLong := by
      intro p hp
      rcases Finset.mem_union.mp hp with h12 | h3
      · rcases Finset.mem_union.mp h12 with h1 | h2
        · exact hgap_sub_init hr_pos h1
        · obtain ⟨i, hi, hpI⟩ := Finset.mem_biUnion.mp h2
          obtain ⟨hi1, hir⟩ := Finset.mem_Ico.mp hi
          exact hgap_sub_mid i hi1 hir hpI
      · exact hgap_sub_end hr_pos h3
    have hdisj_mid : (Finset.Ico 1 r : Set ℕ).PairwiseDisjoint
        (fun i => Finset.Ico (bIdx i) (aIdx (i + 1))) := by
      intro i hi j hj hne
      simp only [Finset.coe_Ico, Set.mem_Ico] at hi hj
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      obtain ⟨h1a, h1b⟩ := Finset.mem_Ico.mp hp1
      obtain ⟨h2a, h2b⟩ := Finset.mem_Ico.mp hp2
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · have hstep := haIdx_lt_bIdx j hj.1 (by omega)
        rcases eq_or_lt_of_le (show i + 1 ≤ j by omega) with heq | hlt'
        · rw [heq] at h1b; omega
        · have := haIdx_strict (i + 1) j (by omega) hlt' (by omega); omega
      · have hstep := haIdx_lt_bIdx i hi.1 (by omega)
        rcases eq_or_lt_of_le (show j + 1 ≤ i by omega) with heq | hlt'
        · rw [heq] at h2b; omega
        · have := haIdx_strict (j + 1) i (by omega) hlt' (by omega); omega
    have hdisj0m : Disjoint U0 Umid := by
      rw [Finset.disjoint_left]
      intro p hp0 hpm
      have hpa := Finset.mem_range.mp hp0
      obtain ⟨i, hi, hpI⟩ := Finset.mem_biUnion.mp hpm
      obtain ⟨hi1, hir⟩ := Finset.mem_Ico.mp hi
      have hbp := (Finset.mem_Ico.mp hpI).1
      have hstep := haIdx_lt_bIdx i hi1 (by omega)
      rcases eq_or_lt_of_le hi1 with rfl | hlt
      · omega
      · have := haIdx_strict 1 i le_rfl hlt (by omega); omega
    have hdisj0m_e : Disjoint (U0 ∪ Umid) Uend := by
      rw [Finset.disjoint_left]
      intro p hp12 hpe
      have hbr := (Finset.mem_Ico.mp hpe).1
      have hstep_r := haIdx_lt_bIdx r hr_pos le_rfl
      rcases Finset.mem_union.mp hp12 with hp0 | hpm
      · have hpa := Finset.mem_range.mp hp0
        rcases eq_or_lt_of_le hr_pos with h1r | h1r
        · rw [← h1r] at hstep_r hbr; omega
        · have := haIdx_strict 1 r le_rfl h1r le_rfl; omega
      · obtain ⟨i, hi, hpI⟩ := Finset.mem_biUnion.mp hpm
        obtain ⟨hi1, hir⟩ := Finset.mem_Ico.mp hi
        have hpa := (Finset.mem_Ico.mp hpI).2
        rcases eq_or_lt_of_le (show i + 1 ≤ r by omega) with heq | hlt
        · rw [heq] at hpa; omega
        · have := haIdx_strict (i + 1) r (by omega) hlt le_rfl; omega
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdisj0m_e, Finset.card_union_of_disjoint hdisj0m,
      Finset.card_biUnion hdisj_mid] at hcard
    simp only [U0, Uend, Finset.card_range, Nat.card_Ico] at hcard
    omega
  -- EF 上界
  have hAi1_lt : Ai 1 < EF := by
    have h1 : 2 * (4 ^ (aIdx 1) * (2 ^ 20 * P.K)) < 2 ^ (F ^ 3) := by
      have h4 : 4 ^ (aIdx 1) ≤ 2 ^ (2 * F ^ 2) := by
        calc 4 ^ (aIdx 1) = (2 ^ 2) ^ (aIdx 1) := by norm_num
          _ = 2 ^ (2 * aIdx 1) := (pow_mul 2 2 _).symm
          _ ≤ 2 ^ (2 * F ^ 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have hKF : 2 * (2 ^ 20 * P.K) < 2 ^ (21 + F) := by
        have h21 : 2 * (2 ^ 20 * P.K) = 2 ^ 21 * P.K := by ring
        rw [h21, pow_add]
        exact Nat.mul_lt_mul_of_pos_left (lt_trans hK_lt_F Nat.lt_two_pow_self) (Nat.two_pow_pos _)
      have hexp : 2 * F ^ 2 + (21 + F) ≤ F ^ 3 := by nlinarith only [h16_F]
      calc 2 * (4 ^ (aIdx 1) * (2 ^ 20 * P.K))
          = 4 ^ (aIdx 1) * (2 * (2 ^ 20 * P.K)) := by ring
        _ ≤ 2 ^ (2 * F ^ 2) * (2 * (2 ^ 20 * P.K)) := Nat.mul_le_mul_right _ h4
        _ < 2 ^ (2 * F ^ 2) * 2 ^ (21 + F) :=
            Nat.mul_lt_mul_of_pos_left hKF (Nat.two_pow_pos _)
        _ = 2 ^ (2 * F ^ 2 + (21 + F)) := (pow_add 2 _ _).symm
        _ ≤ 2 ^ (F ^ 3) := Nat.pow_le_pow_right (by norm_num) hexp
    exact lt_trans (lt_of_le_of_lt hAi1_exact h1) h2F3_lt_EF
  have hAi_le_Rs1_Bi : ∀ i, 1 ≤ i → i ≤ r → Ai (i + 1) ≤ EF * Bi i := by
    intro i hi1 hir
    have hcoeff : ∀ d, d < F ^ 2 → 8 * 4 ^ d ≤ EF := by
      intro d hd
      have h1 : 8 * 4 ^ d ≤ 2 ^ (3 + 2 * F ^ 2) := by
        calc 8 * 4 ^ d = 2 ^ 3 * (2 ^ 2) ^ d := by norm_num
          _ = 2 ^ 3 * 2 ^ (2 * d) := by rw [← pow_mul]
          _ = 2 ^ (3 + 2 * d) := (pow_add 2 _ _).symm
          _ ≤ 2 ^ (3 + 2 * F ^ 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h2 : 3 + 2 * F ^ 2 ≤ F ^ 3 := by nlinarith only [h16_F]
      exact le_of_lt (lt_of_le_of_lt (le_trans h1 (Nat.pow_le_pow_right (by norm_num) h2)) h2F3_lt_EF)
    by_cases hlast : i = r
    · rw [hlast]
      have hc' := hcoeff (P.C.nF 10 - bIdx r) hlast_lt
      calc Ai (r + 1) ≤ 4 * 4 ^ (P.C.nF 10 - bIdx r) * Bi r := hlast_exact
        _ ≤ 8 * 4 ^ (P.C.nF 10 - bIdx r) * Bi r := Nat.mul_le_mul_right _ (by omega)
        _ ≤ EF * Bi r := Nat.mul_le_mul_right _ hc'
    · have hc' := hcoeff (aIdx (i + 1) - bIdx i) (hmid_lt i hi1 (by omega))
      exact le_trans (hmid_exact i hi1 (by omega)) (Nat.mul_le_mul_right _ hc')
  -- 证明 |(∑ L i) - c| ≤ F^3
  have hsum_L_le_c : ∑ i ∈ Finset.Icc 1 r, L i ≤ P.c := by
    have hlow : ∀ k, k ≤ r → 2 ^ (∑ i ∈ Finset.Icc 1 k, L i) ≤ Ai (k + 1) := by
      intro k
      induction k with
      | zero =>
        intro _
        simp only [Finset.Icc_eq_empty (by omega : ¬ 1 ≤ 0), Finset.sum_empty, pow_zero]
        exact hAi_pos 1 le_rfl (by omega)
      | succ k ih =>
        intro hk
        rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 1), pow_add]
        calc 2 ^ (∑ i ∈ Finset.Icc 1 k, L i) * 2 ^ (L (k + 1))
            ≤ Ai (k + 1) * 2 ^ (L (k + 1)) := Nat.mul_le_mul_right _ (ih (by omega))
          _ = Bi (k + 1) := by dsimp only [Bi]; ring
          _ ≤ Ai (k + 1 + 1) := hBi_le_Ai (k + 1) (by omega) hk
    have h1 := hlow r le_rfl
    rw [hAi_top] at h1
    have h2 : P.n < 2 ^ (P.c + 1) := by rw [hn, hc]; exact n_lt_two_pow
    have hlt : 2 ^ (∑ i ∈ Finset.Icc 1 r, L i) < 2 ^ (P.c + 1) := lt_of_le_of_lt h1 h2
    have := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp hlt
    omega
  have hc_lt_sum_L : P.c < ∑ i ∈ Finset.Icc 1 r, L i + F ^ 3 := by
    have hup : ∀ k, 1 ≤ k → k ≤ r →
        Ai k ≤ 8 ^ k * 4 ^ (aIdx 1 + ∑ i ∈ Finset.Ico 1 k, (aIdx (i + 1) - bIdx i)) *
          (2 ^ 20 * P.K) * 2 ^ (∑ i ∈ Finset.Ico 1 k, L i) := by
      intro k hk1 hkr
      induction k with
      | zero => omega
      | succ k ih =>
        by_cases hk0 : k = 0
        · subst hk0
          simp only [Finset.Ico_self, Finset.sum_empty, add_zero, pow_zero, mul_one]
          calc Ai 1 ≤ 2 * (4 ^ aIdx 1 * (2 ^ 20 * P.K)) := hAi1_exact
            _ = 2 * 4 ^ aIdx 1 * (2 ^ 20 * P.K) := by ring
            _ ≤ 8 * 4 ^ aIdx 1 * (2 ^ 20 * P.K) :=
                Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by norm_num))
        · have hk1' : 1 ≤ k := by omega
          have hih := ih hk1' (by omega)
          have hstep := hmid_exact k hk1' (by omega)
          rw [Finset.sum_Ico_succ_top hk1', Finset.sum_Ico_succ_top hk1']
          have hBi_k : Bi k = 2 ^ L k * Ai k := rfl
          rw [hBi_k] at hstep
          calc Ai (k + 1)
              ≤ 8 * 4 ^ (aIdx (k + 1) - bIdx k) * (2 ^ L k * Ai k) := hstep
            _ ≤ 8 * 4 ^ (aIdx (k + 1) - bIdx k) * (2 ^ L k *
                  (8 ^ k * 4 ^ (aIdx 1 + ∑ i ∈ Finset.Ico 1 k, (aIdx (i + 1) - bIdx i)) *
                    (2 ^ 20 * P.K) * 2 ^ (∑ i ∈ Finset.Ico 1 k, L i))) :=
                Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hih)
            _ = 8 ^ (k + 1) * 4 ^ (aIdx 1 + ((∑ i ∈ Finset.Ico 1 k, (aIdx (i + 1) - bIdx i)) +
                    (aIdx (k + 1) - bIdx k))) *
                  (2 ^ 20 * P.K) * 2 ^ ((∑ i ∈ Finset.Ico 1 k, L i) + L k) := by
                rw [pow_succ', pow_add, pow_add, pow_add]; ring
    have hupr := hup r hr_pos le_rfl
    have hIcc : ∑ i ∈ Finset.Icc 1 r, L i = (∑ i ∈ Finset.Ico 1 r, L i) + L r := by
      have hset : Finset.Icc 1 r = insert r (Finset.Ico 1 r) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]; omega
      rw [hset, Finset.sum_insert (by simp), add_comm]
    set Gsum := aIdx 1 + (∑ i ∈ Finset.Ico 1 r, (aIdx (i + 1) - bIdx i)) + (P.C.nF 10 - bIdx r)
    have hPn_le : P.n ≤ 8 ^ (r + 1) * 4 ^ Gsum * (2 ^ 20 * P.K) *
        2 ^ (∑ i ∈ Finset.Icc 1 r, L i) := by
      rw [← hAi_top, hIcc]
      have hBi_r : Bi r = 2 ^ L r * Ai r := rfl
      have hlast' := hlast_exact
      rw [hBi_r] at hlast'
      calc Ai (r + 1)
          ≤ 4 * 4 ^ (P.C.nF 10 - bIdx r) * (2 ^ L r * Ai r) := hlast'
        _ ≤ 8 * 4 ^ (P.C.nF 10 - bIdx r) * (2 ^ L r *
              (8 ^ r * 4 ^ (aIdx 1 + ∑ i ∈ Finset.Ico 1 r, (aIdx (i + 1) - bIdx i)) *
                (2 ^ 20 * P.K) * 2 ^ (∑ i ∈ Finset.Ico 1 r, L i))) := by
            have h48 : 4 * 4 ^ (P.C.nF 10 - bIdx r) ≤ 8 * 4 ^ (P.C.nF 10 - bIdx r) := by omega
            exact Nat.mul_le_mul h48 (Nat.mul_le_mul_left _ hupr)
        _ = 8 ^ (r + 1) * 4 ^ Gsum * (2 ^ 20 * P.K) *
              2 ^ ((∑ i ∈ Finset.Ico 1 r, L i) + L r) := by
            dsimp only [Gsum]; rw [pow_succ', pow_add, pow_add]; ring
    have hpref : 8 ^ (r + 1) * 4 ^ Gsum * (2 ^ 20 * P.K) < 2 ^ (F ^ 3) := by
      have h8 : 8 ^ (r + 1) ≤ 2 ^ (3 * F) := by
        calc 8 ^ (r + 1) = (2 ^ 3) ^ (r + 1) := by norm_num
          _ = 2 ^ (3 * (r + 1)) := (pow_mul 2 3 _).symm
          _ ≤ 2 ^ (3 * F) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h4 : 4 ^ Gsum ≤ 2 ^ (2 * F ^ 2) := by
        calc 4 ^ Gsum = (2 ^ 2) ^ Gsum := by norm_num
          _ = 2 ^ (2 * Gsum) := (pow_mul 2 2 _).symm
          _ ≤ 2 ^ (2 * F ^ 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have hKF : 2 ^ 20 * P.K < 2 ^ (20 + F) := by
        rw [pow_add]
        exact Nat.mul_lt_mul_of_pos_left (lt_trans hK_lt_F Nat.lt_two_pow_self) (Nat.two_pow_pos _)
      have hexp : 3 * F + 2 * F ^ 2 + (20 + F) ≤ F ^ 3 := by nlinarith only [h16_F]
      calc 8 ^ (r + 1) * 4 ^ Gsum * (2 ^ 20 * P.K)
          ≤ 2 ^ (3 * F) * 2 ^ (2 * F ^ 2) * (2 ^ 20 * P.K) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul h8 h4)
        _ < 2 ^ (3 * F) * 2 ^ (2 * F ^ 2) * 2 ^ (20 + F) :=
            Nat.mul_lt_mul_of_pos_left hKF (by positivity)
        _ = 2 ^ (3 * F + 2 * F ^ 2 + (20 + F)) := by rw [← pow_add, ← pow_add]
        _ ≤ 2 ^ (F ^ 3) := Nat.pow_le_pow_right (by norm_num) hexp
    have h2c : 2 ^ P.c < P.n := by rw [hn, hc]; exact two_pow_c_lt_n
    have hlt : 2 ^ P.c < 2 ^ (∑ i ∈ Finset.Icc 1 r, L i + F ^ 3) := by
      calc 2 ^ P.c < P.n := h2c
        _ ≤ 8 ^ (r + 1) * 4 ^ Gsum * (2 ^ 20 * P.K) * 2 ^ (∑ i ∈ Finset.Icc 1 r, L i) := hPn_le
        _ < 2 ^ (F ^ 3) * 2 ^ (∑ i ∈ Finset.Icc 1 r, L i) :=
            Nat.mul_lt_mul_of_pos_right hpref (Nat.two_pow_pos _)
        _ = 2 ^ (∑ i ∈ Finset.Icc 1 r, L i + F ^ 3) := by rw [← pow_add, add_comm]
    exact (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp hlt
  have hsum_L : |((∑ i ∈ Finset.Icc 1 r, L i : ℕ) : ℤ) - (P.c : ℤ)| ≤ ((F ^ 3 : ℕ) : ℤ) := by
    rw [abs_le]
    omega
  rw [hF_eq] at hnonlong_card hsmall hr_lt hsum_L
  rw [hGstar_eq] at hlong_iff hL_ge
  rw [hEF_eq, hF_eq] at hAi1_lt hAi_le_Rs1_Bi
  exact ⟨⟨jF, hjF, hgap, r, aIdx, bIdx, L, Ai, Bi,
    fun _ _ _ => rfl, fun _ _ _ => rfl, hAi_eq, hAi_top, fun _ _ _ => rfl,
    haIdx_mem, haIdx_strict, hlong_iff, hbIdx_le_next, hbIdx_le_nF, hL_ge,
    hr_pos, hr_lt, hAi_pos, hAi1_lt, hBi_le_Ai, hAi_le_Rs1_Bi,
    hRval_a, hRval_b, hsum_L, by convert hnonlong_card, hsmall⟩⟩

end LongStringsAndEq14

end Scholz.Setting
