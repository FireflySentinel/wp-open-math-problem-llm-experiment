module

public import Scholz.S1.Upper

@[expose] public section

/-!
# 第 1 节的其他事实（供第 2–12 节使用）

* q 是素数且 q > 2^(C²)，C² = 2^(2·10⁶)。
* K = 2m + v(q−1) < 3q⁴。
* 点、线的名次是到 [0, v) 的双射；pIdx、lIdx 是到 [1, m] 的双射。
* 低项指数 α_i + β_j 两两不同且小于 c；2^c < n < 2^(c+1)；n 的二进制展开。
* 关联字母对共 m(q+1)q² 个；每个字母的度数为 (q+1)q²。
-/

namespace Scholz

open Finset

/-! ## 大小 -/

theorem two_le_C : 2 ≤ C := by
  rw [C_def]
  calc 2 = 2 ^ 1 := by norm_num
    _ ≤ 2 ^ (10 ^ 6) := Nat.pow_le_pow_right (by norm_num) (by norm_num)

theorem C_sq : C ^ 2 = 2 ^ (2 * 10 ^ 6) := by
  rw [C_def, ← pow_mul, mul_comm]

/-- q > 2^(C²)：(N!+1) 的素因子不整除 N!。 -/
theorem q_gt : 2 ^ (C ^ 2) < q := by
  rw [q_def]
  set N := 2 ^ (C ^ 2)
  by_contra h
  push Not at h
  have hne : N.factorial + 1 ≠ 1 := by have := Nat.factorial_pos N; omega
  have hp := Nat.minFac_prime hne
  have h1 : Nat.minFac (N.factorial + 1) ∣ N.factorial := Nat.dvd_factorial (Nat.minFac_pos _) h
  have h2 : Nat.minFac (N.factorial + 1) ∣ N.factorial + 1 := Nat.minFac_dvd _
  have := (Nat.dvd_add_right h1).mp h2
  exact hp.one_lt.ne' (Nat.dvd_one.mp this)

theorem q_gt' : 2 ^ (2 ^ (2 * 10 ^ 6)) < q := by rw [← C_sq]; exact q_gt

theorem four_le_q : 4 ≤ q := by
  have h := q_gt
  have : 4 ≤ 2 ^ (C ^ 2) := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ (C ^ 2) := Nat.pow_le_pow_right (by norm_num) (by nlinarith [two_le_C])
  omega

theorem K_eq : K = 2 * m + v * (q - 1) := by
  obtain ⟨r, hr⟩ : ∃ r, q = r + 1 := ⟨q - 1, by have := q_prime.one_lt; omega⟩
  have h2 : q ^ 2 - 1 = r ^ 2 + 2 * r := by rw [hr]; ring_nf; omega
  have h1 : q - 1 = r := by omega
  rw [K, h2, h1, m, hr]
  ring

theorem K_lt : K < 3 * q ^ 4 := by
  rw [K_eq, m, v]
  obtain ⟨s, hs⟩ : ∃ s, q = s + 1 := ⟨q - 1, by have := q_prime.one_lt; omega⟩
  have hs3 : 3 ≤ s := by have := four_le_q; omega
  rw [hs, Nat.add_sub_cancel]
  nlinarith [hs3, Nat.mul_le_mul hs3 hs3]

theorem m_pos : 0 < m := by
  have := q_prime.pos
  simp only [m, v]; positivity

theorem one_le_m : 1 ≤ m := m_pos

theorem eight_le_C : 8 ≤ C := by
  rw [C_def]
  calc 8 = 2 ^ 3 := by norm_num
    _ ≤ 2 ^ (10 ^ 6) := Nat.pow_le_pow_right (by norm_num) (by norm_num)

theorem q_le_m : q ≤ m := by
  have hq := q_prime.pos
  simp only [m, v]; nlinarith [Nat.mul_le_mul hq hq]

theorem m_le_K : m ≤ K := by simp only [K]; omega

/-- 2^20 ≤ K（第 2–4 节的 Setting 用）。 -/
theorem two_pow_20_le_K : 2 ^ 20 ≤ K := by
  have h1 : 2 ^ 20 ≤ 2 ^ (C ^ 2) :=
    Nat.pow_le_pow_right (by norm_num) (by nlinarith [eight_le_C])
  have := q_gt; have := q_le_m; have := m_le_K
  omega

/-! ## 编码与名次 -/

theorem divmod_eq {Q r r' t t' : ℕ} (ht : t < Q) (ht' : t' < Q) (h : r * Q + t = r' * Q + t') :
    r = r' ∧ t = t' := by
  have hQ : 0 < Q := by omega
  have e1 : (r * Q + t) / Q = r := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hQ, Nat.div_eq_of_lt ht, zero_add]
  have e2 : (r' * Q + t') / Q = r' := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hQ, Nat.div_eq_of_lt ht', zero_add]
  have hr : r = r' := by rw [← e1, ← e2, h]
  subst hr
  exact ⟨rfl, by omega⟩

theorem code_injective : Function.Injective code := by
  intro x y h
  have hq := q_prime.pos
  have hx0 := ZMod.val_lt (x 0); have hx1 := ZMod.val_lt (x 1); have hx2 := ZMod.val_lt (x 2)
  have hy0 := ZMod.val_lt (y 0); have hy1 := ZMod.val_lt (y 1); have hy2 := ZMod.val_lt (y 2)
  have ex : code x = ((x 0).val * q + (x 1).val) * q + (x 2).val := by rw [code]; ring
  have ey : code y = ((y 0).val * q + (y 1).val) * q + (y 2).val := by rw [code]; ring
  rw [ex, ey] at h
  obtain ⟨h01, h2⟩ := divmod_eq hx2 hy2 h
  obtain ⟨h0, h1⟩ := divmod_eq hx1 hy1 h01
  funext i
  fin_cases i
  · exact ZMod.val_injective _ h0
  · exact ZMod.val_injective _ h1
  · exact ZMod.val_injective _ h2

theorem Pt.rank_lt_rank {P P' : Pt} (h : code P.vec < code P'.vec) : P.rank < P'.rank := by
  unfold Pt.rank
  apply card_lt_card
  rw [ssubset_iff_of_subset]
  · exact ⟨P, by simpa using h, by simp⟩
  · intro x hx; simp only [mem_filter, mem_univ, true_and] at hx ⊢; omega

theorem Ln.rank_lt_rank {L L' : Ln} (h : code L.vec < code L'.vec) : L.rank < L'.rank := by
  unfold Ln.rank
  apply card_lt_card
  rw [ssubset_iff_of_subset]
  · exact ⟨L, by simpa using h, by simp⟩
  · intro x hx; simp only [mem_filter, mem_univ, true_and] at hx ⊢; omega

theorem Pt.rank_injective : Function.Injective Pt.rank := by
  intro P P' h
  by_contra hne
  have hc : code P.vec ≠ code P'.vec := fun e => hne (Pt.ext (code_injective e))
  rcases lt_or_gt_of_ne hc with hlt | hlt
  · exact absurd h (Pt.rank_lt_rank hlt).ne
  · exact absurd h (Pt.rank_lt_rank hlt).ne'

theorem Ln.rank_injective : Function.Injective Ln.rank := by
  intro L L' h
  by_contra hne
  have hc : code L.vec ≠ code L'.vec := fun e => hne (Ln.ext (code_injective e))
  rcases lt_or_gt_of_ne hc with hlt | hlt
  · exact absurd h (Ln.rank_lt_rank hlt).ne
  · exact absurd h (Ln.rank_lt_rank hlt).ne'

theorem Pt.rank_image : (univ : Finset Pt).image Pt.rank = range v := by
  apply eq_of_subset_of_card_le
  · intro r hr; obtain ⟨P, -, rfl⟩ := mem_image.mp hr; exact mem_range.mpr P.rank_lt
  · rw [card_image_of_injective _ Pt.rank_injective, card_range, card_univ, card_Pt]

theorem Ln.rank_image : (univ : Finset Ln).image Ln.rank = range v := by
  apply eq_of_subset_of_card_le
  · intro r hr; obtain ⟨L, -, rfl⟩ := mem_image.mp hr; exact mem_range.mpr L.rank_lt
  · rw [card_image_of_injective _ Ln.rank_injective, card_range, card_univ, card_Ln]

theorem pIdx_injective : Function.Injective pIdx := by
  intro a a' h
  simp only [pIdx, Nat.add_right_cancel_iff] at h
  obtain ⟨h1, h2⟩ := divmod_eq a.2.isLt a'.2.isLt h
  exact Prod.ext (Pt.rank_injective h1) (Fin.ext h2)

theorem lIdx_injective : Function.Injective lIdx := by
  intro b b' h
  simp only [lIdx, Nat.add_right_cancel_iff] at h
  obtain ⟨h1, h2⟩ := divmod_eq b.2.isLt b'.2.isLt h
  exact Prod.ext (Ln.rank_injective h1) (Fin.ext h2)

/-- pIdx 是 PLab 到 [1, m] 的双射。 -/
theorem pIdx_image : (univ : Finset PLab).image pIdx = Icc 1 m := by
  apply eq_of_subset_of_card_le
  · intro r hr; obtain ⟨a, -, rfl⟩ := mem_image.mp hr
    exact mem_Icc.mpr ⟨one_le_pIdx a, pIdx_le a⟩
  · rw [card_image_of_injective _ pIdx_injective, Nat.card_Icc, card_univ, card_PLab]; omega

/-- lIdx 是 LLab 到 [1, m] 的双射。 -/
theorem lIdx_image : (univ : Finset LLab).image lIdx = Icc 1 m := by
  apply eq_of_subset_of_card_le
  · intro r hr; obtain ⟨b, -, rfl⟩ := mem_image.mp hr
    exact mem_Icc.mpr ⟨one_le_lIdx b, lIdx_le b⟩
  · rw [card_image_of_injective _ lIdx_injective, Nat.card_Icc, card_univ, card_LLab]; omega

/-! ## 低项指数 -/

/-- 低项指数 α_i + β_j。 -/
def expo (p : PLab × LLab) : ℕ := alpha p.1 + beta p.2

theorem alpha_injective : Function.Injective alpha := fun _ _ h =>
  pIdx_injective (Nat.pow_right_injective two_le_T h)

theorem beta_injective : Function.Injective beta := fun _ _ h =>
  lIdx_injective (by have := Nat.pow_right_injective two_le_T h; simpa using this)

theorem expo_mod (p : PLab × LLab) : expo p % T ^ (m + 1) = alpha p.1 := by
  have hT := two_le_T
  have h1 : alpha p.1 < T ^ (m + 1) :=
    Nat.pow_lt_pow_right (by omega) (by have := pIdx_le p.1; omega)
  have h2 : beta p.2 = T ^ (m + 1) * T ^ (lIdx p.2 - 1) := by
    rw [beta, ← pow_add]; congr 1; have := one_le_lIdx p.2; omega
  rw [expo, h2, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h1]

/-- 低项指数两两不同。 -/
theorem expo_injective : Function.Injective expo := by
  intro p p' h
  have ha : alpha p.1 = alpha p'.1 := by rw [← expo_mod, ← expo_mod, h]
  have hb : beta p.2 = beta p'.2 := by
    have : expo p = expo p' := h
    simp only [expo, ha] at this; omega
  exact Prod.ext (alpha_injective ha) (beta_injective hb)

theorem expo_lt_c (p : PLab × LLab) : expo p < c := by
  have hT := two_le_T
  have hm := one_le_m
  have h1 : alpha p.1 < T ^ (2 * m) :=
    Nat.pow_lt_pow_right (by omega) (by have := pIdx_le p.1; omega)
  have h2 := beta_le p.2
  have h3 : 2 * T ^ (2 * m) ≤ c := by rw [c, pow_succ, mul_comm]; exact Nat.mul_le_mul_left _ hT
  rw [expo]; omega

theorem c_lt_expo_ne (p : PLab × LLab) : expo p ≠ c := (expo_lt_c p).ne

/-- 低项之和小于 2^c。 -/
theorem sum_low_lt : ∑ p ∈ IncPairs, 2 ^ (alpha p.1 + beta p.2) < 2 ^ c := by
  have : ∑ p ∈ IncPairs, 2 ^ (alpha p.1 + beta p.2) = ∑ e ∈ IncPairs.image expo, 2 ^ e := by
    rw [sum_image (fun p _ p' _ h => expo_injective h)]; rfl
  rw [this]
  exact Nat.geomSum_lt (le_refl 2) (fun e he => by
    obtain ⟨p, -, rfl⟩ := mem_image.mp he; exact expo_lt_c p)

theorem IncPairs_nonempty : IncPairs.Nonempty := by
  obtain ⟨P⟩ : Nonempty Pt := by
    rw [← Fintype.card_pos_iff, card_Pt, v]; positivity
  obtain ⟨L, hL, -⟩ := exists_line P P
  have h0 : 0 < q ^ 2 := by have := q_prime.pos; positivity
  exact ⟨((P, ⟨0, h0⟩), (L, ⟨0, h0⟩)), by simp [IncPairs, hL]⟩

theorem two_pow_c_lt_n : 2 ^ c < n := by
  rw [n]
  obtain ⟨p, hp⟩ := IncPairs_nonempty
  have := single_le_sum (f := fun p => 2 ^ (alpha p.1 + beta p.2)) (fun _ _ => Nat.zero_le _) hp
  have : 0 < 2 ^ (alpha p.1 + beta p.2) := Nat.two_pow_pos _
  omega

theorem n_lt_two_pow : n < 2 ^ (c + 1) := by
  rw [n, pow_succ]; have := sum_low_lt; omega

/-- n 的二进制展开：指数集合为 {c} ∪ {α_i + β_j : i ∼ j}，互不相同。 -/
def expSet : Finset ℕ := insert c (IncPairs.image expo)

theorem c_notMem_image : c ∉ IncPairs.image expo := by
  intro h; obtain ⟨p, -, hp⟩ := mem_image.mp h; exact c_lt_expo_ne p hp

theorem n_eq_sum_expSet : n = ∑ e ∈ expSet, 2 ^ e := by
  rw [expSet, sum_insert c_notMem_image, sum_image (fun p _ p' _ h => expo_injective h), n]
  rfl

theorem card_expSet : expSet.card = IncPairs.card + 1 := by
  rw [expSet, card_insert_of_notMem c_notMem_image,
    card_image_of_injective _ expo_injective]

/-! ## 关联计数 -/

/-- 点侧字母 a 的度数：(q+1)q²。 -/
theorem deg_plab (a : PLab) :
    (univ.filter (fun b : LLab => Inc a.1 b.1)).card = (q + 1) * q ^ 2 := by
  have : (univ.filter (fun b : LLab => Inc a.1 b.1)) =
      (univ.filter (fun L : Ln => Inc a.1 L)) ×ˢ (univ : Finset (Fin (q ^ 2))) := by
    ext b; simp
  rw [this, card_product, card_lns_through, card_univ, Fintype.card_fin]

/-- 线侧字母 b 的度数：(q+1)q²。 -/
theorem deg_llab (b : LLab) :
    (univ.filter (fun a : PLab => Inc a.1 b.1)).card = (q + 1) * q ^ 2 := by
  have : (univ.filter (fun a : PLab => Inc a.1 b.1)) =
      (univ.filter (fun P : Pt => Inc P b.1)) ×ˢ (univ : Finset (Fin (q ^ 2))) := by
    ext a; simp
  rw [this, card_product, card_pts_on, card_univ, Fintype.card_fin]

/-- 关联字母对共 m(q+1)q² 个，即 n 的低项个数。 -/
theorem card_IncPairs : IncPairs.card = m * ((q + 1) * q ^ 2) := by
  rw [IncPairs, card_filter, Fintype.sum_prod_type]
  simp_rw [← card_filter]
  rw [sum_congr rfl (fun a _ => deg_plab a), sum_const, card_univ, card_PLab, smul_eq_mul]

end Scholz
