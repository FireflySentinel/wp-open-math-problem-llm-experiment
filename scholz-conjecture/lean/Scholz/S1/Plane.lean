module

public import Scholz.Defs

@[expose] public section

/-!
# 第 1 节：射影平面 PG(2,q) 的事实

点、线各有 v = q²+q+1 个，每点在 q+1 条线上，每线有 q+1 点；两点恰定一线，两线恰交一点。
做法：每个非零向量唯一地写成非零数乘一个首个非零坐标为 1 的向量，
故子空间 W 中的归一向量个数乘 q−1 等于 |W|−1。
-/

namespace Scholz

open Finset Matrix

/-! ## 归一化 -/

/-- 首个非零坐标的值。 -/
def lead (y : V3) : ZMod q := if y 0 ≠ 0 then y 0 else if y 1 ≠ 0 then y 1 else y 2

/-- 归一化：除以首个非零坐标。 -/
def normalize (y : V3) : V3 := (lead y)⁻¹ • y

theorem lead_ne_zero {y : V3} (hy : y ≠ 0) : lead y ≠ 0 := by
  unfold lead
  split_ifs with h0 h1
  · exact h0
  · exact h1
  · intro h2; apply hy; ext i; fin_cases i <;> simp_all

theorem lead_smul {u : ZMod q} (hu : u ≠ 0) (y : V3) : lead (u • y) = u * lead y := by
  unfold lead
  simp only [Pi.smul_apply, smul_eq_mul, ne_eq, mul_eq_zero, hu, false_or]
  split_ifs <;> rfl

theorem IsNormalized.ne_zero {x : V3} (hx : IsNormalized x) : x ≠ 0 := by
  obtain ⟨i, hi, -⟩ := hx
  intro h; rw [h] at hi; exact zero_ne_one hi

theorem lead_of_isNormalized {x : V3} (hx : IsNormalized x) : lead x = 1 := by
  obtain ⟨i, hi, hlt⟩ := hx
  fin_cases i
  · simp at hi; simp [lead, hi]
  · have h0 := hlt 0 (by decide); simp_all [lead]
  · have h0 := hlt 0 (by decide); have h1 := hlt 1 (by decide); simp_all [lead]

theorem isNormalized_normalize {y : V3} (hy : y ≠ 0) : IsNormalized (normalize y) := by
  unfold normalize
  by_cases h0 : y 0 = 0
  · by_cases h1 : y 1 = 0
    · have h2 : y 2 ≠ 0 := fun h2 => hy (by ext i; fin_cases i <;> simp [h0, h1, h2])
      have hl : lead y = y 2 := by simp [lead, h0, h1]
      refine ⟨2, ?_, ?_⟩
      · simp [hl, h2]
      · intro j hj; fin_cases j <;> simp_all
    · have hl : lead y = y 1 := by simp [lead, h0, h1]
      refine ⟨1, ?_, ?_⟩
      · simp [hl, h1]
      · intro j hj; fin_cases j <;> simp_all
  · have hl : lead y = y 0 := by simp [lead, h0]
    refine ⟨0, ?_, ?_⟩
    · simp [hl, h0]
    · intro j hj; fin_cases j <;> simp_all

theorem normalize_smul_of_ne {w : V3} (hw : w ≠ 0) {u : ZMod q} (hu : u ≠ 0) :
    normalize (u • w) = normalize w := by
  unfold normalize
  rw [lead_smul hu, smul_smul, _root_.mul_inv_rev, mul_assoc, inv_mul_cancel₀ hu, mul_one]

theorem normalize_of_isNormalized {x : V3} (hx : IsNormalized x) : normalize x = x := by
  simp [normalize, lead_of_isNormalized hx]

theorem normalize_smul {x : V3} (hx : IsNormalized x) {u : ZMod q} (hu : u ≠ 0) :
    normalize (u • x) = x := by
  rw [normalize_smul_of_ne hx.ne_zero hu, normalize_of_isNormalized hx]

theorem lead_smul_normalize {y : V3} (hy : y ≠ 0) : lead y • normalize y = y := by
  unfold normalize; rw [smul_smul, mul_inv_cancel₀ (lead_ne_zero hy), one_smul]

theorem eq_of_smul_eq {x x' : V3} (hx : IsNormalized x) (hx' : IsNormalized x')
    {u : ZMod q} (hu : u ≠ 0) (h : u • x = x') : x = x' := by
  rw [← normalize_smul hx hu, h, normalize_of_isNormalized hx']

/-! ## 计数 -/

theorem card_units_zmod : (univ.filter (fun u : ZMod q => u ≠ 0)).card = q - 1 := by
  rw [filter_ne', card_erase_of_mem (mem_univ _), card_univ, ZMod.card]

/-- 对数乘封闭的有限集 W：非零元个数 = 归一元个数 × (q−1)。 -/
theorem card_nonzero_eq (W : Finset V3) (hW : ∀ y ∈ W, ∀ u : ZMod q, u ≠ 0 → u • y ∈ W) :
    (W.filter (· ≠ 0)).card = (W.filter IsNormalized).card * (q - 1) := by
  classical
  rw [card_eq_sum_card_fiberwise (f := normalize) (t := W.filter IsNormalized)]
  · rw [← card_units_zmod, ← smul_eq_mul, ← sum_const]
    refine sum_congr rfl fun x hx => ?_
    obtain ⟨hxW, hxn⟩ := mem_filter.mp hx
    have hx0 := hxn.ne_zero
    have : ((W.filter (· ≠ 0)).filter (fun y => normalize y = x)) =
        (univ.filter (fun u : ZMod q => u ≠ 0)).image (fun u => u • x) := by
      ext y
      simp only [mem_filter, mem_image, mem_univ, true_and]
      constructor
      · rintro ⟨⟨hyW, hy0⟩, hyx⟩
        exact ⟨lead y, lead_ne_zero hy0, by rw [← hyx]; exact lead_smul_normalize hy0⟩
      · rintro ⟨u, hu, rfl⟩
        exact ⟨⟨hW x hxW u hu, smul_ne_zero hu hx0⟩, normalize_smul hxn hu⟩
    rw [this, card_image_of_injective _ (smul_left_injective _ hx0)]
  · intro y hy
    obtain ⟨hyW, hy0⟩ := mem_filter.mp hy
    exact mem_filter.mpr ⟨hW y hyW _ (inv_ne_zero (lead_ne_zero hy0)), isNormalized_normalize hy0⟩

theorem card_V3 : Fintype.card V3 = q ^ 3 := by
  simp [V3, ZMod.card]

/-- (q²+q+1)(q−1) = q³−1。 -/
theorem v_mul : (q ^ 2 + q + 1) * (q - 1) = q ^ 3 - 1 := by
  obtain ⟨r, hr⟩ : ∃ r, q = r + 1 := ⟨q - 1, by have := q_prime.one_lt; omega⟩
  rw [hr, Nat.add_sub_cancel]
  have : (r + 1) ^ 3 = ((r + 1) ^ 2 + (r + 1) + 1) * r + 1 := by ring
  omega

theorem q_sub_one_pos : 0 < q - 1 := by have := q_prime.one_lt; omega

/-- 归一向量共 q²+q+1 个。 -/
theorem card_normalized : (univ.filter IsNormalized : Finset V3).card = q ^ 2 + q + 1 := by
  have h := card_nonzero_eq (univ : Finset V3) (fun _ _ _ _ => mem_univ _)
  rw [filter_ne', card_erase_of_mem (mem_univ _), card_univ, card_V3, ← v_mul] at h
  exact (Nat.eq_of_mul_eq_mul_right q_sub_one_pos h).symm

/-- 点积作为线性函数。 -/
def dotL (l : V3) : V3 →ₗ[ZMod q] ZMod q where
  toFun x := x ⬝ᵥ l
  map_add' x y := add_dotProduct x y l
  map_smul' u x := smul_dotProduct u x l

/-- 与非零向量正交的向量共 q² 个。 -/
theorem card_perp {l : V3} (hl : l ≠ 0) :
    (univ.filter (fun x : V3 => x ⬝ᵥ l = 0)).card = q ^ 2 := by
  classical
  have hsurj : Function.Surjective (dotL l) := by
    obtain ⟨i, hi⟩ : ∃ i, l i ≠ 0 := by
      by_contra h; push Not at h; exact hl (funext h)
    intro t
    refine ⟨Pi.single i (t / l i), ?_⟩
    simp [dotL, single_dotProduct, div_mul_cancel₀ _ hi]
  have hrange : LinearMap.range (dotL l) = ⊤ := LinearMap.range_eq_top.mpr hsurj
  have h1 := LinearMap.finrank_range_add_finrank_ker (dotL l)
  rw [hrange, finrank_top, Module.finrank_self, Module.finrank_fin_fun] at h1
  have hcard := Module.card_eq_pow_finrank (K := ZMod q) (V := LinearMap.ker (dotL l))
  rw [ZMod.card, show Module.finrank (ZMod q) (LinearMap.ker (dotL l)) = 2 by omega] at hcard
  rw [← hcard, ← Fintype.card_subtype]
  exact Fintype.card_congr (Equiv.subtypeEquivRight (fun x => by
    simp [dotL, LinearMap.mem_ker]))

/-- 与一个归一向量正交的归一向量恰 q+1 个。 -/
theorem card_normalized_perp {l : V3} (hl : l ≠ 0) :
    ((univ.filter (fun x : V3 => x ⬝ᵥ l = 0)).filter IsNormalized).card = q + 1 := by
  have h := card_nonzero_eq (univ.filter (fun x : V3 => x ⬝ᵥ l = 0)) (by
    intro y hy u _
    simp only [mem_filter, mem_univ, true_and] at hy ⊢
    rw [smul_dotProduct, hy, smul_zero])
  have h0 : ((univ.filter (fun x : V3 => x ⬝ᵥ l = 0)).filter (· ≠ 0)).card = q ^ 2 - 1 := by
    rw [filter_ne', card_erase_of_mem (by simp), card_perp hl]
  rw [h0] at h
  have hq : q ^ 2 - 1 = (q + 1) * (q - 1) := by
    obtain ⟨r, hr⟩ : ∃ r, q = r + 1 := ⟨q - 1, by have := q_prime.one_lt; omega⟩
    rw [hr, Nat.add_sub_cancel]; ring_nf; omega
  rw [hq] at h
  exact (Nat.eq_of_mul_eq_mul_right q_sub_one_pos h).symm

/-- 两个不同的归一向量线性无关。 -/
theorem linearIndependent_of_ne {x y : V3} (hx : IsNormalized x) (hy : IsNormalized y)
    (hxy : x ≠ y) : LinearIndependent (ZMod q) ![x, y] := by
  rw [LinearIndependent.pair_iff]
  intro s t hst
  by_cases hs : s = 0
  · subst hs
    simp only [zero_smul, zero_add] at hst
    exact ⟨rfl, (smul_eq_zero.mp hst).resolve_right hy.ne_zero⟩
  · exfalso
    have hx' : (-(s⁻¹ * t)) • y = x := by
      have : s • x = -(t • y) := eq_neg_of_add_eq_zero_left hst
      rw [neg_smul, mul_smul, ← smul_neg, ← this, smul_smul, inv_mul_cancel₀ hs, one_smul]
    have hc : -(s⁻¹ * t) ≠ 0 := by
      intro hc; rw [hc, zero_smul] at hx'; exact hx.ne_zero hx'.symm
    exact hxy (eq_of_smul_eq hy hx hc hx').symm

/-- 与两个不同归一向量都正交的归一向量恰有一个。 -/
theorem existsUnique_perp {x y : V3} (hx : IsNormalized x) (hy : IsNormalized y)
    (hxy : x ≠ y) : ∃! l : V3, IsNormalized l ∧ x ⬝ᵥ l = 0 ∧ y ⬝ᵥ l = 0 := by
  have hli := linearIndependent_of_ne hx hy hxy
  have hw : x ⨯₃ y ≠ 0 := crossProduct_ne_zero_iff_linearIndependent.mpr hli
  refine ⟨normalize (x ⨯₃ y), ⟨isNormalized_normalize hw, ?_, ?_⟩, ?_⟩
  · simp [normalize, dotProduct_smul, dot_self_cross]
  · simp [normalize, dotProduct_smul, dot_cross_self]
  · rintro l ⟨hl, hxl, hyl⟩
    have hcc : l ⨯₃ (x ⨯₃ y) = 0 := by
      rw [cross_cross_eq_smul_sub_smul', dotProduct_comm l y, hyl, hxl, zero_smul, zero_smul,
        sub_zero]
    have hnli : ¬ LinearIndependent (ZMod q) ![l, x ⨯₃ y] := by
      rw [← crossProduct_ne_zero_iff_linearIndependent]; exact fun h => h hcc
    rw [LinearIndependent.pair_iff] at hnli
    push Not at hnli
    obtain ⟨s, t, hst, hne⟩ := hnli
    by_cases hs : s = 0
    · subst hs
      simp only [zero_smul, zero_add] at hst
      exact absurd ((smul_eq_zero.mp hst).resolve_right hw) (hne rfl)
    · have hl' : (-(s⁻¹ * t)) • (x ⨯₃ y) = l := by
        have : s • l = -(t • (x ⨯₃ y)) := eq_neg_of_add_eq_zero_left hst
        rw [neg_smul, mul_smul, ← smul_neg, ← this, smul_smul, inv_mul_cancel₀ hs, one_smul]
      have hc : -(s⁻¹ * t) ≠ 0 := by
        intro hc; rw [hc, zero_smul] at hl'; exact hl.ne_zero hl'.symm
      rw [← normalize_of_isNormalized hl, ← hl', normalize_smul_of_ne hw hc]

/-! ## 点、线 -/

theorem Pt.vec_injective : Function.Injective Pt.vec := fun _ _ h => Pt.ext h
theorem Ln.vec_injective : Function.Injective Ln.vec := fun _ _ h => Ln.ext h

theorem card_filter_pt (p : V3 → Prop) [DecidablePred p] :
    (univ.filter (fun P : Pt => p P.vec)).card = (univ.filter (fun x : V3 => p x ∧ IsNormalized x)).card := by
  refine card_bij (fun P _ => P.vec) ?_ ?_ ?_
  · intro P hP; simp only [mem_filter, mem_univ, true_and] at hP ⊢; exact ⟨hP, P.norm⟩
  · intro P _ P' _ h; exact Pt.ext h
  · intro x hx; simp only [mem_filter, mem_univ, true_and] at hx
    exact ⟨⟨x, hx.2⟩, by simpa using hx.1, rfl⟩

theorem card_filter_ln (p : V3 → Prop) [DecidablePred p] :
    (univ.filter (fun L : Ln => p L.vec)).card = (univ.filter (fun x : V3 => p x ∧ IsNormalized x)).card := by
  refine card_bij (fun L _ => L.vec) ?_ ?_ ?_
  · intro L hL; simp only [mem_filter, mem_univ, true_and] at hL ⊢; exact ⟨hL, L.norm⟩
  · intro L _ L' _ h; exact Ln.ext h
  · intro x hx; simp only [mem_filter, mem_univ, true_and] at hx
    exact ⟨⟨x, hx.2⟩, by simpa using hx.1, rfl⟩

/-- 点有 v 个。 -/
theorem card_Pt : Fintype.card Pt = v := by
  rw [Fintype.card_congr Pt.equivSubtype, Fintype.card_subtype, card_normalized, v]

/-- 线有 v 个。 -/
theorem card_Ln : Fintype.card Ln = v := by
  rw [Fintype.card_congr Ln.equivSubtype, Fintype.card_subtype, card_normalized, v]

/-- 每条线上有 q+1 个点。 -/
theorem card_pts_on (L : Ln) : (univ.filter (fun P : Pt => Inc P L)).card = q + 1 := by
  have := card_filter_pt (fun x => x ⬝ᵥ L.vec = 0)
  simp only [Inc] at this ⊢
  rw [this, ← card_normalized_perp L.norm.ne_zero, filter_filter]

/-- 每个点在 q+1 条线上。 -/
theorem card_lns_through (P : Pt) : (univ.filter (fun L : Ln => Inc P L)).card = q + 1 := by
  have := card_filter_ln (fun x => x ⬝ᵥ P.vec = 0)
  simp only [Inc, dotProduct_comm P.vec] at this ⊢
  rw [this, ← card_normalized_perp P.norm.ne_zero, filter_filter]

/-- 两个不同的点恰在一条公共线上。 -/
theorem existsUnique_line {P P' : Pt} (h : P ≠ P') : ∃! L : Ln, Inc P L ∧ Inc P' L := by
  have hne : P.vec ≠ P'.vec := fun e => h (Pt.ext e)
  obtain ⟨l, ⟨hl, h1, h2⟩, huniq⟩ := existsUnique_perp P.norm P'.norm hne
  refine ⟨⟨l, hl⟩, ⟨h1, h2⟩, ?_⟩
  rintro L ⟨hL1, hL2⟩
  exact Ln.ext (huniq L.vec ⟨L.norm, hL1, hL2⟩)

/-- 两条不同的线恰交于一点。 -/
theorem existsUnique_point {L L' : Ln} (h : L ≠ L') : ∃! P : Pt, Inc P L ∧ Inc P L' := by
  have hne : L.vec ≠ L'.vec := fun e => h (Ln.ext e)
  obtain ⟨p, ⟨hp, h1, h2⟩, huniq⟩ := existsUnique_perp L.norm L'.norm hne
  refine ⟨⟨p, hp⟩, ⟨by simpa [Inc, dotProduct_comm] using h1,
    by simpa [Inc, dotProduct_comm] using h2⟩, ?_⟩
  rintro P ⟨hP1, hP2⟩
  exact Pt.ext (huniq P.vec ⟨P.norm, by simpa [Inc, dotProduct_comm] using hP1,
    by simpa [Inc, dotProduct_comm] using hP2⟩)

/-- 任两点有公共线（关联图连通的一半）。 -/
theorem exists_line (P P' : Pt) : ∃ L : Ln, Inc P L ∧ Inc P' L := by
  by_cases h : P = P'
  · subst h
    have := card_lns_through P
    obtain ⟨L, hL⟩ : (univ.filter (fun L : Ln => Inc P L)).Nonempty := by
      rw [← card_pos, this]; omega
    exact ⟨L, (mem_filter.mp hL).2, (mem_filter.mp hL).2⟩
  · exact (existsUnique_line h).exists

/-- 任两线有公共点。 -/
theorem exists_point (L L' : Ln) : ∃ P : Pt, Inc P L ∧ Inc P L' := by
  by_cases h : L = L'
  · subst h
    have := card_pts_on L
    obtain ⟨P, hP⟩ : (univ.filter (fun P : Pt => Inc P L)).Nonempty := by
      rw [← card_pos, this]; omega
    exact ⟨P, (mem_filter.mp hP).2, (mem_filter.mp hP).2⟩
  · exact (existsUnique_point h).exists

end Scholz
