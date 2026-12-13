module

public import Scholz.S2_4.Sec3e
public import Scholz.S2_4.Group

@[expose] public section

/-!
# 切口与分解

* 单点切口：(v, N] 中各门的大父都 ≥ v，小父 < v 时其权重为 0，则 u ≥ v 时 W(u) = Wt_v(u) · W(v)；
* 层界分解：Up 为向上封闭的点集（Up p、p ≤ u ⇒ Up u），Up 0 不成立，Up t 时
  W(t) = Σ_{u ≤ t, Up u} Wt_u(t) · cross(u)；
* 末边分解：v < t ≤ N 时 Wt_v(t) = Σ_{v < u ≤ t} Wt_u(t) · e(u, v)；
* Y_I = W(1_I)(N)。
-/

namespace Scholz.Chain

open Finset

variable (C : Chain)

/-- 单点切口。 -/
theorem W_cut (Φ : Finset ℕ) (x : ℕ → ℕ) {v : ℕ}
    (hcut : ∀ u, v < u → u ≤ C.N → v ≤ C.bp u ∧ (C.sp u < v → wsp Φ x u = 0)) :
    ∀ u, v ≤ u → C.W Φ x u = C.Wt Φ x v u * C.W Φ x v := by
  intro u
  induction u using Nat.strong_induction_on with
  | _ u ih =>
    intro hvu
    rcases lt_or_eq_of_le hvu with hlt | rfl
    · by_cases huN : u ≤ C.N
      · have h0 : 0 < u := by omega
        have hb := C.bp_lt u h0 huN
        have hs := C.sp_lt h0 huN
        obtain ⟨hcb, hcs⟩ := hcut u hlt huN
        rw [C.W_unfold Φ x h0 huN, C.Wt_unfold Φ x hlt huN, ih _ hb hcb]
        by_cases hsv : v ≤ C.sp u
        · rw [ih _ hs hsv]; unfold wsp; ring
        · rw [not_le] at hsv
          have hw := hcs hsv
          unfold wsp at hw
          rw [hw, C.Wt_of_lt Φ x hsv]; ring
      · rw [W, dif_neg (by omega), if_neg (by omega), Wt, if_neg (by omega), dif_neg (by omega)]
        simp
    · rw [Wt_self, one_mul]

/-- 切口也适用于目标点在其下的 Wt。 -/
theorem Wt_cut (Φ : Finset ℕ) (x : ℕ → ℕ) {v w : ℕ} (hwv : w ≤ v)
    (hcut : ∀ u, v < u → u ≤ C.N → v ≤ C.bp u ∧ (C.sp u < v → wsp Φ x u = 0)) :
    ∀ u, v ≤ u → C.Wt Φ x w u = C.Wt Φ x v u * C.Wt Φ x w v := by
  intro u
  induction u using Nat.strong_induction_on with
  | _ u ih =>
    intro hvu
    rcases lt_or_eq_of_le hvu with hlt | rfl
    · by_cases huN : u ≤ C.N
      · have h0 : 0 < u := by omega
        have hb := C.bp_lt u h0 huN
        have hs := C.sp_lt h0 huN
        obtain ⟨hcb, hcs⟩ := hcut u hlt huN
        rw [C.Wt_unfold Φ x (by omega) huN, C.Wt_unfold Φ x hlt huN, ih _ hb hcb]
        by_cases hsv : v ≤ C.sp u
        · rw [ih _ hs hsv]; ring
        · rw [not_le] at hsv
          rw [hcs hsv, C.Wt_of_lt Φ x hsv]; ring
      · rw [Wt, if_neg (by omega), dif_neg (by omega), Wt, if_neg (by omega), dif_neg (by omega)]
        simp
    · rw [Wt_self, one_mul]

open Classical in
/-- u 的跨过界（父在 Up 之外）的槽的贡献。 -/
noncomputable def cross (Φ : Finset ℕ) (x : ℕ → ℕ) (Up : ℕ → Prop) (u : ℕ) : ℕ :=
  (if Up (C.bp u) then 0 else C.W Φ x (C.bp u)) +
    wsp Φ x u * (if Up (C.sp u) then 0 else C.W Φ x (C.sp u))

open Classical in
/-- 层界分解。 -/
theorem W_cutset (Φ : Finset ℕ) (x : ℕ → ℕ) (Up : ℕ → Prop) (hup : ∀ p u, Up p → p ≤ u → Up u)
    (h0 : ¬ Up 0) :
    ∀ t, t ≤ C.N → Up t →
      C.W Φ x t = ∑ u ∈ (Finset.range (t + 1)).filter Up, C.Wt Φ x u t * C.cross Φ x Up u := by
  intro t
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    intro htN hUt
    have ht0 : 0 < t := by
      rcases Nat.eq_zero_or_pos t with h | h
      · rw [h] at hUt; exact absurd hUt h0
      · exact h
    have hb := C.bp_lt t ht0 htN
    have hs := C.sp_lt ht0 htN
    -- 对 u < t：Wt_u(t) = Wt_u(bp t) + w Wt_u(sp t)
    have hsplit : (Finset.range (t + 1)).filter Up =
        insert t ((Finset.range t).filter Up) := by
      ext u; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert]
      constructor
      · rintro ⟨hu, hU⟩; rcases Nat.lt_succ_iff_lt_or_eq.mp hu with h | h
        · exact Or.inr ⟨h, hU⟩
        · exact Or.inl h
      · rintro (rfl | ⟨hu, hU⟩)
        · exact ⟨by omega, hUt⟩
        · exact ⟨by omega, hU⟩
    rw [hsplit, Finset.sum_insert (by simp), Wt_self, one_mul]
    -- 每个父的贡献
    have hpar : ∀ p, p < t → (if Up p then 0 else C.W Φ x p) +
        ∑ u ∈ (Finset.range t).filter Up, C.Wt Φ x u p * C.cross Φ x Up u = C.W Φ x p := by
      intro p hpt
      by_cases hUp : Up p
      · rw [if_pos hUp, zero_add, ih p hpt (by omega) hUp]
        -- 把和从 range (p+1) 扩到 range t：多出的 u > p 有 Wt_u(p) = 0
        symm
        apply Finset.sum_subset
        · intro u hu; simp only [Finset.mem_filter, Finset.mem_range] at hu ⊢
          exact ⟨by omega, hu.2⟩
        · intro u hu hnu
          simp only [Finset.mem_filter, Finset.mem_range, not_and] at hu hnu
          have hpu : p < u := by
            by_contra hc; rw [not_lt] at hc; exact hnu (by omega) hu.2
          rw [C.Wt_of_lt Φ x hpu, zero_mul]
      · rw [if_neg hUp, add_eq_left]
        apply Finset.sum_eq_zero
        intro u hu
        simp only [Finset.mem_filter, Finset.mem_range] at hu
        have : p < u := by
          by_contra hc; rw [not_lt] at hc; exact hUp (hup u p hu.2 hc)
        rw [C.Wt_of_lt Φ x this, zero_mul]
    have e1 := hpar (C.bp t) hb
    have e2 := hpar (C.sp t) hs
    rw [C.W_unfold Φ x ht0 htN, ← e1, ← e2]
    have e3 : ∀ u ∈ (Finset.range t).filter Up,
        C.Wt Φ x u t = C.Wt Φ x u (C.bp t) + wsp Φ x t * C.Wt Φ x u (C.sp t) := by
      intro u hu
      simp only [Finset.mem_filter, Finset.mem_range] at hu
      exact C.Wt_unfold Φ x hu.1 htN
    have hsum : ∑ u ∈ (Finset.range t).filter Up, C.Wt Φ x u t * C.cross Φ x Up u =
        ∑ u ∈ (Finset.range t).filter Up, C.Wt Φ x u (C.bp t) * C.cross Φ x Up u +
          wsp Φ x t * ∑ u ∈ (Finset.range t).filter Up, C.Wt Φ x u (C.sp t) * C.cross Φ x Up u := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro u hu; rw [e3 u hu]; ring
    rw [hsum, show C.cross Φ x Up t = (if Up (C.bp t) then 0 else C.W Φ x (C.bp t)) +
      wsp Φ x t * (if Up (C.sp t) then 0 else C.W Φ x (C.sp t)) from rfl]
    have hw : (if t ∈ Φ then x t else 1) = wsp Φ x t := rfl
    rw [hw]
    ring

open Classical in
/-- u 指向 v 的槽的权重和。 -/
noncomputable def edge (Φ : Finset ℕ) (x : ℕ → ℕ) (u v : ℕ) : ℕ :=
  (if C.bp u = v then 1 else 0) + wsp Φ x u * (if C.sp u = v then 1 else 0)

/-- 末边分解。 -/
theorem Wt_lastedge (Φ : Finset ℕ) (x : ℕ → ℕ) (v : ℕ) :
    ∀ t, v < t → t ≤ C.N →
      C.Wt Φ x v t = ∑ u ∈ Finset.Ioc v t, C.Wt Φ x u t * C.edge Φ x u v := by
  intro t
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    intro hvt htN
    have ht0 : 0 < t := by omega
    have hb := C.bp_lt t ht0 htN
    have hs := C.sp_lt ht0 htN
    have hsplit : Finset.Ioc v t = insert t (Finset.Ioc v (t - 1)) := by
      ext u; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp; omega), Wt_self, one_mul]
    have hpar : ∀ p, p < t →
        C.Wt Φ x v p = (if p = v then 1 else 0) +
          ∑ u ∈ Finset.Ioc v (t - 1), C.Wt Φ x u p * C.edge Φ x u v := by
      intro p hpt
      rcases lt_trichotomy p v with hlt | rfl | hgt
      · rw [C.Wt_of_lt Φ x hlt, if_neg (by omega), zero_add]
        symm; apply Finset.sum_eq_zero
        intro u hu; simp only [Finset.mem_Ioc] at hu
        rw [C.Wt_of_lt Φ x (by omega), zero_mul]
      · rw [Wt_self, if_pos rfl]
        have : ∑ u ∈ Finset.Ioc p (t - 1), C.Wt Φ x u p * C.edge Φ x u p = 0 := by
          apply Finset.sum_eq_zero
          intro u hu; simp only [Finset.mem_Ioc] at hu
          rw [C.Wt_of_lt Φ x (by omega), zero_mul]
        rw [this]
      · rw [if_neg (by omega), zero_add, ih p hpt hgt (by omega)]
        apply Finset.sum_subset
        · intro u hu; simp only [Finset.mem_Ioc] at hu ⊢; omega
        · intro u hu hnu
          simp only [Finset.mem_Ioc, not_and, not_le] at hu hnu
          rw [C.Wt_of_lt Φ x (hnu hu.1), zero_mul]
    rw [C.Wt_unfold Φ x hvt htN, hpar _ hb, hpar _ hs]
    have e3 : ∀ u ∈ Finset.Ioc v (t - 1),
        C.Wt Φ x u t = C.Wt Φ x u (C.bp t) + wsp Φ x t * C.Wt Φ x u (C.sp t) := by
      intro u hu
      simp only [Finset.mem_Ioc] at hu
      exact C.Wt_unfold Φ x (by omega) htN
    have hsum : ∑ u ∈ Finset.Ioc v (t - 1), C.Wt Φ x u t * C.edge Φ x u v =
        ∑ u ∈ Finset.Ioc v (t - 1), C.Wt Φ x u (C.bp t) * C.edge Φ x u v +
          wsp Φ x t * ∑ u ∈ Finset.Ioc v (t - 1), C.Wt Φ x u (C.sp t) * C.edge Φ x u v := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro u hu; rw [e3 u hu]; ring
    rw [hsum, show C.edge Φ x t v = (if C.bp t = v then 1 else 0) +
      wsp Φ x t * (if C.sp t = v then 1 else 0) from rfl]
    ring

open Classical in
/-- 只允许 I 的小槽：指标权重。 -/
noncomputable def ind (I : Finset ℕ) : ℕ → ℕ := fun t => if t ∈ I then 1 else 0

/-- Y_I = W(1_I)(N)。 -/
theorem Ycnt_eq_W (z : ℕ) {I : Finset ℕ} (hI : I ⊆ C.Fset z) :
    C.Ycnt z I = C.W (C.Fset z) (ind I) C.N := by
  classical
  have hW := C.sum_weighted (C.Fset z) (fun x hx => ((C.mem_Fset).mp hx).1.1) (ind I) C.N le_rfl
  rw [Φle_Fset_N] at hW
  have hprod : ∀ S : Finset ℕ, ∏ i ∈ S, ind I i = if S ⊆ I then 1 else 0 := by
    intro S
    split_ifs with h
    · apply Finset.prod_eq_one; intro i hi; simp [ind, h hi]
    · obtain ⟨i, hiS, hiI⟩ := Finset.not_subset.mp h
      exact Finset.prod_eq_zero hiS (by simp [ind, hiI])
  simp_rw [hprod, ite_mul, one_mul, zero_mul] at hW
  rw [← hW, ← Finset.sum_filter]
  unfold Ycnt
  congr 1
  ext S; simp only [Finset.mem_filter, Finset.mem_powerset]
  exact ⟨fun h => ⟨h.trans hI, h⟩, fun h => h.2⟩

end Scholz.Chain
