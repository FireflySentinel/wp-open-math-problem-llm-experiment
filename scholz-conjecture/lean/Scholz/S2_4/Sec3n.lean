module

public import Scholz.S2_4.Sec3m

@[expose] public section

/-!
# 多重线性展开

Prod Φ x u T：从 u 倒读，按链序从大到小依次走 T 中各门的小槽（在两次之间按权重 x 自由走），
最后到 0 的加权路径数：Prod u ∅ = W u，Prod u (insert t T) = Wt_t(u) · Prod (sp t) T（t > T）。

展开：I、J 不相交，J ⊆ Φ 时 W(1_{I ∪ J})(u) = Σ_{T ⊆ J} Prod(1_I)(u)(T)。
-/

namespace Scholz.Chain

open Finset

variable (C : Chain)

/-- 依次走 T 中各门的小槽的加权路径数。 -/
noncomputable def Prod (Φ : Finset ℕ) (x : ℕ → ℕ) (u : ℕ) (T : Finset ℕ) : ℕ :=
  if h : T.Nonempty then
    C.Wt Φ x (T.max' h) u * Prod Φ x (C.sp (T.max' h)) (T.erase (T.max' h))
  else C.W Φ x u
termination_by T.card
decreasing_by exact Finset.card_erase_lt_of_mem (Finset.max'_mem _ _)

lemma Prod_empty (Φ : Finset ℕ) (x : ℕ → ℕ) (u : ℕ) : C.Prod Φ x u ∅ = C.W Φ x u := by
  rw [Prod]; simp

lemma Prod_insert (Φ : Finset ℕ) (x : ℕ → ℕ) (u : ℕ) {t : ℕ} {T : Finset ℕ}
    (hlt : ∀ t' ∈ T, t' < t) :
    C.Prod Φ x u (insert t T) = C.Wt Φ x t u * C.Prod Φ x (C.sp t) T := by
  have hne : (insert t T).Nonempty := Finset.insert_nonempty t T
  have hmax : (insert t T).max' hne = t := by
    apply le_antisymm
    · apply Finset.max'_le; intro y hy
      rw [Finset.mem_insert] at hy; rcases hy with rfl | hy
      · exact le_rfl
      · exact (hlt y hy).le
    · exact Finset.le_max' _ _ (Finset.mem_insert_self t T)
  have htT : t ∉ T := fun h => lt_irrefl _ (hlt t h)
  rw [Prod, dif_pos hne]
  simp only [hmax, Finset.erase_insert htT]

/-- Wt_v(u) 只依赖 (v, u] 中的权重。 -/
lemma Wt_congr_above (Φ : Finset ℕ) {x x' : ℕ → ℕ} (v : ℕ) :
    ∀ u, (∀ t, v < t → t ≤ u → x t = x' t) → C.Wt Φ x v u = C.Wt Φ x' v u := by
  intro u
  induction u using Nat.strong_induction_on with
  | _ u ih =>
    intro hx
    by_cases huv : u = v
    · subst huv; rw [Wt_self, Wt_self]
    by_cases hu : v < u ∧ u ≤ C.N
    · have h1 := C.bp_lt u (by omega) hu.2
      have h2 := C.sp_lt (by omega) hu.2
      rw [C.Wt_unfold Φ x hu.1 hu.2, C.Wt_unfold Φ x' hu.1 hu.2,
        ih _ h1 (fun t ht1 ht2 => hx t ht1 (by omega)),
        ih _ h2 (fun t ht1 ht2 => hx t ht1 (by omega))]
      simp only [wsp, hx u hu.1 le_rfl]
    · rw [Wt, if_neg huv, dif_neg hu, Wt, if_neg huv, dif_neg hu]

/-- 多重线性展开。 -/
theorem expand (Φ : Finset ℕ) (I : Finset ℕ) :
    ∀ J : Finset ℕ, J ⊆ Φ → (∀ t ∈ J, 0 < t ∧ t ≤ C.N) → Disjoint I J →
      ∀ u, C.W Φ (ind (I ∪ J)) u = ∑ T ∈ J.powerset, C.Prod Φ (ind I) u T := by
  classical
  intro J
  induction J using Finset.strongInduction with
  | H J ih =>
    intro hJΦ hJ0 hIJ u
    by_cases hJ : J.Nonempty
    · set t := J.max' hJ with ht
      have htJ : t ∈ J := Finset.max'_mem J hJ
      set J' := J.erase t with hJ'
      have hJeq : J = insert t J' := (Finset.insert_erase htJ).symm
      have hlt : ∀ t' ∈ J', t' < t := by
        intro t' ht'
        rw [hJ', Finset.mem_erase] at ht'
        exact lt_of_le_of_ne (Finset.le_max' J t' ht'.2) ht'.1
      have hJ'sub : J' ⊂ J := Finset.erase_ssubset htJ
      have ihJ' := ih J' hJ'sub (fun y hy => hJΦ (Finset.mem_of_mem_erase hy))
        (fun y hy => hJ0 y (Finset.mem_of_mem_erase hy))
        (Finset.disjoint_of_subset_right (Finset.erase_subset t J) hIJ)
      have htI : t ∉ I := fun h => Finset.disjoint_left.mp hIJ h htJ
      have ht0 := hJ0 t htJ
      -- 增量公式
      have hinc := C.Wt_incr Φ (x := ind (I ∪ J')) (x' := ind (I ∪ J)) (g := t) (hJΦ htJ)
        ht0.1 ht0.2 (by simp [ind, htI, hJ'])
        (by simp [ind, htJ])
        (by
          intro y hy
          simp only [ind, Finset.mem_union, hJ', Finset.mem_erase]
          by_cases h1 : y ∈ I
          · simp [h1]
          · by_cases h2 : y ∈ J <;> simp [h1, h2, hy]) u
      rw [hinc, ihJ' u, ihJ' (C.sp t)]
      have hcong : C.Wt Φ (ind (I ∪ J')) t u = C.Wt Φ (ind I) t u := by
        apply C.Wt_congr_above Φ t u
        intro y hy1 _
        simp only [ind, Finset.mem_union]
        have : y ∉ J' := fun h => absurd (hlt y h) (by omega)
        simp [this]
      rw [hcong, hJeq, Finset.powerset_insert, Finset.sum_union, Finset.sum_image]
      · congr 1
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro T hT
        rw [Finset.mem_powerset] at hT
        rw [C.Prod_insert Φ (ind I) u (fun y hy => hlt y (hT hy))]
      · intro A hA B hB hAB
        simp only [Finset.coe_powerset, Set.mem_preimage, Set.mem_powerset_iff,
          Finset.coe_subset] at hA hB
        have hA' : t ∉ A := fun h => absurd (hlt t (hA h)) (lt_irrefl _)
        have hB' : t ∉ B := fun h => absurd (hlt t (hB h)) (lt_irrefl _)
        have := congrArg (fun X => X.erase t) hAB
        simpa [Finset.erase_insert hA', Finset.erase_insert hB'] using this
      · rw [Finset.disjoint_left]
        intro A hA hA2
        rw [Finset.mem_powerset] at hA
        rw [Finset.mem_image] at hA2
        obtain ⟨B, -, rfl⟩ := hA2
        exact absurd (hlt t (hA (Finset.mem_insert_self t B))) (lt_irrefl _)
    · rw [Finset.not_nonempty_iff_eq_empty] at hJ
      subst hJ
      simp [C.Prod_empty]

end Scholz.Chain
