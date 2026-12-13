module

public import Scholz.S2_4.Sec3n

@[expose] public section

/-!
# Prod 的性质

* 权重单调：x ≤ x' 时 W、Wt、Prod 都不减；
* W x u ≥ Wt x v u · W x v；
* 全取 1 时：Prod u T ≤ a_u · Π_{t∈T} sv_t / a_t（同时经过 T 中各小槽的路径的比例界）；
* 整除：I、T ⊆ F 不相交时，2^{H − Σ_{I∪T}(l+1) − 23 m_B} 整除 Prod(1_I)(N)(T)。
-/

namespace Scholz

open Finset

namespace Chain

variable (C : Chain)

lemma W_mono (Φ : Finset ℕ) {x x' : ℕ → ℕ} (hx : ∀ t, x t ≤ x' t) :
    ∀ u, C.W Φ x u ≤ C.W Φ x' u := by
  intro u
  induction u using Nat.strong_induction_on with
  | _ u ih =>
    rcases Nat.eq_zero_or_pos u with rfl | h0
    · rw [W_zero, W_zero]
    · by_cases hN : u ≤ C.N
      · rw [C.W_unfold Φ x h0 hN, C.W_unfold Φ x' h0 hN]
        have h1 := ih _ (C.bp_lt u h0 hN)
        have h2 := ih _ (C.sp_lt h0 hN)
        have h3 : (if u ∈ Φ then x u else 1) ≤ (if u ∈ Φ then x' u else 1) := by
          split_ifs; exact hx u; exact le_rfl
        exact Nat.add_le_add h1 (Nat.mul_le_mul h3 h2)
      · rw [W, dif_neg (by omega), if_neg (by omega), W, dif_neg (by omega), if_neg (by omega)]

lemma Wt_mono (Φ : Finset ℕ) {x x' : ℕ → ℕ} (hx : ∀ t, x t ≤ x' t) (v : ℕ) :
    ∀ u, C.Wt Φ x v u ≤ C.Wt Φ x' v u := by
  intro u
  induction u using Nat.strong_induction_on with
  | _ u ih =>
    by_cases huv : u = v
    · subst huv; rw [Wt_self, Wt_self]
    by_cases hu : v < u ∧ u ≤ C.N
    · rw [C.Wt_unfold Φ x hu.1 hu.2, C.Wt_unfold Φ x' hu.1 hu.2]
      have h1 := ih _ (C.bp_lt u (by omega) hu.2)
      have h2 := ih _ (C.sp_lt (by omega) hu.2)
      have h3 : wsp Φ x u ≤ wsp Φ x' u := by
        unfold wsp; split_ifs; exact hx u; exact le_rfl
      exact Nat.add_le_add h1 (Nat.mul_le_mul h3 h2)
    · rw [Wt, if_neg huv, dif_neg hu, Wt, if_neg huv, dif_neg hu]

lemma Prod_of_nonempty (Φ : Finset ℕ) (x : ℕ → ℕ) (u : ℕ) {T : Finset ℕ} (hT : T.Nonempty) :
    C.Prod Φ x u T = C.Wt Φ x (T.max' hT) u * C.Prod Φ x (C.sp (T.max' hT)) (T.erase (T.max' hT)) := by
  rw [Prod, dif_pos hT]

lemma Prod_mono (Φ : Finset ℕ) {x x' : ℕ → ℕ} (hx : ∀ t, x t ≤ x' t) :
    ∀ (T : Finset ℕ) (u : ℕ), C.Prod Φ x u T ≤ C.Prod Φ x' u T := by
  intro T
  induction T using Finset.strongInduction with
  | H T ih =>
    intro u
    by_cases hT : T.Nonempty
    · rw [C.Prod_of_nonempty Φ x u hT, C.Prod_of_nonempty Φ x' u hT]
      exact Nat.mul_le_mul (C.Wt_mono Φ hx _ u)
        (ih _ (Finset.erase_ssubset (Finset.max'_mem T hT)) _)
    · rw [Finset.not_nonempty_iff_eq_empty] at hT; subst hT
      rw [Prod_empty, Prod_empty]; exact C.W_mono Φ hx u

lemma W_ge_Wt_mul (Φ : Finset ℕ) (x : ℕ → ℕ) (v : ℕ) :
    ∀ u, C.Wt Φ x v u * C.W Φ x v ≤ C.W Φ x u := by
  intro u
  induction u using Nat.strong_induction_on with
  | _ u ih =>
    by_cases huv : u = v
    · subst huv; rw [Wt_self, one_mul]
    by_cases hu : v < u ∧ u ≤ C.N
    · have h0 : 0 < u := by omega
      rw [C.Wt_unfold Φ x hu.1 hu.2, C.W_unfold Φ x h0 hu.2]
      have h1 := ih _ (C.bp_lt u h0 hu.2)
      have h2 := ih _ (C.sp_lt h0 hu.2)
      unfold wsp
      have h3 := Nat.mul_le_mul_left (if u ∈ Φ then x u else 1) h2
      calc (C.Wt Φ x v (C.bp u) + (if u ∈ Φ then x u else 1) * C.Wt Φ x v (C.sp u)) * C.W Φ x v
          = C.Wt Φ x v (C.bp u) * C.W Φ x v +
            (if u ∈ Φ then x u else 1) * (C.Wt Φ x v (C.sp u) * C.W Φ x v) := by ring
        _ ≤ _ := Nat.add_le_add h1 h3
    · rw [Wt, if_neg huv, dif_neg hu, zero_mul]; exact Nat.zero_le _

/-- 全取 1 时的乘积上界。 -/
theorem Prod_ones_le (Φ : Finset ℕ) :
    ∀ (T : Finset ℕ), (∀ t ∈ T, 0 < t ∧ t ≤ C.N) → ∀ u, u ≤ C.N →
      (C.Prod Φ (fun _ => 1) u T : ℝ) ≤ C.a u * ∏ t ∈ T, ((C.sv t : ℝ) / C.a t) := by
  intro T
  induction T using Finset.strongInduction with
  | H T ih =>
    intro hT u hu
    by_cases hne : T.Nonempty
    · set t := T.max' hne
      have htT : t ∈ T := Finset.max'_mem T hne
      have hlt : ∀ t' ∈ T.erase t, t' < t := by
        intro t' ht'; rw [Finset.mem_erase] at ht'
        exact lt_of_le_of_ne (Finset.le_max' T t' ht'.2) ht'.1
      have hTeq : T = insert t (T.erase t) := (Finset.insert_erase htT).symm
      rw [hTeq, C.Prod_insert Φ _ u hlt, Finset.prod_insert (Finset.notMem_erase t T)]
      obtain ⟨ht0, htN⟩ := hT t htT
      have hsp := C.sp_lt ht0 htN
      have hih := ih (T.erase t) (Finset.erase_ssubset htT)
        (fun y hy => hT y (Finset.mem_of_mem_erase hy)) (C.sp t) (by omega)
      -- Wt_t(u) · a_t ≤ a_u
      have hWt : (C.Wt Φ (fun _ => 1) t u : ℝ) * C.a t ≤ C.a u := by
        have := C.W_ge_Wt_mul Φ (fun _ => 1) t u
        rw [C.W_one Φ t htN, C.W_one Φ u hu] at this
        exact_mod_cast this
      have hat : (0 : ℝ) < C.a t := by exact_mod_cast C.a_pos htN
      have hP0 : (0 : ℝ) ≤ ∏ t' ∈ T.erase t, ((C.sv t' : ℝ) / C.a t') := by
        apply Finset.prod_nonneg; intro y _; positivity
      have hsv : (C.a (C.sp t) : ℝ) = C.sv t := rfl
      rw [hsv] at hih
      have hWt0 : (0 : ℝ) ≤ C.Wt Φ (fun _ => 1) t u := Nat.cast_nonneg _
      calc ((C.Wt Φ (fun _ => 1) t u * C.Prod Φ (fun _ => 1) (C.sp t) (T.erase t) : ℕ) : ℝ)
          = (C.Wt Φ (fun _ => 1) t u : ℝ) * C.Prod Φ (fun _ => 1) (C.sp t) (T.erase t) := by
            push_cast; ring
        _ ≤ (C.Wt Φ (fun _ => 1) t u : ℝ) * (C.sv t * ∏ t' ∈ T.erase t, ((C.sv t' : ℝ) / C.a t')) :=
            mul_le_mul_of_nonneg_left hih hWt0
        _ = ((C.Wt Φ (fun _ => 1) t u : ℝ) * C.a t) * ((C.sv t : ℝ) / C.a t) *
              ∏ t' ∈ T.erase t, ((C.sv t' : ℝ) / C.a t') := by field_simp
        _ ≤ C.a u * ((C.sv t : ℝ) / C.a t) * ∏ t' ∈ T.erase t, ((C.sv t' : ℝ) / C.a t') := by
            apply mul_le_mul_of_nonneg_right _ hP0
            exact mul_le_mul_of_nonneg_right hWt (by positivity)
        _ = _ := by ring
    · rw [Finset.not_nonempty_iff_eq_empty] at hne; subst hne
      rw [Prod_empty, C.W_one Φ u hu]; simp

end Chain

namespace Setting

variable (P : Setting)

/-- 整除：I、T ⊆ F 不相交。 -/
theorem dvd_Prod (I : Finset ℕ) (hI : I ⊆ P.C.Fset 10) :
    ∀ T : Finset ℕ, T ⊆ P.C.Fset 10 → Disjoint I T →
      2 ^ (P.C.H 10 - (∑ j ∈ I ∪ T, (P.C.l 10 j + 1) + (2 * 10 + 3) * P.C.nB 10)) ∣
        P.C.Prod (P.C.Fset 10) (Chain.ind I) P.C.N T := by
  classical
  intro T
  induction T using Finset.strongInduction with
  | H T ih =>
    intro hTF hIT
    have hT0 : ∀ t ∈ T, 0 < t ∧ t ≤ P.C.N := fun t ht => ((P.C.mem_Fset).mp (hTF ht)).1
    have hexp := P.C.expand (P.C.Fset 10) I T hTF hT0 hIT P.C.N
    have hY := P.C.Ycnt_eq_W 10 (Finset.union_subset hI hTF)
    rw [← hY] at hexp
    set e := P.C.H 10 - (∑ j ∈ I ∪ T, (P.C.l 10 j + 1) + (2 * 10 + 3) * P.C.nB 10)
    have hdY : 2 ^ e ∣ P.C.Ycnt 10 (I ∪ T) := P.C.dvd_Ycnt 10 (by norm_num) (Finset.union_subset hI hTF)
    have hrest : 2 ^ e ∣ ∑ T' ∈ T.powerset.erase T, P.C.Prod (P.C.Fset 10) (Chain.ind I) P.C.N T' := by
      apply Finset.dvd_sum
      intro T' hT'
      rw [Finset.mem_erase, Finset.mem_powerset] at hT'
      have hss : T' ⊂ T := Finset.ssubset_iff_subset_ne.mpr ⟨hT'.2, hT'.1⟩
      have h1 := ih T' hss (hT'.2.trans hTF) (Finset.disjoint_of_subset_right hT'.2 hIT)
      refine dvd_trans (Nat.pow_dvd_pow 2 ?_) h1
      have : ∑ j ∈ I ∪ T', (P.C.l 10 j + 1) ≤ ∑ j ∈ I ∪ T, (P.C.l 10 j + 1) :=
        Finset.sum_le_sum_of_subset (Finset.union_subset_union le_rfl hT'.2)
      omega
    rw [← Finset.add_sum_erase _ _ (Finset.mem_powerset_self T)] at hexp
    exact (Nat.dvd_add_right hrest).mp (by rw [add_comm, ← hexp]; exact hdY)

end Setting

end Scholz
