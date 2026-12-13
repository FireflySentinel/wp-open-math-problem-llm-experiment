module

public import Scholz.S2_4.Order

@[expose] public section

/-!
# 2.3 节：(5) 与 (6)

Y_i = 只允许前 i 个小槽时的路径数，R_i = 1 − Y_i / 2^n。
* (5)：(1/2)^{S_i} ≤ R_i ≤ (1/2)^n + Σ_{j ∈ F∖I_i} sv_j / bv_j（sv_j/bv_j = 2^{−g_j}）；
* (6)：i < b、t = l(gate i) 时，R_i ≤ 2^{2^{15}K} (1/2)^t (2^{18}K + 4 log₂(t + 2^{17}K) + 9)，
  且 t ≤ S_i + 2^{19}K + 8 log₂(S_i + 2)。
-/

namespace Scholz.Setting

open Finset

variable (P : Setting)

/-- Y_i。 -/
noncomputable def Yi (i : ℕ) : ℕ := P.C.Ycnt 10 (P.Iset i)

/-- R_i = 1 − Y_i / 2^n。 -/
noncomputable def Rval (i : ℕ) : ℝ := 1 - (P.Yi i : ℝ) / 2 ^ P.n

lemma Ycnt_le_aN {I : Finset ℕ} (hI : I ⊆ P.C.Fset 10) : P.C.Ycnt 10 I ≤ P.C.a P.C.N := by
  rw [P.C.a_N_eq_sum 10]
  unfold Chain.Ycnt
  exact Finset.sum_le_sum_of_subset (Finset.powerset_mono.mpr hI)

lemma Yi_lt {i : ℕ} (hi : i ≤ P.C.nF 10) : P.Yi i < 2 ^ P.n := by
  have := P.Ycnt_le_aN (P.Iset_sub i hi)
  have := P.Y_lt
  unfold Yi; omega

/-- (5) 左端：(1/2)^{S_i} ≤ R_i。 -/
theorem R_ge {i : ℕ} (hi : i ≤ P.C.nF 10) : (1 / 2 : ℝ) ^ P.Sval i ≤ P.Rval i := by
  set Y := P.Yi i with hY
  have hYlt := P.Yi_lt hi
  have hdvd := P.C.dvd_Ycnt 10 (by norm_num) (P.Iset_sub i hi)
  set X := ∑ j ∈ P.Iset i, (P.C.l 10 j + 1) + (2 * 10 + 3) * P.C.nB 10 with hX
  set e := P.C.H 10 - X with he
  set e' := min e P.n with he'
  have hd1 : 2 ^ e' ∣ Y := dvd_trans (Nat.pow_dvd_pow 2 (min_le_left _ _)) hdvd
  have hd2 : 2 ^ e' ∣ 2 ^ P.n := Nat.pow_dvd_pow 2 (min_le_right _ _)
  have hd3 : 2 ^ e' ∣ 2 ^ P.n - Y := Nat.dvd_sub hd2 hd1
  have hpos : 0 < 2 ^ P.n - Y := by omega
  have hge : 2 ^ e' ≤ 2 ^ P.n - Y := Nat.le_of_dvd hpos hd3
  -- n − e' ≤ S_i
  have hnH := P.n_le_H
  have hB := P.nB_le' 10 le_rfl
  have hK := P.K_ge
  have hkey : P.n - e' ≤ P.Sval i := by
    have hB' : (2 * 10 + 3) * (P.C.nB 10 : ℝ) + 2 ^ 15 * P.K ≤ 2 ^ 20 * P.K := by
      push_cast at hB; nlinarith
    have hnat : P.n ≤ P.C.H 10 + 2 ^ 15 * P.K := by exact_mod_cast hnH
    have hnat2 : (2 * 10 + 3) * P.C.nB 10 + 2 ^ 15 * P.K ≤ 2 ^ 20 * P.K := by exact_mod_cast hB'
    unfold Sval
    omega
  unfold Rval
  rw [← hY]
  have h2n : (0 : ℝ) < 2 ^ P.n := by positivity
  have e1 : (1 : ℝ) - Y / 2 ^ P.n = ((2 ^ P.n - Y : ℕ) : ℝ) / 2 ^ P.n := by
    rw [Nat.cast_sub (by omega : Y ≤ 2 ^ P.n)]; push_cast; field_simp
  rw [e1]
  have e2 : (1 / 2 : ℝ) ^ (P.n - e') = (2 : ℝ) ^ e' / 2 ^ P.n := by
    rw [one_div_pow, div_eq_div_iff (by positivity) (by positivity), one_mul, ← pow_add,
      Nat.add_sub_cancel' (min_le_right _ _)]
  calc (1 / 2 : ℝ) ^ P.Sval i ≤ (1 / 2 : ℝ) ^ (P.n - e') :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) hkey
    _ = (2 : ℝ) ^ e' / 2 ^ P.n := e2
    _ ≤ ((2 ^ P.n - Y : ℕ) : ℝ) / 2 ^ P.n := by
        apply div_le_div_of_nonneg_right _ h2n.le
        exact_mod_cast hge

/-- 使用 j 的小槽的路径数 + 不用的 = a_N。 -/
lemma sum_mem_add_W {j : ℕ} (hj : j ∈ P.C.Fset 10) :
    ∑ S ∈ (P.C.Fset 10).powerset.filter (fun S => j ∈ S), P.C.ec 10 S P.C.N +
      P.C.W (P.C.Fset 10) (Chain.offAt j) P.C.N = P.C.a P.C.N := by
  classical
  have hW := P.C.sum_weighted (P.C.Fset 10) (fun x hx => ((P.C.mem_Fset).mp hx).1.1)
    (Chain.offAt j) P.C.N le_rfl
  rw [Chain.Φle_Fset_N] at hW
  have hprod : ∀ S : Finset ℕ, ∏ i ∈ S, Chain.offAt j i = if j ∈ S then 0 else 1 := by
    intro S
    split_ifs with h
    · exact Finset.prod_eq_zero h (by simp [Chain.offAt])
    · apply Finset.prod_eq_one
      intro i hi; simp only [Chain.offAt]; rw [if_neg (by rintro rfl; exact h hi)]
  simp_rw [hprod, ite_mul, zero_mul, one_mul] at hW
  rw [← hW, Finset.sum_ite, Finset.sum_const_zero, zero_add, P.C.a_N_eq_sum 10]
  exact Finset.sum_filter_add_sum_filter_not _ _ _

/-- a_N ≤ Y_I + Σ_{j ∈ F∖I} #{使用 j 的小槽的路径}。 -/
lemma aN_le {I : Finset ℕ} (hI : I ⊆ P.C.Fset 10) :
    P.C.a P.C.N ≤ P.C.Ycnt 10 I + ∑ j ∈ P.C.Fset 10 \ I,
      ∑ S ∈ (P.C.Fset 10).powerset.filter (fun S => j ∈ S), P.C.ec 10 S P.C.N := by
  classical
  rw [P.C.a_N_eq_sum 10, ← Finset.sum_filter_add_sum_filter_not _ (fun S => S ⊆ I)]
  have e1 : (P.C.Fset 10).powerset.filter (fun S => S ⊆ I) = I.powerset := by
    ext S; simp only [Finset.mem_filter, Finset.mem_powerset]
    exact ⟨fun h => h.2, fun h => ⟨h.trans hI, h⟩⟩
  rw [e1]
  apply Nat.add_le_add_left
  calc ∑ S ∈ (P.C.Fset 10).powerset.filter (fun S => ¬ S ⊆ I), P.C.ec 10 S P.C.N
      ≤ ∑ S ∈ (P.C.Fset 10).powerset.filter (fun S => ¬ S ⊆ I),
          ∑ j ∈ P.C.Fset 10 \ I, (if j ∈ S then P.C.ec 10 S P.C.N else 0) := by
        apply Finset.sum_le_sum
        intro S hS
        simp only [Finset.mem_filter, Finset.mem_powerset] at hS
        obtain ⟨j, hjS, hjI⟩ := Finset.not_subset.mp hS.2
        have hj : j ∈ P.C.Fset 10 \ I := Finset.mem_sdiff.mpr ⟨hS.1 hjS, hjI⟩
        calc P.C.ec 10 S P.C.N = (if j ∈ S then P.C.ec 10 S P.C.N else 0) := by rw [if_pos hjS]
          _ ≤ _ := Finset.single_le_sum (f := fun j => if j ∈ S then P.C.ec 10 S P.C.N else 0)
                (fun _ _ => Nat.zero_le _) hj
    _ ≤ ∑ S ∈ (P.C.Fset 10).powerset,
          ∑ j ∈ P.C.Fset 10 \ I, (if j ∈ S then P.C.ec 10 S P.C.N else 0) :=
        Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    _ = ∑ j ∈ P.C.Fset 10 \ I, ∑ S ∈ (P.C.Fset 10).powerset,
          (if j ∈ S then P.C.ec 10 S P.C.N else 0) := Finset.sum_comm
    _ = _ := by
        apply Finset.sum_congr rfl
        intro j _
        rw [Finset.sum_filter]

/-- (5) 右端。 -/
theorem R_le {i : ℕ} (hi : i ≤ P.C.nF 10) :
    P.Rval i ≤ (1 / 2 : ℝ) ^ P.n +
      ∑ j ∈ P.C.Fset 10 \ P.Iset i, (P.C.sv j : ℝ) / P.C.bv j := by
  classical
  have hI := P.Iset_sub i hi
  have h1 := P.aN_le hI
  have hY := P.hY
  have h2n : (0 : ℝ) < 2 ^ P.n := by positivity
  have hn1 : 1 ≤ 2 ^ P.n := Nat.one_le_two_pow
  -- 每个 j 的路径数界
  have hT : ∀ j ∈ P.C.Fset 10 \ P.Iset i,
      ((∑ S ∈ (P.C.Fset 10).powerset.filter (fun S => j ∈ S), P.C.ec 10 S P.C.N : ℕ) : ℝ) /
        2 ^ P.n ≤ (P.C.sv j : ℝ) / P.C.bv j := by
    intro j hj
    have hjF := (Finset.mem_sdiff.mp hj).1
    obtain ⟨⟨h0, hN⟩, -⟩ := (P.C.mem_Fset).mp hjF
    have he := P.sum_mem_add_W hjF
    have ht := P.C.through_slot_le (P.C.Fset 10) hjF h0 hN P.C.N le_rfl
    set T := ∑ S ∈ (P.C.Fset 10).powerset.filter (fun S => j ∈ S), P.C.ec 10 S P.C.N
    have hT' : T * P.C.a j ≤ P.C.sv j * P.C.a P.C.N := by
      have : P.C.a P.C.N - P.C.W (P.C.Fset 10) (Chain.offAt j) P.C.N = T := by omega
      rw [← this]; exact ht
    have ha : (0 : ℝ) < P.C.a j := by exact_mod_cast P.C.a_pos hN
    have hb : (0 : ℝ) < P.C.bv j := by exact_mod_cast P.C.bv_pos h0 hN
    have hab : (P.C.bv j : ℝ) ≤ P.C.a j := by
      have := P.C.bv_add_sv h0 hN; exact_mod_cast (show P.C.bv j ≤ P.C.a j by omega)
    have haN : (P.C.a P.C.N : ℝ) ≤ 2 ^ P.n := by
      have := P.Y_lt; exact_mod_cast this.le
    have hT'' : (T : ℝ) * P.C.a j ≤ P.C.sv j * P.C.a P.C.N := by exact_mod_cast hT'
    rw [div_le_div_iff₀ h2n hb]
    have hs0 : (0 : ℝ) ≤ P.C.sv j := Nat.cast_nonneg _
    have hT0 : (0 : ℝ) ≤ T := Nat.cast_nonneg _
    nlinarith [mul_le_mul_of_nonneg_left haN hs0, mul_le_mul_of_nonneg_left hab hT0]
  unfold Rval Yi
  have e1 : (1 : ℝ) - (P.C.Ycnt 10 (P.Iset i) : ℝ) / 2 ^ P.n =
      ((2 ^ P.n : ℕ) : ℝ) / 2 ^ P.n - (P.C.Ycnt 10 (P.Iset i) : ℝ) / 2 ^ P.n := by
    push_cast; rw [div_self h2n.ne']
  rw [e1, ← sub_div]
  have h1r : ((2 ^ P.n : ℕ) : ℝ) - P.C.Ycnt 10 (P.Iset i) ≤
      1 + ∑ j ∈ P.C.Fset 10 \ P.Iset i,
        ((∑ S ∈ (P.C.Fset 10).powerset.filter (fun S => j ∈ S), P.C.ec 10 S P.C.N : ℕ) : ℝ) := by
    have : 2 ^ P.n ≤ 1 + (P.C.Ycnt 10 (P.Iset i) + ∑ j ∈ P.C.Fset 10 \ P.Iset i,
        ∑ S ∈ (P.C.Fset 10).powerset.filter (fun S => j ∈ S), P.C.ec 10 S P.C.N) := by omega
    have : ((2 ^ P.n : ℕ) : ℝ) ≤ 1 + ((P.C.Ycnt 10 (P.Iset i) : ℕ) : ℝ) +
        ((∑ j ∈ P.C.Fset 10 \ P.Iset i,
          ∑ S ∈ (P.C.Fset 10).powerset.filter (fun S => j ∈ S), P.C.ec 10 S P.C.N : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 2 ^ P.n ≤ 1 + P.C.Ycnt 10 (P.Iset i) + ∑ j ∈ P.C.Fset 10 \ P.Iset i,
        ∑ S ∈ (P.C.Fset 10).powerset.filter (fun S => j ∈ S), P.C.ec 10 S P.C.N)
    push_cast at this ⊢
    linarith
  calc (((2 ^ P.n : ℕ) : ℝ) - P.C.Ycnt 10 (P.Iset i)) / 2 ^ P.n
      ≤ (1 + ∑ j ∈ P.C.Fset 10 \ P.Iset i,
        ((∑ S ∈ (P.C.Fset 10).powerset.filter (fun S => j ∈ S), P.C.ec 10 S P.C.N : ℕ) : ℝ)) /
          2 ^ P.n := div_le_div_of_nonneg_right h1r h2n.le
    _ = (1 / 2 : ℝ) ^ P.n + ∑ j ∈ P.C.Fset 10 \ P.Iset i,
        ((∑ S ∈ (P.C.Fset 10).powerset.filter (fun S => j ∈ S), P.C.ec 10 S P.C.N : ℕ) : ℝ) /
          2 ^ P.n := by rw [add_div, Finset.sum_div, one_div_pow, one_div]
    _ ≤ _ := add_le_add le_rfl (Finset.sum_le_sum hT)

end Scholz.Setting
