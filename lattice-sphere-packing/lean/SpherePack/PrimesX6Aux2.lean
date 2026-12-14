import SpherePack.ParamsX
import SpherePack.PrimesLine

/-!
# Combinatorics for §6 of the proof with explicit constants

* `r₀ ≥ R_n u_{[n]}`;
* the dimension count `C_n = ∑_I u_I ∏_{j ∉ I} A_j'` (upper bound with weights).
-/

open Finset Real
noncomputable section
namespace SpherePack
namespace X
namespace PrimesX6Aux

variable (c : Config)

lemma card_trivSet_fiber (T : Finset (Fin c.n)) :
    (((univ : Finset c.Comp).filter (fun i => c.trivSet i = T)).card : ℝ) =
      ∏ j ∈ univ \ T, (Fintype.card (Line (c.p j) (c.k j)) : ℝ) := by
  classical
  have hset : (univ : Finset c.Comp).filter (fun i => c.trivSet i = T) =
      Fintype.piFinset (fun j => if j ∈ T then ({none} : Finset (Option (Line (c.p j) (c.k j))))
        else (univ : Finset (Line (c.p j) (c.k j))).map Function.Embedding.some) := by
    ext i
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
    constructor
    · intro h j
      by_cases hj : j ∈ T
      · rw [if_pos hj, mem_singleton]
        rw [← h] at hj; simpa [Config.trivSet] using hj
      · rw [if_neg hj, mem_map]
        have : i j ≠ none := by
          intro hn; apply hj; rw [← h]; simp [Config.trivSet, hn]
        obtain ⟨a, ha⟩ := Option.ne_none_iff_exists.1 this
        exact ⟨a, mem_univ _, ha⟩
    · intro h
      ext j
      simp only [Config.trivSet, mem_filter, mem_univ, true_and]
      have hj := h j
      by_cases hjT : j ∈ T
      · rw [if_pos hjT, mem_singleton] at hj; simp [hj, hjT]
      · rw [if_neg hjT, mem_map] at hj
        obtain ⟨a, _, ha⟩ := hj
        simp [← ha, hjT]
  rw [hset, Fintype.card_piFinset]
  push_cast
  rw [← prod_sdiff (subset_univ T)]
  have h1 : ∏ j ∈ T, ((if j ∈ T then ({none} : Finset (Option (Line (c.p j) (c.k j))))
        else (univ : Finset (Line (c.p j) (c.k j))).map Function.Embedding.some).card : ℝ) = 1 := by
    apply prod_eq_one; intro j hj; rw [if_pos hj]; simp
  rw [h1, mul_one]
  apply prod_congr rfl; intro j hj
  rw [if_neg (mem_sdiff.1 hj).2]; simp

/-- `∑_i a_i g(I(i)) = ∑_T g(T) ∏_{j ∉ T} (p_j^{k_j} - 1)` -/
theorem sum_adim_mul (g : Finset (Fin c.n) → ℝ) :
    ∑ i : c.Comp, (c.adim i : ℝ) * g (c.trivSet i) =
      ∑ T : Finset (Fin c.n), g T * ∏ j ∈ univ \ T, (((c.p j : ℝ)) ^ (c.k j) - 1) := by
  classical
  rw [← Finset.sum_fiberwise univ c.trivSet]
  apply sum_congr rfl; intro T _
  have hconst : ∀ i ∈ (univ : Finset c.Comp).filter (fun i => c.trivSet i = T),
      (c.adim i : ℝ) * g (c.trivSet i) = (∏ j ∈ univ \ T, ((c.p j : ℝ) - 1)) * g T := by
    intro i hi
    have hT := (mem_filter.1 hi).2
    rw [hT]
    congr 1
    unfold Config.adim
    have hs : (univ : Finset (Fin c.n)).filter (fun j => i j ≠ none) = univ \ T := by
      ext j; rw [← hT]; simp [Config.trivSet]
    rw [hs]; push_cast
    apply prod_congr rfl; intro j _
    rw [Nat.cast_sub (c.prime j).one_lt.le]; simp
  rw [sum_congr rfl hconst, sum_const, nsmul_eq_mul, card_trivSet_fiber]
  rw [← mul_assoc, ← prod_mul_distrib, mul_comm]
  congr 1
  apply prod_congr rfl; intro j _
  exact PrimesAux.card_line_mul (c.p j) (c.k j)

namespace PXc
variable (Pm : PX)

lemma Aj_ge_one (j : Fin Pm.c.n) : 1 ≤ Pm.Aj j := by
  unfold PX.Aj
  have hp : (3 : ℝ) ≤ Pm.c.p j := by
    have h2 := (Pm.c.prime j).two_le
    have h3 : 3 ≤ Pm.c.p j := by
      rcases Nat.lt_or_ge (Pm.c.p j) 3 with h | h
      · exfalso; exact Pm.c.odd j (by omega)
      · exact h
    exact_mod_cast h3
  have hk := Pm.c.one_le_k j
  have : (3 : ℝ) ≤ (Pm.c.p j : ℝ) ^ (Pm.c.k j) := by
    calc (3 : ℝ) ≤ (Pm.c.p j : ℝ) ^ 1 := by simpa using hp
      _ ≤ _ := pow_le_pow_right₀ (by linarith) hk
  linarith

/-- `r₀ ≥ R_n u_{[n]}` -/
lemma mult_allTriv_ge (hn : 1 ≤ Pm.c.n) :
    (Pm.R Pm.c.n : ℝ) * Pm.u univ ≤ Pm.mult Pm.c.allTriv := by
  unfold PX.mult
  have hterm : (if Pm.c.TrivFrom Pm.c.n Pm.c.allTriv then Pm.R Pm.c.n * Pm.u (Finset.univ.filter
      (fun j : Fin Pm.c.n => j.val < Pm.c.n ∧ Pm.c.allTriv j = none)) else 0) =
      Pm.R Pm.c.n * Pm.u univ := by
    have h1 : Pm.c.TrivFrom Pm.c.n Pm.c.allTriv := fun j _ => rfl
    have h2 : (Finset.univ.filter (fun j : Fin Pm.c.n => j.val < Pm.c.n ∧ Pm.c.allTriv j = none)) =
        univ := by
      ext j; simp only [mem_filter, mem_univ, true_and, iff_true]; exact ⟨j.2, rfl⟩
    rw [if_pos h1, h2]
  have hmem : Pm.c.n ∈ Finset.Icc 1 Pm.c.n := Finset.mem_Icc.2 ⟨hn, le_rfl⟩
  have := Finset.single_le_sum (f := fun b => if Pm.c.TrivFrom b Pm.c.allTriv then Pm.R b *
      Pm.u (Finset.univ.filter (fun j : Fin Pm.c.n => j.val < b ∧ Pm.c.allTriv j = none)) else 0)
    (fun _ _ => Nat.zero_le _) hmem
  rw [hterm] at this
  exact_mod_cast le_add_right this

lemma u_univ (hn : 2 ≤ Pm.c.n) :
    Pm.u univ = Pm.U * ⌊Real.exp (-Pm.F Pm.c.n * Pm.L) * ∏ j, Pm.Aj j⌋₊ := by
  unfold PX.u
  rw [if_neg (by rw [card_univ, Fintype.card_fin]; omega), card_univ, Fintype.card_fin]

/-- the weight of `u_I/(U ∏_{j∈I} A_j')` -/
def wt (l : ℕ) : ℝ := if l ≤ 1 then 1 else Real.exp (-Pm.F l * Pm.L)

lemma u_le (hF : ∀ l, l ≤ Pm.c.n → 0 ≤ Pm.F l) (hL : 0 ≤ Pm.L) (I : Finset (Fin Pm.c.n)) :
    (Pm.u I : ℝ) ≤ Pm.U * (wt Pm I.card * ∏ j ∈ I, Pm.Aj j) := by
  unfold PX.u wt
  have hA : 1 ≤ ∏ j ∈ I, Pm.Aj j := one_le_prod₀ (fun j _ => Aj_ge_one Pm j)
  split_ifs with h
  · push_cast; rw [one_mul]
    have : (0 : ℝ) ≤ Pm.U := Nat.cast_nonneg _
    nlinarith
  · push_cast
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    apply Nat.floor_le
    have := hF I.card (by simpa using Finset.card_le_univ I)
    have : 0 ≤ Real.exp (-Pm.F I.card * Pm.L) := (Real.exp_pos _).le
    have : 0 ≤ ∏ j ∈ I, Pm.Aj j := le_trans zero_le_one hA
    positivity

/-- `C_n ≤ U ∏_j A_j' ∑_T wt(|T|)` -/
theorem Cb_le (hF : ∀ l, l ≤ Pm.c.n → 0 ≤ Pm.F l) (hL : 0 ≤ Pm.L) :
    (Pm.Cb Pm.c.n le_rfl : ℝ) ≤
      Pm.U * (∏ j, Pm.Aj j) * ∑ T : Finset (Fin Pm.c.n), wt Pm T.card := by
  classical
  let c' := Pm.c.pre Pm.c.n le_rfl
  unfold PX.Cb PX.multPre Config.dS
  push_cast
  -- the prefix of full length is the configuration itself
  have hcast : ∀ j : Fin c'.n, (Fin.castLE (le_refl Pm.c.n) j : Fin Pm.c.n) = j := fun j => rfl
  have hA' : ∀ j : Fin c'.n, Pm.Aj (Fin.castLE (le_refl Pm.c.n) j) =
      ((c'.p j : ℝ)) ^ (c'.k j) - 1 := fun j => rfl
  have h1 : ∀ i : c'.Comp, (c'.adim i : ℝ) * (Pm.u (Pm.c.trivFull Pm.c.n le_rfl i) : ℝ) ≤
      Pm.U * ((c'.adim i : ℝ) * (wt Pm (c'.trivSet i).card *
        ∏ j ∈ c'.trivSet i, (((c'.p j : ℝ)) ^ (c'.k j) - 1))) := by
    intro i
    have := u_le Pm hF hL (Pm.c.trivFull Pm.c.n le_rfl i)
    have hcard : (Pm.c.trivFull Pm.c.n le_rfl i).card = (c'.trivSet i).card := by
      unfold Config.trivFull; exact Finset.card_map _
    have hprod : ∏ j ∈ Pm.c.trivFull Pm.c.n le_rfl i, Pm.Aj j =
        ∏ j ∈ c'.trivSet i, (((c'.p j : ℝ)) ^ (c'.k j) - 1) := by
      unfold Config.trivFull; exact Finset.prod_map _ _ _
    rw [hcard, hprod] at this
    have ha : (0 : ℝ) ≤ c'.adim i := Nat.cast_nonneg _
    calc (c'.adim i : ℝ) * (Pm.u (Pm.c.trivFull Pm.c.n le_rfl i) : ℝ)
        ≤ (c'.adim i : ℝ) * (Pm.U * (wt Pm (c'.trivSet i).card *
            ∏ j ∈ c'.trivSet i, (((c'.p j : ℝ)) ^ (c'.k j) - 1))) := by gcongr
      _ = _ := by ring
  calc ∑ i : c'.Comp, (c'.adim i : ℝ) * (Pm.u (Pm.c.trivFull Pm.c.n le_rfl i) : ℝ)
      ≤ ∑ i : c'.Comp, Pm.U * ((c'.adim i : ℝ) * (wt Pm (c'.trivSet i).card *
          ∏ j ∈ c'.trivSet i, (((c'.p j : ℝ)) ^ (c'.k j) - 1))) := sum_le_sum fun i _ => h1 i
    _ = Pm.U * ∑ T : Finset (Fin c'.n), (wt Pm T.card *
          ∏ j ∈ T, (((c'.p j : ℝ)) ^ (c'.k j) - 1)) * ∏ j ∈ univ \ T, (((c'.p j : ℝ)) ^ (c'.k j) - 1) := by
        rw [← mul_sum, sum_adim_mul c' (fun T => wt Pm T.card *
          ∏ j ∈ T, (((c'.p j : ℝ)) ^ (c'.k j) - 1))]
    _ = Pm.U * ∑ T : Finset (Fin c'.n), wt Pm T.card * ∏ j, (((c'.p j : ℝ)) ^ (c'.k j) - 1) := by
        congr 1; apply sum_congr rfl; intro T _
        rw [mul_assoc, mul_comm (∏ j ∈ T, _), prod_sdiff (subset_univ T)]
    _ = _ := by
        rw [← sum_mul, mul_comm (∑ T : Finset (Fin c'.n), wt Pm T.card), ← mul_assoc]
        rfl

/-- `∑_T wt(|T|) = ∑_l C(n,l) wt(l)` -/
lemma sum_wt (Pm : PX) :
    ∑ T : Finset (Fin Pm.c.n), wt Pm T.card =
      ∑ l ∈ range (Pm.c.n + 1), (Pm.c.n.choose l : ℝ) * wt Pm l := by
  have := Finset.sum_powerset_apply_card (f := fun l => wt Pm l) (x := (univ : Finset (Fin Pm.c.n)))
  rw [powerset_univ, card_univ, Fintype.card_fin] at this
  rw [this]
  simp [nsmul_eq_mul]

/-- if `F_l L ≥ l (log n + 1)` for `l ≥ 2`, then `∑_T wt(|T|) ≤ 2n + 4` -/
lemma sum_wt_le (Pm : PX) (hn : 1 ≤ Pm.c.n)
    (hF : ∀ l, 2 ≤ l → l ≤ Pm.c.n → (l : ℝ) * (Real.log Pm.c.n + 1) ≤ Pm.F l * Pm.L) :
    ∑ T : Finset (Fin Pm.c.n), wt Pm T.card ≤ 2 * Pm.c.n + 4 := by
  rw [sum_wt]
  have hnpos : (0 : ℝ) < Pm.c.n := by exact_mod_cast hn
  have hterm : ∀ l ∈ range (Pm.c.n + 1), (Pm.c.n.choose l : ℝ) * wt Pm l ≤
      (if l ≤ 1 then (Pm.c.n : ℝ) + 1 else 0) + Real.exp (-1) ^ l := by
    intro l hl
    have hl' : l ≤ Pm.c.n := by simpa [Nat.lt_succ_iff] using mem_range.1 hl
    have hq : 0 ≤ Real.exp (-1) ^ l := by positivity
    unfold wt
    split_ifs with h
    · interval_cases l
      · simp; linarith
      · simp; linarith
    · have h2 : 2 ≤ l := by omega
      have hch : (Pm.c.n.choose l : ℝ) ≤ (Pm.c.n : ℝ) ^ l := by
        exact_mod_cast Nat.choose_le_pow Pm.c.n l
      have hexp : Real.exp (-Pm.F l * Pm.L) ≤ Real.exp (-((l : ℝ) * (Real.log Pm.c.n + 1))) := by
        apply Real.exp_le_exp.2; have := hF l h2 hl'; linarith
      have e : Real.exp (-((l : ℝ) * (Real.log Pm.c.n + 1))) = ((Pm.c.n : ℝ) ^ l)⁻¹ *
          Real.exp (-1) ^ l := by
        rw [show -((l : ℝ) * (Real.log Pm.c.n + 1)) = -(l * Real.log Pm.c.n) + l * (-1) by ring,
          Real.exp_add, Real.exp_neg (l * Real.log Pm.c.n), ← Real.log_pow,
          Real.exp_log (by positivity), Real.exp_nat_mul]
      simp only [zero_add]
      calc (Pm.c.n.choose l : ℝ) * Real.exp (-Pm.F l * Pm.L)
          ≤ (Pm.c.n : ℝ) ^ l * (((Pm.c.n : ℝ) ^ l)⁻¹ * Real.exp (-1) ^ l) := by
            rw [← e]; gcongr
        _ = Real.exp (-1) ^ l := by field_simp
  have hq0 : 0 ≤ Real.exp (-1) := (Real.exp_pos _).le
  have hq1 : Real.exp (-1) < 1 := by
    rw [← Real.exp_zero]; exact Real.exp_lt_exp.2 (by norm_num)
  have hq2 : Real.exp (-1) ≤ 1 / 2 := by
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 1) (by norm_num)]
    have := Real.exp_one_gt_d9; norm_num; linarith
  calc ∑ l ∈ range (Pm.c.n + 1), (Pm.c.n.choose l : ℝ) * wt Pm l
      ≤ ∑ l ∈ range (Pm.c.n + 1), ((if l ≤ 1 then (Pm.c.n : ℝ) + 1 else 0) + Real.exp (-1) ^ l) :=
        sum_le_sum hterm
    _ = (∑ l ∈ range (Pm.c.n + 1), (if l ≤ 1 then (Pm.c.n : ℝ) + 1 else 0)) +
          ∑ l ∈ range (Pm.c.n + 1), Real.exp (-1) ^ l := sum_add_distrib
    _ ≤ 2 * ((Pm.c.n : ℝ) + 1) + 2 := by
        have hA : ∑ l ∈ range (Pm.c.n + 1), (if l ≤ 1 then (Pm.c.n : ℝ) + 1 else 0) =
            2 * ((Pm.c.n : ℝ) + 1) := by
          rw [← sum_filter, show (range (Pm.c.n + 1)).filter (fun l => l ≤ 1) = range 2 by
            ext l; simp; omega]
          simp; ring
        have hC : ∑ l ∈ range (Pm.c.n + 1), Real.exp (-1) ^ l ≤ 2 := by
          have := geom_sum_Ico_le_of_lt_one (m := 0) (n := Pm.c.n + 1) hq0 hq1
          rw [Finset.range_eq_Ico]
          calc _ ≤ Real.exp (-1) ^ 0 / (1 - Real.exp (-1)) := this
            _ ≤ 2 := by rw [pow_zero, div_le_iff₀ (by linarith)]; linarith
        rw [hA]; linarith
    _ = 2 * Pm.c.n + 4 := by ring

end PXc
end PrimesX6Aux
end X
end SpherePack
