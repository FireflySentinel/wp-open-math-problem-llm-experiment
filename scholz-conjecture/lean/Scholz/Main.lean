module

public import Scholz.S1.Upper
public import Scholz.S1.ToChain
public import Scholz.S2_4.Sec4Path
public import Scholz.S5_8.ToInput912

@[expose] public section

/-!
# 主定理：Scholz 猜想不成立

第 1 节给出 ℓ(n) ≤ c + K；第 2–12 节给出 `Scholz.LowerBound`，即任何以 2ⁿ−1 结尾的
加法链步数都大于 n − 1 + c + K。两者合起来，ℓ(2ⁿ−1) > n − 1 + c + K ≥ n − 1 + ℓ(n)。
-/

namespace Scholz

theorem two_pow_c_le_n : 2 ^ c ≤ n := Nat.le_add_right _ _

theorem n_pos : 0 < n := lt_of_lt_of_le (Nat.two_pow_pos c) two_pow_c_le_n

/-- 由第 2–12 节的结论得到 ℓ(2ⁿ−1) > n − 1 + ℓ(n)。 -/
theorem counterexample_of_lowerBound (hLB : LowerBound) :
    n - 1 + additionChainLength n < additionChainLength (2 ^ n - 1) := by
  have hY : 0 < 2 ^ n - 1 := by
    have : 2 ≤ 2 ^ n := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) n_pos
    omega
  obtain ⟨ch, hch, hlast, hlen⟩ := exists_chain_length_eq (2 ^ n - 1) hY
  have h1 := hLB ch hch hlast
  have h2 := additionChainLength_n_le
  omega

/-- 由第 2–12 节的结论得到 Scholz 猜想（formal-conjectures 的陈述）不成立。 -/
theorem not_scholz_of_lowerBound (hLB : LowerBound) :
    ¬ ∀ (N : ℕ), 0 < N → additionChainLength (2 ^ N - 1) ≤ N - 1 + additionChainLength N := by
  intro h
  have := h n n_pos
  have := counterexample_of_lowerBound hLB
  omega

/-- 第 2–12 节总装：任何以 2ⁿ−1 结尾的加法链步数都大于 n − 1 + c + K。 -/
theorem lowerBound : LowerBound := by
  intro ch hch hlast
  by_contra hle
  push Not at hle
  obtain ⟨C, hCN, hCa, _⟩ := exists_chain_of_list ch hch hlast
  let P : Setting :=
    { C := C
      n := n
      c := c
      K := K
      hY := hCa
      hN := by omega
      hn := two_pow_c_lt_n
      hK := two_pow_20_le_K }
  obtain ⟨LS⟩ := P.exists_LongStr rfl rfl rfl
  obtain ⟨S5⟩ := LS.exists_Sec5Out rfl rfl rfl
  let PD := LS.mkPathData rfl rfl S5
  have hA1R : |LS.toTruncData.val (LS.toTruncData.A 1)| + 1 ≤ (PD.Rr : ℤ) := by
    have hv : LS.toTruncData.val (LS.toTruncData.A 1) = (LS.Ai 1 : ℤ) :=
      LS.symVal_ASym le_rfl (by have := LS.hr_pos; omega)
    rw [hv, abs_of_nonneg (Int.natCast_nonneg _)]
    have h1 : LS.Ai 1 < LS.Rs 1 := by
      rw [LS.Rs_succ 0, LS.Rs_zero]; exact LS.hAi1_lt
    have h2 : LS.Rs 1 < LS.Rs 3 := LS.Rs_lt (by norm_num)
    have h3 : LS.Ai 1 + 1 ≤ LS.Rs 3 := by omega
    exact_mod_cast h3
  have hA1 : 0 < LS.toTruncData.val (LS.toTruncData.A 1) :=
    LS.toTruncData.A_pos 1 le_rfl (by have := LS.hr_pos; omega)
  exact S58.TruncData.false_of_PathData PD S5.H S5.Bd hA1R hA1 S5.hi02
    S5.V S5.hrc S5.hcol_card S5.hColHyp

/-- 无条件反例：ℓ(2ⁿ−1) > n − 1 + ℓ(n)。 -/
theorem counterexample : n - 1 + additionChainLength n < additionChainLength (2 ^ n - 1) :=
  counterexample_of_lowerBound lowerBound

/-- 无条件否定 Scholz 猜想（与 formal-conjectures 陈述一致）。 -/
theorem not_scholz :
    ¬ ∀ (N : ℕ), 0 < N → additionChainLength (2 ^ N - 1) ≤ N - 1 + additionChainLength N :=
  not_scholz_of_lowerBound lowerBound

end Scholz
