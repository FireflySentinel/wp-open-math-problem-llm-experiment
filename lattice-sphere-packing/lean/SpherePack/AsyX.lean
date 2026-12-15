import SpherePack.ParamsX
import SpherePack.AsyXAux
import SpherePack.AsyXPar
import SpherePack.AsyReal

/-!
# The decomposition of the proof of Lemma 8.2, the criterion (1.1) and the bound (2.2): as `Asy.lean` with `Q = e^D` in place of `P^k`.
-/

open Module Real
noncomputable section
namespace SpherePack
namespace X
namespace PX

set_option maxHeartbeats 4000000 in
open SpherePack.AsyAux SpherePack.X.AsyXAux in
theorem proper_sum_le : ∀ c₀ eps₀ CXmax : ℝ, 0 < c₀ → 0 < eps₀ → ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d →
    ∀ Pm : PX, Pm.Good d → eps₀ ≤ Pm.eps → Pm.CX ≤ CXmax →
    finrank ℝ (Pm.c.V Pm.mult) = d → (∀ I, 1 ≤ Pm.u I) →
    ∀ H : (b : ℕ) → (hb : b ≤ Pm.c.n) → Finset (Pm.c.pre b hb).Comp → ℝ,
    (∀ (b : ℕ) (hb : b ≤ Pm.c.n), 1 ≤ b → ∀ S : Finset (Pm.c.pre b hb).Comp,
      ((Pm.c.pre b hb).dS (Pm.multPre b hb) S : ℝ) *
          Real.log (Pm.Cb b hb / (Pm.c.pre b hb).dS (Pm.multPre b hb) S) +
        c₀ * Pm.L / Pm.Q * min ((Pm.c.pre b hb).dS (Pm.multPre b hb) S : ℝ)
          (Pm.Cb b hb - (Pm.c.pre b hb).dS (Pm.multPre b hb) S) ≤
      H b hb S) →
    ∑ S ∈ Finset.univ.filter (fun S : Finset Pm.c.Comp => S.Nonempty ∧ S ≠ Finset.univ),
        vball (Pm.c.dS Pm.mult S) /
          (((d : ℝ) * vball d) ^ ((Pm.c.dS Pm.mult S : ℝ) / d) *
            Real.exp ((∑ b ∈ (Finset.Icc 1 Pm.c.n).attach,
              (Pm.R b : ℝ) * H b (Finset.mem_Icc.mp b.2).2
                (Pm.c.secPre b (Finset.mem_Icc.mp b.2).2 S)) / 2))
      ≤ 1 / (8 * (d : ℝ) ^ 2) := by
  intro c₀ eps₀ CXmax hc₀ heps₀
  obtain ⟨T₀, hT₀1, hpar⟩ := params CXmax
  obtain ⟨d₁, hufacts⟩ := u_facts eps₀ CXmax heps₀
  obtain ⟨Tm, hTm⟩ : ∃ Tm : ℝ, Tm = max T₀ (3 + 132 / c₀) := ⟨_, rfl⟩
  refine ⟨max d₁ ⌈Real.exp Tm⌉₊, ?_⟩
  intro d hd Pm hgood heps hCX _ hu1 H hH
  have hd₁ : d₁ ≤ d := le_trans (le_max_left _ _) hd
  have hexp : Real.exp Tm ≤ d :=
    le_trans (Nat.le_ceil _) (by exact_mod_cast le_trans (le_max_right _ _) hd)
  have hT : Pm.T = Real.log d := hgood.1
  have hd0 : (0 : ℝ) < d := lt_of_lt_of_le (Real.exp_pos _) hexp
  have hTge : Tm ≤ Pm.T := by
    rw [hT, ← Real.log_exp Tm]; exact Real.log_le_log (Real.exp_pos _) hexp
  have hTT₀ : T₀ ≤ Pm.T := le_trans (by rw [hTm]; exact le_max_left _ _) hTge
  have hTc : 3 + 132 / c₀ ≤ Pm.T := le_trans (by rw [hTm]; exact le_max_right _ _) hTge
  have hT1 : 1 ≤ Pm.T := le_trans hT₀1 hTT₀
  have hT0 : 0 < Pm.T := by linarith
  have hT3 : 3 ≤ Pm.T := by have : 0 < 132 / c₀ := by positivity
                            linarith
  have hTm0 : (0 : ℝ) ≤ Tm := by rw [hTm]; exact le_trans (by linarith) (le_max_left _ _)
  have hd1 : (1 : ℝ) ≤ d := le_trans (Real.one_le_exp hTm0) hexp
  have hdpos : 0 < d := by exact_mod_cast hd0
  obtain ⟨hL12, hn, hM, hUQ, hQ4, hp2, hE0⟩ := hpar d Pm hgood hCX hTT₀
  obtain ⟨hk2, hmono, hubd⟩ := hufacts d hd₁ Pm hgood heps hCX (by linarith) hE0
  obtain ⟨-, -, -, -, hn1, -, -, -, -, hdec, hRn, hRsum⟩ := hgood
  have hU1 : 1 ≤ Pm.U := by
    have h := hu1 ∅
    have e : Pm.u ∅ = Pm.U := by simp [PX.u]
    rwa [e] at h
  have hU1R : (1 : ℝ) ≤ Pm.U := by exact_mod_cast hU1
  have hQ0 : 0 < Pm.Q := Real.exp_pos _
  have hQ1 : 1 ≤ Pm.Q := le_trans (one_le_pow₀ hT1) hQ4
  have hL1 : 1 ≤ Pm.L := by linarith
  -- C_n
  obtain ⟨Cn, hCnDef⟩ : ∃ Cn : ℕ, Cn = ∑ i, Dw Pm.c Pm.u Pm.c.n i := ⟨_, rfl⟩
  have hDn1 : ∀ i, 1 ≤ Dw Pm.c Pm.u Pm.c.n i := one_le_Dw_n Pm.c Pm.u hu1
  have hCn1 : 1 ≤ Cn := by
    rw [hCnDef]
    exact le_trans (hDn1 Pm.c.allTriv)
      (Finset.single_le_sum (fun i _ => Nat.zero_le _) (Finset.mem_univ _))
  have hN : Fintype.card Pm.c.Comp ≤ Cn := by
    rw [hCnDef]
    calc Fintype.card Pm.c.Comp = ∑ _i : Pm.c.Comp, 1 := by simp
      _ ≤ _ := Finset.sum_le_sum fun i _ => hDn1 i
  have hMpos : (0 : ℝ) < Pm.c.M := by
    unfold Config.M
    exact_mod_cast Finset.prod_pos fun j _ => pow_pos (Pm.c.prime j).pos _
  have hCnM : (Cn : ℝ) ≤ 3 * Pm.U * Pm.c.M := by
    have h1 := sum_Dw_n_le Pm.c Pm.u (Pm.U : ℝ) (fun j => (Pm.c.p j : ℝ) ^ (Pm.c.k j - 2))
      (Nat.cast_nonneg _) (fun j => pow_nonneg (Nat.cast_nonneg _) _) hubd
    have hfac : ∀ j, (Pm.c.p j : ℝ) ^ (Pm.c.k j - 2) + (Pm.c.p j : ℝ) ^ Pm.c.k j ≤
        (Pm.c.p j : ℝ) ^ Pm.c.k j * (1 + 1 / Pm.T) := by
      intro j
      have e : (Pm.c.p j : ℝ) ^ (Pm.c.k j - 2) * (Pm.c.p j : ℝ) ^ 2 = (Pm.c.p j : ℝ) ^ Pm.c.k j := by
        rw [← pow_add, Nat.sub_add_cancel (hk2 j)]
      have h0 : (0 : ℝ) ≤ (Pm.c.p j : ℝ) ^ (Pm.c.k j - 2) := pow_nonneg (Nat.cast_nonneg _) _
      have hle : (Pm.c.p j : ℝ) ^ (Pm.c.k j - 2) ≤ (Pm.c.p j : ℝ) ^ Pm.c.k j / Pm.T := by
        rw [le_div_iff₀ hT0, ← e]
        exact mul_le_mul_of_nonneg_left (hp2 j) h0
      calc _ ≤ (Pm.c.p j : ℝ) ^ Pm.c.k j / Pm.T + (Pm.c.p j : ℝ) ^ Pm.c.k j := by linarith
        _ = _ := by ring
    have h2 : ∏ j, ((Pm.c.p j : ℝ) ^ (Pm.c.k j - 2) + (Pm.c.p j : ℝ) ^ Pm.c.k j) ≤
        Pm.c.M * (1 + 1 / Pm.T) ^ Pm.c.n := by
      calc ∏ j, ((Pm.c.p j : ℝ) ^ (Pm.c.k j - 2) + (Pm.c.p j : ℝ) ^ Pm.c.k j) ≤
            ∏ j, ((Pm.c.p j : ℝ) ^ Pm.c.k j * (1 + 1 / Pm.T)) :=
            Finset.prod_le_prod₀ (fun j _ => by positivity) (fun j _ => hfac j)
        _ = Pm.c.M * (1 + 1 / Pm.T) ^ Pm.c.n := by
            rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
            simp [Config.M]
    have h3 : (1 + 1 / Pm.T) ^ Pm.c.n ≤ 3 := by
      have hnT : (Pm.c.n : ℝ) * (1 / Pm.T) ≤ 1 := by
        rw [mul_one_div, div_le_one hT0]; exact hn
      calc (1 + 1 / Pm.T) ^ Pm.c.n ≤ (Real.exp (1 / Pm.T)) ^ Pm.c.n :=
            pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (1 / Pm.T)]) _
        _ = Real.exp (Pm.c.n * (1 / Pm.T)) := (Real.exp_nat_mul _ _).symm
        _ ≤ Real.exp 1 := Real.exp_le_exp.mpr hnT
        _ ≤ 3 := by have := Real.exp_one_lt_d9; norm_num at this; linarith
    have hU0 : (0 : ℝ) ≤ Pm.U := Nat.cast_nonneg _
    rw [hCnDef]
    calc ((∑ i, Dw Pm.c Pm.u Pm.c.n i : ℕ) : ℝ) ≤
          Pm.U * ∏ j, ((Pm.c.p j : ℝ) ^ (Pm.c.k j - 2) + (Pm.c.p j : ℝ) ^ Pm.c.k j) := h1
      _ ≤ Pm.U * (Pm.c.M * (1 + 1 / Pm.T) ^ Pm.c.n) := mul_le_mul_of_nonneg_left h2 hU0
      _ ≤ Pm.U * (Pm.c.M * 3) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 hMpos.le) hU0
      _ = 3 * Pm.U * Pm.c.M := by ring
  -- the decomposition of d
  have hCb : ∀ b (hb : b ≤ Pm.c.n), Pm.Cb b hb = ∑ i, Dw Pm.c Pm.u b i :=
    fun b hb => dimL_eq Pm.c Pm.u b hb
  have hdec' : d = ∑ b ∈ Finset.Icc 1 Pm.c.n, Pm.R b * ∑ i, Dw Pm.c Pm.u b i +
      (Pm.R0 * Pm.U + Pm.Rm1) := by
    have e : ∀ b ∈ (Finset.Icc 1 Pm.c.n).attach,
        Pm.R b * Pm.Cb b (Finset.mem_Icc.mp b.2).2 = Pm.R b * ∑ i, Dw Pm.c Pm.u b i :=
      fun b _ => by rw [hCb]
    rw [hdec, Finset.sum_congr rfl e,
      Finset.sum_attach (Finset.Icc 1 Pm.c.n) (fun b => Pm.R b * ∑ i, Dw Pm.c Pm.u b i)]
    ring
  obtain ⟨C, hC⟩ : ∃ C : ℕ → ℝ, C = fun b => ((∑ i, Dw Pm.c Pm.u b i : ℕ) : ℝ) := ⟨_, rfl⟩
  obtain ⟨E0, hE0'⟩ : ∃ E0 : ℝ, E0 = (Pm.R0 : ℝ) * Pm.U + Pm.Rm1 := ⟨_, rfl⟩
  have hdR : (d : ℝ) = ∑ b ∈ Finset.Icc 1 Pm.c.n, (Pm.R b : ℝ) * C b + E0 := by
    rw [hC, hE0']
    beta_reduce
    exact_mod_cast hdec'
  have hn_mem : Pm.c.n ∈ Finset.Icc 1 Pm.c.n := Finset.mem_Icc.mpr ⟨hn1, le_rfl⟩
  have hCbd : ∀ b ∈ Finset.Icc 1 Pm.c.n, 1 ≤ Pm.R b → (∑ i, Dw Pm.c Pm.u b i) ≤ d := by
    intro b hb hR
    rw [hdec']
    calc ∑ i, Dw Pm.c Pm.u b i ≤ Pm.R b * ∑ i, Dw Pm.c Pm.u b i := Nat.le_mul_of_pos_left _ hR
      _ ≤ ∑ b' ∈ Finset.Icc 1 Pm.c.n, Pm.R b' * ∑ i, Dw Pm.c Pm.u b' i :=
          Finset.single_le_sum (f := fun b' => Pm.R b' * ∑ i, Dw Pm.c Pm.u b' i)
            (fun _ _ => Nat.zero_le _) hb
      _ ≤ _ := Nat.le_add_right _ _
  -- R_n
  have hRnCn : d < (Pm.R Pm.c.n + 1) * Cn := by
    rw [hRn, hCb, ← hCnDef]
    have h1 := Nat.div_add_mod d Cn
    have h2 := Nat.mod_lt d (lt_of_lt_of_le Nat.zero_lt_one hCn1)
    calc d = Cn * (d / Cn) + d % Cn := h1.symm
      _ < Cn * (d / Cn) + Cn := Nat.add_lt_add_left h2 _
      _ = (d / Cn + 1) * Cn := by ring
  have hRnQ : Pm.Q ^ 10 ≤ ((Pm.R Pm.c.n : ℝ) + 1) * (3 * Pm.U) := by
    have h1 : (d : ℝ) < ((Pm.R Pm.c.n : ℝ) + 1) * (Cn : ℝ) := by exact_mod_cast hRnCn
    have h2 : ((Pm.R Pm.c.n : ℝ) + 1) * (Cn : ℝ) ≤
        ((Pm.R Pm.c.n : ℝ) + 1) * (3 * Pm.U * Pm.c.M) :=
      mul_le_mul_of_nonneg_left hCnM (by positivity)
    have h3 : Pm.Q ^ 10 * Pm.c.M ≤ ((Pm.R Pm.c.n : ℝ) + 1) * (3 * Pm.U) * Pm.c.M := by
      linarith [hM]
    exact le_of_mul_le_mul_right h3 hMpos
  have hRn2 : 2 ≤ Pm.R Pm.c.n := by
    have h3 : (3 : ℝ) ≤ (Pm.R Pm.c.n : ℝ) + 1 := by
      by_contra hcon
      rw [not_le] at hcon
      have h1 : Pm.Q ^ 10 ≤ 3 * (3 * Pm.Q ^ 2) := by
        have a := le_trans hRnQ (mul_le_mul_of_nonneg_right hcon.le (by positivity))
        have b : (3 : ℝ) * (3 * Pm.U) ≤ 3 * (3 * Pm.Q ^ 2) := by linarith
        linarith
      have h81 : (81 : ℝ) ≤ Pm.Q := le_trans (by nlinarith [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 3) hT3 4]) hQ4
      have h8 : Pm.Q ≤ Pm.Q ^ 8 := le_self_pow₀ hQ1 (by norm_num)
      have hq2 : (0 : ℝ) ≤ Pm.Q ^ 2 := by positivity
      have a1 := mul_le_mul_of_nonneg_right h8 hq2
      have a2 := mul_le_mul_of_nonneg_right h81 hq2
      have e : Pm.Q ^ 8 * Pm.Q ^ 2 = Pm.Q ^ 10 := by ring
      nlinarith
    have : (2 : ℝ) ≤ Pm.R Pm.c.n := by linarith
    exact_mod_cast this
  have hRn1 : 1 ≤ Pm.R Pm.c.n := by omega
  have hCnd : Cn ≤ d := by rw [hCnDef]; exact hCbd _ hn_mem hRn1
  -- the constant K
  obtain ⟨K, hKdef⟩ : ∃ K : ℝ, K = (∑ b ∈ Finset.Ico 1 Pm.c.n, (Pm.R b : ℝ)) + E0 := ⟨_, rfl⟩
  have hK : K ≤ Pm.U * (4 * Pm.c.n * Pm.Q + Pm.U) := by
    have hs0 : 0 ≤ ∑ b ∈ Finset.Ico 1 Pm.c.n, (Pm.R b : ℝ) :=
      Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
    have hR' : (∑ b ∈ Finset.Ico 1 Pm.c.n, (Pm.R b : ℝ)) + Pm.R0 + Pm.Rm1 ≤
        4 * Pm.c.n * Pm.Q + Pm.U := by
      have := hRsum; push_cast at this; exact this
    have h0 : (0 : ℝ) ≤ Pm.R0 := Nat.cast_nonneg _
    have h1 : (0 : ℝ) ≤ Pm.Rm1 := Nat.cast_nonneg _
    have a1 := mul_le_mul_of_nonneg_left hR' (by linarith : (0 : ℝ) ≤ Pm.U)
    have a2 := mul_nonneg (by linarith : (0 : ℝ) ≤ Pm.U - 1) hs0
    have a3 := mul_nonneg (by linarith : (0 : ℝ) ≤ Pm.U - 1) h1
    rw [hKdef, hE0']
    linarith
  have hnum := numericX c₀ Pm.T Pm.Q Pm.U Pm.L Pm.c.n (Pm.R Pm.c.n) K hc₀ hTc hT1 hQ4 hU1R hUQ hn
    (Nat.cast_nonneg _) hL1 (Nat.cast_nonneg _) hRnQ hK
  -- the section dimensions and q
  obtain ⟨x, hx⟩ : ∃ x : Finset Pm.c.Comp → ℕ → ℝ,
      x = fun S b => ((∑ i ∈ S, Dw Pm.c Pm.u b i : ℕ) : ℝ) := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q : Finset Pm.c.Comp → ℝ,
      q = fun S => min (x S Pm.c.n) (C Pm.c.n - x S Pm.c.n) := ⟨_, rfl⟩
  have hxC : ∀ S b, x S b ≤ C b := by
    intro S b; rw [hx, hC]; beta_reduce
    exact_mod_cast Finset.sum_le_sum_of_subset (Finset.subset_univ S)
  have hx0 : ∀ S b, 0 ≤ x S b := by intro S b; rw [hx]; exact Nat.cast_nonneg _
  have hxn : ∀ S b, x S b ≤ x S Pm.c.n := by
    intro S b; rw [hx]; beta_reduce
    exact_mod_cast Finset.sum_le_sum fun i _ => Dw_le Pm.c Pm.u hmono b i
  have hcompl : ∀ S b, C b - x S b = ((∑ i ∈ Sᶜ, Dw Pm.c Pm.u b i : ℕ) : ℝ) := by
    intro S b; rw [hx, hC]; simp only
    rw [← Finset.sum_compl_add_sum S (fun i => Dw Pm.c Pm.u b i)]
    push_cast; ring
  have hcomp : ∀ S b, C b - x S b ≤ C Pm.c.n - x S Pm.c.n := by
    intro S b; rw [hcompl, hcompl]
    exact_mod_cast Finset.sum_le_sum fun i _ => Dw_le Pm.c Pm.u hmono b i
  have hCnR : C Pm.c.n = Cn := by rw [hC, hCnDef]
  have hq1 : ∀ S : Finset Pm.c.Comp, S.Nonempty → S ≠ Finset.univ →
      min (S.card : ℝ) (Sᶜ.card : ℝ) ≤ q S := by
    intro S _ _
    rw [hq]; beta_reduce
    apply min_le_min
    · rw [hx]; beta_reduce
      exact_mod_cast (show S.card ≤ ∑ i ∈ S, Dw Pm.c Pm.u Pm.c.n i by
        rw [Finset.card_eq_sum_ones]; exact Finset.sum_le_sum fun i _ => hDn1 i)
    · rw [hcompl]
      exact_mod_cast (show Sᶜ.card ≤ ∑ i ∈ Sᶜ, Dw Pm.c Pm.u Pm.c.n i by
        rw [Finset.card_eq_sum_ones]; exact Finset.sum_le_sum fun i _ => hDn1 i)
  have hqge1 : ∀ S : Finset Pm.c.Comp, S.Nonempty → S ≠ Finset.univ → 1 ≤ q S := by
    intro S hne hnu
    refine le_trans (le_min ?_ ?_) (hq1 S hne hnu)
    · exact_mod_cast Nat.succ_le_of_lt hne.card_pos
    · have : Sᶜ.Nonempty := by
        rw [Finset.nonempty_iff_ne_empty, Ne, Finset.compl_eq_empty_iff]; exact hnu
      exact_mod_cast Nat.succ_le_of_lt this.card_pos
  -- one term
  have hterm : ∀ S ∈ Finset.univ.filter (fun S : Finset Pm.c.Comp => S.Nonempty ∧ S ≠ Finset.univ),
      vball (Pm.c.dS Pm.mult S) /
          (((d : ℝ) * vball d) ^ ((Pm.c.dS Pm.mult S : ℝ) / d) *
            Real.exp ((∑ b ∈ (Finset.Icc 1 Pm.c.n).attach,
              (Pm.R b : ℝ) * H b (Finset.mem_Icc.mp b.2).2
                (Pm.c.secPre b (Finset.mem_Icc.mp b.2).2 S)) / 2)) ≤
        Real.exp (-(3 * Pm.T + 4) * q S) := by
    intro S hS
    obtain ⟨hne, hnu⟩ := (Finset.mem_filter.mp hS).2
    have hqS := hqge1 S hne hnu
    have hlow : ∑ b ∈ Finset.Icc 1 Pm.c.n, (Pm.R b : ℝ) * (x S b * Real.log (C b / x S b) +
        c₀ * Pm.L / Pm.Q * min (x S b) (C b - x S b)) ≤
        ∑ b ∈ (Finset.Icc 1 Pm.c.n).attach, (Pm.R b : ℝ) * H b (Finset.mem_Icc.mp b.2).2
          (Pm.c.secPre b (Finset.mem_Icc.mp b.2).2 S) := by
      rw [← Finset.sum_attach (Finset.Icc 1 Pm.c.n) (fun b => (Pm.R b : ℝ) *
        (x S b * Real.log (C b / x S b) + c₀ * Pm.L / Pm.Q * min (x S b) (C b - x S b)))]
      refine Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      have h := hH b (Finset.mem_Icc.mp b.2).2 (Finset.mem_Icc.mp b.2).1
        (Pm.c.secPre b (Finset.mem_Icc.mp b.2).2 S)
      have hs : (Pm.c.pre b (Finset.mem_Icc.mp b.2).2).dS (Pm.multPre b (Finset.mem_Icc.mp b.2).2)
          (Pm.c.secPre b (Finset.mem_Icc.mp b.2).2 S) = ∑ i ∈ S, Dw Pm.c Pm.u b i :=
        secPre_dS Pm.c Pm.u b _ S
      rw [hs, hCb] at h
      rw [hx, hC]
      exact h
    generalize (∑ b ∈ (Finset.Icc 1 Pm.c.n).attach, (Pm.R b : ℝ) * H b (Finset.mem_Icc.mp b.2).2
        (Pm.c.secPre b (Finset.mem_Icc.mp b.2).2 S)) = Sg at hlow ⊢
    apply term_le_exp _ _ hdpos
    -- J = d_S
    have hJnat : Pm.c.dS Pm.mult S = ∑ b ∈ Finset.Icc 1 Pm.c.n, Pm.R b * ∑ i ∈ S, Dw Pm.c Pm.u b i +
        (if Pm.c.allTriv ∈ S then Pm.R0 * Pm.U + Pm.Rm1 else 0) :=
      dS_multGen Pm.c Pm.u Pm.R (Pm.R0 * Pm.U + Pm.Rm1) S
    have hxn1 : 1 ≤ ∑ i ∈ S, Dw Pm.c Pm.u Pm.c.n i := by
      obtain ⟨i, hi⟩ := hne
      exact le_trans (hDn1 i) (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hi)
    have hJ2 : 2 ≤ Pm.c.dS Pm.mult S := by
      rw [hJnat]
      calc 2 ≤ Pm.R Pm.c.n * ∑ i ∈ S, Dw Pm.c Pm.u Pm.c.n i := by nlinarith
        _ ≤ ∑ b ∈ Finset.Icc 1 Pm.c.n, Pm.R b * ∑ i ∈ S, Dw Pm.c Pm.u b i :=
            Finset.single_le_sum (f := fun b => Pm.R b * ∑ i ∈ S, Dw Pm.c Pm.u b i)
              (fun _ _ => Nat.zero_le _) hn_mem
        _ ≤ _ := Nat.le_add_right _ _
    have hJd : Pm.c.dS Pm.mult S ≤ d := by
      rw [hJnat, hdec']
      apply add_le_add
      · exact Finset.sum_le_sum fun b _ =>
          Nat.mul_le_mul_left _ (Finset.sum_le_sum_of_subset (Finset.subset_univ S))
      · split_ifs <;> simp
    obtain ⟨e, he⟩ : ∃ e : ℝ, e = if Pm.c.allTriv ∈ S then 1 else 0 := ⟨_, rfl⟩
    have hJR : ((Pm.c.dS Pm.mult S : ℕ) : ℝ) =
        ∑ b ∈ Finset.Icc 1 Pm.c.n, (Pm.R b : ℝ) * x S b + E0 * e := by
      rw [hJnat, hx, he, hE0']
      push_cast
      split_ifs <;> ring
    -- entropy comparison
    have hν : Zd d (x S Pm.c.n / C Pm.c.n) := by
      rw [hx, hC]
      exact zd_of_nat _ _ _ (Finset.sum_le_sum_of_subset (Finset.subset_univ S))
        (hCbd _ hn_mem hRn1) hdpos
    have hμ : Zd d ((Pm.c.dS Pm.mult S : ℝ) / d) := zd_of_nat _ _ _ hJd le_rfl hdpos
    have hy0 : Zd d e := by
      rw [he]
      split_ifs
      · exact ⟨by norm_num, le_rfl, Or.inr (by rw [div_le_one hd0]; exact hd1)⟩
      · exact ⟨le_rfl, by norm_num, Or.inl rfl⟩
    have hy : ∀ b ∈ Finset.Icc 1 Pm.c.n, (Pm.R b : ℝ) * C b = 0 ∨ Zd d (x S b / C b) := by
      intro b hb
      by_cases hR0 : Pm.R b = 0
      · left; simp [hR0]
      · right
        rw [hx, hC]
        exact zd_of_nat _ _ _ (Finset.sum_le_sum_of_subset (Finset.subset_univ S))
          (hCbd b hb (Nat.one_le_iff_ne_zero.mpr hR0)) hdpos
    have hCx : ∀ b, C b = 0 → x S b = 0 := fun b h0 =>
      le_antisymm (h0 ▸ hxC S b) (hx0 S b)
    have hμW : ((Pm.c.dS Pm.mult S : ℝ) / d) * (∑ b ∈ Finset.Icc 1 Pm.c.n, (Pm.R b : ℝ) * C b + E0) =
        ∑ b ∈ Finset.Icc 1 Pm.c.n, ((Pm.R b : ℝ) * C b) * (x S b / C b) + E0 * e := by
      rw [← hdR, div_mul_cancel₀ _ hd0.ne', hJR]
      congr 1
      refine Finset.sum_congr rfl fun b _ => ?_
      by_cases h0 : C b = 0
      · rw [hCx b h0, h0]; simp
      · field_simp
    have hC0 : ∀ b, 0 ≤ C b := fun b => by rw [hC]; exact Nat.cast_nonneg _
    have hent := entropy_cmp (Finset.Icc 1 Pm.c.n) (fun b => (Pm.R b : ℝ) * C b)
      (fun b => x S b / C b) E0 e (x S Pm.c.n / C Pm.c.n) ((Pm.c.dS Pm.mult S : ℝ) / d) d hd1
      (fun b _ => mul_nonneg (Nat.cast_nonneg _) (hC0 b)) (by rw [hE0']; positivity) hy hy0 hν hμ hμW
    have hφd : (∑ b ∈ Finset.Icc 1 Pm.c.n, (Pm.R b : ℝ) * C b + E0) *
        negMulLog ((Pm.c.dS Pm.mult S : ℝ) / d) =
        (Pm.c.dS Pm.mult S : ℝ) * Real.log (d / (Pm.c.dS Pm.mult S : ℝ)) := by
      rw [← hdR]; exact mul_negMulLog_div _ _ (fun h => absurd h hd0.ne')
    have hφb : ∑ b ∈ Finset.Icc 1 Pm.c.n, ((Pm.R b : ℝ) * C b) * negMulLog (x S b / C b) =
        ∑ b ∈ Finset.Icc 1 Pm.c.n, (Pm.R b : ℝ) * (x S b * Real.log (C b / x S b)) := by
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [mul_assoc, mul_negMulLog_div _ _ (hCx b)]
    have hφe : E0 * negMulLog e = 0 := by rw [he]; split_ifs <;> simp
    have hCnpos : 0 < C Pm.c.n := by rw [hCnR]; exact_mod_cast hCn1
    have habs : ∑ b ∈ Finset.Icc 1 Pm.c.n, ((Pm.R b : ℝ) * C b) *
          |x S b / C b - x S Pm.c.n / C Pm.c.n| + E0 * |e - x S Pm.c.n / C Pm.c.n| ≤ q S * K := by
      have hb_le : ∀ b ∈ Finset.Ico 1 Pm.c.n, ((Pm.R b : ℝ) * C b) *
          |x S b / C b - x S Pm.c.n / C Pm.c.n| ≤ Pm.R b * q S := by
        intro b _
        rw [mul_assoc]
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
        rw [hq]
        exact cmp_q _ _ _ _ (hx0 S b) (hxn S b) (hcomp S b) hCnpos (hxC S Pm.c.n) (hxC S b)
      rw [← Finset.Ico_insert_right hn1, Finset.sum_insert Finset.right_notMem_Ico, sub_self,
        abs_zero, mul_zero, zero_add]
      have h1 : ∑ b ∈ Finset.Ico 1 Pm.c.n, ((Pm.R b : ℝ) * C b) *
          |x S b / C b - x S Pm.c.n / C Pm.c.n| ≤ ∑ b ∈ Finset.Ico 1 Pm.c.n, (Pm.R b : ℝ) * q S :=
        Finset.sum_le_sum hb_le
      have h2 : |e - x S Pm.c.n / C Pm.c.n| ≤ 1 := by
        obtain ⟨a0, a1, -⟩ := hy0
        obtain ⟨b0, b1, -⟩ := hν
        rw [abs_le]; constructor <;> linarith
      have hE00 : 0 ≤ E0 := by rw [hE0']; positivity
      have h3 : E0 * |e - x S Pm.c.n / C Pm.c.n| ≤ E0 * q S :=
        mul_le_mul_of_nonneg_left (le_trans h2 hqS) hE00
      have h4 : ∑ b ∈ Finset.Ico 1 Pm.c.n, (Pm.R b : ℝ) * q S =
          (∑ b ∈ Finset.Ico 1 Pm.c.n, (Pm.R b : ℝ)) * q S := (Finset.sum_mul _ _ _).symm
      rw [hKdef]
      nlinarith
    have hent2 : (Pm.c.dS Pm.mult S : ℝ) * Real.log (d / (Pm.c.dS Pm.mult S : ℝ)) -
        ∑ b ∈ Finset.Icc 1 Pm.c.n, (Pm.R b : ℝ) * (x S b * Real.log (C b / x S b)) ≤
        2 * (Real.log d + 1) * (q S * K) := by
      rw [hφd, hφb, hφe, add_zero] at hent
      have hlogd : 0 ≤ Real.log d := Real.log_nonneg hd1
      exact le_trans hent (mul_le_mul_of_nonneg_left habs (by positivity))
    -- the min terms
    have hmin : c₀ * Pm.L / Pm.Q * (Pm.R Pm.c.n) * q S ≤
        ∑ b ∈ Finset.Icc 1 Pm.c.n, (Pm.R b : ℝ) * (c₀ * Pm.L / Pm.Q * min (x S b) (C b - x S b)) := by
      have hcoef : 0 ≤ c₀ * Pm.L / Pm.Q :=
        div_nonneg (mul_nonneg hc₀.le (by linarith)) hQ0.le
      have h := Finset.single_le_sum
        (f := fun b => (Pm.R b : ℝ) * (c₀ * Pm.L / Pm.Q * min (x S b) (C b - x S b)))
        (fun b _ => mul_nonneg (Nat.cast_nonneg _)
          (mul_nonneg hcoef (le_min (hx0 S b) (by linarith [hxC S b])))) hn_mem
      rw [hq]
      simp only at h ⊢
      linarith
    have hsplit : ∑ b ∈ Finset.Icc 1 Pm.c.n, (Pm.R b : ℝ) * (x S b * Real.log (C b / x S b) +
        c₀ * Pm.L / Pm.Q * min (x S b) (C b - x S b)) =
        ∑ b ∈ Finset.Icc 1 Pm.c.n, (Pm.R b : ℝ) * (x S b * Real.log (C b / x S b)) +
        ∑ b ∈ Finset.Icc 1 Pm.c.n, (Pm.R b : ℝ) * (c₀ * Pm.L / Pm.Q * min (x S b) (C b - x S b)) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun b _ => mul_add _ _ _
    have hV := vball_part (Pm.c.dS Pm.mult S) d hJ2 hJd
    rw [← hT] at hV hent2
    have hq0 : 0 ≤ q S := by linarith
    have hnq := mul_le_mul_of_nonneg_right hnum hq0
    have hT0' : 0 ≤ 5 / 2 * Pm.T + 2 := by linarith
    have hq5 := mul_le_mul_of_nonneg_left hqS hT0'
    nlinarith
  -- the sum
  have hβ0 : 0 ≤ 3 * Pm.T + 4 := by linarith
  have hy4 : Real.exp (-(3 * Pm.T + 4)) * (d : ℝ) ^ 3 = Real.exp (-4) := by
    have : (d : ℝ) ^ 3 = Real.exp (3 * Pm.T) := by
      rw [hT, show (3 : ℝ) * Real.log d = ((3 : ℕ) : ℝ) * Real.log d by norm_num, Real.exp_nat_mul,
        Real.exp_log hd0]
    rw [this, ← Real.exp_add]
    ring_nf
  have he4 : 32 * Real.exp (-4) ≤ 1 := by
    have h1 : Real.exp 4 = Real.exp 1 ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
    have h2 : (2.7 : ℝ) ≤ Real.exp 1 := by
      have := Real.exp_one_gt_d9; norm_num at this; linarith
    have h3 : (2.7 : ℝ) ^ 4 ≤ Real.exp 1 ^ 4 := pow_le_pow_left₀ (by norm_num) h2 4
    have h4 : Real.exp (-4) * Real.exp 4 = 1 := by rw [← Real.exp_add]; simp
    have h5 : 0 < Real.exp (-4) := Real.exp_pos _
    nlinarith
  have hNd : (Fintype.card Pm.c.Comp : ℝ) ≤ d := by exact_mod_cast le_trans hN hCnd
  have hypos : 0 < Real.exp (-(3 * Pm.T + 4)) := Real.exp_pos _
  have hdy : (d : ℝ) * Real.exp (-(3 * Pm.T + 4)) ≤ 1 := by
    have h1 : (1 : ℝ) ≤ (d : ℝ) ^ 2 := one_le_pow₀ hd1
    have h2 : Real.exp (-4) ≤ 1 := by
      rw [Real.exp_le_one_iff]; norm_num
    have h3 : (d : ℝ) * Real.exp (-(3 * Pm.T + 4)) * (d : ℝ) ^ 2 = Real.exp (-4) := by
      rw [← hy4]; ring
    have h4 : 0 ≤ (d : ℝ) * Real.exp (-(3 * Pm.T + 4)) := by positivity
    nlinarith
  have hNexp : (Fintype.card Pm.c.Comp : ℝ) * Real.exp (-(3 * Pm.T + 4)) ≤ 1 :=
    le_trans (mul_le_mul_of_nonneg_right hNd hypos.le) hdy
  calc _ ≤ ∑ S ∈ Finset.univ.filter (fun S : Finset Pm.c.Comp => S.Nonempty ∧ S ≠ Finset.univ),
        Real.exp (-(3 * Pm.T + 4) * q S) := Finset.sum_le_sum hterm
    _ ≤ 4 * Fintype.card Pm.c.Comp * Real.exp (-(3 * Pm.T + 4)) :=
        sum_filter_exp_le _ q hq1 hβ0 hNexp
    _ ≤ 1 / (8 * (d : ℝ) ^ 2) := by
        rw [le_div_iff₀ (by positivity)]
        have h1 : 4 * (Fintype.card Pm.c.Comp : ℝ) * Real.exp (-(3 * Pm.T + 4)) * (8 * (d : ℝ) ^ 2) ≤
            4 * (d : ℝ) * Real.exp (-(3 * Pm.T + 4)) * (8 * (d : ℝ) ^ 2) := by
          have := mul_le_mul_of_nonneg_right hNd hypos.le
          have h8 : (0 : ℝ) ≤ 8 * (d : ℝ) ^ 2 := by positivity
          nlinarith
        have h2 : 4 * (d : ℝ) * Real.exp (-(3 * Pm.T + 4)) * (8 * (d : ℝ) ^ 2) =
            32 * (Real.exp (-(3 * Pm.T + 4)) * (d : ℝ) ^ 3) := by ring
        rw [h2, hy4] at h1
        linarith

end PX
end X
end SpherePack
