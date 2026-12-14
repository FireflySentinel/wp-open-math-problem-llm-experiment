import SpherePack.SPXBase
import SpherePack.Digit
import SpherePack.SecSubmod
import SpherePack.SPXBAux15
import SpherePack.SPAuxUnsplit

/-!
# Lemma 3, back segment `l > b_*` (digit-sum quotients `J_*` of `Digit.digit_quotient`, gluing through `(ℤ/p^s)^v`, submodularity `SecSubmod`), §2.4 of the proof with explicit constants
-/

open Module Real
noncomputable section
namespace SpherePack
namespace SPX

variable (p k : ℕ) [Fact p.Prime]

open Classical in
/-- rational fibre lattice (back segment) -/
def fibLatQB (u v : ℕ) (fp : FibPar) : Submodule ℤ (FibE p k u v) :=
  if h : SPXBAux.Good p k u v fp.s then (SPXBAux.bdOf h).Γ else fibR p k u v

open Classical in
/-- metric scaling (back segment) -/
def fibScaleB (u v : ℕ) (fp : FibPar) : FibX p k u v → ℝ :=
  if h : SPXBAux.Good p k u v fp.s then SPXBAux.sc p k u v ((SPXBAux.bdOf h).μB fp.z) fp.z
  else fun _ => 1

lemma fibLatQB_sandwich (u v : ℕ) (fp : FibPar) :
    (∀ x ∈ fibR p k u v, ((p : ℝ) ^ k) • x ∈ fibLatQB p k u v fp) ∧
    (∀ x ∈ fibLatQB p k u v fp, ((p : ℝ) ^ k) • x ∈ fibR p k u v) := by
  unfold fibLatQB
  split_ifs with h
  · exact ⟨(SPXBAux.bdOf h).sandwich1, (SPXBAux.bdOf h).sandwich2⟩
  · exact ⟨SPXBAux.fibR_smul_pk p k u v, SPXBAux.fibR_smul_pk p k u v⟩

lemma fibLatQB_transl (u v : ℕ) (fp : FibPar) (a : Fin k → ZMod p) (x : FibE p k u v)
    (hx : x ∈ fibLatQB p k u v fp) :
    LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (fibTransl p k u v a) x ∈ fibLatQB p k u v fp := by
  unfold fibLatQB at hx ⊢
  split_ifs at hx ⊢ with h
  · exact (SPXBAux.bdOf h).transl_mem a x hx
  · exact SPXBAux.fibR_transl p k u v a x hx

lemma fibScaleB_pos (u v : ℕ) (fp : FibPar) (y : FibX p k u v) : 0 < fibScaleB p k u v fp y := by
  unfold fibScaleB
  split_ifs with h
  · rcases y with _ | _
    · exact Real.exp_pos _
    · exact Real.rpow_pos_of_pos SPAux.p_pos' _
  · exact one_pos

lemma fibScaleB_inl (u v : ℕ) (fp : FibPar) (ℓ : Line p k) (κ : Fin u) (t t' : ZMod p) :
    fibScaleB p k u v fp (Sum.inl (ℓ, κ, t)) = fibScaleB p k u v fp (Sum.inl (ℓ, κ, t')) := by
  unfold fibScaleB
  split_ifs <;> rfl

set_option maxHeartbeats 1000000 in
theorem lemma3B : ∃ (p₀ k₀ : ℕ) (Cerr β₀ : ℝ), 0 ≤ Cerr ∧ 0 < β₀ ∧ ∀ (p k : ℕ) [Fact p.Prime], p₀ ≤ p →
    16 ≤ k → k₀ ≤ k → (k : ℝ) ≤ (p : ℝ) ^ ((2 : ℝ) / 3) →
    ∀ (u v : ℕ) (fp : FibPar) (β : ℝ), 1 ≤ u → 1 ≤ fp.l → 0 < fp.L → fp.L ≤ Real.log p →
    Real.log p ≤ 2 * fp.L →
    2 ≤ fp.l → 2 ≤ fp.s ∧ (fp.s : ℝ) ≤ Real.log k / 10 ∧ fp.s ∣ k ∧ k ∣ v ∧
      fp.z = 2 * fp.s - fp.δ ∧ 0 < fp.δ ∧ fp.δ ≤ 1 / 16 ∧ u ≤ v ∧ 0 < β ∧ β ≤ β₀ ∧
      (v : ℝ) ≤ β * u * (p : ℝ) ^ (k - fp.s) * √(Real.log k / k) ∧ (k : ℝ) ≤ β * u →
    (Hsec p k u v (scaled p k u v (fibLatQB p k u v fp) (fibScaleB p k u v fp)) Finset.univ true = 0) ∧
    ∀ 𝓛 e, rhs9 p k u v fp β Cerr 𝓛 e ≤
      Hsec p k u v (scaled p k u v (fibLatQB p k u v fp) (fibScaleB p k u v fp)) 𝓛 e := by
  obtain ⟨pU, hUB⟩ := SPAux.unsplit_bound2
  set C' : ℝ := max SPXBAux.CD 0 with hC'
  set cR : ℝ := 1 / SPXBAux.cD + 1 with hcR
  have hcD := SPXBAux.cD_pos
  have hcR0 : 0 < cR := by rw [hcR]; positivity
  have hC'0 : 0 ≤ C' := le_max_right _ _
  refine ⟨max (max SPXBAux.pD pU) 16, SPXBAux.kD, 4 * C' * cR + 4 + cR, 1 / cR, by positivity,
    by positivity, ?_⟩
  intro p k _ hp hk16 hk₀ hkp u v fp β hu hl hL0 hLp hpL hl2 hcond
  obtain ⟨hs2, hslog, hsk, hkv, hz, hδ0, hδ1, huv, hβ0, hββ, hv, hkβ⟩ := hcond
  have hpD : SPXBAux.pD ≤ p := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hp
  have hpU : pU ≤ p := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hp
  have hp16 : 16 ≤ p := le_trans (le_max_right _ _) hp
  have hp16R : (16 : ℝ) ≤ p := by exact_mod_cast hp16
  have hk1 : 1 ≤ k := by omega
  have hDOK : SPXBAux.DOK p k fp.s := ⟨hpD, hk₀, hs2, hslog, hsk⟩
  have hm := SPXBAux.datOf_m hDOK
  have hmpos := SPXBAux.DOK_m hDOK
  have hmR : (0 : ℝ) < (SPXBAux.datOf hDOK).m := by exact_mod_cast hmpos
  have hskk := SPXBAux.DOK_sk hDOK
  -- the quantity X
  set X : ℝ := (p : ℝ) ^ (k - fp.s) * √(Real.log k / k) with hX
  have hkR : (1 : ℝ) < k := by exact_mod_cast SPXBAux.DOK_k hDOK
  have hlogk : 0 < Real.log k := Real.log_pos hkR
  have hXpos : 0 < X := mul_pos (pow_pos SPAux.p_pos' _) (Real.sqrt_pos.2 (div_pos hlogk (by linarith)))
  have hu0 : (0 : ℝ) < u := by exact_mod_cast hu
  have hβu : 0 ≤ β * u := by positivity
  have hv' : (v : ℝ) ≤ β * u * X := by rw [hX]; linarith [hv]
  -- (N1) v / m ≤ β u / c
  have hN1 : (v : ℝ) / (SPXBAux.datOf hDOK).m ≤ β * u / SPXBAux.cD := by
    have h1 : SPXBAux.cD * X ≤ (SPXBAux.datOf hDOK).m := by rw [hX, ← mul_assoc]; exact hm
    rw [div_le_div_iff₀ hmR hcD]
    have h2 : (v : ℝ) * SPXBAux.cD ≤ β * u * X * SPXBAux.cD := mul_le_mul_of_nonneg_right hv' hcD.le
    have h3 : β * u * (SPXBAux.cD * X) ≤ β * u * (SPXBAux.datOf hDOK).m :=
      mul_le_mul_of_nonneg_left h1 hβu
    linarith
  -- (N2) k nG ≤ β u cR
  have hN2 : (k : ℝ) * SPXBAux.ngr v k (SPXBAux.datOf hDOK).m ≤ β * u * cR := by
    have h1 := SPXBAux.ngr_le v k _ (by omega) hkv hmpos
    rw [hcR, mul_add, mul_one, mul_one_div]
    linarith
  have hgood : k * SPXBAux.ngr v k (SPXBAux.datOf hDOK).m ≤ u := by
    have h1 : β * u * cR ≤ u := by
      have : β * cR ≤ 1 := by
        have := mul_le_mul_of_nonneg_right hββ hcR0.le
        rwa [one_div_mul_cancel hcR0.ne'] at this
      have := mul_le_mul_of_nonneg_right this hu0.le
      linarith
    have : ((k * SPXBAux.ngr v k (SPXBAux.datOf hDOK).m : ℕ) : ℝ) ≤ u := by
      push_cast; linarith
    exact_mod_cast this
  have hGood : SPXBAux.Good p k u v fp.s := ⟨hDOK, hgood, hkv⟩
  set B := SPXBAux.bdOf hGood with hB
  have hLat : fibLatQB p k u v fp = B.Γ := by unfold fibLatQB; rw [dif_pos hGood]
  have hSc : fibScaleB p k u v fp = SPXBAux.sc p k u v (B.μB fp.z) fp.z := by
    unfold fibScaleB; rw [dif_pos hGood]
  rw [hLat, hSc]
  refine ⟨B.Hsec_B_univ hu hk1 fp.z, fun 𝓛 e => ?_⟩
  -- numerical conditions
  have hlog16 : 2 < Real.log p := by
    have h1 : Real.log 16 ≤ Real.log p := Real.log_le_log (by norm_num) hp16R
    have h2 : Real.log (16 : ℝ) = 4 * Real.log 2 := by
      rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; norm_num
    have h3 := Real.log_two_gt_d9
    linarith
  have hL1 : 1 ≤ fp.L := by linarith
  have hs2R : (2 : ℝ) ≤ fp.s := by exact_mod_cast hs2
  have hz0 : 0 ≤ fp.z := by rw [hz]; linarith
  have hA'0 : 0 ≤ (p : ℝ) ^ k - 1 := by
    have : (1 : ℝ) ≤ (p : ℝ) ^ k := one_le_pow₀ (by linarith)
    linarith
  have hrel : (((B.D.J.relIndex (Digit.Bk p k)) : ℕ) : ℝ) ≤ (p : ℝ) ^ (C' * k * ((p : ℝ) ^ k - 1)) := by
    have h1 := SPXBAux.datOf_rel hDOK
    refine le_trans h1 (Real.rpow_le_rpow_of_exponent_le (by linarith) ?_)
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
    have := mul_le_mul_of_nonneg_right (le_max_left SPXBAux.CD 0) (mul_nonneg hk0 hA'0)
    linarith
  -- (N3) s v ≤ β u A'
  have hN3 : (fp.s : ℝ) * v ≤ β * u * ((p : ℝ) ^ k - 1) := by
    have hsq : √(Real.log k / k) ≤ 1 := by
      rw [Real.sqrt_le_one]
      rw [div_le_one (by linarith)]
      linarith [Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < k)]
    have hp1 : (1 : ℝ) ≤ p := by linarith
    have hXle : X ≤ (p : ℝ) ^ (k - 2) := by
      rw [hX]
      calc (p : ℝ) ^ (k - fp.s) * √(Real.log k / k) ≤ (p : ℝ) ^ (k - fp.s) * 1 :=
            mul_le_mul_of_nonneg_left hsq (pow_nonneg (by linarith) _)
        _ = (p : ℝ) ^ (k - fp.s) := mul_one _
        _ ≤ (p : ℝ) ^ (k - 2) := pow_le_pow_right₀ hp1 (by omega)
    have hkp' : (k : ℝ) ≤ p := by
      refine le_trans hkp ?_
      calc (p : ℝ) ^ ((2 : ℝ) / 3) ≤ (p : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hp1 (by norm_num)
        _ = p := Real.rpow_one _
    have hsp : (fp.s : ℝ) ≤ p := le_trans (by exact_mod_cast hskk) hkp'
    have hsX : (fp.s : ℝ) * X ≤ (p : ℝ) ^ k - 1 := by
      have h1 : (fp.s : ℝ) * X ≤ p * (p : ℝ) ^ (k - 2) :=
        mul_le_mul hsp hXle hXpos.le (by linarith)
      have h2 : (p : ℝ) * (p : ℝ) ^ (k - 2) = (p : ℝ) ^ (k - 1) := by
        rw [← pow_succ']; congr 1; omega
      have h3 : (p : ℝ) ^ k = p * (p : ℝ) ^ (k - 1) := by
        rw [← pow_succ']; congr 1; omega
      have h4 : (1 : ℝ) ≤ (p : ℝ) ^ (k - 1) := one_le_pow₀ hp1
      have h5 : (1 : ℝ) * (p : ℝ) ^ (k - 1) ≤ ((p : ℝ) - 1) * (p : ℝ) ^ (k - 1) :=
        mul_le_mul_of_nonneg_right (by linarith) (by linarith)
      linarith
    have hs0 : (0 : ℝ) ≤ fp.s := Nat.cast_nonneg _
    calc (fp.s : ℝ) * v ≤ fp.s * (β * u * X) := mul_le_mul_of_nonneg_left hv' hs0
      _ = β * u * (fp.s * X) := by ring
      _ ≤ β * u * ((p : ℝ) ^ k - 1) := mul_le_mul_of_nonneg_left hsX hβu
  have hNG : (B.nG : ℝ) * k ≤ β * u * cR := by
    have : (B.nG : ℝ) = SPXBAux.ngr v k (SPXBAux.datOf hDOK).m := rfl
    rw [this, mul_comm]; exact hN2
  have hc1 : 4 * (B.nG * C' * k) * ((p : ℝ) ^ k - 1) + 4 * (fp.s * v) ≤
      (4 * C' * cR + 4 + cR) * β * u * ((p : ℝ) ^ k - 1) := by
    have h1 : 4 * (B.nG * C' * k) * ((p : ℝ) ^ k - 1) ≤ 4 * C' * (β * u * cR) * ((p : ℝ) ^ k - 1) := by
      have := mul_le_mul_of_nonneg_left hNG (by positivity : (0 : ℝ) ≤ 4 * C' * ((p : ℝ) ^ k - 1))
      calc 4 * (B.nG * C' * k) * ((p : ℝ) ^ k - 1) = 4 * C' * ((p : ℝ) ^ k - 1) * (B.nG * k) := by ring
        _ ≤ 4 * C' * ((p : ℝ) ^ k - 1) * (β * u * cR) := this
        _ = 4 * C' * (β * u * cR) * ((p : ℝ) ^ k - 1) := by ring
    have h2 : 0 ≤ cR * β * u * ((p : ℝ) ^ k - 1) := by positivity
    linarith
  have hc3 : (B.nG * k : ℝ) ≤ (4 * C' * cR + 4 + cR) * β * u := by
    have h2 : 0 ≤ (4 * C' * cR + 4) * β * u := by positivity
    linarith
  have hmain := B.main_B hu hk1 fp.z fp.δ fp.L β (4 * C' * cR + 4 + cR) C' hC'0 hrel hz hz0 hδ0 hLp hpL
    hL1 hc1 hc3 (fun S hS h0 => hUB p hpU k hk16 hkp S hS h0) 𝓛 e
  have hl1 : fp.l ≠ 1 := by omega
  simp only [rhs9, hl1, if_false]
  linarith

end SPX
end SpherePack
