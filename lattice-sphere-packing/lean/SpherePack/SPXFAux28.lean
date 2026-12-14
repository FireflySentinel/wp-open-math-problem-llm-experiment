import SpherePack.SPXFAux27

/-!
# Lemma 3 (layer 1 and front segment), assembly (§2.4 of the proof with explicit constants)
-/

open Finset Module Submodule Real
noncomputable section
namespace SpherePack
namespace SPXFAux

open SPAux SPReg

variable (p k : ℕ) [hp : Fact p.Prime]

/-- the effective graph dimension (`k` on layer 1) -/
def sE (fp : SPX.FibPar) : ℕ := if fp.l = 1 then k else fp.s

/-- `η = δ L / log p` -/
def ηE (fp : SPX.FibPar) : ℝ := fp.δ * fp.L / Real.log p

/-- the rational fibre lattice (layer 1 and front segment) -/
def fibLatQF' (u v : ℕ) (fp : SPX.FibPar) : Submodule ℤ (SPX.FibE p k u v) :=
  if hu : u = 0 then SPX.fibR p k u v
  else haveI : NeZero u := ⟨hu⟩; fibLatQ' p k fp.l u v (sE k fp)

/-- the metric scaling (layer 1 and front segment) -/
def fibScaleF' (u v : ℕ) (fp : SPX.FibPar) : SPX.FibX p k u v → ℝ :=
  if hu : u = 0 then fun _ => 1
  else haveI : NeZero u := ⟨hu⟩; fibScale' p k fp.l u v (sE k fp) (ηE p fp)

lemma fibR_zsmul (u v : ℕ) (x : SPX.FibE p k u v) (hx : x ∈ SPX.fibR p k u v) :
    ((p : ℝ) ^ k) • x ∈ SPX.fibR p k u v := by
  have : ((p : ℝ) ^ k) • x = ((p ^ k : ℕ) : ℤ) • x := by
    rw [← Int.cast_smul_eq_zsmul ℝ]; push_cast; rfl
  rw [this]
  exact Submodule.smul_mem _ _ hx

lemma fibLatQF_sandwich' (u v : ℕ) (fp : SPX.FibPar) :
    (∀ x ∈ SPX.fibR p k u v, ((p : ℝ) ^ k) • x ∈ fibLatQF' p k u v fp) ∧
    (∀ x ∈ fibLatQF' p k u v fp, ((p : ℝ) ^ k) • x ∈ SPX.fibR p k u v) := by
  unfold fibLatQF'
  split_ifs with hu
  · exact ⟨fun x hx => fibR_zsmul p k u v x hx, fun x hx => fibR_zsmul p k u v x hx⟩
  · haveI : NeZero u := ⟨hu⟩
    exact ⟨fun x hx => fibR_le' p k fp.l u v (sE k fp) _ (fibR_zsmul p k u v x hx),
      fun x hx => fibLatQ_le' p k fp.l u v (sE k fp) x hx⟩

lemma fibLatQF_transl' (u v : ℕ) (fp : SPX.FibPar) (a : Fin k → ZMod p) (x : SPX.FibE p k u v)
    (hx : x ∈ fibLatQF' p k u v fp) :
    LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (SPX.fibTransl p k u v a) x ∈ fibLatQF' p k u v fp := by
  unfold fibLatQF' at hx ⊢
  split_ifs at hx ⊢ with hu
  · subst hu
    obtain ⟨_, hx2⟩ := hx
    refine ⟨fun ℓ κ => κ.elim0, fun y => ?_⟩
    rcases y with ⟨ℓ, κ, t⟩ | m
    · exact κ.elim0
    · obtain ⟨n, hn⟩ := hx2 (Sum.inr m)
      exact ⟨n, by rw [piLpCongrLeft_apply']; exact hn⟩
  · haveI : NeZero u := ⟨hu⟩
    exact fibLatQ_transl' p k fp.l u v (sE k fp) a x hx

lemma fibScaleF_pos' (u v : ℕ) (fp : SPX.FibPar) (y : SPX.FibX p k u v) : 0 < fibScaleF' p k u v fp y := by
  unfold fibScaleF'
  split_ifs with hu
  · exact one_pos
  · haveI : NeZero u := ⟨hu⟩
    exact fibScale_pos' p k fp.l u v (sE k fp) (ηE p fp) y

lemma fibScaleF_inl' (u v : ℕ) (fp : SPX.FibPar) (ℓ : Line p k) (κ : Fin u) (t t' : ZMod p) :
    fibScaleF' p k u v fp (Sum.inl (ℓ, κ, t)) = fibScaleF' p k u v fp (Sum.inl (ℓ, κ, t')) := by
  unfold fibScaleF'
  split_ifs with hu
  · rfl
  · haveI : NeZero u := ⟨hu⟩
    exact fibScale_inl' p k fp.l u v (sE k fp) (ηE p fp) ℓ κ t t'

set_option maxHeartbeats 1000000 in
theorem lemma3F' : ∃ (p₀ : ℕ) (Cerr : ℝ), 0 ≤ Cerr ∧ ∀ (p k : ℕ) [Fact p.Prime], p₀ ≤ p →
    16 ≤ k → (k : ℝ) ≤ (p : ℝ) ^ ((2 : ℝ) / 3) →
    ∀ (u v : ℕ) (fp : SPX.FibPar) (β : ℝ), 1 ≤ u → 1 ≤ fp.l → 0 < fp.L → fp.L ≤ Real.log p →
    Real.log p ≤ 2 * fp.L →
    (fp.l = 1 → v = u ∧ fp.δ = 1 / 8 ∧ fp.z * fp.L ≤ (k + 1 / 4) * Real.log p) →
    (2 ≤ fp.l → 2 ≤ fp.s ∧ 2 * fp.s ≤ k ∧ 0 < fp.δ ∧ fp.δ ≤ 1 / 8 ∧
      fp.z * fp.L ≤ 2 * fp.s * Real.log p - fp.δ * fp.L ∧ fp.δ * fp.L ≤ Real.log p / 4 ∧ u ≤ v ∧
      0 < β ∧ β ≤ 1 ∧ (k : ℝ) * ⌈(v : ℝ) / (p : ℝ) ^ (k - fp.s)⌉₊ ≤ 2 * β * u) →
    (SPX.Hsec p k u v (SPX.scaled p k u v (fibLatQF' p k u v fp) (fibScaleF' p k u v fp))
      Finset.univ true = 0) ∧
    ∀ 𝓛 e, SPX.rhs9 p k u v fp β Cerr 𝓛 e ≤
      SPX.Hsec p k u v (SPX.scaled p k u v (fibLatQF' p k u v fp) (fibScaleF' p k u v fp)) 𝓛 e := by
  obtain ⟨p₁, hp₁⟩ := lemma2_explicit
  refine ⟨max p₁ 3, 16, by norm_num, ?_⟩
  intro p k _ hp hk hkp u v fp β hu hl hL0 hLp hL2 h1 h2
  have hpp₁ : p₁ ≤ p := le_trans (le_max_left _ _) hp
  have hp3 : 3 ≤ p := le_trans (le_max_right _ _) hp
  obtain ⟨h4, hun, h5⟩ := hp₁ p hpp₁ k hk hkp
  have hu0 : u ≠ 0 := by omega
  haveI : NeZero u := ⟨hu0⟩
  have hQ : fibLatQF' p k u v fp = fibLatQ' p k fp.l u v (sE k fp) := by
    unfold fibLatQF'; rw [dif_neg hu0]
  have hS : fibScaleF' p k u v fp = fibScale' p k fp.l u v (sE k fp) (ηE p fp) := by
    unfold fibScaleF'; rw [dif_neg hu0]
  have hH : ∀ 𝓛 e, SPX.Hsec p k u v (SPX.scaled p k u v (fibLatQF' p k u v fp) (fibScaleF' p k u v fp)) 𝓛 e =
      HfibG p k u v (fibLatQ' p k fp.l u v (sE k fp)) (fibScale' p k fp.l u v (sE k fp) (ηE p fp)) 𝓛 e := by
    intro 𝓛 e; rw [hQ, hS]; rfl
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (show 1 < p by omega)
  have hLp0 : 0 < Real.log p := Real.log_pos hp1
  have hk16 : (16 : ℝ) ≤ k := by exact_mod_cast hk
  -- the conditions GoodL
  have hgood : GoodL p k fp.l u v (sE k fp) := by
    refine goodL_of hk hu hl (fun hl1 => ⟨(h1 hl1).1, by simp [sE, hl1]⟩) (fun hl2 => ?_)
    obtain ⟨a, b, -, -, -, -, c, -, hβ1, d⟩ := h2 hl2
    have hsE : sE k fp = fp.s := by simp [sE]; omega
    rw [hsE]
    refine ⟨a, b, c, ?_⟩
    have hc0 : (0 : ℝ) ≤ ⌈(v : ℝ) / (p : ℝ) ^ (k - fp.s)⌉₊ := Nat.cast_nonneg _
    have hu' : (1 : ℝ) ≤ u := by exact_mod_cast hu
    nlinarith
  refine ⟨by rw [hH]; exact Hfib_univ hgood, fun 𝓛 e => ?_⟩
  rw [hH]
  have hk1 : 1 ≤ k := by omega
  by_cases hl1 : fp.l = 1
  · obtain ⟨hvu, hδ, hz⟩ := h1 hl1
    have hb := bound_l1 (η := ηE p fp) h4 hgood hl1 fp.L fp.z hL0.le hLp hz 𝓛 e
    refine le_trans (le_of_eq ?_) hb
    simp only [SPX.rhs9, if_pos hl1, hδ]
  · have hl2 : 2 ≤ fp.l := by omega
    obtain ⟨hs2, h2s, hδ0, hδ8, hz, hδL, huv, hβ0, hβ1, hkc⟩ := h2 hl2
    have hsE : sE k fp = fp.s := by simp [sE, hl1]
    have hkL : 1 ≤ (k : ℝ) * Real.log p := by
      have hlog3 : 1 < Real.log 3 := by
        rw [Real.lt_log_iff_exp_lt (by norm_num)]
        have := Real.exp_one_lt_d9
        linarith
      have hlogp : Real.log 3 ≤ Real.log p :=
        Real.log_le_log (by norm_num) (by exact_mod_cast hp3)
      nlinarith
    have hηL : ηE p fp * Real.log p = fp.δ * fp.L := by
      simp only [ηE]; field_simp
    have hη0 : 0 ≤ ηE p fp := div_nonneg (mul_nonneg hδ0.le hL0.le) hLp0.le
    have hη1 : ηE p fp ≤ 1 / 4 := by
      simp only [ηE]; rw [div_le_iff₀ hLp0]; linarith
    have hcore := bound_core h5 hun hgood hl1 hkL hη0 hη1 𝓛 e
    have hcp_eq : (hcp p k fp.l v (sE k fp) : ℝ) = ⌈(v : ℝ) / (p : ℝ) ^ (k - fp.s)⌉₊ := by
      simp only [hcp, if_neg hl1, hsE]
    simp only [SPX.rhs9, if_neg hl1]
    refine le_trans ?_ hcore
    set N : ℝ := (Fintype.card (Line p k) : ℝ) with hN
    set t : ℝ := (𝓛.card : ℝ) / N with ht
    set ee : ℝ := if e = true then 1 else 0 with hee
    set M : ℝ := min t (1 - t) with hM
    set A' : ℝ := (p : ℝ) ^ k - 1 with hA'
    set X : ℝ := t * Real.log (1 / t) with hX
    have hNpos : 0 < N := card_line_pos (p := p) k hk1
    have hmN : (𝓛.card : ℝ) ≤ N := by rw [hN]; exact_mod_cast card_le_univ 𝓛
    have ht0 : 0 ≤ t := div_nonneg (Nat.cast_nonneg _) hNpos.le
    have ht1 : t ≤ 1 := by rw [ht, div_le_one hNpos]; exact hmN
    have hee0 : 0 ≤ ee := by rw [hee]; split_ifs <;> norm_num
    have hee1 : ee ≤ 1 := by rw [hee]; split_ifs <;> norm_num
    have hM0 : 0 ≤ M := le_min ht0 (by linarith)
    have hA'0 : 0 ≤ A' := by
      have : (1 : ℝ) ≤ (p : ℝ) ^ k := one_le_pow₀ hp1.le
      linarith
    have key1 : (v : ℝ) * fp.L * (fp.z * ee * (1 - t) + fp.δ * (1 - ee) * t) ≤
        (v : ℝ) * phiG p (sE k fp) (ηE p fp) ee t := by
      have hv0 : (0 : ℝ) ≤ v := Nat.cast_nonneg _
      rw [show (v : ℝ) * fp.L * (fp.z * ee * (1 - t) + fp.δ * (1 - ee) * t) =
        v * (fp.L * (fp.z * ee * (1 - t) + fp.δ * (1 - ee) * t)) by ring]
      apply mul_le_mul_of_nonneg_left _ hv0
      simp only [phiG, hsE]
      have hy : 0 ≤ ee * (1 - t) := mul_nonneg hee0 (by linarith)
      have hzz : fp.z * fp.L ≤ Real.log p * (2 * fp.s - ηE p fp) := by nlinarith
      have e1 : fp.z * fp.L * (ee * (1 - t)) ≤ Real.log p * (2 * fp.s - ηE p fp) * (ee * (1 - t)) :=
        mul_le_mul_of_nonneg_right hzz hy
      have e2 : Real.log p * (ηE p fp * ((1 - ee) * t)) = fp.δ * fp.L * ((1 - ee) * t) := by
        rw [← mul_assoc, mul_comm (Real.log p), hηL]
      linarith
    have key2 : 4 * k * (hcp p k fp.l v (sE k fp) : ℝ) * A' * Real.log p * M ≤
        16 * β * u * A' * fp.L * M := by
      rw [hcp_eq]
      have hAM : 0 ≤ A' * M := mul_nonneg hA'0 hM0
      have f1 : (k : ℝ) * ⌈(v : ℝ) / (p : ℝ) ^ (k - fp.s)⌉₊ * Real.log p ≤ (2 * β * u) * (2 * fp.L) :=
        mul_le_mul hkc hL2 hLp0.le (by positivity)
      have f2 := mul_le_mul_of_nonneg_right f1 hAM
      nlinarith
    linarith

end SPXFAux
end SpherePack
