import SpherePack.SPReg

/-!
# Auxiliary lemmas for `SPAuxUnsplit.lean`
-/

open Real
noncomputable section
namespace SpherePack
namespace UnsplitAux

/-- `768 k log p ≤ p` for `p ≥ 4608^6` and `k ≤ p^{2/3}`. -/
lemma unsplit_num2 {p k : ℝ} (hp : 4608 ^ 6 ≤ p) (hk : k ≤ p ^ ((2:ℝ) / 3)) :
    768 * (k * Real.log p) ≤ p := by
  have hp0 : 0 < p := lt_of_lt_of_le (by norm_num) hp
  set q := p ^ ((1:ℝ) / 6) with hq
  have hq0 : 0 < q := Real.rpow_pos_of_pos hp0 _
  have hq6 : q ^ 6 = p := by
    rw [hq, ← Real.rpow_mul_natCast hp0.le]; norm_num
  have hq4' : p ^ ((2:ℝ) / 3) = q ^ 4 := by
    rw [hq, ← Real.rpow_mul_natCast hp0.le]; norm_num
  have hqb : 4608 ≤ q := by
    apply le_of_pow_le_pow_left₀ (n := 6) (by norm_num) hq0.le
    rw [hq6]; linarith
  have hlog : Real.log p ≤ 6 * q := by
    have := Real.log_le_rpow_div hp0.le (by norm_num : (0:ℝ) < 1 / 6)
    rw [← hq] at this
    linarith
  have hlog0 : 0 ≤ Real.log p := Real.log_nonneg (by linarith)
  rw [hq4'] at hk
  have h1 : k * Real.log p ≤ q ^ 4 * (6 * q) := mul_le_mul hk hlog hlog0 (by positivity)
  have hq5 : 0 ≤ q ^ 5 := by positivity
  calc 768 * (k * Real.log p) ≤ 768 * (q ^ 4 * (6 * q)) := by linarith
    _ = 4608 * q ^ 5 := by ring
    _ ≤ q * q ^ 5 := mul_le_mul_of_nonneg_right hqb hq5
    _ = p := by rw [← hq6]; ring

/-- `b log(B/b) ≤ r log(B/r)` when `0 < r ≤ b` and `r + b = B`. -/
lemma xlog_compare {r b B : ℝ} (hr : 0 < r) (hrb : r ≤ b) (hB : r + b = B) :
    b * Real.log (B / b) ≤ r * Real.log (B / r) := by
  have hb : 0 < b := lt_of_lt_of_le hr hrb
  have h1 : Real.log (B / b) ≤ r / b := by
    have := Real.log_le_sub_one_of_pos (div_pos (by linarith : 0 < B) hb)
    have e : B / b - 1 = r / b := by rw [← hB]; field_simp; ring
    linarith
  have h2 : (b - r) / b ≤ Real.log (b / r) := by
    have := Real.one_sub_inv_le_log_of_pos (div_pos hb hr)
    have e : 1 - (b / r)⁻¹ = (b - r) / b := by field_simp
    linarith
  have h3 : Real.log (B / r) = Real.log (B / b) + Real.log (b / r) := by
    rw [← Real.log_mul (div_pos (by linarith) hb).ne' (div_pos hb hr).ne']
    congr 1
    field_simp
  rw [h3]
  have hlog0 : 0 ≤ Real.log (B / b) := Real.log_nonneg (by rw [le_div_iff₀ hb]; linarith)
  have h4 : (b - r) * Real.log (B / b) ≤ (b - r) * (r / b) :=
    mul_le_mul_of_nonneg_left h1 (by linarith)
  have h5 : r * ((b - r) / b) ≤ r * Real.log (b / r) := mul_le_mul_of_nonneg_left h2 hr.le
  have e : (b - r) * (r / b) = r * ((b - r) / b) := by ring
  nlinarith

/-- `b log(B/b) ≤ B - b` for `0 < b`. -/
lemma xlog_le_sub {b B : ℝ} (hb : 0 < b) (hbB : b ≤ B) : b * Real.log (B / b) ≤ B - b := by
  have := Real.log_le_sub_one_of_pos (div_pos (lt_of_lt_of_le hb hbB) hb)
  have e : b * (B / b - 1) = B - b := by field_simp
  calc b * Real.log (B / b) ≤ b * (B / b - 1) := mul_le_mul_of_nonneg_left this hb.le
    _ = B - b := e

variable (p k : ℕ) [Fact p.Prime]

lemma lineUnion_compl {S : Finset (SPReg.Ag p k)} (hS : SPReg.IsLineUnion p k S) :
    SPReg.IsLineUnion p k Sᶜ := by
  intro l hl c hc
  rw [Finset.mem_compl] at hl ⊢
  intro hcl
  apply hl
  have := hS _ hcl c⁻¹ (inv_ne_zero hc)
  rwa [smul_smul, inv_mul_cancel₀ hc, one_smul] at this

lemma lineUnion_zero : SPReg.IsLineUnion p k {0} := by
  intro l hl c _
  rw [Finset.mem_singleton] at hl ⊢
  rw [hl, smul_zero]

lemma card_ge_of_lineUnion {T : Finset (SPReg.Ag p k)} (hT : SPReg.IsLineUnion p k T)
    (h0 : (0 : SPReg.Ag p k) ∈ T) {l : SPReg.Ag p k} (hl : l ∈ T) (hl0 : l ≠ 0) :
    p ≤ T.card := by
  let f : ZMod p → SPReg.Ag p k := fun c => c • l
  have hinj : Function.Injective f := smul_left_injective (ZMod p) hl0
  have hsub : Finset.univ.image f ⊆ T := by
    intro x hx
    obtain ⟨c, _, rfl⟩ := Finset.mem_image.1 hx
    by_cases hc : c = 0
    · simp only [f, hc, zero_smul]; exact h0
    · exact hT l hl c hc
  have := Finset.card_le_card hsub
  rwa [Finset.card_image_of_injective _ hinj, Finset.card_univ, ZMod.card] at this

lemma card_univ_Ag : (Finset.univ : Finset (SPReg.Ag p k)).card = p ^ k := by
  rw [Finset.card_univ]
  simp [ZMod.card]

end UnsplitAux
end SpherePack
