import SpherePack.Defs
import SpherePack.SPRegFourier
import SpherePack.SPRegGeom
import SpherePack.SPRegAna

/-!
# Sections of the regular representation (§5, Lemma 5.1)

`A = (ZMod p)^v`, `B = p^v`, lattice `ℤ^A` in `ℝ^A` (coordinate inner product). Characters are indexed by
`l ∈ A` (`x ↦ e^{2πi ⟨l,x⟩/p}`); `S` is a union of non-zero parts of lines through `0`, possibly with `0`;
`V_S` = real functions with Fourier support in `S`; `H_R(S) = 2 log covol(ℤ^A ∩ V_S)`, `b = |S|`,
`D = H_R(S) - b log(B/b)`.
-/

open Module Real
noncomputable section
namespace SpherePack
namespace SPReg

variable (p v : ℕ) [Fact p.Prime]

abbrev Ag := Fin v → ZMod p
abbrev RE := EuclideanSpace ℝ (Ag p v)

/-- the pairing `⟨l, x⟩` -/
def dot (l x : Ag p v) : ZMod p := ∑ i, l i * x i

/-- unions of (non-zero parts of) lines through `0`, possibly containing `0` -/
def IsLineUnion (S : Finset (Ag p v)) : Prop :=
  ∀ l ∈ S, ∀ c : ZMod p, c ≠ 0 → c • l ∈ S

/-- `V_S`: real functions orthogonal to the characters outside `S` -/
def VS (S : Finset (Ag p v)) : Submodule ℝ (RE p v) where
  carrier := {F | ∀ l ∉ S,
    ∑ x, F x * Real.cos (2 * π * ((dot p v l x).val : ℝ) / p) = 0 ∧
    ∑ x, F x * Real.sin (2 * π * ((dot p v l x).val : ℝ) / p) = 0}
  add_mem' := by
    intro F G hF hG l hl
    refine ⟨?_, ?_⟩
    · simp only [PiLp.add_apply, add_mul, Finset.sum_add_distrib, (hF l hl).1, (hG l hl).1,
        add_zero]
    · simp only [PiLp.add_apply, add_mul, Finset.sum_add_distrib, (hF l hl).2, (hG l hl).2,
        add_zero]
  zero_mem' := by
    intro l _
    simp
  smul_mem' := by
    intro c F hF l hl
    refine ⟨?_, ?_⟩
    · simp only [PiLp.smul_apply, smul_eq_mul]
      simp_rw [mul_assoc c]
      rw [← Finset.mul_sum, (hF l hl).1, mul_zero]
    · simp only [PiLp.smul_apply, smul_eq_mul]
      simp_rw [mul_assoc c]
      rw [← Finset.mul_sum, (hF l hl).2, mul_zero]

/-- integer points -/
def Zpts : Submodule ℤ (RE p v) where
  carrier := {F | ∀ x, ∃ m : ℤ, F x = m}
  add_mem' := by
    intro F G hF hG x
    obtain ⟨m, hm⟩ := hF x
    obtain ⟨m', hm'⟩ := hG x
    exact ⟨m + m', by simp [hm, hm']⟩
  zero_mem' := fun x => ⟨0, by simp⟩
  smul_mem' := by
    intro n F hF x
    obtain ⟨m, hm⟩ := hF x
    exact ⟨n * m, by simp [hm]⟩

/-- `H_R(S) = 2 log covol(ℤ^A ∩ V_S)` -/
def HR (S : Finset (Ag p v)) : ℝ :=
  2 * Real.log (ZLattice.covolume (E := ↥(VS p v S))
    ((Zpts p v).comap ((VS p v S).subtype.restrictScalars ℤ)) MeasureTheory.volume)

/-- `D = H_R(S) - b log(B/b)` (with `0 log(B/0) = 0`) -/
def Dgap (S : Finset (Ag p v)) : ℝ :=
  HR p v S - (S.card : ℝ) * Real.log ((p : ℝ) ^ v / S.card)


/-! ### Reduction to the abstract statements (`SPRegLat`, `SPRegFourier`, `SPRegGeom`) -/

section Infra
open Matrix SPRegGram SPRegLat SPRegF SPRegGeom
open scoped InnerProductSpace RealInnerProductSpace

variable {p v}

lemma VS_iff (S : Finset (Ag p v)) (F : RE p v) : F ∈ VS p v S ↔ SPRegF.InV S F := Iff.rfl

lemma HR_eq (S : Finset (Ag p v)) :
    HR p v S = 2 * Real.log (ZLattice.covolume (secL (VS p v S)) MeasureTheory.volume) := rfl

lemma HR_congr {W W' : Submodule ℝ (RE p v)} (h : W = W') :
    2 * Real.log (ZLattice.covolume (secL W) MeasureTheory.volume) =
      2 * Real.log (ZLattice.covolume (secL W') MeasureTheory.volume) := by
  subst h; rfl

/-- `H_R(S) = log G` with `1/G` below every integral basis Gram determinant -/
lemma bundle (S : Finset (Ag p v)) (hS : IsLineUnion p v S) :
    ∃ G : ℝ, 0 < G ∧ HR p v S = Real.log G ∧
      ∀ T : Finset (Ag p v), IsB (uproj (VS p v S)) T → 1 / G ≤ gd (uproj (VS p v S)) T := by
  have hS' : SPRegF.IsLU S := hS
  have hrat := SPRegF.isRat_V S (VS p v S) (VS_iff S) hS'
  obtain ⟨b1, -, -, -⟩ := rat_main (VS p v S) hrat
  have hcov := covol_sq (VS p v S) b1.c b1.li b1.sp b1.lat
  rw [gram_coe] at hcov
  set G := (gram ℝ b1.c).det with hGdef
  have hG : 0 < G :=
    lt_of_le_of_ne (det_gram_nonneg _) (Ne.symm ((det_gram_ne_zero_iff_linearIndependent).2 b1.li))
  refine ⟨G, hG, ?_, ?_⟩
  · rw [HR_eq, ← hcov, Real.log_pow]
    push_cast
    ring
  · intro T hT
    have h := minor_ge (VS p v S) b1 T hT.1 hT.li
    rw [div_le_iff₀ hG]
    exact h

lemma norm_uproj (S : Finset (Ag p v)) (hS : IsLineUnion p v S) (x : Ag p v) :
    ‖uproj (VS p v S) x‖ ^ 2 = S.card / (p : ℝ) ^ v := by
  rw [← real_inner_self_eq_norm_sq, inner_uproj_uproj S (VS p v S) (VS_iff S) hS, sub_self,
    κ_zero]

lemma frame_uproj (S : Finset (Ag p v)) (w : VS p v S) :
    ∑ x, ⟪uproj (VS p v S) x, w⟫_ℝ ^ 2 = ‖w‖ ^ 2 := by
  simp only [inner_uproj]
  rw [← real_inner_self_eq_norm_sq, Submodule.coe_inner]
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, sq]

lemma finrank_VS (S : Finset (Ag p v)) (hS : IsLineUnion p v S) :
    finrank ℝ (VS p v S) = S.card :=
  SPRegF.finrank_V S (VS p v S) (VS_iff S) hS

lemma card_Ag' : ((Fintype.card (Ag p v) : ℕ) : ℝ) = (p : ℝ) ^ v := by
  rw [SPRegF.card_Ag]; push_cast; rfl

/-- the general lower bound: from `1/G ≤ θ^b e^{-δ}` to `δ ≤ D` -/
lemma Dgap_of (S : Finset (Ag p v)) (G δ : ℝ) (hG : 0 < G) (hHR : HR p v S = Real.log G)
    (hb : 1 ≤ S.card)
    (h : 1 / G ≤ ((S.card : ℝ) / (p : ℝ) ^ v) ^ S.card * Real.exp (-δ)) :
    δ ≤ Dgap p v S := by
  have hb' : (0 : ℝ) < S.card := by exact_mod_cast hb
  have hθ : 0 < (S.card : ℝ) / (p : ℝ) ^ v := div_pos hb' SPRegF.B_pos
  have := SPRegAna.log_bound G _ δ S.card hG hθ h
  rw [one_div_div] at this
  rw [Dgap, hHR]
  linarith

end Infra

/-- `H(S) = H(S^c)` (Lemma 5.1) -/
theorem HR_compl (S : Finset (Ag p v)) (hS : IsLineUnion p v S) : HR p v Sᶜ = HR p v S := by
  have hS' : SPRegF.IsLU S := hS
  have hrat := SPRegF.isRat_V S (VS p v S) (VS_iff S) hS'
  have heq : VS p v Sᶜ = (VS p v S)ᗮ :=
    SPRegF.compl_V S (VS p v S) (VS_iff S) hS' (VS p v Sᶜ) (VS_iff Sᶜ)
  rw [HR_eq, HR_eq, HR_congr heq, (SPRegLat.covol_eq_compl (VS p v S) hrat).2]

theorem Dgap_nonneg (S : Finset (Ag p v)) (hS : IsLineUnion p v S) : 0 ≤ Dgap p v S := by
  obtain ⟨G, hG, hHR, hγ⟩ := bundle S hS
  have hθ := norm_uproj S hS
  obtain ⟨I, hI⟩ := SPRegGeom.exists_isB _ (SPRegGeom.span_of_frame (frame_uproj S))
  have h1 := hγ I hI
  have h2 := SPRegGeom.gd_le _ hθ I
  have hcard : I.card = S.card := by rw [hI.1, finrank_VS S hS]
  rw [hcard] at h2
  rcases Nat.eq_zero_or_pos S.card with h0 | hpos
  · rw [h0, pow_zero] at h2
    have hG1 : 1 ≤ G := by
      have := h1.trans h2
      rwa [div_le_one hG] at this
    rw [Dgap, hHR, h0]
    simp only [Nat.cast_zero, zero_mul, sub_zero]
    exact Real.log_nonneg hG1
  · refine Dgap_of S G 0 hG hHR hpos ?_
    rw [neg_zero, Real.exp_zero, mul_one]
    exact h1.trans h2

/-- Lemma 5.1 (`0 ∉ S`) -/
theorem lemma1_a (S : Finset (Ag p v)) (hS : IsLineUnion p v S) (hne : S.Nonempty)
    (h0 : (0 : Ag p v) ∉ S) (hp : p ≠ 2) : 1 / 4 ≤ Dgap p v S := by
  open scoped RealInnerProductSpace in
  obtain ⟨G, hG, hHR, hγ⟩ := bundle S hS
  have hθ := norm_uproj S hS
  have hb : 1 ≤ S.card := Finset.card_pos.2 hne
  have hb' : (0 : ℝ) < S.card := by exact_mod_cast hb
  have hθpos : 0 < (S.card : ℝ) / (p : ℝ) ^ v := div_pos hb' SPRegF.B_pos
  have hp3 : (3 : ℝ) ≤ p := by
    have h2 := (Fact.out : p.Prime).two_le
    have : p ≠ 2 := hp
    have : 3 ≤ p := by omega
    exact_mod_cast this
  have hneg : ∀ x y, inner ℝ (SPRegLat.uproj (VS p v S) x) (SPRegLat.uproj (VS p v S) y) ≠
      -((S.card : ℝ) / (p : ℝ) ^ v) := by
    intro x y h
    rw [SPRegF.inner_uproj_uproj S (VS p v S) (VS_iff S) hS, SPRegF.κ] at h
    have hB := SPRegF.B_pos (p := p) (v := v)
    have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
    rw [div_eq_iff (by positivity)] at h
    have hc : (0 : ℝ) ≤ SPRegF.cnt S (x - y) := Nat.cast_nonneg _
    have : (p : ℝ) * SPRegF.cnt S (x - y) = (2 - p) * S.card := by
      field_simp at h
      nlinarith
    nlinarith
  have hno : ¬ ∃ w : VS p v S, ∀ x, inner ℝ (SPRegLat.uproj (VS p v S) x) w = (1 : ℝ) := by
    rintro ⟨w, hw⟩
    apply h0
    refine SPRegF.zero_mem_of_one S (VS p v S) (VS_iff S) hS ?_
    have : (w : RE p v) = WithLp.toLp 2 (fun _ => (1 : ℝ)) := by
      ext x
      rw [← SPRegLat.inner_uproj, hw x]
    rw [← this]
    exact w.2
  have key := SPRegGeom.lemma1a_core hθ hθpos hγ
    (SPRegGeom.span_of_frame (frame_uproj S)) hneg hno
  have h43 : Real.exp (-Real.log (4 / 3)) = 3 / 4 := by
    rw [Real.exp_neg, Real.exp_log (by norm_num)]
    norm_num
  have hD := Dgap_of S G (Real.log (4 / 3)) hG hHR hb (le_of_le_of_eq key (by
    rw [finrank_VS S hS, h43]
    ring))
  -- `D ≥ log(4/3) > 1/4`
  have hlog := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 4 / 3 by norm_num)
  have h14 : (1 : ℝ) - (4 / 3)⁻¹ = 1 / 4 := by norm_num
  linarith

theorem lemma1_b (S : Finset (Ag p v)) (hS : IsLineUnion p v S)
    (h1 : 2 * (p : ℝ) ^ v / p ≤ S.card) (h2 : (S.card : ℝ) ≤ (p : ℝ) ^ v / 2) :
    (S.card : ℝ) / 40 ≤ Dgap p v S := by
  obtain ⟨G, hG, hHR, hγ⟩ := bundle S hS
  have hθ := norm_uproj S hS
  have hB := SPRegF.B_pos (p := p) (v := v)
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hb' : (0 : ℝ) < S.card := by
    have : 0 < 2 * (p : ℝ) ^ v / p := by positivity
    linarith
  have hb : 1 ≤ S.card := by exact_mod_cast hb'
  have hθpos : 0 < (S.card : ℝ) / (p : ℝ) ^ v := div_pos hb' hB
  have hp3 : (3 : ℝ) ≤ p := by
    have h12 : 2 * (p : ℝ) ^ v / p ≤ (p : ℝ) ^ v / 2 := h1.trans h2
    rw [div_le_div_iff₀ hp0 two_pos] at h12
    nlinarith
  have hcorr : ∀ x y, x ≠ y →
      |inner ℝ (SPRegLat.uproj (VS p v S) x) (SPRegLat.uproj (VS p v S) y)| ≤
        (S.card : ℝ) / (p : ℝ) ^ v / 2 := by
    intro x y hxy
    rw [SPRegF.inner_uproj_uproj S (VS p v S) (VS_iff S) hS, SPRegF.κ]
    have hu : x - y ≠ 0 := sub_ne_zero.2 hxy
    have hcu := SPRegF.cnt_univ (p := p) (v := v) (x - y) hu
    have hle : (SPRegF.cnt S (x - y) : ℝ) ≤ SPRegF.cnt Finset.univ (x - y) := by
      exact_mod_cast SPRegF.cnt_le S (x - y)
    have hc0 : (0 : ℝ) ≤ SPRegF.cnt S (x - y) := Nat.cast_nonneg _
    have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
    have hB2 : (p : ℝ) ^ v * 2 ≤ p * S.card := by
      rw [div_le_iff₀ hp0] at h1
      linarith
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < ((p : ℝ) - 1) * (p : ℝ) ^ v),
      div_le_iff₀ (by positivity), abs_le]
    constructor
    · have : (S.card : ℝ) / (p : ℝ) ^ v / 2 * (((p : ℝ) - 1) * (p : ℝ) ^ v) =
          S.card * ((p : ℝ) - 1) / 2 := by field_simp
      rw [this]
      nlinarith
    · have : (S.card : ℝ) / (p : ℝ) ^ v / 2 * (((p : ℝ) - 1) * (p : ℝ) ^ v) =
          S.card * ((p : ℝ) - 1) / 2 := by field_simp
      rw [this]
      nlinarith
  have hn : 2 * finrank ℝ (VS p v S) ≤ Fintype.card (Ag p v) := by
    rw [finrank_VS S hS]
    have : (2 * S.card : ℝ) ≤ (Fintype.card (Ag p v) : ℕ) := by rw [card_Ag']; linarith
    exact_mod_cast this
  have hr : 1 ≤ finrank ℝ (VS p v S) := by rw [finrank_VS S hS]; exact hb
  have key := SPRegGeom.lemma1b_core hθ hθpos hγ (frame_uproj S) hcorr hn hr
  refine Dgap_of S G (S.card / 40) hG hHR hb (le_of_le_of_eq key ?_)
  rw [finrank_VS S hS]
  ring_nf

/-- `H_{v,λ}(S) = H_R(S) + λ L_p (e - t)`, `e = [0 ∈ S]`, `t = (|S| - e)/(p^v - 1)` (§5, before Lemma 5.2) -/
def Hlam (lam : ℝ) (S : Finset (Ag p v)) : ℝ :=
  let e : ℝ := if (0 : Ag p v) ∈ S then 1 else 0
  let t : ℝ := (S.card - e) / ((p : ℝ) ^ v - 1)
  HR p v S + lam * Real.log p * (e - t)

end SPReg
end SpherePack
