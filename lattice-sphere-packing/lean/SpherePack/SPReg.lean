import SpherePack.Defs
import SpherePack.SPRegFourier
import SpherePack.SPRegGeom
import SpherePack.SPRegAna

/-!
# Sections of the regular representation (§1.1–1.3 of the proof, Lemmas 1, 2)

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

/-- (2) -/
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

/-- Lemma 1 -/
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
  refine Dgap_of S G (1 / 4) hG hHR hb (le_of_le_of_eq key ?_)
  rw [finrank_VS S hS]
  ring_nf

theorem lemma1_b (S : Finset (Ag p v)) (hS : IsLineUnion p v S)
    (h1 : 2 * (p : ℝ) ^ v / p ≤ S.card) (h2 : (S.card : ℝ) ≤ (p : ℝ) ^ v / 2) :
    (S.card : ℝ) / 192 ≤ Dgap p v S := by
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
  refine Dgap_of S G (S.card / 192) hG hHR hb (le_of_le_of_eq key ?_)
  rw [finrank_VS S hS]
  ring_nf

/-- `H_{v,λ}(S) = H_R(S) + λ L_p (e - t)`, `e = [0 ∈ S]`, `t = (|S| - e)/(p^v - 1)` (§1.3) -/
def Hlam (lam : ℝ) (S : Finset (Ag p v)) : ℝ :=
  let e : ℝ := if (0 : Ag p v) ∈ S then 1 else 0
  let t : ℝ := (S.card - e) / ((p : ℝ) ^ v - 1)
  HR p v S + lam * Real.log p * (e - t)

/-- Lemma 2 -/
theorem lemma2 : ∃ p₀ : ℕ, ∀ (p : ℕ) [Fact p.Prime], p₀ ≤ p → ∀ k : ℕ, 16 ≤ k →
    (k : ℝ) ≤ (p : ℝ) ^ ((1 : ℝ) / 10) →
    (∀ S : Finset (Ag p k), IsLineUnion p k S →
      let e : ℝ := if (0 : Ag p k) ∈ S then 1 else 0
      let A : ℝ := (p : ℝ) ^ k - 1
      let t : ℝ := (S.card - e) / A
      A * (t * Real.log (1 / t)) +
          Real.log p * ((k + 1 / 4) * e * (1 - t) + 1 / 4 * (1 - e) * t + 1 / 8 * t * (1 - t)) ≤
        Hlam p k (k - 1 / 2) S) ∧
    (∀ w : ℕ, 2 ≤ w → w ≤ k → ∀ S : Finset (Ag p w), IsLineUnion p w S →
      let e : ℝ := if (0 : Ag p w) ∈ S then 1 else 0
      let t : ℝ := (S.card - e) / ((p : ℝ) ^ w - 1)
      Real.log p * ((2 * w - 1 / 4) * e * (1 - t) + 1 / 4 * (1 - e) * t) ≤ Hlam p w (w - 1 / 4) S) := by
  obtain ⟨p₀, hp₀⟩ := SPRegAna.exists_p0
  refine ⟨p₀, fun p _ hp k hk hkp => ?_⟩
  obtain ⟨hp3, hL14, hrpow⟩ := hp₀ p hp
  have hp2 : p ≠ 2 := by
    intro h
    rw [h] at hp3
    norm_num at hp3
  -- the facts on sections used by both parts
  have facts : ∀ (w : ℕ) (S : Finset (Ag p w)), IsLineUnion p w S →
      let e : ℝ := if (0 : Ag p w) ∈ S then 1 else 0
      ((S.card : ℝ) + (Sᶜ).card = (p : ℝ) ^ w) ∧ (e = 0 ∨ e = 1) ∧ (e = 1 → 1 ≤ S.card) ∧
      (e = 0 → 1 ≤ (Sᶜ).card) ∧
      ((S.card : ℝ) * Real.log ((p : ℝ) ^ w / S.card) ≤ HR p w S) ∧
      (((Sᶜ).card : ℝ) * Real.log ((p : ℝ) ^ w / (Sᶜ).card) ≤ HR p w S) ∧
      (1 ≤ S.card → e = 0 → (S.card : ℝ) * Real.log ((p : ℝ) ^ w / S.card) + 1 / 4 ≤ HR p w S) ∧
      (2 * (p : ℝ) ^ w / p ≤ S.card → (S.card : ℝ) ≤ (p : ℝ) ^ w / 2 →
        (S.card : ℝ) * Real.log ((p : ℝ) ^ w / S.card) + S.card / 192 ≤ HR p w S) ∧
      (2 * (p : ℝ) ^ w / p ≤ (Sᶜ).card → ((Sᶜ).card : ℝ) ≤ (p : ℝ) ^ w / 2 →
        ((Sᶜ).card : ℝ) * Real.log ((p : ℝ) ^ w / (Sᶜ).card) + (Sᶜ).card / 192 ≤ HR p w S) ∧
      (((Sᶜ).card : ℝ) < p - 1 → (Sᶜ).card ≤ 1 ∧ ((Sᶜ).card = 1 → e = 0)) := by
    intro w S hS e
    have hSc : IsLineUnion p w Sᶜ := SPRegF.isLU_compl S hS
    have hcompl := HR_compl p w S hS
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have := Finset.card_add_card_compl S
      have h' : ((S.card + (Sᶜ).card : ℕ) : ℝ) = (Fintype.card (Ag p w) : ℕ) := by
        exact_mod_cast this
      rw [card_Ag'] at h'
      push_cast at h'
      exact h'
    · by_cases h : (0 : Ag p w) ∈ S <;> simp [e, h]
    · intro h
      have h0 : (0 : Ag p w) ∈ S := by
        by_contra hc
        simp [e, hc] at h
      exact Finset.card_pos.2 ⟨0, h0⟩
    · intro h
      have h0 : (0 : Ag p w) ∉ S := by
        intro hc
        simp [e, hc] at h
      exact Finset.card_pos.2 ⟨0, Finset.mem_compl.2 h0⟩
    · have := Dgap_nonneg p w S hS
      rw [Dgap] at this
      linarith
    · have := Dgap_nonneg p w Sᶜ hSc
      rw [Dgap, hcompl] at this
      linarith
    · intro h1 he0
      have h0 : (0 : Ag p w) ∉ S := by
        intro hc
        simp [e, hc] at he0
      have := lemma1_a p w S hS (Finset.card_pos.1 h1) h0 hp2
      rw [Dgap] at this
      linarith
    · intro h1 h2
      have := lemma1_b p w S hS h1 h2
      rw [Dgap] at this
      linarith
    · intro h1 h2
      have := lemma1_b p w Sᶜ hSc h1 h2
      rw [Dgap, hcompl] at this
      linarith
    · intro hlt
      have hsub : Sᶜ ⊆ {0} := by
        intro l hl
        rw [Finset.mem_singleton]
        by_contra hl0
        have := SPRegF.card_compl_ge S hS l (Finset.mem_compl.1 hl) hl0
        have : ((p - 1 : ℕ) : ℝ) ≤ (Sᶜ).card := by exact_mod_cast this
        rw [Nat.cast_sub (Fact.out : p.Prime).one_le, Nat.cast_one] at this
        linarith
      refine ⟨(Finset.card_le_card hsub).trans (Finset.card_singleton _).le, fun h1 => ?_⟩
      have heq : Sᶜ = {0} := Finset.eq_of_subset_of_card_le hsub (by rw [h1]; rfl)
      have h0 : (0 : Ag p w) ∉ S := by
        rw [← Finset.mem_compl, heq]
        exact Finset.mem_singleton_self _
      simp [e, h0]
  refine ⟨fun S hS => ?_, fun w hw2 hwk S hS => ?_⟩
  · intro e A t
    obtain ⟨hbr, he, hbe, hbe0, F2, F2c, F3, F4, F4c, F6⟩ := facts k S hS
    have hkL : (k : ℝ) * Real.log p ≤ p / 16 :=
      (mul_le_mul_of_nonneg_right hkp (Real.log_nonneg (by linarith))).trans hrpow
    exact SPRegAna.eq4_of_facts p k hp3 hL14 hkL hk S.card (Sᶜ).card hbr e (HR p k S) he hbe hbe0
      F2 F2c F3 F4 F4c F6 A t rfl rfl
  · intro e t
    obtain ⟨hbr, he, hbe, hbe0, F2, F2c, -, -, -, -⟩ := facts w S hS
    exact SPRegAna.eq5_of_facts p w hp3 hw2 S.card (Sᶜ).card hbr e (HR p w S) he hbe hbe0 F2 F2c
      t rfl

end SPReg
end SpherePack
