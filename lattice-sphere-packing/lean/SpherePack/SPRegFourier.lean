import SpherePack.SPRegLat

/-!
# The space `V_S` of real functions on `(ZMod p)^v` with Fourier support in a union of lines

For a union `S` of lines through `0` (closed under non-zero scalars), the orthogonal projection onto
`V_S` has the kernel `κ_S(x - y)` with `κ_S(u) = (p |S ∩ u^⊥| - |S|) / ((p - 1) p^v)`; hence
`dim V_S = |S|`, `V_S` is rational, `V_{Sᶜ} = V_Sᗮ`, and `⟨u_x, u_y⟩ = κ_S(x - y)` for the projected
coordinate vectors (§1.1, §1.2 of the proof).
-/

open Module Matrix Finset Real
open scoped InnerProductSpace RealInnerProductSpace

noncomputable section
namespace SpherePack
namespace SPRegF
open SPRegGram SPRegLat

set_option linter.unusedSectionVars false

abbrev Ag (p v : ℕ) := Fin v → ZMod p

variable {p v : ℕ} [hp : Fact p.Prime]

/-- the pairing -/
def dot (l x : Ag p v) : ZMod p := ∑ i, l i * x i

/-- unions of lines through `0` -/
def IsLU (S : Finset (Ag p v)) : Prop := ∀ l ∈ S, ∀ c : ZMod p, c ≠ 0 → c • l ∈ S

lemma dot_add_right (l x y : Ag p v) : dot l (x + y) = dot l x + dot l y := by
  simp [dot, mul_add, Finset.sum_add_distrib]

lemma dot_neg_right (l x : Ag p v) : dot l (-x) = -dot l x := by
  simp [dot, Finset.sum_neg_distrib]

lemma dot_sub_right (l x y : Ag p v) : dot l (x - y) = dot l x - dot l y := by
  rw [sub_eq_add_neg, dot_add_right, dot_neg_right, ← sub_eq_add_neg]

lemma dot_comm (l x : Ag p v) : dot l x = dot x l := by
  simp [dot, mul_comm]

lemma dot_sub_left (l m x : Ag p v) : dot (l - m) x = dot l x - dot m x := by
  rw [dot_comm, dot_sub_right, dot_comm x, dot_comm x]

lemma dot_smul_left (c : ZMod p) (l x : Ag p v) : dot (c • l) x = c * dot l x := by
  simp [dot, Finset.mul_sum, mul_assoc]

lemma dot_smul_right (c : ZMod p) (l x : Ag p v) : dot l (c • x) = c * dot l x := by
  rw [dot_comm, dot_smul_left, dot_comm]

lemma dot_zero_right (l : Ag p v) : dot l 0 = 0 := by simp [dot]

lemma dot_zero_left (x : Ag p v) : dot 0 x = 0 := by simp [dot]

/-! ### The character `ψ(u) = exp(2πi u/p)` -/

/-- the standard character of `ZMod p` -/
def ψ (u : ZMod p) : ℂ := ZMod.stdAddChar u

lemma ψ_add (a b : ZMod p) : ψ (a + b) = ψ a * ψ b := AddChar.map_add_eq_mul _ a b

lemma ψ_zero : ψ (0 : ZMod p) = 1 := AddChar.map_zero_eq_one _

lemma ψ_one_ne : ψ (1 : ZMod p) ≠ 1 := by
  intro h
  have : (1 : ZMod p) = 0 := ZMod.injective_stdAddChar (h.trans (ψ_zero (p := p)).symm)
  exact one_ne_zero this

lemma ψ_eq (u : ZMod p) :
    ψ u = Complex.exp (((2 * Real.pi * (u.val : ℝ) / p : ℝ) : ℂ) * Complex.I) := by
  simp only [ψ, ZMod.stdAddChar_apply, ZMod.toCircle_apply]
  congr 1
  push_cast
  ring

lemma sum_ψ_hom {G : Type*} [AddCommGroup G] [Fintype G] (φ : G →+ ZMod p) (g0 : G)
    (h0 : φ g0 = 1) : ∑ g, ψ (φ g) = 0 := by
  have hshift : ∑ g, ψ (φ (g + g0)) = ∑ g, ψ (φ g) :=
    Fintype.sum_equiv (Equiv.addRight g0) _ _ (fun _ => rfl)
  simp only [map_add, h0, ψ_add] at hshift
  rw [← Finset.sum_mul] at hshift
  have : (∑ g, ψ (φ g)) * (ψ (1 : ZMod p) - 1) = 0 := by rw [mul_sub, hshift, mul_one, sub_self]
  rcases mul_eq_zero.1 this with h | h
  · exact h
  · exact absurd (sub_eq_zero.1 h) ψ_one_ne

lemma card_Ag : Fintype.card (Ag p v) = p ^ v := by
  simp [Fintype.card_fun, ZMod.card]

/-- the additive hom `x ↦ ⟨l, x⟩` -/
def dotHom (l : Ag p v) : Ag p v →+ ZMod p where
  toFun := dot l
  map_zero' := dot_zero_right l
  map_add' := dot_add_right l

lemma sum_ψ_dot (l : Ag p v) : ∑ x, ψ (dot l x) = if l = 0 then (p : ℂ) ^ v else 0 := by
  split_ifs with hl
  · subst hl
    simp [dot_zero_left, ψ_zero, card_Ag]
  · obtain ⟨i, hi⟩ : ∃ i, l i ≠ 0 := by
      by_contra h
      push Not at h
      exact hl (funext h)
    refine sum_ψ_hom (dotHom l) (Pi.single i (l i)⁻¹) ?_
    simp [dotHom, dot, Pi.single_apply, mul_inv_cancel₀ hi]

lemma sum_ψ_mul (w : ZMod p) : ∑ c : ZMod p, ψ (c * w) = if w = 0 then (p : ℂ) else 0 := by
  split_ifs with hw
  · subst hw
    simp [ψ_zero, ZMod.card]
  · exact sum_ψ_hom (AddMonoidHom.mulRight w) w⁻¹ (by simp [inv_mul_cancel₀ hw])

lemma sum_ψ_mul_erase (w : ZMod p) :
    ∑ c ∈ Finset.univ.erase (0 : ZMod p), ψ (c * w) = (if w = 0 then (p : ℂ) else 0) - 1 := by
  rw [← sum_ψ_mul w, ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod p))]
  simp [ψ_zero]

/-! ### The defining condition and Fourier coefficients -/

/-- the condition defining `V_S` (as in `SPReg.VS`) -/
def InV (S : Finset (Ag p v)) (F : Eu (Ag p v)) : Prop :=
  ∀ l ∉ S, ∑ x, F x * Real.cos (2 * π * ((dot l x).val : ℝ) / p) = 0 ∧
    ∑ x, F x * Real.sin (2 * π * ((dot l x).val : ℝ) / p) = 0

/-- Fourier coefficients -/
def fhat (F : Eu (Ag p v)) (l : Ag p v) : ℂ := ∑ x, (F x : ℂ) * ψ (dot l x)

lemma fhat_re (F : Eu (Ag p v)) (l : Ag p v) :
    (fhat F l).re = ∑ x, F x * Real.cos (2 * π * ((dot l x).val : ℝ) / p) := by
  simp only [fhat, Complex.re_sum, ψ_eq, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]

lemma fhat_im (F : Eu (Ag p v)) (l : Ag p v) :
    (fhat F l).im = ∑ x, F x * Real.sin (2 * π * ((dot l x).val : ℝ) / p) := by
  simp only [fhat, Complex.im_sum, ψ_eq, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]

lemma inV_iff (S : Finset (Ag p v)) (F : Eu (Ag p v)) :
    InV S F ↔ ∀ l ∉ S, fhat F l = 0 := by
  constructor
  · intro h l hl
    apply Complex.ext
    · rw [fhat_re]; exact (h l hl).1
    · rw [fhat_im]; exact (h l hl).2
  · intro h l hl
    refine ⟨?_, ?_⟩
    · rw [← fhat_re, h l hl, Complex.zero_re]
    · rw [← fhat_im, h l hl, Complex.zero_im]

lemma inversion (F : Eu (Ag p v)) (y : Ag p v) :
    (F y : ℂ) = (∑ l, fhat F l * ψ (-dot l y)) / (p : ℂ) ^ v := by
  have hB : (p : ℂ) ^ v ≠ 0 := pow_ne_zero _ (by exact_mod_cast hp.out.ne_zero)
  have : ∑ l, fhat F l * ψ (-dot l y) = (F y : ℂ) * (p : ℂ) ^ v := by
    simp only [fhat, Finset.sum_mul]
    rw [Finset.sum_comm]
    have e : ∀ x, ∑ l, (F x : ℂ) * ψ (dot l x) * ψ (-dot l y) =
        (F x : ℂ) * (if x - y = 0 then (p : ℂ) ^ v else 0) := by
      intro x
      rw [← sum_ψ_dot (x - y), Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [mul_assoc, ← ψ_add, dot_comm (x - y) l, dot_sub_right, sub_eq_add_neg]
    simp only [e, sub_eq_zero, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [this, mul_div_assoc, div_self hB, mul_one]

/-! ### The kernel -/

variable (S : Finset (Ag p v))

/-- `|S ∩ u^⊥|` -/
def cnt (u : Ag p v) : ℕ := (S.filter (fun l => dot l u = 0)).card

/-- the kernel of the projection onto `V_S` -/
def κ (u : Ag p v) : ℝ := ((p : ℝ) * cnt S u - S.card) / (((p : ℝ) - 1) * (p : ℝ) ^ v)

lemma p_sub_one_pos : (0 : ℝ) < (p : ℝ) - 1 := by
  have := hp.out.two_le
  have : (2 : ℝ) ≤ p := by exact_mod_cast this
  linarith

lemma B_pos : (0 : ℝ) < (p : ℝ) ^ v := pow_pos (by exact_mod_cast hp.out.pos) _

lemma κ_cast (hS : IsLU S) (u : Ag p v) :
    (κ S u : ℂ) = (∑ l ∈ S, ψ (dot l u)) / (p : ℂ) ^ v := by
  have hbij : ∀ c : ZMod p, c ≠ 0 →
      ∑ l ∈ S, ψ (dot l u) = ∑ l ∈ S, ψ (c * dot l u) := by
    intro c hc
    refine Finset.sum_nbij' (fun l => c⁻¹ • l) (fun l => c • l)
      (fun l hl => hS l hl c⁻¹ (inv_ne_zero hc)) (fun l hl => hS l hl c hc)
      (fun l _ => ?_) (fun l _ => ?_) (fun l _ => ?_)
    · simp [smul_smul, mul_inv_cancel₀ hc]
    · simp [smul_smul, inv_mul_cancel₀ hc]
    · rw [dot_smul_left, ← mul_assoc, mul_inv_cancel₀ hc, one_mul]
  have key : ((p : ℂ) - 1) * ∑ l ∈ S, ψ (dot l u) = (p : ℂ) * cnt S u - S.card := by
    have h1 : ∑ c ∈ Finset.univ.erase (0 : ZMod p), ∑ l ∈ S, ψ (dot l u) =
        ((p : ℂ) - 1) * ∑ l ∈ S, ψ (dot l u) := by
      rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
        ZMod.card, nsmul_eq_mul, Nat.cast_sub hp.out.one_le]
      push_cast
      ring
    rw [← h1, Finset.sum_congr rfl (fun c hc => hbij c (Finset.ne_of_mem_erase hc)),
      Finset.sum_comm]
    simp only [sum_ψ_mul_erase, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, cnt]
    ring
  have hp1 : (p : ℂ) - 1 ≠ 0 := by
    have := p_sub_one_pos (p := p)
    exact_mod_cast this.ne'
  have hB : (p : ℂ) ^ v ≠ 0 := pow_ne_zero _ (by exact_mod_cast hp.out.ne_zero)
  rw [κ]
  push_cast
  rw [← key, mul_div_mul_left _ _ hp1]

lemma cnt_zero : cnt S 0 = S.card := by
  simp [cnt, dot_zero_right]

lemma κ_zero : κ S 0 = S.card / (p : ℝ) ^ v := by
  rw [κ, cnt_zero]
  have := p_sub_one_pos (p := p)
  have := B_pos (p := p) (v := v)
  field_simp

lemma cnt_neg (u : Ag p v) : cnt S (-u) = cnt S u := by
  simp [cnt, dot_neg_right]

lemma κ_neg (u : Ag p v) : κ S (-u) = κ S u := by
  rw [κ, κ, cnt_neg]

lemma isLU_compl (hS : IsLU S) : IsLU Sᶜ := by
  intro l hl c hc
  rw [Finset.mem_compl] at hl ⊢
  intro h
  apply hl
  have := hS _ h c⁻¹ (inv_ne_zero hc)
  rwa [smul_smul, inv_mul_cancel₀ hc, one_smul] at this

lemma κ_compl (hS : IsLU S) (u : Ag p v) : κ Sᶜ u + κ S u = if u = 0 then 1 else 0 := by
  apply Complex.ofReal_injective
  push_cast
  rw [κ_cast _ (isLU_compl S hS), κ_cast S hS, ← add_div, Finset.sum_compl_add_sum]
  have h := sum_ψ_dot u
  have : ∑ l, ψ (dot l u) = ∑ x, ψ (dot u x) :=
    Finset.sum_congr rfl fun l _ => by rw [dot_comm]
  rw [this, h]
  have hB : (p : ℂ) ^ v ≠ 0 := pow_ne_zero _ (by exact_mod_cast hp.out.ne_zero)
  split_ifs <;> simp [hB]

/-- the hyperplane count: `p · |u^⊥| = p^v` for `u ≠ 0` -/
lemma cnt_univ (u : Ag p v) (hu : u ≠ 0) : (p : ℝ) * cnt Finset.univ u = (p : ℝ) ^ v := by
  apply Complex.ofReal_injective
  push_cast
  have h1 : ∑ l : Ag p v, ∑ c : ZMod p, ψ (c * dot l u) = (p : ℂ) * cnt Finset.univ u := by
    simp only [sum_ψ_mul]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, cnt]
    ring
  have h2 : ∑ l : Ag p v, ∑ c : ZMod p, ψ (c * dot l u) = (p : ℂ) ^ v := by
    rw [Finset.sum_comm]
    have e : ∀ c : ZMod p, ∑ l : Ag p v, ψ (c * dot l u) = if c = 0 then (p : ℂ) ^ v else 0 := by
      intro c
      have : ∑ l : Ag p v, ψ (c * dot l u) = ∑ l, ψ (dot (c • u) l) :=
        Finset.sum_congr rfl fun l _ => by rw [dot_comm (c • u), dot_smul_right]
      rw [this, sum_ψ_dot]
      congr 1
      simp [smul_eq_zero, hu]
    simp only [e, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [← h1, h2]

lemma cnt_le (u : Ag p v) : cnt S u ≤ cnt Finset.univ u :=
  Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ S))

/-- `|S| ≥ p - 1` for the complement of a union of lines missing a non-zero vector -/
lemma card_compl_ge (hS : IsLU S) (l : Ag p v) (hl : l ∉ S) (hl0 : l ≠ 0) :
    p - 1 ≤ (Sᶜ).card := by
  have hsub : (Finset.univ.erase (0 : ZMod p)).image (fun c => c • l) ⊆ Sᶜ := by
    intro y hy
    rw [Finset.mem_image] at hy
    obtain ⟨c, hc, rfl⟩ := hy
    exact isLU_compl S hS l (Finset.mem_compl.2 hl) c (Finset.ne_of_mem_erase hc)
  have hinj : Set.InjOn (fun c : ZMod p => c • l) ↑(Finset.univ.erase (0 : ZMod p)) := by
    intro c _ c' _ h
    exact smul_left_injective (ZMod p) hl0 h
  have := Finset.card_le_card hsub
  rw [Finset.card_image_of_injOn hinj, Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_univ, ZMod.card] at this
  exact this

/-! ### The projection -/

/-- the projection onto `V_S` -/
def Pj : Eu (Ag p v) →ₗ[ℝ] Eu (Ag p v) where
  toFun F := WithLp.toLp 2 (fun y => ∑ x, κ S (x - y) * F x)
  map_add' F G := by
    ext y
    simp [mul_add, Finset.sum_add_distrib]
  map_smul' a F := by
    ext y
    simp [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring

lemma Pj_apply (F : Eu (Ag p v)) (y : Ag p v) : Pj S F y = ∑ x, κ S (x - y) * F x := rfl

lemma Pj_cast (hS : IsLU S) (F : Eu (Ag p v)) (y : Ag p v) :
    ((Pj S F y : ℝ) : ℂ) = (∑ l ∈ S, fhat F l * ψ (-dot l y)) / (p : ℂ) ^ v := by
  rw [Pj_apply]
  push_cast
  simp only [κ_cast S hS, fhat, Finset.sum_mul, Finset.sum_div, div_mul_eq_mul_div]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun x _ => ?_
  rw [dot_sub_right, sub_eq_add_neg, ψ_add]
  ring

lemma Pj_fix (hS : IsLU S) (F : Eu (Ag p v)) (hF : ∀ l ∉ S, fhat F l = 0) : Pj S F = F := by
  ext y
  apply Complex.ofReal_injective
  rw [Pj_cast S hS, inversion F y]
  congr 1
  refine Finset.sum_subset (Finset.subset_univ S) fun l _ hl => ?_
  rw [hF l hl, zero_mul]

lemma fhat_Pj (hS : IsLU S) (F : Eu (Ag p v)) (m : Ag p v) :
    fhat (Pj S F) m = if m ∈ S then fhat F m else 0 := by
  have hB : (p : ℂ) ^ v ≠ 0 := pow_ne_zero _ (by exact_mod_cast hp.out.ne_zero)
  have e1 : fhat (Pj S F) m =
      ∑ l ∈ S, fhat F l * ((∑ y, ψ (dot (m - l) y)) / (p : ℂ) ^ v) := by
    rw [fhat]
    simp_rw [Pj_cast S hS F]
    rw [Finset.sum_congr rfl (fun y _ => by rw [Finset.sum_div, Finset.sum_mul])]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Finset.sum_div, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [dot_sub_left, sub_eq_add_neg, add_comm, ψ_add]
    ring
  rw [e1]
  simp only [sum_ψ_dot, sub_eq_zero]
  simp only [ite_div, zero_div, div_self hB, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq]

lemma inner_Pj (F G : Eu (Ag p v)) : ⟪Pj S F, G⟫_ℝ = ⟪F, Pj S G⟫_ℝ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Pj_apply]
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  rw [show y - x = -(x - y) by abel, κ_neg]
  ring

lemma Pj_single (x y : Ag p v) : Pj S (EuclideanSpace.single x 1) y = κ S (x - y) := by
  rw [Pj_apply]
  simp

/-! ### Consequences for a submodule given by the defining condition -/

variable (V : Submodule ℝ (Eu (Ag p v))) (hV : ∀ F, F ∈ V ↔ InV S F) (hS : IsLU S)
include hV

lemma mem_V_iff (F : Eu (Ag p v)) : F ∈ V ↔ ∀ l ∉ S, fhat F l = 0 :=
  (hV F).trans (inV_iff S F)

include hS

lemma Pj_mem (F : Eu (Ag p v)) : Pj S F ∈ V := by
  rw [mem_V_iff S V hV]
  intro l hl
  rw [fhat_Pj S hS, ite_eq_right_iff.2 (fun h => absurd h hl)]

lemma Pj_of_mem (F : Eu (Ag p v)) (hF : F ∈ V) : Pj S F = F :=
  Pj_fix S hS F ((mem_V_iff S V hV F).1 hF)

lemma starProjection_eq (F : Eu (Ag p v)) : V.starProjection F = Pj S F := by
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero (Pj_mem S V hV hS F) ?_
  intro G hG
  rw [inner_sub_left, inner_Pj, Pj_of_mem S V hV hS G hG, sub_self]

lemma uproj_coe (x : Ag p v) : (uproj V x : Eu (Ag p v)) = Pj S (EuclideanSpace.single x 1) :=
  starProjection_eq S V hV hS _

lemma inner_uproj_uproj (x y : Ag p v) : ⟪uproj V x, uproj V y⟫_ℝ = κ S (x - y) := by
  rw [inner_uproj, uproj_coe S V hV hS, Pj_single, show y - x = -(x - y) by abel, κ_neg]

lemma finrank_V : finrank ℝ V = S.card := by
  have hP : LinearMap.IsProj V (Pj S) :=
    ⟨fun F => Pj_mem S V hV hS F, fun F hF => Pj_of_mem S V hV hS F hF⟩
  have h1 := hP.trace
  let b := (EuclideanSpace.basisFun (Ag p v) ℝ).toBasis
  rw [LinearMap.trace_eq_matrix_trace ℝ b] at h1
  have h2 : Matrix.trace (LinearMap.toMatrix b b (Pj S)) = S.card := by
    simp only [Matrix.trace, Matrix.diag, LinearMap.toMatrix_apply, b,
      OrthonormalBasis.coe_toBasis, OrthonormalBasis.coe_toBasis_repr_apply,
      EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr, Pj_single, sub_self, κ_zero,
      Finset.sum_const, Finset.card_univ, card_Ag, nsmul_eq_mul]
    push_cast
    field_simp [(B_pos (p := p) (v := v)).ne']
  have := h1.symm.trans h2
  exact_mod_cast this

lemma isRat_V : IsRat V := by
  intro F hF
  have hF' : F = ∑ x, F x • Pj S (EuclideanSpace.single x 1) := by
    conv_lhs => rw [← Pj_of_mem S V hV hS F hF]
    ext y
    rw [WithLp.ofLp_sum]
    simp only [Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, Pj_apply]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Pj_apply, Pj_single]
    ring
  rw [hF']
  refine Submodule.sum_mem _ fun x _ => Submodule.smul_mem _ _ ?_
  -- `Pj e_x` is a rational multiple of an integer vector of `V`
  let z : Ag p v → ℤ := fun y => (p : ℤ) * cnt S (x - y) - S.card
  have hpos : (0 : ℝ) < ((p : ℝ) - 1) * (p : ℝ) ^ v := mul_pos p_sub_one_pos B_pos
  have hz : Pj S (EuclideanSpace.single x 1) = (((p : ℝ) - 1) * (p : ℝ) ^ v)⁻¹ • castL z := by
    ext y
    rw [Pj_single, PiLp.smul_apply, castL_apply, κ, smul_eq_mul]
    simp only [z]
    push_cast
    field_simp
  have hzV : castL z ∈ V := by
    have : castL z = (((p : ℝ) - 1) * (p : ℝ) ^ v) • Pj S (EuclideanSpace.single x 1) := by
      rw [hz, smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]
    rw [this]
    exact V.smul_mem _ (Pj_mem S V hV hS _)
  rw [hz]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨hzV, castL_mem_Zp z⟩)

lemma mem_orth_iff (F : Eu (Ag p v)) : F ∈ Vᗮ ↔ Pj S F = 0 := by
  constructor
  · intro hF
    have h1 : ⟪Pj S F, Pj S F⟫_ℝ = 0 := by
      rw [inner_Pj, Pj_of_mem S V hV hS _ (Pj_mem S V hV hS F), real_inner_comm]
      exact (Submodule.mem_orthogonal V F).1 hF _ (Pj_mem S V hV hS F)
    exact inner_self_eq_zero.1 h1
  · intro h
    rw [Submodule.mem_orthogonal]
    intro G hG
    rw [← Pj_of_mem S V hV hS G hG, inner_Pj, h, inner_zero_right]

lemma compl_V (V' : Submodule ℝ (Eu (Ag p v))) (hV' : ∀ F, F ∈ V' ↔ InV Sᶜ F) : V' = Vᗮ := by
  have hSc := isLU_compl S hS
  have hPc : ∀ F, Pj Sᶜ F = F - Pj S F := by
    intro F
    ext y
    simp only [Pj_apply, PiLp.sub_apply]
    have : ∀ x, κ Sᶜ (x - y) * F x = (if x - y = 0 then 1 else 0) * F x - κ S (x - y) * F x := by
      intro x
      rw [← κ_compl S hS]
      ring
    simp only [this, Finset.sum_sub_distrib, sub_eq_zero, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  ext F
  rw [mem_orth_iff S V hV hS]
  constructor
  · intro hF
    have := Pj_of_mem Sᶜ V' hV' hSc F hF
    rw [hPc] at this
    have h2 : F - Pj S F - F = 0 := by rw [this, sub_self]
    rwa [sub_sub_cancel_left, neg_eq_zero] at h2
  · intro h
    have := Pj_mem Sᶜ V' hV' hSc F
    rwa [hPc, h, sub_zero] at this

lemma zero_mem_of_one (h1 : (WithLp.toLp 2 (fun _ => (1 : ℝ)) : Eu (Ag p v)) ∈ V) :
    (0 : Ag p v) ∈ S := by
  by_contra h0
  have := (mem_V_iff S V hV _).1 h1 0 h0
  simp only [fhat, PiLp.toLp_apply, Complex.ofReal_one, one_mul, dot_zero_left, ψ_zero,
    Finset.sum_const, Finset.card_univ, card_Ag, nsmul_eq_mul, mul_one] at this
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  exact pow_ne_zero v hp0 (by exact_mod_cast this)

end SPRegF
end SpherePack
