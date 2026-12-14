import SpherePack.SPAux1

/-!
# The decomposition `F = c + ∑_ℓ f_ℓ ∘ ℓ` of real functions on `(ZMod p)^v`
-/

open Finset
noncomputable section
namespace SpherePack
namespace SPAux

open SPReg

variable {p : ℕ} [hp : Fact p.Prime] {v : ℕ}

/-- mean -/
def meanF (G : (Fin v → ZMod p) → ℝ) : ℝ := (∑ x, G x) / (p : ℝ) ^ v
/-- fibre sum along a line -/
def fibS (ℓ : Line p v) (G : (Fin v → ZMod p) → ℝ) (t : ZMod p) : ℝ :=
  ∑ x ∈ univ.filter (fun x => dot p v ℓ.1 x = t), G x
/-- the line component `f_ℓ` -/
def coefL (ℓ : Line p v) (G : (Fin v → ZMod p) → ℝ) (t : ZMod p) : ℝ :=
  fibS ℓ G t / (p : ℝ) ^ (v - 1) - meanF G
/-- synthesis `c + ∑_ℓ f_ℓ(ℓ ·)` -/
def synth (c : ℝ) (f : Line p v → ZMod p → ℝ) : (Fin v → ZMod p) → ℝ :=
  fun y => c + ∑ ℓ : Line p v, f ℓ (dot p v ℓ.1 y)

lemma p_pos' : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
lemma p_ne' : (p : ℝ) ≠ 0 := p_pos'.ne'

lemma sum_dot_real (ℓ : Line p v) (φ : ZMod p → ℝ) :
    ∑ x : Fin v → ZMod p, φ (dot p v ℓ.1 x) = (p : ℝ) ^ (v - 1) * ∑ t, φ t := by
  rw [sum_dot, nsmul_eq_mul]; push_cast; ring

lemma sum_dot2_real {ℓ ℓ' : Line p v} (h : ℓ ≠ ℓ') (φ : ZMod p → ZMod p → ℝ) :
    ∑ x : Fin v → ZMod p, φ (dot p v ℓ.1 x) (dot p v ℓ'.1 x) =
      (p : ℝ) ^ (v - 2) * ∑ s, ∑ t, φ s t := by
  rw [sum_dot2 h, nsmul_eq_mul]; push_cast; ring

lemma one_le_v_of_line (ℓ : Line p v) : 1 ≤ v := by
  obtain ⟨i, _⟩ := canonical_first ℓ.2
  have := i.2; omega

lemma card_dot_zero_vec (z : Fin v → ZMod p) :
    (univ.filter (fun w : Fin v → ZMod p => dot p v w z = 0)).card =
      if z = 0 then p ^ v else p ^ (v - 1) := by
  split_ifs with hz
  · subst hz
    rw [Finset.filter_true_of_mem (fun w _ => by simp [dot]), card_univ, Fintype.card_fun,
      ZMod.card, Fintype.card_fin]
  · obtain ⟨ℓ, hℓ, μ, hμ, rfl⟩ := exists_canonical hz
    have : ∀ w : Fin v → ZMod p, dot p v w (μ • ℓ) = 0 ↔ dot p v ℓ w = 0 := by
      intro w
      rw [dot_comm, dot_smul_left]
      simp [hμ]
    simp_rw [this]
    exact card_dot_fiber ⟨ℓ, hℓ⟩ 0

lemma card_lines_dot_zero (z : Fin v → ZMod p) :
    ((univ.filter (fun ℓ : Line p v => dot p v ℓ.1 z = 0)).card : ℝ) * ((p : ℝ) - 1) =
      (if z = 0 then (p : ℝ) ^ v else (p : ℝ) ^ (v - 1)) - 1 := by
  have h := card_nonzero_eq (v := v) (p := p) (fun w => dot p v w z = 0) (fun w μ hμ => by
    simp only [dot_smul_left]; simp [hμ])
  have h2 : (univ.filter (fun w : Fin v → ZMod p => w ≠ 0 ∧ dot p v w z = 0)).card =
      (univ.filter (fun w : Fin v → ZMod p => dot p v w z = 0)).card - 1 := by
    have : univ.filter (fun w : Fin v → ZMod p => w ≠ 0 ∧ dot p v w z = 0) =
        (univ.filter (fun w : Fin v → ZMod p => dot p v w z = 0)).erase 0 := by
      ext w; simp [and_comm]
    rw [this, card_erase_of_mem]
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, by simp [dot]⟩
  rw [h2, card_dot_zero_vec] at h
  have hp1 : 1 ≤ p := hp.out.one_lt.le
  have hpv : ∀ n, 1 ≤ p ^ n := fun n => Nat.one_le_pow _ _ hp.out.pos
  split_ifs at h ⊢ with hz
  · have := congrArg (fun n : ℕ => (n : ℝ)) h
    push_cast [Nat.cast_sub hp1, Nat.cast_sub (hpv v)] at this
    linarith
  · have := congrArg (fun n : ℕ => (n : ℝ)) h
    push_cast [Nat.cast_sub hp1, Nat.cast_sub (hpv (v - 1))] at this
    linarith

lemma card_line_real (v : ℕ) : (Fintype.card (Line p v) : ℝ) * ((p : ℝ) - 1) = (p : ℝ) ^ v - 1 := by
  have h := card_line_mul (p := p) v
  have hp1 : 1 ≤ p := hp.out.one_lt.le
  have := congrArg (fun n : ℕ => (n : ℝ)) h
  push_cast [Nat.cast_sub hp1, Nat.cast_sub (Nat.one_le_pow v p hp.out.pos)] at this
  linarith

/-- `∑_ℓ fibS_ℓ G (ℓ y) = (#lines in a hyperplane) ∑ G + p^{v-1} G y` (times `p - 1`) -/
lemma sum_fibS_lin (G : (Fin v → ZMod p) → ℝ) (y : Fin v → ZMod p) :
    (∑ ℓ : Line p v, fibS ℓ G (dot p v ℓ.1 y)) * ((p : ℝ) - 1) =
      ((p : ℝ) ^ (v - 1) - 1) * ∑ x, G x + ((p : ℝ) ^ v - (p : ℝ) ^ (v - 1)) * G y := by
  simp only [fibS]
  simp_rw [Finset.sum_filter]
  rw [Finset.sum_comm]
  have key : ∀ x : Fin v → ZMod p,
      (∑ ℓ : Line p v, if dot p v ℓ.1 x = dot p v ℓ.1 y then G x else 0) * ((p : ℝ) - 1) =
        ((p : ℝ) ^ (v - 1) - 1) * G x + if x = y then ((p : ℝ) ^ v - (p : ℝ) ^ (v - 1)) * G x else 0 := by
    intro x
    rw [← Finset.sum_filter, sum_const, nsmul_eq_mul]
    have hc := card_lines_dot_zero (p := p) (x - y)
    have hfeq : univ.filter (fun ℓ : Line p v => dot p v ℓ.1 x = dot p v ℓ.1 y) =
        univ.filter (fun ℓ : Line p v => dot p v ℓ.1 (x - y) = 0) := by
      ext ℓ
      simp only [mem_filter, mem_univ, true_and]
      have : dot p v ℓ.1 (x - y) = dot p v ℓ.1 x - dot p v ℓ.1 y := by
        simp [dot, mul_sub, Finset.sum_sub_distrib]
      rw [this, sub_eq_zero]
    rw [hfeq]
    by_cases hxy : x = y
    · subst hxy
      simp only [sub_self, if_true] at hc ⊢
      rw [mul_comm _ (G x), mul_assoc, hc]; ring
    · have : x - y ≠ 0 := sub_ne_zero.mpr hxy
      simp only [this, if_false, hxy] at hc ⊢
      rw [mul_comm _ (G x), mul_assoc, hc]; ring
  rw [Finset.sum_mul, sum_congr rfl (fun x _ => key x), sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_ite_eq']
  simp

/-- reconstruction `G = c + ∑ f_ℓ ∘ ℓ` -/
lemma synth_dec (hv : 1 ≤ v) (G : (Fin v → ZMod p) → ℝ) :
    synth (meanF G) (fun ℓ => coefL ℓ G) = G := by
  funext y
  simp only [synth, coefL, Finset.sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul,
    ← Finset.sum_div]
  have h1 := sum_fibS_lin G y
  have h2 := card_line_real (p := p) v
  have hp1 : (p : ℝ) - 1 ≠ 0 := by
    have : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
    linarith
  have hpv : (p : ℝ) ^ v = p * (p : ℝ) ^ (v - 1) := by
    rw [← pow_succ']; congr 1; omega
  have hpv0 : (p : ℝ) ^ (v - 1) ≠ 0 := pow_ne_zero _ p_ne'
  have hS : ∑ ℓ : Line p v, fibS ℓ G (dot p v ℓ.1 y) =
      (((p : ℝ) ^ (v - 1) - 1) * ∑ x, G x + ((p : ℝ) ^ v - (p : ℝ) ^ (v - 1)) * G y) / ((p : ℝ) - 1) := by
    rw [← h1]; field_simp
  have hN : (Fintype.card (Line p v) : ℝ) = ((p : ℝ) ^ v - 1) / ((p : ℝ) - 1) := by
    rw [← h2]; field_simp
  have hp0 : (p : ℝ) ≠ 0 := p_ne'
  rw [hS, hN, meanF, hpv]
  field_simp
  ring

lemma sum_synth_line (f : Line p v → ZMod p → ℝ) (hf : ∀ ℓ, ∑ t, f ℓ t = 0) (ℓ : Line p v) :
    ∑ y : Fin v → ZMod p, f ℓ (dot p v ℓ.1 y) = 0 := by
  rw [sum_dot_real, hf, mul_zero]

lemma meanF_synth (c : ℝ) (f : Line p v → ZMod p → ℝ) (hf : ∀ ℓ, ∑ t, f ℓ t = 0) :
    meanF (synth c f) = c := by
  simp only [meanF, synth, Finset.sum_add_distrib, sum_const, card_univ, Fintype.card_fun,
    ZMod.card, Fintype.card_fin, nsmul_eq_mul]
  rw [Finset.sum_comm, sum_eq_zero (fun ℓ _ => sum_synth_line f hf ℓ), add_zero]
  push_cast
  exact mul_div_cancel_left₀ c (pow_ne_zero v p_ne')

lemma fibS_line (ℓ₀ ℓ : Line p v) (φ : ZMod p → ℝ) (hφ : ∑ t, φ t = 0) (t : ZMod p) :
    fibS ℓ₀ (fun y => φ (dot p v ℓ.1 y)) t = if ℓ = ℓ₀ then (p : ℝ) ^ (v - 1) * φ t else 0 := by
  simp only [fibS]
  split_ifs with h
  · subst h
    rw [sum_congr rfl (fun x hx => by rw [(mem_filter.mp hx).2]), sum_const, card_dot_fiber,
      nsmul_eq_mul]
    push_cast; ring
  · rw [Finset.sum_filter]
    have := sum_dot2_real (Ne.symm h) (fun s s' => if s = t then φ s' else 0)
    rw [this]
    simp [Finset.sum_ite_eq', hφ]

lemma fibS_const (ℓ₀ : Line p v) (c : ℝ) (t : ZMod p) :
    fibS ℓ₀ (fun _ => c) t = (p : ℝ) ^ (v - 1) * c := by
  simp only [fibS, sum_const, card_dot_fiber, nsmul_eq_mul]; push_cast; ring

lemma fibS_add (ℓ₀ : Line p v) (G G' : (Fin v → ZMod p) → ℝ) (t : ZMod p) :
    fibS ℓ₀ (fun y => G y + G' y) t = fibS ℓ₀ G t + fibS ℓ₀ G' t := by
  simp [fibS, Finset.sum_add_distrib]

lemma fibS_sum {ι : Type*} (s : Finset ι) (ℓ₀ : Line p v) (G : ι → (Fin v → ZMod p) → ℝ)
    (t : ZMod p) : fibS ℓ₀ (fun y => ∑ i ∈ s, G i y) t = ∑ i ∈ s, fibS ℓ₀ (G i) t := by
  simp only [fibS]; rw [Finset.sum_comm]

lemma coefL_synth (c : ℝ) (f : Line p v → ZMod p → ℝ) (hf : ∀ ℓ, ∑ t, f ℓ t = 0)
    (ℓ₀ : Line p v) (t : ZMod p) : coefL ℓ₀ (synth c f) t = f ℓ₀ t := by
  have hv := one_le_v_of_line ℓ₀
  simp only [coefL, meanF_synth c f hf]
  have : fibS ℓ₀ (synth c f) t = (p : ℝ) ^ (v - 1) * c + (p : ℝ) ^ (v - 1) * f ℓ₀ t := by
    show fibS ℓ₀ (fun y => c + ∑ ℓ : Line p v, f ℓ (dot p v ℓ.1 y)) t = _
    rw [fibS_add, fibS_const, fibS_sum]
    rw [sum_congr rfl (fun ℓ _ => fibS_line ℓ₀ ℓ (f ℓ) (hf ℓ) t), Finset.sum_ite_eq']
    simp
  rw [this]
  field_simp [pow_ne_zero (v - 1) p_ne']
  ring

/-- the norm identity `⟨F, F'⟩ = p^v c c' + p^{v-1} ∑ ⟨f_ℓ, f'_ℓ⟩` -/
lemma inner_synth (c c' : ℝ) (f f' : Line p v → ZMod p → ℝ) (hf : ∀ ℓ, ∑ t, f ℓ t = 0)
    (hf' : ∀ ℓ, ∑ t, f' ℓ t = 0) :
    ∑ y, synth c f y * synth c' f' y =
      (p : ℝ) ^ v * c * c' + (p : ℝ) ^ (v - 1) * ∑ ℓ, ∑ t, f ℓ t * f' ℓ t := by
  set S : (Fin v → ZMod p) → ℝ := fun y => ∑ ℓ : Line p v, f ℓ (dot p v ℓ.1 y) with hSdef
  set S' : (Fin v → ZMod p) → ℝ := fun y => ∑ ℓ : Line p v, f' ℓ (dot p v ℓ.1 y) with hS'def
  have hsplit : ∀ y, synth c f y * synth c' f' y = c * c' + c * S' y + c' * S y + S y * S' y := by
    intro y; simp only [synth, hSdef, hS'def]; ring
  have hS0 : ∑ y, S y = 0 := by
    simp only [hSdef]; rw [Finset.sum_comm]
    exact sum_eq_zero (fun ℓ _ => sum_synth_line f hf ℓ)
  have hS0' : ∑ y, S' y = 0 := by
    simp only [hS'def]; rw [Finset.sum_comm]
    exact sum_eq_zero (fun ℓ _ => sum_synth_line f' hf' ℓ)
  have hSS : ∑ y, S y * S' y = (p : ℝ) ^ (v - 1) * ∑ ℓ, ∑ t, f ℓ t * f' ℓ t := by
    simp only [hSdef, hS'def, Finset.sum_mul_sum]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine sum_congr rfl (fun ℓ _ => ?_)
    rw [Finset.sum_comm, Finset.sum_eq_single ℓ]
    · exact sum_dot_real (φ := fun t => f ℓ t * f' ℓ t) ℓ
    · intro ℓ' _ hne
      rw [sum_dot2_real (Ne.symm hne) (fun s s' => f ℓ s * f' ℓ' s')]
      simp [← Finset.mul_sum, ← Finset.sum_mul, hf, hf']
    · simp
  rw [sum_congr rfl (fun y _ => hsplit y), sum_add_distrib, sum_add_distrib, sum_add_distrib]
  rw [show ∑ x : Fin v → ZMod p, c * S' x = c * ∑ x, S' x from (Finset.mul_sum _ _ _).symm,
    show ∑ x : Fin v → ZMod p, c' * S x = c' * ∑ x, S x from (Finset.mul_sum _ _ _).symm,
    hS0, hS0', hSS]
  simp [Fintype.card_fun, ZMod.card]
  ring

end SPAux
end SpherePack
