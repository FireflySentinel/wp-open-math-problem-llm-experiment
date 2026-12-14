import SpherePack.DigitSumAux2

/-!
# Digit sums: Paley–Zygmund for a block of digits and the group lower bound

For `m` digits, `#{u : Y_m(σ(u)) ≤ -√(m v/2)} ≥ p^m/48` (fourth moment and symmetry); splitting `k` digits
into `g` blocks of `m` and a remainder gives
`G(g⌊mc - √(mv/2)⌋ + ⌊rc⌋) ≥ p^k/(2·48^g)`.
-/

open Finset Real
noncomputable section
namespace SpherePack
namespace DigitSumAux

lemma cc_nonneg (p : ℕ) (hp : 1 ≤ p) : 0 ≤ cc p := by
  unfold cc; have : (1 : ℝ) ≤ p := by exact_mod_cast hp
  linarith

lemma vv_ge (p : ℕ) (hp : 1 ≤ p) : cc p ^ 2 / 3 ≤ vv p := by
  unfold cc vv; have : (1 : ℝ) ≤ p := by exact_mod_cast hp
  nlinarith

lemma vv_pos (p : ℕ) (hp : 2 ≤ p) : 0 < vv p := by
  unfold vv; have : (2 : ℝ) ≤ p := by exact_mod_cast hp
  nlinarith

lemma fourth_le (p : ℕ) (hp : 2 ≤ p) :
    (∑ d ∈ range p, ((d : ℝ) - cc p) ^ 4) / p ≤ cc p ^ 2 * vv p := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  rw [div_le_iff₀ hp0]
  have h : ∀ d ∈ range p, ((d : ℝ) - cc p) ^ 4 ≤ cc p ^ 2 * ((d : ℝ) - cc p) ^ 2 := by
    intro d hd
    have hd' := mem_range.1 hd
    have hdR : (d : ℝ) ≤ p - 1 := by
      have : d ≤ p - 1 := by omega
      have h := (Nat.cast_le (α := ℝ)).2 this
      rwa [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one] at h
    have hsq : ((d : ℝ) - cc p) ^ 2 ≤ cc p ^ 2 := by
      have := cc_nonneg p (by omega)
      unfold cc at this ⊢
      have : (0 : ℝ) ≤ d := Nat.cast_nonneg d
      nlinarith
    have e : ((d : ℝ) - cc p) ^ 4 = ((d : ℝ) - cc p) ^ 2 * ((d : ℝ) - cc p) ^ 2 := by ring
    rw [e]; exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
  calc ∑ d ∈ range p, ((d : ℝ) - cc p) ^ 4 ≤ ∑ d ∈ range p, cc p ^ 2 * ((d : ℝ) - cc p) ^ 2 := sum_le_sum h
    _ = cc p ^ 2 * (p * vv p) := by rw [← mul_sum, sum_sq_dev]
    _ = cc p ^ 2 * vv p * p := by ring

lemma S_Y4_le (p : ℕ) (hp : 2 ≤ p) (m : ℕ) (hm : 1 ≤ m) :
    S p m (fun t => Yc p m t ^ 4) ≤ 6 * (p : ℝ) ^ m * (m * vv p) ^ 2 := by
  rw [(moments p hp m).2.2.2]
  have hw := fourth_le p hp
  have hv := vv_ge p (by omega)
  have hv0 := vv_pos p hp
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hw' : (∑ d ∈ range p, ((d : ℝ) - cc p) ^ 4) / p ≤ 3 * vv p ^ 2 := by
    have : cc p ^ 2 * vv p ≤ 3 * vv p * vv p := mul_le_mul_of_nonneg_right (by linarith) hv0.le
    nlinarith
  have hpm : (0 : ℝ) < (p : ℝ) ^ m := by positivity
  have h1 : (m : ℝ) * ((∑ d ∈ range p, ((d : ℝ) - cc p) ^ 4) / p) + 3 * m * (m - 1) * vv p ^ 2 ≤
      6 * (m * vv p) ^ 2 := by
    have h2 : (m : ℝ) * ((∑ d ∈ range p, ((d : ℝ) - cc p) ^ 4) / p) ≤ m * (3 * vv p ^ 2) :=
      mul_le_mul_of_nonneg_left hw' (by positivity)
    have h3 : (m : ℝ) * (3 * vv p ^ 2) ≤ m * m * (3 * vv p ^ 2) := by
      have := mul_le_mul_of_nonneg_right hmR (by positivity : (0 : ℝ) ≤ m * (3 * vv p ^ 2))
      nlinarith
    nlinarith
  calc (p : ℝ) ^ m * ((m : ℝ) * ((∑ d ∈ range p, ((d : ℝ) - cc p) ^ 4) / p) + 3 * m * (m - 1) * vv p ^ 2)
      ≤ (p : ℝ) ^ m * (6 * (m * vv p) ^ 2) := mul_le_mul_of_nonneg_left h1 hpm.le
    _ = 6 * (p : ℝ) ^ m * (m * vv p) ^ 2 := by ring

lemma S_indicator (p k : ℕ) (P : ℤ → Prop) [DecidablePred P] :
    S p k (fun t => if P t then 1 else 0) = (((range (p ^ k)).filter (fun u => P (sig p u))).card : ℝ) := by
  unfold S; rw [← sum_boole]

/-- Paley–Zygmund for one block -/
theorem paley_zygmund (p : ℕ) (hp : 2 ≤ p) (m : ℕ) (hm : 1 ≤ m) :
    (p : ℝ) ^ m / 24 ≤ S p m (fun t => if m * vv p / 2 ≤ Yc p m t ^ 2 then 1 else 0) := by
  classical
  rw [S_indicator]
  set Z : ℕ → ℝ := fun u => Yc p m (sig p u) ^ 2 with hZ
  set a : ℝ := m * vv p / 2 with ha
  set A := (range (p ^ m)).filter (fun u => a ≤ Z u) with hA
  have hv0 := vv_pos p hp
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hpm : (0 : ℝ) < (p : ℝ) ^ m := by positivity
  have hsum : ∑ u ∈ range (p ^ m), Z u = (p : ℝ) ^ m * (m * vv p) := (moments p hp m).2.1
  have hsum2 : ∑ u ∈ range (p ^ m), Z u ^ 2 ≤ 6 * (p : ℝ) ^ m * (m * vv p) ^ 2 := by
    have := S_Y4_le p hp m hm
    unfold S at this
    calc ∑ u ∈ range (p ^ m), Z u ^ 2 = ∑ u ∈ range (p ^ m), Yc p m (sig p u) ^ 4 := by
          apply sum_congr rfl; intro u _; simp only [hZ]; ring
      _ ≤ _ := this
  have hsplit := sum_filter_add_sum_filter_not (range (p ^ m)) (fun u => a ≤ Z u) Z
  have hnot : ∑ u ∈ (range (p ^ m)).filter (fun u => ¬ a ≤ Z u), Z u ≤ (p : ℝ) ^ m * a := by
    calc ∑ u ∈ (range (p ^ m)).filter (fun u => ¬ a ≤ Z u), Z u
        ≤ ∑ u ∈ (range (p ^ m)).filter (fun u => ¬ a ≤ Z u), a :=
          sum_le_sum (fun u hu => (not_le.1 (mem_filter.1 hu).2).le)
      _ = ((range (p ^ m)).filter (fun u => ¬ a ≤ Z u)).card * a := by rw [sum_const, nsmul_eq_mul]
      _ ≤ (p : ℝ) ^ m * a := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          have := card_filter_le (range (p ^ m)) (fun u => ¬ a ≤ Z u)
          rw [card_range] at this
          exact_mod_cast this
  have hA1 : (p : ℝ) ^ m * (m * vv p) / 2 ≤ ∑ u ∈ A, Z u := by
    have : ∑ u ∈ A, Z u = (p : ℝ) ^ m * (m * vv p) - ∑ u ∈ (range (p ^ m)).filter (fun u => ¬ a ≤ Z u), Z u := by
      rw [← hsum, ← hsplit]; ring
    rw [this, ha] at *; linarith
  have hCS : (∑ u ∈ A, Z u) ^ 2 ≤ A.card * ∑ u ∈ A, Z u ^ 2 := sq_sum_le_card_mul_sum_sq
  have hA2 : ∑ u ∈ A, Z u ^ 2 ≤ ∑ u ∈ range (p ^ m), Z u ^ 2 :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun u _ _ => sq_nonneg _)
  have hpos : 0 < (p : ℝ) ^ m * (m * vv p) / 2 := by positivity
  have h1 : ((p : ℝ) ^ m * (m * vv p) / 2) ^ 2 ≤ A.card * (6 * (p : ℝ) ^ m * (m * vv p) ^ 2) := by
    calc ((p : ℝ) ^ m * (m * vv p) / 2) ^ 2 ≤ (∑ u ∈ A, Z u) ^ 2 := pow_le_pow_left₀ hpos.le hA1 2
      _ ≤ A.card * ∑ u ∈ A, Z u ^ 2 := hCS
      _ ≤ A.card * (6 * (p : ℝ) ^ m * (m * vv p) ^ 2) :=
          mul_le_mul_of_nonneg_left (hA2.trans hsum2) (by positivity)
  have hmv : 0 < (m : ℝ) * vv p := by positivity
  have h2 : ((p : ℝ) ^ m * (m * vv p) / 2) ^ 2 = (p : ℝ) ^ m / 24 * (6 * (p : ℝ) ^ m * (m * vv p) ^ 2) := by ring
  rw [h2] at h1
  have h3 : 0 < 6 * (p : ℝ) ^ m * (m * vv p) ^ 2 := by positivity
  exact le_of_mul_le_mul_right h1 h3

/-- the lower half: `#{Y ≤ -√(mv/2)} ≥ p^m/48` -/
theorem lower_half (p : ℕ) (hp : 2 ≤ p) (m : ℕ) (hm : 1 ≤ m) :
    (p : ℝ) ^ m / 48 ≤ S p m (fun t => if Yc p m t ≤ -√(m * vv p / 2) then 1 else 0) := by
  set τ := √(m * vv p / 2) with hτ
  have hτ0 : 0 ≤ τ := Real.sqrt_nonneg _
  have hv0 := vv_pos p hp
  have hτ2 : τ ^ 2 = m * vv p / 2 := Real.sq_sqrt (by positivity)
  have hsym : S p m (fun t => if Yc p m t ≤ -τ then 1 else 0) =
      S p m (fun t => if τ ≤ Yc p m t then 1 else 0) := by
    rw [S_reflect p hp m]
    congr 1; funext t
    have : Yc p m (m * ((p : ℤ) - 1) - t) = -Yc p m t := by
      simp only [Yc, cc]; push_cast; ring
    rw [this]
    congr 1; apply propext; constructor <;> intro h <;> linarith
  have hle : S p m (fun t => if m * vv p / 2 ≤ Yc p m t ^ 2 then 1 else 0) ≤
      S p m (fun t => if Yc p m t ≤ -τ then 1 else 0) + S p m (fun t => if τ ≤ Yc p m t then 1 else 0) := by
    rw [← S_add]
    apply S_mono; intro t
    split_ifs with h1 h2 h3 h3 <;> try norm_num
    exfalso
    have hab : τ ≤ |Yc p m t| := by
      rw [← Real.sqrt_sq_eq_abs, hτ]; exact Real.sqrt_le_sqrt h1
    rcases abs_cases (Yc p m t) with ⟨h, _⟩ | ⟨h, _⟩ <;> [exact h3 (by linarith); exact h2 (by linarith)]
  have := paley_zygmund p hp m hm
  linarith

/-! ### Blocks -/

lemma G_mul (p : ℕ) (hp : 2 ≤ p) (a b : ℕ) (s₁ s₂ : ℤ) :
    G p a s₁ * G p b s₂ ≤ G p (a + b) (s₁ + s₂) := by
  unfold G
  rw [S_split p hp a b, mul_comm, ← S_smul]
  apply S_mono; intro t₁
  split_ifs with h
  · rw [mul_one]
    apply S_mono; intro t₂
    split_ifs with h1 h2 <;> first | (exfalso; omega) | norm_num
  · rw [mul_zero]; exact S_nonneg p b (fun t => by split_ifs <;> norm_num)

lemma G_pow (p : ℕ) (hp : 2 ≤ p) (g m : ℕ) (s : ℤ) : G p m s ^ g ≤ G p (g * m) (g * s) := by
  induction g with
  | zero => simp [G_zero]
  | succ g ih =>
    rw [pow_succ]
    calc G p m s ^ g * G p m s ≤ G p (g * m) (g * s) * G p m s :=
          mul_le_mul_of_nonneg_right ih (G_nonneg _ _ _)
      _ ≤ G p (g * m + m) (g * s + s) := G_mul p hp _ _ _ _
      _ = G p ((g + 1) * m) (((g + 1 : ℕ) : ℤ) * s) := by
          congr 1
          · ring
          · push_cast; ring

/-- the group lower bound -/
theorem G_group (p : ℕ) (hp : 3 ≤ p) (g m r : ℕ) (hm : 1 ≤ m) :
    (p : ℝ) ^ (g * m + r) / (2 * 48 ^ g) ≤
      G p (g * m + r) (g * ⌊m * cc p - √(m * vv p / 2)⌋ + ⌊r * cc p⌋) := by
  have h1 : (p : ℝ) ^ m / 48 ≤ G p m ⌊m * cc p - √(m * vv p / 2)⌋ := by
    have := lower_half p (by omega) m hm
    unfold G
    convert this using 2
    funext t
    congr 1; apply propext
    rw [Int.le_floor]; simp only [Yc]; constructor <;> intro h <;> linarith
  have h2 : (p : ℝ) ^ r / 2 ≤ G p r ⌊r * cc p⌋ := by
    apply G_half p r (by omega)
    have h := Int.sub_one_lt_floor ((r : ℝ) * cc p)
    have e : (r : ℝ) * ((p : ℝ) - 1) = 2 * ((r : ℝ) * cc p) := by unfold cc; ring
    have : ((r : ℤ) * ((p : ℤ) - 1) : ℝ) < 2 * ⌊(r : ℝ) * cc p⌋ + 2 := by
      push_cast; linarith
    have h' : (r : ℤ) * ((p : ℤ) - 1) < 2 * ⌊(r : ℝ) * cc p⌋ + 2 := by exact_mod_cast this
    omega
  have h3 := G_pow p (by omega) g m ⌊m * cc p - √(m * vv p / 2)⌋
  have h4 := G_mul p (by omega) (g * m) r (g * ⌊m * cc p - √(m * vv p / 2)⌋) ⌊r * cc p⌋
  have hpm : (0 : ℝ) ≤ (p : ℝ) ^ m / 48 := by positivity
  have h5 : ((p : ℝ) ^ m / 48) ^ g ≤ G p m ⌊m * cc p - √(m * vv p / 2)⌋ ^ g := pow_le_pow_left₀ hpm h1 g
  have e : (p : ℝ) ^ (g * m + r) / (2 * 48 ^ g) = ((p : ℝ) ^ m / 48) ^ g * ((p : ℝ) ^ r / 2) := by
    rw [pow_add, div_pow, ← pow_mul, mul_comm m g]; field_simp
  rw [e]
  calc ((p : ℝ) ^ m / 48) ^ g * ((p : ℝ) ^ r / 2)
      ≤ G p m ⌊m * cc p - √(m * vv p / 2)⌋ ^ g * G p r ⌊r * cc p⌋ :=
        mul_le_mul h5 h2 (by positivity) (pow_nonneg (G_nonneg _ _ _) _)
    _ ≤ G p (g * m) (g * ⌊m * cc p - √(m * vv p / 2)⌋) * G p r ⌊r * cc p⌋ :=
        mul_le_mul_of_nonneg_right h3 (G_nonneg _ _ _)
    _ ≤ _ := h4

end DigitSumAux
end SpherePack
