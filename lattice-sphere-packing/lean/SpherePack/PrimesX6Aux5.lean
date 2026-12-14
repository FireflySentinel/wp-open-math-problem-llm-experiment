import SpherePack.PrimesX6Aux4

/-!
# The back segment of the layer recursion for the actual parameters: the recursion (32), the
bound `F_n ≤ (3+λ) n + (b_* Ψ(ξ_{b_*}) + M² + ∑ s_l ε_l)/(2-λ)` (or `F_n ≤ 4n`), and (33).
-/

open Finset Real
noncomputable section
namespace SpherePack
namespace X
namespace PrimesX6Aux
namespace PXc
variable {Pm : PX}

/-- `ξ_l = F_l/l + 10/L` -/
def xi (Pm : PX) (l : ℕ) : ℝ := Pm.F l / l + 10 / Pm.L
/-- `s_l` -/
def sS (Pm : PX) (l : ℕ) : ℕ := Pm.sB l (Pm.F (l - 1))
/-- `ε_l = (s_l w + log(4/β_l) + 10)/L` -/
def epsL (Pm : PX) (l : ℕ) : ℝ :=
  (sS Pm l : ℝ) * Pm.w / Pm.L + Real.log (4 / Pm.betaB l (Pm.delta (l - 1))) / Pm.L + 10 / Pm.L

lemma Hyp.delta_ge (h : Hyp Pm) (l : ℕ) (hl : 1 ≤ l) : 5 / (8 * Pm.L) ≤ Pm.delta l := by
  have hL := h.hL
  have hLp := h.hLpos
  have h18 : 5 / (8 * Pm.L) ≤ 1 / 8 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  rcases eq_or_lt_of_le hl with h1 | h1
  · subst h1; rw [delta_one]; exact h18
  rw [delta_succ Pm l h1]
  split_ifs
  · exact h18
  · unfold PX.deltaB
    have hs := sB_ge Pm l (Pm.F (l - 1)) hLp
    have h1' : 10 / Pm.L ≤ 2 * (Pm.sB l (Pm.F (l - 1)) : ℝ) - Pm.F (l - 1) / ((l : ℝ) - 1) := by
      linarith
    have h2 : 10 / Pm.L ≤ 1 := by rw [div_le_one hLp]; linarith
    have h3 : 10 / Pm.L ≤ min 1 (2 * (Pm.sB l (Pm.F (l - 1)) : ℝ) - Pm.F (l - 1) / ((l : ℝ) - 1)) :=
      le_min h2 h1'
    have e : 5 / (8 * Pm.L) = 10 / Pm.L / 16 := by field_simp; ring
    rw [e]; linarith

lemma xi_nonneg (h : Hyp Pm) (l : ℕ) (hl : 1 ≤ l) (hln : l ≤ Pm.c.n) : 0 ≤ xi Pm l := by
  unfold xi
  have := h.F_nonneg l hl hln
  have := h.hLpos
  positivity

lemma Hyp.sS_eq (h : Hyp Pm) (l : ℕ) (hl : 2 ≤ l) : sS Pm l = ⌈xi Pm (l - 1) / 2⌉₊ := by
  unfold sS PX.sB xi
  congr 2
  rw [Nat.cast_sub (by omega : 1 ≤ l)]; push_cast; ring

lemma Hyp.rec_back (h : Hyp Pm) (l : ℕ) (hl : 2 ≤ l) (hlb : Pm.bstar < l) :
    (l : ℝ) * xi Pm l = ((l : ℝ) - 1) * xi Pm (l - 1) + sS Pm l + Pm.lam + epsL Pm l := by
  have hF := F_succ Pm l hl
  rw [if_neg (by omega)] at hF
  unfold xi epsL sS
  have hl' : (2 : ℝ) ≤ l := by exact_mod_cast hl
  have hl1 : ((l - 1 : ℕ) : ℝ) = (l : ℝ) - 1 := by rw [Nat.cast_sub (by omega : 1 ≤ l)]; simp
  rw [hl1, hF]
  unfold PX.aB PX.Lp
  have hLp := h.hLpos
  have hne : (l : ℝ) - 1 ≠ 0 := by linarith
  have hlne : (l : ℝ) ≠ 0 := by linarith
  field_simp
  ring

lemma Hyp.eps_nonneg (h : Hyp Pm) (l : ℕ) (hl : 2 ≤ l) (hln : l ≤ Pm.c.n) : 0 ≤ epsL Pm l := by
  unfold epsL
  have hLp := h.hLpos
  have hδ := delta_pos_le Pm hLp (l - 1) (by omega)
  have hβ := h.betaB_pos l hl _ hδ.1
  have hβ1 := h.betaB_le l hl (by omega) _ hδ.1 hδ.2
  have hlog : 0 ≤ Real.log (4 / Pm.betaB l (Pm.delta (l - 1))) := by
    apply Real.log_nonneg; rw [le_div_iff₀ hβ]; linarith
  have := h.hw0
  positivity

/-- `log (4/β_l) ≤ log (32 n L/(5 ε b_*))` for `b_* < l ≤ n` -/
lemma Hyp.log_beta_le (h : Hyp Pm) (l : ℕ) (hl : 2 ≤ l) (hlb : Pm.bstar < l) (hln : l ≤ Pm.c.n)
    (hb1 : 1 ≤ Pm.bstar) :
    Real.log (4 / Pm.betaB l (Pm.delta (l - 1))) ≤
      Real.log (32 * Pm.c.n * Pm.L / (5 * Pm.eps * Pm.bstar)) := by
  have hLp := h.hLpos
  have hδ := delta_pos_le Pm hLp (l - 1) (by omega)
  have hδ' := h.delta_ge (l - 1) (by omega)
  have hβ := h.betaB_pos l hl _ hδ.1
  apply Real.log_le_log (by positivity)
  unfold PX.betaB
  have hn : (0 : ℝ) < Pm.c.n := by exact_mod_cast (show 0 < Pm.c.n by omega)
  have he := h.heps0
  have hb : (1 : ℝ) ≤ Pm.bstar := by exact_mod_cast hb1
  have hl1 : (Pm.bstar : ℝ) ≤ (l : ℝ) - 1 := by
    have : (Pm.bstar : ℝ) + 1 ≤ l := by exact_mod_cast hlb
    linarith
  rw [div_le_div_iff₀ (by unfold PX.betaB at hβ; exact hβ) (by positivity)]
  have hprod : Pm.eps * Pm.bstar * (5 / (8 * Pm.L)) ≤ Pm.eps * ((l : ℝ) - 1) * Pm.delta (l - 1) := by
    have : 0 ≤ Pm.eps * ((l : ℝ) - 1) := by
      apply mul_nonneg he.le; linarith
    have h1 : Pm.eps * Pm.bstar ≤ Pm.eps * ((l : ℝ) - 1) := mul_le_mul_of_nonneg_left hl1 he.le
    calc Pm.eps * Pm.bstar * (5 / (8 * Pm.L)) ≤ Pm.eps * ((l : ℝ) - 1) * (5 / (8 * Pm.L)) := by
          gcongr
      _ ≤ _ := mul_le_mul_of_nonneg_left hδ' this
  have e1 : (32 * (Pm.c.n : ℝ) * Pm.L * (Pm.eps * ((l : ℝ) - 1) * Pm.delta (l - 1) / Pm.c.n)) =
      32 * Pm.L * (Pm.eps * ((l : ℝ) - 1) * Pm.delta (l - 1)) := by
    field_simp
  have e2 : 4 * (5 * Pm.eps * (Pm.bstar : ℝ)) = 32 * Pm.L * (Pm.eps * Pm.bstar * (5 / (8 * Pm.L))) := by
    field_simp; ring
  rw [e1, e2]
  exact mul_le_mul_of_nonneg_left hprod (by positivity)

/-- the a-priori bound `ξ_m ≤ Ξ := max(ξ_{b_*}, 3)` on the back segment, and `ε_l ≤ 1/5` -/
theorem Hyp.xi_le (h : Hyp Pm) (hb2 : 2 ≤ Pm.bstar)
    (hεnum : (max (xi Pm Pm.bstar) 3 / 2 + 1) * Pm.w / Pm.L +
      Real.log (32 * Pm.c.n * Pm.L / (5 * Pm.eps * Pm.bstar)) / Pm.L + 10 / Pm.L ≤ 1 / 5) :
    ∀ m, Pm.bstar ≤ m → m ≤ Pm.c.n → xi Pm m ≤ max (xi Pm Pm.bstar) 3 ∧
      (Pm.bstar < m → epsL Pm m ≤ 1 / 5) := by
  set Ξ := max (xi Pm Pm.bstar) 3 with hΞ
  intro m hm hmn
  induction m with
  | zero => omega
  | succ m ih =>
    rcases eq_or_lt_of_le hm with heq | hlt
    · rw [← heq]; exact ⟨le_max_left _ _, fun h => by omega⟩
    obtain ⟨ihx, -⟩ := ih (by omega) (by omega)
    have hl2 : 2 ≤ m + 1 := by omega
    have hLp := h.hLpos
    -- the bound on `s`
    have hxi0 := xi_nonneg h m (by omega) (by omega)
    have hs := h.sS_eq (m + 1) hl2
    simp only [Nat.add_sub_cancel] at hs
    have hsle : (sS Pm (m + 1) : ℝ) ≤ Ξ / 2 + 1 := by
      rw [hs]
      have := Nat.ceil_lt_add_one (show 0 ≤ xi Pm m / 2 by positivity)
      linarith
    have heps : epsL Pm (m + 1) ≤ 1 / 5 := by
      unfold epsL
      have hlog := h.log_beta_le (m + 1) hl2 hlt hmn (by omega)
      simp only [Nat.add_sub_cancel] at hlog ⊢
      have h1 : (sS Pm (m + 1) : ℝ) * Pm.w / Pm.L ≤ (Ξ / 2 + 1) * Pm.w / Pm.L := by
        have := h.hw0
        gcongr
      have h2 : Real.log (4 / Pm.betaB (m + 1) (Pm.delta m)) / Pm.L ≤
          Real.log (32 * Pm.c.n * Pm.L / (5 * Pm.eps * Pm.bstar)) / Pm.L :=
        div_le_div_of_nonneg_right hlog hLp.le
      linarith
    refine ⟨?_, fun _ => heps⟩
    have hrec := h.rec_back (m + 1) hl2 hlt
    simp only [Nat.add_sub_cancel] at hrec
    push_cast at hrec
    have hlam := h.hlam1
    have hΞ3 : 3 ≤ Ξ := le_max_right _ _
    have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    rw [← mul_le_mul_iff_of_pos_left hm1, hrec]
    have : (m : ℝ) * xi Pm m ≤ m * Ξ := by
      apply mul_le_mul_of_nonneg_left ihx (Nat.cast_nonneg _)
    nlinarith

/-- the case split: `F_n ≤ 4n` or the Ψ bound -/
theorem Hyp.F_n_le (h : Hyp Pm) (hb2 : 2 ≤ Pm.bstar) (hbn : Pm.bstar < Pm.c.n)
    (hεnum : (max (xi Pm Pm.bstar) 3 / 2 + 1) * Pm.w / Pm.L +
      Real.log (32 * Pm.c.n * Pm.L / (5 * Pm.eps * Pm.bstar)) / Pm.L + 10 / Pm.L ≤ 1 / 5) :
    Pm.F Pm.c.n ≤ 4 * Pm.c.n ∨
      ((∀ l, Pm.bstar < l → l ≤ Pm.c.n → 4 < xi Pm (l - 1)) ∧
        Pm.F Pm.c.n ≤ (3 + Pm.lam) * Pm.c.n +
          (Pm.bstar * Psi Pm.lam (xi Pm Pm.bstar) + (xi Pm Pm.bstar / 2 + 1) ^ 2 +
            ∑ l ∈ Ioc Pm.bstar Pm.c.n, (sS Pm l : ℝ) * epsL Pm l) / (2 - Pm.lam)) := by
  have hLp := h.hLpos
  have hxle := h.xi_le hb2 hεnum
  -- the abstract hypotheses
  have hs : ∀ l, Pm.bstar < l → l ≤ Pm.c.n → sS Pm l = ⌈xi Pm (l - 1) / 2⌉₊ :=
    fun l hl _ => h.sS_eq l (by omega)
  have hrec : ∀ l, Pm.bstar < l → l ≤ Pm.c.n →
      (l : ℝ) * xi Pm l = ((l : ℝ) - 1) * xi Pm (l - 1) + sS Pm l + Pm.lam + epsL Pm l :=
    fun l hl _ => h.rec_back l (by omega) hl
  have hε : ∀ l, Pm.bstar < l → l ≤ Pm.c.n → 0 ≤ epsL Pm l ∧ Pm.lam + epsL Pm l ≤ 1 / 2 := by
    intro l hl hln
    refine ⟨h.eps_nonneg l (by omega) hln, ?_⟩
    have := (hxle l hl.le hln).2 hl
    have := h.hlam1
    linarith
  by_cases hA : ∀ l, Pm.bstar < l → l ≤ Pm.c.n → 4 < xi Pm (l - 1)
  · right
    refine ⟨hA, ?_⟩
    obtain ⟨-, hbs⟩ := back_segment Pm.lam (xi Pm) (epsL Pm) (sS Pm) Pm.bstar Pm.c.n
      (by omega) h.hlam0 hs hrec hε Pm.c.n hbn.le le_rfl hA
    have hxn : 0 < xi Pm Pm.c.n := by
      have := hA Pm.c.n hbn le_rfl
      have hl := hrec Pm.c.n hbn le_rfl
      have e1 := (hε Pm.c.n hbn le_rfl).1
      have hn1 : (1 : ℝ) ≤ (Pm.c.n : ℝ) - 1 := by
        have : (Pm.bstar : ℝ) + 1 ≤ Pm.c.n := by exact_mod_cast hbn
        have : (2 : ℝ) ≤ Pm.bstar := by exact_mod_cast hb2
        linarith
      have hnpos : (0 : ℝ) < Pm.c.n := by linarith
      have : 0 < (Pm.c.n : ℝ) * xi Pm Pm.c.n := by
        rw [hl]; have := h.hlam0; positivity
      exact pos_of_mul_pos_right this hnpos.le
    have hlam2 : Pm.lam < 2 := by linarith [h.hlam1]
    have hPsi := le_of_Psi Pm.lam hlam2 hxn
    -- `F_n ≤ n ξ_n`
    have hnpos : (0 : ℝ) < Pm.c.n := by exact_mod_cast (show 0 < Pm.c.n by omega)
    have hFn : Pm.F Pm.c.n ≤ Pm.c.n * xi Pm Pm.c.n := by
      unfold xi
      rw [mul_add, mul_div_cancel₀ _ hnpos.ne']
      have : 0 ≤ (Pm.c.n : ℝ) * (10 / Pm.L) := by positivity
      linarith
    -- the sum `∑ (s - 1 - λ) ε ≤ ∑ s ε`
    have hsum : ∑ l ∈ Ioc Pm.bstar Pm.c.n, ((sS Pm l : ℝ) - 1 - Pm.lam) * epsL Pm l ≤
        ∑ l ∈ Ioc Pm.bstar Pm.c.n, (sS Pm l : ℝ) * epsL Pm l := by
      apply sum_le_sum; intro l hl
      have hl' := mem_Ioc.1 hl
      have := (hε l hl'.1 hl'.2).1
      have := h.hlam0
      nlinarith
    have hM0 : 0 ≤ xi Pm Pm.bstar / 2 + 1 := by
      have := xi_nonneg h Pm.bstar (by omega) hbn.le; linarith
    have hc1 : (⌈xi Pm Pm.bstar / 2⌉₊ : ℝ) ≤ xi Pm Pm.bstar / 2 + 1 := by
      have := Nat.ceil_lt_add_one (show 0 ≤ xi Pm Pm.bstar / 2 by
        have := xi_nonneg h Pm.bstar (by omega) hbn.le; positivity)
      linarith
    have hc2 : 0 ≤ (xi Pm Pm.bstar / 2 + 1) * (⌈xi Pm Pm.c.n / 2⌉₊ : ℝ) := by positivity
    have hmain : (Pm.c.n : ℝ) * Psi Pm.lam (xi Pm Pm.c.n) ≤
        Pm.bstar * Psi Pm.lam (xi Pm Pm.bstar) + (xi Pm Pm.bstar / 2 + 1) ^ 2 +
          ∑ l ∈ Ioc Pm.bstar Pm.c.n, (sS Pm l : ℝ) * epsL Pm l := by
      have : (xi Pm Pm.bstar / 2 + 1) * (⌈xi Pm Pm.bstar / 2⌉₊ : ℝ) ≤ (xi Pm Pm.bstar / 2 + 1) ^ 2 := by
        rw [sq]; exact mul_le_mul_of_nonneg_left hc1 hM0
      linarith
    have h2l : (0 : ℝ) < 2 - Pm.lam := by linarith
    calc Pm.F Pm.c.n ≤ Pm.c.n * xi Pm Pm.c.n := hFn
      _ ≤ Pm.c.n * (3 + Pm.lam + Psi Pm.lam (xi Pm Pm.c.n) / (2 - Pm.lam)) := by gcongr
      _ = (3 + Pm.lam) * Pm.c.n + (Pm.c.n * Psi Pm.lam (xi Pm Pm.c.n)) / (2 - Pm.lam) := by ring
      _ ≤ _ := by gcongr
  · left
    push_neg at hA
    obtain ⟨l₁, hl₁, hl₁n, hl₁4⟩ := hA
    -- once `ξ ≤ 4`, it stays `≤ 4`
    have hstay : ∀ m, l₁ - 1 ≤ m → m ≤ Pm.c.n → xi Pm m ≤ 4 := by
      intro m hm hmn
      induction m with
      | zero => have : l₁ - 1 = 0 := by omega
                rw [← this]; exact hl₁4
      | succ m ih =>
        rcases eq_or_lt_of_le hm with heq | hlt
        · rw [← heq]; exact hl₁4
        have ihm := ih (by omega) (by omega)
        have hlb : Pm.bstar < m + 1 := by omega
        have hrecm := hrec (m + 1) hlb hmn
        simp only [Nat.add_sub_cancel] at hrecm
        push_cast at hrecm
        have hsm := hs (m + 1) hlb hmn
        simp only [Nat.add_sub_cancel] at hsm
        have hxi0 := xi_nonneg h m (by omega) (by omega)
        have hsle : (sS Pm (m + 1) : ℝ) ≤ 2 := by
          rw [hsm]
          have : ⌈xi Pm m / 2⌉₊ ≤ 2 := by
            rw [Nat.ceil_le]; push_cast; linarith
          exact_mod_cast this
        have he := hε (m + 1) hlb hmn
        have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
        rw [← mul_le_mul_iff_of_pos_left hm1, hrecm]
        nlinarith
    have hxn := hstay Pm.c.n (by omega) le_rfl
    have hnpos : (0 : ℝ) < Pm.c.n := by exact_mod_cast (show 0 < Pm.c.n by omega)
    unfold xi at hxn
    have : Pm.F Pm.c.n / Pm.c.n ≤ 4 := by
      have : 0 ≤ 10 / Pm.L := by positivity
      linarith
    rw [div_le_iff₀ hnpos] at this
    linarith

end PXc
end PrimesX6Aux
end X
end SpherePack
