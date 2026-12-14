import OneThird.Sec2

/-!
# Section 2 (assembly): the displacement bound (11), `|h_i - i| < 0.784`
-/

open Finset

namespace OneThird

open scoped Classical

variable {α : Type} [DecidableEq α]

namespace FP

variable (P : FP α)

/-- The labels `1, …, m` form an ideal. -/
theorem Lab.ideal_range {P : FP α} (L : P.Lab) {m : ℕ} (hm : m ≤ P.S.card) :
    P.IsIdeal ((Finset.range m).image (fun j => L.v (m - j))) := by
  constructor
  · intro a ha
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 ha
    rw [Finset.mem_range] at hj
    exact L.mem _ (by omega) (by omega)
  · intro a ha z hz hlt
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 ha
    rw [Finset.mem_range] at hj
    obtain ⟨k, hk1, hk2, rfl⟩ := L.surj z hz
    have := L.lt_of_lt hk1 hk2 (by omega) (by omega) hlt
    refine Finset.mem_image.2 ⟨m - k, Finset.mem_range.2 (by omega), ?_⟩
    rw [show m - (m - k) = k by omega]

/-- If the label `m - j` has positive end probability in `{1, …, m}`, it is incomparable to
the next label. -/
theorem Lab.incomp_of_lam_pos {P : FP α} (L : P.Lab) {m j : ℕ} (hmn : m ≤ P.S.card)
    (hj1 : 1 ≤ j) (hjm : j < m)
    (hpos : 0 < P.lam ((Finset.range m).image (fun i => L.v (m - i))) (L.v (m - j))) :
    P.Incomp (L.v (m - j)) (L.v (m - j + 1)) := by
  have hI := L.ideal_range hmn
  have ha := L.mem (m - j) (by omega) (by omega)
  have hb := L.mem (m - j + 1) (by omega) (by omega)
  have hmono := L.mono (m - j) (m - j + 1) (by omega) (by omega) (by omega)
  obtain ⟨-, hamax⟩ := P.max_of_lam_pos hI hpos
  have hbI : L.v (m - j + 1) ∈ (Finset.range m).image (fun i => L.v (m - i)) :=
    Finset.mem_image.2 ⟨j - 1, Finset.mem_range.2 (by omega),
      by rw [show m - (j - 1) = m - j + 1 by omega]⟩
  have hab : ¬ P.lt (L.v (m - j)) (L.v (m - j + 1)) := hamax _ hbI
  have hba : ¬ P.lt (L.v (m - j + 1)) (L.v (m - j)) := fun hlt => by
    have := P.h_lt_of_lt hb ha hlt
    linarith
  have hne' : L.v (m - j) ≠ L.v (m - j + 1) := fun he => by
    rw [he] at hmono
    exact lt_irrefl _ hmono
  exact ⟨ha, hb, hne', hab, hba⟩

/-- One side of (11): `i - h_i < 0.784`, from `bc82`, `eq8`, `eq9`, `eq9'`, `EB_ge`, the gap bounds and
`displacement_numeric`. -/
theorem displacement_upper (I : Inputs) (hHQ : P.HQ) (L : P.Lab) {i : ℕ} (hi1 : 1 ≤ i)
    (hin : i ≤ P.S.card) : (i : ℝ) - L.H i < 782/1000 := by
  -- `m` maximizes `k - h_k` over `0 ≤ k ≤ n`
  obtain ⟨f, hf⟩ : ∃ f : ℕ → ℝ, ∀ k, f k = (k : ℝ) - L.H k := ⟨_, fun _ => rfl⟩
  obtain ⟨m, hmR, hmax⟩ := Finset.exists_max_image (Finset.range (P.S.card + 1)) f
    ⟨0, Finset.mem_range.2 (Nat.succ_pos _)⟩
  rw [Finset.mem_range] at hmR
  have hiM := hmax i (Finset.mem_range.2 (by omega))
  rw [hf, hf] at hiM
  suffices hM : (m : ℝ) - L.H m < 782/1000 by linarith
  rcases Nat.eq_zero_or_pos m with hm0 | hm1
  · subst hm0
    rw [L.H_zero]
    norm_num
  have hmn : m ≤ P.S.card := by omega
  -- the ideal `I = {1, …, m}`
  obtain ⟨Iset, hIset⟩ : ∃ Iset : Finset α,
      Iset = (Finset.range m).image (fun j => L.v (m - j)) := ⟨_, rfl⟩
  have hI : P.IsIdeal Iset := hIset ▸ L.ideal_range hmn
  have hne : Iset.Nonempty :=
    ⟨L.v m, hIset ▸ Finset.mem_image.2 ⟨0, Finset.mem_range.2 hm1, by rw [Nat.sub_zero]⟩⟩
  have hinj : ∀ j1 ∈ Finset.range m, ∀ j2 ∈ Finset.range m,
      L.v (m - j1) = L.v (m - j2) → j1 = j2 := by
    intro j1 hj1 j2 hj2 he
    rw [Finset.mem_range] at hj1 hj2
    have := L.inj (by omega) (by omega) (by omega) (by omega) he
    omega
  have hsumI : ∀ g : α → ℝ, ∑ a ∈ Iset, g a = ∑ j ∈ Finset.range m, g (L.v (m - j)) := by
    intro g
    rw [hIset, Finset.sum_image hinj]
  have hcard : Iset.card = m := by
    rw [hIset, Finset.card_image_of_injOn (fun x hx y hy h => hinj x hx y hy h),
      Finset.card_range]
  -- the sequences fed to the numerical lemma
  obtain ⟨t, ht⟩ : ∃ t : ℕ → ℝ, ∀ j, t j = L.H m - L.H (m - j) := ⟨_, fun _ => rfl⟩
  obtain ⟨u, hu⟩ : ∃ u : ℕ → ℝ, ∀ j, u j = P.w (L.v (m - j)) := ⟨_, fun _ => rfl⟩
  obtain ⟨lam, hlam⟩ : ∃ lam : ℕ → ℝ, ∀ j, lam j = P.lam Iset (L.v (m - j)) :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨Γ, hΓ⟩ : ∃ Γ : ℕ → ℝ, ∀ j, Γ j = P.Gam Iset (L.v (m - j)) := ⟨_, fun _ => rfl⟩
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : ℕ → ℝ, ∀ j, ℓ j = P.ell (L.v (m - j)) (L.v (m - j + 1)) :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨pp, hpp⟩ : ∃ pp : ℕ → ℝ, ∀ j, pp j = P.pn (L.v (m - j)) (L.v (m - j + 1)) :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨P0, hP0⟩ : ∃ P0 : ℕ → ℝ, ∀ j,
      P0 j = P.Pr (fun l => P.Su (L.v (m - j)) l < rk l (L.v (m - j + 1))) :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨P1, hP1⟩ : ∃ P1 : ℕ → ℝ, ∀ j,
      P1 j = P.Pr (fun l => P.Su (L.v (m - j)) l + 1 < rk l (L.v (m - j + 1))) :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨br, hbr⟩ : ∃ br : ℕ → ℝ, ∀ j,
      br j = 6141/20000 * P.ell (L.v (m - j)) (L.v (m - j + 1)) -
        P.Ex (fun l => max ((rk l (L.v (m - j + 1)) : ℝ) - P.Su (L.v (m - j)) l) 0) :=
    ⟨_, fun _ => rfl⟩
  have hsum1 : ∑ j ∈ Finset.range m, P.lam Iset (L.v (m - j)) = 1 :=
    (hsumI (P.lam Iset)).symm.trans (P.lam_sum hI hne)
  have e1 : t 1 - t 0 = L.H m - L.H (m - 1) := by
    rw [ht, ht, Nat.sub_zero]
    ring
  have Xht0 : t 0 = 0 := by rw [ht, Nat.sub_zero, sub_self]
  have Xhgap : ∀ j, 1 ≤ j → j ≤ m → 8112/10000 ≤ t j - t (j - 1) := by
    intro j hj1 hjm
    rw [ht, ht, show m - (j - 1) = m - j + 1 by omega]
    have g := (L.gap I hHQ (m - j) (by omega)).1
    linarith
  have Xhu0 : 1 ≤ u 0 := by
    rw [hu, Nat.sub_zero]
    exact P.w_ge_one (L.mem m hm1 hmn)
  have XhgapL : ∀ j, j < m → 4328/10000 + 1653/10000 * u j ≤ t (j + 1) - t j := by
    intro j hj
    rw [hu, ht, ht]
    obtain ⟨g1, -⟩ := (L.gap I hHQ (m - (j + 1)) (by omega)).2.2 (by omega)
    rw [show m - (j + 1) + 1 = m - j by omega] at g1
    linarith
  have XhgapR : ∀ j, 1 ≤ j → j < m → 4328/10000 + 1653/10000 * u j ≤ t j - t (j - 1) := by
    intro j hj1 hjm
    rw [hu, ht, ht, show m - (j - 1) = m - j + 1 by omega]
    obtain ⟨g1, -⟩ := (L.gap I hHQ (m - j) (by omega)).2.1 (by omega)
    linarith
  have Xhlam : ∀ j, j < m → 0 ≤ lam j := by
    intro j _
    rw [hlam]
    exact P.lam_nonneg _ _
  have Xhsum : ∑ j ∈ Finset.range m, lam j = 1 := by
    rw [Finset.sum_congr rfl (fun j _ => hlam j)]
    exact hsum1
  have XhΓ1 : ∀ j, j < m → Γ j ≤ 1 := by
    intro j hj
    rw [hΓ]
    exact P.Gam_le_one (L.mem _ (by omega) (by omega))
  have XhΓu : ∀ j, j < m → Γ j ≤ lam j * u j := by
    intro j hj
    rw [hΓ, hlam, hu]
    exact P.Gam_le_lam_w (L.mem _ (by omega) (by omega))
  have Xhzero : ∀ j, j < m → lam j = 0 → Γ j = 0 := by
    intro j _ h0
    rw [hlam] at h0
    rw [hΓ]
    exact P.Gam_zero h0
  have Xh7 : (m : ℝ) - L.H m + 1 ≤ ∑ j ∈ Finset.range m, (Γ j - lam j * t j) := by
    have hb := P.bc82 I hI hne
    rw [hcard, hsumI (fun a => P.lam Iset a * P.h a), hsumI (P.Gam Iset)] at hb
    have e2 : ∑ j ∈ Finset.range m, (Γ j - lam j * t j) =
        ∑ j ∈ Finset.range m, P.Gam Iset (L.v (m - j)) -
          L.H m * ∑ j ∈ Finset.range m, P.lam Iset (L.v (m - j)) +
          ∑ j ∈ Finset.range m, P.lam Iset (L.v (m - j)) * P.h (L.v (m - j)) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j hj
      rw [Finset.mem_range] at hj
      rw [hΓ, hlam, ht, L.H_of_le (i := m - j) (by omega) (by omega)]
      ring
    rw [e2, hsum1]
    linarith
  have Xhpair : ∀ j, 1 ≤ j → j < m → 0 < lam j →
      1 ≤ ℓ j ∧ 48/100 + 1807/10000 * ℓ j ≤ t j - t (j - 1) ∧
      0 ≤ pp j ∧ pp j ≤ 6141/20000 ∧
      Γ j - lam j * (t j - t (j - 1)) ≤ pp j + lam j * br j ∧
      0 ≤ P1 j ∧ br j ≤ 6141/20000 * ℓ j - P0 j - P1 j ∧
      (∀ k : ℕ, 6141/20000 * ℓ j - P0 j ≤ (t j - t (j - 1)) + Ck k (ℓ j)) ∧
      (∀ k : ℕ, 1 ≤ k → -P1 j ≤ (t j - t (j - 1)) + Hk k (ℓ j)) := by
    intro j hj1 hjm hpos
    rw [hlam] at hpos
    have hinc := L.incomp_of_lam_pos hmn hj1 hjm (by rw [← hIset]; exact hpos)
    have hmono := L.mono (m - j) (m - j + 1) (by omega) (by omega) (by omega)
    have hp := P.orient I hHQ hinc hmono
    have hd : t j - t (j - 1) = P.h (L.v (m - j + 1)) - P.h (L.v (m - j)) := by
      rw [ht, ht, show m - (j - 1) = m - j + 1 by omega,
        L.H_of_le (i := m - j + 1) (by omega) (by omega),
        L.H_of_le (i := m - j) (by omega) (by omega)]
      ring
    rw [hd, hℓ, hpp, hlam, hΓ, hbr, hP0, hP1]
    refine ⟨P.one_le_ell hinc, ?_, P.Pr_nonneg _, hp, P.eq8p I hinc hp, P.Pr_nonneg _, ?_,
      fun k => P.eq9 I hinc hp k, fun k hk => P.eq9' I hinc hp k hk⟩
    · have g := L.gap_ell I hHQ (i := m - j) (by omega) (by omega) hinc
      rw [L.H_of_le (i := m - j + 1) (by omega) (by omega),
        L.H_of_le (i := m - j) (by omega) (by omega)] at g
      exact g
    · have := P.EB_ge (L.v (m - j)) (L.v (m - j + 1))
      linarith
  have Xhtj : ∀ j, j ≤ m → t j ≤ j := by
    intro j hj
    have h := hmax (m - j) (Finset.mem_range.2 (by omega))
    rw [hf, hf, Nat.cast_sub hj] at h
    rw [ht]
    linarith
  -- §2.1: `Γ_0` split on the pair `(m-1, m)` in the reverse direction
  have Xhrev : 2 ≤ m → 0 < lam 1 → Γ 0 ≤ 1 - pp 1 + lam 0 * (pp 1 * ℓ 1) := by
    intro hm2 hpos1
    rw [hlam] at hpos1
    have hinc := L.incomp_of_lam_pos hmn (j := 1) le_rfl (by omega)
      (by rw [← hIset]; exact hpos1)
    rw [show m - 1 + 1 = m by omega] at hinc
    rw [hΓ, hlam, hpp, hℓ, Nat.sub_zero, show m - 1 + 1 = m by omega]
    have hsc := P.stop_count (Iset := Iset) hinc.2.1 hinc.1 hinc.2.2.1.symm
    have hpa := P.prec_add_prec hinc.1 hinc.2.1 hinc.2.2.1
    have hpn := P.pn_eq_prec (L.v (m - 1)) (L.v m)
    have hN := P.negpart_bound I hinc
    have hE : P.Ex (fun l => max (((min (P.Su (L.v m) l) (rk l (L.v (m - 1))) : ℕ) : ℝ) -
        rk l (L.v m)) 0) ≤ P.Ex (fun l => max (-(dif (L.v (m - 1)) (L.v m) l : ℝ)) 0) := by
      apply P.Ex_mono
      intro l _
      have hc : ((min (P.Su (L.v m) l) (rk l (L.v (m - 1))) : ℕ) : ℝ) ≤
          (rk l (L.v (m - 1)) : ℝ) :=
        Nat.cast_le.2 (min_le_right _ _)
      refine max_le_max ?_ le_rfl
      simp only [dif]
      push_cast at hc ⊢
      linarith
    have hla : 0 ≤ P.lam Iset (L.v m) := P.lam_nonneg _ _
    have := mul_le_mul_of_nonneg_left (hE.trans hN) hla
    linarith
  -- (9c) on the pair `(m-1, m)`, from `eq8c`
  have Xh9c : 2 ≤ m → 0 < lam 1 →
      Γ 1 - lam 1 * (t 1 - t 0) ≤ pp 1 + pp 1 / ℓ 1 + lam 1 * (pp 1 * ℓ 1 - (1 - pp 1) - P1 1) := by
    intro hm2 hpos1
    rw [hlam] at hpos1
    have hinc := L.incomp_of_lam_pos hmn (j := 1) le_rfl (by omega)
      (by rw [← hIset]; exact hpos1)
    rw [show m - 1 + 1 = m by omega] at hinc
    have hmono := L.mono (m - 1) m (by omega) (by omega) hmn
    have hp := P.orient I hHQ hinc hmono
    have hc := P.eq8c I (Iset := Iset) hinc hp
    have hb1 : P.pn (L.v (m - 1)) (L.v m) / P.ell (L.v (m - 1)) (L.v m) =
        P.bj (L.v (m - 1)) (L.v m) 1 := by
      have h1 := P.bj_one_pos hinc
      have h2 := P.bj_one_le_pn hinc
      unfold ell
      exact div_div_cancel₀ (by linarith)
    have hd1 : t 1 - t 0 = P.h (L.v m) - P.h (L.v (m - 1)) := by
      rw [ht, ht, Nat.sub_zero, L.H_of_le (i := m) hm1 hmn,
        L.H_of_le (i := m - 1) (by omega) (by omega)]
      ring
    rw [hd1, hΓ, hlam, hpp, hℓ, hP1, show m - 1 + 1 = m by omega, hb1]
    exact hc
  exact displacement_numeric m hm1 ((m : ℝ) - L.H m) t u lam Γ ℓ br P0 P1 pp
    Xht0 Xhtj Xhgap Xhu0 XhgapL XhgapR Xhlam Xhsum XhΓ1 XhΓu Xhpair Xhrev Xh9c Xhzero Xh7

/-- (11), using the dual poset for the other side. -/
theorem displacement (I : Inputs) (hHQ : P.HQ) (L : P.Lab) {i : ℕ} (hi1 : 1 ≤ i)
    (hin : i ≤ P.S.card) : |L.H i - i| < 782/1000 := by
  rw [abs_lt]
  constructor
  · have := P.displacement_upper I hHQ L hi1 hin
    linarith
  · have h := P.dual.displacement_upper I (P.HQ_dual hHQ) L.dual (i := P.S.card + 1 - i)
      (by omega) (show P.S.card + 1 - i ≤ P.S.card by omega)
    rw [L.dual_H (i := P.S.card + 1 - i) (by omega) (by omega),
      show P.S.card + 1 - (P.S.card + 1 - i) = i by omega,
      Nat.cast_sub (by omega : i ≤ P.S.card + 1)] at h
    push_cast at h
    linarith


/-- Section 2, local conclusion: no label `m` satisfies `Δ = m - h_m ≥ .570 + 3ξ` (`ξ ≥ 0`) together with (9a), (9b),
once `M < .784` is known.  Here `I = {1, …, m}`, `x = h_m - h_{m-1} - .8115`, `τ = 0`,
and `𝒮 = Slk I` is the slack of the weighted count. -/
theorem displacement_local_P (I : Inputs) (hHQ : P.HQ) (L : P.Lab) {m : ℕ} (hm1 : 1 ≤ m)
    (hmn : m ≤ P.S.card)
    (h11 : ∀ i, 1 ≤ i → i ≤ P.S.card → |L.H i - i| < 782/1000)
    (ξ : ℝ) (hξ : 0 ≤ ξ) (hΔ : 555/1000 + 3 * ξ ≤ (m : ℝ) - L.H m)
    (hx : 155/1000 ≤ L.H m - L.H (m - 1) - 8112/10000)
    (hF0 : P.Gam ((Finset.range m).image (fun j => L.v (m - j))) (L.v m) -
        P.Slk ((Finset.range m).image (fun j => L.v (m - j))) ≤
        281/1000 * (2 + ((m : ℝ) - L.H m)) + 22/1000 + 2 * ξ)
    (h9b : 1 < m → 0 < P.lam ((Finset.range m).image (fun j => L.v (m - j))) (L.v (m - 1)) →
      206/1000 ≤ P.Ex (fun l => max ((rk l (L.v m) : ℝ) - P.Su (L.v (m - 1)) l) 0) ∧
      37/1000 ≤ P.Pr (fun l => P.Su (L.v (m - 1)) l + 1 < rk l (L.v m))) :
    False := by
  -- the ideal `I = {1, …, m}`
  obtain ⟨Iset, hIset⟩ : ∃ Iset : Finset α,
      Iset = (Finset.range m).image (fun j => L.v (m - j)) := ⟨_, rfl⟩
  have hI : P.IsIdeal Iset := hIset ▸ L.ideal_range hmn
  have hne : Iset.Nonempty :=
    ⟨L.v m, hIset ▸ Finset.mem_image.2 ⟨0, Finset.mem_range.2 hm1, by rw [Nat.sub_zero]⟩⟩
  have hinj : ∀ j1 ∈ Finset.range m, ∀ j2 ∈ Finset.range m,
      L.v (m - j1) = L.v (m - j2) → j1 = j2 := by
    intro j1 hj1 j2 hj2 he
    rw [Finset.mem_range] at hj1 hj2
    have := L.inj (by omega) (by omega) (by omega) (by omega) he
    omega
  have hsumI : ∀ g : α → ℝ, ∑ a ∈ Iset, g a = ∑ j ∈ Finset.range m, g (L.v (m - j)) := by
    intro g
    rw [hIset, Finset.sum_image hinj]
  have hcard : Iset.card = m := by
    rw [hIset, Finset.card_image_of_injOn (fun x hx y hy h => hinj x hx y hy h),
      Finset.card_range]
  -- the sequences fed to the numerical lemma
  obtain ⟨t, ht⟩ : ∃ t : ℕ → ℝ, ∀ j, t j = L.H m - L.H (m - j) := ⟨_, fun _ => rfl⟩
  obtain ⟨u, hu⟩ : ∃ u : ℕ → ℝ, ∀ j, u j = P.w (L.v (m - j)) := ⟨_, fun _ => rfl⟩
  obtain ⟨lam, hlam⟩ : ∃ lam : ℕ → ℝ, ∀ j, lam j = P.lam Iset (L.v (m - j)) :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨Γ, hΓ⟩ : ∃ Γ : ℕ → ℝ, ∀ j, Γ j = P.Gam Iset (L.v (m - j)) := ⟨_, fun _ => rfl⟩
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : ℕ → ℝ, ∀ j, ℓ j = P.ell (L.v (m - j)) (L.v (m - j + 1)) :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨pp, hpp⟩ : ∃ pp : ℕ → ℝ, ∀ j, pp j = P.pn (L.v (m - j)) (L.v (m - j + 1)) :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨P0, hP0⟩ : ∃ P0 : ℕ → ℝ, ∀ j,
      P0 j = P.Pr (fun l => P.Su (L.v (m - j)) l < rk l (L.v (m - j + 1))) :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨P1, hP1⟩ : ∃ P1 : ℕ → ℝ, ∀ j,
      P1 j = P.Pr (fun l => P.Su (L.v (m - j)) l + 1 < rk l (L.v (m - j + 1))) :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨br, hbr⟩ : ∃ br : ℕ → ℝ, ∀ j,
      br j = 6141/20000 * P.ell (L.v (m - j)) (L.v (m - j + 1)) -
        P.Ex (fun l => max ((rk l (L.v (m - j + 1)) : ℝ) - P.Su (L.v (m - j)) l) 0) :=
    ⟨_, fun _ => rfl⟩
  have hsum1 : ∑ j ∈ Finset.range m, P.lam Iset (L.v (m - j)) = 1 :=
    (hsumI (P.lam Iset)).symm.trans (P.lam_sum hI hne)
  have e1 : t 1 - t 0 = L.H m - L.H (m - 1) := by
    rw [ht, ht, Nat.sub_zero]
    ring
  have Xht0 : t 0 = 0 := by rw [ht, Nat.sub_zero, sub_self]
  have Xhgap : ∀ j, 1 ≤ j → j ≤ m → 8112/10000 ≤ t j - t (j - 1) := by
    intro j hj1 hjm
    rw [ht, ht, show m - (j - 1) = m - j + 1 by omega]
    have g := (L.gap I hHQ (m - j) (by omega)).1
    linarith
  have Xhu0 : 1 ≤ u 0 := by
    rw [hu, Nat.sub_zero]
    exact P.w_ge_one (L.mem m hm1 hmn)
  have XhgapL : ∀ j, j < m → 4328/10000 + 1653/10000 * u j ≤ t (j + 1) - t j := by
    intro j hj
    rw [hu, ht, ht]
    obtain ⟨g1, -⟩ := (L.gap I hHQ (m - (j + 1)) (by omega)).2.2 (by omega)
    rw [show m - (j + 1) + 1 = m - j by omega] at g1
    linarith
  have XhgapR : ∀ j, 1 ≤ j → j < m → 4328/10000 + 1653/10000 * u j ≤ t j - t (j - 1) := by
    intro j hj1 hjm
    rw [hu, ht, ht, show m - (j - 1) = m - j + 1 by omega]
    obtain ⟨g1, -⟩ := (L.gap I hHQ (m - j) (by omega)).2.1 (by omega)
    linarith
  have Xhlam : ∀ j, j < m → 0 ≤ lam j := by
    intro j _
    rw [hlam]
    exact P.lam_nonneg _ _
  have Xhsum : ∑ j ∈ Finset.range m, lam j = 1 := by
    rw [Finset.sum_congr rfl (fun j _ => hlam j)]
    exact hsum1
  have XhΓ1 : ∀ j, j < m → Γ j ≤ 1 := by
    intro j hj
    rw [hΓ]
    exact P.Gam_le_one (L.mem _ (by omega) (by omega))
  have XhΓu : ∀ j, j < m → Γ j ≤ lam j * u j := by
    intro j hj
    rw [hΓ, hlam, hu]
    exact P.Gam_le_lam_w (L.mem _ (by omega) (by omega))
  have Xhzero : ∀ j, j < m → lam j = 0 → Γ j = 0 := by
    intro j _ h0
    rw [hlam] at h0
    rw [hΓ]
    exact P.Gam_zero h0
  have Xhpair : ∀ j, 1 ≤ j → j < m → 0 < lam j →
      1 ≤ ℓ j ∧ 48/100 + 1807/10000 * ℓ j ≤ t j - t (j - 1) ∧
      0 ≤ pp j ∧ pp j ≤ 6141/20000 ∧
      Γ j - lam j * (t j - t (j - 1)) ≤ pp j + lam j * br j ∧
      0 ≤ P1 j ∧ br j ≤ 6141/20000 * ℓ j - P0 j - P1 j ∧
      (∀ k : ℕ, 6141/20000 * ℓ j - P0 j ≤ (t j - t (j - 1)) + Ck k (ℓ j)) ∧
      (∀ k : ℕ, 1 ≤ k → -P1 j ≤ (t j - t (j - 1)) + Hk k (ℓ j)) := by
    intro j hj1 hjm hpos
    rw [hlam] at hpos
    have hinc := L.incomp_of_lam_pos hmn hj1 hjm (by rw [← hIset]; exact hpos)
    have hmono := L.mono (m - j) (m - j + 1) (by omega) (by omega) (by omega)
    have hp := P.orient I hHQ hinc hmono
    have hd : t j - t (j - 1) = P.h (L.v (m - j + 1)) - P.h (L.v (m - j)) := by
      rw [ht, ht, show m - (j - 1) = m - j + 1 by omega,
        L.H_of_le (i := m - j + 1) (by omega) (by omega),
        L.H_of_le (i := m - j) (by omega) (by omega)]
      ring
    rw [hd, hℓ, hpp, hlam, hΓ, hbr, hP0, hP1]
    refine ⟨P.one_le_ell hinc, ?_, P.Pr_nonneg _, hp, P.eq8p I hinc hp, P.Pr_nonneg _, ?_,
      fun k => P.eq9 I hinc hp k, fun k hk => P.eq9' I hinc hp k hk⟩
    · have g := L.gap_ell I hHQ (i := m - j) (by omega) (by omega) hinc
      rw [L.H_of_le (i := m - j + 1) (by omega) (by omega),
        L.H_of_le (i := m - j) (by omega) (by omega)] at g
      exact g
    · have := P.EB_ge (L.v (m - j)) (L.v (m - j + 1))
      linarith
  rw [← hIset] at hF0 h9b
  have hS : 0 ≤ P.Slk Iset := P.Slk_nonneg I hI hne
  have Xhtj : ∀ j, j ≤ m → t j ≤ j + 227/1000 := by
    intro j hj
    rw [ht]
    rcases Nat.eq_zero_or_pos (m - j) with h0 | h0
    · have hjm : j = m := by omega
      rw [h0, L.H_zero, hjm]
      linarith
    · have h := h11 (m - j) h0 (by omega)
      rw [abs_lt, Nat.cast_sub hj] at h
      linarith [h.1]
  have Xhx : 155/1000 ≤ t 1 - t 0 - 8112/10000 := by
    rw [e1]
    exact hx
  have XhF0 : Γ 0 - P.Slk Iset ≤ 281/1000 * (2 + ((m : ℝ) - L.H m)) + 22/1000 + 2 * ξ := by
    rw [hΓ, Nat.sub_zero]
    exact hF0
  -- (9b) on the pair `(m-1, m)`
  have Xh9b : 2 ≤ m → 0 < lam 1 → br 1 ≤ 6141/20000 * ℓ 1 - 206/1000 ∧ 37/1000 ≤ P1 1 := by
    intro hm2 hpos1
    rw [hlam] at hpos1
    obtain ⟨hB1, hB2⟩ := h9b (by omega) hpos1
    rw [hbr, hℓ, hP1, show m - 1 + 1 = m by omega]
    exact ⟨by linarith, hB2⟩
  -- (9c) on the pair `(m-1, m)`, from `eq8c`
  have Xh9c : 2 ≤ m → 0 < lam 1 →
      Γ 1 - lam 1 * (t 1 - t 0) ≤ pp 1 + pp 1 / ℓ 1 + lam 1 * (pp 1 * ℓ 1 - (1 - pp 1) - P1 1) := by
    intro hm2 hpos1
    rw [hlam] at hpos1
    have hinc := L.incomp_of_lam_pos hmn (j := 1) le_rfl (by omega)
      (by rw [← hIset]; exact hpos1)
    rw [show m - 1 + 1 = m by omega] at hinc
    have hmono := L.mono (m - 1) m (by omega) (by omega) hmn
    have hp := P.orient I hHQ hinc hmono
    have hc := P.eq8c I (Iset := Iset) hinc hp
    have hb1 : P.pn (L.v (m - 1)) (L.v m) / P.ell (L.v (m - 1)) (L.v m) =
        P.bj (L.v (m - 1)) (L.v m) 1 := by
      have h1 := P.bj_one_pos hinc
      have h2 := P.bj_one_le_pn hinc
      unfold ell
      exact div_div_cancel₀ (by linarith)
    have hd1 : t 1 - t 0 = P.h (L.v m) - P.h (L.v (m - 1)) := by
      rw [ht, ht, Nat.sub_zero, L.H_of_le (i := m) hm1 hmn,
        L.H_of_le (i := m - 1) (by omega) (by omega)]
      ring
    rw [hd1, hΓ, hlam, hpp, hℓ, hP1, show m - 1 + 1 = m by omega, hb1]
    exact hc
  -- (7) with the slack kept, from `bc82_eq`
  have Xh7 : (m : ℝ) - L.H m + 1 ≤
      ∑ j ∈ Finset.range m, (Γ j - lam j * t j) - P.Slk Iset := by
    have hb := P.bc82_eq hI hne
    rw [hcard, hsumI (fun a => P.lam Iset a * P.h a), hsumI (P.Gam Iset)] at hb
    have e2 : ∑ j ∈ Finset.range m, (Γ j - lam j * t j) =
        ∑ j ∈ Finset.range m, P.Gam Iset (L.v (m - j)) -
          L.H m * ∑ j ∈ Finset.range m, P.lam Iset (L.v (m - j)) +
          ∑ j ∈ Finset.range m, P.lam Iset (L.v (m - j)) * P.h (L.v (m - j)) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j hj
      rw [Finset.mem_range] at hj
      rw [hΓ, hlam, ht, L.H_of_le (i := m - j) (by omega) (by omega)]
      ring
    rw [e2, hsum1]
    linarith
  have hlt := displacement_local m hm1 ((m : ℝ) - L.H m) (P.Slk Iset) ξ t u lam Γ ℓ br P0 P1
    pp Xht0 Xhtj Xhgap Xhu0 XhgapL XhgapR Xhlam Xhsum XhΓ1 XhΓu Xhpair Xhzero hS hξ Xhx XhF0
    Xh9b Xh9c Xh7
  linarith

end FP

end OneThird
