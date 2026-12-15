import SpherePack.SPXBAux13

/-!
# The main estimate for one back-segment datum (Proposition 6.1, `l > b_*`)
-/

open Module Real
noncomputable section
namespace SpherePack
namespace SPXBAux
open SPX LatGen Digit

variable {p k : ℕ} [Fact p.Prime]

lemma NA_pos (hk : 1 ≤ k) : 0 < (Fintype.card (Line p k) : ℝ) * ((p : ℝ) - 1) := by
  rw [SPAux.card_line_real]
  have h2 : (2 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
  have : (p : ℝ) ≤ (p : ℝ) ^ k := le_self_pow₀ (by linarith) (by omega)
  linarith

lemma xlog_le (t : ℝ) (h0 : 0 ≤ t) : t * Real.log (1 / t) ≤ 1 - t := by
  rcases h0.eq_or_lt with h | h
  · subst h; simp
  · have := Real.log_le_sub_one_of_pos (one_div_pos.2 h)
    have h2 : t * Real.log (1 / t) ≤ t * (1 / t - 1) := mul_le_mul_of_nonneg_left this h.le
    rw [mul_sub, mul_one_div_cancel h.ne', mul_one] at h2
    exact h2

lemma xlog_nonneg (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : 0 ≤ t * Real.log (1 / t) := by
  rcases h0.eq_or_lt with h | h
  · subst h; simp
  · exact mul_nonneg h.le (Real.log_nonneg (by rw [le_div_iff₀ h]; linarith))

/-- arithmetic, small `t` -/
lemma arith_small (u A' ent D U K1 hJe hJt v z δ L lp t Cerr β Cq sv ee : ℝ)
    (hee : ee = 0 ∨ ee = 1) (hUK : U + K1 = u) (hDent : A' * ent ≤ D) (hu0 : 0 ≤ u)
    (hJd : K1 * D - 2 * t * Cq * A' * lp ≤ hJe - t * hJt)
    (hvzl : v * z * lp * t = 2 * sv * lp * t - δ * v * lp * t)
    (hvz0 : 0 ≤ v * z) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hLp : L ≤ lp) (hpL : lp ≤ 2 * L) (hL0 : 0 ≤ L)
    (hc1 : 4 * Cq * A' + 4 * sv ≤ Cerr * β * u * A') (hCq : 0 ≤ Cq * A') (hsv : 0 ≤ sv)
    (hδv : 0 ≤ δ * v) :
    u * A' * ent + v * L * (z * ee * (1 - t) + δ * (1 - ee) * t) - Cerr * β * u * A' * L * t ≤
      U * D + (hJe - t * hJt) + v * z * lp * (ee - t) := by
  have p1 : 0 ≤ u * (D - A' * ent) := mul_nonneg hu0 (by linarith)
  have p3 : 0 ≤ t * (2 * L - lp) * (Cq * A') := mul_nonneg (mul_nonneg ht0 (by linarith)) hCq
  have p4 : 0 ≤ t * L * (Cerr * β * u * A' - 4 * Cq * A' - 4 * sv) :=
    mul_nonneg (mul_nonneg ht0 hL0) (by linarith)
  have p5 : 0 ≤ (lp - L) * (δ * v * t) := mul_nonneg (by linarith) (mul_nonneg hδv ht0)
  have p6 : 0 ≤ t * (2 * L - lp) * sv := mul_nonneg (mul_nonneg ht0 (by linarith)) hsv
  have p7 : 0 ≤ t * L * sv := mul_nonneg (mul_nonneg ht0 hL0) hsv
  have hUD : U * D = u * D - K1 * D := by rw [← hUK]; ring
  rcases hee with rfl | rfl
  · nlinarith [p1, p3, p4, p5, p6, p7]
  · have p2 : 0 ≤ (lp - L) * (v * z * (1 - t)) := mul_nonneg (by linarith) (mul_nonneg hvz0 (by linarith))
    nlinarith [p1, p2, p3, p4, p7]

/-- arithmetic, large `t` -/
lemma arith_large (u A' ent D U K1 hJe hJt v z δ L lp t Cerr β sv ee : ℝ)
    (hee : ee = 0 ∨ ee = 1) (hUK : U + K1 = u) (hDent : A' * ent ≤ D) (hU0 : 0 ≤ U)
    (hJd : (1 - ee) * (2 * t * sv * lp) ≤ hJe - t * hJt)
    (hvzl : v * z * lp * t = 2 * sv * lp * t - δ * v * lp * t)
    (hvz0 : 0 ≤ v * z) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hLp : L ≤ lp) (hL1 : 1 ≤ L)
    (hent0 : 0 ≤ ent) (hent1 : ent ≤ 1 - t) (hK10 : 0 ≤ K1) (hA'0 : 0 ≤ A')
    (hc3 : K1 ≤ Cerr * β * u) (hδv : 0 ≤ δ * v) :
    u * A' * ent + v * L * (z * ee * (1 - t) + δ * (1 - ee) * t) -
        Cerr * β * u * A' * L * (1 - t) ≤
      U * D + (hJe - t * hJt) + v * z * lp * (ee - t) := by
  have q1 : 0 ≤ U * (D - A' * ent) := mul_nonneg hU0 (by linarith)
  have q2 : 0 ≤ K1 * A' * (1 - t - ent) := mul_nonneg (mul_nonneg hK10 hA'0) (by linarith)
  have q3 : 0 ≤ (Cerr * β * u - K1) * A' * (1 - t) := mul_nonneg (mul_nonneg (by linarith) hA'0) (by linarith)
  have q4 : 0 ≤ Cerr * β * u * A' * (1 - t) * (L - 1) :=
    mul_nonneg (mul_nonneg (mul_nonneg (by linarith) hA'0) (by linarith)) (by linarith)
  have p5 : 0 ≤ (lp - L) * (δ * v * t) := mul_nonneg (by linarith) (mul_nonneg hδv ht0)
  have hUu : U = u - K1 := by linarith
  have hUA : U * (A' * ent) = u * (A' * ent) - K1 * (A' * ent) := by rw [hUu]; ring
  rcases hee with rfl | rfl
  · linarith [q1, q2, q3, q4, p5, hUA]
  · have p2 : 0 ≤ (lp - L) * (v * z * (1 - t)) := mul_nonneg (by linarith) (mul_nonneg hvz0 (by linarith))
    linarith [q1, q2, q3, q4, p2, hUA]

namespace BD
variable {u v s : ℕ} (B : BD p k u v s)

/-- the constant fixed by covolume one -/
def Xc (z : ℝ) : ℝ :=
  v * z * Real.log p + Fintype.card B.Unt * rr (Finset.univ : Finset (Line p k)) + B.hJ true Finset.univ

/-- the scaling of the non-trivial coordinates -/
def μB (z : ℝ) : ℝ :=
  Real.exp (-ψ0 p - B.Xc z / (2 * (u * ((Fintype.card (Line p k) : ℝ) * ((p : ℝ) - 1)))))

lemma card_Unt : (Fintype.card B.Unt : ℝ) + B.nG * k = u := by
  have h : Fintype.card B.Unt = u - k * B.nG := by
    rw [Fintype.card_subtype]
    have : (Finset.univ.filter (fun κ : Fin u => k * B.nG ≤ κ.1)) =
        (Finset.univ.filter (fun κ : Fin u => κ.1 < k * B.nG))ᶜ := by
      ext κ; simp
    rw [this, Finset.card_compl, Fintype.card_fin, Fin.card_filter_val_lt, min_eq_right B.hu]
  rw [h, Nat.cast_sub B.hu]; push_cast; ring

theorem Hsec_B (hu : 1 ≤ u) (hk : 1 ≤ k) (z : ℝ) (𝓛 : Finset (Line p k)) (e : Bool) :
    Hsec p k u v (scaled p k u v B.Γ (sc p k u v (B.μB z) z)) 𝓛 e =
      Fintype.card B.Unt * (rr 𝓛 - 𝓛.card / Fintype.card (Line p k) * rr (Finset.univ : Finset (Line p k))) +
        (B.hJ e 𝓛 - 𝓛.card / Fintype.card (Line p k) * B.hJ true Finset.univ) +
        v * z * Real.log p * ((if e then 1 else 0) - 𝓛.card / Fintype.card (Line p k)) := by
  rw [B.Hsec_formula (B.μB z) z (Real.exp_pos _)]
  have hNA := NA_pos (p := p) hk
  have hu' : (0 : ℝ) < u := by exact_mod_cast hu
  have hp1 : (p : ℝ) - 1 ≠ 0 := by
    have h2 : (2 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
    linarith
  have hN : (Fintype.card (Line p k) : ℝ) ≠ 0 := by
    intro h0; rw [h0, zero_mul] at hNA; exact lt_irrefl _ hNA
  have hlog : 2 * ψ0 p + 2 * Real.log (B.μB z) =
      -(B.Xc z / (u * ((Fintype.card (Line p k) : ℝ) * ((p : ℝ) - 1)))) := by
    rw [μB, Real.log_exp]
    field_simp
    ring
  rw [hlog]
  unfold Xc
  cases e <;> simp <;> field_simp <;> ring

theorem Hsec_B_univ (hu : 1 ≤ u) (hk : 1 ≤ k) (z : ℝ) :
    Hsec p k u v (scaled p k u v B.Γ (sc p k u v (B.μB z) z)) Finset.univ true = 0 := by
  rw [B.Hsec_B hu hk]
  have hN : (Fintype.card (Line p k) : ℝ) ≠ 0 := by
    intro h0
    have := NA_pos (p := p) hk
    rw [h0, zero_mul] at this; exact lt_irrefl _ this
  rw [Finset.card_univ, div_self hN]
  simp

lemma hJ_univ_le (C : ℝ) (hC : 0 ≤ C)
    (hrel : ((B.D.J.relIndex (Bk p k) : ℕ) : ℝ) ≤ (p : ℝ) ^ (C * k * ((p : ℝ) ^ k - 1))) :
    B.hJ true Finset.univ ≤ (B.nG * k : ℕ) * rr (Finset.univ : Finset (Line p k)) +
      2 * (B.nG * C * k) * ((p : ℝ) ^ k - 1) * Real.log p := by
  rw [B.hJ_univ_true]
  haveI := (B.PJ_lat Finset.univ).1; haveI := (B.PJ_lat Finset.univ).2
  haveI := (B.RJ_lat Finset.univ).1; haveI := (B.RJ_lat Finset.univ).2
  have h2 := relIndex_pos (B.PJ Finset.univ) (B.RJ Finset.univ) (B.PJ_le Finset.univ)
  rw [B.relIndex_PJ] at h2
  have hlogp : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast (Fact.out : p.Prime).one_lt.le)
  have hA : 0 ≤ (p : ℝ) ^ k - 1 := by
    have : (1 : ℝ) ≤ (p : ℝ) ^ k := one_le_pow₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt.le)
    linarith
  rcases Nat.eq_zero_or_pos B.nG with h0 | h0
  · rw [h0]; simp
  · have hr1 : 1 ≤ B.D.J.relIndex (Bk p k) := by
      rcases Nat.eq_zero_or_pos (B.D.J.relIndex (Bk p k)) with hz | hz
      · rw [hz, zero_pow h0.ne'] at h2; omega
      · exact hz
    have hr1' : (1 : ℝ) ≤ (B.D.J.relIndex (Bk p k) : ℝ) := by exact_mod_cast hr1
    have hl := Real.log_le_log (by linarith) hrel
    rw [Real.log_rpow SPAux.p_pos'] at hl
    push_cast
    rw [Real.log_pow]
    have hng : (0 : ℝ) ≤ B.nG := Nat.cast_nonneg _
    nlinarith [mul_le_mul_of_nonneg_left hl hng]

/-- the main estimate for one datum -/
theorem main_B (hu : 1 ≤ u) (hk : 1 ≤ k) (z δ L β Cerr C : ℝ) (hC : 0 ≤ C)
    (hrel : ((B.D.J.relIndex (Bk p k) : ℕ) : ℝ) ≤ (p : ℝ) ^ (C * k * ((p : ℝ) ^ k - 1)))
    (hz : z = 2 * s - δ) (hz0 : 0 ≤ z) (hδ : 0 < δ) (hLp : L ≤ Real.log p) (hpL : Real.log p ≤ 2 * L)
    (hL1 : 1 ≤ L)
    (hc1 : 4 * (B.nG * C * k) * ((p : ℝ) ^ k - 1) + 4 * (s * v) ≤ Cerr * β * u * ((p : ℝ) ^ k - 1))
    (hc3 : (B.nG * k : ℝ) ≤ Cerr * β * u)
    (hUB : ∀ S : Finset (SPReg.Ag p k), SPReg.IsLineUnion p k S → (0 : SPReg.Ag p k) ∉ S →
      ((p : ℝ) ^ k - 1) * (S.card / ((p : ℝ) ^ k - 1) * Real.log (1 / (S.card / ((p : ℝ) ^ k - 1)))) ≤
        SPReg.HR p k S - k * Real.log p * (S.card / ((p : ℝ) ^ k - 1)))
    (𝓛 : Finset (Line p k)) (e : Bool) :
    u * ((p : ℝ) ^ k - 1) * ((𝓛.card / Fintype.card (Line p k)) *
        Real.log (1 / (𝓛.card / Fintype.card (Line p k)))) +
      v * L * (z * (if e then 1 else 0) * (1 - 𝓛.card / Fintype.card (Line p k)) +
        δ * (1 - (if e then 1 else 0)) * (𝓛.card / Fintype.card (Line p k))) -
      Cerr * β * u * ((p : ℝ) ^ k - 1) * L *
        min ((𝓛.card : ℝ) / Fintype.card (Line p k)) (1 - (𝓛.card : ℝ) / Fintype.card (Line p k)) ≤
      Hsec p k u v (scaled p k u v B.Γ (sc p k u v (B.μB z) z)) 𝓛 e := by
  rw [B.Hsec_B hu hk]
  set A' : ℝ := (p : ℝ) ^ k - 1 with hA'def
  set t : ℝ := 𝓛.card / Fintype.card (Line p k) with htdef
  set ee : ℝ := if e then 1 else 0 with heedef
  have hNA := NA_pos (p := p) hk
  have hA' : A' = Fintype.card (Line p k) * ((p : ℝ) - 1) := (SPAux.card_line_real k).symm
  have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by
    have h2 : (2 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
    linarith
  have hN : (0 : ℝ) < Fintype.card (Line p k) := by
    by_contra hneg
    have : (Fintype.card (Line p k) : ℝ) = 0 := le_antisymm (not_lt.1 hneg) (Nat.cast_nonneg _)
    rw [this, zero_mul] at hNA; exact lt_irrefl _ hNA
  have hA'pos : 0 < A' := by rw [hA']; exact hNA
  have ht0 : 0 ≤ t := div_nonneg (Nat.cast_nonneg _) hN.le
  have ht1 : t ≤ 1 := by
    rw [htdef, div_le_one hN]; exact_mod_cast Finset.card_le_univ 𝓛
  have hlp : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast (Fact.out : p.Prime).one_lt.le)
  -- the unsplit bound
  have hScard : ((SPAux.lineSet 𝓛 false).card : ℝ) / A' = t := by
    rw [SPAux.card_lineSet]
    have h1p : 1 ≤ p := (Fact.out : p.Prime).one_lt.le
    simp only [Bool.false_eq_true, if_false, zero_add]
    push_cast [Nat.cast_sub h1p]
    rw [hA', htdef]
    field_simp
  have hD := hUB (SPAux.lineSet 𝓛 false) (SPAux.lineSet_isLineUnion 𝓛 false)
    (by rw [SPAux.zero_mem_lineSet]; simp)
  rw [hScard] at hD
  have hrr : rr 𝓛 - t * rr (Finset.univ : Finset (Line p k)) =
      SPReg.HR p k (SPAux.lineSet 𝓛 false) - k * Real.log p * t := by
    rw [rr_eq hk, rr_eq hk, SPAux.HR_nonzero hk, Finset.card_univ]
    have : (𝓛.card : ℝ) = t * Fintype.card (Line p k) := by
      rw [htdef]; field_simp
    rw [this]; ring
  rw [hrr]
  set D := SPReg.HR p k (SPAux.lineSet 𝓛 false) - k * Real.log p * t with hDdef
  have hent0 := xlog_nonneg t ht0 ht1
  have hent1 := xlog_le t ht0
  have hUK := B.card_Unt
  have hU0 : (0 : ℝ) ≤ Fintype.card B.Unt := Nat.cast_nonneg _
  have hK10 : (0 : ℝ) ≤ B.nG * k := by positivity
  have hv0 : (0 : ℝ) ≤ v := Nat.cast_nonneg _
  have hu0 : (0 : ℝ) ≤ u := Nat.cast_nonneg _
  have hsv : (0 : ℝ) ≤ s * v := by positivity
  have hvz0 : 0 ≤ v * z := mul_nonneg hv0 hz0
  have hδv : 0 ≤ δ * v := mul_nonneg hδ.le hv0
  have hvzl : v * z * Real.log p * t = 2 * (s * v) * Real.log p * t - δ * v * Real.log p * t := by
    rw [hz]; ring
  have hee : ee = 0 ∨ ee = 1 := by rw [heedef]; cases e <;> simp
  by_cases hthalf : t ≤ 1 / 2
  · have hmin : min t (1 - t) = t := min_eq_left (by linarith)
    rw [hmin]
    have hJe1 := B.hJ_ge e 𝓛
    have hJt1 := B.hJ_univ_le C hC hrel
    push_cast at hJe1 hJt1
    have hJd : (B.nG * k : ℝ) * D - 2 * t * (B.nG * C * k) * A' * Real.log p ≤
        B.hJ e 𝓛 - t * B.hJ true Finset.univ := by
      have h1 := mul_le_mul_of_nonneg_left hJt1 ht0
      rw [← hrr]
      nlinarith [h1, hJe1]
    have hCq : 0 ≤ (B.nG * C * k) * A' := by positivity
    exact arith_small u A' (t * Real.log (1 / t)) D (Fintype.card B.Unt) (B.nG * k) (B.hJ e 𝓛)
      (B.hJ true Finset.univ) v z δ L (Real.log p) t Cerr β (B.nG * C * k) (s * v) ee hee hUK hD hu0
      hJd hvzl hvz0 ht0 ht1 hLp hpL (by linarith) (by linarith) hCq hsv hδv
  · have hmin : min t (1 - t) = 1 - t := min_eq_right (by linarith)
    rw [hmin]
    have hsym := B.hJ_symm e 𝓛
    have hJd : (1 - ee) * (2 * t * (s * v) * Real.log p) ≤ B.hJ e 𝓛 - t * B.hJ true Finset.univ := by
      cases e
      · have h2 := B.hJ_univ_false
        simp only [heedef, Bool.false_eq_true, if_false, sub_zero, one_mul]
        rw [h2] at hsym
        change t * _ ≤ _ at hsym
        have h3 : t * (B.hJ true Finset.univ + 2 * ((s : ℝ) * v) * Real.log p) =
            t * B.hJ true Finset.univ + 2 * t * ((s : ℝ) * v) * Real.log p := by ring
        linarith
      · simp only [heedef, if_true, sub_self, zero_mul]
        change t * _ ≤ _ at hsym
        linarith
    exact arith_large u A' (t * Real.log (1 / t)) D (Fintype.card B.Unt) (B.nG * k) (B.hJ e 𝓛)
      (B.hJ true Finset.univ) v z δ L (Real.log p) t Cerr β (s * v) ee hee hUK hD hU0 hJd hvzl hvz0
      ht0 ht1 hLp hL1 hent0 hent1 hK10 hA'pos.le hc3 hδv

end BD
end SPXBAux
end SpherePack
