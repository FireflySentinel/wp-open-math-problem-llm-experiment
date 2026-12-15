import SpherePack.SPXBAux2
import SpherePack.SPXBAux3
import SpherePack.LatGen

/-!
# One copy of the regular representation in Y-coordinates (proof of Proposition 6.1)

Y-points of a copy: `(ℓ, t)` with `ℓ ∈ 𝓛`, `t ≠ 0`. A function `g` on them is completed to a line function
(sum zero on each line, zero off `𝓛`) and synthesised to a group function `gf g`. `Rc 𝓛`: the `g` with
integral `gf g`. `2 log covol (Rc 𝓛) = H_R(S) - |𝓛| log d₁` with `d₁` the determinant of one line block.
-/

open Module Real
noncomputable section
namespace SpherePack
namespace SPXBAux
open SPX LatGen

variable {p k : ℕ} [Fact p.Prime]

/-- Y-points of one copy -/
abbrev Yc (p k : ℕ) [Fact p.Prime] (𝓛 : Finset (Line p k)) :=
  {q : Line p k × ZMod p // q.1 ∈ 𝓛 ∧ q.2 ≠ 0}

/-- extension by zero of a function on the Y-points -/
def ex (𝓛 : Finset (Line p k)) (g : Yc p k 𝓛 → ℝ) (ℓ : Line p k) (t : ZMod p) : ℝ :=
  if hh : ℓ ∈ 𝓛 ∧ t ≠ 0 then g ⟨(ℓ, t), hh⟩ else 0

/-- completion of a function on the Y-points to a line function (sum zero on each line) -/
def lf (𝓛 : Finset (Line p k)) (g : Yc p k 𝓛 → ℝ) (ℓ : Line p k) (t : ZMod p) : ℝ :=
  ex 𝓛 g ℓ t - if t = 0 then ∑ t'', ex 𝓛 g ℓ t'' else 0

lemma lf_sum (𝓛 : Finset (Line p k)) (g : Yc p k 𝓛 → ℝ) (ℓ : Line p k) :
    ∑ t, lf 𝓛 g ℓ t = 0 := by
  simp only [lf, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true, sub_self]

lemma ex_add (𝓛 : Finset (Line p k)) (g g' : Yc p k 𝓛 → ℝ) (ℓ : Line p k) (t : ZMod p) :
    ex 𝓛 (g + g') ℓ t = ex 𝓛 g ℓ t + ex 𝓛 g' ℓ t := by
  unfold ex; split_ifs <;> simp

lemma ex_smul (𝓛 : Finset (Line p k)) (c : ℝ) (g : Yc p k 𝓛 → ℝ) (ℓ : Line p k) (t : ZMod p) :
    ex 𝓛 (c • g) ℓ t = c * ex 𝓛 g ℓ t := by
  unfold ex; split_ifs <;> simp

lemma lf_add (𝓛 : Finset (Line p k)) (g g' : Yc p k 𝓛 → ℝ) (ℓ : Line p k) (t : ZMod p) :
    lf 𝓛 (g + g') ℓ t = lf 𝓛 g ℓ t + lf 𝓛 g' ℓ t := by
  simp only [lf, ex_add, Finset.sum_add_distrib]; split_ifs <;> ring

lemma lf_smul (𝓛 : Finset (Line p k)) (c : ℝ) (g : Yc p k 𝓛 → ℝ) (ℓ : Line p k) (t : ZMod p) :
    lf 𝓛 (c • g) ℓ t = c * lf 𝓛 g ℓ t := by
  simp only [lf, ex_smul, ← Finset.mul_sum]; split_ifs <;> ring

lemma ex_Y (𝓛 : Finset (Line p k)) (g : Yc p k 𝓛 → ℝ) (q : Yc p k 𝓛) :
    ex 𝓛 g q.1.1 q.1.2 = g q := by
  unfold ex; rw [dif_pos q.2]

lemma lf_Y (𝓛 : Finset (Line p k)) (g : Yc p k 𝓛 → ℝ) (q : Yc p k 𝓛) :
    lf 𝓛 g q.1.1 q.1.2 = g q := by
  unfold lf; rw [if_neg q.2.2, ex_Y, sub_zero]

lemma ex_int (𝓛 : Finset (Line p k)) (g : Yc p k 𝓛 → ℝ) (hg : ∀ q, ∃ n : ℤ, g q = n)
    (ℓ : Line p k) (t : ZMod p) : ∃ n : ℤ, ex 𝓛 g ℓ t = n := by
  unfold ex
  split_ifs with h
  · exact hg _
  · exact ⟨0, by simp⟩

lemma lf_int (𝓛 : Finset (Line p k)) (g : Yc p k 𝓛 → ℝ) (hg : ∀ q, ∃ n : ℤ, g q = n)
    (ℓ : Line p k) (t : ZMod p) : ∃ n : ℤ, lf 𝓛 g ℓ t = n := by
  choose n hn using fun t => ex_int 𝓛 g hg ℓ t
  unfold lf
  split_ifs
  · exact ⟨n t - ∑ t'', n t'', by simp [hn]⟩
  · exact ⟨n t, by simp [hn]⟩

/-- the group function of a copy -/
def gf (𝓛 : Finset (Line p k)) (g : Yc p k 𝓛 → ℝ) : (Fin k → ZMod p) → ℝ :=
  SPAux.synth 0 (lf 𝓛 g)

lemma gf_apply (𝓛 : Finset (Line p k)) (g : Yc p k 𝓛 → ℝ) (y : Fin k → ZMod p) :
    gf 𝓛 g y = ∑ ℓ : Line p k, lf 𝓛 g ℓ (SPReg.dot p k ℓ.1 y) := by
  simp [gf, SPAux.synth]

lemma gf_add (𝓛 : Finset (Line p k)) (g g' : Yc p k 𝓛 → ℝ) (y : Fin k → ZMod p) :
    gf 𝓛 (g + g') y = gf 𝓛 g y + gf 𝓛 g' y := by
  simp [gf_apply, lf_add, Finset.sum_add_distrib]

lemma gf_smul (𝓛 : Finset (Line p k)) (c : ℝ) (g : Yc p k 𝓛 → ℝ) (y : Fin k → ZMod p) :
    gf 𝓛 (c • g) y = c * gf 𝓛 g y := by
  simp [gf_apply, lf_smul, Finset.mul_sum]

lemma gf_zsmul (𝓛 : Finset (Line p k)) (n : ℤ) (g : Yc p k 𝓛 → ℝ) (y : Fin k → ZMod p) :
    gf 𝓛 (n • g) y = n * gf 𝓛 g y := by
  rw [← gf_smul]; congr 1; funext q; simp

lemma gf_zero (𝓛 : Finset (Line p k)) (y : Fin k → ZMod p) : gf 𝓛 0 y = 0 := by
  have := gf_smul 𝓛 0 0 y
  simpa using this

lemma coefL_gf (𝓛 : Finset (Line p k)) (g : Yc p k 𝓛 → ℝ) (ℓ : Line p k) (t : ZMod p) :
    SPAux.coefL ℓ (gf 𝓛 g) t = lf 𝓛 g ℓ t :=
  SPAux.coefL_synth 0 _ (lf_sum 𝓛 g) ℓ t

lemma gf_int (𝓛 : Finset (Line p k)) (g : Yc p k 𝓛 → ℝ) (hg : ∀ q, ∃ n : ℤ, g q = n)
    (y : Fin k → ZMod p) : ∃ n : ℤ, gf 𝓛 g y = n := by
  choose n hn using fun ℓ t => lf_int 𝓛 g hg ℓ t
  exact ⟨∑ ℓ : Line p k, n ℓ (SPReg.dot p k ℓ.1 y), by simp [gf_apply, hn]⟩

/-- the integral functions on one copy -/
def Rc (𝓛 : Finset (Line p k)) : Submodule ℤ (Yc p k 𝓛 → ℝ) where
  carrier := {g | ∀ y, ∃ n : ℤ, gf 𝓛 g y = n}
  add_mem' := by
    intro g g' hg hg' y
    obtain ⟨n, hn⟩ := hg y
    obtain ⟨n', hn'⟩ := hg' y
    exact ⟨n + n', by rw [gf_add, hn, hn']; push_cast; ring⟩
  zero_mem' := fun y => ⟨0, by simp [gf_zero]⟩
  smul_mem' := by
    intro n g hg y
    obtain ⟨m, hm⟩ := hg y
    exact ⟨n * m, by rw [gf_zsmul, hm]; push_cast; ring⟩

lemma mem_Rc (𝓛 : Finset (Line p k)) (g : Yc p k 𝓛 → ℝ) :
    g ∈ Rc 𝓛 ↔ ∀ y, ∃ n : ℤ, gf 𝓛 g y = n := Iff.rfl

/-- integral group function forces `p^k g` integral -/
lemma pk_int_of_gf (𝓛 : Finset (Line p k)) (g : Yc p k 𝓛 → ℝ) (hg : ∀ y, ∃ n : ℤ, gf 𝓛 g y = n)
    (q : Yc p k 𝓛) : ∃ n : ℤ, (p : ℝ) ^ k * g q = n := by
  obtain ⟨n, hn⟩ := SPAux.int_mul_coefL (k := k) le_rfl (SPAux.one_le_v_of_line q.1.1)
    (gf 𝓛 g) hg q.1.1 q.1.2
  refine ⟨n, ?_⟩
  rw [← hn, coefL_gf, lf_Y]

lemma Rc_lat (𝓛 : Finset (Line p k)) : ∃ _ : DiscreteTopology (Rc 𝓛), IsZLattice ℝ (Rc 𝓛) := by
  have hpk : 0 < p ^ k := pow_pos (Fact.out : p.Prime).pos k
  refine sandwich (Zpi _) _ (p ^ k) hpk (fun g hg => ?_) (fun g hg => ?_)
  · have : g ∈ Rc 𝓛 := fun y => gf_int 𝓛 g ((mem_Zpi g).1 hg) y
    exact natsmul_mem _ this _
  · rw [mem_Zpi]
    intro q
    obtain ⟨n, hn⟩ := pk_int_of_gf 𝓛 g hg q
    exact ⟨n, by simp [← hn]⟩

/-! ### Transport to the model section lattice -/

lemma gf_mem_VS (𝓛 : Finset (Line p k)) (g : Yc p k 𝓛 → ℝ) :
    WithLp.toLp 2 (gf 𝓛 g) ∈ SPReg.VS p k (SPAux.lineSet 𝓛 false) := by
  rw [SPAux.mem_VS_iff]
  have hF : (fun x => (WithLp.toLp 2 (gf 𝓛 g) : SPReg.RE p k) x) = gf 𝓛 g := rfl
  rw [hF]
  refine ⟨fun _ => SPAux.meanF_synth 0 _ (lf_sum 𝓛 g), fun ℓ hℓ t => ?_⟩
  rw [coefL_gf]
  simp [lf, ex, hℓ]

/-- `g ↦ gf g` into `V_S` -/
def φc (𝓛 : Finset (Line p k)) : (Yc p k 𝓛 → ℝ) →ₗ[ℝ] SPReg.VS p k (SPAux.lineSet 𝓛 false) where
  toFun g := ⟨WithLp.toLp 2 (gf 𝓛 g), gf_mem_VS 𝓛 g⟩
  map_add' g g' := by
    apply Subtype.ext; ext x
    simp [gf_add]
  map_smul' c g := by
    apply Subtype.ext; ext x
    simp [gf_smul]

lemma φc_apply (𝓛 : Finset (Line p k)) (g : Yc p k 𝓛 → ℝ) (x : Fin k → ZMod p) :
    ((φc 𝓛 g : SPReg.VS p k (SPAux.lineSet 𝓛 false)) : SPReg.RE p k) x = gf 𝓛 g x := rfl

lemma φc_bij (hk : 1 ≤ k) (𝓛 : Finset (Line p k)) : Function.Bijective (φc 𝓛) := by
  refine ⟨fun g g' h => ?_, fun F => ?_⟩
  · have h1 : gf 𝓛 g = gf 𝓛 g' := by
      funext x
      have := congrArg (fun F : SPReg.VS p k (SPAux.lineSet 𝓛 false) => (F : SPReg.RE p k) x) h
      simpa [φc_apply] using this
    funext q
    rw [← lf_Y 𝓛 g q, ← lf_Y 𝓛 g' q, ← coefL_gf, ← coefL_gf, h1]
  · have hF := (SPAux.mem_VS_iff 𝓛 false (F : SPReg.RE p k)).1 F.2
    set c : Line p k → ZMod p → ℝ := fun ℓ t => SPAux.coefL ℓ (fun x => (F : SPReg.RE p k) x) t
      with hc
    let g : Yc p k 𝓛 → ℝ := fun q => c q.1.1 q.1.2
    have hlf : ∀ ℓ t, lf 𝓛 g ℓ t = c ℓ t := by
      intro ℓ t
      by_cases hℓ : ℓ ∈ 𝓛
      · have hex : ∀ t'', ex 𝓛 g ℓ t'' = if t'' = 0 then 0 else c ℓ t'' := by
          intro t''
          unfold ex
          by_cases ht'' : t'' = 0
          · simp [ht'']
          · rw [dif_pos ⟨hℓ, ht''⟩, if_neg ht'']
        have hs : ∑ t'', ex 𝓛 g ℓ t'' = - c ℓ 0 := by
          simp only [hex]
          have h0 : ∑ t'', c ℓ t'' = 0 := SPAux.sum_coefL ℓ _
          have h2 : ∑ t'' : ZMod p, c ℓ t'' =
              ∑ t'' : ZMod p, ((if t'' = 0 then c ℓ t'' else 0) + (if t'' = 0 then 0 else c ℓ t'')) := by
            refine Finset.sum_congr rfl fun t'' _ => ?_
            split_ifs <;> simp
          rw [h2, Finset.sum_add_distrib, Finset.sum_ite_eq'] at h0
          simp only [Finset.mem_univ, if_true] at h0
          linarith
        unfold lf
        rw [hs, hex]
        split_ifs with ht
        · subst ht; ring
        · ring
      · have hex : ∀ t'', ex 𝓛 g ℓ t'' = 0 := fun t'' => by
          unfold ex; rw [dif_neg (fun h => hℓ h.1)]
        unfold lf
        simp only [hex, Finset.sum_const_zero, ite_self, sub_zero]
        exact (hF.2 ℓ hℓ t).symm
    refine ⟨g, Subtype.ext ?_⟩
    ext x
    rw [φc_apply]
    have hdec := SPAux.synth_dec hk (fun x => (F : SPReg.RE p k) x)
    have := congrFun hdec x
    rw [hF.1 rfl] at this
    rw [← this]
    simp only [gf, SPAux.synth]
    congr 1
    refine Finset.sum_congr rfl fun ℓ _ => ?_
    rw [hlf]

/-- the linear isomorphism onto `V_S` -/
def φe (hk : 1 ≤ k) (𝓛 : Finset (Line p k)) :
    (Yc p k 𝓛 → ℝ) ≃ₗ[ℝ] SPReg.VS p k (SPAux.lineSet 𝓛 false) :=
  LinearEquiv.ofBijective (φc 𝓛) (φc_bij hk 𝓛)

lemma ex_single (𝓛 : Finset (Line p k)) (q : Yc p k 𝓛) (ℓ : Line p k) (t : ZMod p) :
    ex 𝓛 (Pi.single q 1) ℓ t = if ℓ = q.1.1 ∧ t = q.1.2 then 1 else 0 := by
  unfold ex
  split_ifs with hh h2 h2
  · have : (⟨(ℓ, t), hh⟩ : Yc p k 𝓛) = q := by
      apply Subtype.ext; exact Prod.ext h2.1 h2.2
    rw [this]; simp
  · have : (⟨(ℓ, t), hh⟩ : Yc p k 𝓛) ≠ q := by
      intro h; apply h2
      rw [← h]; exact ⟨rfl, rfl⟩
    simp [Pi.single_apply, this]
  · exfalso; apply hh
    rw [h2.1, h2.2]; exact q.2
  · rfl

lemma lf_single (𝓛 : Finset (Line p k)) (q : Yc p k 𝓛) (ℓ : Line p k) (t : ZMod p) :
    lf 𝓛 (Pi.single q 1) ℓ t =
      if ℓ = q.1.1 then ((if t = q.1.2 then 1 else 0) - (if t = 0 then 1 else 0)) else 0 := by
  unfold lf
  simp only [ex_single]
  by_cases hℓ : ℓ = q.1.1
  · simp only [hℓ, true_and, if_true]
    rw [Finset.sum_ite_eq']
    simp only [Finset.mem_univ, if_true]
  · simp [hℓ]

lemma tsum_helper (a b : ZMod p) (ha : a ≠ 0) (hb : b ≠ 0) :
    ∑ t : ZMod p, ((if t = a then (1 : ℝ) else 0) - (if t = 0 then 1 else 0)) *
      ((if t = b then 1 else 0) - (if t = 0 then 1 else 0)) = (if a = b then 1 else 0) + 1 := by
  have e1 : ∀ t : ZMod p, ((if t = a then (1 : ℝ) else 0) - (if t = 0 then 1 else 0)) *
      ((if t = b then 1 else 0) - (if t = 0 then 1 else 0)) =
      (if t = a then (if a = b then 1 else 0) else 0) - (if t = a then 0 else 0) -
        (if t = b then 0 else 0) + (if t = 0 then 1 else 0) := by
    intro t
    by_cases h1 : t = a
    · subst h1
      simp [ha]
    · by_cases h0 : t = 0
      · subst h0; simp [Ne.symm ha, Ne.symm hb]
      · simp [h1, h0]
  simp only [e1, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, if_true, ite_self, Finset.sum_const_zero, sub_zero]

/-- one line block of the Gram matrix -/
def M1 (p k : ℕ) [Fact p.Prime] : Matrix {t : ZMod p // t ≠ 0} {t : ZMod p // t ≠ 0} ℝ :=
  fun t t' => (p : ℝ) ^ (k - 1) * ((if t = t' then 1 else 0) + 1)

/-- its determinant -/
def d1 (p k : ℕ) [Fact p.Prime] : ℝ := (M1 p k).det

lemma inner_φe (hk : 1 ≤ k) (𝓛 : Finset (Line p k)) (q q' : Yc p k 𝓛) :
    inner ℝ (φe hk 𝓛 (Pi.single q 1)) (φe hk 𝓛 (Pi.single q' 1)) =
      (p : ℝ) ^ (k - 1) * (if q.1.1 = q'.1.1 then ((if q.1.2 = q'.1.2 then 1 else 0) + 1) else 0) := by
  rw [Submodule.coe_inner, SPAux.inner_RE]
  have h := SPAux.inner_synth (p := p) (v := k) 0 0 (lf 𝓛 (Pi.single q 1)) (lf 𝓛 (Pi.single q' 1))
    (lf_sum 𝓛 _) (lf_sum 𝓛 _)
  have e1 : ∀ g : Yc p k 𝓛 → ℝ, ∀ x,
      ((φe hk 𝓛 g : SPReg.VS p k (SPAux.lineSet 𝓛 false)) : SPReg.RE p k) x = SPAux.synth 0 (lf 𝓛 g) x :=
    fun g x => rfl
  simp only [e1]
  rw [h]
  simp only [mul_zero, zero_mul, zero_add]
  congr 1
  simp only [lf_single]
  by_cases hl : q.1.1 = q'.1.1
  · rw [if_pos hl]
    rw [Finset.sum_eq_single q.1.1]
    · simp only [if_true, hl]
      exact tsum_helper q.1.2 q'.1.2 q.2.2 q'.2.2
    · intro ℓ _ hℓ; simp [hℓ]
    · simp
  · rw [if_neg hl]
    refine Finset.sum_eq_zero fun ℓ _ => Finset.sum_eq_zero fun t _ => ?_
    by_cases h1 : ℓ = q.1.1
    · have : ℓ ≠ q'.1.1 := fun h2 => hl (h1 ▸ h2)
      simp [this]
    · simp [h1]

lemma det_gram_φe (hk : 1 ≤ k) (𝓛 : Finset (Line p k)) :
    (Matrix.gram ℝ (fun q : Yc p k 𝓛 => φe hk 𝓛 (Pi.single q 1))).det = d1 p k ^ 𝓛.card := by
  classical
  rw [det_gram_blocks _ (fun q : Yc p k 𝓛 => q.1.1) (fun i j hij => by
    rw [inner_φe, if_neg hij, mul_zero])]
  have hblk : ∀ ℓ : Line p k, (Matrix.gram ℝ (fun i : {i : Yc p k 𝓛 // i.1.1 = ℓ} =>
      φe hk 𝓛 (Pi.single i.1 1))).det = if ℓ ∈ 𝓛 then d1 p k else 1 := by
    intro ℓ
    by_cases hℓ : ℓ ∈ 𝓛
    · rw [if_pos hℓ]
      let f : {t : ZMod p // t ≠ 0} → {i : Yc p k 𝓛 // i.1.1 = ℓ} :=
        fun t => ⟨⟨(ℓ, t.1), hℓ, t.2⟩, rfl⟩
      have hf : Function.Bijective f := by
        refine ⟨fun a b hab => ?_, fun i => ?_⟩
        · have := congrArg (fun z => z.1.1.2) hab
          exact Subtype.ext this
        · obtain ⟨⟨⟨ℓ', t'⟩, h1, h2⟩, h3⟩ := i
          simp only at h3
          subst h3
          exact ⟨⟨t', h2⟩, rfl⟩
      rw [← Matrix.det_submatrix_equiv_self (Equiv.ofBijective f hf)]
      unfold d1
      congr 1
      ext t t'
      simp only [Matrix.submatrix_apply, Equiv.ofBijective_apply, Matrix.gram_apply]
      rw [inner_φe]
      simp only [f, if_true, M1]
      congr 2
      by_cases htt : t = t'
      · simp [htt]
      · have : t.1 ≠ t'.1 := fun h => htt (Subtype.ext h)
        simp [htt, this]
    · rw [if_neg hℓ]
      have : IsEmpty {i : Yc p k 𝓛 // i.1.1 = ℓ} :=
        ⟨fun i => hℓ (i.2 ▸ i.1.2.1)⟩
      exact Matrix.det_isEmpty
  simp only [hblk]
  rw [Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const]

/-- `2 log covol (Rc 𝓛) = H_R(S) - |𝓛| log d₁` -/
theorem logcov_Rc (hk : 1 ≤ k) (𝓛 : Finset (Line p k)) :
    haveI := (Rc_lat 𝓛).1
    haveI := (Rc_lat (p := p) 𝓛).2
    2 * Real.log (ZLattice.covolume (Rc 𝓛)) =
      SPReg.HR p k (SPAux.lineSet 𝓛 false) - 𝓛.card * Real.log (d1 p k) := by
  haveI := (Rc_lat 𝓛).1
  haveI := (Rc_lat (p := p) 𝓛).2
  have hc := covol_ips (φe hk 𝓛) (SPAux.ML (p := p) (SPAux.lineSet 𝓛 false)) (Rc 𝓛)
    (fun g => Iff.rfl)
  rw [det_gram_φe] at hc
  have hML : 0 < ZLattice.covolume (SPAux.ML (p := p) (SPAux.lineSet 𝓛 false)) :=
    SPAux.covol_pos_ML hk 𝓛 false
  have hR := ZLattice.covolume_pos (Rc 𝓛) MeasureTheory.volume
  have hsq : 0 < √(d1 p k ^ 𝓛.card) := by
    by_contra hneg
    have h0 : √(d1 p k ^ 𝓛.card) = 0 := le_antisymm (not_lt.1 hneg) (Real.sqrt_nonneg _)
    rw [h0, mul_zero] at hc
    exact absurd hc hML.ne'
  have hd : 0 ≤ d1 p k ^ 𝓛.card := by
    have := Real.sqrt_pos.1 hsq
    exact this.le
  have hHR : SPReg.HR p k (SPAux.lineSet 𝓛 false) =
      2 * Real.log (ZLattice.covolume (SPAux.ML (p := p) (SPAux.lineSet 𝓛 false))) := rfl
  rw [hHR, hc, Real.log_mul hR.ne' hsq.ne', Real.log_sqrt hd, Real.log_pow]
  ring

end SPXBAux
end SpherePack
