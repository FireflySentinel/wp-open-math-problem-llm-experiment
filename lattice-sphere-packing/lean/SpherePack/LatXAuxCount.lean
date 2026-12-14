import SpherePack.LatXAuxSec

/-!
# Regrouping the fibre sums by prefixes (auxiliary for `Lat.lean`)
-/

open Module MeasureTheory Real Submodule
noncomputable section
namespace SpherePack
namespace X
namespace LatXAux
namespace Count
open LatGen LatXAux.Y LatXAux.Fib LatXAux.L LatXAux.Sec Config SPX

/-! ### Prefix components -/

section Prefix
variable (c : Config) (b : ℕ) (hb : b ≤ c.n)

theorem pre_n_le : (c.pre b hb).n ≤ c.n := hb

/-- restriction of a full index to the prefix -/
def restrX (i : c.Comp) : (c.pre b hb).Comp := fun j => i (Fin.castLE hb j)

theorem ext_castLE (i : (c.pre b hb).Comp) (j' : Fin (c.pre b hb).n) :
    c.ext b hb i (Fin.castLE (pre_n_le c b hb) j') = i j' := by
  unfold Config.ext
  exact dif_pos (by simp; exact j'.2)

theorem ext_castLE_none (i : (c.pre b hb).Comp) (j' : Fin (c.pre b hb).n) :
    c.ext b hb i (Fin.castLE (pre_n_le c b hb) j') = none ↔ i j' = none :=
  ⟨fun h => (ext_castLE c b hb i j').symm.trans h, fun h => (ext_castLE c b hb i j').trans h⟩

theorem ext_ge (i : (c.pre b hb).Comp) (j : Fin c.n) (h : b ≤ j.val) : c.ext b hb i j = none := by
  unfold Config.ext
  exact dif_neg (by omega)

theorem trivFrom_ext (i : (c.pre b hb).Comp) : c.TrivFrom b (c.ext b hb i) :=
  fun j hj => ext_ge c b hb i j hj

theorem ext_restr (i : c.Comp) (hT : c.TrivFrom b i) : c.ext b hb (restrX c b hb i) = i := by
  funext j
  by_cases h : j.val < b
  · unfold Config.ext restrX
    exact dif_pos h
  · rw [ext_ge c b hb _ j (not_lt.1 h), hT j (not_lt.1 h)]

theorem ext_injective : Function.Injective (c.ext b hb) := by
  intro i i' h
  funext j'
  have := congrFun h (Fin.castLE (pre_n_le c b hb) j')
  rwa [ext_castLE, ext_castLE] at this

theorem update_ext (i : (c.pre b hb).Comp) (j' : Fin (c.pre b hb).n)
    (o : Option (Line ((c.pre b hb).p j') ((c.pre b hb).k j'))) :
    c.ext b hb (Function.update i j' o) = Function.update (c.ext b hb i) (Fin.castLE (pre_n_le c b hb) j') o := by
  funext j
  by_cases hj : j = Fin.castLE (pre_n_le c b hb) j'
  · subst hj
    exact (ext_castLE c b hb (Function.update i j' o) j').trans
      ((Function.update_self j' o i).trans
        (Function.update_self (Fin.castLE (pre_n_le c b hb) j') o (c.ext b hb i)).symm)
  · refine Eq.trans ?_ (Function.update_of_ne hj o (c.ext b hb i)).symm
    by_cases h : j.val < b
    · obtain ⟨j0, rfl⟩ : ∃ j0 : Fin (c.pre b hb).n, Fin.castLE (pre_n_le c b hb) j0 = j :=
        ⟨⟨j.val, (show j.val < (c.pre b hb).n from h)⟩, Fin.ext rfl⟩
      have hne : j0 ≠ j' := fun e => hj (congrArg _ e)
      exact (ext_castLE c b hb (Function.update i j' o) j0).trans
        ((Function.update_of_ne hne o i).trans (ext_castLE c b hb i j0).symm)
    · rw [ext_ge c b hb _ j (not_lt.1 h), ext_ge c b hb _ j (not_lt.1 h)]

theorem filter_ext_eq (P : Fin c.n → Prop) [DecidablePred P] (Q : Fin (c.pre b hb).n → Prop)
    [DecidablePred Q] (h1 : ∀ j, P j → j.val < b) (h2 : ∀ j', P (Fin.castLE (pre_n_le c b hb) j') ↔ Q j') :
    Finset.univ.filter P = (Finset.univ.filter Q).map (Fin.castLEEmb (pre_n_le c b hb)) := by
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, Fin.castLEEmb_apply]
  constructor
  · intro hP
    refine ⟨⟨j.val, (show j.val < (c.pre b hb).n from h1 j hP)⟩, ?_, Fin.ext rfl⟩
    rw [← h2]
    exact hP
  · rintro ⟨j', hj', rfl⟩
    exact (h2 j').2 hj'

theorem adim_ext (i : (c.pre b hb).Comp) : c.adim (c.ext b hb i) = (c.pre b hb).adim i := by
  unfold Config.adim
  rw [filter_ext_eq c b hb (fun j => c.ext b hb i j ≠ none) (fun j' => i j' ≠ none)
    (fun j hj => by
      by_contra h
      exact hj (ext_ge c b hb i j (not_lt.1 h)))
    (fun j' => (ext_castLE_none c b hb i j').not), Finset.prod_map]
  rfl

theorem Ib_ext (i : (c.pre b hb).Comp) : Ib c b (c.ext b hb i) = c.trivFull b hb i := by
  unfold Ib Config.trivFull Config.trivSet
  exact filter_ext_eq c b hb (fun j => j.val < b ∧ c.ext b hb i j = none) (fun j' => i j' = none)
    (fun j hj => hj.1) (fun j' => ⟨fun h => (ext_castLE_none c b hb i j').1 h.2,
      fun h => ⟨j'.2, (ext_castLE_none c b hb i j').2 h⟩⟩)

theorem sum_ext (G : c.Comp → ℝ) :
    ∑ i, (if c.TrivFrom b i then G i else 0) = ∑ i : (c.pre b hb).Comp, G (c.ext b hb i) := by
  classical
  rw [← Finset.sum_filter]
  have : Finset.univ.filter (c.TrivFrom b) =
      Finset.univ.map ⟨c.ext b hb, ext_injective c b hb⟩ := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Function.Embedding.coeFn_mk]
    constructor
    · intro h; exact ⟨restrX c b hb i, ext_restr c b hb i h⟩
    · rintro ⟨i', rfl⟩; exact trivFrom_ext c b hb i'
  rw [this, Finset.sum_map]
  rfl

theorem sum_castLE (G : Fin c.n → ℝ) :
    ∑ j, (if j.val < b then G j else 0) = ∑ j' : Fin (c.pre b hb).n, G (Fin.castLE (pre_n_le c b hb) j') := by
  rw [← Finset.sum_filter, filter_ext_eq c b hb (fun j => j.val < b) (fun _ => True)
    (fun j hj => hj) (fun j' => by simp; exact j'.2), Finset.sum_map]
  simp

end Prefix

/-! ### The regrouping -/

variable {Pm : PX}

variable (Pm) in
/-- the fibre section function of the fibre `(j, I)` -/
def GH (j : Fin Pm.c.n) (I : Finset (Fin Pm.c.n)) (𝓛 : Finset (Line (Pm.c.p j) (Pm.c.k j)))
    (e : Bool) : ℝ :=
  Hfib (Pm.c.p j) (Pm.c.k j) (Pm.u (I.erase j)) (Pm.u I) (fparA Pm j I) 𝓛 e

theorem GH_congr {j₁ j₂ : Fin Pm.c.n} (hj : j₁ = j₂) {I₁ I₂ : Finset (Fin Pm.c.n)} (hI : I₁ = I₂)
    (𝓛₁ : Finset (Line (Pm.c.p j₁) (Pm.c.k j₁))) (𝓛₂ : Finset (Line (Pm.c.p j₂) (Pm.c.k j₂)))
    (h𝓛 : HEq 𝓛₁ 𝓛₂) {e₁ e₂ : Bool} (he : e₁ = e₂) : GH Pm j₁ I₁ 𝓛₁ e₁ = GH Pm j₂ I₂ 𝓛₂ e₂ := by
  subst hj hI he
  cases h𝓛
  rfl

variable (Pm) in
/-- the prefix fibre section functions (as `PX.HsX` in `LatX.lean`) -/
def HsXA (b : ℕ) (hb : b ≤ Pm.c.n) (j : Fin (Pm.c.pre b hb).n) (I : Finset (Fin (Pm.c.pre b hb).n))
    (𝓛 : Finset (Line ((Pm.c.pre b hb).p j) ((Pm.c.pre b hb).k j))) (e : Bool) : ℝ :=
  SPX.Hfib (Pm.c.p (Fin.castLE hb j)) (Pm.c.k (Fin.castLE hb j))
    (Pm.u ((I.erase j).map (Fin.castLEEmb hb))) (Pm.u (I.map (Fin.castLEEmb hb)))
    (fparA Pm (Fin.castLE hb j) (I.map (Fin.castLEEmb hb))) 𝓛 e

theorem HsXA_eq (b : ℕ) (hb : b ≤ Pm.c.n) (j : Fin (Pm.c.pre b hb).n) (I : Finset (Fin (Pm.c.pre b hb).n))
    (𝓛 : Finset (Line ((Pm.c.pre b hb).p j) ((Pm.c.pre b hb).k j))) (e : Bool) :
    HsXA Pm b hb j I 𝓛 e = GH Pm (Fin.castLE hb j) (I.map (Fin.castLEEmb hb)) 𝓛 e := by
  have h : (I.erase j).map (Fin.castLEEmb hb) = (I.map (Fin.castLEEmb hb)).erase (Fin.castLE hb j) :=
    Finset.map_erase _ _ _
  unfold HsXA GH
  exact congrArg (fun m => SPX.Hfib (Pm.c.p (Fin.castLE hb j)) (Pm.c.k (Fin.castLE hb j)) m
    (Pm.u (I.map (Fin.castLEEmb hb))) (fparA Pm (Fin.castLE hb j) (I.map (Fin.castLEEmb hb))) 𝓛 e)
    (congrArg Pm.u h)

/-- the fibre section function at `(j, b, i)` -/
def FH (S : Finset Pm.c.Comp) (j : Fin Pm.c.n) (b : Blk Pm) (i : Pm.c.Comp) : ℝ :=
  GH Pm j (Ib Pm.c b.1 i) (Finset.univ.filter (fun ℓ => Function.update i j (some ℓ) ∈ S))
    (decide (i ∈ S))

theorem sum_fib (S : Finset Pm.c.Comp) (j : Fin Pm.c.n) :
    ∑ o : FibIdx j, Hfib (Pm.c.p j) (Pm.c.k j) (ul o) (gl o) (fpo o) (secL S o) (secE S o) =
      ∑ b : Blk Pm, (Pm.R b.1 : ℝ) * ∑ i : Pm.c.Comp,
        (if j.val < b.1 ∧ i j = none ∧ Pm.c.TrivFrom b.1 i then (Pm.c.adim i : ℝ) * FH S j b i
          else 0) := by
  classical
  show ∑ o : FibIdx j, FH S j o.1.1.1 o.1.2.1 = _
  rw [← Finset.sum_subtype (Finset.univ.filter (fun o : (Σ b : Blk Pm, Fin (Pm.R b.1)) ×
      Pm.c.Comp × Pm.c.Pt => j.val < o.1.1.1 ∧ o.2.1 j = none ∧ Pm.c.TrivFrom o.1.1.1 o.2.1 ∧
        good Pm.c o.2.1 o.2.2)) (fun x => by simp) (fun x => FH S j x.1.1 x.2.1)]
  rw [Finset.sum_filter, Fintype.sum_prod_type, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun b _ => ?_
  have hinner : ∀ ρ : Fin (Pm.R b.1), (∑ y : Pm.c.Comp × Pm.c.Pt,
      (if j.val < b.1 ∧ y.1 j = none ∧ Pm.c.TrivFrom b.1 y.1 ∧ good Pm.c y.1 y.2 then
        FH S j b y.1 else 0)) = ∑ i : Pm.c.Comp,
        (if j.val < b.1 ∧ i j = none ∧ Pm.c.TrivFrom b.1 i then (Pm.c.adim i : ℝ) * FH S j b i
          else 0) := by
    intro ρ
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hA : j.val < b.1 ∧ i j = none ∧ Pm.c.TrivFrom b.1 i
    · rw [if_pos hA]
      have : ∀ σ : Pm.c.Pt, (if j.val < b.1 ∧ (i, σ).1 j = none ∧ Pm.c.TrivFrom b.1 (i, σ).1 ∧
          good Pm.c (i, σ).1 (i, σ).2 then FH S j b (i, σ).1 else 0) =
          if good Pm.c i σ then FH S j b i else 0 := by
        intro σ
        simp only [hA, true_and]
      rw [Finset.sum_congr rfl fun σ _ => this σ, Finset.sum_ite, Finset.sum_const_zero, add_zero,
        Finset.sum_const, nsmul_eq_mul]
      congr 1
      have := card_good Pm.c i
      rw [Fintype.card_subtype] at this
      exact_mod_cast this
    · rw [if_neg hA]
      refine Finset.sum_eq_zero fun σ _ => ?_
      rw [if_neg]
      intro h; exact hA ⟨h.1, h.2.1, h.2.2.1⟩
  rw [Finset.sum_congr rfl fun ρ _ => hinner ρ, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]

theorem sum_all (S : Finset Pm.c.Comp) :
    ∑ j : Fin Pm.c.n, ∑ o : FibIdx j,
      Hfib (Pm.c.p j) (Pm.c.k j) (ul o) (gl o) (fpo o) (secL S o) (secE S o) =
      ∑ b ∈ (Finset.Icc 1 Pm.c.n).attach, (Pm.R b : ℝ) *
        (Pm.c.pre b (Finset.mem_Icc.mp b.2).2).fiberSum
          (HsXA Pm b (Finset.mem_Icc.mp b.2).2)
          (Pm.c.secPre b (Finset.mem_Icc.mp b.2).2 S) := by
  classical
  simp only [sum_fib]
  rw [Finset.sum_comm, ← Finset.univ_eq_attach]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← Finset.mul_sum]
  congr 1
  have hb : b.1 ≤ Pm.c.n := (Finset.mem_Icc.mp b.2).2
  -- reorganize the conditions
  have h1 : ∀ j : Fin Pm.c.n, (∑ i : Pm.c.Comp,
      (if j.val < b.1 ∧ i j = none ∧ Pm.c.TrivFrom b.1 i then (Pm.c.adim i : ℝ) * FH S j b i
        else 0)) = if j.val < b.1 then ∑ i : Pm.c.Comp, (if Pm.c.TrivFrom b.1 i then
          (if i j = none then (Pm.c.adim i : ℝ) * FH S j b i else 0) else 0) else 0 := by
    intro j
    by_cases hj : j.val < b.1
    · rw [if_pos hj]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hT : Pm.c.TrivFrom b.1 i <;> by_cases hn : i j = none <;> simp [hj, hT, hn]
    · rw [if_neg hj]
      exact Finset.sum_eq_zero fun i _ => by simp [hj]
  rw [Finset.sum_congr rfl fun j _ => h1 j, sum_castLE Pm.c b.1 hb]
  unfold Config.fiberSum
  refine Finset.sum_congr rfl fun j' _ => ?_
  rw [sum_ext Pm.c b.1 hb, Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [ext_castLE_none]
  by_cases hn : i j' = none
  · rw [if_pos hn, if_pos hn, adim_ext]
    congr 1
    rw [HsXA_eq]
    unfold FH
    refine GH_congr (Fin.ext rfl) (Ib_ext Pm.c b.1 hb i) _ _ (heq_of_eq ?_) (by simp [Config.secPre])
    refine Finset.filter_congr (fun ℓ _ => ?_)
    exact (Iff.of_eq (congrArg (fun x => x ∈ S) (update_ext Pm.c b.1 hb i j' (some ℓ))).symm).trans
      (by
        unfold Config.secPre
        exact ⟨fun h => Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩, fun h => (Finset.mem_filter.1 h).2⟩)
  · rw [if_neg hn, if_neg hn]


/-! ### Final assembly -/

theorem vball_pos (d : ℕ) : 0 < vball d := by
  unfold vball
  exact div_pos (pow_pos (Real.sqrt_pos.2 Real.pi_pos) _) (Real.Gamma_pos_of_pos (by positivity))

theorem dv_rpow_pos (d : ℕ) : 0 < ((d : ℝ) * vball d) ^ ((1 : ℝ) / d) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp
  · exact Real.rpow_pos_of_pos (mul_pos (by exact_mod_cast hd) (vball_pos d)) _

theorem τ_pos' (d : ℕ) (i : Pm.c.Comp) (κ : Fin (Pm.mult i)) : 0 < τ Pm d i κ :=
  mul_pos (dv_rpow_pos d) (Real.exp_pos _)

theorem GammaT_comap_lat (d : ℕ) (S : Finset Pm.c.Comp) :
    ∃ _ : DiscreteTopology ((GammaT Pm (τ Pm d) (fun i κ => (τ_pos' d i κ).ne')).comap
        ((ψS S).restrictScalars ℤ)),
      IsZLattice ℝ ((GammaT Pm (τ Pm d) (fun i κ => (τ_pos' d i κ).ne')).comap
        ((ψS S).restrictScalars ℤ)) := by
  have hτ : ∀ i κ, τ Pm d i κ ≠ 0 := fun i κ => (τ_pos' d i κ).ne'
  obtain ⟨_, _, _⟩ := MΛ_covol (Pm := Pm) S
  set D := diagEquiv (fun y : YS Pm.c Pm.mult S => (τ Pm d y.1.1 y.1.2.1)⁻¹)
    (fun y => inv_ne_zero (hτ _ _)) with hD
  have hM : (GammaT Pm (τ Pm d) hτ).comap ((ψS S).restrictScalars ℤ) =
      ZLattice.comap ℝ (MΛ S) D.toContinuousLinearEquiv.toLinearMap := by
    ext f
    show ψS S f ∈ GammaT Pm (τ Pm d) hτ ↔ ψS S (D f) ∈ Λtot Pm
    rw [GammaT_eq]
    show (scaleV (τ Pm d) hτ).symm (ψS S f) ∈ Λtot Pm ↔ _
    rw [scaleV_symm_ψS]
  have := instIsZLatticeComap ℝ (MΛ S) D.toContinuousLinearEquiv
  exact zlat_of_eq hM

theorem covol_eq_secCovol_univ (Γ : Submodule ℤ (Pm.c.V Pm.mult))
    [DiscreteTopology (Γ.comap ((ψS Finset.univ).restrictScalars ℤ))]
    [IsZLattice ℝ (Γ.comap ((ψS Finset.univ).restrictScalars ℤ))] :
    ZLattice.covolume Γ = Pm.c.secCovol Pm.mult Γ Finset.univ := by
  rw [secCovol_eq]
  let ips : InnerProductSpace ℝ ↥(Pm.c.V Pm.mult) := inferInstance
  have h := @covol_ips _ _ ips _ _ _ _ _ (ψV Pm.c Pm.mult) Γ
    (Γ.comap ((ψS Finset.univ).restrictScalars ℤ)) _ _ (fun f => Iff.rfl)
  refine h.trans (congrArg (fun G => _ * √(Matrix.det G)) ?_)
  ext y y'
  show inner ℝ (extG Pm.c Pm.mult Finset.univ (Pi.single y 1))
    (extG Pm.c Pm.mult Finset.univ (Pi.single y' 1)) = _
  rw [extG_single, extG_single]
  rfl

end Count
end LatXAux
end X
end SpherePack
