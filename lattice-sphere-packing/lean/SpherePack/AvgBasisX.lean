import SpherePack.SetupX
import SpherePack.AvgFun

/-!
# Rational basis of the component spaces, dimensions of `V_S`, componentwise scalings
-/

open Module Real Finset
noncomputable section
set_option linter.unusedSectionVars false
namespace SpherePack
namespace X
namespace AvgAux
variable (c : Config) (mult : c.Comp → ℕ)

lemma E_sum_apply {α : Type*} (s : Finset α) (f : α → c.E mult) (x : c.X mult) :
    (∑ a ∈ s, f a) x = ∑ a ∈ s, f a x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, PiLp.add_apply, ih, Finset.sum_insert ha]

lemma mem_V_iff (F : c.E mult) : F ∈ c.V mult ↔ ∀ (i : c.Comp) (κ : Fin (mult i)) (t : c.Pt) (j : Fin c.n),
    (i j ≠ none → ∑ s : ZMod (c.p j), F ⟨i, κ, Function.update t j s⟩ = 0) ∧
    (i j = none → ∀ s : ZMod (c.p j), F ⟨i, κ, Function.update t j s⟩ = F ⟨i, κ, t⟩) := Iff.rfl

lemma cproj_apply (i : c.Comp) (F : c.E mult) (x : c.X mult) :
    c.cproj mult i F x = if x.1 = i then F x else 0 := rfl

/-- non-trivial primes of a component -/
def ntr (i : c.Comp) : Finset (Fin c.n) := Finset.univ.filter (fun j => i j ≠ none)

lemma mem_ntr (i : c.Comp) (j : Fin c.n) : j ∈ ntr c i ↔ i j ≠ none := by simp [ntr]

lemma adim_eq (i : c.Comp) : c.adim i = ∏ j ∈ ntr c i, (c.p j - 1) := rfl

lemma adim_pos (i : c.Comp) : 0 < c.adim i := by
  rw [adim_eq]
  exact Finset.prod_pos (fun j _ => by have := (c.prime j).two_le; omega)

/-- copies `(i, κ)` -/
abbrev Cpy := Σ i : c.Comp, Fin (mult i)

/-- the point `(i, κ, s)` -/
def pt (q : Cpy c mult) (s : c.Pt) : c.X mult := ⟨q.1, q.2, s⟩

/-- the rational basis vector `[copy = q] ∏_{j ∈ ntr} (δ_{s_j} - δ_0)(t_j)` -/
def bvE (q : Cpy c mult) (s : c.Pt) : c.E mult :=
  WithLp.toLp 2 (fun x => if (⟨x.1, x.2.1⟩ : Cpy c mult) = q then
    (AvgNT.pfZ c.p (ntr c q.1) s x.2.2 : ℝ) else 0)

lemma bvE_apply (q : Cpy c mult) (s : c.Pt) (x : c.X mult) :
    bvE c mult q s x = if (⟨x.1, x.2.1⟩ : Cpy c mult) = q then
      (AvgNT.pfZ c.p (ntr c q.1) s x.2.2 : ℝ) else 0 := rfl

lemma bvE_mem (q : Cpy c mult) (s : c.Pt) : bvE c mult q s ∈ c.V mult := by
  rw [mem_V_iff]
  intro i κ t j
  by_cases hq : (⟨i, κ⟩ : Cpy c mult) = q
  · subst hq
    simp only [bvE_apply, ite_true]
    constructor
    · intro hj
      exact_mod_cast AvgNT.sum_pfZ_update c.p (ntr c i) s t ((mem_ntr c i j).2 hj)
    · intro hj x
      rw [AvgNT.pfZ_update_of_not_mem c.p (ntr c i) s t (fun h => ((mem_ntr c i j).1 h) hj)]
  · simp [bvE_apply, hq]

lemma bvE_int (q : Cpy c mult) (s : c.Pt) (x : c.X mult) : ∃ m : ℤ, bvE c mult q s x = m := by
  rw [bvE_apply]
  split_ifs
  · exact ⟨_, rfl⟩
  · exact ⟨0, by simp⟩

lemma bvE_pt (q q' : Cpy c mult) (s s' : c.Pt) (hs : s ∈ AvgNT.TsJ c.p (ntr c q.1))
    (hs' : s' ∈ AvgNT.TsJ c.p (ntr c q.1)) :
    bvE c mult q s (pt c mult q' s') = if q' = q ∧ s' = s then 1 else 0 := by
  rw [bvE_apply]
  simp only [pt]
  by_cases hq : q' = q
  · subst hq
    simp only [Sigma.eta, ite_true, true_and]
    rw [AvgNT.pfZ_delta c.p (ntr c q'.1) hs hs']
    split_ifs <;> simp
  · simp only [Sigma.eta, hq, ite_false, false_and]

lemma bvE_cproj (q : Cpy c mult) (s : c.Pt) (i : c.Comp) (hi : i ≠ q.1) :
    c.cproj mult i (bvE c mult q s) = 0 := by
  ext x
  rw [cproj_apply, bvE_apply]
  split_ifs with h1 h2
  · exfalso; apply hi; rw [← h1, ← h2]
  · rfl
  · rfl

/-- uniqueness: a vector of `V` vanishing at all rational base points is zero -/
lemma eq_zero_of_pt (F : c.E mult) (hF : F ∈ c.V mult)
    (hz : ∀ (q : Cpy c mult) (s : c.Pt), s ∈ AvgNT.TsJ c.p (ntr c q.1) → F (pt c mult q s) = 0) :
    F = 0 := by
  ext x
  obtain ⟨i, κ, t⟩ := x
  rw [PiLp.zero_apply]
  refine AvgNT.fun_eq_zero c.p (ntr c i) (fun t => F ⟨i, κ, t⟩) (fun t j hj => ?_)
    (fun t j hj s => ?_) (fun t ht => hz ⟨i, κ⟩ t ht) t
  · exact ((mem_V_iff c mult F).1 hF i κ t j).1 ((mem_ntr c i j).1 hj)
  · exact ((mem_V_iff c mult F).1 hF i κ t j).2 (by
      by_contra h; exact hj ((mem_ntr c i j).2 h)) s

lemma bvE_pt_ne (q q' : Cpy c mult) (s s' : c.Pt) (h : q' ≠ q) : bvE c mult q s (pt c mult q' s') = 0 := by
  rw [bvE_apply]; simp only [pt, Sigma.eta, h, ite_false]

lemma bvE_pt_self (q : Cpy c mult) (s s' : c.Pt) (hs : s ∈ AvgNT.TsJ c.p (ntr c q.1))
    (hs' : s' ∈ AvgNT.TsJ c.p (ntr c q.1)) :
    bvE c mult q s (pt c mult q s') = if s' = s then 1 else 0 := by
  rw [bvE_pt c mult q q s s' hs hs']; simp

/-- the basis vectors as elements of `V` -/
def bvec (q : Cpy c mult) (s : c.Pt) : c.V mult := ⟨bvE c mult q s, bvE_mem c mult q s⟩

lemma bvec_mem_compSub (q : Cpy c mult) (s : c.Pt) : bvec c mult q s ∈ c.compSub mult q.1 :=
  fun i hi => bvE_cproj c mult q s i hi

lemma bvec_mem_VS (S : Finset c.Comp) (q : Cpy c mult) (s : c.Pt) (hq : q.1 ∈ S) :
    bvec c mult q s ∈ c.VS mult S :=
  fun i hi => bvE_cproj c mult q s i (by rintro rfl; exact hi hq)

lemma bvec_mem_Zint (q : Cpy c mult) (s : c.Pt) : bvec c mult q s ∈ c.Zint mult :=
  fun y => bvE_int c mult q s y

/-- index set of the rational basis of `V_S` -/
abbrev Ix (S : Finset c.Comp) :=
  {qs : Cpy c mult × c.Pt // qs.1.1 ∈ S ∧ qs.2 ∈ AvgNT.TsJ c.p (ntr c qs.1.1)}

instance instDecEqCpy : DecidableEq (Cpy c mult) := inferInstanceAs (DecidableEq (Σ i : c.Comp, Fin (mult i)))
instance instDecEqPt : DecidableEq c.Pt := inferInstanceAs (DecidableEq ((j : Fin c.n) → ZMod (c.p j)))
instance instDecEqCpyPt : DecidableEq (Cpy c mult × c.Pt) :=
  @instDecidableEqProd _ _ (instDecEqCpy c mult) (instDecEqPt c)
instance instFintypeIx (S : Finset c.Comp) : Fintype (Ix c mult S) := Subtype.fintype _
instance instDecEqIx (S : Finset c.Comp) : DecidableEq (Ix c mult S) := Subtype.instDecidableEq

/-- the basis family of `V_S` -/
def bfam (S : Finset c.Comp) : Ix c mult S → c.VS mult S :=
  fun qs => ⟨bvec c mult qs.1.1 qs.1.2, bvec_mem_VS c mult S _ _ qs.2.1⟩

lemma bfam_coe (S : Finset c.Comp) (qs : Ix c mult S) :
    ((bfam c mult S qs : c.V mult) : c.E mult) = bvE c mult qs.1.1 qs.1.2 := rfl

lemma bfam_pt (S : Finset c.Comp) (qs qs' : Ix c mult S) :
    bvE c mult qs.1.1 qs.1.2 (pt c mult qs'.1.1 qs'.1.2) = if qs' = qs then 1 else 0 := by
  by_cases hq : qs'.1.1 = qs.1.1
  · have hs' : qs'.1.2 ∈ AvgNT.TsJ c.p (ntr c qs.1.1.1) := hq ▸ qs'.2.2
    rw [← hq, bvE_pt_self c mult qs'.1.1 qs.1.2 qs'.1.2 (hq ▸ qs.2.2) qs'.2.2]
    congr 1
    apply propext
    constructor
    · intro h; apply Subtype.ext; exact Prod.ext hq h
    · intro h; rw [h]
  · rw [bvE_pt_ne c mult _ _ _ _ hq, if_neg]
    intro h; exact hq (by rw [h])

lemma bfam_li (S : Finset c.Comp) : LinearIndependent ℝ (bfam c mult S) := by
  have h : LinearIndependent ℝ (fun qs : Ix c mult S => bvE c mult qs.1.1 qs.1.2) := by
    rw [linearIndependent_iff']
    intro s g hg qs hqs
    have := congrArg (fun F : c.E mult => F (pt c mult qs.1.1 qs.1.2)) hg
    simp only [E_sum_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply] at this
    rw [Finset.sum_eq_single qs] at this
    · rw [bfam_pt, if_pos rfl, mul_one] at this; exact this
    · intro b _ hb; rw [bfam_pt, if_neg (Ne.symm hb), mul_zero]
    · intro h; exact absurd hqs h
  exact LinearIndependent.of_comp ((c.V mult).subtype.comp (c.VS mult S).subtype) h

lemma VS_pt_eq_zero (S : Finset c.Comp) (y : c.VS mult S) (q : Cpy c mult) (s : c.Pt) (hq : q.1 ∉ S) :
    ((y : c.V mult) : c.E mult) (pt c mult q s) = 0 := by
  have := congrArg (fun F : c.E mult => F (pt c mult q s)) (y.2 q.1 hq)
  simpa [cproj_apply, pt] using this

lemma bfam_span (S : Finset c.Comp) : ⊤ ≤ Submodule.span ℝ (Set.range (bfam c mult S)) := by
  intro y _
  have hy : y = ∑ qs : Ix c mult S, ((y : c.V mult) : c.E mult) (pt c mult qs.1.1 qs.1.2) • bfam c mult S qs := by
    apply Subtype.ext; apply Subtype.ext
    have hcoe : (((∑ qs : Ix c mult S, ((y : c.V mult) : c.E mult) (pt c mult qs.1.1 qs.1.2) • bfam c mult S qs :
        c.VS mult S) : c.V mult) : c.E mult) =
        ∑ qs : Ix c mult S, ((y : c.V mult) : c.E mult) (pt c mult qs.1.1 qs.1.2) • bvE c mult qs.1.1 qs.1.2 := by
      simp [bfam_coe]
    rw [hcoe, ← sub_eq_zero]
    apply eq_zero_of_pt c mult
    · exact (c.V mult).sub_mem y.1.2 (Submodule.sum_mem _ (fun qs _ =>
        Submodule.smul_mem _ _ (bvE_mem c mult _ _)))
    · intro q s hs
      rw [PiLp.sub_apply, E_sum_apply]
      simp only [PiLp.smul_apply, smul_eq_mul]
      by_cases hqS : q.1 ∈ S
      · let qs0 : Ix c mult S := ⟨(q, s), hqS, hs⟩
        rw [Finset.sum_eq_single qs0]
        · rw [show pt c mult q s = pt c mult qs0.1.1 qs0.1.2 from rfl, bfam_pt, if_pos rfl, mul_one,
            sub_self]
        · intro b _ hb
          rw [show pt c mult q s = pt c mult qs0.1.1 qs0.1.2 from rfl, bfam_pt, if_neg (Ne.symm hb),
            mul_zero]
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [VS_pt_eq_zero c mult S y q s hqS, zero_sub, neg_eq_zero]
        refine Finset.sum_eq_zero (fun b _ => ?_)
        rw [bvE_pt_ne c mult _ _ _ _ (by rintro rfl; exact hqS b.2.1), mul_zero]
  rw [hy]
  exact Submodule.sum_mem _ (fun qs _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨qs, rfl⟩))

/-- the rational basis of `V_S` -/
def bS (S : Finset c.Comp) : Basis (Ix c mult S) ℝ (c.VS mult S) :=
  Basis.mk (bfam_li c mult S) (bfam_span c mult S)

lemma bS_apply (S : Finset c.Comp) (qs : Ix c mult S) : bS c mult S qs = bfam c mult S qs :=
  Basis.mk_apply _ _ _

lemma sum_Ix (S : Finset c.Comp) {M : Type*} [AddCommMonoid M] (f : c.Comp → M) :
    ∑ qs : Ix c mult S, f qs.1.1.1 = ∑ i ∈ S, (c.adim i * mult i) • f i := by
  rw [← Finset.sum_subtype (Finset.univ.filter (fun qs : Cpy c mult × c.Pt =>
      qs.1.1 ∈ S ∧ qs.2 ∈ AvgNT.TsJ c.p (ntr c qs.1.1))) (by intro x; simp) (fun qs => f qs.1.1)]
  rw [Finset.sum_filter, Fintype.sum_prod_type]
  have h1 : ∀ q : Cpy c mult, (∑ s : c.Pt, if q.1 ∈ S ∧ s ∈ AvgNT.TsJ c.p (ntr c q.1) then f q.1 else 0) =
      if q.1 ∈ S then c.adim q.1 • f q.1 else 0 := by
    intro q
    by_cases hq : q.1 ∈ S
    · simp only [hq, true_and, ite_true]
      rw [← Finset.sum_filter, Finset.sum_const, Finset.filter_mem_eq_inter, Finset.univ_inter,
        AvgNT.card_TsJ, ← adim_eq]
    · simp [hq]
  simp_rw [h1]
  rw [Fintype.sum_sigma]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ S)]
  rw [Finset.sum_eq_zero (s := Finset.univ.filter (fun i => i ∉ S)) (fun i hi => by
    simp [(Finset.mem_filter.1 hi).2]), add_zero, Finset.filter_mem_eq_inter, Finset.univ_inter]
  refine Finset.sum_congr rfl (fun i hi => ?_)
  rw [if_pos hi, smul_smul, mul_comm]

lemma prod_Ix (S : Finset c.Comp) {M : Type*} [CommMonoid M] (f : c.Comp → M) :
    ∏ qs : Ix c mult S, f qs.1.1.1 = ∏ i ∈ S, f i ^ (c.adim i * mult i) := by
  have := sum_Ix c mult S (M := Additive M) (fun i => Additive.ofMul (f i))
  exact this

lemma card_Ix (S : Finset c.Comp) : Fintype.card (Ix c mult S) = c.dS mult S := by
  have := sum_Ix c mult S (M := ℕ) (fun _ => 1)
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one] at this
  rw [this]; rfl

lemma finrank_VS (S : Finset c.Comp) : finrank ℝ (c.VS mult S) = c.dS mult S := by
  rw [finrank_eq_card_basis (bS c mult S), card_Ix]

end AvgAux
end X
end SpherePack
