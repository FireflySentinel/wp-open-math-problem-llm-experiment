import SpherePack.SPXBAux4

/-!
# The `J_*`-part of the back segment in Y-coordinates; products of copies; indices

`YJ 𝓛 = (Fin nG × Fin k) × Yc 𝓛` (group, position, Y-point of the copy). `RJ`: all copy functions integral;
`PJ`: in addition the groups lie in `J_*`; `KJ`: in addition `ψ = 0`.
-/

open Module Real
noncomputable section
namespace SpherePack
namespace SPXBAux
open SPX LatGen Digit

/-- product of copies of one lattice -/
theorem covol_prod_const {A C : Type*} [Fintype A] [DecidableEq A] [Fintype C] [DecidableEq C]
    (R : Submodule ℤ (C → ℝ)) [DiscreteTopology R] [IsZLattice ℝ R]
    (L : Submodule ℤ (A × C → ℝ)) [DiscreteTopology L] [IsZLattice ℝ L]
    (hL : ∀ f, f ∈ L ↔ ∀ a, (fun c => f (a, c)) ∈ R) :
    ZLattice.covolume L = ZLattice.covolume R ^ Fintype.card A := by
  classical
  let e : A × C ≃ Σ _ : A, C := (Equiv.sigmaEquivProd A C).symm
  let φ : ((Σ _ : A, C) → ℝ) ≃ₗ[ℝ] (A × C → ℝ) := LinearEquiv.funCongrLeft ℝ ℝ e
  let L' : Submodule ℤ ((Σ _ : A, C) → ℝ) :=
    ZLattice.comap ℝ L φ.toContinuousLinearEquiv.toLinearMap
  have h1 := instIsZLatticeComap ℝ L φ.toContinuousLinearEquiv
  have hL' : ∀ x, x ∈ L' ↔ ∀ a, (fun c => x ⟨a, c⟩) ∈ (fun _ : A => R) a := by
    intro x
    show φ x ∈ L ↔ _
    rw [hL]
    rfl
  have h2 := covol_sigma (fun _ : A => R) L' hL'
  have h3 : ZLattice.covolume L = ZLattice.covolume L' :=
    covol_reindex e L' L (fun x => by
      show x ∈ L ↔ φ (fun k => x (e.symm k)) ∈ L
      rfl)
  rw [h3, h2, Finset.prod_const, Finset.card_univ]

variable {p k : ℕ} [Fact p.Prime]

lemma gf_sum (𝓛 : Finset (Line p k)) (g : Yc p k 𝓛 → ℝ) : ∑ y, gf 𝓛 g y = 0 := by
  have h := SPAux.meanF_synth (p := p) (v := k) 0 (lf 𝓛 g) (lf_sum 𝓛 g)
  simp only [SPAux.meanF] at h
  have hp : (0 : ℝ) < (p : ℝ) ^ k := pow_pos SPAux.p_pos' k
  have : ∑ y, gf 𝓛 g y = (∑ x, SPAux.synth 0 (lf 𝓛 g) x / (p : ℝ) ^ k) * (p : ℝ) ^ k := by
    rw [← Finset.sum_div]; field_simp; rfl
  rw [this, ← Finset.sum_div, h, zero_mul]

/-- line coordinates of a group function -/
def cY (𝓛 : Finset (Line p k)) (G : (Fin k → ZMod p) → ℝ) : Yc p k 𝓛 → ℝ :=
  fun q => SPAux.coefL q.1.1 G q.1.2

lemma lf_cY (𝓛 : Finset (Line p k)) (G : (Fin k → ZMod p) → ℝ)
    (hG : ∀ ℓ ∉ 𝓛, ∀ t, SPAux.coefL ℓ G t = 0) (ℓ : Line p k) (t : ZMod p) :
    lf 𝓛 (cY 𝓛 G) ℓ t = SPAux.coefL ℓ G t := by
  by_cases hℓ : ℓ ∈ 𝓛
  · have hex : ∀ t'', ex 𝓛 (cY 𝓛 G) ℓ t'' = if t'' = 0 then 0 else SPAux.coefL ℓ G t'' := by
      intro t''
      unfold ex
      by_cases ht'' : t'' = 0
      · simp [ht'']
      · rw [dif_pos ⟨hℓ, ht''⟩, if_neg ht'']; rfl
    have hs : ∑ t'', ex 𝓛 (cY 𝓛 G) ℓ t'' = - SPAux.coefL ℓ G 0 := by
      simp only [hex]
      have h0 : ∑ t'', SPAux.coefL ℓ G t'' = 0 := SPAux.sum_coefL ℓ _
      have h2 : ∑ t'' : ZMod p, SPAux.coefL ℓ G t'' =
          ∑ t'' : ZMod p, ((if t'' = 0 then SPAux.coefL ℓ G t'' else 0) +
            (if t'' = 0 then 0 else SPAux.coefL ℓ G t'')) := by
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
  · have hex : ∀ t'', ex 𝓛 (cY 𝓛 G) ℓ t'' = 0 := fun t'' => by
      unfold ex; rw [dif_neg (fun h => hℓ h.1)]
    unfold lf
    simp only [hex, Finset.sum_const_zero, ite_self, sub_zero]
    exact (hG ℓ hℓ t).symm

lemma gf_cY (hk : 1 ≤ k) (𝓛 : Finset (Line p k)) (G : (Fin k → ZMod p) → ℝ) (hG0 : ∑ y, G y = 0)
    (hG : ∀ ℓ ∉ 𝓛, ∀ t, SPAux.coefL ℓ G t = 0) : gf 𝓛 (cY 𝓛 G) = G := by
  have hdec := SPAux.synth_dec hk G
  have hm : SPAux.meanF G = 0 := by simp [SPAux.meanF, hG0]
  rw [hm] at hdec
  calc gf 𝓛 (cY 𝓛 G) = SPAux.synth 0 (fun ℓ => SPAux.coefL ℓ G) := by
        simp only [gf]
        congr 1
        funext ℓ t
        exact lf_cY 𝓛 G hG ℓ t
    _ = G := hdec

namespace BD
variable {u v s : ℕ} (B : BD p k u v s)

/-- Y-points of the `J_*`-part -/
abbrev YJ (𝓛 : Finset (Line p k)) := (Fin B.nG × Fin k) × Yc p k 𝓛

/-- the group values of a Y-function -/
def bOf (𝓛 : Finset (Line p k)) (f : B.YJ 𝓛 → ℝ) (j : Fin B.nG) (i : Fin k) (z : Fld p k) : ℝ :=
  gf 𝓛 (fun q => f ((j, i), q)) (B.e.symm z)

lemma bOf_add (𝓛 : Finset (Line p k)) (f g : B.YJ 𝓛 → ℝ) (j i z) :
    B.bOf 𝓛 (f + g) j i z = B.bOf 𝓛 f j i z + B.bOf 𝓛 g j i z := by
  simp only [bOf, ← gf_add]; rfl

lemma bOf_zsmul (𝓛 : Finset (Line p k)) (n : ℤ) (f : B.YJ 𝓛 → ℝ) (j i z) :
    B.bOf 𝓛 (n • f) j i z = n * B.bOf 𝓛 f j i z := by
  simp only [bOf, ← gf_zsmul]; rfl

lemma bOf_sum (𝓛 : Finset (Line p k)) (f : B.YJ 𝓛 → ℝ) (j i) :
    ∑ z, B.bOf 𝓛 f j i z = 0 := by
  simp only [bOf]
  rw [← gf_sum 𝓛 (fun q => f ((j, i), q))]
  exact (Fintype.sum_equiv B.e.symm.toEquiv _ _ (fun z => rfl))

/-- all copy functions integral -/
def RJ (𝓛 : Finset (Line p k)) : Submodule ℤ (B.YJ 𝓛 → ℝ) where
  carrier := {f | ∀ a, (fun q => f (a, q)) ∈ Rc 𝓛}
  add_mem' := fun hf hg a => (Rc 𝓛).add_mem (hf a) (hg a)
  zero_mem' := fun a => (Rc 𝓛).zero_mem
  smul_mem' := fun n f hf a => (Rc 𝓛).smul_mem n (hf a)

/-- in addition every group lies in `J_*` -/
def PJ (𝓛 : Finset (Line p k)) : Submodule ℤ (B.YJ 𝓛 → ℝ) where
  carrier := {f | f ∈ B.RJ 𝓛 ∧ ∃ b : Fin B.nG → Fin k → Fld p k → ℤ, (∀ j, b j ∈ B.D.J) ∧
    ∀ j i z, B.bOf 𝓛 f j i z = b j i z}
  add_mem' := by
    rintro f g ⟨hf, b, hb, hbf⟩ ⟨hg, b', hb', hbg⟩
    exact ⟨(B.RJ 𝓛).add_mem hf hg, b + b', fun j => B.D.J.add_mem (hb j) (hb' j),
      fun j i z => by rw [bOf_add, hbf, hbg]; simp⟩
  zero_mem' := ⟨(B.RJ 𝓛).zero_mem, 0, fun j => B.D.J.zero_mem,
    fun j i z => by rw [show B.bOf 𝓛 0 j i z = 0 from gf_zero 𝓛 _]; simp⟩
  smul_mem' := by
    rintro n f ⟨hf, b, hb, hbf⟩
    exact ⟨(B.RJ 𝓛).smul_mem n hf, n • b, fun j => B.D.J.zsmul_mem (hb j) n,
      fun j i z => by rw [bOf_zsmul, hbf]; simp⟩

/-- in addition `ψ = 0` -/
def KJ (𝓛 : Finset (Line p k)) : Submodule ℤ (B.YJ 𝓛 → ℝ) where
  carrier := {f | f ∈ B.RJ 𝓛 ∧ ∃ b : Fin B.nG → Fin k → Fld p k → ℤ, (∀ j, b j ∈ B.D.J) ∧
    (∀ j i z, B.bOf 𝓛 f j i z = b j i z) ∧ B.ψt b = 0}
  add_mem' := by
    rintro f g ⟨hf, b, hb, hbf, hψ⟩ ⟨hg, b', hb', hbg, hψ'⟩
    exact ⟨(B.RJ 𝓛).add_mem hf hg, b + b', fun j => B.D.J.add_mem (hb j) (hb' j),
      fun j i z => by rw [bOf_add, hbf, hbg]; simp, by rw [B.ψt_add b b' hb hb', hψ, hψ', add_zero]⟩
  zero_mem' := ⟨(B.RJ 𝓛).zero_mem, 0, fun j => B.D.J.zero_mem,
    fun j i z => by rw [show B.bOf 𝓛 0 j i z = 0 from gf_zero 𝓛 _]; simp, B.ψt_zero⟩
  smul_mem' := by
    rintro n f ⟨hf, b, hb, hbf, hψ⟩
    exact ⟨(B.RJ 𝓛).smul_mem n hf, n • b, fun j => B.D.J.zsmul_mem (hb j) n,
      fun j i z => by rw [bOf_zsmul, hbf]; simp, by rw [B.ψt_zsmul n b hb, hψ, smul_zero]⟩

lemma PJ_le (𝓛 : Finset (Line p k)) : B.PJ 𝓛 ≤ B.RJ 𝓛 := fun f hf => hf.1
lemma KJ_le (𝓛 : Finset (Line p k)) : B.KJ 𝓛 ≤ B.PJ 𝓛 :=
  fun f hf => ⟨hf.1, hf.2.choose, hf.2.choose_spec.1, hf.2.choose_spec.2.1⟩

/-- integer group values of an integral function -/
lemma bOf_int (𝓛 : Finset (Line p k)) (f : B.YJ 𝓛 → ℝ) (hf : f ∈ B.RJ 𝓛) (j i z) :
    ∃ n : ℤ, B.bOf 𝓛 f j i z = n := hf (j, i) _

lemma pk_mem (𝓛 : Finset (Line p k)) (f : B.YJ 𝓛 → ℝ) (hf : f ∈ Zpi _) :
    ((p ^ k : ℕ) : ℝ) • f ∈ B.KJ 𝓛 := by
  have hR : f ∈ B.RJ 𝓛 := fun a y => gf_int 𝓛 _ (fun q => (mem_Zpi f).1 hf (a, q)) y
  choose bx hbx using B.bOf_int 𝓛 f hR
  have hbxB : ∀ j, bx j ∈ Bk p k := by
    intro j; rw [mem_Bk]; intro i
    have h := B.bOf_sum 𝓛 f j i
    simp only [hbx] at h
    exact_mod_cast h
  refine ⟨natsmul_mem _ hR _, fun j => (p ^ k : ℤ) • bx j, fun j => B.D.pJ _ (hbxB j),
    fun j i z => ?_, ?_⟩
  · rw [show ((p ^ k : ℕ) : ℝ) • f = ((p ^ k : ℤ) : ℤ) • f by
      funext y; simp]
    rw [bOf_zsmul, hbx]; simp
  · funext m'
    simp only [ψt]
    rw [B.D.pψ _ (hbxB _)]
    rfl

lemma RJ_pk (𝓛 : Finset (Line p k)) (f : B.YJ 𝓛 → ℝ) (hf : f ∈ B.RJ 𝓛) :
    ((p ^ k : ℕ) : ℝ) • f ∈ Zpi _ := by
  rw [mem_Zpi]
  intro y
  obtain ⟨n, hn⟩ := pk_int_of_gf 𝓛 _ (hf y.1) y.2
  exact ⟨n, by simp [← hn]⟩

lemma RJ_lat (𝓛 : Finset (Line p k)) : ∃ _ : DiscreteTopology (B.RJ 𝓛), IsZLattice ℝ (B.RJ 𝓛) :=
  sandwich (Zpi _) _ (p ^ k) (pow_pos (Fact.out : p.Prime).pos k)
    (fun f hf => B.PJ_le 𝓛 (B.KJ_le 𝓛 (B.pk_mem 𝓛 f hf))) (fun f hf => B.RJ_pk 𝓛 f hf)

lemma PJ_lat (𝓛 : Finset (Line p k)) : ∃ _ : DiscreteTopology (B.PJ 𝓛), IsZLattice ℝ (B.PJ 𝓛) :=
  sandwich (Zpi _) _ (p ^ k) (pow_pos (Fact.out : p.Prime).pos k)
    (fun f hf => B.KJ_le 𝓛 (B.pk_mem 𝓛 f hf)) (fun f hf => B.RJ_pk 𝓛 f hf.1)

lemma KJ_lat (𝓛 : Finset (Line p k)) : ∃ _ : DiscreteTopology (B.KJ 𝓛), IsZLattice ℝ (B.KJ 𝓛) :=
  sandwich (Zpi _) _ (p ^ k) (pow_pos (Fact.out : p.Prime).pos k)
    (fun f hf => B.pk_mem 𝓛 f hf) (fun f hf => B.RJ_pk 𝓛 f hf.1)

end BD
end SPXBAux
end SpherePack
