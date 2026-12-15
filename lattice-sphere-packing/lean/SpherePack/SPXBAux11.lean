import SpherePack.SPXBAux10
import SpherePack.SPXBAuxSub
import SpherePack.SecSubmod

/-!
# The symmetric lower bound for the `J_*`-part ((6.3) in the proof of Proposition 6.1)

`hJ(𝓛) = 2 log covol(PJ 𝓛)` (resp. `KJ`) is submodular (coordinate sections), vanishes at `∅`, and is invariant
under the permutations `π_c` of the lines, which act transitively; hence `hJ(𝓛) ≥ (|𝓛|/N) hJ(all lines)`.
-/

open Module Real
noncomputable section
namespace SpherePack
namespace SPXBAux
open SPX LatGen Digit

variable {p k : ℕ} [Fact p.Prime]

/-- a function on finsets that only grows along a permutation is invariant under it -/
lemma invariant_of_mono {α : Type*} [Fintype α] [DecidableEq α] (h : Finset α → ℝ)
    (σ : Equiv.Perm α) (hmono : ∀ S, h S ≤ h (S.image σ)) (S : Finset α) : h (S.image σ) = h S := by
  have hm : ∀ m : ℕ, ∀ S, h S ≤ h (S.image ⇑(σ ^ m)) := by
    intro m
    induction m with
    | zero => intro S; simp
    | succ m ih =>
      intro S
      have h1 := hmono S
      have h2 := ih (S.image σ)
      rw [Finset.image_image] at h2
      rw [pow_succ, Equiv.Perm.coe_mul]
      linarith
  have hn := orderOf_pos σ
  have h3 := hm (orderOf σ - 1) (S.image σ)
  rw [Finset.image_image, ← Equiv.Perm.coe_mul, ← pow_succ, Nat.sub_add_cancel hn,
    pow_orderOf_eq_one, Equiv.Perm.coe_one, Finset.image_id] at h3
  linarith [hmono S]

/-- the permutations preserving `h` -/
def invG {α : Type*} [DecidableEq α] (h : Finset α → ℝ) : Subgroup (Equiv.Perm α) where
  carrier := {g | ∀ S, h (S.image g) = h S}
  one_mem' := fun S => by simp
  mul_mem' := by
    intro a b ha hb S
    simp only [Set.mem_setOf_eq] at ha hb ⊢
    rw [Equiv.Perm.coe_mul, ← Finset.image_image, ha, hb]
  inv_mem' := by
    intro a ha S
    simp only [Set.mem_setOf_eq] at ha ⊢
    rw [← ha (S.image ⇑a⁻¹), Finset.image_image, ← Equiv.Perm.coe_mul, mul_inv_cancel,
      Equiv.Perm.coe_one, Finset.image_id]

namespace BD
variable {u v s : ℕ} (B : BD p k u v s)

/-- `PJ` (`w = true`) or `KJ` (`w = false`) -/
def Jw (w : Bool) (𝓛 : Finset (Line p k)) : Submodule ℤ (B.YJ 𝓛 → ℝ) :=
  match w with
  | true => B.PJ 𝓛
  | false => B.KJ 𝓛

lemma Jw_lat (w : Bool) (𝓛 : Finset (Line p k)) :
    ∃ _ : DiscreteTopology (B.Jw w 𝓛), IsZLattice ℝ (B.Jw w 𝓛) := by
  cases w
  · exact B.KJ_lat 𝓛
  · exact B.PJ_lat 𝓛

lemma Jw_le (w : Bool) (𝓛 : Finset (Line p k)) : B.Jw w 𝓛 ≤ B.RJ 𝓛 := by
  cases w
  · exact (B.KJ_le 𝓛).trans (B.PJ_le 𝓛)
  · exact B.PJ_le 𝓛

lemma Jw_pk (w : Bool) (𝓛 : Finset (Line p k)) :
    ∀ f ∈ Zpi (B.YJ 𝓛), ((p ^ k : ℕ) : ℝ) • f ∈ B.Jw w 𝓛 := by
  cases w
  · exact fun f hf => B.pk_mem 𝓛 f hf
  · exact fun f hf => B.KJ_le 𝓛 (B.pk_mem 𝓛 f hf)

lemma Jw_pb (w : Bool) (c : (Fld p k)ˣ) (𝓛 : Finset (Line p k)) (f : B.YJ (𝓛.image (B.πc c)) → ℝ)
    (hf : f ∈ B.Jw w (𝓛.image (B.πc c))) : B.pb c 𝓛 f ∈ B.Jw w 𝓛 := by
  cases w
  · exact B.KJ_pb c 𝓛 f hf
  · exact B.PJ_pb c 𝓛 f hf

/-- the section function of the `J_*`-part -/
def hJ (w : Bool) (𝓛 : Finset (Line p k)) : ℝ :=
  haveI := (B.Jw_lat w 𝓛).1
  2 * Real.log (ZLattice.covolume (B.Jw w 𝓛))

lemma hJ_le_image (w : Bool) (c : (Fld p k)ˣ) (𝓛 : Finset (Line p k)) :
    B.hJ w 𝓛 ≤ B.hJ w (𝓛.image (B.πc c)) := by
  haveI := (B.Jw_lat w 𝓛).1; haveI := (B.Jw_lat w 𝓛).2
  haveI := (B.Jw_lat w (𝓛.image (B.πc c))).1; haveI := (B.Jw_lat w (𝓛.image (B.πc c))).2
  let σt : B.YJ 𝓛 ≃ B.YJ (𝓛.image (B.πc c)) :=
    Equiv.prodCongr (Equiv.refl _) (Equiv.ofBijective _ (B.σc_bij c 𝓛))
  let φ : (B.YJ (𝓛.image (B.πc c)) → ℝ) ≃ₗ[ℝ] (B.YJ 𝓛 → ℝ) := LinearEquiv.funCongrLeft ℝ ℝ σt
  let L2 : Submodule ℤ (B.YJ (𝓛.image (B.πc c)) → ℝ) :=
    ZLattice.comap ℝ (B.Jw w 𝓛) φ.toContinuousLinearEquiv.toLinearMap
  have h1 := instIsZLatticeComap ℝ (B.Jw w 𝓛) φ.toContinuousLinearEquiv
  have hc2 : ZLattice.covolume L2 = ZLattice.covolume (B.Jw w 𝓛) :=
    covol_reindex σt.symm (B.Jw w 𝓛) L2 (fun x => Iff.rfl)
  have hle : B.Jw w (𝓛.image (B.πc c)) ≤ L2 := fun f hf => B.Jw_pb w c 𝓛 f hf
  have h3 := covol_le_of_le _ _ hle
  rw [hc2] at h3
  have h4 := ZLattice.covolume_pos (B.Jw w 𝓛) MeasureTheory.volume
  unfold hJ
  have := Real.log_le_log h4 h3
  linarith

lemma hJ_image (w : Bool) (c : (Fld p k)ˣ) (𝓛 : Finset (Line p k)) :
    B.hJ w (𝓛.image (B.πc c)) = B.hJ w 𝓛 :=
  invariant_of_mono (B.hJ w) (Equiv.ofBijective _ (B.πc_bij c)) (fun S => B.hJ_le_image w c S) 𝓛

lemma hJ_empty (w : Bool) : B.hJ w ∅ = 0 := by
  haveI := (B.Jw_lat w ∅).1; haveI := (B.Jw_lat w ∅).2
  haveI : IsEmpty (Yc p k (∅ : Finset (Line p k))) := ⟨fun q => by simpa using q.2.1⟩
  unfold hJ
  rw [covol_isEmpty, Real.log_one, mul_zero]

/-! ### Coordinate sections -/

lemma gf_ext (𝓛 : Finset (Line p k)) (g0 : Yc p k 𝓛 → ℝ) (g1 : Yc p k Finset.univ → ℝ)
    (hg : ∀ q', g1 q' = if h : q'.1.1 ∈ 𝓛 then g0 ⟨q'.1, h, q'.2.2⟩ else 0) :
    gf 𝓛 g0 = gf Finset.univ g1 := by
  have hex : ∀ ℓ t, ex 𝓛 g0 ℓ t = ex Finset.univ g1 ℓ t := by
    intro ℓ t
    unfold ex
    by_cases ht : t = 0
    · simp [ht]
    · by_cases hℓ : ℓ ∈ 𝓛
      · rw [dif_pos ⟨hℓ, ht⟩, dif_pos ⟨Finset.mem_univ _, ht⟩, hg, dif_pos hℓ]
      · rw [dif_neg (fun h => hℓ h.1), dif_pos ⟨Finset.mem_univ _, ht⟩, hg, dif_neg hℓ]
  have hlf : lf 𝓛 g0 = lf Finset.univ g1 := by
    funext ℓ t; simp only [lf, hex]
  simp only [gf, hlf]

/-- coordinate sections of the `J_*`-part over all lines -/
def rS (𝓛 : Finset (Line p k)) :
    {x : B.YJ Finset.univ // (fun x : B.YJ Finset.univ => x.2.1.1) x ∈ 𝓛} ≃ B.YJ 𝓛 where
  toFun x := (x.1.1, ⟨x.1.2.1, x.2, x.1.2.2.2⟩)
  invFun y := ⟨(y.1, ⟨y.2.1, Finset.mem_univ _, y.2.2.2⟩), y.2.2.1⟩
  left_inv x := rfl
  right_inv y := rfl

lemma mem_csec (w : Bool) (𝓛 : Finset (Line p k))
    (x : {x : B.YJ Finset.univ // (fun x : B.YJ Finset.univ => x.2.1.1) x ∈ 𝓛} → ℝ) :
    x ∈ csec (fun x : B.YJ Finset.univ => x.2.1.1) (B.Jw w Finset.univ) 𝓛 ↔
      (fun y => x ((B.rS 𝓛).symm y)) ∈ B.Jw w 𝓛 := by
  set X := ext0 (fun x : B.YJ Finset.univ => x.2.1.1) 𝓛 x with hX
  have hgf : ∀ a, gf 𝓛 (fun q => x ((B.rS 𝓛).symm (a, q))) = gf Finset.univ (fun q' => X (a, q')) := by
    intro a
    refine gf_ext 𝓛 _ _ (fun q' => ?_)
    simp only [hX, ext0, LinearMap.coe_mk, AddHom.coe_mk]
    rfl
  have hR : (fun y => x ((B.rS 𝓛).symm y)) ∈ B.RJ 𝓛 ↔ X ∈ B.RJ Finset.univ := by
    show (∀ a y, _) ↔ (∀ a y, _)
    simp only [hgf]
  have hb : ∀ j i z, B.bOf 𝓛 (fun y => x ((B.rS 𝓛).symm y)) j i z = B.bOf Finset.univ X j i z := by
    intro j i z
    simp only [bOf]
    rw [hgf]
  show X ∈ B.Jw w Finset.univ ↔ _
  cases w
  · show (X ∈ B.RJ _ ∧ _) ↔ (_ ∈ B.RJ _ ∧ _)
    rw [hR]; simp only [hb]
  · show (X ∈ B.RJ _ ∧ _) ↔ (_ ∈ B.RJ _ ∧ _)
    rw [hR]; simp only [hb]

lemma csec_eq (w : Bool) (𝓛 : Finset (Line p k)) :
    csec (fun x : B.YJ Finset.univ => x.2.1.1) (B.Jw w Finset.univ) 𝓛 =
      ZLattice.comap ℝ (B.Jw w 𝓛)
        (LinearEquiv.funCongrLeft ℝ ℝ (B.rS 𝓛).symm).toContinuousLinearEquiv.toLinearMap := by
  ext x
  rw [mem_csec]
  rfl

lemma csec_lat (w : Bool) (𝓛 : Finset (Line p k)) :
    haveI := (B.Jw_lat w Finset.univ).1
    IsZLattice ℝ (csec (fun x : B.YJ Finset.univ => x.2.1.1) (B.Jw w Finset.univ) 𝓛) := by
  haveI := (B.Jw_lat w Finset.univ).1
  haveI := (B.Jw_lat w 𝓛).1; haveI := (B.Jw_lat w 𝓛).2
  have h1 := instIsZLatticeComap ℝ (B.Jw w 𝓛)
    (LinearEquiv.funCongrLeft ℝ ℝ (B.rS 𝓛).symm).toContinuousLinearEquiv
  obtain ⟨_, h2⟩ := zlat_of_eq (B.csec_eq w 𝓛)
  exact h2

lemma hc_eq (w : Bool) (𝓛 : Finset (Line p k)) :
    haveI := (B.Jw_lat w Finset.univ).1
    hc (fun x : B.YJ Finset.univ => x.2.1.1) (B.Jw w Finset.univ) 𝓛 = B.hJ w 𝓛 := by
  haveI := (B.Jw_lat w Finset.univ).1
  haveI := (B.Jw_lat w 𝓛).1; haveI := (B.Jw_lat w 𝓛).2
  haveI := B.csec_lat w 𝓛
  classical
  unfold hc hJ
  rw [covol_reindex (B.rS 𝓛) (B.Jw w 𝓛) _ (fun x => B.mem_csec w 𝓛 x)]

/-- the symmetric lower bound -/
theorem hJ_symm (w : Bool) (𝓛 : Finset (Line p k)) :
    (𝓛.card : ℝ) / Fintype.card (Line p k) * B.hJ w Finset.univ ≤ B.hJ w 𝓛 := by
  haveI := (B.Jw_lat w Finset.univ).1; haveI := (B.Jw_lat w Finset.univ).2
  have hsub : ∀ S S' : Finset (Line p k), B.hJ w (S ∪ S') + B.hJ w (S ∩ S') ≤ B.hJ w S + B.hJ w S' := by
    intro S S'
    have := hc_submodular (fun x : B.YJ Finset.univ => x.2.1.1) (B.Jw w Finset.univ)
      (fun X => B.csec_lat w X) S S'
    simpa only [hc_eq] using this
  let G := invG (B.hJ w)
  have hT : MulAction.IsPretransitive G (Line p k) := by
    refine ⟨fun ℓ ℓ' => ?_⟩
    obtain ⟨c, hc⟩ := B.πc_trans ℓ ℓ'
    refine ⟨⟨Equiv.ofBijective _ (B.πc_bij c), fun S => ?_⟩, ?_⟩
    · exact B.hJ_image w c S
    · rw [Subgroup.smul_def, Equiv.Perm.smul_def]
      exact hc
  have hinv : ∀ (g : G) (S : Finset (Line p k)), B.hJ w (S.image (g • ·)) = B.hJ w S := by
    intro g S
    have : (fun ℓ => g • ℓ) = ⇑(g : Equiv.Perm (Line p k)) := by
      funext ℓ; rw [Subgroup.smul_def, Equiv.Perm.smul_def]
    rw [this]
    exact g.2 S
  exact SecSubmod.submodular_symm hT (B.hJ w) (B.hJ_empty w) hsub hinv 𝓛

end BD
end SPXBAux
end SpherePack
