import SpherePack.SPXBAux1
import SpherePack.SPXBAux6

/-!
# Decomposition of the sections of the glued lattice (proof of Proposition 6.1)

In Y-coordinates, `Γ ∩ fibSec 𝓛 e` splits into the untouched copies (each `Rc 𝓛`), the `J_*`-part
(`PJ 𝓛` if `e`, `KJ 𝓛` otherwise) and, if `e`, the trivial coordinates (`ℤ^v` after projection).
-/

open Module Real
noncomputable section
namespace SpherePack
namespace SPXBAux
open SPX LatGen Digit

variable {p k : ℕ} [Fact p.Prime]

namespace BD
variable {u v s : ℕ} (B : BD p k u v s)

/-- copy `κ` of a Y-function -/
def copyF {𝓛 : Finset (Line p k)} {e : Bool} (x : YF p k u v 𝓛 e → ℝ) (κ : Fin u) : Yc p k 𝓛 → ℝ :=
  fun q => x ⟨Sum.inl (q.1.1, κ, q.1.2), q.2⟩

lemma extF_inl (𝓛 : Finset (Line p k)) (e : Bool) (x : YF p k u v 𝓛 e → ℝ) (ℓ : Line p k) (κ : Fin u)
    (t : ZMod p) : extF p k u v 𝓛 e x (Sum.inl (ℓ, κ, t)) = lf 𝓛 (copyF x κ) ℓ t := by
  have hm := (mem_fibSec p k u v 𝓛 e _).1 (extF_mem p k u v 𝓛 e x)
  have hY : ∀ t : ZMod p, t ≠ 0 → ℓ ∈ 𝓛 →
      extF p k u v 𝓛 e x (Sum.inl (ℓ, κ, t)) = lf 𝓛 (copyF x κ) ℓ t := by
    intro t ht hℓ
    rw [show extF p k u v 𝓛 e x (Sum.inl (ℓ, κ, t)) = x ⟨Sum.inl (ℓ, κ, t), hℓ, ht⟩ from
      extF_Y p k u v 𝓛 e x ⟨Sum.inl (ℓ, κ, t), hℓ, ht⟩]
    simp [lf, ex, ht, hℓ, copyF]
  by_cases hℓ : ℓ ∈ 𝓛
  · by_cases ht : t = 0
    · subst ht
      exact SPAux.eq_zero_of_sum_eq (hm.1 ℓ κ) (lf_sum 𝓛 _ ℓ) (fun s hs => hY s hs hℓ)
    · exact hY t ht hℓ
  · rw [hm.2.1 ℓ hℓ κ t]
    simp [lf, ex, hℓ]

lemma Gc_extF (𝓛 : Finset (Line p k)) (e : Bool) (x : YF p k u v 𝓛 e → ℝ) (κ : Fin u) :
    Gc (extF p k u v 𝓛 e x) κ = gf 𝓛 (copyF x κ) := by
  funext y
  simp only [Gc, gf_apply, extF_inl]

/-- the `J_*`-part of a function on all copies -/
def jr (𝓛 : Finset (Line p k)) (g : Fin u × Yc p k 𝓛 → ℝ) : B.YJ 𝓛 → ℝ :=
  fun a => g (B.cp a.1.1 a.1.2, a.2)

/-- untouched copies -/
abbrev Unt := {κ : Fin u // k * B.nG ≤ κ.1}

/-- integral copies, `J_*`-part in `ΛJ` -/
def NN (𝓛 : Finset (Line p k)) (ΛJ : Submodule ℤ (B.YJ 𝓛 → ℝ)) :
    Submodule ℤ (Fin u × Yc p k 𝓛 → ℝ) where
  carrier := {g | (∀ κ, (fun q => g (κ, q)) ∈ Rc 𝓛) ∧ B.jr 𝓛 g ∈ ΛJ}
  add_mem' := fun ⟨h1, h2⟩ ⟨h1', h2'⟩ =>
    ⟨fun κ => (Rc 𝓛).add_mem (h1 κ) (h1' κ), ΛJ.add_mem h2 h2'⟩
  zero_mem' := ⟨fun _ => (Rc 𝓛).zero_mem, ΛJ.zero_mem⟩
  smul_mem' := fun n _ ⟨h1, h2⟩ => ⟨fun κ => (Rc 𝓛).smul_mem n (h1 κ), ΛJ.smul_mem n h2⟩

/-- the untouched copies -/
def UN (𝓛 : Finset (Line p k)) : Submodule ℤ (B.Unt × Yc p k 𝓛 → ℝ) where
  carrier := {g | ∀ κ, (fun q => g (κ, q)) ∈ Rc 𝓛}
  add_mem' := fun h1 h1' κ => (Rc 𝓛).add_mem (h1 κ) (h1' κ)
  zero_mem' := fun _ => (Rc 𝓛).zero_mem
  smul_mem' := fun n _ h1 κ => (Rc 𝓛).smul_mem n (h1 κ)

lemma UN_lat (𝓛 : Finset (Line p k)) : ∃ _ : DiscreteTopology (B.UN 𝓛), IsZLattice ℝ (B.UN 𝓛) := by
  refine sandwich (Zpi _) _ (p ^ k) (pow_pos (Fact.out : p.Prime).pos k) (fun f hf => ?_) (fun f hf => ?_)
  · have : f ∈ B.UN 𝓛 := fun κ y => gf_int 𝓛 _ (fun q => (mem_Zpi f).1 hf (κ, q)) y
    exact natsmul_mem _ this _
  · rw [mem_Zpi]
    intro y
    obtain ⟨n, hn⟩ := pk_int_of_gf 𝓛 _ (hf y.1) y.2
    exact ⟨n, by simp [← hn]⟩

lemma NN_lat (𝓛 : Finset (Line p k)) (ΛJ : Submodule ℤ (B.YJ 𝓛 → ℝ))
    (hpk : ∀ f ∈ Zpi (B.YJ 𝓛), ((p ^ k : ℕ) : ℝ) • f ∈ ΛJ) :
    ∃ _ : DiscreteTopology (B.NN 𝓛 ΛJ), IsZLattice ℝ (B.NN 𝓛 ΛJ) := by
  refine sandwich (Zpi _) _ (p ^ k) (pow_pos (Fact.out : p.Prime).pos k) (fun f hf => ?_) (fun f hf => ?_)
  · refine ⟨fun κ => ?_, ?_⟩
    · have : (fun q => f (κ, q)) ∈ Rc 𝓛 := fun y => gf_int 𝓛 _ (fun q => (mem_Zpi f).1 hf (κ, q)) y
      exact natsmul_mem _ this _
    · exact hpk _ ((mem_Zpi _).2 fun a => (mem_Zpi f).1 hf _)
  · rw [mem_Zpi]
    intro y
    obtain ⟨n, hn⟩ := pk_int_of_gf 𝓛 _ (hf.1 y.1) y.2
    exact ⟨n, by simp [← hn]⟩

/-- copies split into untouched ones and groups -/
def cEq : B.Unt ⊕ (Fin B.nG × Fin k) ≃ Fin u where
  toFun z := match z with
    | Sum.inl κ => κ.1
    | Sum.inr a => B.cp a.1 a.2
  invFun κ := if h : κ.1 < k * B.nG then
      Sum.inr (⟨κ.1 / k, by rw [Nat.div_lt_iff_lt_mul B.hk]; linarith⟩, ⟨κ.1 % k, Nat.mod_lt _ B.hk⟩)
    else Sum.inl ⟨κ, not_lt.1 h⟩
  left_inv z := by
    rcases z with κ | ⟨j, i⟩
    · simp only
      rw [dif_neg (not_lt.2 κ.2)]
    · simp only
      have hlt : (B.cp j i).1 < k * B.nG := by
        rw [cp_val]
        have := j.2; have := i.2
        calc j.1 * k + i.1 < j.1 * k + k := by omega
          _ = (j.1 + 1) * k := by ring
          _ ≤ B.nG * k := Nat.mul_le_mul_right _ (by omega)
          _ = k * B.nG := by ring
      rw [dif_pos hlt]
      have h1 : (j.1 * k + i.1) / k = j.1 := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ B.hk, Nat.div_eq_of_lt i.2, zero_add]
      have h2 : (j.1 * k + i.1) % k = i.1 := by
        rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt i.2]
      congr 2
      · exact Fin.ext (by simp [cp_val, h1])
      · exact Fin.ext (by simp [cp_val, h2])
  right_inv κ := by
    by_cases h : κ.1 < k * B.nG
    · simp only [dif_pos h]
      apply Fin.ext
      rw [cp_val]
      exact Nat.div_add_mod' κ.1 k
    · simp only [dif_neg h]

/-- coordinates: copies × Y-points of a copy -/
def Eq2 (𝓛 : Finset (Line p k)) : Fin u × Yc p k 𝓛 ≃ (B.Unt × Yc p k 𝓛) ⊕ (B.YJ 𝓛) :=
  (Equiv.prodCongr B.cEq.symm (Equiv.refl _)).trans (Equiv.sumProdDistrib _ _ _)

lemma Eq2_symm_inl (𝓛 : Finset (Line p k)) (κ : B.Unt) (q : Yc p k 𝓛) :
    (B.Eq2 𝓛).symm (Sum.inl (κ, q)) = (κ.1, q) := rfl

lemma Eq2_symm_inr (𝓛 : Finset (Line p k)) (a : Fin B.nG × Fin k) (q : Yc p k 𝓛) :
    (B.Eq2 𝓛).symm (Sum.inr (a, q)) = (B.cp a.1 a.2, q) := rfl

lemma Eq2_cases (𝓛 : Finset (Line p k)) (κ : Fin u) :
    (∃ κ' : B.Unt, κ'.1 = κ ∧ ∀ q, B.Eq2 𝓛 (κ, q) = Sum.inl (κ', q)) ∨
    (∃ a : Fin B.nG × Fin k, B.cp a.1 a.2 = κ ∧ ∀ q, B.Eq2 𝓛 (κ, q) = Sum.inr (a, q)) := by
  rcases h : B.cEq.symm κ with κ' | a
  · left
    refine ⟨κ', ?_, fun q => ?_⟩
    · have := congrArg B.cEq h
      rw [Equiv.apply_symm_apply] at this
      exact this.symm
    · show Equiv.sumProdDistrib _ _ _ (B.cEq.symm κ, q) = _
      rw [h]; rfl
  · right
    refine ⟨a, ?_, fun q => ?_⟩
    · have := congrArg B.cEq h
      rw [Equiv.apply_symm_apply] at this
      exact this.symm
    · show Equiv.sumProdDistrib _ _ _ (B.cEq.symm κ, q) = _
      rw [h]; rfl

theorem covol_NN (𝓛 : Finset (Line p k)) (ΛJ : Submodule ℤ (B.YJ 𝓛 → ℝ)) [DiscreteTopology ΛJ]
    [IsZLattice ℝ ΛJ] (hle : ΛJ ≤ B.RJ 𝓛)
    (hpk : ∀ f ∈ Zpi (B.YJ 𝓛), ((p ^ k : ℕ) : ℝ) • f ∈ ΛJ) :
    haveI := (B.NN_lat 𝓛 ΛJ hpk).1; haveI := (B.NN_lat 𝓛 ΛJ hpk).2
    haveI := (Rc_lat (p := p) (k := k) 𝓛).1; haveI := (Rc_lat (p := p) (k := k) 𝓛).2
    ZLattice.covolume (B.NN 𝓛 ΛJ) =
      ZLattice.covolume (Rc 𝓛) ^ Fintype.card B.Unt * ZLattice.covolume ΛJ := by
  haveI := (B.NN_lat 𝓛 ΛJ hpk).1; haveI := (B.NN_lat 𝓛 ΛJ hpk).2
  haveI := (Rc_lat (p := p) (k := k) 𝓛).1; haveI := (Rc_lat (p := p) (k := k) 𝓛).2
  haveI := (B.UN_lat 𝓛).1; haveI := (B.UN_lat 𝓛).2
  classical
  let φ : ((B.Unt × Yc p k 𝓛) ⊕ B.YJ 𝓛 → ℝ) ≃ₗ[ℝ] (Fin u × Yc p k 𝓛 → ℝ) :=
    LinearEquiv.funCongrLeft ℝ ℝ (B.Eq2 𝓛)
  let LS : Submodule ℤ ((B.Unt × Yc p k 𝓛) ⊕ B.YJ 𝓛 → ℝ) :=
    ZLattice.comap ℝ (B.NN 𝓛 ΛJ) φ.toContinuousLinearEquiv.toLinearMap
  have h1 := instIsZLatticeComap ℝ (B.NN 𝓛 ΛJ) φ.toContinuousLinearEquiv
  have hLS : ∀ w, w ∈ LS ↔ (fun x => w ((B.Eq2 𝓛) x)) ∈ B.NN 𝓛 ΛJ := fun w => Iff.rfl
  have hR : ZLattice.covolume (B.NN 𝓛 ΛJ) = ZLattice.covolume LS :=
    covol_reindex (B.Eq2 𝓛) LS (B.NN 𝓛 ΛJ) (fun g => by
      rw [hLS]
      simp only [Equiv.symm_apply_apply])
  have hjr : ∀ w : (B.Unt × Yc p k 𝓛) ⊕ B.YJ 𝓛 → ℝ,
      B.jr 𝓛 (fun x => w ((B.Eq2 𝓛) x)) = fun a => w (Sum.inr a) := by
    intro w; funext a
    show w ((B.Eq2 𝓛) (B.cp a.1.1 a.1.2, a.2)) = _
    rw [← Eq2_symm_inr, Equiv.apply_symm_apply]
  have hP : ∀ x, x ∈ B.UN 𝓛 ↔ ∃ w, Sum.elim x w ∈ LS := by
    intro x
    constructor
    · intro hx
      refine ⟨0, (hLS _).2 ⟨fun κ => ?_, ?_⟩⟩
      · rcases B.Eq2_cases 𝓛 κ with ⟨κ', -, hE⟩ | ⟨a, -, hE⟩
        · simp only [hE, Sum.elim_inl]; exact hx κ'
        · simp only [hE, Sum.elim_inr, Pi.zero_apply]; exact (Rc 𝓛).zero_mem
      · rw [hjr]; simp only [Sum.elim_inr]; exact ΛJ.zero_mem
    · rintro ⟨w, hw⟩ κ'
      have := ((hLS _).1 hw).1 κ'.1
      have hE : ∀ q, (B.Eq2 𝓛) (κ'.1, q) = Sum.inl (κ', q) := fun q => by
        rw [← Eq2_symm_inl, Equiv.apply_symm_apply]
      simpa [hE] using this
  have hQ : ∀ w, w ∈ ΛJ ↔ Sum.elim (0 : B.Unt × Yc p k 𝓛 → ℝ) w ∈ LS := by
    intro w
    constructor
    · intro hw
      refine (hLS _).2 ⟨fun κ => ?_, ?_⟩
      · rcases B.Eq2_cases 𝓛 κ with ⟨κ', -, hE⟩ | ⟨a, -, hE⟩
        · simp only [hE, Sum.elim_inl, Pi.zero_apply]; exact (Rc 𝓛).zero_mem
        · simp only [hE, Sum.elim_inr]; exact hle hw a
      · rw [hjr]; simpa using hw
    · intro hw
      have := ((hLS _).1 hw).2
      rw [hjr] at this
      simpa using this
  rw [hR, covol_proj LS (B.UN 𝓛) ΛJ hP hQ,
    covol_prod_const (Rc 𝓛) (B.UN 𝓛) (fun f => Iff.rfl)]

end BD
end SPXBAux
end SpherePack
