import SpherePack.SPAux9

/-!
# Structural facts of the fibre lattice
-/

open Finset Module Submodule Real
noncomputable section
namespace SpherePack
namespace SPAux

open SPReg

variable (p k : ℕ) [hp : Fact p.Prime] (l u g s : ℕ)

lemma fibR_le' : ∀ x ∈ fibR p k u g, x ∈ fibLatQ' p k l u g s := by
  rintro x ⟨hx1, hx2⟩
  refine ⟨hx1, fun y => ?_, fun κ pc _ hsk w => ?_⟩
  · obtain ⟨m, hm⟩ := hx2 y
    exact ⟨p ^ k * m, by rw [hm]; push_cast; ring⟩
  · choose f hf using hx2
    refine ⟨(∑ m, if attach p k l u g s m = (κ, pc) then f (Sum.inr m) else 0) +
      ∑ ℓ' : Line p (vdim p k s pc), f (Sum.inl (JL p k s hsk pc ℓ', κ, dot p _ ℓ'.1 w)), ?_⟩
    simp only [triv, hf]
    push_cast
    congr 1

lemma fibLatQ_le' : ∀ x ∈ fibLatQ' p k l u g s, ((p : ℝ) ^ k) • x ∈ fibR p k u g := by
  rintro x ⟨hx1, hx2, _⟩
  refine ⟨fun ℓ κ => ?_, fun y => ?_⟩
  · simp [← Finset.mul_sum, hx1 ℓ κ]
  · obtain ⟨m, hm⟩ := hx2 y
    exact ⟨m, by simp [hm]⟩

lemma piLpCongrLeft_apply' {α : Type*} [Fintype α] (e : α ≃ α) (x : EuclideanSpace ℝ α) (y : α) :
    (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e x) y = x (e.symm y) := by
  simp [LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft'_apply]

lemma fibLatQ_transl' (a : Fin k → ZMod p) (x : FibE p k u g) (hx : x ∈ fibLatQ' p k l u g s) :
    LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (fibTransl p k u g a) x ∈ fibLatQ' p k l u g s := by
  obtain ⟨hx1, hx2, hx3⟩ := hx
  have happ : ∀ y, (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (fibTransl p k u g a) x) y =
      x ((fibTransl p k u g a).symm y) := fun y => piLpCongrLeft_apply' _ _ y
  refine ⟨fun ℓ κ => ?_, fun y => ?_, fun κ pc hv hsk w => ?_⟩
  · simp only [happ]
    have : ∀ t, (fibTransl p k u g a).symm (Sum.inl (ℓ, κ, t)) = Sum.inl (ℓ, κ, t - lin ℓ a) :=
      fun t => rfl
    simp only [this]
    rw [← hx1 ℓ κ]
    exact Fintype.sum_equiv (Equiv.subRight (lin ℓ a)) _ _ (fun t => rfl)
  · rw [happ]; exact hx2 _
  · obtain ⟨m, hm⟩ := hx3 κ pc hv hsk (w - qT p k s pc a)
    refine ⟨m, ?_⟩
    rw [← hm]
    congr 1
    refine Finset.sum_congr rfl (fun ℓ' _ => ?_)
    show x (Sum.inl (JL p k s hsk pc ℓ', κ, dot p _ ℓ'.1 w - lin (JL p k s hsk pc ℓ') a)) = _
    have key : dot p _ ℓ'.1 w - lin (JL p k s hsk pc ℓ') a = dot p _ ℓ'.1 (w - qT p k s pc a) := by
      rw [lin_eq_dot]
      simp only [JL]
      rw [← dot_qT]
      simp [dot, mul_sub, Finset.sum_sub_distrib]
    rw [key]

lemma fibScale_pos' (y : FibX p k u g) : 0 < fibScale' p k l u g s y := by
  rcases y with ⟨ℓ, κ, t⟩ | m
  · exact Real.rpow_pos_of_pos p_pos' _
  · exact Real.rpow_pos_of_pos p_pos' _

lemma fibScale_inl' (ℓ : Line p k) (κ : Fin u) (t t' : ZMod p) :
    fibScale' p k l u g s (Sum.inl (ℓ, κ, t)) = fibScale' p k l u g s (Sum.inl (ℓ, κ, t')) := rfl

end SPAux
end SpherePack
