module

public import GNW.DiscTools
public import GNW.DiscPairing

@[expose] public section

/-!
# 接线随端点旋转
-/

open Classical

namespace GNW

namespace PDisc

variable {V : Type*} {n : ℕ} (D : PDisc V n)

variable {D}

/-- 接线随旋转搬过去。 -/
noncomputable def Linkage.rotate {P : Pairing n} (L : D.Linkage P) (k : Fin n) :
    (PDisc.rotate D k).Linkage (Pairing.rotate P k) where
  path i := L.path ((finRotate n ^ (k : ℕ)) i)
  isPath i := by
    have h := L.isPath ((finRotate n ^ (k : ℕ)) i)
    show D.Γ.IsPathFT (L.path ((finRotate n ^ (k : ℕ)) i)) (D.t ((finRotate n ^ (k : ℕ)) i))
      (D.t ((finRotate n ^ (k : ℕ)) ((Pairing.rotate P k).π i)))
    rw [Pairing.rotate_π, Equiv.apply_symm_apply]
    exact h
  symm i := by
    show L.path ((finRotate n ^ (k : ℕ)) ((Pairing.rotate P k).π i)) =
      (L.path ((finRotate n ^ (k : ℕ)) i)).reverse
    rw [Pairing.rotate_π, Equiv.apply_symm_apply]
    exact L.symm _
  avoid i := L.avoid _
  disj i j h1 h2 := by
    apply L.disj
    · intro h
      exact h1 ((finRotate n ^ (k : ℕ)).injective h)
    · intro h
      apply h2
      rw [Pairing.rotate_π, Equiv.eq_symm_apply]
      exact h

lemma Linkage.rotate_S {P : Pairing n} (L : D.Linkage P) (k : Fin n) : (L.rotate k).S = L.S := by
  show insert D.ω (Finset.univ.biUnion fun i => (L.path ((finRotate n ^ (k : ℕ)) i)).toFinset) =
    insert D.ω (Finset.univ.biUnion fun i => (L.path i).toFinset)
  congr 1
  ext x
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, List.mem_toFinset]
  constructor
  · rintro ⟨i, hi⟩
    exact ⟨_, hi⟩
  · rintro ⟨i, hi⟩
    exact ⟨(finRotate n ^ (k : ℕ)).symm i, by rwa [Equiv.apply_symm_apply]⟩

end PDisc

end GNW
