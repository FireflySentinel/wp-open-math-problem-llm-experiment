import SpherePack.SPXFAux10

/-!
# The pieces partition the lines of each copy
-/

open Finset Module Submodule Real
noncomputable section
namespace SpherePack
namespace SPXFAux

open SPAux

open SPReg

variable (p k : ℕ) [hp : Fact p.Prime] (l u nt s : ℕ) [NeZero u] (η : ℝ)

/-- the parameter conditions of Proposition 5.3 (and of the case `l = 1`) -/
def GoodL : Prop := 1 ≤ u ∧ 2 ≤ k ∧
  ((l = 1 ∧ nt = u ∧ s = k) ∨ (l ≠ 1 ∧ 2 ≤ s ∧ 2 * s ≤ k ∧ u ≤ nt ∧ hcp p k l nt s ≤ u))

variable {p k l u nt s η}

lemma GoodL.hsk (h : GoodL p k l u nt s) : s ≤ k := by
  rcases h with ⟨_, _, ⟨_, _, rfl⟩ | ⟨_, _, h2, _⟩⟩ <;> omega

lemma topV_Jgraph (hsk : s ≤ k) (φ : (Fin s → ZMod p) →ₗ[ZMod p] (Fin (k - s) → ZMod p))
    (y : Fin s → ZMod p) : topV p k s (Jgraph p k s φ y) = y := by
  funext i
  have hi : (i : ℕ) < s := i.2
  simp only [topV, dif_pos (show (i : ℕ) < k by omega), Jgraph_apply, dif_pos hi]

lemma botV_Jgraph (φ : (Fin s → ZMod p) →ₗ[ZMod p] (Fin (k - s) → ZMod p))
    (y : Fin s → ZMod p) : botV p k s (Jgraph p k s φ y) = φ y := by
  funext j
  have hj : (j : ℕ) < k - s := j.2
  simp only [botV, dif_pos (show s + (j : ℕ) < k by omega), Jgraph_apply,
    dif_neg (show ¬ (s + (j : ℕ) < s) by omega)]
  exact congrArg (φ y) (Fin.ext (by simp))

lemma topV_Jvert (hsk : s ≤ k) (z : Fin (k - s) → ZMod p) : topV p k s (Jvert p k s z) = 0 := by
  funext i
  have hi : (i : ℕ) < s := i.2
  simp only [topV, dif_pos (show (i : ℕ) < k by omega), Jvert_apply, dif_pos hi, Pi.zero_apply]

lemma botV_Jvert (z : Fin (k - s) → ZMod p) : botV p k s (Jvert p k s z) = z := by
  funext j
  have hj : (j : ℕ) < k - s := j.2
  simp only [botV, dif_pos (show s + (j : ℕ) < k by omega), Jvert_apply,
    dif_neg (show ¬ (s + (j : ℕ) < s) by omega)]
  exact congrArg z (Fin.ext (by simp))

lemma Jlin_injective (hsk : s ≤ k) (pc : PL p k s) : Function.Injective (Jlin p k s pc) := by
  rcases pc with _ | _ | c
  · exact fun a b h => h
  · intro a b h
    have h' : Jvert p k s a = Jvert p k s b := h
    have := congrArg (botV p k s) h'
    exact (botV_Jvert (p := p) (k := k) (s := s) a).symm.trans (this.trans (botV_Jvert b))
  · intro a b h
    have h' : Jgraph p k s (phiS p s (k - s) c) a = Jgraph p k s (phiS p s (k - s) c) b := h
    have := congrArg (topV p k s) h'
    exact (topV_Jgraph (p := p) (k := k) (s := s) hsk _ a).symm.trans (this.trans (topV_Jgraph hsk _ b))

lemma JL_injective (hsk : s ≤ k) (pc : PL p k s) : Function.Injective (JL p k s hsk pc) := by
  intro a b h
  exact Subtype.ext (Jlin_injective hsk pc (congrArg Subtype.val h))

lemma gIdx_Jgraph (h1 : s ≤ k - s) (h2 : 1 ≤ k - s) (hsk : s ≤ k) (c : Fin (p ^ (k - s)))
    {y : Fin s → ZMod p} (hy : y ≠ 0) (hcan : IsCanonical (Jgraph p k s (phiS p s (k - s) c) y)) :
    gIdx p k s ⟨_, hcan⟩ = some c := by
  have hex : ∃ c', topV p k s (Jgraph p k s (phiS p s (k - s) c) y) ≠ 0 ∧
      botV p k s (Jgraph p k s (phiS p s (k - s) c) y) =
        phiS p s (k - s) c' (topV p k s (Jgraph p k s (phiS p s (k - s) c) y)) := by
    refine ⟨c, ?_, ?_⟩
    · rw [topV_Jgraph hsk]; exact hy
    · rw [botV_Jgraph, topV_Jgraph hsk]
  simp only [gIdx, dif_pos hex]
  congr 1
  obtain ⟨_, hb⟩ := Classical.choose_spec hex
  generalize Classical.choose hex = c₀ at hb ⊢
  rw [botV_Jgraph, topV_Jgraph hsk] at hb
  by_contra hne
  have hinj := phiS_inj p h1 h2 hne
  apply hy
  apply hinj
  simp only [LinearMap.sub_apply, map_zero]
  rw [← hb, sub_self]

lemma gIdx_Jvert (hsk : s ≤ k) {z : Fin (k - s) → ZMod p} (hcan : IsCanonical (Jvert p k s z)) :
    gIdx p k s ⟨_, hcan⟩ = none := by
  simp only [gIdx]
  rw [dif_neg]
  rintro ⟨c, hc, _⟩
  exact hc (topV_Jvert hsk z)

lemma lab_JL (h : GoodL p k l u nt s) {κ : Fin u} {pc : PL p k s} (hv : valid p k l u nt s κ pc)
    (ℓ' : Line p (vdim p k s pc)) : lab p k l u nt s κ (JL p k s h.hsk pc ℓ') = pc := by
  unfold valid at hv
  unfold lab
  split_ifs at hv ⊢ with hsplit
  · -- split copy: l ≠ 1
    have hl : l ≠ 1 := by
      intro hl1; simp [hcp, hl1] at hsplit
    obtain ⟨_, _, ⟨hl1, _⟩ | ⟨_, hs2, h2s, _⟩⟩ := h
    · exact absurd hl1 hl
    rcases pc with _ | _ | c
    · exact absurd rfl hv
    · congr 1
      exact gIdx_Jvert (by omega) _
    · congr 1
      exact gIdx_Jgraph (by omega) (by omega) (by omega) c (canonical_ne_zero ℓ'.2) _
  · exact hv.symm

lemma topV_canonical {w : Fin k → ZMod p} (hw : IsCanonical w) (hsk : s ≤ k) (ht : topV p k s w ≠ 0) :
    IsCanonical (topV p k s w) := by
  obtain ⟨i, hi1, hi0⟩ := hw
  have his : (i : ℕ) < s := by
    by_contra hcon
    apply ht
    funext j
    have hj : (j : ℕ) < s := j.2
    simp only [topV, dif_pos (show (j : ℕ) < k by omega), Pi.zero_apply]
    exact hi0 _ (by rw [Fin.lt_def]; simp; omega)
  refine ⟨⟨i, his⟩, ?_, fun j hj => ?_⟩
  · simp only [topV, dif_pos i.2]; exact hi1
  · rw [Fin.lt_def] at hj
    simp only [topV, dif_pos (show (j : ℕ) < k by omega)]
    exact hi0 _ (by rw [Fin.lt_def]; simpa using hj)

lemma botV_canonical {w : Fin k → ZMod p} (hw : IsCanonical w) (hsk : s ≤ k) (ht : topV p k s w = 0) :
    IsCanonical (botV p k s w) := by
  obtain ⟨i, hi1, hi0⟩ := hw
  have his : s ≤ (i : ℕ) := by
    by_contra hcon
    have := congrFun ht ⟨i, by omega⟩
    simp only [topV, dif_pos i.2, Pi.zero_apply] at this
    rw [show (⟨(i : ℕ), _⟩ : Fin k) = i from rfl] at this
    rw [this] at hi1; simp at hi1
  refine ⟨⟨i - s, by have := i.2; omega⟩, ?_, fun j hj => ?_⟩
  · simp only [botV, dif_pos (show s + ((i : ℕ) - s) < k by have := i.2; omega)]
    convert hi1 using 2; ext; simp; omega
  · rw [Fin.lt_def] at hj
    simp only at hj
    simp only [botV, dif_pos (show s + (j : ℕ) < k by have := i.2; omega)]
    exact hi0 _ (by rw [Fin.lt_def]; simp; omega)

lemma Jvert_botV {w : Fin k → ZMod p} (hsk : s ≤ k) (ht : topV p k s w = 0) :
    Jvert p k s (botV p k s w) = w := by
  funext i
  rw [Jvert_apply]
  split_ifs with h
  · have := congrFun ht ⟨i, h⟩
    simp only [topV, dif_pos i.2, Pi.zero_apply] at this
    exact this.symm
  · simp only [botV, dif_pos (show s + ((i : ℕ) - s) < k by have := i.2; omega)]
    congr 1; ext; simp; omega

lemma Jgraph_topV {w : Fin k → ZMod p} (hsk : s ≤ k)
    (φ : (Fin s → ZMod p) →ₗ[ZMod p] (Fin (k - s) → ZMod p)) (hb : botV p k s w = φ (topV p k s w)) :
    Jgraph p k s φ (topV p k s w) = w := by
  funext i
  rw [Jgraph_apply]
  split_ifs with h
  · simp only [topV, dif_pos i.2]
  · rw [← hb]
    simp only [botV, dif_pos (show s + ((i : ℕ) - s) < k by have := i.2; omega)]
    congr 1; ext; simp; omega

lemma exists_c (h1 : s ≤ k - s) (h2 : 1 ≤ k - s) {y : Fin s → ZMod p} (hy : y ≠ 0)
    (z : Fin (k - s) → ZMod p) : ∃ c, z = phiS p s (k - s) c y := by
  have hinj : Function.Injective (fun c : Fin (p ^ (k - s)) => phiS p s (k - s) c y) := by
    intro c c' hcc
    by_contra hne
    apply hy
    apply phiS_inj p h1 h2 hne
    simp only [LinearMap.sub_apply, map_zero]
    exact sub_eq_zero.mpr hcc
  have hsurj : Function.Surjective (fun c : Fin (p ^ (k - s)) => phiS p s (k - s) c y) := by
    rw [← Finite.injective_iff_surjective_of_equiv (α := Fin (p ^ (k - s)))
      (β := Fin (k - s) → ZMod p)]
    · exact hinj
    · refine Fintype.equivOfCardEq ?_
      simp [Fintype.card_fun, ZMod.card]
  obtain ⟨c, hc⟩ := hsurj z
  exact ⟨c, hc.symm⟩

lemma exists_JL (h : GoodL p k l u nt s) (κ : Fin u) (ℓ : Line p k) :
    ∃ pc, lab p k l u nt s κ ℓ = pc ∧ valid p k l u nt s κ pc ∧
      ∃ ℓ' : Line p (vdim p k s pc), JL p k s h.hsk pc ℓ' = ℓ := by
  have hsk := h.hsk
  by_cases hsplit : (κ : ℕ) < hcp p k l nt s
  · have hl : l ≠ 1 := by
      intro hl1; simp [hcp, hl1] at hsplit
    obtain ⟨_, _, ⟨hl1, _⟩ | ⟨_, hs2, h2s, _⟩⟩ := h
    · exact absurd hl1 hl
    by_cases ht : topV p k s ℓ.1 = 0
    · have hg : gIdx p k s ℓ = none := by
        simp only [gIdx]; rw [dif_neg]; rintro ⟨c, hc, _⟩; exact hc ht
      refine ⟨some none, by simp [lab, hsplit, hg], by simp [valid, hsplit], ?_⟩
      exact ⟨⟨botV p k s ℓ.1, botV_canonical ℓ.2 hsk ht⟩, Subtype.ext (Jvert_botV hsk ht)⟩
    · obtain ⟨c, hc⟩ := exists_c (p := p) (k := k) (s := s) (by omega) (by omega) ht (botV p k s ℓ.1)
      have hcanJ : IsCanonical (Jgraph p k s (phiS p s (k - s) c) (topV p k s ℓ.1)) := by
        rw [Jgraph_topV hsk _ hc]; exact ℓ.2
      have hg : gIdx p k s ℓ = some c := by
        have := gIdx_Jgraph (p := p) (k := k) (s := s) (by omega) (by omega) hsk c ht hcanJ
        convert this using 2
        exact Subtype.ext (Jgraph_topV hsk _ hc).symm
      refine ⟨some (some c), by simp [lab, hsplit, hg], by simp [valid, hsplit], ?_⟩
      exact ⟨⟨topV p k s ℓ.1, topV_canonical ℓ.2 hsk ht⟩, Subtype.ext (Jgraph_topV hsk _ hc)⟩
  · refine ⟨none, by simp [lab, hsplit], by simp [valid, hsplit], ⟨ℓ.1, ℓ.2⟩, rfl⟩

end SPXFAux
end SpherePack
