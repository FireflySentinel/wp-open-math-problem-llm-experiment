import SpherePack.SPXFAux13

/-!
# Lattice points, inner products and the decomposition of a fibre section into pieces
-/

open Finset Module Submodule Real
noncomputable section
namespace SpherePack
namespace SPXFAux

open SPAux

open SPReg

variable {p k l u nt s : ℕ} [hp : Fact p.Prime] [NeZero u] {η : ℝ}

lemma mem_fibLatG {L : Submodule ℤ (SPX.FibE p k u nt)} {sc : SPX.FibX p k u nt → ℝ} {z : SPX.FibE p k u nt} :
    z ∈ SPX.scaled p k u nt L sc ↔ ∃ x ∈ L, ∀ y, z y = sc y * x y := by
  constructor
  · intro hz
    obtain ⟨x, hx, hfx⟩ := Submodule.mem_map.mp hz
    refine ⟨x, hx, fun y => ?_⟩
    rw [← hfx]
    simp [LinearMap.pi_apply]
  · rintro ⟨x, hx, hzx⟩
    refine Submodule.mem_map.mpr ⟨x, hx, ?_⟩
    ext y
    rw [hzx]
    simp [LinearMap.pi_apply]

lemma int_mul_coefL {v : ℕ} (hvk : v ≤ k) (hv : 1 ≤ v) (G : (Fin v → ZMod p) → ℝ)
    (hG : ∀ y, ∃ m : ℤ, G y = m) (ℓ : Line p v) (t : ZMod p) :
    ∃ m : ℤ, (p : ℝ) ^ k * coefL ℓ G t = m := by
  choose f hf using hG
  refine ⟨p ^ (k - v + 1) * ∑ x ∈ univ.filter (fun x => dot p v ℓ.1 x = t), f x -
    p ^ (k - v) * ∑ x, f x, ?_⟩
  simp only [coefL, fibS, meanF, hf]
  push_cast
  have h1 : (p : ℝ) ^ k = (p : ℝ) ^ (k - v + 1) * (p : ℝ) ^ (v - 1) := by
    rw [← pow_add]; congr 1; omega
  have h2 : (p : ℝ) ^ k = (p : ℝ) ^ (k - v) * (p : ℝ) ^ v := by
    rw [← pow_add]; congr 1; omega
  have hp0 := pow_ne_zero (v - 1) (p_ne' (p := p))
  have hp0' := pow_ne_zero v (p_ne' (p := p))
  rw [mul_sub]
  congr 1
  · rw [h1]; field_simp
  · rw [h2]; field_simp

lemma int_mul_meanF {v : ℕ} (hvk : v ≤ k) (G : (Fin v → ZMod p) → ℝ) (hG : ∀ y, ∃ m : ℤ, G y = m) :
    ∃ m : ℤ, (p : ℝ) ^ k * meanF G = m := by
  choose f hf using hG
  refine ⟨p ^ (k - v) * ∑ x, f x, ?_⟩
  simp only [meanF, hf]
  push_cast
  have h2 : (p : ℝ) ^ k = (p : ℝ) ^ (k - v) * (p : ℝ) ^ v := by
    rw [← pow_add]; congr 1; omega
  rw [h2]; field_simp [pow_ne_zero v (p_ne' (p := p))]

lemma vdim_le (pc : PL p k s) (hsk : s ≤ k) : vdim p k s pc ≤ k := by
  rcases pc with _ | _ | c <;> simp [vdim] <;> omega

lemma vdim_pos (h : GoodL p k l u nt s) {κ : Fin u} {pc : PL p k s} (hv : valid p k l u nt s κ pc) :
    1 ≤ vdim p k s pc := by
  obtain ⟨_, hk, ⟨hl, _, rfl⟩ | ⟨_, hs2, h2s, _⟩⟩ := h
  · have : pc = none := by
      simp only [valid, hcp, if_pos hl, Nat.not_lt_zero, if_false] at hv; exact hv
    subst this; simp [vdim]; omega
  · rcases pc with _ | _ | c <;> simp [vdim] <;> omega

lemma sLine_pos (κ : Fin u) (pc : PL p k s) : 0 < sLine p k l u nt s η κ pc :=
  Real.rpow_pos_of_pos p_pos' _

lemma sTriv_pos (pc : PL p k s) : 0 < sTriv p k l s η pc := Real.rpow_pos_of_pos p_pos' _

lemma fibScale_inl_eq (h : GoodL p k l u nt s) {σ : Fin u × PL p k s}
    (hσ : valid p k l u nt s σ.1 σ.2) (ℓ' : Line p (vdim p k s σ.2)) (t : ZMod p) :
    fibScale' p k l u nt s η (Sum.inl (JL p k s h.hsk σ.2 ℓ', σ.1, t)) = sLine p k l u nt s η σ.1 σ.2 := by
  simp only [fibScale', lab_JL h hσ ℓ']

open Classical in
/-- E2: integer points of the model section go to lattice points -/
lemma PhiL_mem_lat (h : GoodL p k l u nt s) (𝓛 : Finset (Line p k)) (e : Bool)
    {σ : Fin u × PL p k s} (hσ : valid p k l u nt s σ.1 σ.2) (G : RE p (vdim p k s σ.2))
    (hG : G ∈ VS p _ (lineSet (univ.filter (fun ℓ' => JL p k s h.hsk σ.2 ℓ' ∈ 𝓛))
      (e && decide (isAtt p k l u nt s σ.1 σ.2))))
    (hint : ∀ y, ∃ m : ℤ, G y = m) :
    PhiL p k l u nt s η h.hsk σ G ∈ SPX.scaled p k u nt (fibLatQ' p k l u nt s) (fibScale' p k l u nt s η) := by
  have hG' := (mem_VS_iff _ _ G).mp hG
  have hv := vdim_pos h hσ
  have hvk := vdim_le σ.2 h.hsk
  have hpos := fibScale_pos' p k l u nt s η
  set x : SPX.FibE p k u nt := WithLp.toLp 2 (fun y => PhiL p k l u nt s η h.hsk σ G y / fibScale' p k l u nt s η y)
    with hx
  refine mem_fibLatG.mpr ⟨x, ?_, fun y => ?_⟩
  swap
  · simp only [hx, WithLp.ofLp_toLp]; field_simp [(hpos y).ne']
  -- values of x
  have hxl : ∀ ℓ κ' t, x (Sum.inl (ℓ, κ', t)) =
      if κ' = σ.1 ∧ lab p k l u nt s κ' ℓ = σ.2 then
        ∑ ℓ' : Line p (vdim p k s σ.2), (if JL p k s h.hsk σ.2 ℓ' = ℓ then coefL ℓ' (fun x => G x) t else 0)
      else 0 := by
    intro ℓ κ' t
    simp only [hx, WithLp.ofLp_toLp]
    split_ifs with hc
    · rw [PhiL_inl, if_pos hc.1, Finset.sum_div]
      refine Finset.sum_congr rfl (fun ℓ' _ => ?_)
      split_ifs with hJ
      · rw [fibScale', hc.2, hc.1]
        exact mul_div_cancel_left₀ _ (sLine_pos _ _).ne'
      · simp
    · rw [PhiL_inl_zero h hσ G (by tauto) t, zero_div]
  have hxr : ∀ m, x (Sum.inr m) = if attach p k l u nt s m = σ then meanF (fun x => G x) else 0 := by
    intro m
    simp only [hx, WithLp.ofLp_toLp, PhiL_inr]
    split_ifs with hm
    · rw [fibScale', hm]; exact mul_div_cancel_left₀ _ (sTriv_pos _).ne'
    · simp
  refine ⟨fun ℓ κ' => ?_, fun y => ?_, fun κ₁ pc₁ hv₁ hsk' w => ?_⟩
  · simp only [hxl]
    split_ifs
    · rw [Finset.sum_comm]
      refine Finset.sum_eq_zero (fun ℓ' _ => ?_)
      split_ifs
      · exact sum_coefL ℓ' _
      · simp
    · simp
  · rcases y with ⟨ℓ, κ', t⟩ | m
    · rw [hxl]
      split_ifs
      · rcases Classical.em (∃ ℓ', JL p k s h.hsk σ.2 ℓ' = ℓ) with ⟨ℓ'₀, hℓ'₀⟩ | hno
        · rw [Finset.sum_eq_single ℓ'₀ (fun b _ hb => by
            rw [if_neg]; intro hb'; exact hb (JL_injective h.hsk _ (hb'.trans hℓ'₀.symm))) (by simp),
            if_pos hℓ'₀]
          exact int_mul_coefL hvk hv _ hint ℓ'₀ t
        · rw [Finset.sum_eq_zero (fun ℓ' _ => by rw [if_neg (fun h' => hno ⟨ℓ', h'⟩)])]
          exact ⟨0, by simp⟩
      · exact ⟨0, by simp⟩
    · rw [hxr]
      split_ifs
      · exact int_mul_meanF hvk _ hint
      · exact ⟨0, by simp⟩
  · -- piece conditions
    by_cases hσσ : (κ₁, pc₁) = σ
    · subst hσσ
      obtain ⟨m, hm⟩ := hint w
      refine ⟨m, ?_⟩
      have hline : ∀ ℓ'', x (Sum.inl (JL p k s hsk' pc₁ ℓ'', κ₁, dot p _ ℓ''.1 w)) =
          coefL ℓ'' (fun x => G x) (dot p _ ℓ''.1 w) := by
        intro ℓ''
        rw [hxl, if_pos ⟨rfl, lab_JL h hv₁ ℓ''⟩]
        rw [Finset.sum_eq_single ℓ'' (fun b _ hb => by
          rw [if_neg]; intro hb'; exact hb (JL_injective h.hsk _ hb')) (by simp), if_pos rfl]
      simp only [hline]
      have hsynth := congrFun (synth_dec hv (fun x => G x)) w
      simp only [synth] at hsynth
      have htriv : triv p k l u nt s κ₁ pc₁ x = meanF (fun x => G x) := by
        by_cases hA : isAtt p k l u nt s κ₁ pc₁
        · obtain ⟨m₀, hm₀⟩ := hA
          have := triv_eq_of_attach h x m₀
          rw [hm₀] at this
          rw [this, hxr, if_pos hm₀]
        · rw [triv_eq_zero_of_not_isAtt _ _ hA, hG'.1 (by simp [hA])]
      rw [htriv, ← hm, hsynth]
    · refine ⟨0, ?_⟩
      have htriv : triv p k l u nt s κ₁ pc₁ x = 0 := by
        simp only [triv]
        refine Finset.sum_eq_zero (fun m _ => ?_)
        split_ifs with hm
        · rw [hxr, if_neg (fun h' => hσσ (hm.symm.trans h'))]
        · rfl
      have hline : ∀ ℓ'', x (Sum.inl (JL p k s hsk' pc₁ ℓ'', κ₁, dot p _ ℓ''.1 w)) = 0 := by
        intro ℓ''
        rw [hxl, if_neg]
        rintro ⟨h1, h2⟩
        apply hσσ
        rw [lab_JL h hv₁ ℓ''] at h2
        exact Prod.ext h1 h2
      simp [htriv, hline]

end SPXFAux
end SpherePack
