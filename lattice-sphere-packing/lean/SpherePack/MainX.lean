import SpherePack.Packing
import SpherePack.MainAux
import SpherePack.Machine
import SpherePack.LatX
import SpherePack.EntX
import SpherePack.AsyX
import SpherePack.PrimesX
import SpherePack.PrimesX6
import SpherePack.CommX
import SpherePack.AvgX
import SpherePack.MainXAux

/-!
# Theorem 1.1

`T = log d`, `H = log T`, `C_* = 3(169π/336)^{1/3}`:
`Δ_d ≥ Δ_d^L ≥ 2^{-d} d³ exp(-C_* T^{2/3} H^{1/3} Ξ(H))`, `Ξ(H) = 1 - (76/273) log H/H + (32/91) log log H/H + O(1/H)`.
-/

open MeasureTheory Module Real Metric
noncomputable section
namespace SpherePack
namespace X

theorem main_explicit : ∃ C₂ : ℝ, ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d →
    (2 : ℝ) ^ (-(d : ℝ)) * (d : ℝ) ^ 3 *
      Real.exp (-Cstar * Real.log d ^ ((2 : ℝ) / 3) * Real.log (Real.log d) ^ ((1 : ℝ) / 3) *
        (1 - 76 / 273 * Real.log (Real.log (Real.log d)) / Real.log (Real.log d) +
          32 / 91 * Real.log (Real.log (Real.log (Real.log d))) / Real.log (Real.log d) +
          C₂ / Real.log (Real.log d))) ≤ latticeDensity d := by
  obtain ⟨p₀, k₀, Cerr, β₀, hCerr, hβ₀, hlem3⟩ := SPX.lemma3
  set eps : ℝ := min (1 / 16) (min (1 / (8 * Cerr + 1)) (8 * β₀)) with heps
  have heps0 : 0 < eps := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  have heps16 : eps ≤ 1 / 16 := min_le_left _ _
  have hepsC : eps * Cerr ≤ 1 / 8 := by
    have h1 : eps ≤ 1 / (8 * Cerr + 1) := (min_le_right _ _).trans (min_le_left _ _)
    have h2 : eps * (8 * Cerr + 1) ≤ 1 := by
      rw [le_div_iff₀ (by positivity)] at h1
      exact h1
    nlinarith
  have hepsβ : eps ≤ 8 * β₀ := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨CX₀, hgood⟩ := PX.good_exists
  obtain ⟨c₀, d5, hc₀, hlem5⟩ := PX.lemma5 Cerr eps CX₀ hCerr heps0
  obtain ⟨dA, hasy⟩ := PX.proper_sum_le c₀ eps CX₀ hc₀ heps0
  obtain ⟨dM, hmach⟩ := ellipsoid_machine
  obtain ⟨dG, hgood⟩ := hgood eps heps0 heps16
  obtain ⟨dF, hfacts⟩ := PX.good_facts p₀ k₀ β₀ eps CX₀ hβ₀ heps0
  obtain ⟨C₂, dC, hfinal⟩ := PX.final_count eps CX₀ heps0
  obtain ⟨dE, hE⟩ := Filter.eventually_atTop.mp (MainXAux.eventually_main C₂)
  refine ⟨C₂ + 1, max (max (max d5 dA) (max dM dG)) (max (max dF dC) dE), fun d hd => ?_⟩
  obtain ⟨⟨⟨hd5, hdA⟩, hdM, hdG⟩, ⟨hdF, hdC⟩, hdE⟩ := by simpa only [max_le_iff] using hd
  obtain ⟨hd1, hEm, hZ⟩ := hE d hdE
  obtain ⟨Pm, hPeps, hPCX, hPm⟩ := hgood d hdG
  have hepsle : eps ≤ Pm.eps := hPeps.ge
  have hCX : Pm.CX ≤ CX₀ := hPCX.le
  obtain ⟨hfin, hmult2, hU, hMd, hpj, hL0, hLp, hLp2, hk₀, hfib⟩ :=
    hfacts d hdF Pm hPm hepsle (by rw [hPeps]; exact hepsβ) hCX
  have hT : Pm.T = Real.log d := hPm.1
  have hdpos : 0 < d := hd1
  have hdR : (0 : ℝ) < d := by exact_mod_cast hdpos
  -- (4.4) at every fibre `(j, I)` ((5.4), Proposition 5.3, Proposition 6.1)
  have hL3 : ∀ (j : Fin Pm.c.n) (I : Finset (Fin Pm.c.n)), j ∈ I →
      SPX.Hfib (Pm.c.p j) (Pm.c.k j) (Pm.u (I.erase j)) (Pm.u I) (Pm.fpar j I) Finset.univ true = 0 ∧
      ∀ 𝓛 e, SPX.rhs9 (Pm.c.p j) (Pm.c.k j) (Pm.u (I.erase j)) (Pm.u I) (Pm.fpar j I)
          (Pm.beta I.card) Cerr 𝓛 e ≤
        SPX.Hfib (Pm.c.p j) (Pm.c.k j) (Pm.u (I.erase j)) (Pm.u I) (Pm.fpar j I) 𝓛 e := by
    intro j I hj
    obtain ⟨c1, c2, c3⟩ := hfib j I hj
    exact hlem3 (Pm.c.p j) (Pm.c.k j) (hpj j).1 (hpj j).2.1 (hk₀ j) (hpj j).2.2 _ _ _ _ (hU _)
      (Finset.card_pos.mpr ⟨j, hj⟩) hL0 (hLp j) (hLp2 j) c1 c2 c3
  -- the lattice `Γ₀`
  obtain ⟨⟨hdisc, hlat⟩, -, hrat, hcov, hsecf⟩ :=
    Pm.Gamma0_props d hfin hdpos hU (fun j I hj => (hL3 j I hj).1)
  -- (7.3) for every prefix (Proposition 7.2)
  have hH5 : ∀ (b : ℕ) (hb : b ≤ Pm.c.n), 1 ≤ b → ∀ S : Finset (Pm.c.pre b hb).Comp,
      ((Pm.c.pre b hb).dS (Pm.multPre b hb) S : ℝ) *
          Real.log (Pm.Cb b hb / (Pm.c.pre b hb).dS (Pm.multPre b hb) S) +
        c₀ * Pm.L / Pm.Q * min ((Pm.c.pre b hb).dS (Pm.multPre b hb) S : ℝ)
          (Pm.Cb b hb - (Pm.c.pre b hb).dS (Pm.multPre b hb) S) ≤
      (Pm.c.pre b hb).fiberSum (Pm.HsX b hb) S := by
    intro b hb hb1
    refine hlem5 d hd5 Pm hPm hepsle hCX (by rw [hPeps]; exact hepsC) b hb hb1 (Pm.HsX b hb) ?_
    intro j I 𝓛 e hj
    have hj' : Fin.castLE hb j ∈ I.map (Fin.castLEEmb hb) := Finset.mem_map_of_mem _ hj
    have h := (hL3 (Fin.castLE hb j) (I.map (Fin.castLEEmb hb)) hj').2 𝓛 e
    have hc : (I.map (Fin.castLEEmb hb)).card = I.card := Finset.card_map _
    rw [hc] at h
    have herase : (I.map (Fin.castLEEmb hb)).erase (Fin.castLE hb j) =
        (I.erase j).map (Fin.castLEEmb hb) := by
      convert (Finset.map_erase (Fin.castLEEmb hb) I j).symm using 1 <;> rfl
    rw [herase] at h
    exact h
  -- (1.1), (2.2): the proper supports
  have hasyd := hasy d hdA Pm hPm hepsle hCX hfin hU
    (fun b hb S => (Pm.c.pre b hb).fiberSum (Pm.HsX b hb) S) hH5
  have hprop : ∑ S ∈ Finset.univ.filter (fun S : Finset Pm.c.Comp => S.Nonempty ∧ S ≠ Finset.univ),
      vball (Pm.c.dS Pm.mult S) / Pm.c.secCovol Pm.mult (Pm.Gamma0 d) S ≤
        1 / (8 * (finrank ℝ (Pm.c.V Pm.mult) : ℝ) ^ 2) := by
    rw [hfin]
    refine le_trans (le_of_eq ?_) hasyd
    refine Finset.sum_congr rfl (fun S hS => ?_)
    rw [Finset.mem_filter] at hS
    rw [hsecf S hS.2.1]
  have havg := Pm.c.avgHyp_of_rat Pm.mult hmult2 (Pm.Gamma0 d) hrat (by rw [hcov, hfin]) hprop
  -- deformations and free orbits
  obtain ⟨m, H, hHdef, hHcomm, hm⟩ := Pm.c.deform_exists Pm.mult (hmult2 _)
  obtain ⟨hf1, hf2, hf3⟩ := Pm.c.full_props Pm.mult
  have hcardG : (Fintype.card (Multiplicative Pm.c.Grp) : ℝ) = Pm.c.M := by
    exact_mod_cast MainXAux.card_Grp Pm.c
  have hMpos : (0 : ℝ) < Pm.c.M := by
    rw [← hcardG]
    exact_mod_cast Fintype.card_pos
  -- §8: the final count
  have hprod : (d : ℝ) ^ 3 * Real.exp (-(MainXAux.expo C₂ (Real.log d))) ≤
      (Pm.mult Pm.c.allTriv : ℝ) ^ 2 * Pm.c.M := by
    have h := hfinal d hdC Pm hPm hepsle hCX
    have hH : Pm.H = Real.log (Real.log d) := by rw [PX.H, hT]
    rw [hH, hT] at h
    convert h using 3
    unfold MainXAux.expo MainXAux.Xi
    ring
  have hm' : (d : ℝ) ^ ((19 : ℝ) / 10) ≤ m := m_bound hdR hMd hprod hm hEm
  have hmpos : (0 : ℝ) < m := lt_of_lt_of_le (Real.rpow_pos_of_pos hdR _) hm'
  -- the ellipsoid machine
  obtain ⟨L, ⟨hLd, hLl⟩, hLsep, hLcov⟩ := hmach (V := Pm.c.V Pm.mult) (by rw [hfin]; exact hdM)
    (Multiplicative Pm.c.Grp) (Pm.c.actV Pm.mult) H hHdef hHcomm (by rw [hfin]; exact hm')
    (by rw [hfin, hcardG]; exact hMd) (Pm.c.full Pm.mult) hf1 hf2 hf3 havg
  -- transport to `ℝ^d` and the final estimate
  obtain ⟨P, hcovP⟩ := exists_packing_of_lattice hfin L hLsep
  refine le_trans ?_ (le_ciSup (latticeDensity_bddAbove d) P)
  unfold LatticePacking.density
  rw [hcovP, volume_ball_half_toReal d hdpos]
  rw [hfin, hcardG] at hLcov
  have hexp : -Cstar * Real.log d ^ ((2 : ℝ) / 3) * Real.log (Real.log d) ^ ((1 : ℝ) / 3) *
        (1 - 76 / 273 * Real.log (Real.log (Real.log d)) / Real.log (Real.log d) +
          32 / 91 * Real.log (Real.log (Real.log (Real.log d))) / Real.log (Real.log d) +
          (C₂ + 1) / Real.log (Real.log d)) =
      -(MainXAux.expo C₂ (Real.log d) + Cstar * Real.log d ^ ((2 : ℝ) / 3) *
        Real.log (Real.log d) ^ ((1 : ℝ) / 3) * (1 / Real.log (Real.log d))) := by
    unfold MainXAux.expo MainXAux.Xi
    ring
  rw [hexp]
  exact MainXAux.final_estimate_X hZ (vball_pos d) (ZLattice.covolume_pos L volume) hMpos hmpos
    hprod hm hLcov

/-- the clean form: `2^d Δ_d^L ≥ d³ exp(-C_* T^{2/3} H^{1/3})` for all large `d` -/
theorem main_explicit_clean : ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d →
    (2 : ℝ) ^ (-(d : ℝ)) * (d : ℝ) ^ 3 *
      Real.exp (-Cstar * Real.log d ^ ((2 : ℝ) / 3) * Real.log (Real.log d) ^ ((1 : ℝ) / 3)) ≤
      latticeDensity d := by
  obtain ⟨C₂, d₀, h⟩ := main_explicit
  obtain ⟨d₁, h1⟩ := Filter.eventually_atTop.mp (MainXAux.eventually_clean C₂)
  refine ⟨max d₀ d₁, fun d hd => le_trans ?_ (h d (le_of_max_le_left hd))⟩
  obtain ⟨hXi, hab⟩ := h1 d (le_of_max_le_right hd)
  unfold MainXAux.Xi at hXi
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
  have := mul_le_mul_of_nonneg_left hXi (mul_nonneg MainXAux.Cstar_pos.le hab)
  nlinarith

end X
end SpherePack
