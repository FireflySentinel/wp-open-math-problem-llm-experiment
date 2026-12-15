import SpherePack.LatX
import SpherePack.EntXSz
import SpherePack.EntXHyp2
import SpherePack.EntXBlk
import SpherePack.RecXHyp

/-!
# The section inequality (7.3) of Proposition 7.2 (via Proposition 4.3)

For every prefix `b` and every set `S` of its indices, the fibre sum of any section functions satisfying (4.4)
(`SPX.rhs9` with the parameters of `(j, I)`) is at least `c(S) log(W/c(S)) + c₀ L Q⁻¹ min(c(S), W - c(S))` (7.3).
-/

open Module Real
noncomputable section
namespace SpherePack
namespace X
namespace PX

theorem lemma5 : ∀ Cerr eps₀ CXmax : ℝ, 0 ≤ Cerr → 0 < eps₀ → ∃ (c₀ : ℝ) (d₀ : ℕ), 0 < c₀ ∧
    ∀ d : ℕ, d₀ ≤ d → ∀ Pm : PX, Pm.Good d → eps₀ ≤ Pm.eps → Pm.CX ≤ CXmax → Pm.eps * Cerr ≤ 1 / 8 → ∀ (b : ℕ) (hb : b ≤ Pm.c.n), 1 ≤ b →
    ∀ Hs : (j : Fin (Pm.c.pre b hb).n) → Finset (Fin (Pm.c.pre b hb).n) →
        Finset (Line ((Pm.c.pre b hb).p j) ((Pm.c.pre b hb).k j)) → Bool → ℝ,
    (∀ j I 𝓛 e, j ∈ I →
      SPX.rhs9 (Pm.c.p (Fin.castLE hb j)) (Pm.c.k (Fin.castLE hb j))
          (Pm.u ((I.erase j).map (Fin.castLEEmb hb))) (Pm.u (I.map (Fin.castLEEmb hb)))
          (Pm.fpar (Fin.castLE hb j) (I.map (Fin.castLEEmb hb))) (Pm.beta I.card) Cerr 𝓛 e ≤
        Hs j I 𝓛 e) →
    ∀ S : Finset (Pm.c.pre b hb).Comp,
      ((Pm.c.pre b hb).dS (Pm.multPre b hb) S : ℝ) *
          Real.log (Pm.Cb b hb / (Pm.c.pre b hb).dS (Pm.multPre b hb) S) +
        c₀ * Pm.L / Pm.Q * min ((Pm.c.pre b hb).dS (Pm.multPre b hb) S : ℝ)
          (Pm.Cb b hb - (Pm.c.pre b hb).dS (Pm.multPre b hb) S) ≤
      (Pm.c.pre b hb).fiberSum Hs S := by
  intro Cerr eps₀ CXmax hC0 he0
  obtain ⟨t₀, ht₀⟩ := Filter.eventually_atTop.1 (EntXAux.ev_reg Cerr eps₀ CXmax)
  obtain ⟨d₁, hd₁⟩ := rechyp_eventually eps₀ CXmax he0
  refine ⟨1 / 64, max (⌈Real.exp (Real.exp (max t₀ 1))⌉₊ + 1) d₁, by norm_num, ?_⟩
  intro d hd Pm hG heps hCX hCe b hb hb1 Hs hHs S
  -- Lemma 7.3
  have hRec : Pm.RecHyp := hd₁ d (le_trans (le_max_right _ _) hd) Pm hG heps hCX
  -- the regime
  have hd' : Real.exp (Real.exp (max t₀ 1)) < d := by
    have h1 := Nat.le_ceil (Real.exp (Real.exp (max t₀ 1)))
    have h2 : ((⌈Real.exp (Real.exp (max t₀ 1))⌉₊ + 1 : ℕ) : ℝ) ≤ d := by
      exact_mod_cast le_trans (le_max_left _ _) hd
    push_cast at h2
    linarith
  have hT : Pm.T = Real.log d := hG.1
  have hT1 : Real.exp (max t₀ 1) < Pm.T := by
    rw [hT, ← Real.log_exp (Real.exp (max t₀ 1))]
    exact Real.log_lt_log (Real.exp_pos _) hd'
  have hT0 : 0 < Pm.T := lt_trans (Real.exp_pos _) hT1
  have hlogT : max t₀ 1 < Real.log Pm.T := by
    rw [← Real.log_exp (max t₀ 1)]
    exact Real.log_lt_log (Real.exp_pos _) hT1
  have hR : EntXAux.Reg Cerr eps₀ CXmax (Real.log Pm.T) :=
    ht₀ _ (le_trans (le_max_left _ _) hlogT.le)
  have hT1' : 1 < Pm.T := by
    have h1 : Real.exp 1 ≤ Real.exp (max t₀ 1) := Real.exp_le_exp.2 (le_max_right _ _)
    have h2 := Real.add_one_le_exp (1 : ℝ)
    linarith
  have B := EntXAux.basic_of_good Pm d hG hCX hT1' hR
  have hS := EntXAux.sz_of B hR
  have hC64 := EntXAux.s_L4 B hR
  have hB := EntXAux.blkhyp hRec hS (Pm.c.pre b hb) (Fin.castLEEmb hb) (fun _ => rfl) (fun _ => rfl)
    Cerr hC0 hC64 hCe
  -- (4.4) in the abstract form
  have hHs' : ∀ j I 𝓛 e, j ∈ I →
      EntXAux.Rfib (Pm.c.pre b hb) (fun I => (Pm.u (I.map (Fin.castLEEmb hb)) : ℝ))
        (fun l j => Pm.z l (Fin.castLEEmb hb j)) Pm.delta Pm.beta Pm.L Cerr j I 𝓛 e ≤ Hs j I 𝓛 e := by
    intro j I 𝓛 e hj
    refine le_trans (le_of_eq ?_) (hHs j I 𝓛 e hj)
    have hc : (Finset.map (Fin.castLEEmb hb) I).card = I.card := Finset.card_map _
    simp only [EntXAux.Rfib, SPX.rhs9, PX.fpar, EntXAux.Aj, hc]
    rfl
  have hblock := EntXAux.block hB Hs hHs' S
  -- dimensions
  have hm : ∀ x, ((Pm.multPre b hb x : ℕ) : ℝ) =
      (fun I : Finset (Fin (Pm.c.pre b hb).n) => (Pm.u (I.map (Fin.castLEEmb hb)) : ℝ))
        (EntAux.St.trivS x) := fun _ => rfl
  have hdS := EntXAux.dS_eq (Pm.c.pre b hb)
    (fun I : Finset (Fin (Pm.c.pre b hb).n) => (Pm.u (I.map (Fin.castLEEmb hb)) : ℝ)) (Pm.multPre b hb) hm S
  have hCb : (Pm.Cb b hb : ℝ) = ∑ I ∈ (Finset.univ : Finset (Fin (Pm.c.pre b hb).n)).powerset,
      EntXAux.wI (Pm.c.pre b hb) (fun I : Finset (Fin (Pm.c.pre b hb).n) => (Pm.u (I.map (Fin.castLEEmb hb)) : ℝ)) I := by
    unfold PX.Cb
    rw [EntXAux.dS_eq (Pm.c.pre b hb)
    (fun I : Finset (Fin (Pm.c.pre b hb).n) => (Pm.u (I.map (Fin.castLEEmb hb)) : ℝ)) (Pm.multPre b hb) hm Finset.univ]
    refine Finset.sum_congr rfl (fun I _ => ?_)
    have h1 : EntAux.St.θ (EntXAux.LnC (Pm.c.pre b hb)) Finset.univ I = 1 := by
      unfold EntAux.St.θ
      have e : EntAux.St.ind (Ln := EntXAux.LnC (Pm.c.pre b hb)) Finset.univ = fun _ => 1 := by
        funext x; simp [EntAux.St.ind]
      rw [e, EntAux.St.EI_const]
    rw [h1, mul_one]
  rw [hdS, hCb]
  exact hblock

end PX
end X
end SpherePack
