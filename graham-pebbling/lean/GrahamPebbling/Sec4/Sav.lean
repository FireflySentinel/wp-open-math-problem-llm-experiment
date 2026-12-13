module

public import Mathlib
public import GrahamPebbling.Sec4.Interface

@[expose] public section

/-!
# §4.1: additive savings

`Sav G x g Lv c k σ`: the helpers `c`, together with `k·2^Lv - σ` stones on the source `x`, put `k`
stones on the gate vertex `g`.  `Grp … c m v`: the `m` helpers `c` give such a supply with
`k ≤ m` and `σ - m ≥ v`.  Both are additive.
-/

namespace Sec4

open Finset

section generic

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {x g : V} {Lv : ℕ}

def Sav (G : SimpleGraph V) (x g : V) (Lv : ℕ) (c : V → ℕ) (k σ : ℕ) : Prop :=
  σ ≤ k * 2 ^ Lv ∧ CanGet G (c + Pi.single x (k * 2 ^ Lv - σ)) g k

theorem Sav.add {c1 c2 : V → ℕ} {k1 k2 σ1 σ2 : ℕ} (h1 : Sav G x g Lv c1 k1 σ1)
    (h2 : Sav G x g Lv c2 k2 σ2) : Sav G x g Lv (c1 + c2) (k1 + k2) (σ1 + σ2) := by
  obtain ⟨hs1, hc1⟩ := h1
  obtain ⟨hs2, hc2⟩ := h2
  refine ⟨by rw [add_mul]; omega, ?_⟩
  have e1 : (k1 + k2) * 2 ^ Lv - (σ1 + σ2) = (k1 * 2 ^ Lv - σ1) + (k2 * 2 ^ Lv - σ2) := by
    rw [add_mul]; omega
  have e : c1 + c2 + Pi.single x ((k1 + k2) * 2 ^ Lv - (σ1 + σ2)) =
      (c1 + Pi.single x (k1 * 2 ^ Lv - σ1)) + (c2 + Pi.single x (k2 * 2 ^ Lv - σ2)) := by
    rw [e1, Pi.single_add]; abel
  rw [e]; exact hc1.add hc2

theorem Sav.mono {c c' : V → ℕ} {k σ σ' : ℕ} (h : Sav G x g Lv c k σ) (hc : c ≤ c')
    (hσ : σ' ≤ σ) : Sav G x g Lv c' k σ' := by
  obtain ⟨hs, hcg⟩ := h
  refine ⟨le_trans hσ hs, hcg.mono ?_ le_rfl⟩
  intro u
  simp only [Pi.add_apply]
  have h1 : c u ≤ c' u := hc u
  have h2 : (Pi.single x (k * 2 ^ Lv - σ) : V → ℕ) u ≤ (Pi.single x (k * 2 ^ Lv - σ') : V → ℕ) u := by
    by_cases hu : u = x
    · subst hu; simp; omega
    · simp [hu]
  omega

theorem Sav.zero (c : V → ℕ) : Sav G x g Lv c 0 0 := ⟨by simp, CanGet.zero _ _⟩

def Grp (G : SimpleGraph V) (x g : V) (Lv : ℕ) (c : V → ℕ) (m : ℕ) (v : ℤ) : Prop :=
  ∃ k σ, k ≤ m ∧ Sav G x g Lv c k σ ∧ v ≤ (σ : ℤ) - m

theorem Grp.add {c1 c2 : V → ℕ} {m1 m2 : ℕ} {v1 v2 : ℤ} (h1 : Grp G x g Lv c1 m1 v1)
    (h2 : Grp G x g Lv c2 m2 v2) : Grp G x g Lv (c1 + c2) (m1 + m2) (v1 + v2) := by
  obtain ⟨k1, σ1, hk1, hs1, hv1⟩ := h1
  obtain ⟨k2, σ2, hk2, hs2, hv2⟩ := h2
  refine ⟨k1 + k2, σ1 + σ2, by omega, hs1.add hs2, ?_⟩
  push_cast; linarith

theorem Grp.unused (c : V → ℕ) (m : ℕ) : Grp G x g Lv c m (-(m : ℤ)) :=
  ⟨0, 0, Nat.zero_le _, Sav.zero c, by simp⟩

theorem Grp.zero (c : V → ℕ) : Grp G x g Lv c 0 0 := by
  simpa using (Grp.unused (G := G) (x := x) (g := g) (Lv := Lv) c 0)

theorem Grp.mono_v {c : V → ℕ} {m : ℕ} {v v' : ℤ} (h : Grp G x g Lv c m v) (hv : v' ≤ v) :
    Grp G x g Lv c m v' := by
  obtain ⟨k, σ, hk, hs, hv0⟩ := h
  exact ⟨k, σ, hk, hs, le_trans hv hv0⟩

theorem Grp.mono_c {c c' : V → ℕ} {m : ℕ} {v : ℤ} (h : Grp G x g Lv c m v) (hc : c ≤ c') :
    Grp G x g Lv c' m v := by
  obtain ⟨k, σ, hk, hs, hv0⟩ := h
  exact ⟨k, σ, hk, hs.mono hc le_rfl, hv0⟩

theorem Grp.congr {c c' : V → ℕ} {m m' : ℕ} {v v' : ℤ} (h : Grp G x g Lv c m v) (hc : c = c')
    (hm : m = m') (hv : v' = v) : Grp G x g Lv c' m' v' := by
  subst hc hm hv; exact h

/-- `m'` extra helpers that are not used cost `m'` -/
theorem Grp.extra {c c' : V → ℕ} {m m' : ℕ} {v : ℤ} (h : Grp G x g Lv c m v) :
    Grp G x g Lv (c + c') (m + m') (v - m') := by
  have := h.add (Grp.unused (G := G) (x := x) (g := g) (Lv := Lv) c' m')
  exact this.mono_v (by linarith)

theorem Grp.of_sav {c : V → ℕ} {k σ m : ℕ} (h : Sav G x g Lv c k σ) (hk : k ≤ m) :
    Grp G x g Lv c m ((σ : ℤ) - m) := ⟨k, σ, hk, h, le_rfl⟩

theorem Grp.sum {ι : Type*} (s : Finset ι) (c : ι → V → ℕ) (m : ι → ℕ) (v : ι → ℤ)
    (h : ∀ i ∈ s, Grp G x g Lv (c i) (m i) (v i)) :
    Grp G x g Lv (∑ i ∈ s, c i) (∑ i ∈ s, m i) (∑ i ∈ s, v i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Grp.zero (G := G) (x := x) (g := g) (Lv := Lv) 0
  | insert a s ha ih =>
    rw [sum_insert ha, sum_insert ha, sum_insert ha]
    exact (h a (mem_insert_self a s)).add (ih fun i hi => h i (mem_insert_of_mem hi))

theorem Grp.nsmul {c : V → ℕ} {m : ℕ} {v : ℤ} (h : Grp G x g Lv c m v) (k : ℕ) :
    Grp G x g Lv (k • c) (k * m) (k * v) := by
  induction k with
  | zero => simpa using Grp.zero (G := G) (x := x) (g := g) (Lv := Lv) 0
  | succ k ih =>
    have := ih.add h
    refine this.congr ?_ ?_ ?_
    · rw [succ_nsmul]
    · ring
    · push_cast; ring

/-- with `2^j` stones per supply one can place a pebble `a` at distance `i` -/
theorem canGet_mid {a b : V} {i j : ℕ} (hij : i ≤ j) (hxa : WL G x a i) (hab : WL G a b (j - i)) :
    CanGet G (Pi.single a 1 + Pi.single x (2 ^ j - 2 ^ i)) b 1 := by
  have hpow : 2 ^ j = 2 ^ i * 2 ^ (j - i) := by rw [← pow_add, Nat.add_sub_cancel' hij]
  have hpos : 1 ≤ 2 ^ (j - i) := Nat.one_le_two_pow
  have e : 2 ^ j - 2 ^ i = 2 ^ i * (2 ^ (j - i) - 1) := by
    rw [hpow, Nat.mul_sub, mul_one]
  have h1 : CanGet G (Pi.single x (2 ^ j - 2 ^ i)) a (2 ^ (j - i) - 1) := by
    rw [e]; exact CanGet.wl hxa (CanGet.single x _)
  have h2 := (CanGet.single (G := G) a 1).add h1
  have h3 : CanGet G (Pi.single a 1 + Pi.single x (2 ^ j - 2 ^ i)) a (2 ^ (j - i) * 1) :=
    h2.le (by omega)
  exact CanGet.wl hab h3

/-- a supply that reaches a vertex `w` with `j ≤ Lv` (`x` to `w` in `j` steps, `w` to `g` in
`Lv - j` steps) using `u` source stones saves `2^j - u` -/
theorem sav_fwd {w : V} {j u : ℕ} {c : V → ℕ} (hj : j ≤ Lv) (hxw : WL G x w j)
    (hwg : WL G w g (Lv - j)) (hu : u ≤ 2 ^ j) (h : CanGet G (c + Pi.single x u) w 1) :
    Sav G x g Lv c 1 (2 ^ j - u) := by
  have hjL : 2 ^ j ≤ 2 ^ Lv := Nat.pow_le_pow_right (by norm_num) hj
  refine ⟨by omega, ?_⟩
  have e1 : 1 * 2 ^ Lv - (2 ^ j - u) = u + (2 ^ Lv - 2 ^ j) := by omega
  have e : c + Pi.single x (1 * 2 ^ Lv - (2 ^ j - u)) =
      (c + Pi.single x u) + Pi.single x (2 ^ Lv - 2 ^ j) := by
    rw [e1, Pi.single_add, add_assoc]
  rw [e]
  refine CanGet.chain h ?_
  exact canGet_mid hj hxw hwg

theorem CanGet.horiz {A : V → ℕ} {a b : V} (h : CanGet G A a 2) (hab : a = b ∨ G.Adj a b) :
    CanGet G A b 1 := by
  rcases hab with rfl | hab
  · exact h.le (by norm_num)
  · exact CanGet.step (by simpa using h) hab

/-- the final supply: `2^(Dv-Lv)` stones on `g`, then along the gate line to `s` -/
theorem final_reach {s : V} {Dv : ℕ} (hLD : Lv ≤ Dv) (hxg : WL G x g Lv)
    (hgs : WL G g s (Dv - Lv)) {c : V → ℕ} {M : ℕ} (hM : M ≤ 2 ^ (Dv - Lv))
    (h : Grp G x g Lv c M 0) : CanGet G (c + Pi.single x (2 ^ Dv - M)) s 1 := by
  obtain ⟨k, σ, hk, hs, hv⟩ := h
  have hσ : M ≤ σ := by exact_mod_cast (by linarith : (M : ℤ) ≤ σ)
  have base : ∀ K : ℕ, Sav G x g Lv 0 K 0 := by
    intro K
    refine ⟨Nat.zero_le _, ?_⟩
    have := CanGet.wl (k := K) hxg (CanGet.single (G := G) x (2 ^ Lv * K))
    simpa [mul_comm] using this
  have hs2 := hs.add (base (2 ^ (Dv - Lv) - k))
  rw [add_zero, add_zero, Nat.add_sub_cancel' (by omega)] at hs2
  obtain ⟨hs2a, hs2b⟩ := hs2
  have hpow : 2 ^ (Dv - Lv) * 2 ^ Lv = 2 ^ Dv := by rw [← pow_add, Nat.sub_add_cancel hLD]
  rw [hpow] at hs2b
  have h3 : CanGet G (c + Pi.single x (2 ^ Dv - M)) g (2 ^ (Dv - Lv) * 1) := by
    refine hs2b.mono ?_ (by omega)
    intro u
    simp only [Pi.add_apply]
    by_cases hu : u = x
    · subst hu; simp; omega
    · simp [hu]
  exact CanGet.wl hgs h3

end generic

/-! ## Walks in `H` -/

theorem LL_ge : 4 ≤ LL := by rw [LL_def, nn_def, yy_def]; norm_num
theorem LL_le_DD : LL ≤ DD := by rw [DD_def]; omega

namespace HFacts

variable (F : HFacts)

theorem line_wl (ℓ : ℕ → F.V) (hℓ : ∀ j, 2 ≤ j → j + 2 ≤ LL → F.G.Adj (ℓ j) (ℓ (j + 1))) :
    ∀ d i, 2 ≤ i → i + d + 1 ≤ LL → WL F.G (ℓ i) (ℓ (i + d)) d := by
  intro d
  induction d with
  | zero => intro i _ _; exact WL.refl _
  | succ d ih =>
    intro i hi hid
    exact (ih i hi (by omega)).trans (WL.adj (hℓ (i + d) (by omega) (by omega)))

theorem line_wl' (ℓ : ℕ → F.V) (hℓ : ∀ j, 2 ≤ j → j + 2 ≤ LL → F.G.Adj (ℓ j) (ℓ (j + 1)))
    {i j : ℕ} (hi : 2 ≤ i) (hij : i ≤ j) (hj : j + 1 ≤ LL) : WL F.G (ℓ i) (ℓ j) (j - i) := by
  have := F.line_wl ℓ hℓ (j - i) i hi (by omega)
  rwa [Nat.add_sub_cancel' hij] at this

/-- `w` lies on a forward `x`–`g` path at level `j` -/
def Fwd (g : F.V) (j : ℕ) (w : F.V) : Prop :=
  j ≤ LL ∧ WL F.G F.x w j ∧ WL F.G w g (LL - j)

theorem sav (F : HFacts) {g w : F.V} {j u : ℕ} {c : F.V → ℕ} (hf : F.Fwd g j w) (hu : u ≤ 2 ^ j)
    (h : CanGet F.G (c + Pi.single F.x u) w 1) : Sav F.G F.x g LL c 1 (2 ^ j - u) :=
  sav_fwd hf.1 hf.2.1 hf.2.2 hu h

theorem wl_x_uP (p : Fin nn) {j : ℕ} (hj : 2 ≤ j) (hjL : j + 1 ≤ LL) : WL F.G F.x (F.uP p j) j := by
  have h1 := (WL.adj (F.adj_xP p)).trans (WL.adj (F.adj_PuP p))
  have h2 := F.line_wl' (F.uP p) (F.adj_uP p) (le_refl 2) hj hjL
  exact (h1.trans h2).cast (by omega)

theorem wl_x_uZ (v : Fin zz) {j : ℕ} (hj : 2 ≤ j) (hjL : j + 1 ≤ LL) : WL F.G F.x (F.uZ v j) j := by
  have h1 := (WL.adj (F.adj_xZ v)).trans (WL.adj (F.adj_ZuZ v))
  have h2 := F.line_wl' (F.uZ v) (F.adj_uZ v) (le_refl 2) hj hjL
  exact (h1.trans h2).cast (by omega)

theorem wl_x_kk (q : Fin yy) (p : Fin nn) {j : ℕ} (hj : 2 ≤ j) (hjL : j + 1 ≤ LL) :
    WL F.G F.x (F.kk q p j) j := by
  have h1 := (WL.adj (F.adj_xR q)).trans (WL.adj (F.adj_Rk q p))
  have h2 := F.line_wl' (F.kk q p) (F.adj_kk q p) (le_refl 2) hj hjL
  exact (h1.trans h2).cast (by omega)

section gate

variable {A : Finset (Fin nn)} {I : Finset (Fin yy)} {B : Finset (Fin zz)}

theorem wl_uP_g (hv : ValidGate A I B) {p : Fin nn} (hp : p ∈ A) {j : ℕ} (hj : 2 ≤ j)
    (hjL : j + 1 ≤ LL) : WL F.G (F.uP p j) (F.gv A I B) (LL - j) := by
  have h1 := F.line_wl' (F.uP p) (F.adj_uP p) hj (show j ≤ LL - 1 by omega) (by omega)
  exact (h1.trans (WL.adj (F.adj_gP A I B hv p hp))).cast (by omega)

theorem wl_uZ_g (hv : ValidGate A I B) {v : Fin zz} (hp : v ∈ B) {j : ℕ} (hj : 2 ≤ j)
    (hjL : j + 1 ≤ LL) : WL F.G (F.uZ v j) (F.gv A I B) (LL - j) := by
  have h1 := F.line_wl' (F.uZ v) (F.adj_uZ v) hj (show j ≤ LL - 1 by omega) (by omega)
  exact (h1.trans (WL.adj (F.adj_gZ A I B hv v hp))).cast (by omega)

theorem wl_kk_g (hv : ValidGate A I B) {q : Fin yy} {p : Fin nn} (hq : q ∈ I) (hp : p ∈ A)
    {j : ℕ} (hj : 2 ≤ j) (hjL : j + 1 ≤ LL) : WL F.G (F.kk q p j) (F.gv A I B) (LL - j) := by
  have h1 := F.line_wl' (F.kk q p) (F.adj_kk q p) hj (show j ≤ LL - 1 by omega) (by omega)
  exact (h1.trans (WL.adj (F.adj_gk A I B hv q hq p hp))).cast (by omega)

theorem fwd_uP (hv : ValidGate A I B) {p : Fin nn} (hp : p ∈ A) {j : ℕ} (hj : 2 ≤ j)
    (hjL : j + 1 ≤ LL) : F.Fwd (F.gv A I B) j (F.uP p j) :=
  ⟨by omega, F.wl_x_uP p hj hjL, F.wl_uP_g hv hp hj hjL⟩

theorem fwd_uZ (hv : ValidGate A I B) {v : Fin zz} (hp : v ∈ B) {j : ℕ} (hj : 2 ≤ j)
    (hjL : j + 1 ≤ LL) : F.Fwd (F.gv A I B) j (F.uZ v j) :=
  ⟨by omega, F.wl_x_uZ v hj hjL, F.wl_uZ_g hv hp hj hjL⟩

theorem fwd_kk (hv : ValidGate A I B) {q : Fin yy} {p : Fin nn} (hq : q ∈ I) (hp : p ∈ A)
    {j : ℕ} (hj : 2 ≤ j) (hjL : j + 1 ≤ LL) : F.Fwd (F.gv A I B) j (F.kk q p j) :=
  ⟨by omega, F.wl_x_kk q p hj hjL, F.wl_kk_g hv hq hp hj hjL⟩

theorem fwd_star (hv : ValidGate A I B) {j : ℕ} (hj : 2 ≤ j) (hjL : j + 1 ≤ LL) :
    F.Fwd (F.gv A I B) j (F.uP pstar j) := F.fwd_uP hv hv.1 hj hjL

theorem fwd_vP (hv : ValidGate A I B) {p : Fin nn} (hp : p ∈ A) :
    F.Fwd (F.gv A I B) 1 (F.vP p) := by
  have hL := LL_ge
  refine ⟨by omega, WL.adj (F.adj_xP p), ?_⟩
  exact ((WL.adj (F.adj_PuP p)).trans (F.wl_uP_g hv hp (le_refl 2) (by omega))).cast (by omega)

theorem fwd_vZ (hv : ValidGate A I B) {v : Fin zz} (hp : v ∈ B) :
    F.Fwd (F.gv A I B) 1 (F.vZ v) := by
  have hL := LL_ge
  refine ⟨by omega, WL.adj (F.adj_xZ v), ?_⟩
  exact ((WL.adj (F.adj_ZuZ v)).trans (F.wl_uZ_g hv hp (le_refl 2) (by omega))).cast (by omega)

theorem fwd_vR (hv : ValidGate A I B) {q : Fin yy} (hq : q ∈ I) :
    F.Fwd (F.gv A I B) 1 (F.vR q) := by
  have hL := LL_ge
  refine ⟨by omega, WL.adj (F.adj_xR q), ?_⟩
  exact ((WL.adj (F.adj_Rk q pstar)).trans
    (F.wl_kk_g hv hq hv.1 (le_refl 2) (by omega))).cast (by omega)

theorem fwd_vPstar (hv : ValidGate A I B) : F.Fwd (F.gv A I B) 1 (F.vP pstar) := F.fwd_vP hv hv.1

theorem wl_x_g (hv : ValidGate A I B) : WL F.G F.x (F.gv A I B) LL := by
  have h := (F.fwd_vPstar hv)
  exact (h.2.1.trans h.2.2).cast (by have := LL_ge; omega)

end gate

end HFacts

end Sec4
