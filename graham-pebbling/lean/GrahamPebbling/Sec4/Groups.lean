module

public import Mathlib
public import GrahamPebbling.Sec4.Sav

@[expose] public section

/-!
# §4.1: the individual groups of helpers and their savings
-/

namespace Sec4

open Finset

section ms

variable {V : Type*} [DecidableEq V]

/-- stones on a line at the levels listed in `S` -/
def msCfg (ℓ : ℕ → V) (S : Multiset ℕ) : V → ℕ := (S.map fun j => (Pi.single (ℓ j) 1 : V → ℕ)).sum

/-- stones on a line, `f j` of them on level `j` -/
def lineCfg (ℓ : ℕ → V) (f : ℕ → ℕ) : V → ℕ := ∑ j ∈ range LL, Pi.single (ℓ j) (f j)

def lineMs (f : ℕ → ℕ) : Multiset ℕ := (range LL).val.bind fun j => Multiset.replicate (f j) j

theorem lineCfg_eq (ℓ : ℕ → V) (f : ℕ → ℕ) : lineCfg ℓ f = msCfg ℓ (lineMs f) := by
  unfold lineCfg msCfg lineMs
  rw [Multiset.map_bind, Multiset.sum_bind, Finset.sum_eq_multiset_sum]
  congr 1
  apply Multiset.map_congr rfl
  intro j _
  rw [Multiset.map_replicate, Multiset.sum_replicate]
  funext u
  simp only [Pi.smul_apply, smul_eq_mul]
  by_cases hu : u = ℓ j
  · subst hu; simp
  · simp [hu]

theorem lineMs_card (f : ℕ → ℕ) : (lineMs f).card = ∑ j ∈ range LL, f j := by
  unfold lineMs
  rw [Multiset.card_bind, Finset.sum_eq_multiset_sum]
  simp

theorem mem_lineMs {f : ℕ → ℕ} {j : ℕ} (h : j ∈ lineMs f) : f j ≠ 0 := by
  unfold lineMs at h
  rw [Multiset.mem_bind] at h
  obtain ⟨i, _, hi⟩ := h
  rw [Multiset.mem_replicate] at hi
  obtain ⟨h1, rfl⟩ := hi
  exact h1

end ms

namespace HFacts

variable (F : HFacts) {A : Finset (Fin nn)} {I : Finset (Fin yy)} {B : Finset (Fin zz)}

/-- shorthand for savings towards the gate `(A, I, B)` -/
abbrev GrpG (F : HFacts) (A : Finset (Fin nn)) (I : Finset (Fin yy)) (B : Finset (Fin zz))
    (c : F.V → ℕ) (m : ℕ) (v : ℤ) : Prop :=
  Grp F.G F.x (F.gv A I B) LL c m v

theorem four_le_pow {a : ℕ} (ha : 2 ≤ a) : (4 : ℕ) ≤ 2 ^ a :=
  calc (4 : ℕ) = 2 ^ 2 := by norm_num
    _ ≤ 2 ^ a := Nat.pow_le_pow_right (by norm_num) ha

/-- a "line": the facts used about the vertical lines `u_p, u_v, k_{qp}` -/
structure IsLine (ℓ : ℕ → F.V) : Prop where
  hx : ∀ j, 2 ≤ j → j + 1 ≤ LL → WL F.G F.x (ℓ j) j
  hl : ∀ j, 2 ≤ j → j + 2 ≤ LL → F.G.Adj (ℓ j) (ℓ (j + 1))
  hh : ∀ j, 2 ≤ j → j + 1 ≤ LL → ℓ j = F.uP pstar j ∨ F.G.Adj (ℓ j) (F.uP pstar j)

theorem isLine_uP (p : Fin nn) : F.IsLine (F.uP p) where
  hx j hj hjL := F.wl_x_uP p hj hjL
  hl := F.adj_uP p
  hh j hj hjL := by
    by_cases hp : p = pstar
    · exact Or.inl (by rw [hp])
    · exact Or.inr (F.adj_uP_h p j hp hj hjL)

theorem isLine_uZ (v : Fin zz) : F.IsLine (F.uZ v) where
  hx j hj hjL := F.wl_x_uZ v hj hjL
  hl := F.adj_uZ v
  hh j hj hjL := Or.inr (F.adj_uZ_h v j hj hjL)

theorem isLine_kk (q : Fin yy) (p : Fin nn) : F.IsLine (F.kk q p) where
  hx j hj hjL := F.wl_x_kk q p hj hjL
  hl := F.adj_kk q p
  hh j hj hjL := Or.inr (F.adj_kk_h q p j hj hjL)

/-- two helpers on one line: bring the lower one up and send one across to `u_{p*}` -/
theorem pair_line (hv : ValidGate A I B) {ℓ : ℕ → F.V} (hℓ : F.IsLine ℓ) {a b : ℕ}
    (ha : 2 ≤ a ∧ a + 1 ≤ LL) (hb : 2 ≤ b ∧ b + 1 ≤ LL) :
    F.GrpG A I B (Pi.single (ℓ a) 1 + Pi.single (ℓ b) 1) 2 0 := by
  wlog hab : a ≤ b generalizing a b
  · have := this hb ha (by omega)
    rwa [add_comm] at this
  have hm := canGet_mid hab (hℓ.hx a ha.1 ha.2) (F.line_wl' ℓ hℓ.hl ha.1 hab hb.2)
  have h2 := hm.add (CanGet.single (G := F.G) (ℓ b) 1)
  have h3 := h2.horiz (hℓ.hh b hb.1 hb.2)
  have hpa : 2 ^ a ≤ 2 ^ b := Nat.pow_le_pow_right (by norm_num) hab
  have h4 := four_le_pow ha.1
  have hs := F.sav (c := Pi.single (ℓ a) 1 + Pi.single (ℓ b) 1) (F.fwd_star hv hb.1 hb.2)
    (u := 2 ^ b - 2 ^ a) (by omega) (by
      have e : (Pi.single (ℓ a) 1 : F.V → ℕ) + Pi.single (ℓ b) 1 + Pi.single F.x (2 ^ b - 2 ^ a) =
          (Pi.single (ℓ a) 1 : F.V → ℕ) + Pi.single F.x (2 ^ b - 2 ^ a) + Pi.single (ℓ b) 1 := by
        abel
      rw [e]; exact h3)
  refine (Grp.of_sav hs (by norm_num)).mono_v ?_
  have e2 : 2 ^ b - (2 ^ b - 2 ^ a) = 2 ^ a := by omega
  rw [e2]
  have : (4 : ℤ) ≤ 2 ^ a := by exact_mod_cast h4
  push_cast; linarith

theorem pairs_ms (hv : ValidGate A I B) {ℓ : ℕ → F.V} (hℓ : F.IsLine ℓ) :
    ∀ S : Multiset ℕ, (∀ j ∈ S, 2 ≤ j ∧ j + 1 ≤ LL) →
      ∃ S' S0 : Multiset ℕ, S = S' + S0 ∧ S0.card = S.card % 2 ∧
        F.GrpG A I B (msCfg ℓ S') S'.card 0 := by
  suffices H : ∀ N (S : Multiset ℕ), S.card = N → (∀ j ∈ S, 2 ≤ j ∧ j + 1 ≤ LL) →
      ∃ S' S0 : Multiset ℕ, S = S' + S0 ∧ S0.card = S.card % 2 ∧
        F.GrpG A I B (msCfg ℓ S') S'.card 0 by
    intro S hS; exact H _ S rfl hS
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro S hN hS
    by_cases h2 : N < 2
    · refine ⟨0, S, by simp, by omega, ?_⟩
      simpa [msCfg] using Grp.zero (G := F.G) (x := F.x) (g := F.gv A I B) (Lv := LL) 0
    · obtain ⟨a, ha⟩ := Multiset.card_pos_iff_exists_mem.mp (show 0 < S.card by omega)
      obtain ⟨S1, rfl⟩ := Multiset.exists_cons_of_mem ha
      have h1 : 0 < S1.card := by simp only [Multiset.card_cons] at hN; omega
      obtain ⟨b, hb⟩ := Multiset.card_pos_iff_exists_mem.mp h1
      obtain ⟨S2, rfl⟩ := Multiset.exists_cons_of_mem hb
      simp only [Multiset.card_cons] at hN
      obtain ⟨S', S0, hS2, hc, hg⟩ :=
        ih S2.card (by omega) S2 rfl (fun j hj => hS j (by simp [hj]))
      refine ⟨a ::ₘ b ::ₘ S', S0, by simp [hS2], by simp only [Multiset.card_cons]; omega, ?_⟩
      have hp := F.pair_line hv hℓ (hS a (by simp)) (hS b (by simp))
      refine (hp.add hg).congr ?_ ?_ ?_
      · simp [msCfg, add_assoc]
      · simp only [Multiset.card_cons]; ring
      · simp

/-- the helpers on one line pair up; at most one (a *mark*) is left, on level `j0` -/
theorem line_pairs (hv : ValidGate A I B) {ℓ : ℕ → F.V} (hℓ : F.IsLine ℓ) (f : ℕ → ℕ)
    (hf : ∀ j, f j ≠ 0 → 2 ≤ j ∧ j + 1 ≤ LL) :
    ∃ (c' : F.V → ℕ) (j0 : ℕ), lineCfg ℓ f = c' + Pi.single (ℓ j0) ((∑ j ∈ range LL, f j) % 2) ∧
      2 ≤ j0 ∧ j0 + 1 ≤ LL ∧
      F.GrpG A I B c' (∑ j ∈ range LL, f j - (∑ j ∈ range LL, f j) % 2) 0 := by
  have hL := LL_ge
  obtain ⟨S', S0, hS, hc, hg⟩ := F.pairs_ms hv hℓ (lineMs f) (fun j hj => hf j (mem_lineMs hj))
  rw [lineMs_card] at hc
  have hcard : (lineMs f).card = S'.card + S0.card := by rw [hS]; simp
  rw [lineMs_card] at hcard
  have hle : S0.card ≤ 1 := by rw [hc]; omega
  rcases Nat.lt_or_ge S0.card 1 with h0 | h1
  · have hS0 : S0 = 0 := Multiset.card_eq_zero.mp (by omega)
    refine ⟨msCfg ℓ S', 2, ?_, le_rfl, by omega, ?_⟩
    · rw [lineCfg_eq, hS, ← hc, hS0]; simp [msCfg]
    · exact hg.congr rfl (by omega) rfl
  · obtain ⟨j0, hj0⟩ := Multiset.card_eq_one.mp (show S0.card = 1 by omega)
    have hmem : j0 ∈ lineMs f := by rw [hS, hj0]; simp
    obtain ⟨hj1, hj2⟩ := hf j0 (mem_lineMs hmem)
    refine ⟨msCfg ℓ S', j0, ?_, hj1, hj2, ?_⟩
    · rw [lineCfg_eq, hS, ← hc, hj0]; simp [msCfg]
    · exact hg.congr rfl (by omega) rfl

/-! ### groups on level 1 -/

theorem grp_P2 (hv : ValidGate A I B) (p : Fin nn) :
    F.GrpG A I B (Pi.single (F.vP p) 2) 2 0 := by
  have h : CanGet F.G (Pi.single (F.vP p) 2 + Pi.single F.x 0) (F.vP pstar) 1 := by
    rw [Pi.single_zero, add_zero]
    refine (CanGet.single (G := F.G) (F.vP p) 2).horiz ?_
    by_cases hp : p = pstar
    · exact Or.inl (by rw [hp])
    · exact Or.inr (F.adj_PP p hp)
  have hs := F.sav (F.fwd_vPstar hv) (by norm_num) h
  exact (Grp.of_sav hs (by norm_num)).mono_v (by norm_num)

theorem grp_Z2 (hv : ValidGate A I B) (v : Fin zz) :
    F.GrpG A I B (Pi.single (F.vZ v) 2) 2 0 := by
  have h : CanGet F.G (Pi.single (F.vZ v) 2 + Pi.single F.x 0) (F.vP pstar) 1 := by
    rw [Pi.single_zero, add_zero]
    exact (CanGet.single (G := F.G) (F.vZ v) 2).horiz (Or.inr (F.adj_ZP v))
  have hs := F.sav (F.fwd_vPstar hv) (by norm_num) h
  exact (Grp.of_sav hs (by norm_num)).mono_v (by norm_num)

theorem grp_R4 (hv : ValidGate A I B) (q : Fin yy) :
    F.GrpG A I B (Pi.single (F.vR q) 4) 4 0 := by
  have hL := LL_ge
  have h : CanGet F.G (Pi.single (F.vR q) 4 + Pi.single F.x 0) (F.uP pstar 2) 1 := by
    rw [Pi.single_zero, add_zero]
    have h1 : CanGet F.G (Pi.single (F.vR q) 4) (F.kk q pstar 2) 2 :=
      CanGet.step (k := 2) (CanGet.single (G := F.G) (F.vR q) 4) (F.adj_Rk q pstar)
    exact h1.horiz (Or.inr (F.adj_kk_h q pstar 2 le_rfl (by omega)))
  have hs := F.sav (F.fwd_star hv le_rfl (by omega)) (by norm_num) h
  exact (Grp.of_sav hs (by norm_num)).mono_v (by norm_num)

/-! ### selected single helpers -/

theorem grp_vP1 (hv : ValidGate A I B) {p : Fin nn} (hp : p ∈ A) :
    F.GrpG A I B (Pi.single (F.vP p) 1) 1 1 := by
  have h : CanGet F.G (Pi.single (F.vP p) 1 + Pi.single F.x 0) (F.vP p) 1 := by
    rw [Pi.single_zero, add_zero]; exact CanGet.single _ _
  have hs := F.sav (F.fwd_vP hv hp) (by norm_num) h
  exact (Grp.of_sav hs le_rfl).mono_v (by norm_num)

theorem grp_vZ1 (hv : ValidGate A I B) {v : Fin zz} (hp : v ∈ B) :
    F.GrpG A I B (Pi.single (F.vZ v) 1) 1 1 := by
  have h : CanGet F.G (Pi.single (F.vZ v) 1 + Pi.single F.x 0) (F.vZ v) 1 := by
    rw [Pi.single_zero, add_zero]; exact CanGet.single _ _
  have hs := F.sav (F.fwd_vZ hv hp) (by norm_num) h
  exact (Grp.of_sav hs le_rfl).mono_v (by norm_num)

theorem grp_vR1 (hv : ValidGate A I B) {q : Fin yy} (hq : q ∈ I) :
    F.GrpG A I B (Pi.single (F.vR q) 1) 1 1 := by
  have h : CanGet F.G (Pi.single (F.vR q) 1 + Pi.single F.x 0) (F.vR q) 1 := by
    rw [Pi.single_zero, add_zero]; exact CanGet.single _ _
  have hs := F.sav (F.fwd_vR hv hq) (by norm_num) h
  exact (Grp.of_sav hs le_rfl).mono_v (by norm_num)

/-- a single helper on a forward vertex at level `j ≥ 2` saves `2^j ≥ 4` -/
theorem grp_mark {g w : F.V} {j : ℕ} (hf : F.Fwd g j w) (hj : 2 ≤ j) :
    Grp F.G F.x g LL (Pi.single w 1) 1 3 := by
  have h : CanGet F.G (Pi.single w 1 + Pi.single F.x 0) w 1 := by
    rw [Pi.single_zero, add_zero]; exact CanGet.single _ _
  have hs := F.sav hf (by norm_num) h
  refine (Grp.of_sav hs le_rfl).mono_v ?_
  have h4 := four_le_pow hj
  have : (4 : ℤ) ≤ 2 ^ j := by exact_mod_cast h4
  simp only [Nat.sub_zero]; push_cast; linarith

/-- a double row in `I`: two stones on `q` go to `k_{q p*}` -/
theorem grp_R2sel (hv : ValidGate A I B) {q : Fin yy} (hq : q ∈ I) :
    F.GrpG A I B (Pi.single (F.vR q) 2) 2 2 := by
  have hL := LL_ge
  have h : CanGet F.G (Pi.single (F.vR q) 2 + Pi.single F.x 0) (F.kk q pstar 2) 1 := by
    rw [Pi.single_zero, add_zero]
    exact CanGet.step (k := 1) (CanGet.single (G := F.G) (F.vR q) 2) (F.adj_Rk q pstar)
  have hs := F.sav (F.fwd_kk hv hq hv.1 le_rfl (by omega)) (by norm_num) h
  exact (Grp.of_sav hs (by norm_num)).mono_v (by norm_num)

/-- an ordinary position `p` given to a double row `q` -/
theorem grp_don (hv : ValidGate A I B) (p : Fin nn) (q : Fin yy) :
    F.GrpG A I B (Pi.single (F.vP p) 1 + Pi.single (F.vR q) 2) 3 (-1) := by
  have hL := LL_ge
  have h1 : CanGet F.G (Pi.single F.x 2) (F.vP p) 1 :=
    CanGet.step (k := 1) (CanGet.single (G := F.G) F.x 2) (F.adj_xP p)
  have h2 : CanGet F.G (Pi.single F.x 2 + Pi.single (F.vP p) 1) (F.kk q p 2) 1 :=
    CanGet.step (k := 1) (h1.add (CanGet.single (G := F.G) (F.vP p) 1)) (F.adj_Pk q p)
  have h3 : CanGet F.G (Pi.single (F.vR q) 2) (F.kk q p 2) 1 :=
    CanGet.step (k := 1) (CanGet.single (G := F.G) (F.vR q) 2) (F.adj_Rk q p)
  have h4 := (h2.add h3).horiz (Or.inr (F.adj_kk_h q p 2 le_rfl (by omega)))
  have hs := F.sav (c := Pi.single (F.vP p) 1 + Pi.single (F.vR q) 2)
    (F.fwd_star hv le_rfl (by omega)) (u := 2) (by norm_num) (by
      have e : (Pi.single (F.vP p) 1 : F.V → ℕ) + Pi.single (F.vR q) 2 + Pi.single F.x 2 =
          (Pi.single F.x 2 : F.V → ℕ) + Pi.single (F.vP p) 1 + Pi.single (F.vR q) 2 := by abel
      rw [e]; exact h4)
  exact (Grp.of_sav hs (by norm_num)).mono_v (by norm_num)

/-- merging a pebble brought to level 2 of a line with the mark on level `j` of that line -/
theorem sav_merge (hv : ValidGate A I B) {ℓ : ℕ → F.V} (hℓ : F.IsLine ℓ) {j u : ℕ}
    (hj : 2 ≤ j) (hjL : j + 1 ≤ LL) (hu : u ≤ 4) {c : F.V → ℕ}
    (h : CanGet F.G (c + Pi.single F.x u) (ℓ 2) 1) :
    Sav F.G F.x (F.gv A I B) LL (c + Pi.single (ℓ j) 1) 1 (4 - u) := by
  have hL := LL_ge
  have h4 := four_le_pow hj
  have hm := canGet_mid hj (hℓ.hx 2 le_rfl (by omega)) (F.line_wl' ℓ hℓ.hl le_rfl hj hjL)
  have h1 := CanGet.chain h hm
  have h2 := (h1.add (CanGet.single (G := F.G) (ℓ j) 1)).horiz (hℓ.hh j hj hjL)
  have hs := F.sav (c := c + Pi.single (ℓ j) 1) (F.fwd_star hv hj hjL) (u := u + (2 ^ j - 2 ^ 2))
    (by norm_num at h4 ⊢; omega) (by
      have e : c + (Pi.single (ℓ j) 1 : F.V → ℕ) + (Pi.single F.x (u + (2 ^ j - 2 ^ 2)) : F.V → ℕ) =
          c + (Pi.single F.x u : F.V → ℕ) + (Pi.single F.x (2 ^ j - 2 ^ 2) : F.V → ℕ) +
            (Pi.single (ℓ j) 1 : F.V → ℕ) := by
        rw [Pi.single_add]; abel
      rw [e]; exact h2)
  have e2 : 2 ^ j - (u + (2 ^ j - 2 ^ 2)) = 4 - u := by norm_num at h4 ⊢; omega
  rwa [e2] at hs

/-- a `Z` position with both a stone and a mark on `u_v` -/
theorem grp_Zboth (hv : ValidGate A I B) (v : Fin zz) {j : ℕ} (hj : 2 ≤ j) (hjL : j + 1 ≤ LL) :
    F.GrpG A I B (Pi.single (F.vZ v) 1 + Pi.single (F.uZ v j) 1) 2 0 := by
  have h1 : CanGet F.G (Pi.single F.x 2) (F.vZ v) 1 :=
    CanGet.step (k := 1) (CanGet.single (G := F.G) F.x 2) (F.adj_xZ v)
  have h2 : CanGet F.G (Pi.single (F.vZ v) 1 + Pi.single F.x 2) (F.uZ v 2) 1 := by
    rw [add_comm]
    exact CanGet.step (k := 1) (h1.add (CanGet.single (G := F.G) (F.vZ v) 1)) (F.adj_ZuZ v)
  have hs := F.sav_merge hv (F.isLine_uZ v) hj hjL (by norm_num) h2
  exact (Grp.of_sav hs (by norm_num)).mono_v (by norm_num)

/-- a row with `s ≥ 1` stones and a mark on `k_{q p0}` -/
theorem grp_Rmark (hv : ValidGate A I B) (q : Fin yy) (p0 : Fin nn) {j s : ℕ} (hj : 2 ≤ j)
    (hjL : j + 1 ≤ LL) (hs1 : 1 ≤ s) (hs3 : s ≤ 3) :
    F.GrpG A I B (Pi.single (F.vR q) s + Pi.single (F.kk q p0 j) 1) (s + 1) 0 := by
  rcases Nat.lt_or_ge s 2 with h1 | h2
  · obtain rfl : s = 1 := by omega
    have h1 : CanGet F.G (Pi.single F.x 2) (F.vR q) 1 :=
      CanGet.step (k := 1) (CanGet.single (G := F.G) F.x 2) (F.adj_xR q)
    have h2 : CanGet F.G (Pi.single (F.vR q) 1 + Pi.single F.x 2) (F.kk q p0 2) 1 := by
      rw [add_comm]
      exact CanGet.step (k := 1) (h1.add (CanGet.single (G := F.G) (F.vR q) 1)) (F.adj_Rk q p0)
    have hs := F.sav_merge hv (F.isLine_kk q p0) hj hjL (by norm_num) h2
    exact (Grp.of_sav hs (by norm_num)).mono_v (by norm_num)
  · have h1 : CanGet F.G (Pi.single (F.vR q) 2 + Pi.single F.x 0) (F.kk q p0 2) 1 := by
      rw [Pi.single_zero, add_zero]
      exact CanGet.step (k := 1) (CanGet.single (G := F.G) (F.vR q) 2) (F.adj_Rk q p0)
    have hs := F.sav_merge hv (F.isLine_kk q p0) hj hjL (by norm_num) h1
    have hs' := hs.mono (c' := Pi.single (F.vR q) s + Pi.single (F.kk q p0 j) 1) (by
      intro u
      simp only [Pi.add_apply]
      have : (Pi.single (F.vR q) 2 : F.V → ℕ) u ≤ (Pi.single (F.vR q) s : F.V → ℕ) u := by
        by_cases hu : u = F.vR q
        · subst hu; simp; omega
        · simp [hu]
      omega) le_rfl
    refine (Grp.of_sav hs' (by omega)).mono_v ?_
    push_cast; omega

/-- a row with three stones and no mark -/
theorem grp_R3 (hv : ValidGate A I B) (q : Fin yy) :
    F.GrpG A I B (Pi.single (F.vR q) 3) 3 (-1) := by
  have hL := LL_ge
  have h1 : CanGet F.G (Pi.single F.x 2) (F.vR q) 1 :=
    CanGet.step (k := 1) (CanGet.single (G := F.G) F.x 2) (F.adj_xR q)
  have h2 : CanGet F.G (Pi.single (F.vR q) 3 + Pi.single F.x 2) (F.kk q pstar 2) 2 := by
    rw [add_comm]
    exact CanGet.step (k := 2) (h1.add (CanGet.single (G := F.G) (F.vR q) 3)) (F.adj_Rk q pstar)
  have h3 := h2.horiz (Or.inr (F.adj_kk_h q pstar 2 le_rfl (by omega)))
  have hs := F.sav (F.fwd_star hv le_rfl (by omega)) (by norm_num) h3
  exact (Grp.of_sav hs (by norm_num)).mono_v (by norm_num)

/-- at most one helper on `w`, saving as a selected single -/
theorem grp_le1 {g w : F.V} {s : ℕ} {v : ℤ} (hs : s ≤ 1) (h : Grp F.G F.x g LL (Pi.single w 1) 1 v) :
    Grp F.G F.x g LL (Pi.single w s) s (s * v) := by
  rcases Nat.lt_or_ge s 1 with h0 | h1
  · obtain rfl : s = 0 := by omega
    simpa using Grp.zero (G := F.G) (x := F.x) (g := g) (Lv := LL) 0
  · obtain rfl : s = 1 := by omega
    simpa using h

end HFacts

end Sec4
