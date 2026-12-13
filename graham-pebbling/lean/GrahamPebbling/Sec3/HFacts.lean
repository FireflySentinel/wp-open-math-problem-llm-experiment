module

public import Mathlib
public import GrahamPebbling.Sec4.Interface
public import GrahamPebbling.Graph

@[expose] public section

/-!
# The concrete graph H (with P0) as an instance of Sec4.HFacts
-/

noncomputable section

namespace Peb3.HF

open PebblingLean Sec4

lemma hn : nn = P0.n := by rw [nn_def, yy_def, P0.hn, P0.hy]
lemma hy : yy = P0.y := by rw [yy_def, P0.hy]
lemma hm : mm = P0.m := by rw [P0.hm]; rfl
lemma ht : tt = P0.t := by rw [P0.ht]; rfl
lemma hz : zz = P0.z := by rw [zz_def, hn, hm]; rfl
lemma hL : LL = P0.L := by rw [LL_def, hn, P0.hL]
lemma hD : DD = P0.D := by rw [DD_def, hL, P0.hD]
lemma hb : bb = P0.b := by unfold bb; rw [hy, hm]; rfl
lemma hr : rr = P0.r := by unfold rr; rw [hn, hb]; rfl
lemma hc : cc = P0.c := by rw [Params.c_eq]; rfl
lemma hc' : cc' = P0.c' := by unfold cc'; rw [hb, hc]; rfl

lemma L3 : 3 ≤ P0.L := P0.three_le_L
lemma LD : P0.L < P0.D := P0.L_lt_D

def eN : Fin nn ≃ Fin P0.n := finCongr hn
def eY : Fin yy ≃ Fin P0.y := finCongr hy
def eZ : Fin zz ≃ Fin P0.z := finCongr hz

lemma eN_pstar : eN Sec4.pstar = PebblingLean.pstar P0 := Fin.ext rfl

/-- The vertex of a low line on level j (junk outside levels 2..L-1). -/
def lowV (l : Line P0) (j : ℕ) : Vtx P0 :=
  if h : j - 2 < P0.L - 2 then .low l ⟨j - 2, h⟩ else .x

lemma lowV_eq (l : Line P0) (j : ℕ) (h : j - 2 < P0.L - 2) : lowV l j = .low l ⟨j - 2, h⟩ :=
  dif_pos h

/-- The gate of a triple, as a gate of H. -/
def tri (A : Finset (Fin nn)) (I : Finset (Fin yy)) (B : Finset (Fin zz)) :
    Finset (Fin P0.n) × Finset (Fin P0.y) × Finset (Fin P0.z) :=
  (A.map eN.toEmbedding, I.map eY.toEmbedding, B.map eZ.toEmbedding)

lemma valid_cond {A : Finset (Fin nn)} {I : Finset (Fin yy)} {B : Finset (Fin zz)}
    (h : ValidGate A I B) : GateCond P0 (tri A I B) := by
  obtain ⟨h1, h2, h3⟩ := h
  unfold GateClass at h3
  refine ⟨?_, ?_, ?_⟩
  · simp only [tri]
    rw [← eN_pstar]
    exact Finset.mem_map_of_mem _ h1
  · simp only [tri, Finset.card_map]
    rw [← hr]; exact h2
  · simp only [tri, Finset.card_map]
    rw [← hc, ← hn, ← ht, ← hm, ← hc', ← hb]
    omega

/-- The level-L vertex of a gate (junk if the triple is not a gate). -/
def gateOf (A : Finset (Fin nn)) (I : Finset (Fin yy)) (B : Finset (Fin zz)) : Vtx P0 :=
  if h : GateCond P0 (tri A I B) then .high ⟨_, h⟩ ⟨0, by have := LD; omega⟩ else .x

lemma gateOf_eq {A : Finset (Fin nn)} {I : Finset (Fin yy)} {B : Finset (Fin zz)}
    (h : ValidGate A I B) :
    gateOf A I B = .high ⟨_, valid_cond h⟩ ⟨0, by have := LD; omega⟩ :=
  dif_pos (valid_cond h)

/-- Along a gate line up to s. -/
lemma high_walk (g : Gate P0) :
    ∀ k (hk : k < P0.D - P0.L), WL (H P0) (Vtx.high g ⟨P0.D - P0.L - 1 - k, by omega⟩) Vtx.s (k + 1) := by
  intro k
  induction k with
  | zero =>
    intro hk
    exact WL.adj (adj_high_s g _ (by simp only [Fin.val_mk] <;> omega))
  | succ k ih =>
    intro hk
    have h1 := ih (by omega)
    have h2 : (H P0).Adj (Vtx.high g ⟨P0.D - P0.L - 1 - (k + 1), by omega⟩)
        (Vtx.high g ⟨P0.D - P0.L - 1 - k, by omega⟩) :=
      adj_high_succ g _ _ (by simp only [Fin.val_mk] <;> omega)
    exact (WL.adj h2).trans h1 |>.cast (by omega)

lemma lineNe {l l' : Line P0} (h : l ≠ l') (j : ℕ) (hj : j - 2 < P0.L - 2) :
    (H P0).Adj (lowV l j) (lowV l' j) := by
  rw [lowV_eq l j hj, lowV_eq l' j hj]
  exact adj_low_same h _

abbrev hfacts : HFacts where
  V := Vtx P0
  G := H P0
  x := .x
  s := .s
  vP p := .one (.p (eN p))
  vR q := .one (.q (eY q))
  vZ v := .one (.z (eZ v))
  uP p j := lowV (.up (eN p)) j
  uZ v j := lowV (.uz (eZ v)) j
  kk q p j := lowV (.k (eY q) (eN p)) j
  gv A I B := gateOf A I B
  adj_xP p := adj_x_one _
  adj_xR q := adj_x_one _
  adj_xZ v := adj_x_one _
  adj_PP p hp := adj_one_one trivial trivial (by simpa using hp)
  adj_ZP v := adj_one_one trivial trivial (by simp)
  adj_PuP p := by
    have := L3
    show (H P0).Adj _ (lowV _ 2)
    rw [lowV_eq _ 2 (by omega)]
    refine adj_one_low ?_ _ rfl
    simp [Line.base]
  adj_ZuZ v := by
    have := L3
    show (H P0).Adj _ (lowV _ 2)
    rw [lowV_eq _ 2 (by omega)]
    refine adj_one_low ?_ _ rfl
    simp [Line.base]
  adj_Rk q p := by
    have := L3
    show (H P0).Adj _ (lowV _ 2)
    rw [lowV_eq _ 2 (by omega)]
    refine adj_one_low ?_ _ rfl
    simp [Line.base]
  adj_Pk q p := by
    have := L3
    show (H P0).Adj _ (lowV _ 2)
    rw [lowV_eq _ 2 (by omega)]
    refine adj_one_low ?_ _ rfl
    simp [Line.base]
  adj_uP p j h2 hj := by
    rw [hL] at hj
    show (H P0).Adj (lowV _ j) (lowV _ (j + 1))
    rw [lowV_eq _ j (by omega), lowV_eq _ (j + 1) (by omega)]
    exact adj_low_succ _ _ _ (by simp only [Fin.val_mk] <;> omega)
  adj_uZ v j h2 hj := by
    rw [hL] at hj
    show (H P0).Adj (lowV _ j) (lowV _ (j + 1))
    rw [lowV_eq _ j (by omega), lowV_eq _ (j + 1) (by omega)]
    exact adj_low_succ _ _ _ (by simp only [Fin.val_mk] <;> omega)
  adj_kk q p j h2 hj := by
    rw [hL] at hj
    show (H P0).Adj (lowV _ j) (lowV _ (j + 1))
    rw [lowV_eq _ j (by omega), lowV_eq _ (j + 1) (by omega)]
    exact adj_low_succ _ _ _ (by simp only [Fin.val_mk] <;> omega)
  adj_uP_h p j hp h2 hj := by
    rw [hL] at hj
    refine lineNe ?_ j (by omega)
    intro e
    apply hp
    have : eN p = eN Sec4.pstar := by
      rw [eN_pstar]; exact Line.up.inj e
    exact eN.injective this
  adj_uZ_h v j h2 hj := by
    rw [hL] at hj
    exact lineNe (by simp) j (by omega)
  adj_kk_h q p j h2 hj := by
    rw [hL] at hj
    exact lineNe (by simp) j (by omega)
  adj_gP A I B hv p hp := by
    have := L3
    show (H P0).Adj (lowV _ (LL - 1)) (gateOf A I B)
    rw [hL, lowV_eq _ (P0.L - 1) (by omega), gateOf_eq hv]
    refine adj_low_high ?_ _ (by simp only [Fin.val_mk] <;> omega) _ rfl
    simp only [Line.through, Gate.A, tri]
    exact Finset.mem_map_of_mem _ hp
  adj_gZ A I B hv v hv' := by
    have := L3
    show (H P0).Adj (lowV _ (LL - 1)) (gateOf A I B)
    rw [hL, lowV_eq _ (P0.L - 1) (by omega), gateOf_eq hv]
    refine adj_low_high ?_ _ (by simp only [Fin.val_mk] <;> omega) _ rfl
    simp only [Line.through, Gate.B, tri]
    exact Finset.mem_map_of_mem _ hv'
  adj_gk A I B hv q hq p hp := by
    have := L3
    show (H P0).Adj (lowV _ (LL - 1)) (gateOf A I B)
    rw [hL, lowV_eq _ (P0.L - 1) (by omega), gateOf_eq hv]
    refine adj_low_high ?_ _ (by simp only [Fin.val_mk] <;> omega) _ rfl
    simp only [Line.through, Gate.A, Gate.I, tri]
    exact ⟨Finset.mem_map_of_mem _ hq, Finset.mem_map_of_mem _ hp⟩
  gate_s A I B hv := by
    have := LD
    show WL (H P0) (gateOf A I B) Vtx.s (DD - LL)
    rw [gateOf_eq hv, hD, hL]
    have h := high_walk ⟨_, valid_cond hv⟩ (P0.D - P0.L - 1) (by omega)
    have e : P0.D - P0.L - 1 - (P0.D - P0.L - 1) = 0 := by omega
    simp only [e] at h
    exact h.cast (by omega)

end Peb3.HF
