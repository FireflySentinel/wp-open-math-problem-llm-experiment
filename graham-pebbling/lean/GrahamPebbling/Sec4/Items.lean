module

public import Mathlib
public import GrahamPebbling.Sec4.Groups

@[expose] public section

/-!
# §4.1–4.3: the helpers position by position

Every helper belongs to one *item*: a position `p ∈ P` (its level-1 stones and the line `u_p`),
a position `v ∈ Z` (likewise), or a row `q ∈ R` (its level-1 stones and all lines `k_{qp}`).
After the gate-independent pairings of §4.1 an item keeps at most one level-1 stone (three for a
row) and at most one mark per line.
-/

namespace Sec4

open Finset

theorem single_nsmul {V : Type*} [DecidableEq V] (w : V) (k a : ℕ) :
    k • (Pi.single w a : V → ℕ) = Pi.single w (k * a) := by
  funext u
  by_cases hu : u = w
  · subst hu; simp
  · simp [hu]

section counts

variable (h : Helpers)

def TP (p : Fin nn) : ℕ := ∑ j ∈ range LL, h.huP p j
def TZ (v : Fin zz) : ℕ := ∑ j ∈ range LL, h.huZ v j
def Tk (q : Fin yy) (p : Fin nn) : ℕ := ∑ j ∈ range LL, h.hk q p j

def mP (p : Fin nn) : ℕ := h.hP p + TP h p
def mZ (v : Fin zz) : ℕ := h.hZ v + TZ h v
def mR (q : Fin yy) : ℕ := h.hR q + ∑ p, Tk h q p

/-- positions of the marks in row `q` (lines `k_{qp}` with an odd number of helpers) -/
def Mq (q : Fin yy) : Finset (Fin nn) := univ.filter fun p => Tk h q p % 2 = 1

/-- §4.3: the row has a mark and a stone on `q`; they are used together -/
def Elim (q : Fin yy) : Prop := (Mq h q).Nonempty ∧ 1 ≤ h.hR q % 4

instance (q : Fin yy) : Decidable (Elim h q) := by unfold Elim; infer_instance

/-- the marks of row `q` after §4.3 removed one of them together with the stones on `q` -/
def Mq' (q : Fin yy) : Finset (Fin nn) :=
  if hc : Elim h q then (Mq h q).erase ((Mq h q).min' hc.1) else Mq h q

theorem total_split : h.total = ∑ p, mP h p + ∑ v, mZ h v + ∑ q, mR h q := by
  unfold Helpers.total mP mZ mR TP TZ Tk
  simp only [sum_add_distrib]
  ring

end counts

namespace HFacts

variable (F : HFacts) (h : Helpers)

def itemP (p : Fin nn) : F.V → ℕ := Pi.single (F.vP p) (h.hP p) + lineCfg (F.uP p) (h.huP p)
def itemZ (v : Fin zz) : F.V → ℕ := Pi.single (F.vZ v) (h.hZ v) + lineCfg (F.uZ v) (h.huZ v)
def itemR (q : Fin yy) : F.V → ℕ :=
  Pi.single (F.vR q) (h.hR q) + ∑ p, lineCfg (F.kk q p) (h.hk q p)

theorem cfg_split : F.cfg h = ∑ p, F.itemP h p + ∑ v, F.itemZ h v + ∑ q, F.itemR h q := by
  unfold HFacts.cfg itemP itemZ itemR lineCfg
  simp only [sum_add_distrib]
  abel

variable {F} {A : Finset (Fin nn)} {I : Finset (Fin yy)} {B : Finset (Fin zz)}

theorem stage1P (hv : ValidGate A I B) (p : Fin nn) :
    ∃ (c1 : F.V → ℕ) (m1 j0 : ℕ), F.itemP h p =
      c1 + Pi.single (F.vP p) (h.hP p % 2) + Pi.single (F.uP p j0) (TP h p % 2) ∧
      m1 + h.hP p % 2 + TP h p % 2 = mP h p ∧ 2 ≤ j0 ∧ j0 + 1 ≤ LL ∧ F.GrpG A I B c1 m1 0 := by
  obtain ⟨c', j0, hl, hj1, hj2, hg⟩ := F.line_pairs hv (F.isLine_uP p) (h.huP p) (h.supp_uP p)
  have g2 := (F.grp_P2 hv p).nsmul (h.hP p / 2)
  refine ⟨(h.hP p / 2) • Pi.single (F.vP p) 2 + c', h.hP p / 2 * 2 +
    (TP h p - TP h p % 2), j0, ?_, ?_, hj1, hj2, ?_⟩
  · unfold itemP
    rw [hl, single_nsmul]
    have e : (Pi.single (F.vP p) (h.hP p) : F.V → ℕ) =
        Pi.single (F.vP p) (h.hP p / 2 * 2) + Pi.single (F.vP p) (h.hP p % 2) := by
      rw [← Pi.single_add]; congr 1; omega
    rw [e]; unfold TP; abel
  · unfold mP; have := Nat.mod_le (TP h p) 2; have := Nat.div_add_mod (h.hP p) 2; omega
  · exact (g2.add hg).congr rfl rfl (by simp)

theorem stage1Z (hv : ValidGate A I B) (v : Fin zz) :
    ∃ (c1 : F.V → ℕ) (m1 j0 : ℕ), F.itemZ h v =
      c1 + Pi.single (F.vZ v) (h.hZ v % 2) + Pi.single (F.uZ v j0) (TZ h v % 2) ∧
      m1 + h.hZ v % 2 + TZ h v % 2 = mZ h v ∧ 2 ≤ j0 ∧ j0 + 1 ≤ LL ∧ F.GrpG A I B c1 m1 0 := by
  obtain ⟨c', j0, hl, hj1, hj2, hg⟩ := F.line_pairs hv (F.isLine_uZ v) (h.huZ v) (h.supp_uZ v)
  have g2 := (F.grp_Z2 hv v).nsmul (h.hZ v / 2)
  refine ⟨(h.hZ v / 2) • Pi.single (F.vZ v) 2 + c', h.hZ v / 2 * 2 +
    (TZ h v - TZ h v % 2), j0, ?_, ?_, hj1, hj2, ?_⟩
  · unfold itemZ
    rw [hl, single_nsmul]
    have e : (Pi.single (F.vZ v) (h.hZ v) : F.V → ℕ) =
        Pi.single (F.vZ v) (h.hZ v / 2 * 2) + Pi.single (F.vZ v) (h.hZ v % 2) := by
      rw [← Pi.single_add]; congr 1; omega
    rw [e]; unfold TZ; abel
  · unfold mZ; have := Nat.mod_le (TZ h v) 2; have := Nat.div_add_mod (h.hZ v) 2; omega
  · exact (g2.add hg).congr rfl rfl (by simp)

theorem stage1R (hv : ValidGate A I B) (q : Fin yy) :
    ∃ (c1 : F.V → ℕ) (m1 : ℕ) (jk : Fin nn → ℕ), F.itemR h q =
      c1 + Pi.single (F.vR q) (h.hR q % 4) + ∑ p, Pi.single (F.kk q p (jk p)) (Tk h q p % 2) ∧
      m1 + h.hR q % 4 + ∑ p, Tk h q p % 2 = mR h q ∧ (∀ p, 2 ≤ jk p ∧ jk p + 1 ≤ LL) ∧
      F.GrpG A I B c1 m1 0 := by
  have hl : ∀ p, ∃ (c' : F.V → ℕ) (j0 : ℕ), lineCfg (F.kk q p) (h.hk q p) =
      c' + Pi.single (F.kk q p j0) ((∑ j ∈ range LL, h.hk q p j) % 2) ∧ 2 ≤ j0 ∧ j0 + 1 ≤ LL ∧
      F.GrpG A I B c' (∑ j ∈ range LL, h.hk q p j - (∑ j ∈ range LL, h.hk q p j) % 2) 0 :=
    fun p => F.line_pairs hv (F.isLine_kk q p) (h.hk q p) (h.supp_kk q p)
  choose c' j0 hcfg hj1 hj2 hg using hl
  have g4 := (F.grp_R4 hv q).nsmul (h.hR q / 4)
  have gs := Grp.sum univ c' (fun p => Tk h q p - Tk h q p % 2) (fun _ => (0 : ℤ))
    (fun p _ => hg p)
  refine ⟨(h.hR q / 4) • Pi.single (F.vR q) 4 + ∑ p, c' p,
    h.hR q / 4 * 4 + ∑ p, (Tk h q p - Tk h q p % 2), j0, ?_, ?_,
    fun p => ⟨hj1 p, hj2 p⟩, ?_⟩
  · unfold itemR
    rw [single_nsmul]
    simp only [hcfg, sum_add_distrib]
    have e : (Pi.single (F.vR q) (h.hR q) : F.V → ℕ) =
        Pi.single (F.vR q) (h.hR q / 4 * 4) + Pi.single (F.vR q) (h.hR q % 4) := by
      rw [← Pi.single_add]; congr 1; omega
    rw [e]; unfold Tk; abel
  · unfold mR
    have e2 : ∑ p, (Tk h q p - Tk h q p % 2) + ∑ p, Tk h q p % 2 = ∑ p, Tk h q p := by
      rw [← sum_add_distrib]
      exact sum_congr rfl fun p _ => Nat.sub_add_cancel (Nat.mod_le _ _)
    have := Nat.div_add_mod (h.hR q) 4
    omega
  · exact (g4.add gs).congr rfl rfl (by simp)

/-- the marks of a row, as a sum over the mark positions -/
theorem marks_sum (q : Fin yy) (jk : Fin nn → ℕ) :
    (∑ p, Pi.single (F.kk q p (jk p)) (Tk h q p % 2) : F.V → ℕ) =
      ∑ p ∈ Mq h q, Pi.single (F.kk q p (jk p)) 1 := by
  unfold Mq
  rw [sum_filter]
  refine sum_congr rfl fun p _ => ?_
  split_ifs with hp
  · rw [hp]
  · have : Tk h q p % 2 = 0 := by omega
    rw [this, Pi.single_zero]

theorem marks_card (q : Fin yy) : ∑ p, Tk h q p % 2 = (Mq h q).card := by
  unfold Mq
  rw [card_eq_sum_ones, sum_filter]
  refine sum_congr rfl fun p _ => ?_
  split_ifs with hp
  · exact hp
  · omega

/-! ### the items for a given gate -/

theorem le1_of_mod2 (a : ℕ) : a % 2 ≤ 1 := by omega

/-- a `P` item: a selected position saves its stone (net `1`) and its mark (net `≥ 3`) -/
theorem itemP_grp (hv : ValidGate A I B) (p : Fin nn) :
    F.GrpG A I B (F.itemP h p) (mP h p)
      (if p ∈ A then ((h.hP p % 2 : ℕ) : ℤ) + 3 * ((TP h p % 2 : ℕ) : ℤ)
        else -((h.hP p % 2 : ℕ) : ℤ) - ((TP h p % 2 : ℕ) : ℤ)) := by
  obtain ⟨c1, m1, j0, hcfg, hm, hj1, hj2, g1⟩ := stage1P h hv p
  rw [hcfg, ← hm]
  split_ifs with hp
  · have gs := F.grp_le1 (le1_of_mod2 (h.hP p)) (F.grp_vP1 hv hp)
    have gt := F.grp_le1 (le1_of_mod2 (TP h p)) (F.grp_mark (F.fwd_uP hv hp hj1 hj2) hj1)
    exact ((g1.add gs).add gt).congr rfl rfl (by ring)
  · have gu := Grp.unused (G := F.G) (x := F.x) (g := F.gv A I B) (Lv := LL)
      (Pi.single (F.vP p) (h.hP p % 2) + Pi.single (F.uP p j0) (TP h p % 2))
      (h.hP p % 2 + TP h p % 2)
    exact (g1.add gu).congr (by abel) (by ring) (by push_cast; ring)

/-- a `Z` item -/
theorem itemZ_grp (hv : ValidGate A I B) (v : Fin zz) :
    F.GrpG A I B (F.itemZ h v) (mZ h v)
      (if h.hZ v % 2 = 1 ∧ TZ h v % 2 = 1 then 0
        else if v ∈ B then ((h.hZ v % 2 : ℕ) : ℤ) + 3 * ((TZ h v % 2 : ℕ) : ℤ)
        else -((h.hZ v % 2 : ℕ) : ℤ) - ((TZ h v % 2 : ℕ) : ℤ)) := by
  obtain ⟨c1, m1, j0, hcfg, hm, hj1, hj2, g1⟩ := stage1Z h hv v
  rw [hcfg, ← hm]
  split_ifs with hb hvB
  · rw [hb.1, hb.2]
    have g2 := F.grp_Zboth hv v hj1 hj2
    exact (g1.add g2).congr (by abel) (by ring) (by simp)
  · have gs := F.grp_le1 (le1_of_mod2 (h.hZ v)) (F.grp_vZ1 hv hvB)
    have gt := F.grp_le1 (le1_of_mod2 (TZ h v)) (F.grp_mark (F.fwd_uZ hv hvB hj1 hj2) hj1)
    exact ((g1.add gs).add gt).congr rfl rfl (by ring)
  · have gu := Grp.unused (G := F.G) (x := F.x) (g := F.gv A I B) (Lv := LL)
      (Pi.single (F.vZ v) (h.hZ v % 2) + Pi.single (F.uZ v j0) (TZ h v % 2))
      (h.hZ v % 2 + TZ h v % 2)
    exact (g1.add gu).congr (by abel) (by ring) (by push_cast; ring)

/-- the value of a mark of row `q` on line `k_{qp}` -/
def markV (A : Finset (Fin nn)) (I : Finset (Fin yy)) (q : Fin yy) (p : Fin nn) : ℤ :=
  if q ∈ I ∧ p ∈ A then 3 else -1

theorem marks_grp (hv : ValidGate A I B) (q : Fin yy) (jk : Fin nn → ℕ)
    (hjk : ∀ p, 2 ≤ jk p ∧ jk p + 1 ≤ LL) (S : Finset (Fin nn)) :
    F.GrpG A I B (∑ p ∈ S, Pi.single (F.kk q p (jk p)) 1) S.card (∑ p ∈ S, markV A I q p) := by
  rw [card_eq_sum_ones]
  refine Grp.sum S _ _ _ fun p _ => ?_
  unfold markV
  split_ifs with hp
  · exact F.grp_mark (F.fwd_kk hv hp.1 hp.2 (hjk p).1 (hjk p).2) (hjk p).1
  · exact Grp.unused _ 1

/-- the stones left on `q` when no mark is used with them (§4.3) -/
def stoneV (I : Finset (Fin yy)) (q : Fin yy) (s : ℕ) : ℤ :=
  if s = 2 then (if q ∈ I then 2 else -2) else if s = 3 then -1 else
    if s = 1 then (if q ∈ I then 1 else -1) else 0

theorem stones_grp (hv : ValidGate A I B) (q : Fin yy) {s : ℕ} (hs : s ≤ 3) :
    F.GrpG A I B (Pi.single (F.vR q) s) s (stoneV I q s) := by
  unfold stoneV
  split_ifs with h2 hq h3 h1 hq1
  · subst h2; exact F.grp_R2sel hv hq
  · subst h2; exact Grp.unused _ 2
  · subst h3; exact F.grp_R3 hv q
  · subst h1; exact F.grp_vR1 hv hq1
  · subst h1; exact Grp.unused _ 1
  · obtain rfl : s = 0 := by omega
    simpa using Grp.zero (G := F.G) (x := F.x) (g := F.gv A I B) (Lv := LL) 0

/-- the value of a row in §4.3 -/
def rowV (A : Finset (Fin nn)) (I : Finset (Fin yy)) (q : Fin yy) : ℤ :=
  (if Elim h q then 0 else stoneV I q (h.hR q % 4)) + ∑ p ∈ Mq' h q, markV A I q p

theorem itemR43_grp (hv : ValidGate A I B) (q : Fin yy) :
    F.GrpG A I B (F.itemR h q) (mR h q) (rowV h A I q) := by
  obtain ⟨c1, m1, jk, hcfg, hm, hjk, g1⟩ := stage1R h hv q
  rw [hcfg, ← hm, marks_sum, marks_card]
  have hs3 : h.hR q % 4 ≤ 3 := by omega
  unfold rowV Mq'
  by_cases hc : Elim h q
  · rw [dif_pos hc, if_pos hc]
    set p0 := (Mq h q).min' hc.1
    have hp0 : p0 ∈ Mq h q := min'_mem _ _
    have ge := F.grp_Rmark hv q p0 (hjk p0).1 (hjk p0).2 hc.2 hs3
    have gm := F.marks_grp hv q jk hjk ((Mq h q).erase p0)
    have esum : (∑ p ∈ Mq h q, Pi.single (F.kk q p (jk p)) 1 : F.V → ℕ) =
        Pi.single (F.kk q p0 (jk p0)) 1 + ∑ p ∈ (Mq h q).erase p0, Pi.single (F.kk q p (jk p)) 1 :=
      (add_sum_erase _ _ hp0).symm
    have ecard : (Mq h q).card = 1 + ((Mq h q).erase p0).card := by
      rw [card_erase_of_mem hp0]; have := card_pos.mpr hc.1; omega
    rw [esum, ecard]
    exact ((g1.add ge).add gm).congr (by abel) (by ring) (by ring)
  · rw [dif_neg hc, if_neg hc]
    have gs := F.stones_grp hv q hs3
    have gm := F.marks_grp hv q jk hjk (Mq h q)
    exact ((g1.add gs).add gm).congr (by abel) (by ring) (by ring)

/-- the value of a row in §4.2 (no use of marks together with stones) -/
def rowV42 (A : Finset (Fin nn)) (I : Finset (Fin yy)) (q : Fin yy) : ℤ :=
  (if q ∈ I then ((h.hR q % 4 : ℕ) : ℤ) else -((h.hR q % 4 : ℕ) : ℤ)) +
    ∑ p ∈ Mq h q, markV A I q p

theorem itemR42_grp (hv : ValidGate A I B) (q : Fin yy) :
    F.GrpG A I B (F.itemR h q) (mR h q) (rowV42 h A I q) := by
  obtain ⟨c1, m1, jk, hcfg, hm, hjk, g1⟩ := stage1R h hv q
  rw [hcfg, ← hm, marks_sum, marks_card]
  have gm := F.marks_grp hv q jk hjk (Mq h q)
  unfold rowV42
  split_ifs with hq
  · have gs := (F.grp_vR1 hv hq).nsmul (h.hR q % 4)
    rw [single_nsmul] at gs
    exact ((g1.add gs).add gm).congr (by simp) (by ring) (by ring)
  · have gs := Grp.unused (G := F.G) (x := F.x) (g := F.gv A I B) (Lv := LL)
      (Pi.single (F.vR q) (h.hR q % 4)) (h.hR q % 4)
    exact ((g1.add gs).add gm).congr rfl (by ring) (by ring)

/-- an ordinary position `p` given to a double row `q` -/
theorem itemDon_grp (hv : ValidGate A I B) (p : Fin nn) (q : Fin yy)
    (hp1 : h.hP p % 2 = 1) (hp2 : TP h p % 2 = 0) (hq1 : Mq h q = ∅) (hq2 : h.hR q % 4 = 2) :
    F.GrpG A I B (F.itemP h p + F.itemR h q) (mP h p + mR h q) (-1) := by
  obtain ⟨c1, m1, j0, hcfg, hm, -, -, g1⟩ := stage1P h hv p
  obtain ⟨c1', m1', jk, hcfg', hm', -, g1'⟩ := stage1R h hv q
  rw [hcfg, hcfg', ← hm, ← hm', marks_sum, marks_card, hq1, hp1, hp2, hq2]
  have gd := F.grp_don hv p q
  refine ((g1.add g1').add gd).congr ?_ (by simp; ring) (by ring)
  simp only [Pi.single_zero, sum_empty, add_zero]
  abel

end HFacts

end Sec4
