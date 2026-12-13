module

public import GameColor.PostSetup

@[expose] public section

/-!
# Section 3: Bob's colour placement (102 colours)

Alice moves first. If her first move is not on the centre p, Bob colours p. Call the colour of p
c0. Then Bob handles the other colours one at a time: for a colour c he picks a fresh pair B_i
(both points empty, no coloured neighbour) and colours one point with c; unless Alice answers on
the other point of B_i, Bob colours it with c0 (always legal: every neighbour of a pair point is
adjacent to p). After all 2s+1 colours the position satisfies PostSetup.

A fresh pair exists because each coloured vertex rules out at most s - 1 pairs.
-/

namespace GameColor
namespace Sec3

variable {s M h n : ℕ}

/-- The pairs a coloured vertex rules out as fresh pairs. -/
def spoil : Vtx s M h → Finset (Fin M)
  | .ctr => ∅
  | .pt i _ => {i}
  | .one _ _ S .. => S
  | .sp D .. => D
  | .od _ e .. => {e}
  | .ax D .. => D

theorem card_spoil_le (hs : 2 ≤ s) (v : Vtx s M h) : (spoil v).card ≤ s - 1 := by
  cases v with
  | ctr => simp [spoil]
  | pt i r => simp only [spoil, Finset.card_singleton]; omega
  | one I k S j r hI hS hSc => exact hSc
  | sp D e k r hD he => exact hD.le
  | od D e k z j r hD he => simp only [spoil, Finset.card_singleton]; omega
  | ax D e k zp m r hD he => exact hD.le

theorem mem_spoil_of_adj_pt {i : Fin M} {b : Bool} {u : Vtx s M h}
    (hu : (graph s M h).Adj (.pt i b) u) : i ∈ spoil u := by
  rw [graph_adj] at hu
  cases u <;> simp_all [Vtx.adj, spoil]

theorem adj_ctr_of_adj_pt {i : Fin M} {b : Bool} {u : Vtx s M h}
    (hu : (graph s M h).Adj (.pt i b) u) : (graph s M h).Adj .ctr u := by
  rw [graph_adj] at hu ⊢
  cases u <;> simp_all [Vtx.adj]

/-- The colouring is proper. -/
def Proper (F : Vtx s M h → Option (Fin n)) : Prop :=
  ∀ v w c, (graph s M h).Adj v w → F v = some c → F w ≠ some c

theorem Proper.empty : Proper (empty n : Vtx s M h → Option (Fin n)) :=
  fun _ _ _ _ hv => by simp [GameColor.empty] at hv

theorem Proper.update {F : Vtx s M h → Option (Fin n)} {v : Vtx s M h} {c : Fin n}
    (hP : Proper F) (hL : Legal (graph s M h) n F v c) :
    Proper (Function.update F v (some c)) := by
  intro u w d huw hu hw
  by_cases huv : u = v
  · subst huv
    simp only [Function.update_self, Option.some.injEq] at hu
    subst hu
    have hwu : w ≠ u := ((graph s M h).ne_of_adj huw).symm
    rw [Function.update_of_ne hwu] at hw
    exact hL.2 w huw hw
  · rw [Function.update_of_ne huv] at hu
    by_cases hwv : w = v
    · subst hwv
      simp only [Function.update_self, Option.some.injEq] at hw
      subst hw
      exact hL.2 u huw.symm hu
    · rw [Function.update_of_ne hwv] at hw
      exact hP u w d huw hu hw

/-- F' extends F. -/
def Ext (F F' : Vtx s M h → Option (Fin n)) : Prop := ∀ u x, F u = some x → F' u = some x

theorem Ext.refl (F : Vtx s M h → Option (Fin n)) : Ext F F := fun _ _ hu => hu

theorem Ext.trans {F F' F'' : Vtx s M h → Option (Fin n)} (h1 : Ext F F') (h2 : Ext F' F'') :
    Ext F F'' := fun u x hu => h2 u x (h1 u x hu)

theorem Ext.update {F : Vtx s M h → Option (Fin n)} {v : Vtx s M h} (hv : F v = none)
    (d : Fin n) : Ext F (Function.update F v (some d)) := by
  intro u x hu
  have huv : u ≠ v := by rintro rfl; rw [hv] at hu; exact absurd hu (by simp)
  rw [Function.update_of_ne huv]; exact hu

theorem Ext.ne_none {F F' : Vtx s M h → Option (Fin n)} (hE : Ext F F') {u : Vtx s M h}
    (hu : F u ≠ none) : F' u ≠ none := by
  obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.1 hu
  rw [hE u x hx]; simp

/-- The number of coloured vertices. -/
noncomputable def cnt (F : Vtx s M h → Option (Fin n)) : ℕ :=
  (Finset.univ.filter (fun v => F v ≠ none)).card

theorem cnt_update (F : Vtx s M h → Option (Fin n)) (v : Vtx s M h) (c : Fin n) :
    cnt (Function.update F v (some c)) ≤ cnt F + 1 := by
  unfold cnt
  calc _ ≤ (insert v (Finset.univ.filter (fun u => F u ≠ none))).card := by
        apply Finset.card_le_card
        intro u hu
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert] at hu ⊢
        by_cases huv : u = v
        · left; exact huv
        · right; rwa [Function.update_of_ne huv] at hu
    _ ≤ _ := Finset.card_insert_le _ _

theorem cnt_empty : cnt (empty n : Vtx s M h → Option (Fin n)) = 0 := by
  simp [cnt, GameColor.empty]

/-- A fresh pair exists when few vertices are coloured. -/
theorem exists_fresh (hs : 2 ≤ s) (F : Vtx s M h → Option (Fin n))
    (hK : (s - 1) * cnt F < M) :
    ∃ i : Fin M, (∀ b, F (.pt i b) = none) ∧
      ∀ u, (graph s M h).Adj (.pt i false) u → F u = none := by
  have hbig : ((Finset.univ.filter (fun u => F u ≠ none)).biUnion spoil).card ≤
      (Finset.univ.filter (fun u => F u ≠ none)).card * (s - 1) :=
    Finset.card_biUnion_le_card_mul _ _ _ (fun v _ => card_spoil_le hs v)
  by_contra hcon
  push_neg at hcon
  have hall : (Finset.univ : Finset (Fin M)) ⊆
      (Finset.univ.filter (fun u => F u ≠ none)).biUnion spoil := by
    intro i _
    rw [Finset.mem_biUnion]
    by_cases hpt : ∀ b, F (.pt i b) = none
    · obtain ⟨u, hu, hFu⟩ := hcon i hpt
      exact ⟨u, by simp [hFu], mem_spoil_of_adj_pt hu⟩
    · push_neg at hpt
      obtain ⟨b, hb⟩ := hpt
      exact ⟨.pt i b, by simp [hb], by simp [spoil]⟩
  have h1 := Finset.card_le_card hall
  simp only [Finset.card_univ, Fintype.card_fin] at h1
  have h2 : M ≤ (s - 1) * cnt F := by
    rw [Nat.mul_comm]; exact h1.trans hbig
  omega

theorem exists_none (hs : 2 ≤ s) (F : Vtx s M h → Option (Fin n))
    (hK : (s - 1) * cnt F < M) : ∃ v, F v = none := by
  obtain ⟨i, hi, -⟩ := exists_fresh hs F hK
  exact ⟨.pt i false, hi false⟩

/-- Alice to move: it is enough to win after each of her legal moves. -/
theorem alice_turn {F : Vtx s M h → Option (Fin n)} (hu : ∃ v, F v = none)
    (hall : ∀ v c, Legal (graph s M h) n F v c →
      BobWins (graph s M h) n .bob (Function.update F v (some c))) :
    BobWins (graph s M h) n .alice F := by
  by_cases hmv : ∃ v c, Legal (graph s M h) n F v c
  · exact BobWins.alice hmv hall
  · push_neg at hmv
    exact BobWins.stuck hu hmv

/-- Bob handles the remaining colours, one fresh pair each. -/
theorem process (hs : 2 ≤ s) (hn : n = 2 * s + 2) (hM : (s - 1) * (8 * s + 7) < M)
    (hpost : ∀ (F : Vtx s M h → Option (Fin n)) c₀ I, PostSetup F c₀ I →
      BobWins (graph s M h) n .bob F) :
    ∀ (m : ℕ) (F : Vtx s M h → Option (Fin n)) (c₀ : Fin n) (D : Finset (Fin M))
      (P : Finset (Fin n)),
      Proper F → F .ctr = some c₀ → c₀ ∉ P → D.card = P.card →
      (∀ i ∈ D, ∀ b, F (.pt i b) ≠ none) →
      (∀ c ∈ P, ∃ i ∈ D, ∃ b, F (.pt i b) = some c) →
      cnt F ≤ 4 * D.card + 3 →
      ((Finset.univ.erase c₀) \ P).card = m → BobWins (graph s M h) n .bob F := by
  intro m
  induction m with
  | zero =>
    intro F c₀ D P hPr hp hc0 hDP hcol hcov hfew hm
    have hPU : P ⊆ Finset.univ.erase c₀ := fun x hx =>
      Finset.mem_erase.2 ⟨by rintro rfl; exact hc0 hx, Finset.mem_univ _⟩
    have hsub : Finset.univ.erase c₀ ⊆ P := by
      rw [Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset] at hm; exact hm
    have hUc : (Finset.univ.erase c₀).card = 2 * s + 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
      omega
    have h1 := Finset.card_le_card hsub
    have h3 := Finset.card_le_card hPU
    exact hpost F c₀ D
      { hp := hp
        hI := by omega
        hcol := hcol
        hcov := fun c hc => hcov c (hsub (Finset.mem_erase.2 ⟨hc, Finset.mem_univ _⟩))
        hfew := by have : cnt F ≤ 4 * D.card + 3 := hfew; unfold cnt at this; omega }
  | succ m ih =>
    intro F c₀ D P hPr hp hc0 hDP hcol hcov hfew hm
    have hPU : P ⊆ Finset.univ.erase c₀ := fun x hx =>
      Finset.mem_erase.2 ⟨by rintro rfl; exact hc0 hx, Finset.mem_univ _⟩
    obtain ⟨c, hc⟩ : ((Finset.univ.erase c₀) \ P).Nonempty := by
      rw [← Finset.card_pos, hm]; omega
    rw [Finset.mem_sdiff, Finset.mem_erase] at hc
    obtain ⟨⟨hcc0, -⟩, hcP⟩ := hc
    have hUc : (Finset.univ.erase c₀).card = 2 * s + 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
      omega
    have hcPU : insert c P ⊆ Finset.univ.erase c₀ :=
      Finset.insert_subset_iff.2 ⟨Finset.mem_erase.2 ⟨hcc0, Finset.mem_univ _⟩, hPU⟩
    have hs1 := Finset.card_sdiff_add_card_eq_card hPU
    have hs2 := Finset.card_sdiff_add_card_eq_card hcPU
    have hins : (insert c P).card = P.card + 1 := Finset.card_insert_of_notMem hcP
    have hm' : ((Finset.univ.erase c₀) \ insert c P).card = m := by omega
    have hDle : D.card ≤ 2 * s := by omega
    obtain ⟨i, hi0, hiN⟩ := exists_fresh hs F
      (lt_of_le_of_lt (Nat.mul_le_mul_left (s - 1) (by omega : cnt F ≤ 8 * s + 7)) hM)
    have hiD : i ∉ D := fun hiD => hcol i hiD false (hi0 false)
    have hiDc : (insert i D).card = D.card + 1 := Finset.card_insert_of_notMem hiD
    have hDcard : (insert i D).card = (insert c P).card := by
      rw [Finset.card_insert_of_notMem hiD, hins, hDP]
    have hc0' : c₀ ∉ insert c P := by
      rw [Finset.mem_insert]; rintro (e | e)
      · exact hcc0 e.symm
      · exact hc0 e
    -- Bob colours one point of the fresh pair with c
    have hL1 : Legal (graph s M h) n F (.pt i false) c :=
      ⟨hi0 false, fun w hw => by rw [hiN w hw]; simp⟩
    refine BobWins.bob (.pt i false) c hL1 ?_
    have hE1 : Ext F (Function.update F (.pt i false) (some c)) := Ext.update (hi0 false) c
    have hF1c : Function.update F (.pt i false) (some c) (.pt i false) = some c := by simp
    have hF1t : Function.update F (.pt i false) (some c) (.pt i true) = none := by
      rw [Function.update_of_ne (by simp)]; exact hi0 true
    have hPr1 := hPr.update hL1
    have hcnt1 := cnt_update F (.pt i false) c
    -- what remains once the pair is complete
    have finish : ∀ F' : Vtx s M h → Option (Fin n), Proper F' →
        Ext (Function.update F (.pt i false) (some c)) F' → F' (.pt i true) ≠ none →
        cnt F' ≤ 4 * (insert i D).card + 3 → BobWins (graph s M h) n .bob F' := by
      intro F' hPr' hE' hti hcnt
      have hEF := hE1.trans hE'
      refine ih F' c₀ (insert i D) (insert c P) hPr' (hEF _ _ hp) hc0' hDcard ?_ ?_ hcnt hm'
      · intro j hj b
        rw [Finset.mem_insert] at hj
        rcases hj with rfl | hj
        · cases b
          · rw [hE' _ _ hF1c]; simp
          · exact hti
        · exact hEF.ne_none (hcol j hj b)
      · intro x hx
        rw [Finset.mem_insert] at hx
        rcases hx with rfl | hx
        · exact ⟨i, Finset.mem_insert_self _ _, false, hE' _ _ hF1c⟩
        · obtain ⟨j, hj, b, hb⟩ := hcov x hx
          exact ⟨j, Finset.mem_insert_of_mem hj, b, hEF _ _ hb⟩
    refine alice_turn ⟨.pt i true, hF1t⟩ ?_
    intro v d hL2
    by_cases hv : v = .pt i true
    · -- Alice completes the pair herself
      subst hv
      have hcnt2 := cnt_update (Function.update F (.pt i false) (some c)) (.pt i true) d
      exact finish _ (hPr1.update hL2) (Ext.update hF1t d) (by simp) (by omega)
    · -- Bob completes the pair with c₀
      set F2 := Function.update (Function.update F (.pt i false) (some c)) v (some d) with hF2
      have hE2 : Ext (Function.update F (.pt i false) (some c)) F2 := Ext.update hL2.1 d
      have hPr2 : Proper F2 := hPr1.update hL2
      have hF2t : F2 (.pt i true) = none := by
        rw [hF2, Function.update_of_ne (Ne.symm hv)]; exact hF1t
      have hF2p : F2 .ctr = some c₀ := hE2 _ _ (hE1 _ _ hp)
      have hL3 : Legal (graph s M h) n F2 (.pt i true) c₀ :=
        ⟨hF2t, fun w hw => hPr2 .ctr w c₀ (adj_ctr_of_adj_pt hw) hF2p⟩
      refine BobWins.bob (.pt i true) c₀ hL3 ?_
      have hcnt2 : cnt F2 ≤ cnt (Function.update F (.pt i false) (some c)) + 1 :=
        cnt_update _ v d
      have hcnt3 := cnt_update F2 (.pt i true) c₀
      have hfresh3 : (s - 1) * cnt (Function.update F2 (.pt i true) (some c₀)) < M :=
        lt_of_le_of_lt (Nat.mul_le_mul_left (s - 1) (by omega)) hM
      refine alice_turn (exists_none hs _ hfresh3) ?_
      intro v' d' hL4
      have hcnt4 := cnt_update (Function.update F2 (.pt i true) (some c₀)) v' d'
      refine finish _ ((hPr2.update hL3).update hL4)
        (hE2.trans ((Ext.update hF2t c₀).trans (Ext.update hL4.1 d'))) ?_ (by omega)
      rw [Ext.update hL4.1 d' _ c₀ (by simp)]; simp

/-- Section 3 for general parameters: if Bob wins from every PostSetup position, he wins. -/
theorem bobWins_setup_gen (hs : 2 ≤ s) (hn : n = 2 * s + 2) (hM : (s - 1) * (8 * s + 7) < M)
    (hpost : ∀ (F : Vtx s M h → Option (Fin n)) c₀ I, PostSetup F c₀ I →
      BobWins (graph s M h) n .bob F) :
    BobWinsGame (graph s M h) n := by
  unfold BobWinsGame
  have hproc := process hs hn hM hpost
  refine alice_turn ⟨.ctr, rfl⟩ ?_
  intro v d hL
  have hcnt1 := cnt_update (empty n : Vtx s M h → Option (Fin n)) v d
  rw [cnt_empty] at hcnt1
  by_cases hv : v = .ctr
  · subst hv
    exact hproc _ _ d ∅ ∅ (Proper.empty.update hL) (by simp) (by simp) rfl (by simp) (by simp)
      (by simp; omega) rfl
  · obtain ⟨c₀, hc₀⟩ := Fintype.exists_ne_of_one_lt_card (by simp; omega) d
    have hctr : Function.update (empty n) v (some d) (.ctr : Vtx s M h) = none := by
      rw [Function.update_of_ne (Ne.symm hv)]; rfl
    have hL2 : Legal (graph s M h) n (Function.update (empty n) v (some d)) .ctr c₀ := by
      refine ⟨hctr, fun w _ hw => ?_⟩
      by_cases hwv : w = v
      · subst hwv; simp at hw; exact hc₀ hw.symm
      · rw [Function.update_of_ne hwv] at hw; simp [GameColor.empty] at hw
    refine BobWins.bob .ctr c₀ hL2 ?_
    have hcnt2 := cnt_update (Function.update (empty n) v (some d)) .ctr c₀
    refine alice_turn (exists_none hs _
      (lt_of_le_of_lt (Nat.mul_le_mul_left (s - 1) (by omega)) hM)) ?_
    intro v' d' hL3
    have hcnt3 := cnt_update (Function.update (Function.update (empty n) v (some d)) .ctr (some c₀))
      v' d'
    have hE : Ext (Function.update (Function.update (empty n) v (some d)) .ctr (some c₀))
        (Function.update (Function.update (Function.update (empty n) v (some d)) .ctr
          (some c₀)) v' (some d')) := Ext.update hL3.1 d'
    exact hproc _ _ c₀ ∅ ∅ (((Proper.empty.update hL).update hL2).update hL3)
      (hE _ _ (by simp)) (by simp) rfl (by simp) (by simp) (by simp; omega) rfl

/-- Section 3 for the counterexample's parameters. -/
theorem bobWins_setup
    (hpost : ∀ (F : Vtx 50 100000 1000 → Option (Fin 102)) c₀ I, PostSetup F c₀ I →
      BobWins (graph 50 100000 1000) 102 .bob F) :
    BobWinsGame (graph 50 100000 1000) 102 :=
  bobWins_setup_gen (by norm_num) (by norm_num) (by norm_num) hpost

end Sec3
end GameColor
