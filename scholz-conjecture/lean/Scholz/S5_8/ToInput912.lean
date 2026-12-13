module

public import Mathlib
public import Scholz.S5_8.Sec1011
public import Scholz.S9_12.Glue2

@[expose] public section

/-!
# 第 5–8 节汇总到第 9–12 节的总出口：`false_of_PathData`

给定 `PathData T i0` 及第 5 节的坐标、`Vec18Out`、低高端分界 `i0`（`2 ≤ i0`）、
`Low T C i0`、无常数项列的 `ColHyp` 及列数界，组装 `Input912` 并调用
`Scholz.S9_12.Input912.false_of_input` 推出矛盾 `False`。
-/

open Finset

namespace Scholz.S58

namespace TruncData

open Scholz.S9_12 HiProj Sec8b Sec1011

/-- 由 `PathData T i0` 及第 5 节数据组装 `Input912` 并导出矛盾。 -/
theorem false_of_PathData {T : TruncData} {i0 : ℕ} (PD : PathData T i0)
    {C : Coords T.val PD.Rr} (H : Low T C i0) (Bd : T.TransferBounds PD.Rr)
    (hA1R : |T.val (T.A 1)| + 1 ≤ PD.Rr) (hA1 : 0 < T.val (T.A 1)) (hi02 : 2 ≤ i0)
    (V : Vec18Out (T.expData C) T.r)
    (hrc : ∀ e ∈ Hset (T.expData C) T.r, e.1 < i0 ∧ i0 ≤ e.2)
    (hcol_card : ((Hset (T.expData C) T.r).image Prod.snd).card ≤ 2 ^ 300 * K)
    (hColHyp : ∀ i, i0 ≤ i → i ≤ T.r → (0, i) ∉ Hset (T.expData C) T.r → ColHyp C i0 i) :
    False := by
  classical
  obtain ⟨HP⟩ := exists_HiProj PD H
  obtain ⟨S8⟩ := exists_Sec8Out PD HP H Bd hA1R hA1 hi02 V hrc hcol_card hColHyp
  have hB1 := bad1_props PD HP H Bd hA1R hA1 hi02 hrc hColHyp
  have hF := Ffam_props PD H Bd hA1R hA1 hi02 hrc hColHyp
  let inp : Input912 (Option (Sym2 T.r)) (Bnd PD) T.Term PD.Node PD.Ω (RL PD) (CL PD) PD.Gate PD.Node :=
    { D9 := D9Of PD HP H Bd hA1R hA1 hi02 V hrc hcol_card hColHyp
      hrowLow := fun e he => (hrc e he).1
      hcolHigh := fun e he => (hrc e he).2
      fe := S8.fe
      colOfB := S8.colOfB
      hBnd := card_Bnd_le PD
      Img := Img PD HP
      hImgFin := finiteDimensional_Img PD HP
      hImg := finrank_Img_le PD HP H Bd hA1R hA1 V hrc
      Qv := S8.Qv
      hQ1 := S8.hQ1
      hQz := S8.hQz
      hcentral := S8.hcentral
      Bad1 := Bad1 PD HP hi02
      Nv := Nv PD HP hi02
      hBad1High := hB1.1
      hN1 := hB1.2.1
      hN2 := hB1.2.2.1
      hNz := hB1.2.2.2.1
      hNimg := hB1.2.2.2.2
      Bad2 := Bad2 PD HP hi02
      Sl := Sl PD HP hi02
      colOfSlot := PD.gateCol
      hs := fun g => (PD.ht (PD.sparent g) : ℝ)
      δ := delta10 PD
      hsep := Sl_hsep PD HP H Bd hA1R hA1 hi02
      Exc := ∅
      hExc := by simp
      Xh := PD.Xh
      ht := fun x => (PD.ht x : ℝ)
      hXh := PD.hXh_card (eq22 H Bd hA1R hA1 PD V hrc)
      hBad2 := fun i hi => Or.inr (Finset.mem_filter.mp hi).2.2.2
      dp := PD.dp
      hdp := sum_dp_le PD hrc H.hi0
      GapRows := GapRows PD HP hi02
      hGap := card_GapRows_le PD HP hi02
      F := Ffam PD C hi02
      k := kVec PD C
      hFk := hF.1
      hFpos := hF.2.1
      hFbal := hF.2.2.1
      fo := foFun PD C hi02
      hfo := fun e hdom =>
        lt_of_lt_of_le (hF.2.2.2.1 e hdom.1.1 (by have := hdom.1.2.1; omega) hdom.1.2.2.2.2.2)
          (PD.nrun_le e.2)
      hfoAct := fun s i hdom => hF.2.2.2.2.1 s i hdom.1.1 hdom.1.2.2.2.2.2
      hHpos := hF.2.2.2.2.2.1
      rlab := rlabFun PD
      clab := clabFun PD
      rowOf := rowOfFun PD hi02
      colOf := colOfFun PD
      hrlab := fun i j π hπ hdom _ =>
        hrlab_proof PD HP H Bd hA1R hA1 hi02 V hrc hcol_card hColHyp hπ hdom
      hclab := fun i j π hπ hdom _ =>
        hclab_proof PD HP H Bd hA1R hA1 hi02 V hrc hcol_card hColHyp hπ hdom
      hRL := card_RL_le PD
      hCL := card_CL_le PD
      RM := mkRM PD C
      CM := mkCM PD HP H Bd hA1R hA1 hi02 V hrc hcol_card hColHyp
      hCMf := fun _ _ => rfl
      hCMk := fun _ _ => rfl
      hCMQ := fun _ _ _ _ => by unfold mkCM; ext π; simp only [Finset.mem_filter]; rfl
      hCMCmp := fun i j s hs => by
        rcases hs with ⟨e, hdom, rfl, hfo, he1⟩ | hz
        · left; refine ⟨?_, ?_⟩
          · rw [← he1]; exact hdom.1.1
          · rw [← he1]; exact hfo
        · right; exact hz }
  exact inp.false_of_input

end TruncData

end Scholz.S58
