module

public import GNW.TorusSixArcStripCfg

@[expose] public section

/-!
# 第 6.2 节：最小构形两臂顶点的简单性（GNW/TorusSixArcStrip.lean 用）

`X` 是两臂总长最小的构形（`Cfg.IsMin`）。
* `IsMin.L_vert_inj`、`IsMin.R_vert_inj`：同一臂上投影相同的顶点相同（`vert_shift`、`cut_vert` 更短）。
* `LR_vert`：左臂顶点与右臂顶点投影不同：对齐后 `h` 的两对值 `(x, x-1)`、`(y, y-1)` 两两至多差一给出 `x = y`，
  于是平移后的 `R.P (j+1)` 在 `L.v i` 处 `g = f F - i - 1`；`i ≥ 1` 时与 `L_g` 矛盾，`i = 0` 时与 `free` 矛盾。
-/

open Equiv Function

set_option linter.unusedSectionVars false

namespace GNW.CMap.TorusCoords

variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D} {τ : M.TorusCoords}

namespace SixData

variable {E : SixData τ}

namespace ArcCtx

namespace Cfg

variable {C : E.ArcCtx} {X : C.Cfg}

/-- 左臂顶点投影两两不同。 -/
lemma IsMin.L_vert_inj (hX : X.IsMin) {i i' : ℕ} (hi : i < X.L.len) (hi' : i' < X.L.len)
    (h : E.S.cut.vert (X.L.v i).1 = E.S.cut.vert (X.L.v i').1) : i = i' := by
  have key : ∀ {a b : ℕ}, a < b → b < X.L.len →
      E.S.cut.vert (X.L.v a).1 = E.S.cut.vert (X.L.v b).1 → False := by
    intro a b hab hb hv
    have ha : a < X.L.len := lt_trans hab hb
    have hua := (X.L.atL a ha).inStripD E.hS (X.L_inStrip ha.le)
    have hub := (X.L.atL b hb).inStripD E.hS (X.L_inStrip hb.le)
    obtain ⟨t, ht⟩ := C.vert_shift hua hub hv
    obtain ⟨L', hlen, -, hv'⟩ := X.L.cut_vert E.hS X.hF (fun Y t hY => C.f_shift hY t)
      (fun Y t hY => by
        obtain ⟨k, rfl⟩ := hY
        exact ⟨k + t * (E.n + 1), (lGap_add_zsmul k t).symm⟩)
      (fun _ _ _ hY hYu hZu => C.f_atV hY hYu hZu) hab hb ht
    have h1 : 1 ≤ L'.len := by omega
    have := hX.L_le L' h1 (hv' 0 (Nat.zero_le _))
    omega
  rcases lt_trichotomy i i' with hlt | heq | hgt
  · exact (key hlt hi' h).elim
  · exact heq
  · exact (key hgt hi h.symm).elim

/-- 右臂顶点投影两两不同。 -/
lemma IsMin.R_vert_inj (hX : X.IsMin) {j j' : ℕ} (hj : j < X.R.len) (hj' : j' < X.R.len)
    (h : E.S.cut.vert (X.R.v j).1 = E.S.cut.vert (X.R.v j').1) : j = j' := by
  have key : ∀ {a b : ℕ}, a < b → b < X.R.len →
      E.S.cut.vert (X.R.v a).1 = E.S.cut.vert (X.R.v b).1 → False := by
    intro a b hab hb hv
    have ha : a < X.R.len := lt_trans hab hb
    have hua := (X.R.atL a ha).inStripD E.hS (X.R_inStrip ha.le)
    have hub := (X.R.atL b hb).inStripD E.hS (X.R_inStrip hb.le)
    obtain ⟨t, ht⟩ := C.vert_shift hua hub hv
    obtain ⟨R', hlen, -, -⟩ := X.R.cut_vert E.hS X.hF (fun Y t hY => C.g_shift hY t)
      (fun Y t hY => by
        obtain ⟨k, rfl⟩ := hY
        exact ⟨k + t * (E.n + 1), (rGap_add_zsmul E.a k t).symm⟩)
      (fun _ _ _ hY hYu hZu => C.g_atV hY hYu hZu) hab hb ht
    have := hX.R_le R'
    omega
  rcases lt_trichotomy j j' with hlt | heq | hgt
  · exact (key hlt hj' h).elim
  · exact heq
  · exact (key hgt hj h.symm).elim

variable (X)

/-- 左臂顶点与右臂顶点投影不同。 -/
lemma LR_vert {i j : ℕ} (hi : i < X.L.len) (hj : j < X.R.len) :
    E.S.cut.vert (X.L.v i).1 ≠ E.S.cut.vert (X.R.v j).1 := by
  intro hv
  have hLi := X.L_inStrip hi.le
  have hLi1 := X.L_inStrip (Nat.succ_le_of_lt hi)
  have hRj := X.R_inStrip hj.le
  have hRj1 := X.R_inStrip (Nat.succ_le_of_lt hj)
  have hu := (X.L.atL i hi).inStripD E.hS hLi
  have hw := (X.R.atL j hj).inStripD E.hS hRj
  obtain ⟨t, ht⟩ := C.vert_shift hw hu hv.symm
  set w := t • τ.curveCls E.S with hwdef
  have hA0 : τ.AtV E.S (τ.sshift E.S w (X.R.P j)) (X.L.v i) :=
    ((X.R.atL j hj).translate w).congr ht
  have hA1 : τ.AtV E.S (τ.sshift E.S w (X.R.P (j + 1))) (X.L.v i) :=
    ((X.R.atR j hj).translate w).congr ht
  have hS0 : τ.InStrip E.S (τ.sshift E.S w (X.R.P j)) := InStrip.sshift_zsmul E.hS hRj t
  have hS1 : τ.InStrip E.S (τ.sshift E.S w (X.R.P (j + 1))) := InStrip.sshift_zsmul E.hS hRj1 t
  have eh0 := C.h_shift hRj t
  have eh1 := C.h_shift hRj1 t
  have eg1 := C.g_shift hRj1 t
  rw [← hwdef] at eh0 eh1 eg1
  rw [X.R_h hj.le] at eh0
  rw [X.R_h (Nat.succ_le_of_lt hj)] at eh1
  rw [X.R_g (Nat.succ_le_of_lt hj)] at eg1
  have hLh0 := X.L_h hi.le
  have hLh1 := X.L_h (Nat.succ_le_of_lt hi)
  have d1 := C.h_atV hLi (X.L.atL i hi) hA1
  have d2 := C.h_atV hS0 hA0 (X.L.atR i hi)
  rw [hLh0, eh1] at d1
  rw [eh0, hLh1] at d2
  rw [abs_le] at d1 d2
  push_cast at d1 d2 eg1
  have hx : τ.fL E.S X.F - (i : ℤ) = τ.fL E.S X.F - (j : ℤ) + t * (E.n + 1) := by
    linarith [d1.1, d1.2, d2.1, d2.2]
  have hg : τ.gR E.S E.a (τ.sshift E.S w (X.R.P (j + 1))) = τ.fL E.S X.F - i - 1 := by
    rw [eg1]; linarith
  rcases Nat.eq_zero_or_pos i with rfl | hpos
  · have := X.free _ hA1
    rw [hg] at this
    push_cast at this
    linarith
  · have hLg := X.L_g hpos hi.le
    have d3 := C.g_atV hLi (X.L.atL i hi) hA1
    rw [hg, abs_le] at d3
    linarith [d3.1, d3.2]

end Cfg

end ArcCtx

end SixData

end GNW.CMap.TorusCoords
