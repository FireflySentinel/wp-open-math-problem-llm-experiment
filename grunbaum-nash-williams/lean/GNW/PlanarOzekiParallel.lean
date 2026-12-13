module

public import GNW.PlanarParallel
public import GNW.PlanarOzekiStep1

@[expose] public section

/-!
# `B*` 里哪些分支能碰到 `T`（用于 Ozeki 主体 Claim 3 之后的 `B*`）

`X : P.OzStep1`，`R = S ∪ T`（`S = c 0 .. c j`），`G − R` 的分支即 Ozeki 的非平凡 `C[x, u1] ∪ T_H`-桥。

* `OzStep1.parallel_T`：两个不同分支都以 `c a`、`c b`（`a < b ≤ j`）为附着点，则至多一个在 `T` 上有附着点。
  所以在 `S` 上附着点同为 `{x_B, y_B}` 的平行分支合起来在 `T` 上的附着点就是其中一个分支的，`≤ 2`（`hT2`）。
* `OzStep1.inside_no_T`：分支 `B` 碰到 `c a`、`c b`（`a < b ≤ j`），另一分支碰到 `c m`（`a < m < b`），
  则后者在 `T` 上没有附着点。

所有者：b 组 J2。
-/

open Classical

namespace GNW

namespace PGraph

variable {V : Type*} {P : PGraph V}

namespace OzStep1

variable (X : P.OzStep1)

lemma T_mem_R {z : V} (hz : z ∈ X.T) : z ∈ X.R :=
  Finset.mem_union_right _ (List.mem_toFinset.2 hz)

lemma T_not_mem_S {z : V} (hz : z ∈ X.T) : z ∉ X.S := X.not_mem_S_of_mem_K (X.hTK z hz)

lemma c_mem_S {t : ℕ} (ht : t ≤ X.j) : P.faceSeq X.u0 X.v0 t ∈ X.S :=
  P.mem_outerSeg.2 ⟨t, ht, rfl⟩

lemma c_mem_R {t : ℕ} (ht : t ≤ X.j) : P.faceSeq X.u0 X.v0 t ∈ X.R :=
  Finset.mem_union_left _ (X.c_mem_S ht)

/-- `T` 上的点沿 `T` 走到 `u2 = c (j+1)`。 -/
lemma reach_u2 {A : Set V} (hA : ∀ x ∈ X.T, x ∈ A) {z : V} (hz : z ∈ X.T) :
    P.ReachIn A z (P.faceSeq X.u0 X.v0 (X.j + 1)) := by
  obtain ⟨T', hT'⟩ := List.head?_eq_some_iff.1 X.hT.2.1
  have hch : (P.faceSeq X.u0 X.v0 (X.j + 1) :: T').IsChain P.adj := by
    rw [← hT']; exact X.hT.1.2.1
  have hzT : z ∈ P.faceSeq X.u0 X.v0 (X.j + 1) :: T' := by rw [← hT']; exact hz
  exact P.reachIn_symm (P.reachIn_of_mem_isChain T' _ hch
    (fun x hx => hA x (by rw [hT']; exact hx)) z hzT)

/-- 分支在 `T` 上有附着点时，分支里有一点经 `T` 走到 `u2`，途中只经过这一点、`T` 上的点。 -/
lemma reach_u2_of_att {A : Set V} (hA : ∀ x ∈ X.T, x ∈ A) {r : V}
    (hT : ∃ z ∈ X.T, z ∈ P.att X.R r) (hcomp : ∀ d ∈ P.comp X.R r, d ∈ A) :
    ∃ d ∈ P.comp X.R r, P.ReachIn A d (P.faceSeq X.u0 X.v0 (X.j + 1)) := by
  obtain ⟨z, hzT, hz⟩ := hT
  obtain ⟨-, d, hd, hdz⟩ := P.mem_att.1 hz
  exact ⟨d, hd, Relation.ReflTransGen.head ⟨hdz, hcomp d hd, hA z hzT⟩ (X.reach_u2 hA hzT)⟩

/-- 平行分支：两个不同分支都以 `c a`、`c b`（`a < b ≤ j`）为附着点时，不能都在 `T` 上有附着点。 -/
theorem parallel_T {u w : V} (hw : w ∉ P.comp X.R u) {a b : ℕ} (hab : a < b) (hbj : b ≤ X.j)
    (hua : P.faceSeq X.u0 X.v0 a ∈ P.att X.R u) (hub : P.faceSeq X.u0 X.v0 b ∈ P.att X.R u)
    (hwa : P.faceSeq X.u0 X.v0 a ∈ P.att X.R w) (hwb : P.faceSeq X.u0 X.v0 b ∈ P.att X.R w)
    (huT : ∃ z ∈ X.T, z ∈ P.att X.R u) (hwT : ∃ z ∈ X.T, z ∈ P.att X.R w) : False := by
  have hd := P.comp_disjoint_of_not_mem hw
  have hjn := X.hjn
  have harc : ∀ t, a ≤ t → t ≤ b → P.faceSeq X.u0 X.v0 t ∈ X.R := fun t _ ht =>
    X.c_mem_R (by omega)
  have hTA : ∀ {r' : V}, ∀ x ∈ X.T, x ∈ {z | z ∉ P.comp X.R r' ∧
      ∀ t, a ≤ t → t ≤ b → z ≠ P.faceSeq X.u0 X.v0 t} := by
    intro r' x hx
    refine ⟨P.not_mem_comp_of_mem (X.T_mem_R hx), fun t _ ht e => X.T_not_mem_S hx ?_⟩
    rw [e]; exact X.c_mem_S (by omega)
  have hcA : ∀ {r r' : V}, Disjoint (P.comp X.R r) (P.comp X.R r') → ∀ d ∈ P.comp X.R r,
      d ∈ {z | z ∉ P.comp X.R r' ∧ ∀ t, a ≤ t → t ≤ b → z ≠ P.faceSeq X.u0 X.v0 t} := by
    intro r r' hdr d hd'
    refine ⟨fun h => Finset.disjoint_left.1 hdr hd' h, fun t h1 h2 e => ?_⟩
    exact P.not_mem_of_mem_comp hd' (by rw [e]; exact harc t h1 h2)
  obtain ⟨du, hdu, hq1⟩ := X.reach_u2_of_att hTA huT (hcA hd)
  obtain ⟨dw, hdw, hq2⟩ := X.reach_u2_of_att hTA hwT (hcA hd.symm)
  exact P.faceCycle_parallel_bridges X.hC X.R hw hab (by omega) harc hua hub hwa hwb hdu hdw
    hq1 hq2

/-- 被包住的分支：分支 `comp R u` 碰到 `c a`、`c b`（`a < b ≤ j`），另一分支 `comp R w` 碰到 `c m`
（`a < m < b`），则 `comp R w` 在 `T` 上没有附着点。 -/
theorem inside_no_T {u w : V} (hw : w ∉ P.comp X.R u) {a m b : ℕ} (ham : a < m) (hmb : m < b)
    (hbj : b ≤ X.j) (hua : P.faceSeq X.u0 X.v0 a ∈ P.comp X.R u ∪ P.att X.R u)
    (hub : P.faceSeq X.u0 X.v0 b ∈ P.comp X.R u ∪ P.att X.R u)
    (hwm : P.faceSeq X.u0 X.v0 m ∈ P.comp X.R w ∪ P.att X.R w)
    (hwT : ∃ z ∈ X.T, z ∈ P.att X.R w) : False := by
  have hd := P.comp_disjoint_of_not_mem hw
  have hjn := X.hjn
  have hinj := X.hC.2.2.2
  set B : Set V := {z | z ∉ P.comp X.R u ∧ z ≠ P.faceSeq X.u0 X.v0 a ∧
    z ≠ P.faceSeq X.u0 X.v0 b} with hBdef
  have hRB : ∀ z ∈ X.R, z ∉ P.comp X.R u := fun z hz => P.not_mem_comp_of_mem hz
  have hTB : ∀ x ∈ X.T, x ∈ B := by
    intro x hx
    refine ⟨hRB x (X.T_mem_R hx), fun e => X.T_not_mem_S hx ?_, fun e => X.T_not_mem_S hx ?_⟩
    · rw [e]; exact X.c_mem_S (by omega)
    · rw [e]; exact X.c_mem_S (by omega)
  have hwB : ∀ d ∈ P.comp X.R w, d ∈ B := by
    intro d hd'
    refine ⟨fun h => Finset.disjoint_left.1 hd h hd', fun e => ?_, fun e => ?_⟩
    · exact P.not_mem_of_mem_comp hd' (by rw [e]; exact X.c_mem_R (by omega))
    · exact P.not_mem_of_mem_comp hd' (by rw [e]; exact X.c_mem_R (by omega))
  have hmB : P.faceSeq X.u0 X.v0 m ∈ B := by
    refine ⟨hRB _ (X.c_mem_R (by omega)), fun e => ?_, fun e => ?_⟩
    · have := hinj m a (by omega) (by omega) e; omega
    · have := hinj m b (by omega) (by omega) e; omega
  -- `c m` 进入分支 `w`，在分支里走到碰 `T` 的点，再沿 `T` 到 `u2`
  obtain ⟨d, hd', hdu2⟩ := X.reach_u2_of_att hTB hwT hwB
  obtain ⟨x', hx', hxm⟩ := P.exists_adj_of_mem_comp_union_att hwm
  have h1 : P.ReachIn B (P.faceSeq X.u0 X.v0 m) x' := by
    rcases hxm with rfl | h
    · exact P.reachIn_refl B _
    · exact P.reachIn_of_adj (P.adj_symm h) hmB (hwB x' hx')
  have h2 : P.ReachIn B x' d := P.reachIn_mono (fun z hz => hwB z hz) (P.reachIn_of_mem_comp hx' hd')
  obtain ⟨q, hq, hqB⟩ := P.exists_isPathFT_of_reachIn
    (P.reachIn_trans (P.reachIn_trans h1 h2) hdu2) (P.mem_verts_of_mem_comp_union_att hwm) hmB
  exact P.faceCycle_bridge_enclosed X.hC X.R ham hmb (by omega) (o := X.j + 1)
    (Or.inr ⟨by omega, hjn⟩) hua hub hq (fun z hz => (hqB z hz).1) (fun h => (hqB _ h).2.1 rfl)
    (fun h => (hqB _ h).2.2 rfl)

end OzStep1

end PGraph

end GNW
