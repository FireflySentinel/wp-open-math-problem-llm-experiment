module

public import GNW.PlanarBasic
public import GNW.PlanarGlue
public import GNW.PlanarFaceDelete
public import GNW.PlanarJordanFacts
public import GNW.PlanarOzeki

@[expose] public section

/-!
# 过渡：别的文件里要调用的定理（原样复述）

`faceCycle_noCross`、`twoConnected_faceCycle`（GNW/PlanarJordanFacts.lean）与 `ozeki_I`、`ozeki_I0`、
`ozeki_IIb`（GNW/PlanarOzeki.lean）的同名复述（加后缀 `'`），都由原定理一行得到。Y 的文件调用这里的名字。
所有者：b 组 Y。
-/

open Classical

namespace GNW

namespace PGraph

variable {V : Type*} (P : PGraph V)

/-- 同 `faceCycle_noCross`。 -/
theorem faceCycle_noCross' {u0 v0 : V} {n : ℕ} (hC : P.IsFaceCycle u0 v0 n) {i j k l : ℕ}
    (hij : i < j) (hjk : j < k) (hkl : k < l) (hl : l < n) {p q : List V}
    (hp : P.IsPathFT p (P.faceSeq u0 v0 i) (P.faceSeq u0 v0 k))
    (hq : P.IsPathFT q (P.faceSeq u0 v0 j) (P.faceSeq u0 v0 l)) : ∃ z, z ∈ p ∧ z ∈ q :=
  P.faceCycle_noCross hC hij hjk hkl hl hp hq

/-- 同 `twoConnected_faceCycle`。 -/
theorem twoConnected_faceCycle' (h2 : P.TwoConnected) {u v : V} (h : P.adj u v) :
    ∃ n, P.IsFaceCycle u v n :=
  P.twoConnected_faceCycle h2 h

/-- 同 `ozeki_I`。 -/
theorem ozeki_I' {u0 v0 x y a b : V} (h0 : P.adj u0 v0) (hx : P.OnFace u0 v0 x)
    (hy : y ∈ P.verts) (hyf : P.OnFace u0 v0 y) (hxy : x ≠ y) (hab : P.DartOnFace u0 v0 a b)
    (hpath : ∃ l, P.IsPathFT l x y ∧ UsesEdge l a b) :
    ∃ l, P.IsPathFT l x y ∧ UsesEdge l a b ∧ P.IsTutte l.toFinset ∧
      P.Controls l.toFinset {z | P.OnFace u0 v0 z} :=
  P.ozeki_I h0 hx hy hyf hxy hab hpath

/-- 同 `ozeki_I0`。 -/
theorem ozeki_I0' {u0 v0 x y : V} (h0 : P.adj u0 v0) (hx : P.OnFace u0 v0 x)
    (hy : y ∈ P.verts) (hyf : P.OnFace u0 v0 y) (hxy : x ≠ y) (hreach : P.ReachIn ↑P.verts x y) :
    ∃ l, P.IsPathFT l x y ∧ P.IsTutte l.toFinset ∧
      P.Controls l.toFinset {z | P.OnFace u0 v0 z} :=
  P.ozeki_I0 h0 hx hy hyf hxy hreach

/-- 同 `ozeki_IIb`。 -/
theorem ozeki_IIb' {u0 v0 z₁ z₂ : V} (h0 : P.adj u0 v0) {i j : ℕ} (hij : i < j)
    (hseg : P.SegInj u0 v0 i j) (hz₁ : P.OnFace u0 v0 z₁) (hz₂ : P.OnFace u0 v0 z₂)
    (hz₁Q : z₁ ∉ P.faceSeg u0 v0 i j) (hz₂Q : z₂ ∉ P.faceSeg u0 v0 i j) :
    ∃ l, P.IsPathFT l (P.faceSeq u0 v0 i) (P.faceSeq u0 v0 j) ∧ z₁ ∉ l ∧ z₂ ∉ l ∧
      P.IsTutte (l.toFinset ∪ {z₁, z₂}) ∧
      P.Controls (l.toFinset ∪ {z₁, z₂}) (P.faceSeg u0 v0 i j) :=
  P.ozeki_IIb h0 hij hseg hz₁ hz₂ hz₁Q hz₂Q

end PGraph

end GNW
