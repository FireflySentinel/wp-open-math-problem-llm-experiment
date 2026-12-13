module

public import GNW.TorusHomology
public import GNW.EmbeddingCut

@[expose] public section

/-!
# 条带（PROOF.md 3.1 末、3.2）：定义

环面地图 `M`、坐标 `τ`、简单闭曲线 `S : M.VFCurve n`（只在顶点处碰图）。沿 `S` 切开得圆柱
`S.cut`，它的普覆就是条带。这里不另造地图，直接用 `τ.cover` 的半边 `p = (d, z)`（`z` 是 `d` 的尾在
普覆中的位置）：

* `CylStep`、`CylReach`：在条带里走一步（在圆柱 `S.cut` 中绕顶点转一格 `(d, z) ↦ (S.cut.σ d, z)`，或沿边
  `τ.cover.α`）与可达。`S` 经过的顶点在圆柱中有两份（`L` 侧是扇区 `S.sector i` 那份，`R` 侧是另一份），
  条带里不会从一份转到另一份。
* 条带面 `SFace = τ.cover.Face × S.cut.Face`：普覆面连同圆柱面。`S` 经过的面被分成两半，两半的圆柱面
  分别是 `L` 洞 `S.cut.cornerFace (S.outC 0)` 与 `R` 洞 `S.cut.cornerFace (S.inC 0)`，所以这一对把两半分开。
  半边 `p` 左侧（`face p`）的条带面是 `sface p`。
* `stripGraph`：条带面在同一个条带顶点（位置相同、在圆柱中同顶点，`SameSV`）处相邻；`sdist` 是面距
  （经过共同顶点算一步；`S` 经过的顶点只用当前一侧的扇区）。
* `S` 的提升：`sPos k` 是第 `k` 个经过点（`k : ℤ`，取 `S` 的第 `k mod (n+1)` 个顶点）在普覆中的位置，
  `sPos (k + 1) = sPos k + segDisp S k`，`sPos (k + (n+1)) = sPos k + curveCls S`。
* 间隙：`lGap k` 是第 `k` 个经过点与第 `k+1` 个经过点之间、`L` 侧的那半个面（`S` 的第 `k` 段所在面）；
  `rGap T k` 是平移 `T` 以后、`R` 侧的那半个面。

面高的表、`f`、`g`、`h` 见 GNW/TorusStripHeight.lean；条带中路径的交数见 GNW/TorusStripWalk.lean。
-/

open Equiv Function

set_option linter.unusedSectionVars false

namespace GNW.CMap

variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D}

/-- 第 `k` 个经过点的下标（`k : ℤ` 模 `n+1`）。 -/
def sIdx (n : ℕ) (k : ℤ) : Fin (n + 1) :=
  ⟨(k % ((n : ℤ) + 1)).toNat, by
    have h0 : 0 ≤ k % ((n : ℤ) + 1) := Int.emod_nonneg _ (by omega)
    have h1 : k % ((n : ℤ) + 1) < (n : ℤ) + 1 := Int.emod_lt_of_pos _ (by omega)
    omega⟩

lemma sIdx_val (n : ℕ) (k : ℤ) : ((sIdx n k : ℕ) : ℤ) = k % ((n : ℤ) + 1) := by
  have h0 : 0 ≤ k % ((n : ℤ) + 1) := Int.emod_nonneg _ (by omega)
  simp [sIdx, Int.toNat_of_nonneg h0]

namespace VFCurve

variable {n : ℕ} (S : M.VFCurve n)

/-- 半边在 `S` 的某个扇区里（`L` 侧）。 -/
def InSec (d : D) : Prop := ∃ i, d ∈ S.sector i

instance : DecidablePred S.InSec := fun _ => Fintype.decidableExistsFintype

/-- 扇区示性函数。 -/
def secInd (d : D) : ℤ := if S.InSec d then 1 else 0

end VFCurve

namespace TorusCoords

variable (τ : M.TorusCoords) {n : ℕ} (S : M.VFCurve n)

/-! ## 条带中的走法 -/

/-- 条带中的一步：在圆柱 `S.cut` 中绕顶点转一格，或沿边走到普覆中的另一端。 -/
def CylStep (p q : D × ℤ × ℤ) : Prop := q = (S.cut.σ p.1, p.2) ∨ q = τ.cover.α p

/-- 条带中可达。 -/
def CylReach : D × ℤ × ℤ → D × ℤ × ℤ → Prop := Relation.ReflTransGen (τ.CylStep S)

/-- 同一个条带顶点：位置相同，且在圆柱 `S.cut` 中同顶点。 -/
def SameSV (p q : D × ℤ × ℤ) : Prop := p.2 = q.2 ∧ S.cut.σ.SameCycle p.1 q.1

/-! ## 条带面与面距 -/

/-- 条带面：普覆面连同圆柱面（被 `S` 经过的面的两半由圆柱面区分）。 -/
abbrev SFace := τ.cover.Face × S.cut.Face

/-- 半边 `p` 左侧的条带面。 -/
def sface (p : D × ℤ × ℤ) : τ.SFace S := (τ.cover.face p, S.cut.face p.1)

/-- 条带面 `X` 在半边 `p` 的尾处：`X` 是 `p` 两侧的面之一。 -/
def SAt (X : τ.SFace S) (p : D × ℤ × ℤ) : Prop := X = τ.sface S p ∨ X = τ.sface S (τ.cover.α p)

/-- 条带面的相邻：不同，且在同一个条带顶点处。 -/
def SAdj (X Y : τ.SFace S) : Prop :=
  X ≠ Y ∧ ∃ p q, SameSV S p q ∧ τ.SAt S X p ∧ τ.SAt S Y q

lemma SameSV.symm {p q : D × ℤ × ℤ} (h : SameSV S p q) : SameSV S q p := ⟨h.1.symm, h.2.symm⟩

/-- 条带面的相邻图。 -/
def stripGraph : SimpleGraph (τ.SFace S) where
  Adj := τ.SAdj S
  symm := ⟨fun _ _ ⟨hne, p, q, hpq, hX, hY⟩ => ⟨hne.symm, q, p, hpq.symm, hY, hX⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- 条带面距（经过共同的条带顶点算一步）。 -/
noncomputable def sdist (X Y : τ.SFace S) : ℕ := (τ.stripGraph S).dist X Y

/-! ## `S` 的提升与间隙 -/

/-- 第 `k` 个经过点在普覆中的位置。 -/
noncomputable def sPos (k : ℤ) : ℤ × ℤ :=
  (k / ((n : ℤ) + 1)) • τ.curveCls S +
    ∑ i ∈ Finset.range (k % ((n : ℤ) + 1)).toNat, τ.segDisp S (sIdx n i)

/-- `L` 侧的间隙 `L[k]`：第 `k` 个经过点之后、`S` 第 `k` 段所在面的 `L` 侧那一半。 -/
noncomputable def lGap (k : ℤ) : τ.SFace S := τ.sface S (τ.cover.α (S.outC (sIdx n k), τ.sPos S k))

/-- 平移 `T` 后 `R` 侧的间隙 `R[k]`：`S + T` 的第 `k` 个经过点之后、第 `k` 段所在面的 `R` 侧那一半。 -/
noncomputable def rGap (T : ℤ × ℤ) (k : ℤ) : τ.SFace S := τ.sface S (M.σ (S.outC (sIdx n k)), τ.sPos S k + T)

/-! ## 函数在条带上 1-Lipschitz -/

/-- 普覆面上的函数在条带面图上 1-Lipschitz（只看普覆面分量）。 -/
def SLip (ψ : τ.cover.Face → ℤ) : Prop := ∀ X Y, (τ.stripGraph S).Adj X Y → |ψ X.1 - ψ Y.1| ≤ 1

/-- 条带面上的函数 1-Lipschitz。 -/
def SLip' (ψ : τ.SFace S → ℤ) : Prop := ∀ X Y, (τ.stripGraph S).Adj X Y → |ψ X - ψ Y| ≤ 1

end TorusCoords

end GNW.CMap
