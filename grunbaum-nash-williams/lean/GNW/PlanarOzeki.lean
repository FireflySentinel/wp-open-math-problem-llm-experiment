module

public import GNW.PlanarBasic
public import GNW.PlanarOzekiII
public import GNW.PlanarOzekiMain
public import GNW.PlanarOzekiSplit
public import GNW.PlanarOzekiGen

@[expose] public section

/-!
# Ozeki 定理 2（Thomassen 定理的短证明）

K. Ozeki, *A shorter proof of Thomassen's theorem on Tutte paths in plane graphs*，定理 2。
外面是半边 `(u0, v0)` 所在的面；"`C` 上的点"即 `OnFace u0 v0`，"`C` 上的边"即其半边在该面上；
外面游走的子路用 `faceSeq u0 v0` 的一段下标表示。所有者：b 组 O。

证明：对顶点数做强归纳，同时证 (I)（一般形式 `OzekiGProp`：要求可以是无、外面上的边、外面上的点）
与 (II-a)、(II-b)。(I)：点数小于 3 时路本身即可；2 连通时用 `ozeki_I_twoConnected`
（外面是圈，不指定边或指定点时取外圈上的一条边）；否则按割点拆分（GNW/PlanarOzekiSplit.lean、GNW/PlanarOzekiGen.lean）。
(II) 用 `ozeki_IIa_of_I`、`ozeki_IIb_of_I`。
-/

open Classical

namespace GNW

namespace PGraph

variable {V : Type*} (P : PGraph V)

/-- 同时归纳的一步：对点数更少的图 (I)(II) 成立时，(I) 的一般形式对 `Q` 成立。 -/
theorem ozekiG_step (Q : PGraph V)
    (hIH : ∀ Q' : PGraph V, Q'.verts.card < Q.verts.card →
      OzekiGProp Q' ∧ OzekiIIaProp Q' ∧ OzekiIIbProp Q') : OzekiGProp Q := by
  have hIH' : ∀ Q' : PGraph V, Q'.verts.card < Q.verts.card →
      OzekiIProp Q' ∧ OzekiIIaProp Q' ∧ OzekiIIbProp Q' :=
    fun Q' h => ⟨ozekiI_of_G (hIH Q' h).1, (hIH Q' h).2⟩
  refine ozekiG_step' Q (fun h2 => ?_) (fun Q' h => (hIH Q' h).1)
  intro u0 v0 x y a b h0 hx hy hyf hxy hab hp
  exact Q.ozeki_I_twoConnected hIH' h2 h0 hx hy hyf hxy hab hp

/-- Ozeki 定理 2：对所有图，(I) 的一般形式与 (II-a)、(II-b) 都成立（对顶点数同时归纳）。 -/
theorem ozeki_all (Q : PGraph V) : OzekiGProp Q ∧ OzekiIIaProp Q ∧ OzekiIIbProp Q := by
  suffices key : ∀ n, ∀ Q : PGraph V, Q.verts.card = n →
      OzekiGProp Q ∧ OzekiIIaProp Q ∧ OzekiIIbProp Q from key _ Q rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have hG : ∀ Q : PGraph V, Q.verts.card = n → OzekiGProp Q := fun Q hQ =>
      ozekiG_step Q (fun Q' hQ' => ih _ (by omega) Q' rfl)
    intro Q hQ
    have hI : ∀ Q' : PGraph V, Q'.verts.card ≤ Q.verts.card → OzekiIProp Q' := by
      intro Q' hle
      rcases lt_or_eq_of_le hle with h | h
      · exact ozekiI_of_G (ih _ (by omega) Q' rfl).1
      · exact ozekiI_of_G (hG Q' (by omega))
    refine ⟨hG Q hQ, ?_, ?_⟩
    · intro u0 v0 i k j h0 hik hkj hseg
      exact Q.ozeki_IIa_of_I hI h0 hik hkj hseg
    · intro u0 v0 z₁ z₂ i j h0 hij hseg hz₁ hz₂ hz₁Q hz₂Q
      exact Q.ozeki_IIb_of_I hI h0 hij hseg hz₁ hz₂ hz₁Q hz₂Q

/-- 定理 2 (I)：若有过外边 \`ab\` 的 \`x\`–\`y\` 路（\`x\`、\`y\` 都在外面上），则有这样的 Tutte 路，并控制整个外面。 -/
theorem ozeki_I {u0 v0 x y a b : V} (h0 : P.adj u0 v0) (hx : P.OnFace u0 v0 x)
    (hy : y ∈ P.verts) (hyf : P.OnFace u0 v0 y) (hxy : x ≠ y) (hab : P.DartOnFace u0 v0 a b)
    (hpath : ∃ l, P.IsPathFT l x y ∧ UsesEdge l a b) :
    ∃ l, P.IsPathFT l x y ∧ UsesEdge l a b ∧ P.IsTutte l.toFinset ∧
      P.Controls l.toFinset {z | P.OnFace u0 v0 z} :=
  (P.ozeki_all).1.apply (OzReq.edge a b) h0 hx hy hyf hxy hab hpath

/-- 不指定边的版本：\`x\`、\`y\` 在外面上，\`y\` 与 \`x\` 连通。 -/
theorem ozeki_I0 {u0 v0 x y : V} (h0 : P.adj u0 v0) (hx : P.OnFace u0 v0 x)
    (hy : y ∈ P.verts) (hyf : P.OnFace u0 v0 y) (hxy : x ≠ y) (hreach : P.ReachIn ↑P.verts x y) :
    ∃ l, P.IsPathFT l x y ∧ P.IsTutte l.toFinset ∧
      P.Controls l.toFinset {z | P.OnFace u0 v0 z} := by
  have hxv : x ∈ P.verts := by
    obtain ⟨n, rfl⟩ := hx; exact P.adj_mem (P.adj_faceSeq h0 n)
  obtain ⟨l0, hl0, -⟩ := P.exists_isPathFT_of_reachIn hreach hxv hxv
  obtain ⟨l, hl, -, ht, hc⟩ :=
    (P.ozeki_all).1.apply OzReq.none h0 hx hy hyf hxy trivial ⟨l0, hl0, trivial⟩
  exact ⟨l, hl, ht, hc⟩

/-- 指定外面上一点 \`w\` 代替边的版本。 -/
theorem ozeki_I_vertex {u0 v0 x y w : V} (h0 : P.adj u0 v0) (hx : P.OnFace u0 v0 x)
    (hy : y ∈ P.verts) (hyf : P.OnFace u0 v0 y) (hxy : x ≠ y) (hw : P.OnFace u0 v0 w)
    (hpath : ∃ l, P.IsPathFT l x y ∧ w ∈ l) :
    ∃ l, P.IsPathFT l x y ∧ w ∈ l ∧ P.IsTutte l.toFinset ∧
      P.Controls l.toFinset {z | P.OnFace u0 v0 z} :=
  (P.ozeki_all).1.apply (OzReq.vert w) h0 hx hy hyf hxy hw hpath

/-- 定理 2 (II-a)：\`S = {z}\`，外面游走有从 \`z\`（第 \`i\` 项）到 \`y\`（第 \`j\` 项）经过 \`x\`（第 \`k\` 项）的子路 \`Q₁\`。
则有不经 \`z\` 的 \`x\`–\`y\` 路 \`T\`，使 \`T ∪ {z}\` 是 Tutte 集并控制 \`Q₁\`。 -/
theorem ozeki_IIa {u0 v0 : V} (h0 : P.adj u0 v0) {i k j : ℕ} (hik : i < k) (hkj : k < j)
    (hseg : P.SegInj u0 v0 i j) :
    ∃ l, P.IsPathFT l (P.faceSeq u0 v0 k) (P.faceSeq u0 v0 j) ∧ P.faceSeq u0 v0 i ∉ l ∧
      P.IsTutte (insert (P.faceSeq u0 v0 i) l.toFinset) ∧
      P.Controls (insert (P.faceSeq u0 v0 i) l.toFinset) (P.faceSeg u0 v0 i j) :=
  (P.ozeki_all).2.1 h0 hik hkj hseg

/-- 定理 2 (II-b)：\`S = {z₁, z₂}\` 在外面上，外面游走有从 \`x\`（第 \`i\` 项）到 \`y\`（第 \`j\` 项）
不含 \`S\` 的子路 \`Q₂\`。则有不经 \`S\` 的 \`x\`–\`y\` 路 \`T\`，使 \`T ∪ S\` 是 Tutte 集并控制 \`Q₂\`。 -/
theorem ozeki_IIb {u0 v0 z₁ z₂ : V} (h0 : P.adj u0 v0) {i j : ℕ} (hij : i < j)
    (hseg : P.SegInj u0 v0 i j) (hz₁ : P.OnFace u0 v0 z₁) (hz₂ : P.OnFace u0 v0 z₂)
    (hz₁Q : z₁ ∉ P.faceSeg u0 v0 i j) (hz₂Q : z₂ ∉ P.faceSeg u0 v0 i j) :
    ∃ l, P.IsPathFT l (P.faceSeq u0 v0 i) (P.faceSeq u0 v0 j) ∧ z₁ ∉ l ∧ z₂ ∉ l ∧
      P.IsTutte (l.toFinset ∪ {z₁, z₂}) ∧
      P.Controls (l.toFinset ∪ {z₁, z₂}) (P.faceSeg u0 v0 i j) :=
  (P.ozeki_all).2.2 h0 hij hseg hz₁ hz₂ hz₁Q hz₂Q

end PGraph

end GNW
