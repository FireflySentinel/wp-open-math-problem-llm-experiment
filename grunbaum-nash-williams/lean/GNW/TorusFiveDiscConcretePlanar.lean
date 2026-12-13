module

public import GNW.TorusFiveDiscConcreteBase
public import GNW.DiscFourMap

@[expose] public section

/-!
# 普覆接口具体实例：有限连通边集的平面性（GNW/TorusFiveDiscConcrete.lean 用）

`cf_planar`：`F.coverRowGraph` 的间隙上，连通有限边集 `E`（`E ⊆ adj`，对称，端点在 `S` 中，`S` 内连通，非空）给出
顶点集为 `S`、相邻恰为 `E` 的 `PGraph`。由 `GNW.FiveDisc.exists_coverPGraph` 得到普覆顶点上的平面图，再沿
`(v, z) ↦ cfGap v z` 用 `PGraph.mapOn` 搬回间隙。
-/

open Equiv Function Classical

set_option linter.unusedSectionVars false

namespace GNW.CMap.TorusCoords.FiveData

open SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {ρ : G.RotationSystem} {τ : ρ.toCMap.TorusCoords} (F : FiveData ρ τ)

/-- 有限连通边集的平面性。 -/
theorem cf_planar {d₁ d₂ : G.Dart} {v₁ v₂ : ℤ × ℤ} (hdet : det v₁ v₂ ≠ 0)
    (h₁ : Relation.ReflTransGen (FiveDisc.cstep τ) (d₁, 0) (d₁, v₁))
    (h₂ : Relation.ReflTransGen (FiveDisc.cstep τ) (d₂, 0) (d₂, v₂))
    (S : Finset F.coverRowGraph.X) (E : F.coverRowGraph.X → F.coverRowGraph.X → Prop)
    (hEadj : ∀ u w, E u w → u ≠ w ∧ F.coverRowGraph.arc (F.coverRowGraph.prv u) w)
    (hEs : ∀ u w, E u w → E w u) (hES : ∀ u w, E u w → u ∈ S)
    (hconn : ∀ u ∈ S, ∀ w ∈ S, Relation.ReflTransGen E u w) (hne : ∃ u w, E u w) :
    ∃ Q : PGraph F.coverRowGraph.X, Q.verts = S ∧ ∀ u w, Q.adj u w ↔ E u w := by
  classical
  -- 间隙与普覆顶点互逆
  let ι : F.coverRowGraph.X → ρ.toCMap.Vertex × ℤ × ℤ := fun g =>
    (ρ.toCMap.vert (g : F.setup.Gap).1.1, (g : F.setup.Gap).1.2)
  let f : ρ.toCMap.Vertex × ℤ × ℤ → F.coverRowGraph.X := fun p => (F.cfGap p.1 p.2 : F.setup.Gap)
  have hfι : ∀ g, f (ι g) = g := fun g => F.cfGap_eq (g : F.setup.Gap)
  have hιf : ∀ p, ι (f p) = p := fun p => Prod.ext (F.vert_cfOut p.1) rfl
  have hf_inj : Function.Injective f := fun p p' h => by
    rw [← hιf p, ← hιf p', h]
  -- 边对应的普覆半边
  let P : G.Dart × ℤ × ℤ → Prop := fun q => ∃ u ∈ S, ∃ w ∈ S, E u w ∧
    FiveDisc.cvert ρ.toCMap q = ι u ∧ f (FiveDisc.cvert ρ.toCMap (FiveDisc.cα τ q)) = w
  let K : Finset (G.Dart × ℤ × ℤ) :=
    ((Finset.univ : Finset G.Dart) ×ˢ
      (S.image fun g : F.coverRowGraph.X => (g : F.setup.Gap).1.2)).filter P
  have hK : ∀ q, q ∈ K ↔ P q := by
    intro q
    rw [Finset.mem_filter]
    refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
    obtain ⟨u, hu, -, -, -, hq, -⟩ := h
    exact Finset.mem_product.2 ⟨Finset.mem_univ _,
      Finset.mem_image.2 ⟨u, hu, (congrArg Prod.snd hq).symm⟩⟩
  -- (K1) 每条边都有对应的半边
  have K1 : ∀ u w, E u w → ∃ q ∈ K, FiveDisc.cvert ρ.toCMap q = ι u ∧
      f (FiveDisc.cvert ρ.toCMap (FiveDisc.cα τ q)) = w := by
    intro u w h
    obtain ⟨e, he, hw⟩ := (F.cf_adj_iff u w).1 (hEadj u w h)
    have h1 : FiveDisc.cvert ρ.toCMap (e, (u : F.setup.Gap).1.2) = ι u := Prod.ext he rfl
    have h2 : f (FiveDisc.cvert ρ.toCMap (FiveDisc.cα τ (e, (u : F.setup.Gap).1.2))) = w := by
      apply Subtype.ext
      show (F.cfOut (ρ.toCMap.vert (ρ.toCMap.α e)), (u : F.setup.Gap).1.2 + τ.ω e) =
        (w : F.setup.Gap).1
      rw [hw]
      rfl
    exact ⟨(e, (u : F.setup.Gap).1.2), (hK _).2 ⟨u, hES u w h, w, hES w u (hEs u w h), h, h1, h2⟩,
      h1, h2⟩
  -- (K2) 对 `α` 封闭
  have K2 : ∀ q ∈ K, FiveDisc.cα τ q ∈ K := by
    intro q hq
    obtain ⟨u, hu, w, hw, h, hq1, hq2⟩ := (hK q).1 hq
    refine (hK _).2 ⟨w, hw, u, hu, hEs u w h, ?_, ?_⟩
    · rw [← hq2, hιf]
    · rw [FiveDisc.cα_cα, hq1, hfι]
  have K3 : ∀ q ∈ K, FiveDisc.cvert ρ.toCMap (FiveDisc.cα τ q) =
      ι (f (FiveDisc.cvert ρ.toCMap (FiveDisc.cα τ q))) := fun q _ => (hιf _).symm
  -- 连通
  obtain ⟨u₀, w₀, h₀⟩ := hne
  obtain ⟨q₀, hq₀, -, -⟩ := K1 u₀ w₀ h₀
  have hKconn : ∀ q ∈ K, ∀ q' ∈ K, Relation.ReflTransGen (fun a b => b ∈ K ∧
      (FiveDisc.cvert ρ.toCMap a = FiveDisc.cvert ρ.toCMap b ∨ b = FiveDisc.cα τ a)) q q' := by
    intro q hq q' hq'
    obtain ⟨u, hu, -, -, -, hq1, -⟩ := (hK q).1 hq
    obtain ⟨u', hu', -, -, -, hq1', -⟩ := (hK q').1 hq'
    have key : ∀ x, Relation.ReflTransGen E u x → ∀ q'' ∈ K,
        FiveDisc.cvert ρ.toCMap q'' = ι x → Relation.ReflTransGen (fun a b => b ∈ K ∧
          (FiveDisc.cvert ρ.toCMap a = FiveDisc.cvert ρ.toCMap b ∨ b = FiveDisc.cα τ a)) q q'' := by
      intro x hx
      induction hx with
      | refl =>
        intro q'' hq'' h''
        exact Relation.ReflTransGen.single ⟨hq'', Or.inl (hq1.trans h''.symm)⟩
      | @tail y x _ hyx ih =>
        intro q'' hq'' h''
        obtain ⟨r, hr, hr1, hr2⟩ := K1 y x hyx
        have hr' := ih r hr hr1
        have hcr : FiveDisc.cvert ρ.toCMap (FiveDisc.cα τ r) = ι x := by
          rw [K3 r hr, hr2]
        exact (hr'.tail ⟨K2 r hr, Or.inr rfl⟩).tail ⟨hq'', Or.inl (hcr.trans h''.symm)⟩
    exact key u' (hconn u hu u' hu') q' hq' hq1'
  obtain ⟨Pg, hPv, hPadj⟩ := FiveDisc.exists_coverPGraph τ F.hT (cf_isSimple (ρ := ρ)) hdet h₁ h₂
    K ⟨q₀, hq₀⟩ K2 hKconn
  refine ⟨Pg.mapOn f hf_inj.injOn, ?_, ?_⟩
  · -- 顶点集
    rw [PGraph.mapOn_verts, hPv]
    ext x
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨p, ⟨q, hq, rfl⟩, rfl⟩
      obtain ⟨u, hu, -, -, -, hq1, -⟩ := (hK q).1 hq
      rw [hq1, hfι]
      exact hu
    · intro hx
      have hedge : ∃ y, E x y := by
        rcases (hconn u₀ (hES u₀ w₀ h₀) x hx).cases_tail with h | ⟨y, -, hyx⟩
        · exact ⟨w₀, h ▸ h₀⟩
        · exact ⟨y, hEs y x hyx⟩
      obtain ⟨y, hxy⟩ := hedge
      obtain ⟨q, hq, hq1, -⟩ := K1 x y hxy
      exact ⟨FiveDisc.cvert ρ.toCMap q, ⟨q, hq, rfl⟩, by rw [hq1, hfι]⟩
  · -- 相邻
    intro a b
    rw [PGraph.mapOn_adj]
    constructor
    · rintro ⟨x, y, rfl, rfl, hxy⟩
      obtain ⟨q, hq, rfl, rfl⟩ := (hPadj _ _).1 hxy
      obtain ⟨u, -, w, -, h, hq1, hq2⟩ := (hK q).1 hq
      rw [hq1, hfι, hq2]
      exact h
    · intro h
      obtain ⟨q, hq, hq1, hq2⟩ := K1 a b h
      refine ⟨FiveDisc.cvert ρ.toCMap q, FiveDisc.cvert ρ.toCMap (FiveDisc.cα τ q), ?_, hq2,
        (hPadj _ _).2 ⟨q, hq, rfl, rfl⟩⟩
      rw [hq1, hfι]

end GNW.CMap.TorusCoords.FiveData
