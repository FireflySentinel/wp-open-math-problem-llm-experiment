module

public import GNW.Embedding
public import GNW.EmbeddingRotation
public import GNW.DiscJordan
public import GNW.PlanarBasic

@[expose] public section

/-!
# 从球面嵌入得到 PGraph

`SimpleGraph.IsPlanar`（定义层，GNW/Embedding.lean）给出连通的 `H ≥ G` 与 `H` 上 euler = 2 的旋转系统；
`GNW.CMap.even_side`（GNW/DiscJordan.lean）给出偶度边集的两侧函数。由此得到顶点集为全体、
相邻关系为 `G.Adj` 的 `PGraph`（先对 `H` 构造，再用 `restrict` 删去 `H` 中不在 `G` 的边）。
所有者：b 组 M。
-/

open Classical

namespace GNW

namespace PGraph

section ofRotation

variable {V : Type*} {H : SimpleGraph V} (ρ : H.RotationSystem)

/-- 旋转系统给出的旋转：绕 `v` 在邻点 `u` 之后的邻点（`u` 不是邻点时取 `u`）。 -/
noncomputable def rotOf (v u : V) : V :=
  if h : H.Adj v u then (ρ.σ ⟨(v, u), h⟩).snd else u

lemma rotOf_eq {v u : V} (h : H.Adj v u) : rotOf ρ v u = (ρ.σ ⟨(v, u), h⟩).snd := dif_pos h

lemma rotOf_adj {v u : V} (h : H.Adj v u) : H.Adj v (rotOf ρ v u) := by
  rw [rotOf_eq ρ h]
  have := (ρ.σ ⟨(v, u), h⟩).adj
  rwa [ρ.fst_σ] at this

/-- `σ` 作用在半边上：尾不变，头换成 `rotOf`。 -/
lemma σ_toProd (d : H.Dart) : (ρ.σ d).toProd = (d.fst, rotOf ρ d.fst d.snd) := by
  ext
  · exact ρ.fst_σ d
  · rw [rotOf_eq ρ d.adj]

lemma fst_σ_pow (d : H.Dart) (n : ℕ) : ((ρ.σ ^ n) d).fst = d.fst := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ', Equiv.Perm.mul_apply, ρ.fst_σ, ih]

lemma rotOf_iterate {v u : V} (h : H.Adj v u) (n : ℕ) :
    (rotOf ρ v)^[n] u = ((ρ.σ ^ n) ⟨(v, u), h⟩).snd := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, pow_succ', Equiv.Perm.mul_apply]
    have h1 := congrArg Prod.snd (σ_toProd ρ ((ρ.σ ^ n) ⟨(v, u), h⟩))
    simp only at h1
    rw [h1, fst_σ_pow]

/-- 球面地图时，`H` 上的 Jordan 性质（`PGraph.jordan` 的形式）。 -/
theorem jordan_of_sphere [Fintype V] (hs : ρ.toCMap.IsSphere) (E : V → V → Prop)
    (hEs : ∀ {u v}, E u v → E v u) (hEa : ∀ {u v}, E u v → H.Adj u v)
    (hEv : ∀ v, Even ((Finset.univ : Finset V).filter (fun u => E v u)).card) :
    ∃ s : V → V → Bool, (∀ {u v}, H.Adj u v → s v (rotOf ρ v u) = s u v) ∧
      (∀ {u v}, H.Adj u v → (s u v ≠ s v u ↔ E u v)) := by
  let Ed : Finset H.Dart := Finset.univ.filter (fun d => E d.fst d.snd)
  have hmem : ∀ d, d ∈ Ed ↔ E d.fst d.snd := by
    intro d; simp [Ed]
  have hE : ∀ d ∈ Ed, ρ.toCMap.α d ∈ Ed := by
    intro d hd
    rw [hmem] at hd ⊢
    simpa using hEs hd
  have hev : ∀ x, Even (Ed.filter fun d => ρ.toCMap.vert d = x).card := by
    intro x
    obtain ⟨d0, rfl⟩ := ρ.toCMap.vert_surjective x
    have hcard : (Ed.filter fun d => ρ.toCMap.vert d = ρ.toCMap.vert d0).card =
        ((Finset.univ : Finset V).filter (fun u => E d0.fst u)).card := by
      apply Finset.card_bij (fun d _ => d.snd)
      · intro d hd
        rw [Finset.mem_filter, hmem, ρ.vert_eq_vert_iff] at hd
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [← hd.2]; exact hd.1
      · intro d hd e he hde
        rw [Finset.mem_filter, ρ.vert_eq_vert_iff] at hd he
        apply SimpleGraph.Dart.ext
        exact Prod.ext (hd.2.trans he.2.symm) hde
      · intro u hu
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
        refine ⟨⟨(d0.fst, u), hEa hu⟩, ?_, rfl⟩
        rw [Finset.mem_filter, hmem, ρ.vert_eq_vert_iff]
        exact ⟨hu, rfl⟩
    rw [hcard]; exact hEv d0.fst
  obtain ⟨s, hface, hside⟩ := ρ.toCMap.even_side hs Ed hE hev
  refine ⟨fun u v => if h : H.Adj u v then decide (s ⟨(u, v), h⟩) else false, ?_, ?_⟩
  · intro u v h
    have h' := rotOf_adj ρ h.symm
    dsimp only
    rw [dif_pos h', dif_pos h]
    have hφ : ρ.toCMap.φ ⟨(u, v), h⟩ = ⟨(v, rotOf ρ v u), h'⟩ := by
      apply SimpleGraph.Dart.ext
      rw [CMap.φ_apply, SimpleGraph.RotationSystem.toCMap_α_apply, SimpleGraph.RotationSystem.toCMap_σ,
        σ_toProd]
      rfl
    rw [← hφ]
    exact decide_eq_decide.2 (hface _)
  · intro u v h
    dsimp only
    rw [dif_pos h, dif_pos h.symm]
    have hα : ρ.toCMap.α ⟨(u, v), h⟩ = ⟨(v, u), h.symm⟩ := rfl
    have key := hside ⟨(u, v), h⟩
    rw [hmem, hα] at key
    change E u v ↔ _ at key
    rw [key]
    by_cases h1 : s ⟨(u, v), h⟩ <;> by_cases h2 : s ⟨(v, u), h.symm⟩ <;> simp [h1, h2]

variable [Fintype V]

/-- 连通的 `H` 上 euler = 2 的旋转系统给出顶点集为全体、相邻关系为 `H.Adj` 的 `PGraph`。 -/
noncomputable def ofRotation (hc : H.Connected) (he : ρ.euler = 2) : PGraph V where
  verts := Finset.univ
  adj := H.Adj
  adj_symm h := h.symm
  adj_irrefl _ := H.irrefl
  adj_mem _ := Finset.mem_univ _
  rot := rotOf ρ
  rot_adj h := rotOf_adj ρ h
  rot_inj := by
    intro v u w hu hw h
    rw [rotOf_eq ρ hu, rotOf_eq ρ hw] at h
    have h1 : ρ.σ ⟨(v, u), hu⟩ = ρ.σ ⟨(v, w), hw⟩ := by
      apply SimpleGraph.Dart.ext
      refine Prod.ext ?_ h
      exact (ρ.fst_σ ⟨(v, u), hu⟩).trans (ρ.fst_σ ⟨(v, w), hw⟩).symm
    exact congrArg (fun d : H.Dart => d.toProd.2) (ρ.σ.injective h1)
  rot_orbit := by
    intro v u w hu hw
    obtain ⟨n, hn⟩ := (ρ.sameCycle ⟨(v, u), hu⟩ ⟨(v, w), hw⟩ rfl).exists_nat_pow_eq
    exact ⟨n, by rw [rotOf_iterate ρ hu, hn]⟩
  jordan := by
    intro E hEs hEa hEv
    by_cases hV : 2 ≤ Nat.card V
    · have hs : ρ.toCMap.IsSphere :=
        ⟨ρ.toCMap_connected_of_connected hc,
          (ρ.euler_eq_toCMap_euler_of_connected hc hV) ▸ he⟩
      exact jordan_of_sphere ρ hs E hEs hEa hEv
    · refine ⟨fun _ _ => false, fun _ => rfl, fun {u v} h => ?_⟩
      exfalso
      have : Nontrivial V := ⟨⟨u, v, H.ne_of_adj h⟩⟩
      have := Finite.one_lt_card_iff_nontrivial.2 this
      omega

@[simp] lemma ofRotation_verts (hc : H.Connected) (he : ρ.euler = 2) :
    (ofRotation ρ hc he).verts = Finset.univ := rfl

@[simp] lemma ofRotation_adj (hc : H.Connected) (he : ρ.euler = 2) :
    (ofRotation ρ hc he).adj = H.Adj := rfl

@[simp] lemma ofRotation_rot (hc : H.Connected) (he : ρ.euler = 2) :
    (ofRotation ρ hc he).rot = rotOf ρ := rfl

end ofRotation

end PGraph

/-- 能画在球面上的有限简单图给出顶点集为全体、相邻关系相同的 `PGraph`。 -/
theorem pgraph_of_planar {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (hp : G.IsPlanar) :
    ∃ P : PGraph V, P.verts = Finset.univ ∧ ∀ u v, P.adj u v ↔ G.Adj u v := by
  obtain ⟨H, hGH, hc, ρ, he⟩ := hp
  let P := PGraph.ofRotation ρ hc he
  let D : P.SubData :=
    { W := Finset.univ
      K := G.Adj
      K_symm := fun h => h.symm
      K_adj := fun h => hGH h
      K_mem := fun _ => Finset.mem_univ _
      W_sub := fun _ _ => Finset.mem_univ _ }
  exact ⟨P.restrict D, rfl, fun _ _ => Iff.rfl⟩

end GNW
