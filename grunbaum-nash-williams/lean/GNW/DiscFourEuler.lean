module

public import GNW.DiscJordan
public import GNW.EmbeddingRotation
public import GNW.PlanarBasic

@[expose] public section

/-!
# 连通的 `PGraph` 给出 `SimpleGraph.IsPlanar`

相邻关系为 `G.Adj` 的 `PGraph` 的旋转 `rot` 给出 `G` 上的旋转系统；`PGraph` 的 Jordan 性质说圈空间
（`ker bd`）含于面边界张成的空间（`range fbd`）。再由维数：连通时 `dim range bd = V - 1`、
`dim ker fbd = 1`，得 `E - V + 1 = F - 1`，即 `V - E + F = 2`（`CMap.euler_eq_two_of_ker_bd_le`）。
-/

open Classical Module

namespace GNW

lemma zmod2_eq_zero_or_eq_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  revert x; decide

lemma zmod2_ite_add_ite (a b : Bool) (x : ZMod 2) (h : x = 1 ↔ a ≠ b) :
    (if a then (1 : ZMod 2) else 0) + (if b then 1 else 0) = x := by
  revert a b x; decide

namespace CMap

variable {D : Type*} [Fintype D] [DecidableEq D] (M : CMap D)

/-- 常值 1 的面函数的边界为零。 -/
lemma fbd_const_one : M.fbd (fun _ => (1 : ZMod 2)) = 0 := by
  funext e
  obtain ⟨d, rfl⟩ := M.edge_surjective e
  rw [fbd_edge]
  exact zmod2_add_self 1

lemma vsum_single (v : M.Vertex) : M.vsum (Pi.single v 1) = 1 := by
  change ∑ w, (Pi.single v (1 : ZMod 2) : M.Vertex → ZMod 2) w = 1
  exact Fintype.sum_pi_single' v 1

/-- 边界的顶点和为零（每条边对两端各计一次）。 -/
lemma vsum_bd (g : M.Edge → ZMod 2) : M.vsum (M.bd g) = 0 := by
  have key : M.vsum ∘ₗ M.bd = 0 := by
    refine LinearMap.pi_ext fun e x => ?_
    obtain ⟨d, rfl⟩ := M.edge_surjective e
    rcases zmod2_eq_zero_or_eq_one x with rfl | rfl
    · simp
    · rw [LinearMap.comp_apply, bd_single_edge, map_add, vsum_single, vsum_single,
        LinearMap.zero_apply, zmod2_add_self]
  have := LinearMap.congr_fun key g
  simpa using this

/-- 连通地图中，圈空间含于面边界张成的空间时，Euler 示性数为 2。 -/
theorem euler_eq_two_of_ker_bd_le [Nonempty D] (hc : M.Connected)
    (h : LinearMap.ker M.bd ≤ LinearMap.range M.fbd) : M.euler = 2 := by
  obtain ⟨d0⟩ := ‹Nonempty D›
  have h1 := LinearMap.finrank_range_add_finrank_ker M.fbd
  have h2 := LinearMap.finrank_range_add_finrank_ker M.bd
  have h3 := LinearMap.finrank_range_add_finrank_ker M.vsum
  have h4 : finrank (ZMod 2) (LinearMap.ker M.fbd) ≤ 1 := by
    refine (Submodule.finrank_mono (M.ker_fbd_le hc)).trans ?_
    refine (finrank_span_le_card ({fun _ => (1 : ZMod 2)} : Set (M.Face → ZMod 2))).trans ?_
    simp
  have hone : (fun _ => (1 : ZMod 2) : M.Face → ZMod 2) ≠ 0 := by
    intro h0
    exact one_ne_zero (congrFun h0 (M.face d0))
  have h4' : 1 ≤ finrank (ZMod 2) (LinearMap.ker M.fbd) := by
    have hle : Submodule.span (ZMod 2) {(fun _ => (1 : ZMod 2) : M.Face → ZMod 2)} ≤
        LinearMap.ker M.fbd := by
      rw [Submodule.span_singleton_le_iff_mem, LinearMap.mem_ker]
      exact M.fbd_const_one
    have := Submodule.finrank_mono hle
    rwa [finrank_span_singleton hone] at this
  have h5 : finrank (ZMod 2) (LinearMap.range M.vsum) ≤ 1 := by
    refine (Submodule.finrank_le _).trans ?_
    simp
  have h5' : 1 ≤ finrank (ZMod 2) (LinearMap.range M.vsum) := by
    have hle : Submodule.span (ZMod 2) {(1 : ZMod 2)} ≤ LinearMap.range M.vsum := by
      rw [Submodule.span_singleton_le_iff_mem]
      exact ⟨Pi.single (M.vert d0) 1, M.vsum_single _⟩
    have := Submodule.finrank_mono hle
    rwa [finrank_span_singleton one_ne_zero] at this
  have h6 : finrank (ZMod 2) (LinearMap.ker M.vsum) ≤ finrank (ZMod 2) (LinearMap.range M.bd) :=
    Submodule.finrank_mono (M.ker_vsum_le hc)
  have h6' : finrank (ZMod 2) (LinearMap.range M.bd) ≤ finrank (ZMod 2) (LinearMap.ker M.vsum) := by
    apply Submodule.finrank_mono
    rintro _ ⟨g, rfl⟩
    exact M.vsum_bd g
  have h7 : finrank (ZMod 2) (LinearMap.ker M.bd) ≤ finrank (ZMod 2) (LinearMap.range M.fbd) :=
    Submodule.finrank_mono h
  have h7' : finrank (ZMod 2) (LinearMap.range M.fbd) ≤ finrank (ZMod 2) (LinearMap.ker M.bd) :=
    Submodule.finrank_mono M.range_fbd_le
  rw [Module.finrank_fintype_fun_eq_card] at h1 h2 h3
  simp only [euler, numV, numE, numF, Nat.card_eq_fintype_card]
  omega

end CMap

namespace PGraph

variable {V : Type*} {G : SimpleGraph V}

/-- `PGraph` 的旋转作用在 `G` 的半边上：`(v, u) ↦ (v, rot v u)`。 -/
def rotDart (P : PGraph V) (hadj : ∀ u v, P.adj u v ↔ G.Adj u v) (d : G.Dart) : G.Dart :=
  ⟨(d.fst, P.rot d.fst d.snd), (hadj _ _).1 (P.rot_adj ((hadj _ _).2 d.adj))⟩

lemma rotDart_injective (P : PGraph V) (hadj : ∀ u v, P.adj u v ↔ G.Adj u v) :
    Function.Injective (P.rotDart hadj) := by
  intro d e h
  have h1 : d.fst = e.fst := by have := congrArg (fun x : G.Dart => x.fst) h; exact this
  have h2 : P.rot d.fst d.snd = P.rot e.fst e.snd := by
    have := congrArg (fun x : G.Dart => x.snd) h; exact this
  rw [← h1] at h2
  have he : P.adj d.fst e.snd := by rw [h1]; exact (hadj _ _).2 e.adj
  exact SimpleGraph.Dart.ext _ _ (Prod.ext h1 (P.rot_inj ((hadj _ _).2 d.adj) he h2))

lemma rotDart_iterate (P : PGraph V) (hadj : ∀ u v, P.adj u v ↔ G.Adj u v) (d : G.Dart) (n : ℕ) :
    ((P.rotDart hadj)^[n] d).toProd = (d.fst, (P.rot d.fst)^[n] d.snd) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    have h1 : ((P.rotDart hadj)^[n] d).fst = d.fst := by
      have := congrArg Prod.fst ih; exact this
    have h2 : ((P.rotDart hadj)^[n] d).snd = (P.rot d.fst)^[n] d.snd := by
      have := congrArg Prod.snd ih; exact this
    show (((P.rotDart hadj)^[n] d).fst,
      P.rot ((P.rotDart hadj)^[n] d).fst ((P.rotDart hadj)^[n] d).snd) = _
    rw [h1, h2]

/-- 相邻关系为 `G.Adj` 的 `PGraph` 的旋转给出 `G` 上的旋转系统。 -/
noncomputable def toRotSys [Fintype V] [DecidableRel G.Adj] (P : PGraph V)
    (hadj : ∀ u v, P.adj u v ↔ G.Adj u v) : G.RotationSystem where
  σ := Equiv.ofBijective (P.rotDart hadj) (P.rotDart_injective hadj).bijective_of_finite
  fst_σ _ := rfl
  sameCycle d e h := by
    have he : P.adj d.fst e.snd := by rw [h]; exact (hadj _ _).2 e.adj
    obtain ⟨n, hn⟩ := P.rot_orbit ((hadj _ _).2 d.adj) he
    refine ⟨n, ?_⟩
    rw [zpow_natCast, Equiv.Perm.coe_pow, Equiv.coe_ofBijective]
    exact SimpleGraph.Dart.ext _ _ ((P.rotDart_iterate hadj d n).trans (Prod.ext h hn))

lemma toRotSys_σ_snd [Fintype V] [DecidableRel G.Adj] (P : PGraph V)
    (hadj : ∀ u v, P.adj u v ↔ G.Adj u v) (d : G.Dart) :
    ((P.toRotSys hadj).σ d).snd = P.rot d.fst d.snd := rfl

/-- 旋转与 `PGraph` 的旋转一致的旋转系统：`PGraph` 的 Jordan 性质给出圈空间含于面边界张成的空间。 -/
theorem ker_bd_le_range_fbd_of_rot [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (P : PGraph V) (ρ : G.RotationSystem) (hadj : ∀ u v, P.adj u v ↔ G.Adj u v)
    (hρ : ∀ d, (ρ.σ d).snd = P.rot d.fst d.snd) :
    LinearMap.ker ρ.toCMap.bd ≤ LinearMap.range ρ.toCMap.fbd := by
  intro z hz
  rw [LinearMap.mem_ker] at hz
  obtain ⟨E, hE_def⟩ : ∃ E : V → V → Prop, ∀ u v,
      E u v ↔ ∃ h : G.Adj u v, z (ρ.toCMap.edge ⟨(u, v), h⟩) = 1 := ⟨_, fun _ _ => Iff.rfl⟩
  have hEs : ∀ {u v}, E u v → E v u := by
    intro u v huv
    obtain ⟨h, h1⟩ := (hE_def u v).1 huv
    refine (hE_def v u).2 ⟨h.symm, ?_⟩
    have : ρ.toCMap.edge ⟨(v, u), h.symm⟩ = ρ.toCMap.edge ⟨(u, v), h⟩ :=
      ρ.toCMap.edge_α ⟨(u, v), h⟩
    rw [this]; exact h1
  have hEadj : ∀ {u v}, E u v → P.adj u v := fun huv => (hadj _ _).2 ((hE_def _ _).1 huv).1
  have hEv : ∀ v, Even (P.verts.filter (fun u => E v u)).card := by
    intro v
    have hvs : P.verts.filter (fun u => E v u) = Finset.univ.filter (fun u => E v u) := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h => h.2, fun h => ⟨P.adj_mem' (hEadj h), h⟩⟩
    have hS : (Finset.univ : Finset V).filter (fun u => E v u) =
        (Finset.univ.filter (fun d : G.Dart => d.fst = v ∧ z (ρ.toCMap.edge d) = 1)).image
          (fun d => d.snd) := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, hE_def]
      constructor
      · rintro ⟨h, h1⟩
        exact ⟨⟨(v, u), h⟩, ⟨rfl, h1⟩, rfl⟩
      · rintro ⟨d, ⟨hdv, h1⟩, rfl⟩
        have hadj' : G.Adj v d.snd := by rw [← hdv]; exact d.adj
        refine ⟨hadj', ?_⟩
        have hd : (⟨(v, d.snd), hadj'⟩ : G.Dart) = d :=
          SimpleGraph.Dart.ext _ _ (Prod.ext hdv.symm rfl)
        rw [hd]; exact h1
    have hinj : Set.InjOn (fun d : G.Dart => d.snd)
        ↑(Finset.univ.filter (fun d : G.Dart => d.fst = v ∧ z (ρ.toCMap.edge d) = 1)) := by
      intro d hd e he h
      have hd' := (Finset.mem_filter.1 (Finset.mem_coe.1 hd)).2.1
      have he' := (Finset.mem_filter.1 (Finset.mem_coe.1 he)).2.1
      exact SimpleGraph.Dart.ext _ _ (Prod.ext (hd'.trans he'.symm) h)
    rw [hvs, hS, Finset.card_image_of_injOn hinj, ← ZMod.natCast_eq_zero_iff_even]
    by_cases hnb : ∃ w, G.Adj v w
    · obtain ⟨w, hw⟩ := hnb
      have hb := congrFun hz (ρ.toCMap.vert ⟨(v, w), hw⟩)
      rw [CMap.bd_apply, Pi.zero_apply] at hb
      refine Eq.trans ?_ hb
      rw [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun d _ => ?_
      by_cases h1 : d.fst = v
      · rw [if_pos ((ρ.vert_eq_vert_iff d ⟨(v, w), hw⟩).2 h1)]
        rcases zmod2_eq_zero_or_eq_one (z (ρ.toCMap.edge d)) with h2 | h2 <;> simp [h1, h2]
      · rw [if_neg (fun h => h1 ((ρ.vert_eq_vert_iff d ⟨(v, w), hw⟩).1 h))]
        simp [h1]
    · have hS0 : Finset.univ.filter (fun d : G.Dart => d.fst = v ∧ z (ρ.toCMap.edge d) = 1) = ∅ := by
        refine Finset.filter_false_of_mem fun d _ hd => hnb ⟨d.snd, ?_⟩
        rw [← hd.1]; exact d.adj
      rw [hS0, Finset.card_empty, Nat.cast_zero]
  obtain ⟨s, hface, hflip⟩ := P.jordan E hEs hEadj hEv
  have hf : ∀ d, (fun d : G.Dart => if s d.fst d.snd then (1 : ZMod 2) else 0) (ρ.toCMap.φ d) =
      (fun d : G.Dart => if s d.fst d.snd then (1 : ZMod 2) else 0) d := by
    intro d
    have e1 : (ρ.σ d.symm).fst = d.snd := ρ.fst_σ d.symm
    have e2 : (ρ.σ d.symm).snd = P.rot d.snd d.fst := hρ d.symm
    show (if s (ρ.σ d.symm).fst (ρ.σ d.symm).snd then (1 : ZMod 2) else 0) =
      if s d.fst d.snd then 1 else 0
    rw [e1, e2, hface ((hadj _ _).2 d.adj)]
  obtain ⟨g, hg⟩ : ∃ g : ρ.toCMap.Face → ZMod 2,
      ∀ d, g (ρ.toCMap.face d) = if s d.fst d.snd then 1 else 0 :=
    ⟨Quotient.lift (s := ρ.toCMap.faceSetoid)
      (fun d : G.Dart => if s d.fst d.snd then (1 : ZMod 2) else 0)
      (fun _ _ hab => GNW.sameCycle_invariant
        (fun d : G.Dart => if s d.fst d.snd then (1 : ZMod 2) else 0) hf hab), fun _ => rfl⟩
  refine ⟨g, ?_⟩
  funext e
  obtain ⟨d, rfl⟩ := ρ.toCMap.edge_surjective e
  rw [CMap.fbd_edge, hg, hg]
  have hE : z (ρ.toCMap.edge d) = 1 ↔ s d.fst d.snd ≠ s d.snd d.fst := by
    rw [hflip ((hadj _ _).2 d.adj), hE_def]
    exact ⟨fun h => ⟨d.adj, h⟩, fun ⟨_, h⟩ => h⟩
  exact zmod2_ite_add_ite (s d.fst d.snd) (s d.snd d.fst) _ hE

end PGraph

/-- 顶点集为全体、相邻关系为 `G.Adj` 的 `PGraph` 说明连通图 `G`（至少两个顶点）是平面图。 -/
theorem planar_of_pgraph {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hG : G.Connected) (hV : 2 ≤ Fintype.card V) (P : PGraph V)
    (hv : P.verts = Finset.univ) (hadj : ∀ u v, P.adj u v ↔ G.Adj u v) : G.IsPlanar := by
  have hV' : 2 ≤ Nat.card V := by rwa [Nat.card_eq_fintype_card]
  have hiso := hG.exists_adj_of_two_le_card hV'
  have : Nonempty G.Dart := by
    obtain ⟨v⟩ := hG.nonempty
    obtain ⟨w, hw⟩ := hiso v
    exact ⟨⟨(v, w), hw⟩⟩
  refine ⟨G, le_rfl, hG, P.toRotSys hadj, ?_⟩
  rw [(P.toRotSys hadj).euler_eq_toCMap_euler_of_connected hG hV']
  exact (P.toRotSys hadj).toCMap.euler_eq_two_of_ker_bd_le
    ((P.toRotSys hadj).toCMap_connected_of_connected hG)
    (P.ker_bd_le_range_fbd_of_rot (P.toRotSys hadj) hadj (P.toRotSys_σ_snd hadj))

end GNW
