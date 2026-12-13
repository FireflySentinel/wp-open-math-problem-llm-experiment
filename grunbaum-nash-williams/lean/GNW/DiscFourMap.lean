module

public import GNW.PlanarBasic

@[expose] public section

/-!
# 沿在顶点集上单射的映射搬运 `PGraph`

`P.mapOn f hf`：`f : V → W` 在 `P.verts` 上单射，把 `P` 搬到 `W` 上：顶点集 `P.verts.image f`，
`adj x y ↔ ∃ u v, f u = x ∧ f v = y ∧ P.adj u v`，`rot (f v) (f u) = f (P.rot v u)`；Jordan 性质由原图拉回。
-/

open Classical

namespace GNW

namespace PGraph

variable {V W : Type*}

/-! ## 搬运函数 -/

section lift

variable (P : PGraph V) (f : V → W)

/-- 把 `V × V` 上的函数搬到 `W × W` 上：在 `f` 于 `P.verts` 上的像上取 `g` 的值，像之外取 `d`。 -/
noncomputable def mapOnLift {α : Sort*} (g : V → V → α) (d : W → W → α) (x y : W) : α :=
  if h : (∃ v, v ∈ P.verts ∧ f v = x) ∧ (∃ u, u ∈ P.verts ∧ f u = y) then
    g (Classical.choose h.1) (Classical.choose h.2)
  else d x y

lemma mapOnLift_apply {α : Sort*} (g : V → V → α) (d : W → W → α)
    (hf : Set.InjOn f ↑P.verts) {v u : V} (hv : v ∈ P.verts) (hu : u ∈ P.verts) :
    P.mapOnLift f g d (f v) (f u) = g v u := by
  have h : (∃ v', v' ∈ P.verts ∧ f v' = f v) ∧ (∃ u', u' ∈ P.verts ∧ f u' = f u) :=
    ⟨⟨v, hv, rfl⟩, ⟨u, hu, rfl⟩⟩
  have h1 : Classical.choose h.1 = v :=
    hf (Classical.choose_spec h.1).1 hv (Classical.choose_spec h.1).2
  have h2 : Classical.choose h.2 = u :=
    hf (Classical.choose_spec h.2).1 hu (Classical.choose_spec h.2).2
  unfold mapOnLift
  rw [dite_eq_left h, h1, h2]

lemma mapOnLift_of_not_mem {α : Sort*} (g : V → V → α) (d : W → W → α) {x y : W}
    (h : (∀ v ∈ P.verts, f v ≠ x) ∨ (∀ u ∈ P.verts, f u ≠ y)) :
    P.mapOnLift f g d x y = d x y := by
  unfold mapOnLift
  rw [dite_eq_right]
  rintro ⟨⟨v, hv, hvx⟩, ⟨u, hu, huy⟩⟩
  rcases h with h | h
  · exact h v hv hvx
  · exact h u hu huy

/-- 搬运后的旋转（像之外取第二个参数）。 -/
noncomputable def mapOnRot : W → W → W :=
  P.mapOnLift f (fun v u => f (P.rot v u)) (fun _ y => y)

lemma mapOnRot_apply (hf : Set.InjOn f ↑P.verts) {v u : V} (hv : v ∈ P.verts)
    (hu : u ∈ P.verts) : P.mapOnRot f (f v) (f u) = f (P.rot v u) :=
  P.mapOnLift_apply f _ _ hf hv hu

lemma mapOnRot_iterate (hf : Set.InjOn f ↑P.verts) {v u : V} (h : P.adj v u) (n : ℕ) :
    (P.mapOnRot f (f v))^[n] (f u) = f ((P.rot v)^[n] u) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih,
      P.mapOnRot_apply f hf (P.adj_mem h) (P.adj_mem' (P.rot_iterate_adj h n))]
    exact (congrArg f (Function.iterate_succ_apply' (P.rot v) n u)).symm

end lift

/-! ## 定义 -/

variable [DecidableEq W] (P : PGraph V)

/-- 沿在 `P.verts` 上单射的 `f` 把 `P` 搬到 `W` 上。 -/
noncomputable def mapOn (f : V → W) (hf : Set.InjOn f ↑P.verts) : PGraph W where
  verts := P.verts.image f
  adj x y := ∃ u v, f u = x ∧ f v = y ∧ P.adj u v
  adj_symm := by
    rintro x y ⟨u, v, rfl, rfl, h⟩
    exact ⟨v, u, rfl, rfl, P.adj_symm h⟩
  adj_irrefl := by
    rintro x ⟨u, v, rfl, hv, h⟩
    rw [hf (P.adj_mem' h) (P.adj_mem h) hv] at h
    exact P.adj_irrefl u h
  adj_mem := by
    rintro x y ⟨u, v, rfl, rfl, h⟩
    exact Finset.mem_image_of_mem f (P.adj_mem h)
  rot := P.mapOnRot f
  rot_adj := by
    rintro x y ⟨v, u, rfl, rfl, h⟩
    exact ⟨v, P.rot v u, rfl, (P.mapOnRot_apply f hf (P.adj_mem h) (P.adj_mem' h)).symm,
      P.rot_adj h⟩
  rot_inj := by
    rintro x y z ⟨v, u, rfl, rfl, hu⟩ ⟨v', w, hv', rfl, hw⟩ h
    obtain rfl := hf (P.adj_mem hw) (P.adj_mem hu) hv'
    rw [P.mapOnRot_apply f hf (P.adj_mem hu) (P.adj_mem' hu),
      P.mapOnRot_apply f hf (P.adj_mem hu) (P.adj_mem' hw)] at h
    exact congrArg f (P.rot_inj hu hw
      (hf (P.adj_mem' (P.rot_adj hu)) (P.adj_mem' (P.rot_adj hw)) h))
  rot_orbit := by
    rintro x y z ⟨v, u, rfl, rfl, hu⟩ ⟨v', w, hv', rfl, hw⟩
    obtain rfl := hf (P.adj_mem hw) (P.adj_mem hu) hv'
    obtain ⟨n, hn⟩ := P.rot_orbit hu hw
    exact ⟨n, by rw [P.mapOnRot_iterate f hf hu, hn]⟩
  jordan := by
    intro E hEs hEadj hEv
    have hE's : ∀ {u v : V}, (u ∈ P.verts ∧ v ∈ P.verts ∧ E (f u) (f v)) →
        (v ∈ P.verts ∧ u ∈ P.verts ∧ E (f v) (f u)) :=
      fun h => ⟨h.2.1, h.1, hEs h.2.2⟩
    have hE'adj : ∀ {u v : V}, (u ∈ P.verts ∧ v ∈ P.verts ∧ E (f u) (f v)) → P.adj u v := by
      rintro u v ⟨hu, hv, h⟩
      obtain ⟨u', v', hu', hv', h'⟩ := hEadj h
      rw [hf (P.adj_mem h') hu hu', hf (P.adj_mem' h') hv hv'] at h'
      exact h'
    have hE'v : ∀ v : V, Even (P.verts.filter
        (fun u => v ∈ P.verts ∧ u ∈ P.verts ∧ E (f v) (f u))).card := by
      intro v
      by_cases hv : v ∈ P.verts
      · have hset : P.verts.filter (fun u => v ∈ P.verts ∧ u ∈ P.verts ∧ E (f v) (f u)) =
            P.verts.filter (fun u => E (f v) (f u)) :=
          Finset.filter_congr (fun x hx => ⟨fun h => h.2.2, fun h => ⟨hv, hx, h⟩⟩)
        rw [hset]
        have := hEv (f v)
        rw [Finset.filter_image,
          Finset.card_image_of_injOn (Set.InjOn.mono (Finset.coe_subset.2
            (Finset.filter_subset _ _)) hf)] at this
        exact this
      · have hset : P.verts.filter (fun u => v ∈ P.verts ∧ u ∈ P.verts ∧ E (f v) (f u)) = ∅ :=
          Finset.filter_false_of_mem (fun x _ h => hv h.1)
        rw [hset, Finset.card_empty]
        exact ⟨0, rfl⟩
    obtain ⟨s, hface, hflip⟩ :=
      P.jordan (fun u v => u ∈ P.verts ∧ v ∈ P.verts ∧ E (f u) (f v)) hE's hE'adj
        (fun v => by convert hE'v v)
    refine ⟨P.mapOnLift f s (fun _ _ => false), ?_, ?_⟩
    · rintro x y ⟨u, v, rfl, rfl, h⟩
      rw [P.mapOnRot_apply f hf (P.adj_mem' h) (P.adj_mem h),
        P.mapOnLift_apply f _ _ hf (P.adj_mem' h) (P.adj_mem' (P.rot_adj (P.adj_symm h))),
        P.mapOnLift_apply f _ _ hf (P.adj_mem h) (P.adj_mem' h)]
      exact hface h
    · rintro x y ⟨u, v, rfl, rfl, h⟩
      rw [P.mapOnLift_apply f _ _ hf (P.adj_mem h) (P.adj_mem' h),
        P.mapOnLift_apply f _ _ hf (P.adj_mem' h) (P.adj_mem h)]
      exact (hflip h).trans ⟨fun h' => h'.2.2, fun h' => ⟨P.adj_mem h, P.adj_mem' h, h'⟩⟩

/-! ## 顶点、相邻、旋转 -/

@[simp] lemma mapOn_verts (f : V → W) (hf : Set.InjOn f ↑P.verts) :
    (P.mapOn f hf).verts = P.verts.image f := rfl

lemma mapOn_adj (f : V → W) (hf : Set.InjOn f ↑P.verts) (x y : W) :
    (P.mapOn f hf).adj x y ↔ ∃ u v, f u = x ∧ f v = y ∧ P.adj u v := Iff.rfl

section api

variable (f : V → W) (hf : Set.InjOn f ↑P.verts)

@[simp] lemma mapOn_rot : (P.mapOn f hf).rot = P.mapOnRot f := rfl

lemma mapOn_mem_verts_iff (x : W) : x ∈ (P.mapOn f hf).verts ↔ ∃ v ∈ P.verts, f v = x := by
  simp

lemma mapOn_mem_verts {v : V} (hv : v ∈ P.verts) : f v ∈ (P.mapOn f hf).verts :=
  Finset.mem_image_of_mem f hv

lemma mapOn_mem_verts_apply {v : V} (hv : v ∈ P.verts) :
    f v ∈ (P.mapOn f hf).verts ↔ v ∈ P.verts :=
  ⟨fun _ => hv, fun _ => P.mapOn_mem_verts f hf hv⟩

lemma mapOn_adj_of_adj {u v : V} (h : P.adj u v) : (P.mapOn f hf).adj (f u) (f v) :=
  ⟨u, v, rfl, rfl, h⟩

lemma mapOn_adj_apply {u v : V} (hu : u ∈ P.verts) (hv : v ∈ P.verts) :
    (P.mapOn f hf).adj (f u) (f v) ↔ P.adj u v := by
  constructor
  · rintro ⟨u', v', hu', hv', h⟩
    rw [hf (P.adj_mem h) hu hu', hf (P.adj_mem' h) hv hv'] at h
    exact h
  · exact P.mapOn_adj_of_adj f hf

/-- 搬运后的图中相邻的两点都来自原图中相邻的两点。 -/
lemma mapOn_adj_iff_of_verts {u : V} (hu : u ∈ P.verts) (y : W) :
    (P.mapOn f hf).adj (f u) y ↔ ∃ v, f v = y ∧ P.adj u v := by
  constructor
  · rintro ⟨u', v, hu', rfl, h⟩
    rw [hf (P.adj_mem h) hu hu'] at h
    exact ⟨v, rfl, h⟩
  · rintro ⟨v, rfl, h⟩
    exact P.mapOn_adj_of_adj f hf h

lemma mapOn_rot_apply {v u : V} (hv : v ∈ P.verts) (hu : u ∈ P.verts) :
    (P.mapOn f hf).rot (f v) (f u) = f (P.rot v u) :=
  P.mapOnRot_apply f hf hv hu

lemma mapOn_rot_iterate {v u : V} (h : P.adj v u) (n : ℕ) :
    ((P.mapOn f hf).rot (f v))^[n] (f u) = f ((P.rot v)^[n] u) :=
  P.mapOnRot_iterate f hf h n

lemma mapOn_card_verts : (P.mapOn f hf).verts.card = P.verts.card :=
  Finset.card_image_of_injOn hf

end api

end PGraph

end GNW
