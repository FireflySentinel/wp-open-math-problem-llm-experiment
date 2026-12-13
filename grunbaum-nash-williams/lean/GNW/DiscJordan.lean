module

public import GNW.Embedding

@[expose] public section

/-!
# 球面地图上的 Jordan 型分隔（模 2 圈空间）

连通且 `V - E + F = 2` 的组合地图中，每个偶度边集都是一组面的边界（模 2）。
等价地：存在面上的二染色，使一条边两侧的面颜色不同当且仅当这条边在给定的边集里。

证明用维数：面边界张成的空间维数为 `F - 1`，圈空间维数至多 `E - V + 1`，二者由 Euler 公式相等。
-/

open Equiv Function Module

namespace GNW

lemma zmod2_add_self (x : ZMod 2) : x + x = 0 := by fin_cases x <;> rfl

lemma zmod2_eq_of_add_eq_zero {a b : ZMod 2} (h : a + b = 0) : a = b := by
  revert a b; decide

lemma zmod2_add_eq_one_iff (a b : ZMod 2) : a + b = 1 ↔ (a = 1 ↔ ¬ b = 1) := by
  revert a b; decide

namespace CMap

variable {D : Type*} [Fintype D] [DecidableEq D] (M : CMap D)

omit [Fintype D] [DecidableEq D] in
lemma α_pow_apply (n : ℕ) (d : D) : (M.α ^ n) d = d ∨ (M.α ^ n) d = M.α d := by
  induction n with
  | zero => left; simp
  | succ n ih =>
    rw [pow_succ', Perm.mul_apply]
    rcases ih with h | h
    · right; rw [h]
    · left; rw [h, M.α_α]

omit [DecidableEq D] in
/-- 同一条边上的半边恰为 `d` 与 `α d`。 -/
lemma edge_eq_edge_iff (d d' : D) : M.edge d' = M.edge d ↔ d' = d ∨ d' = M.α d := by
  rw [edge_eq_iff]
  constructor
  · intro h
    obtain ⟨n, hn⟩ := h.exists_nat_pow_eq
    rcases M.α_pow_apply n d' with h1 | h1
    · left; rw [← hn, h1]
    · right; rw [← hn, h1, M.α_α]
  · rintro (rfl | rfl)
    · exact Perm.SameCycle.refl _ _
    · exact ⟨1, by simp⟩

omit [Fintype D] [DecidableEq D] in
lemma face_σ_eq_face_α (d : D) : M.face (M.σ d) = M.face (M.α d) :=
  (M.face_α_eq_face_σ d).symm

/-- 边函数的边界：顶点处各半边所在边的值之和。 -/
def bd : (M.Edge → ZMod 2) →ₗ[ZMod 2] (M.Vertex → ZMod 2) where
  toFun g v := ∑ d, if M.vert d = v then g (M.edge d) else 0
  map_add' := by
    intro g h; funext v; simp only [Pi.add_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun d _ => ?_
    split_ifs <;> simp
  map_smul' := by
    intro c g; funext v
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    split_ifs <;> simp

lemma bd_apply (g : M.Edge → ZMod 2) (v : M.Vertex) :
    M.bd g v = ∑ d, if M.vert d = v then g (M.edge d) else 0 := rfl

/-- 面函数的边界：一条边两侧面的值之和。 -/
def fbd : (M.Face → ZMod 2) →ₗ[ZMod 2] (M.Edge → ZMod 2) where
  toFun g e := ∑ d, if M.edge d = e then g (M.face d) else 0
  map_add' := by
    intro g h; funext v; simp only [Pi.add_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun d _ => ?_
    split_ifs <;> simp
  map_smul' := by
    intro c g; funext v
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    split_ifs <;> simp

/-- 对一个只在边 `edge d` 上取值的求和。 -/
lemma sum_edge_eq (d : D) (f : D → ZMod 2) :
    (∑ d', if M.edge d' = M.edge d then f d' else 0) = f d + f (M.α d) := by
  have hne : d ≠ M.α d := fun h => M.α_ne d h.symm
  rw [← Finset.sum_filter]
  have : Finset.univ.filter (fun d' => M.edge d' = M.edge d) = {d, M.α d} := by
    ext d'; simp [M.edge_eq_edge_iff]
  rw [this, Finset.sum_pair hne]

lemma fbd_edge (g : M.Face → ZMod 2) (d : D) :
    M.fbd g (M.edge d) = g (M.face d) + g (M.face (M.α d)) :=
  M.sum_edge_eq d (fun d' => g (M.face d'))

/-- 面边界都在圈空间中。 -/
lemma bd_fbd (g : M.Face → ZMod 2) : M.bd (M.fbd g) = 0 := by
  funext v
  rw [bd_apply]
  simp only [fbd_edge]
  have h1 : (∑ d, if M.vert d = v then g (M.face d) + g (M.face (M.α d)) else 0) =
      (∑ d, if M.vert d = v then g (M.face d) else 0) +
      (∑ d, if M.vert d = v then g (M.face (M.α d)) else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun d _ => ?_
    split_ifs <;> simp
  have h2 : (∑ d, if M.vert d = v then g (M.face (M.α d)) else 0) =
      (∑ d, if M.vert d = v then g (M.face d) else 0) := by
    rw [← Equiv.sum_comp M.σ (fun d => if M.vert d = v then g (M.face d) else 0)]
    refine Finset.sum_congr rfl fun d _ => ?_
    simp [M.face_σ_eq_face_α]
  rw [h1, h2, zmod2_add_self]
  rfl

lemma range_fbd_le : LinearMap.range M.fbd ≤ LinearMap.ker M.bd := by
  rintro _ ⟨g, rfl⟩
  exact M.bd_fbd g

/-- 连通时，边界为零的面函数只能是常值。 -/
lemma ker_fbd_le (hc : M.Connected) :
    LinearMap.ker M.fbd ≤ Submodule.span (ZMod 2) {fun _ => (1 : ZMod 2)} := by
  intro g hg
  rw [LinearMap.mem_ker] at hg
  have hα : ∀ d, g (M.face (M.α d)) = g (M.face d) := by
    intro d
    have := congrFun hg (M.edge d)
    rw [fbd_edge] at this
    exact (zmod2_eq_of_add_eq_zero this).symm
  have hstep : ∀ d e, Relation.ReflTransGen (fun x y => y = M.σ x ∨ y = M.α x) d e →
      g (M.face e) = g (M.face d) := by
    intro d e h
    induction h with
    | refl => rfl
    | tail _ hxy ih =>
      rcases hxy with rfl | rfl
      · rw [M.face_σ_eq_face_α, hα, ih]
      · rw [hα, ih]
  by_cases hD : Nonempty D
  · obtain ⟨d0⟩ := hD
    rw [Submodule.mem_span_singleton]
    refine ⟨g (M.face d0), ?_⟩
    funext f
    obtain ⟨d, rfl⟩ := M.face_surjective f
    simp [hstep d0 d (hc d0 d)]
  · have : IsEmpty M.Face := by
      constructor; intro f
      obtain ⟨d, -⟩ := M.face_surjective f
      exact hD ⟨d⟩
    have : g = 0 := funext fun f => isEmptyElim f
    rw [this]; exact Submodule.zero_mem _

/-- 顶点值之和。 -/
def vsum : (M.Vertex → ZMod 2) →ₗ[ZMod 2] ZMod 2 where
  toFun h := ∑ v, h v
  map_add' := by intro g h; simp [Finset.sum_add_distrib]
  map_smul' := by intro c g; simp [Finset.mul_sum]

lemma bd_single_edge (d : D) :
    M.bd (Pi.single (M.edge d) 1) = Pi.single (M.vert d) 1 + Pi.single (M.head d) 1 := by
  funext v
  rw [bd_apply]
  have : ∀ d', (if M.vert d' = v then (Pi.single (M.edge d) (1 : ZMod 2) : M.Edge → ZMod 2) (M.edge d')
      else 0) = if M.edge d' = M.edge d then (if M.vert d' = v then 1 else 0) else 0 := by
    intro d'
    by_cases h1 : M.edge d' = M.edge d <;> by_cases h2 : M.vert d' = v <;>
      simp [h1, h2]
  simp only [this]
  rw [M.sum_edge_eq d (fun d' => if M.vert d' = v then (1 : ZMod 2) else 0)]
  simp only [Pi.add_apply, Pi.single_apply, head]
  by_cases h1 : v = M.vert d <;> by_cases h2 : v = M.vert (M.α d) <;> simp [h1, h2, eq_comm]

lemma fun_add_add {ι : Type*} (a b c : ι → ZMod 2) : (a + b) + (a + c) = c + b := by
  funext i
  simp only [Pi.add_apply]
  have := zmod2_add_self (a i)
  linear_combination this

lemma single_add_mem_range (hc : M.Connected) (d0 : D) (v : M.Vertex) :
    (Pi.single v (1 : ZMod 2) + Pi.single (M.vert d0) 1 : M.Vertex → ZMod 2) ∈
      LinearMap.range M.bd := by
  obtain ⟨d, rfl⟩ := M.vert_surjective v
  induction hc d0 d with
  | refl =>
    have : (Pi.single (M.vert d0) (1 : ZMod 2) + Pi.single (M.vert d0) 1 : M.Vertex → ZMod 2) = 0 := by
      funext i; simp [zmod2_add_self]
    rw [this]; exact Submodule.zero_mem _
  | @tail x y _ hxy ih =>
    rcases hxy with rfl | rfl
    · simpa using ih
    · have hmem := Submodule.add_mem _ ih ⟨_, M.bd_single_edge x⟩
      rw [fun_add_add] at hmem
      simpa [head] using hmem

lemma ker_vsum_le (hc : M.Connected) : LinearMap.ker M.vsum ≤ LinearMap.range M.bd := by
  intro h hh
  rw [LinearMap.mem_ker] at hh
  change ∑ v, h v = 0 at hh
  by_cases hD : Nonempty D
  · obtain ⟨d0⟩ := hD
    have key : h = ∑ v, h v • (Pi.single v (1 : ZMod 2) + Pi.single (M.vert d0) 1) := by
      funext w
      simp only [Finset.sum_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul, mul_add,
        Finset.sum_add_distrib]
      rw [← Finset.sum_mul, hh, zero_mul, add_zero]
      simp [Pi.single_apply]
    rw [key]
    exact Submodule.sum_mem _ fun v _ => Submodule.smul_mem _ _ (M.single_add_mem_range hc d0 v)
  · have : IsEmpty M.Vertex := by
      constructor; intro v
      obtain ⟨d, -⟩ := M.vert_surjective v
      exact hD ⟨d⟩
    have : h = 0 := funext fun v => isEmptyElim v
    rw [this]; exact Submodule.zero_mem _

/-- 连通且 `V - E + F = 2` 时，圈空间等于面边界张成的空间。 -/
theorem range_fbd_eq_ker_bd (hs : M.IsSphere) :
    LinearMap.range M.fbd = LinearMap.ker M.bd := by
  obtain ⟨hc, he⟩ := hs
  apply Submodule.eq_of_le_of_finrank_le M.range_fbd_le
  have h1 := LinearMap.finrank_range_add_finrank_ker M.fbd
  have h2 := LinearMap.finrank_range_add_finrank_ker M.bd
  have h3 := LinearMap.finrank_range_add_finrank_ker M.vsum
  have h4 : finrank (ZMod 2) (LinearMap.ker M.fbd) ≤ 1 := by
    refine (Submodule.finrank_mono (M.ker_fbd_le hc)).trans ?_
    refine (finrank_span_le_card ({fun _ => (1 : ZMod 2)} : Set (M.Face → ZMod 2))).trans ?_
    simp
  have h5 : finrank (ZMod 2) (LinearMap.range M.vsum) ≤ 1 := by
    refine (Submodule.finrank_le _).trans ?_
    simp
  have h6 : finrank (ZMod 2) (LinearMap.ker M.vsum) ≤ finrank (ZMod 2) (LinearMap.range M.bd) :=
    Submodule.finrank_mono (M.ker_vsum_le hc)
  rw [Module.finrank_fintype_fun_eq_card] at h1 h2 h3
  have he' : (Fintype.card M.Vertex : ℤ) - Fintype.card M.Edge + Fintype.card M.Face = 2 := by
    simpa [euler, numV, numE, numF, Nat.card_eq_fintype_card] using he
  omega

/-- **Jordan 型分隔**：球面地图上对 `α` 封闭、每个顶点处度为偶数的半边集 `E`，
是一组面 `S` 的边界：半边 `d` 在 `E` 中当且仅当它两侧的面恰有一个在 `S` 中。 -/
theorem even_eq_faceBoundary (hs : M.IsSphere) (E : Finset D) (hE : ∀ d ∈ E, M.α d ∈ E)
    (hev : ∀ v, Even (E.filter fun d => M.vert d = v).card) :
    ∃ S : Set M.Face, ∀ d, d ∈ E ↔ (M.face d ∈ S ↔ M.face (M.α d) ∉ S) := by
  classical
  let z : M.Edge → ZMod 2 := fun e => if ∃ d ∈ E, M.edge d = e then 1 else 0
  have hz : ∀ d, z (M.edge d) = if d ∈ E then 1 else 0 := by
    intro d
    by_cases hd : d ∈ E
    · have : ∃ d' ∈ E, M.edge d' = M.edge d := ⟨d, hd, rfl⟩
      simp [z, hd, this]
    · have : ¬ ∃ d' ∈ E, M.edge d' = M.edge d := by
        rintro ⟨d', hd', he⟩
        rcases (M.edge_eq_edge_iff d d').1 he with rfl | rfl
        · exact hd hd'
        · exact hd (by simpa [M.α_α] using hE _ hd')
      simp [z, hd, this]
  have hbd : M.bd z = 0 := by
    funext v
    rw [bd_apply]
    simp only [hz]
    have : (∑ d, if M.vert d = v then (if d ∈ E then (1 : ZMod 2) else 0) else 0) =
        ((E.filter fun d => M.vert d = v).card : ZMod 2) := by
      rw [Finset.card_filter, Nat.cast_sum]
      rw [← Finset.sum_subset (Finset.subset_univ E)]
      · refine Finset.sum_congr rfl fun d hd => ?_
        by_cases h : M.vert d = v <;> simp [h, hd]
      · intro d _ hd
        by_cases h : M.vert d = v <;> simp [h, hd]
    rw [this]
    obtain ⟨k, hk⟩ := hev v
    rw [hk]; push_cast; exact zmod2_add_self _
  have hmem : z ∈ LinearMap.range M.fbd := by
    rw [M.range_fbd_eq_ker_bd hs]; exact hbd
  obtain ⟨g, hg⟩ := hmem
  refine ⟨{f | g f = 1}, fun d => ?_⟩
  have := congrFun hg (M.edge d)
  rw [fbd_edge, hz] at this
  simp only [Set.mem_ofPred_eq]
  rw [← zmod2_add_eq_one_iff, this]
  by_cases hd : d ∈ E <;> simp [hd]

/-- 同一结论的“侧函数”形式：存在在每个面上取常值的 `s`，使 `s d ≠ s (α d)` 当且仅当 `d ∈ E`。 -/
theorem even_side (hs : M.IsSphere) (E : Finset D) (hE : ∀ d ∈ E, M.α d ∈ E)
    (hev : ∀ v, Even (E.filter fun d => M.vert d = v).card) :
    ∃ s : D → Prop, (∀ d, s (M.φ d) ↔ s d) ∧ ∀ d, d ∈ E ↔ (s d ↔ ¬ s (M.α d)) := by
  obtain ⟨S, hS⟩ := M.even_eq_faceBoundary hs E hE hev
  exact ⟨fun d => M.face d ∈ S, fun d => by simp only [M.face_φ], hS⟩

end CMap

end GNW
