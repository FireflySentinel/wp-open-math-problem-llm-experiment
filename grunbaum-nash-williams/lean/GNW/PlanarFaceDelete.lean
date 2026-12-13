module

public import GNW.PlanarBasic

@[expose] public section

/-!
# 面在删边、删点下的合并

子图 `P.restrict D` 的面：原图中被删去的边把相邻的面连起来，连起来的面在子图的每个连通分支里
合成同一个面。所有者：b 组 F。

证明：取子图中半边 `(a, b)` 所在面的边界边集 `FaceBd a b`（恰有一侧在该面上的边），它各点度数为偶、
含于子图的边。对原图 `P` 用 `jordan` 得两侧函数 `s`：`s` 在原图的面上取常值，穿过被删的边不变，
所以在 `Merged` 半边上取常值；`s` 沿子图的诱导旋转也在面上取常值。再与「是否在面 `(a,b)` 上」
比较，两者之差在子图的每个连通分支上是常值，于是同一分支里与 `(a,b)` 同 `s` 值的保留半边都在面
`(a,b)` 上。
-/

open Classical

namespace GNW

namespace PGraph

variable {V : Type*} (P : PGraph V)

/-! ## 面置换 -/

/-- 面置换的一步：半边 `(u, v)` 到 `(v, rot v u)`。 -/
def faceStep (d : V × V) : V × V := (d.2, P.rot d.2 d.1)

lemma dartSeq_eq_iterate (u v : V) (n : ℕ) : P.dartSeq u v n = P.faceStep^[n] (u, v) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ← ih]; rfl

/-- 从第 `m` 个半边重新出发。 -/
lemma dartSeq_shift (u v : V) (m n : ℕ) :
    P.dartSeq u v (m + n) = P.dartSeq (P.dartSeq u v m).1 (P.dartSeq u v m).2 n := by
  rw [dartSeq_eq_iterate, dartSeq_eq_iterate, dartSeq_eq_iterate, Nat.add_comm,
    Function.iterate_add_apply]

lemma faceStep_adj {d : V × V} (h : P.adj d.1 d.2) : P.adj (P.faceStep d).1 (P.faceStep d).2 :=
  P.rot_adj (P.adj_symm h)

lemma faceStep_inj {d e : V × V} (hd : P.adj d.1 d.2) (he : P.adj e.1 e.2)
    (h : P.faceStep d = P.faceStep e) : d = e := by
  obtain ⟨d1, d2⟩ := d
  obtain ⟨e1, e2⟩ := e
  simp only [faceStep, Prod.mk.injEq] at h hd he
  obtain ⟨rfl, h2⟩ := h
  rw [P.rot_inj (P.adj_symm hd) (P.adj_symm he) h2]

lemma faceStep_iterate_adj {d : V × V} (h : P.adj d.1 d.2) (n : ℕ) :
    P.adj (P.faceStep^[n] d).1 (P.faceStep^[n] d).2 := by
  induction n with
  | zero => exact h
  | succ n ih => rw [Function.iterate_succ_apply']; exact P.faceStep_adj ih

lemma faceStep_iterate_inj {d e : V × V} (hd : P.adj d.1 d.2) (he : P.adj e.1 e.2) (n : ℕ)
    (h : P.faceStep^[n] d = P.faceStep^[n] e) : d = e := by
  induction n generalizing d e with
  | zero => simpa using h
  | succ n ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply] at h
    exact P.faceStep_inj hd he (ih (P.faceStep_adj hd) (P.faceStep_adj he) h)

/-- 面置换的轨道是周期的。 -/
lemma faceStep_period {d : V × V} (h : P.adj d.1 d.2) : ∃ n, 0 < n ∧ P.faceStep^[n] d = d := by
  have hmem : ∀ n, P.faceStep^[n] d ∈ P.verts ×ˢ P.verts := fun n =>
    Finset.mem_product.2 ⟨P.adj_mem (P.faceStep_iterate_adj h n),
      P.adj_mem' (P.faceStep_iterate_adj h n)⟩
  let f : ℕ → (P.verts ×ˢ P.verts : Finset (V × V)) := fun n => ⟨P.faceStep^[n] d, hmem n⟩
  obtain ⟨i, j, hij, hf⟩ := Finite.exists_ne_map_eq_of_infinite f
  have key : ∀ i j, i < j → P.faceStep^[i] d = P.faceStep^[j] d →
      ∃ n, 0 < n ∧ P.faceStep^[n] d = d := by
    intro i j hij he
    refine ⟨j - i, by omega, ?_⟩
    have : P.faceStep^[i] (P.faceStep^[j - i] d) = P.faceStep^[i] d := by
      rw [← Function.iterate_add_apply, Nat.add_sub_of_le hij.le]; exact he.symm
    exact P.faceStep_iterate_inj (P.faceStep_iterate_adj h _) h i this
  have hf' : P.faceStep^[i] d = P.faceStep^[j] d := congrArg Subtype.val hf
  rcases lt_or_gt_of_ne hij with hlt | hlt
  · exact key i j hlt hf'
  · exact key j i hlt hf'.symm

lemma dartSeq_adj {u v : V} (h : P.adj u v) (n : ℕ) :
    P.adj (P.dartSeq u v n).1 (P.dartSeq u v n).2 := by
  induction n with
  | zero => exact h
  | succ n ih => exact P.rot_adj (P.adj_symm ih)

lemma dartSeq_periodic {u v : V} (h : P.adj u v) : ∃ n, 0 < n ∧ P.dartSeq u v n = (u, v) := by
  obtain ⟨n, hn, he⟩ := P.faceStep_period (d := (u, v)) h
  exact ⟨n, hn, by rw [dartSeq_eq_iterate]; exact he⟩

/-- 同面关系对称。 -/
lemma dartOnFace_symm {u v a b : V} (h : P.adj u v) (hf : P.DartOnFace u v a b) :
    P.DartOnFace a b u v := by
  obtain ⟨n, hn⟩ := hf
  obtain ⟨p, hp, hpe⟩ := P.faceStep_period (d := (u, v)) h
  refine ⟨(p - 1) * n, ?_⟩
  rw [dartSeq_eq_iterate] at hn ⊢
  rw [← hn, ← Function.iterate_add_apply]
  have hpn : (p - 1) * n + n = p * n := by
    obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
    rw [Nat.add_sub_cancel]; ring
  rw [hpn]
  exact Function.IsPeriodicPt.mul_const (f := P.faceStep) (m := p) (x := (u, v)) hpe n

/-- 同面关系传递。 -/
lemma dartOnFace_trans {u v a b c d : V} (h1 : P.DartOnFace u v a b) (h2 : P.DartOnFace a b c d) :
    P.DartOnFace u v c d := by
  obtain ⟨n, hn⟩ := h1
  obtain ⟨m, hm⟩ := h2
  refine ⟨n + m, ?_⟩
  rw [dartSeq_shift, hn]; exact hm

lemma dartOnFace_refl (u v : V) : P.DartOnFace u v u v := ⟨0, rfl⟩

lemma dartOnFace_one (u v : V) : P.DartOnFace u v v (P.rot v u) := ⟨1, rfl⟩

/-- 半边 `(u, v)` 与它的后继 `(v, rot v u)` 同在或同不在面 `(a, b)` 上。 -/
lemma dartOnFace_step_iff {a b u v : V} (h : P.adj u v) :
    P.DartOnFace a b v (P.rot v u) ↔ P.DartOnFace a b u v :=
  ⟨fun h1 => P.dartOnFace_trans h1 (P.dartOnFace_symm h (P.dartOnFace_one u v)),
    fun h1 => P.dartOnFace_trans h1 (P.dartOnFace_one u v)⟩

/-! ## 面的边界边集 -/

/-- 半边 `(a, b)` 所在面的边界边集：恰有一侧在该面上的边。 -/
def FaceBd (a b x y : V) : Prop := P.adj x y ∧ (P.DartOnFace a b x y ↔ ¬ P.DartOnFace a b y x)

lemma faceBd_symm {a b x y : V} (h : P.FaceBd a b x y) : P.FaceBd a b y x :=
  ⟨P.adj_symm h.1, by have := h.2; tauto⟩

/-- 面的边界边集各点度数为偶：绕 `v` 的旋转把进入 `v` 的面上半边一一对到离开 `v` 的面上半边。 -/
lemma faceBd_even {a b : V} (v : V) :
    Even (P.verts.filter (fun u => P.FaceBd a b v u)).card := by
  set A := P.verts.filter (fun u => P.adj v u ∧ P.DartOnFace a b u v) with hA
  set B := P.verts.filter (fun u => P.adj v u ∧ P.DartOnFace a b v u) with hB
  have himg : A.image (P.rot v) = B := by
    ext w
    simp only [Finset.mem_image, hA, hB, Finset.mem_filter]
    constructor
    · rintro ⟨u, ⟨-, hvu, hf⟩, rfl⟩
      exact ⟨P.adj_mem' (P.rot_adj hvu), P.rot_adj hvu,
        (P.dartOnFace_step_iff (P.adj_symm hvu)).2 hf⟩
    · rintro ⟨-, hvw, hf⟩
      refine ⟨P.rotInv v w, ⟨P.adj_mem' (P.rotInv_adj hvw), P.rotInv_adj hvw, ?_⟩,
        P.rot_rotInv hvw⟩
      have h' : P.DartOnFace a b v (P.rot v (P.rotInv v w)) := by rw [P.rot_rotInv hvw]; exact hf
      exact (P.dartOnFace_step_iff (P.adj_symm (P.rotInv_adj hvw))).1 h'
  have hcard : B.card = A.card := by
    rw [← himg]
    exact Finset.card_image_of_injOn (fun x hx y hy hxy =>
      P.rot_inj (Finset.mem_filter.1 hx).2.1 (Finset.mem_filter.1 hy).2.1 hxy)
  have hsplit : P.verts.filter (fun u => P.FaceBd a b v u) = (B \ A) ∪ (A \ B) := by
    ext u
    rw [Finset.mem_filter]
    simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_sdiff, hA, hB]
    unfold FaceBd
    tauto
  have hdisj : (B \ A) ∩ (A \ B) = ∅ := by
    ext u
    simp only [Finset.mem_inter, Finset.mem_sdiff]
    constructor
    · intro h; exact absurd h.1.1 h.2.2
    · intro h; simp at h
  have e1 := Finset.card_union_add_card_inter (B \ A) (A \ B)
  have e2 := Finset.card_sdiff_add_card_inter B A
  have e3 := Finset.card_sdiff_add_card_inter A B
  rw [hdisj, Finset.card_empty, ← hsplit] at e1
  rw [Finset.inter_comm] at e2
  exact ⟨A.card - (A ∩ B).card, by omega⟩

/-! ## 合并的面 -/

/-- 从半边 \`(u0, v0)\` 所在的面出发，沿面走、并穿过被删去的边（不在 \`D.K\` 中）能到达的半边。 -/
inductive Merged (D : P.SubData) (u0 v0 : V) : V → V → Prop
  | base : Merged D u0 v0 u0 v0
  | step {a b : V} : Merged D u0 v0 a b → Merged D u0 v0 b (P.rot b a)
  | cross {a b : V} : Merged D u0 v0 a b → ¬ D.K a b → Merged D u0 v0 b a

lemma merged_adj (D : P.SubData) {u0 v0 : V} (h0 : P.adj u0 v0) {a b : V}
    (h : P.Merged D u0 v0 a b) : P.adj a b := by
  induction h with
  | base => exact h0
  | step _ ih => exact P.rot_adj (P.adj_symm ih)
  | cross _ _ ih => exact P.adj_symm ih

lemma merged_dartSeq (D : P.SubData) (u0 v0 : V) (n : ℕ) :
    P.Merged D u0 v0 (P.dartSeq u0 v0 n).1 (P.dartSeq u0 v0 n).2 := by
  induction n with
  | zero => exact Merged.base
  | succ n ih => exact Merged.step ih

/-- 面上的点是某个 \`Merged\` 半边的头。 -/
lemma onFace_merged (D : P.SubData) {u0 v0 x : V} (h0 : P.adj u0 v0) (hx : P.OnFace u0 v0 x) :
    ∃ u, P.Merged D u0 v0 u x := by
  obtain ⟨n, hn⟩ := hx
  obtain ⟨p, hp, hpe⟩ := P.dartSeq_periodic h0
  refine ⟨(P.dartSeq u0 v0 (n + p - 1)).1, ?_⟩
  have h := P.merged_dartSeq D u0 v0 (n + p - 1)
  have hnp : P.dartSeq u0 v0 (p + n) = P.dartSeq u0 v0 n := by
    rw [dartSeq_shift, hpe]
  have h2 : (P.dartSeq u0 v0 (n + p - 1 + 1)).1 = x := by
    rw [Nat.sub_add_cancel (show 1 ≤ n + p by omega), Nat.add_comm, hnp]; exact hn
  have he : (P.dartSeq u0 v0 (n + p - 1)).2 = x := h2
  rw [he] at h; exact h

/-- 布尔值的小引理：`p ≠ q` 恰当 `X`、`Y` 恰有一个成立时，两边的比较同真假。 -/
private lemma bool_flip_aux {p q r : Bool} {X Y : Prop} (h : p ≠ q ↔ (X ↔ ¬ Y)) :
    (q = r ↔ Y) ↔ (p = r ↔ X) := by
  cases p <;> cases q <;> cases r <;> by_cases hX : X <;> by_cases hY : Y <;> simp_all

/-- 主引理：被删边连起来的面中保留下来的半边，在子图的同一连通分支里同在一个面上。 -/
theorem merged_sameFace (D : P.SubData) {u0 v0 : V} (h0 : P.adj u0 v0) {a b c d : V}
    (hab : D.K a b) (hcd : D.K c d) (h1 : P.Merged D u0 v0 a b) (h2 : P.Merged D u0 v0 c d)
    (hconn : (P.restrict D).ReachIn ↑D.W a c) : (P.restrict D).DartOnFace a b c d := by
  set Q := P.restrict D with hQ
  -- 子图中面 `(a, b)` 的边界边集
  let E : V → V → Prop := Q.FaceBd a b
  have hEK : ∀ {x y}, E x y → D.K x y := fun h => h.1
  have hEs : ∀ {x y}, E x y → E y x := fun h => Q.faceBd_symm h
  have hEadj : ∀ {x y}, E x y → P.adj x y := fun h => D.K_adj h.1
  have hEv : ∀ v, Even (P.verts.filter (fun u => E v u)).card := by
    intro v
    have : P.verts.filter (fun u => E v u) = Q.verts.filter (fun u => E v u) := by
      ext u; simp only [Finset.mem_filter]
      constructor
      · rintro ⟨-, h⟩; exact ⟨D.K_mem (D.K_symm (hEK h)), h⟩
      · rintro ⟨-, h⟩; exact ⟨P.adj_mem' (hEadj h), h⟩
    rw [this]; exact Q.faceBd_even (a := a) (b := b) v
  obtain ⟨s, hface, hflip⟩ := P.jordan E hEs hEadj hEv
  -- `s` 在 `Merged` 半边上取常值
  have hM : ∀ {x y}, P.Merged D u0 v0 x y → s x y = s u0 v0 := by
    intro x y hm
    induction hm with
    | base => rfl
    | @step x y hm ih => rw [hface (P.merged_adj D h0 hm), ih]
    | @cross x y hm hK ih =>
      have hxy := P.merged_adj D h0 hm
      have : s x y = s y x := by
        by_contra hne
        exact hK (hEK ((hflip hxy).1 hne))
      rw [← this, ih]
  -- `s` 沿子图的诱导旋转在面上取常值
  have hsK : ∀ {x y}, D.K x y → s y (Q.rot y x) = s x y := fun h =>
    subRot_side D.K_adj E hEK s hface hflip h (D.K_symm h)
  -- 比较 `s` 与「在面 `(a, b)` 上」
  let R : V → V → Prop := fun x y => (s x y = s a b ↔ Q.DartOnFace a b x y)
  have hRab : R a b := ⟨fun _ => Q.dartOnFace_refl a b, fun _ => rfl⟩
  have hR1 : ∀ {x y}, D.K x y → (R y (Q.rot y x) ↔ R x y) := by
    intro x y h
    show (s y (Q.rot y x) = s a b ↔ Q.DartOnFace a b y (Q.rot y x)) ↔
      (s x y = s a b ↔ Q.DartOnFace a b x y)
    rw [hsK h, Q.dartOnFace_step_iff (a := a) (b := b) (show Q.adj x y from h)]
  have hR2 : ∀ {x y}, D.K x y → (R y x ↔ R x y) := by
    intro x y h
    have h' : s x y ≠ s y x ↔ (Q.DartOnFace a b x y ↔ ¬ Q.DartOnFace a b y x) :=
      (hflip (D.K_adj h)).trans ⟨fun he => he.2, fun he => ⟨h, he⟩⟩
    show (s y x = s a b ↔ Q.DartOnFace a b y x) ↔ (s x y = s a b ↔ Q.DartOnFace a b x y)
    exact bool_flip_aux h'
  have hR3 : ∀ {x y z}, D.K x y → D.K x z → R x y → R x z := by
    intro x y z hy hz hr
    have key : ∀ n, R x ((Q.rot x)^[n] y) := by
      intro n
      induction n with
      | zero => exact hr
      | succ n ih =>
        rw [Function.iterate_succ_apply']
        have hw : D.K x ((Q.rot x)^[n] y) := Q.rot_iterate_adj (show Q.adj x y from hy) n
        exact (hR1 (D.K_symm hw)).2 ((hR2 hw).2 ih)
    obtain ⟨n, hn⟩ := Q.rot_orbit (show Q.adj x y from hy) (show Q.adj x z from hz)
    rw [← hn]; exact key n
  have hR4 : ∀ x, Relation.ReflTransGen (Q.adjIn ↑D.W) a x → ∀ y, D.K x y → R x y := by
    intro x hx
    induction hx with
    | refl => intro y hy; exact hR3 hab hy hRab
    | @tail x' x'' _ hst ih =>
      intro y hy
      have hk : D.K x' x'' := hst.1
      exact hR3 (D.K_symm hk) hy ((hR2 hk).2 (ih x'' hk))
  exact (hR4 c hconn d hcd).1 (by rw [hM h2, hM h1])

/-- `x` 是 `Merged` 半边 `(u, x)` 之头、且 `x` 在子图中有邻点，则 `(x, subRot x u)` 也是 `Merged` 半边：
绕 `x` 往后转，经过的被删边都可以穿过。 -/
lemma merged_subRot (D : P.SubData) {u0 v0 u x : V} (hx : P.Merged D u0 v0 u x)
    (hex : ∃ k, 0 < k ∧ D.K x ((P.rot x)^[k] u)) :
    P.Merged D u0 v0 x ((P.rot x)^[Nat.find hex] u) := by
  have hm : ∀ j, 0 < j → j ≤ Nat.find hex → P.Merged D u0 v0 x ((P.rot x)^[j] u) := by
    intro j hj0 hjk
    induction j with
    | zero => omega
    | succ j ih =>
      rcases Nat.eq_zero_or_pos j with hj | hpos
      · subst hj; exact Merged.step hx
      · have hjlt : j < Nat.find hex := by omega
        have hnot := Nat.find_min hex hjlt
        have hnK : ¬ D.K x ((P.rot x)^[j] u) := fun hK => hnot ⟨hpos, hK⟩
        have := Merged.cross (ih hpos (by omega)) hnK
        rw [Function.iterate_succ_apply']
        exact Merged.step this
  exact hm _ (Nat.find_spec hex).1 le_rfl

/-- 顶点版本：作为某个 \`Merged\` 半边之头、且在子图中有邻点的顶点，落在同一面上。 -/
theorem merged_onFace (D : P.SubData) {u0 v0 : V} (h0 : P.adj u0 v0) {a b u x : V}
    (hab : D.K a b) (h1 : P.Merged D u0 v0 a b) (hx : P.Merged D u0 v0 u x) (hxW : x ∈ D.W)
    (hxdeg : ∃ w, D.K x w) (hconn : (P.restrict D).ReachIn ↑D.W a x) :
    (P.restrict D).OnFace a b x := by
  have hux : P.adj u x := P.merged_adj D h0 hx
  obtain ⟨w, hw⟩ := hxdeg
  have hex : ∃ k, 0 < k ∧ D.K x ((P.rot x)^[k] u) := by
    obtain ⟨n, hn⟩ := P.rot_orbit (P.adj_symm hux) (D.K_adj hw)
    obtain ⟨p, hp, hpu⟩ := P.rot_period (P.adj_symm hux)
    refine ⟨n + p, by omega, ?_⟩
    rw [Function.iterate_add_apply, hpu, hn]; exact hw
  have hy := P.merged_subRot D hx hex
  obtain ⟨n, hn⟩ := P.merged_sameFace D h0 hab (Nat.find_spec hex).2 h1 hy hconn
  exact ⟨n, by show ((P.restrict D).dartSeq a b n).1 = x; rw [hn]⟩

end PGraph

end GNW
