module

public import GNW.DiscCycle
public import GNW.PlanarGlue
public import GNW.PlanarFaceDelete

@[expose] public section

/-!
# 外边界路的辅助引理（一）：顶点处的旋转弧、诱导旋转、面游走的绕行

供 `GNW.DiscOuter`（PROOF.md 2.3、2.4 的简单外边界路）使用。

* `G.InArc v x y w`（定义在 `GNW.DiscCycle`）：在 `v` 处从 `x` 按旋转走向 `y` 时严格经过 `w`。
  这里给出它的基本性质：二分、后继、子弧、轮换。
* 诱导旋转 `subRot` 在跳过的邻点都不保留时的值。
* 绕行引理 `excursion`：从半边 `(u, v)` 沿面走，进入只接在 `v` 上的点集 `S` 后必回到 `v`，
  若每次在 `v` 处转出时下一个邻点都在 `S` 中或是 `p`，则面上有半边 `(v, p)`。
-/

open Classical

namespace GNW

namespace OuterP

variable {V : Type*}

section arc

variable {G : PGraph V} {v x y : V}

/-! ### 位置：从 `a` 起按旋转走到 `z` 的最少步数 -/

private noncomputable def apos (G : PGraph V) (v a z : V) : ℕ :=
  if h : ∃ n, (G.rot v)^[n] a = z then Nat.find h else 0

private noncomputable def aper (G : PGraph V) (v a : V) : ℕ :=
  Function.minimalPeriod (G.rot v) a

private lemma mem_periodicPts_of_adj {a : V} (ha : G.adj v a) :
    a ∈ Function.periodicPts (G.rot v) := by
  obtain ⟨n, hn, h⟩ := G.rot_period ha
  exact Function.mk_mem_periodicPts hn h

private lemma aper_pos {a : V} (ha : G.adj v a) : 0 < aper G v a :=
  Function.minimalPeriod_pos_of_mem_periodicPts (mem_periodicPts_of_adj ha)

private lemma aper_eq {a b : V} (ha : G.adj v a) (hb : G.adj v b) : aper G v b = aper G v a := by
  obtain ⟨n, hn⟩ := G.rot_orbit ha hb
  unfold aper
  rw [← hn]
  exact Function.minimalPeriod_apply_iterate (mem_periodicPts_of_adj ha) n

private lemma apos_spec {a z : V} (ha : G.adj v a) (hz : G.adj v z) :
    (G.rot v)^[apos G v a z] a = z := by
  have h := G.rot_orbit ha hz
  unfold apos
  rw [dif_pos h]
  exact Nat.find_spec h

private lemma apos_le {a z : V} {n : ℕ} (h : (G.rot v)^[n] a = z) : apos G v a z ≤ n := by
  have h' : ∃ n, (G.rot v)^[n] a = z := ⟨n, h⟩
  unfold apos
  rw [dif_pos h']
  exact Nat.find_min' h' h

private lemma iter_mod_aper {a : V} (n : ℕ) :
    (G.rot v)^[n % aper G v a] a = (G.rot v)^[n] a := by
  unfold aper
  exact Function.iterate_mod_minimalPeriod_eq

private lemma apos_lt {a z : V} (ha : G.adj v a) (hz : G.adj v z) :
    apos G v a z < aper G v a := by
  have h2 : (G.rot v)^[apos G v a z % aper G v a] a = z := by
    rw [iter_mod_aper]; exact apos_spec ha hz
  exact lt_of_le_of_lt (apos_le h2) (Nat.mod_lt _ (aper_pos ha))

private lemma apos_of_iter {a z : V} (ha : G.adj v a) (hz : G.adj v z) {n : ℕ}
    (h : (G.rot v)^[n] a = z) : apos G v a z = n % aper G v a := by
  have h1 := apos_spec ha hz
  have h2 : (G.rot v)^[n % aper G v a] a = z := by rw [iter_mod_aper]; exact h
  exact Function.iterate_injOn_Iio_minimalPeriod (apos_lt ha hz) (Nat.mod_lt _ (aper_pos ha))
    (h1.trans h2.symm)

private lemma apos_self (a : V) : apos G v a a = 0 := by
  have h0 : (G.rot v)^[0] a = a := rfl
  have := apos_le (G := G) (v := v) h0
  omega

private lemma apos_inj {a z w : V} (ha : G.adj v a) (hz : G.adj v z) (hw : G.adj v w)
    (h : apos G v a z = apos G v a w) : z = w := by
  rw [← apos_spec ha hz, ← apos_spec ha hw, h]

private lemma apos_ne_zero {a z : V} (ha : G.adj v a) (hz : G.adj v z) (h : z ≠ a) :
    apos G v a z ≠ 0 := by
  intro e
  apply h
  have := apos_spec ha hz
  rw [e] at this
  exact this.symm

private lemma add_mod_cases {s t p : ℕ} (hs : s < p) (ht : t < p) :
    (t + s) % p = t + s ∨ (t + s) % p + p = t + s := by
  by_cases hlt : t + s < p
  · left; exact Nat.mod_eq_of_lt hlt
  · right
    rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    omega

private lemma apos_add {a b z : V} (ha : G.adj v a) (hb : G.adj v b) (hz : G.adj v z) :
    apos G v a z = apos G v a b + apos G v b z ∨
      apos G v a z + aper G v a = apos G v a b + apos G v b z := by
  have h : (G.rot v)^[apos G v b z + apos G v a b] a = z := by
    rw [Function.iterate_add_apply, apos_spec ha hb, apos_spec hb hz]
  have e0 := apos_of_iter ha hz h
  have h1 := apos_lt ha hb
  have h2 := apos_lt hb hz
  rw [aper_eq ha hb] at h2
  rcases add_mod_cases h1 h2 with e | e
  · rw [← e0] at e; left; omega
  · rw [← e0] at e; right; omega

/-- 弧的位置刻画。 -/
private lemma inArc_iff_apos {w : V} (hx : G.adj v x) (hy : G.adj v y) (hw : G.adj v w) :
    G.InArc v x y w ↔ 0 < apos G v x w ∧ apos G v x w < apos G v x y := by
  constructor
  · rintro ⟨j, hj, hjw, hjy⟩
    have hlt : j < apos G v x y := by
      by_contra hle
      exact hjy _ (not_lt.1 hle) (apos_spec hx hy)
    have hper := apos_lt hx hy
    have e := apos_of_iter hx hw hjw
    rw [Nat.mod_eq_of_lt (by omega)] at e
    omega
  · rintro ⟨h0, h1⟩
    refine ⟨apos G v x w, h0, apos_spec hx hw, fun j' hj' e => ?_⟩
    have := apos_le e
    omega

lemma inArc_adj {w : V} (hx : G.adj v x) (h : G.InArc v x y w) : G.adj v w := by
  obtain ⟨j, -, rfl, -⟩ := h
  exact G.rot_iterate_adj hx j

lemma inArc_ne_right {w : V} (h : G.InArc v x y w) : w ≠ y := by
  obtain ⟨j, -, hj, hy⟩ := h
  rw [← hj]
  exact hy j le_rfl

lemma inArc_ne_left {w : V} (hx : G.adj v x) (hy : G.adj v y) (hxy : x ≠ y)
    (h : G.InArc v x y w) : w ≠ x := by
  have hw := inArc_adj hx h
  rw [inArc_iff_apos hx hy hw] at h
  rintro rfl
  rw [apos_self] at h
  omega

lemma not_inArc_of_rot_eq {w : V} (hr : G.rot v x = y) : ¬ G.InArc v x y w := by
  rintro ⟨j, hj, -, hy⟩
  exact hy 1 (by omega) hr

/-- 二分：`v` 的邻点 `w` 不是 `x`、`y` 时，恰在两段弧之一中。 -/
lemma inArc_dich {w : V} (hx : G.adj v x) (hy : G.adj v y) (hw : G.adj v w) (hxy : x ≠ y)
    (hwx : w ≠ x) (hwy : w ≠ y) : G.InArc v x y w ∨ G.InArc v y x w := by
  rw [inArc_iff_apos hx hy hw, inArc_iff_apos hy hx hw]
  have a1 := apos_add hx hy hw
  have a2 := apos_add hx hy hx
  rw [apos_self] at a2
  have l1 := apos_lt hy hw
  have l2 := apos_lt hy hx
  rw [aper_eq hx hy] at l1 l2
  have l3 := apos_lt hx hw
  have l4 := apos_lt hx hy
  have n1 := apos_ne_zero hx hw hwx
  have n2 := apos_ne_zero hx hy (Ne.symm hxy)
  have n3 := apos_ne_zero hy hw hwy
  have n4 := apos_ne_zero hy hx hxy
  have n5 : apos G v x w ≠ apos G v x y := fun e => hwy (apos_inj hx hw hy e)
  omega

lemma inArc_asymm {w : V} (hx : G.adj v x) (hy : G.adj v y) (hxy : x ≠ y)
    (h : G.InArc v x y w) : ¬ G.InArc v y x w := by
  have hw := inArc_adj hx h
  rw [inArc_iff_apos hx hy hw] at h
  rw [inArc_iff_apos hy hx hw]
  have a1 := apos_add hx hy hw
  have a2 := apos_add hx hy hx
  rw [apos_self] at a2
  have l1 := apos_lt hy hw
  have l2 := apos_lt hy hx
  rw [aper_eq hx hy] at l1 l2
  omega

/-- `x` 的下一个邻点是 `y` 或在弧 `(x, y)` 中。 -/
lemma rot_inArc_first (hx : G.adj v x) (hy : G.adj v y) (hxy : x ≠ y) :
    G.rot v x = y ∨ G.InArc v x y (G.rot v x) := by
  have hr := G.rot_adj hx
  have e := apos_of_iter hx hr (n := 1) rfl
  have l := apos_lt hx hy
  have n := apos_ne_zero hx hy (Ne.symm hxy)
  rw [Nat.mod_eq_of_lt (by omega)] at e
  by_cases h1 : apos G v x y = 1
  · left; exact apos_inj hx hr hy (e.trans h1.symm)
  · right; rw [inArc_iff_apos hx hy hr]; omega

/-- 弧 `(x, y)` 中一点的下一个邻点是 `y` 或仍在弧中。 -/
lemma rot_inArc_succ {w : V} (hx : G.adj v x) (hy : G.adj v y) (hxy : x ≠ y)
    (h : G.InArc v x y w) : G.rot v w = y ∨ G.InArc v x y (G.rot v w) := by
  have hw := inArc_adj hx h
  have hr := G.rot_adj hw
  rw [inArc_iff_apos hx hy hw] at h
  have hit : (G.rot v)^[apos G v x w + 1] x = G.rot v w := by
    rw [Function.iterate_succ_apply', apos_spec hx hw]
  have e := apos_of_iter hx hr hit
  have l := apos_lt hx hy
  rw [Nat.mod_eq_of_lt (by omega)] at e
  by_cases h1 : apos G v x w + 1 = apos G v x y
  · left; exact apos_inj hx hr hy (e.trans h1)
  · right; rw [inArc_iff_apos hx hy hr]; omega

/-- `k` 在弧 `(x, y)` 中，则弧 `(x, k)` 含于弧 `(x, y)`。 -/
lemma inArc_sub_left {k w : V} (hx : G.adj v x) (hy : G.adj v y) (hxy : x ≠ y)
    (hk : G.InArc v x y k) (hw : G.InArc v x k w) : G.InArc v x y w := by
  have hka := inArc_adj hx hk
  have hwa := inArc_adj hx hw
  rw [inArc_iff_apos hx hy hka] at hk
  rw [inArc_iff_apos hx hka hwa] at hw
  rw [inArc_iff_apos hx hy hwa]
  omega

/-- `k` 在弧 `(x, y)` 中，则弧 `(k, y)` 含于弧 `(x, y)`。 -/
lemma inArc_sub_right {k w : V} (hx : G.adj v x) (hy : G.adj v y) (hxy : x ≠ y)
    (hk : G.InArc v x y k) (hw : G.InArc v k y w) : G.InArc v x y w := by
  have hka := inArc_adj hx hk
  have hwa := inArc_adj hka hw
  rw [inArc_iff_apos hx hy hka] at hk
  rw [inArc_iff_apos hka hy hwa] at hw
  rw [inArc_iff_apos hx hy hwa]
  have a1 := apos_add hx hka hwa
  have a2 := apos_add hx hka hy
  have l1 := apos_lt hka hwa
  have l2 := apos_lt hka hy
  have l3 := apos_lt hx hy
  rw [aper_eq hx hka] at l1 l2
  omega

/-- 绕序 `x, k, y` 从 `y` 读：`x` 在弧 `(y, k)` 中。 -/
lemma inArc_rotl {k : V} (hx : G.adj v x) (hy : G.adj v y) (hxy : x ≠ y)
    (hk : G.InArc v x y k) : G.InArc v y k x := by
  have hka := inArc_adj hx hk
  rw [inArc_iff_apos hx hy hka] at hk
  rw [inArc_iff_apos hy hka hx]
  have a1 := apos_add hx hy hka
  have a2 := apos_add hx hy hx
  rw [apos_self] at a2
  have l1 := apos_lt hy hka
  have l2 := apos_lt hy hx
  have l3 := apos_lt hx hy
  rw [aper_eq hx hy] at l1 l2
  omega

/-- 绕序 `x, k, y` 从 `k` 读：`y` 在弧 `(k, x)` 中。 -/
lemma inArc_rotr {k : V} (hx : G.adj v x) (hy : G.adj v y) (hxy : x ≠ y)
    (hk : G.InArc v x y k) : G.InArc v k x y := by
  have hka := inArc_adj hx hk
  rw [inArc_iff_apos hx hy hka] at hk
  rw [inArc_iff_apos hka hx hy]
  have a1 := apos_add hx hka hy
  have a2 := apos_add hx hka hx
  rw [apos_self] at a2
  have l1 := apos_lt hka hy
  have l2 := apos_lt hka hx
  have l3 := apos_lt hx hy
  rw [aper_eq hx hka] at l1 l2
  omega

end arc

section subRot

variable (G : PGraph V)

private lemma subRot_eq_of' {K : V → V → Prop} {v u : V} {k : ℕ} (hk0 : 0 < k)
    (hk : K v ((G.rot v)^[k] u)) (hmin : ∀ k', 0 < k' → k' < k → ¬ K v ((G.rot v)^[k'] u)) :
    G.subRot K v u = (G.rot v)^[k] u := by
  have hex : ∃ k, 0 < k ∧ K v ((G.rot v)^[k] u) := ⟨k, hk0, hk⟩
  unfold PGraph.subRot
  rw [dif_pos hex]
  have : Nat.find hex = k := by
    apply le_antisymm
    · exact Nat.find_min' hex ⟨hk0, hk⟩
    · rcases Nat.lt_or_ge (Nat.find hex) k with hlt | hge
      · exact absurd (Nat.find_spec hex).2 (hmin _ (Nat.find_spec hex).1 hlt)
      · exact hge
  rw [this]

/-- 下一个邻点保留时，诱导旋转就是原旋转。 -/
lemma subRot_eq_rot (K : V → V → Prop) {v x : V} (hr : K v (G.rot v x)) :
    G.subRot K v x = G.rot v x :=
  subRot_eq_of' G (k := 1) one_pos hr (fun _ h1 h2 => absurd h2 (by omega))

/-- 弧 `(x, y)` 中的邻点都不保留、`y` 保留时，诱导旋转把 `x` 送到 `y`。 -/
lemma subRot_eq_of_arc (K : V → V → Prop) {v x y : V} (hx : G.adj v x) (hy : G.adj v y)
    (hxy : x ≠ y) (hKy : K v y) (harc : ∀ w, G.InArc v x y w → ¬ K v w) :
    G.subRot K v x = y := by
  have hpos : 0 < apos G v x y := Nat.pos_of_ne_zero (apos_ne_zero hx hy (Ne.symm hxy))
  have hs := apos_spec hx hy
  rw [subRot_eq_of' G hpos (by rw [hs]; exact hKy), hs]
  intro k' h1 h2
  apply harc
  refine ⟨k', h1, rfl, fun j' hj' e => ?_⟩
  have := apos_le e
  omega

end subRot

/-- 绕行中的「内部」半边：`(v 或 S 中点, S 中点)` 或 `(S 中点, v)`。 -/
private def ExcInner (S : Set V) (v : V) (d : V × V) : Prop :=
  ((d.1 = v ∨ d.1 ∈ S) ∧ d.2 ∈ S) ∨ (d.1 ∈ S ∧ d.2 = v)

/-- **绕行**：点集 `S` 只接在 `v` 上（`S` 中点的邻点都在 `S` 中或是 `v`），`u, v ∉ S`。
若在 `v` 处从 `u` 或从 `S` 中的邻点转出时，下一个邻点都在 `S` 中或是 `p`，
则半边 `(u, v)` 所在的面上有半边 `(v, p)`。 -/
theorem excursion (G : PGraph V) {u v p : V} (S : Set V) (huv : G.adj u v) (hu : u ∉ S)
    (hv : v ∉ S) (hS : ∀ y ∈ S, ∀ z, G.adj y z → z ∈ S ∨ z = v)
    (hstep : ∀ x, (x = u ∨ (x ∈ S ∧ G.adj v x)) → G.rot v x ∈ S ∨ G.rot v x = p) :
    G.DartOnFace u v v p := by
  have key : ∀ k, G.DartOnFace u v v p ∨ ExcInner S v (G.dartSeq u v (k + 1)) := by
    intro k
    induction k with
    | zero =>
      rcases hstep u (Or.inl rfl) with h | h
      · right; unfold ExcInner; exact Or.inl ⟨Or.inl rfl, h⟩
      · left; exact ⟨1, congrArg (Prod.mk v) h⟩
    | succ k ih =>
      rcases ih with hf | hI
      · exact Or.inl hf
      · have hadj := G.dartSeq_adj huv (k + 1)
        have hnext : G.dartSeq u v (k + 1 + 1) =
            ((G.dartSeq u v (k + 1)).2,
              G.rot (G.dartSeq u v (k + 1)).2 (G.dartSeq u v (k + 1)).1) := rfl
        rcases hd : G.dartSeq u v (k + 1) with ⟨a, b⟩
        rw [hd] at hI hadj hnext
        unfold ExcInner at hI
        rcases hI with ⟨-, hb⟩ | ⟨ha, hb⟩
        · right
          rw [hnext]
          unfold ExcInner
          have hr : G.adj b (G.rot b a) := G.rot_adj (G.adj_symm hadj)
          rcases hS b hb _ hr with h | h
          · exact Or.inl ⟨Or.inr hb, h⟩
          · exact Or.inr ⟨hb, h⟩
        · have hb' : b = v := hb
          rw [hb'] at hnext hadj
          rcases hstep a (Or.inr ⟨ha, G.adj_symm hadj⟩) with h | h
          · right; rw [hnext]; unfold ExcInner; exact Or.inl ⟨Or.inl rfl, h⟩
          · left; exact ⟨k + 1 + 1, hnext.trans (congrArg (Prod.mk v) h)⟩
  obtain ⟨N, hN, hNe⟩ := G.dartSeq_periodic huv
  obtain ⟨k, rfl⟩ : ∃ k, N = k + 1 := ⟨N - 1, by omega⟩
  rcases key k with h | h
  · exact h
  · rw [hNe] at h
    unfold ExcInner at h
    rcases h with ⟨-, h⟩ | ⟨h, -⟩
    · exact absurd h hv
    · exact absurd h hu

end OuterP

end GNW
