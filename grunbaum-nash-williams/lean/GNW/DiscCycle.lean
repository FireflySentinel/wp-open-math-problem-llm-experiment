module

public import GNW.DiscPG
public import GNW.PlanarGlue

@[expose] public section

/-!
# 圈的两侧与盘边段的分隔

* 圈的两侧（Jordan）：`PGraph.cycle_sides`。
* 盘边段的分隔：一条连接两端点 `t a`、`t c` 的路把 `[a, c)` 各段与其余各段上露出的点分开
  （`PDisc.seg_separate`）；特例是交错四端点的两条路必相交（`PDisc.crossing`）。

证明：对圈的边集用 `PGraph.jordan` 取两侧函数 `s`（`PGraph.cycle_jordan`）；圈外的点处 `s` 绕一圈不变，
圈上一点处 `s` 恰在跨过两条圈边时翻转（`sA_off`、`sA_arc`）。盘边段的分隔对圈 `ω :: P` 做同样的论证。
-/

open Classical

namespace GNW

namespace PGraph

variable {V : Type*} (G : PGraph V)

/-- 在 `v` 处按旋转从 `x` 走向 `y` 时严格经过的邻点 `w`（不含 `x`、`y`）。 -/
def InArc (v x y w : V) : Prop :=
  ∃ j, 0 < j ∧ (G.rot v)^[j] x = w ∧ ∀ j' ≤ j, (G.rot v)^[j'] x ≠ y

/-- 点集 `A` 在 `G` 中连通。 -/
def ConnOn (A : Set V) : Prop := ∀ x ∈ A, ∀ y ∈ A, G.ReachIn A x y

/-- 圈的第 `k` 个点（下标模圈长）。 -/
def cycAt (C : List V) (h : C ≠ []) (k : ℕ) : V :=
  C.get ⟨k % C.length, Nat.mod_lt _ (List.length_pos_of_ne_nil h)⟩

private lemma mod_two_aux (L j : ℕ) (h : j < 2 * L) : j % L = if j < L then j else j - L := by
  split_ifs with h1
  · exact Nat.mod_eq_of_lt h1
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]

private lemma mod_ne_aux (L k d : ℕ) (hd : 0 < d) (hdL : d < L) : (k + d) % L ≠ k % L := by
  intro h
  rw [← Nat.mod_add_mod k L d] at h
  have hr : k % L < L := Nat.mod_lt _ (by omega)
  rw [mod_two_aux L (k % L + d) (by omega)] at h
  split_ifs at h <;> omega

section cycTools

variable {C : List V} (hC : C ≠ [])

lemma cycAt_mem (k : ℕ) : cycAt C hC k ∈ C := List.get_mem _ _

lemma cycAt_congr {k k' : ℕ} (h : k % C.length = k' % C.length) : cycAt C hC k = cycAt C hC k' := by
  unfold cycAt; congr 1; exact Fin.ext h

lemma cycAt_of_lt {k : ℕ} (hk : k < C.length) : cycAt C hC k = C[k] := by
  unfold cycAt; simp [Nat.mod_eq_of_lt hk]

lemma cycAt_eq_iff (hnd : C.Nodup) {k k' : ℕ} :
    cycAt C hC k = cycAt C hC k' ↔ k % C.length = k' % C.length := by
  unfold cycAt; rw [hnd.get_inj_iff, Fin.ext_iff]

lemma exists_cycAt {v : V} (hv : v ∈ C) : ∃ i, i < C.length ∧ cycAt C hC i = v := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hv
  exact ⟨i, hi, cycAt_of_lt hC hi⟩

/-- 圈上相邻两项（含首尾闭合边）。 -/
def cycE (C : List V) (hC : C ≠ []) (u v : V) : Prop :=
  ∃ k, (cycAt C hC k = u ∧ cycAt C hC (k + 1) = v) ∨ (cycAt C hC (k + 1) = u ∧ cycAt C hC k = v)

lemma cycE_symm {u v : V} (h : cycE C hC u v) : cycE C hC v u := by
  obtain ⟨k, h | h⟩ := h
  · exact ⟨k, Or.inr ⟨h.2, h.1⟩⟩
  · exact ⟨k, Or.inl ⟨h.2, h.1⟩⟩

lemma cycE_mem {u v : V} (h : cycE C hC u v) : u ∈ C := by
  obtain ⟨k, h | h⟩ := h
  · rw [← h.1]; exact cycAt_mem hC _
  · rw [← h.1]; exact cycAt_mem hC _

lemma cycE_iff (hnd : C.Nodup) (k : ℕ) {u : V} :
    cycE C hC (cycAt C hC k) u ↔ u = cycAt C hC (k + 1) ∨ u = cycAt C hC (k + C.length - 1) := by
  have hL : 0 < C.length := List.length_pos_of_ne_nil hC
  constructor
  · rintro ⟨j, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · left
      rw [← h2]
      rw [cycAt_eq_iff hC hnd] at h1 ⊢
      exact Nat.ModEq.add_right 1 h1
    · right
      rw [← h2]
      rw [cycAt_eq_iff hC hnd] at h1 ⊢
      have := Nat.ModEq.add_right (C.length - 1) h1
      rw [show j + 1 + (C.length - 1) = j + C.length by omega,
        show k + (C.length - 1) = k + C.length - 1 by omega] at this
      unfold Nat.ModEq at this
      rwa [Nat.add_mod_right] at this
  · rintro (h | h)
    · exact ⟨k, Or.inl ⟨rfl, h.symm⟩⟩
    · refine ⟨k + C.length - 1, Or.inr ⟨?_, h.symm⟩⟩
      rw [cycAt_eq_iff hC hnd, show k + C.length - 1 + 1 = k + C.length by omega, Nat.add_mod_right]

lemma cycAt_adj_lt (hcy : G.IsCycle C) {r : ℕ} (hr : r < C.length) :
    G.adj (cycAt C hC r) (cycAt C hC (r + 1)) := by
  have hL : 0 < C.length := List.length_pos_of_ne_nil hC
  rcases Nat.lt_or_ge (r + 1) C.length with h1 | h1
  · rw [cycAt_of_lt hC hr, cycAt_of_lt hC h1]
    exact hcy.1.2.1.getElem r h1
  · have hr1 : r + 1 = C.length := by omega
    rw [cycAt_congr hC (show (r + 1) % C.length = 0 % C.length by
      rw [hr1, Nat.mod_self, Nat.zero_mod]), cycAt_of_lt hC hr, cycAt_of_lt hC hL]
    obtain ⟨a, b, ha, hb, hba⟩ := hcy.2.2
    have h0 : C[0] = a := by
      rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hL] at ha
      exact Option.some.inj ha
    have hl : C[r] = b := by
      rw [List.getLast?_eq_getElem?, show C.length - 1 = r by omega,
        List.getElem?_eq_getElem hr] at hb
      exact Option.some.inj hb
    rw [h0, hl]
    exact hba

lemma cycAt_adj (hcy : G.IsCycle C) (k : ℕ) : G.adj (cycAt C hC k) (cycAt C hC (k + 1)) := by
  have hL : 0 < C.length := List.length_pos_of_ne_nil hC
  have e1 : cycAt C hC k = cycAt C hC (k % C.length) := cycAt_congr hC (Nat.mod_mod _ _).symm
  have e2 : cycAt C hC (k + 1) = cycAt C hC (k % C.length + 1) :=
    cycAt_congr hC (Nat.mod_add_mod k C.length 1).symm
  rw [e1, e2]
  exact G.cycAt_adj_lt hC hcy (Nat.mod_lt _ hL)

lemma cycE_adj (hcy : G.IsCycle C) {u v : V} (h : cycE C hC u v) : G.adj u v := by
  obtain ⟨k, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := h
  · rw [← h1, ← h2]; exact G.cycAt_adj hC hcy k
  · rw [← h1, ← h2]; exact G.adj_symm (G.cycAt_adj hC hcy k)

lemma cycE_even (hcy : G.IsCycle C) (v : V) :
    Even (G.verts.filter (fun u => cycE C hC v u)).card := by
  have hL3 : 3 ≤ C.length := hcy.2.1
  have hnd : C.Nodup := hcy.1.2.2.1
  by_cases hv : v ∈ C
  · obtain ⟨r, hr, rfl⟩ := exists_cycAt hC hv
    have hne : cycAt C hC (r + 1) ≠ cycAt C hC (r + C.length - 1) := by
      rw [Ne, cycAt_eq_iff hC hnd, mod_two_aux _ (r + 1) (by omega),
        mod_two_aux _ (r + C.length - 1) (by omega)]
      split_ifs <;> omega
    have heq : G.verts.filter (fun u => cycE C hC (cycAt C hC r) u) =
        {cycAt C hC (r + 1), cycAt C hC (r + C.length - 1)} := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      rw [cycE_iff hC hnd]
      constructor
      · exact fun h => h.2
      · intro h
        refine ⟨?_, h⟩
        rcases h with rfl | rfl <;> exact hcy.1.2.2.2 _ (cycAt_mem hC _)
    rw [heq, Finset.card_pair hne]
    exact even_two
  · rw [Finset.filter_false_of_mem (fun u _ h => hv (cycE_mem hC h))]
    simp

/-- 圈的边集的两侧函数。 -/
lemma cycle_jordan (hcy : G.IsCycle C) : ∃ s : V → V → Bool,
    (∀ {u v}, G.adj u v → s v (G.rot v u) = s u v) ∧
      (∀ {u v}, G.adj u v → (s u v ≠ s v u ↔ cycE C hC u v)) :=
  G.jordan (cycE C hC) (fun h => cycE_symm hC h) (fun h => G.cycE_adj hC hcy h)
    (fun v => G.cycE_even hC hcy v)

end cycTools

section sideAux

variable {G} {E : V → V → Prop} {s : V → V → Bool}
  (hface : ∀ {u v}, G.adj u v → s v (G.rot v u) = s u v)
  (hflip : ∀ {u v}, G.adj u v → (s u v ≠ s v u ↔ E u v))
include hface hflip

lemma sA_symm {x y : V} (h : G.adj x y) (hE : ¬ E x y) : s y x = s x y := by
  by_contra hne; exact hE ((hflip h).1 (Ne.symm hne))

/-- 绕 `x` 从 `w` 转 `j ≥ 1` 步，中途不经过 `E` 的边，则 `s x` 的值是 `s w x`。 -/
lemma sA_rot {x w : V} (hw : G.adj x w) (j : ℕ) (hj : 0 < j)
    (hmin : ∀ j', 0 < j' → j' < j → ¬ E x ((G.rot x)^[j'] w)) :
    s x ((G.rot x)^[j] w) = s w x := by
  induction j with
  | zero => omega
  | succ j ih =>
    rcases Nat.eq_zero_or_pos j with h0 | hpos
    · subst h0; simpa using hface (G.adj_symm hw)
    · rw [Function.iterate_succ_apply']
      have hadj := G.rot_iterate_adj hw j
      rw [hface (G.adj_symm hadj), sA_symm hface hflip hadj (hmin j hpos (by omega))]
      exact ih hpos (fun j' h0 h1 => hmin j' h0 (by omega))

/-- `x` 处没有 `E` 的边时，`s x` 在 `x` 的邻点上取常值。 -/
lemma sA_off {x y z : V} (hy : G.adj x y) (hz : G.adj x z) (hx : ∀ w, ¬ E x w) :
    s x y = s x z := by
  obtain ⟨m, rfl⟩ := G.rot_orbit hy hz
  rcases Nat.eq_zero_or_pos m with h0 | hpos
  · subst h0; rfl
  · rw [sA_rot hface hflip hy m hpos (fun j' _ _ => hx _)]
    exact (sA_symm hface hflip hy (hx y)).symm

/-- `x` 处 `E` 的边只有 `x q`、`x p`：从 `q` 转到 `p` 之前 `s x` 取 `s q x`。 -/
lemma sA_arc {x q p : V} (hq : G.adj x q) (hp : G.adj x p) (hE : ∀ w, E x w → w = q ∨ w = p)
    {j : ℕ} (hj0 : 0 < j) (hjp : ∀ j' < j, (G.rot x)^[j'] q ≠ p) :
    s x ((G.rot x)^[j] q) = s q x := by
  apply sA_rot hface hflip hq j hj0
  intro j' h0 h1 hEj
  rcases hE _ hEj with he | he
  · obtain ⟨m, hm⟩ := G.rot_orbit hq hp
    have hper : Function.IsPeriodicPt (G.rot x) j' q := he
    have := hper.iterate_mod_apply m
    rw [hm] at this
    exact hjp (m % j') (lt_trans (Nat.mod_lt m h0) h1) this
  · exact hjp j' h1 he

/-- 两侧函数沿面不变。 -/
lemma sA_dartSeq {u v : V} (h : G.adj u v) (n : ℕ) :
    G.adj (G.dartSeq u v n).1 (G.dartSeq u v n).2 ∧
      s (G.dartSeq u v n).1 (G.dartSeq u v n).2 = s u v := by
  induction n with
  | zero => exact ⟨h, rfl⟩
  | succ n ih => exact ⟨G.rot_adj (G.adj_symm ih.1), (hface ih.1).trans ih.2⟩

end sideAux

/-- **圈的两侧**（Jordan）。`C` 是圈。存在 `side`，使
(1) 不在圈上的相邻两点同侧；
(2) 圈上第 `k` 点处，按旋转从 `C[k+1]` 走到 `C[k-1]` 之间（严格）的邻点在 `side` 一侧，
    从 `C[k-1]` 走到 `C[k+1]` 之间的邻点在另一侧；
(3) 不在圈上的点 `x` 若在半边 `(a, b)` 所在面上：`a` 不在圈上时与 `a` 同侧；
    `(a, b) = (C[k], C[k+1])` 时 `x` 不在 `side` 一侧。 -/
theorem cycle_sides {C : List V} (hC : G.IsCycle C) : ∃ side : V → Prop,
    (∀ u v, G.adj u v → u ∉ C → v ∉ C → (side u ↔ side v)) ∧
    (∀ k w, G.adj (cycAt C hC.1.1 k) w → w ∉ C →
      (G.InArc (cycAt C hC.1.1 k) (cycAt C hC.1.1 (k + 1)) (cycAt C hC.1.1 (k + C.length - 1)) w
        → side w) ∧
      (G.InArc (cycAt C hC.1.1 k) (cycAt C hC.1.1 (k + C.length - 1)) (cycAt C hC.1.1 (k + 1)) w
        → ¬ side w)) ∧
    (∀ a b x, G.adj a b → G.OnFace a b x → x ∉ C → a ∉ C → (side x ↔ side a)) ∧
    (∀ k x, G.OnFace (cycAt C hC.1.1 k) (cycAt C hC.1.1 (k + 1)) x → x ∉ C → ¬ side x) := by
  have hne : C ≠ [] := hC.1.1
  have hnd : C.Nodup := hC.1.2.2.1
  have hL3 : 3 ≤ C.length := hC.2.1
  obtain ⟨s, hface, hflip⟩ := G.cycle_jordan hne hC
  set c := cycAt C hne with hc
  set b0 := s (c 1) (c 0) with hb0def
  have hoff : ∀ x, x ∉ C → ∀ w, ¬ cycE C hne x w := fun x hx w h => hx (cycE_mem hne h)
  have hside : ∀ x y, x ∉ C → G.adj x y → ((∃ y', G.adj x y' ∧ s x y' = b0) ↔ s x y = b0) :=
    fun x y hx hxy => ⟨fun ⟨y', hy', hs⟩ => (sA_off hface hflip hxy hy' (hoff x hx)).trans hs,
      fun h => ⟨y, hxy, h⟩⟩
  have hEk : ∀ k w, cycE C hne (c k) w → w = c (k + 1) ∨ w = c (k + C.length - 1) :=
    fun k w h => (cycE_iff hne hnd k).1 h
  have hprev : ∀ k, c (k + C.length - 1 + 1) = c k := fun k =>
    cycAt_congr hne (by rw [show k + C.length - 1 + 1 = k + C.length by omega, Nat.add_mod_right])
  have hadjp : ∀ k, G.adj (c k) (c (k + C.length - 1)) := fun k => by
    have : G.adj (c (k + C.length - 1)) (c (k + C.length - 1 + 1)) := G.cycAt_adj hne hC _
    rw [hprev] at this
    exact G.adj_symm this
  have hstep : ∀ k, s (c (k + 1)) (c k) = s (c (k + 1 + 1)) (c (k + 1)) := by
    intro k
    have hq : G.adj (c (k + 1)) (c (k + 1 + 1)) := G.cycAt_adj hne hC (k + 1)
    have hp : G.adj (c (k + 1)) (c (k + 1 + C.length - 1)) := hadjp (k + 1)
    have hpk : c (k + 1 + C.length - 1) = c k :=
      cycAt_congr hne (by rw [show k + 1 + C.length - 1 = k + C.length by omega, Nat.add_mod_right])
    have hex : ∃ m, (G.rot (c (k + 1)))^[m] (c (k + 1 + 1)) = c (k + 1 + C.length - 1) :=
      G.rot_orbit hq hp
    have hm := Nat.find_spec hex
    have hm0 : 0 < Nat.find hex := by
      rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | h0
      · exfalso
        rw [h0, hpk] at hm
        simp only [Function.iterate_zero, id_eq] at hm
        rw [hc, cycAt_eq_iff hne hnd] at hm
        exact mod_ne_aux C.length k 2 (by norm_num) (by omega) hm
      · exact h0
    have := sA_arc hface hflip hq hp (hEk (k + 1)) hm0 (fun j' hj' => Nat.find_min hex hj')
    rw [hm, hpk] at this
    exact this
  have hb0 : ∀ k, s (c (k + 1)) (c k) = b0 := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => rw [← ih, hstep k]
  refine ⟨fun x => ∃ y, G.adj x y ∧ s x y = b0, ?_, ?_, ?_, ?_⟩
  · intro u v huv hu hv
    show (∃ y, G.adj u y ∧ s u y = b0) ↔ (∃ y, G.adj v y ∧ s v y = b0)
    rw [hside u v hu huv, hside v u hv (G.adj_symm huv),
      sA_symm hface hflip huv (hoff u hu v)]
  · intro k w hw hwC
    have hwE : ¬ cycE C hne (c k) w := by
      intro h; rcases hEk k w h with rfl | rfl <;> exact hwC (cycAt_mem hne _)
    have hsw : s w (c k) = s (c k) w := sA_symm hface hflip hw hwE
    have hqk : G.adj (c k) (c (k + 1)) := G.cycAt_adj hne hC k
    constructor
    · rintro ⟨j, hj0, rfl, hjp⟩
      show ∃ y, _
      rw [hside _ (c k) hwC (G.adj_symm hw), hsw,
        sA_arc hface hflip hqk (hadjp k) (hEk k) hj0 (fun j' hj' => hjp j' hj'.le)]
      exact hb0 k
    · rintro ⟨j, hj0, rfl, hjp⟩
      show ¬ ∃ y, _
      rw [hside _ (c k) hwC (G.adj_symm hw), hsw,
        sA_arc hface hflip (hadjp k) hqk (fun w h => (hEk k w h).symm) hj0
          (fun j' hj' => hjp j' hj'.le)]
      have h1 := hb0 (k + C.length - 1)
      rw [hprev] at h1
      have h2 : s (c k) (c (k + C.length - 1)) ≠ s (c (k + C.length - 1)) (c k) :=
        (hflip (hadjp k)).2 ((cycE_iff hne hnd k).2 (Or.inr rfl))
      rw [h1] at h2
      exact fun h => h2 h.symm
  · rintro a b x hab ⟨n, rfl⟩ hx ha
    obtain ⟨hd, hs⟩ := sA_dartSeq hface hflip hab n
    have hs' : s (G.faceSeq a b n) (G.dartSeq a b n).2 = s a b := hs
    have e1 := hside (G.faceSeq a b n) _ hx hd
    have e2 := hside a b ha hab
    show (∃ y, _) ↔ (∃ y, _)
    rw [e1, e2, hs']
  · rintro k x ⟨n, rfl⟩ hx
    have hab : G.adj (c k) (c (k + 1)) := G.cycAt_adj hne hC k
    obtain ⟨hd, hs⟩ := sA_dartSeq hface hflip hab n
    have hs' : s (G.faceSeq (c k) (c (k + 1)) n) (G.dartSeq (c k) (c (k + 1)) n).2 =
        s (c k) (c (k + 1)) := hs
    have e1 := hside (G.faceSeq (c k) (c (k + 1)) n) _ hx hd
    show ¬ ∃ y, _
    rw [e1, hs']
    have h2 : s (c k) (c (k + 1)) ≠ s (c (k + 1)) (c k) :=
      (hflip hab).2 ((cycE_iff hne hnd k).2 (Or.inl rfl))
    rw [hb0 k] at h2
    exact h2

end PGraph

namespace PDisc

variable {V : Type*} {n : ℕ} (D : PDisc V n)

private lemma val_finRotate_cy {n : ℕ} (i : Fin n) : (finRotate n i).val = (i.val + 1) % n := by
  rcases n with _ | n
  · exact i.elim0
  · rw [coe_finRotate]
    split_ifs with h
    · subst h; simp
    · have h1 : i.val ≠ n := fun e => h (Fin.ext (by simpa using e))
      have h2 := i.isLt
      rw [Nat.mod_eq_of_lt (by omega)]

private lemma t_ne_ω_cy (i : Fin n) : D.t i ≠ D.ω := by
  intro h
  have := D.t_adj i
  rw [h] at this
  exact D.Γ.adj_irrefl _ this

lemma t_mem_seg (i : Fin n) : D.t i ∈ D.seg i := ⟨t_ne_ω_cy D i, ⟨0, rfl⟩⟩

lemma t_succ_mem_seg (i : Fin n) : D.t (finRotate n i) ∈ D.seg i :=
  ⟨t_ne_ω_cy D _, ⟨2, D.t_rot i⟩⟩

/-- 按自然数下标（模 `n`）取端点（本文件内部用）。 -/
private def tC (hn : 0 < n) (j : ℕ) : V := D.t ⟨j % n, Nat.mod_lt _ hn⟩

private lemma rot_tC (hn : 0 < n) (j : ℕ) : D.Γ.rot D.ω (tC D hn j) = tC D hn (j + 1) := by
  unfold tC
  rw [D.t_rot]
  congr 1
  apply Fin.ext
  rw [val_finRotate_cy]
  simp [Nat.mod_add_mod]

private lemma tC_congr (hn : 0 < n) {i j : ℕ} (h : i % n = j % n) : tC D hn i = tC D hn j := by
  unfold tC; congr 1; exact Fin.ext h

private lemma t_finRotate_tC (hn : 0 < n) (j : Fin n) : D.t (finRotate n j) = tC D hn (j.val + 1) := by
  unfold tC; congr 1; exact Fin.ext (val_finRotate_cy j)

private lemma bool_ne_aux {x y : Bool} (h : x ≠ y) : y = !x := by
  cases x <;> cases y <;> simp_all

/-- 路 `P` 连接 `t a`、`t c` 且不经过 `ω`，则 `ω :: P` 是圈。 -/
private lemma cyc_of_path {a c : Fin n} (hac : a < c) {P : List V}
    (hP : D.Γ.IsPathFT P (D.t a) (D.t c)) (hPω : D.ω ∉ P) :
    ∃ hC : D.Γ.IsCycle (D.ω :: P),
      PGraph.cycAt (D.ω :: P) hC.1.1 0 = D.ω ∧
      PGraph.cycAt (D.ω :: P) hC.1.1 (0 + 1) = D.t a ∧
      PGraph.cycAt (D.ω :: P) hC.1.1 (0 + (D.ω :: P).length - 1) = D.t c := by
  obtain ⟨⟨hne, hch, hnd, hmem⟩, hhd, hlast⟩ := hP
  cases P with
  | nil => exact absurd rfl hne
  | cons b P' =>
    have hb : b = D.t a := Option.some.inj hhd
    subst hb
    have hac' : D.t a ≠ D.t c := fun h => (ne_of_lt hac) (D.t_inj h)
    have hlen : 2 ≤ (D.t a :: P').length := by
      cases P' with
      | nil => exact absurd (by simpa using hlast) hac'
      | cons b' P'' => simp
    have hlast' : (D.ω :: D.t a :: P').getLast? = some (D.t c) := by
      rw [List.getLast?_cons_cons]; exact hlast
    have hcyc : D.Γ.IsCycle (D.ω :: D.t a :: P') := by
      refine ⟨⟨List.cons_ne_nil _ _, ?_, ?_, ?_⟩, ?_, D.ω, D.t c, rfl, hlast',
        D.Γ.adj_symm (D.t_adj c)⟩
      · exact List.isChain_cons_cons.2 ⟨D.t_adj a, hch⟩
      · exact List.nodup_cons.2 ⟨hPω, hnd⟩
      · intro x hx
        rcases List.mem_cons.1 hx with rfl | hx
        · exact D.ω_mem
        · exact hmem x hx
      · simp only [List.length_cons] at hlen ⊢; omega
    refine ⟨hcyc, ?_, ?_, ?_⟩
    · rw [PGraph.cycAt_of_lt _ (by simp)]; rfl
    · rw [PGraph.cycAt_of_lt _ (by simp)]; rfl
    · have hL' : (D.ω :: D.t a :: P').length - 1 < (D.ω :: D.t a :: P').length := by simp
      rw [PGraph.cycAt_congr hcyc.1.1 (k' := (D.ω :: D.t a :: P').length - 1)
        (by rw [Nat.zero_add]), PGraph.cycAt_of_lt _ hL']
      have h2 : (D.ω :: D.t a :: P')[(D.ω :: D.t a :: P').length - 1]? = some (D.t c) := by
        rw [← List.getLast?_eq_getElem?]; exact hlast'
      rw [List.getElem?_eq_getElem hL'] at h2
      exact Option.some.inj h2

/-- **盘边段的分隔**：路 `P` 连接 `t a` 与 `t c`（`a < c`）、不经过 `ω`。
`a ≤ j < c` 的段上露出的点与 `j' ≥ c` 或 `j' < a` 的段上露出的点，在避开 `P` 与 `ω` 的盘图中不相连
（也不相同）。 -/
theorem seg_separate {a c : Fin n} (hac : a < c) {P : List V}
    (hP : D.Γ.IsPathFT P (D.t a) (D.t c)) (hPω : D.ω ∉ P) {j j' : Fin n}
    (hj : a ≤ j ∧ j < c) (hj' : c ≤ j' ∨ j' < a) {x y : V} (hx : x ∈ D.seg j) (hy : y ∈ D.seg j')
    (hxP : x ∉ P) (hyP : y ∉ P) : ¬ D.ReachOff {z | z ∈ P} x y := by
  intro hr
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) a.isLt
  have hcn := c.isLt
  have hac2 : a.val < c.val := Fin.lt_def.1 hac
  have hj1 : a.val ≤ j.val := Fin.le_def.1 hj.1
  have hj2 : j.val < c.val := Fin.lt_def.1 hj.2
  have hj'n := j'.isLt
  obtain ⟨hC, hc0, hc1, hcl⟩ := cyc_of_path D hac hP hPω
  have hne : D.ω :: P ≠ [] := hC.1.1
  have hnd : (D.ω :: P).Nodup := hC.1.2.2.1
  obtain ⟨s, hface, hflip⟩ := D.Γ.cycle_jordan hne hC
  have hEω : ∀ z, PGraph.cycE (D.ω :: P) hne D.ω z ↔ z = D.t a ∨ z = D.t c := by
    intro z
    have := PGraph.cycE_iff hne hnd 0 (u := z)
    rw [hc1, hcl] at this
    rwa [hc0] at this
  have hoff : ∀ z, z ≠ D.ω → z ∉ P → ∀ w, ¬ PGraph.cycE (D.ω :: P) hne z w := by
    intro z hz hzP w h
    rcases List.mem_cons.1 (PGraph.cycE_mem hne h) with h' | h'
    · exact hz h'
    · exact hzP h'
  have hadjT : ∀ i, D.Γ.adj D.ω (tC D hn i) := fun i => D.t_adj _
  have hstepF : ∀ i, s D.ω (tC D hn (i + 1)) = s (tC D hn i) D.ω := by
    intro i; rw [← rot_tC D hn i]; exact hface (D.Γ.adj_symm (hadjT i))
  have hsame : ∀ i, i % n ≠ a.val → i % n ≠ c.val →
      s D.ω (tC D hn (i + 1)) = s D.ω (tC D hn i) := by
    intro i hia hic
    rw [hstepF]
    apply PGraph.sA_symm hface hflip (hadjT i)
    rw [hEω]
    rintro (h | h)
    · exact hia (congrArg Fin.val (D.t_inj h))
    · exact hic (congrArg Fin.val (D.t_inj h))
  have hflipF : ∀ i, (i % n = a.val ∨ i % n = c.val) →
      s D.ω (tC D hn (i + 1)) = !s D.ω (tC D hn i) := by
    intro i h
    rw [hstepF]
    have hE : PGraph.cycE (D.ω :: P) hne D.ω (tC D hn i) := by
      rw [hEω]
      rcases h with h | h
      · exact Or.inl (congrArg D.t (Fin.ext h))
      · exact Or.inr (congrArg D.t (Fin.ext h))
    exact bool_ne_aux ((hflip (hadjT i)).2 hE)
  -- 在 `(a, c]` 上取同一个值，其余处取反
  have hA : ∀ d, a.val + 1 + d ≤ c.val → s D.ω (tC D hn (a.val + 1 + d)) = s D.ω (tC D hn (a.val + 1)) := by
    intro d
    induction d with
    | zero => intro _; rfl
    | succ d ih =>
      intro hd
      rw [show a.val + 1 + (d + 1) = a.val + 1 + d + 1 by omega,
        hsame _ (by rw [Nat.mod_eq_of_lt (by omega)]; omega) (by rw [Nat.mod_eq_of_lt (by omega)]; omega)]
      exact ih (by omega)
  have hB : ∀ d, c.val + 1 + d ≤ n → s D.ω (tC D hn (c.val + 1 + d)) = !s D.ω (tC D hn (a.val + 1)) := by
    intro d
    induction d with
    | zero =>
      intro _
      have h1 := hA (c.val - a.val - 1) (by omega)
      rw [show a.val + 1 + (c.val - a.val - 1) = c.val by omega] at h1
      rw [Nat.add_zero, hflipF c.val (Or.inr (Nat.mod_eq_of_lt hcn)), h1]
    | succ d ih =>
      intro hd
      rw [show c.val + 1 + (d + 1) = c.val + 1 + d + 1 by omega,
        hsame _ (by rw [Nat.mod_eq_of_lt (by omega)]; omega) (by rw [Nat.mod_eq_of_lt (by omega)]; omega)]
      exact ih (by omega)
  have hCa : ∀ i, i ≤ a.val → s D.ω (tC D hn i) = !s D.ω (tC D hn (a.val + 1)) := by
    intro i
    induction i with
    | zero =>
      intro _
      have h1 := hB (n - c.val - 1) (by omega)
      rw [show c.val + 1 + (n - c.val - 1) = n by omega,
        tC_congr D hn (show n % n = 0 % n by rw [Nat.mod_self, Nat.zero_mod])] at h1
      exact h1
    | succ i ih =>
      intro hi
      rw [hsame _ (by rw [Nat.mod_eq_of_lt (by omega)]; omega) (by rw [Nat.mod_eq_of_lt (by omega)]; omega)]
      exact ih (by omega)
  -- 段上露出的点的值
  have hval : ∀ (k : Fin n) (z : V), z ∈ D.seg k →
      ∃ w, D.Γ.adj z w ∧ s z w = s D.ω (tC D hn (k.val + 1)) := by
    intro k z hz
    obtain ⟨-, m, rfl⟩ := hz
    have h0 : D.Γ.adj (D.t k) D.ω := D.Γ.adj_symm (D.t_adj k)
    obtain ⟨hd, hs⟩ := PGraph.sA_dartSeq hface hflip h0 m
    refine ⟨(D.Γ.dartSeq (D.t k) D.ω m).2, hd, ?_⟩
    have e1 : s (D.Γ.faceSeq (D.t k) D.ω m) (D.Γ.dartSeq (D.t k) D.ω m).2 = s (D.t k) D.ω := hs
    rw [e1, ← hface h0, D.t_rot k, t_finRotate_tC D hn k]
  obtain ⟨x', hxx', hsx⟩ := hval j x hx
  obtain ⟨y', hyy', hsy⟩ := hval j' y hy
  have hxω : x ≠ D.ω := hx.1
  have hprop : ∀ u, D.Γ.ReachIn {z | z ∈ D.Γ.verts ∧ z ≠ D.ω ∧ z ∉ {z | z ∈ P}} x u →
      ∀ w, D.Γ.adj u w → s u w = s x x' := by
    intro u hu
    induction hu with
    | refl => intro w hw; exact PGraph.sA_off hface hflip hw hxx' (hoff x hxω hxP)
    | tail _ hbc ih =>
      intro w hw
      obtain ⟨hadj, ⟨-, hbω, hbP⟩, ⟨-, hcω, hcP⟩⟩ := hbc
      rw [PGraph.sA_off hface hflip hw (D.Γ.adj_symm hadj) (hoff _ hcω hcP),
        PGraph.sA_symm hface hflip hadj (hoff _ hbω hbP _)]
      exact ih _ hadj
  have heq := hprop y hr y' hyy'
  rw [hsy, hsx] at heq
  have hjv := hA (j.val - a.val) (by omega)
  rw [show a.val + 1 + (j.val - a.val) = j.val + 1 by omega] at hjv
  have hj'v : s D.ω (tC D hn (j'.val + 1)) = !s D.ω (tC D hn (a.val + 1)) := by
    rcases hj' with h | h
    · have h' := Fin.le_def.1 h
      have := hB (j'.val - c.val) (by omega)
      rwa [show c.val + 1 + (j'.val - c.val) = j'.val + 1 by omega] at this
    · have h' := Fin.lt_def.1 h
      exact hCa _ (by omega)
  have key : ∀ b : Bool, b = !b → False := by decide
  exact key _ (hjv.symm.trans (heq.symm.trans hj'v))

/-- **交错四端点**：`a < b < c < e`，`t a`–`t c` 路与 `t b`–`t e` 路（都不经过 `ω`）必相交。 -/
theorem crossing {a b c e : Fin n} (hab : a < b) (hbc : b < c) (hce : c < e) {P Q : List V}
    (hP : D.Γ.IsPathFT P (D.t a) (D.t c)) (hQ : D.Γ.IsPathFT Q (D.t b) (D.t e))
    (hPω : D.ω ∉ P) (hQω : D.ω ∉ Q) : ¬ List.Disjoint P Q := by
  intro hdisj
  have hbP : D.t b ∉ P := fun h => hdisj h hQ.first_mem
  have heP : D.t e ∉ P := fun h => hdisj h hQ.last_mem
  apply D.seg_separate (lt_trans hab hbc) hP hPω ⟨hab.le, hbc⟩ (Or.inl hce.le)
    (D.t_mem_seg b) (D.t_mem_seg e) hbP heP
  exact hQ.reachIn (fun z hz => ⟨hQ.1.2.2.2 z hz, fun h => hQω (h ▸ hz), fun h => hdisj h hz⟩)

end PDisc

end GNW
