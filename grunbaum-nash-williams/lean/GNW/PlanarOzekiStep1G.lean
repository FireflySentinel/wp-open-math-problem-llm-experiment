module

public import GNW.PlanarOzekiStep1
public import GNW.PlanarMirror

@[expose] public section

/-!
# Ozeki 定理 2 (I) 的 2 连通情形：开头的对称归约

Ozeki 原文 "Proof of statement (i)" 中 Claim 1 之后的开头：`{x, y} = {u1, u2}` 时取边本身；必要时交换
`x`、`y`（两者都在外面上），使 `y ∉ {u1, u2}`；路反向经过 `e` 时换成镜像图（GNW/PlanarMirror.lean），
使路先经 `u1` 再经 `u2` 且 `u1 → u2` 顺着 `faceSeq` 的方向；再换外圈起点使 `x = c 0`。
此时外圈上 `x` 到 `u1` 的一段与路上 `u2` 到 `y` 的一段不交（`faceCycle_noCross`），所以 `y` 在 `G − S`
中 `u2` 所在的分支里，用 O1 的 `ozeki_step1`（GNW/PlanarOzekiStep1.lean）得到 `OzStep1` 数据。

`ozStep1_reduce`：若对每个与 `P` 同顶点集的 2 连通图 `Q`（`P` 或 `P.mirror`）与其上的 `OzStep1` 数据都能拼出
从 `c 0` 到 `y`、经过 `c j c (j+1)`、控制 `Q` 的外面的 Tutte 路（`hfin`，后续步骤），则 `P` 满足 (I)。
所有者：b 组 G。
-/

open Classical

namespace GNW

namespace PGraph

variable {V : Type*} (P : PGraph V)

/-! ## 辅助：表与面圈 -/

section Aux

variable {P}

/-- 无重复表 `s ++ a :: r` 的首项是 `a` 时 `s = []`。 -/
lemma oz1_nil_of_head {s r : List V} {a : V} (hnd : (s ++ a :: r).Nodup)
    (hh : (s ++ a :: r).head? = some a) : s = [] := by
  cases s with
  | nil => rfl
  | cons s0 s' =>
    exfalso
    simp only [List.cons_append, List.head?_cons, Option.some.injEq] at hh
    subst hh
    rw [List.cons_append, List.nodup_cons] at hnd
    exact hnd.1 (List.mem_append_right _ (List.mem_cons_self ..))

/-- 首项为 `u` 的无重复表中，`[p, u]`（`p ≠ u`）不是连续子表。 -/
lemma oz1_not_infix_head {l : List V} {p u : V} (hnd : l.Nodup) (hh : l.head? = some u)
    (hpu : p ≠ u) : ¬ [p, u] <:+: l := by
  rintro ⟨s, t, hst⟩
  have e : l = s ++ p :: (u :: t) := by rw [← hst]; simp
  rw [e] at hnd hh
  cases s with
  | nil => simp at hh; exact hpu hh
  | cons s0 s' =>
    simp only [List.cons_append, List.head?_cons, Option.some.injEq] at hh
    subst hh
    rw [List.cons_append, List.nodup_cons] at hnd
    exact hnd.1 (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))

end Aux

/-- 面游走的周期。 -/
lemma oz1_dartSeq_period {u v : V} {p : ℕ} (hp : P.dartSeq u v p = (u, v)) (k t : ℕ) :
    P.dartSeq u v (p * k + t) = P.dartSeq u v t := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show p * (k + 1) + t = p + (p * k + t) by ring, P.dartSeq_shift, hp]
    exact ih

lemma oz1_faceSeq_mod {u v : V} {n : ℕ} (hp : P.dartSeq u v n = (u, v)) (t : ℕ) :
    P.faceSeq u v (t % n) = P.faceSeq u v t := by
  have h := P.oz1_dartSeq_period hp (t / n) (t % n)
  rw [Nat.div_add_mod] at h
  show (P.dartSeq u v (t % n)).1 = (P.dartSeq u v t).1
  rw [h]

lemma oz1_faceSeq_shift (u0 v0 : V) (a t : ℕ) :
    P.faceSeq (P.faceSeq u0 v0 a) (P.faceSeq u0 v0 (a + 1)) t = P.faceSeq u0 v0 (a + t) := by
  show (P.dartSeq (P.dartSeq u0 v0 a).1 (P.dartSeq u0 v0 a).2 t).1 = (P.dartSeq u0 v0 (a + t)).1
  rw [P.dartSeq_shift]

lemma oz1_isFaceCycle_shift {u0 v0 : V} {n : ℕ} (hC : P.IsFaceCycle u0 v0 n) (a : ℕ) :
    P.IsFaceCycle (P.faceSeq u0 v0 a) (P.faceSeq u0 v0 (a + 1)) n := by
  have hn : 0 < n := by have := hC.2.1; omega
  refine ⟨P.dartSeq_adj hC.1 a, hC.2.1, ?_, ?_⟩
  · have e : P.dartSeq (P.faceSeq u0 v0 a) (P.faceSeq u0 v0 (a + 1)) n = P.dartSeq u0 v0 (a + n) :=
      (P.dartSeq_shift u0 v0 a n).symm
    rw [e, show a + n = n * 1 + a by ring, P.oz1_dartSeq_period hC.2.2.1]
    rfl
  · intro s t hs ht h
    rw [P.oz1_faceSeq_shift, P.oz1_faceSeq_shift, ← P.oz1_faceSeq_mod hC.2.2.1 (a + s),
      ← P.oz1_faceSeq_mod hC.2.2.1 (a + t)] at h
    have h1 := hC.2.2.2 _ _ (Nat.mod_lt _ hn) (Nat.mod_lt _ hn) h
    have h2 : s % n = t % n := Nat.ModEq.add_left_cancel' a h1
    rwa [Nat.mod_eq_of_lt hs, Nat.mod_eq_of_lt ht] at h2

lemma oz1_dart_index {u0 v0 a b : V} {n : ℕ} (hC : P.IsFaceCycle u0 v0 n)
    (hd : P.DartOnFace u0 v0 a b) :
    ∃ k, k < n ∧ P.faceSeq u0 v0 k = a ∧ P.faceSeq u0 v0 (k + 1) = b := by
  obtain ⟨m, hm⟩ := hd
  have hn : 0 < n := by have := hC.2.1; omega
  refine ⟨m % n, Nat.mod_lt _ hn, ?_⟩
  have h := P.oz1_dartSeq_period hC.2.2.1 (m / n) (m % n)
  rw [Nat.div_add_mod m n, hm] at h
  constructor
  · show (P.dartSeq u0 v0 (m % n)).1 = a
    rw [← h]
  · show (P.dartSeq u0 v0 (m % n)).2 = b
    rw [← h]

lemma oz1_onFace_index {u0 v0 x : V} {n : ℕ} (hC : P.IsFaceCycle u0 v0 n)
    (hx : P.OnFace u0 v0 x) : ∃ i, i < n ∧ P.faceSeq u0 v0 i = x := by
  obtain ⟨t, rfl⟩ := hx
  have hn : 0 < n := by have := hC.2.1; omega
  exact ⟨t % n, Nat.mod_lt _ hn, P.oz1_faceSeq_mod hC.2.2.1 t⟩

/-! ## 换到 `x = c 0` 后取 `OzStep1` -/

/-- 核心：外圈 `c`，`x = c 0`，有从 `x` 到 `y` 的路依次经过 `c j`、`c (j+1)`（`y ≠ c (j+1)`、`y` 在外面上），
则 `y` 在 `G − S` 中 `u2` 所在的分支里，由 `ozeki_step1` 得到 `OzStep1` 数据。 -/
theorem ozStep1_core (hG : ∀ Q : PGraph V, Q.verts.card < P.verts.card → OzekiGProp Q)
    {u0 v0 : V} {n j : ℕ} (hC : P.IsFaceCycle u0 v0 n) (hj : j < n) {y : V}
    (hyF : P.OnFace u0 v0 y)
    (hyu : y ≠ P.faceSeq u0 v0 (j + 1)) {l : List V} (hl : P.IsPathFT l (P.faceSeq u0 v0 0) y)
    (hl' : [P.faceSeq u0 v0 j, P.faceSeq u0 v0 (j + 1)] <:+: l) :
    ∃ X : P.OzStep1, X.u0 = u0 ∧ X.v0 = v0 ∧ X.j = j ∧ X.y = y := by
  have hn3 : 3 ≤ n := hC.2.1
  have hcadj : ∀ t, P.adj (P.faceSeq u0 v0 t) (P.faceSeq u0 v0 (t + 1)) :=
    fun t => P.dartSeq_adj hC.1 t
  have hcn : P.faceSeq u0 v0 n = P.faceSeq u0 v0 0 := by
    show (P.dartSeq u0 v0 n).1 = u0; rw [hC.2.2.1]
  have hcv : ∀ t, P.faceSeq u0 v0 t ∈ P.verts := fun t => P.adj_mem (hcadj t)
  -- `j + 1 < n`：否则 `c (j+1) = c 0 = x`，`x` 在路上出现两次
  have hjn : j + 1 < n := by
    by_contra hcon
    have hj1 : j + 1 = n := by omega
    have h1 : P.adj (P.faceSeq u0 v0 j) (P.faceSeq u0 v0 0) := by
      have := hcadj j; rwa [hj1, hcn] at this
    rw [hj1, hcn] at hl'
    exact oz1_not_infix_head hl.1.nodup hl.2.1 (P.adj_ne h1) hl'
  -- 在 `c j`、`c (j+1)` 之间切开：前一段 `p`（`x … u1`），后一段 `T0`（`u2 … y`）
  obtain ⟨s, tl, hst⟩ := hl'
  have e1 : l = (s ++ [P.faceSeq u0 v0 j]) ++ P.faceSeq u0 v0 (j + 1) :: tl := by
    rw [← hst]; simp
  have e2 : l = s ++ P.faceSeq u0 v0 j :: (P.faceSeq u0 v0 (j + 1) :: tl) := by
    rw [← hst]; simp
  have hl1 : P.IsPathFT (s ++ P.faceSeq u0 v0 j :: (P.faceSeq u0 v0 (j + 1) :: tl))
      (P.faceSeq u0 v0 0) y := by rw [← e2]; exact hl
  have hl2 : P.IsPathFT ((s ++ [P.faceSeq u0 v0 j]) ++ P.faceSeq u0 v0 (j + 1) :: tl)
      (P.faceSeq u0 v0 0) y := by rw [← e1]; exact hl
  have hp := hl1.split.1
  have hT0 := hl2.split.2
  have hdisj : List.Disjoint (s ++ [P.faceSeq u0 v0 j]) (P.faceSeq u0 v0 (j + 1) :: tl) := by
    have hnd := hl.1.nodup; rw [e1] at hnd; exact List.disjoint_of_nodup_append hnd
  -- `T0` 不碰 `S = C[x, u1]`（外圈上的交错）
  have hT0S : ∀ z ∈ P.faceSeq u0 v0 (j + 1) :: tl, z ∉ P.outerSeg u0 v0 j := by
    intro z hz hzS
    obtain ⟨t', ht', rfl⟩ := P.mem_outerSeg.1 hzS
    have hzp : P.faceSeq u0 v0 t' ∉ s ++ [P.faceSeq u0 v0 j] := fun h => hdisj h hz
    have ht0 : t' ≠ 0 := by rintro rfl; exact hzp hp.first_mem
    have htj : t' ≠ j := by rintro rfl; exact hzp hp.last_mem
    obtain ⟨l₁, l₂, heq, hq, -⟩ := hT0.exists_split hz
    obtain ⟨z', hz'1, hz'2⟩ := P.faceCycle_noCross hC (show 0 < t' by omega)
      (show t' < j by omega) (show j < j + 1 by omega) hjn hp hq.reverse
    apply hdisj hz'1
    rw [List.mem_reverse] at hz'2
    rw [heq]
    rcases List.mem_append.1 hz'2 with h | h
    · exact List.mem_append_left _ h
    · rw [List.mem_singleton.1 h]; exact List.mem_append_right _ (List.mem_cons_self ..)
  have hyK : y ∈ P.comp (P.outerSeg u0 v0 j) (P.faceSeq u0 v0 (j + 1)) := by
    rw [mem_comp]
    refine ⟨Finset.mem_sdiff.2 ⟨hT0.last_mem_verts, hT0S y hT0.last_mem⟩, hT0.reachIn ?_⟩
    intro z hz
    exact Finset.mem_coe.2 (Finset.mem_sdiff.2 ⟨hT0.mem_verts hz, hT0S z hz⟩)
  obtain ⟨X, h1, h2, -, h4, h5⟩ := P.ozeki_step1 hG hC hjn hyK hyu hyF
  exact ⟨X, h1, h2, h4, h5⟩

/-- 外圈上任意位置的 `x`：换起点使 `x = c 0`。 -/
theorem ozStep1_oriented (hG : ∀ Q : PGraph V, Q.verts.card < P.verts.card → OzekiGProp Q)
    {u0 v0 : V} {n : ℕ} (hC : P.IsFaceCycle u0 v0 n) {x y a b : V} (hx : P.OnFace u0 v0 x)
    (hyF : P.OnFace u0 v0 y)
    (hab : P.DartOnFace u0 v0 a b) (hyb : y ≠ b) {l : List V} (hl : P.IsPathFT l x y)
    (hl' : [a, b] <:+: l) :
    ∃ X : P.OzStep1, X.c 0 = x ∧ X.c X.j = a ∧ X.c (X.j + 1) = b ∧ X.y = y ∧
      ∀ z, P.OnFace X.u0 X.v0 z ↔ P.OnFace u0 v0 z := by
  have hn : 0 < n := by have := hC.2.1; omega
  obtain ⟨i, hi, rfl⟩ := P.oz1_onFace_index hC hx
  obtain ⟨k, hk, rfl, rfl⟩ := P.oz1_dart_index hC hab
  have hC' := P.oz1_isFaceCycle_shift hC i
  have hcc : ∀ s t, (i + s) % n = t % n →
      P.faceSeq (P.faceSeq u0 v0 i) (P.faceSeq u0 v0 (i + 1)) s = P.faceSeq u0 v0 t := by
    intro s t h
    rw [P.oz1_faceSeq_shift, ← P.oz1_faceSeq_mod hC.2.2.1 (i + s), h, P.oz1_faceSeq_mod hC.2.2.1]
  obtain ⟨k', hk'n, e1, e2⟩ : ∃ k', k' < n ∧ (i + k') % n = k % n ∧
      (i + (k' + 1)) % n = (k + 1) % n := by
    refine ⟨(k + n - i) % n, Nat.mod_lt _ hn, ?_, ?_⟩
    · have h1 : i + (k + n - i) % n ≡ i + (k + n - i) [MOD n] :=
        Nat.ModEq.add_left _ (Nat.mod_modEq _ _)
      rw [show i + (k + n - i) = k + n by omega] at h1
      exact h1.trans (Nat.add_mod_right k n)
    · have h1 : i + ((k + n - i) % n + 1) ≡ i + ((k + n - i) + 1) [MOD n] :=
        Nat.ModEq.add_left _ (Nat.ModEq.add_right _ (Nat.mod_modEq _ _))
      rw [show i + ((k + n - i) + 1) = (k + 1) + n by omega] at h1
      exact h1.trans (Nat.add_mod_right (k + 1) n)
  rw [← hcc _ _ e1, ← hcc _ _ e2] at hl'
  rw [← hcc _ _ e2] at hyb
  have hl0 : P.IsPathFT l (P.faceSeq (P.faceSeq u0 v0 i) (P.faceSeq u0 v0 (i + 1)) 0) y := hl
  have hyF' : P.OnFace (P.faceSeq u0 v0 i) (P.faceSeq u0 v0 (i + 1)) y := by
    obtain ⟨t, rfl⟩ := hyF
    exact ⟨t + n - i, hcc _ _ (by rw [show i + (t + n - i) = t + n by omega, Nat.add_mod_right])⟩
  obtain ⟨X, hXu, hXv, hXj, hXy⟩ := P.ozStep1_core hG hC' hk'n hyF' hyb hl0 hl'
  refine ⟨X, hXu, ?_, ?_, hXy, ?_⟩
  · show P.faceSeq X.u0 X.v0 X.j = _
    rw [hXu, hXv, hXj, hcc _ _ e1]
  · show P.faceSeq X.u0 X.v0 (X.j + 1) = _
    rw [hXu, hXv, hXj, hcc _ _ e2]
  · intro z
    rw [hXu, hXv]
    constructor
    · rintro ⟨m, rfl⟩
      exact ⟨i + m, (P.oz1_faceSeq_shift u0 v0 i m).symm⟩
    · rintro ⟨t, rfl⟩
      exact ⟨t + n - i, hcc _ _ (by rw [show i + (t + n - i) = t + n by omega, Nat.add_mod_right])⟩

/-- 第一步的归约：Ozeki (I) 的 2 连通情形化为对 `OzStep1` 数据拼路（`hfin`）。 -/
theorem ozStep1_reduce
    (hfin : ∀ Q : PGraph V, Q.verts = P.verts → Q.TwoConnected → ∀ X : Q.OzStep1,
      ∃ L, Q.IsPathFT L (X.c 0) X.y ∧ UsesEdge L (X.c X.j) (X.c (X.j + 1)) ∧
        Q.IsTutte L.toFinset ∧ Q.Controls L.toFinset {z | Q.OnFace X.u0 X.v0 z})
    (hIH : ∀ Q : PGraph V, Q.verts.card < P.verts.card → OzekiIProp Q)
    (h2 : P.TwoConnected) {u0 v0 x y a b : V} (h0 : P.adj u0 v0) (hx : P.OnFace u0 v0 x)
    (hy : y ∈ P.verts) (hyf : P.OnFace u0 v0 y) (hxy : x ≠ y) (hab : P.DartOnFace u0 v0 a b)
    (hpath : ∃ l, P.IsPathFT l x y ∧ UsesEdge l a b) :
    ∃ l, P.IsPathFT l x y ∧ UsesEdge l a b ∧ P.IsTutte l.toFinset ∧
      P.Controls l.toFinset {z | P.OnFace u0 v0 z} := by
  obtain ⟨n, hC⟩ := P.twoConnected_faceCycle h2 h0
  have hG := ozekiG_of_I_lt P.verts.card hIH
  obtain ⟨m, hm⟩ := hab
  have habadj : P.adj a b := by have := P.dartSeq_adj h0 m; rw [hm] at this; exact this
  have haF : P.OnFace u0 v0 a := ⟨m, by show (P.dartSeq u0 v0 m).1 = a; rw [hm]⟩
  have hbF : P.OnFace u0 v0 b := ⟨m + 1, by show (P.dartSeq u0 v0 m).2 = b; rw [hm]⟩
  have hab : P.DartOnFace u0 v0 a b := ⟨m, hm⟩
  -- 平凡情形：`{x, y} = {a, b}`
  by_cases htriv : (x = a ∧ y = b) ∨ (x = b ∧ y = a)
  · have hxyadj : P.adj x y := by
      rcases htriv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact habadj
      · exact P.adj_symm habadj
    have hp : P.IsPathFT [x, y] x y := by
      refine ⟨⟨by simp, List.isChain_pair.2 hxyadj, by simp [hxy], ?_⟩, rfl, rfl⟩
      intro z hz
      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl
      · exact P.adj_mem hxyadj
      · exact P.adj_mem' hxyadj
    have hsmall : ∀ u, (P.att [x, y].toFinset u).card ≤ 2 := fun u =>
      (Finset.card_le_card (P.att_subset _ _)).trans ((List.toFinset_card_le _).trans (by simp))
    refine ⟨[x, y], hp, ?_, fun u _ => (hsmall u).trans (by norm_num), fun u _ _ => hsmall u⟩
    rcases htriv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl (List.infix_refl _)
    · exact Or.inr (List.infix_refl _)
  -- 一般情形：`y ∉ {a, b}` 时，按路经过 `ab` 的方向用原图或镜像
  have key : ∀ x' y', P.OnFace u0 v0 x' → P.OnFace u0 v0 y' → y' ≠ a → y' ≠ b →
      ∀ l, P.IsPathFT l x' y' →
      UsesEdge l a b → ∃ L, P.IsPathFT L x' y' ∧ UsesEdge L a b ∧ P.IsTutte L.toFinset ∧
        P.Controls L.toFinset {z | P.OnFace u0 v0 z} := by
    intro x' y' hx' hy' hya hyb l hl hle
    rcases hle with hle | hle
    · obtain ⟨X, hX0, hXj, hXj1, hXy, hXf⟩ := P.ozStep1_oriented hG hC hx' hy' hab hyb hl hle
      obtain ⟨L, hL, hLe, hLt, hLc⟩ := hfin P rfl h2 X
      rw [hX0, hXy] at hL
      rw [hXj, hXj1] at hLe
      exact ⟨L, hL, hLe, hLt, hLc.mono fun z hz => (hXf z).2 hz⟩
    · have h2m : P.mirror.TwoConnected :=
        ⟨h2.1, h2.2.1, fun z hz => (P.mirror.deleteVerts_connected_iff {z}).2
          ((P.deleteVerts_connected_iff {z}).1 (h2.2.2 z hz))⟩
      have h0m : P.mirror.adj v0 u0 := P.adj_symm h0
      obtain ⟨n', hCm⟩ := P.mirror.twoConnected_faceCycle h2m h0m
      have hxm : P.mirror.OnFace v0 u0 x' := (P.mirror_onFace h0m).2 hx'
      have hym : P.mirror.OnFace v0 u0 y' := (P.mirror_onFace h0m).2 hy'
      have habm : P.mirror.DartOnFace v0 u0 b a :=
        (P.mirror_dartOnFace h0m (P.adj_symm habadj)).2 (P.dartOnFace_symm h0 hab)
      obtain ⟨X, hX0, hXj, hXj1, hXy, hXf⟩ := P.mirror.ozStep1_oriented hG hCm hxm hym habm hya hl hle
      obtain ⟨L, hL, hLe, hLt, hLc⟩ := hfin P.mirror rfl h2m X
      rw [hX0, hXy] at hL
      rw [hXj, hXj1] at hLe
      exact ⟨L, hL, hLe.symm, hLt, hLc.mono fun z hz => (hXf z).2 ((P.mirror_onFace h0m).2 hz)⟩
  obtain ⟨l, hl, hle⟩ := hpath
  by_cases hyab : y = a ∨ y = b
  · -- 交换 `x`、`y`
    have hyF : P.OnFace u0 v0 y := by rcases hyab with rfl | rfl; exacts [haF, hbF]
    have hxa : x ≠ a := by
      rintro rfl
      rcases hyab with h | h
      · exact hxy h.symm
      · exact htriv (Or.inl ⟨rfl, h⟩)
    have hxb : x ≠ b := by
      rintro rfl
      rcases hyab with h | h
      · exact htriv (Or.inr ⟨rfl, h⟩)
      · exact hxy h.symm
    obtain ⟨L, hL, hLe, hLt, hLc⟩ :=
      key y x hyF hx hxa hxb l.reverse hl.reverse (usesEdge_reverse.2 hle)
    refine ⟨L.reverse, hL.reverse, hLe.reverse, ?_, ?_⟩
    · rw [List.toFinset_reverse]; exact hLt
    · rw [List.toFinset_reverse]; exact hLc
  · push_neg at hyab
    exact key x y hx hyf hyab.1 hyab.2 l hl hle

end PGraph

end GNW
