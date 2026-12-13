module

public import GNW.DiscExtendDefs
public import GNW.DiscCycle
public import GNW.PlanarGlue
public import GNW.PlanarFaceDelete

@[expose] public section

/-!
# 2.2 的基本事实

* 绕一点的循环次序：`ExtRot.deg`、`ExtRot.idx` 与 `InArc`。
* `Merged` 在删去的点处的传播：`ExtRot.merged_around`、`ExtRot.merged_trans`。
* `ExtData`：`Q` 的点 `qi`、前后点 `prev`、`nxt`，`Q` 上的旋转（第 `m` 段的面），第 `m` 段即 `Q`；
  旧图 `Lset`、只接 `Q` 的点 `IsX`；旧盘与 `K` 的关系；旧接线；旧遗漏分支 `OComp`；锚点、同组。
-/

open Classical

namespace GNW

namespace ExtRot

variable {V : Type*} (G : PGraph V)

/-- 在 `v` 处从邻点 `b` 起转回 `b` 的步数（`v` 的度）。 -/
noncomputable def deg (v b : V) : ℕ :=
  if h : ∃ d, 0 < d ∧ (G.rot v)^[d] b = b then Nat.find h else 0

/-- 在 `v` 处从邻点 `b` 起转到 `y` 的步数。 -/
noncomputable def idx (v b y : V) : ℕ :=
  if h : ∃ j, (G.rot v)^[j] b = y then Nat.find h else 0

variable {G}

lemma er_deg_eq {v b : V} (hb : G.adj v b) : deg G v b = Nat.find (G.rot_period hb) := by
  unfold deg
  split_ifs with h
  · rfl
  · exact absurd (G.rot_period hb) h

lemma er_deg_le {v b : V} (hb : G.adj v b) {d : ℕ} (hd0 : 0 < d) (hd : (G.rot v)^[d] b = b) :
    deg G v b ≤ d := by
  rw [er_deg_eq hb]; exact Nat.find_min' _ ⟨hd0, hd⟩

lemma er_deg_min {v b : V} (hb : G.adj v b) {d : ℕ} (hd0 : 0 < d) (hd : d < deg G v b) :
    (G.rot v)^[d] b ≠ b := by
  rw [er_deg_eq hb] at hd
  exact fun h => Nat.find_min (G.rot_period hb) hd ⟨hd0, h⟩

lemma er_idx_eq {v b y : V} (h : ∃ j, (G.rot v)^[j] b = y) : idx G v b y = Nat.find h := by
  unfold idx
  split_ifs
  rfl

lemma er_idx_le {v b y : V} {j : ℕ} (h : (G.rot v)^[j] b = y) : idx G v b y ≤ j := by
  rw [er_idx_eq ⟨j, h⟩]; exact Nat.find_min' _ h

lemma deg_pos {v b : V} (hb : G.adj v b) : 0 < deg G v b := by
  rw [er_deg_eq hb]; exact (Nat.find_spec (G.rot_period hb)).1

lemma iterate_deg {v b : V} (hb : G.adj v b) : (G.rot v)^[deg G v b] b = b := by
  rw [er_deg_eq hb]; exact (Nat.find_spec (G.rot_period hb)).2

lemma iterate_add_deg {v b : V} (hb : G.adj v b) (j : ℕ) :
    (G.rot v)^[j + deg G v b] b = (G.rot v)^[j] b := by
  rw [Function.iterate_add_apply, iterate_deg hb]

lemma idx_spec {v b y : V} (hb : G.adj v b) (hy : G.adj v y) : (G.rot v)^[idx G v b y] b = y := by
  rw [er_idx_eq (G.rot_orbit hb hy)]; exact Nat.find_spec (G.rot_orbit hb hy)

lemma idx_lt {v b y : V} (hb : G.adj v b) (hy : G.adj v y) : idx G v b y < deg G v b := by
  by_contra hge'
  have hge : deg G v b ≤ idx G v b y := Nat.le_of_not_lt hge'
  have h1 := idx_spec hb hy
  have h2 : (G.rot v)^[idx G v b y - deg G v b] b = y := by
    rw [← iterate_add_deg hb, Nat.sub_add_cancel hge]; exact h1
  have h3 := er_idx_le h2
  have h4 := deg_pos hb
  omega

lemma idx_iterate {v b : V} (hb : G.adj v b) {j : ℕ} (hj : j < deg G v b) :
    idx G v b ((G.rot v)^[j] b) = j := by
  have hle : idx G v b ((G.rot v)^[j] b) ≤ j := er_idx_le rfl
  have hs := idx_spec hb (G.rot_iterate_adj hb j)
  by_contra hne
  have hlt : idx G v b ((G.rot v)^[j] b) < j := lt_of_le_of_ne hle hne
  have h1 : (G.rot v)^[idx G v b ((G.rot v)^[j] b)]
      ((G.rot v)^[j - idx G v b ((G.rot v)^[j] b)] b) =
      (G.rot v)^[idx G v b ((G.rot v)^[j] b)] b := by
    rw [← Function.iterate_add_apply, Nat.add_sub_of_le hle]; exact hs.symm
  have h2 := G.rot_iterate_inj (G.rot_iterate_adj hb _) hb _ h1
  exact er_deg_min hb (by omega) (by omega) h2

lemma idx_inj {v b y y' : V} (hb : G.adj v b) (hy : G.adj v y) (hy' : G.adj v y')
    (h : idx G v b y = idx G v b y') : y = y' := by
  calc y = (G.rot v)^[idx G v b y] b := (idx_spec hb hy).symm
    _ = (G.rot v)^[idx G v b y'] b := by rw [h]
    _ = y' := idx_spec hb hy'

lemma idx_self {v b : V} : idx G v b b = 0 :=
  Nat.le_zero.1 (er_idx_le (j := 0) rfl)

lemma idx_rot {v b y : V} (hb : G.adj v b) (hy : G.adj v y) (h : idx G v b y + 1 < deg G v b) :
    idx G v b (G.rot v y) = idx G v b y + 1 := by
  have hs : G.rot v y = (G.rot v)^[idx G v b y + 1] b := by
    rw [Function.iterate_succ_apply', idx_spec hb hy]
  rw [hs, idx_iterate hb h]

/-- `rot v y = b` 恰当 `y` 是从 `b` 起的最后一个邻点。 -/
lemma rot_eq_iff {v b y : V} (hb : G.adj v b) (hy : G.adj v y) :
    G.rot v y = b ↔ idx G v b y + 1 = deg G v b := by
  have hs : G.rot v y = (G.rot v)^[idx G v b y + 1] b := by
    rw [Function.iterate_succ_apply', idx_spec hb hy]
  have hlt := idx_lt hb hy
  constructor
  · intro h
    have := er_deg_le hb (Nat.succ_pos _) (by rw [← hs]; exact h)
    omega
  · intro h
    rw [hs, h, iterate_deg hb]

lemma er_iter_x {v b x : V} (hb : G.adj v b) (hx : G.adj v x) (j : ℕ) :
    (G.rot v)^[j] x = (G.rot v)^[j + idx G v b x] b := by
  rw [Function.iterate_add_apply, idx_spec hb hx]

/-- 不绕回：`x, w, y` 按 `b` 起的次序严格递增时 `w` 在 `x` 到 `y` 的弧内。 -/
lemma inArc_of_idx {v b x y w : V} (hb : G.adj v b) (hx : G.adj v x) (hy : G.adj v y)
    (hw : G.adj v w) (h1 : idx G v b x < idx G v b w) (h2 : idx G v b w < idx G v b y) :
    G.InArc v x y w := by
  have hlt := idx_lt hb hy
  refine ⟨idx G v b w - idx G v b x, by omega, ?_, ?_⟩
  · rw [er_iter_x hb hx, Nat.sub_add_cancel h1.le, idx_spec hb hw]
  · intro j' hj' he
    rw [er_iter_x hb hx] at he
    have := idx_iterate hb (j := j' + idx G v b x) (by omega)
    rw [he] at this
    omega

/-- 绕回：`idx y < idx x`，`w` 在 `x` 之后或 `y` 之前。 -/
lemma inArc_of_idx_wrap {v b x y w : V} (hb : G.adj v b) (hx : G.adj v x) (hy : G.adj v y)
    (hw : G.adj v w) (hyx : idx G v b y < idx G v b x)
    (h : idx G v b x < idx G v b w ∨ idx G v b w < idx G v b y) : G.InArc v x y w := by
  have hxl := idx_lt hb hx
  have hwl := idx_lt hb hw
  have hyl := idx_lt hb hy
  rcases h with h | h
  · refine ⟨idx G v b w - idx G v b x, by omega, ?_, ?_⟩
    · rw [er_iter_x hb hx, Nat.sub_add_cancel h.le, idx_spec hb hw]
    · intro j' hj' he
      rw [er_iter_x hb hx] at he
      have := idx_iterate hb (j := j' + idx G v b x) (by omega)
      rw [he] at this
      omega
  · refine ⟨deg G v b - idx G v b x + idx G v b w, by omega, ?_, ?_⟩
    · rw [er_iter_x hb hx, show deg G v b - idx G v b x + idx G v b w + idx G v b x
          = idx G v b w + deg G v b by omega, iterate_add_deg hb, idx_spec hb hw]
    · intro j' hj' he
      rw [er_iter_x hb hx] at he
      by_cases hc : j' + idx G v b x < deg G v b
      · have := idx_iterate hb hc
        rw [he] at this
        omega
      · have hk : j' + idx G v b x = (j' + idx G v b x - deg G v b) + deg G v b := by omega
        rw [hk, iterate_add_deg hb] at he
        have := idx_iterate hb (j := j' + idx G v b x - deg G v b) (by omega)
        rw [he] at this
        omega

/-- `Merged` 的传递。 -/
lemma merged_trans (SD : G.SubData) {a b c d e f : V} (h1 : G.Merged SD a b c d)
    (h2 : G.Merged SD c d e f) : G.Merged SD a b e f := by
  induction h2 with
  | base => exact h1
  | step _ ih => exact PGraph.Merged.step ih
  | cross _ hK ih => exact PGraph.Merged.cross ih hK

/-- 删去的点 `x`：一个进入它的 `Merged` 半边推出绕它的全部半边都是 `Merged`。 -/
lemma merged_around (SD : G.SubData) {u0 v0 x y : V} (h0 : G.adj u0 v0) (hx : x ∉ SD.W)
    (h : G.Merged SD u0 v0 y x) {z : V} (hz : G.adj x z) :
    G.Merged SD u0 v0 x z ∧ G.Merged SD u0 v0 z x := by
  have hyx : G.adj y x := G.merged_adj SD h0 h
  have hnK : ∀ w, ¬ SD.K x w := fun w hK => hx (SD.K_mem hK)
  have key : ∀ n, G.Merged SD u0 v0 ((G.rot x)^[n] y) x := by
    intro n
    induction n with
    | zero => exact h
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact PGraph.Merged.cross (PGraph.Merged.step ih) (hnK _)
  obtain ⟨n, hn⟩ := G.rot_orbit (G.adj_symm hyx) hz
  have hzx : G.Merged SD u0 v0 z x := by rw [← hn]; exact key n
  exact ⟨PGraph.Merged.cross hzx (fun hK => hnK z (SD.K_symm hK)), hzx⟩

/-- 沿一条除末点外都被删去的路传播：路 `l` 从 `p` 到 `r`，`p` 处有进入的 `Merged` 半边，
`l` 中除 `r` 外的点都不在 `SD.W` 中，则 `r` 是某个 `Merged` 半边的头，且其前一点 `x` 被删去。 -/
lemma merged_along (SD : G.SubData) {u0 v0 y p r : V} {l : List V} (h0 : G.adj u0 v0)
    (hl : G.IsPathFT l p r)
    (hdel : ∀ x ∈ l, x ≠ r → x ∉ SD.W) (hp : G.Merged SD u0 v0 y p) (hpr : p ≠ r) :
    ∃ x, x ∉ SD.W ∧ G.adj x r ∧ G.Merged SD u0 v0 x r := by
  induction l generalizing y p with
  | nil => exact absurd hl.2.1 (by simp)
  | cons a t ih =>
    have ha : a = p := by simpa using hl.2.1
    rw [ha] at hl hdel
    cases t with
    | nil => exact (hpr (by simpa using hl.2.2)).elim
    | cons q t' =>
      have hpq : G.adj p q := (List.isChain_cons_cons.1 hl.1.isChain).1
      have hpW : p ∉ SD.W := hdel p (by simp) hpr
      have hm := (merged_around SD h0 hpW hp hpq).1
      by_cases hqr : q = r
      · rw [← hqr]; exact ⟨p, hpW, hpq, hm⟩
      · have hl' : G.IsPathFT (q :: t') q r := by
          refine ⟨hl.1.infix (List.suffix_cons _ _).isInfix (by simp), rfl, ?_⟩
          have := hl.2.2
          rwa [List.getLast?_cons_cons] at this
        exact ih hl' (fun x hx hxr => hdel x (List.mem_cons_of_mem _ hx) hxr) hm hqr

end ExtRot

namespace ExtData

variable {V : Type*} {m : ℕ} (E : ExtData V m)

/-- `Q` 上第 `k` 点的后一点（最后一点时为 `ω`）。 -/
def nxt (k : ℕ) : V := if k + 1 < E.Q.length then E.qi (k + 1) else E.D.ω

/-- 只接 `Q` 的点：盘点，不是 `ω`，不在 `Q` 上，不在旧图中。 -/
def IsX (x : V) : Prop := x ∈ E.D.Γ.verts ∧ x ≠ E.D.ω ∧ x ∉ E.Q ∧ x ∉ E.Lset

/-- `Q` 的倒序一段 `[qi k3, qi (k3-1), …, qi k1]`。 -/
def qseg (k1 k3 : ℕ) : List V := (List.range (k3 + 1 - k1)).map fun i => E.qi (k3 - i)

/-! ### `Q` -/

lemma Q_nodup : E.Q.Nodup := E.hQ.1.2.2.1

lemma two_le_length : 2 ≤ E.Q.length := by
  have hne : E.D.t ⟨m, by omega⟩ ≠ E.D.t ⟨m + 1, by omega⟩ := by
    intro h
    have := congrArg Fin.val (E.D.t_inj h)
    simp at this
  exact E.hQ.two_le_length hne

lemma qi_eq_getElem {k : ℕ} (hk : k < E.Q.length) : E.qi k = E.Q[k] :=
  List.getD_eq_getElem E.Q E.D.ω hk

lemma qi_mem {k : ℕ} (hk : k < E.Q.length) : E.qi k ∈ E.Q := by
  rw [E.qi_eq_getElem hk]; exact List.getElem_mem hk

lemma qi_inj {j k : ℕ} (hj : j < E.Q.length) (hk : k < E.Q.length) (h : E.qi j = E.qi k) :
    j = k := by
  rw [E.qi_eq_getElem hj, E.qi_eq_getElem hk] at h
  exact (E.Q_nodup.getElem_inj_iff).1 h

lemma mem_Q {x : V} : x ∈ E.Q ↔ ∃ k < E.Q.length, E.qi k = x := by
  rw [List.mem_iff_getElem]
  constructor
  · rintro ⟨k, hk, rfl⟩; exact ⟨k, hk, E.qi_eq_getElem hk⟩
  · rintro ⟨k, hk, rfl⟩; exact ⟨k, hk, (E.qi_eq_getElem hk).symm⟩

lemma qi_zero : E.qi 0 = E.D.t ⟨m, by omega⟩ := by
  have h := E.hQ.2.1
  rw [List.head?_eq_getElem?] at h
  unfold qi
  rw [List.getD_eq_getElem?_getD, h]
  rfl

lemma qi_last : E.qi (E.Q.length - 1) = E.D.t ⟨m + 1, by omega⟩ := by
  have h := E.hQ.2.2
  rw [List.getLast?_eq_getElem?] at h
  unfold qi
  rw [List.getD_eq_getElem?_getD, h]
  rfl

lemma qi_adj {k : ℕ} (hk : k + 1 < E.Q.length) : E.D.Γ.adj (E.qi k) (E.qi (k + 1)) := by
  rw [E.qi_eq_getElem (by omega), E.qi_eq_getElem hk]
  exact List.isChain_iff_getElem.mp E.hQ.1.2.1 k hk

lemma qi_verts {k : ℕ} (hk : k < E.Q.length) : E.qi k ∈ E.D.Γ.verts :=
  E.hQ.mem_verts (E.qi_mem hk)

lemma qi_ne_ω {k : ℕ} (hk : k < E.Q.length) : E.qi k ≠ E.D.ω :=
  fun h => E.hQω (h ▸ E.qi_mem hk)

lemma adj_prev {k : ℕ} (hk : k < E.Q.length) : E.D.Γ.adj (E.qi k) (E.prev k) := by
  unfold prev
  split_ifs with h
  · subst h; rw [E.qi_zero]; exact E.D.Γ.adj_symm (E.D.t_adj _)
  · have := E.qi_adj (k := k - 1) (by omega)
    rw [show k - 1 + 1 = k by omega] at this
    exact E.D.Γ.adj_symm this

lemma adj_nxt {k : ℕ} (hk : k < E.Q.length) : E.D.Γ.adj (E.qi k) (E.nxt k) := by
  unfold nxt
  split_ifs with h
  · exact E.qi_adj h
  · have hk' : k = E.Q.length - 1 := by omega
    rw [hk', E.qi_last]; exact E.D.Γ.adj_symm (E.D.t_adj _)

/-- 第 `m` 段的面游走：第 `|Q| + 1 - j` 项是 `qi j`。 -/
lemma bx_faceSeq_qi {j : ℕ} (hj : j < E.Q.length) :
    E.D.Γ.faceSeq (E.D.t ⟨m, by omega⟩) E.D.ω (E.Q.length + 1 - j) = E.qi j := by
  have h := E.facial.1 (E.Q.length - 1 - j) (by omega)
  rw [show E.Q.length - 1 - j + 2 = E.Q.length + 1 - j by omega,
    List.getD_reverse (l := E.Q) (E.Q.length - 1 - j) (by omega),
    show E.Q.length - 1 - (E.Q.length - 1 - j) = j by omega] at h
  exact h

lemma bx_faceSeq_L2 :
    E.D.Γ.faceSeq (E.D.t ⟨m, by omega⟩) E.D.ω (E.Q.length + 2) = E.D.ω := by
  show (E.D.Γ.dartSeq (E.D.t ⟨m, by omega⟩) E.D.ω (E.Q.length + 1)).2 = E.D.ω
  rw [E.facial.2]

/-- 第 `m` 段的面沿 `Q` 倒走：在 `qi k` 处 `nxt k` 之后紧接着 `prev k`。 -/
lemma rot_nxt {k : ℕ} (hk : k < E.Q.length) : E.D.Γ.rot (E.qi k) (E.nxt k) = E.prev k := by
  have key : E.D.Γ.rot (E.D.Γ.faceSeq (E.D.t ⟨m, by omega⟩) E.D.ω (E.Q.length - k + 1))
      (E.D.Γ.faceSeq (E.D.t ⟨m, by omega⟩) E.D.ω (E.Q.length - k)) =
      E.D.Γ.faceSeq (E.D.t ⟨m, by omega⟩) E.D.ω (E.Q.length - k + 2) := rfl
  have h1 : E.D.Γ.faceSeq (E.D.t ⟨m, by omega⟩) E.D.ω (E.Q.length - k + 1) = E.qi k := by
    rw [show E.Q.length - k + 1 = E.Q.length + 1 - k by omega]; exact E.bx_faceSeq_qi hk
  have h2 : E.D.Γ.faceSeq (E.D.t ⟨m, by omega⟩) E.D.ω (E.Q.length - k) = E.nxt k := by
    unfold nxt
    split_ifs with h
    · rw [show E.Q.length - k = E.Q.length + 1 - (k + 1) by omega]; exact E.bx_faceSeq_qi h
    · rw [show E.Q.length - k = 1 by omega]; rfl
  have h3 : E.D.Γ.faceSeq (E.D.t ⟨m, by omega⟩) E.D.ω (E.Q.length - k + 2) = E.prev k := by
    unfold prev
    split_ifs with h
    · subst h; rw [Nat.sub_zero]; exact E.bx_faceSeq_L2
    · rw [show E.Q.length - k + 2 = E.Q.length + 1 - (k - 1) by omega]
      exact E.bx_faceSeq_qi (by omega)
  rw [h1, h2, h3] at key
  exact key

lemma prev_ne_nxt {k : ℕ} (hk : k < E.Q.length) : E.prev k ≠ E.nxt k := by
  have hL := E.two_le_length
  unfold prev nxt
  split_ifs with h1 h2 h2
  · exact fun h => E.qi_ne_ω h2 h.symm
  · omega
  · intro h; exact absurd (E.qi_inj (by omega) h2 h) (by omega)
  · exact E.qi_ne_ω (by omega)

lemma bx_qi_or (j : ℕ) : E.qi j ∈ E.Q ∨ E.qi j = E.D.ω := by
  by_cases h : j < E.Q.length
  · exact Or.inl (E.qi_mem h)
  · right; unfold qi; exact List.getD_eq_default _ _ (by omega)

lemma bx_not_mem_Lset {x : V} (h : x ∈ E.Q ∨ x = E.D.ω) : x ∉ E.Lset := by
  intro hx
  rcases h with h | h
  · exact (Finset.mem_filter.1 hx).2.2.1 h
  · exact (Finset.mem_filter.1 hx).2.1 h

lemma prev_not_mem_Lset (k : ℕ) : E.prev k ∉ E.Lset := by
  unfold prev
  split_ifs
  · exact E.bx_not_mem_Lset (Or.inr rfl)
  · exact E.bx_not_mem_Lset (E.bx_qi_or _)

lemma nxt_not_mem_Lset (k : ℕ) : E.nxt k ∉ E.Lset := by
  unfold nxt
  split_ifs
  · exact E.bx_not_mem_Lset (E.bx_qi_or _)
  · exact E.bx_not_mem_Lset (Or.inr rfl)

/-- 面 `m` 上沿 `Q` 倒走的半边。 -/
lemma dartSeq_Q {k : ℕ} (hk : k < E.Q.length) {i : ℕ} (hi : i ≤ k) :
    E.D.Γ.dartSeq (E.qi k) (E.prev k) i = (E.qi (k - i), E.prev (k - i)) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have ih := ih (by omega)
    show ((E.D.Γ.dartSeq (E.qi k) (E.prev k) i).2,
      E.D.Γ.rot (E.D.Γ.dartSeq (E.qi k) (E.prev k) i).2 (E.D.Γ.dartSeq (E.qi k) (E.prev k) i).1) = _
    rw [ih]
    have hp : E.prev (k - i) = E.qi (k - (i + 1)) := by
      unfold prev; rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega)), Nat.sub_sub]
    have hn : E.nxt (k - (i + 1)) = E.qi (k - i) := by
      unfold nxt; rw [ite_eq_left_of_eq_true _ _ (eq_true (by omega))]; congr 1; omega
    dsimp only
    rw [hp, ← hn, E.rot_nxt (by omega)]

lemma bx_faceSeq_add (n : ℕ) :
    E.D.Γ.faceSeq (E.D.t ⟨m, by omega⟩) E.D.ω (E.Q.length + 1 + n) =
      E.D.Γ.faceSeq (E.D.t ⟨m, by omega⟩) E.D.ω n := by
  unfold PGraph.faceSeq
  rw [PGraph.dartSeq_shift, E.facial.2]

lemma bx_faceSeq_mod (n : ℕ) :
    E.D.Γ.faceSeq (E.D.t ⟨m, by omega⟩) E.D.ω n =
      E.D.Γ.faceSeq (E.D.t ⟨m, by omega⟩) E.D.ω (n % (E.Q.length + 1)) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases h : n < E.Q.length + 1
    · rw [Nat.mod_eq_of_lt h]
    · obtain ⟨d, rfl⟩ : ∃ d, n = E.Q.length + 1 + d := ⟨n - (E.Q.length + 1), by omega⟩
      rw [E.bx_faceSeq_add, Nat.add_mod_left, ih d (by omega)]

/-- 第 `m` 段上露出的点恰是 `Q` 的点。 -/
lemma mem_seg_m {x : V} : x ∈ E.D.seg ⟨m, by omega⟩ ↔ x ∈ E.Q := by
  constructor
  · rintro ⟨hxω, n, hn⟩
    rw [E.bx_faceSeq_mod] at hn
    have hr := Nat.mod_lt n (show 0 < E.Q.length + 1 by omega)
    have hL := E.two_le_length
    rcases (show n % (E.Q.length + 1) = 0 ∨ n % (E.Q.length + 1) = 1 ∨
        2 ≤ n % (E.Q.length + 1) by omega) with h | h | h
    · rw [h] at hn; rw [← hn]; exact E.hQ.first_mem
    · rw [h] at hn; exact absurd hn.symm hxω
    · obtain ⟨k, hk⟩ : ∃ k, n % (E.Q.length + 1) = k + 2 := ⟨n % (E.Q.length + 1) - 2, by omega⟩
      rw [hk, E.facial.1 k (by omega)] at hn
      rw [← hn, List.getD_eq_getElem E.Q.reverse E.D.ω (n := k) (by simp; omega)]
      exact List.mem_reverse.1 (List.getElem_mem _)
  · intro hx
    refine ⟨fun h => E.hQω (h ▸ hx), ?_⟩
    obtain ⟨j, hj, rfl⟩ := E.mem_Q.1 hx
    exact ⟨_, E.bx_faceSeq_qi hj⟩

/-- `ω` 的邻点恰是端点。 -/
lemma adj_ω_iff {x : V} : E.D.Γ.adj E.D.ω x ↔ ∃ i, E.D.t i = x :=
  ⟨E.D.t_all x, fun ⟨i, hi⟩ => hi ▸ E.D.t_adj i⟩

lemma t_lt_mem_Lset {i : Fin (m + 2)} (hi : (i : ℕ) < m) : E.D.t i ∈ E.Lset := by
  rcases Finset.mem_insert.1 ((E.t_mem_W i).2 hi) with h | h
  · exact absurd h (fun h => E.D.Γ.adj_ne (E.D.t_adj i) h.symm)
  · exact h

lemma Lset_verts {x : V} (hx : x ∈ E.Lset) : x ∈ E.D.Γ.verts := (Finset.mem_filter.1 hx).1

lemma Lset_ne_ω {x : V} (hx : x ∈ E.Lset) : x ≠ E.D.ω := (Finset.mem_filter.1 hx).2.1

lemma Lset_not_Q {x : V} (hx : x ∈ E.Lset) : x ∉ E.Q := (Finset.mem_filter.1 hx).2.2.1

/-- 旧图的点的邻点在旧图、`Q` 上或是 `ω`。 -/
lemma Lset_adj {x y : V} (hx : x ∈ E.Lset) (h : E.D.Γ.adj x y) :
    y ∈ E.Lset ∨ y ∈ E.Q ∨ y = E.D.ω := by
  by_cases hyω : y = E.D.ω
  · exact Or.inr (Or.inr hyω)
  by_cases hyQ : y ∈ E.Q
  · exact Or.inr (Or.inl hyQ)
  left
  obtain ⟨hxv, hxω, hxQ, i, hi, hr⟩ := Finset.mem_filter.1 hx
  refine Finset.mem_filter.2 ⟨E.D.Γ.adj_mem' h, hyω, hyQ, i, hi, ?_⟩
  exact Relation.ReflTransGen.tail hr ⟨h, ⟨hxv, hxω, hxQ⟩, ⟨E.D.Γ.adj_mem' h, hyω, hyQ⟩⟩

lemma bx_t_mem_Lset_or_Q (i : Fin (m + 2)) : E.D.t i ∈ E.Lset ∨ E.D.t i ∈ E.Q := by
  by_cases him : (i : ℕ) < m
  · exact Or.inl (E.t_lt_mem_Lset him)
  · right
    rcases (show (i : ℕ) = m ∨ (i : ℕ) = m + 1 by omega) with e | e
    · rw [show i = ⟨m, by omega⟩ from Fin.ext e]; exact E.hQ.first_mem
    · rw [show i = ⟨m + 1, by omega⟩ from Fin.ext e]; exact E.hQ.last_mem

/-- 只接 `Q` 的点的邻点只接 `Q` 或在 `Q` 上。 -/
lemma IsX_adj {x y : V} (hx : E.IsX x) (h : E.D.Γ.adj x y) : E.IsX y ∨ y ∈ E.Q := by
  obtain ⟨hxv, hxω, hxQ, hxL⟩ := hx
  by_cases hyQ : y ∈ E.Q
  · exact Or.inr hyQ
  left
  refine ⟨E.D.Γ.adj_mem' h, ?_, hyQ, ?_⟩
  · rintro rfl
    obtain ⟨i, hi⟩ := E.D.t_all x (E.D.Γ.adj_symm h)
    rcases E.bx_t_mem_Lset_or_Q i with h' | h'
    · exact hxL (hi ▸ h')
    · exact hxQ (hi ▸ h')
  · intro hyL
    rcases E.Lset_adj hyL (E.D.Γ.adj_symm h) with h' | h' | h'
    · exact hxL h'
    · exact hxQ h'
    · exact hxω h'

lemma vert_cases {x : V} (hx : x ∈ E.D.Γ.verts) :
    x = E.D.ω ∨ x ∈ E.Q ∨ x ∈ E.Lset ∨ E.IsX x := by
  by_cases h1 : x = E.D.ω
  · exact Or.inl h1
  by_cases h2 : x ∈ E.Q
  · exact Or.inr (Or.inl h2)
  by_cases h3 : x ∈ E.Lset
  · exact Or.inr (Or.inr (Or.inl h3))
  exact Or.inr (Or.inr (Or.inr ⟨hx, h1, h2, h3⟩))

lemma mem_qseg {k1 k3 : ℕ} {x : V} : x ∈ E.qseg k1 k3 ↔ ∃ j, k1 ≤ j ∧ j ≤ k3 ∧ E.qi j = x := by
  unfold qseg
  simp only [List.mem_map, List.mem_range]
  constructor
  · rintro ⟨i, hi, rfl⟩; exact ⟨k3 - i, by omega, by omega, rfl⟩
  · rintro ⟨j, h1, h2, rfl⟩; exact ⟨k3 - j, by omega, by congr 1; omega⟩

/-! ### 旧盘 -/

lemma old_adj {u v : V} : E.old.Γ.adj u v ↔ E.D.Γ.adj u v ∧ u ∈ E.W ∧ v ∈ E.W := Iff.rfl

lemma old_verts : E.old.Γ.verts = E.W := rfl

lemma old_ω : E.old.ω = E.D.ω := rfl

lemma old_t (i : Fin m) : E.old.t i = E.D.t (Fin.castLE (by omega) i) := rfl

lemma old_reachIn {A : Set V} (hA : A ⊆ ↑E.W) {x y : V} :
    E.old.Γ.ReachIn A x y ↔ E.D.Γ.ReachIn A x y := by
  constructor
  · intro h
    exact E.D.Γ.reachIn_of_restrict (E.D.subData E.W E.W_sub) h
  · intro h
    unfold PGraph.ReachIn at h ⊢
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hbc ih =>
      exact Relation.ReflTransGen.tail ih ⟨⟨hbc.1, hA hbc.2.1, hA hbc.2.2⟩, hbc.2.1, hbc.2.2⟩

/-- 旧图的点在 `Lset` 内连到一个旧端点。 -/
lemma bx_Lset_reach {x : V} (hx : x ∈ E.Lset) :
    ∃ i : Fin (m + 2), (i : ℕ) < m ∧ E.D.Γ.ReachIn (E.Lset : Set V) (E.D.t i) x := by
  obtain ⟨-, -, -, i, hi, hr⟩ := Finset.mem_filter.1 hx
  refine ⟨i, hi, ?_⟩
  have hr' : Relation.ReflTransGen
      (E.D.Γ.adjIn {z | z ∈ E.D.Γ.verts ∧ z ≠ E.D.ω ∧ z ∉ {z | z ∈ E.Q}}) (E.D.t i) x := hr
  clear hr hx
  unfold PGraph.ReachIn
  induction hr' with
  | refl => exact Relation.ReflTransGen.refl
  | @tail b c hb hbc ih =>
    refine Relation.ReflTransGen.tail ih ⟨hbc.1, ?_, ?_⟩
    · exact Finset.mem_filter.2 ⟨hbc.2.1.1, hbc.2.1.2.1, hbc.2.1.2.2, i, hi, hb⟩
    · exact Finset.mem_filter.2 ⟨hbc.2.2.1, hbc.2.2.2.1, hbc.2.2.2.2, i, hi,
        Relation.ReflTransGen.tail hb hbc⟩

/-- 旧盘连通：`W` 中除 `ω` 外的每点在 `W \ {ω}` 内连到一个旧端点。 -/
lemma bx_hcon : ∀ x ∈ E.W, x ≠ E.D.ω → ∃ i : Fin (m + 2), (i : ℕ) < m ∧
      E.D.Γ.ReachIn {z | z ∈ E.W ∧ z ≠ E.D.ω} (E.D.t i) x := by
  intro x hx hxω
  have hxL : x ∈ E.Lset := by
    rcases Finset.mem_insert.1 hx with h | h
    · exact absurd h hxω
    · exact h
  obtain ⟨i, hi, hr⟩ := E.bx_Lset_reach hxL
  have hsub : (E.Lset : Set V) ⊆ {z | z ∈ E.W ∧ z ≠ E.D.ω} := fun z hz =>
    show z ∈ E.W ∧ z ≠ E.D.ω from ⟨Finset.mem_insert_of_mem hz, (Finset.mem_filter.1 hz).2.1⟩
  exact ⟨i, hi, E.D.Γ.reachIn_mono hsub hr⟩

lemma bx_rot_ω_tm1 :
    E.D.Γ.rot E.D.ω (E.D.t ⟨m - 1, by omega⟩) = E.D.t ⟨m, by omega⟩ := by
  have hn : 0 < m + 2 := by omega
  have hm := E.hm
  rw [← E.D.tN_of_lt hn (j := m - 1) (by omega), E.D.rot_tN hn,
    E.D.tN_of_lt hn (j := m - 1 + 1) (by omega)]
  congr 1
  apply Fin.ext
  show m - 1 + 1 = m
  omega

/-- 以半边 `(t (m-1), ω)` 为基：`Q` 上每点处的全部半边都是 `Merged`。 -/
lemma bx_merged_Q (k : ℕ) (hk : k < E.Q.length) {z : V} (hz : E.D.Γ.adj (E.qi k) z) :
    E.D.Γ.Merged (E.D.subData E.W E.W_sub) (E.D.t ⟨m - 1, by omega⟩) E.D.ω (E.qi k) z := by
  have hm1 : m - 1 < m + 2 := by omega
  have h0 : E.D.Γ.adj (E.D.t ⟨m - 1, hm1⟩) E.D.ω := E.D.Γ.adj_symm (E.D.t_adj _)
  have hQW : ∀ j < E.Q.length, E.qi j ∉ (E.D.subData E.W E.W_sub).W := by
    intro j hj h
    rcases Finset.mem_insert.1 h with h | h
    · exact E.qi_ne_ω hj h
    · exact (Finset.mem_filter.1 h).2.2.1 (E.qi_mem hj)
  have hstart : E.D.Γ.Merged (E.D.subData E.W E.W_sub) (E.D.t ⟨m - 1, hm1⟩) E.D.ω
      E.D.ω (E.qi 0) := by
    have h := PGraph.Merged.step (PGraph.Merged.base (P := E.D.Γ) (D := E.D.subData E.W E.W_sub)
      (u0 := E.D.t ⟨m - 1, hm1⟩) (v0 := E.D.ω))
    rw [E.bx_rot_ω_tm1, ← E.qi_zero] at h
    exact h
  induction k generalizing z with
  | zero => exact (ExtRot.merged_around _ h0 (hQW 0 hk) hstart hz).1
  | succ k ih =>
    have h1 := ih (by omega) (E.qi_adj hk)
    exact (ExtRot.merged_around _ h0 (hQW _ hk) h1 hz).1

/-- 与 `Q` 相邻的旧图点在旧盘的最后一段上露出。 -/
lemma mem_old_seg_of_adj {w : V} (hw : w ∈ E.Lset) {k : ℕ} (hk : k < E.Q.length)
    (hadj : E.D.Γ.adj (E.qi k) w) : w ∈ E.old.seg ⟨m - 1, by have := E.hm; omega⟩ := by
  have hm := E.hm
  have h0 : E.D.Γ.adj (E.D.t ⟨m - 1, by omega⟩) E.D.ω := E.D.Γ.adj_symm (E.D.t_adj _)
  have hwW : w ∈ E.W := Finset.mem_insert_of_mem hw
  have hwω : w ≠ E.D.ω := (Finset.mem_filter.1 hw).2.1
  have htW : E.D.t ⟨m - 1, by omega⟩ ∈ E.W := (E.t_mem_W _).2 (by show m - 1 < m; omega)
  refine ⟨hwω, ?_⟩
  show (E.D.Γ.restrict (E.D.subData E.W E.W_sub)).OnFace (E.D.t ⟨m - 1, by omega⟩) E.D.ω w
  exact E.D.Γ.merged_onFace (E.D.subData E.W E.W_sub) h0 ⟨h0, htW, E.ω_mem_W⟩
    PGraph.Merged.base (E.bx_merged_Q k hk hadj) hwW
    (E.D.sub_deg E.W E.W_sub E.ω_mem_W E.t_mem_W E.bx_hcon hwW hwω)
    (PGraph.reachIn_trans _ (E.D.sub_reach_ω E.W E.W_sub E.ω_mem_W E.t_mem_W E.bx_hcon htW)
      (PGraph.reachIn_symm _ (E.D.sub_reach_ω E.W E.W_sub E.ω_mem_W E.t_mem_W E.bx_hcon hwW)))

/-- 盘第 `m - 1` 段上露出的旧图点在旧盘的最后一段上露出。 -/
lemma mem_old_seg_of_seg {x : V} (hx : x ∈ E.Lset)
    (hs : x ∈ E.D.seg ⟨m - 1, by have := E.hm; omega⟩) :
    x ∈ E.old.seg ⟨m - 1, by have := E.hm; omega⟩ := by
  have hm := E.hm
  exact E.D.sub_seg_ge E.W E.W_sub E.ω_mem_W (by omega) (by omega) E.t_mem_W E.bx_hcon
    (Finset.mem_insert_of_mem hx) ⟨m - 1, by omega⟩ (by show m ≤ m - 1 + 1; omega) hs

/-- 盘第 `m + 1` 段上露出的旧图点在旧盘的最后一段上露出。 -/
lemma mem_old_seg_of_seg' {x : V} (hx : x ∈ E.Lset) (hs : x ∈ E.D.seg ⟨m + 1, by omega⟩) :
    x ∈ E.old.seg ⟨m - 1, by have := E.hm; omega⟩ := by
  have hm := E.hm
  exact E.D.sub_seg_ge E.W E.W_sub E.ω_mem_W (by omega) (by omega) E.t_mem_W E.bx_hcon
    (Finset.mem_insert_of_mem hx) ⟨m + 1, by omega⟩ (by show m ≤ m + 1 + 1; omega) hs

/-! ### 旧接线 -/

variable {π' : Pairing m} (P' : E.old.Linkage π')

lemma S_eq : P'.S = insert E.D.ω P'.sel := rfl

lemma mem_sel {x : V} : x ∈ P'.sel ↔ ∃ i, x ∈ P'.path i := by
  unfold PDisc.Linkage.sel
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, List.mem_toFinset]

lemma sel_sub_Lset : P'.sel ⊆ E.Lset := by
  intro x hx
  obtain ⟨i, hi⟩ := (E.mem_sel P').1 hx
  have hW : x ∈ E.W := (P'.isPath i).mem_verts hi
  rcases Finset.mem_insert.1 hW with h | h
  · subst h; exact absurd hi (P'.avoid i)
  · exact h

lemma ω_not_mem_sel : E.D.ω ∉ P'.sel := by
  intro h
  obtain ⟨i, hi⟩ := (E.mem_sel P').1 h
  exact P'.avoid i hi

lemma path_isPathFT (i : Fin m) :
    E.D.Γ.IsPathFT (P'.path i) (E.D.t (Fin.castLE (by omega) i))
      (E.D.t (Fin.castLE (by omega) (π'.π i))) :=
  PGraph.IsPathFT.of_restrict (D := E.D.subData E.W E.W_sub) (P'.isPath i)

lemma t_mem_sel (i : Fin m) : E.D.t (Fin.castLE (by omega) i) ∈ P'.sel :=
  (E.mem_sel P').2 ⟨i, (P'.isPath i).first_mem⟩

/-- 旧接线的每个点沿所在的路走到一个旧端点，且可避开同一路上另一个指定的点。 -/
lemma exists_route {r : V} (hr : r ∈ P'.sel) (r' : V) (hrr' : r ≠ r') :
    ∃ (i : Fin m) (l : List V), E.D.Γ.IsPathFT l r (E.D.t (Fin.castLE (by omega) i)) ∧
      (∀ x ∈ l, x ∈ P'.sel) ∧ r' ∉ l := by
  obtain ⟨i, hi⟩ := (E.mem_sel P').1 hr
  have hp := E.path_isPathFT P' i
  obtain ⟨l1, l2, he, h1, h2⟩ := hp.exists_split hi
  have hsel : ∀ x ∈ P'.path i, x ∈ P'.sel := fun x hx => (E.mem_sel P').2 ⟨i, hx⟩
  by_cases hr' : r' ∈ l1 ++ [r]
  · refine ⟨π'.π i, r :: l2, h2, fun x hx => hsel x ?_, ?_⟩
    · rw [he]; exact List.mem_append_right _ hx
    · intro hr2
      have hnd := hp.isPath.nodup
      rw [he] at hnd
      have hr'1 : r' ∈ l1 := by
        rcases List.mem_append.1 hr' with h | h
        · exact h
        · exact absurd (List.mem_singleton.1 h).symm hrr'
      have hr'2 : r' ∈ l2 := by
        rcases List.mem_cons.1 hr2 with h | h
        · exact absurd h.symm hrr'
        · exact h
      have hd := List.disjoint_of_nodup_append hnd
      exact hd hr'1 (List.mem_cons_of_mem _ hr'2)
  · refine ⟨i, (l1 ++ [r]).reverse, h1.reverse, fun x hx => hsel x ?_, ?_⟩
    · rw [he]
      rcases List.mem_append.1 (List.mem_reverse.1 hx) with h | h
      · exact List.mem_append_left _ h
      · rw [List.mem_singleton.1 h]; exact List.mem_append_right _ (List.mem_cons_self ..)
    · rwa [List.mem_reverse]

/-! ### 旧遗漏分支（在 `K` 中表述） -/

/-- `w` 所在的旧遗漏分支：`Lset \ sel` 内从 `w` 可达的点。 -/
def OComp (w : V) : Set V :=
  {z | z ∈ E.Lset ∧ z ∉ P'.sel ∧ E.D.Γ.ReachIn {x | x ∈ E.Lset ∧ x ∉ P'.sel} w z}

lemma bx_W_sdiff_S {z : V} : z ∈ E.W \ P'.S ↔ z ∈ E.Lset ∧ z ∉ P'.sel := by
  rw [E.S_eq P', Finset.mem_sdiff, ExtData.W, Finset.mem_insert, Finset.mem_insert]
  constructor
  · rintro ⟨h1 | h1, h2⟩
    · exact absurd (Or.inl h1) h2
    · exact ⟨h1, fun h => h2 (Or.inr h)⟩
  · rintro ⟨h1, h2⟩
    exact ⟨Or.inr h1, fun h => h.elim (fun h => (Finset.mem_filter.1 h1).2.1 h) h2⟩

lemma bx_mem_sel_of_adj_ω {z : V} (hz : z ∈ E.Lset) (h : E.D.Γ.adj z E.D.ω) : z ∈ P'.sel := by
  obtain ⟨i, hi⟩ := E.D.t_all z (E.D.Γ.adj_symm h)
  have him : (i : ℕ) < m := (E.t_mem_W i).1 (by rw [hi]; exact Finset.mem_insert_of_mem hz)
  have := E.t_mem_sel P' ⟨i, him⟩
  rw [show E.D.t (Fin.castLE (by omega) (⟨i, him⟩ : Fin m)) = E.D.t i from rfl, hi] at this
  exact this

lemma mem_old_comp {w z : V} (hw : w ∈ E.Lset) (hws : w ∉ P'.sel) :
    z ∈ E.old.Γ.comp P'.S w ↔ z ∈ E.OComp P' w := by
  have hset : (↑(E.old.Γ.verts \ P'.S) : Set V) = {x | x ∈ E.Lset ∧ x ∉ P'.sel} := by
    ext x
    rw [Finset.mem_coe, E.old_verts, E.bx_W_sdiff_S P']
    rfl
  rw [PGraph.mem_comp, hset,
    E.old_reachIn (A := {x | x ∈ E.Lset ∧ x ∉ P'.sel}) (fun x hx => Finset.mem_insert_of_mem hx.1),
    E.old_verts, E.bx_W_sdiff_S P']
  unfold OComp
  exact and_assoc

lemma mem_old_att {w p : V} (hw : w ∈ E.Lset) (hws : w ∉ P'.sel) :
    p ∈ E.old.Γ.att P'.S w ↔ p ∈ P'.sel ∧ ∃ z ∈ E.OComp P' w, E.D.Γ.adj z p := by
  rw [PGraph.mem_att]
  constructor
  · rintro ⟨hpS, z, hz, hadj⟩
    have hz' := (E.mem_old_comp P' hw hws).1 hz
    have hadj' : E.D.Γ.adj z p := hadj.1
    refine ⟨?_, z, hz', hadj'⟩
    rw [E.S_eq P'] at hpS
    rcases Finset.mem_insert.1 hpS with h | h
    · subst h
      exact absurd (E.bx_mem_sel_of_adj_ω P' hz'.1 hadj') hz'.2.1
    · exact h
  · rintro ⟨hp, z, hz, hadj⟩
    refine ⟨by rw [E.S_eq P']; exact Finset.mem_insert_of_mem hp, z,
      (E.mem_old_comp P' hw hws).2 hz, hadj, ?_, ?_⟩
    · exact Finset.mem_insert_of_mem hz.1
    · exact Finset.mem_insert_of_mem (E.sel_sub_Lset P' hp)

/-- 未选的旧图点的邻点：同一旧遗漏分支、已选点或 `Q` 上的点。 -/
lemma OComp_adj {w z y : V} (hz : z ∈ E.OComp P' w) (h : E.D.Γ.adj z y) :
    y ∈ E.OComp P' w ∨ y ∈ P'.sel ∨ y ∈ E.Q := by
  obtain ⟨hzL, hzs, hr⟩ := hz
  rcases E.Lset_adj hzL h with hy | hy | hy
  · by_cases hys : y ∈ P'.sel
    · exact Or.inr (Or.inl hys)
    · exact Or.inl ⟨hy, hys, Relation.ReflTransGen.tail hr ⟨h, ⟨hzL, hzs⟩, ⟨hy, hys⟩⟩⟩
  · exact Or.inr (Or.inr hy)
  · subst hy; exact absurd (E.bx_mem_sel_of_adj_ω P' hzL h) hzs

lemma OComp_eq {w z : V} (hz : z ∈ E.OComp P' w) : E.OComp P' z = E.OComp P' w := by
  ext y
  constructor
  · rintro ⟨h1, h2, h3⟩; exact ⟨h1, h2, PGraph.reachIn_trans _ hz.2.2 h3⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, h2, PGraph.reachIn_trans _ (PGraph.reachIn_symm _ hz.2.2) h3⟩

lemma self_mem_OComp {w : V} (hw : w ∈ E.Lset) (hws : w ∉ P'.sel) : w ∈ E.OComp P' w :=
  ⟨hw, hws, Relation.ReflTransGen.refl⟩

lemma bx_OComp_mem_left {w z : V} (hz : z ∈ E.OComp P' w) : w ∈ E.Lset ∧ w ∉ P'.sel := by
  by_cases h : w = z
  · subst h; exact ⟨hz.1, hz.2.1⟩
  · exact (E.D.Γ.reachIn_mem_left hz.2.2 h).1

/-! ### 锚点与同组 -/

lemma anchors_of_sel {w : V} (h : w ∈ P'.sel) : E.anchors P' w = {w} := by
  unfold anchors; rw [ite_eq_left_of_eq_true _ _ (eq_true h)]

lemma mem_anchors {w p : V} (hw : w ∈ E.Lset) (hws : w ∉ P'.sel) :
    p ∈ E.anchors P' w ↔ p ∈ P'.sel ∧ ∃ z ∈ E.OComp P' w, E.D.Γ.adj z p := by
  unfold anchors; rw [ite_eq_right_of_eq_false _ _ (eq_false hws)]; exact E.mem_old_att P' hw hws

lemma anchors_sub_sel {w : V} (hw : w ∈ E.Lset) : E.anchors P' w ⊆ P'.sel := by
  intro p hp
  by_cases hws : w ∈ P'.sel
  · rw [E.anchors_of_sel P' hws, Finset.mem_singleton] at hp; exact hp ▸ hws
  · exact ((E.mem_anchors P' hw hws).1 hp).1

lemma anchors_nonempty {w : V} (hw : w ∈ E.Lset) : (E.anchors P' w).Nonempty := by
  by_cases hws : w ∈ P'.sel
  · rw [E.anchors_of_sel P' hws]; exact Finset.singleton_nonempty w
  obtain ⟨i, hi, hr⟩ := E.bx_Lset_reach hw
  have hr' := PGraph.reachIn_symm _ hr
  have key : ∀ y, E.D.Γ.ReachIn (E.Lset : Set V) w y →
      y ∈ E.OComp P' w ∨ ∃ p ∈ P'.sel, ∃ z ∈ E.OComp P' w, E.D.Γ.adj z p := by
    intro y hy
    unfold PGraph.ReachIn at hy
    induction hy with
    | refl => exact Or.inl (E.self_mem_OComp P' hw hws)
    | @tail b c _ hbc ih =>
      rcases ih with hb | hex
      · by_cases hcs : c ∈ P'.sel
        · exact Or.inr ⟨c, hcs, b, hb, hbc.1⟩
        · exact Or.inl ⟨hbc.2.2, hcs,
            Relation.ReflTransGen.tail hb.2.2 ⟨hbc.1, ⟨hb.1, hb.2.1⟩, ⟨hbc.2.2, hcs⟩⟩⟩
      · exact Or.inr hex
  have hti : E.D.t i ∈ P'.sel := E.t_mem_sel P' ⟨i, hi⟩
  rcases key _ hr' with h | ⟨p, hp, z, hz, hadj⟩
  · exact absurd hti h.2.1
  · exact ⟨p, (E.mem_anchors P' hw hws).2 ⟨hp, z, hz, hadj⟩⟩

lemma anchors_eq_of_mem {w z : V} (hz : z ∈ E.OComp P' w) : E.anchors P' z = E.anchors P' w := by
  obtain ⟨hw, hws⟩ := E.bx_OComp_mem_left P' hz
  ext p
  rw [E.mem_anchors P' hz.1 hz.2.1, E.mem_anchors P' hw hws, E.OComp_eq P' hz]

/-- 与 `Q` 相邻的旧图点：锚点至多两个。 -/
lemma anchors_card_le_two (hC : P'.Ctrl ⟨m - 1, by have := E.hm; omega⟩) {k : ℕ} {w : V}
    (h : E.AttEdge k w) : (E.anchors P' w).card ≤ 2 := by
  obtain ⟨hk, hw, hadj⟩ := h
  by_cases hws : w ∈ P'.sel
  · rw [E.anchors_of_sel P' hws, Finset.card_singleton]; omega
  · unfold anchors; rw [ite_eq_right_of_eq_false _ _ (eq_false hws)]
    have hwS : w ∈ E.old.Γ.verts \ P'.S := by
      rw [E.old_verts]; exact (E.bx_W_sdiff_S P').2 ⟨hw, hws⟩
    exact hC w hwS ⟨w, E.old.Γ.mem_comp_self hwS, E.mem_old_seg_of_adj hw hk hadj⟩

lemma anchors_card_le_three (hT : P'.IsTutte) {w : V} (hw : w ∈ E.Lset) :
    (E.anchors P' w).card ≤ 3 := by
  by_cases hws : w ∈ P'.sel
  · rw [E.anchors_of_sel P' hws, Finset.card_singleton]; omega
  · unfold anchors; rw [ite_eq_right_of_eq_false _ _ (eq_false hws)]
    exact hT w (by rw [E.old_verts]; exact (E.bx_W_sdiff_S P').2 ⟨hw, hws⟩)

lemma twoAnchor_iff {w : V} (hw : w ∈ E.Lset) :
    E.TwoAnchor P' w ↔ 2 ≤ (E.anchors P' w).card := by
  unfold TwoAnchor anchors
  by_cases hws : w ∈ P'.sel
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hws), Finset.card_singleton]; simp [hws]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hws)]; simp [hws]

lemma bx_mem_Lset_of_nonempty {w : V} (h : (E.anchors P' w).Nonempty) : w ∈ E.Lset := by
  by_cases hws : w ∈ P'.sel
  · exact E.sel_sub_Lset P' hws
  · unfold anchors at h; rw [ite_eq_right_of_eq_false _ _ (eq_false hws)] at h
    obtain ⟨p, hp⟩ := h
    obtain ⟨-, z, hz, -⟩ := (PGraph.mem_att _).1 hp
    have hwv := E.old.Γ.mem_of_mem_comp hz
    rw [E.old_verts] at hwv
    exact ((E.bx_W_sdiff_S P').1 hwv).1

lemma bx_att_eq_of_comp_eq {w w' : V} (h : E.old.Γ.comp P'.S w = E.old.Γ.comp P'.S w') :
    E.old.Γ.att P'.S w = E.old.Γ.att P'.S w' := by
  unfold PGraph.att; rw [h]

lemma bx_eq_singleton {w r : V} (hr : r ∈ E.anchors P' w) (h1 : (E.anchors P' w).card ≤ 1) :
    E.anchors P' w = {r} :=
  Finset.eq_singleton_iff_unique_mem.2 ⟨hr, fun x hx => Finset.card_le_one.1 h1 x hx r hr⟩

lemma sameGroup_refl {w : V} (hw : w ∈ E.Lset) : E.SameGroup P' w w := by
  obtain ⟨r, hr⟩ := E.anchors_nonempty P' hw
  by_cases h1 : (E.anchors P' w).card ≤ 1
  · have := E.bx_eq_singleton P' hr h1
    exact Or.inl ⟨r, this, this⟩
  · right
    have hws : w ∉ P'.sel := fun h => by
      rw [E.anchors_of_sel P' h, Finset.card_singleton] at h1; omega
    exact ⟨hws, hws, by omega, rfl⟩

lemma sameGroup_symm {w w' : V} (h : E.SameGroup P' w w') : E.SameGroup P' w' w := by
  rcases h with ⟨r, h1, h2⟩ | ⟨h1, h2, h3, h4⟩
  · exact Or.inl ⟨r, h2, h1⟩
  · refine Or.inr ⟨h2, h1, ?_, h4.symm⟩
    unfold anchors at h3 ⊢
    rw [ite_eq_right_of_eq_false _ _ (eq_false h1)] at h3
    rw [ite_eq_right_of_eq_false _ _ (eq_false h2), ← E.bx_att_eq_of_comp_eq P' h4]
    exact h3

lemma sameGroup_anchors {w w' : V} (h : E.SameGroup P' w w') :
    E.anchors P' w = E.anchors P' w' := by
  rcases h with ⟨r, h1, h2⟩ | ⟨h1, h2, -, h4⟩
  · rw [h1, h2]
  · unfold anchors; rw [ite_eq_right_of_eq_false _ _ (eq_false h1), ite_eq_right_of_eq_false _ _ (eq_false h2)]; exact E.bx_att_eq_of_comp_eq P' h4

lemma sameGroup_trans {w w' w'' : V} (h : E.SameGroup P' w w') (h' : E.SameGroup P' w' w'') :
    E.SameGroup P' w w'' := by
  have ha := E.sameGroup_anchors P' h
  have ha' := E.sameGroup_anchors P' h'
  rcases h with ⟨r, h1, h2⟩ | ⟨h1, h2, h3, h4⟩
  · rcases h' with ⟨r', h1', h2'⟩ | ⟨h1', h2', h3', h4'⟩
    · exact Or.inl ⟨r, h1, by rw [← ha', h2]⟩
    · rw [h2, Finset.card_singleton] at h3'; omega
  · rcases h' with ⟨r', h1', h2'⟩ | ⟨h1', h2', h3', h4'⟩
    · rw [ha, h1', Finset.card_singleton] at h3; omega
    · exact Or.inr ⟨h1, h2', h3, h4.trans h4'⟩

lemma sameGroup_mem_Lset {w w' : V} (h : E.SameGroup P' w w') : w ∈ E.Lset ∧ w' ∈ E.Lset := by
  have key : ∀ {a b : V}, E.SameGroup P' a b → a ∈ E.Lset := by
    intro a b hab
    apply E.bx_mem_Lset_of_nonempty P'
    rcases hab with ⟨r, h1, -⟩ | ⟨-, -, h3, -⟩
    · rw [h1]; exact Finset.singleton_nonempty r
    · exact Finset.card_pos.1 (by omega)
  exact ⟨key h, key (E.sameGroup_symm P' h)⟩

/-- 同一旧遗漏分支中的点同组。 -/
lemma sameGroup_of_OComp {w z : V} (hw : w ∈ E.Lset) (hws : w ∉ P'.sel)
    (hz : z ∈ E.OComp P' w) : E.SameGroup P' w z := by
  have hanc := E.anchors_eq_of_mem P' hz
  obtain ⟨r, hr⟩ := E.anchors_nonempty P' hw
  by_cases h1 : (E.anchors P' w).card ≤ 1
  · have := E.bx_eq_singleton P' hr h1
    exact Or.inl ⟨r, this, hanc.trans this⟩
  · refine Or.inr ⟨hws, hz.2.1, by omega, ?_⟩
    exact (E.old.Γ.comp_eq_of_mem ((E.mem_old_comp P' hw hws).2 hz)).symm

/-- 可达时可以只经过从起点可达的点。 -/
lemma bx_reach_sub {A : Set V} {w z : V} (h : E.D.Γ.ReachIn A w z) :
    E.D.Γ.ReachIn {y | y ∈ A ∧ E.D.Γ.ReachIn A w y} w z := by
  unfold PGraph.ReachIn at h ⊢
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | @tail b c hb hbc ih =>
    exact Relation.ReflTransGen.tail ih
      ⟨hbc.1, ⟨hbc.2.1, hb⟩, ⟨hbc.2.2, Relation.ReflTransGen.tail hb hbc⟩⟩

/-- 锚点集为 `{r}` 的点在锚点集为 `{r}` 的点之间连到 `r`。 -/
lemma bx_reach_anchor {w r : V} (h : E.anchors P' w = {r}) :
    E.D.Γ.ReachIn {z | E.anchors P' z = {r}} w r := by
  by_cases hws : w ∈ P'.sel
  · rw [E.anchors_of_sel P' hws] at h
    rw [Finset.singleton_inj.1 h]; exact Relation.ReflTransGen.refl
  have hw : w ∈ E.Lset :=
    E.bx_mem_Lset_of_nonempty P' (by rw [h]; exact Finset.singleton_nonempty r)
  have hr : r ∈ E.anchors P' w := by rw [h]; exact Finset.mem_singleton_self r
  obtain ⟨hrs, z, hz, hzr⟩ := (E.mem_anchors P' hw hws).1 hr
  have h1 : E.D.Γ.ReachIn {z | E.anchors P' z = {r}} w z := by
    refine E.D.Γ.reachIn_mono ?_ (E.bx_reach_sub hz.2.2)
    rintro y ⟨⟨hy1, hy1'⟩, hy2⟩
    show E.anchors P' y = {r}
    rw [E.anchors_eq_of_mem P' ⟨hy1, hy1', hy2⟩, h]
  refine Relation.ReflTransGen.tail h1 ⟨hzr, ?_, ?_⟩
  · show E.anchors P' z = {r}
    rw [E.anchors_eq_of_mem P' hz, h]
  · show E.anchors P' r = {r}
    exact E.anchors_of_sel P' hrs

/-- 同组的旧端点在组内相连：单锚点组经过锚点，两锚点组在同一分支内。 -/
lemma sameGroup_reach {w w' : V} (h : E.SameGroup P' w w') :
    E.D.Γ.ReachIn {z | E.SameGroup P' w z} w w' := by
  have hL := E.sameGroup_mem_Lset P' h
  rcases h with ⟨r, h1, h2⟩ | ⟨h1, h2, h3, h4⟩
  · have hsub : {z | E.anchors P' z = {r}} ⊆ {z | E.SameGroup P' w z} := by
      intro z hz
      show E.SameGroup P' w z
      exact Or.inl ⟨r, h1, hz⟩
    exact E.D.Γ.reachIn_mono hsub (E.D.Γ.reachIn_trans (E.bx_reach_anchor P' h1)
      (E.D.Γ.reachIn_symm (E.bx_reach_anchor P' h2)))
  · have hw' : w' ∈ E.OComp P' w := by
      have : w' ∈ E.old.Γ.comp P'.S w := by
        rw [h4]
        exact E.old.Γ.mem_comp_self (by rw [E.old_verts]; exact (E.bx_W_sdiff_S P').2 ⟨hL.2, h2⟩)
      exact (E.mem_old_comp P' hL.1 h1).1 this
    refine E.D.Γ.reachIn_mono ?_ (E.bx_reach_sub hw'.2.2)
    rintro y ⟨⟨hy1, hy1'⟩, hy2⟩
    exact E.sameGroup_of_OComp P' hL.1 h1 ⟨hy1, hy1', hy2⟩

/-- 同组的点中至多一个已选点（单锚点组的锚点）。 -/
lemma sameGroup_sel {w z : V} (h : E.SameGroup P' w z) (hz : z ∈ P'.sel) :
    E.anchors P' w = {z} := by
  rw [E.sameGroup_anchors P' h]; exact E.anchors_of_sel P' hz

end ExtData

end GNW
