module

public import GNW.PlanarFaceDelete
public import GNW.PlanarGlue

@[expose] public section

/-!
# 分支与附着点所成子图里，附着点同在一面

平面图 `Γ` 中，`C` 是一个连通点集（遗漏分支），`X` 是它在外面的全部邻点（附着点）。
子图 `H`：顶点 `C ∪ X`，边为至少一端在 `C` 中的原边（`attData`）。

`E` 是一个偶度边集（接线的边加上中心点 `r` 到端点的边），不碰 `C`；从 `r` 沿 `E` 可达的点中，
有 `C` 中邻点的都恰有两条 `E` 边；`r` 没有 `C` 中邻点。每个附着点或沿 `E` 可从 `r` 到达，或与 `r` 相邻。
则 `X` 全在 `H` 的同一个面上（`attach_sameFace`）。

证明：取起点半边 `(r, r0)`，用 GNW/PlanarFaceDelete.lean 的 `Merged`（沿面走、穿过不在 `H` 中的边）。
没有 `C` 中邻点的点处，绕它一圈的半边全是 `Merged`；恰有两条 `E` 边 `y1, y2` 的点 `z` 处，
由 `Γ.jordan E` 的两侧函数 `s`（本文件里的小引理）：`s` 在 `C` 上取常值（`C` 不碰 `E`、在 `C` 内连通），
所以 `z` 在 `C` 中的邻点全落在 `y1` 与 `y2` 之间的同一段弧里，另一段弧不含 `H` 的边，
`Merged` 从 `(y1, z)` 沿这段弧（正向或反向）走到 `(z, y2)`。于是沿 `E` 从 `r` 出发，
每个附着点都是某个 `Merged` 半边的头，再用 `merged_onFace`。
-/

open Classical

namespace GNW

namespace PGraph

variable {V : Type*} (Γ : PGraph V)

/-- 顶点集 `C ∪ X`、边为至少一端在 `C` 中的原边的子图数据。 -/
noncomputable def attData (C X : Finset V) (hC : C ⊆ Γ.verts) (hX : X ⊆ Γ.verts)
    (hN : ∀ c ∈ C, ∀ w, Γ.adj c w → w ∈ C ∪ X) : Γ.SubData where
  W := C ∪ X
  K u v := Γ.adj u v ∧ (u ∈ C ∨ v ∈ C)
  K_symm := fun ⟨h, h'⟩ => ⟨Γ.adj_symm h, h'.symm⟩
  K_adj := fun h => h.1
  K_mem := by
    rintro u v ⟨h, hu | hv⟩
    · exact Finset.mem_union_left _ hu
    · exact hN v hv u (Γ.adj_symm h)
  W_sub := Finset.union_subset hC hX


/-! ## `Merged` 的封闭性 -/

/-- `Merged` 半边沿面置换走任意步仍是 `Merged`。 -/
lemma attF_merged_dartSeq (D : Γ.SubData) {u0 v0 a b : V} (h : Γ.Merged D u0 v0 a b) (n : ℕ) :
    Γ.Merged D u0 v0 (Γ.dartSeq a b n).1 (Γ.dartSeq a b n).2 := by
  induction n with
  | zero => exact h
  | succ n ih => exact Merged.step ih

/-- 反向一步：`(b, rot b a)` 是 `Merged` 半边，则 `(a, b)` 也是（沿面走一个周期少一步）。 -/
lemma attF_merged_unstep (D : Γ.SubData) {u0 v0 a b : V} (hab : Γ.adj a b)
    (h : Γ.Merged D u0 v0 b (Γ.rot b a)) : Γ.Merged D u0 v0 a b := by
  obtain ⟨p, hp, hpe⟩ := Γ.dartSeq_periodic hab
  have h1 := Γ.attF_merged_dartSeq D h (p - 1)
  have he : Γ.dartSeq b (Γ.rot b a) (p - 1) = (a, b) := by
    have := Γ.dartSeq_shift a b 1 (p - 1)
    rw [show 1 + (p - 1) = p by omega, hpe] at this
    exact this.symm
  rw [he] at h1
  exact h1

/-- 绕 `z` 正向转：`(u, z)` 是 `Merged` 半边，中途经过的边都不在 `D.K` 中，
则 `(z, rot^j u)` 是 `Merged` 半边。 -/
lemma attF_merged_fwd (D : Γ.SubData) {u0 v0 z u : V} (hu : Γ.Merged D u0 v0 u z) :
    ∀ j, 0 < j → (∀ i, 0 < i → i < j → ¬ D.K z ((Γ.rot z)^[i] u)) →
      Γ.Merged D u0 v0 z ((Γ.rot z)^[j] u) := by
  intro j
  induction j with
  | zero => intro h; exact absurd h (lt_irrefl 0)
  | succ j ih =>
    intro _ hK
    rcases Nat.eq_zero_or_pos j with hj | hj
    · subst hj; exact Merged.step hu
    · have h1 := ih hj (fun i hi _ => hK i hi (by omega))
      have h2 := Merged.cross h1 (hK j hj (by omega))
      rw [Function.iterate_succ_apply']
      exact Merged.step h2

/-- 绕 `z` 反向：`(z, rot^j u)` 是 `Merged` 半边，中途经过的边都不在 `D.K` 中，
则 `(u, z)` 是 `Merged` 半边。 -/
lemma attF_merged_bwd (D : Γ.SubData) {u0 v0 z u : V} (hzu : Γ.adj z u) :
    ∀ j, 0 < j → (∀ i, 0 < i → i < j → ¬ D.K z ((Γ.rot z)^[i] u)) →
      Γ.Merged D u0 v0 z ((Γ.rot z)^[j] u) → Γ.Merged D u0 v0 u z := by
  intro j
  induction j with
  | zero => intro h; exact absurd h (lt_irrefl 0)
  | succ j ih =>
    intro _ hK hm
    rw [Function.iterate_succ_apply'] at hm
    have hw : Γ.adj z ((Γ.rot z)^[j] u) := Γ.rot_iterate_adj hzu j
    have h1 := Γ.attF_merged_unstep D (Γ.adj_symm hw) hm
    rcases Nat.eq_zero_or_pos j with hj | hj
    · subst hj; exact h1
    · have hnK : ¬ D.K ((Γ.rot z)^[j] u) z := fun h => hK j hj (by omega) (D.K_symm h)
      exact ih hj (fun i hi _ => hK i hi (by omega)) (Merged.cross h1 hnK)

/-- 自由点：`z` 处没有 `D.K` 的边、`(u, z)` 是 `Merged` 半边，则对 `z` 的每个邻点 `w`，
`(z, w)` 是 `Merged` 半边。 -/
lemma attF_merged_free (D : Γ.SubData) {u0 v0 z u : V} (hu : Γ.Merged D u0 v0 u z)
    (huz : Γ.adj u z) (hfree : ∀ w, ¬ D.K z w) {w : V} (hw : Γ.adj z w) :
    Γ.Merged D u0 v0 z w := by
  obtain ⟨n, hn⟩ := Γ.rot_orbit (Γ.adj_symm huz) hw
  obtain ⟨p, hp, hpu⟩ := Γ.rot_period (Γ.adj_symm huz)
  have := Γ.attF_merged_fwd D hu (n + p) (by omega) (fun i _ _ => hfree _)
  rwa [Function.iterate_add_apply, hpu, hn] at this

/-- 一个图里的可达性搬到另一个图：每一步相邻都搬得过去。 -/
lemma attF_reachIn_lift (Q : PGraph V) {A B : Set V} (hstep : ∀ a b, Γ.adjIn A a b → Q.adjIn B a b)
    {u v : V} (h : Γ.ReachIn A u v) : Q.ReachIn B u v := by
  unfold ReachIn at h ⊢
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih => exact ih.tail (hstep _ _ hbc)

/-! ## 两侧函数 -/

private lemma attF_bool_absurd {a : Bool} (h : a = !a) : False := by
  revert h; cases a <;> decide

private lemma attF_bool_eq {a b c : Bool} (h1 : a ≠ c) (h2 : a = !b) : b = c := by
  revert h1 h2; cases a <;> cases b <;> cases c <;> decide

section attFside

variable {Γ} {E : V → V → Prop} {s : V → V → Bool}
  (hface : ∀ {u v}, Γ.adj u v → s v (Γ.rot v u) = s u v)
  (hflip : ∀ {u v}, Γ.adj u v → (s u v ≠ s v u ↔ E u v))

include hflip in
/-- 不在 `E` 中的边两侧 `s` 相同。 -/
lemma attF_side_symm {x y : V} (h : Γ.adj x y) (hE : ¬ E x y) : s y x = s x y := by
  by_contra hne; exact hE ((hflip h).1 (Ne.symm hne))

include hflip in
/-- `E` 中的边两侧 `s` 相反。 -/
lemma attF_side_neg {x y : V} (h : Γ.adj x y) (hE : E x y) : s y x = !s x y := by
  have h1 := (hflip h).2 hE
  revert h1; cases s x y <;> cases s y x <;> decide

include hface hflip in
/-- 在 `x` 处没有 `E` 的边，则 `s x` 在 `x` 的邻点上取常值。 -/
lemma attF_side_const {x y w : V} (hy : Γ.adj x y) (hw : Γ.adj x w)
    (hx : ∀ w, Γ.adj x w → ¬ E x w) : s x w = s x y := by
  obtain ⟨n, rfl⟩ := Γ.rot_orbit hy hw
  clear hw
  induction n with
  | zero => rfl
  | succ n ih =>
    have hadj := Γ.rot_iterate_adj hy n
    rw [Function.iterate_succ_apply', hface (Γ.adj_symm hadj),
      attF_side_symm hflip hadj (hx _ hadj)]
    exact ih

include hface hflip in
/-- 在 `z` 处 `E` 的边恰为 `z y`、`z y'`（`y ≠ y'`）。从 `y` 绕 `z` 正向转，第一次再碰到 `E` 的边
是在 `y'`；从 `y` 之后到 `y'`（含）`s z` 都取 `s z y` 的反面。 -/
lemma attF_side_arc {z y y' : V} (hzy : Γ.adj z y) (hzy' : Γ.adj z y') (hne : y ≠ y')
    (hE : ∀ w, E z w ↔ (w = y ∨ w = y')) :
    ∃ n, 0 < n ∧ (Γ.rot z)^[n] y = y' ∧ (∀ j, 0 < j → j < n → ¬ E z ((Γ.rot z)^[j] y)) ∧
      ∀ j, 0 < j → j ≤ n → s z ((Γ.rot z)^[j] y) = !s z y := by
  obtain ⟨p, hp, hpy⟩ := Γ.rot_period hzy
  have hex : ∃ n, 0 < n ∧ E z ((Γ.rot z)^[n] y) :=
    ⟨p, hp, by rw [hpy]; exact (hE y).2 (Or.inl rfl)⟩
  have hn : 0 < Nat.find hex ∧ E z ((Γ.rot z)^[Nat.find hex] y) := Nat.find_spec hex
  have hmin : ∀ j, 0 < j → j < Nat.find hex → ¬ E z ((Γ.rot z)^[j] y) :=
    fun j hj hjn hEj => Nat.find_min hex hjn ⟨hj, hEj⟩
  have hval : ∀ j, 0 < j → j ≤ Nat.find hex → s z ((Γ.rot z)^[j] y) = !s z y := by
    intro j
    induction j with
    | zero => intro h; exact absurd h (lt_irrefl 0)
    | succ j ih =>
      intro _ hjn
      have hadj := Γ.rot_iterate_adj hzy j
      rw [Function.iterate_succ_apply', hface (Γ.adj_symm hadj)]
      rcases Nat.eq_zero_or_pos j with hj | hj
      · subst hj
        exact attF_side_neg hflip hzy ((hE y).2 (Or.inl rfl))
      · rw [attF_side_symm hflip hadj (hmin j hj (by omega))]
        exact ih hj (by omega)
  refine ⟨Nat.find hex, hn.1, ?_, hmin, hval⟩
  rcases (hE _).1 hn.2 with h | h
  · exfalso
    obtain ⟨k, hk⟩ := Γ.rot_orbit hzy hzy'
    have hper : Function.IsPeriodicPt (Γ.rot z) (Nat.find hex) y := h
    have hk' : (Γ.rot z)^[k % Nat.find hex] y = y' := by
      rw [hper.iterate_mod_apply]; exact hk
    rcases Nat.eq_zero_or_pos (k % Nat.find hex) with h0 | h0
    · rw [h0] at hk'; exact hne hk'
    · exact hmin _ h0 (Nat.mod_lt _ hn.1) ((hE _).2 (Or.inr hk'))
  · exact h

end attFside

/-- 附着点同在一面。 -/
theorem attach_sameFace (C X : Finset V) (hC : C ⊆ Γ.verts) (hX : X ⊆ Γ.verts)
    (hN : ∀ c ∈ C, ∀ w, Γ.adj c w → w ∈ C ∪ X) (hCX : Disjoint C X)
    (hCconn : ∀ c ∈ C, ∀ c' ∈ C, Γ.ReachIn ↑C c c')
    (hXC : ∀ x ∈ X, ∃ c ∈ C, Γ.adj x c) (hXne : X.Nonempty)
    (E : V → V → Prop) (hEs : ∀ {u v}, E u v → E v u) (hEadj : ∀ {u v}, E u v → Γ.adj u v)
    (hEv : ∀ v, Even (Γ.verts.filter (fun u => E v u)).card)
    (hEC : ∀ {u v}, E u v → u ∉ C)
    (r r0 : V) (hr0 : Γ.adj r r0) (hrC : r ∉ C) (hrN : ∀ w, Γ.adj r w → w ∉ C)
    (hdeg : ∀ z, Relation.ReflTransGen E r z → z ≠ r → (∃ w ∈ C, Γ.adj z w) →
      ∃ y1 y2, y1 ≠ y2 ∧ ∀ w, E z w ↔ (w = y1 ∨ w = y2))
    (hXr : ∀ x ∈ X, Relation.ReflTransGen E r x ∨ Γ.adj r x) :
    ∃ a b, (Γ.restrict (Γ.attData C X hC hX hN)).adj a b ∧
      ∀ x ∈ X, (Γ.restrict (Γ.attData C X hC hX hN)).OnFace a b x := by
  set D := Γ.attData C X hC hX hN with hD
  have hKD : ∀ a b, D.K a b ↔ (Γ.adj a b ∧ (a ∈ C ∨ b ∈ C)) := fun _ _ => Iff.rfl
  -- `E` 的边、两端都不在 `C` 中的边都不在 `D.K` 中
  have hnK : ∀ {u v}, u ∉ C → v ∉ C → ¬ D.K u v := by
    intro u v hu hv hK
    rcases ((hKD u v).1 hK).2 with h | h
    · exact hu h
    · exact hv h
  have hEK : ∀ {u v}, E u v → ¬ D.K u v := fun h => hnK (hEC h) (hEC (hEs h))
  have hfreeK : ∀ z, z ∉ C → ¬ (∃ w ∈ C, Γ.adj z w) → ∀ w, ¬ D.K z w := by
    intro z hz hzw w hK
    obtain ⟨hadj, h | h⟩ := (hKD z w).1 hK
    · exact hz h
    · exact hzw ⟨w, h, hadj⟩
  -- 两侧函数，在 `C` 上取常值
  obtain ⟨s, hface, hflip⟩ := Γ.jordan E hEs hEadj hEv
  obtain ⟨x0, hx0⟩ := hXne
  obtain ⟨c0, hc0, hx0c0⟩ := hXC x0 hx0
  have hnoE : ∀ c ∈ C, ∀ w, Γ.adj c w → ¬ E c w := fun c hc w _ h => hEC h hc
  have hσC' : ∀ c, Γ.ReachIn ↑C c0 c → ∀ w, Γ.adj c w → s c w = s c0 x0 := by
    intro c hr
    unfold ReachIn at hr
    induction hr with
    | refl =>
      intro w hw
      exact attF_side_const hface hflip (Γ.adj_symm hx0c0) hw (hnoE c0 hc0)
    | @tail b c' _ hbc ih =>
      intro w hw
      have hbC : b ∈ C := hbc.2.1
      have hc'C : c' ∈ C := hbc.2.2
      rw [attF_side_const hface hflip (Γ.adj_symm hbc.1) hw (hnoE c' hc'C),
        attF_side_symm hflip hbc.1 (hnoE b hbC c' hbc.1)]
      exact ih c' hbc.1
  have hσN : ∀ z w, w ∈ C → Γ.adj z w → s z w = s c0 x0 := by
    intro z w hw hzw
    rw [attF_side_symm hflip (Γ.adj_symm hzw) (hnoE w hw z (Γ.adj_symm hzw))]
    exact hσC' w (hCconn c0 hc0 w hw) z (Γ.adj_symm hzw)
  -- 恰有两条 `E` 边的点：`C` 中邻点全在一段开弧里，沿另一段开弧走
  have key3 : ∀ z y1 y2, z ∉ C → y1 ≠ y2 → (∀ w, E z w ↔ (w = y1 ∨ w = y2)) →
      Γ.Merged D r r0 y1 z → Γ.Merged D r r0 z y2 := by
    intro z y1 y2 hz hne hE h1
    have hE1 : E z y1 := (hE y1).2 (Or.inl rfl)
    have hE2 : E z y2 := (hE y2).2 (Or.inr rfl)
    have ha1 := hEadj hE1
    have ha2 := hEadj hE2
    have hE' : ∀ w, E z w ↔ (w = y2 ∨ w = y1) := fun w => (hE w).trans Or.comm
    obtain ⟨n1, hn1, hy12, -, hv1⟩ := attF_side_arc hface hflip ha1 ha2 hne hE
    obtain ⟨n2, hn2, hy21, -, hv2⟩ := attF_side_arc hface hflip ha2 ha1 (Ne.symm hne) hE'
    have hKs : ∀ w, D.K z w → s z w = s c0 x0 := by
      intro w hK
      obtain ⟨hadj, h | h⟩ := (hKD z w).1 hK
      · exact absurd h hz
      · exact hσN z w h hadj
    by_cases hσ : s z y1 = s c0 x0
    · have := Γ.attF_merged_fwd D h1 n1 hn1 (fun i hi hin hK => by
        have h1' := hv1 i hi hin.le
        rw [hKs _ hK, ← hσ] at h1'
        exact attF_bool_absurd h1')
      rwa [hy12] at this
    · have h21 : s z y2 = s c0 x0 := by
        have h' := hv2 n2 hn2 le_rfl
        rw [hy21] at h'
        exact attF_bool_eq hσ h'
      have hm : Γ.Merged D r r0 z ((Γ.rot z)^[n2] y2) := by
        rw [hy21]; exact Merged.cross h1 (hEK (hEs hE1))
      have := Γ.attF_merged_bwd D ha2 n2 hn2 (fun i hi hin hK => by
        have h2' := hv2 i hi hin.le
        rw [hKs _ hK, ← h21] at h2'
        exact attF_bool_absurd h2') hm
      exact Merged.cross this (hEK (hEs hE2))
  -- 沿 `E` 从 `r` 归纳
  have hr0' : Γ.Merged D r r0 r0 r := Merged.cross Merged.base (hnK hrC (hrN r0 hr0))
  have hfr : ∀ w, ¬ D.K r w := hfreeK r hrC (fun ⟨w, hw, hrw⟩ => hrN w hrw hw)
  have hreach : ∀ z, Relation.ReflTransGen E r z → ∀ y, E z y → Γ.Merged D r r0 y z := by
    intro z hz
    induction hz with
    | refl =>
      intro y hy
      exact Merged.cross (Γ.attF_merged_free D hr0' (Γ.adj_symm hr0) hfr (hEadj hy)) (hEK hy)
    | @tail z' z hz' hE ih =>
      intro y hy
      have hzz' : Γ.Merged D r r0 z' z := Merged.cross (ih z hE) (hEK (hEs hE))
      have hzC : z ∉ C := hEC (hEs hE)
      by_cases hc : ∃ w ∈ C, Γ.adj z w
      · have hzr : z ≠ r := by
          rintro rfl
          obtain ⟨w, hw, hrw⟩ := hc
          exact hrN w hrw hw
        obtain ⟨y1, y2, h12, hiff⟩ := hdeg z (Relation.ReflTransGen.tail hz' hE) hzr hc
        by_cases hyz : y = z'
        · rw [hyz]; exact hzz'
        · have hz'1 := (hiff z').1 (hEs hE)
          have hy1 := (hiff y).1 hy
          have hiff' : ∀ w, E z w ↔ (w = z' ∨ w = y) := by
            intro w
            rw [hiff w]
            rcases hz'1 with h1 | h1 <;> rcases hy1 with h2 | h2 <;> subst h1 <;> subst h2 <;>
              first | exact absurd rfl hyz | tauto
          exact Merged.cross (key3 z z' y hzC (Ne.symm hyz) hiff' hzz') (hEK hy)
      · exact Merged.cross
          (Γ.attF_merged_free D hzz' (hEadj hE) (hfreeK z hzC hc) (hEadj hy)) (hEK hy)
  -- 每个附着点都是某个 `Merged` 半边的头
  have hhead : ∀ x ∈ X, ∃ u, Γ.Merged D r r0 u x := by
    intro x hx
    rcases hXr x hx with h | h
    · rcases Relation.ReflTransGen.cases_tail h with h' | ⟨z', -, hE⟩
      · exfalso
        obtain ⟨c, hc, hxc⟩ := hXC x hx
        rw [h'] at hxc
        exact hrN c hxc hc
      · exact ⟨z', hreach x h z' (hEs hE)⟩
    · exact ⟨r, Γ.attF_merged_free D hr0' (Γ.adj_symm hr0) hfr h⟩
  -- 取 `x0` 处的子图半边，用 `merged_onFace`
  obtain ⟨u, hu⟩ := hhead x0 hx0
  have hux : Γ.adj u x0 := Γ.merged_adj D hr0 hu
  have hKx0 : D.K x0 c0 := (hKD x0 c0).2 ⟨hx0c0, Or.inr hc0⟩
  have hex : ∃ k, 0 < k ∧ D.K x0 ((Γ.rot x0)^[k] u) := by
    obtain ⟨n, hn⟩ := Γ.rot_orbit (Γ.adj_symm hux) hx0c0
    obtain ⟨p, hp, hpu⟩ := Γ.rot_period (Γ.adj_symm hux)
    refine ⟨n + p, by omega, ?_⟩
    rw [Function.iterate_add_apply, hpu, hn]; exact hKx0
  have hab : D.K x0 ((Γ.rot x0)^[Nat.find hex] u) := (Nat.find_spec hex).2
  have h1 := Γ.merged_subRot D hu hex
  refine ⟨x0, (Γ.rot x0)^[Nat.find hex] u, hab, ?_⟩
  intro x hx
  obtain ⟨u', hu'⟩ := hhead x hx
  obtain ⟨c, hc, hxc⟩ := hXC x hx
  have hW : ∀ y, y ∈ C ∪ X → y ∈ (↑D.W : Set V) := fun y hy => hy
  have hconn : (Γ.restrict D).ReachIn ↑D.W x0 x := by
    have h2 : (Γ.restrict D).ReachIn ↑D.W c0 c :=
      Γ.attF_reachIn_lift (Γ.restrict D) (fun a b ⟨hab, ha, hb⟩ =>
        ⟨(hKD a b).2 ⟨hab, Or.inl ha⟩, hW a (Finset.mem_union_left _ ha),
          hW b (Finset.mem_union_left _ hb)⟩) (hCconn c0 hc0 c hc)
    have h3 : (Γ.restrict D).adjIn ↑D.W x0 c0 :=
      ⟨hKx0, hW x0 (Finset.mem_union_right _ hx0), hW c0 (Finset.mem_union_left _ hc0)⟩
    have h4 : (Γ.restrict D).adjIn ↑D.W c x :=
      ⟨(hKD c x).2 ⟨Γ.adj_symm hxc, Or.inl hc⟩, hW c (Finset.mem_union_left _ hc),
        hW x (Finset.mem_union_right _ hx)⟩
    exact (Relation.ReflTransGen.head h3 h2).tail h4
  exact Γ.merged_onFace D hr0 hab h1 hu' (hW x (Finset.mem_union_right _ hx))
    ⟨c, (hKD x c).2 ⟨hxc, Or.inr hc⟩⟩ hconn

end PGraph

end GNW
