module

public import GNW.DiscOuterShort

@[expose] public section

/-!
# 简单外边界路：一般图上的构造（`GNW.DiscOuter` 的核心）

`ω` 的邻点中 `a`、`b` 在 `ω` 处相继（`rot ω a = b`），每个点都避开 `ω` 连到 `ω` 的某个邻点。
`W` 是从 `a` 到 `b` 的简单路，不过 `ω` 及 `ω` 的其他邻点。在“每点在 `W` 上或在 `W` 朝半边 `(a, ω)`
所在面的一侧”的从 `a` 到 `b` 的简单路中，取 `2 · |朝面一侧的严格内部| + 长度` 最小的 `Q`。
由抄近路引理，朝面一侧没有 `Q` 的弦，朝面一侧的每个分支只接 `Q` 的一个点；把朝面一侧的严格内部
记为 `Pd` 并删去，半边 `(a, ω)` 所在的面恰为 `ω, b, …, a`（沿 `Q` 倒走）。
-/

open Classical

namespace GNW

namespace OuterP

variable {V : Type*}

/-- 删去点集 `Pd`（与 `PDisc.subData (verts \ Pd)` 相同的数据）。 -/
noncomputable def delSub (G : PGraph V) (Pd : Finset V) : G.SubData where
  W := G.verts \ Pd
  K := fun u v => G.adj u v ∧ u ∈ G.verts \ Pd ∧ v ∈ G.verts \ Pd
  K_symm := fun ⟨h, hu, hv⟩ => ⟨G.adj_symm h, hv, hu⟩
  K_adj := fun h => h.1
  K_mem := fun h => h.2.1
  W_sub := Finset.sdiff_subset

variable {G : PGraph V} {ω a b : V}

/-- 可取的路：从 `a` 到 `b` 的简单路，不过 `ω`，每点在 `W` 上或在 `W` 朝面的一侧。 -/
def Adm (G : PGraph V) (ω a b : V) (W Q : List V) : Prop :=
  G.IsPathFT Q a b ∧ ω ∉ Q ∧ ∀ x ∈ Q, x ∈ W ∨ ∀ w, G.adj ω w → w ≠ a → w ≠ b →
    ¬ G.ReachIn {z | z ∈ G.verts ∧ z ≠ ω ∧ z ∉ W} w x

/-- 极小化的量：`2 · |朝面一侧的严格内部| + 长度`。 -/
noncomputable def mu (G : PGraph V) (ω a b : V) (Q : List V) : ℕ :=
  2 * (inSet G ω Q (sideOf G ω a b Q)).card + Q.length

lemma memAvoid {A : List V} {z : V} :
    z ∈ {z | z ∈ G.verts ∧ z ≠ ω ∧ z ∉ A} ↔ (z ∈ G.verts ∧ z ≠ ω ∧ z ∉ A) := Iff.rfl

lemma getD_length_eq (Q : List V) (ω : V) : Q.getD Q.length ω = ω := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (le_refl _)]
  rfl

lemma getD_cons_pos {Q : List V} {ω : V} {j : ℕ} (hj : 0 < j) :
    (ω :: Q).getD j ω = Q.getD (j - 1) ω := by
  obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
  simp

lemma getD_reverse_eq {Q : List V} {ω : V} {k : ℕ} (hk : k < Q.length) :
    Q.reverse.getD k ω = Q.getD (Q.length - 1 - k) ω := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_reverse hk]

/-- 朝面一侧的严格内部点也在 `W` 朝面的一侧。 -/
lemma inSet_far (hrot : G.rot ω a = b) (hωa : G.adj ω a) (hωb : G.adj ω b) (hab : a ≠ b)
    {W : List V} (hWt : ∀ w, G.adj ω w → w ≠ a → w ≠ b → w ∉ W) {Q : List V}
    (hQ : G.IsPathFT Q a b)
    (hQW : ∀ x ∈ Q, x ∈ W ∨ ∀ w, G.adj ω w → w ≠ a → w ≠ b →
      ¬ G.ReachIn {z | z ∈ G.verts ∧ z ≠ ω ∧ z ∉ W} w x)
    {s : V → Prop} (hs : IsSide G ω a b Q s) {x : V} (hx : x ∈ inSet G ω Q s) :
    x ∈ W ∨ ∀ w, G.adj ω w → w ≠ a → w ≠ b →
      ¬ G.ReachIn {z | z ∈ G.verts ∧ z ≠ ω ∧ z ∉ W} w x := by
  obtain ⟨-, -, -, hns⟩ := (mem_inSet G ω).1 hx
  right
  intro w hw hwa hwb hr
  have hwQ : w ∉ Q := by
    intro hwQ
    rcases hQW w hwQ with h | h
    · exact hWt w hw hwa hwb h
    · exact h w hw hwa hwb Relation.ReflTransGen.refl
  have hr' : G.ReachIn {z | z ∈ G.verts ∧ z ≠ ω ∧ z ∉ Q} w x := by
    refine reachIn_restrict G hr (memAvoid.2 ⟨G.adj_mem' hw, (G.adj_ne hw).symm, hwQ⟩) ?_
    intro z hz hwz
    obtain ⟨hzv, hzω, hzW⟩ := memAvoid.1 hz
    refine memAvoid.2 ⟨hzv, hzω, fun hzQ => ?_⟩
    rcases hQW z hzQ with h | h
    · exact hzW h
    · exact h w hw hwa hwb hwz
  have hsw : s w := hs.omega_nbr hωa hωb hab hrot hQ.first_mem hQ.last_mem hw hwQ
  exact hns ((hs.iff_of_reachIn (fun z hz => ⟨(memAvoid.1 hz).2.2, (memAvoid.1 hz).2.1⟩) hr').1 hsw)

/-- **简单外边界路（一般形式）**。 -/
theorem outerCore (hfree : Free G ω) (hrot : G.rot ω a = b) (hωa : G.adj ω a)
    (hωb : G.adj ω b) (hab : a ≠ b) {W : List V} (hW : G.IsPathFT W a b) (hWω : ω ∉ W)
    (hWt : ∀ w, G.adj ω w → w ≠ a → w ≠ b → w ∉ W) :
    ∃ (Q : List V) (Pd : Finset V),
      G.IsPathFT Q a b ∧ ω ∉ Q ∧
      (∀ x, (x ∈ Q ∨ x ∈ Pd) → x ∈ W ∨ ∀ w, G.adj ω w → w ≠ a → w ≠ b →
          ¬ G.ReachIn {z | z ∈ G.verts ∧ z ≠ ω ∧ z ∉ W} w x) ∧
      (∀ x ∈ Pd, x ∈ G.verts ∧ x ≠ ω ∧ x ∉ Q) ∧
      (∀ w, G.adj ω w → w ∉ Pd) ∧
      (∀ x ∈ Pd, ∃ r ∈ Q, ∀ y, G.ReachIn {z | z ∈ G.verts ∧ z ≠ ω ∧ z ∉ Q} x y →
          y ∈ Pd ∧ ∀ z, G.adj y z → z ∈ Pd ∨ z = r) ∧
      (∀ x ∈ Q, G.OnFace a ω x) ∧
      (∀ x, G.OnFace a ω x → x ≠ ω → x ∈ Q ∨ x ∈ Pd) ∧
      (∀ k < Q.length, (G.restrict (delSub G Pd)).faceSeq a ω (k + 2) = Q.reverse.getD k ω) ∧
      (G.restrict (delSub G Pd)).dartSeq a ω (Q.length + 1) = (a, ω) := by
  classical
  have hex : ∃ n, ∃ Q, Adm G ω a b W Q ∧ mu G ω a b Q = n :=
    ⟨_, W, ⟨hW, hWω, fun x hx => Or.inl hx⟩, rfl⟩
  obtain ⟨Q, ⟨hQ, hQω, hQW⟩, hQmu⟩ := Nat.find_spec hex
  have hmin : ∀ Q', Adm G ω a b W Q' → ¬ mu G ω a b Q' < mu G ω a b Q := by
    intro Q' h' hlt
    rw [hQmu] at hlt
    exact Nat.find_min hex hlt ⟨Q', h', rfl⟩
  have hs : IsSide G ω a b Q (sideOf G ω a b Q) :=
    sideOf_spec G ω a b (exists_isSide G ω a b hQ hQω hωa hωb hab)
  set s := sideOf G ω a b Q with hs_def
  have haQ : a ∈ Q := hQ.first_mem
  have hbQ : b ∈ Q := hQ.last_mem
  have hL2 : 2 ≤ Q.length := hQ.two_le_length hab
  have hωv : ω ∈ G.verts := G.adj_mem hωa
  have hQnd : Q.Nodup := hQ.isPath.nodup
  have hQ0 : Q.getD 0 ω = a := getD_zero_of_pathFT G hQ
  have hQL : Q.getD (Q.length - 1) ω = b := getD_last_of_pathFT G hQ
  have hQLω : Q.getD Q.length ω = ω := getD_length_eq Q ω
  -- 抄近路得到更小的可取路，矛盾
  have hshort : ∀ (P : List V) (i j : ℕ), i < j → j < Q.length →
      G.IsPathFT (splice Q P i j) a b →
      (∀ z ∈ P, z ∈ G.verts ∧ z ≠ ω ∧ z ∉ Q ∧ ¬ s z) → P.Nodup → (P ≠ [] ∨ i + 2 ≤ j) →
      (G.InArc (Q.getD i ω) (Q.getD (i + 1) ω) ((ω :: Q).getD i ω)
          ((P ++ [Q.getD j ω]).getD 0 ω) ∨
        G.InArc (Q.getD j ω) (Q.getD (j + 1) ω) ((ω :: Q).getD j ω)
          (((Q.getD i ω) :: P).getLast (List.cons_ne_nil _ _))) → False := by
    intro P i j hij hj hQ' hP hPnd hne harc
    have hQ'ω : ω ∉ splice Q P i j := by
      intro h
      rcases mem_splice h with h | h
      · exact hQω h
      · exact (hP ω h).2.1 rfl
    have hadm : Adm G ω a b W (splice Q P i j) := by
      refine ⟨hQ', hQ'ω, fun x hx => ?_⟩
      rcases mem_splice hx with h | h
      · exact hQW x h
      · exact inSet_far hrot hωa hωb hab hWt hQ hQW hs ((mem_inSet G ω).2 (hP x h))
    have hs' := sideOf_spec G ω a b (exists_isSide G ω a b hQ' hQ'ω hωa hωb hab)
    refine hmin _ hadm ?_
    unfold mu
    exact shortcut hfree hrot hωa hωb hab hQ hQω hs hij hj hQ' hQ'ω hs' hP hPnd hne harc
  -- 相邻三项
  have htri : ∀ l < Q.length, G.adj (Q.getD l ω) ((ω :: Q).getD l ω) ∧
      G.adj (Q.getD l ω) (Q.getD (l + 1) ω) ∧ (ω :: Q).getD l ω ≠ Q.getD (l + 1) ω ∧
      Q.getD l ω ≠ ω ∧ ((ω :: Q).getD l ω = ω ∨ (ω :: Q).getD l ω ∈ Q) ∧
      (Q.getD (l + 1) ω = ω ∨ Q.getD (l + 1) ω ∈ Q) :=
    fun l hl => tri_props G hQ hQω hωa hωb hab (tri_index hl)
  -- 朝面一侧没有弦
  have hM1 : ∀ l < Q.length, ∀ w, G.InArc (Q.getD l ω) (Q.getD (l + 1) ω) ((ω :: Q).getD l ω) w →
      w ∉ Q ∧ w ≠ ω := by
    intro l hl w hw
    obtain ⟨hvp, hvn, hpn, hvω, hp, hn⟩ := htri l hl
    have hwadj : G.adj (Q.getD l ω) w := inArc_adj hvn hw
    have hwn : w ≠ Q.getD (l + 1) ω := inArc_ne_left hvn hvp hpn.symm hw
    have hwp : w ≠ (ω :: Q).getD l ω := inArc_ne_right hw
    have hwω : w ≠ ω := by
      intro hw0
      rw [hw0] at hwadj hwn hwp
      have hv : Q.getD l ω = a ∨ Q.getD l ω = b := by
        by_contra hc
        push_neg at hc
        rcases hQW _ (getD_mem hl) with h | h
        · exact hWt _ (G.adj_symm hwadj) hc.1 hc.2 h
        · exact h _ (G.adj_symm hwadj) hc.1 hc.2 Relation.ReflTransGen.refl
      rcases hv with hv | hv
      · have h0 : l = 0 := index_inj hQnd hl (by omega) (hv.trans hQ0.symm)
        subst h0
        exact hwp (by simp)
      · have h0 : l = Q.length - 1 := index_inj hQnd hl (by omega) (hv.trans hQL.symm)
        apply hwn
        rw [h0, Nat.sub_add_cancel (by omega), hQLω]
    refine ⟨fun hwQ => ?_, hwω⟩
    obtain ⟨i, hi, rfl⟩ := exists_index_of_mem (ω := ω) hwQ
    have hil : i ≠ l := by
      rintro rfl
      exact G.adj_irrefl _ hwadj
    rcases Nat.lt_or_gt_of_ne hil with hlt | hgt
    · have hi2 : i + 2 ≤ l := by
        by_contra h
        have h1 : i + 1 = l := by omega
        apply hwp
        rw [getD_cons_pos (by omega), ← h1, Nat.add_sub_cancel]
      refine hshort [] i l hlt hl ?_ (by simp) List.nodup_nil (Or.inr hi2) (Or.inr ?_)
      · exact splice_isPathFT G hQ hlt hl (by simp) List.nodup_nil
          (by simpa using (G.adj_symm hwadj))
      · simpa using hw
    · have hl2 : l + 2 ≤ i := by
        by_contra h
        have h1 : l + 1 = i := by omega
        exact hwn (by rw [h1])
      refine hshort [] l i hgt hi ?_ (by simp) List.nodup_nil (Or.inr hl2) (Or.inl ?_)
      · exact splice_isPathFT G hQ hgt hi (by simp) List.nodup_nil (by simpa using hwadj)
      · simpa using hw
  have hsR : ∀ {x y}, G.ReachIn {z | z ∈ G.verts ∧ z ≠ ω ∧ z ∉ Q} x y → (s x ↔ s y) :=
    fun h => hs.iff_of_reachIn (fun z hz => ⟨(memAvoid.1 hz).2.2, (memAvoid.1 hz).2.1⟩) h
  -- 朝面一侧的分支只接 `Q` 的一个点
  have hM2 : ∀ y y' l l', y ∈ inSet G ω Q s → y' ∈ inSet G ω Q s → l < Q.length →
      l' < Q.length → G.adj y (Q.getD l ω) → G.adj y' (Q.getD l' ω) →
      G.ReachIn {z | z ∈ G.verts ∧ z ≠ ω ∧ z ∉ Q} y y' → l = l' := by
    have key : ∀ y y' l l', y ∈ inSet G ω Q s → y' ∈ inSet G ω Q s → l < l' →
        l' < Q.length → G.adj y (Q.getD l ω) → G.adj y' (Q.getD l' ω) →
        G.ReachIn {z | z ∈ G.verts ∧ z ≠ ω ∧ z ∉ Q} y y' → False := by
      intro y y' l l' hy hy' hll' hl' hya hya' hr
      obtain ⟨hyv, hyω, hyQ, hys⟩ := (mem_inSet G ω).1 hy
      obtain ⟨P, hP, hPA⟩ := G.exists_isPathFT_of_reachIn hr hyv (memAvoid.2 ⟨hyv, hyω, hyQ⟩)
      have hPz : ∀ z ∈ P, z ∈ G.verts ∧ z ≠ ω ∧ z ∉ Q ∧ ¬ s z := by
        intro z hz
        obtain ⟨hzv, hzω, hzQ⟩ := memAvoid.1 (hPA z hz)
        refine ⟨hzv, hzω, hzQ, fun hsz => hys ?_⟩
        obtain ⟨l₁, l₂, hPeq, hpre, -⟩ := hP.exists_split hz
        have hsub : ∀ u ∈ l₁ ++ [z], u ∈ P := by
          intro u hu
          rw [hPeq]
          simp only [List.mem_append, List.mem_singleton, List.mem_cons] at hu ⊢
          tauto
        have hr' : G.ReachIn {z | z ∈ G.verts ∧ z ≠ ω ∧ z ∉ Q} y z :=
          hpre.reachIn (fun u hu => hPA u (hsub u hu))
        exact (hsR hr').2 hsz
      have hl : l < Q.length := by omega
      have hQl'P : Q.getD l' ω ∉ P := fun h => (hPz _ h).2.2.1 (getD_mem hl')
      have hQlP : Q.getD l ω ∉ P := fun h => (hPz _ h).2.2.1 (getD_mem hl)
      have hP1 : G.IsPathFT (Q.getD l ω :: P) (Q.getD l ω) y' := hP.cons (G.adj_symm hya) hQlP
      have hll'ne : Q.getD l' ω ≠ Q.getD l ω := fun h => by
        have := index_inj hQnd hl' hl h
        omega
      have hP2 : G.IsPathFT ((Q.getD l ω :: P) ++ [Q.getD l' ω]) (Q.getD l ω) (Q.getD l' ω) :=
        hP1.concat hya' (by
          intro h
          rcases List.mem_cons.1 h with h | h
          · exact hll'ne h
          · exact hQl'P h)
      have hch : ((Q.getD l ω) :: (P ++ [Q.getD l' ω])).IsChain G.adj := by
        have := hP2.isPath.isChain
        rwa [List.cons_append] at this
      have hPne : P ≠ [] := hP.isPath.ne_nil
      have hhead : (P ++ [Q.getD l' ω]).getD 0 ω = y := by
        obtain ⟨p0, ps, rfl⟩ := List.exists_cons_of_ne_nil hPne
        have h := hP.2.1
        simp only [List.head?_cons, Option.some.injEq] at h
        simp [h]
      refine hshort P l l' hll' hl' (splice_isPathFT G hQ hll' hl'
        (fun z hz => ⟨(hPz z hz).1, (hPz z hz).2.2.1⟩) hP.isPath.nodup hch) hPz hP.isPath.nodup
        (Or.inl hPne) (Or.inl ?_)
      rw [hhead]
      exact hs.inArc_of_not hQ hQω hωa hωb hab (tri_index hl) (G.adj_symm hya) hyQ hyω hys
    intro y y' l l' hy hy' hl hl' hya hya' hr
    rcases Nat.lt_trichotomy l l' with h | h | h
    · exact (key y y' l l' hy hy' h hl' hya hya' hr).elim
    · exact h
    · exact (key y' y l' l hy' hy h hl hya' hya (G.reachIn_symm hr)).elim
  -- 内部在避开 `Q` 的可达下封闭；内部点的邻点在内部或在 `Q` 上
  have hPdR : ∀ x ∈ inSet G ω Q s, ∀ y, G.ReachIn {z | z ∈ G.verts ∧ z ≠ ω ∧ z ∉ Q} x y →
      y ∈ inSet G ω Q s := by
    intro x hx y hr
    obtain ⟨-, -, -, hxs⟩ := (mem_inSet G ω).1 hx
    by_cases hxy : x = y
    · rw [← hxy]; exact hx
    obtain ⟨hyA, -⟩ := G.reachIn_mem_right hr hxy
    obtain ⟨hyv, hyω, hyQ⟩ := memAvoid.1 hyA
    exact (mem_inSet G ω).2 ⟨hyv, hyω, hyQ, fun h => hxs ((hsR hr).2 h)⟩
  have hnbr : ∀ y ∈ inSet G ω Q s, ∀ z, G.adj y z → z ∈ inSet G ω Q s ∨ z ∈ Q := by
    intro y hy z hz
    obtain ⟨-, hyω, hyQ, hys⟩ := (mem_inSet G ω).1 hy
    by_cases hzQ : z ∈ Q
    · exact Or.inr hzQ
    by_cases hzω : z = ω
    · rw [hzω] at hz
      exact (hys (hs.omega_nbr hωa hωb hab hrot haQ hbQ (G.adj_symm hz) hyQ)).elim
    left
    exact (mem_inSet G ω).2 ⟨G.adj_mem' hz, hzω, hzQ,
      fun h => hys ((hs.adj_iff y z hz hyQ hyω hzQ hzω).2 h)⟩
  -- 根
  have hroot : ∀ x ∈ inSet G ω Q s, ∃ r ∈ Q, ∀ y,
      G.ReachIn {z | z ∈ G.verts ∧ z ≠ ω ∧ z ∉ Q} x y →
      y ∈ inSet G ω Q s ∧ ∀ z, G.adj y z → z ∈ inSet G ω Q s ∨ z = r := by
    intro x hx
    by_cases h : ∃ y z, G.ReachIn {z | z ∈ G.verts ∧ z ≠ ω ∧ z ∉ Q} x y ∧ G.adj y z ∧ z ∈ Q
    · obtain ⟨y0, r, hy0, hr, hrQ⟩ := h
      refine ⟨r, hrQ, fun y hy => ⟨hPdR x hx y hy, fun z hz => ?_⟩⟩
      rcases hnbr y (hPdR x hx y hy) z hz with h | hzQ
      · exact Or.inl h
      · right
        obtain ⟨l, hl, rfl⟩ := exists_index_of_mem (ω := ω) hzQ
        obtain ⟨l', hl', rfl⟩ := exists_index_of_mem (ω := ω) hrQ
        have := hM2 y y0 l l' (hPdR x hx y hy) (hPdR x hx y0 hy0) hl hl' hz hr
          (G.reachIn_trans (G.reachIn_symm hy) hy0)
        rw [this]
    · refine ⟨a, haQ, fun y hy => ⟨hPdR x hx y hy, fun z hz => ?_⟩⟩
      rcases hnbr y (hPdR x hx y hy) z hz with h' | hzQ
      · exact Or.inl h'
      · exact (h ⟨y, z, hy, hz, hzQ⟩).elim
  -- 朝面的弧中的邻点都在内部
  have hmarc : ∀ l < Q.length, ∀ w,
      G.InArc (Q.getD l ω) (Q.getD (l + 1) ω) ((ω :: Q).getD l ω) w →
      w ∈ inSet G ω Q s ∧ G.adj (Q.getD l ω) w := by
    intro l hl w hw
    obtain ⟨hvp, hvn, hpn, hvω, hp, hn⟩ := htri l hl
    have hwadj := inArc_adj hvn hw
    obtain ⟨hwQ, hwω⟩ := hM1 l hl w hw
    exact ⟨(mem_inSet G ω).2 ⟨G.adj_mem' hwadj, hwω, hwQ,
      (hs.arc _ _ _ (tri_index hl) w hwadj hwQ hwω).2 hw⟩, hwadj⟩
  -- 删去内部后的旋转
  have hK : ∀ u v, (delSub G (inSet G ω Q s)).K u v ↔
      (G.adj u v ∧ u ∈ G.verts \ inSet G ω Q s ∧ v ∈ G.verts \ inSet G ω Q s) :=
    fun _ _ => Iff.rfl
  have hnotPd : ∀ z, (z = ω ∨ z ∈ Q) → z ∈ G.verts \ inSet G ω Q s := by
    intro z hz
    rcases hz with hz | hz
    · rw [hz]
      exact Finset.mem_sdiff.2 ⟨hωv, fun h => ((mem_inSet G ω).1 h).2.1 rfl⟩
    · exact Finset.mem_sdiff.2 ⟨hQ.mem_verts hz, fun h => ((mem_inSet G ω).1 h).2.2.1 hz⟩
  set G' := G.restrict (delSub G (inSet G ω Q s)) with hG'
  have hrotQ : ∀ l < Q.length, G'.rot (Q.getD l ω) (Q.getD (l + 1) ω) = (ω :: Q).getD l ω := by
    intro l hl
    obtain ⟨hvp, hvn, hpn, hvω, hp, hn⟩ := htri l hl
    show G.subRot (delSub G (inSet G ω Q s)).K _ _ = _
    refine subRot_eq_of_arc G _ hvn hvp hpn.symm
      ((hK _ _).2 ⟨hvp, hnotPd _ (Or.inr (getD_mem hl)), hnotPd _ hp⟩) ?_
    intro w hw hKw
    exact (Finset.mem_sdiff.1 ((hK _ _).1 hKw).2.2).2 (hmarc l hl w hw).1
  have hrotω : G'.rot ω a = b := by
    show G.subRot (delSub G (inSet G ω Q s)).K ω a = b
    have hKb : (delSub G (inSet G ω Q s)).K ω (G.rot ω a) := by
      rw [hrot]
      exact (hK _ _).2 ⟨hωb, hnotPd ω (Or.inl rfl), hnotPd b (Or.inr hbQ)⟩
    rw [subRot_eq_rot G _ hKb, hrot]
  have hds : ∀ k, k < Q.length → G'.dartSeq a ω (k + 1) =
      ((if k = 0 then ω else Q.getD (Q.length - k) ω), Q.getD (Q.length - 1 - k) ω) := by
    intro k
    induction k with
    | zero =>
      intro _
      show (ω, G'.rot ω a) = _
      rw [hrotω, if_pos rfl, Nat.sub_zero, hQL]
    | succ k ih =>
      intro hk
      have ih' := ih (by omega)
      show ((G'.dartSeq a ω (k + 1)).2,
        G'.rot (G'.dartSeq a ω (k + 1)).2 (G'.dartSeq a ω (k + 1)).1) = _
      rw [ih']
      dsimp only
      have hj : Q.length - 1 - k < Q.length := by omega
      have hnx : (if k = 0 then ω else Q.getD (Q.length - k) ω) =
          Q.getD (Q.length - 1 - k + 1) ω := by
        split_ifs with h0
        · subst h0
          rw [show Q.length - 1 - 0 + 1 = Q.length by omega, hQLω]
        · rw [show Q.length - 1 - k + 1 = Q.length - k by omega]
      rw [hnx, hrotQ _ hj, getD_cons_pos (by omega), if_neg (Nat.succ_ne_zero k)]
      refine Prod.ext ?_ ?_
      · show Q.getD (Q.length - 1 - k) ω = Q.getD (Q.length - (k + 1)) ω
        congr 1
        omega
      · show Q.getD (Q.length - 1 - k - 1) ω = Q.getD (Q.length - 1 - (k + 1)) ω
        congr 1
  have hfac1 : ∀ k < Q.length, G'.faceSeq a ω (k + 2) = Q.reverse.getD k ω := by
    intro k hk
    show (G'.dartSeq a ω (k + 1)).2 = _
    rw [hds k hk, getD_reverse_eq hk]
  have hfac2 : G'.dartSeq a ω (Q.length + 1) = (a, ω) := by
    obtain ⟨L', hL'⟩ : ∃ L', Q.length = L' + 1 := ⟨Q.length - 1, by omega⟩
    have h := hds L' (by omega)
    rw [hL']
    show ((G'.dartSeq a ω (L' + 1)).2,
      G'.rot (G'.dartSeq a ω (L' + 1)).2 (G'.dartSeq a ω (L' + 1)).1) = (a, ω)
    rw [h, if_neg (by omega)]
    dsimp only
    rw [show Q.length - 1 - L' = 0 by omega, show Q.length - L' = 0 + 1 by omega,
      hrotQ 0 (by omega), hQ0]
    simp
  -- `Q` 上的点都在半边 `(a, ω)` 所在的面上
  have hface_dart : ∀ d, d < Q.length →
      G.DartOnFace a ω (Q.getD (Q.length - 1 - d + 1) ω) (Q.getD (Q.length - 1 - d) ω) := by
    intro d
    induction d with
    | zero =>
      intro _
      refine ⟨1, ?_⟩
      show (ω, G.rot ω a) = _
      rw [hrot, Nat.sub_zero, Nat.sub_add_cancel (by omega), hQLω, hQL]
    | succ d ih =>
      intro hd
      have ih' := ih (by omega)
      have hjL : Q.length - 1 - d < Q.length := by omega
      have hexc : G.DartOnFace (Q.getD (Q.length - 1 - d + 1) ω) (Q.getD (Q.length - 1 - d) ω)
          (Q.getD (Q.length - 1 - d) ω) ((ω :: Q).getD (Q.length - 1 - d) ω) := by
        obtain ⟨hvp, hvn, hpn, hvω, hp, hn⟩ := htri _ hjL
        let S : Set V := {y | y ∈ inSet G ω Q s ∧ ∃ y',
          G.ReachIn {z | z ∈ G.verts ∧ z ≠ ω ∧ z ∉ Q} y y' ∧
            G.adj y' (Q.getD (Q.length - 1 - d) ω)}
        have hSmem : ∀ y, y ∈ S ↔ (y ∈ inSet G ω Q s ∧ ∃ y',
            G.ReachIn {z | z ∈ G.verts ∧ z ≠ ω ∧ z ∉ Q} y y' ∧
              G.adj y' (Q.getD (Q.length - 1 - d) ω)) := fun _ => Iff.rfl
        have hnotS : ∀ z, (z = ω ∨ z ∈ Q) → z ∉ S := by
          intro z hz hzS
          have := (mem_inSet G ω).1 ((hSmem z).1 hzS).1
          rcases hz with hz | hz
          · exact this.2.1 hz
          · exact this.2.2.1 hz
        have harcS : ∀ w, G.InArc (Q.getD (Q.length - 1 - d) ω)
            (Q.getD (Q.length - 1 - d + 1) ω) ((ω :: Q).getD (Q.length - 1 - d) ω) w → w ∈ S := by
          intro w hw
          obtain ⟨hwPd, hwadj⟩ := hmarc _ hjL w hw
          exact (hSmem w).2 ⟨hwPd, w, Relation.ReflTransGen.refl, G.adj_symm hwadj⟩
        refine excursion G S (G.adj_symm hvn) (hnotS _ hn) (hnotS _ (Or.inr (getD_mem hjL))) ?_ ?_
        · intro y hy z hz
          obtain ⟨hyPd, y', hyy', hy'v⟩ := (hSmem y).1 hy
          rcases hnbr y hyPd z hz with hzPd | hzQ
          · left
            refine (hSmem z).2 ⟨hzPd, y', ?_, hy'v⟩
            obtain ⟨hzv, hzω, hzQ, -⟩ := (mem_inSet G ω).1 hzPd
            obtain ⟨hyv, hyω, hyQ, -⟩ := (mem_inSet G ω).1 hyPd
            exact G.reachIn_trans (Relation.ReflTransGen.single
              ⟨G.adj_symm hz, memAvoid.2 ⟨hzv, hzω, hzQ⟩, memAvoid.2 ⟨hyv, hyω, hyQ⟩⟩) hyy'
          · right
            obtain ⟨l, hl, rfl⟩ := exists_index_of_mem (ω := ω) hzQ
            have := hM2 y y' l _ hyPd (hPdR y hyPd y' hyy') hl hjL hz hy'v hyy'
            rw [this]
        · intro x hx
          rcases hx with rfl | ⟨hxS, hvx⟩
          · rcases rot_inArc_first hvn hvp hpn.symm with h | h
            · exact Or.inr h
            · exact Or.inl (harcS _ h)
          · obtain ⟨hxPd, -⟩ := (hSmem x).1 hxS
            obtain ⟨-, hxω, hxQ, hxs⟩ := (mem_inSet G ω).1 hxPd
            have hxarc := hs.inArc_of_not hQ hQω hωa hωb hab (tri_index hjL) hvx hxQ hxω hxs
            rcases rot_inArc_succ hvn hvp hpn.symm hxarc with h | h
            · exact Or.inr h
            · exact Or.inl (harcS _ h)
      have h2 := G.dartOnFace_trans ih' hexc
      rw [getD_cons_pos (by omega)] at h2
      rw [show Q.length - 1 - (d + 1) + 1 = Q.length - 1 - d by omega,
        show Q.length - 1 - (d + 1) = Q.length - 1 - d - 1 by omega]
      exact h2
  have hface1 : ∀ x ∈ Q, G.OnFace a ω x := by
    intro x hx
    obtain ⟨j, hj, rfl⟩ := exists_index_of_mem (ω := ω) hx
    obtain ⟨n, hn⟩ := hface_dart (Q.length - 1 - j) (by omega)
    rw [show Q.length - 1 - (Q.length - 1 - j) = j by omega] at hn
    refine ⟨n + 1, ?_⟩
    show (G.dartSeq a ω n).2 = _
    rw [hn]
  have hface2 : ∀ x, G.OnFace a ω x → x ≠ ω → x ∈ Q ∨ x ∈ inSet G ω Q s := by
    intro x hx hxω
    by_cases hxQ : x ∈ Q
    · exact Or.inl hxQ
    right
    obtain ⟨n, hn⟩ := hx
    have hxv : x ∈ G.verts := by
      have := G.dartSeq_adj (G.adj_symm hωa) n
      rw [← hn]
      exact G.adj_mem this
    exact (mem_inSet G ω).2 ⟨hxv, hxω, hxQ, hs.face x ⟨n, hn⟩ hxQ hxω⟩
  refine ⟨Q, inSet G ω Q s, hQ, hQω, ?_, ?_, ?_, hroot, hface1, hface2, hfac1, hfac2⟩
  · intro x hx
    rcases hx with hx | hx
    · exact hQW x hx
    · exact inSet_far hrot hωa hωb hab hWt hQ hQW hs hx
  · intro x hx
    obtain ⟨h1, h2, h3, -⟩ := (mem_inSet G ω).1 hx
    exact ⟨h1, h2, h3⟩
  · intro w hw hwPd
    obtain ⟨-, -, hwQ, hws⟩ := (mem_inSet G ω).1 hwPd
    exact hws (hs.omega_nbr hωa hωb hab hrot haQ hbQ hw hwQ)

end OuterP

end GNW
