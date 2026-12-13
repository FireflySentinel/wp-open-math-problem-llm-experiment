module

public import GNW.DiscL2Main

@[expose] public section

/-!
# 引理 2 的组装（PROOF.md 2.4）

原盘端点 `p_1, …, p_k, q_k, …, q_1 = t 0, …, t (2k-1)`（`k = j + 2`）。去掉游离分支（`reduceFree`），
再把端点旋转 `j + 4` 位（`K.t x = D.t (x + j + 4)`），折返配对变成第 `j` 层的平行配对 `parP j`，
直连见证给出辅助路族（最后一条截成紧前缀）。用 `l2final_all`，再转回原编号。
-/

open Classical

namespace GNW

namespace PDisc

variable {V : Type*}

/-- 在第一次满足 `p` 的位置切开。 -/
lemma l2_first_split (p : V → Prop) : ∀ (l : List V), (∃ x ∈ l, p x) →
    ∃ l1 a l2, l = l1 ++ a :: l2 ∧ p a ∧ ∀ x ∈ l1, ¬ p x
  | [], h => by simp at h
  | b :: t, h => by
    by_cases hb : p b
    · exact ⟨[], b, t, rfl, hb, by simp⟩
    · obtain ⟨x, hx, hpx⟩ := h
      rcases List.mem_cons.1 hx with rfl | hx
      · exact absurd hpx hb
      · obtain ⟨l1, a, l2, rfl, ha, h1⟩ := l2_first_split p t ⟨x, hx, hpx⟩
        refine ⟨b :: l1, a, l2, rfl, ha, ?_⟩
        intro y hy
        rcases List.mem_cons.1 hy with rfl | hy
        · exact hb
        · exact h1 y hy

/-- 紧前缀：路的终点在 `S` 中，则取到第一个落在 `S` 中的点为止的前缀。 -/
lemma exists_tight_prefix {G : PGraph V} {l : List V} {x y : V} (hl : G.IsPathFT l x y)
    (S : Set V) (hy : y ∈ S) :
    ∃ l' z, l' <+: l ∧ G.IsPathFT l' x z ∧ z ∈ S ∧ ∀ w ∈ l', w ∈ S → w = z := by
  obtain ⟨l1, a, l2, hsplit, ha, h1⟩ := l2_first_split (· ∈ S) l ⟨y, hl.last_mem, hy⟩
  subst hsplit
  refine ⟨l1 ++ [a], a, ⟨l2, by simp⟩, hl.split.1, ha, ?_⟩
  intro w hw hwS
  rcases List.mem_append.1 hw with hw | hw
  · exact absurd hwS (h1 w hw)
  · exact List.mem_singleton.1 hw

section reduceFree

variable {n : ℕ} (D : PDisc V n)

/-- 与某个端点在避开 `ω` 的盘图中相连的点，加上 `ω`。 -/
noncomputable def freeW : Finset V :=
  insert D.ω (D.Γ.verts.filter fun x => x ≠ D.ω ∧ ∃ i, D.ReachOff ∅ (D.t i) x)

lemma freeW_sub : D.freeW ⊆ D.Γ.verts := by
  intro x hx
  rcases Finset.mem_insert.1 hx with rfl | hx
  · exact D.ω_mem
  · exact (Finset.mem_filter.1 hx).1

lemma t_ne_ω' (i : Fin n) : D.t i ≠ D.ω := fun h => D.Γ.adj_ne (D.t_adj i) h.symm

lemma freeW_t (i : Fin n) : D.t i ∈ D.freeW ↔ (i : ℕ) < n := by
  refine ⟨fun _ => i.isLt, fun _ => Finset.mem_insert_of_mem (Finset.mem_filter.2
    ⟨D.Γ.adj_mem' (D.t_adj i), D.t_ne_ω' i, i, Relation.ReflTransGen.refl⟩)⟩

/-- 能从端点避开 `ω` 走到的点都在 `freeW` 中。 -/
lemma mem_freeW_of_reach {i : Fin n} {x : V} (h : D.ReachOff ∅ (D.t i) x) : x ∈ D.freeW := by
  by_cases hx : D.t i = x
  · rw [← hx]; exact (D.freeW_t i).2 i.isLt
  · obtain ⟨h1, -⟩ := D.Γ.reachIn_mem_right h hx
    exact Finset.mem_insert_of_mem (Finset.mem_filter.2 ⟨h1.1, h1.2.1, i, h⟩)

/-- `freeW` 里的点（非 `ω`）在 `freeW \ {ω}` 内连到一个端点。 -/
lemma freeW_hcon : ∀ x ∈ D.freeW, x ≠ D.ω → ∃ i : Fin n, (i : ℕ) < n ∧
    D.Γ.ReachIn {z | z ∈ D.freeW ∧ z ≠ D.ω} (D.t i) x := by
  intro x hx hxω
  rcases Finset.mem_insert.1 hx with h | h
  · exact absurd h hxω
  obtain ⟨-, -, i, hr⟩ := Finset.mem_filter.1 h
  refine ⟨i, i.isLt, ?_⟩
  have key : ∀ y, D.ReachOff ∅ (D.t i) y → D.Γ.ReachIn {z | z ∈ D.freeW ∧ z ≠ D.ω} (D.t i) y := by
    intro y hy
    unfold ReachOff PGraph.ReachIn at hy
    induction hy with
    | refl => exact Relation.ReflTransGen.refl
    | @tail b c hb hbc ih =>
      refine Relation.ReflTransGen.tail ih ⟨hbc.1, ⟨D.mem_freeW_of_reach hb, hbc.2.1.2.1⟩,
        ⟨D.mem_freeW_of_reach (Relation.ReflTransGen.tail hb hbc), hbc.2.2.2.1⟩⟩
  exact key x hr

/-- 不在 `freeW` 中的点的邻点也不在（除非是 `ω`，而那时它是端点）。 -/
lemma freeW_closed {x y : V} (hx : x ∈ D.freeW) (hxω : x ≠ D.ω) (hxy : D.Γ.adj x y)
    (hyω : y ≠ D.ω) : y ∈ D.freeW := by
  rcases Finset.mem_insert.1 hx with h | h
  · exact absurd h hxω
  obtain ⟨-, -, i, hr⟩ := Finset.mem_filter.1 h
  exact D.mem_freeW_of_reach (Relation.ReflTransGen.tail hr
    ⟨hxy, (D.Γ.reachIn_mem_of_mem hr ⟨D.Γ.adj_mem' (D.t_adj i), D.t_ne_ω' i, by simp⟩),
      ⟨D.Γ.adj_mem' hxy, hyω, by simp⟩⟩)

/-- 去掉游离分支后的盘。 -/
noncomputable def freeSub (hn : 0 < n) : PDisc V n :=
  D.sub D.freeW D.freeW_sub (Finset.mem_insert_self _ _) hn le_rfl D.freeW_t

/-- 从 `freeW` 中的点（非 `ω`）避开 `ω` 走到的点仍在 `freeW` 中。 -/
lemma freeW_reach {A : Set V} (hA : ∀ z ∈ A, z ≠ D.ω) {x y : V} (hx : x ∈ D.freeW)
    (hxω : x ≠ D.ω) (h : D.Γ.ReachIn A x y) : y ∈ D.freeW := by
  have key : y ∈ D.freeW ∧ y ≠ D.ω := by
    unfold PGraph.ReachIn at h
    induction h with
    | refl => exact ⟨hx, hxω⟩
    | @tail b c _ hbc ih =>
      exact ⟨D.freeW_closed ih.1 ih.2 hbc.1 (hA c hbc.2.2), hA c hbc.2.2⟩
  exact key.1

/-- 分支与附着点：在 `freeW` 中的点，子盘与原盘一样；不在的点没有附着点。 -/
lemma free_att (hn : 0 < n) {S : Finset V} (hSW : S ⊆ D.freeW) (hωS : D.ω ∈ S) {u : V}
    (hu : u ∈ D.Γ.verts \ S) :
    (u ∈ D.freeW ∧ (D.freeSub hn).Γ.comp S u = D.Γ.comp S u ∧
      (D.freeSub hn).Γ.att S u = D.Γ.att S u) ∨ (u ∉ D.freeW ∧ D.Γ.att S u = ∅) := by
  have hind : (D.freeSub hn).Γ.InducedIn D.Γ :=
    sub_inducedIn D D.freeW D.freeW_sub (Finset.mem_insert_self _ _) hn le_rfl D.freeW_t
  have hA : ∀ z ∈ (↑(D.Γ.verts \ S) : Set V), z ≠ D.ω := fun z hz h =>
    (Finset.mem_sdiff.1 hz).2 (h ▸ hωS)
  have huω : u ≠ D.ω := hA u hu
  by_cases huW : u ∈ D.freeW
  · left
    have hcomp : ∀ w ∈ D.Γ.comp S u, w ∈ (D.freeSub hn).Γ.verts := fun w hw =>
      D.freeW_reach hA huW huω (D.Γ.mem_comp.1 hw).2
    obtain ⟨h1, h2⟩ := hind.comp_att_eq huW hcomp
    refine ⟨huW, h1, ?_⟩
    rw [h2]
    apply Finset.filter_true_of_mem
    intro p hp
    exact hSW (D.Γ.att_subset S u hp)
  · right
    refine ⟨huW, ?_⟩
    ext p
    simp only [Finset.notMem_empty, iff_false]
    intro hp
    obtain ⟨hpS, w, hw, hwp⟩ := D.Γ.mem_att.1 hp
    have hwW : w ∉ D.freeW := by
      intro hwW
      have hwω : w ≠ D.ω := hA w (D.Γ.comp_subset S u hw)
      exact huW (D.freeW_reach hA hwW hwω (D.Γ.reachIn_symm (D.Γ.mem_comp.1 hw).2))
    by_cases hpω : p = D.ω
    · subst hpω
      obtain ⟨i, hi⟩ := D.t_all w (D.Γ.adj_symm hwp)
      exact hwW (hi ▸ (D.freeW_t i).2 i.isLt)
    · exact hwW (D.freeW_closed (hSW hpS) hpω (D.Γ.adj_symm hwp)
        (hA w (D.Γ.comp_subset S u hw)))

end reduceFree

/-- 去掉游离分支：只保留在避开 `ω` 的盘图中连到某个端点的点。接线可以来回搬，Tutte 与受控保持。 -/
theorem reduceFree {n : ℕ} (hn : 0 < n) (D : PDisc V n) :
    ∃ D' : PDisc V n, D'.NoFree ∧ D'.Γ.InducedIn D.Γ ∧ D'.ω = D.ω ∧ (∀ i, D'.t i = D.t i) ∧
      (∀ {π : Pairing n} (L : D.Linkage π), ∃ L' : D'.Linkage π, ∀ i, L'.path i = L.path i) ∧
      (∀ {π : Pairing n} (L' : D'.Linkage π), ∃ L : D.Linkage π, (∀ i, L.path i = L'.path i) ∧
        (L'.IsTutte → L.IsTutte) ∧ (∀ c, L'.Ctrl c → L.Ctrl c)) := by
  have hind : (D.freeSub hn).Γ.InducedIn D.Γ :=
    sub_inducedIn D D.freeW D.freeW_sub (Finset.mem_insert_self _ _) hn le_rfl D.freeW_t
  have hω : (D.freeSub hn).ω = D.ω := rfl
  have ht : ∀ i, (D.freeSub hn).t i = D.t i := fun i => congrArg D.t (Fin.ext rfl)
  refine ⟨D.freeSub hn, ?_, hind, hω, ht, ?_, ?_⟩
  · -- 没有游离分支
    intro x hx hxω
    obtain ⟨i, -, hr⟩ := D.freeW_hcon x hx hxω
    refine ⟨i, ?_⟩
    show (D.freeSub hn).Γ.ReachIn _ ((D.freeSub hn).t i) x
    rw [ht i]
    have key : ∀ y, D.Γ.ReachIn {z | z ∈ D.freeW ∧ z ≠ D.ω} (D.t i) y →
        (D.freeSub hn).Γ.ReachIn {z | z ∈ (D.freeSub hn).Γ.verts ∧ z ≠ (D.freeSub hn).ω ∧
          z ∉ (∅ : Set V)} (D.t i) y := by
      intro y hy
      unfold PGraph.ReachIn at hy
      induction hy with
      | refl => exact Relation.ReflTransGen.refl
      | @tail b c _ hbc ih =>
        exact Relation.ReflTransGen.tail ih ⟨⟨hbc.1, hbc.2.1.1, hbc.2.2.1⟩,
          ⟨hbc.2.1.1, hbc.2.1.2, by simp⟩, ⟨hbc.2.2.1, hbc.2.2.2, by simp⟩⟩
    exact key x hr
  · intro π L
    refine ⟨L.restrictTo (D₁ := D.freeSub hn) hω ht hind ?_, fun i => rfl⟩
    intro i x hx
    show x ∈ D.freeW
    have hp := L.isPath i
    obtain ⟨l1, l2, hsplit, h1, -⟩ := hp.exists_split hx
    refine D.mem_freeW_of_reach (i := i) ?_
    refine h1.reachIn ?_
    intro z hz
    have hz' : z ∈ L.path i := by
      rw [hsplit]
      rcases List.mem_append.1 hz with h | h
      · exact List.mem_append_left _ h
      · rw [List.mem_singleton.1 h]; exact List.mem_append_right _ (by simp)
    exact ⟨hp.mem_verts hz', fun h => L.avoid i (h ▸ hz'), by simp⟩
  · intro π L'
    have hS : (L'.transfer hω ht hind).S = L'.S := L'.transfer_S hω ht hind
    have hSW : L'.S ⊆ D.freeW := fun x hx => L'.S_verts hx
    have hωS : D.ω ∈ L'.S := L'.ω_mem_S
    refine ⟨L'.transfer hω ht hind, fun i => rfl, ?_, ?_⟩
    · intro hT u hu
      rw [hS] at hu ⊢
      rcases D.free_att hn hSW hωS hu with ⟨huW, -, ha⟩ | ⟨-, ha⟩
      · rw [← ha]
        exact hT u (Finset.mem_sdiff.2 ⟨huW, (Finset.mem_sdiff.1 hu).2⟩)
      · rw [ha]; simp
    · intro c hC u hu hex
      rw [hS] at hu hex ⊢
      rcases D.free_att hn hSW hωS hu with ⟨huW, hc, ha⟩ | ⟨-, ha⟩
      · rw [← ha]
        obtain ⟨w, hw, hwc⟩ := hex
        rw [← hc] at hw
        have hwW : w ∈ D.freeW := (D.freeSub hn).Γ.mem_verts_of_mem_comp hw
        have hwc' : w ∈ (D.freeSub hn).seg c := by
          rcases Nat.lt_or_ge ((c : ℕ) + 1) n with h | h
          · have := D.sub_seg_lt D.freeW D.freeW_sub (Finset.mem_insert_self _ _) hn le_rfl
              D.freeW_t D.freeW_hcon hwW c h hwc
            exact this
          · have := D.sub_seg_ge D.freeW D.freeW_sub (Finset.mem_insert_self _ _) hn le_rfl
              D.freeW_t D.freeW_hcon hwW c h hwc
            have e : (⟨n - 1, by omega⟩ : Fin n) = c := Fin.ext (by have := c.isLt; simp; omega)
            rw [e] at this
            exact this
        exact hC u (Finset.mem_sdiff.2 ⟨huW, (Finset.mem_sdiff.1 hu).2⟩) ⟨w, hw, hwc'⟩
      · rw [ha]; simp

end PDisc

end GNW

namespace GNW

namespace PDisc

variable {V : Type*}

lemma mod_two_cases {a n : ℕ} (h : a < 2 * n) : a % n = if a < n then a else a - n := by
  split_ifs with h1
  · exact Nat.mod_eq_of_lt h1
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]

/-- 旋转量 `j + 4`（模 `2(j+2)`）。 -/
def rTop (j : ℕ) : Fin (2 * (j + 2)) := ⟨(j + 4) % (2 * (j + 2)), Nat.mod_lt _ (by omega)⟩

/-- 旋转置换。 -/
abbrev eTop (j : ℕ) : Equiv.Perm (Fin (2 * (j + 2))) := finRotate (2 * (j + 2)) ^ ((rTop j : ℕ))

lemma eTop_val (j : ℕ) (x : Fin (2 * (j + 2))) :
    (eTop j x : ℕ) = ((x : ℕ) + j + 4) % (2 * (j + 2)) := by
  rw [Pairing.val_rot]
  unfold rTop
  simp only
  rw [Nat.add_mod_mod, Nat.add_assoc]

lemma foldNat_val (k : ℕ) (hk : 2 ≤ k) (x : Fin (2 * k)) :
    ((Pairing.fold k hk).π x : ℕ) = foldNat k x := rfl

set_option maxHeartbeats 2000000 in
/-- 折返配对旋转 `j + 4` 位就是第 `j` 层的平行配对。 -/
lemma fold_rot (j : ℕ) (i : Fin (2 * (j + 2))) :
    eTop j ((parP j).π i) = (Pairing.fold (j + 2) (by omega)).π (eTop j i) := by
  apply Fin.ext
  rw [eTop_val, foldNat_val, eTop_val]
  have hi := i.isLt
  have hp := parP_val j i
  generalize hpv : (((parP j).π i : Fin (2 * j + 2 + 2)) : ℕ) = pv at hp
  rw [mod_two_cases (show (i : ℕ) + j + 4 < 2 * (2 * (j + 2)) by omega)]
  have hpvlt : pv < 2 * (j + 2) := by rw [← hpv]; exact ((parP j).π i).isLt
  rw [mod_two_cases (show pv + j + 4 < 2 * (2 * (j + 2)) by omega)]
  unfold foldNat
  split_ifs at hp ⊢ <;> first | contradiction | omega

lemma eTop_symm_eq (j : ℕ) {x y : Fin (2 * (j + 2))} (h : ((y : ℕ) + j + 4) % (2 * (j + 2)) = x) :
    (eTop j).symm x = y := by
  rw [Equiv.symm_apply_eq]; apply Fin.ext; rw [eTop_val]; exact h.symm

end PDisc

end GNW

namespace GNW

namespace PDisc

variable {V : Type*}

/-- **引理 2 的主体**（不含“没有共同露出”一条）。 -/
theorem lemma2_aux (j : ℕ) (D : PDisc V (2 * (j + 2))) (Ld : D.Linkage (Pairing.direct (j + 2)))
    (Lf : D.Linkage (Pairing.fold (j + 2) (by omega))) :
    ∃ L : D.Linkage (Pairing.fold (j + 2) (by omega)), L.IsTutte ∧
      L.Ctrl ⟨2 * (j + 2) - 1, by omega⟩ ∧ L.Ctrl ⟨j + 2 - 1, by omega⟩ := by
  obtain ⟨D', hfree', -, -, -, hdown, hup⟩ := reduceFree (n := 2 * (j + 2)) (by omega) D
  obtain ⟨Ld', -⟩ := hdown Ld
  obtain ⟨Lf', -⟩ := hdown Lf
  have hKfree : (D'.rotate (rTop j)).NoFree := noFree_rotate _ _ hfree'
  have hKt : ∀ x, (D'.rotate (rTop j)).t x = D'.t (eTop j x) := fun x => rfl
  let Lp : (D'.rotate (rTop j)).Linkage (parP j) :=
    Lf'.relabel (D₂ := D'.rotate (rTop j)) rfl rfl (eTop j) hKt (fold_rot j)
  -- 最后一条辅助路的紧前缀
  have hlast : D'.Γ.IsPathFT (Ld'.path ⟨j + 1, by omega⟩) (D'.t ⟨j + 1, by omega⟩)
      (D'.t ⟨j + 2, by omega⟩) := by
    have h := Ld'.isPath ⟨j + 1, by omega⟩
    have e : (Pairing.direct (j + 2)).π ⟨j + 1, by omega⟩ = ⟨j + 2, by omega⟩ :=
      Fin.ext (by rw [direct_val]; simp; omega)
    rw [e] at h; exact h
  have hKseg : (D'.rotate (rTop j)).seg ⟨2 * j + 2, by omega⟩ = D'.seg ⟨j + 2, by omega⟩ := by
    show D'.seg (eTop j ⟨2 * j + 2, by omega⟩) = _
    congr 1; apply Fin.ext; rw [eTop_val]
    rw [mod_two_cases (by simp; omega)]; simp; split_ifs <;> omega
  have hzseg0 : D'.t ⟨j + 2, by omega⟩ ∈ (D'.rotate (rTop j)).seg ⟨2 * j + 2, by omega⟩ := by
    rw [hKseg]; exact D'.t_mem_seg _
  obtain ⟨A'', z, hpre, hA''p, hzS, htS⟩ :=
    exists_tight_prefix hlast ((D'.rotate (rTop j)).seg ⟨2 * j + 2, by omega⟩) hzseg0
  let A : ℕ → List V := fun l => if l = j + 2 then A'' else
    if h : l - 1 < 2 * (j + 2) then Ld'.path ⟨l - 1, h⟩ else []
  have hsub : ∀ l (h1 : 1 ≤ l) (h2 : l ≤ j + 2), ∀ x ∈ A l, x ∈ Ld'.path ⟨l - 1, by omega⟩ := by
    intro l h1 h2 x hx
    by_cases hl : l = j + 2
    · subst hl
      simp only [A, ↓reduceIte] at hx
      exact hpre.subset hx
    · have hl' : l - 1 < 2 * (j + 2) := by omega
      simp only [A, hl, hl', ↓reduceIte, ↓reduceDIte] at hx
      exact hx
  have hA : AFam j (D'.rotate (rTop j)) A z := by
    refine ⟨?_, ?_, hzS, ?_, ?_, ?_⟩
    · intro l h1 h2
      have hl : l ≠ j + 2 := by omega
      have hl' : l - 1 < 2 * (j + 2) := by omega
      simp only [A, hl, hl', ↓reduceIte, ↓reduceDIte]
      have h := Ld'.isPath ⟨l - 1, hl'⟩
      have e1 : (D'.rotate (rTop j)).t ⟨aSrc j l, aSrc_lt h2⟩ = D'.t ⟨l - 1, hl'⟩ := by
        rw [hKt]; congr 1; apply Fin.ext; rw [eTop_val]
        unfold aSrc; simp only
        rw [mod_two_cases (by omega)]; split_ifs <;> omega
      have e2 : (D'.rotate (rTop j)).t ⟨aTgt j l, aTgt_lt j l⟩ =
          D'.t ((Pairing.direct (j + 2)).π ⟨l - 1, hl'⟩) := by
        rw [hKt]; congr 1; apply Fin.ext; rw [eTop_val, direct_val]
        unfold aTgt; simp only
        split_ifs with h3
        · rw [mod_two_cases (by omega)]; split_ifs <;> omega
        · rw [mod_two_cases (by omega)]; split_ifs <;> omega
      rw [e1, e2]; exact h
    · simp only [A, ↓reduceIte]
      have e : (D'.rotate (rTop j)).t ⟨2 * j + 1, by omega⟩ = D'.t ⟨j + 1, by omega⟩ := by
        rw [hKt]; congr 1; apply Fin.ext; rw [eTop_val]
        simp only
        rw [mod_two_cases (by omega)]; split_ifs <;> omega
      rw [e]; exact hA''p
    · intro x hx hxs
      simp only [A, ↓reduceIte] at hx
      exact htS x hx hxs
    · intro l h1 h2 hω
      exact Ld'.avoid ⟨l - 1, by omega⟩ (hsub l h1 h2 _ hω)
    · intro l l' h1 h2 h1' h2' hll'
      have hd := Ld'.disj ⟨l - 1, by omega⟩ ⟨l' - 1, by omega⟩
        (fun h => hll' (by have := congrArg Fin.val h; simp at this; omega))
        (fun h => by have := congrArg Fin.val h; rw [direct_val] at this; simp at this; omega)
      exact fun x hx1 hx2 => hd (hsub l h1 h2 x hx1) (hsub l' h1' h2' x hx2)
  obtain ⟨L, hLT, hLB, hLTT⟩ := l2final_all j (D'.rotate (rTop j)) hKfree Lp A z hA
  -- 转回原编号
  have ht'' : ∀ i, D'.t i = (D'.rotate (rTop j)).t ((eTop j).symm i) := by
    intro i; rw [hKt, Equiv.apply_symm_apply]
  have hP' : ∀ i, (eTop j).symm ((Pairing.fold (j + 2) (by omega)).π i) =
      (parP j).π ((eTop j).symm i) := by
    intro i; rw [Equiv.symm_apply_eq, fold_rot, Equiv.apply_symm_apply]
  let L' : D'.Linkage (Pairing.fold (j + 2) (by omega)) :=
    L.relabel (D₂ := D') rfl rfl (eTop j).symm ht'' hP'
  have hL'T : L'.IsTutte :=
    (Linkage.relabel_isTutte (D₂ := D') (P₂ := Pairing.fold (j + 2) (by omega)) L rfl rfl
      (eTop j).symm ht'' hP').2 hLT
  have hL'1 : L'.Ctrl ⟨2 * (j + 2) - 1, by omega⟩ := by
    refine (Linkage.relabel_ctrl (D₂ := D') (P₂ := Pairing.fold (j + 2) (by omega)) L rfl rfl
      (eTop j).symm ht'' hP' _).2 ?_
    rw [eTop_symm_eq j (y := tIdx j) (by
      unfold tIdx; split_ifs with hj
      · subst hj; rfl
      · simp only
        rw [mod_two_cases (by omega)]; split_ifs <;> omega)]
    exact hLTT
  have hL'2 : L'.Ctrl ⟨j + 2 - 1, by omega⟩ := by
    refine (Linkage.relabel_ctrl (D₂ := D') (P₂ := Pairing.fold (j + 2) (by omega)) L rfl rfl
      (eTop j).symm ht'' hP' _).2 ?_
    rw [eTop_symm_eq j (y := ⟨2 * j + 1, by omega⟩) (by
      simp only
      rw [mod_two_cases (by omega)]; split_ifs <;> omega)]
    exact hLB
  obtain ⟨L'', -, hT'', hC''⟩ := hup L'
  exact ⟨L'', hT'' hL'T, hC'' _ hL'1, hC'' _ hL'2⟩

end PDisc

end GNW
