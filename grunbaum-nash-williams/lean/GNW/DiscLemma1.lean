module

public import GNW.DiscLemma1Base
public import GNW.DiscLemma1Step
public import GNW.DiscLemma1Three

@[expose] public section

/-!
# 引理 1（PROOF.md 2.3）

配对不交叉、对偶树至多三个叶、有接线，则有同配对的 Tutte 接线，且每个叶区所对的盘边段受控。

证明：对端点数归纳。先去掉游离分支（`lemma1At_of_free`）。至多两个端点时直接取（一对端点时用 Ozeki 定理 2(I)，
`lemma1Free_le_two`）。否则若有可剥去的位置（`Pairing.Peelable`），旋转到末尾：相邻一对用 `peel` 剥叶归纳
（`lemma1_pairPeel_last`），略过点去掉后归纳（`lemma1_selfPeel_last`）。不可剥时配对全是短弦
（`Pairing.allShort_of_not_peelable`），用补边后的 Tutte 圈（`lemma1_three`）。
-/

open Classical

namespace GNW

namespace PDisc

variable {V : Type*}

private lemma succ_last {m : ℕ} : Pairing.succ (⟨m + 1, by omega⟩ : Fin (m + 2)) = ⟨0, by omega⟩ := by
  apply Fin.ext
  rw [Pairing.val_succ]
  simp

private lemma succ_last' {m : ℕ} : Pairing.succ (⟨m, by omega⟩ : Fin (m + 1)) = ⟨0, by omega⟩ := by
  apply Fin.ext
  rw [Pairing.val_succ]
  simp

/-- 旋转后第 `x` 个端点是原来的第 `i` 个。 -/
private lemma exists_rot {n : ℕ} (x i : Fin n) : ∃ k : Fin n, (finRotate n ^ (k : ℕ)) x = i := by
  have hn : 0 < n := Fin.pos x
  refine ⟨⟨(i.val + (n - x.val)) % n, Nat.mod_lt _ hn⟩, ?_⟩
  apply Fin.ext
  rw [Pairing.val_rot]
  simp only
  rw [Nat.add_mod_mod, ← Nat.add_assoc, Nat.add_comm x.val i.val, Nat.add_assoc,
    Nat.add_sub_cancel' x.isLt.le, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]

theorem lemma1_all : ∀ n, Lemma1At V n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  apply lemma1At_of_free
  intro D P hfree hnc hl L
  rcases Nat.lt_or_ge 2 n with hn | hn
  swap
  · exact lemma1Free_le_two hn D P hfree hnc hl L
  by_cases hp : ∃ i, P.Peelable i
  · obtain ⟨i, hi | hi⟩ := hp
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
      obtain ⟨k, hk⟩ := exists_rot (⟨m, by omega⟩ : Fin (m + 2)) i
      apply lemma1_rotate D P k
      have hpp : (P.rotate k).PairPeel ⟨m, by omega⟩ := by
        rw [Pairing.rotate_pairPeel, hk]; exact hi
      obtain ⟨hp1, hp2⟩ := hpp
      have e1 : Pairing.succ (⟨m, by omega⟩ : Fin (m + 2)) = ⟨m + 1, by omega⟩ :=
        Pairing.succ_mk (by omega)
      have e2 : Pairing.pred (⟨m, by omega⟩ : Fin (m + 2)) = ⟨m - 1, by omega⟩ :=
        Pairing.pred_mk (by omega) (by omega)
      rw [e1] at hp1
      rw [e2, e1, succ_last] at hp2
      exact lemma1_pairPeel_last (by omega) (ih m (by omega)) (D.rotate k) (P.rotate k) hp1 hp2
        (noFree_rotate D k hfree) (P.rotate_noncrossing k hnc)
        (by rw [Pairing.rotate_leaves_card]; exact hl) (L.rotate k)
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      obtain ⟨k, hk⟩ := exists_rot (⟨m, by omega⟩ : Fin (m + 1)) i
      apply lemma1_rotate D P k
      have hpp : (P.rotate k).SelfPeel ⟨m, by omega⟩ := by
        rw [Pairing.rotate_selfPeel, hk]; exact hi
      obtain ⟨hp1, hp2⟩ := hpp
      have e2 : Pairing.pred (⟨m, by omega⟩ : Fin (m + 1)) = ⟨m - 1, by omega⟩ :=
        Pairing.pred_mk (by omega) (by omega)
      rw [e2, succ_last'] at hp2
      exact lemma1_selfPeel_last (by omega) (ih m (by omega)) (D.rotate k) (P.rotate k) hp1 hp2
        (noFree_rotate D k hfree) (P.rotate_noncrossing k hnc)
        (by rw [Pairing.rotate_leaves_card]; exact hl) (L.rotate k)
  · have hnp : ∀ i, ¬ P.Peelable i := fun i h => hp ⟨i, h⟩
    exact lemma1_three (by omega) D P hfree hnc hl (P.allShort_of_not_peelable hnc hl hnp) hnp L

/-- **引理 1**。 -/
theorem lemma1 {n : ℕ} (D : PDisc V n) (P : Pairing n) (hnc : P.NonCrossing)
    (hl : P.leaves.card ≤ 3) (L : D.Linkage P) :
    ∃ L' : D.Linkage P, L'.IsTutte ∧ L'.CtrlLeaves :=
  lemma1_all n D P hnc hl L

end PDisc

end GNW
