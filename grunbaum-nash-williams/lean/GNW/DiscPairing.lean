module

public import GNW.DiscBasic

@[expose] public section

/-!
# 配对的组合（PROOF.md 2.3 所需）

端点按圆周次序编号为 `Fin n`，`succ`/`pred` 是循环后继/前驱。配对 `P` 是对合，不动点是略过点。

* 旋转 `P.rotate k`：把第 `k` 个端点改记为第 `0` 个。
* 可剥去的位置 `Peelable`：一对在盘边上相邻的端点 `i, i+1`，且 `i-1` 与 `i+2` 配对；
  或者一个略过点 `i`，且 `i-1` 与 `i+1` 配对。这正是“叶区的邻区度数为二”。
* 剥去末尾的一对或一个略过点：`dropPair`、`dropSelf`。
* 主结论：不交叉、叶数至多三、没有可剥去的位置，则所有弦都是短弦（星形或更小）。
-/

namespace GNW

namespace Pairing

variable {n : ℕ} (P : Pairing n)

/-- 循环后继。 -/
def succ (i : Fin n) : Fin n := finRotate n i

/-- 循环前驱。 -/
def pred (i : Fin n) : Fin n := (finRotate n).symm i

lemma π_injective : Function.Injective P.π := fun i j h => by
  rw [← P.invol i, ← P.invol j, h]

/-! ### 循环后继、前驱与旋转的值 -/

lemma val_finRotate (i : Fin n) : (finRotate n i).val = (i.val + 1) % n := by
  rcases n with _ | n
  · exact i.elim0
  · rw [coe_finRotate]
    split_ifs with h
    · subst h; simp
    · have h1 : i.val ≠ n := fun e => h (Fin.ext (by simpa using e))
      have h2 := i.isLt
      rw [Nat.mod_eq_of_lt (by omega)]

lemma val_succ (i : Fin n) : (succ i).val = (i.val + 1) % n := val_finRotate i

lemma mod_succ_cases (x m : ℕ) (h : x < m) :
    ((x + 1) % m = x + 1 ∧ x + 1 < m) ∨ ((x + 1) % m = 0 ∧ x + 1 = m) := by
  by_cases h' : x + 1 < m
  · exact Or.inl ⟨Nat.mod_eq_of_lt h', h'⟩
  · have e : x + 1 = m := by omega
    exact Or.inr ⟨by rw [e, Nat.mod_self], e⟩

lemma val_succ_cases (i : Fin n) :
    ((succ i).val = i.val + 1 ∧ i.val + 1 < n) ∨ ((succ i).val = 0 ∧ i.val + 1 = n) := by
  rw [val_succ]; exact mod_succ_cases _ _ i.isLt

lemma succ_pred (i : Fin n) : succ (pred i) = i := Equiv.apply_symm_apply _ _

lemma val_pred_cases (i : Fin n) :
    ((pred i).val + 1 = i.val) ∨ ((pred i).val + 1 = n ∧ i.val = 0) := by
  have := val_succ_cases (pred i)
  rw [succ_pred] at this
  omega

lemma succ_mk {x : ℕ} (h : x + 1 < n) : succ (⟨x, by omega⟩ : Fin n) = ⟨x + 1, h⟩ := by
  apply Fin.ext
  have h' := val_succ_cases (⟨x, by omega⟩ : Fin n)
  dsimp only at h' ⊢
  omega

lemma pred_mk {x : ℕ} (h0 : 0 < x) (h : x < n) : pred (⟨x, h⟩ : Fin n) = ⟨x - 1, by omega⟩ := by
  apply Fin.ext
  have h' := val_pred_cases (⟨x, h⟩ : Fin n)
  dsimp only at h' ⊢
  omega

lemma pred_zero (h : 0 < n) : pred (⟨0, h⟩ : Fin n) = ⟨n - 1, by omega⟩ := by
  apply Fin.ext
  have h' := val_pred_cases (⟨0, h⟩ : Fin n)
  dsimp only at h' ⊢
  omega

lemma val_rot (m : ℕ) (x : Fin n) : ((finRotate n ^ m) x).val = (x.val + m) % n := by
  induction m with
  | zero => simp [Nat.mod_eq_of_lt x.isLt]
  | succ m ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, val_finRotate, ih, Nat.mod_add_mod, Nat.add_assoc]

lemma rot_val_cases (k x : Fin n) :
    (((finRotate n ^ (k : ℕ)) x).val = x.val + k.val ∧ x.val + k.val < n) ∨
    (((finRotate n ^ (k : ℕ)) x).val + n = x.val + k.val ∧ n ≤ x.val + k.val) := by
  rw [val_rot]
  have := x.isLt
  have := k.isLt
  by_cases h : x.val + k.val < n
  · exact Or.inl ⟨Nat.mod_eq_of_lt h, h⟩
  · right
    have e : (x.val + k.val) % n = x.val + k.val - n := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    omega

lemma rot_comm (m : ℕ) (x : Fin n) :
    (finRotate n ^ m) (finRotate n x) = finRotate n ((finRotate n ^ m) x) := by
  rw [← Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply, ← pow_succ, ← pow_succ']

lemma rot_comm_symm (m : ℕ) (x : Fin n) :
    (finRotate n ^ m) ((finRotate n).symm x) = (finRotate n).symm ((finRotate n ^ m) x) := by
  rw [Equiv.eq_symm_apply, ← rot_comm, Equiv.apply_symm_apply]

/-- `leaves` 的条件用 `succ` 表达。 -/
lemma mem_leaves_iff (i : Fin n) : i ∈ P.leaves ↔ P.π i = i ∨ P.π i = succ i := by
  have e : P.π i = succ i ↔ (P.π i).val = (i.val + 1) % n := by rw [Fin.ext_iff, val_succ]
  rw [e]
  simp [leaves]

/-- 相邻一对可剥去。 -/
def PairPeel (i : Fin n) : Prop := P.π i = succ i ∧ P.π (pred i) = succ (succ i)

/-- 略过点可剥去。 -/
def SelfPeel (i : Fin n) : Prop := P.π i = i ∧ P.π (pred i) = succ i

/-- 可剥去的位置。 -/
def Peelable (i : Fin n) : Prop := P.PairPeel i ∨ P.SelfPeel i

/-- 所有弦都是短弦：每个端点或是略过点，或与一个相邻端点配对。 -/
def AllShort : Prop := ∀ i, P.π i = i ∨ P.π i = succ i ∨ succ (P.π i) = i

/-- 旋转：新的第 `i` 个端点是原来的第 `i + k` 个。 -/
def rotate (k : Fin n) : Pairing n where
  π i := (finRotate n ^ (k : ℕ)).symm (P.π ((finRotate n ^ (k : ℕ)) i))
  invol i := by simp [P.invol]

lemma rotate_π (k i : Fin n) :
    (P.rotate k).π i = (finRotate n ^ (k : ℕ)).symm (P.π ((finRotate n ^ (k : ℕ)) i)) := rfl

lemma rotate_π_eq_iff (k i j : Fin n) :
    (P.rotate k).π i = j ↔ P.π ((finRotate n ^ (k : ℕ)) i) = (finRotate n ^ (k : ℕ)) j := by
  rw [rotate_π, Equiv.symm_apply_eq]

lemma rotate_noncrossing (k : Fin n) (h : P.NonCrossing) : (P.rotate k).NonCrossing := by
  intro a b hab hb hc
  have eA : P.π ((finRotate n ^ (k : ℕ)) a) = (finRotate n ^ (k : ℕ)) ((P.rotate k).π a) :=
    (P.rotate_π_eq_iff k a _).1 rfl
  have eB : P.π ((finRotate n ^ (k : ℕ)) b) = (finRotate n ^ (k : ℕ)) ((P.rotate k).π b) :=
    (P.rotate_π_eq_iff k b _).1 rfl
  have eC : P.π ((finRotate n ^ (k : ℕ)) ((P.rotate k).π a)) = (finRotate n ^ (k : ℕ)) a := by
    rw [← eA, P.invol]
  have eD : P.π ((finRotate n ^ (k : ℕ)) ((P.rotate k).π b)) = (finRotate n ^ (k : ℕ)) b := by
    rw [← eB, P.invol]
  rw [Fin.lt_def] at hab hb hc
  have hA := rot_val_cases k a
  have hB := rot_val_cases k b
  have hC := rot_val_cases k ((P.rotate k).π a)
  have hD := rot_val_cases k ((P.rotate k).π b)
  have key :
      (((finRotate n ^ (k : ℕ)) a).val < ((finRotate n ^ (k : ℕ)) b).val ∧ ((finRotate n ^ (k : ℕ)) b).val < ((finRotate n ^ (k : ℕ)) ((P.rotate k).π a)).val ∧
        ((finRotate n ^ (k : ℕ)) ((P.rotate k).π a)).val < ((finRotate n ^ (k : ℕ)) ((P.rotate k).π b)).val) ∨
      (((finRotate n ^ (k : ℕ)) ((P.rotate k).π b)).val < ((finRotate n ^ (k : ℕ)) a).val ∧ ((finRotate n ^ (k : ℕ)) a).val < ((finRotate n ^ (k : ℕ)) b).val ∧
        ((finRotate n ^ (k : ℕ)) b).val < ((finRotate n ^ (k : ℕ)) ((P.rotate k).π a)).val) ∨
      (((finRotate n ^ (k : ℕ)) ((P.rotate k).π a)).val < ((finRotate n ^ (k : ℕ)) ((P.rotate k).π b)).val ∧
        ((finRotate n ^ (k : ℕ)) ((P.rotate k).π b)).val < ((finRotate n ^ (k : ℕ)) a).val ∧ ((finRotate n ^ (k : ℕ)) a).val < ((finRotate n ^ (k : ℕ)) b).val) ∨
      (((finRotate n ^ (k : ℕ)) b).val < ((finRotate n ^ (k : ℕ)) ((P.rotate k).π a)).val ∧
        ((finRotate n ^ (k : ℕ)) ((P.rotate k).π a)).val < ((finRotate n ^ (k : ℕ)) ((P.rotate k).π b)).val ∧
        ((finRotate n ^ (k : ℕ)) ((P.rotate k).π b)).val < ((finRotate n ^ (k : ℕ)) a).val) := by
    omega
  rcases key with ⟨x1, x2, x3⟩ | ⟨x1, x2, x3⟩ | ⟨x1, x2, x3⟩ | ⟨x1, x2, x3⟩
  · exact h ((finRotate n ^ (k : ℕ)) a) ((finRotate n ^ (k : ℕ)) b) x1 (by rw [Fin.lt_def, eA]; exact x2)
      (by rw [Fin.lt_def, eA, eB]; exact x3)
  · exact h ((finRotate n ^ (k : ℕ)) ((P.rotate k).π b)) ((finRotate n ^ (k : ℕ)) a) x1 (by rw [Fin.lt_def, eD]; exact x2)
      (by rw [Fin.lt_def, eD, eA]; exact x3)
  · exact h ((finRotate n ^ (k : ℕ)) ((P.rotate k).π a)) ((finRotate n ^ (k : ℕ)) ((P.rotate k).π b)) x1
      (by rw [Fin.lt_def, eC]; exact x2) (by rw [Fin.lt_def, eC, eD]; exact x3)
  · exact h ((finRotate n ^ (k : ℕ)) b) ((finRotate n ^ (k : ℕ)) ((P.rotate k).π a)) x1 (by rw [Fin.lt_def, eB]; exact x2)
      (by rw [Fin.lt_def, eB, eC]; exact x3)

lemma mem_rotate_leaves (k i : Fin n) :
    i ∈ (P.rotate k).leaves ↔ (finRotate n ^ (k : ℕ)) i ∈ P.leaves := by
  simp only [mem_leaves_iff, succ, rotate_π_eq_iff, rot_comm]

lemma rotate_leaves_card (k : Fin n) : (P.rotate k).leaves.card = P.leaves.card := by
  refine Finset.card_nbij' (fun i => (finRotate n ^ (k : ℕ)) i)
    (fun j => (finRotate n ^ (k : ℕ)).symm j) ?_ ?_ ?_ ?_
  · intro i hi
    exact (P.mem_rotate_leaves k i).1 hi
  · intro j hj
    have : (finRotate n ^ (k : ℕ)) ((finRotate n ^ (k : ℕ)).symm j) ∈ P.leaves := by
      rw [Equiv.apply_symm_apply]; exact hj
    exact (P.mem_rotate_leaves k _).2 this
  · intro i _
    simp
  · intro j _
    simp

lemma rotate_pairPeel (k i : Fin n) :
    (P.rotate k).PairPeel i ↔ P.PairPeel ((finRotate n ^ (k : ℕ)) i) := by
  simp only [PairPeel, succ, pred, rotate_π_eq_iff, rot_comm, rot_comm_symm]

lemma rotate_selfPeel (k i : Fin n) :
    (P.rotate k).SelfPeel i ↔ P.SelfPeel ((finRotate n ^ (k : ℕ)) i) := by
  simp only [SelfPeel, succ, pred, rotate_π_eq_iff, rot_comm, rot_comm_symm]

/-! ### 线性区间上的论证

把配对看成 `ℕ` 上的函数 `v`（`n` 以外取恒等），在端点的线性区间 `[l, r)` 上论证。 -/

/-- 配对在 `ℕ` 上的值。 -/
def v (x : ℕ) : ℕ := if h : x < n then (P.π ⟨x, h⟩).val else x

lemma v_mk {x : ℕ} (h : x < n) : P.v x = (P.π ⟨x, h⟩).val := by simp [v, h]

lemma v_fin (i : Fin n) : P.v i.val = (P.π i).val := P.v_mk i.isLt

lemma v_of_ge {x : ℕ} (h : n ≤ x) : P.v x = x := by simp [v, show ¬ x < n by omega]

lemma v_lt {x : ℕ} (h : x < n) : P.v x < n := by
  rw [P.v_mk h]; exact (P.π _).isLt

lemma v_v (x : ℕ) : P.v (P.v x) = x := by
  by_cases h : x < n
  · rw [P.v_mk h, P.v_fin, P.invol]
  · have e : P.v x = x := P.v_of_ge (by omega)
    rw [e, e]

lemma π_mk_eq_iff {x y : ℕ} (hx : x < n) (hy : y < n) :
    P.π ⟨x, hx⟩ = ⟨y, hy⟩ ↔ P.v x = y := by
  rw [P.v_mk hx, Fin.ext_iff]

lemma nc_v (hnc : P.NonCrossing) {a b : ℕ} (h1 : a < b) (h2 : b < P.v a) (h3 : P.v a < P.v b)
    (h4 : P.v b < n) : False := by
  have hb : b < n := by
    by_contra hb
    rw [P.v_of_ge (by omega)] at h4
    omega
  have ha : a < n := by omega
  have e1 := P.v_mk ha
  have e2 := P.v_mk hb
  exact hnc ⟨a, ha⟩ ⟨b, hb⟩ (show a < b from h1) (show b < (P.π ⟨a, ha⟩).val by omega)
    (show (P.π ⟨a, ha⟩).val < (P.π ⟨b, hb⟩).val by omega)

/-- 区间 `[l, r)` 对配对封闭。 -/
def Closed (l r : ℕ) : Prop := ∀ x, l ≤ x → x < r → l ≤ P.v x ∧ P.v x < r

/-- 区间 `[l, r)` 中的叶：略过点，或与下一个点配对。 -/
def LinLeaf (l r x : ℕ) : Prop := l ≤ x ∧ x < r ∧ (P.v x = x ∨ P.v x = x + 1)

/-- 弦 `l, v l` 的内侧封闭。 -/
lemma inner_closed (hnc : P.NonCrossing) {l : ℕ} (_hl : l < P.v l) (hn : P.v l < n) :
    P.Closed (l + 1) (P.v l) := by
  intro x hx1 hx2
  have hvx : P.v x < n := P.v_lt (by omega)
  have hvvx := P.v_v x
  have hvvl := P.v_v l
  refine ⟨?_, ?_⟩
  · by_contra h
    rcases Nat.lt_or_ge (P.v x) l with h' | h'
    · exact P.nc_v hnc (a := P.v x) (b := l) h' (by rw [hvvx]; omega) (by rw [hvvx]; omega) hn
    · have e : P.v x = l := by omega
      have := congrArg P.v e
      rw [hvvx] at this
      omega
  · by_contra h
    rcases Nat.lt_or_ge (P.v l) (P.v x) with h' | h'
    · exact P.nc_v hnc (a := l) (b := x) (by omega) hx2 h' hvx
    · have e : P.v x = P.v l := by omega
      have := congrArg P.v e
      rw [hvvx, hvvl] at this
      omega

/-- 封闭区间去掉第一块后仍封闭。 -/
lemma rest_closed (hnc : P.NonCrossing) {l r : ℕ} (hcl : P.Closed l r) (hlr : l < r)
    (hr : r ≤ n) : P.Closed (P.v l + 1) r := by
  intro x hx1 hx2
  obtain ⟨hl1, hl2⟩ := hcl l le_rfl hlr
  obtain ⟨h1, h2⟩ := hcl x (by omega) hx2
  refine ⟨?_, h2⟩
  by_contra h
  have hvvx := P.v_v x
  have hvvl := P.v_v l
  rcases (show P.v x = l ∨ P.v x = P.v l ∨ (l < P.v x ∧ P.v x < P.v l) by omega) with
    e | e | ⟨e1, e2⟩
  · have := congrArg P.v e
    rw [hvvx] at this
    omega
  · have := congrArg P.v e
    rw [hvvx, hvvl] at this
    omega
  · have := P.inner_closed hnc (l := l) (by omega) (by omega) (P.v x) (by omega) e2
    rw [hvvx] at this
    omega

/-- 非空封闭区间中有叶。 -/
lemma exists_leaf (hnc : P.NonCrossing) :
    ∀ d l r, r - l = d → P.Closed l r → l < r → r ≤ n → ∃ x, P.LinLeaf l r x := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro l r hd hcl hlr hr
    obtain ⟨h1, h2⟩ := hcl l le_rfl hlr
    by_cases hp : P.v l ≤ l + 1
    · exact ⟨l, le_rfl, hlr, by omega⟩
    · obtain ⟨x, hx1, hx2, hx3⟩ := ih (P.v l - (l + 1)) (by omega) (l + 1) (P.v l) rfl
        (P.inner_closed hnc (by omega) (by omega)) (by omega) (by omega)
      exact ⟨x, by omega, by omega, hx3⟩

/-- 非空封闭区间：或有两个叶，或整段就是一个短块，或内部有可剥去的位置
（以内部某弦为外侧弦）。 -/
lemma peel_or_two (hnc : P.NonCrossing) :
    ∀ d l r, r - l = d → P.Closed l r → l < r → r ≤ n →
      (∃ x y, x ≠ y ∧ P.LinLeaf l r x ∧ P.LinLeaf l r y) ∨
      (r = l + 1 ∧ P.v l = l) ∨ (r = l + 2 ∧ P.v l = l + 1) ∨
      (∃ i, l < i ∧ ((P.v i = i ∧ P.v (i - 1) = i + 1 ∧ i + 1 < r) ∨
        (P.v i = i + 1 ∧ P.v (i - 1) = i + 2 ∧ i + 2 < r))) := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro l r hd hcl hlr hr
    obtain ⟨h1, h2⟩ := hcl l le_rfl hlr
    by_cases hsplit : P.v l + 1 < r
    · left
      obtain ⟨x, hx1, hx2, hx3⟩ : ∃ x, l ≤ x ∧ x < P.v l + 1 ∧ (P.v x = x ∨ P.v x = x + 1) := by
        by_cases hp : P.v l ≤ l + 1
        · exact ⟨l, le_rfl, by omega, by omega⟩
        · obtain ⟨x, hx1, hx2, hx3⟩ := P.exists_leaf hnc _ (l + 1) (P.v l) rfl
            (P.inner_closed hnc (by omega) (by omega)) (by omega) (by omega)
          exact ⟨x, by omega, by omega, hx3⟩
      obtain ⟨y, hy1, hy2, hy3⟩ := P.exists_leaf hnc _ (P.v l + 1) r rfl
        (P.rest_closed hnc hcl hlr hr) hsplit hr
      exact ⟨x, y, by omega, ⟨hx1, by omega, hx3⟩, ⟨by omega, hy2, hy3⟩⟩
    · by_cases h0 : P.v l = l
      · right; left; exact ⟨by omega, h0⟩
      by_cases h1' : P.v l = l + 1
      · right; right; left; exact ⟨by omega, h1'⟩
      have hin := P.inner_closed hnc (l := l) (by omega) (by omega)
      rcases ih (P.v l - (l + 1)) (by omega) (l + 1) (P.v l) rfl hin (by omega) (by omega) with
        ⟨x, y, hxy, hx, hy⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨i, hi1, hi2⟩
      · left
        exact ⟨x, y, hxy, ⟨by have := hx.1; omega, by have := hx.2.1; omega, hx.2.2⟩,
          ⟨by have := hy.1; omega, by have := hy.2.1; omega, hy.2.2⟩⟩
      · right; right; right
        refine ⟨l + 1, by omega, Or.inl ⟨e2, ?_, by omega⟩⟩
        rw [Nat.add_sub_cancel]; omega
      · right; right; right
        refine ⟨l + 1, by omega, Or.inr ⟨e2, ?_, by omega⟩⟩
        rw [Nat.add_sub_cancel]; omega
      · right; right; right
        refine ⟨i, by omega, ?_⟩
        rcases hi2 with ⟨a1, a2, a3⟩ | ⟨a1, a2, a3⟩
        · exact Or.inl ⟨a1, a2, by omega⟩
        · exact Or.inr ⟨a1, a2, by omega⟩

lemma peel_self_lin {i : ℕ} (h0 : 0 < i) (h1 : i + 1 < n) (hv : P.v i = i)
    (hv' : P.v (i - 1) = i + 1) : P.Peelable ⟨i, by omega⟩ := by
  right
  refine ⟨(P.π_mk_eq_iff _ _).2 hv, ?_⟩
  rw [pred_mk h0, succ_mk h1, P.π_mk_eq_iff]
  exact hv'

lemma peel_pair_lin {i : ℕ} (h0 : 0 < i) (h2 : i + 2 < n) (hv : P.v i = i + 1)
    (hv' : P.v (i - 1) = i + 2) : P.Peelable ⟨i, by omega⟩ := by
  left
  refine ⟨?_, ?_⟩
  · rw [succ_mk (x := i) (by omega), P.π_mk_eq_iff]; exact hv
  · rw [pred_mk h0, succ_mk (x := i) (by omega), succ_mk (x := i + 1) (by omega), P.π_mk_eq_iff]
    exact hv'

lemma peel_self_zero (h1 : 1 < n) (hv : P.v 0 = 0) (hv' : P.v (n - 1) = 1) :
    P.Peelable ⟨0, by omega⟩ := by
  right
  refine ⟨(P.π_mk_eq_iff _ _).2 hv, ?_⟩
  rw [pred_zero, succ_mk (x := 0) (by omega), P.π_mk_eq_iff]
  exact hv'

lemma peel_pair_zero (h2 : 2 < n) (hv : P.v 0 = 1) (hv' : P.v (n - 1) = 2) :
    P.Peelable ⟨0, by omega⟩ := by
  left
  refine ⟨?_, ?_⟩
  · rw [succ_mk (x := 0) (by omega), P.π_mk_eq_iff]; exact hv
  · rw [pred_zero, succ_mk (x := 0) (by omega), succ_mk (x := 0 + 1) (by omega), P.π_mk_eq_iff]
    exact hv'

lemma mem_leaves_of_v {x : ℕ} (hx : x < n) (h : P.v x = x ∨ P.v x = x + 1) :
    (⟨x, hx⟩ : Fin n) ∈ P.leaves := by
  simp only [leaves, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [P.v_mk hx] at h
  rcases h with h | h
  · left; exact Fin.ext h
  · right
    have : x + 1 < n := by have := (P.π ⟨x, hx⟩).isLt; omega
    rw [Nat.mod_eq_of_lt this]; exact h

/-- 主结论的核心：弦 `a, n - 1` 是长弦时，或可剥去，或叶数至少四。 -/
lemma core_contra (hnc : P.NonCrossing) (hl : P.leaves.card ≤ 3) (hp : ∀ i, ¬ P.Peelable i)
    {a : ℕ} (ha1 : 1 ≤ a) (ha2 : a + 3 ≤ n) (hva : P.v a = n - 1) : False := by
  have hvn : P.v (n - 1) = a := by rw [← hva, P.v_v]
  have hin : P.Closed (a + 1) (n - 1) := by
    have := P.inner_closed hnc (l := a) (by omega) (by omega)
    rwa [hva] at this
  have hout : P.Closed 0 a := by
    intro x _ hx
    refine ⟨Nat.zero_le _, ?_⟩
    by_contra h
    have hvvx := P.v_v x
    have hvx : P.v x < n := P.v_lt (by omega)
    rcases (show P.v x = a ∨ P.v x = n - 1 ∨ (a < P.v x ∧ P.v x < n - 1) by omega) with
      e | e | ⟨e1, e2⟩
    · have := congrArg P.v e
      rw [hvvx, hva] at this
      omega
    · have := congrArg P.v e
      rw [hvvx, hvn] at this
      omega
    · have := hin (P.v x) (by omega) e2
      rw [hvvx] at this
      omega
  have hI : ∃ x y, x ≠ y ∧ P.LinLeaf (a + 1) (n - 1) x ∧ P.LinLeaf (a + 1) (n - 1) y := by
    rcases P.peel_or_two hnc _ (a + 1) (n - 1) rfl hin (by omega) (by omega) with
      h | ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨i, hi, h | h⟩
    · exact h
    · exact absurd (P.peel_self_lin (i := a + 1) (by omega) (by omega) e2
        (by rw [Nat.add_sub_cancel]; omega)) (hp _)
    · exact absurd (P.peel_pair_lin (i := a + 1) (by omega) (by omega) e2
        (by rw [Nat.add_sub_cancel]; omega)) (hp _)
    · exact absurd (P.peel_self_lin (by omega) (by omega) h.1 h.2.1) (hp _)
    · exact absurd (P.peel_pair_lin (by omega) (by omega) h.1 h.2.1) (hp _)
  have hO : ∃ x y, x ≠ y ∧ P.LinLeaf 0 a x ∧ P.LinLeaf 0 a y := by
    rcases P.peel_or_two hnc _ 0 a rfl hout (by omega) (by omega) with
      h | ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨i, hi, h | h⟩
    · exact h
    · exact absurd (P.peel_self_zero (by omega) e2 (by omega)) (hp _)
    · exact absurd (P.peel_pair_zero (by omega) e2 (by omega)) (hp _)
    · exact absurd (P.peel_self_lin (by omega) (by omega) h.1 h.2.1) (hp _)
    · exact absurd (P.peel_pair_lin (by omega) (by omega) h.1 h.2.1) (hp _)
  obtain ⟨x1, y1, hxy1, ⟨hx1a, hx1b, hx1c⟩, ⟨hy1a, hy1b, hy1c⟩⟩ := hI
  obtain ⟨x2, y2, hxy2, ⟨hx2a, hx2b, hx2c⟩, ⟨hy2a, hy2b, hy2c⟩⟩ := hO
  have hS : ({⟨x1, by omega⟩, ⟨y1, by omega⟩, ⟨x2, by omega⟩, ⟨y2, by omega⟩} : Finset (Fin n)) ⊆
      P.leaves := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · exact P.mem_leaves_of_v _ hx1c
    · exact P.mem_leaves_of_v _ hy1c
    · exact P.mem_leaves_of_v _ hx2c
    · exact P.mem_leaves_of_v _ hy2c
  have hcard := Finset.card_le_card hS
  rw [Finset.card_insert_of_notMem (by simp [Fin.ext_iff]; omega),
    Finset.card_insert_of_notMem (by simp [Fin.ext_iff]; omega),
    Finset.card_pair (by simp [Fin.ext_iff]; omega)] at hcard
  omega

/-- **主结论**：不交叉、叶数至多三、没有可剥去的位置，则所有弦都是短弦。 -/
theorem allShort_of_not_peelable (hnc : P.NonCrossing) (hl : P.leaves.card ≤ 3)
    (hp : ∀ i, ¬ P.Peelable i) : P.AllShort := by
  intro i0
  by_contra hcon
  simp only [not_or] at hcon
  obtain ⟨h1, h2, h3⟩ := hcon
  have hj := (P.π i0).isLt
  have hi := i0.isLt
  obtain ⟨k, hk⟩ : ∃ k : Fin n, ((P.π i0).val + 1 = n ∧ k.val = 0) ∨
      ((P.π i0).val + 1 < n ∧ k.val = (P.π i0).val + 1) := by
    by_cases h : (P.π i0).val + 1 = n
    · exact ⟨⟨0, by omega⟩, Or.inl ⟨h, rfl⟩⟩
    · exact ⟨⟨(P.π i0).val + 1, by omega⟩, Or.inr ⟨by omega, rfl⟩⟩
  have hgl : (finRotate n ^ (k : ℕ)) ⟨n - 1, by omega⟩ = P.π i0 := by
    apply Fin.ext
    have := rot_val_cases k ⟨n - 1, by omega⟩
    dsimp only at this
    omega
  set a' := (finRotate n ^ (k : ℕ)).symm i0 with ha'
  have hga : (finRotate n ^ (k : ℕ)) a' = i0 := by rw [ha', Equiv.apply_symm_apply]
  have hQ : (P.rotate k).π a' = ⟨n - 1, by omega⟩ := by
    rw [rotate_π_eq_iff, hga, hgl]
  have hA := rot_val_cases k a'
  rw [hga] at hA
  have hsi := val_succ_cases i0
  have hsj := val_succ_cases (P.π i0)
  have ha'n := a'.isLt
  have hne1 : a'.val + 1 ≠ n := by
    intro e
    apply h1
    apply Fin.ext
    have := rot_val_cases k ⟨n - 1, by omega⟩
    dsimp only at this
    rw [hgl] at this
    omega
  have hne2 : a'.val + 2 ≠ n := by
    intro e
    apply h2
    apply Fin.ext
    have := rot_val_cases k ⟨n - 1, by omega⟩
    dsimp only at this
    rw [hgl] at this
    omega
  have hne3 : a'.val ≠ 0 := by
    intro e
    apply h3
    apply Fin.ext
    omega
  refine (P.rotate k).core_contra (a := a'.val) (P.rotate_noncrossing k hnc)
    (by rw [rotate_leaves_card]; exact hl) ?_ (by omega) (by omega) ?_
  · intro i hpi
    apply hp ((finRotate n ^ (k : ℕ)) i)
    rcases hpi with hpi | hpi
    · exact Or.inl ((P.rotate_pairPeel k i).1 hpi)
    · exact Or.inr ((P.rotate_selfPeel k i).1 hpi)
  · rw [(P.rotate k).v_fin, hQ]

/-- 短弦配对的叶数就是块数：此时叶数不超过三意味着至多三个块。 -/
lemma allShort_leaves (hs : P.AllShort) (i : Fin n) :
    (∃ j ∈ P.leaves, i = j ∨ i = succ j) := by
  rcases hs i with h | h | h
  · exact ⟨i, (P.mem_leaves_iff i).2 (Or.inl h), Or.inl rfl⟩
  · exact ⟨i, (P.mem_leaves_iff i).2 (Or.inr h), Or.inl rfl⟩
  · refine ⟨P.π i, (P.mem_leaves_iff _).2 (Or.inr ?_), Or.inr h.symm⟩
    rw [P.invol]; exact h.symm

end Pairing

/-- 剥去末尾一对 `m, m+1`（二者配对）后在 `Fin m` 上的配对。 -/
def Pairing.dropPair {m : ℕ} (P : Pairing (m + 2))
    (h : P.π ⟨m, by omega⟩ = ⟨m + 1, by omega⟩) : Pairing m where
  π i := ⟨(P.π ⟨i, by omega⟩ : ℕ), by
    have h' : P.π ⟨m + 1, by omega⟩ = ⟨m, by omega⟩ := by rw [← h, P.invol]
    have hi := i.isLt
    have hlt := (P.π ⟨i, by omega⟩).isLt
    have hne1 : (P.π ⟨i, by omega⟩ : ℕ) ≠ m := by
      intro e
      have e2 : P.π ⟨i, by omega⟩ = ⟨m, by omega⟩ := Fin.ext e
      have := congrArg P.π e2
      rw [P.invol, h, Fin.ext_iff] at this
      dsimp only at this
      omega
    have hne2 : (P.π ⟨i, by omega⟩ : ℕ) ≠ m + 1 := by
      intro e
      have e2 : P.π ⟨i, by omega⟩ = ⟨m + 1, by omega⟩ := Fin.ext e
      have := congrArg P.π e2
      rw [P.invol, h', Fin.ext_iff] at this
      dsimp only at this
      omega
    omega⟩
  invol i := by
    apply Fin.ext
    show (P.π ⟨(P.π ⟨i, _⟩ : ℕ), _⟩ : ℕ) = i
    rw [Fin.eta, P.invol]

/-- 剥去末尾一个略过点 `m` 后在 `Fin m` 上的配对。 -/
def Pairing.dropSelf {m : ℕ} (P : Pairing (m + 1))
    (h : P.π ⟨m, by omega⟩ = ⟨m, by omega⟩) : Pairing m where
  π i := ⟨(P.π ⟨i, by omega⟩ : ℕ), by
    have hi := i.isLt
    have hlt := (P.π ⟨i, by omega⟩).isLt
    have hne1 : (P.π ⟨i, by omega⟩ : ℕ) ≠ m := by
      intro e
      have e2 : P.π ⟨i, by omega⟩ = ⟨m, by omega⟩ := Fin.ext e
      have := congrArg P.π e2
      rw [P.invol, h, Fin.ext_iff] at this
      dsimp only at this
      omega
    omega⟩
  invol i := by
    apply Fin.ext
    show (P.π ⟨(P.π ⟨i, _⟩ : ℕ), _⟩ : ℕ) = i
    rw [Fin.eta, P.invol]

namespace Pairing

lemma dropPair_π {m : ℕ} (P : Pairing (m + 2)) (h : P.π ⟨m, by omega⟩ = ⟨m + 1, by omega⟩)
    (i : Fin m) : ((P.dropPair h).π i : ℕ) = (P.π ⟨i, by omega⟩ : ℕ) := rfl

lemma dropSelf_π {m : ℕ} (P : Pairing (m + 1)) (h : P.π ⟨m, by omega⟩ = ⟨m, by omega⟩)
    (i : Fin m) : ((P.dropSelf h).π i : ℕ) = (P.π ⟨i, by omega⟩ : ℕ) := rfl

lemma dropPair_noncrossing {m : ℕ} (P : Pairing (m + 2)) (h : P.π ⟨m, by omega⟩ = ⟨m + 1, by omega⟩)
    (hnc : P.NonCrossing) : (P.dropPair h).NonCrossing := by
  intro i j h1 h2 h3
  exact hnc ⟨i, by omega⟩ ⟨j, by omega⟩ h1 h2 h3

lemma dropSelf_noncrossing {m : ℕ} (P : Pairing (m + 1)) (h : P.π ⟨m, by omega⟩ = ⟨m, by omega⟩)
    (hnc : P.NonCrossing) : (P.dropSelf h).NonCrossing := by
  intro i j h1 h2 h3
  exact hnc ⟨i, by omega⟩ ⟨j, by omega⟩ h1 h2 h3

/-- 剥去的一对的外侧弦 `m-1, 0` 在剥去后成为新的叶，叶数不增。 -/
lemma dropPair_leaves {m : ℕ} (hm : 2 ≤ m) (P : Pairing (m + 2))
    (h : P.π ⟨m, by omega⟩ = ⟨m + 1, by omega⟩) (h' : P.π ⟨m - 1, by omega⟩ = ⟨0, by omega⟩) :
    (P.dropPair h).leaves.card ≤ P.leaves.card ∧ (⟨m - 1, by omega⟩ : Fin m) ∈ (P.dropPair h).leaves := by
  have hv' : (P.π ⟨m - 1, by omega⟩ : ℕ) = 0 := by rw [h']
  have hvm : (P.π ⟨m, by omega⟩ : ℕ) = m + 1 := by rw [h]
  refine ⟨?_, ?_⟩
  · refine Finset.card_le_card_of_injOn
      (fun i : Fin m => if (i : ℕ) = m - 1 then (⟨m, by omega⟩ : Fin (m + 2)) else ⟨i, by omega⟩)
      ?_ ?_
    · intro i hi
      have hi' : i ∈ (P.dropPair h).leaves := hi
      show _ ∈ P.leaves
      simp only [leaves, Finset.mem_filter, Finset.mem_univ, true_and, Fin.ext_iff] at hi' ⊢
      rw [dropPair_π] at hi'
      have hc1 := mod_succ_cases (i : ℕ) m i.isLt
      split_ifs with hi1
      · right
        dsimp only
        rw [hvm, Nat.mod_eq_of_lt (by omega)]
      · dsimp only
        have hc2 := mod_succ_cases (i : ℕ) (m + 2) (by omega)
        omega
    · intro i _ j _ hij
      simp only at hij
      apply Fin.ext
      split_ifs at hij with hi1 hj1 hj1 <;> rw [Fin.ext_iff] at hij <;> dsimp only at hij <;> omega
  · simp only [leaves, Finset.mem_filter, Finset.mem_univ, true_and, Fin.ext_iff]
    right
    rw [dropPair_π]
    dsimp only
    rw [hv', show m - 1 + 1 = m by omega, Nat.mod_self]

/-- 剥去略过点后，外侧弦 `m-1, 0` 成为新的叶，叶数不增。 -/
lemma dropSelf_leaves {m : ℕ} (hm : 1 ≤ m) (P : Pairing (m + 1))
    (h : P.π ⟨m, by omega⟩ = ⟨m, by omega⟩) (h' : P.π ⟨m - 1, by omega⟩ = ⟨0, by omega⟩) :
    (P.dropSelf h).leaves.card ≤ P.leaves.card ∧ (⟨m - 1, by omega⟩ : Fin m) ∈ (P.dropSelf h).leaves := by
  have hv' : (P.π ⟨m - 1, by omega⟩ : ℕ) = 0 := by rw [h']
  refine ⟨?_, ?_⟩
  · refine Finset.card_le_card_of_injOn
      (fun i : Fin m => if (i : ℕ) = m - 1 then (⟨m, by omega⟩ : Fin (m + 1)) else ⟨i, by omega⟩)
      ?_ ?_
    · intro i hi
      have hi' : i ∈ (P.dropSelf h).leaves := hi
      show _ ∈ P.leaves
      simp only [leaves, Finset.mem_filter, Finset.mem_univ, true_and, Fin.ext_iff] at hi' ⊢
      rw [dropSelf_π] at hi'
      have hc1 := mod_succ_cases (i : ℕ) m i.isLt
      split_ifs with hi1
      · left
        rw [h]
      · dsimp only
        have hc2 := mod_succ_cases (i : ℕ) (m + 1) (by omega)
        omega
    · intro i _ j _ hij
      simp only at hij
      apply Fin.ext
      split_ifs at hij with hi1 hj1 hj1 <;> rw [Fin.ext_iff] at hij <;> dsimp only at hij <;> omega
  · simp only [leaves, Finset.mem_filter, Finset.mem_univ, true_and, Fin.ext_iff]
    right
    rw [dropSelf_π]
    dsimp only
    rw [hv', show m - 1 + 1 = m by omega, Nat.mod_self]

/-- 剥去一对后，原来的其他叶（位置 `< m - 1`）仍是叶。 -/
lemma dropPair_mem_leaves {m : ℕ} (P : Pairing (m + 2))
    (h : P.π ⟨m, by omega⟩ = ⟨m + 1, by omega⟩) (i : Fin m) (hi : (i : ℕ) + 1 < m)
    (hl : (⟨i, by omega⟩ : Fin (m + 2)) ∈ P.leaves) : i ∈ (P.dropPair h).leaves := by
  simp only [leaves, Finset.mem_filter, Finset.mem_univ, true_and, Fin.ext_iff] at hl ⊢
  rw [dropPair_π]
  rw [Nat.mod_eq_of_lt (by omega)] at hl
  rw [Nat.mod_eq_of_lt (by omega)]
  exact hl

lemma dropSelf_mem_leaves {m : ℕ} (P : Pairing (m + 1))
    (h : P.π ⟨m, by omega⟩ = ⟨m, by omega⟩) (i : Fin m) (hi : (i : ℕ) + 1 < m)
    (hl : (⟨i, by omega⟩ : Fin (m + 1)) ∈ P.leaves) : i ∈ (P.dropSelf h).leaves := by
  simp only [leaves, Finset.mem_filter, Finset.mem_univ, true_and, Fin.ext_iff] at hl ⊢
  rw [dropSelf_π]
  rw [Nat.mod_eq_of_lt (by omega)] at hl
  rw [Nat.mod_eq_of_lt (by omega)]
  exact hl

end Pairing

end GNW
