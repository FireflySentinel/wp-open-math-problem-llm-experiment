module

public import GNW.TorusFiveDiscOmega
public import GNW.PlanarInsert

@[expose] public section

/-!
# 外环强制端点次序（PROOF.md 5.5 的盘构造，第三步）

平面图 `Q` 中，端点 `t j`（`j : Fin n`）各接一条辐条 `t j = sp j 0, sp j 1, …, sp j (len j) = r (π j)`，
辐条的内点只与前后两点相邻；外环 `r`（周期 `N`）的点只与前后两点相邻，接头 `r (π j)` 另接辐条的最后一条边；
接头位置 `π` 严格递增。端点之间在环外连通。

则在 `Q` 或它的镜像中，半边 `(t j, sp j 1)` 与 `(sp (j+1) 1, t (j+1))` 同面（`exists_ringFace`）。

证明：取外环的边集作偶度集，两侧函数在环外各点取同一个值 `κ`；每个接头处旋转是两种三元轮换之一，
沿环向前一段段走（只经过度为二的点），面上取常值，翻转条件迫使相邻接头取同一种轮换。全取同一种时，
沿辐条、环、下一条辐条的面游走就给出所要的同面关系；另一种在镜像中变成这一种。
-/

open Classical

namespace GNW

namespace FiveDisc

variable {V : Type*}

/-! ## 度为二、三的点处的旋转 -/

section Deg

variable (Q : PGraph V)

lemma rot_ne_self {v a b : V} (ha : Q.adj v a) (hb : Q.adj v b) (hab : a ≠ b) :
    Q.rot v a ≠ a := by
  intro h
  obtain ⟨m, hm⟩ := Q.rot_orbit ha hb
  have : ∀ k, (Q.rot v)^[k] a = a := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', ih, h]
  exact hab ((this m).symm.trans hm)

lemma rot_deg2 {v a b : V} (ha : Q.adj v a) (hb : Q.adj v b) (hab : a ≠ b)
    (hnb : ∀ u, Q.adj v u → u = a ∨ u = b) : Q.rot v a = b := by
  rcases hnb _ (Q.rot_adj ha) with h | h
  · exact absurd h (rot_ne_self Q ha hb hab)
  · exact h

lemma rot_deg3 {v a b c : V} (ha : Q.adj v a) (hb : Q.adj v b) (hc : Q.adj v c)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (hnb : ∀ u, Q.adj v u → u = a ∨ u = b ∨ u = c) :
    (Q.rot v a = b ∧ Q.rot v b = c ∧ Q.rot v c = a) ∨
      (Q.rot v a = c ∧ Q.rot v c = b ∧ Q.rot v b = a) := by
  have hra : Q.rot v a ≠ a := rot_ne_self Q ha hb hab
  have hrb : Q.rot v b ≠ b := rot_ne_self Q hb ha hab.symm
  have hrc : Q.rot v c ≠ c := rot_ne_self Q hc ha hac.symm
  -- 两点的轨道不能封闭
  have hno : ∀ {x y z : V}, Q.adj v x → Q.adj v z → x ≠ z → y ≠ z → Q.rot v x = y →
      Q.rot v y = x → False := by
    intro x y z hx hz hxz hyz h1 h2
    obtain ⟨m, hm⟩ := Q.rot_orbit hx hz
    have : ∀ k, (Q.rot v)^[k] x = x ∨ (Q.rot v)^[k] x = y := by
      intro k
      induction k with
      | zero => exact Or.inl rfl
      | succ k ih =>
        rw [Function.iterate_succ_apply']
        rcases ih with h | h <;> rw [h]
        · exact Or.inr h1
        · exact Or.inl h2
    rcases this m with h | h
    · exact hxz (h.symm.trans hm)
    · exact hyz (h.symm.trans hm)
  rcases hnb _ (Q.rot_adj ha) with h1 | h1 | h1
  · exact absurd h1 hra
  · left
    refine ⟨h1, ?_, ?_⟩
    · rcases hnb _ (Q.rot_adj hb) with h2 | h2 | h2
      · exact absurd (hno ha hc hac hbc h1 h2) id
      · exact absurd h2 hrb
      · exact h2
    · have h2 : Q.rot v b = c := by
        rcases hnb _ (Q.rot_adj hb) with h2 | h2 | h2
        · exact absurd (hno ha hc hac hbc h1 h2) id
        · exact absurd h2 hrb
        · exact h2
      rcases hnb _ (Q.rot_adj hc) with h3 | h3 | h3
      · exact h3
      · exact (hno hb ha hab.symm hac.symm h2 h3).elim
      · exact absurd h3 hrc
  · right
    refine ⟨h1, ?_, ?_⟩
    · rcases hnb _ (Q.rot_adj hc) with h2 | h2 | h2
      · exact absurd (hno ha hb hab hbc.symm h1 h2) id
      · exact h2
      · exact absurd h2 hrc
    · have h2 : Q.rot v c = b := by
        rcases hnb _ (Q.rot_adj hc) with h2 | h2 | h2
        · exact absurd (hno ha hb hab hbc.symm h1 h2) id
        · exact h2
        · exact absurd h2 hrc
      rcases hnb _ (Q.rot_adj hb) with h3 | h3 | h3
      · exact h3
      · exact absurd h3 hrb
      · exact (hno hc ha hac.symm hab.symm h2 h3).elim

/-- 沿内点度为二的路走：`(f 0, f 1)` 与 `(f (m-1), f m)` 同面。 -/
lemma walk_deg2 (f : ℕ → V) : ∀ m, 1 ≤ m → (∀ i, i < m → Q.adj (f i) (f (i + 1))) →
    (∀ i, 0 < i → i < m → f (i - 1) ≠ f (i + 1) ∧
      ∀ u, Q.adj (f i) u → u = f (i - 1) ∨ u = f (i + 1)) →
    Q.DartOnFace (f 0) (f 1) (f (m - 1)) (f m) := by
  intro m hm hadj hint
  induction m with
  | zero => omega
  | succ m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hpos
    · exact Q.dartOnFace_refl _ _
    · have h1 := ih hpos (fun i hi => hadj i (by omega)) (fun i h0 hi => hint i h0 (by omega))
      refine Q.dartOnFace_trans h1 ?_
      obtain ⟨hne, hnb⟩ := hint m hpos (by omega)
      have hm1 : m - 1 + 1 = m := by omega
      have hr : Q.rot (f m) (f (m - 1)) = f (m + 1) := by
        refine rot_deg2 Q ?_ (hadj m (by omega)) hne hnb
        have := hadj (m - 1) (by omega)
        rw [hm1] at this
        exact Q.adj_symm this
      refine ⟨1, ?_⟩
      show (f m, Q.rot (f m) (f (m - 1))) = (f (m + 1 - 1), f (m + 1))
      rw [hr]
      simp

end Deg

/-! ## 外环的数据 -/

/-- 外环与辐条。 -/
structure RingHyp (Q : PGraph V) {n : ℕ} (t : Fin n → V) where
  N : ℕ
  hN : 3 ≤ N
  r : ℕ → V
  r_per : ∀ i, r (i + N) = r i
  r_inj : ∀ i j, i < N → j < N → r i = r j → i = j
  r_adj : ∀ i, Q.adj (r i) (r (i + 1))
  π : Fin n → ℕ
  π_mono : StrictMono π
  π_lt : ∀ j, π j < N
  len : Fin n → ℕ
  len_pos : ∀ j, 1 ≤ len j
  sp : Fin n → ℕ → V
  sp_zero : ∀ j, sp j 0 = t j
  sp_len : ∀ j, sp j (len j) = r (π j)
  sp_adj : ∀ j i, i < len j → Q.adj (sp j i) (sp j (i + 1))
  sp_int : ∀ j i, 0 < i → i < len j → sp j (i - 1) ≠ sp j (i + 1) ∧
    ∀ u, Q.adj (sp j i) u → u = sp j (i - 1) ∨ u = sp j (i + 1)
  sp_off : ∀ j i, i < len j → ∀ k, sp j i ≠ r k
  r_nb : ∀ i u, Q.adj (r i) u → u = r (i + N - 1) ∨ u = r (i + 1) ∨
    ∃ j, i % N = π j ∧ u = sp j (len j - 1)
  conn : ∀ j, Q.ReachIn {v | ∀ k, v ≠ r k} (t ⟨0, by have := j.isLt; omega⟩) (t j)

lemma mod_add_ne {y a N : ℕ} (ha0 : 0 < a) (haN : a < N) : (y + a) % N ≠ y % N := by
  intro h
  have h' : Nat.ModEq N (y + a) (y + 0) := by simpa [Nat.ModEq] using h
  have := Nat.ModEq.add_left_cancel' y h'
  rw [Nat.ModEq, Nat.mod_eq_of_lt haN, Nat.zero_mod] at this
  omega

namespace RingHyp

variable {Q : PGraph V} {n : ℕ} [NeZero n] {t : Fin n → V} (Hr : RingHyp Q t)

/-- 接头。 -/
def c (j : Fin n) : V := Hr.r (Hr.π j)
/-- 辐条在接头前的一点。 -/
def w (j : Fin n) : V := Hr.sp j (Hr.len j - 1)
/-- 接头在环上的前一点。 -/
def Pv (j : Fin n) : V := Hr.r (Hr.π j + Hr.N - 1)
/-- 接头在环上的后一点。 -/
def Nx (j : Fin n) : V := Hr.r (Hr.π j + 1)

/-- 到下一个接头的步数。 -/
def dd (j : Fin n) : ℕ :=
  if (j : ℕ) + 1 < n then Hr.π (finRotate n j) - Hr.π j else Hr.π (finRotate n j) + Hr.N - Hr.π j

lemma r_mod (i : ℕ) : Hr.r i = Hr.r (i % Hr.N) := by
  conv_lhs => rw [← Nat.mod_add_div i Hr.N]
  generalize i / Hr.N = q
  induction q with
  | zero => simp
  | succ q ih => rw [Nat.mul_succ, ← Nat.add_assoc, Hr.r_per, ih]

lemma r_eq_iff {i i' : ℕ} : Hr.r i = Hr.r i' ↔ i % Hr.N = i' % Hr.N := by
  have hN : 0 < Hr.N := by have := Hr.hN; omega
  constructor
  · intro h
    rw [Hr.r_mod i, Hr.r_mod i'] at h
    exact Hr.r_inj _ _ (Nat.mod_lt _ hN) (Nat.mod_lt _ hN) h
  · intro h; rw [Hr.r_mod i, Hr.r_mod i', h]

lemma π_inj : Function.Injective Hr.π := Hr.π_mono.injective

/-- 接头在 `Q` 中的邻点恰为三个。 -/
lemma c_nb (j : Fin n) (u : V) (h : Q.adj (Hr.c j) u) : u = Hr.Pv j ∨ u = Hr.Nx j ∨ u = Hr.w j := by
  rcases Hr.r_nb _ u h with h1 | h1 | ⟨j', hj', h1⟩
  · exact Or.inl h1
  · exact Or.inr (Or.inl h1)
  · rw [Nat.mod_eq_of_lt (Hr.π_lt j)] at hj'
    rw [← Hr.π_inj hj'] at h1
    exact Or.inr (Or.inr h1)

lemma adj_c_Nx (j : Fin n) : Q.adj (Hr.c j) (Hr.Nx j) := Hr.r_adj _

lemma adj_c_Pv (j : Fin n) : Q.adj (Hr.c j) (Hr.Pv j) := by
  have := Hr.r_adj (Hr.π j + Hr.N - 1)
  have e : Hr.π j + Hr.N - 1 + 1 = Hr.π j + Hr.N := by have := Hr.hN; omega
  rw [e, Hr.r_per] at this
  exact Q.adj_symm this

lemma adj_c_Pv' (i : ℕ) : Q.adj (Hr.r i) (Hr.r (i + Hr.N - 1)) := by
  have := Hr.r_adj (i + Hr.N - 1)
  have e : i + Hr.N - 1 + 1 = i + Hr.N := by have := Hr.hN; omega
  rw [e, Hr.r_per] at this
  exact Q.adj_symm this

lemma adj_w_c (j : Fin n) : Q.adj (Hr.w j) (Hr.c j) := by
  have := Hr.sp_adj j (Hr.len j - 1) (by have := Hr.len_pos j; omega)
  rw [Nat.sub_add_cancel (Hr.len_pos j), Hr.sp_len] at this
  exact this

lemma w_off (j : Fin n) (k : ℕ) : Hr.w j ≠ Hr.r k :=
  Hr.sp_off j _ (by have := Hr.len_pos j; omega) k

lemma Pv_ne_Nx (j : Fin n) : Hr.Pv j ≠ Hr.Nx j := by
  intro h
  rw [Pv, Nx, Hr.r_eq_iff] at h
  have hN := Hr.hN
  rw [show Hr.π j + Hr.N - 1 = (Hr.π j + 1) + (Hr.N - 2) by omega] at h
  exact mod_add_ne (y := Hr.π j + 1) (by omega) (by omega) h

/-! ### 位置 -/

lemma dd_pos (j : Fin n) : 1 ≤ Hr.dd j := by
  unfold dd
  have hv := Pairing.val_finRotate j
  split_ifs with h
  · rw [Nat.mod_eq_of_lt h] at hv
    have : j < finRotate n j := by rw [Fin.lt_iff_val_lt_val, hv]; omega
    have := Hr.π_mono this
    omega
  · have := Hr.π_lt j; omega

lemma r_end (j : Fin n) : Hr.r (Hr.π j + Hr.dd j) = Hr.c (finRotate n j) := by
  unfold dd c
  have hv := Pairing.val_finRotate j
  split_ifs with h
  · rw [Nat.mod_eq_of_lt h] at hv
    have : j < finRotate n j := by rw [Fin.lt_iff_val_lt_val, hv]; omega
    have := Hr.π_mono this
    congr 1; omega
  · have := Hr.π_lt j
    rw [show Hr.π j + (Hr.π (finRotate n j) + Hr.N - Hr.π j) = Hr.π (finRotate n j) + Hr.N by
      omega, Hr.r_per]

lemma r_end_pred (j : Fin n) : Hr.r (Hr.π j + Hr.dd j - 1) = Hr.Pv (finRotate n j) := by
  have h1 := Hr.dd_pos j
  unfold Pv
  rw [Hr.r_eq_iff]
  have e := Hr.r_end j
  unfold c at e
  rw [Hr.r_eq_iff] at e
  have hN := Hr.hN
  have : (Hr.π j + Hr.dd j - 1 + 1) % Hr.N = (Hr.π (finRotate n j) + Hr.N - 1 + 1) % Hr.N := by
    rw [show Hr.π j + Hr.dd j - 1 + 1 = Hr.π j + Hr.dd j by omega,
      show Hr.π (finRotate n j) + Hr.N - 1 + 1 = Hr.π (finRotate n j) + 1 * Hr.N by omega,
      Nat.add_mul_mod_self_right, e]
  -- 消去 `+1`
  rw [Nat.add_mod, Nat.add_mod (Hr.π (finRotate n j) + Hr.N - 1)] at this
  have hlt1 := Nat.mod_lt (Hr.π j + Hr.dd j - 1) (show 0 < Hr.N by omega)
  have hlt2 := Nat.mod_lt (Hr.π (finRotate n j) + Hr.N - 1) (show 0 < Hr.N by omega)
  have h1N : 1 % Hr.N = 1 := Nat.mod_eq_of_lt (by omega)
  rw [h1N] at this
  set a := (Hr.π j + Hr.dd j - 1) % Hr.N
  set b := (Hr.π (finRotate n j) + Hr.N - 1) % Hr.N
  by_cases ha : a + 1 < Hr.N <;> by_cases hb : b + 1 < Hr.N
  · rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this; omega
  · rw [Nat.mod_eq_of_lt ha, show b + 1 = Hr.N by omega, Nat.mod_self] at this; omega
  · rw [show a + 1 = Hr.N by omega, Nat.mod_self, Nat.mod_eq_of_lt hb] at this; omega
  · omega

/-- 两个相邻接头之间的环点不是接头。 -/
lemma not_junction (j : Fin n) {k : ℕ} (hk0 : 0 < k) (hk : k < Hr.dd j) (j' : Fin n) :
    (Hr.π j + k) % Hr.N ≠ Hr.π j' := by
  intro h
  have hv := Pairing.val_finRotate j
  have hlt := Hr.π_lt j
  unfold dd at hk
  split_ifs at hk with hj
  · rw [Nat.mod_eq_of_lt hj] at hv
    have hjn : j < finRotate n j := by rw [Fin.lt_iff_val_lt_val, hv]; omega
    have hπn := Hr.π_lt (finRotate n j)
    rw [Nat.mod_eq_of_lt (by omega)] at h
    have h1 : j < j' := Hr.π_mono.lt_iff_lt.1 (by omega)
    have h2 : j' < finRotate n j := Hr.π_mono.lt_iff_lt.1 (by omega)
    rw [Fin.lt_iff_val_lt_val] at h1 h2
    omega
  · have hjl : (j : ℕ) = n - 1 := by have := j.isLt; omega
    have hv0 : ((finRotate n j : Fin n) : ℕ) = 0 := by
      rw [hv, hjl, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 (NeZero.ne n)), Nat.mod_self]
    by_cases hp : Hr.π j + k < Hr.N
    · rw [Nat.mod_eq_of_lt hp] at h
      have h1 : j < j' := Hr.π_mono.lt_iff_lt.1 (by omega)
      rw [Fin.lt_iff_val_lt_val] at h1
      have := j'.isLt; omega
    · have hπ0 := Hr.π_lt (finRotate n j)
      have e : (Hr.π j + k) % Hr.N = Hr.π j + k - Hr.N := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [e] at h
      have h1 : j' < finRotate n j := Hr.π_mono.lt_iff_lt.1 (by omega)
      rw [Fin.lt_iff_val_lt_val, hv0] at h1
      omega

/-! ### 沿环、沿辐条走 -/

lemma arc (j : Fin n) : Q.DartOnFace (Hr.c j) (Hr.Nx j) (Hr.Pv (finRotate n j)) (Hr.c (finRotate n j)) := by
  have hd := Hr.dd_pos j
  have hN := Hr.hN
  have hw := walk_deg2 Q (fun k => Hr.r (Hr.π j + k)) (Hr.dd j) hd
    (fun i _ => by
      show Q.adj (Hr.r (Hr.π j + i)) (Hr.r (Hr.π j + (i + 1)))
      rw [← Nat.add_assoc]; exact Hr.r_adj _)
    (fun i hi0 hi => by
      refine ⟨?_, fun u hu => ?_⟩
      · show Hr.r (Hr.π j + (i - 1)) ≠ Hr.r (Hr.π j + (i + 1))
        intro h
        rw [Hr.r_eq_iff, show Hr.π j + (i + 1) = (Hr.π j + (i - 1)) + 2 by omega] at h
        exact mod_add_ne (by omega) (by omega) h.symm
      · show u = Hr.r (Hr.π j + (i - 1)) ∨ u = Hr.r (Hr.π j + (i + 1))
        rcases Hr.r_nb _ u hu with h1 | h1 | ⟨j', hj', -⟩
        · left
          rw [h1, show Hr.π j + i + Hr.N - 1 = Hr.π j + (i - 1) + Hr.N by omega, Hr.r_per]
        · right; rw [h1, Nat.add_assoc]
        · exact absurd hj' (Hr.not_junction j hi0 hi j'))
  have e1 : Hr.r (Hr.π j + 0) = Hr.c j := by simp [c]
  have e2 : Hr.r (Hr.π j + 1) = Hr.Nx j := rfl
  have e3 : Hr.r (Hr.π j + (Hr.dd j - 1)) = Hr.Pv (finRotate n j) := by
    rw [← Hr.r_end_pred j]; congr 1; omega
  have e4 : Hr.r (Hr.π j + Hr.dd j) = Hr.c (finRotate n j) := Hr.r_end j
  rw [e1, e2, e3, e4] at hw
  exact hw

lemma spoke_fwd (j : Fin n) : Q.DartOnFace (t j) (Hr.sp j 1) (Hr.w j) (Hr.c j) := by
  have := walk_deg2 Q (Hr.sp j) (Hr.len j) (Hr.len_pos j) (fun i hi => Hr.sp_adj j i hi)
    (fun i hi0 hi => Hr.sp_int j i hi0 hi)
  rwa [Hr.sp_zero, Hr.sp_len] at this

lemma spoke_bwd (j : Fin n) : Q.DartOnFace (Hr.c j) (Hr.w j) (Hr.sp j 1) (t j) := by
  have hl := Hr.len_pos j
  have hw := walk_deg2 Q (fun k => Hr.sp j (Hr.len j - k)) (Hr.len j) hl
    (fun i hi => by
      show Q.adj (Hr.sp j (Hr.len j - i)) (Hr.sp j (Hr.len j - (i + 1)))
      have := Hr.sp_adj j (Hr.len j - (i + 1)) (by omega)
      rw [show Hr.len j - (i + 1) + 1 = Hr.len j - i by omega] at this
      exact Q.adj_symm this)
    (fun i hi0 hi => by
      obtain ⟨hne, hnb⟩ := Hr.sp_int j (Hr.len j - i) (by omega) (by omega)
      have e1 : Hr.len j - (i - 1) = Hr.len j - i + 1 := by omega
      have e2 : Hr.len j - (i + 1) = Hr.len j - i - 1 := by omega
      refine ⟨?_, fun u hu => ?_⟩
      · show Hr.sp j (Hr.len j - (i - 1)) ≠ Hr.sp j (Hr.len j - (i + 1))
        rw [e1, e2]; exact hne.symm
      · show u = Hr.sp j (Hr.len j - (i - 1)) ∨ u = Hr.sp j (Hr.len j - (i + 1))
        rw [e1, e2]
        rcases hnb u hu with h | h
        · exact Or.inr h
        · exact Or.inl h)
  have e1 : Hr.sp j (Hr.len j - 0) = Hr.c j := by rw [Nat.sub_zero, Hr.sp_len]; rfl
  have e2 : Hr.sp j (Hr.len j - 1) = Hr.w j := rfl
  have e3 : Hr.sp j (Hr.len j - (Hr.len j - 1)) = Hr.sp j 1 := by congr 1; omega
  have e4 : Hr.sp j (Hr.len j - Hr.len j) = t j := by rw [Nat.sub_self, Hr.sp_zero]
  rw [e1, e2, e3, e4] at hw
  exact hw

/-! ### 接头处的两种轮换 -/

lemma rot_c_cases (j : Fin n) :
    (Q.rot (Hr.c j) (Hr.w j) = Hr.Nx j ∧ Q.rot (Hr.c j) (Hr.Nx j) = Hr.Pv j ∧
      Q.rot (Hr.c j) (Hr.Pv j) = Hr.w j) ∨
    (Q.rot (Hr.c j) (Hr.w j) = Hr.Pv j ∧ Q.rot (Hr.c j) (Hr.Pv j) = Hr.Nx j ∧
      Q.rot (Hr.c j) (Hr.Nx j) = Hr.w j) :=
  rot_deg3 Q (Q.adj_symm (Hr.adj_w_c j)) (Hr.adj_c_Nx j) (Hr.adj_c_Pv j)
    (Hr.w_off j _) (Hr.w_off j _) (Hr.Pv_ne_Nx j).symm
    (fun u hu => by
      rcases Hr.c_nb j u hu with h | h | h
      · exact Or.inr (Or.inr h)
      · exact Or.inr (Or.inl h)
      · exact Or.inl h)

/-- 全部接头都取第一种轮换时，相邻端点同面。 -/
theorem face_of_plus (hplus : ∀ j, Q.rot (Hr.c j) (Hr.w j) = Hr.Nx j) (j : Fin n) :
    Q.DartOnFace (t j) (Hr.sp j 1) (Hr.sp (finRotate n j) 1) (t (finRotate n j)) := by
  set jn := finRotate n j
  have h1 := Hr.spoke_fwd j
  have h2 : Q.DartOnFace (Hr.w j) (Hr.c j) (Hr.c j) (Hr.Nx j) := ⟨1, by
    show (Hr.c j, Q.rot (Hr.c j) (Hr.w j)) = _; rw [hplus j]⟩
  have h3 := Hr.arc j
  have hP : Q.rot (Hr.c jn) (Hr.Pv jn) = Hr.w jn := by
    rcases Hr.rot_c_cases jn with h | h
    · exact h.2.2
    · exact absurd (h.1.symm.trans (hplus jn)) (Hr.Pv_ne_Nx jn)
  have h4 : Q.DartOnFace (Hr.Pv jn) (Hr.c jn) (Hr.c jn) (Hr.w jn) := ⟨1, by
    show (Hr.c jn, Q.rot (Hr.c jn) (Hr.Pv jn)) = _; rw [hP]⟩
  have h5 := Hr.spoke_bwd jn
  exact Q.dartOnFace_trans h1 (Q.dartOnFace_trans h2 (Q.dartOnFace_trans h3
    (Q.dartOnFace_trans h4 h5)))

/-! ### 两侧函数统一朝向 -/

/-- 外环的边集。 -/
def ringE (u v : V) : Prop :=
  ∃ i, i < Hr.N ∧ ((u = Hr.r i ∧ v = Hr.r (i + 1)) ∨ (u = Hr.r (i + 1) ∧ v = Hr.r i))

lemma ringE_symm {u v : V} (h : Hr.ringE u v) : Hr.ringE v u := by
  obtain ⟨i, hi, h | h⟩ := h
  · exact ⟨i, hi, Or.inr ⟨h.2, h.1⟩⟩
  · exact ⟨i, hi, Or.inl ⟨h.2, h.1⟩⟩

lemma ringE_adj {u v : V} (h : Hr.ringE u v) : Q.adj u v := by
  obtain ⟨i, -, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := h
  · exact Hr.r_adj i
  · exact Q.adj_symm (Hr.r_adj i)

lemma ringE_left {u v : V} (h : Hr.ringE u v) : ∃ k, u = Hr.r k := by
  obtain ⟨i, -, ⟨rfl, -⟩ | ⟨rfl, -⟩⟩ := h
  · exact ⟨i, rfl⟩
  · exact ⟨i + 1, rfl⟩

lemma ringE_Pv_c (j : Fin n) : Hr.ringE (Hr.Pv j) (Hr.c j) := by
  have hN := Hr.hN
  refine ⟨(Hr.π j + Hr.N - 1) % Hr.N, Nat.mod_lt _ (by omega), Or.inl ⟨?_, ?_⟩⟩
  · rw [Pv, Hr.r_mod (Hr.π j + Hr.N - 1)]
  · rw [c, Hr.r_eq_iff]
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
      show Hr.π j + Hr.N - 1 + 1 = Hr.π j + 1 * Hr.N by omega, Nat.add_mul_mod_self_right]

lemma ringE_even (v : V) : Even ((Q.verts.filter fun u => Hr.ringE v u).card) := by
  have hN := Hr.hN
  by_cases hv : ∃ i₀, i₀ < Hr.N ∧ v = Hr.r i₀
  · obtain ⟨i₀, hi₀, rfl⟩ := hv
    have hset : (Q.verts.filter fun u => Hr.ringE (Hr.r i₀) u) =
        {Hr.r (i₀ + Hr.N - 1), Hr.r (i₀ + 1)} := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨-, i, hi, ⟨h1, rfl⟩ | ⟨h1, rfl⟩⟩
        · right
          rw [Hr.r_eq_iff, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hi₀] at h1
          rw [← h1]
        · left
          rw [Hr.r_eq_iff, Nat.mod_eq_of_lt hi₀] at h1
          rw [Hr.r_eq_iff, Nat.mod_eq_of_lt hi]
          by_cases hlt : i + 1 < Hr.N
          · rw [Nat.mod_eq_of_lt hlt] at h1
            rw [h1, show i + 1 + Hr.N - 1 = i + 1 * Hr.N by omega, Nat.add_mul_mod_self_right,
              Nat.mod_eq_of_lt hi]
          · rw [show i + 1 = Hr.N by omega, Nat.mod_self] at h1
            rw [h1, zero_add, Nat.mod_eq_of_lt (by omega)]
            omega
      · rintro (rfl | rfl)
        · refine ⟨Q.adj_mem' (Hr.adj_c_Pv' i₀), ?_⟩
          exact Hr.ringE_symm ⟨(i₀ + Hr.N - 1) % Hr.N, Nat.mod_lt _ (by omega), Or.inl
            ⟨Hr.r_mod _, by rw [Hr.r_eq_iff, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
              show i₀ + Hr.N - 1 + 1 = i₀ + 1 * Hr.N by omega, Nat.add_mul_mod_self_right]⟩⟩
        · exact ⟨Q.adj_mem' (Hr.r_adj i₀), i₀, hi₀, Or.inl ⟨rfl, rfl⟩⟩
    rw [hset, Finset.card_pair]
    · exact even_two
    · intro h
      rw [Hr.r_eq_iff, show i₀ + Hr.N - 1 = (i₀ + 1) + (Hr.N - 2) by omega] at h
      exact mod_add_ne (y := i₀ + 1) (by omega) (by omega) h
  · push Not at hv
    have : (Q.verts.filter fun u => Hr.ringE v u) = ∅ := by
      ext u
      simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
      intro _ h
      obtain ⟨k, hk⟩ := Hr.ringE_left h
      rw [Hr.r_mod k] at hk
      exact hv _ (Nat.mod_lt _ (by omega)) hk
    rw [this]; exact ⟨0, rfl⟩

/-- 接头 `j` 取第一种轮换。 -/
def Plus (j : Fin n) : Prop := Q.rot (Hr.c j) (Hr.w j) = Hr.Nx j

lemma reach_spoke (j : Fin n) (i : ℕ) (hi : i < Hr.len j) :
    Q.ReachIn {v | ∀ k, v ≠ Hr.r k} (t j) (Hr.sp j i) := by
  induction i with
  | zero => rw [Hr.sp_zero]; exact Relation.ReflTransGen.refl
  | succ i ih =>
    refine (ih (by omega)).tail ⟨Hr.sp_adj j i (by omega), Hr.sp_off j i (by omega),
      Hr.sp_off j (i + 1) hi⟩

lemma iterate_reach (j j' : Fin n) : ∃ m : ℕ, (finRotate n ^ m) j = j' := by
  refine ⟨(j'.val + (n - j.val)) % n, ?_⟩
  apply Fin.ext
  rw [Pairing.val_rot]
  rw [Nat.add_mod_mod, ← Nat.add_assoc, Nat.add_comm j.val j'.val, Nat.add_assoc,
    Nat.add_sub_cancel' j.isLt.le, Nat.add_mod_right, Nat.mod_eq_of_lt j'.isLt]

/-- **全取同一种轮换**。 -/
theorem plus_or_minus : (∀ j, Hr.Plus j) ∨ (∀ j, Q.rot (Hr.c j) (Hr.w j) = Hr.Pv j) := by
  obtain ⟨s, hface, hflip⟩ := Q.jordan Hr.ringE (fun h => Hr.ringE_symm h) (fun h => Hr.ringE_adj h)
    Hr.ringE_even
  -- 环外的边不在 `E` 中
  have hnr : ∀ {v u}, (∀ k, v ≠ Hr.r k) → Q.adj v u → s v u = s u v := by
    intro v u hv h
    by_contra hne
    obtain ⟨k, hk⟩ := Hr.ringE_left ((hflip h).1 hne)
    exact hv k hk
  have hrot : ∀ {v u u'}, (∀ k, v ≠ Hr.r k) → Q.adj v u → Q.adj v u' → s v u = s v u' := by
    intro v u u' hv hu hu'
    obtain ⟨m, hm⟩ := Q.rot_orbit hu hu'
    rw [← hm]
    clear hm
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [ih, Function.iterate_succ_apply']
      have hx := Q.rot_iterate_adj hu m
      rw [hface (Q.adj_symm hx), hnr hv hx]
  have hreach : ∀ {a b ua ub}, Q.ReachIn {v | ∀ k, v ≠ Hr.r k} a b → (∀ k, a ≠ Hr.r k) →
      Q.adj a ua → Q.adj b ub → s a ua = s b ub := by
    intro a b ua ub hab ha hua hub
    induction hab generalizing ub with
    | refl => exact hrot ha hua hub
    | @tail x y _ hxy ih =>
      rw [ih hxy.1, hnr hxy.2.1 hxy.1]
      exact hrot hxy.2.2 (Q.adj_symm hxy.1) hub
  -- 公共值
  set j₀ : Fin n := ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩ with hj₀
  have ht0 : ∀ k, t j₀ ≠ Hr.r k := by
    intro k h
    have := Hr.sp_off j₀ 0 (by have := Hr.len_pos j₀; omega) k
    rw [Hr.sp_zero] at this; exact this h
  have hadj0 : Q.adj (t j₀) (Hr.sp j₀ 1) := by
    have := Hr.sp_adj j₀ 0 (by have := Hr.len_pos j₀; omega); rwa [Hr.sp_zero] at this
  have hκ : ∀ j, s (Hr.w j) (Hr.c j) = s (t j₀) (Hr.sp j₀ 1) := by
    intro j
    have h1 : Q.ReachIn {v | ∀ k, v ≠ Hr.r k} (t j₀) (Hr.w j) := by
      have := Hr.conn j
      refine this.trans (Hr.reach_spoke j _ (by have := Hr.len_pos j; omega))
    exact (hreach h1 ht0 hadj0 (Hr.adj_w_c j)).symm
  -- 第一种轮换向后传
  have hprop : ∀ j, Hr.Plus j → Hr.Plus (finRotate n j) := by
    intro j hj
    by_contra hn
    set jn := finRotate n j
    have h1 : s (Hr.c j) (Hr.Nx j) = s (t j₀) (Hr.sp j₀ 1) := by
      have := hface (Hr.adj_w_c j)
      unfold Plus at hj
      rw [hj] at this
      rw [this, hκ j]
    have h2 : s (Hr.Pv jn) (Hr.c jn) = s (t j₀) (Hr.sp j₀ 1) := by
      rw [side_dartOnFace Q hface (Hr.adj_c_Nx j) (Hr.arc j), h1]
    have h3 : s (Hr.c jn) (Hr.Pv jn) = s (t j₀) (Hr.sp j₀ 1) := by
      rcases Hr.rot_c_cases jn with h | h
      · exact absurd h.1 hn
      · have := hface (Hr.adj_w_c jn)
        rw [h.1] at this
        rw [this, hκ jn]
    have := (hflip (Q.adj_symm (Hr.adj_c_Pv jn))).2 (Hr.ringE_Pv_c jn)
    rw [h2, h3] at this
    exact this rfl
  have hall : ∀ j m, Hr.Plus j → Hr.Plus ((finRotate n ^ m) j) := by
    intro j m hj
    induction m with
    | zero => simpa using hj
    | succ m ih => rw [pow_succ', Equiv.Perm.mul_apply]; exact hprop _ ih
  by_cases hp : Hr.Plus j₀
  · left
    intro j
    obtain ⟨m, hm⟩ := iterate_reach j₀ j
    rw [← hm]; exact hall j₀ m hp
  · right
    intro j
    rcases Hr.rot_c_cases j with h | h
    · exfalso
      obtain ⟨m, hm⟩ := iterate_reach j j₀
      exact hp (hm ▸ hall j m h.1)
    · exact h.1

/-- 镜像图上的同一组数据。 -/
def toMirror : RingHyp Q.mirror t := { Hr with }

/-- **外环强制端点次序**：在 `Q` 或其镜像中，相邻端点的辐条半边同面。 -/
theorem exists_face : ∃ Q' : PGraph V, Q'.verts = Q.verts ∧ Q'.adj = Q.adj ∧
    ∀ j, Q'.DartOnFace (t j) (Hr.sp j 1) (Hr.sp (finRotate n j) 1) (t (finRotate n j)) := by
  rcases Hr.plus_or_minus with h | h
  · exact ⟨Q, rfl, rfl, Hr.face_of_plus h⟩
  · refine ⟨Q.mirror, rfl, rfl, ?_⟩
    have hm : ∀ j, Q.mirror.rot (Hr.toMirror.c j) (Hr.toMirror.w j) = Hr.toMirror.Nx j := by
      intro j
      show Q.rotInv (Hr.c j) (Hr.w j) = Hr.Nx j
      rcases Hr.rot_c_cases j with h' | h'
      · exact absurd (h'.1.symm.trans (h j)) (Hr.Pv_ne_Nx j).symm
      · rw [← h'.2.2, Q.rotInv_rot (Hr.adj_c_Nx j)]
    exact Hr.toMirror.face_of_plus hm

end RingHyp

end FiveDisc

end GNW
