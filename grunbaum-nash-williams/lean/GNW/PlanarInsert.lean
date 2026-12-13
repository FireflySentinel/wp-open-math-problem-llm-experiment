module

public import GNW.PlanarBasic

@[expose] public section

/-!
# 在面内加边；镜像

`insertEdge`：在同一个面上的两个角之间加一条边。`a` 处的角在邻点 `a'` 之后（`a'` 与 `rot a a'`
之间），`b` 处的角在邻点 `b'` 之后；两角同在一面即 `DartOnFace a' a b' b`。
新旋转：`rot a a' = b`、`rot a b = (旧) rot a a'`、`rot b b' = a`、`rot b a = (旧) rot b b'`，其余不变。
`insertPendant`：加一个新点 `a`（不在 `verts` 中）与边 `ab`，放在 `b` 处邻点 `b'` 之后的角里。
`mirror`：反转定向（`rot` 换成 `rotInv`），面反向。所有者：b 组 I。
-/

open Classical

namespace GNW

/-! ## 在轮换中插入一个元素 -/

/-- 在 `x` 之后插入 `y`：`x ↦ y ↦ f x`，其余照 `f`。 -/
noncomputable def cycIns {V : Type*} (f : V → V) (x y u : V) : V :=
  if u = x then y else if u = y then f x else f u

section cycIns

variable {V : Type*} {S : V → Prop} {f : V → V} {x y : V}

lemma cycIns_mem (hS : ∀ {u}, S u → S (f u)) (hx : S x) {u : V} (hu : S u ∨ u = y) :
    S (cycIns f x y u) ∨ cycIns f x y u = y := by
  unfold cycIns
  split_ifs with h1 h2
  · exact Or.inr rfl
  · exact Or.inl (hS hx)
  · rcases hu with hu | hu
    · exact Or.inl (hS hu)
    · exact absurd hu h2

lemma cycIns_inj (hS : ∀ {u}, S u → S (f u)) (hinj : ∀ {u w}, S u → S w → f u = f w → u = w)
    (hx : S x) (hy : ¬ S y) {u w : V} (hu : S u ∨ u = y) (hw : S w ∨ w = y)
    (h : cycIns f x y u = cycIns f x y w) : u = w := by
  have hfx : S (f x) := hS hx
  have key : ∀ {u}, S u ∨ u = y → u ≠ y → S u := fun hu hne => hu.resolve_right hne
  unfold cycIns at h
  by_cases hux : u = x
  · by_cases hwx : w = x
    · rw [hux, hwx]
    · exfalso
      rw [if_pos hux, if_neg hwx] at h
      by_cases hwy : w = y
      · rw [if_pos hwy] at h; exact hy (h ▸ hfx)
      · rw [if_neg hwy] at h; exact hy (h ▸ hS (key hw hwy))
  · by_cases hwx : w = x
    · exfalso
      rw [if_neg hux, if_pos hwx] at h
      by_cases huy : u = y
      · rw [if_pos huy] at h; exact hy (h.symm ▸ hfx)
      · rw [if_neg huy] at h; exact hy (h.symm ▸ hS (key hu huy))
    · rw [if_neg hux, if_neg hwx] at h
      by_cases huy : u = y
      · by_cases hwy : w = y
        · rw [huy, hwy]
        · rw [if_pos huy, if_neg hwy] at h
          exact absurd (hinj hx (key hw hwy) h).symm hwx
      · by_cases hwy : w = y
        · rw [if_neg huy, if_pos hwy] at h
          exact absurd (hinj (key hu huy) hx h) hux
        · rw [if_neg huy, if_neg hwy] at h
          exact hinj (key hu huy) (key hw hwy) h

lemma cycIns_iterate_mem (hS : ∀ {u}, S u → S (f u)) {u : V} (hu : S u) (n : ℕ) : S (f^[n] u) := by
  induction n with
  | zero => simpa using hu
  | succ n ih => rw [Function.iterate_succ_apply']; exact hS ih

lemma cycIns_orbit (hS : ∀ {u}, S u → S (f u)) (horb : ∀ {u w}, S u → S w → ∃ n, f^[n] u = w)
    (hx : S x) (hy : ¬ S y) {u w : V} (hu : S u ∨ u = y) (hw : S w ∨ w = y) :
    ∃ n, (cycIns f x y)^[n] u = w := by
  set g := cycIns f x y with hg
  have hfx : S (f x) := hS hx
  have hxy : x ≠ y := fun e => hy (e ▸ hx)
  have gx : g x = y := by simp [hg, cycIns]
  have gy : g y = f x := by simp [hg, cycIns, hxy.symm]
  have step : ∀ {u}, S u → ∃ k, g^[k] u = f u := by
    intro u hu
    by_cases hux : u = x
    · refine ⟨2, ?_⟩
      simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, hux, gx, gy]
    · refine ⟨1, ?_⟩
      have huy : u ≠ y := fun e => hy (e ▸ hu)
      simp [hg, cycIns, hux, huy]
  have lift : ∀ n {u}, S u → ∃ k, g^[k] u = f^[n] u := by
    intro n
    induction n with
    | zero => intro u _; exact ⟨0, rfl⟩
    | succ n ih =>
      intro u hu
      obtain ⟨k, hk⟩ := ih hu
      obtain ⟨k', hk'⟩ := step (cycIns_iterate_mem (S := S) (f := f) hS hu n)
      refine ⟨k' + k, ?_⟩
      rw [Function.iterate_add_apply, hk, hk', Function.iterate_succ_apply']
  have reach : ∀ {u w}, S u → S w → ∃ k, g^[k] u = w := by
    intro u w hu hw
    obtain ⟨n, hn⟩ := horb hu hw
    obtain ⟨k, hk⟩ := lift n hu
    exact ⟨k, hk.trans hn⟩
  rcases hu with hu | rfl
  · rcases hw with hw | rfl
    · exact reach hu hw
    · obtain ⟨k, hk⟩ := reach hu hx
      exact ⟨k + 1, by rw [Function.iterate_succ_apply', hk, gx]⟩
  · rcases hw with hw | rfl
    · obtain ⟨k, hk⟩ := reach hfx hw
      exact ⟨k + 1, by rw [Function.iterate_succ_apply, gy, hk]⟩
    · exact ⟨0, rfl⟩

end cycIns

namespace PGraph

variable {V : Type*} (P : PGraph V)

/-! ## 面置换的基本事实（原图） -/

lemma ins_dartSeq_succ (u v : V) (n : ℕ) :
    P.dartSeq u v (n + 1) = ((P.dartSeq u v n).2, P.rot (P.dartSeq u v n).2 (P.dartSeq u v n).1) :=
  rfl

lemma ins_dartSeq_add (u v : V) (n k : ℕ) :
    P.dartSeq u v (n + k) = P.dartSeq (P.dartSeq u v n).1 (P.dartSeq u v n).2 k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [← Nat.add_assoc, ins_dartSeq_succ, ih, ins_dartSeq_succ]

lemma ins_dartSeq_adj {u v : V} (h : P.adj u v) (n : ℕ) :
    P.adj (P.dartSeq u v n).1 (P.dartSeq u v n).2 := by
  induction n with
  | zero => exact h
  | succ n ih => exact P.rot_adj (P.adj_symm ih)

/-- 面置换在半边上单射。 -/
lemma ins_succ_inj {p q p' q' : V} (h : P.adj p q) (h' : P.adj p' q')
    (e : (q, P.rot q p) = (q', P.rot q' p')) : (p, q) = (p', q') := by
  obtain ⟨rfl, e2⟩ := Prod.mk.inj e
  rw [P.rot_inj (P.adj_symm h) (P.adj_symm h') e2]

lemma ins_dartSeq_cancel {u v : V} (h : P.adj u v) (p : ℕ) :
    ∀ i, P.dartSeq u v (i + p) = P.dartSeq u v i → P.dartSeq u v p = (u, v) := by
  intro i
  induction i with
  | zero => intro e; rw [Nat.zero_add] at e; exact e
  | succ i ih =>
    intro e
    apply ih
    rw [Nat.add_right_comm, ins_dartSeq_succ, ins_dartSeq_succ] at e
    exact P.ins_succ_inj (P.ins_dartSeq_adj h _) (P.ins_dartSeq_adj h _) e

/-- 半边的面轨道是周期的。 -/
lemma ins_dartSeq_period {u v : V} (h : P.adj u v) : ∃ p, 0 < p ∧ P.dartSeq u v p = (u, v) := by
  have hmaps : ∀ n ∈ Finset.range ((P.verts ×ˢ P.verts).card + 1),
      P.dartSeq u v n ∈ P.verts ×ˢ P.verts := by
    intro n _
    have := P.ins_dartSeq_adj h n
    exact Finset.mem_product.2 ⟨P.adj_mem this, P.adj_mem' this⟩
  obtain ⟨i, -, j, -, hij, e⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (by simp) hmaps
  rcases lt_or_gt_of_ne hij with hlt | hlt
  · refine ⟨j - i, by omega, P.ins_dartSeq_cancel h (j - i) i ?_⟩
    rw [Nat.add_sub_cancel' hlt.le]; exact e.symm
  · refine ⟨i - j, by omega, P.ins_dartSeq_cancel h (i - j) j ?_⟩
    rw [Nat.add_sub_cancel' hlt.le]; exact e

lemma ins_dartSeq_mul_add {u v : V} {p : ℕ} (hp : P.dartSeq u v p = (u, v)) (q r : ℕ) :
    P.dartSeq u v (p * q + r) = P.dartSeq u v r := by
  induction q with
  | zero => simp
  | succ q ih => rw [Nat.mul_succ, Nat.add_right_comm, Nat.add_comm, ins_dartSeq_add, hp, ih]

lemma ins_dartSeq_mod {u v : V} {p : ℕ} (hp : P.dartSeq u v p = (u, v)) (n : ℕ) :
    P.dartSeq u v n = P.dartSeq u v (n % p) := by
  conv_lhs => rw [← Nat.div_add_mod n p]
  exact P.ins_dartSeq_mul_add hp _ _

/-- 同面关系对称。 -/
lemma ins_dartOnFace_symm {u v a b : V} (h : P.adj u v) (hf : P.DartOnFace u v a b) :
    P.DartOnFace a b u v := by
  obtain ⟨k, hk⟩ := hf
  obtain ⟨p, hp0, hp⟩ := P.ins_dartSeq_period h
  refine ⟨p * (k + 1) - k, ?_⟩
  have hle : k ≤ p * (k + 1) := by nlinarith
  have := P.ins_dartSeq_add u v k (p * (k + 1) - k)
  rw [Nat.add_sub_cancel' hle, hk] at this
  rw [← this, ← Nat.add_zero (p * (k + 1)), P.ins_dartSeq_mul_add hp]
  rfl

/-- 同面关系传递。 -/
lemma ins_dartOnFace_trans {u v a b c d : V} (h1 : P.DartOnFace u v a b)
    (h2 : P.DartOnFace a b c d) : P.DartOnFace u v c d := by
  obtain ⟨k, hk⟩ := h1
  obtain ⟨l, hl⟩ := h2
  exact ⟨k + l, by rw [ins_dartSeq_add, hk, hl]⟩

lemma ins_dartOnFace_refl (u v : V) : P.DartOnFace u v u v := ⟨0, rfl⟩

/-- 从 `(x, y)` 第一次走到 `(p, q) ≠ (x, y)` 之前不会回到 `(x, y)`。 -/
lemma ins_dartSeq_noReturn {x y p q : V} {m : ℕ} (hm : P.dartSeq x y m = (p, q))
    (hne : (p, q) ≠ (x, y)) (hmin : ∀ t, 0 < t → t < m → P.dartSeq x y t ≠ (p, q))
    {t : ℕ} (ht0 : 0 < t) (htm : t < m) : P.dartSeq x y t ≠ (x, y) := by
  intro e
  have hmod := P.ins_dartSeq_mod e m
  rw [hm] at hmod
  have hlt : m % t < t := Nat.mod_lt _ ht0
  rcases Nat.eq_zero_or_pos (m % t) with h0 | hpos
  · rw [h0] at hmod; exact hne hmod
  · exact hmin _ hpos (by omega) hmod.symm

/-- 两侧函数在面上取常值。 -/
lemma ins_side_dartSeq {s : V → V → Bool} (hface : ∀ {u v}, P.adj u v → s v (P.rot v u) = s u v)
    {u v : V} (h : P.adj u v) (n : ℕ) : s (P.dartSeq u v n).1 (P.dartSeq u v n).2 = s u v := by
  induction n with
  | zero => rfl
  | succ n ih => rw [ins_dartSeq_succ]; exact (hface (P.ins_dartSeq_adj h n)).trans ih

/-- 只依赖旋转：旋转相同的两个平面图有相同的面置换。 -/
lemma ins_dartSeq_congr {Q : PGraph V} (h : P.rot = Q.rot) (u v : V) (n : ℕ) :
    P.dartSeq u v n = Q.dartSeq u v n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [ins_dartSeq_succ, ins_dartSeq_succ, ih, h]

/-! ## 计数 -/

lemma ins_card_filter_xor (s : Finset V) (p q r c : V → Prop) [DecidablePred p]
    [DecidablePred q] [DecidablePred r] [DecidablePred c] (hr : ∀ x, r x ↔ ¬ (p x ↔ q x))
    (hc : ∀ x, c x ↔ p x ∧ q x) :
    (s.filter r).card + 2 * (s.filter c).card = (s.filter p).card + (s.filter q).card := by
  simp only [Finset.card_filter, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  have h1 := hr x
  have h2 := hc x
  by_cases hp : p x <;> by_cases hq : q x <;> by_cases hrx : r x <;> by_cases hcx : c x <;>
    simp [hp, hq, hrx, hcx] at h1 h2 ⊢

lemma ins_even_filter_xor (s : Finset V) (p q r : V → Prop) [DecidablePred p] [DecidablePred q]
    [DecidablePred r] (hr : ∀ x, r x ↔ ¬ (p x ↔ q x)) (hp : Even (s.filter p).card)
    (hq : Even (s.filter q).card) : Even (s.filter r).card := by
  have := ins_card_filter_xor s p q r (fun x => p x ∧ q x) hr (fun _ => Iff.rfl)
  rw [Nat.even_iff] at hp hq ⊢
  omega

/-! ## 面内加边：数据与旋转公理 -/

/-- 加边 `ab` 后的相邻关系。 -/
def insAdj (a b : V) (u v : V) : Prop := P.adj u v ∨ (u = a ∧ v = b) ∨ (u = b ∧ v = a)

/-- 加边后的旋转：在 `a` 处把 `b` 插在 `a'` 之后，在 `b` 处把 `a` 插在 `b'` 之后。 -/
noncomputable def insRot (a b a' b' : V) (v u : V) : V :=
  if v = a then cycIns (P.rot a) a' b u else if v = b then cycIns (P.rot b) b' a u else P.rot v u

section insertEdgeData

variable {P} {a b a' b' : V}

lemma insAdj_symm {u v : V} (h : P.insAdj a b u v) : P.insAdj a b v u := by
  rcases h with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl (P.adj_symm h)
  · exact Or.inr (Or.inr ⟨h2, h1⟩)
  · exact Or.inr (Or.inl ⟨h2, h1⟩)

lemma insAdj_of_adj {u v : V} (h : P.adj u v) : P.insAdj a b u v := Or.inl h

lemma insAdj_ab : P.insAdj a b a b := Or.inr (Or.inl ⟨rfl, rfl⟩)

lemma insAdj_ba : P.insAdj a b b a := Or.inr (Or.inr ⟨rfl, rfl⟩)

lemma insAdj_at_a (hab : a ≠ b) (u : V) : P.insAdj a b a u ↔ P.adj a u ∨ u = b := by
  unfold insAdj
  constructor
  · rintro (h | ⟨-, h⟩ | ⟨h, -⟩)
    · exact Or.inl h
    · exact Or.inr h
    · exact absurd h hab
  · rintro (h | h)
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨rfl, h⟩)

lemma insAdj_at_b (hab : a ≠ b) (u : V) : P.insAdj a b b u ↔ P.adj b u ∨ u = a := by
  unfold insAdj
  constructor
  · rintro (h | ⟨h, -⟩ | ⟨-, h⟩)
    · exact Or.inl h
    · exact absurd h.symm hab
    · exact Or.inr h
  · rintro (h | h)
    · exact Or.inl h
    · exact Or.inr (Or.inr ⟨rfl, h⟩)

lemma insAdj_at_other {v : V} (hva : v ≠ a) (hvb : v ≠ b) (u : V) :
    P.insAdj a b v u ↔ P.adj v u := by
  unfold insAdj
  constructor
  · rintro (h | ⟨h, -⟩ | ⟨h, -⟩)
    · exact h
    · exact absurd h hva
    · exact absurd h hvb
  · exact Or.inl

lemma insRot_at_a (u : V) : P.insRot a b a' b' a u = cycIns (P.rot a) a' b u := by
  unfold insRot; rw [if_pos rfl]

lemma insRot_at_b (hab : a ≠ b) (u : V) : P.insRot a b a' b' b u = cycIns (P.rot b) b' a u := by
  unfold insRot; rw [if_neg (Ne.symm hab), if_pos rfl]

lemma insRot_at_other {v : V} (hva : v ≠ a) (hvb : v ≠ b) (u : V) :
    P.insRot a b a' b' v u = P.rot v u := by
  unfold insRot; rw [if_neg hva, if_neg hvb]

lemma insRot_a_a' : P.insRot a b a' b' a a' = b := by
  rw [insRot_at_a]; unfold cycIns; rw [if_pos rfl]

lemma insRot_a_b (hba' : b ≠ a') : P.insRot a b a' b' a b = P.rot a a' := by
  rw [insRot_at_a]; unfold cycIns; rw [if_neg hba', if_pos rfl]

lemma insRot_b_b' (hab : a ≠ b) : P.insRot a b a' b' b b' = a := by
  rw [insRot_at_b hab]; unfold cycIns; rw [if_pos rfl]

lemma insRot_b_a (hab : a ≠ b) (hab' : a ≠ b') : P.insRot a b a' b' b a = P.rot b b' := by
  rw [insRot_at_b hab]; unfold cycIns; rw [if_neg hab', if_pos rfl]

/-- 不在两个角上的旧半边，旋转不变。 -/
lemma insRot_old (hab : a ≠ b) (hnadj : ¬ P.adj a b) {u v : V} (h : P.adj u v)
    (h1 : ¬ (u = a' ∧ v = a)) (h2 : ¬ (u = b' ∧ v = b)) : P.insRot a b a' b' v u = P.rot v u := by
  by_cases hva : v = a
  · rw [hva] at h h1 ⊢
    rw [insRot_at_a]
    have hua' : u ≠ a' := fun e => h1 ⟨e, rfl⟩
    have hub : u ≠ b := by rintro rfl; exact hnadj (P.adj_symm h)
    unfold cycIns; rw [if_neg hua', if_neg hub]
  · by_cases hvb : v = b
    · rw [hvb] at h h2 ⊢
      rw [insRot_at_b hab]
      have hub' : u ≠ b' := fun e => h2 ⟨e, rfl⟩
      have hua : u ≠ a := by rintro rfl; exact hnadj h
      unfold cycIns; rw [if_neg hub', if_neg hua]
    · exact insRot_at_other hva hvb u

/-- 加边前后旋转对 `(a, a', b, b')` 与 `(b, b', a, a')` 对称。 -/
lemma insRot_swap (hab : a ≠ b) : P.insRot a b a' b' = P.insRot b a b' a' := by
  funext v u
  unfold insRot
  by_cases hva : v = a
  · rw [if_pos hva, if_neg (hva ▸ hab), if_pos hva]
  · rw [if_neg hva]
    by_cases hvb : v = b
    · rw [if_pos hvb, if_pos hvb]
    · rw [if_neg hvb, if_neg hvb, if_neg hva]

lemma insAdj_irrefl (hab : a ≠ b) (v : V) : ¬ P.insAdj a b v v := by
  rintro (h | ⟨h1, h2⟩ | ⟨h1, h2⟩)
  · exact P.adj_irrefl v h
  · exact hab (h1.symm.trans h2)
  · exact hab (h2.symm.trans h1)

lemma insRot_adj (hab : a ≠ b) (ha : P.adj a a') (hb : P.adj b b') {v u : V}
    (h : P.insAdj a b v u) : P.insAdj a b v (P.insRot a b a' b' v u) := by
  by_cases hva : v = a
  · rw [hva] at h ⊢
    rw [insAdj_at_a hab] at h ⊢
    rw [insRot_at_a]
    exact cycIns_mem (S := P.adj a) (f := P.rot a) (fun h => P.rot_adj h) ha h
  · by_cases hvb : v = b
    · rw [hvb] at h ⊢
      rw [insAdj_at_b hab] at h ⊢
      rw [insRot_at_b hab]
      exact cycIns_mem (S := P.adj b) (f := P.rot b) (fun h => P.rot_adj h) hb h
    · rw [insAdj_at_other hva hvb] at h ⊢
      rw [insRot_at_other hva hvb]
      exact P.rot_adj h

lemma insRot_inj (hab : a ≠ b) (hnadj : ¬ P.adj a b) (ha : P.adj a a') (hb : P.adj b b')
    {v u w : V} (hu : P.insAdj a b v u) (hw : P.insAdj a b v w)
    (h : P.insRot a b a' b' v u = P.insRot a b a' b' v w) : u = w := by
  by_cases hva : v = a
  · rw [hva] at hu hw h
    rw [insAdj_at_a hab] at hu hw
    rw [insRot_at_a, insRot_at_a] at h
    exact cycIns_inj (S := P.adj a) (f := P.rot a) (fun h => P.rot_adj h)
      (fun h1 h2 e => P.rot_inj h1 h2 e) ha hnadj hu hw h
  · by_cases hvb : v = b
    · rw [hvb] at hu hw h
      rw [insAdj_at_b hab] at hu hw
      rw [insRot_at_b hab, insRot_at_b hab] at h
      exact cycIns_inj (S := P.adj b) (f := P.rot b) (fun h => P.rot_adj h)
        (fun h1 h2 e => P.rot_inj h1 h2 e) hb (fun h => hnadj (P.adj_symm h)) hu hw h
    · rw [insAdj_at_other hva hvb] at hu hw
      rw [insRot_at_other hva hvb, insRot_at_other hva hvb] at h
      exact P.rot_inj hu hw h

lemma insRot_orbit (hab : a ≠ b) (hnadj : ¬ P.adj a b) (ha : P.adj a a') (hb : P.adj b b')
    {v u w : V} (hu : P.insAdj a b v u) (hw : P.insAdj a b v w) :
    ∃ n, (P.insRot a b a' b' v)^[n] u = w := by
  by_cases hva : v = a
  · rw [hva] at hu hw ⊢
    rw [insAdj_at_a hab] at hu hw
    have e : P.insRot a b a' b' a = cycIns (P.rot a) a' b := funext fun u => insRot_at_a u
    rw [e]
    exact cycIns_orbit (S := P.adj a) (f := P.rot a) (fun h => P.rot_adj h)
      (fun h1 h2 => P.rot_orbit h1 h2) ha hnadj hu hw
  · by_cases hvb : v = b
    · rw [hvb] at hu hw ⊢
      rw [insAdj_at_b hab] at hu hw
      have e : P.insRot a b a' b' b = cycIns (P.rot b) b' a := funext fun u => insRot_at_b hab u
      rw [e]
      exact cycIns_orbit (S := P.adj b) (f := P.rot b) (fun h => P.rot_adj h)
        (fun h1 h2 => P.rot_orbit h1 h2) hb (fun h => hnadj (P.adj_symm h)) hu hw
    · rw [insAdj_at_other hva hvb] at hu hw
      have e : P.insRot a b a' b' v = P.rot v := funext fun u => insRot_at_other hva hvb u
      rw [e]
      exact P.rot_orbit hu hw

lemma insRot_iterate_adj (hab : a ≠ b) (ha : P.adj a a') (hb : P.adj b b') {v u : V}
    (h : P.insAdj a b v u) (n : ℕ) : P.insAdj a b v ((P.insRot a b a' b' v)^[n] u) := by
  induction n with
  | zero => exact h
  | succ n ih => rw [Function.iterate_succ_apply']; exact insRot_adj hab ha hb ih

/-- 加边后的面置换在半边上单射。 -/
lemma insSucc_inj (hab : a ≠ b) (hnadj : ¬ P.adj a b) (ha : P.adj a a') (hb : P.adj b b')
    {p q p' q' : V} (h : P.insAdj a b p q) (h' : P.insAdj a b p' q')
    (e : (q, P.insRot a b a' b' q p) = (q', P.insRot a b a' b' q' p')) : (p, q) = (p', q') := by
  obtain ⟨rfl, e2⟩ := Prod.mk.inj e
  rw [insRot_inj hab hnadj ha hb (insAdj_symm h) (insAdj_symm h') e2]

/-! ### Jordan：不含 `ab` 的偶度边集 -/

theorem insertEdge_jordan_noab (hab : a ≠ b) (hnadj : ¬ P.adj a b) (ha : P.adj a a')
    (hb : P.adj b b') (hface : P.DartOnFace a' a b' b) (E : V → V → Prop)
    (hEs : ∀ {u v}, E u v → E v u) (hEa : ∀ {u v}, E u v → P.insAdj a b u v)
    (hEv : ∀ v, Even (P.verts.filter (fun u => E v u)).card) (hEab : ¬ E a b) :
    ∃ s : V → V → Bool, (∀ {u v}, P.insAdj a b u v → s v (P.insRot a b a' b' v u) = s u v) ∧
      (∀ {u v}, P.insAdj a b u v → (s u v ≠ s v u ↔ E u v)) := by
  have hEadj : ∀ {u v}, E u v → P.adj u v := by
    intro u v h
    rcases hEa h with h' | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact h'
    · exact absurd (h1 ▸ h2 ▸ h) hEab
    · exact absurd (hEs (h1 ▸ h2 ▸ h)) hEab
  obtain ⟨s, hs1, hs2⟩ := P.jordan E hEs hEadj hEv
  have ha'a : P.adj a' a := P.adj_symm ha
  have hb'b : P.adj b' b := P.adj_symm hb
  have hsab : s b' b = s a' a := by
    obtain ⟨n, hn⟩ := hface
    have := P.ins_side_dartSeq hs1 ha'a n
    rw [hn] at this; exact this
  have hba' : b ≠ a' := by rintro rfl; exact hnadj ha
  have hab' : a ≠ b' := by rintro rfl; exact hnadj (P.adj_symm hb)
  let s' : V → V → Bool := fun u v =>
    if (u = a ∧ v = b) ∨ (u = b ∧ v = a) then s a' a else s u v
  have s'_old : ∀ {u v}, P.adj u v → s' u v = s u v := by
    intro u v h
    have hn : ¬ ((u = a ∧ v = b) ∨ (u = b ∧ v = a)) := by
      rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact hnadj (h1 ▸ h2 ▸ h)
      · exact hnadj (P.adj_symm (h1 ▸ h2 ▸ h))
    simp only [s']; rw [if_neg hn]
  have s'_ab : s' a b = s a' a := by simp [s']
  have s'_ba : s' b a = s a' a := by simp [s']
  refine ⟨s', ?_, ?_⟩
  · intro u v huv
    rcases huv with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · by_cases e1 : u = a' ∧ v = a
      · obtain ⟨e1, e2⟩ := e1
        rw [e1, e2] at h ⊢
        rw [insRot_a_a', s'_ab, s'_old h]
      · by_cases e2 : u = b' ∧ v = b
        · obtain ⟨e1, e2⟩ := e2
          rw [e1, e2] at h ⊢
          rw [insRot_b_b' hab, s'_ba, s'_old h, hsab]
        · rw [insRot_old hab hnadj h e1 e2, s'_old (P.rot_adj (P.adj_symm h)), s'_old h]
          exact hs1 h
    · rw [h1, h2, insRot_b_a hab hab', s'_old (P.rot_adj hb), s'_ab, hs1 hb'b, hsab]
    · rw [h1, h2, insRot_a_b hba', s'_old (P.rot_adj ha), s'_ba, hs1 ha'a]
  · intro u v huv
    rcases huv with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [s'_old h, s'_old (P.adj_symm h)]; exact hs2 h
    · rw [h1, h2, s'_ab, s'_ba]
      exact ⟨fun h => absurd rfl h, fun h => absurd h hEab⟩
    · rw [h1, h2, s'_ab, s'_ba]
      exact ⟨fun h => absurd rfl h, fun h => absurd (hEs h) hEab⟩

/-! ### 半边 `(a, b)` 的新面 -/

/-- 加边后半边 `(a, b)` 所在面的半边：`(a, b)`，以及旧面从 `(b', b)` 走 `1` 到 `m` 步得到的半边。 -/
def insFaceA (P : PGraph V) (a b b' : V) (m : ℕ) (d : V × V) : Prop :=
  d = (a, b) ∨ ∃ t, 1 ≤ t ∧ t ≤ m ∧ P.dartSeq b' b t = d

/-- 从 `(b', b)` 走到 `(a', a)` 的途中，旋转都不变。 -/
lemma insSeg_rot (hab : a ≠ b) (hnadj : ¬ P.adj a b) (hb : P.adj b b') {m : ℕ}
    (hm : P.dartSeq b' b m = (a', a)) (hmin : ∀ t, 0 < t → t < m → P.dartSeq b' b t ≠ (a', a))
    {t : ℕ} (ht0 : 0 < t) (htm : t < m) :
    P.insRot a b a' b' (P.dartSeq b' b t).2 (P.dartSeq b' b t).1 =
      P.rot (P.dartSeq b' b t).2 (P.dartSeq b' b t).1 := by
  have hb'b : P.adj b' b := P.adj_symm hb
  have hne : (a', a) ≠ (b', b) := fun e => hab (Prod.mk.inj e).2
  have h1 := hmin t ht0 htm
  have h2 := P.ins_dartSeq_noReturn hm hne hmin ht0 htm
  apply insRot_old hab hnadj (P.ins_dartSeq_adj hb'b t)
  · rintro ⟨e1, e2⟩; exact h1 (Prod.ext e1 e2)
  · rintro ⟨e1, e2⟩; exact h2 (Prod.ext e1 e2)

lemma insFaceA_fwd (hab : a ≠ b) (hnadj : ¬ P.adj a b) (hb : P.adj b b') {m : ℕ} (hm0 : 0 < m)
    (hm : P.dartSeq b' b m = (a', a)) (hmin : ∀ t, 0 < t → t < m → P.dartSeq b' b t ≠ (a', a))
    {u v : V} (hA : P.insFaceA a b b' m (u, v)) :
    P.insFaceA a b b' m (v, P.insRot a b a' b' v u) := by
  have hab' : a ≠ b' := by rintro rfl; exact hnadj (P.adj_symm hb)
  rcases hA with e | ⟨t, ht1, htm, e⟩
  · obtain ⟨e1, e2⟩ := Prod.mk.inj e
    rw [e1, e2]
    right; refine ⟨1, le_rfl, hm0, ?_⟩
    rw [insRot_b_a hab hab']; rfl
  · rcases lt_or_eq_of_le htm with htm | htm
    · have hr := insSeg_rot hab hnadj hb hm hmin (t := t) (by omega) htm
      rw [e] at hr
      dsimp only at hr
      right; refine ⟨t + 1, by omega, by omega, ?_⟩
      rw [ins_dartSeq_succ, e]; dsimp only; rw [hr]
    · rw [htm, hm] at e
      obtain ⟨e1, e2⟩ := Prod.mk.inj e
      rw [← e1, ← e2]
      left; rw [insRot_a_a']

lemma insFaceA_bwd (hab : a ≠ b) (hnadj : ¬ P.adj a b) (ha : P.adj a a') (hb : P.adj b b')
    {m : ℕ} (hm0 : 0 < m) (hm : P.dartSeq b' b m = (a', a))
    (hmin : ∀ t, 0 < t → t < m → P.dartSeq b' b t ≠ (a', a))
    {u v : V} (huv : P.insAdj a b u v) (hA : P.insFaceA a b b' m (v, P.insRot a b a' b' v u)) :
    P.insFaceA a b b' m (u, v) := by
  have hab' : a ≠ b' := by rintro rfl; exact hnadj (P.adj_symm hb)
  rcases hA with e | ⟨t, ht1, htm, e⟩
  · obtain ⟨e1, e2⟩ := Prod.mk.inj e
    rw [e1] at e2 huv
    have hu : u = a' := insRot_inj hab hnadj ha hb (insAdj_symm huv) (insAdj_of_adj ha)
      (e2.trans insRot_a_a'.symm)
    right; exact ⟨m, hm0, le_rfl, by rw [hm, hu, e1]⟩
  · rcases Nat.lt_or_ge 1 t with h1t | h1t
    · obtain ⟨k, rfl⟩ : ∃ k, t = k + 1 := ⟨t - 1, by omega⟩
      have hr := insSeg_rot hab hnadj hb hm hmin (t := k) (by omega) (by omega)
      have hd := P.ins_dartSeq_adj (P.adj_symm hb) k
      rw [ins_dartSeq_succ, ← hr] at e
      have := insSucc_inj hab hnadj ha hb (insAdj_of_adj hd) huv e
      right; exact ⟨k, by omega, by omega, by rw [← this]⟩
    · have ht : t = 1 := by omega
      rw [ht] at e
      change (b, P.rot b b') = (v, P.insRot a b a' b' v u) at e
      obtain ⟨e1, e2⟩ := Prod.mk.inj e
      rw [← e1] at e2 huv
      have hu : u = a := insRot_inj hab hnadj ha hb (insAdj_symm huv) insAdj_ba
        (e2.symm.trans (insRot_b_a hab hab').symm)
      left; rw [hu, ← e1]

lemma insFaceA_ab {m : ℕ} : P.insFaceA a b b' m (a, b) := Or.inl rfl

lemma insFaceA_not_ba (hab : a ≠ b) (hnadj : ¬ P.adj a b) (hb : P.adj b b') {m : ℕ} :
    ¬ P.insFaceA a b b' m (b, a) := by
  rintro (e | ⟨t, -, -, e⟩)
  · exact hab (Prod.mk.inj e).2
  · have := P.ins_dartSeq_adj (P.adj_symm hb) t
    rw [e] at this
    exact hnadj (P.adj_symm this)

lemma ins_xor_ne_iff (x1 x2 y1 y2 : Bool) :
    (xor x1 y1 ≠ xor x2 y2) ↔ ¬ ((x1 ≠ x2) ↔ (y1 ≠ y2)) := by
  cases x1 <;> cases x2 <;> cases y1 <;> cases y2 <;> simp

lemma ins_xor_cancel (p q : Prop) : ¬ (¬ (p ↔ q) ↔ q) ↔ p := by
  tauto

theorem insertEdge_jordan (hab : a ≠ b) (hnadj : ¬ P.adj a b) (ha : P.adj a a')
    (hb : P.adj b b') (hface : P.DartOnFace a' a b' b) (E : V → V → Prop)
    (hEs : ∀ {u v}, E u v → E v u) (hEa : ∀ {u v}, E u v → P.insAdj a b u v)
    (hEv : ∀ v, Even (P.verts.filter (fun u => E v u)).card) :
    ∃ s : V → V → Bool, (∀ {u v}, P.insAdj a b u v → s v (P.insRot a b a' b' v u) = s u v) ∧
      (∀ {u v}, P.insAdj a b u v → (s u v ≠ s v u ↔ E u v)) := by
  by_cases hEab : E a b
  swap
  · exact insertEdge_jordan_noab hab hnadj ha hb hface E hEs hEa hEv hEab
  -- 从 `(b', b)` 第一次走到 `(a', a)` 的步数
  have hex : ∃ m, 0 < m ∧ P.dartSeq b' b m = (a', a) := by
    obtain ⟨n, hn⟩ := P.ins_dartOnFace_symm (P.adj_symm ha) hface
    refine ⟨n, Nat.pos_of_ne_zero ?_, hn⟩
    rintro rfl
    exact hab (Prod.mk.inj hn).2.symm
  set m := Nat.find hex with hmdef
  have hm0 : 0 < m := (Nat.find_spec hex).1
  have hm : P.dartSeq b' b m = (a', a) := (Nat.find_spec hex).2
  have hmin : ∀ t, 0 < t → t < m → P.dartSeq b' b t ≠ (a', a) :=
    fun t ht0 htm e => Nat.find_min hex htm ⟨ht0, e⟩
  set A := P.insFaceA a b b' m with hA
  let χ : V → V → Bool := fun u v => decide (A (u, v))
  have hmemv : ∀ {u v}, P.insAdj a b u v → u ∈ P.verts := by
    rintro u v (h | ⟨h1, -⟩ | ⟨h1, -⟩)
    · exact P.adj_mem h
    · exact h1 ▸ P.adj_mem ha
    · exact h1 ▸ P.adj_mem hb
  have hχface : ∀ {u v}, P.insAdj a b u v → χ v (P.insRot a b a' b' v u) = χ u v := by
    intro u v huv
    simp only [χ]
    exact decide_eq_decide.2 ⟨insFaceA_bwd hab hnadj ha hb hm0 hm hmin huv,
      insFaceA_fwd hab hnadj hb hm0 hm hmin⟩
  -- 新面 `A` 的边界 `F`
  let F : V → V → Prop := fun u v => P.insAdj a b u v ∧ χ u v ≠ χ v u
  have hFs : ∀ {u v}, F u v → F v u := fun ⟨h1, h2⟩ => ⟨insAdj_symm h1, Ne.symm h2⟩
  have hFv : ∀ v, Even (P.verts.filter (fun u => F v u)).card := by
    intro v
    have hXY : P.verts.filter (fun u => P.insAdj a b v u ∧ A (v, u)) =
        (P.verts.filter (fun u => P.insAdj a b v u ∧ A (u, v))).image (P.insRot a b a' b' v) := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_image]
      constructor
      · rintro ⟨hw, hvw, hAw⟩
        obtain ⟨n, hn⟩ := insRot_orbit hab hnadj ha hb (insRot_adj hab ha hb hvw) hvw
        have hvu : P.insAdj a b v ((P.insRot a b a' b' v)^[n] w) := insRot_iterate_adj hab ha hb hvw n
        have hru : P.insRot a b a' b' v ((P.insRot a b a' b' v)^[n] w) = w := by
          rw [← Function.iterate_succ_apply' (P.insRot a b a' b' v), Function.iterate_succ_apply]
          exact hn
        refine ⟨_, ⟨hmemv (insAdj_symm hvu), hvu, ?_⟩, hru⟩
        apply insFaceA_bwd hab hnadj ha hb hm0 hm hmin (insAdj_symm hvu)
        rw [hru]; exact hAw
      · rintro ⟨u, ⟨-, hvu, hAu⟩, rfl⟩
        have h2 := insRot_adj hab ha hb hvu
        exact ⟨hmemv (insAdj_symm h2), h2, insFaceA_fwd hab hnadj hb hm0 hm hmin hAu⟩
    have hcard : (P.verts.filter (fun u => P.insAdj a b v u ∧ A (v, u))).card =
        (P.verts.filter (fun u => P.insAdj a b v u ∧ A (u, v))).card := by
      rw [hXY]
      apply Finset.card_image_of_injOn
      intro u hu w hw e
      simp only [Finset.coe_filter, Set.mem_setOf_eq] at hu hw
      exact insRot_inj hab hnadj ha hb hu.2.1 hw.2.1 e
    have key := ins_card_filter_xor P.verts (fun u => P.insAdj a b v u ∧ A (v, u))
      (fun u => P.insAdj a b v u ∧ A (u, v)) (fun u => F v u)
      (fun u => (P.insAdj a b v u ∧ A (v, u)) ∧ (P.insAdj a b v u ∧ A (u, v)))
      (by
        intro u
        simp only [F, χ, ne_eq, decide_eq_decide]
        constructor
        · rintro ⟨hI, hne⟩ h
          exact hne ⟨fun x => (h.1 ⟨hI, x⟩).2, fun y => (h.2 ⟨hI, y⟩).2⟩
        · intro h
          by_cases hI : P.insAdj a b v u
          · exact ⟨hI, fun hxy => h ⟨fun hx => ⟨hI, hxy.1 hx.2⟩, fun hy => ⟨hI, hxy.2 hy.2⟩⟩⟩
          · exact absurd ⟨fun h1 => absurd h1.1 hI, fun h1 => absurd h1.1 hI⟩ h)
      (fun _ => Iff.rfl)
    rw [Nat.even_iff]
    omega
  -- `E` 与 `F` 的对称差不含 `ab`
  let E' : V → V → Prop := fun u v => ¬ (E u v ↔ F u v)
  have hFab : F a b := by
    refine ⟨insAdj_ab, ?_⟩
    simp only [χ, ne_eq, decide_eq_decide]
    exact fun h => insFaceA_not_ba hab hnadj hb (h.1 insFaceA_ab)
  have hE's : ∀ {u v}, E' u v → E' v u := by
    intro u v h h'
    exact h ⟨fun e => hFs (h'.1 (hEs e)), fun e => hEs (h'.2 (hFs e))⟩
  have hE'a : ∀ {u v}, E' u v → P.insAdj a b u v := by
    intro u v h
    by_cases he : E u v
    · exact hEa he
    · by_cases hf : F u v
      · exact hf.1
      · exact absurd ⟨fun e => absurd e he, fun e => absurd e hf⟩ h
  have hE'v : ∀ v, Even (P.verts.filter (fun u => E' v u)).card := fun v =>
    ins_even_filter_xor P.verts (fun u => E v u) (fun u => F v u) (fun u => E' v u)
      (fun _ => Iff.rfl) (hEv v) (hFv v)
  have hE'ab : ¬ E' a b := fun h => h ⟨fun _ => hFab, fun _ => hEab⟩
  obtain ⟨s1, hs1, hs2⟩ := insertEdge_jordan_noab hab hnadj ha hb hface E' hE's hE'a
    (fun v => by convert hE'v v) hE'ab
  refine ⟨fun u v => xor (s1 u v) (χ u v), ?_, ?_⟩
  · intro u v huv
    simp only
    rw [hs1 huv, hχface huv]
  · intro u v huv
    rw [ins_xor_ne_iff, hs2 huv]
    have hF : F u v ↔ χ u v ≠ χ v u := ⟨fun h => h.2, fun h => ⟨huv, h⟩⟩
    rw [← hF]
    exact ins_xor_cancel _ _

end insertEdgeData


end PGraph

end GNW


/-! ## 加边后的平面图、镜像（对外接口） -/

namespace GNW

namespace PGraph

variable {V : Type*}

/-- 在面内加边 \`ab\`：\`a\` 处的角在 \`a'\` 之后，\`b\` 处的角在 \`b'\` 之后，两角同在一面。 -/
noncomputable def insertEdge (P : PGraph V) (a b a' b' : V) (hab : a ≠ b) (hnadj : ¬ P.adj a b)
    (ha : P.adj a a') (hb : P.adj b b') (hface : P.DartOnFace a' a b' b) : PGraph V where
  verts := P.verts
  adj := P.insAdj a b
  adj_symm := fun h => insAdj_symm h
  adj_irrefl := insAdj_irrefl hab
  adj_mem := fun {u v} h => by
    rcases h with h | ⟨h1, -⟩ | ⟨h1, -⟩
    · exact P.adj_mem h
    · exact h1 ▸ P.adj_mem ha
    · exact h1 ▸ P.adj_mem hb
  rot := P.insRot a b a' b'
  rot_adj := fun h => insRot_adj hab ha hb h
  rot_inj := fun hu hw h => insRot_inj hab hnadj ha hb hu hw h
  rot_orbit := fun hu hw => insRot_orbit hab hnadj ha hb hu hw
  jordan := fun E hEs hEa hEv => insertEdge_jordan hab hnadj ha hb hface E hEs hEa hEv

section insertEdge

variable (P : PGraph V) {a b a' b' : V} (hab : a ≠ b) (hnadj : ¬ P.adj a b)
    (ha : P.adj a a') (hb : P.adj b b') (hface : P.DartOnFace a' a b' b)

@[simp] lemma insertEdge_verts : (P.insertEdge a b a' b' hab hnadj ha hb hface).verts = P.verts := rfl
@[simp] lemma insertEdge_adj :
    (P.insertEdge a b a' b' hab hnadj ha hb hface).adj = P.insAdj a b := rfl
@[simp] lemma insertEdge_rot :
    (P.insertEdge a b a' b' hab hnadj ha hb hface).rot = P.insRot a b a' b' := rfl

end insertEdge

/-- 镜像：反转定向（旋转换成 \`rotInv\`），面反向。 -/
noncomputable def mirror (P : PGraph V) : PGraph V where
  verts := P.verts
  adj := P.adj
  adj_symm := P.adj_symm
  adj_irrefl := P.adj_irrefl
  adj_mem := P.adj_mem
  rot := P.rotInv
  rot_adj := fun h => P.rotInv_adj h
  rot_inj := fun {v u w} hu hw h => by
    rw [← P.rot_rotInv hu, ← P.rot_rotInv hw, h]
  rot_orbit := fun {v u w} hu hw => by
    obtain ⟨m, hm⟩ := P.rot_orbit hw hu
    refine ⟨m, ?_⟩
    rw [← hm]
    clear hm
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply',
        P.rotInv_rot (P.rot_iterate_adj hw m)]
      exact ih
  jordan := fun E hEs hEa hEv => by
    obtain ⟨s, hface, hflip⟩ := P.jordan E hEs hEa hEv
    refine ⟨fun u v => s v u, fun {u v} h => ?_, fun {u v} h => ?_⟩
    · have hw : P.adj v (P.rotInv v u) := P.rotInv_adj (P.adj_symm h)
      have := hface (P.adj_symm hw)
      rw [P.rot_rotInv (P.adj_symm h)] at this
      exact this.symm
    · have := hflip (P.adj_symm h)
      constructor
      · intro hne; exact hEs (this.1 hne)
      · intro he; exact this.2 (hEs he)

@[simp] lemma mirror_verts (P : PGraph V) : P.mirror.verts = P.verts := rfl
@[simp] lemma mirror_adj (P : PGraph V) : P.mirror.adj = P.adj := rfl
@[simp] lemma mirror_rot (P : PGraph V) : P.mirror.rot = P.rotInv := rfl

end PGraph

end GNW
