module

public import GNW.EmbeddingBridgeContract
public import GNW.Statement

@[expose] public section

/-!
# 环面上的网格：度量工具

* `gpt p`：格点 `p` 在环面 `Torus = (ℝ/ℤ)²` 上的位置 `(p₀/N, p₁/N)`；环面用逐坐标取最大的距离。
* `rnd x`：把环面上的点逐坐标取整到格点，`dist x (gpt (rnd x)) < 1/N`。
* `mono_walk`：任意两个格点之间有格路，路上每一点到终点的距离都不超过起点到终点的距离。
* `path_walk`：环面上的路径 `γ` 离散成格路：从 `rnd (γ 0)` 到 `rnd (γ 1)`，路上每个格点离 `γ`
  的某一点都不到 `4/N`（连通性论证：`[0,1]` 里能这样走到的参数构成既开又闭的集合）。
* `exists_cross`：从集合 `Su` 走到与之不交的集合 `Sv` 的路，可以截出一段“中间部分” `Mid`。
* `exists_part_of_seed`：连通图上，几块互不相交的连通“种子”可以扩张成整张图的连通分块。
-/

open Function Set

namespace GNW.Bridge

set_option linter.unusedSectionVars false

/-! ## 关系上的两个组合引理 -/

section Rel

variable {P : Type*}

lemma rtg_mono {r p : P → P → Prop} {a b : P} (h : Relation.ReflTransGen r a b)
    (hrp : ∀ x y, r x y → p x y) : Relation.ReflTransGen p a b := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | @tail b c _ hbc ih => exact ih.tail (hrp _ _ hbc)

lemma rtg_symm {r : P → P → Prop} (hsym : ∀ x y, r x y → r y x) {a b : P}
    (h : Relation.ReflTransGen r a b) : Relation.ReflTransGen r b a := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | @tail b c _ hbc ih => exact Relation.ReflTransGen.head (hsym _ _ hbc) ih

/-- 沿一条路从满足 `Pr` 的点走到不满足的点，必有一步从满足走到不满足。 -/
lemma exists_exit_rel (r : P → P → Prop) (Pr : P → Prop) {p q : P}
    (h : Relation.ReflTransGen r p q) (hp : Pr p) (hq : ¬ Pr q) :
    ∃ a b, r a b ∧ Pr a ∧ ¬ Pr b := by
  induction h with
  | refl => exact absurd hp hq
  | @tail b c _ hbc ih =>
    by_cases hb : Pr b
    · exact ⟨b, c, hbc, hb, hq⟩
    · exact ih hb

/-- 截出从 `Su` 到 `Sv` 的路的中间部分。 -/
theorem exists_cross (r : P → P → Prop) (W : P → Prop) (Su Sv : Set P)
    (hdisj : ∀ p, p ∈ Su → p ∉ Sv) {a b : P} (ha : a ∈ Su) (hb : b ∈ Sv)
    (h : Relation.ReflTransGen (fun x y => r x y ∧ W y) a b) :
    ∃ Mid : Set P, (∀ m ∈ Mid, W m ∧ m ∉ Su ∧ m ∉ Sv) ∧
      (∀ m ∈ Mid, Relation.ReflTransGen (fun x y => r x y ∧ (y ∈ Su ∨ y ∈ Mid)) a m) ∧
      ∃ x y, (x ∈ Su ∨ x ∈ Mid) ∧ y ∈ Sv ∧ r x y := by
  let R2 : P → P → Prop := fun x y => r x y ∧ W y ∧ y ∉ Sv
  let Mid : Set P := {m | Relation.ReflTransGen R2 a m ∧ m ∉ Su}
  have hreach : ∀ m, Relation.ReflTransGen R2 a m → m ∈ Su ∨ m ∈ Mid := by
    intro m hm
    by_cases h' : m ∈ Su
    · exact Or.inl h'
    · exact Or.inr ⟨hm, h'⟩
  refine ⟨Mid, ?_, ?_, ?_⟩
  · rintro m ⟨hm, hmu⟩
    rcases Relation.ReflTransGen.cases_tail hm with rfl | ⟨c, _, hc⟩
    · exact absurd ha hmu
    · exact ⟨hc.2.1, hmu, hc.2.2⟩
  · rintro m ⟨hm, -⟩
    induction hm with
    | refl => exact Relation.ReflTransGen.refl
    | @tail c d hac hcd ih =>
      exact ih.tail ⟨hcd.1, hreach d (hac.tail hcd)⟩
  · have key : ∀ c, Relation.ReflTransGen (fun x y => r x y ∧ W y) a c →
        Relation.ReflTransGen R2 a c ∨
          ∃ x y, Relation.ReflTransGen R2 a x ∧ r x y ∧ y ∈ Sv := by
      intro c hc
      induction hc with
      | refl => exact Or.inl Relation.ReflTransGen.refl
      | @tail c d _ hcd ih =>
        rcases ih with ih | ih
        · by_cases hd : d ∈ Sv
          · exact Or.inr ⟨c, d, ih, hcd.1, hd⟩
          · exact Or.inl (ih.tail ⟨hcd.1, hcd.2, hd⟩)
        · exact Or.inr ih
    rcases key b h with hb' | ⟨x, y, hx, hxy, hy⟩
    · exfalso
      rcases Relation.ReflTransGen.cases_tail hb' with rfl | ⟨c, _, hc⟩
      · exact hdisj _ ha hb
      · exact hc.2.2 hb
    · exact ⟨x, y, hreach x hx, hy, hxy⟩

/-- 种子扩张：连通图上几块互不相交、各自连通的种子可以扩张成整张图的连通分块。 -/
theorem exists_part_of_seed {V : Type*} [Fintype P] [DecidableEq P] (r : P → P → Prop)
    (hr : ∀ a b, r a b → r b a) (hconn : ∀ p q, Relation.ReflTransGen r p q)
    (seed : P → Option V) (p0 : P) (hp0 : (seed p0).isSome)
    (hseed : ∀ u p q, seed p = some u → seed q = some u →
      Relation.ReflTransGen (fun a b => r a b ∧ seed a = some u ∧ seed b = some u) p q) :
    ∃ part : P → V, (∀ p u, seed p = some u → part p = u) ∧
      ∀ p q, part p = part q → Relation.ReflTransGen (fun a b => r a b ∧ part a = part b) p q := by
  classical
  suffices H : ∀ n (seed : P → Option V), (seed p0).isSome →
      (∀ u p q, seed p = some u → seed q = some u →
        Relation.ReflTransGen (fun a b => r a b ∧ seed a = some u ∧ seed b = some u) p q) →
      (Finset.univ.filter (fun p => seed p = none)).card = n →
      ∃ part : P → V, (∀ p u, seed p = some u → part p = u) ∧
        ∀ p q, part p = part q →
          Relation.ReflTransGen (fun a b => r a b ∧ part a = part b) p q from
    H _ seed hp0 hseed rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro seed hp0 hseed hn
    by_cases hall : ∀ p, (seed p).isSome
    · let v0 : V := (seed p0).get hp0
      refine ⟨fun p => (seed p).getD v0, ?_, ?_⟩
      · intro p u hp
        simp [hp]
      · intro p q hpq
        obtain ⟨u, hu⟩ := Option.isSome_iff_exists.1 (hall p)
        have hq : seed q = some u := by
          obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 (hall q)
          simp only [hu, hw, Option.getD_some] at hpq
          rw [hw, hpq]
        refine rtg_mono (hseed u p q hu hq) ?_
        rintro a b ⟨hab, ha, hb⟩
        exact ⟨hab, by simp [ha, hb]⟩
    push Not at hall
    obtain ⟨q0, hq0⟩ := hall
    have hq0' : seed q0 = none := Option.not_isSome_iff_eq_none.1 hq0
    obtain ⟨a, b, hab, ha, hb⟩ :=
      exists_exit_rel r (fun p => (seed p).isSome) (hconn p0 q0) hp0 hq0
    have hb' : seed b = none := Option.not_isSome_iff_eq_none.1 hb
    let ua : V := (seed a).get ha
    have hua : seed a = some ua := Option.eq_some_of_isSome ha
    have hab' : a ≠ b := by rintro rfl; exact hb ha
    let seed' : P → Option V := Function.update seed b (some ua)
    have hs'b : seed' b = some ua := by simp [seed']
    have hs'ne : ∀ x, x ≠ b → seed' x = seed x := fun x hx => by simp [seed', hx]
    have hsome : ∀ x u, seed x = some u → seed' x = some u := by
      intro x u hx
      have hxb : x ≠ b := by rintro rfl; rw [hb'] at hx; exact absurd hx (by simp)
      rw [hs'ne x hxb, hx]
    -- 旧路径在新种子下仍可用
    have hold : ∀ u p q, seed p = some u → seed q = some u →
        Relation.ReflTransGen (fun a b => r a b ∧ seed' a = some u ∧ seed' b = some u) p q := by
      intro u p q hp hq
      refine rtg_mono (hseed u p q hp hq) ?_
      rintro x y ⟨hxy, hx, hy⟩
      exact ⟨hxy, hsome x u hx, hsome y u hy⟩
    have hbase : ∀ x u, seed' x = some u → ∃ y, seed y = some u ∧
        Relation.ReflTransGen (fun a b => r a b ∧ seed' a = some u ∧ seed' b = some u) y x := by
      intro x u hx
      by_cases hxb : x = b
      · subst hxb
        have hu : u = ua := by rw [hs'b] at hx; exact (Option.some_injective _ hx).symm
        subst hu
        refine ⟨a, hua, Relation.ReflTransGen.single ⟨hab, hsome a _ hua, hs'b⟩⟩
      · rw [hs'ne x hxb] at hx
        exact ⟨x, hx, Relation.ReflTransGen.refl⟩
    have hsymm : ∀ u x y, (fun a b => r a b ∧ seed' a = some u ∧ seed' b = some u) x y →
        (fun a b => r a b ∧ seed' a = some u ∧ seed' b = some u) y x :=
      fun u x y ⟨hxy, hx, hy⟩ => ⟨hr _ _ hxy, hy, hx⟩
    have hseed' : ∀ u p q, seed' p = some u → seed' q = some u →
        Relation.ReflTransGen (fun a b => r a b ∧ seed' a = some u ∧ seed' b = some u) p q := by
      intro u p q hp hq
      obtain ⟨yp, hyp, hp'⟩ := hbase p u hp
      obtain ⟨yq, hyq, hq'⟩ := hbase q u hq
      exact (rtg_symm (hsymm u) hp').trans
        ((hold u yp yq hyp hyq).trans hq')
    have hp0' : (seed' p0).isSome := by
      by_cases h0 : p0 = b
      · rw [h0, hs'b]; rfl
      · rw [hs'ne p0 h0]; exact hp0
    have hcard : (Finset.univ.filter (fun p => seed' p = none)).card < n := by
      rw [← hn]
      apply Finset.card_lt_card
      rw [Finset.ssubset_iff_of_subset]
      · refine ⟨b, by simp [hb'], by simp [hs'b]⟩
      · intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        by_cases hxb : x = b
        · rw [hxb, hs'b] at hx; exact absurd hx (by simp)
        · rwa [hs'ne x hxb] at hx
    obtain ⟨part, hpart, hconn'⟩ := ih _ hcard seed' hp0' hseed' rfl
    exact ⟨part, fun p u hp => hpart p u (hsome p u hp), hconn'⟩

end Rel

/-! ## 格点在环面上的位置 -/

variable {N : ℕ} [NeZero N]

/-- 格点在环面上的位置。 -/
noncomputable def gpt (p : GPt N) : Torus := fun i => ZMod.toAddCircle (p i)

lemma gpt_sub_apply (p q : GPt N) (i : Fin 2) :
    gpt p i - gpt q i = ZMod.toAddCircle (p i - q i) := by
  simp [gpt, map_sub]

lemma natCast_pos : (0 : ℝ) < N := Nat.cast_pos.2 (NeZero.pos N)

lemma norm_toAddCircle (z : ZMod N) :
    ‖(ZMod.toAddCircle z : UnitAddCircle)‖ = |(z.valMinAbs : ℝ)| / N := by
  have hN := natCast_pos (N := N)
  have hk := ZMod.valMinAbs_mem_Ioc z
  have h1 : (-(N : ℝ)) < (z.valMinAbs : ℝ) * 2 := by exact_mod_cast hk.1
  have h2 : (z.valMinAbs : ℝ) * 2 ≤ N := by exact_mod_cast hk.2
  have habs : |(z.valMinAbs : ℝ)| ≤ N / 2 := abs_le.2 ⟨by linarith, by linarith⟩
  conv_lhs => rw [← ZMod.coe_valMinAbs z]
  rw [ZMod.toAddCircle_intCast]
  have hb : |(z.valMinAbs : ℝ) / N| ≤ |(1 : ℝ)| / 2 := by
    rw [abs_div, Nat.abs_cast, abs_one, div_le_iff₀ hN]
    linarith
  rw [(AddCircle.norm_coe_eq_abs_iff (p := (1 : ℝ)) one_ne_zero).2 hb, abs_div, Nat.abs_cast]

lemma dist_gpt_le_iff {p q : GPt N} {r : ℝ} (hr : 0 ≤ r) :
    dist (gpt p) (gpt q) ≤ r ↔ ∀ i, ‖(ZMod.toAddCircle (p i - q i) : UnitAddCircle)‖ ≤ r := by
  rw [dist_pi_le_iff hr]
  simp only [dist_eq_norm, gpt_sub_apply]

lemma norm_le_dist_gpt (p q : GPt N) (i : Fin 2) :
    ‖(ZMod.toAddCircle (p i - q i) : UnitAddCircle)‖ ≤ dist (gpt p) (gpt q) := by
  rw [← gpt_sub_apply, ← dist_eq_norm]
  exact dist_le_pi_dist (gpt p) (gpt q) i

/-! ## 单调格路 -/

/-- 一维的一步：`z ≠ 0` 时可以加 `±1` 使 `|valMinAbs|` 减一。 -/
lemma step1d (z : ZMod N) (hz : z ≠ 0) :
    ∃ s : ZMod N, (s = 1 ∨ s = -1) ∧ |(z + s).valMinAbs| + 1 = |z.valMinAbs| := by
  set k := z.valMinAbs with hk
  have hk0 : k ≠ 0 := by rw [hk, Ne, ZMod.valMinAbs_eq_zero]; exact hz
  have hI := ZMod.valMinAbs_mem_Ioc z
  rw [← hk] at hI
  obtain ⟨hI1, hI2⟩ := hI
  rcases lt_or_gt_of_ne hk0 with hneg | hpos
  · refine ⟨1, Or.inl rfl, ?_⟩
    have : (z + 1).valMinAbs = k + 1 := by
      rw [ZMod.valMinAbs_spec]
      refine ⟨by rw [hk]; simp [ZMod.coe_valMinAbs], ?_, ?_⟩ <;> push_cast <;> omega
    rw [this, abs_of_neg hneg, abs_of_nonpos (by omega)]
    ring
  · refine ⟨-1, Or.inr rfl, ?_⟩
    have : (z + -1).valMinAbs = k - 1 := by
      rw [ZMod.valMinAbs_spec]
      refine ⟨by rw [hk]; simp [ZMod.coe_valMinAbs, sub_eq_add_neg], ?_, ?_⟩ <;> push_cast <;>
        omega
    rw [this, abs_of_pos hpos, abs_of_nonneg (by omega)]
    ring

lemma exists_dir_single (i : Fin 2) (s : ZMod N) (hs : s = 1 ∨ s = -1) :
    ∃ k, dir N k = Pi.single i s := by
  rcases hs with rfl | rfl <;> fin_cases i
  · exact ⟨0, by ext j; fin_cases j <;> simp [dir]⟩
  · exact ⟨1, by ext j; fin_cases j <;> simp [dir]⟩
  · exact ⟨2, by ext j; fin_cases j <;> simp [dir]⟩
  · exact ⟨3, by ext j; fin_cases j <;> simp [dir]⟩

/-- 只改第 `i` 个坐标的单调格路。 -/
lemma walk_coord (i : Fin 2) (q : GPt N) : ∀ (n : ℕ) (p : GPt N),
    (|(p i - q i).valMinAbs|).toNat = n →
    Relation.ReflTransGen (fun a b => gstep N a b ∧
      ∀ j, ‖(ZMod.toAddCircle (b j - q j) : UnitAddCircle)‖ ≤
        ‖(ZMod.toAddCircle (p j - q j) : UnitAddCircle)‖) p (Function.update p i (q i)) := by
  intro n
  induction n with
  | zero =>
    intro p hp
    have h0 : (p i - q i).valMinAbs = 0 := by
      have := abs_nonneg (p i - q i).valMinAbs
      have h' : |(p i - q i).valMinAbs| = 0 := by omega
      exact abs_eq_zero.1 h'
    rw [ZMod.valMinAbs_eq_zero, sub_eq_zero] at h0
    have : Function.update p i (q i) = p := by rw [← h0]; exact Function.update_eq_self i p
    rw [this]
  | succ n ih =>
    intro p hp
    have hz : p i - q i ≠ 0 := by
      intro h0
      rw [h0, ZMod.valMinAbs_zero] at hp
      simp at hp
    obtain ⟨s, hs, hsabs⟩ := step1d _ hz
    obtain ⟨k, hk⟩ := exists_dir_single i s hs
    set p' := p + Pi.single i s with hp'
    have hp'i : p' i - q i = p i - q i + s := by rw [hp']; simp; ring
    have hp'j : ∀ j, j ≠ i → p' j = p j := by
      intro j hj; rw [hp']; simp [Pi.single_apply, hj]
    have hnorm : ∀ j, ‖(ZMod.toAddCircle (p' j - q j) : UnitAddCircle)‖ ≤
        ‖(ZMod.toAddCircle (p j - q j) : UnitAddCircle)‖ := by
      intro j
      by_cases hj : j = i
      · subst hj
        rw [hp'i, norm_toAddCircle, norm_toAddCircle]
        apply div_le_div_of_nonneg_right _ natCast_pos.le
        have : (|(p j - q j + s).valMinAbs| : ℤ) ≤ |(p j - q j).valMinAbs| := by omega
        exact_mod_cast this
      · rw [hp'j j hj]
    have hmeas : (|(p' i - q i).valMinAbs|).toNat = n := by
      rw [hp'i]; omega
    have hupd : Function.update p' i (q i) = Function.update p i (q i) := by
      ext j
      by_cases hj : j = i
      · subst hj; simp
      · simp [Function.update_of_ne hj, hp'j j hj]
    have hrest := ih p' hmeas
    rw [hupd] at hrest
    refine Relation.ReflTransGen.head ⟨⟨k, by rw [hk]⟩, hnorm⟩ (rtg_mono hrest ?_)
    rintro a b ⟨hab, hb⟩
    exact ⟨hab, fun j => (hb j).trans (hnorm j)⟩

/-- 单调格路：路上每一点到终点的距离不超过起点到终点的距离。 -/
theorem mono_walk (p q : GPt N) :
    Relation.ReflTransGen (fun a b => gstep N a b ∧ dist (gpt b) (gpt q) ≤ dist (gpt p) (gpt q))
      p q := by
  set p1 := Function.update p 0 (q 0) with hp1
  have h1 := walk_coord 0 q _ p rfl
  have h2 := walk_coord 1 q _ p1 rfl
  have hq : Function.update p1 1 (q 1) = q := by
    ext j; fin_cases j <;> simp [hp1]
  rw [hq] at h2
  have hp1n : ∀ j, ‖(ZMod.toAddCircle (p1 j - q j) : UnitAddCircle)‖ ≤
      ‖(ZMod.toAddCircle (p j - q j) : UnitAddCircle)‖ := by
    intro j; fin_cases j <;> simp [hp1]
  have conv : ∀ b, (∀ j, ‖(ZMod.toAddCircle (b j - q j) : UnitAddCircle)‖ ≤
      ‖(ZMod.toAddCircle (p j - q j) : UnitAddCircle)‖) →
      dist (gpt b) (gpt q) ≤ dist (gpt p) (gpt q) := by
    intro b hb
    rw [dist_gpt_le_iff dist_nonneg]
    exact fun j => (hb j).trans (norm_le_dist_gpt p q j)
  refine (rtg_mono h1 ?_).trans (rtg_mono h2 ?_)
  · rintro a b ⟨hab, hb⟩; exact ⟨hab, conv b hb⟩
  · rintro a b ⟨hab, hb⟩; exact ⟨hab, conv b fun j => (hb j).trans (hp1n j)⟩

/-! ## 取整 -/

/-- 圆周上点的一个实数代表。 -/
noncomputable def crep (x : UnitAddCircle) : ℝ := (QuotientAddGroup.mk_surjective x).choose

lemma crep_spec (x : UnitAddCircle) : ((crep x : ℝ) : UnitAddCircle) = x :=
  (QuotientAddGroup.mk_surjective x).choose_spec

/-- 圆周上取整到格点。 -/
noncomputable def crnd (N : ℕ) (x : UnitAddCircle) : ZMod N := ((⌊crep x * N⌋ : ℤ) : ZMod N)

lemma norm_coe_le_abs (t : ℝ) : ‖(t : UnitAddCircle)‖ ≤ |t| := by
  rw [UnitAddCircle.norm_eq]
  simpa using round_le t 0

lemma norm_sub_crnd (x : UnitAddCircle) :
    ‖x - (ZMod.toAddCircle (crnd N x) : UnitAddCircle)‖ < 1 / N := by
  have hN := natCast_pos (N := N)
  have key : x - (ZMod.toAddCircle (crnd N x) : UnitAddCircle) =
      ((crep x - (⌊crep x * N⌋ : ℝ) / N : ℝ) : UnitAddCircle) := by
    rw [crnd, ZMod.toAddCircle_intCast, AddCircle.coe_sub, crep_spec x]
  rw [key]
  refine (norm_coe_le_abs _).trans_lt ?_
  have h1 := Int.floor_le (crep x * N)
  have h2 := Int.lt_floor_add_one (crep x * N)
  have e : crep x - (⌊crep x * N⌋ : ℝ) / N = (crep x * N - ⌊crep x * N⌋) / N := by
    field_simp
  rw [e, abs_div, Nat.abs_cast, div_lt_div_iff_of_pos_right hN, abs_lt]
  constructor <;> linarith

/-- 环面上取整到格点。 -/
noncomputable def rnd (N : ℕ) (x : Torus) : GPt N := fun i => crnd N (x i)

lemma dist_rnd (x : Torus) : dist x (gpt (rnd N x)) < 1 / N := by
  rw [dist_pi_lt_iff (by have := natCast_pos (N := N); positivity)]
  intro i
  rw [dist_eq_norm]
  exact norm_sub_crnd (x i)

/-! ## 路径离散成格路 -/

/-- 环面上的路径离散成格路。 -/
theorem path_walk {a b : Torus} (γ : Path a b) :
    Relation.ReflTransGen (fun p q => gstep N p q ∧ ∃ t, dist (gpt q) (γ t) < 4 / N)
      (rnd N a) (rnd N b) := by
  have hN := natCast_pos (N := N)
  set R : GPt N → GPt N → Prop := fun p q => gstep N p q ∧ ∃ t, dist (gpt q) (γ t) < 4 / N
  let good : Set unitInterval := {t | Relation.ReflTransGen R (rnd N a) (rnd N (γ t))}
  have hnear : ∀ s t, dist (γ s) (γ t) < 1 / N → s ∈ good → t ∈ good := by
    intro s t hst hs
    refine Relation.ReflTransGen.trans hs (rtg_mono (mono_walk _ _) ?_)
    rintro x y ⟨hxy, hy⟩
    refine ⟨hxy, t, ?_⟩
    have e1 := dist_rnd (N := N) (γ s)
    have e2 := dist_rnd (N := N) (γ t)
    have e3 : dist (gpt (rnd N (γ s))) (gpt (rnd N (γ t))) < 3 / N := by
      calc dist (gpt (rnd N (γ s))) (gpt (rnd N (γ t)))
          ≤ dist (gpt (rnd N (γ s))) (γ s) + dist (γ s) (γ t) + dist (γ t) (gpt (rnd N (γ t))) :=
            dist_triangle4 _ _ _ _
        _ < 1 / N + 1 / N + 1 / N := by rw [dist_comm] at e1; gcongr
        _ = 3 / N := by ring
    calc dist (gpt y) (γ t) ≤ dist (gpt y) (gpt (rnd N (γ t))) + dist (gpt (rnd N (γ t))) (γ t) :=
          dist_triangle _ _ _
      _ < 3 / N + 1 / N := by rw [dist_comm] at e2; linarith
      _ = 4 / N := by ring
  have hcont := Metric.continuous_iff.1 γ.continuous
  have hpos : (0 : ℝ) < 1 / N := by positivity
  have hopen : IsOpen good := by
    rw [Metric.isOpen_iff]
    intro t ht
    obtain ⟨δ, hδ, hδ'⟩ := hcont t _ hpos
    refine ⟨δ, hδ, fun s hs => ?_⟩
    have := hδ' s (Metric.mem_ball.1 hs)
    exact hnear t s (by rw [dist_comm]; exact this) ht
  have hclosed : IsClosed good := by
    rw [← isOpen_compl_iff, Metric.isOpen_iff]
    intro t ht
    obtain ⟨δ, hδ, hδ'⟩ := hcont t _ hpos
    refine ⟨δ, hδ, fun s hs hsg => ht ?_⟩
    exact hnear s t (hδ' s (Metric.mem_ball.1 hs)) hsg
  have h0 : (0 : unitInterval) ∈ good := by
    show Relation.ReflTransGen R (rnd N a) (rnd N (γ 0))
    rw [γ.source]
  have huniv := IsClopen.eq_univ ⟨hclosed, hopen⟩ ⟨0, h0⟩
  have h1 : (1 : unitInterval) ∈ good := by rw [huniv]; trivial
  have h1' : Relation.ReflTransGen R (rnd N a) (rnd N (γ 1)) := h1
  rwa [γ.target] at h1'

end GNW.Bridge
