module

public import GNW.TorusFiveDiscRowPath

@[expose] public section

/-!
# 普覆接口的基本推论：行间边与远处的平移

* `CoverFrame.adj_add`：相邻在平移下不变。
* `CoverFrame.exists_up`：任意相邻两行之间都有边（由类为 `Γ` 的闭途径跨过 `N` 行得到）。
* `CoverFrame.add_smul_w₀`：`w₀` 的整数倍平移就是行内走若干步。
* `CoverFrame.exists_far_left`、`exists_far_right`：两行之间有任意远的左边（右边）的边。
-/

open Classical

namespace GNW.Five

open GNW

universe u

namespace CoverFrame

variable {Rg : RowGraph.{u}} {V0 : Type*} {G : SimpleGraph V0} (Fr : CoverFrame Rg G)

lemma prv_add (g : Rg.X) (v : ℤ × ℤ) : Rg.prv (Rg.add g v) = Rg.add (Rg.prv g) v := by
  apply Rg.next.injective
  rw [RowGraph.next_prv, Rg.next_add, RowGraph.next_prv]

lemma add_injective (v : ℤ × ℤ) : Function.Injective (fun g : Rg.X => Rg.add g v) := by
  intro a b h
  have := congrArg (fun x => Rg.add x (-v)) h
  simpa only [Rew.shift_cancel] using this

lemma adj_add {u w : Rg.X} (h : Fr.adj u w) (v : ℤ × ℤ) : Fr.adj (Rg.add u v) (Rg.add w v) := by
  rw [Fr.adj_iff] at h ⊢
  refine ⟨fun e => h.1 (add_injective v e), ?_⟩
  rw [prv_add]
  exact Rg.arc_add _ _ _ h.2

lemma adj_ne {u w : Rg.X} (h : Fr.adj u w) : u ≠ w := ((Fr.adj_iff u w).1 h).1

lemma adj_row {u w : Rg.X} (h : Fr.adj u w) :
    Rg.row w ≤ Rg.row u + 1 ∧ Rg.row u ≤ Rg.row w + 1 := by
  have := Rg.arc_row _ _ ((Fr.adj_iff u w).1 h).2
  rw [RowGraph.row_prv] at this
  exact this

lemma adj_prv (u : Rg.X) : Fr.adj u (Rg.prv u) := by
  have := Fr.adj_next (Rg.prv u)
  rw [RowGraph.next_prv] at this
  exact Fr.adj_symm _ _ this

/-! ### 行间边 -/

lemma ivt {g g' : Rg.X} (hr : Rg.Reach g g') {r : ℤ} (h1 : Rg.row g ≤ r) (h2 : r < Rg.row g') :
    ∃ x y, Rg.arc x y ∧ Rg.row x = r ∧ Rg.row y = r + 1 := by
  induction hr with
  | refl => omega
  | tail _ hbc ih =>
    rename_i b c _
    by_cases hb : r < Rg.row b
    · exact ih hb
    · have := Rg.arc_row _ _ hbc
      exact ⟨b, c, hbc, by omega, by omega⟩

omit Fr in
lemma row_add_smul (g : Rg.X) (a : ℤ) (v : ℤ × ℤ) :
    Rg.row (Rg.add g (a • v)) = Rg.row g + a * det Rg.Acls v := by
  rw [Rg.row_add, Rew.det_zsmul_r]

/-- 任意相邻两行之间有边。 -/
lemma exists_up (i : ℤ) : ∃ a b, Rg.row a = i ∧ Rg.row b = i + 1 ∧ Fr.adj a b := by
  obtain ⟨g, hg⟩ := Rg.cycΓ
  have hN := Rew.N_pos Rg
  set N := det Rg.Acls Rg.Γ with hNdef
  set q := (i - Rg.row g) / N with hq
  have hrq := row_add_smul g q Rg.Γ
  have h2 := row_add_smul g (q + 1) Rg.Γ
  have hreach : Rg.Reach (Rg.add g (q • Rg.Γ)) (Rg.add g ((q + 1) • Rg.Γ)) := by
    have := Rew.reach_shift hg (q • Rg.Γ)
    refine Rew.reach_congr this rfl ?_
    rw [Rg.add_add, add_smul, one_smul, add_comm]
  have hlo : q * N ≤ i - Rg.row g := by
    rw [hq]; exact Int.ediv_mul_le _ (by omega)
  have hhi : i - Rg.row g < (q + 1) * N := by
    rw [hq]; exact Int.lt_ediv_add_one_mul_self _ hN
  obtain ⟨x, y, hxy, hx, hy⟩ := ivt hreach (r := i) (by rw [hrq]; linarith)
    (by rw [h2]; linarith)
  refine ⟨Rg.next x, y, by rw [Rg.row_next, hx], hy, ?_⟩
  rw [Fr.adj_iff, RowGraph.prv_next]
  refine ⟨fun e => ?_, hxy⟩
  have := congrArg Rg.row e
  rw [Rg.row_next] at this
  omega

/-! ### 行内平移 `w₀` -/

/-- `w₀` 平移在行内走的步数。 -/
noncomputable def Lw (g : Rg.X) : ℕ := Classical.choose (Fr.shift g)

lemma Lw_pos (g : Rg.X) : 0 < Fr.Lw g := (Classical.choose_spec (Fr.shift g)).1

lemma add_w₀ (g : Rg.X) : Rg.add g Fr.w₀ = (Rg.next ^ (Fr.Lw g : ℤ)) g := by
  rw [zpow_natCast]; exact (Classical.choose_spec (Fr.shift g)).2.symm

lemma Lw_add (g : Rg.X) (v : ℤ × ℤ) : Fr.Lw (Rg.add g v) = Fr.Lw g := by
  have h1 := Fr.add_w₀ (Rg.add g v)
  have h2 : (Rg.next ^ (Fr.Lw g : ℤ)) (Rg.add g v) = Rg.add (Rg.add g v) Fr.w₀ := by
    rw [RowGraph.zpow_add_shift, ← Fr.add_w₀, Rew.shift_comm]
  have := RowGraph.zpow_inj (h1.symm.trans h2.symm)
  exact_mod_cast this

lemma det_w₀ : det Rg.Acls Fr.w₀ = 0 := by
  obtain ⟨g, -⟩ := Rg.cycΓ
  have h := Rg.row_add g Fr.w₀
  rw [Fr.add_w₀, RowGraph.row_zpow'] at h
  omega

lemma add_smul_w₀ (g : Rg.X) (m : ℤ) : Rg.add g (m • Fr.w₀) = (Rg.next ^ (m * Fr.Lw g)) g := by
  induction m using Int.induction_on with
  | zero => simp [Rg.add_zero]
  | succ i ih =>
    rw [add_smul, one_smul, ← Rg.add_add, Fr.add_w₀ (Rg.add g ((i : ℤ) • Fr.w₀)), Fr.Lw_add, ih,
      ← RowGraph.zpow_add_apply]
    congr 2
    ring
  | pred i ih =>
    set y := Rg.add g ((-(i : ℤ) - 1) • Fr.w₀) with hy
    have h1 : Rg.add y Fr.w₀ = Rg.add g ((-(i : ℤ)) • Fr.w₀) := by
      rw [hy, Rg.add_add, sub_smul, one_smul, sub_add_cancel]
    have h2 := Fr.add_w₀ y
    rw [hy, Fr.Lw_add, ← hy, h1, ih] at h2
    have h3 : y = (Rg.next ^ (-(Fr.Lw g : ℤ))) ((Rg.next ^ (Fr.Lw g : ℤ)) y) := by
      rw [← RowGraph.zpow_add_apply, neg_add_cancel, zpow_zero, Equiv.Perm.one_apply]
    rw [h3, ← h2, ← RowGraph.zpow_add_apply]
    congr 2
    ring

lemma dist_add_smul_w₀ {a A : Rg.X} (hr : Rg.row a = Rg.row A) (m : ℤ) :
    Rg.dist (Rg.add a (m • Fr.w₀)) A = Rg.dist a A - m * Fr.Lw a := by
  rw [Fr.add_smul_w₀]
  have h0 := RowGraph.dist_add (g := (Rg.next ^ (m * Fr.Lw a)) a) (h := a) (h' := A)
    (by rw [RowGraph.row_zpow']) hr
  have h1 : Rg.dist ((Rg.next ^ (m * Fr.Lw a)) a) a = -(m * Fr.Lw a) := by
    rw [RowGraph.dist_antisymm (g := a) (by rw [RowGraph.row_zpow']), RowGraph.dist_zpow]
  rw [h1] at h0
  linarith

lemma row_add_smul_w₀ (a : Rg.X) (m : ℤ) : Rg.row (Rg.add a (m • Fr.w₀)) = Rg.row a := by
  rw [Fr.add_smul_w₀, RowGraph.row_zpow']

/-- 两行之间任意远的左边有边。 -/
lemma exists_far_left (i : ℤ) (A B : Rg.X) :
    ∃ ab : Rg.X × Rg.X, Rg.row ab.1 = i ∧ Rg.row ab.2 = i + 1 ∧ Fr.adj ab.1 ab.2 ∧
      (Rg.row A = i → 0 ≤ Rg.dist ab.1 A) ∧ (Rg.row B = i + 1 → 0 < Rg.dist ab.2 B) := by
  obtain ⟨a, b, ha, hb, hab⟩ := Fr.exists_up i
  set m : ℤ := -(|Rg.dist a A| + |Rg.dist b B| + 1) with hm
  refine ⟨(Rg.add a (m • Fr.w₀), Rg.add b (m • Fr.w₀)), by rw [Fr.row_add_smul_w₀, ha],
    by rw [Fr.row_add_smul_w₀, hb], Fr.adj_add hab _, fun hA => ?_, fun hB => ?_⟩
  · rw [Fr.dist_add_smul_w₀ (ha.trans hA.symm)]
    have h1 := Fr.Lw_pos a
    have h2 : m * (Fr.Lw a : ℤ) ≤ m := by
      have : (1 : ℤ) ≤ Fr.Lw a := by exact_mod_cast h1
      nlinarith [abs_nonneg (Rg.dist a A), abs_nonneg (Rg.dist b B)]
    have := neg_abs_le (Rg.dist a A)
    linarith [abs_nonneg (Rg.dist b B)]
  · rw [Fr.dist_add_smul_w₀ (hb.trans hB.symm)]
    have h1 := Fr.Lw_pos b
    have h2 : m * (Fr.Lw b : ℤ) ≤ m := by
      have : (1 : ℤ) ≤ Fr.Lw b := by exact_mod_cast h1
      nlinarith [abs_nonneg (Rg.dist a A), abs_nonneg (Rg.dist b B)]
    have := neg_abs_le (Rg.dist b B)
    linarith [abs_nonneg (Rg.dist a A)]

/-- 两行之间任意远的右边有边。 -/
lemma exists_far_right (i : ℤ) (A B : Rg.X) :
    ∃ ab : Rg.X × Rg.X, Rg.row ab.1 = i ∧ Rg.row ab.2 = i + 1 ∧ Fr.adj ab.1 ab.2 ∧
      (Rg.row A = i → 0 ≤ Rg.dist A ab.1) ∧ (Rg.row B = i + 1 → 0 < Rg.dist B ab.2) := by
  obtain ⟨a, b, ha, hb, hab⟩ := Fr.exists_up i
  set m : ℤ := |Rg.dist a A| + |Rg.dist b B| + 1 with hm
  refine ⟨(Rg.add a (m • Fr.w₀), Rg.add b (m • Fr.w₀)), by rw [Fr.row_add_smul_w₀, ha],
    by rw [Fr.row_add_smul_w₀, hb], Fr.adj_add hab _, fun hA => ?_, fun hB => ?_⟩
  · have hr : Rg.row (Rg.add a (m • Fr.w₀)) = Rg.row A := by rw [Fr.row_add_smul_w₀, ha, hA]
    rw [RowGraph.dist_antisymm hr, Fr.dist_add_smul_w₀ (ha.trans hA.symm)]
    have h1 := Fr.Lw_pos a
    have h2 : m ≤ m * (Fr.Lw a : ℤ) := by
      have : (1 : ℤ) ≤ Fr.Lw a := by exact_mod_cast h1
      nlinarith [abs_nonneg (Rg.dist a A), abs_nonneg (Rg.dist b B)]
    have := le_abs_self (Rg.dist a A)
    linarith [abs_nonneg (Rg.dist b B)]
  · have hr : Rg.row (Rg.add b (m • Fr.w₀)) = Rg.row B := by rw [Fr.row_add_smul_w₀, hb, hB]
    rw [RowGraph.dist_antisymm hr, Fr.dist_add_smul_w₀ (hb.trans hB.symm)]
    have h1 := Fr.Lw_pos b
    have h2 : m ≤ m * (Fr.Lw b : ℤ) := by
      have : (1 : ℤ) ≤ Fr.Lw b := by exact_mod_cast h1
      nlinarith [abs_nonneg (Rg.dist a A), abs_nonneg (Rg.dist b B)]
    have := le_abs_self (Rg.dist b B)
    linarith [abs_nonneg (Rg.dist a A)]

end CoverFrame

end GNW.Five
