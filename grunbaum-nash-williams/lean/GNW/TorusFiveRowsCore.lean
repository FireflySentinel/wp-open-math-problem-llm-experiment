module

public import GNW.TorusFiveAbstract
public import GNW.TorusTight

@[expose] public section

/-!
# 第 5 节：普覆中间隙上的行图（`GNW.Five.RowGraph` 的具体实例，通用部分）

`FiveData.coverRowGraph` 在 `GNW/TorusFiveRows.lean`。

`St : τ.TightSetup`（圈组 `St.A`、方向 `St.Y = Γ`、面势 `St.G`、普覆角高 `St.H`）给出：

* 间隙 `St.Gap = {q : D × ℤ × ℤ // q.1 ∈ St.A}`：`(o, z)` 是普覆中尾在位置 `z` 的 `A` 半边 `o`
  （普覆半边，`α (o, z) = (α o, z + ω o)`，头在位置 `z + ω o`）；
* 平移 `gAdd (o, z) w = (o, z + w)`；
* 行号 `gRow (o, z) = St.lev o z = St.H (σ⁻¹ o, z)`（该点低侧角的 `A` 面高）；
* 行内下一个间隙 `gNext (o, z) = (rowNext o, z + ω o)`；
* 弧 `gArc (d, z) (d', z')`：有 `IsArc St.A` 的弧 `x`，`x.src = inl d`、`x.tgt = inl d'`、
  `z' = z + arcCls x`（`GNW/TorusDigraph.lean` 的弧在普覆中的提升）。

`TightSetup.coverRowGraph` 把它们装成 `RowGraph`，(7) 与类为 `Γ` 的闭途径以环面上闭途径的形式
作为假设 `hseven`、`hcyc` 传入（普覆中的可达与环面上的闭途径互相翻译：`reach_walk`、`walk_reach`）。
`rowSetup` 由 `hmax` 造出 `TightSetup`，其 `A`、`Y`、`p` 在定义上就是给定的 `A`、`Γ`、`a`。
`kℓ_le_N`：`k ∣ σ`、`ℓ ∣ σ + 1` 给出 `k`、`ℓ` 互素，于是 `kℓ ∣ N`。
-/

open Equiv Function

set_option linter.unusedSectionVars false

namespace GNW.CMap.TorusCoords

variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D}

/-! ## 由 `hmax` 造 `TightSetup` -/

section Setup

variable {τ : M.TorusCoords}

private lemma fr_det_zsmul (t : ℤ) (x y : ℤ × ℤ) : det (t • x) y = t * det x y := by
  simp only [det, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring

private lemma fr_det_list_sum (l : List (ℤ × ℤ)) (Y : ℤ × ℤ) :
    det l.sum Y = (l.map fun x => det x Y).sum := by
  induction l with
  | nil => simp [det_zero_left]
  | cons x l ih => simp [det_add_left, ih]

/-- 普覆中位置 `w` 处的半边 `e` 与位置 `w'` 处的 `e'`：环面上同面且 `w - G e = w' - G e'` 时同面。 -/
private lemma fr_cover_face_eq (τ : M.TorusCoords) {G : D → ℤ × ℤ}
    (hG : ∀ d, G (M.φ d) = G d + τ.ω d) {e e' : D} {w w' : ℤ × ℤ} (hf : M.face e = M.face e')
    (hw : w - G e = w' - G e') : τ.cover.face (e, w) = τ.cover.face (e', w') := by
  rw [M.face_eq_iff] at hf
  obtain ⟨k, hk⟩ := hf.exists_nat_pow_eq
  have key : ∀ j : ℕ, (τ.cover.φ ^ j) (e, w) = ((M.φ ^ j) e, w + (G ((M.φ ^ j) e) - G e)) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ', Perm.mul_apply, ih, cover_φ_apply, pow_succ', Perm.mul_apply, hG]
      refine Prod.ext rfl ?_
      simp only
      abel
  apply (τ.cover.face_eq_iff _ _).2
  refine ⟨k, ?_⟩
  rw [zpow_natCast, key, hk]
  refine Prod.ext rfl ?_
  have : w' = w - G e + G e' := by rw [← sub_add_cancel w' (G e'), ← hw]
  simp only [this]
  abel

/-- 圈组各圈的类同为 `a` 时，总类是 `圈数 • a`。 -/
theorem cls_eq_card_smul {A : Finset D} (hA : M.IsFamily A) {a : ℤ × ℤ}
    (hcA : ∀ C ∈ M.famCycles A, τ.cls C = a) :
    τ.cls A = ((M.famCycles A).card : ℤ) • a := by
  rw [cls_eq_sum_famCycles hA, Finset.sum_congr rfl hcA, Finset.sum_const, natCast_zsmul]

lemma fr_hpY {A : Finset D} (hA : M.IsFamily A) {a Γ : ℤ × ℤ}
    (hcA : ∀ C ∈ M.famCycles A, τ.cls C = a) (hN : 0 < det (τ.cls A) Γ) : 0 < det a Γ := by
  rw [cls_eq_card_smul hA hcA, fr_det_zsmul] at hN
  exact pos_of_mul_pos_right hN (Int.natCast_nonneg _)

/-- `A` 在方向 `Γ` 上取到所有圈组的最大值时，`A` 上有向图 `D` 有势（简单闭途径改接后仍是圈组）。 -/
theorem exists_potential_of_max {A : Finset D} (hA : M.IsFamily A) {Γ : ℤ × ℤ}
    (hmax : ∀ A' : Finset D, M.IsFamily A' → det (τ.cls A') Γ ≤ det (τ.cls A) Γ) :
    ∃ P : M.Node → ℤ, ∀ x : M.Arc, M.IsArc A x → P x.src ≤ P x.tgt + det (M.arcCls τ.ω x) Γ := by
  refine exists_arcPotential (fun x => det (M.arcCls τ.ω x) Γ) fun W hW => ?_
  have hfam := hW.rewire_isFamily hA
  have hc : τ.cls (M.rewire A W) = τ.cls A - M.walkCls τ.ω W := hW.rewire_sum τ.ω τ.ω_α hA
  have hle := hmax _ hfam
  rw [hc, tdet_sub_left] at hle
  have : det (M.walkCls τ.ω W) Γ = (W.map fun x => det (M.arcCls τ.ω x) Γ).sum := by
    unfold walkCls
    rw [fr_det_list_sum, List.map_map]
    rfl
  linarith

/-- 取定的面势。 -/
noncomputable def frG (τ : M.TorusCoords) : D → ℤ × ℤ := Classical.choose τ.exists_facePotential

lemma frG_spec (τ : M.TorusCoords) (d : D) : frG τ (M.φ d) = frG τ d + τ.ω d :=
  Classical.choose_spec τ.exists_facePotential d

/-- 取定的 `A` 普覆面高。 -/
noncomputable def frH (hτ : τ.IsGood) {A : Finset D} (hA : M.IsFamily A) : τ.cover.Face → ℤ :=
  Classical.choose (exists_height hτ A hA.balanced)

lemma frH_σ (hτ : τ.IsGood) {A : Finset D} (hA : M.IsFamily A) (p : D × ℤ × ℤ) :
    frH hτ hA (τ.cover.cornerFace (M.σ p.1, p.2)) =
      frH hτ hA (τ.cover.cornerFace p) + M.flow A (M.σ p.1) :=
  (Classical.choose_spec (exists_height hτ A hA.balanced)).1 p

lemma frH_shift (hτ : τ.IsGood) {A : Finset D} (hA : M.IsFamily A) (F : τ.cover.Face)
    (w : ℤ × ℤ) : frH hτ hA (τ.shiftFace w F) = frH hτ hA F + det (τ.cls A) w :=
  (Classical.choose_spec (exists_height hτ A hA.balanced)).2 F w

/-- 由 `hmax` 得到的 `TightSetup`：`A`、`Y = Γ`、`p = a` 在定义上就是给定的；`H (q) = frH (q 所在角的面)`。 -/
noncomputable def rowSetup (hτ : τ.IsGood) {A : Finset D} (hA : M.IsFamily A) {a Γ : ℤ × ℤ}
    (ha : Lattice.Primitive a) (hcA : ∀ C ∈ M.famCycles A, τ.cls C = a)
    (hN : 0 < det (τ.cls A) Γ)
    (hmax : ∀ A' : Finset D, M.IsFamily A' → det (τ.cls A') Γ ≤ det (τ.cls A) Γ) :
    τ.TightSetup where
  A := A
  hA := hA
  Y := Γ
  p := a
  hp := ha
  hpY := fr_hpY hA hcA hN
  hcyc := fun d hd => hcA _ (Finset.mem_image_of_mem _ hd)
  hN := hN
  G := frG τ
  hG := frG_spec τ
  P := Classical.choose (exists_potential_of_max hA hmax)
  hP := Classical.choose_spec (exists_potential_of_max hA hmax)
  H := fun q => frH hτ hA (τ.cover.cornerFace q)
  H_σ := fun d z => frH_σ hτ hA (d, z)
  H_face := fun d z d' z' hf hw => by
    show frH hτ hA (τ.cover.face (M.σ d, z)) = frH hτ hA (τ.cover.face (M.σ d', z'))
    rw [fr_cover_face_eq τ (frG_spec τ) hf hw]
  H_shift := fun d z w => by
    show frH hτ hA (τ.cover.face (M.σ d, z + w)) = frH hτ hA (τ.cover.face (M.σ d, z)) + _
    rw [← frH_shift]
    rfl
  hsurj := hτ.2.1 Γ (by rintro rfl; rw [det_zero_right] at hN; exact lt_irrefl 0 hN)

/-- `N ≥ kℓ`：`A = k • a`、`B = ℓ • b`、`A − B = Γ`、`det T Γ = 1`。`σ = det A T` 是 `k` 的倍数，
`det B T = σ + 1` 是 `ℓ` 的倍数，故 `k`、`ℓ` 互素；`k`、`ℓ` 都整除 `N = det A Γ = det B Γ`。 -/
theorem kℓ_le_N {k ℓ : ℕ} {a b Γ T XA XB : ℤ × ℤ} (hXA : XA = (k : ℤ) • a)
    (hXB : XB = (ℓ : ℤ) • b) (hd : XA - XB = Γ) (hTΓ : det T Γ = 1)
    (hSB : det XB Γ = det XA Γ) (hN : 0 < det XA Γ) : (k : ℤ) * ℓ ≤ det XA Γ := by
  have hXB' : XB = XA - Γ := by rw [← hd]; abel
  obtain ⟨x, hx⟩ : (k : ℤ) ∣ det XA T := ⟨det a T, by rw [hXA, fr_det_zsmul]⟩
  obtain ⟨y, hy⟩ : (ℓ : ℤ) ∣ det XA T + 1 := ⟨det b T, by
    have h1 : det XB T = det XA T + 1 := by
      rw [hXB', tdet_sub_left]
      have : det Γ T = -det T Γ := by simp only [det]; ring
      rw [this, hTΓ]; ring
    rw [← h1, hXB, fr_det_zsmul]⟩
  have hcop : IsCoprime (k : ℤ) ℓ := ⟨-x, y, by linear_combination hx - hy⟩
  have h1 : (k : ℤ) ∣ det XA Γ := ⟨det a Γ, by rw [hXA, fr_det_zsmul]⟩
  have h2 : (ℓ : ℤ) ∣ det XA Γ := ⟨det b Γ, by rw [← hSB, hXB, fr_det_zsmul]⟩
  exact Int.le_of_dvd hN (hcop.mul_dvd h1 h2)

end Setup

/-! ## 间隙、行、行内后继、弧 -/

namespace TightSetup

variable {τ : M.TorusCoords} (St : τ.TightSetup)

/-- 间隙：`(o, z)` 是普覆中尾在位置 `z` 的 `A` 半边 `o`。 -/
abbrev Gap : Type _ := {q : D × ℤ × ℤ // q.1 ∈ St.A}

/-- 平移 `(o, z) ↦ (o, z + w)`。 -/
def gAdd (g : St.Gap) (w : ℤ × ℤ) : St.Gap := ⟨(g.1.1, g.1.2 + w), g.2⟩

/-- 行内向右的下一个间隙 `(o, z) ↦ (rowNext o, z + ω o)`。 -/
noncomputable def gNext : Perm St.Gap where
  toFun g := ⟨(M.rowNext St.A g.1.1, g.1.2 + τ.ω g.1.1), St.hA.rowNext_mem g.2⟩
  invFun g := ⟨(M.rowPrev St.A g.1.1, g.1.2 - τ.ω (M.rowPrev St.A g.1.1)), St.hA.rowPrev_mem g.2⟩
  left_inv g := by
    obtain ⟨⟨o, z⟩, ho⟩ := g
    refine Subtype.ext (Prod.ext (St.hA.rowPrev_rowNext ho) ?_)
    show z + τ.ω o - τ.ω (M.rowPrev St.A (M.rowNext St.A o)) = z
    rw [St.hA.rowPrev_rowNext ho, add_sub_cancel_right]
  right_inv g := by
    obtain ⟨⟨o, z⟩, ho⟩ := g
    refine Subtype.ext (Prod.ext (St.hA.rowNext_rowPrev ho) ?_)
    show z - τ.ω (M.rowPrev St.A o) + τ.ω (M.rowPrev St.A o) = z
    exact sub_add_cancel _ _

/-- 行号：该点低侧角的 `A` 面高 `St.lev o z = St.H (σ⁻¹ o, z)`。 -/
def gRow (g : St.Gap) : ℤ := St.lev g.1.1 g.1.2

/-- 有向图 `D` 的弧在普覆中的提升。 -/
def gArc (g h : St.Gap) : Prop :=
  ∃ x : M.Arc, M.IsArc St.A x ∧ x.src = Sum.inl g.1.1 ∧ x.tgt = Sum.inl h.1.1 ∧
    h.1.2 = g.1.2 + M.arcCls τ.ω x

@[simp] lemma gAdd_val (g : St.Gap) (w : ℤ × ℤ) : (St.gAdd g w).1 = (g.1.1, g.1.2 + w) := rfl

@[simp] lemma gNext_val (g : St.Gap) :
    (St.gNext g).1 = (M.rowNext St.A g.1.1, g.1.2 + τ.ω g.1.1) := rfl

lemma gAdd_zero (g : St.Gap) : St.gAdd g 0 = g := Subtype.ext (Prod.ext rfl (add_zero _))

lemma gAdd_add (g : St.Gap) (v w : ℤ × ℤ) : St.gAdd (St.gAdd g v) w = St.gAdd g (v + w) :=
  Subtype.ext (Prod.ext rfl (add_assoc _ _ _))

lemma gAdd_inj (g : St.Gap) (v w : ℤ × ℤ) (h : St.gAdd g v = St.gAdd g w) : v = w :=
  add_left_cancel (congrArg (fun x : St.Gap => x.1.2) h)

lemma gRow_add (g : St.Gap) (w : ℤ × ℤ) :
    St.gRow (St.gAdd g w) = St.gRow g + det (τ.cls St.A) w :=
  St.lev_shift _ _ _

lemma gRow_next (g : St.Gap) : St.gRow (St.gNext g) = St.gRow g :=
  St.lev_rowNext g.2 g.1.2

lemma gNext_add (g : St.Gap) (w : ℤ × ℤ) : St.gNext (St.gAdd g w) = St.gAdd (St.gNext g) w :=
  Subtype.ext (Prod.ext rfl (add_right_comm _ _ _))

/-! ### 行：同号即同线，线不闭合 -/

lemma gNext_pow_val (n : ℕ) (g : St.Gap) : ((St.gNext ^ n) g).1 = St.rowsPf_nx^[n] g.1 := by
  induction n with
  | zero => rw [pow_zero, Perm.one_apply]; rfl
  | succ n ih =>
    rw [pow_succ', Perm.mul_apply, Function.iterate_succ_apply', ← ih]
    rfl

lemma gNext_zpow_sub (m n : ℕ) (x : St.Gap) :
    (St.gNext ^ ((m : ℤ) - n)) ((St.gNext ^ n) x) = (St.gNext ^ m) x := by
  rw [zpow_sub, Perm.mul_apply, zpow_natCast, zpow_natCast, Perm.inv_def, Equiv.symm_apply_apply]

/-- 同一行（层号相同）的两个间隙由 `gNext` 的整数次幂相连。 -/
theorem gSame_row (g h : St.Gap) (hr : St.gRow g = St.gRow h) :
    ∃ k : ℤ, (St.gNext ^ k) g = h := by
  obtain ⟨⟨o₁, z₁⟩, h₁⟩ := g
  obtain ⟨⟨o₂, z₂⟩, h₂⟩ := h
  have hl : St.lev o₁ z₁ = St.lev o₂ z₂ := hr
  obtain ⟨j, hj⟩ := St.rowsPf_same_orb h₁ h₂ hl
  have hiter : St.rowsPf_nx^[j] (o₁, z₁) = (o₂, z₁ + St.rowsPf_S o₁ j) := by
    rw [St.rowsPf_nx_iter, hj]
  have hlev : St.lev o₂ (z₁ + St.rowsPf_S o₁ j) = St.lev o₁ z₁ := by
    have h := St.rowsPf_lev_iter (q := (o₁, z₁)) h₁ j
    rw [hiter] at h
    exact h
  have hw : det St.p (z₂ - (z₁ + St.rowsPf_S o₁ j)) = 0 := by
    have h := St.lev_shift o₂ (z₁ + St.rowsPf_S o₁ j) (z₂ - (z₁ + St.rowsPf_S o₁ j))
    rw [add_sub_cancel, rowsPf_det_cls, hlev, hl] at h
    have hk := St.rowsPf_k_pos
    have h0 : (St.rowsPf_k : ℤ) * det St.p (z₂ - (z₁ + St.rowsPf_S o₁ j)) = 0 := by linarith
    rcases mul_eq_zero.1 h0 with h' | h'
    · omega
    · exact h'
  obtain ⟨s, hs⟩ := Lattice.eq_smul_of_det_eq_zero St.hp (V := z₂ - (z₁ + St.rowsPf_S o₁ j)) (by
    simp only [det] at hw
    simp only [Lattice.det]
    linarith)
  obtain ⟨a, b, hab⟩ : ∃ a b : ℕ, s = a - b :=
    ⟨s.toNat, (-s).toNat, (Int.toNat_sub_toNat_neg s).symm⟩
  let g₀ : St.Gap := ⟨(o₁, z₁ - (b : ℤ) • St.p), h₁⟩
  have e1 : (St.gNext ^ (b * minimalPeriod (M.rowNext St.A) o₁)) g₀ = ⟨(o₁, z₁), h₁⟩ := by
    apply Subtype.ext
    rw [gNext_pow_val]
    show St.rowsPf_nx^[b * minimalPeriod (M.rowNext St.A) o₁] (o₁, z₁ - (b : ℤ) • St.p) = (o₁, z₁)
    rw [St.rowsPf_nx_period_mul h₁, sub_add_cancel]
  have e2 : (St.gNext ^ (j + a * minimalPeriod (M.rowNext St.A) o₁)) g₀ = ⟨(o₂, z₂), h₂⟩ := by
    apply Subtype.ext
    rw [gNext_pow_val]
    show St.rowsPf_nx^[j + a * minimalPeriod (M.rowNext St.A) o₁] (o₁, z₁ - (b : ℤ) • St.p) =
      (o₂, z₂)
    rw [Function.iterate_add_apply, St.rowsPf_nx_period_mul h₁, St.rowsPf_nx_iter]
    simp only
    rw [hj]
    congr 1
    have hz : z₂ = (z₂ - (z₁ + St.rowsPf_S o₁ j)) + (z₁ + St.rowsPf_S o₁ j) := by abel
    rw [hz, hs, hab, sub_smul]
    abel
  refine ⟨((j + a * minimalPeriod (M.rowNext St.A) o₁ : ℕ) : ℤ) -
    ((b * minimalPeriod (M.rowNext St.A) o₁ : ℕ) : ℤ), ?_⟩
  rw [← e1, St.gNext_zpow_sub, e2]

/-- 行是直线：`gNext` 的非零次幂没有不动点（每个圈的类 `p ≠ 0`）。 -/
theorem gNext_pow_ne (g : St.Gap) (k : ℤ) (hk : k ≠ 0) : (St.gNext ^ k) g ≠ g := by
  have hnat : ∀ n : ℕ, 0 < n → (St.gNext ^ n) g ≠ g := by
    intro n hn h
    obtain ⟨⟨o, z⟩, ho⟩ := g
    have hfix : IsPeriodicPt St.rowsPf_nx n (o, z) := by
      have := congrArg Subtype.val h
      rw [gNext_pow_val] at this
      exact this
    have h2 : St.rowsPf_nx^[n * minimalPeriod (M.rowNext St.A) o] (o, z) = (o, z) :=
      hfix.mul_const _
    rw [St.rowsPf_nx_period_mul ho] at h2
    have h3 : (n : ℤ) • St.p = 0 :=
      add_left_cancel ((congrArg Prod.snd h2).trans (add_zero z).symm)
    have h4 := Lattice.eq_zero_of_smul_eq_zero St.hp.ne_zero h3
    omega
  rcases lt_or_gt_of_ne hk with hk | hk
  · intro h
    apply hnat k.natAbs (by omega)
    have e : ((k.natAbs : ℕ) : ℤ) = -k := by omega
    calc (St.gNext ^ k.natAbs) g = (St.gNext ^ ((k.natAbs : ℕ) : ℤ)) g := by rw [zpow_natCast]
      _ = (St.gNext ^ (-k)) g := by rw [e]
      _ = (St.gNext ^ (-k)) ((St.gNext ^ k) g) := by rw [h]
      _ = g := by rw [zpow_neg, Perm.inv_def, Equiv.symm_apply_apply]
  · have e : k = ((k.natAbs : ℕ) : ℤ) := by omega
    rw [e, zpow_natCast]
    exact hnat _ (by omega)

/-! ### 弧 -/

/-- 同一顶点处各角的高在 `[lev, lev + 1]` 中。 -/
lemma H_bound {o : D} (ho : o ∈ St.A) {c : D} (hc : M.vert c = M.vert o) (z : ℤ × ℤ) :
    St.lev o z ≤ St.H (c, z) ∧ St.H (c, z) ≤ St.lev o z + 1 := by
  obtain ⟨m, L, -, -, -, -, -, hcov, hH⟩ := St.vertex_struct ho
  obtain ⟨j, hj, rfl⟩ := hcov c hc
  rw [hH j hj z]
  split_ifs <;> omega

/-- 行上的弧（`z⁻ → z⁺`）。 -/
theorem gArc_next (g : St.Gap) : St.gArc g (St.gNext g) := by
  obtain ⟨⟨o, z⟩, ho⟩ := g
  refine ⟨⟨M.vIn St.A (M.head o), none, M.vOut St.A (M.head o)⟩, Or.inl ⟨_, rfl⟩, ?_, ?_, ?_⟩
  · exact St.hA.vIn_head ho
  · show M.vOut St.A (M.head o) = Sum.inl (M.rowNext St.A o)
    rw [← St.hA.vert_rowNext ho]
    exact St.hA.vOut_vert (St.hA.rowNext_mem ho)
  · show z + τ.ω o = z + M.arcCls τ.ω ⟨M.vIn St.A (M.head o), none, M.vOut St.A (M.head o)⟩
    simp only [arcCls, St.hA.vIn_head ho, nodeVolt, labVolt, add_zero]

/-- 弧只连同行或相邻行。 -/
theorem gArc_row {g h : St.Gap} (hgh : St.gArc g h) :
    St.gRow h ≤ St.gRow g + 1 ∧ St.gRow g ≤ St.gRow h + 1 := by
  obtain ⟨⟨d1, z⟩, hd1'⟩ := g
  obtain ⟨⟨d2, z2⟩, hd2'⟩ := h
  have hd1 : d1 ∈ St.A := hd1'
  have hd2 : d2 ∈ St.A := hd2'
  obtain ⟨x, hx, hsrc, htgt, hpos⟩ := hgh
  show St.lev d2 z2 ≤ St.lev d1 z + 1 ∧ St.lev d1 z ≤ St.lev d2 z2 + 1
  have hsrc' : x.src = Sum.inl d1 := hsrc
  have htgt' : x.tgt = Sum.inl d2 := htgt
  have hpos' : z2 = z + M.arcCls τ.ω x := hpos
  clear hsrc htgt hpos
  rcases hx with ⟨v, rfl⟩ | ⟨e, rfl⟩
  · dsimp only at hsrc' htgt' hpos'
    obtain ⟨-, h1⟩ := vIn_spec hsrc'
    obtain ⟨-, h2⟩ := vOut_spec htgt'
    have he : d2 = M.rowNext St.A d1 := St.hA.eq_rowNext hd1 hd2 (h2.trans h1.symm)
    subst he
    have hz : z2 = z + τ.ω d1 := by
      rw [hpos']
      simp only [arcCls, hsrc', nodeVolt, labVolt, add_zero]
    subst hz
    have := St.lev_rowNext hd1 z
    omega
  · dsimp only at hsrc' htgt' hpos'
    obtain ⟨-, h1⟩ := vIn_spec hsrc'
    obtain ⟨-, h2⟩ := vOut_spec htgt'
    have ho1 := St.hA.rowNext_mem hd1
    have hvo1 : M.vert (M.rowNext St.A d1) = M.vert e := (St.hA.vert_rowNext hd1).trans h1
    have hz : z2 = z + τ.ω d1 + τ.ω e := by
      rw [hpos']
      simp only [arcCls, hsrc', nodeVolt, labVolt, add_assoc]
    subst hz
    have hr1 := St.lev_rowNext hd1 z
    have hc1 : M.vert (M.σ.symm e) = M.vert (M.rowNext St.A d1) := by
      rw [hvo1, ← M.vert_σ (M.σ.symm e), Equiv.apply_symm_apply]
    have hc2 : M.vert (M.α e) = M.vert d2 := h2.symm
    have B1 := St.H_bound ho1 hc1 (z + τ.ω d1)
    have B2 := St.H_bound hd2 hc2 (z + τ.ω d1 + τ.ω e)
    have heq : St.H (M.σ.symm e, z + τ.ω d1) = St.H (M.α e, z + τ.ω d1 + τ.ω e) := by
      apply St.H_face
      · rw [Equiv.apply_symm_apply, M.face_eq_iff]
        exact ⟨1, by rw [zpow_one]; rfl⟩
      · rw [Equiv.apply_symm_apply]
        have e' : St.G (M.σ (M.α e)) = St.G e + τ.ω e := St.hG e
        rw [e']
        abel
    omega

theorem gArc_add (g h : St.Gap) (w : ℤ × ℤ) (hgh : St.gArc g h) :
    St.gArc (St.gAdd g w) (St.gAdd h w) := by
  obtain ⟨x, hx, hs, ht, hp⟩ := hgh
  refine ⟨x, hx, hs, ht, ?_⟩
  show h.1.2 + w = g.1.2 + w + M.arcCls τ.ω x
  rw [hp, add_right_comm]

/-! ### 普覆中的可达与环面上的途径 -/

lemma isArc_src (hspan : ∀ v : M.Vertex, ∃ d ∈ St.A, M.vert d = v) {x : M.Arc}
    (hx : M.IsArc St.A x) : ∃ d ∈ St.A, x.src = Sum.inl d := by
  have : ∃ v, x.src = M.vIn St.A v := by
    rcases hx with ⟨v, rfl⟩ | ⟨e, rfl⟩
    · exact ⟨v, rfl⟩
    · exact ⟨_, rfl⟩
  obtain ⟨v, hv⟩ := this
  obtain ⟨d, hd, rfl⟩ := hspan v
  exact ⟨_, St.hA.rowPrev_mem hd, hv.trans (St.hA.vIn_vert hd)⟩

lemma isArc_tgt (hspan : ∀ v : M.Vertex, ∃ d ∈ St.A, M.vert d = v) {x : M.Arc}
    (hx : M.IsArc St.A x) : ∃ d ∈ St.A, x.tgt = Sum.inl d := by
  have : ∃ v, x.tgt = M.vOut St.A v := by
    rcases hx with ⟨v, rfl⟩ | ⟨e, rfl⟩
    · exact ⟨v, rfl⟩
    · exact ⟨_, rfl⟩
  obtain ⟨v, hv⟩ := this
  obtain ⟨d, hd, rfl⟩ := hspan v
  exact ⟨d, hd, hv.trans (St.hA.vOut_vert hd)⟩

/-- 普覆中的可达给出环面上首尾相接的一串弧，位移是它们的类之和。 -/
theorem reach_walk {g h : St.Gap} (hr : Relation.ReflTransGen St.gArc g h) :
    ∃ W : List M.Arc, (∀ x ∈ W, M.IsArc St.A x) ∧
      (Sum.inl g.1.1 :: W.map Arc.tgt) = W.map Arc.src ++ [Sum.inl h.1.1] ∧
      h.1.2 = g.1.2 + M.walkCls τ.ω W := by
  induction hr with
  | refl => exact ⟨[], fun x hx => by simp at hx, rfl, by simp [walkCls]⟩
  | tail _ hbc ih =>
    obtain ⟨W, hW, hch, hpos⟩ := ih
    obtain ⟨x, hx, hsrc, htgt, hp⟩ := hbc
    refine ⟨W ++ [x], fun y hy => ?_, ?_, ?_⟩
    · rcases List.mem_append.1 hy with hy | hy
      · exact hW y hy
      · rw [List.mem_singleton.1 hy]; exact hx
    · rw [List.map_append, List.map_append, List.map_singleton, List.map_singleton,
        ← List.cons_append, hch, hsrc, htgt]
    · rw [hp, hpos, walkCls_append, add_assoc]
      simp [walkCls]

/-- 环面上首尾相接的一串弧从任一间隙出发都能提升成普覆中的可达。 -/
theorem walk_reach (hspan : ∀ v : M.Vertex, ∃ d ∈ St.A, M.vert d = v) :
    ∀ (W : List M.Arc) (g : St.Gap) (y : M.Node), (∀ x ∈ W, M.IsArc St.A x) →
      (Sum.inl g.1.1 :: W.map Arc.tgt) = W.map Arc.src ++ [y] →
      ∃ h : St.Gap, Sum.inl h.1.1 = y ∧ h.1.2 = g.1.2 + M.walkCls τ.ω W ∧
        Relation.ReflTransGen St.gArc g h
  | [], g, y, _, hch => ⟨g, by simpa using hch, by simp [walkCls], .refl⟩
  | x :: W, g, y, hW, hch => by
    simp only [List.map_cons, List.cons_append, List.cons.injEq] at hch
    obtain ⟨h1, h2⟩ := hch
    obtain ⟨d, hd, hdt⟩ := St.isArc_tgt hspan (hW x (by simp))
    obtain ⟨h, hy, hpos, hr⟩ := walk_reach hspan W ⟨(d, g.1.2 + M.arcCls τ.ω x), hd⟩ y
      (fun x' hx' => hW x' (List.mem_cons_of_mem _ hx'))
      (by show Sum.inl d :: _ = _; rw [← hdt]; exact h2)
    refine ⟨h, hy, ?_, Relation.ReflTransGen.head ⟨x, hW x (by simp), h1.symm, hdt, rfl⟩ hr⟩
    rw [hpos]
    simp only [walkCls, List.map_cons, List.sum_cons]
    abel

private lemma fr_rotate_one (x : M.Arc) (W : List M.Arc) : (x :: W).rotate 1 = W ++ [x] :=
  (List.rotate_cons_succ W x 0).trans (List.rotate_zero _)

/-- PROOF.md (7) 在普覆中的形式（由环面上闭途径的 (7) 得到）。 -/
theorem gSeven (hseven : ∀ W : List M.Arc, M.IsClosedWalk St.A W →
      0 ≤ det (M.walkCls τ.ω W) St.Y ∧
        (det (M.walkCls τ.ω W) St.Y = 0 → ∃ j : ℕ, M.walkCls τ.ω W = (j : ℤ) • St.Y))
    (g : St.Gap) (w : ℤ × ℤ) (hr : Relation.ReflTransGen St.gArc g (St.gAdd g w)) :
    0 ≤ det w St.Y ∧ (det w St.Y = 0 → ∃ j : ℕ, w = (j : ℤ) • St.Y) := by
  obtain ⟨W, hW, hch, hpos⟩ := St.reach_walk hr
  have hw : w = M.walkCls τ.ω W := add_left_cancel hpos
  subst hw
  cases W with
  | nil => exact ⟨by simp [walkCls, det_zero_left], fun _ => ⟨0, by simp [walkCls]⟩⟩
  | cons x W =>
    refine hseven _ ⟨List.cons_ne_nil _ _, hW, ?_⟩
    simp only [List.map_cons, List.cons_append, List.cons.injEq] at hch
    obtain ⟨h1, h2⟩ := hch
    rw [fr_rotate_one, List.map_append, List.map_singleton, List.map_cons, ← h1]
    exact h2

/-- 有类为 `Γ` 的闭途径时，普覆中某个间隙能到达它的 `Γ` 平移。 -/
theorem gCyc (hspan : ∀ v : M.Vertex, ∃ d ∈ St.A, M.vert d = v)
    (hcyc : ∃ W : List M.Arc, M.IsClosedWalk St.A W ∧ M.walkCls τ.ω W = St.Y) :
    ∃ g : St.Gap, Relation.ReflTransGen St.gArc g (St.gAdd g St.Y) := by
  obtain ⟨W, hW, hcls⟩ := hcyc
  obtain ⟨x, W', rfl⟩ := List.exists_cons_of_ne_nil hW.ne_nil
  obtain ⟨d, hd, hsrc⟩ := St.isArc_src hspan (hW.arc x (by simp))
  have hchain : (x :: W').map Arc.tgt = W'.map Arc.src ++ [x.src] := by
    have := hW.chain
    rw [fr_rotate_one, List.map_append, List.map_singleton] at this
    exact this
  have hch : (Sum.inl d :: (x :: W').map Arc.tgt) = (x :: W').map Arc.src ++ [x.src] := by
    rw [hchain, List.map_cons, List.cons_append, hsrc]
  obtain ⟨h, hy, hpos, hr⟩ := St.walk_reach hspan (x :: W') ⟨(d, 0), hd⟩ x.src hW.arc hch
  refine ⟨⟨(d, 0), hd⟩, ?_⟩
  have e : h = St.gAdd ⟨(d, 0), hd⟩ St.Y := by
    apply Subtype.ext
    apply Prod.ext
    · rw [hsrc] at hy
      exact Sum.inl.inj hy
    · show h.1.2 = 0 + St.Y
      rw [hpos, hcls]
  rw [← e]
  exact hr

/-! ## 装成 `RowGraph` -/

/-- **普覆行图**：`X = St.Gap`，`add = gAdd`，`row = gRow`（`= St.lev`），`next = gNext`，
`arc = gArc`，`Acls = cls St.A`，`Γ = St.Y`。 -/
noncomputable def coverRowGraph (hspan : ∀ v : M.Vertex, ∃ d ∈ St.A, M.vert d = v)
    (T : ℤ × ℤ) (hTΓ : det T St.Y = 1) (k ℓ : ℕ) (hk2 : 2 ≤ k) (hℓ2 : 2 ≤ ℓ)
    (hσk : (k : ℤ) ≤ det (τ.cls St.A) T)
    (hβ : (k : ℤ) + ℓ - 1 ≤ det (τ.cls St.A) St.Y - det (τ.cls St.A) T)
    (hNkℓ : (k : ℤ) * ℓ ≤ det (τ.cls St.A) St.Y)
    (hseven : ∀ W : List M.Arc, M.IsClosedWalk St.A W →
      0 ≤ det (M.walkCls τ.ω W) St.Y ∧
        (det (M.walkCls τ.ω W) St.Y = 0 → ∃ j : ℕ, M.walkCls τ.ω W = (j : ℤ) • St.Y))
    (hcyc : ∃ W : List M.Arc, M.IsClosedWalk St.A W ∧ M.walkCls τ.ω W = St.Y) :
    GNW.Five.RowGraph where
  X := St.Gap
  add := St.gAdd
  add_zero := St.gAdd_zero
  add_add := St.gAdd_add
  add_inj := St.gAdd_inj
  row := St.gRow
  Acls := τ.cls St.A
  row_add := St.gRow_add
  next := St.gNext
  row_next := St.gRow_next
  next_add := St.gNext_add
  same_row := St.gSame_row
  next_pow_ne := St.gNext_pow_ne
  arc := St.gArc
  arc_next := St.gArc_next
  arc_row := fun _ _ h => St.gArc_row h
  arc_add := St.gArc_add
  Γ := St.Y
  T := T
  hTΓ := hTΓ
  k := k
  ℓ := ℓ
  hk2 := hk2
  hℓ2 := hℓ2
  hσk := hσk
  hβ := hβ
  hNkℓ := hNkℓ
  seven := St.gSeven hseven
  cycΓ := St.gCyc hspan hcyc

end TightSetup

end GNW.CMap.TorusCoords
