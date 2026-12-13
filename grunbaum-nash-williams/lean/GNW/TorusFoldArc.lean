module

public import GNW.TorusCylArc
public import GNW.TorusFoldGap

@[expose] public section

/-!
# 截弧带界（PROOF.md (2)）

照 GNW/TorusCylArc.lean 的 `exists_cylArc`：`S'` 的顶点与段排成周期 `2(n'+1)` 的原子序列，碰到 `S` 的叫事件，
各事件“出 − 进”之和 `Σ` 是 `S'` 与洞闭链的交数 `[cls S, cls S']`。改用 `exists_gap_short`（GNW/TorusFoldGap.lean），
得到相邻两事件 `p < e`，`(e − p)·|Σ| ≤ 2(n'+1)`；这段弧上不在 `S` 上的顶点都是 `p`、`e` 之间的偶数原子，
`2·a0 ≤ e − p`，于是 `a0 · |[S', S]| ≤ n' + 1`。
-/

open Equiv Function

set_option linter.unusedSectionVars false

namespace GNW.CMap

variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D}

namespace CylArc

variable {n : ℕ} {S : M.VFCurve n} (CA : CylArc S)

/-- 弧上不在 `S` 上的顶点数（PROOF.md 的 `a₀`）。 -/
noncomputable def a0 : ℕ :=
  (Finset.univ.filter fun k : Fin (CA.m + 1) => ∀ i, M.vert (CA.arc.inC k) ≠ S.vertex i).card

end CylArc

namespace CylArcAux

variable {n n' : ℕ} {S : M.VFCurve n} {S' : M.VFCurve n'}

lemma evIn_bounds (t : ℕ) : 0 ≤ evIn S S' t ∧ evIn S S' t ≤ 1 := by
  unfold evIn VFCurve.inSec VFCurve.holeInd
  split_ifs <;> norm_num

lemma evOut_bounds (t : ℕ) : 0 ≤ evOut S S' t ∧ evOut S S' t ≤ 1 := by
  unfold evOut VFCurve.inSec VFCurve.holeInd
  split_ifs <;> norm_num

namespace Gap

variable (G : Gap S S')

/-- 弧上不在 `S` 上的顶点数至多是 `p`、`e` 之间偶数原子的个数。 -/
lemma two_a0_le (hS : S.IsSimple) (hS' : S'.IsSimple) : 2 * (G.toCylArc hS hS').a0 ≤ G.e - G.p := by
  classical
  have hpe := G.hpe
  have hb := G.b_eq
  -- 起点、终点在 `S` 上的情形
  have h0 : G.p % 2 = 0 → ∀ k : Fin (G.m + 1), k.val = 0 →
      ¬ ∀ i, M.vert ((G.toCylArc hS hS').arc.inC k) ≠ S.vertex i := by
    intro hp k hk hall
    obtain ⟨i, hi⟩ := G.start_vertex hp
    apply hall i
    show M.vert (G.aIn k.val) = S.vertex i
    rw [G.vert_aIn hS k.val (Nat.lt_succ_iff.1 k.isLt), hk, add_zero]
    exact hi
  have hm : G.e % 2 = 0 → ∀ k : Fin (G.m + 1), k.val = G.m →
      ¬ ∀ i, M.vert ((G.toCylArc hS hS').arc.inC k) ≠ S.vertex i := by
    intro he k hk hall
    obtain ⟨i, hi⟩ := G.end_vertex he
    apply hall i
    show M.vert (G.aIn k.val) = S.vertex i
    rw [G.vert_aIn hS k.val (Nat.lt_succ_iff.1 k.isLt), hk, ← hb]
    exact hi
  set F := Finset.univ.filter fun k : Fin (G.m + 1) =>
    ∀ i, M.vert ((G.toCylArc hS hS').arc.inC k) ≠ S.vertex i with hF
  have hcardF : (G.toCylArc hS hS').a0 = F.card := rfl
  rw [hcardF]
  -- 去掉两端
  set lo : ℕ := if G.p % 2 = 0 then 1 else 0 with hlo
  set hi : ℕ := if G.e % 2 = 0 then G.m else G.m + 1 with hhi
  have hsub : F ⊆ Finset.univ.filter fun k : Fin (G.m + 1) => lo ≤ k.val ∧ k.val < hi := by
    intro k hk
    have hk' := (Finset.mem_filter.1 hk).2
    have hkm := Nat.lt_succ_iff.1 k.isLt
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_, ?_⟩
    · rw [hlo]; split_ifs with hp
      · by_contra hc
        exact h0 hp k (by omega) hk'
      · omega
    · rw [hhi]; split_ifs with he
      · by_contra hc
        exact hm he k (by omega) hk'
      · omega
  have hcard_le : F.card ≤ hi - lo := by
    refine (Finset.card_le_card hsub).trans ?_
    have : (Finset.univ.filter fun k : Fin (G.m + 1) => lo ≤ k.val ∧ k.val < hi) ⊆
        (Finset.Ico lo hi).attach.image (fun x => (⟨x.1 % (G.m + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩ :
          Fin (G.m + 1))) := by
      intro k hk
      obtain ⟨-, h1, h2⟩ := Finset.mem_filter.1 hk
      refine Finset.mem_image.2 ⟨⟨k.val, Finset.mem_Ico.2 ⟨h1, h2⟩⟩, Finset.mem_attach _ _, ?_⟩
      apply Fin.ext
      exact Nat.mod_eq_of_lt k.isLt
    refine (Finset.card_le_card this).trans (Finset.card_image_le.trans ?_)
    rw [Finset.card_attach, Nat.card_Ico]
  -- 奇偶分情形
  have hnb := G.not_both
  rcases Nat.mod_two_eq_zero_or_one G.p with hp | hp <;>
    rcases Nat.mod_two_eq_zero_or_one G.e with he | he
  · have e1 := G.p_even hp; have e2 := G.e_even he
    have hm1 : 1 ≤ G.m := by
      by_contra hc; exact hnb (by omega) ⟨hp, he⟩
    have hl : lo = 1 := by rw [hlo, if_pos hp]
    have hh : hi = G.m := by rw [hhi, if_pos he]
    omega
  · have e1 := G.p_even hp; have e2 := G.e_odd he
    have hl : lo = 1 := by rw [hlo, if_pos hp]
    have hh : hi = G.m + 1 := by rw [hhi, if_neg (by omega)]
    omega
  · have e1 := G.p_odd hp; have e2 := G.e_even he
    have hl : lo = 0 := by rw [hlo, if_neg (by omega)]
    have hh : hi = G.m := by rw [hhi, if_pos he]
    omega
  · have e1 := G.p_odd hp; have e2 := G.e_odd he
    have hl : lo = 0 := by rw [hlo, if_neg (by omega)]
    have hh : hi = G.m + 1 := by rw [hhi, if_neg (by omega)]
    omega

end Gap

end CylArcAux

namespace TorusCoords

variable {τ : M.TorusCoords}

/-- **截弧带界**（PROOF.md (2)）。 -/
theorem exists_cylArc_short (hM : M.IsTorus) (hτ : τ.IsGood) {A : Finset D} (hA : M.IsFamily A)
    {n : ℕ} (S : M.VFCurve n) (hS : S.IsSimple)
    (hSN : ((n + 1 : ℕ) : ℤ) = det (τ.cls A) (τ.curveCls S))
    {n' : ℕ} (S' : M.VFCurve n') (hS' : S'.IsSimple)
    (hS'N : ((n' + 1 : ℕ) : ℤ) = det (τ.cls A) (τ.curveCls S'))
    (hcross : det (τ.curveCls S') (τ.curveCls S) ≠ 0) :
    ∃ CA : CylArc S, CA.APos A ∧
      (CA.a0 : ℤ) * |det (τ.curveCls S') (τ.curveCls S)| ≤ n' + 1 := by
  obtain ⟨Q, hQ0⟩ := M.exists_sigmaPotential ((M.balanced_iff_balancedN A).1 hA.balanced)
  have hQ : ∀ c, Q (M.σ c) = Q c + M.flow A (M.σ c) := fun c => by
    rw [M.flow_eq_flowN]; exact hQ0 c
  have hanti : det (τ.curveCls S') (τ.curveCls S) = - det (τ.curveCls S) (τ.curveCls S') := by
    unfold det; ring
  have hSig : ∑ t ∈ (Finset.range (2 * (n' + 1))).filter (CylArcAux.Ev S S'),
      (CylArcAux.evOut S S' t - CylArcAux.evIn S S' t) = det (τ.curveCls S) (τ.curveCls S') := by
    rw [← CylArcAux.crossing_eq_sum S S' hS, hτ.1 n' S' S.holeSet (VFCurve.holeSet_balanced hS),
      VFCurve.cls_holeSet hS τ]
  have hsum : ∑ t ∈ (Finset.range (2 * (n' + 1))).filter (CylArcAux.Ev S S'),
      (CylArcAux.evOut S S' t - CylArcAux.evIn S S' t) ≠ 0 := by
    rw [hSig]
    intro h
    apply hcross
    rw [hanti, h, neg_zero]
  obtain ⟨p, e, hp, he, hpe, hle, hgap, hne, hbd⟩ := exists_gap_short (by omega)
    (CylArcAux.Ev S S') (CylArcAux.evIn S S') (CylArcAux.evOut S S') (CylArcAux.Ev_add S S')
    (CylArcAux.evIn_add S S') (CylArcAux.evOut_add S S') CylArcAux.evIn_bounds
    CylArcAux.evOut_bounds hsum
  let G : CylArcAux.Gap S S' := ⟨p, e, hp, he, hpe, hle, hgap, hne⟩
  refine ⟨G.toCylArc hS hS', G.apos hτ hA hSN hS'N hS hS' hQ, ?_⟩
  have h2 := G.two_a0_le hS hS'
  rw [hSig] at hbd
  have habs : |det (τ.curveCls S') (τ.curveCls S)| = |det (τ.curveCls S) (τ.curveCls S')| := by
    rw [hanti, abs_neg]
  rw [habs]
  have hep : ((e - p : ℕ) : ℤ) = (e : ℤ) - p := Nat.cast_sub hpe.le
  have h2' : 2 * ((G.toCylArc hS hS').a0 : ℤ) ≤ (e : ℤ) - p := by
    have : ((2 * (G.toCylArc hS hS').a0 : ℕ) : ℤ) ≤ ((G.e - G.p : ℕ) : ℤ) := by exact_mod_cast h2
    push_cast at this
    rw [show G.e = e from rfl, show G.p = p from rfl, hep] at this
    exact this
  rw [hep] at hbd
  have habs0 : 0 ≤ |det (τ.curveCls S) (τ.curveCls S')| := abs_nonneg _
  push_cast at hbd
  nlinarith
end TorusCoords

end GNW.CMap
