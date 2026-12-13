module

public import GNW.TorusFoldOrder
public import GNW.TorusFoldCut
public import GNW.TorusSphere
public import GNW.TorusLevel
public import GNW.TorusFoldDiscCore

@[expose] public section

/-!
# `B` 在盘上的面高（PROOF.md 3.2 的表；4.1 的距离条件）

`A`、`B` 都是 `S` 的紧圈组（每个 `S` 顶点处都从扇区外进、扇区内出），`cls A − cls B = d • cls S`。
给定 `A` 在盘 `CD.K` 上的面高 `f`（`inl` 半边两侧之差为 `flow A`，段值 `c0 + stripVal`），构造 `B` 的面高 `φ`：

* `A − B` 在圆柱 `S.cut` 上平衡，有面势 `g`（球面），由 GNW/TorusFoldCut.lean，`g hOut − g hIn = d`；
* 盘的每个面里的 `inl` 半边在 `S.cut` 中同面（`CylDisc.order` 的 (E1)(E2)），`g` 拉回到盘上记 `g̃`；
* `φ := f − g̃`：`inl` 半边两侧之差为 `flow B`，`B` 在每个盘顶点处至多一出一入，故 `IsLip`；
* `A − B` 的面势沿带 `APos` 的截弧不降（每个弧顶点处扇区上 `flow A − flow B ≥ 0`），而 `g hOut − g hIn = d > 0`，
  所以弧从 `hIn` 出发（`bL = hIn`），可用 `CylDisc.order` 的 (E3')；
* 真区里 `p` 侧的段在 `hOut` 中、`q` 侧的段在 `hIn` 中，段值之差为 `i − j − d`。
-/

open Equiv Function

set_option linter.unusedSectionVars false

namespace GNW.CMap

/-! ## 同一顶点处两个角的面高之差（避开一个半边） -/

section Corner

variable {E : Type*} [Fintype E] [DecidableEq E]

/-- 顶点 `v` 处，除半边 `x₀` 外 `f` 取值在 `{-1, 0, 1}` 中、`1` 与 `-1` 各至多一次，则 `v` 处任意两个角
的面高之差至多一（从 `x₀` 出发沿 `σ` 数，不跨过 `x₀`）。 -/
theorem hb_abs_corner_sub_le (N : CMap E) (b : N.Face → ℤ) (f : E → ℤ)
    (hb : ∀ x, f x = b (N.face x) - b (N.face (N.α x))) {v : N.Vertex} (x₀ : E)
    (hx₀ : N.vert x₀ = v)
    (hf : ∀ x, N.vert x = v → x ≠ x₀ → f x = -1 ∨ f x = 0 ∨ f x = 1)
    (hp : ∀ x y, N.vert x = v → N.vert y = v → x ≠ x₀ → y ≠ x₀ → f x = 1 → f y = 1 → x = y)
    (hq : ∀ x y, N.vert x = v → N.vert y = v → x ≠ x₀ → y ≠ x₀ → f x = -1 → f y = -1 → x = y)
    {c c' : E} (hc : N.vert c = v) (hc' : N.vert c' = v) :
    |b (N.cornerFace c) - b (N.cornerFace c')| ≤ 1 := by
  classical
  have hstep : ∀ y, b (N.cornerFace (N.σ y)) = b (N.cornerFace y) + -f (N.σ y) := by
    intro y; rw [hb, N.cornerFace_eq (N.σ y), cornerFace]; ring
  have hpot : ∀ k, b (N.cornerFace ((N.σ ^ k) x₀)) =
      b (N.cornerFace x₀) + ∑ t ∈ Finset.range k, -f ((N.σ ^ (t + 1)) x₀) :=
    fun k => potential_pow' (π := N.σ) (h := fun x => -f x)
      (G := fun y => b (N.cornerFace y)) hstep k x₀
  have hvp : ∀ k, N.vert ((N.σ ^ k) x₀) = v := by
    intro k
    induction k with
    | zero => simpa using hx₀
    | succ k ih => rw [pow_succ', Perm.mul_apply, N.vert_σ, ih]
  -- 避开 `x₀` 的一组半边上 `f` 之和
  have hbound : ∀ T : Finset E, (∀ x ∈ T, N.vert x = v ∧ x ≠ x₀) → |∑ x ∈ T, f x| ≤ 1 := by
    intro T hT
    have hpt : ∀ x ∈ T,
        f x = (if f x = 1 then (1 : ℤ) else 0) - (if f x = -1 then (1 : ℤ) else 0) := by
      intro x hx
      rcases hf x (hT x hx).1 (hT x hx).2 with h | h | h <;> rw [h] <;> norm_num
    rw [Finset.sum_congr rfl hpt, Finset.sum_sub_distrib, Finset.sum_boole, Finset.sum_boole]
    have h1 : (T.filter (fun x => f x = 1)).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro x hx y hy
      rw [Finset.mem_filter] at hx hy
      exact hp x y (hT x hx.1).1 (hT y hy.1).1 (hT x hx.1).2 (hT y hy.1).2 hx.2 hy.2
    have h2 : (T.filter (fun x => f x = -1)).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro x hx y hy
      rw [Finset.mem_filter] at hx hy
      exact hq x y (hT x hx.1).1 (hT y hy.1).1 (hT x hx.1).2 (hT y hy.1).2 hx.2 hy.2
    rw [abs_le]
    constructor <;> omega
  have key : ∀ k k', k' ≤ k → (∀ t < k, (N.σ ^ (t + 1)) x₀ ≠ x₀) →
      (∀ s t, s < t → t < k → (N.σ ^ (s + 1)) x₀ ≠ (N.σ ^ (t + 1)) x₀) →
      |b (N.cornerFace ((N.σ ^ k) x₀)) - b (N.cornerFace ((N.σ ^ k') x₀))| ≤ 1 := by
    intro k k' hkk h1 h2
    rw [hpot k, hpot k', ← Finset.sum_range_add_sum_Ico _ hkk]
    simp only [Finset.sum_neg_distrib]
    rw [show ∀ a b c : ℤ, a + (-b + -c) - (a + -b) = -c from fun a b c => by ring, abs_neg]
    have e2 : ∑ t ∈ Finset.Ico k' k, f ((N.σ ^ (t + 1)) x₀) =
        ∑ x ∈ (Finset.Ico k' k).image (fun t => (N.σ ^ (t + 1)) x₀), f x := by
      rw [Finset.sum_image]
      intro s hs t ht hst
      simp only [Finset.coe_Ico, Set.mem_Ico] at hs ht
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · exact h2 s t hlt ht.2 hst
      · exact h2 t s hlt hs.2 hst.symm
    rw [e2]
    apply hbound
    intro x hx
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hx
    rw [Finset.mem_Ico] at ht
    exact ⟨hvp _, h1 t ht.2⟩
  have hgood : ∀ y, N.vert y = v → ∃ k, (N.σ ^ k) x₀ = y ∧ (∀ t < k, (N.σ ^ (t + 1)) x₀ ≠ x₀) ∧
      ∀ s t, s < t → t < k → (N.σ ^ (s + 1)) x₀ ≠ (N.σ ^ (t + 1)) x₀ := by
    intro y hy
    have hex : ∃ k : ℕ, (N.σ ^ k) x₀ = y :=
      ((N.vert_eq_iff x₀ y).1 (hx₀.trans hy.symm)).exists_nat_pow_eq
    have hback : ∀ p, 0 < p → p ≤ Nat.find hex → (N.σ ^ p) x₀ ≠ x₀ := by
      intro p hp0 hpk heq
      apply Nat.find_min hex (show Nat.find hex - p < Nat.find hex by omega)
      have h1 : (N.σ ^ Nat.find hex) x₀ = (N.σ ^ (Nat.find hex - p)) ((N.σ ^ p) x₀) := by
        rw [← Perm.mul_apply, ← pow_add, Nat.sub_add_cancel hpk]
      rw [heq] at h1
      rw [← h1]
      exact Nat.find_spec hex
    refine ⟨Nat.find hex, Nat.find_spec hex, fun t ht => hback (t + 1) (by omega) (by omega), ?_⟩
    intro s t hst ht heq
    apply hback (t - s) (by omega) (by omega)
    apply (N.σ ^ (s + 1)).injective
    rw [← Perm.mul_apply, ← pow_add, show s + 1 + (t - s) = t + 1 by omega, ← heq]
  obtain ⟨k, hk, hk1, hk2⟩ := hgood c hc
  obtain ⟨k', hk', hk1', hk2'⟩ := hgood c' hc'
  rcases le_total k' k with h | h
  · have := key k k' h hk1 hk2
    rwa [hk, hk'] at this
  · have := key k' k h hk1' hk2'
    rw [hk, hk'] at this
    rwa [abs_sub_comm]

end Corner

variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D} {n : ℕ} {S : M.VFCurve n}

/-! ## 紧圈组在扇区上的流量 -/

/-- 紧圈组在每个扇区上的流量之和为一。 -/
lemma hb_sum_sector {τ : M.TorusCoords} (hτ : τ.IsGood) {C : Finset D} (hC : M.IsFamily C)
    (hSN : ((n + 1 : ℕ) : ℤ) = det (τ.cls C) (τ.curveCls S)) (i : Fin (n + 1)) :
    ∑ d ∈ S.sector i, M.flow C d = 1 := by
  classical
  obtain ⟨⟨d0, hd0C, hd0s⟩, -, hin⟩ := TorusCoords.tight_local hτ hC S hSN i
  simp only [CMap.flow, Finset.sum_sub_distrib, Finset.sum_boole]
  have h1 : (S.sector i).filter (· ∈ C) = {d0} := by
    ext d
    simp only [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨hds, hdC⟩
      exact hC.out_unique hdC hd0C
        ((VFCurve.mem_sector_vert hds).trans (VFCurve.mem_sector_vert hd0s).symm)
    · rintro rfl
      exact ⟨hd0s, hd0C⟩
  have h2 : (S.sector i).filter (fun d => M.α d ∈ C) = ∅ := by
    ext d
    simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
    intro hds hαd
    have := hin (M.α d) hαd (by
      show M.vert (M.α (M.α d)) = S.vertex i
      rw [M.α_α']
      exact VFCurve.mem_sector_vert hds)
    rw [M.α_α'] at this
    exact this hds
  rw [h1, h2]
  simp

/-- 圈组在每个顶点处流量之和为零。 -/
lemma hb_sum_vertex {C : Finset D} (hC : M.IsFamily C) (v : M.Vertex) :
    ∑ d ∈ Finset.univ.filter (fun d => M.vert d = v), M.flow C d = 0 :=
  (M.balanced_iff_balancedN C).1 hC.balanced v

/-! ## `A − B` 的面势沿截弧不降 -/

/-- 截弧的第 `k` 个顶点处，`A − B` 的面势从角 `arc.inC k` 到角 `arc.outC k` 不降：两角之差是扇区
`CA.sector k` 上 `flow A − flow B` 之和；`A` 在扇区里没有入半边，`B` 在扇区里至多一条出半边，而 `B` 有出
半边时 `A` 也经过这一份（不在 `S` 上用 `APos`，在 `S` 上两者都在 `outC` 那份），故其出半边在扇区里。 -/
lemma hb_arc_step {τ : M.TorusCoords} (hτ : τ.IsGood) (hS : S.IsSimple) (CA : CylArc S)
    {A B : Finset D} (hA : M.IsFamily A) (hB : M.IsFamily B)
    (hSN : ((n + 1 : ℕ) : ℤ) = det (τ.cls A) (τ.curveCls S))
    (hSNB : ((n + 1 : ℕ) : ℤ) = det (τ.cls B) (τ.curveCls S)) (hpos : CA.APos A)
    (g : S.cut.Face → ℤ)
    (hg : ∀ x, g (S.cut.cornerFace (S.cut.σ x)) =
      g (S.cut.cornerFace x) + (M.flow A (S.cut.σ x) - M.flow B (S.cut.σ x)))
    (k : Fin (CA.m + 1)) :
    g (S.cut.cornerFace (CA.arc.inC k)) ≤ g (S.cut.cornerFace (CA.arc.outC k)) := by
  classical
  have hex : ∃ t : ℕ, (S.cut.σ ^ t) (CA.arc.inC k) = CA.arc.outC k :=
    (CA.arc.same_vertex k).exists_nat_pow_eq
  obtain ⟨T, hTe, hTmin⟩ : ∃ T, (S.cut.σ ^ T) (CA.arc.inC k) = CA.arc.outC k ∧
      ∀ t < T, (S.cut.σ ^ t) (CA.arc.inC k) ≠ CA.arc.outC k :=
    ⟨Nat.find hex, Nat.find_spec hex, fun t ht => Nat.find_min hex ht⟩
  have hT0 : 0 < T := by
    rcases Nat.eq_zero_or_pos T with h | h
    · exfalso
      apply CA.arc.ne k
      rw [h, pow_zero, Perm.one_apply] at hTe
      exact hTe
    · exact h
  have hpot : g (S.cut.cornerFace (CA.arc.outC k)) = g (S.cut.cornerFace (CA.arc.inC k)) +
      ∑ s ∈ Finset.range T, (M.flow A ((S.cut.σ ^ (s + 1)) (CA.arc.inC k)) -
        M.flow B ((S.cut.σ ^ (s + 1)) (CA.arc.inC k))) := by
    rw [← hTe]
    exact potential_pow' (π := S.cut.σ) (h := fun x => M.flow A x - M.flow B x)
      (G := fun y => g (S.cut.cornerFace y)) hg T _
  have hvert : ∀ s, S.cut.vert ((S.cut.σ ^ s) (CA.arc.inC k)) = CA.arc.vertex k := by
    intro s
    induction s with
    | zero => rw [pow_zero, Perm.one_apply]; rfl
    | succ s ih => rw [pow_succ', Perm.mul_apply, S.cut.vert_σ, ih]
  have hsec : ∀ x, x ∈ CA.sector k ↔ ∃ s < T, (S.cut.σ ^ (s + 1)) (CA.arc.inC k) = x := by
    intro x
    simp only [CylArc.sector, sectorOf, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨j, hj0, rfl, hj⟩
      refine ⟨j - 1, ?_, by rw [Nat.sub_add_cancel hj0]⟩
      by_contra hjT
      exact hj T hT0 (by omega) hTe
    · rintro ⟨s, hs, rfl⟩
      exact ⟨s + 1, Nat.succ_pos s, rfl, fun j' _ hj' => hTmin j' (by omega)⟩
  have aux : ∀ s t, s < t → t < T →
      (S.cut.σ ^ (s + 1)) (CA.arc.inC k) ≠ (S.cut.σ ^ (t + 1)) (CA.arc.inC k) := by
    intro s t hst ht h
    have h1 : (S.cut.σ ^ (t - s)) (CA.arc.inC k) = CA.arc.inC k := by
      apply (S.cut.σ ^ (s + 1)).injective
      rw [← Perm.mul_apply, ← pow_add, show s + 1 + (t - s) = t + 1 by omega, ← h]
    apply hTmin (T - (t - s)) (by omega)
    have h2 : (S.cut.σ ^ T) (CA.arc.inC k) =
        (S.cut.σ ^ (T - (t - s))) ((S.cut.σ ^ (t - s)) (CA.arc.inC k)) := by
      rw [← Perm.mul_apply, ← pow_add, Nat.sub_add_cancel (by omega)]
    rw [h1] at h2
    rw [← h2]
    exact hTe
  have hinj : ∀ s t, s < T → t < T →
      (S.cut.σ ^ (s + 1)) (CA.arc.inC k) = (S.cut.σ ^ (t + 1)) (CA.arc.inC k) → s = t := by
    intro s t hs ht h
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact aux s t hlt ht h
    · exact aux t s hlt hs h.symm
  -- `A` 在扇区里没有入半边
  have hnoin : ∀ s < T, M.α ((S.cut.σ ^ (s + 1)) (CA.arc.inC k)) ∉ A := by
    intro s hs hαA
    have hys : (S.cut.σ ^ (s + 1)) (CA.arc.inC k) ∈ CA.sector k := (hsec _).2 ⟨s, hs, rfl⟩
    have hhead : S.cut.head (M.α ((S.cut.σ ^ (s + 1)) (CA.arc.inC k))) = CA.arc.vertex k := by
      show S.cut.vert (M.α (M.α ((S.cut.σ ^ (s + 1)) (CA.arc.inC k)))) = CA.arc.vertex k
      rw [M.α_α']
      exact hvert (s + 1)
    exact hpos.2.1 k _ hαA hhead (by rw [M.α_α']; exact hys)
  -- `B` 的出半边个数不超过 `A` 的
  have hcard : ((Finset.range T).filter
        (fun s => (S.cut.σ ^ (s + 1)) (CA.arc.inC k) ∈ B)).card ≤
      ((Finset.range T).filter (fun s => (S.cut.σ ^ (s + 1)) (CA.arc.inC k) ∈ A)).card := by
    have hB1 : ((Finset.range T).filter
        (fun s => (S.cut.σ ^ (s + 1)) (CA.arc.inC k) ∈ B)).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro s hs t ht
      rw [Finset.mem_filter, Finset.mem_range] at hs ht
      refine hinj s t hs.1 ht.1 (hB.out_unique hs.2 ht.2 ?_)
      exact VFCurve.vert_eq_of_cut_vert_eq ((hvert (s + 1)).trans (hvert (t + 1)).symm)
    rcases Nat.eq_zero_or_pos ((Finset.range T).filter
        (fun s => (S.cut.σ ^ (s + 1)) (CA.arc.inC k) ∈ B)).card with h0 | hp0
    · rw [h0]
      exact Nat.zero_le _
    · obtain ⟨s, hs⟩ := Finset.card_pos.1 hp0
      rw [Finset.mem_filter, Finset.mem_range] at hs
      have hxv := hvert (s + 1)
      obtain ⟨d', hd'A, hd'v⟩ : ∃ d' ∈ A, S.cut.vert d' = CA.arc.vertex k := by
        by_cases hon : ∃ i, M.vert ((S.cut.σ ^ (s + 1)) (CA.arc.inC k)) = S.vertex i
        · obtain ⟨i, hi⟩ := hon
          have hxs := (TorusCoords.tight_local hτ hB S hSNB i).2.1 _ hs.2 hi
          obtain ⟨d', hd'A, hd's⟩ := (TorusCoords.tight_local hτ hA S hSN i).1
          exact ⟨d', hd'A, (((VFCurve.cut_vert_eq_outC_iff hS i d').2 hd's).trans
            ((VFCurve.cut_vert_eq_outC_iff hS i _).2 hxs).symm).trans hxv⟩
        · push_neg at hon
          have hM : M.vert (CA.arc.inC k) = M.vert ((S.cut.σ ^ (s + 1)) (CA.arc.inC k)) :=
            VFCurve.vert_eq_of_cut_vert_eq hxv.symm
          exact hpos.2.2 k (fun i h => hon i (hM.symm.trans h))
      obtain ⟨s', hs', hs'e⟩ := (hsec d').1 (hpos.1 k d' hd'A hd'v)
      have h1 : 1 ≤ ((Finset.range T).filter
          (fun s => (S.cut.σ ^ (s + 1)) (CA.arc.inC k) ∈ A)).card :=
        Finset.card_pos.2 ⟨s', Finset.mem_filter.2 ⟨Finset.mem_range.2 hs', by rw [hs'e]; exact hd'A⟩⟩
      omega
  have hle : ∀ s ∈ Finset.range T,
      ((if (S.cut.σ ^ (s + 1)) (CA.arc.inC k) ∈ A then (1 : ℤ) else 0) -
        (if (S.cut.σ ^ (s + 1)) (CA.arc.inC k) ∈ B then (1 : ℤ) else 0)) ≤
      M.flow A ((S.cut.σ ^ (s + 1)) (CA.arc.inC k)) -
        M.flow B ((S.cut.σ ^ (s + 1)) (CA.arc.inC k)) := by
    intro s hs
    have hnA := hnoin s (Finset.mem_range.1 hs)
    unfold CMap.flow
    rw [if_neg hnA]
    split_ifs <;> omega
  have hsum : 0 ≤ ∑ s ∈ Finset.range T, (M.flow A ((S.cut.σ ^ (s + 1)) (CA.arc.inC k)) -
        M.flow B ((S.cut.σ ^ (s + 1)) (CA.arc.inC k))) := by
    refine le_trans ?_ (Finset.sum_le_sum hle)
    rw [Finset.sum_sub_distrib, Finset.sum_boole, Finset.sum_boole]
    exact sub_nonneg.2 (by exact_mod_cast hcard)
  rw [hpot]
  linarith

namespace CylDisc

variable {CA : CylArc S} (CD : CylDisc CA)

/-! ## 盘的面在 `S.cut` 中的位置 -/

/-- 不是任何 `α (c j)` 的半边，盘的 `φ` 一步不离开它在 `S.cut` 中的面。 -/
lemma hb_face_step (hS : S.IsSimple) {w : D} (hw : ∀ j, w ≠ M.α (CD.c j)) :
    S.cut.face (CA.disc.φ w) = S.cut.face w := by
  obtain ⟨-, harc, -⟩ := CD.order hS
  have h1 : ∀ k, M.α w ≠ CA.arc.inC k ∧ M.α w ≠ CA.arc.outC k := by
    intro k
    obtain ⟨⟨j, hj⟩, ⟨j', hj'⟩⟩ := harc k
    exact ⟨fun h => hw j (by rw [hj, ← h, M.α_α']), fun h => hw j' (by rw [hj', ← h, M.α_α'])⟩
  have h2 : CA.disc.φ w = S.cut.φ w := by
    rw [φ_apply, φ_apply]
    exact VFArc.cut_σ_of_ne (A := CA.arc) h1
  rw [h2, face_φ]

/-- 沿 `B` 第一次碰到 `α (c j)` 之前，`S.cut` 中的面不变。 -/
lemma hb_face_firstHit (hS : S.IsSimple) {z : D} {j : Fin (CD.m' + 1)} {k : ℕ}
    (h : CA.disc.FirstHitAt CD.c z j k) : S.cut.face z = S.cut.face (M.α (CD.c j)) := by
  have key : ∀ t ≤ k, S.cut.face ((CA.disc.φ ^ t) z) = S.cut.face z := by
    intro t ht
    induction t with
    | zero => rfl
    | succ t ih =>
      rw [pow_succ', Perm.mul_apply, CD.hb_face_step hS (h.2 t (by omega)), ih (by omega)]
  calc S.cut.face z = S.cut.face ((CA.disc.φ ^ k) z) := (key k le_rfl).symm
    _ = S.cut.face (M.α (CD.c j)) := congrArg S.cut.face h.1

/-- 不是边界面的盘面整个在 `S.cut` 的一个面里。 -/
lemma hb_face_of_not_B (hS : S.IsSimple) {z z' : D} (hz : CA.disc.face z ≠ CD.B)
    (h : CA.disc.φ.SameCycle z z') : S.cut.face z = S.cut.face z' := by
  have hne : ∀ t j, (CA.disc.φ ^ t) z ≠ M.α (CD.c j) := by
    intro t j hj
    apply hz
    have h1 : CA.disc.face z = CA.disc.face ((CA.disc.φ ^ t) z) :=
      (CA.disc.face_eq_iff _ _).2 ((Perm.SameCycle.refl _ _).pow_right)
    rw [h1, hj]
    exact (CA.disc.cornerFace_eq (CD.c j)).symm.trans (CD.hB j)
  have key : ∀ t, S.cut.face ((CA.disc.φ ^ t) z) = S.cut.face z := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih => rw [pow_succ', Perm.mul_apply, CD.hb_face_step hS (hne t), ih]
  obtain ⟨k, rfl⟩ := h.exists_nat_pow_eq
  exact (key k).symm

/-- **盘的同一个面里的 `inl` 半边在 `S.cut` 中同面。** -/
lemma hb_face_wd (hS : S.IsSimple) {z z' : D}
    (h : (CA.disc.addApex CD.m' CD.c).face (Sum.inl z) =
      (CA.disc.addApex CD.m' CD.c).face (Sum.inl z')) :
    S.cut.face z = S.cut.face z' := by
  have hc : Injective CD.c := CA.disc.injective_of_vert_comp CD.hcv
  have h' := ((CA.disc.addApex CD.m' CD.c).face_eq_iff _ _).1 h
  by_cases hz : CA.disc.face z = CD.B
  · by_cases hz' : CA.disc.face z' = CD.B
    · have hfh : ∀ w, CA.disc.face w = CD.B → ∃ j k, CA.disc.FirstHitAt CD.c w j k := by
        intro w hw
        apply exists_firstHitAt
        have h1 : CA.disc.face w = CA.disc.face (M.α (CD.c 0)) :=
          hw.trans ((CA.disc.cornerFace_eq (CD.c 0)).symm.trans (CD.hB 0)).symm
        obtain ⟨t, ht⟩ := ((CA.disc.face_eq_iff _ _).1 h1).exists_nat_pow_eq
        exact ⟨t, 0, ht⟩
      obtain ⟨j, k, hk⟩ := hfh z hz
      obtain ⟨j', k', hk'⟩ := hfh z' hz'
      have h1 := addApex_sameCycle_of_firstHit (M := CA.disc) hc ⟨k, hk⟩
      have h2 := addApex_sameCycle_of_firstHit (M := CA.disc) hc ⟨k', hk'⟩
      have h4 : (CA.disc.addApex CD.m' CD.c).φ.SameCycle (Sum.inr (j, false))
          (Sum.inr (j - 1, true)) := by
        rw [← addApex_φ_inr_false (M := CA.disc) (c := CD.c) j]
        exact Perm.sameCycle_apply_right.2 (Perm.SameCycle.refl _ _)
      have h3 : (CA.disc.addApex CD.m' CD.c).φ.SameCycle (Sum.inr (j - 1, true))
          (Sum.inr (j', false)) := h4.symm.trans (h1.symm.trans (h'.trans h2))
      obtain ⟨nn, hnn⟩ := CD.hseg (j - 1)
      rcases (addApex_face_apex_iff (M := CA.disc) hc CD.hB CD.hseg (j - 1) hnn _).1 h3 with
        h5 | h5 | ⟨_, _, h5⟩
      · simp at h5
      · have hjj : j' = j := by
          have h6 := Prod.mk.inj (Sum.inr_injective h5)
          rw [h6.1, sub_add_cancel]
        rw [CD.hb_face_firstHit hS hk, CD.hb_face_firstHit hS hk', hjj]
      · exact absurd h5 Sum.inr_ne_inl
    · obtain ⟨e, he, hze⟩ := (addApex_face_inl_iff (M := CA.disc) CD.hB hz' _).1 h'.symm
      cases Sum.inl_injective he
      exact (CD.hb_face_of_not_B hS hz' hze).symm
  · obtain ⟨e, he, hze⟩ := (addApex_face_inl_iff (M := CA.disc) CD.hB hz _).1 h'
    cases Sum.inl_injective he
    exact CD.hb_face_of_not_B hS hz hze

/-- **`B` 的面高**。 -/
theorem heightB_core {τ : M.TorusCoords} (hMs : M.IsSimple) (hZ : S.cut.IsSphere)
    (hτ : τ.IsGood) (hS : S.IsSimple) {A B : Finset D} (hA : M.IsFamily A) (hB : M.IsFamily B)
    (hSN : ((n + 1 : ℕ) : ℤ) = det (τ.cls A) (τ.curveCls S))
    (hSB : det (τ.cls B) (τ.curveCls S) = det (τ.cls A) (τ.curveCls S))
    {d : ℤ} (hd : τ.cls A - τ.cls B = d • τ.curveCls S) (hd0 : 0 < d) (hpos : CA.APos A)
    (f : (CA.disc.addApex CD.m' CD.c).Face → ℤ) (c0 : ℤ)
    (hfstep : ∀ z : D, f ((CA.disc.addApex CD.m' CD.c).face (Sum.inl (M.α z))) =
      f ((CA.disc.addApex CD.m' CD.c).face (Sum.inl z)) + M.flow A z)
    (hfgap : ∀ j, f ((CD.K hMs hZ).gap j) = c0 + stripVal CD.Kk CD.e1 j) :
    ∃ φ : (CA.disc.addApex CD.m' CD.c).Face → ℤ, (CD.K hMs hZ).IsLip φ ∧
      ∀ (i j : ℕ) (hi : i - 1 < (CD.K hMs hZ).n)
        (hj : 2 * CD.Kk + CD.e1 - 1 - j < (CD.K hMs hZ).n),
        CD.Kk < n + 1 + i → i < n + 1 → CD.Kk < n + 1 + j → j < n + 1 →
        φ ((CD.K hMs hZ).gap ⟨i - 1, hi⟩) - φ ((CD.K hMs hZ).gap ⟨2 * CD.Kk + CD.e1 - 1 - j, hj⟩) =
          (i : ℤ) - j - d := by
  classical
  obtain ⟨-, -, hSc, -, hE3'⟩ := CD.order hS
  have hc : Injective CD.c := CA.disc.injective_of_vert_comp CD.hcv
  have hSNB : ((n + 1 : ℕ) : ℤ) = det (τ.cls B) (τ.curveCls S) := hSN.trans hSB.symm
  -- `A − B` 在 `S.cut` 上平衡
  obtain ⟨nAB, hnAB⟩ : ∃ nAB : D → ℤ, ∀ x, nAB x = ind A x - ind B x := ⟨_, fun _ => rfl⟩
  have hflowAB : ∀ x, M.flowN nAB x = M.flow A x - M.flow B x := by
    intro x
    simp only [CMap.flowN, hnAB, CMap.flow, CMap.ind]
    ring
  have hbal : S.cut.BalancedN nAB := by
    intro v
    obtain ⟨d0, rfl⟩ := S.cut.vert_surjective v
    have hF : ∀ x, S.cut.flowN nAB x = M.flow A x - M.flow B x := fun x => hflowAB x
    simp only [hF, Finset.sum_sub_distrib]
    by_cases hv : ∃ i, M.vert d0 = S.vertex i
    · obtain ⟨i, hi⟩ := hv
      have hsA := hb_sum_sector hτ hA hSN i
      have hsB := hb_sum_sector hτ hB hSNB i
      have hvA := hb_sum_vertex hA (S.vertex i)
      have hvB := hb_sum_vertex hB (S.vertex i)
      by_cases hs : d0 ∈ S.sector i
      · have e : Finset.univ.filter (fun x => S.cut.vert x = S.cut.vert d0) = S.sector i := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          rw [(VFCurve.cut_vert_eq_outC_iff hS i d0).2 hs]
          exact VFCurve.cut_vert_eq_outC_iff hS i x
        rw [e, hsA, hsB, sub_self]
      · have e : Finset.univ.filter (fun x => S.cut.vert x = S.cut.vert d0) =
            (Finset.univ.filter fun x => M.vert x = S.vertex i).filter
              (fun x => x ∉ S.sector i) := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          rw [(VFCurve.cut_vert_eq_inC_iff hS i d0).2 ⟨hi, hs⟩]
          exact VFCurve.cut_vert_eq_inC_iff hS i x
        have hsec : (Finset.univ.filter fun x => M.vert x = S.vertex i).filter
            (fun x => x ∈ S.sector i) = S.sector i := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun h => h.2, fun h => ⟨VFCurve.mem_sector_vert h, h⟩⟩
        have hsplit : ∀ C : Finset D,
            ∑ x ∈ (Finset.univ.filter fun x => M.vert x = S.vertex i).filter
              (fun x => x ∉ S.sector i), M.flow C x =
            ∑ x ∈ Finset.univ.filter (fun x => M.vert x = S.vertex i), M.flow C x -
              ∑ x ∈ S.sector i, M.flow C x := by
          intro C
          rw [← Finset.sum_filter_add_sum_filter_not
            (Finset.univ.filter fun x => M.vert x = S.vertex i) (fun x => x ∈ S.sector i), hsec]
          ring
        rw [e, hsplit, hsplit, hvA, hvB, hsA, hsB]
        ring
    · push_neg at hv
      have e : Finset.univ.filter (fun x => S.cut.vert x = S.cut.vert d0) =
          Finset.univ.filter (fun x => M.vert x = M.vert d0) := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [eq_comm, VFCurve.cut_vert_eq_iff_of_not hv x, eq_comm]
      rw [e, hb_sum_vertex hA, hb_sum_vertex hB, sub_self]
  -- 面势 `g`
  obtain ⟨g, hg⟩ := S.cut.exists_facePot_of_sphere hZ hbal
  have hg2 : ∀ x, g (S.cut.face (M.α x)) = g (S.cut.face x) + M.flowN nAB x :=
    (facePot_iff g (S.cut.flowN nAB)).1 hg
  -- `g hOut − g hIn = d`
  have hgd : g S.hOut - g S.hIn = d := by
    have hpair := VFCurve.pairN_eq_of_cut_pot S τ hS nAB g hg2
    have hpAB : τ.pairN nAB = τ.cls A - τ.cls B := by
      rw [τ.cls_eq_pairN, τ.cls_eq_pairN]
      unfold TorusCoords.pairN
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun x _ => by rw [hnAB, sub_smul]
    rw [hpAB, hd] at hpair
    have hC : τ.curveCls S ≠ 0 := by
      intro h
      rw [h] at hSN
      simp only [det, Prod.snd_zero, Prod.fst_zero, mul_zero, sub_zero] at hSN
      omega
    have h0 : (d - (g (S.cut.cornerFace (S.outC 0)) - g (S.cut.cornerFace (S.inC 0)))) •
        τ.curveCls S = 0 := by
      rw [sub_smul, hpair, sub_self]
    rcases smul_eq_zero.1 h0 with h | h
    · show g (S.cut.cornerFace (S.outC 0)) - g (S.cut.cornerFace (S.inC 0)) = d
      linarith
    · exact absurd h hC
  -- 弧从 `hIn` 出发：`g` 沿弧不降，而 `g hOut − g hIn = d > 0`
  have hbL : CA.bL = S.hIn := by
    have hgc : ∀ x, g (S.cut.cornerFace (S.cut.σ x)) =
        g (S.cut.cornerFace x) + (M.flow A (S.cut.σ x) - M.flow B (S.cut.σ x)) :=
      fun x => (hg x).trans (congrArg (g (S.cut.cornerFace x) + ·) (hflowAB (S.cut.σ x)))
    have hmono : ∀ k : Fin (CA.m + 1),
        g (S.cut.cornerFace (CA.arc.inC 0)) ≤ g (S.cut.cornerFace (CA.arc.outC k)) := by
      intro k
      induction k using Fin.induction with
      | zero => exact hb_arc_step hτ hS CA hA hB hSN hSNB hpos g hgc 0
      | succ i ih =>
        have h2 := hb_arc_step hτ hS CA hA hB hSN hSNB hpos g hgc i.succ
        rw [← CA.arc.same_face i] at h2
        linarith
    have hLR : g CA.bL ≤ g CA.bR := by
      have h := hmono (Fin.last CA.m)
      rwa [CA.arc.start, CA.arc.stop] at h
    rcases CA.holes with ⟨hL, hR⟩ | ⟨hL, -⟩
    · exfalso
      rw [hL, hR] at hLR
      linarith
    · exact hL
  obtain ⟨r₀, r₁, hE3⟩ := hE3' hbL
  -- 拉回到盘上
  obtain ⟨gt, hgt⟩ : ∃ gt : (CA.disc.addApex CD.m' CD.c).Face → ℤ,
      ∀ z, gt ((CA.disc.addApex CD.m' CD.c).face (Sum.inl z)) = g (S.cut.face z) := by
    refine ⟨fun F => if h : ∃ z, (CA.disc.addApex CD.m' CD.c).face (Sum.inl z) = F then
      g (S.cut.face h.choose) else 0, fun z => ?_⟩
    have h : ∃ z', (CA.disc.addApex CD.m' CD.c).face (Sum.inl z') =
        (CA.disc.addApex CD.m' CD.c).face (Sum.inl z) := ⟨z, rfl⟩
    show (if h : ∃ z', (CA.disc.addApex CD.m' CD.c).face (Sum.inl z') =
        (CA.disc.addApex CD.m' CD.c).face (Sum.inl z) then g (S.cut.face h.choose) else 0) = _
    rw [dif_pos h]
    exact congrArg g (CD.hb_face_wd hS h.choose_spec)
  obtain ⟨φ, hφ⟩ : ∃ φ : (CA.disc.addApex CD.m' CD.c).Face → ℤ, ∀ F, φ F = f F - gt F :=
    ⟨_, fun _ => rfl⟩
  have hφstep : ∀ e, φ ((CA.disc.addApex CD.m' CD.c).face (Sum.inl (M.α e))) =
      φ ((CA.disc.addApex CD.m' CD.c).face (Sum.inl e)) + M.flow B e := by
    intro e
    rw [hφ, hφ, hfstep e, hgt, hgt, hg2 e, hflowAB e]
    ring
  refine ⟨φ, ?_, ?_⟩
  · -- Lipschitz
    intro x x' hxx hxω
    have hω : ∀ j, (CA.disc.addApex CD.m' CD.c).vert (Sum.inr (j, true)) ≠
        (CA.disc.addApex CD.m' CD.c).vert x := by
      intro j h
      exact hxω (h.symm.trans (CA.disc.addApex_vert_inr_true j))
    have hx0 : ∃ x₀, (CA.disc.addApex CD.m' CD.c).vert x₀ = (CA.disc.addApex CD.m' CD.c).vert x ∧
        ∀ y, (CA.disc.addApex CD.m' CD.c).vert y = (CA.disc.addApex CD.m' CD.c).vert x →
          y ≠ x₀ → ∃ e, y = Sum.inl e := by
      by_cases h : ∃ j, (CA.disc.addApex CD.m' CD.c).vert (Sum.inr (j, false)) =
          (CA.disc.addApex CD.m' CD.c).vert x
      · obtain ⟨j, hj⟩ := h
        refine ⟨Sum.inr (j, false), hj, fun y hy hne => ?_⟩
        rcases y with e | ⟨j', _ | _⟩
        · exact ⟨e, rfl⟩
        · exfalso
          apply hne
          have h1 := (CA.disc.addApex_vert_eq_iff hc _ _).1 (hy.trans hj.symm)
          simp only [apexVLabel, Sum.inl.injEq] at h1
          rw [CD.hcv h1]
        · exact absurd hy (hω j')
      · push_neg at h
        refine ⟨x, rfl, fun y hy hne => ?_⟩
        rcases y with e | ⟨j', _ | _⟩
        · exact ⟨e, rfl⟩
        · exact absurd hy (h j')
        · exact absurd hy (hω j')
    obtain ⟨x₀, hx₀v, hx₀⟩ := hx0
    have hfK : ∀ e, φ ((CA.disc.addApex CD.m' CD.c).face (Sum.inl e)) -
        φ ((CA.disc.addApex CD.m' CD.c).face ((CA.disc.addApex CD.m' CD.c).α (Sum.inl e))) =
          -M.flow B e := by
      intro e
      show φ ((CA.disc.addApex CD.m' CD.c).face (Sum.inl e)) -
        φ ((CA.disc.addApex CD.m' CD.c).face (Sum.inl (M.α e))) = _
      rw [hφstep e]
      ring
    have hvert_inl : ∀ e e', (CA.disc.addApex CD.m' CD.c).vert (Sum.inl e) =
        (CA.disc.addApex CD.m' CD.c).vert (Sum.inl e') → M.vert e = M.vert e' := by
      intro e e' h
      have h1 := (CA.disc.addApex_vert_eq_iff hc _ _).1 h
      simp only [apexVLabel, Sum.inl.injEq] at h1
      exact CA.vert_eq_of_disc_vert_eq h1
    have hfl3 : ∀ e, M.flow B e = -1 ∨ M.flow B e = 0 ∨ M.flow B e = 1 := by
      intro e
      unfold CMap.flow
      split_ifs <;> simp
    have hflp : ∀ e, M.flow B e = 1 → e ∈ B := by
      intro e h
      by_contra h2
      unfold CMap.flow at h
      simp only [h2, if_false, zero_sub] at h
      split_ifs at h <;> omega
    have hfln : ∀ e, M.flow B e = -1 → M.α e ∈ B := by
      intro e h
      by_contra h2
      unfold CMap.flow at h
      simp only [h2, if_false, sub_zero] at h
      split_ifs at h <;> omega
    refine hb_abs_corner_sub_le (CA.disc.addApex CD.m' CD.c) φ
      (fun y => φ ((CA.disc.addApex CD.m' CD.c).face y) -
        φ ((CA.disc.addApex CD.m' CD.c).face ((CA.disc.addApex CD.m' CD.c).α y)))
      (fun y => rfl) x₀ hx₀v ?_ ?_ ?_ rfl hxx.symm
    · intro y hy hne
      obtain ⟨e, rfl⟩ := hx₀ y hy hne
      simp only [hfK]
      rcases hfl3 e with h | h | h <;> rw [h] <;> norm_num
    · intro y y' hy hy' hne hne' hfy hfy'
      obtain ⟨e, rfl⟩ := hx₀ y hy hne
      obtain ⟨e', rfl⟩ := hx₀ y' hy' hne'
      simp only [hfK] at hfy hfy'
      have h1 : M.α e ∈ B := hfln e (by linarith)
      have h2 : M.α e' ∈ B := hfln e' (by linarith)
      have h3 : M.vert e = M.vert e' := hvert_inl e e' (hy.trans hy'.symm)
      have h4 := hB.in_unique h1 h2 (by
        show M.vert (M.α (M.α e)) = M.vert (M.α (M.α e'))
        rw [M.α_α', M.α_α', h3])
      rw [M.α.injective h4]
    · intro y y' hy hy' hne hne' hfy hfy'
      obtain ⟨e, rfl⟩ := hx₀ y hy hne
      obtain ⟨e', rfl⟩ := hx₀ y' hy' hne'
      simp only [hfK] at hfy hfy'
      have h1 : e ∈ B := hflp e (by linarith)
      have h2 : e' ∈ B := hflp e' (by linarith)
      rw [hB.out_unique h1 h2 (hvert_inl e e' (hy.trans hy'.symm))]
  · -- 段值
    intro i j hi hj hKi hi1 hKj hj1
    have hn := CD.hn
    have he1 := CD.he1
    have hKn : (CD.K hMs hZ).n = CD.m' + 1 := rfl
    -- `m' + 1 ≥ n + 1`
    have hmn : n + 1 ≤ CD.m' + 1 := by
      choose jf hjf using fun i => (hSc i).2
      have hinj : Injective jf := fun a b h =>
        VFCurve.outC_injective hS (by rw [← hjf a, ← hjf b, h])
      simpa using Fintype.card_le_of_injective jf hinj
    -- `Kk ≥ n + 1`
    have hKk : n + 1 ≤ CD.Kk := by
      by_contra hlt
      push_neg at hlt
      have p1 : 2 * CD.Kk + CD.e1 - (n + 1) < CD.m' + 1 := by omega
      have h1 := (hE3 (n + 1) (by omega) p1 (by omega) le_rfl).2
      have p2 : 2 * CD.Kk + CD.e1 - (n + 1) + 1 - 1 < CD.m' + 1 := by omega
      have h2 := (hE3 (2 * CD.Kk + CD.e1 - (n + 1) + 1) p2 (by omega) (by omega) (by omega)).1
      have e : (⟨2 * CD.Kk + CD.e1 - (n + 1), p1⟩ : Fin (CD.m' + 1)) =
          ⟨2 * CD.Kk + CD.e1 - (n + 1) + 1 - 1, p2⟩ := Fin.ext (by simp)
      rw [e, h2] at h1
      exact VFCurve.inC_ne_outC hS _ _ h1.symm
    -- 盘边段的面
    have htD : ∀ x : Fin (CD.K hMs hZ).n,
        (CD.K hMs hZ).tDart x = Sum.inr (-(Fin.cast hKn x), true) := fun x =>
      CA.disc.apexDisc_tDart (CA.disc_isSimple hMs) (CA.disc_isSphere hZ) CD.hcv CD.hB CD.hseg
        (Fin.cast hKn x)
    have hgapF : ∀ (x : Fin (CD.K hMs hZ).n) (y : Fin (CD.m' + 1)), x.val = y.val →
        (CD.K hMs hZ).gap x = (CA.disc.addApex CD.m' CD.c).face (Sum.inl (M.α (CD.c (-y)))) := by
      intro x y hxy
      have hy : Fin.cast hKn x = y := Fin.ext hxy
      rw [← (CD.K hMs hZ).face_α_tDart x, htD x, hy, addApex_α_inr, Bool.not_true,
        ← addApex_φ_inl_αc CA.disc hc (-y), face_φ]
      rfl
    have hφgap : ∀ (a : ℕ) (hx : a < (CD.K hMs hZ).n) (y : Fin (CD.m' + 1)), a = y.val →
        φ ((CD.K hMs hZ).gap ⟨a, hx⟩) =
          c0 + stripVal CD.Kk CD.e1 a - g (S.cut.face (M.α (CD.c (-y)))) := by
      intro a hx y hay
      rw [hφ, hfgap ⟨a, hx⟩, hgapF ⟨a, hx⟩ y hay, hgt]
    have hout : ∀ k, S.cut.face (M.α (S.outC k)) = S.hOut := by
      intro k
      show S.cut.face (S.cut.α (S.outC k)) = S.cut.cornerFace (S.outC 0)
      rw [← S.cut.cornerFace_eq, VFCurve.cut_cornerFace_outC hS k 0]
    have hin : ∀ k, S.cut.face (M.α (S.inC k)) = S.hIn := by
      intro k
      show S.cut.face (S.cut.α (S.inC k)) = S.cut.cornerFace (S.inC 0)
      rw [← S.cut.cornerFace_eq, VFCurve.cut_cornerFace_inC hS k 0]
    -- `p` 侧
    have hi₁ : i - 1 < CD.m' + 1 := hi
    have hp := (hE3 i hi₁ (by omega) hKi (by omega)).1
    have hpv : φ ((CD.K hMs hZ).gap ⟨i - 1, hi⟩) = c0 + i - g S.hOut := by
      rw [hφgap (i - 1) hi ⟨i - 1, hi₁⟩ rfl, hp, hout]
      have hsv : stripVal CD.Kk CD.e1 (i - 1) = i := by
        unfold stripVal
        rw [if_pos (by omega)]
        omega
      rw [hsv]
    -- `q` 侧
    have hq2 : 2 * CD.Kk + CD.e1 - (j + 1) < CD.m' + 1 := by omega
    have hq := (hE3 (j + 1) (by omega) hq2 (by omega) (by omega)).2
    have hqv : φ ((CD.K hMs hZ).gap ⟨2 * CD.Kk + CD.e1 - 1 - j, hj⟩) = c0 + j - g S.hIn := by
      rw [hφgap _ hj ⟨2 * CD.Kk + CD.e1 - (j + 1), hq2⟩
        (by change _ = 2 * CD.Kk + CD.e1 - (j + 1); omega), hq, hin]
      have hsv : stripVal CD.Kk CD.e1 (2 * CD.Kk + CD.e1 - 1 - j) = j := by
        unfold stripVal
        rw [if_neg (by omega), if_pos (by omega)]
        omega
      rw [hsv]
    rw [hpv, hqv]
    linarith

end CylDisc

end GNW.CMap
