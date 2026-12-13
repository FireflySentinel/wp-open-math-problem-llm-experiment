module

public import GNW.TorusCylBasic
public import GNW.DiscLemma2Defs
public import GNW.TorusCylDiscSeq

@[expose] public section

/-!
# 盘：沿截弧切开圆柱，再在边界面里加中心点（PROOF.md 3.3 的通用部分，第二层）

接口由 br-gnw-lean-d 定下。`CA : CylArc S`，`CA.disc = CA.arc.cut`（圆柱沿截弧切开，球面地图，一个
边界面 `B`）。端点取被切开的顶点的全部各份（`S` 的顶点在 `Z` 中两份；弧的顶点在盘中再劈成两份；
弧端落在 `S` 的顶点上时该份再劈成两份），每份取它在 `B` 上的那个“切口角”
（`S.outC i`、`S.inC i`、`arc.outC k`、`arc.inC k`），沿 `B` 的次序排成 `c`
（`FirstHit` 次序，见 `CMap.apexDisc`）。盘的第 `j` 个端点是 `c (-j)` 所在的顶点
（`CMap.apexDisc_t`）。按端点编号 `j` 的次序（`Pairing.strip` 的次序）：
`j < Kk` 的端点全在扇区内（`High`），`Kk ≤ j < Kk + e1` 是一个混合份（略过点），
`Kk + e1 ≤ j < 2 Kk + e1` 的端点全在扇区外（`Low`），其后至多一个混合份（略过点）。

* `CylDisc CA`：上述数据与性质。`CylArc.exists_cylDisc`：存在。
* `CylDisc.K`：盘（`Disc`）。`CylDisc.pairing`：平行配对 `Pairing.strip`（`stripNat` 公式）。
-/

open Equiv Function

set_option linter.unusedSectionVars false

namespace GNW.CMap

variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D} {n : ℕ} {S : M.VFCurve n}

/-- 盘的端点数据。端点 `j`（`Fin (m' + 1)`）是 `c (-j)` 所在的盘顶点。 -/
structure CylDisc (CA : CylArc S) where
  m' : ℕ
  c : Fin (m' + 1) → D
  Kk : ℕ
  e1 : ℕ
  e2 : ℕ
  he1 : e1 ≤ 1
  he2 : e2 ≤ 1
  hn : m' + 1 = 2 * Kk + e1 + e2
  hcv : Injective fun i => CA.disc.vert (c i)
  B : CA.disc.Face
  hB : ∀ i, CA.disc.cornerFace (c i) = B
  hseg : ∀ i, CA.disc.FirstHit c (CA.disc.σ (c i)) (i + 1)
  /-- 端点都在被切开的原顶点上。 -/
  term_split : ∀ i, CA.Split (c i)
  /-- 被切开的原顶点的每一份都是端点。 -/
  split : ∀ d, CA.Split d → ∃ j : Fin (m' + 1), CA.disc.vert d = CA.disc.vert (c (-j))
  /-- 前 `Kk` 个端点：整份在扇区内。 -/
  high : ∀ j : Fin (m' + 1), j.val < Kk → ∀ d, CA.disc.vert d = CA.disc.vert (c (-j)) → CA.High d
  /-- 并且同一原顶点处在扇区内的半边都在这一份里。 -/
  high_all : ∀ j : Fin (m' + 1), j.val < Kk → ∀ d, M.vert d = M.vert (c (-j)) → CA.High d →
    CA.disc.vert d = CA.disc.vert (c (-j))
  /-- 第 `Kk + e1` 到 `2 Kk + e1 - 1` 个端点：整份在扇区外。 -/
  low : ∀ j : Fin (m' + 1), Kk + e1 ≤ j.val → j.val < 2 * Kk + e1 →
    ∀ d, CA.disc.vert d = CA.disc.vert (c (-j)) → CA.Low d
  /-- 并且同一原顶点处在扇区外的半边都在这一份里。 -/
  low_all : ∀ j : Fin (m' + 1), Kk + e1 ≤ j.val → j.val < 2 * Kk + e1 →
    ∀ d, M.vert d = M.vert (c (-j)) → CA.Low d → CA.disc.vert d = CA.disc.vert (c (-j))
  /-- 其余（至多两个）端点：混合份。 -/
  mixed : ∀ j : Fin (m' + 1), (Kk ≤ j.val ∧ j.val < Kk + e1) ∨ 2 * Kk + e1 ≤ j.val →
    ∀ d, CA.disc.vert d = CA.disc.vert (c (-j)) → ¬ CA.High d ∧ ¬ CA.Low d
  /-- 被切开的原顶点处有在扇区内的半边，也有在扇区外的半边。 -/
  high_ex : ∀ d, CA.Split d → ∃ d', M.vert d' = M.vert d ∧ CA.High d'
  low_ex : ∀ d, CA.Split d → ∃ d', M.vert d' = M.vert d ∧ CA.Low d'
  /-- 边界面以外的面都是原来的面。 -/
  face : ∀ z, CA.disc.face z ≠ B → ∀ w, CA.disc.face w = CA.disc.face z ↔ M.face w = M.face z
  /-- 构造记录（4.1 的 `CylDisc.order` 用）：端点 `j` 的切口角是显式序列的 `CA.ee j`。 -/
  hN : m' + 1 = CA.N
  hKk : Kk = CA.Kk
  he1eq : e1 = CA.eE
  he2eq : e2 = CA.eS
  c_eq : ∀ j : Fin (m' + 1), c (-j) = CA.ee j.val

/-- `A ≤ 2N` 时 `A % N` 的三种情形。 -/
private lemma mod_cases3 {N A : ℕ} (hN : 0 < N) (hA : A ≤ 2 * N) :
    (A % N = A ∧ A < N) ∨ (A % N = A - N ∧ N ≤ A ∧ A < 2 * N) ∨ (A % N = 0 ∧ A = 2 * N) := by
  rcases Nat.lt_or_ge A N with h1 | h1
  · exact Or.inl ⟨Nat.mod_eq_of_lt h1, h1⟩
  rcases Nat.lt_or_ge A (2 * N) with h2 | h2
  · refine Or.inr (Or.inl ⟨?_, h1, h2⟩)
    rw [Nat.mod_eq_sub_mod h1, Nat.mod_eq_of_lt (by omega)]
  · refine Or.inr (Or.inr ⟨?_, by omega⟩)
    rw [show A = N * 2 by omega, Nat.mul_mod_right]

namespace CylArc

variable (CA : CylArc S)

lemma two_le_N : 2 ≤ CA.N := by
  unfold N; omega

lemma r0_le_N : CA.r0 ≤ CA.N := by
  have := CA.eS_le
  have := CA.two_le_N
  unfold r0; split_ifs <;> omega

/-- 端点 `i`（盘边次序）在 `w` 中的位置。 -/
noncomputable def idx (i : ℕ) : ℕ := (CA.r0 + (CA.N - i)) % CA.N

lemma idx_lt (i : ℕ) : CA.idx i < CA.N := Nat.mod_lt _ (by have := CA.two_le_N; omega)

lemma idx_inj {i i' : ℕ} (hi : i < CA.N) (hi' : i' < CA.N) (h : CA.idx i = CA.idx i') : i = i' := by
  have hN := CA.two_le_N
  have hr := CA.r0_le_N
  unfold idx at h
  rcases mod_cases3 (N := CA.N) (A := CA.r0 + (CA.N - i)) (by omega) (by omega) with
    ⟨h1, h1'⟩ | ⟨h1, h1'⟩ | ⟨h1, h1'⟩ <;>
  rcases mod_cases3 (N := CA.N) (A := CA.r0 + (CA.N - i')) (by omega) (by omega) with
    ⟨h2, h2'⟩ | ⟨h2, h2'⟩ | ⟨h2, h2'⟩ <;> omega

/-- 下一个端点的位置是前一个位置减一（模 `N`）。 -/
lemma idx_succ {i : ℕ} (hi : i < CA.N) :
    (CA.idx i = CA.idx ((i + 1) % CA.N) + 1) ∨
      (CA.idx i = 0 ∧ CA.idx ((i + 1) % CA.N) = CA.N - 1) := by
  have hN := CA.two_le_N
  have hr := CA.r0_le_N
  unfold idx
  rcases Nat.lt_or_ge (i + 1) CA.N with hi1 | hi1
  · rw [Nat.mod_eq_of_lt hi1]
    rcases mod_cases3 (N := CA.N) (A := CA.r0 + (CA.N - i)) (by omega) (by omega) with
      ⟨h1, h1'⟩ | ⟨h1, h1'⟩ | ⟨h1, h1'⟩ <;>
    rcases mod_cases3 (N := CA.N) (A := CA.r0 + (CA.N - (i + 1))) (by omega) (by omega) with
      ⟨h2, h2'⟩ | ⟨h2, h2'⟩ | ⟨h2, h2'⟩ <;> omega
  · rw [show i + 1 = CA.N by omega, Nat.mod_self]
    rcases mod_cases3 (N := CA.N) (A := CA.r0 + (CA.N - i)) (by omega) (by omega) with
      ⟨h1, h1'⟩ | ⟨h1, h1'⟩ | ⟨h1, h1'⟩ <;>
    rcases mod_cases3 (N := CA.N) (A := CA.r0 + (CA.N - 0)) (by omega) (by omega) with
      ⟨h2, h2'⟩ | ⟨h2, h2'⟩ | ⟨h2, h2'⟩ <;> omega

/-- 端点 `-j` 的位置就是 `ee j` 的位置。 -/
lemma idx_neg {j : ℕ} (hj : j < CA.N) : CA.idx ((CA.N - j) % CA.N) = (CA.r0 + j) % CA.N := by
  have hN := CA.two_le_N
  have hr := CA.r0_le_N
  unfold idx
  rcases Nat.eq_zero_or_pos j with rfl | hj0
  · rw [Nat.sub_zero, Nat.mod_self, Nat.sub_zero, Nat.add_zero, Nat.add_mod_right]
  · rw [Nat.mod_eq_of_lt (show CA.N - j < CA.N by omega), show CA.N - (CA.N - j) = j by omega]

lemma exists_idx {s : ℕ} (hs : s < CA.N) : ∃ j < CA.N, (CA.r0 + j) % CA.N = s := by
  have hN := CA.two_le_N
  have hr := CA.r0_le_N
  refine ⟨(s + CA.N - CA.r0) % CA.N, Nat.mod_lt _ (by omega), ?_⟩
  rw [Nat.add_mod_mod, show CA.r0 + (s + CA.N - CA.r0) = s + CA.N by omega, Nat.add_mod_right,
    Nat.mod_eq_of_lt hs]

/-- `Next` 给出 `FirstHit`。 -/
lemma firstHit_of_next {m' : ℕ} {c : Fin (m' + 1) → D}
    (hc : ∀ j, CA.IsCutC (c j)) {x : D} {j : Fin (m' + 1)} (h : CA.Next x (c j)) :
    CA.disc.FirstHit c (CA.disc.σ x) j := by
  obtain ⟨t, ht, hmin⟩ := h
  refine ⟨t, ht, fun k hk j' hk' => hmin k hk ?_⟩
  have : M.α ((CA.disc.φ ^ k) (CA.disc.σ x)) = c j' := by
    rw [show CA.disc.α = M.α from rfl] at hk'
    rw [hk', M.α_α]
  rw [this]; exact hc j'

end CylArc

/-- **盘的端点数据存在**。 -/
theorem CylArc.exists_cylDisc (hS : S.IsSimple) (CA : CylArc S) : Nonempty (CylDisc CA) := by
  classical
  have hN2 := CA.two_le_N
  have hNeq := CA.N_eq
  have hN1 : CA.N - 1 + 1 = CA.N := by omega
  -- 端点 `i` 的角
  let c : Fin (CA.N - 1 + 1) → D := fun i => CA.w (CA.idx i.val)
  have hcut : ∀ i, CA.IsCutC (c i) := fun i => CA.w_isCut hS (CA.idx_lt _)
  -- `c (-j) = ee j`
  have hneg : ∀ j : Fin (CA.N - 1 + 1), c (-j) = CA.ee j.val := by
    intro j
    have hj : j.val < CA.N := by have := j.isLt; omega
    show CA.w (CA.idx (-j).val) = CA.w ((CA.r0 + j.val) % CA.N)
    have hv : ((-j : Fin (CA.N - 1 + 1)) : ℕ) = (CA.N - j.val) % CA.N := by
      rw [Fin.coe_neg]; congr 1 <;> omega
    rw [hv, CA.idx_neg hj]
  refine ⟨
    { m' := CA.N - 1
      c := c
      Kk := CA.Kk
      e1 := CA.eE
      e2 := CA.eS
      he1 := CA.eE_le
      he2 := CA.eS_le
      hn := by omega
      hcv := ?_
      B := CA.disc.cornerFace (CA.arc.inC 0)
      hB := fun i => CA.disc_cornerFace_of_cut hS (hcut i)
      hseg := ?_
      term_split := fun i => CA.split_of_cut hS (hcut i)
      split := ?_
      high := ?_
      high_all := ?_
      low := ?_
      low_all := ?_
      mixed := ?_
      high_ex := fun d hd => CA.high_ex hS hd
      low_ex := fun d hd => CA.low_ex hS hd
      face := fun z hz w => CA.disc_face_of_ne hS hz w
      hN := hN1
      hKk := rfl
      he1eq := rfl
      he2eq := rfl
      c_eq := hneg }⟩
  · intro i i' h
    have h1 := CA.cut_inj hS (hcut i) (hcut i') h
    have hi : i.val < CA.N := by have := i.isLt; omega
    have hi' : i'.val < CA.N := by have := i'.isLt; omega
    exact Fin.ext (CA.idx_inj hi hi' (CA.w_inj hS (CA.idx_lt _) (CA.idx_lt _) h1))
  · intro i
    apply CA.firstHit_of_next hcut
    have hi : i.val < CA.N := by have := i.isLt; omega
    have hval : (i + 1).val = (i.val + 1) % CA.N := by
      rw [Fin.val_add, Fin.val_one', Nat.add_mod_mod]; congr 1 <;> omega
    show CA.Next (CA.w (CA.idx i.val)) (CA.w (CA.idx (i + 1).val))
    rw [hval]
    rcases CA.idx_succ hi with h | ⟨h1, h2⟩
    · rw [h]; exact CA.next_w hS (by rw [← h]; exact CA.idx_lt _)
    · rw [h1, h2]; exact CA.next_w_wrap hS
  · intro d hd
    obtain ⟨x, hx, hdx⟩ := CA.exists_cut_of_split hS hd
    obtain ⟨s, hs, rfl⟩ := CA.exists_w hS hx
    obtain ⟨j, hj, hjs⟩ := CA.exists_idx hs
    refine ⟨⟨j, by omega⟩, ?_⟩
    rw [hneg]
    show CA.disc.vert d = CA.disc.vert (CA.w ((CA.r0 + j) % CA.N))
    rw [hjs]; exact hdx
  · intro j hj d hd
    rw [hneg] at hd
    exact (CA.ee_high hS hj).1 d hd
  · intro j hj d hd hH
    rw [hneg] at hd ⊢
    exact (CA.ee_high hS hj).2 d hd hH
  · intro j hj1 hj2 d hd
    rw [hneg] at hd
    exact (CA.ee_low hS hj1 hj2).1 d hd
  · intro j hj1 hj2 d hd hL
    rw [hneg] at hd ⊢
    exact (CA.ee_low hS hj1 hj2).2 d hd hL
  · intro j hj d hd
    rw [hneg] at hd
    have hjN : j.val < CA.N := by have := j.isLt; omega
    rcases hj with ⟨h1, h2⟩ | h1
    · exact CA.ee_mixed1 hS h1 h2 d hd
    · exact CA.ee_mixed2 hS h1 hjN d hd

namespace CylDisc

variable {CA : CylArc S} (CD : CylDisc CA)

/-- 盘。 -/
noncomputable def K (hMs : M.IsSimple) (hZ : S.cut.IsSphere) : Disc (CA.disc.addApex CD.m' CD.c) :=
  CA.disc.apexDisc (CA.disc_isSimple hMs) (CA.disc_isSphere hZ) CD.hcv CD.hB CD.hseg

lemma stripNat_lt' (j : Fin (CD.m' + 1)) : stripNat CD.Kk CD.e1 j < CD.m' + 1 := by
  have h1 := j.isLt
  have hn := CD.hn
  have h2 := stripNat_lt (K := CD.Kk) (e1 := CD.e1) (e2 := CD.e2) (j := j.val) (by omega)
  omega

/-- 平行配对：`p_i ↔ q_i`，略过点自配。 -/
def pairing : Pairing (CD.m' + 1) where
  π j := ⟨stripNat CD.Kk CD.e1 j, CD.stripNat_lt' j⟩
  invol j := by
    apply Fin.ext
    have h1 := j.isLt
    have hn := CD.hn
    exact stripNat_stripNat (K := CD.Kk) (e1 := CD.e1) (e2 := CD.e2) (j := j.val) (by omega)

end CylDisc

end GNW.CMap
