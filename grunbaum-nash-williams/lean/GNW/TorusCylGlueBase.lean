module

public import GNW.TorusCylLink
public import GNW.SphereHomology
public import GNW.DiscOrient

@[expose] public section

/-!
# 粘回的公共引理（GNW/TorusCylGlue.lean 用）

* `sectorOf` 的两端：`e ∈ sectorOf c e`，`c ∉ sectorOf c e`。
* `CylArc.LocPos X`：`X` 在每个被切开的顶点处出边在扇区内（`High`）、入边反向后在扇区外（`Low`）。
* `CylArc.locPos_of_tight`、`CylArc.covers_split_of_tight`：紧圈组 `A`（`APos`）满足 `LocPos`，
  且经过每个被切开的顶点。
* `CylArc.delta P k`：弧的第 `k` 个顶点处，盘中 `inC k` 那份与 `outC k` 那份的势差。
* `CylArc.high_outC`、`CylArc.low_inC`：弧上不在 `S` 上的顶点处，`outC k` 在扇区内，`inC k` 在扇区外。
* `CylDisc.high_part`、`CylDisc.low_part`、`CylDisc.high_eq`、`CylDisc.low_eq`：被切开的原顶点处，
  扇区内的半边都在同一个盘顶点（前 `Kk` 个端点之一），扇区外的半边都在同一个盘顶点
  （第 `Kk + e1` 到 `2 Kk + e1 - 1` 个端点之一）。
-/

open Equiv Function

set_option linter.unusedSectionVars false

namespace GNW.CMap

variable {D : Type*} [Fintype D] [DecidableEq D]

section SectorOf

variable {N : CMap D}

/-- 角区间含终点。 -/
lemma mem_sectorOf_right {c e : D} (h : N.σ.SameCycle c e) (hne : c ≠ e) : e ∈ N.sectorOf c e := by
  classical
  obtain ⟨k, hk⟩ := h.exists_nat_pow_eq
  have hex : ∃ j : ℕ, 0 < j ∧ (N.σ ^ j) c = e :=
    ⟨k, Nat.pos_of_ne_zero (by rintro rfl; exact hne (by simpa using hk)), hk⟩
  unfold sectorOf
  rw [Finset.mem_filter]
  exact ⟨Finset.mem_univ _, Nat.find hex, (Nat.find_spec hex).1, (Nat.find_spec hex).2,
    fun j' hj'0 hj' h' => Nat.find_min hex hj' ⟨hj'0, h'⟩⟩

/-- 角区间不含起点（起点与终点不同时）。 -/
lemma not_mem_sectorOf_left {c e : D} (h : N.σ.SameCycle c e) (hne : c ≠ e) :
    c ∉ N.sectorOf c e := by
  classical
  unfold sectorOf
  rw [Finset.mem_filter]
  rintro ⟨-, j, hj0, hjc, hjmin⟩
  obtain ⟨k, hk⟩ := h.exists_nat_pow_eq
  have hper : ∀ q : ℕ, (N.σ ^ (j * q)) c = c := by
    intro q
    induction q with
    | zero => simp
    | succ q ih => rw [Nat.mul_succ, pow_add, Perm.mul_apply, hjc, ih]
  have hmod : (N.σ ^ (k % j)) c = e := by
    rw [← hk]
    conv_rhs => rw [← Nat.mod_add_div k j]
    rw [pow_add, Perm.mul_apply, hper]
  have hpos : 0 < k % j := by
    rcases Nat.eq_zero_or_pos (k % j) with h0 | h0
    · rw [h0, pow_zero, Perm.one_apply] at hmod
      exact absurd hmod hne
    · exact h0
  exact hjmin (k % j) hpos (Nat.mod_lt _ hj0) hmod

end SectorOf

variable {M : CMap D} {n : ℕ} {S : M.VFCurve n}

namespace CylArc

variable (CA : CylArc S)

/-- `X` 在每个被切开的顶点处：出边在扇区内，入边反向后在扇区外。 -/
def LocPos (X : Finset D) : Prop :=
  (∀ d ∈ X, CA.Split d → CA.High d) ∧ ∀ e ∈ X, CA.Split (M.α e) → CA.Low (M.α e)

variable {CA}

lemma LocPos.mono {X Y : Finset D} (h : CA.LocPos X) (hYX : Y ⊆ X) : CA.LocPos Y :=
  ⟨fun d hd => h.1 d (hYX hd), fun e he => h.2 e (hYX he)⟩

variable (CA)

/-- 被切开的半边不能同时在扇区内外。 -/
lemma not_high_and_low {d : D} (hs : CA.Split d) (hH : CA.High d) (hL : CA.Low d) : False := by
  rcases hs with ⟨i, hi⟩ | ⟨k, hk⟩
  · exact hL.1 i hi (hH.1 i hi)
  · exact hL.2 k hk (hH.2 k hk)

lemma split_inC (k : Fin (CA.m + 1)) : CA.Split (CA.arc.inC k) := Or.inr ⟨k, rfl⟩

lemma split_outC (k : Fin (CA.m + 1)) : CA.Split (CA.arc.outC k) :=
  Or.inr ⟨k, VFArc.vert_outC CA.arc k⟩

lemma vert_inC_eq_vert_outC (k : Fin (CA.m + 1)) :
    M.vert (CA.arc.inC k) = M.vert (CA.arc.outC k) :=
  VFCurve.vert_eq_of_cut_vert_eq (S := S) ((S.cut.vert_eq_iff _ _).2 (CA.arc.same_vertex k))

/-- 弧的第 `k` 个顶点处，盘中 `inC k` 那份与 `outC k` 那份的势差。 -/
def delta (P : CA.disc.Vertex → ℤ × ℤ) (k : Fin (CA.m + 1)) : ℤ × ℤ :=
  P (CA.disc.vert (CA.arc.inC k)) - P (CA.disc.vert (CA.arc.outC k))

/-- 弧上不在 `S` 上的顶点处，`outC k` 在扇区内。 -/
lemma high_outC (k : Fin (CA.m + 1)) (hk : ∀ i, M.vert (CA.arc.inC k) ≠ S.vertex i) :
    CA.High (CA.arc.outC k) := by
  refine ⟨fun i hi => absurd ((CA.vert_inC_eq_vert_outC k).trans hi) (hk i), fun k' hk' => ?_⟩
  have : k = k' := CA.simple.1 ((VFArc.vert_outC CA.arc k).symm.trans hk')
  subst this
  exact mem_sectorOf_right (CA.arc.same_vertex k) (CA.arc.ne k)

/-- 弧上不在 `S` 上的顶点处，`inC k` 在扇区外。 -/
lemma low_inC (k : Fin (CA.m + 1)) (hk : ∀ i, M.vert (CA.arc.inC k) ≠ S.vertex i) :
    CA.Low (CA.arc.inC k) := by
  refine ⟨fun i hi => absurd hi (hk i), fun k' hk' => ?_⟩
  have : k = k' := CA.simple.1 hk'
  subst this
  exact not_mem_sectorOf_left (CA.arc.same_vertex k) (CA.arc.ne k)

/-- 紧圈组（正向穿过弧）满足 `LocPos`。 -/
theorem locPos_of_tight {τ : M.TorusCoords} (hτ : τ.IsGood) {A : Finset D} (hA : M.IsFamily A)
    (hSN : ((n + 1 : ℕ) : ℤ) = det (τ.cls A) (τ.curveCls S)) (hpos : CA.APos A) :
    CA.LocPos A :=
  ⟨fun d hd _ => ⟨fun i hi => (TorusCoords.tight_local hτ hA S hSN i).2.1 d hd hi,
      fun k hk => hpos.1 k d hd hk⟩,
    fun e he _ => ⟨fun i hi => (TorusCoords.tight_local hτ hA S hSN i).2.2 e he hi,
      fun k hk => hpos.2.1 k e he hk⟩⟩

/-- 紧圈组（正向穿过弧）经过每个被切开的顶点。 -/
theorem covers_split_of_tight {τ : M.TorusCoords} (hτ : τ.IsGood) {A : Finset D}
    (hA : M.IsFamily A) (hSN : ((n + 1 : ℕ) : ℤ) = det (τ.cls A) (τ.curveCls S))
    (hpos : CA.APos A) : ∀ d, CA.Split d → ∃ e ∈ A, M.vert e = M.vert d := by
  intro d hd
  have hS : ∀ i, M.vert d = S.vertex i → ∃ e ∈ A, M.vert e = M.vert d := by
    intro i hi
    obtain ⟨e, he, hes⟩ := (TorusCoords.tight_local hτ hA S hSN i).1
    exact ⟨e, he, (VFCurve.mem_sector_vert hes).trans hi.symm⟩
  rcases hd with ⟨i, hi⟩ | ⟨k, hk⟩
  · exact hS i hi
  · have hdk : M.vert d = M.vert (CA.arc.inC k) := VFCurve.vert_eq_of_cut_vert_eq (S := S) hk
    by_cases hon : ∃ i, M.vert (CA.arc.inC k) = S.vertex i
    · obtain ⟨i, hi⟩ := hon
      exact hS i (hdk.trans hi)
    · push Not at hon
      obtain ⟨e, he, hek⟩ := hpos.2.2 k hon
      exact ⟨e, he, (VFCurve.vert_eq_of_cut_vert_eq (S := S) hek).trans hdk.symm⟩

end CylArc

namespace CylDisc

variable {CA : CylArc S} (CD : CylDisc CA)

/-- 被切开的原顶点处扇区内的半边在某个前 `Kk` 个端点所在的盘顶点。 -/
lemma high_part {y : D} (hs : CA.Split y) (hH : CA.High y) :
    ∃ j : Fin (CD.m' + 1), j.val < CD.Kk ∧ CA.disc.vert y = CA.disc.vert (CD.c (-j)) := by
  obtain ⟨j, hj⟩ := CD.split y hs
  have hjl := j.isLt
  have hn := CD.hn
  by_cases h1 : j.val < CD.Kk
  · exact ⟨j, h1, hj⟩
  by_cases h2 : CD.Kk + CD.e1 ≤ j.val ∧ j.val < 2 * CD.Kk + CD.e1
  · exact (CA.not_high_and_low hs hH (CD.low j h2.1 h2.2 y hj)).elim
  · exact ((CD.mixed j (by omega) y hj).1 hH).elim

/-- 被切开的原顶点处扇区外的半边在某个第 `Kk + e1` 到 `2 Kk + e1 - 1` 个端点所在的盘顶点。 -/
lemma low_part {y : D} (hs : CA.Split y) (hL : CA.Low y) :
    ∃ j : Fin (CD.m' + 1), CD.Kk + CD.e1 ≤ j.val ∧ j.val < 2 * CD.Kk + CD.e1 ∧
      CA.disc.vert y = CA.disc.vert (CD.c (-j)) := by
  obtain ⟨j, hj⟩ := CD.split y hs
  have hjl := j.isLt
  have hn := CD.hn
  by_cases h1 : j.val < CD.Kk
  · exact (CA.not_high_and_low hs (CD.high j h1 y hj) hL).elim
  by_cases h2 : CD.Kk + CD.e1 ≤ j.val ∧ j.val < 2 * CD.Kk + CD.e1
  · exact ⟨j, h2.1, h2.2, hj⟩
  · exact ((CD.mixed j (by omega) y hj).2 hL).elim

include CD in
/-- 同一原顶点（被切开）处扇区内的半边在盘中是同一个顶点。 -/
lemma high_eq {y y' : D} (hs : CA.Split y) (hH : CA.High y) (hH' : CA.High y')
    (hv : M.vert y = M.vert y') : CA.disc.vert y = CA.disc.vert y' := by
  obtain ⟨j, hj, hy⟩ := CD.high_part hs hH
  exact hy.trans (CD.high_all j hj y' (hv.symm.trans (CA.vert_eq_of_disc_vert_eq hy)) hH').symm

include CD in
/-- 同一原顶点（被切开）处扇区外的半边在盘中是同一个顶点。 -/
lemma low_eq {y y' : D} (hs : CA.Split y) (hL : CA.Low y) (hL' : CA.Low y')
    (hv : M.vert y = M.vert y') : CA.disc.vert y = CA.disc.vert y' := by
  obtain ⟨j, hj1, hj2, hy⟩ := CD.low_part hs hL
  exact hy.trans
    (CD.low_all j hj1 hj2 y' (hv.symm.trans (CA.vert_eq_of_disc_vert_eq hy)) hL').symm

end CylDisc

end GNW.CMap
