module

public import GNW.TorusCylDiscBasic

@[expose] public section

/-!
# 盘的顶点：各份的刻画与类型

记号见 GNW/TorusCylDiscDefs.lean。`Δ = CA.disc = a.cut` 沿弧 `a` 在 `Z = S.cut` 中切开。

* 弧的第 `k` 个顶点 `u_k` 在 `Δ` 中劈成两份：`a.outC k` 那份恰是 `CA.sector k`
  （`disc_vert_eq_outC_iff`），`a.inC k` 那份是 `u_k` 中扇区以外的半边（`disc_vert_eq_inC_iff`）；
  不在弧上的 `Z` 的顶点不变（`disc_vert_eq_iff_of_not`）。
* 不同切口角在不同的盘顶点（`cut_inj`）；被切开的原顶点的每一份都含切口角（`exists_cut_of_split`）。
* 各切口角所在那一份的类型（`HighPart`、`LowPart`、`MixedPart`）。
-/

open Equiv Function Fin.NatCast

set_option linter.unusedSectionVars false

namespace GNW.CMap

variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D} {n : ℕ} {S : M.VFCurve n}

/-! ### 顶点处的角区间 `sectorOf` -/

section SectorOf

variable (N : CMap D)

private lemma dv_mem_sectorOf {c e x : D} :
    x ∈ N.sectorOf c e ↔ ∃ j : ℕ, 0 < j ∧ (N.σ ^ j) c = x ∧
      ∀ j' : ℕ, 0 < j' → j' < j → (N.σ ^ j') c ≠ e := by
  simp only [sectorOf, Finset.mem_filter, Finset.mem_univ, true_and]

private lemma dv_vert_of_mem_sectorOf {c e x : D} (hx : x ∈ N.sectorOf c e) :
    N.vert x = N.vert c := by
  obtain ⟨j, -, rfl, -⟩ := (dv_mem_sectorOf N).1 hx
  exact (N.vert_eq_iff _ _).2 (sameCycle_pow_apply N.σ c j).symm

private lemma dv_self_mem_sectorOf {c e : D} (hne : c ≠ e) (h : N.σ.SameCycle c e) :
    e ∈ N.sectorOf c e := by
  classical
  have hex : ∃ j : ℕ, 0 < j ∧ (N.σ ^ j) c = e := by
    obtain ⟨j, hj⟩ := sameCycle_iff_nat.1 h
    refine ⟨j, Nat.pos_of_ne_zero fun h0 => hne ?_, hj⟩
    rw [← hj, h0, pow_zero, Perm.one_apply]
  exact (dv_mem_sectorOf N).2 ⟨Nat.find hex, (Nat.find_spec hex).1, (Nat.find_spec hex).2,
    fun j' hj0 hj' hje => Nat.find_min hex hj' ⟨hj0, hje⟩⟩

private lemma dv_not_mem_sectorOf_left {c e : D} (hne : c ≠ e) (h : N.σ.SameCycle c e) :
    c ∉ N.sectorOf c e := by
  intro hc
  obtain ⟨j, hj0, hjc, hmin⟩ := (dv_mem_sectorOf N).1 hc
  obtain ⟨p, hp⟩ := sameCycle_iff_nat.1 h
  have hper : ∀ q : ℕ, (N.σ ^ (j * q)) c = c := by
    intro q
    induction q with
    | zero => simp
    | succ q ih =>
      rw [show j * (q + 1) = j * q + j by ring, pow_add, Perm.mul_apply, hjc, ih]
  have hmod : (N.σ ^ (p % j)) c = e := by
    rw [← hp]
    calc (N.σ ^ (p % j)) c = (N.σ ^ (p % j)) ((N.σ ^ (j * (p / j))) c) := by rw [hper]
      _ = (N.σ ^ p) c := by rw [← Perm.mul_apply, ← pow_add, Nat.mod_add_div]
  have hpos : 0 < p % j := by
    refine Nat.pos_of_ne_zero fun h0 => hne ?_
    rw [← hmod, h0, pow_zero, Perm.one_apply]
  exact hmin (p % j) hpos (Nat.mod_lt _ hj0) hmod

/-- 若 `g e = σ c`，且 `g` 在 `sectorOf c e` 上（除 `e` 外）与 `σ` 相同，则 `g` 中 `e` 的圈恰是
`sectorOf c e`。 -/
private lemma dv_sameCycle_iff {g : Perm D} {c e : D} (hne : c ≠ e) (h : N.σ.SameCycle c e)
    (hge : g e = N.σ c) (hg : ∀ x ∈ N.sectorOf c e, x ≠ e → g x = N.σ x) (z : D) :
    g.SameCycle z e ↔ z ∈ N.sectorOf c e := by
  constructor
  · intro hz
    obtain ⟨k, rfl⟩ := sameCycle_iff_nat.1 hz.symm
    clear hz
    induction k with
    | zero => simpa using dv_self_mem_sectorOf N hne h
    | succ k ih =>
      rw [pow_succ', Perm.mul_apply]
      by_cases hxe : (g ^ k) e = e
      · rw [hxe, hge]
        exact (dv_mem_sectorOf N).2 ⟨1, one_pos, by rw [pow_one],
          fun j' h1 h2 => absurd h2 (by omega)⟩
      · rw [hg _ ih hxe]
        obtain ⟨j, hj0, hjx, hmin⟩ := (dv_mem_sectorOf N).1 ih
        refine (dv_mem_sectorOf N).2 ⟨j + 1, Nat.succ_pos j, ?_, fun j' h1 h2 => ?_⟩
        · rw [pow_succ', Perm.mul_apply, hjx]
        · rcases Nat.lt_or_ge j' j with hlt | hge'
          · exact hmin j' h1 hlt
          · rw [show j' = j by omega, hjx]
            exact hxe
  · intro hz
    obtain ⟨j, hj0, rfl, hmin⟩ := (dv_mem_sectorOf N).1 hz
    have key : ∀ t, 1 ≤ t → t ≤ j → (g ^ t) e = (N.σ ^ t) c := by
      intro t ht1 htj
      induction t with
      | zero => omega
      | succ t ih =>
        rcases Nat.eq_zero_or_pos t with rfl | ht0
        · simpa using hge
        · rw [pow_succ', Perm.mul_apply, ih ht0 (by omega), pow_succ' N.σ t, Perm.mul_apply]
          exact hg _ ((dv_mem_sectorOf N).2 ⟨t, ht0, rfl, fun j' h1 h2 => hmin j' h1 (by omega)⟩)
            (hmin t ht0 (by omega))
    exact (sameCycle_iff_nat.2 ⟨j, key j hj0 le_rfl⟩).symm

private lemma dv_mul_swap_sameCycle_iff {c e : D} (hne : c ≠ e) (h : N.σ.SameCycle c e) (z : D) :
    (N.σ * swap c e).SameCycle z e ↔ z ∈ N.sectorOf c e := by
  refine dv_sameCycle_iff N hne h ?_ (fun x hx hxe => ?_) z
  · rw [Perm.mul_apply, swap_apply_right]
  · have hxc : x ≠ c := by
      rintro rfl
      exact dv_not_mem_sectorOf_left N hne h hx
    rw [Perm.mul_apply, swap_apply_of_ne_of_ne hxc hxe]

/-- 同一顶点处的半边在 `sectorOf c e` 或 `sectorOf e c` 里。 -/
private lemma dv_mem_sectorOf_or {c e z : D} (hne : c ≠ e) (h : N.σ.SameCycle c e)
    (hz : N.σ.SameCycle z c) : z ∈ N.sectorOf c e ∨ z ∈ N.sectorOf e c := by
  rcases sameCycle_mul_swap_or hne h hz with h1 | h1
  · right
    rw [swap_comm] at h1
    exact (dv_mul_swap_sameCycle_iff N hne.symm h.symm z).1 h1
  · left
    exact (dv_mul_swap_sameCycle_iff N hne h z).1 h1

end SectorOf

/-! ### `S` 的切口角 -/

private lemma dv_M_vert_S (i : Fin (n + 1)) {x : D} (hx : x = S.inC i ∨ x = S.outC i) :
    M.vert x = S.vertex i := by
  rcases hx with rfl | rfl
  · rfl
  · exact VFCurve.vert_outC S i

private lemma dv_cut_vert_inC_ne_outC (hS : S.IsSimple) (i : Fin (n + 1)) :
    S.cut.vert (S.inC i) ≠ S.cut.vert (S.outC i) := fun h =>
  VFCurve.inC_not_mem_sector (S := S) i ((VFCurve.cut_vert_eq_outC_iff hS i _).1 h)

private lemma dv_S_corner_eq (hS : S.IsSimple) {i : Fin (n + 1)} {x y : D}
    (hx : x = S.inC i ∨ x = S.outC i) (hy : y = S.inC i ∨ y = S.outC i)
    (h : S.cut.vert x = S.cut.vert y) : x = y := by
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  · rfl
  · exact absurd h (dv_cut_vert_inC_ne_outC hS i)
  · exact absurd h.symm (dv_cut_vert_inC_ne_outC hS i)
  · rfl

namespace CylArc

variable (CA : CylArc S)

/-! ### 辅助 -/

private lemma dv_arc_vert {x : D} {k : Fin (CA.m + 1)}
    (hk : x = CA.arc.inC k ∨ x = CA.arc.outC k) : S.cut.vert x = CA.arc.vertex k := by
  rcases hk with rfl | rfl
  · rfl
  · exact CA.arc.vert_outC k

private lemma dv_M_vert_outC (k : Fin (CA.m + 1)) :
    M.vert (CA.arc.outC k) = M.vert (CA.arc.inC k) :=
  VFCurve.vert_eq_of_cut_vert_eq (S := S) (d' := CA.arc.inC k) (CA.arc.vert_outC k)

private lemma dv_cut_vert_of_disc {y y' : D} (h : CA.disc.vert y = CA.disc.vert y') :
    S.cut.vert y = S.cut.vert y' := by
  rw [CMap.vert_eq_iff] at h ⊢
  exact S.cut.sameCycle_of_splitCorners CA.arc.pairs (VFArc.pairsAtVertices CA.arc) h

/-- 在 `Z` 顶点 `u_k` 上、不是 `a.inC k`、`a.outC k` 的半边不是弧的角。 -/
private lemma dv_not_arc {k : Fin (CA.m + 1)} {x : D} (hx : S.cut.vert x = CA.arc.vertex k)
    (h1 : x ≠ CA.arc.inC k) (h2 : x ≠ CA.arc.outC k) :
    ∀ k', x ≠ CA.arc.inC k' ∧ x ≠ CA.arc.outC k' := by
  intro k'
  refine ⟨fun h => h1 ?_, fun h => h2 ?_⟩
  · subst h
    have : k' = k := CA.simple.1 (show CA.arc.vertex k' = CA.arc.vertex k from hx)
    rw [this]
  · subst h
    rw [CA.arc.vert_outC] at hx
    have : k' = k := CA.simple.1 hx
    rw [this]

private lemma dv_disc_σ_eq {k : Fin (CA.m + 1)} {x : D} (hx : S.cut.vert x = CA.arc.vertex k)
    (h1 : x ≠ CA.arc.inC k) (h2 : x ≠ CA.arc.outC k) : CA.disc.σ x = S.cut.σ x :=
  VFArc.cut_σ_of_ne (dv_not_arc CA hx h1 h2)

private lemma dv_outC_mem_sector {k k' : Fin (CA.m + 1)}
    (h : S.cut.vert (CA.arc.outC k) = CA.arc.vertex k') : CA.arc.outC k ∈ CA.sector k' := by
  have : k = k' := CA.simple.1 ((CA.arc.vert_outC k).symm.trans h)
  rw [← this]
  exact dv_self_mem_sectorOf S.cut (CA.arc.ne k) (CA.arc.same_vertex k)

private lemma dv_inC_not_mem_sector {k k' : Fin (CA.m + 1)}
    (h : S.cut.vert (CA.arc.inC k) = CA.arc.vertex k') : CA.arc.inC k ∉ CA.sector k' := by
  have : k = k' := CA.simple.1 (show CA.arc.vertex k = CA.arc.vertex k' from h)
  rw [← this]
  exact dv_not_mem_sectorOf_left S.cut (CA.arc.ne k) (CA.arc.same_vertex k)

/-- `S` 的切口角落在弧的某个 `Z` 顶点上，它就是弧的角（弧端角）。 -/
private lemma dv_S_corner_arc (hS : S.IsSimple) {i : Fin (n + 1)} {k : Fin (CA.m + 1)} {x : D}
    (hxS : x = S.inC i ∨ x = S.outC i) (hxk : S.cut.vert x = CA.arc.vertex k) : CA.IsArcC x := by
  have hMv : M.vert (CA.arc.inC k) = S.vertex i :=
    (VFCurve.vert_eq_of_cut_vert_eq (S := S) (d' := CA.arc.inC k) hxk).symm.trans
      (dv_M_vert_S i hxS)
  have hk : k.val = 0 ∨ k.val = CA.m := by
    by_contra hcon
    push Not at hcon
    obtain ⟨hc1, hc2⟩ := hcon
    exact CA.inner k (Nat.pos_of_ne_zero hc1) (by have := k.isLt; omega) i hMv
  rcases hk with hk | hk
  · have hk0 : k = 0 := Fin.ext (by simp [hk])
    subst hk0
    rcases CA.start i hMv with h1 | h1 | ⟨hm0, h1 | h1⟩
    · exact ⟨0, Or.inl (dv_S_corner_eq hS hxS (Or.inl h1) hxk)⟩
    · exact ⟨0, Or.inl (dv_S_corner_eq hS hxS (Or.inr h1) hxk)⟩
    · have hl : Fin.last CA.m = 0 := Fin.ext (by simp [hm0])
      have e : CA.arc.vertex 0 = S.cut.vert (CA.arc.outC (Fin.last CA.m)) := by
        rw [CA.arc.vert_outC, hl]
      exact ⟨Fin.last CA.m, Or.inr (dv_S_corner_eq hS hxS (Or.inl h1) (hxk.trans e))⟩
    · have hl : Fin.last CA.m = 0 := Fin.ext (by simp [hm0])
      have e : CA.arc.vertex 0 = S.cut.vert (CA.arc.outC (Fin.last CA.m)) := by
        rw [CA.arc.vert_outC, hl]
      exact ⟨Fin.last CA.m, Or.inr (dv_S_corner_eq hS hxS (Or.inr h1) (hxk.trans e))⟩
  · have hkl : k = Fin.last CA.m := Fin.ext (by simp [hk])
    subst hkl
    have hMv' : M.vert (CA.arc.outC (Fin.last CA.m)) = S.vertex i :=
      (dv_M_vert_outC CA _).trans hMv
    have e0 : S.cut.vert x = S.cut.vert (CA.arc.outC (Fin.last CA.m)) :=
      hxk.trans (CA.arc.vert_outC _).symm
    rcases CA.stop i hMv' with h1 | h1 | ⟨hm0, h1 | h1⟩
    · exact ⟨Fin.last CA.m, Or.inr (dv_S_corner_eq hS hxS (Or.inl h1) e0)⟩
    · exact ⟨Fin.last CA.m, Or.inr (dv_S_corner_eq hS hxS (Or.inr h1) e0)⟩
    · have hl : Fin.last CA.m = 0 := Fin.ext (by simp [hm0])
      have e : CA.arc.vertex (Fin.last CA.m) = CA.arc.vertex 0 := by rw [hl]
      exact ⟨0, Or.inl (dv_S_corner_eq hS hxS (Or.inl h1) (hxk.trans e))⟩
    · have hl : Fin.last CA.m = 0 := Fin.ext (by simp [hm0])
      have e : CA.arc.vertex (Fin.last CA.m) = CA.arc.vertex 0 := by rw [hl]
      exact ⟨0, Or.inl (dv_S_corner_eq hS hxS (Or.inr h1) (hxk.trans e))⟩

/-! ### 盘的顶点 -/

theorem disc_vert_eq_outC_iff (hS : S.IsSimple) (k : Fin (CA.m + 1)) (d : D) :
    CA.disc.vert d = CA.disc.vert (CA.arc.outC k) ↔ d ∈ CA.sector k := by
  have hne := CA.arc.ne k
  have hsc := CA.arc.same_vertex k
  rw [CMap.vert_eq_iff]
  refine dv_sameCycle_iff S.cut hne hsc (CA.disc_σ_outC k) (fun x hx hxe => ?_) d
  refine dv_disc_σ_eq CA (k := k) (dv_vert_of_mem_sectorOf S.cut hx) (fun h => ?_) hxe
  rw [h] at hx
  exact dv_not_mem_sectorOf_left S.cut hne hsc hx

theorem disc_vert_eq_inC_iff (hS : S.IsSimple) (k : Fin (CA.m + 1)) (d : D) :
    CA.disc.vert d = CA.disc.vert (CA.arc.inC k) ↔
      S.cut.vert d = CA.arc.vertex k ∧ d ∉ CA.sector k := by
  have hne := CA.arc.ne k
  have hsc := CA.arc.same_vertex k
  -- `a.inC k` 那一份是 `sectorOf (a.outC k) (a.inC k)`
  have key : ∀ z, CA.disc.vert z = CA.disc.vert (CA.arc.inC k) ↔
      z ∈ S.cut.sectorOf (CA.arc.outC k) (CA.arc.inC k) := by
    intro z
    rw [CMap.vert_eq_iff]
    refine dv_sameCycle_iff S.cut hne.symm hsc.symm (CA.disc_σ_inC k) (fun x hx hxc => ?_) z
    refine dv_disc_σ_eq CA (k := k)
      ((dv_vert_of_mem_sectorOf S.cut hx).trans (CA.arc.vert_outC k)) hxc (fun h => ?_)
    rw [h] at hx
    exact dv_not_mem_sectorOf_left S.cut hne.symm hsc.symm hx
  rw [key]
  constructor
  · intro hz
    refine ⟨(dv_vert_of_mem_sectorOf S.cut hz).trans (CA.arc.vert_outC k), fun hs => ?_⟩
    have h1 := (CA.disc_vert_eq_outC_iff hS k d).2 hs
    have h2 := (key d).2 hz
    have h3 : CA.arc.inC k ∈ CA.sector k := (CA.disc_vert_eq_outC_iff hS k _).1 (h2.symm.trans h1)
    exact dv_not_mem_sectorOf_left S.cut hne hsc h3
  · rintro ⟨hz, hs⟩
    rcases dv_mem_sectorOf_or S.cut hne hsc ((S.cut.vert_eq_iff d (CA.arc.inC k)).1 hz) with h | h
    · exact absurd h hs
    · exact h

theorem disc_vert_eq_iff_of_not (hS : S.IsSimple) {d : D} (hd : ∀ k, S.cut.vert d ≠ CA.arc.vertex k)
    (d' : D) : CA.disc.vert d = CA.disc.vert d' ↔ S.cut.vert d = S.cut.vert d' := by
  rw [CMap.vert_eq_iff, CMap.vert_eq_iff]
  refine sameCycle_iff_of_agree (f := S.cut.σ) (g := CA.disc.σ) (fun w hw => ?_) d'
  have hwv : S.cut.vert w = S.cut.vert d := ((S.cut.vert_eq_iff _ _).2 hw).symm
  refine VFArc.cut_σ_of_ne (A := CA.arc) (fun k => ⟨fun hk => hd k ?_, fun hk => hd k ?_⟩)
  · rw [← hwv, hk]; rfl
  · rw [← hwv, hk]; exact (S.cut.vert_eq_iff _ _).2 (CA.arc.same_vertex k).symm

/-- 两个弧的角在同一个盘顶点，就相同。 -/
private lemma dv_arc_inj (hS : S.IsSimple) {y y' : D} (hy : CA.IsArcC y) (hy' : CA.IsArcC y')
    (h : CA.disc.vert y = CA.disc.vert y') : y = y' := by
  obtain ⟨k, hk⟩ := hy
  obtain ⟨k', hk'⟩ := hy'
  have hZ : S.cut.vert y = S.cut.vert y' := dv_cut_vert_of_disc CA h
  have hkk : k = k' := CA.simple.1 ((dv_arc_vert CA hk).symm.trans (hZ.trans (dv_arc_vert CA hk')))
  rw [← hkk] at hk'
  have hns : CA.arc.inC k ∉ CA.sector k :=
    dv_not_mem_sectorOf_left S.cut (CA.arc.ne k) (CA.arc.same_vertex k)
  rcases hk with rfl | rfl <;> rcases hk' with rfl | rfl
  · rfl
  · exact absurd ((CA.disc_vert_eq_outC_iff hS k _).1 h) hns
  · exact absurd ((CA.disc_vert_eq_outC_iff hS k _).1 h.symm) hns
  · rfl

/-- 不同的切口角在不同的盘顶点。 -/
theorem cut_inj (hS : S.IsSimple) {x x' : D} (hx : CA.IsCutC x) (hx' : CA.IsCutC x')
    (h : CA.disc.vert x = CA.disc.vert x') : x = x' := by
  have hZ := dv_cut_vert_of_disc CA h
  rcases hx with ⟨i, hi⟩ | hxa <;> rcases hx' with ⟨i', hi'⟩ | hxa'
  · have hii : i = i' := hS.1 ((dv_M_vert_S i hi).symm.trans
      ((VFCurve.vert_eq_of_cut_vert_eq hZ).trans (dv_M_vert_S i' hi')))
    subst hii
    exact dv_S_corner_eq hS hi hi' hZ
  · obtain ⟨k', hk'⟩ := hxa'
    exact dv_arc_inj CA hS (dv_S_corner_arc CA hS hi (hZ.trans (dv_arc_vert CA hk')))
      ⟨k', hk'⟩ h
  · obtain ⟨k, hk⟩ := hxa
    exact dv_arc_inj CA hS ⟨k, hk⟩
      (dv_S_corner_arc CA hS hi' (hZ.symm.trans (dv_arc_vert CA hk))) h
  · exact dv_arc_inj CA hS hxa hxa' h

/-- 被切开的原顶点的每一份都含切口角。 -/
theorem exists_cut_of_split (hS : S.IsSimple) {d : D} (hd : CA.Split d) :
    ∃ x, CA.IsCutC x ∧ CA.disc.vert d = CA.disc.vert x := by
  by_cases harc : ∃ k, S.cut.vert d = CA.arc.vertex k
  · obtain ⟨k, hk⟩ := harc
    by_cases hs : d ∈ CA.sector k
    · exact ⟨CA.arc.outC k, Or.inr ⟨k, Or.inr rfl⟩, (CA.disc_vert_eq_outC_iff hS k d).2 hs⟩
    · exact ⟨CA.arc.inC k, Or.inr ⟨k, Or.inl rfl⟩, (CA.disc_vert_eq_inC_iff hS k d).2 ⟨hk, hs⟩⟩
  · push Not at harc
    rcases hd with ⟨i, hi⟩ | ⟨k, hk⟩
    · by_cases hs : d ∈ S.sector i
      · refine ⟨S.outC i, Or.inl ⟨i, Or.inr rfl⟩, ?_⟩
        exact (CA.disc_vert_eq_iff_of_not hS harc _).2 ((VFCurve.cut_vert_eq_outC_iff hS i d).2 hs)
      · refine ⟨S.inC i, Or.inl ⟨i, Or.inl rfl⟩, ?_⟩
        exact (CA.disc_vert_eq_iff_of_not hS harc _).2
          ((VFCurve.cut_vert_eq_inC_iff hS i d).2 ⟨hi, hs⟩)
    · exact absurd hk (harc k)

theorem highPart_outC_S (hS : S.IsSimple) (i : Fin (n + 1)) (hi : ¬ CA.IsArcC (S.outC i)) :
    CA.HighPart (S.outC i) := by
  have hno : ∀ k, S.cut.vert (S.outC i) ≠ CA.arc.vertex k := fun k hk =>
    hi (dv_S_corner_arc CA hS (x := S.outC i) (Or.inr rfl) hk)
  have key : ∀ d, CA.disc.vert d = CA.disc.vert (S.outC i) ↔ d ∈ S.sector i := fun d =>
    eq_comm.trans ((CA.disc_vert_eq_iff_of_not hS hno d).trans
      (eq_comm.trans (VFCurve.cut_vert_eq_outC_iff hS i d)))
  refine ⟨fun d hd => ?_, fun d hdv hd => (key d).2 (hd.1 i (hdv.trans (VFCurve.vert_outC S i)))⟩
  have hs := (key d).1 hd
  refine ⟨fun i' hi' => ?_, fun k hk => ?_⟩
  · have : i' = i := hS.1 (hi'.symm.trans (VFCurve.mem_sector_vert hs))
    rw [this]
    exact hs
  · exact absurd ((dv_cut_vert_of_disc CA hd).symm.trans hk) (hno k)

theorem lowPart_inC_S (hS : S.IsSimple) (i : Fin (n + 1)) (hi : ¬ CA.IsArcC (S.inC i)) :
    CA.LowPart (S.inC i) := by
  have hno : ∀ k, S.cut.vert (S.inC i) ≠ CA.arc.vertex k := fun k hk =>
    hi (dv_S_corner_arc CA hS (x := S.inC i) (Or.inl rfl) hk)
  have key : ∀ d, CA.disc.vert d = CA.disc.vert (S.inC i) ↔
      M.vert d = S.vertex i ∧ d ∉ S.sector i := fun d =>
    eq_comm.trans ((CA.disc_vert_eq_iff_of_not hS hno d).trans
      (eq_comm.trans (VFCurve.cut_vert_eq_inC_iff hS i d)))
  refine ⟨fun d hd => ?_, fun d hdv hd => (key d).2 ⟨hdv, hd.1 i hdv⟩⟩
  obtain ⟨hdv, hs⟩ := (key d).1 hd
  refine ⟨fun i' hi' => ?_, fun k hk => ?_⟩
  · have : i' = i := hS.1 (hi'.symm.trans hdv)
    rw [this]
    exact hs
  · exact absurd ((dv_cut_vert_of_disc CA hd).symm.trans hk) (hno k)

theorem highPart_outC (hS : S.IsSimple) (k : Fin (CA.m + 1)) (hk : ¬ CA.UI k) :
    CA.HighPart (CA.arc.outC k) := by
  refine ⟨fun d hd => ?_, fun d hdv hd => ?_⟩
  · have hs := (CA.disc_vert_eq_outC_iff hS k d).1 hd
    have hZ : S.cut.vert d = CA.arc.vertex k := dv_vert_of_mem_sectorOf S.cut hs
    refine ⟨fun i hi => ?_, fun k' hk' => ?_⟩
    · by_contra hns
      exact hk ⟨i, hZ.symm.trans ((VFCurve.cut_vert_eq_inC_iff hS i d).2 ⟨hi, hns⟩)⟩
    · have : k' = k := CA.simple.1 (hk'.symm.trans hZ)
      rw [this]
      exact hs
  · have hMv : M.vert d = M.vert (CA.arc.inC k) := hdv.trans (dv_M_vert_outC CA k)
    have hZ : S.cut.vert d = CA.arc.vertex k := by
      by_cases hon : ∃ i, M.vert (CA.arc.inC k) = S.vertex i
      · obtain ⟨i, hi⟩ := hon
        have hds : d ∈ S.sector i := hd.1 i (hMv.trans hi)
        by_cases has : CA.arc.inC k ∈ S.sector i
        · exact ((VFCurve.cut_vert_eq_outC_iff hS i d).2 hds).trans
            ((VFCurve.cut_vert_eq_outC_iff hS i _).2 has).symm
        · exact (hk ⟨i, (VFCurve.cut_vert_eq_inC_iff hS i _).2 ⟨hi, has⟩⟩).elim
      · push Not at hon
        exact ((VFCurve.cut_vert_eq_iff_of_not hon d).2 hMv.symm).symm
    exact (CA.disc_vert_eq_outC_iff hS k d).2 (hd.2 k hZ)

theorem mixedPart_outC (hS : S.IsSimple) (k : Fin (CA.m + 1)) (hk : CA.UI k) :
    CA.MixedPart (CA.arc.outC k) := by
  obtain ⟨i, hi⟩ := hk
  intro d hd
  have hs := (CA.disc_vert_eq_outC_iff hS k d).1 hd
  have hZ : S.cut.vert d = CA.arc.vertex k := dv_vert_of_mem_sectorOf S.cut hs
  have h2 := (VFCurve.cut_vert_eq_inC_iff hS i d).1 (hZ.trans hi)
  exact ⟨fun hH => h2.2 (hH.1 i h2.1), fun hL => hL.2 k hZ hs⟩

theorem lowPart_inC (hS : S.IsSimple) (k : Fin (CA.m + 1)) (hk : ¬ CA.UO k) :
    CA.LowPart (CA.arc.inC k) := by
  refine ⟨fun d hd => ?_, fun d hdv hd => ?_⟩
  · obtain ⟨hZ, hs⟩ := (CA.disc_vert_eq_inC_iff hS k d).1 hd
    refine ⟨fun i hi hds => ?_, fun k' hk' => ?_⟩
    · exact hk ⟨i, hZ.symm.trans ((VFCurve.cut_vert_eq_outC_iff hS i d).2 hds)⟩
    · have : k' = k := CA.simple.1 (hk'.symm.trans hZ)
      rw [this]
      exact hs
  · have hZ : S.cut.vert d = CA.arc.vertex k := by
      by_cases hon : ∃ i, M.vert (CA.arc.inC k) = S.vertex i
      · obtain ⟨i, hi⟩ := hon
        have hds : d ∉ S.sector i := hd.1 i (hdv.trans hi)
        by_cases has : CA.arc.inC k ∈ S.sector i
        · exact (hk ⟨i, (VFCurve.cut_vert_eq_outC_iff hS i _).2 has⟩).elim
        · exact ((VFCurve.cut_vert_eq_inC_iff hS i d).2 ⟨hdv.trans hi, hds⟩).trans
            ((VFCurve.cut_vert_eq_inC_iff hS i _).2 ⟨hi, has⟩).symm
      · push Not at hon
        exact ((VFCurve.cut_vert_eq_iff_of_not hon d).2 hdv.symm).symm
    exact (CA.disc_vert_eq_inC_iff hS k d).2 ⟨hZ, hd.2 k hZ⟩

theorem mixedPart_inC (hS : S.IsSimple) (k : Fin (CA.m + 1)) (hk : CA.UO k) :
    CA.MixedPart (CA.arc.inC k) := by
  obtain ⟨i, hi⟩ := hk
  intro d hd
  obtain ⟨hZ, hs⟩ := (CA.disc_vert_eq_inC_iff hS k d).1 hd
  have hds : d ∈ S.sector i := (VFCurve.cut_vert_eq_outC_iff hS i d).1 (hZ.trans hi)
  exact ⟨fun hH => hs (hH.2 k hZ), fun hL => hL.1 i (VFCurve.mem_sector_vert hds) hds⟩

theorem high_ex (hS : S.IsSimple) {d : D} (hd : CA.Split d) :
    ∃ d', M.vert d' = M.vert d ∧ CA.High d' := by
  by_cases hon : ∃ i, M.vert d = S.vertex i
  · obtain ⟨i, hi⟩ := hon
    by_cases ho : ∃ k, S.cut.vert (S.outC i) = CA.arc.vertex k
    · obtain ⟨k, hk⟩ := ho
      have has : CA.arc.outC k ∈ S.sector i :=
        (VFCurve.cut_vert_eq_outC_iff hS i _).1 ((CA.arc.vert_outC k).trans hk.symm)
      refine ⟨CA.arc.outC k, (VFCurve.mem_sector_vert has).trans hi.symm, fun i' hi' => ?_,
        fun k' hk' => dv_outC_mem_sector CA hk'⟩
      have : i' = i := hS.1 (hi'.symm.trans (VFCurve.mem_sector_vert has))
      rw [this]
      exact has
    · push Not at ho
      refine ⟨S.outC i, (VFCurve.vert_outC S i).trans hi.symm, fun i' hi' => ?_,
        fun k hk => (ho k hk).elim⟩
      have : i' = i := hS.1 (hi'.symm.trans (VFCurve.vert_outC S i))
      rw [this]
      exact VFCurve.outC_mem_sector i
  · push Not at hon
    rcases hd with ⟨i, hi⟩ | ⟨k, hk⟩
    · exact (hon i hi).elim
    · have hMv : M.vert d = M.vert (CA.arc.inC k) :=
        VFCurve.vert_eq_of_cut_vert_eq (S := S) (d' := CA.arc.inC k) hk
      refine ⟨CA.arc.outC k, (dv_M_vert_outC CA k).trans hMv.symm, fun i hi => ?_,
        fun k' hk' => dv_outC_mem_sector CA hk'⟩
      exact (hon i ((hMv.trans (dv_M_vert_outC CA k).symm).trans hi)).elim

theorem low_ex (hS : S.IsSimple) {d : D} (hd : CA.Split d) :
    ∃ d', M.vert d' = M.vert d ∧ CA.Low d' := by
  by_cases hon : ∃ i, M.vert d = S.vertex i
  · obtain ⟨i, hi⟩ := hon
    by_cases ho : ∃ k, S.cut.vert (S.inC i) = CA.arc.vertex k
    · obtain ⟨k, hk⟩ := ho
      have h2 := (VFCurve.cut_vert_eq_inC_iff hS i (CA.arc.inC k)).1 hk.symm
      refine ⟨CA.arc.inC k, h2.1.trans hi.symm, fun i' hi' => ?_,
        fun k' hk' => dv_inC_not_mem_sector CA hk'⟩
      have : i' = i := hS.1 (hi'.symm.trans h2.1)
      rw [this]
      exact h2.2
    · push Not at ho
      refine ⟨S.inC i, hi.symm, fun i' hi' => ?_, fun k hk => (ho k hk).elim⟩
      have : i' = i := hS.1 hi'.symm
      rw [this]
      exact VFCurve.inC_not_mem_sector i
  · push Not at hon
    rcases hd with ⟨i, hi⟩ | ⟨k, hk⟩
    · exact (hon i hi).elim
    · have hMv : M.vert d = M.vert (CA.arc.inC k) :=
        VFCurve.vert_eq_of_cut_vert_eq (S := S) (d' := CA.arc.inC k) hk
      refine ⟨CA.arc.inC k, hMv.symm, fun i hi => ?_, fun k' hk' => dv_inC_not_mem_sector CA hk'⟩
      exact (hon i (hMv.trans hi)).elim

end CylArc

end GNW.CMap
