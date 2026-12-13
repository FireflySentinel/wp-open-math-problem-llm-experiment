module

public import GNW.TorusSixLevelFlow
public import GNW.TorusSixLevelPath

@[expose] public section

/-!
# 第 6 节：层圈 `Q` 的组合性质（GNW/TorusSixLevel.lean 用）

对每个整数 `r` 给定第 `r` 层里从 `s_r` 到 `s_{r-1}` 的有向简单路 `e r 0, …, e r (m r - 1)`（`he`），
`Q` 是 `r = 0, …, n` 这 `N` 条路的并。

* `path_vert_S`、`path_head_S`：路的尾落在经过点上只能是起点，头落在经过点上只能是终点。
* `isFamily_Q`、`famCycles_Q`：`Q` 是单个有向圈（`s_r → s_{r-1} → …`）。
* `posCross_Q`：`Q` 在每个经过点正向穿过一次（出边是第 `r` 条路的第一条，在扇区里；入边反向后在扇区外）。
-/

open Equiv Function

set_option linter.unusedSectionVars false

namespace GNW.CMap.TorusCoords

variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D} {τ : M.TorusCoords}

/-! ## 整数下标 -/

lemma sl_eq_of_dvd {a b N : ℤ} (h : N ∣ a - b) (ha0 : 0 ≤ a) (ha : a < N) (hb0 : 0 ≤ b)
    (hb : b < N) : a = b := by
  obtain ⟨c, hc⟩ := h
  have h1 : c < 1 := by
    by_contra h'
    push_neg at h'
    nlinarith
  have h2 : -1 < c := by
    by_contra h'
    push_neg at h'
    nlinarith
  have : c = 0 := by omega
  subst this
  linarith

lemma sl_not_dvd_one {N : ℤ} (hN : 2 ≤ N) : ¬ N ∣ 1 := fun h => by
  have := Int.le_of_dvd one_pos h
  omega

lemma sl_sIdx_eq_iff {n : ℕ} {k l : ℤ} : sIdx n k = sIdx n l ↔ ((n : ℤ) + 1) ∣ k - l := by
  rw [Fin.ext_iff, ← Nat.cast_inj (R := ℤ), sIdx_val, sIdx_val]
  constructor
  · intro h
    exact (Int.ModEq.dvd (show l ≡ k [ZMOD ((n : ℤ) + 1)] from h.symm))
  · intro h
    exact (Int.modEq_iff_dvd.2 h).symm

lemma sl_sIdx_fin {n : ℕ} (i : Fin (n + 1)) : sIdx n ((i : ℕ) : ℤ) = i := by
  rw [Fin.ext_iff, ← Nat.cast_inj (R := ℤ), sIdx_val]
  have := i.isLt
  exact Int.emod_eq_of_lt (by omega) (by omega)

namespace SixData

variable (E : SixData τ)

/-- 模 `N` 的代表 `0 ≤ idx k < N`。 -/
def idx (k : ℤ) : ℕ := (k % ((E.n : ℤ) + 1)).toNat

lemma idx_cast (k : ℤ) : ((E.idx k : ℕ) : ℤ) = k % ((E.n : ℤ) + 1) := by
  unfold idx
  exact Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))

lemma idx_lt (k : ℤ) : E.idx k < E.n + 1 := by
  have h1 := E.idx_cast k
  have h2 : k % ((E.n : ℤ) + 1) < (E.n : ℤ) + 1 := Int.emod_lt_of_pos _ (by omega)
  omega

lemma dvd_sub_idx (k : ℤ) : ((E.n : ℤ) + 1) ∣ k - (E.idx k : ℤ) := by
  rw [E.idx_cast]
  have := Int.emod_add_mul_ediv k ((E.n : ℤ) + 1)
  exact ⟨k / ((E.n : ℤ) + 1), by linarith⟩

lemma idx_of_lt {i : ℕ} (hi : i < E.n + 1) : E.idx (i : ℤ) = i := by
  have h1 := E.idx_cast (i : ℤ)
  have h2 : (i : ℤ) % ((E.n : ℤ) + 1) = i := Int.emod_eq_of_lt (by omega) (by omega)
  omega

lemma idx_congr {k l : ℤ} (h : ((E.n : ℤ) + 1) ∣ k - l) : E.idx k = E.idx l := by
  have h1 := E.idx_cast k
  have h2 := E.idx_cast l
  have h3 : k % ((E.n : ℤ) + 1) = l % ((E.n : ℤ) + 1) := (Int.modEq_iff_dvd.2 h).symm
  omega

lemma eq_of_dvd_lt {i j : ℕ} (hi : i < E.n + 1) (hj : j < E.n + 1)
    (h : ((E.n : ℤ) + 1) ∣ (i : ℤ) - j) : i = j := by
  have := sl_eq_of_dvd h (by omega) (by omega) (by omega) (by omega)
  omega

lemma sv_eq_iff_dvd {k l : ℤ} : E.sv k = E.sv l ↔ ((E.n : ℤ) + 1) ∣ k - l := by
  constructor
  · intro h
    exact sl_sIdx_eq_iff.1 (E.hS.1 h)
  · intro h
    show E.S.vertex _ = E.S.vertex _
    rw [sl_sIdx_eq_iff.2 h]

lemma q_vertex_eq_sv (i : Fin (E.n + 1)) : E.S.vertex i = E.sv ((i : ℕ) : ℤ) := by
  show E.S.vertex i = E.S.vertex (sIdx E.n _)
  rw [sl_sIdx_fin]

/-! ## 路 -/

section Path

variable {E} (hτ : τ.IsGood) (hZ : τ.ZeroClassBd) {m : ℤ → ℕ} {e : ℤ → ℕ → D}
  (he : ∀ r, M.IsDPath (E.Lay r) (E.sv r) (E.sv (r - 1)) (m r) (e r))
include hτ hZ he

/-- 路的尾落在经过点 `s_k` 上，只能是起点。 -/
lemma path_vert_S {r : ℤ} {t : ℕ} (ht : t < m r) {k : ℤ} (hk : M.vert (e r t) = E.sv k) :
    t = 0 ∧ ((E.n : ℤ) + 1) ∣ r - k := by
  have hmem := (he r).mem t ht
  by_cases hsec : e r t ∈ E.S.sector (sIdx E.n k)
  · have hd := E.lay_sector hτ hZ hsec (Or.inl hmem)
    refine ⟨((he r).vert_eq_x_iff ht).1 (hk.trans ((E.sv_eq_iff_dvd).2 ?_)), hd⟩
    rw [← neg_sub]; exact (dvd_neg).2 hd
  · have hd := E.lay_R hτ hZ hk hsec (Or.inl hmem)
    exfalso
    apply (he r).ne_y t ht
    rw [hk]
    apply (E.sv_eq_iff_dvd).2
    have : k - (r - 1) = -(r - (k + 1)) := by ring
    rw [this]; exact (dvd_neg).2 hd

/-- 路的头落在经过点 `s_k` 上，只能是终点。 -/
lemma path_head_S {r : ℤ} {t : ℕ} (ht : t < m r) {k : ℤ} (hk : M.head (e r t) = E.sv k) :
    t + 1 = m r ∧ ((E.n : ℤ) + 1) ∣ r - 1 - k := by
  have hmem : M.α (M.α (e r t)) ∈ E.Lay r := by rw [M.α_α']; exact (he r).mem t ht
  have hk' : M.vert (M.α (e r t)) = E.sv k := hk
  by_cases hsec : M.α (e r t) ∈ E.S.sector (sIdx E.n k)
  · have hd := E.lay_sector hτ hZ hsec (Or.inr hmem)
    exfalso
    apply (he r).head_ne_x ht
    rw [hk]
    apply (E.sv_eq_iff_dvd).2
    rw [← neg_sub]; exact (dvd_neg).2 hd
  · have hd := E.lay_R hτ hZ hk' hsec (Or.inr hmem)
    have hy : M.head (e r t) = E.sv (r - 1) := by
      rw [hk]
      apply (E.sv_eq_iff_dvd).2
      have : k - (r - 1) = -(r - (k + 1)) := by ring
      rw [this]; exact (dvd_neg).2 hd
    refine ⟨((he r).head_eq_y_iff ht).1 hy, ?_⟩
    have : r - 1 - k = r - (k + 1) := by ring
    rw [this]; exact hd

/-- 第一条在起点的扇区里。 -/
lemma path_zero_sector (r : ℤ) : e r 0 ∈ E.S.sector (sIdx E.n r) := by
  by_contra hsec
  have hd := E.lay_R hτ hZ (he r).start hsec (Or.inl ((he r).mem 0 (he r).pos))
  apply sl_not_dvd_one E.N_two
  have : r - (r + 1) = -1 := by ring
  rw [this] at hd
  exact (dvd_neg).1 hd

/-- 最后一条的反向在终点的扇区外。 -/
lemma path_last_not_sector (r : ℤ) :
    M.α (e r (m r - 1)) ∉ E.S.sector (sIdx E.n (r - 1)) := by
  intro hsec
  have hmem : M.α (M.α (e r (m r - 1))) ∈ E.Lay r := by
    rw [M.α_α']; exact (he r).mem _ (by have := (he r).pos; omega)
  have hd := E.lay_sector hτ hZ hsec (Or.inr hmem)
  apply sl_not_dvd_one E.N_two
  have : r - (r - 1) = 1 := by ring
  rwa [this] at hd

end Path

/-- 不在 `S` 上的顶点处，层号模 `N` 相同。 -/
lemma level_nonS (hτ : τ.IsGood) (hZ : τ.ZeroClassBd) {d d' : D} (hv : M.vert d = M.vert d')
    (hnS : ∀ k : ℤ, M.vert d ≠ E.sv k) {r r' : ℤ} (hd : d ∈ E.Lay r ∨ M.α d ∈ E.Lay r)
    (hd' : d' ∈ E.Lay r' ∨ M.α d' ∈ E.Lay r') : ((E.n : ℤ) + 1) ∣ r - r' := by
  refine E.lay_level hτ hZ ?_ hd hd'
  refine (VFCurve.cut_vert_eq_iff_of_not (S := E.S) (fun i => ?_) d').2 hv
  rw [E.q_vertex_eq_sv]
  exact hnS _

/-! ## 层圈 `Q` -/

variable (m : ℤ → ℕ) (e : ℤ → ℕ → D)

/-- 层圈：`r = 0, …, n` 这 `N` 条路的并。 -/
def Qset : Finset D := (Finset.range (E.n + 1)).biUnion fun i => (Finset.range (m i)).image (e i)

variable {E m e}

lemma mem_Qset {d : D} : d ∈ E.Qset m e ↔ ∃ i < E.n + 1, ∃ t < m i, e i t = d := by
  unfold Qset
  simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_image]

section Q

variable (hτ : τ.IsGood) (hZ : τ.ZeroClassBd)
  (he : ∀ r, M.IsDPath (E.Lay r) (E.sv r) (E.sv (r - 1)) (m r) (e r))
include hτ hZ he

lemma isFamily_Q : M.IsFamily (E.Qset m e) := by
  refine DigraphAux.isFamily_of ?_ ?_ ?_ ?_
  · intro d hd d' hd' hv
    obtain ⟨i, hi, t, ht, rfl⟩ := mem_Qset.1 hd
    obtain ⟨i', hi', t', ht', rfl⟩ := mem_Qset.1 hd'
    have hii : i = i' := by
      by_cases hS : ∃ k : ℤ, M.vert (e i t) = E.sv k
      · obtain ⟨k, hk⟩ := hS
        have h1 := path_vert_S hτ hZ he ht hk
        have h2 := path_vert_S hτ hZ he ht' (hv.symm.trans hk)
        refine E.eq_of_dvd_lt hi hi' ?_
        have := dvd_sub h1.2 h2.2
        rwa [show (i : ℤ) - k - ((i' : ℤ) - k) = i - i' by ring] at this
      · push_neg at hS
        exact E.eq_of_dvd_lt hi hi' (E.level_nonS hτ hZ hv hS (Or.inl ((he i).mem t ht))
          (Or.inl ((he i').mem t' ht')))
    subst hii
    rw [(he i).inj t ht t' ht' hv]
  · intro d hd d' hd' hv
    obtain ⟨i, hi, t, ht, rfl⟩ := mem_Qset.1 hd
    obtain ⟨i', hi', t', ht', rfl⟩ := mem_Qset.1 hd'
    have hii : i = i' := by
      by_cases hS : ∃ k : ℤ, M.head (e i t) = E.sv k
      · obtain ⟨k, hk⟩ := hS
        have h1 := path_head_S hτ hZ he ht hk
        have h2 := path_head_S hτ hZ he ht' (hv.symm.trans hk)
        refine E.eq_of_dvd_lt hi hi' ?_
        have := dvd_sub h1.2 h2.2
        rwa [show (i : ℤ) - 1 - k - ((i' : ℤ) - 1 - k) = i - i' by ring] at this
      · push_neg at hS
        have hm1 : M.α (M.α (e i t)) ∈ E.Lay i := by rw [M.α_α']; exact (he i).mem t ht
        have hm2 : M.α (M.α (e i' t')) ∈ E.Lay i' := by rw [M.α_α']; exact (he i').mem t' ht'
        exact E.eq_of_dvd_lt hi hi' (E.level_nonS hτ hZ (d := M.α (e i t)) (d' := M.α (e i' t'))
          hv hS (Or.inr hm1) (Or.inr hm2))
    subst hii
    rw [(he i).head_inj ht ht' hv]
  · intro v
    constructor
    · rintro ⟨d, hd, rfl⟩
      obtain ⟨i, hi, t, ht, rfl⟩ := mem_Qset.1 hd
      rcases Nat.eq_zero_or_pos t with rfl | htp
      · have hj := E.idx_lt ((i : ℤ) + 1)
        have hmj := (he (E.idx ((i : ℤ) + 1))).pos
        refine ⟨e (E.idx ((i : ℤ) + 1)) (m (E.idx ((i : ℤ) + 1)) - 1),
          mem_Qset.2 ⟨_, hj, _, by omega, rfl⟩, ?_⟩
        rw [(he _).stop, (he i).start]
        apply E.sv_eq_iff_dvd.2
        have := E.dvd_sub_idx ((i : ℤ) + 1)
        rw [show ((E.idx ((i : ℤ) + 1) : ℕ) : ℤ) - 1 - (i : ℤ) =
          -(((i : ℤ) + 1) - (E.idx ((i : ℤ) + 1) : ℤ)) by ring]
        exact (dvd_neg).2 this
      · refine ⟨e i (t - 1), mem_Qset.2 ⟨i, hi, t - 1, by omega, rfl⟩, ?_⟩
        have := (he i).chain (t - 1) (by omega)
        rw [this, Nat.sub_add_cancel htp]
    · rintro ⟨d, hd, rfl⟩
      obtain ⟨i, hi, t, ht, rfl⟩ := mem_Qset.1 hd
      by_cases hlast : t + 1 < m i
      · exact ⟨e i (t + 1), mem_Qset.2 ⟨i, hi, t + 1, hlast, rfl⟩, ((he i).chain t hlast).symm⟩
      · have hj := E.idx_lt ((i : ℤ) - 1)
        refine ⟨e (E.idx ((i : ℤ) - 1)) 0, mem_Qset.2 ⟨_, hj, 0, (he _).pos, rfl⟩, ?_⟩
        rw [(he _).start, show t = m i - 1 by omega, (he i).stop]
        apply E.sv_eq_iff_dvd.2
        have := E.dvd_sub_idx ((i : ℤ) - 1)
        rw [show ((E.idx ((i : ℤ) - 1) : ℕ) : ℤ) - ((i : ℤ) - 1) =
          -(((i : ℤ) - 1) - (E.idx ((i : ℤ) - 1) : ℤ)) by ring]
        exact (dvd_neg).2 this
  · intro d hd hαd
    obtain ⟨i, hi, t, ht, rfl⟩ := mem_Qset.1 hd
    obtain ⟨i', hi', t', ht', h'⟩ := mem_Qset.1 hαd
    have hm : M.α (e i t) ∈ E.Lay i' := h' ▸ (he i').mem t' ht'
    exact E.α_not_mem_Lay hτ hZ ((he i).mem t ht) hm

lemma famNext_Q_succ {i : ℕ} (hi : i < E.n + 1) {t : ℕ} (ht : t + 1 < m i) :
    M.famNext (E.Qset m e) (e i t) = e i (t + 1) :=
  (isFamily_Q hτ hZ he).famNext_eq_of (mem_Qset.2 ⟨i, hi, t, by omega, rfl⟩)
    (mem_Qset.2 ⟨i, hi, t + 1, ht, rfl⟩) ((he i).chain t ht).symm

lemma famNext_Q_last {i : ℕ} (hi : i < E.n + 1) :
    M.famNext (E.Qset m e) (e i (m i - 1)) = e (E.idx ((i : ℤ) - 1)) 0 := by
  have hmi := (he i).pos
  refine (isFamily_Q hτ hZ he).famNext_eq_of (mem_Qset.2 ⟨i, hi, m i - 1, by omega, rfl⟩)
    (mem_Qset.2 ⟨_, E.idx_lt _, 0, (he _).pos, rfl⟩) ?_
  rw [(he _).start, (he i).stop]
  apply E.sv_eq_iff_dvd.2
  have := E.dvd_sub_idx ((i : ℤ) - 1)
  rw [show ((E.idx ((i : ℤ) - 1) : ℕ) : ℤ) - ((i : ℤ) - 1) =
    -(((i : ℤ) - 1) - (E.idx ((i : ℤ) - 1) : ℤ)) by ring]
  exact (dvd_neg).2 this

lemma famNext_Q_iter {i : ℕ} (hi : i < E.n + 1) {t : ℕ} :
    ∀ s : ℕ, t + s < m i → (M.famNext (E.Qset m e))^[s] (e i t) = e i (t + s) := by
  intro s
  induction s with
  | zero => intro _; rfl
  | succ s ih =>
    intro hs
    rw [Function.iterate_succ_apply', ih (by omega), famNext_Q_succ hτ hZ he hi (by omega)]
    rfl

lemma reach_Q_last {i : ℕ} (hi : i < E.n + 1) {t : ℕ} (ht : t < m i) :
    ∃ k : ℕ, (M.famNext (E.Qset m e))^[k] (e i t) = e (E.idx ((i : ℤ) - 1)) 0 := by
  refine ⟨(m i - 1 - t) + 1, ?_⟩
  rw [Function.iterate_succ_apply', famNext_Q_iter hτ hZ he hi _ (by omega),
    show t + (m i - 1 - t) = m i - 1 by omega, famNext_Q_last hτ hZ he hi]

lemma reach_Q_start {i : ℕ} (hi : i < E.n + 1) :
    ∀ s : ℕ, ∃ k : ℕ, (M.famNext (E.Qset m e))^[k] (e i 0) = e (E.idx ((i : ℤ) - s)) 0 := by
  intro s
  induction s with
  | zero => exact ⟨0, by simp [E.idx_of_lt hi]⟩
  | succ s ih =>
    obtain ⟨k, hk⟩ := ih
    obtain ⟨k', hk'⟩ := reach_Q_last hτ hZ he (E.idx_lt ((i : ℤ) - s)) (t := 0) (he _).pos
    have heq : E.idx (((E.idx ((i : ℤ) - s) : ℕ) : ℤ) - 1) = E.idx ((i : ℤ) - ((s + 1 : ℕ) : ℤ)) := by
      apply E.idx_congr
      have := E.dvd_sub_idx ((i : ℤ) - s)
      rw [show ((E.idx ((i : ℤ) - s) : ℕ) : ℤ) - 1 - ((i : ℤ) - ((s + 1 : ℕ) : ℤ)) =
        -(((i : ℤ) - s) - (E.idx ((i : ℤ) - s) : ℤ)) by push_cast; ring]
      exact (dvd_neg).2 this
    refine ⟨k' + k, ?_⟩
    rw [Function.iterate_add_apply, hk, hk', heq]

lemma reach_Q {d d' : D} (hd : d ∈ E.Qset m e) (hd' : d' ∈ E.Qset m e) :
    ∃ k : ℕ, (M.famNext (E.Qset m e))^[k] d = d' := by
  obtain ⟨i, hi, t, ht, rfl⟩ := mem_Qset.1 hd
  obtain ⟨i', hi', t', ht', rfl⟩ := mem_Qset.1 hd'
  obtain ⟨k1, hk1⟩ := reach_Q_last hτ hZ he hi ht
  set j := E.idx ((i : ℤ) - 1) with hj
  have hjl := E.idx_lt ((i : ℤ) - 1)
  set s := E.idx ((j : ℤ) - i') with hs
  obtain ⟨k2, hk2⟩ := reach_Q_start hτ hZ he hjl s
  have hjs : E.idx ((j : ℤ) - s) = i' := by
    rw [← E.idx_of_lt hi']
    apply E.idx_congr
    have := E.dvd_sub_idx ((j : ℤ) - i')
    rw [show (j : ℤ) - (s : ℤ) - (i' : ℤ) = ((j : ℤ) - i') - (E.idx ((j : ℤ) - i') : ℤ) by
      rw [hs]; ring]
    exact this
  rw [hjs] at hk2
  refine ⟨t' + k2 + k1, ?_⟩
  rw [Function.iterate_add_apply, Function.iterate_add_apply, hk1, hk2,
    famNext_Q_iter hτ hZ he hi' t' (by omega), zero_add]

theorem famCycles_Q : M.famCycles (E.Qset m e) = {E.Qset m e} := by
  have hne : (E.Qset m e).Nonempty := ⟨e 0 0, mem_Qset.2 ⟨0, by omega, 0, (he 0).pos, rfl⟩⟩
  have hcyc : ∀ d ∈ E.Qset m e, M.famCycle (E.Qset m e) d = E.Qset m e := by
    intro d hd
    ext d'
    rw [IsFamily.mem_famCycle]
    exact ⟨fun h => h.1, fun h => ⟨h, reach_Q hτ hZ he hd h⟩⟩
  unfold famCycles
  rw [Finset.image_congr (g := fun _ => E.Qset m e) (fun d hd => hcyc d hd)]
  exact Finset.image_const hne _

/-- 扇区里的 `Q` 的半边只有第 `i` 条路的第一条。 -/
lemma Q_sector_unique {i : ℕ} (hi : i < E.n + 1) {d : D}
    (hd : d ∈ E.S.sector (sIdx E.n i)) (hdQ : d ∈ E.Qset m e) : d = e i 0 := by
  obtain ⟨j, hj, t, ht, rfl⟩ := mem_Qset.1 hdQ
  have hv : M.vert (e j t) = E.sv i := VFCurve.mem_sector_vert hd
  obtain ⟨rfl, hdv⟩ := path_vert_S hτ hZ he ht hv
  have : j = i := E.eq_of_dvd_lt hj hi hdv
  rw [this]

/-- 扇区里没有半边的反向在 `Q` 中。 -/
lemma Q_sector_noα {k : ℤ} {d : D} (hd : d ∈ E.S.sector (sIdx E.n k)) :
    M.α d ∉ E.Qset m e := by
  intro hdQ
  obtain ⟨j, hj, t, ht, h'⟩ := mem_Qset.1 hdQ
  have hv : M.head (e j t) = E.sv k := by
    rw [h']; show M.vert (M.α (M.α d)) = _; rw [M.α_α']; exact VFCurve.mem_sector_vert hd
  have h1 := (path_head_S hτ hZ he ht hv).2
  have hm : M.α d ∈ E.Lay j := h' ▸ (he j).mem t ht
  have h2 := E.lay_sector hτ hZ hd (Or.inr hm)
  apply sl_not_dvd_one E.N_two
  have := dvd_sub h2 h1
  rwa [show (j : ℤ) - k - ((j : ℤ) - 1 - k) = 1 by ring] at this

theorem posCross_Q : PosCross E.S (E.Qset m e) := by
  intro i
  have hi : (i : ℕ) < E.n + 1 := i.isLt
  have hsi : sIdx E.n ((i : ℕ) : ℤ) = i := sl_sIdx_fin i
  have h0 : e ((i : ℕ) : ℤ) 0 ∈ E.S.sector i := by
    have := path_zero_sector hτ hZ he ((i : ℕ) : ℤ)
    rwa [hsi] at this
  have h0Q : e ((i : ℕ) : ℤ) 0 ∈ E.Qset m e := mem_Qset.2 ⟨i, hi, 0, (he _).pos, rfl⟩
  rw [Finset.sum_eq_single (e ((i : ℕ) : ℤ) 0)]
  · have hα : M.α (e ((i : ℕ) : ℤ) 0) ∉ E.Qset m e :=
      Q_sector_noα hτ hZ he (k := ((i : ℕ) : ℤ)) (by rw [hsi]; exact h0)
    simp [CMap.flow, h0Q, hα]
  · intro d hd hne
    have hd' : d ∈ E.S.sector (sIdx E.n ((i : ℕ) : ℤ)) := by rw [hsi]; exact hd
    have h1 : d ∉ E.Qset m e := fun h => hne (Q_sector_unique hτ hZ he hi hd' h)
    have h2 : M.α d ∉ E.Qset m e := Q_sector_noα hτ hZ he hd'
    simp [CMap.flow, h1, h2]
  · intro h; exact absurd h0 h

end Q

end SixData

end GNW.CMap.TorusCoords
