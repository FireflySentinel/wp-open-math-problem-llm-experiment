module

public import GNW.TorusTightLift

@[expose] public section

/-!
# 紧围线：每层恰有一个分界点（证明）

`existsUnique_X_pf`：与 `GNW/TorusTightRows.lean` 的 `existsUnique_X` 陈述相同。

* `rowNext` 在 `A` 上可逆，`A` 中每个半边是 `rowNext` 的周期点；最小周期 `L` 上 `ω` 之和为 `p`。
* 普覆行的一步 `rowsPf_nx (o, z) = (rowNext o, z + ω o)`；走 `L` 步是平移 `p`；沿行层号不变、
  `lo (nx q) = hi q`，所以 `hi` 沿行不减。
* 圈的个数 `k`：`cls A = k • p`；层号模 `k` 在同一圈上不变，每个余数都取到，所以不同的圈余数不同；
  同层的两个 `A` 点在同一条普覆行上。
-/

open Equiv Function

set_option linter.unusedSectionVars false

namespace GNW.CMap.TorusCoords.TightSetup

variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D} {τ : M.TorusCoords}
  (T : τ.TightSetup)

/-! ## `rowNext` 的周期 -/

lemma rowsPf_iter_mem {d : D} (hd : d ∈ T.A) (j : ℕ) : (M.rowNext T.A)^[j] d ∈ T.A := by
  induction j with
  | zero => simpa using hd
  | succ j ih => rw [Function.iterate_succ_apply']; exact T.hA.rowNext_mem ih

lemma rowsPf_periodic {d : D} (hd : d ∈ T.A) : d ∈ periodicPts (M.rowNext T.A) := by
  let σA : Equiv.Perm {x // x ∈ T.A} :=
    { toFun := fun x => ⟨M.rowNext T.A x, T.hA.rowNext_mem x.2⟩
      invFun := fun x => ⟨M.rowPrev T.A x, T.hA.rowPrev_mem x.2⟩
      left_inv := fun x => Subtype.ext (T.hA.rowPrev_rowNext x.2)
      right_inv := fun x => Subtype.ext (T.hA.rowNext_rowPrev x.2) }
  have hpow : ∀ n : ℕ, ∀ x : {x // x ∈ T.A}, ((σA ^ n) x : D) = (M.rowNext T.A)^[n] x := by
    intro n
    induction n with
    | zero => intro x; rfl
    | succ n ih =>
      intro x
      rw [pow_succ', Equiv.Perm.mul_apply, Function.iterate_succ_apply', ← ih]
      rfl
  refine ⟨orderOf σA, orderOf_pos σA, ?_⟩
  have h := hpow (orderOf σA) ⟨d, hd⟩
  rw [pow_orderOf_eq_one] at h
  exact h.symm

lemma rowsPf_L_pos {d : D} (hd : d ∈ T.A) : 0 < minimalPeriod (M.rowNext T.A) d :=
  minimalPeriod_pos_of_mem_periodicPts (T.rowsPf_periodic hd)

lemma rowsPf_iter_eq_of_mod (d : D) {m n : ℕ}
    (h : m % minimalPeriod (M.rowNext T.A) d = n % minimalPeriod (M.rowNext T.A) d) :
    (M.rowNext T.A)^[m] d = (M.rowNext T.A)^[n] d := by
  rw [← iterate_mod_minimalPeriod_eq (n := m), h, iterate_mod_minimalPeriod_eq]

lemma rowsPf_mem_orb {d e : D} :
    e ∈ M.orb T.A d ↔ e ∈ T.A ∧ ∃ k : ℕ, (M.rowNext T.A)^[k] d = e := by
  classical
  simp only [orb, Finset.mem_filter]

lemma rowsPf_self_mem {d : D} (hd : d ∈ T.A) : d ∈ M.orb T.A d :=
  T.rowsPf_mem_orb.2 ⟨hd, 0, rfl⟩

lemma rowsPf_orb_eq {d : D} (hd : d ∈ T.A) :
    M.orb T.A d = (Finset.range (minimalPeriod (M.rowNext T.A) d)).image
      (fun j => (M.rowNext T.A)^[j] d) := by
  ext e
  rw [T.rowsPf_mem_orb, Finset.mem_image]
  constructor
  · rintro ⟨_, k, rfl⟩
    exact ⟨k % _, Finset.mem_range.2 (Nat.mod_lt _ (T.rowsPf_L_pos hd)),
      iterate_mod_minimalPeriod_eq⟩
  · rintro ⟨j, _, rfl⟩
    exact ⟨T.rowsPf_iter_mem hd j, j, rfl⟩

lemma rowsPf_sum_period {d : D} (hd : d ∈ T.A) :
    ∑ j ∈ Finset.range (minimalPeriod (M.rowNext T.A) d), τ.ω ((M.rowNext T.A)^[j] d) = T.p := by
  rw [← T.hcyc d hd, T.rowsPf_orb_eq hd, Finset.sum_image]
  intro i hi j hj hij
  exact iterate_injOn_Iio_minimalPeriod (by simpa using hi) (by simpa using hj) hij

/-- 同一个圈。 -/
lemma rowsPf_orb_eq_of_mem {c x : D} (hc : c ∈ T.A) (hx : x ∈ M.orb T.A c) :
    M.orb T.A x = M.orb T.A c := by
  rw [T.rowsPf_mem_orb] at hx
  obtain ⟨_, k, hk⟩ := hx
  ext e
  rw [T.rowsPf_mem_orb, T.rowsPf_mem_orb]
  constructor
  · rintro ⟨he, m, rfl⟩
    exact ⟨he, m + k, by rw [Function.iterate_add_apply, hk]⟩
  · rintro ⟨he, m, rfl⟩
    refine ⟨he, m + (k + 1) * minimalPeriod (M.rowNext T.A) c - k, ?_⟩
    have hL := T.rowsPf_L_pos hc
    rw [← hk, ← Function.iterate_add_apply]
    apply T.rowsPf_iter_eq_of_mod
    have e1 : m + (k + 1) * minimalPeriod (M.rowNext T.A) c - k + k =
        m + (k + 1) * minimalPeriod (M.rowNext T.A) c := by
      have : k + 1 ≤ (k + 1) * minimalPeriod (M.rowNext T.A) c :=
        Nat.le_mul_of_pos_right _ hL
      omega
    rw [e1, Nat.add_mul_mod_self_right]

/-! ## 普覆行上的一步 -/

/-- 普覆行上走一步。 -/
noncomputable def rowsPf_nx (q : D × ℤ × ℤ) : D × ℤ × ℤ := (M.rowNext T.A q.1, q.2 + τ.ω q.1)

/-- 沿行走 `j` 步的位移。 -/
noncomputable def rowsPf_S (o : D) (j : ℕ) : ℤ × ℤ :=
  ∑ i ∈ Finset.range j, τ.ω ((M.rowNext T.A)^[i] o)

lemma rowsPf_nx_iter (j : ℕ) (q : D × ℤ × ℤ) :
    T.rowsPf_nx^[j] q = ((M.rowNext T.A)^[j] q.1, q.2 + T.rowsPf_S q.1 j) := by
  induction j with
  | zero => simp [rowsPf_S]
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih]
    simp only [rowsPf_nx, rowsPf_S, Function.iterate_succ_apply', Finset.sum_range_succ, add_assoc]

lemma rowsPf_nx_iter_mem {q : D × ℤ × ℤ} (hq : q.1 ∈ T.A) (j : ℕ) :
    (T.rowsPf_nx^[j] q).1 ∈ T.A := by
  rw [rowsPf_nx_iter]
  exact T.rowsPf_iter_mem hq j

lemma rowsPf_nx_period {o : D} (ho : o ∈ T.A) (z : ℤ × ℤ) :
    T.rowsPf_nx^[minimalPeriod (M.rowNext T.A) o] (o, z) = (o, z + T.p) := by
  rw [rowsPf_nx_iter]
  simp only [rowsPf_S]
  rw [iterate_minimalPeriod, T.rowsPf_sum_period ho]

lemma rowsPf_nx_period_mul {o : D} (ho : o ∈ T.A) (c : ℕ) (z : ℤ × ℤ) :
    T.rowsPf_nx^[c * minimalPeriod (M.rowNext T.A) o] (o, z) = (o, z + (c : ℤ) • T.p) := by
  induction c generalizing z with
  | zero => simp
  | succ c ih =>
    rw [Nat.succ_mul, Function.iterate_add_apply, T.rowsPf_nx_period ho, ih]
    congr 1
    push_cast
    rw [add_smul, one_smul]
    abel

lemma rowsPf_lev_iter {q : D × ℤ × ℤ} (hq : q.1 ∈ T.A) (j : ℕ) :
    T.lev (T.rowsPf_nx^[j] q).1 (T.rowsPf_nx^[j] q).2 = T.lev q.1 q.2 := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    exact (T.lev_rowNext (T.rowsPf_nx_iter_mem hq j) _).trans ih

lemma rowsPf_lo_nx {q : D × ℤ × ℤ} (hq : q.1 ∈ T.A) : T.lo (T.rowsPf_nx q) = T.hi q := by
  obtain ⟨o, z⟩ := q
  simp only [rowsPf_nx]
  rw [T.lo_of_mem (T.hA.rowNext_mem hq), T.hA.rowPrev_rowNext hq, T.hi_of_mem hq,
    add_sub_cancel_right]

lemma rowsPf_hi_mono {q : D × ℤ × ℤ} (hq : q.1 ∈ T.A) (j : ℕ) :
    T.hi q ≤ T.hi (T.rowsPf_nx^[j] q) := by
  induction j with
  | zero => exact le_rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    calc T.hi q ≤ T.hi (T.rowsPf_nx^[j] q) := ih
      _ = T.lo (T.rowsPf_nx (T.rowsPf_nx^[j] q)) := (T.rowsPf_lo_nx (T.rowsPf_nx_iter_mem hq j)).symm
      _ ≤ _ := T.lo_le_hi _

lemma rowsPf_lo_ge {q : D × ℤ × ℤ} (hq : q.1 ∈ T.A) {m : ℕ} (hm : 1 ≤ m) :
    T.hi q ≤ T.lo (T.rowsPf_nx^[m] q) := by
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  rw [Function.iterate_succ_apply', T.rowsPf_lo_nx (T.rowsPf_nx_iter_mem hq m')]
  exact T.rowsPf_hi_mono hq m'

/-- 同一条行上的两个分界点相同。 -/
lemma rowsPf_eq_of_common {q₀ : D × ℤ × ℤ} (h₀ : q₀.1 ∈ T.A) {a b : ℕ}
    (h₁ : T.IsX (T.rowsPf_nx^[a] q₀).1 (T.rowsPf_nx^[a] q₀).2)
    (h₂ : T.IsX (T.rowsPf_nx^[b] q₀).1 (T.rowsPf_nx^[b] q₀).2) :
    T.rowsPf_nx^[a] q₀ = T.rowsPf_nx^[b] q₀ := by
  wlog hab : a ≤ b generalizing a b with H
  · exact (H h₂ h₁ (by omega)).symm
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hab
  rcases Nat.eq_zero_or_pos c with rfl | hc
  · rfl
  · exfalso
    have hge := T.rowsPf_lo_ge (T.rowsPf_nx_iter_mem h₀ a) (m := c) hc
    rw [← Function.iterate_add_apply, add_comm c a] at hge
    have hx1 : 0 < T.hi (T.rowsPf_nx^[a] q₀) := h₁.2.2
    have hx2 : T.lo (T.rowsPf_nx^[a + c] q₀) ≤ 0 := h₂.2.1
    omega

/-! ## 圈的个数与层号的余数 -/

/-- 圈的个数。 -/
noncomputable def rowsPf_k : ℕ := (T.A.image (M.orb T.A)).card

lemma rowsPf_filter_orb {c : D} (hc : c ∈ T.A) :
    T.A.filter (fun x => M.orb T.A x = M.orb T.A c) = M.orb T.A c := by
  ext x
  rw [Finset.mem_filter]
  constructor
  · rintro ⟨hx, h⟩
    rw [← h]
    exact T.rowsPf_self_mem hx
  · intro hx
    exact ⟨(T.rowsPf_mem_orb.1 hx).1, T.rowsPf_orb_eq_of_mem hc hx⟩

lemma rowsPf_cls : τ.cls T.A = T.rowsPf_k • T.p := by
  unfold rowsPf_k TorusCoords.cls
  rw [← Finset.sum_const]
  symm
  apply Finset.sum_image'
  intro c hc
  rw [T.rowsPf_filter_orb hc, T.hcyc c hc]

lemma rowsPf_det_smul (c : ℤ) (x y : ℤ × ℤ) : det (c • x) y = c * det x y := by
  simp only [det, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring

lemma rowsPf_det_cls (w : ℤ × ℤ) : det (τ.cls T.A) w = (T.rowsPf_k : ℤ) * det T.p w := by
  rw [T.rowsPf_cls, ← natCast_zsmul, rowsPf_det_smul]

lemma rowsPf_k_pos : 0 < (T.rowsPf_k : ℤ) := by
  have h := T.hN
  rw [rowsPf_det_cls] at h
  have := T.hpY
  rcases Nat.eq_zero_or_pos T.rowsPf_k with h0 | h0
  · rw [h0] at h
    simp at h
  · exact_mod_cast h0

/-- 层号模圈数的余数。 -/
noncomputable def rowsPf_res (o : D) : ℤ := T.lev o 0 % (T.rowsPf_k : ℤ)

lemma rowsPf_lev_mod (o : D) (z : ℤ × ℤ) : T.lev o z % (T.rowsPf_k : ℤ) = T.rowsPf_res o := by
  have h := T.lev_shift o 0 z
  rw [zero_add, rowsPf_det_cls] at h
  rw [h, rowsPf_res, Int.add_mul_emod_self_left]

lemma rowsPf_res_rowNext {o : D} (ho : o ∈ T.A) :
    T.rowsPf_res (M.rowNext T.A o) = T.rowsPf_res o := by
  rw [← T.rowsPf_lev_mod (M.rowNext T.A o) (0 + τ.ω o), T.lev_rowNext ho, rowsPf_lev_mod]

lemma rowsPf_res_iter {o : D} (ho : o ∈ T.A) (j : ℕ) :
    T.rowsPf_res ((M.rowNext T.A)^[j] o) = T.rowsPf_res o := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply', T.rowsPf_res_rowNext (T.rowsPf_iter_mem ho j), ih]

lemma rowsPf_res_orb {o e : D} (ho : o ∈ T.A) (he : e ∈ M.orb T.A o) :
    T.rowsPf_res e = T.rowsPf_res o := by
  obtain ⟨_, k, rfl⟩ := T.rowsPf_mem_orb.1 he
  exact T.rowsPf_res_iter ho k

/-- 圈的余数。 -/
noncomputable def rowsPf_lab (C : Finset D) : ℤ :=
  open Classical in
  if h : ∃ d ∈ T.A, M.orb T.A d = C then T.rowsPf_res (Classical.choose h) else 0

lemma rowsPf_lab_orb {d : D} (hd : d ∈ T.A) : T.rowsPf_lab (M.orb T.A d) = T.rowsPf_res d := by
  have h : ∃ d' ∈ T.A, M.orb T.A d' = M.orb T.A d := ⟨d, hd, rfl⟩
  unfold rowsPf_lab
  rw [dif_pos h]
  obtain ⟨hc, hco⟩ := Classical.choose_spec h
  generalize Classical.choose h = c at hc hco ⊢
  have hmem : c ∈ M.orb T.A d := by
    rw [← hco]
    exact T.rowsPf_self_mem hc
  exact T.rowsPf_res_orb hd hmem

lemma rowsPf_injOn : Set.InjOn T.rowsPf_lab (T.A.image (M.orb T.A) : Set (Finset D)) := by
  apply Finset.card_image_iff.mp
  apply le_antisymm Finset.card_image_le
  have hsub : Finset.Ico (0 : ℤ) T.rowsPf_k ⊆ (T.A.image (M.orb T.A)).image T.rowsPf_lab := by
    intro r hr
    rw [Finset.mem_Ico] at hr
    obtain ⟨o, ho, z, hz⟩ := T.exists_lev r
    rw [Finset.mem_image]
    refine ⟨M.orb T.A o, Finset.mem_image_of_mem _ ho, ?_⟩
    rw [T.rowsPf_lab_orb ho, ← T.rowsPf_lev_mod o z, hz, Int.emod_eq_of_lt hr.1 hr.2]
  have h := Finset.card_le_card hsub
  rw [Int.card_Ico, sub_zero, Int.toNat_natCast] at h
  exact h

/-- 同层的两个 `A` 点在同一个圈上。 -/
lemma rowsPf_same_orb {o₁ o₂ : D} (h₁ : o₁ ∈ T.A) (h₂ : o₂ ∈ T.A) {z₁ z₂ : ℤ × ℤ}
    (h : T.lev o₁ z₁ = T.lev o₂ z₂) : ∃ j, (M.rowNext T.A)^[j] o₁ = o₂ := by
  have hres : T.rowsPf_res o₁ = T.rowsPf_res o₂ := by
    rw [← T.rowsPf_lev_mod o₁ z₁, ← T.rowsPf_lev_mod o₂ z₂, h]
  have hlab : T.rowsPf_lab (M.orb T.A o₁) = T.rowsPf_lab (M.orb T.A o₂) := by
    rw [T.rowsPf_lab_orb h₁, T.rowsPf_lab_orb h₂, hres]
  have horb := T.rowsPf_injOn (Finset.mem_coe.2 (Finset.mem_image_of_mem _ h₁))
    (Finset.mem_coe.2 (Finset.mem_image_of_mem _ h₂)) hlab
  have hmem : o₂ ∈ M.orb T.A o₁ := by
    rw [horb]
    exact T.rowsPf_self_mem h₂
  exact (T.rowsPf_mem_orb.1 hmem).2

/-! ## 唯一与存在 -/

lemma rowsPf_unique {o₁ o₂ : D} {z₁ z₂ : ℤ × ℤ} (h₁ : T.IsX o₁ z₁) (h₂ : T.IsX o₂ z₂)
    (hl : T.lev o₁ z₁ = T.lev o₂ z₂) : (o₁, z₁) = (o₂, z₂) := by
  have ho₁ : o₁ ∈ T.A := h₁.1
  have ho₂ : o₂ ∈ T.A := h₂.1
  obtain ⟨j, hj⟩ := T.rowsPf_same_orb ho₁ ho₂ hl
  have hiter : T.rowsPf_nx^[j] (o₁, z₁) = (o₂, z₁ + T.rowsPf_S o₁ j) := by
    rw [rowsPf_nx_iter, hj]
  have hlev : T.lev o₂ (z₁ + T.rowsPf_S o₁ j) = T.lev o₁ z₁ := by
    have h := T.rowsPf_lev_iter (q := (o₁, z₁)) ho₁ j
    rw [hiter] at h
    exact h
  have hw : det T.p (z₂ - (z₁ + T.rowsPf_S o₁ j)) = 0 := by
    have h := T.lev_shift o₂ (z₁ + T.rowsPf_S o₁ j) (z₂ - (z₁ + T.rowsPf_S o₁ j))
    rw [add_sub_cancel, rowsPf_det_cls, hlev, hl] at h
    have hk := T.rowsPf_k_pos
    have h0 : (T.rowsPf_k : ℤ) * det T.p (z₂ - (z₁ + T.rowsPf_S o₁ j)) = 0 := by linarith
    rcases mul_eq_zero.1 h0 with h' | h'
    · omega
    · exact h'
  obtain ⟨s, hs⟩ := Lattice.eq_smul_of_det_eq_zero T.hp (V := z₂ - (z₁ + T.rowsPf_S o₁ j)) (by
    simp only [det] at hw
    simp only [Lattice.det]
    linarith)
  obtain ⟨a, b, hab⟩ : ∃ a b : ℕ, s = a - b := ⟨s.toNat, (-s).toNat, (Int.toNat_sub_toNat_neg s).symm⟩
  have e1 : T.rowsPf_nx^[b * minimalPeriod (M.rowNext T.A) o₁] (o₁, z₁ - (b : ℤ) • T.p) =
      (o₁, z₁) := by
    rw [T.rowsPf_nx_period_mul ho₁, sub_add_cancel]
  have e2 : T.rowsPf_nx^[j + a * minimalPeriod (M.rowNext T.A) o₁] (o₁, z₁ - (b : ℤ) • T.p) =
      (o₂, z₂) := by
    rw [Function.iterate_add_apply, T.rowsPf_nx_period_mul ho₁, rowsPf_nx_iter]
    simp only
    rw [hj]
    congr 1
    have hz : z₂ = (z₂ - (z₁ + T.rowsPf_S o₁ j)) + (z₁ + T.rowsPf_S o₁ j) := by abel
    rw [hz, hs, hab, sub_smul]
    abel
  rw [← e1, ← e2]
  exact T.rowsPf_eq_of_common ho₁ (by rw [e1]; exact h₁) (by rw [e2]; exact h₂)

lemma rowsPf_exists (v : ℤ) : ∃ q : D × ℤ × ℤ, T.IsX q.1 q.2 ∧ T.lev q.1 q.2 = v := by
  obtain ⟨o, ho, z, hz⟩ := T.exists_lev v
  have hpY := T.hpY
  have hhi0 : T.hi (o, z - ((T.hi (o, z)).toNat : ℤ) • T.p) ≤ 0 := by
    rw [sub_eq_add_neg, T.hi_shift, det_neg_left, rowsPf_det_smul]
    have h3 : T.hi (o, z) ≤ ((T.hi (o, z)).toNat : ℤ) := Int.self_le_toNat _
    have h4 : (0 : ℤ) ≤ ((T.hi (o, z)).toNat : ℤ) := Int.natCast_nonneg _
    nlinarith
  have hlev0 : T.lev o (z - ((T.hi (o, z)).toNat : ℤ) • T.p) = v := by
    have hd : det T.p (-(((T.hi (o, z)).toNat : ℤ) • T.p)) = 0 := by
      simp only [det, Prod.fst_neg, Prod.snd_neg, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      ring
    rw [sub_eq_add_neg, T.lev_shift, rowsPf_det_cls, hz, hd, mul_zero, add_zero]
  have hq0 : (o, z - ((T.hi (o, z)).toNat : ℤ) • T.p).1 ∈ T.A := ho
  have hex : ∃ j, 0 < T.hi (T.rowsPf_nx^[j] (o, z - ((T.hi (o, z)).toNat : ℤ) • T.p)) := by
    refine ⟨(1 - T.hi (o, z - ((T.hi (o, z)).toNat : ℤ) • T.p)).toNat *
      minimalPeriod (M.rowNext T.A) o, ?_⟩
    rw [T.rowsPf_nx_period_mul ho, T.hi_shift, rowsPf_det_smul]
    have h3 : 1 - T.hi (o, z - ((T.hi (o, z)).toNat : ℤ) • T.p) ≤
        ((1 - T.hi (o, z - ((T.hi (o, z)).toNat : ℤ) • T.p)).toNat : ℤ) := Int.self_le_toNat _
    have h4 : (0 : ℤ) ≤ ((1 - T.hi (o, z - ((T.hi (o, z)).toNat : ℤ) • T.p)).toNat : ℤ) :=
      Int.natCast_nonneg _
    nlinarith
  obtain ⟨j₀, hj₀, hmin⟩ : ∃ j₀, 0 < T.hi (T.rowsPf_nx^[j₀] (o, z - ((T.hi (o, z)).toNat : ℤ) • T.p)) ∧
      ∀ m < j₀, ¬ 0 < T.hi (T.rowsPf_nx^[m] (o, z - ((T.hi (o, z)).toNat : ℤ) • T.p)) :=
    ⟨Nat.find hex, Nat.find_spec hex, fun m hm => Nat.find_min hex hm⟩
  have hj₀ne : j₀ ≠ 0 := by
    rintro rfl
    exact absurd hhi0 (not_le.2 hj₀)
  obtain ⟨j, rfl⟩ : ∃ j, j₀ = j + 1 := ⟨j₀ - 1, by omega⟩
  refine ⟨T.rowsPf_nx^[j + 1] (o, z - ((T.hi (o, z)).toNat : ℤ) • T.p),
    ⟨T.rowsPf_nx_iter_mem hq0 (j + 1), ?_, hj₀⟩, ?_⟩
  · show T.lo (T.rowsPf_nx^[j + 1] (o, z - ((T.hi (o, z)).toNat : ℤ) • T.p)) ≤ 0
    rw [Function.iterate_succ_apply', T.rowsPf_lo_nx (T.rowsPf_nx_iter_mem hq0 j)]
    exact not_lt.1 (hmin j (by omega))
  · rw [T.rowsPf_lev_iter hq0 (j + 1)]
    exact hlev0

/-- 每层恰有一个分界点。 -/
theorem existsUnique_X_pf (v : ℤ) : ∃! q : D × ℤ × ℤ, T.IsX q.1 q.2 ∧ T.lev q.1 q.2 = v := by
  obtain ⟨q, hq⟩ := T.rowsPf_exists v
  exact ⟨q, hq, fun q' hq' => T.rowsPf_unique hq'.1 hq.1 (hq'.2.trans hq.2.symm)⟩

end GNW.CMap.TorusCoords.TightSetup
