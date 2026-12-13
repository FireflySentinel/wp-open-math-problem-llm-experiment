module

public import GNW.TorusTightDefs

@[expose] public section

/-!
# 紧围线：顶点处的角高与 `g`（证明）

`GNW/TorusTightVertex.lean` 中八个定理的证明，名字加后缀 `_pf`。
-/

open Equiv Function

set_option linter.unusedSectionVars false

namespace GNW.CMap.TorusCoords.TightSetup

variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D} {τ : M.TorusCoords}
  (T : τ.TightSetup)

/-! ## 顶点处的流量 -/

private lemma tv_vert_pow (n : ℕ) (c : D) : M.vert ((M.σ ^ n) c) = M.vert c := by
  induction n with
  | zero => rw [pow_zero, Perm.one_apply]
  | succ n ih => rw [pow_succ', Perm.mul_apply, M.vert_σ, ih]

private lemma tv_r_ne {o : D} (ho : o ∈ T.A) : M.α (M.rowPrev T.A o) ≠ o := by
  intro h
  apply T.hA.α_not_mem _ (T.hA.rowPrev_mem ho)
  rw [h]; exact ho

private lemma tv_vert_r {o : D} (ho : o ∈ T.A) : M.vert (M.α (M.rowPrev T.A o)) = M.vert o :=
  T.hA.head_rowPrev ho

private lemma tv_flow_o {o : D} (ho : o ∈ T.A) : M.flow T.A o = 1 := by
  simp [CMap.flow, ho, T.hA.α_not_mem o ho]

private lemma tv_flow_r {o : D} (ho : o ∈ T.A) : M.flow T.A (M.α (M.rowPrev T.A o)) = -1 := by
  have hiA := T.hA.rowPrev_mem ho
  simp [CMap.flow, hiA, T.hA.α_not_mem _ hiA]

private lemma tv_flow_zero {o c : D} (ho : o ∈ T.A) (hc : M.vert c = M.vert o) (h1 : c ≠ o)
    (h2 : c ≠ M.α (M.rowPrev T.A o)) : M.flow T.A c = 0 := by
  have n1 : c ∉ T.A := fun h => h1 (T.hA.out_unique h ho hc)
  have n2 : M.α c ∉ T.A := by
    intro h
    apply h2
    have e : M.α c = M.rowPrev T.A o := T.hA.eq_rowPrev ho h (by
      show M.vert (M.α (M.α c)) = M.vert o
      rw [M.α_α']; exact hc)
    rw [← e, M.α_α']
  simp [CMap.flow, n1, n2]

/-! ## 顶点结构 -/

theorem vertex_struct_pf {o : D} (ho : o ∈ T.A) : ∃ m L : ℕ, 0 < m ∧ m < L ∧
    (M.σ ^ L) o = o ∧ (M.σ ^ m) o = M.α (M.rowPrev T.A o) ∧
    (∀ i j, i < L → j < L → (M.σ ^ i) o = (M.σ ^ j) o → i = j) ∧
    (∀ c, M.vert c = M.vert o → ∃ j < L, (M.σ ^ j) o = c) ∧
    (∀ j, j < L → ∀ z, T.H ((M.σ ^ j) o, z) = if j < m then T.lev o z + 1 else T.lev o z) := by
  classical
  have hex : ∃ n, 0 < n ∧ (M.σ ^ n) o = o :=
    ⟨orderOf M.σ, orderOf_pos M.σ, by rw [pow_orderOf_eq_one, Perm.one_apply]⟩
  obtain ⟨L, hL, hLmin⟩ : ∃ L, (0 < L ∧ (M.σ ^ L) o = o) ∧
      ∀ n, 0 < n → n < L → (M.σ ^ n) o ≠ o :=
    ⟨Nat.find hex, Nat.find_spec hex, fun n hn hnL h => Nat.find_min hex hnL ⟨hn, h⟩⟩
  -- 两两不同
  have hinj : ∀ i j, i < L → j < L → (M.σ ^ i) o = (M.σ ^ j) o → i = j := by
    have aux : ∀ i j, i < j → j < L → (M.σ ^ i) o = (M.σ ^ j) o → False := by
      intro i j hij hj h
      apply hLmin (j - i) (by omega) (by omega)
      apply (M.σ ^ i).injective
      rw [← Perm.mul_apply, ← pow_add, show i + (j - i) = j by omega, h]
    intro i j hi hj h
    rcases lt_trichotomy i j with hij | hij | hij
    · exact (aux i j hij hj h).elim
    · exact hij
    · exact (aux j i hij hi h.symm).elim
  -- 取遍
  have hpow : ∀ k, (M.σ ^ (L * k)) o = o := by
    intro k
    induction k with
    | zero => rw [Nat.mul_zero, pow_zero, Perm.one_apply]
    | succ k ih => rw [show L * (k + 1) = L * k + L by ring, pow_add, Perm.mul_apply, hL.2, ih]
  have hcov : ∀ c, M.vert c = M.vert o → ∃ j < L, (M.σ ^ j) o = c := by
    intro c hc
    obtain ⟨n, hn⟩ := ((M.vert_eq_iff o c).1 hc.symm).exists_nat_pow_eq
    refine ⟨n % L, Nat.mod_lt _ hL.1, ?_⟩
    rw [← hn]
    conv_rhs => rw [← Nat.mod_add_div n L]
    rw [pow_add, Perm.mul_apply, hpow]
  -- m
  obtain ⟨m, hmL, hm⟩ := hcov _ (tv_vert_r T ho)
  have hm0 : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · exfalso
      apply tv_r_ne T ho
      rw [← hm, h, pow_zero, Perm.one_apply]
    · exact h
  -- 角高
  have hH0 : ∀ z, T.H (o, z) = T.lev o z + 1 := by
    intro z
    have e := T.H_σ (M.σ.symm o) z
    rw [Equiv.apply_symm_apply, tv_flow_o T ho] at e
    exact e
  have hH : ∀ j, j < L → ∀ z, T.H ((M.σ ^ j) o, z) =
      if j < m then T.lev o z + 1 else T.lev o z := by
    intro j
    induction j with
    | zero =>
      intro _ z
      rw [if_pos hm0, pow_zero, Perm.one_apply, hH0]
    | succ j ih =>
      intro hj z
      have e : T.H ((M.σ ^ (j + 1)) o, z) =
          T.H ((M.σ ^ j) o, z) + M.flow T.A ((M.σ ^ (j + 1)) o) := by
        rw [pow_succ', Perm.mul_apply]; exact T.H_σ _ z
      rw [e, ih (by omega) z]
      have hne : (M.σ ^ (j + 1)) o ≠ o := hLmin (j + 1) (by omega) hj
      by_cases hjm : j + 1 = m
      · have hr : (M.σ ^ (j + 1)) o = M.α (M.rowPrev T.A o) := by rw [hjm, hm]
        rw [hr, tv_flow_r T ho, if_pos (by omega : j < m), if_neg (by omega : ¬ (j + 1 < m))]
        ring
      · have hnr : (M.σ ^ (j + 1)) o ≠ M.α (M.rowPrev T.A o) := by
          intro h
          apply hjm
          rw [← hm] at h
          exact hinj _ _ hj hmL h
        rw [tv_flow_zero T ho (tv_vert_pow _ _) hne hnr, add_zero]
        by_cases h1 : j + 1 < m
        · rw [if_pos (by omega : j < m), if_pos h1]
        · rw [if_neg (by omega : ¬ j < m), if_neg h1]
  exact ⟨m, L, hm0, hmL, hL.2, hm, hinj, hcov, hH⟩

/-! ## 同一顶点的两个角 -/

theorem H_step_pf {c c' : D} (h : M.vert c = M.vert c') (z : ℤ × ℤ) :
    T.H (c', z) ≤ T.H (c, z) + 1 ∧
    (T.H (c', z) = T.H (c, z) + 1 → ∃ o ∈ T.A, M.vert o = M.vert c ∧ T.H (c, z) = T.lev o z) := by
  by_cases hex : ∃ o ∈ T.A, M.vert o = M.vert c
  · obtain ⟨o, ho, hoc⟩ := hex
    obtain ⟨m, L, -, -, -, -, -, hcov, hH⟩ := T.vertex_struct_pf ho
    have key : ∀ d, M.vert d = M.vert o →
        T.H (d, z) = T.lev o z ∨ T.H (d, z) = T.lev o z + 1 := by
      intro d hd
      obtain ⟨j, hj, rfl⟩ := hcov d hd
      rw [hH j hj z]
      split_ifs
      · exact Or.inr rfl
      · exact Or.inl rfl
    have k1 := key c hoc.symm
    have k2 := key c' (h.symm.trans hoc.symm)
    refine ⟨by omega, fun he => ⟨o, ho, hoc, by omega⟩⟩
  · push_neg at hex
    have hflow : ∀ e, M.vert e = M.vert c → M.flow T.A e = 0 := by
      intro e he
      have n1 : e ∉ T.A := fun h' => hex e h' he
      have n2 : M.α e ∉ T.A := by
        intro h'
        obtain ⟨d, hd, hdv⟩ := (T.hA.exists_head_iff (M.vert c)).1 ⟨M.α e, h', by
          show M.vert (M.α (M.α e)) = M.vert c
          rw [M.α_α']; exact he⟩
        exact hex d hd hdv
      simp [CMap.flow, n1, n2]
    have hconst : ∀ n : ℕ, T.H ((M.σ ^ n) c, z) = T.H (c, z) := by
      intro n
      induction n with
      | zero => rw [pow_zero, Perm.one_apply]
      | succ n ih =>
        rw [pow_succ', Perm.mul_apply, T.H_σ, ih,
          hflow (M.σ ((M.σ ^ n) c)) (by rw [M.vert_σ, tv_vert_pow]), add_zero]
    obtain ⟨n, hn⟩ := ((M.vert_eq_iff c c').1 h).exists_nat_pow_eq
    rw [← hn, hconst n]
    exact ⟨by omega, fun h' => by exfalso; omega⟩

/-! ## 行上层号不变 -/

theorem lev_rowNext_pf {o : D} (ho : o ∈ T.A) (z : ℤ × ℤ) :
    T.lev (M.rowNext T.A o) (z + τ.ω o) = T.lev o z := by
  have ho'' := T.hA.rowNext_mem ho
  obtain ⟨m, L, -, hmL, -, hm, -, -, hH⟩ := T.vertex_struct_pf ho''
  rw [T.hA.rowPrev_rowNext ho] at hm
  have h1 := hH m hmL (z + τ.ω o)
  rw [if_neg (lt_irrefl m), hm] at h1
  rw [← h1]
  show T.H (M.α o, z + τ.ω o) = T.H (M.σ.symm o, z)
  apply T.H_face
  · rw [Equiv.apply_symm_apply]
    exact M.face_φ o
  · rw [Equiv.apply_symm_apply]
    have hg : T.G (M.σ (M.α o)) = T.G o + τ.ω o := T.hG o
    rw [hg]
    abel

/-! ## `g` -/

theorem not_g_of_hi_pf {q : D × ℤ × ℤ} (h : T.hi q ≤ 0) : ¬ T.g q := by
  unfold g
  rintro (h1 | h1)
  · linarith [T.lo_le_hi q]
  · linarith [T.lo_le_hi_α' q]

theorem g_of_lo_pf {q : D × ℤ × ℤ} (h : 0 < T.lo q) : T.g q := Or.inl h

theorem g_α_pf (q : D × ℤ × ℤ) : T.g (τ.cover.α q) ↔ T.g q := by
  unfold g
  rw [τ.cover.α_α]
  exact Or.comm

theorem g_out_pf {o : D} {z : ℤ × ℤ} (hx : T.IsX o z) : T.g (o, z) := by
  obtain ⟨ho, -, hhi⟩ := hx
  have e : T.lo (M.α o, z + τ.ω o) = T.P (Sum.inl o) + det z T.Y := by
    show T.P (M.vIn T.A (M.head o)) +
        det (z + τ.ω o - M.nodeVolt τ.ω (M.vIn T.A (M.head o))) T.Y = _
    rw [T.hA.vIn_head ho]
    show T.P (Sum.inl o) + det (z + τ.ω o - τ.ω o) T.Y = _
    rw [add_sub_cancel_right]
  refine Or.inr ?_
  show 0 < T.lo (M.α o, z + τ.ω o)
  rw [e, ← T.hi_of_mem ho]
  exact hhi

theorem not_g_in_pf {o : D} {z : ℤ × ℤ} (hx : T.IsX o z) : ¬ T.g (M.α (M.rowPrev T.A o), z) := by
  obtain ⟨ho, hlo, -⟩ := hx
  have hiA := T.hA.rowPrev_mem ho
  have e1 : T.lo (M.α (M.rowPrev T.A o), z) = T.lo (o, z) :=
    T.lo_of_vert (tv_vert_r T ho) z
  have e2 : τ.cover.α (M.α (M.rowPrev T.A o), z) =
      (M.rowPrev T.A o, z - τ.ω (M.rowPrev T.A o)) := by
    simp only [cover_α_apply, CMap.α_α', τ.ω_α, sub_eq_add_neg]
  have h2 := T.lo_le_hi (M.rowPrev T.A o, z - τ.ω (M.rowPrev T.A o))
  rw [T.hi_of_mem hiA] at h2
  have hlo' := hlo
  rw [T.lo_of_mem ho] at hlo'
  unfold g
  rw [e1, e2]
  rintro (h | h) <;> linarith

end GNW.CMap.TorusCoords.TightSetup
