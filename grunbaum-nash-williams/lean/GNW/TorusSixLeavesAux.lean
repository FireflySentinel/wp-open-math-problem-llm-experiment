module

public import GNW.DiscBasic

@[expose] public section

/-!
# 第 6 节数叶的辅助引理（纯组合）

位置 `t` 的端点是 `j₀ + t·dir`。先在位置上读出各段符号，得到符号改变只发生在四处；
再按这四处把叶分成三组，每组至多一个叶。
-/

open Equiv Function Fin.NatCast

namespace GNW.CMap

/-- 各位置的符号与所在的段。 -/
theorem layout_sign_class (nK m p nR : ℕ) (s : ℕ → ℤ) (hpm : p < m)
    (hi_up : ∀ t : ℕ, t ≤ p → s t = 1)
    (hi_down : ∀ t : ℕ, p < t → t ≤ m → s t = -1)
    (sR : ∀ t : ℕ, m < t → t ≤ m + nR → s t = -1)
    (lo_last : s (m + 1 + nR) = 1 ∨ s (m + 1 + nR) = 0)
    (lo_up : ∀ t : ℕ, 0 < t → t < m - p → s (m + 1 + nR + t) = 1)
    (lo_down : ∀ t : ℕ, m - p ≤ t → t < m → s (m + 1 + nR + t) = -1)
    (lo_first : s (2 * m + 1 + nR) = -1 ∨ s (2 * m + 1 + nR) = 0)
    (sL : ∀ t : ℕ, 2 * m + 1 + nR < t → t < nK → s t = 1) (t : ℕ) (ht : t < nK) :
    (s t = 1 ∧ (t ≤ p ∨ (m + 1 + nR ≤ t ∧ t ≤ 2 * m + nR - p) ∨ 2 * m + 1 + nR < t)) ∨
    (s t = -1 ∧ ((p < t ∧ t ≤ m + nR) ∨ (2 * m + nR - p < t ∧ t ≤ 2 * m + 1 + nR))) ∨
    (s t = 0 ∧ (t = m + 1 + nR ∨ t = 2 * m + 1 + nR)) := by
  by_cases h1 : t ≤ p
  · exact Or.inl ⟨hi_up t h1, Or.inl h1⟩
  by_cases h2 : t ≤ m
  · exact Or.inr (Or.inl ⟨hi_down t (by omega) h2, Or.inl ⟨by omega, by omega⟩⟩)
  by_cases h3 : t ≤ m + nR
  · exact Or.inr (Or.inl ⟨sR t (by omega) h3, Or.inl ⟨by omega, h3⟩⟩)
  by_cases h4 : t = m + 1 + nR
  · subst h4
    rcases lo_last with h | h
    · exact Or.inl ⟨h, Or.inr (Or.inl ⟨le_refl _, by omega⟩)⟩
    · exact Or.inr (Or.inr ⟨h, Or.inl rfl⟩)
  by_cases h5 : t < 2 * m + 1 + nR
  · obtain ⟨u, rfl⟩ : ∃ u, t = m + 1 + nR + u := ⟨t - (m + 1 + nR), by omega⟩
    by_cases h6 : u < m - p
    · exact Or.inl ⟨lo_up u (by omega) h6, Or.inr (Or.inl ⟨by omega, by omega⟩)⟩
    · exact Or.inr (Or.inl ⟨lo_down u (by omega) (by omega), Or.inr ⟨by omega, by omega⟩⟩)
  by_cases h7 : t = 2 * m + 1 + nR
  · subst h7
    rcases lo_first with h | h
    · exact Or.inr (Or.inl ⟨h, Or.inr ⟨by omega, le_refl _⟩⟩)
    · exact Or.inr (Or.inr ⟨h, Or.inr rfl⟩)
  · exact Or.inl ⟨sL t (by omega) ht, Or.inr (Or.inr (by omega))⟩

/-- 相邻两位置 `b`、`b + 1`（模 `nK`）符号相反且非零，只能在四处。 -/
theorem layout_sign_change (nK m p nR : ℕ) (s : ℕ → ℤ) (hpm : p < m)
    (hsize : 2 * m + 2 + nR ≤ nK)
    (hi_up : ∀ t : ℕ, t ≤ p → s t = 1)
    (hi_down : ∀ t : ℕ, p < t → t ≤ m → s t = -1)
    (sR : ∀ t : ℕ, m < t → t ≤ m + nR → s t = -1)
    (lo_last : s (m + 1 + nR) = 1 ∨ s (m + 1 + nR) = 0)
    (lo_up : ∀ t : ℕ, 0 < t → t < m - p → s (m + 1 + nR + t) = 1)
    (lo_down : ∀ t : ℕ, m - p ≤ t → t < m → s (m + 1 + nR + t) = -1)
    (lo_first : s (2 * m + 1 + nR) = -1 ∨ s (2 * m + 1 + nR) = 0)
    (sL : ∀ t : ℕ, 2 * m + 1 + nR < t → t < nK → s t = 1) (b : ℕ) (hb : b < nK)
    (_h0 : s b ≠ 0) (hsum : s b + s ((b + 1) % nK) = 0) :
    b = p ∨ b = m + nR ∨ b = m + 1 + nR + (m - p - 1) ∨ b = 2 * m + 1 + nR := by
  have hb' : (b + 1) % nK < nK := Nat.mod_lt _ (by omega)
  have hc := layout_sign_class nK m p nR s hpm hi_up hi_down sR lo_last lo_up lo_down lo_first
    sL b hb
  have hc' := layout_sign_class nK m p nR s hpm hi_up hi_down sR lo_last lo_up lo_down lo_first
    sL _ hb'
  have hmod : (b + 1) % nK = b + 1 ∨ ((b + 1) % nK = 0 ∧ b + 1 = nK) := by
    rcases Nat.lt_or_ge (b + 1) nK with h | h
    · exact Or.inl (Nat.mod_eq_of_lt h)
    · have h' : b + 1 = nK := by omega
      exact Or.inr ⟨by rw [h', Nat.mod_self], h'⟩
  generalize (b + 1) % nK = b' at hc' hmod hsum
  rcases hc with ⟨h1, r1⟩ | ⟨h1, r1⟩ | ⟨h1, r1⟩ <;>
    rcases hc' with ⟨h2, r2⟩ | ⟨h2, r2⟩ | ⟨h2, r2⟩ <;> omega

/-- 一个有限集被三类覆盖，每类至多一个元素，则至多三个元素。 -/
theorem card_le_three_of_cover {α : Type*} [DecidableEq α] (L : Finset α) (A B C : α → Prop)
    (hcov : ∀ i ∈ L, A i ∨ B i ∨ C i)
    (hA : ∀ i ∈ L, ∀ j ∈ L, A i → A j → i = j)
    (hB : ∀ i ∈ L, ∀ j ∈ L, B i → B j → i = j)
    (hC : ∀ i ∈ L, ∀ j ∈ L, C i → C j → i = j) : L.card ≤ 3 := by
  classical
  have h1 : (L.filter A).card ≤ 1 := Finset.card_le_one.2 fun i hi j hj =>
    hA i (Finset.mem_filter.1 hi).1 j (Finset.mem_filter.1 hj).1 (Finset.mem_filter.1 hi).2
      (Finset.mem_filter.1 hj).2
  have h2 : (L.filter B).card ≤ 1 := Finset.card_le_one.2 fun i hi j hj =>
    hB i (Finset.mem_filter.1 hi).1 j (Finset.mem_filter.1 hj).1 (Finset.mem_filter.1 hi).2
      (Finset.mem_filter.1 hj).2
  have h3 : (L.filter C).card ≤ 1 := Finset.card_le_one.2 fun i hi j hj =>
    hC i (Finset.mem_filter.1 hi).1 j (Finset.mem_filter.1 hj).1 (Finset.mem_filter.1 hi).2
      (Finset.mem_filter.1 hj).2
  have hsub : L ⊆ L.filter A ∪ L.filter B ∪ L.filter C := by
    intro i hi
    rcases hcov i hi with h | h | h
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hi, h⟩))
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hi, h⟩))
    · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hi, h⟩)
  have h4 := Finset.card_le_card hsub
  have h5 := Finset.card_union_le (L.filter A ∪ L.filter B) (L.filter C)
  have h6 := Finset.card_union_le (L.filter A) (L.filter B)
  omega

/-- 数叶的核心：位置映射 `e` 是 `[0, nK)` 到端点的双射；非不动叶 `i` 对应一处相邻相配的位置
`b`、`b + 1`，`i = idx b`。 -/
theorem leaves_le_three_core {nK : ℕ} (P : Pairing nK) (sgn : Fin nK → ℤ)
    (hfix : ∀ j, P.π j = j ↔ sgn j = 0) (hopp : ∀ j, P.π j ≠ j → sgn j + sgn (P.π j) = 0)
    (e idx : ℕ → Fin nK) (m p nR : ℕ) (hpm : p < m) (hsize : 2 * m + 2 + nR ≤ nK)
    (he_inj : ∀ a b, a < nK → b < nK → e a = e b → a = b)
    (he_surj : ∀ i, ∃ q, q < nK ∧ e q = i)
    (hleaf : ∀ i, P.π i ≠ i → (P.π i).val = (i.val + 1) % nK →
      ∃ b, b < nK ∧ i = idx b ∧ P.π (e b) = e ((b + 1) % nK))
    (hi_up : ∀ t : ℕ, t ≤ p → sgn (e t) = 1)
    (hi_down : ∀ t : ℕ, p < t → t ≤ m → sgn (e t) = -1)
    (sR : ∀ t : ℕ, m < t → t ≤ m + nR → sgn (e t) = -1)
    (lo_last : sgn (e (m + 1 + nR)) = 1 ∨ sgn (e (m + 1 + nR)) = 0)
    (lo_up : ∀ t : ℕ, 0 < t → t < m - p → sgn (e (m + 1 + nR + t)) = 1)
    (lo_down : ∀ t : ℕ, m - p ≤ t → t < m → sgn (e (m + 1 + nR + t)) = -1)
    (lo_first : sgn (e (2 * m + 1 + nR)) = -1 ∨ sgn (e (2 * m + 1 + nR)) = 0)
    (sL : ∀ t : ℕ, 2 * m + 1 + nR < t → t < nK → sgn (e t) = 1)
    (hpeak : ¬ (P.π (e p) = e (p + 1) ∧
      P.π (e (m + 1 + nR + (m - p - 1))) = e (m + 1 + nR + (m - p)))) :
    P.leaves.card ≤ 3 := by
  classical
  have hcls : ∀ t, t < nK →
      (sgn (e t) = 1 ∧ (t ≤ p ∨ (m + 1 + nR ≤ t ∧ t ≤ 2 * m + nR - p) ∨ 2 * m + 1 + nR < t)) ∨
      (sgn (e t) = -1 ∧ ((p < t ∧ t ≤ m + nR) ∨ (2 * m + nR - p < t ∧ t ≤ 2 * m + 1 + nR))) ∨
      (sgn (e t) = 0 ∧ (t = m + 1 + nR ∨ t = 2 * m + 1 + nR)) :=
    layout_sign_class nK m p nR (fun t => sgn (e t)) hpm hi_up hi_down sR lo_last lo_up lo_down
      lo_first sL
  have hchg : ∀ b, b < nK → sgn (e b) ≠ 0 → sgn (e b) + sgn (e ((b + 1) % nK)) = 0 →
      b = p ∨ b = m + nR ∨ b = m + 1 + nR + (m - p - 1) ∨ b = 2 * m + 1 + nR :=
    layout_sign_change nK m p nR (fun t => sgn (e t)) hpm hsize hi_up hi_down sR lo_last lo_up
      lo_down lo_first sL
  have hsucc : ∀ b, b < nK → (b + 1) % nK ≠ b := by
    intro b hb h
    rcases Nat.lt_or_ge (b + 1) nK with h' | h'
    · rw [Nat.mod_eq_of_lt h'] at h
      omega
    · rw [show b + 1 = nK by omega, Nat.mod_self] at h
      omega
  refine card_le_three_of_cover P.leaves
    (fun i => (i = idx p ∧ P.π (e p) = e (p + 1)) ∨
      (i = idx (m + 1 + nR + (m - p - 1)) ∧
        P.π (e (m + 1 + nR + (m - p - 1))) = e (m + 1 + nR + (m - p))))
    (fun i => (P.π i = i ∧ i = e (m + 1 + nR)) ∨
      (i = idx (m + nR) ∧ P.π (e (m + nR)) = e (m + 1 + nR)))
    (fun i => (P.π i = i ∧ i = e (2 * m + 1 + nR)) ∨
      (i = idx (2 * m + 1 + nR) ∧
        P.π (e (2 * m + 1 + nR)) = e ((2 * m + 1 + nR + 1) % nK)))
    ?_ ?_ ?_ ?_
  · intro i hi
    have hi' : P.π i = i ∨ (P.π i).val = (i.val + 1) % nK := by
      simpa [Pairing.leaves] using hi
    by_cases hfx : P.π i = i
    · obtain ⟨q, hq, rfl⟩ := he_surj i
      have h0 : sgn (e q) = 0 := (hfix _).1 hfx
      rcases hcls q hq with ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨-, r⟩
      · omega
      · omega
      · rcases r with rfl | rfl
        · exact Or.inr (Or.inl (Or.inl ⟨hfx, rfl⟩))
        · exact Or.inr (Or.inr (Or.inl ⟨hfx, rfl⟩))
    · have hl := hi'.resolve_left hfx
      obtain ⟨b, hb, rfl, hπb⟩ := hleaf i hfx hl
      have hne : P.π (e b) ≠ e b := by
        rw [hπb]
        intro h
        exact hsucc b hb (he_inj _ _ (Nat.mod_lt _ (by omega)) hb h)
      have h0 : sgn (e b) ≠ 0 := fun h => hne ((hfix _).2 h)
      have hsum : sgn (e b) + sgn (e ((b + 1) % nK)) = 0 := by
        rw [← hπb]
        exact hopp _ hne
      rcases hchg b hb h0 hsum with h | h | h | h
      · rw [h, Nat.mod_eq_of_lt (show p + 1 < nK by omega)] at hπb
        exact Or.inl (Or.inl ⟨by rw [h], hπb⟩)
      · rw [h, Nat.mod_eq_of_lt (show m + nR + 1 < nK by omega),
          show m + nR + 1 = m + 1 + nR by omega] at hπb
        exact Or.inr (Or.inl (Or.inr ⟨by rw [h], hπb⟩))
      · rw [h, Nat.mod_eq_of_lt (show m + 1 + nR + (m - p - 1) + 1 < nK by omega),
          show m + 1 + nR + (m - p - 1) + 1 = m + 1 + nR + (m - p) by omega] at hπb
        exact Or.inl (Or.inr ⟨by rw [h], hπb⟩)
      · rw [h] at hπb
        exact Or.inr (Or.inr (Or.inr ⟨by rw [h], hπb⟩))
  · intro i _ j _ hi hj
    rcases hi with ⟨rfl, h1⟩ | ⟨rfl, h1⟩ <;> rcases hj with ⟨rfl, h2⟩ | ⟨rfl, h2⟩
    · rfl
    · exact absurd ⟨h1, h2⟩ hpeak
    · exact absurd ⟨h2, h1⟩ hpeak
    · rfl
  · intro i _ j _ hi hj
    have key : ∀ k, P.π k = k → k = e (m + 1 + nR) →
        P.π (e (m + nR)) = e (m + 1 + nR) → False := by
      intro k hfx hk hπ
      subst hk
      have h := congrArg P.π hπ
      rw [P.invol, hfx] at h
      have := he_inj _ _ (by omega) (by omega) h
      omega
    rcases hi with ⟨hf1, rfl⟩ | ⟨rfl, h1⟩ <;> rcases hj with ⟨hf2, rfl⟩ | ⟨rfl, h2⟩
    · rfl
    · exact (key _ hf1 rfl h2).elim
    · exact (key _ hf2 rfl h1).elim
    · rfl
  · intro i _ j _ hi hj
    have key : ∀ k, P.π k = k → k = e (2 * m + 1 + nR) →
        P.π (e (2 * m + 1 + nR)) = e ((2 * m + 1 + nR + 1) % nK) → False := by
      intro k hfx hk hπ
      subst hk
      rw [hfx] at hπ
      exact hsucc _ (by omega) (he_inj _ _ (by omega) (Nat.mod_lt _ (by omega)) hπ).symm
    rcases hi with ⟨hf1, rfl⟩ | ⟨rfl, h1⟩ <;> rcases hj with ⟨hf2, rfl⟩ | ⟨rfl, h2⟩
    · rfl
    · exact (key _ hf1 rfl h2).elim
    · exact (key _ hf2 rfl h1).elim
    · rfl

/-! ## 位置映射 `t ↦ j₀ + t·dir` -/

theorem layout_mod {nK : ℕ} [NeZero nK] (j₀ dir : Fin nK) (t : ℕ) :
    j₀ + ((t % nK : ℕ) : Fin nK) * dir = j₀ + (t : Fin nK) * dir := by
  rw [show ((t % nK : ℕ) : Fin nK) = (t : Fin nK) from Fin.ext (by simp)]

theorem layout_succ {nK : ℕ} [NeZero nK] (j₀ dir : Fin nK) (t : ℕ) :
    j₀ + ((t + 1 : ℕ) : Fin nK) * dir = j₀ + (t : Fin nK) * dir + dir := by
  push_cast
  open Fin.CommRing in ring

theorem layout_inj {nK : ℕ} [NeZero nK] (j₀ dir : Fin nK) (hdir : dir = 1 ∨ dir = -1)
    (a b : ℕ) (ha : a < nK) (hb : b < nK)
    (h : j₀ + (a : Fin nK) * dir = j₀ + (b : Fin nK) * dir) : a = b := by
  have hdd : dir * dir = 1 := by
    rcases hdir with rfl | rfl <;> simp
  have h2 : (a : Fin nK) * dir = (b : Fin nK) * dir := add_left_cancel h
  have h1 : (a : Fin nK) = (b : Fin nK) := by
    calc (a : Fin nK) = (a : Fin nK) * dir * dir := by rw [mul_assoc, hdd, mul_one]
      _ = (b : Fin nK) * dir * dir := by rw [h2]
      _ = (b : Fin nK) := by rw [mul_assoc, hdd, mul_one]
  have h3 := congrArg Fin.val h1
  simp only [Fin.val_natCast, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h3
  exact h3

theorem layout_surj {nK : ℕ} [NeZero nK] (j₀ dir : Fin nK) (hdir : dir = 1 ∨ dir = -1)
    (i : Fin nK) : ∃ q, q < nK ∧ j₀ + (q : Fin nK) * dir = i := by
  have hdd : dir * dir = 1 := by
    rcases hdir with rfl | rfl <;> simp
  refine ⟨((i - j₀) * dir).val, Fin.isLt _, ?_⟩
  rw [Fin.cast_val_eq_self, mul_assoc, hdd, mul_one]
  abel

theorem layout_leaf {nK : ℕ} [NeZero nK] (P : Pairing nK) (j₀ dir : Fin nK)
    (hdir : dir = 1 ∨ dir = -1) (i : Fin nK) (hl : (P.π i).val = (i.val + 1) % nK) :
    ∃ b, b < nK ∧ i = (if dir = 1 then j₀ + (b : Fin nK) * dir
        else j₀ + (((b + 1) % nK : ℕ) : Fin nK) * dir) ∧
      P.π (j₀ + (b : Fin nK) * dir) = j₀ + (((b + 1) % nK : ℕ) : Fin nK) * dir := by
  have hπ : P.π i = i + 1 := by
    apply Fin.ext
    rw [hl, Fin.val_add, Fin.val_one', Nat.add_mod_mod]
  obtain ⟨q, hq, hqi⟩ := layout_surj j₀ dir hdir i
  by_cases hd : dir = 1
  · refine ⟨q, hq, by rw [ite_eq_left hd, hqi], ?_⟩
    rw [hqi, hπ, layout_mod, layout_succ, hqi, hd]
  · have hd' : dir = -1 := hdir.resolve_left hd
    have hn : 0 < nK := Nat.pos_of_ne_zero (NeZero.ne nK)
    have hback : j₀ + ((q + nK - 1 : ℕ) : Fin nK) * dir + dir = i := by
      rw [← layout_succ, show q + nK - 1 + 1 = q + nK by omega, ← layout_mod,
        Nat.add_mod_right, layout_mod, hqi]
    have hb1 : j₀ + (((q + nK - 1) % nK : ℕ) : Fin nK) * dir = i + 1 := by
      rw [layout_mod, ← hback, hd']
      abel
    have hb2 : j₀ + ((((q + nK - 1) % nK + 1) % nK : ℕ) : Fin nK) * dir = i := by
      rw [layout_mod, layout_succ, layout_mod, hback]
    refine ⟨(q + nK - 1) % nK, Nat.mod_lt _ hn, ?_, ?_⟩
    · rw [ite_eq_right hd, hb2]
    · rw [hb1, hb2, ← hπ, P.invol]

end GNW.CMap
