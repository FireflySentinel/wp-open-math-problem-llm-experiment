module

public import GNW.Embedding
public import GNW.EmbeddingCount
public import GNW.EmbeddingArc

@[expose] public section

/-!
# 沿只在顶点处碰图的闭曲线切开

`splitCorners cs` 把旋转换成 `σ' = σ * ∏ swap (c i) (e i)`，半边与 `α` 不变。本文件证明：

1. 面置换的公式 `(M.splitCorners cs).φ = M.φ * ∏ swap (α c i) (α e i)`（`splitCorners_φ`）。
2. 角对里出现的半边两两不同时，再切一次就粘回（`splitCorners_splitCorners`）。
3. 单个角对 `(c, e)`（`c ≠ e` 同在一个顶点）：顶点数加一（`numV_splitCorners_single`）；
   `c` 所在的新顶点恰是从 `σ e` 起沿 `σ` 走到 `c` 的一段，`e` 所在的新顶点恰是从 `σ c` 起
   走到 `e` 的一段（`splitCorners_single_vert_eq_left`、`splitCorners_single_vert_eq_right`）；
   其余顶点不变。
4. 简单闭曲线 `S`：`V' = V + (n+1)`，`F' + n + 1 = F + 2`，`E' = E`，从而 `χ' = χ + 2`
   （`VFCurve.cut_numV`、`VFCurve.cut_numF`、`VFCurve.cut_euler`）。
5. 切开后的面：`S` 未经过的面原样保留（`VFCurve.cut_face_eq_iff_of_not_mem`）；`S` 经过的
   `n+1` 个面合起来恰好重新分成两个新面。一个新面含全部新角 `inC i`（即半边 `α (inC i)` 与
   `σ (outC i)`），另一个含全部新角 `outC i`（即半边 `α (outC i)` 与 `σ (inC i)`），两者不同
   （`VFCurve.cut_cornerFace_inC`、`VFCurve.cut_cornerFace_outC`、`VFCurve.cut_cornerFace_inC_ne_outC`）。
   第 `i` 个经过的面 `f_i`（曲线在其中从角 `outC i` 走到角 `inC (i+1)`）里，从半边 `z` 沿 `φ`
   往前走、先碰到 `α (inC (i+1))` 的那些归入 `inC` 一侧，先碰到 `α (outC i)` 的归入 `outC`
   一侧（`VFCurve.cut_face_eq_inC_iff`、`VFCurve.cut_face_eq_outC_iff`）。
6. 简单弧 `A : M.VFArc bL bR m`：`V' = V + (m+1)`，`F' + (m+1) = F`，`E' = E`，从而 `χ' = χ`
   （`VFArc.cut_numV`、`VFArc.cut_numF`、`VFArc.cut_euler`）。`m+1` 个对换依次把 `bL`、各内部面、
   `bR` 并成一个新边界面：切开后两半边同面当且仅当原来同面，或两者都在弧经过的面里
   （`VFArc.cut_face_eq_iff`）；新边界面恰由 `bL`、`bR` 与各内部面的半边组成
   （`VFArc.cut_face_eq_bnd_iff`），其余面原样保留（`VFArc.cut_face_eq_iff_of_not_onFace`）。
-/

open Equiv Function Equiv.Perm Fin.NatCast

namespace GNW

namespace CMap

variable {α : Type*}

set_option linter.unusedSectionVars false

/-! ## 关于置换的辅助引理 -/

section PermAux

/-- 若 `g` 在 `f^k z`（`k < m`）处与 `f` 相同，则 `g^m z = f^m z`。 -/
lemma pow_apply_eq_of_agree (f g : Perm α) (z : α) (m : ℕ)
    (h : ∀ k < m, g ((f ^ k) z) = f ((f ^ k) z)) : (g ^ m) z = (f ^ m) z := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', mul_apply, ih (fun k hk => h k (by omega)), h m (by omega), pow_succ',
      mul_apply]

lemma sameCycle_pow_apply (f : Perm α) (z : α) (k : ℕ) : f.SameCycle z ((f ^ k) z) :=
  ⟨k, by simp [zpow_natCast]⟩

variable [Fintype α] [DecidableEq α]

/-- 第一次碰到 `a` 或 `b` 的时刻。 -/
lemma exists_first_hit (f : Perm α) (z a b : α) (h : ∃ m : ℕ, (f ^ m) z = a ∨ (f ^ m) z = b) :
    ∃ m : ℕ, ((f ^ m) z = a ∨ (f ^ m) z = b) ∧ ∀ k < m, (f ^ k) z ≠ a ∧ (f ^ k) z ≠ b := by
  classical
  refine ⟨Nat.find h, Nat.find_spec h, fun k hk => ?_⟩
  have := Nat.find_min h hk
  exact ⟨fun h' => this (Or.inl h'), fun h' => this (Or.inr h')⟩

/-- 第一次碰到 `b` 的时刻（且之前没碰到 `a`）。 -/
lemma exists_first_hit_of_sameCycle {f : Perm α} {z b : α} (h : f.SameCycle z b) :
    ∃ m : ℕ, (f ^ m) z = b ∧ ∀ k < m, (f ^ k) z ≠ b := by
  classical
  have h' : ∃ m : ℕ, (f ^ m) z = b := sameCycle_iff_nat.1 h
  exact ⟨Nat.find h', Nat.find_spec h', fun k hk => Nat.find_min h' hk⟩

/-- 同圈的 `a`、`b`：从 `f a` 出发往前走，先碰到 `b`，再回到 `a`。 -/
lemma exists_hit_after (f : Perm α) {a b : α} (h : f.SameCycle a b) :
    ∃ m : ℕ, (f ^ m) (f a) = b ∧ ∀ k < m, (f ^ k) (f a) ≠ a ∧ (f ^ k) (f a) ≠ b := by
  have h1 : f.SameCycle (f a) b := (SameCycle.refl f a).apply_left.trans h
  obtain ⟨m, hm, hmin⟩ := exists_first_hit_of_sameCycle h1
  refine ⟨m, hm, fun k hk => ⟨fun hka => ?_, hmin k hk⟩⟩
  -- 若 `f^(k+1) a = a`，则 `f^(m-k-1) (f a) = b`，与最小性矛盾
  have hk1 : (f ^ (k + 1)) a = a := by rw [pow_succ, mul_apply]; exact hka
  have hmk : 1 ≤ m - k := by omega
  have : (f ^ (m - k - 1)) (f a) = b := by
    rw [← hm]
    have e1 : (f ^ (m - k - 1)) (f a) = (f ^ (m - k)) a := by
      rw [← mul_apply (f ^ (m - k - 1)) f, ← pow_succ, Nat.sub_add_cancel hmk]
    have e2 : (f ^ (m - k)) ((f ^ (k + 1)) a) = (f ^ m) (f a) := by
      rw [← mul_apply (f ^ (m - k)) (f ^ (k + 1)) a, ← pow_add,
        show m - k + (k + 1) = m + 1 by omega, pow_succ, mul_apply]
    rw [e1, ← e2, hk1]
  exact hmin (m - k - 1) (by omega) this

/-- 一般的“先碰到谁”刻画：`z` 与 `a` 在 `f` 下同圈，`g` 在这个圈上除 `a`、`b` 外与 `f` 相同，
且 `g` 下 `a`、`b` 不同圈，则 `g` 下 `z` 与 `b` 同圈当且仅当从 `z` 沿 `f` 往前走先碰到 `b`。 -/
theorem sameCycle_iff_first_hit {f g : Perm α} {a b z : α} (hz : f.SameCycle z a)
    (hagree : ∀ w, f.SameCycle z w → w ≠ a → w ≠ b → g w = f w)
    (hsep : ¬ g.SameCycle a b) :
    g.SameCycle z b ↔ ∃ m : ℕ, (f ^ m) z = b ∧ ∀ k < m, (f ^ k) z ≠ a := by
  classical
  constructor
  · intro hzb
    obtain ⟨m, hm, hmin⟩ := exists_first_hit f z a b
      (let ⟨m, hm⟩ := sameCycle_iff_nat.1 hz; ⟨m, Or.inl hm⟩)
    rcases hm with hm | hm
    · exfalso
      have : (g ^ m) z = a := by
        rw [pow_apply_eq_of_agree f g z m (fun k hk =>
          hagree _ (sameCycle_pow_apply f z k) (hmin k hk).1 (hmin k hk).2), hm]
      exact hsep ((sameCycle_iff_nat.2 ⟨m, this⟩).symm.trans hzb)
    · exact ⟨m, hm, fun k hk => (hmin k hk).1⟩
  · rintro ⟨m, hm, hma⟩
    have hex : ∃ m : ℕ, (f ^ m) z = b := ⟨m, hm⟩
    have hle : Nat.find hex ≤ m := Nat.find_min' hex hm
    refine sameCycle_iff_nat.2 ⟨Nat.find hex, ?_⟩
    rw [pow_apply_eq_of_agree f g z _ (fun k hk => hagree _ (sameCycle_pow_apply f z k)
      (hma k (by omega)) (Nat.find_min hex hk)), Nat.find_spec hex]

/-- 从 `z` 出发，`g` 在 `z` 的整个 `f` 圈上与 `f` 相同，则 `z` 的轨道不变。 -/
theorem sameCycle_iff_of_agree {f g : Perm α} {z : α}
    (hagree : ∀ w, f.SameCycle z w → g w = f w) (w : α) :
    g.SameCycle z w ↔ f.SameCycle z w := by
  have key : ∀ m : ℕ, (g ^ m) z = (f ^ m) z := fun m =>
    pow_apply_eq_of_agree f g z m (fun k _ => hagree _ (sameCycle_pow_apply f z k))
  rw [sameCycle_iff_nat, sameCycle_iff_nat]
  simp only [key]

/-- 劈开之前同圈的点，劈开之后落在两份之一。 -/
lemma sameCycle_mul_swap_or {f : Perm α} {x y z : α} (hne : x ≠ y) (hxy : f.SameCycle x y)
    (hz : f.SameCycle z x) :
    (f * swap x y).SameCycle z x ∨ (f * swap x y).SameCycle z y := by
  have hsep := not_sameCycle_mul_swap_of_sameCycle hne hxy
  have e := sameCycle_mul_swap_iff_of_not (f := f * swap x y) hsep z x
  rw [mul_swap_mul_swap] at e
  rcases e.1 hz with h | ⟨h, -⟩
  · exact Or.inl h
  · exact h

end PermAux

/-! ## 对换之积 -/

section SwapProd

variable [DecidableEq α] {β : Type*}

/-- 不碰任何对换的点不动。 -/
lemma prod_map_swap_apply_of_forall_ne (l : List β) (a b : β → α) (z : α)
    (hz : ∀ p ∈ l, z ≠ a p ∧ z ≠ b p) : (l.map fun p => swap (a p) (b p)).prod z = z := by
  induction l with
  | nil => simp
  | cons q l ih =>
    simp only [List.map_cons, List.prod_cons, mul_apply]
    rw [ih (fun p hp => hz p (List.mem_cons_of_mem _ hp))]
    exact swap_apply_of_ne_of_ne (hz q List.mem_cons_self).1 (hz q List.mem_cons_self).2

/-- 两两不交的对换之积把 `a p` 送到 `b p`。 -/
lemma prod_map_swap_apply_left {l : List β} (hl : l.Nodup) {a b : β → α} (ha : Injective a)
    (hb : Injective b) (hab : ∀ p q, a p ≠ b q) {p : β} (hp : p ∈ l) :
    (l.map fun p => swap (a p) (b p)).prod (a p) = b p := by
  induction l with
  | nil => simp at hp
  | cons q l ih =>
    rw [List.nodup_cons] at hl
    simp only [List.map_cons, List.prod_cons, mul_apply]
    rcases List.mem_cons.1 hp with rfl | hp'
    · rw [prod_map_swap_apply_of_forall_ne l a b (a p)]
      · exact swap_apply_left _ _
      · intro r hr
        refine ⟨fun h => ?_, hab p r⟩
        exact hl.1 (ha h ▸ hr)
    · rw [ih hl.2 hp']
      have hpq : p ≠ q := fun h => hl.1 (h ▸ hp')
      exact swap_apply_of_ne_of_ne (hab q p).symm (hb.ne hpq)

/-- 两两不交的对换之积把 `b p` 送到 `a p`。 -/
lemma prod_map_swap_apply_right {l : List β} (hl : l.Nodup) {a b : β → α} (ha : Injective a)
    (hb : Injective b) (hab : ∀ p q, a p ≠ b q) {p : β} (hp : p ∈ l) :
    (l.map fun p => swap (a p) (b p)).prod (b p) = a p := by
  have := prod_map_swap_apply_left hl hb ha (fun p q h => hab q p h.symm) hp
  simpa only [swap_comm] using this

/-- `Fin (n+1)` 上的表换成 `ℕ` 上的表。 -/
lemma finRange_map_eq_range_map {γ : Type*} (n : ℕ) (g : Fin (n + 1) → γ) :
    (List.finRange (n + 1)).map g = (List.range (n + 1)).map fun j : ℕ => g (j : Fin (n + 1)) := by
  rw [← List.map_coe_finRange_eq_range, List.map_map]
  congr 1
  funext i
  simp

lemma range_succ_prod (f : Perm α) (s : ℕ → Perm α) (k : ℕ) :
    f * ((List.range (k + 1)).map s).prod = f * ((List.range k).map s).prod * s k := by
  rw [List.range_succ, List.map_append, List.prod_append]
  simp [mul_assoc]

end SwapProd


/-! ## 依次乘一串对换：圈数的变化 -/

section Chain

variable [Fintype α] [DecidableEq α]

/-- 依次劈开 `N` 个两两不同的圈（第 `j` 个对换的两端 `C j ≠ E j` 同在一个圈，各对换所在的圈
两两不同）：圈数加 `N`。 -/
theorem numCycles_chain_split (f : Perm α) (C E : ℕ → α) (N : ℕ)
    (hne : ∀ j < N, C j ≠ E j) (hsame : ∀ j < N, f.SameCycle (C j) (E j))
    (hdist : ∀ i < N, ∀ j < N, i ≠ j → ¬ f.SameCycle (C i) (C j)) :
    numCycles (f * ((List.range N).map fun j => swap (C j) (E j)).prod) = numCycles f + N := by
  have key : ∀ k ≤ N,
      numCycles (f * ((List.range k).map fun j => swap (C j) (E j)).prod) = numCycles f + k ∧
      ∀ j, k ≤ j → j < N → ∀ w,
        (f * ((List.range k).map fun j => swap (C j) (E j)).prod).SameCycle (C j) w ↔
          f.SameCycle (C j) w := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      obtain ⟨ih1, ih2⟩ := ih (by omega)
      simp only [range_succ_prod]
      generalize f * ((List.range k).map fun j => swap (C j) (E j)).prod = g at ih1 ih2 ⊢
      have hk' : g.SameCycle (C k) (E k) := (ih2 k le_rfl (by omega) _).2 (hsame k (by omega))
      refine ⟨?_, ?_⟩
      · rw [numCycles_mul_swap_of_sameCycle (hne k (by omega)) hk', ih1]
        omega
      · intro j hj1 hj2 w
        have a1 : ¬ g.SameCycle (C j) (C k) := by
          rw [ih2 j (by omega) hj2]
          exact hdist j hj2 k (by omega) (by omega)
        have a2 : ¬ g.SameCycle (C j) (E k) := by
          rw [ih2 j (by omega) hj2]
          intro h
          exact hdist j hj2 k (by omega) (by omega) (h.trans (hsame k (by omega)).symm)
        rw [sameCycle_mul_swap_iff_of_avoid a1 a2, ih2 j (by omega) hj2]
  exact (key N le_rfl).1

/-- 合并过程中已经并在一起的那些圈：`a` 的圈与 `Y j`（`j < k`）的圈。 -/
def mergedU (f : Perm α) (a : α) (Y : ℕ → α) (k : ℕ) (z : α) : Prop :=
  f.SameCycle z a ∨ ∃ j < k, f.SameCycle z (Y j)

lemma mergedU_of_sameCycle {f : Perm α} {a : α} {Y : ℕ → α} {k : ℕ} {z w : α}
    (h : f.SameCycle z w) (hw : mergedU f a Y k w) : mergedU f a Y k z := by
  rcases hw with hw | ⟨j, hj, hw⟩
  · exact Or.inl (h.trans hw)
  · exact Or.inr ⟨j, hj, h.trans hw⟩

lemma mergedU_succ {f : Perm α} {a : α} {Y : ℕ → α} {k : ℕ} {z : α} :
    mergedU f a Y (k + 1) z ↔ mergedU f a Y k z ∨ f.SameCycle z (Y k) := by
  constructor
  · rintro (h | ⟨j, hj, h⟩)
    · exact Or.inl (Or.inl h)
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
      · exact Or.inl (Or.inr ⟨j, hj, h⟩)
      · exact Or.inr h
  · rintro ((h | ⟨j, hj, h⟩) | h)
    · exact Or.inl h
    · exact Or.inr ⟨j, by omega, h⟩
    · exact Or.inr ⟨k, by omega, h⟩

/-- 一串对换依次合并圈：第 `k` 个对换 `swap (X k) (Y k)` 中 `X k` 已在合并好的部分
（`a` 的圈与 `Y j`，`j < k`，的圈）里，`Y k` 不在。前 `k ≤ N` 个对换之后，轨道关系是把
`a`、`Y 0`、…、`Y (k-1)` 的圈合并，圈数减 `k`。 -/
theorem chain_merge_gen (f : Perm α) (a : α) (X Y : ℕ → α) (N : ℕ)
    (hX : ∀ k < N, mergedU f a Y k (X k))
    (hY : ∀ k < N, ¬ mergedU f a Y k (Y k)) :
    ∀ k ≤ N,
      (∀ z w, (f * ((List.range k).map fun j => swap (X j) (Y j)).prod).SameCycle z w ↔
        f.SameCycle z w ∨ (mergedU f a Y k z ∧ mergedU f a Y k w)) ∧
      numCycles (f * ((List.range k).map fun j => swap (X j) (Y j)).prod) + k =
        numCycles f := by
  intro k hk
  induction k with
  | zero =>
    refine ⟨fun z w => ?_, by simp⟩
    simp only [List.range_zero, List.map_nil, List.prod_nil, mul_one, mergedU,
      Nat.not_lt_zero, false_and, exists_false, or_false]
    exact ⟨Or.inl, fun h => h.elim id fun h' => h'.1.trans h'.2.symm⟩
  | succ k ih =>
    obtain ⟨ihr, ihc⟩ := ih (by omega)
    simp only [range_succ_prod]
    generalize f * ((List.range k).map fun j => swap (X j) (Y j)).prod = g at ihr ihc ⊢
    have hxU : mergedU f a Y k (X k) := hX k (by omega)
    have hyU : ¬ mergedU f a Y k (Y k) := hY k (by omega)
    have hxy : ¬ f.SameCycle (X k) (Y k) := fun h => hyU (mergedU_of_sameCycle h.symm hxU)
    have hnot : ¬ g.SameCycle (X k) (Y k) := by
      rw [ihr]
      rintro (h | ⟨-, h⟩)
      exacts [hxy h, hyU h]
    have hkey : ∀ z, (g.SameCycle z (X k) ∨ g.SameCycle z (Y k)) ↔ mergedU f a Y (k + 1) z := by
      intro z
      rw [mergedU_succ, ihr, ihr]
      have h1 : f.SameCycle z (X k) → mergedU f a Y k z := fun h => mergedU_of_sameCycle h hxU
      tauto
    refine ⟨fun z w => ?_, ?_⟩
    · rw [sameCycle_mul_swap_iff_of_not hnot, hkey, hkey, ihr]
      have hz : mergedU f a Y k z → mergedU f a Y (k + 1) z := fun h => mergedU_succ.2 (Or.inl h)
      have hw : mergedU f a Y k w → mergedU f a Y (k + 1) w := fun h => mergedU_succ.2 (Or.inl h)
      tauto
    · have := numCycles_mul_swap_of_not_sameCycle hnot
      omega

/-- 一串对换依次把圈 `f_n, f_0, f_1, …` 合并：第 `k` 个对换 `swap (X k) (Y k)` 中 `X k` 在
`f_{k-1}`（`X 0` 在 `f_n`），`Y k` 在 `f_k`，`f_0, …, f_n` 两两不同。前 `k ≤ n` 个对换之后，
轨道关系是把 `f_n, f_0, …, f_{k-1}` 合并，圈数减 `k`。 -/
theorem chain_merge (f : Perm α) (X Y : ℕ → α) (n : ℕ)
    (h0 : f.SameCycle (X 0) (Y n))
    (hstep : ∀ k < n, f.SameCycle (X (k + 1)) (Y k))
    (hdist : ∀ i ≤ n, ∀ j ≤ n, i ≠ j → ¬ f.SameCycle (Y i) (Y j)) :
    ∀ k ≤ n,
      (∀ z w, (f * ((List.range k).map fun j => swap (X j) (Y j)).prod).SameCycle z w ↔
        f.SameCycle z w ∨ (mergedU f (Y n) Y k z ∧ mergedU f (Y n) Y k w)) ∧
      numCycles (f * ((List.range k).map fun j => swap (X j) (Y j)).prod) + k =
        numCycles f := by
  apply chain_merge_gen
  · intro k hk
    cases k with
    | zero => exact Or.inl h0
    | succ k' => exact Or.inr ⟨k', by omega, hstep k' (by omega)⟩
  · intro k hk
    rintro (h | ⟨j, hj, h⟩)
    · exact hdist k (by omega) n le_rfl (by omega) h
    · exact hdist k (by omega) j (by omega) (by omega) h

/-- 合并完 `f_n, f_0, …, f_{n-1}` 之后，最后一个对换 `swap (X n) (Y n)` 的两端已在同一个合并后的
圈里，把它劈开：总圈数 `+ n = 原圈数 + 1`，且 `X n`、`Y n` 最终不同圈。 -/
theorem chain_merge_final (f : Perm α) (X Y : ℕ → α) (n : ℕ)
    (h0 : f.SameCycle (X 0) (Y n))
    (hstep : ∀ k < n, f.SameCycle (X (k + 1)) (Y k))
    (hne : X n ≠ Y n)
    (hdist : ∀ i ≤ n, ∀ j ≤ n, i ≠ j → ¬ f.SameCycle (Y i) (Y j)) :
    numCycles (f * ((List.range (n + 1)).map fun j => swap (X j) (Y j)).prod) + n =
        numCycles f + 1 ∧
      ¬ (f * ((List.range (n + 1)).map fun j => swap (X j) (Y j)).prod).SameCycle (X n) (Y n) := by
  obtain ⟨hr, hc⟩ := chain_merge f X Y n h0 hstep hdist n le_rfl
  have hxU : mergedU f (Y n) Y n (X n) := by
    cases n with
    | zero => exact Or.inl h0
    | succ n' => exact Or.inr ⟨n', by omega, hstep n' (by omega)⟩
  have hyU : mergedU f (Y n) Y n (Y n) := Or.inl (SameCycle.refl _ _)
  simp only [range_succ_prod]
  generalize f * ((List.range n).map fun j => swap (X j) (Y j)).prod = g at hr hc ⊢
  have hg : g.SameCycle (X n) (Y n) := (hr _ _).2 (Or.inr ⟨hxU, hyU⟩)
  refine ⟨?_, not_sameCycle_mul_swap_of_sameCycle hne hg⟩
  rw [numCycles_mul_swap_of_sameCycle hne hg]
  omega

end Chain

/-! ## 1. 面置换的公式 -/

section Split

variable {D : Type*} [DecidableEq D] (M : CMap D)

/-- 两个组合地图的 `σ`、`α` 相同则相等。 -/
lemma eq_of_σ_α_eq {M N : CMap D} (hσ : M.σ = N.σ) (hα : M.α = N.α) : M = N := by
  obtain ⟨σ₁, α₁, _, _⟩ := M
  obtain ⟨σ₂, α₂, _, _⟩ := N
  simp only at hσ hα
  subst hσ hα
  rfl

lemma swap_mul_α (x y : D) : swap x y * M.α = M.α * swap (M.α x) (M.α y) := by
  rw [swap_mul_eq_mul_swap]
  simp [Perm.inv_def, α_symm_apply]

lemma prod_swap_mul_α (cs : List (D × D)) :
    (cs.map fun p => swap p.1 p.2).prod * M.α =
      M.α * (cs.map fun p => swap (M.α p.1) (M.α p.2)).prod := by
  induction cs with
  | nil => simp
  | cons p cs ih =>
    simp only [List.map_cons, List.prod_cons]
    rw [mul_assoc, ih, ← mul_assoc, swap_mul_α, mul_assoc]

/-- 切开后的面置换：`φ' = φ * ∏ swap (α c i) (α e i)`。 -/
theorem splitCorners_φ (cs : List (D × D)) :
    (M.splitCorners cs).φ = M.φ * (cs.map fun p => swap (M.α p.1) (M.α p.2)).prod := by
  show M.σ * (cs.map fun p => swap p.1 p.2).prod * M.α = M.σ * M.α * _
  rw [mul_assoc, prod_swap_mul_α, mul_assoc]

@[simp] lemma splitCorners_σ (cs : List (D × D)) :
    (M.splitCorners cs).σ = M.σ * (cs.map fun p => swap p.1 p.2).prod := rfl

/-! ## 2. 粘回 -/

lemma prod_swap_apply_of_not_mem (cs : List (D × D)) (z : D)
    (hz : z ∉ cs.flatMap fun p => [p.1, p.2]) : (cs.map fun p => swap p.1 p.2).prod z = z := by
  apply prod_map_swap_apply_of_forall_ne cs Prod.fst Prod.snd z
  intro p hp
  refine ⟨fun h => hz ?_, fun h => hz ?_⟩ <;>
    exact List.mem_flatMap.2 ⟨p, hp, by simp [h]⟩

lemma prod_swap_mul_self (cs : List (D × D)) (h : (cs.flatMap fun p => [p.1, p.2]).Nodup) :
    (cs.map fun p => swap p.1 p.2).prod * (cs.map fun p => swap p.1 p.2).prod = 1 := by
  induction cs with
  | nil => simp
  | cons p cs ih =>
    simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.nodup_cons,
      List.mem_cons, not_or] at h
    obtain ⟨⟨-, h1⟩, h2, h3⟩ := h
    simp only [List.map_cons, List.prod_cons]
    set P := (cs.map fun p => swap p.1 p.2).prod
    have hP1 : P p.1 = p.1 := prod_swap_apply_of_not_mem cs _ h1
    have hP2 : P p.2 = p.2 := prod_swap_apply_of_not_mem cs _ h2
    have hc : P * swap p.1 p.2 = swap p.1 p.2 * P := by
      rw [mul_swap_eq_swap_mul, hP1, hP2]
    rw [mul_assoc, ← mul_assoc P, hc, mul_assoc, ih h3, mul_one, swap_mul_self]

/-- 粘回：角对里出现的半边两两不同（对换两两不交）时，再切一次回到原图。 -/
theorem splitCorners_splitCorners (cs : List (D × D))
    (h : (cs.flatMap fun p => [p.1, p.2]).Nodup) :
    (M.splitCorners cs).splitCorners cs = M := by
  have hP := prod_swap_mul_self cs h
  obtain ⟨σ, α, h1, h2⟩ := M
  simp only [splitCorners, mul_assoc, hP, mul_one]

/-! ## 3. 单个角对 -/

lemma numV_eq_numCycles [Fintype D] : M.numV = numCycles M.σ := rfl
lemma numF_eq_numCycles [Fintype D] : M.numF = numCycles M.φ := rfl
@[simp] lemma splitCorners_numE (cs : List (D × D)) : (M.splitCorners cs).numE = M.numE := rfl

@[simp] lemma splitCorners_single_σ (c e : D) :
    (M.splitCorners [(c, e)]).σ = M.σ * swap c e := by
  simp

variable [Fintype D] {M}

/-- 单个角对把一个顶点劈成两个：顶点数加一。 -/
theorem numV_splitCorners_single {c e : D} (hne : c ≠ e) (h : M.σ.SameCycle c e) :
    (M.splitCorners [(c, e)]).numV = M.numV + 1 := by
  rw [numV_eq_numCycles, numV_eq_numCycles, splitCorners_single_σ]
  exact numCycles_mul_swap_of_sameCycle hne h

/-- 劈开后的旋转：`c` 转到 `σ e`，`e` 转到 `σ c`。 -/
lemma splitCorners_single_σ_left (c e : D) :
    (M.splitCorners [(c, e)]).σ c = M.σ e := by simp

lemma splitCorners_single_σ_right (c e : D) :
    (M.splitCorners [(c, e)]).σ e = M.σ c := by simp

/-- 劈开后 `c`、`e` 在不同顶点。 -/
theorem splitCorners_single_vert_ne {c e : D} (hne : c ≠ e) (h : M.σ.SameCycle c e) :
    (M.splitCorners [(c, e)]).vert c ≠ (M.splitCorners [(c, e)]).vert e := by
  rw [Ne, vert_eq_iff, splitCorners_single_σ]
  exact not_sameCycle_mul_swap_of_sameCycle hne h

/-- 劈开后 `c` 所在的顶点：从 `z` 沿 `σ` 往前走，在碰到 `e` 之前碰到 `c`。
即从 `σ e` 走到 `c` 的那一段。 -/
theorem splitCorners_single_vert_eq_left {c e : D} (hne : c ≠ e) (h : M.σ.SameCycle c e)
    (z : D) :
    (M.splitCorners [(c, e)]).vert z = (M.splitCorners [(c, e)]).vert c ↔
      ∃ m : ℕ, (M.σ ^ m) z = c ∧ ∀ k < m, (M.σ ^ k) z ≠ e := by
  rw [vert_eq_iff, splitCorners_single_σ]
  by_cases hz : M.σ.SameCycle z e
  · refine sameCycle_iff_first_hit (f := M.σ) (a := e) (b := c) hz
      (fun w _ hwe hwc => mul_swap_apply_of_ne hwc hwe) ?_
    intro h'
    exact not_sameCycle_mul_swap_of_sameCycle hne h h'.symm
  · have hzc : ¬ M.σ.SameCycle z c := fun h' => hz (h'.trans h)
    rw [sameCycle_mul_swap_iff_of_avoid hzc hz]
    constructor
    · intro h'; exact absurd h' hzc
    · rintro ⟨m, hm, -⟩
      exact absurd (sameCycle_iff_nat.2 ⟨m, hm⟩) hzc

/-- 劈开后 `e` 所在的顶点：从 `σ c` 走到 `e` 的那一段。 -/
theorem splitCorners_single_vert_eq_right {c e : D} (hne : c ≠ e) (h : M.σ.SameCycle c e)
    (z : D) :
    (M.splitCorners [(c, e)]).vert z = (M.splitCorners [(c, e)]).vert e ↔
      ∃ m : ℕ, (M.σ ^ m) z = e ∧ ∀ k < m, (M.σ ^ k) z ≠ c := by
  have e1 : M.splitCorners [(c, e)] = M.splitCorners [(e, c)] := by
    obtain ⟨σ, α, h1, h2⟩ := M
    simp [splitCorners, swap_comm]
  rw [e1]
  exact splitCorners_single_vert_eq_left hne.symm h.symm z

/-- 劈开前同在这个顶点的半边，劈开后落在两份之一。 -/
theorem splitCorners_single_vert_cases {c e : D} (hne : c ≠ e) (h : M.σ.SameCycle c e)
    {z : D} (hz : M.vert z = M.vert c) :
    (M.splitCorners [(c, e)]).vert z = (M.splitCorners [(c, e)]).vert c ∨
      (M.splitCorners [(c, e)]).vert z = (M.splitCorners [(c, e)]).vert e := by
  rw [vert_eq_iff, vert_eq_iff, splitCorners_single_σ]
  exact sameCycle_mul_swap_or hne h ((M.vert_eq_iff _ _).1 hz)

/-- 其余顶点不变。 -/
theorem splitCorners_single_vert_eq_iff_of_ne {c e : D} (h : M.σ.SameCycle c e) {z : D}
    (hz : M.vert z ≠ M.vert c) (w : D) :
    (M.splitCorners [(c, e)]).vert z = (M.splitCorners [(c, e)]).vert w ↔
      M.vert z = M.vert w := by
  rw [vert_eq_iff, vert_eq_iff, splitCorners_single_σ]
  rw [Ne, vert_eq_iff] at hz
  exact sameCycle_mul_swap_iff_of_avoid hz (fun h' => hz (h'.trans h.symm)) w

end Split

/-! ## 4、5. 沿简单闭曲线切开 -/

lemma natCast_inj_of_lt {n i j : ℕ} (hi : i < n + 1) (hj : j < n + 1)
    (h : (i : Fin (n + 1)) = (j : Fin (n + 1))) : i = j := by
  have := congrArg Fin.val h
  simpa [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] using this

namespace VFCurve

variable {D : Type*} [DecidableEq D] {M : CMap D} {n : ℕ} (S : M.VFCurve n)

lemma vert_inC (i : Fin (n + 1)) : M.vert (S.inC i) = S.vertex i := rfl

lemma vert_outC (i : Fin (n + 1)) : M.vert (S.outC i) = S.vertex i :=
  ((M.vert_eq_iff _ _).2 (S.same_vertex i)).symm

/-- 半边 `α (outC i)` 在第 `i` 个经过的面里。 -/
lemma face_α_outC (i : Fin (n + 1)) : M.face (M.α (S.outC i)) = S.face i :=
  (M.cornerFace_eq _).symm

/-- 半边 `α (inC i)` 在第 `i-1` 个经过的面里。 -/
lemma face_α_inC (i : Fin (n + 1)) : M.face (M.α (S.inC i)) = S.face (i - 1) := by
  rw [← M.cornerFace_eq]
  unfold VFCurve.face
  rw [S.same_face (i - 1), sub_add_cancel]

@[simp] lemma cut_α : S.cut.α = M.α := rfl

lemma pairs_map_swap :
    S.pairs.map (fun p => swap p.1 p.2) =
      (List.finRange (n + 1)).map fun i => swap (S.inC i) (S.outC i) := by
  simp only [pairs, List.map_map]
  rfl

lemma pairs_map_swap_α :
    S.pairs.map (fun p => swap (M.α p.1) (M.α p.2)) =
      (List.finRange (n + 1)).map fun i => swap (M.α (S.inC i)) (M.α (S.outC i)) := by
  simp only [pairs, List.map_map]
  rfl

lemma cut_σ :
    S.cut.σ = M.σ * ((List.finRange (n + 1)).map fun i => swap (S.inC i) (S.outC i)).prod := by
  rw [← pairs_map_swap]
  rfl

lemma cut_φ :
    S.cut.φ = M.φ *
      ((List.finRange (n + 1)).map fun i => swap (M.α (S.inC i)) (M.α (S.outC i))).prod := by
  rw [← pairs_map_swap_α]
  exact M.splitCorners_φ S.pairs

lemma cut_φ_range :
    S.cut.φ = M.φ * ((List.range (n + 1)).map fun j : ℕ =>
      swap (M.α (S.inC (j : Fin (n + 1)))) (M.α (S.outC (j : Fin (n + 1))))).prod := by
  rw [cut_φ, finRange_map_eq_range_map]

/-! ### 简单曲线经过的角两两不同 -/

variable {S}

lemma inC_injective (hS : S.IsSimple) : Injective S.inC := fun i j h =>
  hS.1 (by rw [← vert_inC, ← vert_inC, h])

lemma outC_injective (hS : S.IsSimple) : Injective S.outC := fun i j h =>
  hS.1 (by rw [← vert_outC, ← vert_outC, h])

lemma inC_ne_outC (hS : S.IsSimple) (i j : Fin (n + 1)) : S.inC i ≠ S.outC j := by
  intro h
  by_cases hij : i = j
  · subst hij
    exact S.ne i h
  · exact hij (hS.1 (by rw [← vert_inC, ← vert_outC, h]))

/-! ### 切开后的旋转与面置换在各点的值 -/

/-- 新角 `inC i`：切开后从 `inC i` 转到 `σ (outC i)`。 -/
theorem cut_σ_inC (hS : S.IsSimple) (i : Fin (n + 1)) : S.cut.σ (S.inC i) = M.σ (S.outC i) := by
  rw [cut_σ, mul_apply, prod_map_swap_apply_left (List.nodup_finRange _) (inC_injective hS)
    (outC_injective hS) (inC_ne_outC hS) (List.mem_finRange i)]

/-- 新角 `outC i`：切开后从 `outC i` 转到 `σ (inC i)`。 -/
theorem cut_σ_outC (hS : S.IsSimple) (i : Fin (n + 1)) : S.cut.σ (S.outC i) = M.σ (S.inC i) := by
  rw [cut_σ, mul_apply, prod_map_swap_apply_right (List.nodup_finRange _) (inC_injective hS)
    (outC_injective hS) (inC_ne_outC hS) (List.mem_finRange i)]

lemma cut_σ_of_ne {z : D} (hz : ∀ i, z ≠ S.inC i ∧ z ≠ S.outC i) : S.cut.σ z = M.σ z := by
  rw [cut_σ, mul_apply, prod_map_swap_apply_of_forall_ne _ _ _ _ (fun i _ => hz i)]

lemma cut_φ_α_inC (hS : S.IsSimple) (i : Fin (n + 1)) :
    S.cut.φ (M.α (S.inC i)) = M.φ (M.α (S.outC i)) := by
  rw [φ_apply, cut_α, α_α', cut_σ_inC hS, φ_apply, α_α']

lemma cut_φ_α_outC (hS : S.IsSimple) (i : Fin (n + 1)) :
    S.cut.φ (M.α (S.outC i)) = M.φ (M.α (S.inC i)) := by
  rw [φ_apply, cut_α, α_α', cut_σ_outC hS, φ_apply, α_α']

lemma cut_φ_of_ne {z : D} (hz : ∀ i, M.α z ≠ S.inC i ∧ M.α z ≠ S.outC i) :
    S.cut.φ z = M.φ z := by
  rw [φ_apply, cut_α, cut_σ_of_ne hz, φ_apply]

/-- 第 `i` 个经过的面 `f_i` 里，除 `α (outC i)` 与 `α (inC (i+1))` 外，`φ' = φ`。 -/
lemma cut_φ_agree_on_face (hS : S.IsSimple) (i : Fin (n + 1)) (w : D)
    (hw : M.φ.SameCycle (M.α (S.outC i)) w) (h1 : w ≠ M.α (S.outC i))
    (h2 : w ≠ M.α (S.inC (i + 1))) : S.cut.φ w = M.φ w := by
  have hface := (M.face_eq_iff _ _).2 hw
  rw [face_α_outC] at hface
  apply cut_φ_of_ne
  intro j
  constructor
  · intro hj
    have hw' : w = M.α (S.inC j) := by rw [← hj, α_α']
    rw [hw', face_α_inC] at hface
    apply h2
    rw [hw', hS.2 hface, sub_add_cancel]
  · intro hj
    have hw' : w = M.α (S.outC j) := by rw [← hj, α_α']
    rw [hw', face_α_outC] at hface
    apply h1
    rw [hw', hS.2 hface]

/-! ### 4. 计数 -/

variable [Fintype D]

/-- 切开后顶点数加 `n + 1`：每个经过的顶点劈成两个。 -/
theorem cut_numV (hS : S.IsSimple) : S.cut.numV = M.numV + (n + 1) := by
  rw [numV_eq_numCycles, numV_eq_numCycles, cut_σ, finRange_map_eq_range_map]
  apply numCycles_chain_split M.σ (fun j => S.inC (j : Fin (n + 1)))
    (fun j => S.outC (j : Fin (n + 1))) (n + 1)
  · intro j _
    exact S.ne _
  · intro j _
    exact S.same_vertex _
  · intro i hi j hj hij h
    exact hij (natCast_inj_of_lt hi hj (hS.1 ((M.vert_eq_iff _ _).2 h)))

lemma chain_hyps (hS : S.IsSimple) :
    M.φ.SameCycle (M.α (S.inC ((0 : ℕ) : Fin (n + 1)))) (M.α (S.outC ((n : ℕ) : Fin (n + 1)))) ∧
    (∀ k < n, M.φ.SameCycle (M.α (S.inC ((k + 1 : ℕ) : Fin (n + 1))))
      (M.α (S.outC ((k : ℕ) : Fin (n + 1))))) ∧
    M.α (S.inC ((n : ℕ) : Fin (n + 1))) ≠ M.α (S.outC ((n : ℕ) : Fin (n + 1))) ∧
    (∀ i ≤ n, ∀ j ≤ n, i ≠ j → ¬ M.φ.SameCycle (M.α (S.outC ((i : ℕ) : Fin (n + 1))))
      (M.α (S.outC ((j : ℕ) : Fin (n + 1))))) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h1 : ((n : ℕ) : Fin (n + 1)) + 1 = 0 := by simp
    rw [← M.face_eq_iff, ← M.cornerFace_eq, ← M.cornerFace_eq, S.same_face, h1]
    simp
  · intro k _
    rw [← M.face_eq_iff, ← M.cornerFace_eq, ← M.cornerFace_eq, S.same_face, Nat.cast_succ]
  · intro h
    exact S.ne _ (M.α.injective h)
  · intro i hi j hj hij h
    have := (M.face_eq_iff _ _).2 h
    rw [face_α_outC, face_α_outC] at this
    exact hij (natCast_inj_of_lt (by omega) (by omega) (hS.2 this))

/-- 切开后面数：`F' = F - (n+1) + 2`，写成 `F' + n + 1 = F + 2`。 -/
theorem cut_numF (hS : S.IsSimple) : S.cut.numF + n + 1 = M.numF + 2 := by
  obtain ⟨h0, hstep, hne, hdist⟩ := chain_hyps hS
  have := (chain_merge_final M.φ (fun j => M.α (S.inC (j : Fin (n + 1))))
    (fun j => M.α (S.outC (j : Fin (n + 1)))) n h0 hstep hne hdist).1
  rw [numF_eq_numCycles, numF_eq_numCycles, cut_φ_range]
  omega

/-- 切开后边数不变。 -/
theorem cut_numE : S.cut.numE = M.numE := rfl

/-- 切开后 Euler 示性数加 2。 -/
theorem cut_euler (hS : S.IsSimple) : S.cut.euler = M.euler + 2 := by
  have h1 := cut_numV hS
  have h2 : ((S.cut.numF : ℕ) : ℤ) + n + 1 = M.numF + 2 := by exact_mod_cast cut_numF hS
  unfold euler
  rw [cut_numE, h1]
  push_cast
  linarith

/-! ### 粘回 -/

/-- 沿简单闭曲线切开后，再按同一组角对切一次就粘回原图。 -/
theorem cut_splitCorners_pairs (hS : S.IsSimple) : S.cut.splitCorners S.pairs = M := by
  set P := ((List.finRange (n + 1)).map fun i => swap (S.inC i) (S.outC i)).prod with hP_def
  have hl : ∀ i, P (S.inC i) = S.outC i := fun i =>
    prod_map_swap_apply_left (List.nodup_finRange (n + 1)) (inC_injective hS)
      (outC_injective hS) (inC_ne_outC hS) (List.mem_finRange i)
  have hr : ∀ i, P (S.outC i) = S.inC i := fun i =>
    prod_map_swap_apply_right (List.nodup_finRange (n + 1)) (inC_injective hS)
      (outC_injective hS) (inC_ne_outC hS) (List.mem_finRange i)
  have hPP : P * P = 1 := by
    ext z
    simp only [mul_apply, one_apply]
    by_cases h : ∃ i, z = S.inC i ∨ z = S.outC i
    · obtain ⟨i, rfl | rfl⟩ := h
      · rw [hl, hr]
      · rw [hr, hl]
    · have hfix : P z = z := prod_map_swap_apply_of_forall_ne _ _ _ _
        (fun i _ => ⟨fun e => h ⟨i, Or.inl e⟩, fun e => h ⟨i, Or.inr e⟩⟩)
      rw [hfix, hfix]
  have hσ : S.cut.σ = M.σ * P := cut_σ S
  refine eq_of_σ_α_eq ?_ rfl
  rw [splitCorners_σ, pairs_map_swap, hσ, mul_assoc, ← hP_def, hPP, mul_one]

/-! ### 5. 切开后的面 -/

/-- 在 `f_i` 里沿 `φ'`：`α (inC i)` 与 `α (inC (i+1))` 同在一个新面。 -/
theorem cut_sameCycle_inC_succ (hS : S.IsSimple) (i : Fin (n + 1)) :
    S.cut.φ.SameCycle (M.α (S.inC i)) (M.α (S.inC (i + 1))) := by
  have hsc : M.φ.SameCycle (M.α (S.outC i)) (M.α (S.inC (i + 1))) := by
    rw [← M.face_eq_iff, face_α_outC, face_α_inC, add_sub_cancel_right]
  obtain ⟨m, hm, hmin⟩ := exists_hit_after M.φ hsc
  have hwalk : (S.cut.φ ^ m) (M.φ (M.α (S.outC i))) = M.α (S.inC (i + 1)) := by
    rw [pow_apply_eq_of_agree M.φ S.cut.φ _ m (fun k hk => cut_φ_agree_on_face hS i _
      ((SameCycle.refl _ _).apply_right.trans (sameCycle_pow_apply _ _ k))
      (hmin k hk).1 (hmin k hk).2), hm]
  have h1 : S.cut.φ.SameCycle (M.α (S.inC i)) (M.φ (M.α (S.outC i))) := by
    rw [← cut_φ_α_inC hS i]
    exact (SameCycle.refl _ _).apply_right
  exact h1.trans (sameCycle_iff_nat.2 ⟨m, hwalk⟩)

/-- 在 `f_i` 里沿 `φ'`：`α (outC (i+1))` 与 `α (outC i)` 同在一个新面。 -/
theorem cut_sameCycle_outC_succ (hS : S.IsSimple) (i : Fin (n + 1)) :
    S.cut.φ.SameCycle (M.α (S.outC (i + 1))) (M.α (S.outC i)) := by
  have hsc : M.φ.SameCycle (M.α (S.inC (i + 1))) (M.α (S.outC i)) := by
    rw [← M.face_eq_iff, face_α_outC, face_α_inC, add_sub_cancel_right]
  obtain ⟨m, hm, hmin⟩ := exists_hit_after M.φ hsc
  have hwalk : (S.cut.φ ^ m) (M.φ (M.α (S.inC (i + 1)))) = M.α (S.outC i) := by
    rw [pow_apply_eq_of_agree M.φ S.cut.φ _ m (fun k hk => cut_φ_agree_on_face hS i _
      (hsc.symm.trans ((SameCycle.refl _ _).apply_right.trans (sameCycle_pow_apply _ _ k)))
      (hmin k hk).2 (hmin k hk).1), hm]
  have h1 : S.cut.φ.SameCycle (M.α (S.outC (i + 1))) (M.φ (M.α (S.inC (i + 1)))) := by
    rw [← cut_φ_α_outC hS (i + 1)]
    exact (SameCycle.refl _ _).apply_right
  exact h1.trans (sameCycle_iff_nat.2 ⟨m, hwalk⟩)

lemma cut_sameCycle_inC_zero (hS : S.IsSimple) (k : ℕ) :
    S.cut.φ.SameCycle (M.α (S.inC 0)) (M.α (S.inC (k : Fin (n + 1)))) := by
  induction k with
  | zero => simpa using SameCycle.refl S.cut.φ (M.α (S.inC 0))
  | succ k ih =>
    rw [Nat.cast_succ]
    exact ih.trans (cut_sameCycle_inC_succ hS _)

lemma cut_sameCycle_outC_zero (hS : S.IsSimple) (k : ℕ) :
    S.cut.φ.SameCycle (M.α (S.outC 0)) (M.α (S.outC (k : Fin (n + 1)))) := by
  induction k with
  | zero => simpa using SameCycle.refl S.cut.φ (M.α (S.outC 0))
  | succ k ih =>
    rw [Nat.cast_succ]
    exact ih.trans (cut_sameCycle_outC_succ hS _).symm

/-- 全部半边 `α (inC i)` 在同一个新面里。 -/
theorem cut_sameCycle_inC (hS : S.IsSimple) (i j : Fin (n + 1)) :
    S.cut.φ.SameCycle (M.α (S.inC i)) (M.α (S.inC j)) := by
  have hi := cut_sameCycle_inC_zero hS i.val
  have hj := cut_sameCycle_inC_zero hS j.val
  rw [Fin.cast_val_eq_self] at hi hj
  exact hi.symm.trans hj

/-- 全部半边 `α (outC i)` 在同一个新面里。 -/
theorem cut_sameCycle_outC (hS : S.IsSimple) (i j : Fin (n + 1)) :
    S.cut.φ.SameCycle (M.α (S.outC i)) (M.α (S.outC j)) := by
  have hi := cut_sameCycle_outC_zero hS i.val
  have hj := cut_sameCycle_outC_zero hS j.val
  rw [Fin.cast_val_eq_self] at hi hj
  exact hi.symm.trans hj

/-- 两个新面不同。 -/
theorem cut_not_sameCycle_inC_outC (hS : S.IsSimple) (i j : Fin (n + 1)) :
    ¬ S.cut.φ.SameCycle (M.α (S.inC i)) (M.α (S.outC j)) := by
  obtain ⟨h0, hstep, hne, hdist⟩ := chain_hyps hS
  have hfin := (chain_merge_final M.φ (fun j => M.α (S.inC (j : Fin (n + 1))))
    (fun j => M.α (S.outC (j : Fin (n + 1)))) n h0 hstep hne hdist).2
  rw [← cut_φ_range] at hfin
  intro h
  exact hfin (((cut_sameCycle_inC hS _ _).trans h).trans (cut_sameCycle_outC hS _ _))

/-- 一个新面含全部新角 `inC i`。 -/
theorem cut_cornerFace_inC (hS : S.IsSimple) (i j : Fin (n + 1)) :
    S.cut.cornerFace (S.inC i) = S.cut.cornerFace (S.inC j) := by
  rw [cornerFace_eq, cornerFace_eq, face_eq_iff]
  exact cut_sameCycle_inC hS i j

/-- 另一个新面含全部新角 `outC i`。 -/
theorem cut_cornerFace_outC (hS : S.IsSimple) (i j : Fin (n + 1)) :
    S.cut.cornerFace (S.outC i) = S.cut.cornerFace (S.outC j) := by
  rw [cornerFace_eq, cornerFace_eq, face_eq_iff]
  exact cut_sameCycle_outC hS i j

/-- 两个新面不同。 -/
theorem cut_cornerFace_inC_ne_outC (hS : S.IsSimple) (i j : Fin (n + 1)) :
    S.cut.cornerFace (S.inC i) ≠ S.cut.cornerFace (S.outC j) := by
  rw [cornerFace_eq, cornerFace_eq, Ne, face_eq_iff]
  exact cut_not_sameCycle_inC_outC hS i j

/-- 新角 `inC i` 所在的新面也就是半边 `σ (outC i)` 所在的面。 -/
theorem cut_cornerFace_inC_eq_face (hS : S.IsSimple) (i : Fin (n + 1)) :
    S.cut.cornerFace (S.inC i) = S.cut.face (M.σ (S.outC i)) := by
  unfold cornerFace
  rw [cut_σ_inC hS]

/-- 新角 `outC i` 所在的新面也就是半边 `σ (inC i)` 所在的面。 -/
theorem cut_cornerFace_outC_eq_face (hS : S.IsSimple) (i : Fin (n + 1)) :
    S.cut.cornerFace (S.outC i) = S.cut.face (M.σ (S.inC i)) := by
  unfold cornerFace
  rw [cut_σ_outC hS]

/-- `S` 没经过的面原样保留。 -/
theorem cut_face_eq_iff_of_not_mem {z : D} (hz : ∀ i, M.face z ≠ S.face i) (w : D) :
    S.cut.face z = S.cut.face w ↔ M.face z = M.face w := by
  rw [face_eq_iff, face_eq_iff]
  apply sameCycle_iff_of_agree
  intro w' hw'
  have hf : M.face z = M.face w' := (M.face_eq_iff _ _).2 hw'
  apply cut_φ_of_ne
  intro j
  constructor
  · intro h
    have : w' = M.α (S.inC j) := by rw [← h, α_α']
    rw [this, face_α_inC] at hf
    exact hz _ hf
  · intro h
    have : w' = M.α (S.outC j) := by rw [← h, α_α']
    rw [this, face_α_outC] at hf
    exact hz _ hf

/-- `S` 经过的第 `i` 个面 `f_i` 里的半边 `z` 归入 `inC` 一侧，当且仅当从 `z` 沿 `φ` 往前走，
先碰到 `α (inC (i+1))`、后碰到 `α (outC i)`。 -/
theorem cut_face_eq_inC_iff (hS : S.IsSimple) {z : D} {i : Fin (n + 1)}
    (hz : M.face z = S.face i) :
    S.cut.face z = S.cut.cornerFace (S.inC 0) ↔
      ∃ m : ℕ, (M.φ ^ m) z = M.α (S.inC (i + 1)) ∧ ∀ k < m, (M.φ ^ k) z ≠ M.α (S.outC i) := by
  have hz' : M.φ.SameCycle z (M.α (S.outC i)) :=
    (M.face_eq_iff _ _).1 (hz.trans (face_α_outC S i).symm)
  rw [cut_cornerFace_inC hS 0 (i + 1), cornerFace_eq, face_eq_iff]
  exact sameCycle_iff_first_hit hz'
    (fun w hw h1 h2 => cut_φ_agree_on_face hS i w (hz'.symm.trans hw) h1 h2)
    (fun h => cut_not_sameCycle_inC_outC hS (i + 1) i h.symm)

/-- `f_i` 里的半边 `z` 归入 `outC` 一侧，当且仅当从 `z` 沿 `φ` 往前走，先碰到 `α (outC i)`、
后碰到 `α (inC (i+1))`。 -/
theorem cut_face_eq_outC_iff (hS : S.IsSimple) {z : D} {i : Fin (n + 1)}
    (hz : M.face z = S.face i) :
    S.cut.face z = S.cut.cornerFace (S.outC 0) ↔
      ∃ m : ℕ, (M.φ ^ m) z = M.α (S.outC i) ∧ ∀ k < m, (M.φ ^ k) z ≠ M.α (S.inC (i + 1)) := by
  have hz' : M.φ.SameCycle z (M.α (S.inC (i + 1))) := by
    apply (M.face_eq_iff _ _).1
    rw [hz, face_α_inC, add_sub_cancel_right]
  rw [cut_cornerFace_outC hS 0 i, cornerFace_eq, face_eq_iff]
  have hsc : M.φ.SameCycle (M.α (S.outC i)) (M.α (S.inC (i + 1))) := by
    rw [← M.face_eq_iff, face_α_outC, face_α_inC, add_sub_cancel_right]
  exact sameCycle_iff_first_hit hz'
    (fun w hw h1 h2 => cut_φ_agree_on_face hS i w (hsc.trans (hz'.symm.trans hw)) h2 h1)
    (fun h => cut_not_sameCycle_inC_outC hS (i + 1) i h)

/-- `S` 经过的面里的每个半边，切开后落在两个新面之一。 -/
theorem cut_face_of_mem (hS : S.IsSimple) {z : D} {i : Fin (n + 1)} (hz : M.face z = S.face i) :
    S.cut.face z = S.cut.cornerFace (S.inC 0) ∨ S.cut.face z = S.cut.cornerFace (S.outC 0) := by
  have hz' : M.φ.SameCycle z (M.α (S.outC i)) :=
    (M.face_eq_iff _ _).1 (hz.trans (face_α_outC S i).symm)
  obtain ⟨m, hm, hmin⟩ := exists_first_hit M.φ z (M.α (S.outC i)) (M.α (S.inC (i + 1)))
    (let ⟨m, hm⟩ := sameCycle_iff_nat.1 hz'; ⟨m, Or.inl hm⟩)
  rcases hm with hm | hm
  · exact Or.inr ((cut_face_eq_outC_iff hS hz).2 ⟨m, hm, fun k hk => (hmin k hk).2⟩)
  · exact Or.inl ((cut_face_eq_inC_iff hS hz).2 ⟨m, hm, fun k hk => (hmin k hk).1⟩)

/-- 两个新面都不是原来没被经过的面：没被经过的面里的半边不在两个新面里。 -/
theorem cut_face_ne_new_of_not_mem {z : D} (hz : ∀ i, M.face z ≠ S.face i) :
    S.cut.face z ≠ S.cut.cornerFace (S.inC 0) ∧ S.cut.face z ≠ S.cut.cornerFace (S.outC 0) := by
  rw [cornerFace_eq, cornerFace_eq, cut_α, Ne, Ne, cut_face_eq_iff_of_not_mem hz,
    cut_face_eq_iff_of_not_mem hz, face_α_inC, face_α_outC]
  exact ⟨hz _, hz _⟩

end VFCurve

/-! ## 6. 沿简单弧切开 -/

lemma natCast_eq_castSucc {m j : ℕ} (hj : j < m) :
    ((j : ℕ) : Fin (m + 1)) = (⟨j, hj⟩ : Fin m).castSucc :=
  Fin.ext (by rw [Fin.val_natCast, Nat.mod_eq_of_lt (by omega)]; rfl)

lemma natCast_succ_eq_succ {m j : ℕ} (hj : j < m) :
    ((j + 1 : ℕ) : Fin (m + 1)) = (⟨j, hj⟩ : Fin m).succ :=
  Fin.ext (by rw [Fin.val_natCast, Nat.mod_eq_of_lt (by omega)]; rfl)

namespace VFArc

variable {D : Type*} [DecidableEq D] {M : CMap D} {bL bR : M.Face} {m : ℕ}
  (A : M.VFArc bL bR m)

lemma vert_inC (i : Fin (m + 1)) : M.vert (A.inC i) = A.vertex i := rfl

lemma vert_outC (i : Fin (m + 1)) : M.vert (A.outC i) = A.vertex i :=
  ((M.vert_eq_iff _ _).2 (A.same_vertex i)).symm

lemma face_α_inC_zero : M.face (M.α (A.inC 0)) = bL := by
  rw [← M.cornerFace_eq]
  exact A.start

lemma face_α_inC_succ (i : Fin m) : M.face (M.α (A.inC i.succ)) = A.innerFace i := by
  rw [← M.cornerFace_eq, ← A.same_face]
  rfl

lemma face_α_outC_castSucc (i : Fin m) :
    M.face (M.α (A.outC i.castSucc)) = A.innerFace i :=
  (M.cornerFace_eq _).symm

lemma face_α_outC_last : M.face (M.α (A.outC (Fin.last m))) = bR := by
  rw [← M.cornerFace_eq]
  exact A.stop

@[simp] lemma cut_α : A.cut.α = M.α := rfl

lemma pairs_map_swap :
    A.pairs.map (fun p => swap p.1 p.2) =
      (List.finRange (m + 1)).map fun i => swap (A.inC i) (A.outC i) := by
  simp only [pairs, List.map_map]
  rfl

lemma pairs_map_swap_α :
    A.pairs.map (fun p => swap (M.α p.1) (M.α p.2)) =
      (List.finRange (m + 1)).map fun i => swap (M.α (A.inC i)) (M.α (A.outC i)) := by
  simp only [pairs, List.map_map]
  rfl

lemma cut_σ :
    A.cut.σ = M.σ * ((List.finRange (m + 1)).map fun i => swap (A.inC i) (A.outC i)).prod := by
  rw [← pairs_map_swap]
  rfl

lemma cut_φ_range :
    A.cut.φ = M.φ * ((List.range (m + 1)).map fun j : ℕ =>
      swap (M.α (A.inC (j : Fin (m + 1)))) (M.α (A.outC (j : Fin (m + 1))))).prod := by
  rw [← finRange_map_eq_range_map (g := fun i => swap (M.α (A.inC i)) (M.α (A.outC i))),
    ← pairs_map_swap_α]
  exact M.splitCorners_φ A.pairs

/-- 半边 `z` 在弧经过的面里：`bL`、`bR` 或某个内部面。 -/
def OnFace (z : D) : Prop :=
  M.face z = bL ∨ M.face z = bR ∨ ∃ i, M.face z = A.innerFace i

lemma face_α_outC_nat {j : ℕ} (hj : j < m) :
    M.face (M.α (A.outC (j : Fin (m + 1)))) = A.innerFace ⟨j, hj⟩ := by
  rw [natCast_eq_castSucc hj, face_α_outC_castSucc]

lemma face_α_outC_nat_last : M.face (M.α (A.outC (m : Fin (m + 1)))) = bR := by
  rw [Fin.natCast_eq_last, face_α_outC_last]

lemma face_α_inC_nat_succ {j : ℕ} (hj : j < m) :
    M.face (M.α (A.inC ((j + 1 : ℕ) : Fin (m + 1)))) = A.innerFace ⟨j, hj⟩ := by
  rw [natCast_succ_eq_succ hj, face_α_inC_succ]

variable {A}

lemma mergedU_iff_onFace (z : D) :
    mergedU M.φ (M.α (A.inC 0)) (fun j : ℕ => M.α (A.outC (j : Fin (m + 1)))) (m + 1) z ↔
      A.OnFace z := by
  unfold mergedU OnFace
  rw [← M.face_eq_iff, face_α_inC_zero]
  apply or_congr Iff.rfl
  constructor
  · rintro ⟨j, hj, h⟩
    rw [← M.face_eq_iff] at h
    rcases Nat.lt_or_ge j m with hjm | hjm
    · exact Or.inr ⟨_, h.trans (A.face_α_outC_nat hjm)⟩
    · obtain rfl : j = m := by omega
      exact Or.inl (h.trans A.face_α_outC_nat_last)
  · rintro (h | ⟨i, h⟩)
    · exact ⟨m, by omega, (M.face_eq_iff _ _).1 (h.trans A.face_α_outC_nat_last.symm)⟩
    · refine ⟨i.val, by omega, (M.face_eq_iff _ _).1 (h.trans ?_)⟩
      rw [A.face_α_outC_nat i.isLt]

lemma chain_hyps (hA : A.IsSimple) :
    (∀ k < m + 1, mergedU M.φ (M.α (A.inC 0)) (fun j : ℕ => M.α (A.outC (j : Fin (m + 1)))) k
      (M.α (A.inC (k : Fin (m + 1))))) ∧
    (∀ k < m + 1, ¬ mergedU M.φ (M.α (A.inC 0)) (fun j : ℕ => M.α (A.outC (j : Fin (m + 1)))) k
      (M.α (A.outC (k : Fin (m + 1))))) := by
  obtain ⟨-, hinj, hne, hLR⟩ := hA
  refine ⟨fun k hk => ?_, fun k hk => ?_⟩
  · cases k with
    | zero =>
      left
      simpa using SameCycle.refl M.φ (M.α (A.inC 0))
    | succ k =>
      right
      refine ⟨k, by omega, (M.face_eq_iff _ _).1 ?_⟩
      rw [A.face_α_inC_nat_succ (by omega), A.face_α_outC_nat (by omega)]
  · rintro (h | ⟨j, hj, h⟩)
    · rw [← M.face_eq_iff, face_α_inC_zero] at h
      rcases Nat.lt_or_ge k m with hkm | hkm
      · rw [A.face_α_outC_nat hkm] at h
        exact (hne _).1 h
      · obtain rfl : k = m := by omega
        rw [A.face_α_outC_nat_last] at h
        exact hLR h.symm
    · rw [← M.face_eq_iff] at h
      simp only at h
      rw [A.face_α_outC_nat (show j < m by omega)] at h
      rcases Nat.lt_or_ge k m with hkm | hkm
      · rw [A.face_α_outC_nat hkm] at h
        have := congrArg Fin.val (hinj h)
        simp only at this
        omega
      · obtain rfl : k = m := by omega
        rw [A.face_α_outC_nat_last] at h
        exact (hne _).2 h.symm

variable [Fintype D]

/-- 沿简单弧切开后顶点数加 `m + 1`。 -/
theorem cut_numV (hA : A.IsSimple) : A.cut.numV = M.numV + (m + 1) := by
  rw [numV_eq_numCycles, numV_eq_numCycles, cut_σ, finRange_map_eq_range_map]
  apply numCycles_chain_split M.σ (fun j => A.inC (j : Fin (m + 1)))
    (fun j => A.outC (j : Fin (m + 1))) (m + 1)
  · intro j _
    exact A.ne _
  · intro j _
    exact A.same_vertex _
  · intro i hi j hj hij h
    exact hij (natCast_inj_of_lt hi hj (hA.1 ((M.vert_eq_iff _ _).2 h)))

/-- 沿简单弧切开后的面：两个面同属一面，当且仅当原来就同面，或者两者都在弧经过的面
（`bL`、`bR`、各内部面）里——这些面合并成一个新边界面，其余面原样保留。 -/
theorem cut_face_eq_iff (hA : A.IsSimple) (z w : D) :
    A.cut.face z = A.cut.face w ↔ M.face z = M.face w ∨ (A.OnFace z ∧ A.OnFace w) := by
  obtain ⟨hX, hY⟩ := chain_hyps hA
  rw [face_eq_iff, face_eq_iff, cut_φ_range,
    ((chain_merge_gen M.φ (M.α (A.inC 0)) (fun j : ℕ => M.α (A.inC (j : Fin (m + 1))))
      (fun j : ℕ => M.α (A.outC (j : Fin (m + 1)))) (m + 1) hX hY) (m + 1) le_rfl).1 z w,
    mergedU_iff_onFace, mergedU_iff_onFace]

/-- 沿简单弧切开后面数减 `m + 1`：`m + 1` 个对换依次把 `bL`、各内部面、`bR` 并成一个面。 -/
theorem cut_numF (hA : A.IsSimple) : A.cut.numF + (m + 1) = M.numF := by
  obtain ⟨hX, hY⟩ := chain_hyps hA
  rw [numF_eq_numCycles, numF_eq_numCycles, cut_φ_range]
  exact ((chain_merge_gen M.φ (M.α (A.inC 0)) (fun j : ℕ => M.α (A.inC (j : Fin (m + 1))))
    (fun j : ℕ => M.α (A.outC (j : Fin (m + 1)))) (m + 1) hX hY) (m + 1) le_rfl).2

/-- 切开后边数不变。 -/
theorem cut_numE : A.cut.numE = M.numE := rfl

/-- 沿简单弧切开后 Euler 示性数不变。 -/
theorem cut_euler (hA : A.IsSimple) : A.cut.euler = M.euler := by
  have h1 := cut_numV hA
  have h2 : ((A.cut.numF : ℕ) : ℤ) + (m + 1) = M.numF := by exact_mod_cast cut_numF hA
  unfold euler
  rw [cut_numE, h1]
  push_cast
  linarith

/-- 新边界面（合并后的面）含原 `bL`、`bR` 以及各内部面的全部半边。 -/
theorem cut_face_eq_bnd (hA : A.IsSimple) {z : D} (hz : A.OnFace z) :
    A.cut.face z = A.cut.cornerFace (A.inC 0) := by
  rw [cornerFace_eq, cut_α, cut_face_eq_iff hA]
  exact Or.inr ⟨hz, Or.inl A.face_α_inC_zero⟩

theorem cut_face_eq_bnd_of_bL (hA : A.IsSimple) {z : D} (hz : M.face z = bL) :
    A.cut.face z = A.cut.cornerFace (A.inC 0) :=
  cut_face_eq_bnd hA (Or.inl hz)

theorem cut_face_eq_bnd_of_bR (hA : A.IsSimple) {z : D} (hz : M.face z = bR) :
    A.cut.face z = A.cut.cornerFace (A.inC 0) :=
  cut_face_eq_bnd hA (Or.inr (Or.inl hz))

theorem cut_face_eq_bnd_of_inner (hA : A.IsSimple) {z : D} {i : Fin m}
    (hz : M.face z = A.innerFace i) : A.cut.face z = A.cut.cornerFace (A.inC 0) :=
  cut_face_eq_bnd hA (Or.inr (Or.inr ⟨i, hz⟩))

/-- 新边界面恰由弧经过的面的半边组成。 -/
theorem cut_face_eq_bnd_iff (hA : A.IsSimple) (z : D) :
    A.cut.face z = A.cut.cornerFace (A.inC 0) ↔ A.OnFace z := by
  refine ⟨fun h => ?_, cut_face_eq_bnd hA⟩
  rw [cornerFace_eq, cut_α, cut_face_eq_iff hA, face_α_inC_zero] at h
  rcases h with h | ⟨h, -⟩
  · exact Or.inl h
  · exact h

/-- 弧没经过的面原样保留。 -/
theorem cut_face_eq_iff_of_not_onFace (hA : A.IsSimple) {z : D} (hz : ¬ A.OnFace z) (w : D) :
    A.cut.face z = A.cut.face w ↔ M.face z = M.face w := by
  rw [cut_face_eq_iff hA]
  tauto

end VFArc

end CMap

end GNW
