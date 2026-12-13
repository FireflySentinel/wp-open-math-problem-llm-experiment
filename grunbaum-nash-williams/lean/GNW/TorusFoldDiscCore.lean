module

public import GNW.TorusLevel
public import GNW.DiscLemma2Defs

@[expose] public section

/-!
# 盘上折返见证的证明（PROOF.md 4.1 的盘内部分）

`GNW.Disc.fd_exists_fold_witness` 与 GNW/TorusFoldDisc.lean 的 `exists_fold_witness` 陈述相同。

* `f` 的层：`F` 恰是 `f` 各层的并；一个点处 `F` 的半边层号相同。
* 面高 `g := max (lo) (min (hi) (extend val))`，`lo = f − 2·[f ≥ c+s]`，`hi = f − 2·[f ≥ c+e]`，
  `val` 是折返后的段值；`g` 在盘边段上取 `val`。
* 外段 `O`：`F` 中层号 `< c+s` 或 `> c+e` 的半边；`O` 碰到的点处 `g` 的层半边都在 `O` 中。
* 段内各对：`g` 的层去掉 `O` 后，只有新对两端奇度，取其间的简单路径。
* `F' := O ∪ (各层路径的并)`。
-/

open Equiv Function

namespace GNW

namespace CMap

variable {D : Type*} [Fintype D] [DecidableEq D] (M : CMap D)

/-- 奇偶性给出可达：`α` 封闭的半边集 `L` 中，若只有 `x`、`y` 两点度数为奇数，则 `x` 沿 `L` 可达 `y`。 -/
theorem fReach_of_parity {L : Finset D} (hL : ∀ d ∈ L, M.α d ∈ L) {x y : M.Vertex} (hxy : x ≠ y)
    (hpar : ∀ v, ((M.degIn L v : ℕ) : ZMod 2) = (if v = x then 1 else 0) + (if v = y then 1 else 0)) :
    M.FReach L x y := by
  classical
  set C := Finset.univ.filter fun v => M.FReach L x v with hC
  set E := L.filter fun d => M.vert d ∈ C with hE
  have hEeven : ((E.card : ℕ) : ZMod 2) = 0 := by
    rw [Finset.card_eq_sum_ones, Nat.cast_sum]
    refine Finset.sum_involution (fun d _ => M.α d) ?_ ?_ ?_ ?_
    · intro d _; simp only [Nat.cast_one]; decide
    · intro d _ _; exact M.α_ne d
    · intro d hd
      simp only [E, C, Finset.mem_filter, Finset.mem_univ, true_and] at hd ⊢
      exact ⟨hL d hd.1, hd.2.tail ⟨d, hd.1, rfl, rfl⟩⟩
    · intro d _; simp
  have hsum : E.card = ∑ v ∈ C, M.degIn L v := by
    rw [Finset.card_eq_sum_card_fiberwise (s := E) (f := M.vert) (t := C)
      (fun d hd => (Finset.mem_filter.1 (Finset.mem_coe.1 hd)).2)]
    refine Finset.sum_congr rfl fun v hv => ?_
    rw [CMap.degIn_eq_card, hE, Finset.filter_filter]
    congr 1
    ext d
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨h1, -, h3⟩; exact ⟨h1, h3⟩
    · rintro ⟨h1, h3⟩; exact ⟨h1, h3 ▸ hv, h3⟩
  rw [hsum, Nat.cast_sum] at hEeven
  simp only [hpar, Finset.sum_add_distrib, Finset.sum_ite_eq'] at hEeven
  have hxC : x ∈ C := by simp [C]; exact Relation.ReflTransGen.refl
  by_contra hyC
  have hyC' : y ∉ C := by simpa [C] using hyC
  simp only [hxC, hyC', ite_true, ite_false] at hEeven
  exact absurd hEeven (by decide)

omit [Fintype D] [DecidableEq D] in
/-- 可达性的限制：沿 `A` 走时若不变量 `I` 保证每一步都在 `B` 中，则也沿 `B` 可达。 -/
lemma fd_fReach_restrict {A B : Finset D} (I : M.Vertex → Prop)
    (hstep : ∀ d ∈ A, I (M.vert d) → d ∈ B ∧ I (M.head d)) {u w : M.Vertex}
    (hu : I u) (h : M.FReach A u w) : M.FReach B u w ∧ I w := by
  induction h with
  | refl => exact ⟨Relation.ReflTransGen.refl, hu⟩
  | tail _ hst ih =>
    obtain ⟨d, hd, rfl, rfl⟩ := hst
    obtain ⟨ih1, ih2⟩ := ih
    obtain ⟨hB, hI⟩ := hstep d hd ih2
    exact ⟨ih1.tail ⟨d, hB, rfl, rfl⟩, hI⟩

lemma fd_degIn_eq_zero_iff {A : Finset D} {v : M.Vertex} :
    M.degIn A v = 0 ↔ ∀ d ∈ A, M.vert d ≠ v := by
  rw [degIn_eq_card, Finset.card_eq_zero, Finset.filter_eq_empty_iff]

lemma fd_degIn_ne_zero {A : Finset D} {d : D} (hd : d ∈ A) : M.degIn A (M.vert d) ≠ 0 := by
  rw [degIn_eq_card]
  exact Finset.card_ne_zero.2 ⟨d, Finset.mem_filter.2 ⟨hd, rfl⟩⟩

lemma fd_eq_of_fReach {A : Finset D} {u w : M.Vertex} (h0 : M.degIn A u = 0)
    (h : M.FReach A u w) : w = u :=
  (M.fd_fReach_restrict (B := A) (fun x => x = u)
    (fun d hd hv => ((M.fd_degIn_eq_zero_iff.1 h0) d hd hv).elim) rfl h).2

omit [Fintype D] [DecidableEq D] in
lemma fd_vert_σ_pow (k : ℕ) (d : D) : M.vert ((M.σ ^ k) d) = M.vert d := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', Perm.mul_apply, M.vert_σ, ih]

omit [Fintype D] [DecidableEq D] in
lemma fd_vert_σ_symm (d : D) : M.vert (M.σ.symm d) = M.vert d := by
  conv_rhs => rw [← M.σ.apply_symm_apply d]
  rw [M.vert_σ]

/-- 简单路径上各点的度至多二。 -/
lemma fd_path_deg_le {L Q : Finset D} {x y : M.Vertex} (h : M.IsSimplePathIn L Q x y)
    (v : M.Vertex) : M.degIn Q v ≤ 2 := by
  by_cases hx : v = x
  · rw [hx, h.deg_x]; omega
  by_cases hy : v = y
  · rw [hy, h.deg_y]; omega
  rcases h.deg_mid v hx hy with h' | h' <;> omega

end CMap

/-- 平行列的段值：第 `j` 段（端点 `t j` 与 `t (j+1)` 之间）的槽号。`p` 链（`j < K`）上为 `j + 1`，
`q` 链上为 `2K + e1 − 1 − j`，最后一段（`s_T` 与 `p_1` 之间）为 `0`。 -/
def stripVal (Kk e1 j : ℕ) : ℤ :=
  if j < Kk then (j : ℤ) + 1 else if j < 2 * Kk + e1 then (2 * Kk + e1 : ℤ) - 1 - j else 0

/-- 折返后的段值（PROOF.md (5)）。 -/
def foldVal (Kk e1 s e j : ℕ) : ℤ :=
  if j < Kk then (j : ℤ) + 1 - (if s ≤ j + 1 then 2 else 0)
  else if j < 2 * Kk + e1 then
    ((2 * Kk + e1 : ℤ) - 1 - j) - (if (e : ℤ) ≤ (2 * Kk + e1 : ℤ) - 1 - j then 2 else 0)
  else 0

/-! ## 算术部分 -/

/-- `x ↦ x − 2·[x ≥ m]`。 -/
def fdShift (m x : ℤ) : ℤ := if m ≤ x then x - 2 else x

/-- 前一个端点的编号。 -/
def fdPrev (n k : ℕ) : ℕ := if k = 0 then n - 1 else k - 1

/-- 段外的 `p_i`、`q_i`（`i < s` 或 `i > e`）。 -/
def fdOuter (Kk e1 s e k : ℕ) : Prop :=
  (k < Kk ∧ (k + 1 < s ∨ e < k + 1)) ∨
    (Kk + e1 ≤ k ∧ k < 2 * Kk + e1 ∧ (2 * Kk + e1 - k < s ∨ e < 2 * Kk + e1 - k))

/-- 略过点 `s_B`、`s_T`。 -/
def fdFixed (Kk e1 k : ℕ) : Prop := (Kk ≤ k ∧ k < Kk + e1) ∨ 2 * Kk + e1 ≤ k

/-- `p_i`、`q_i` 在 `f` 中跨过的层（减去 `c`）：`i`。 -/
def fdLevF (Kk e1 k : ℕ) : ℤ := if k < Kk then (k : ℤ) + 1 else (2 * Kk + e1 : ℤ) - k

/-- 段内端点在 `g` 中跨过的层（减去 `c`）。 -/
def fdLevG (Kk e1 s e k : ℕ) : ℤ :=
  if k < Kk then (if k ≤ s then (s : ℤ) - 1 else (k : ℤ) - 1)
  else (if (e : ℤ) - 1 ≤ (2 * Kk + e1 : ℤ) - k then (e : ℤ) - 1 else (2 * Kk + e1 : ℤ) - k)

section FoldArith

variable {Kk e1 e2 s e k : ℕ}

lemma fd_classify (heK : e ≤ Kk) (hk : k < 2 * Kk + e1 + e2) :
    InBlock Kk e1 s e k ∨ fdOuter Kk e1 s e k ∨ fdFixed Kk e1 k := by
  unfold InBlock fdOuter fdFixed; omega

lemma fd_levF_step (he1 : e1 ≤ 1) (he2 : e2 ≤ 1) (hK : 1 ≤ Kk) (hk : k < 2 * Kk + e1 + e2)
    (h : ¬ fdFixed Kk e1 k) (c : ℤ) :
    Disc.IsStep (c + fdLevF Kk e1 k) (c + stripVal Kk e1 (fdPrev (2 * Kk + e1 + e2) k))
      (c + stripVal Kk e1 k) := by
  unfold fdFixed at h
  unfold Disc.IsStep fdLevF stripVal fdPrev
  split_ifs <;> omega

lemma fd_block_levF (hs : 1 ≤ s) (hse : s < e) (heK : e ≤ Kk) (h : InBlock Kk e1 s e k) :
    ¬ fdFixed Kk e1 k ∧ (s : ℤ) ≤ fdLevF Kk e1 k ∧ fdLevF Kk e1 k ≤ e := by
  unfold InBlock at h
  unfold fdFixed fdLevF
  refine ⟨by omega, ?_⟩
  split_ifs <;> omega

lemma fd_outer_facts (hs : 1 ≤ s) (hse : s < e) (heK : e ≤ Kk) (h : fdOuter Kk e1 s e k) :
    ¬ fdFixed Kk e1 k ∧ ¬ InBlock Kk e1 s e k ∧ (fdLevF Kk e1 k < s ∨ (e : ℤ) < fdLevF Kk e1 k) := by
  unfold fdOuter at h
  unfold fdFixed InBlock fdLevF
  refine ⟨by omega, by omega, ?_⟩
  split_ifs <;> omega

lemma fd_fixed_facts (he1 : e1 ≤ 1) (he2 : e2 ≤ 1) (hs : 1 ≤ s) (hse : s < e) (heK : e ≤ Kk)
    (hk : k < 2 * Kk + e1 + e2) (h : fdFixed Kk e1 k) :
    stripVal Kk e1 (fdPrev (2 * Kk + e1 + e2) k) = stripVal Kk e1 k ∧
    (stripVal Kk e1 k < s ∨ (e : ℤ) ≤ stripVal Kk e1 k) ∧
    foldVal Kk e1 s e (fdPrev (2 * Kk + e1 + e2) k) = foldVal Kk e1 s e k ∧
    stripNat Kk e1 k = k ∧ ¬ InBlock Kk e1 s e k := by
  unfold fdFixed at h
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold stripVal fdPrev; split_ifs <;> omega
  · unfold stripVal; split_ifs <;> omega
  · unfold foldVal fdPrev; split_ifs <;> omega
  · unfold stripNat; split_ifs <;> omega
  · unfold InBlock; omega

lemma fd_block_levG (he1 : e1 ≤ 1) (he2 : e2 ≤ 1) (hs : 1 ≤ s) (hse : s < e) (heK : e ≤ Kk)
    (hk : k < 2 * Kk + e1 + e2) (h : InBlock Kk e1 s e k) (c t : ℤ) :
    Disc.IsStep t (c + foldVal Kk e1 s e (fdPrev (2 * Kk + e1 + e2) k)) (c + foldVal Kk e1 s e k) ↔
      t = c + fdLevG Kk e1 s e k := by
  unfold InBlock at h
  unfold Disc.IsStep fdLevG foldVal fdPrev
  split_ifs <;> constructor <;> intro h' <;> omega

set_option maxHeartbeats 2000000 in
lemma fd_block_sfn (hs : 1 ≤ s) (hse : s < e) (heK : e ≤ Kk)
    (hk : k < 2 * Kk + e1 + e2) (h : InBlock Kk e1 s e k) :
    InBlock Kk e1 s e (stripFoldNat Kk e1 s e k) ∧ stripFoldNat Kk e1 s e k ≠ k ∧
      fdLevG Kk e1 s e (stripFoldNat Kk e1 s e k) = fdLevG Kk e1 s e k := by
  generalize hy : stripFoldNat Kk e1 s e k = y
  unfold stripFoldNat stripNat at hy
  unfold InBlock at h ⊢
  unfold fdLevG
  refine ⟨?_, ?_, ?_⟩
  · split_ifs at hy <;> omega
  · split_ifs at hy <;> omega
  · split_ifs at hy <;> subst hy <;> split_ifs <;> omega

set_option maxHeartbeats 1000000 in
lemma fd_block_pair (hs : 1 ≤ s) (hse : s < e) (heK : e ≤ Kk)
    (h : InBlock Kk e1 s e k) {k' : ℕ} (h' : InBlock Kk e1 s e k')
    (hl : fdLevG Kk e1 s e k = fdLevG Kk e1 s e k') :
    k' = k ∨ k' = stripFoldNat Kk e1 s e k := by
  unfold InBlock at h h'
  generalize hy : stripFoldNat Kk e1 s e k = y
  unfold stripFoldNat stripNat at hy
  unfold fdLevG at hl
  split_ifs at hl <;> split_ifs at hy <;> omega

lemma fd_nonblock_sfn (hs : 1 ≤ s) (hse : s < e) (heK : e ≤ Kk) (h : ¬ InBlock Kk e1 s e k) :
    stripFoldNat Kk e1 s e k = stripNat Kk e1 k := by
  unfold InBlock at h
  unfold stripFoldNat
  split_ifs <;> omega

lemma fd_nonfixed_stripNat (hk : k < 2 * Kk + e1 + e2) (h : ¬ fdFixed Kk e1 k) :
    stripNat Kk e1 k ≠ k := by
  unfold fdFixed at h
  unfold stripNat
  split_ifs <;> omega

lemma fd_gap_bounds (hs : 1 ≤ s) (hse : s < e) (heK : e ≤ Kk) (j : ℕ) (c : ℤ) :
    fdShift (c + s) (c + stripVal Kk e1 j) ≤ c + foldVal Kk e1 s e j ∧
    c + foldVal Kk e1 s e j ≤ fdShift (c + e) (c + stripVal Kk e1 j) := by
  unfold fdShift stripVal foldVal
  constructor <;> split_ifs <;> omega

lemma fd_foldVal_dist (hs : 1 ≤ s) (hse : s < e) (heK : e ≤ Kk) {i j : ℕ} {Dd : ℤ}
    (h : |stripVal Kk e1 i - stripVal Kk e1 j| ≤ Dd)
    (hx : i < Kk → Kk ≤ j → j < 2 * Kk + e1 → s ≤ i + 1 → i + 1 ≤ 2 * Kk + e1 - 1 - j →
      2 * Kk + e1 - 1 - j < e → ((2 * Kk + e1 - 1 - j : ℕ) : ℤ) - ((i + 1 : ℕ) : ℤ) + 2 ≤ Dd)
    (hy : j < Kk → Kk ≤ i → i < 2 * Kk + e1 → s ≤ j + 1 → j + 1 ≤ 2 * Kk + e1 - 1 - i →
      2 * Kk + e1 - 1 - i < e → ((2 * Kk + e1 - 1 - i : ℕ) : ℤ) - ((j + 1 : ℕ) : ℤ) + 2 ≤ Dd) :
    |foldVal Kk e1 s e i - foldVal Kk e1 s e j| ≤ Dd := by
  rw [abs_le] at h ⊢
  unfold stripVal at h
  unfold foldVal
  split_ifs at h ⊢ <;> omega

end FoldArith

namespace Disc

variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D} (K : Disc M)

lemma fd_prev_val (k : Fin K.n) : (K.prev k : ℕ) = if (k : ℕ) = 0 then K.n - 1 else k - 1 := by
  have hn := K.n_pos
  have hk := k.isLt
  show ((k : ℕ) + K.n - 1) % K.n = _
  split_ifs with h
  · rw [h, zero_add]; exact Nat.mod_eq_of_lt (by omega)
  · rw [show (k : ℕ) + K.n - 1 = (k - 1) + K.n by omega, Nat.add_mod_right]
    exact Nat.mod_eq_of_lt (by omega)

lemma fd_gap_congr {a : ℕ} (h : a < K.n) {i : Fin K.n} (hai : a = i) : K.gap ⟨a, h⟩ = K.gap i := by
  subst hai; rfl

variable {K} in
lemma IsLip.fd_shift {f : M.Face → ℤ} (hf : K.IsLip f) (m : ℤ) :
    K.IsLip fun X => fdShift m (f X) := by
  intro c c' hcc hc
  have h := hf c c' hcc hc
  simp only [fdShift]
  rw [abs_le] at h ⊢
  split_ifs <;> constructor <;> omega

lemma fd_level_eq {f : M.Face → ℤ} (hf : K.IsLip f) {F : Finset D}
    (hJ : ∀ d, d ∈ F ↔ ∃ t, d ∈ K.layer f t) {d d' : D} (hd : d ∈ F) (hd' : d' ∈ F)
    (hv : M.vert d = M.vert d') : M.level f d = M.level f d' := by
  obtain ⟨t, ht⟩ := (hJ d).1 hd
  obtain ⟨t', ht'⟩ := (hJ d').1 hd'
  rw [K.level_of_mem_layer ht, K.level_of_mem_layer ht']
  exact K.layer_unique hf (M.fd_degIn_ne_zero ht) (by rw [hv]; exact M.fd_degIn_ne_zero ht')

/-- 端点处没有 `F` 的半边、两侧盘边段同值时，该点处所有角面的 `f` 值相同。 -/
lemma fd_flat {f : M.Face → ℤ} {F : Finset D}
    (hFf : ∀ d, M.vert d ≠ K.ω → M.head d ≠ K.ω → (d ∈ F ↔ f (M.face d) ≠ f (M.face (M.α d))))
    (k : Fin K.n) (h0 : M.degIn F (K.t k) = 0) (hfk : f (K.gap (K.prev k)) = f (K.gap k)) :
    ∀ c', M.vert c' = K.t k → f (M.cornerFace c') = f (K.gap k) := by
  have hvx : M.vert (M.α (K.tDart k)) = K.t k := K.vert_α_tDart k
  have hstep : ∀ d, M.vert d = K.t k → f (M.face (M.σ d)) = f (M.face d) := by
    intro d hd
    rw [← M.face_α_eq_face_σ]
    by_cases hh : M.head d = K.ω
    · rw [K.eq_α_tDart hd hh, CMap.α_α', K.face_tDart, K.face_α_tDart, hfk]
    · have hv : M.vert d ≠ K.ω := by rw [hd]; exact K.t_ne_ω k
      have hnot : d ∉ F := fun hdF => (M.fd_degIn_eq_zero_iff.1 h0) d hdF hd
      by_contra hne
      exact hnot ((hFf d hv hh).2 (Ne.symm hne))
  have hpow : ∀ m : ℕ, f (M.face ((M.σ ^ m) (M.α (K.tDart k)))) = f (K.gap k) := by
    intro m
    induction m with
    | zero => simp only [pow_zero, Perm.one_apply]; rw [K.face_α_tDart]
    | succ m ih =>
      rw [pow_succ', Perm.mul_apply, hstep _ (by rw [M.fd_vert_σ_pow, hvx]), ih]
  intro c' hc'
  have hsc : M.σ.SameCycle (M.α (K.tDart k)) c' := (M.vert_eq_iff _ _).1 (by rw [hvx, hc'])
  obtain ⟨m, -, hm⟩ := hsc.exists_pow_eq'
  rw [CMap.cornerFace, ← hm, ← Perm.mul_apply, ← pow_succ', hpow]

/-- **盘上的折返见证**（与 `exists_fold_witness` 同一陈述）。 -/
theorem fd_exists_fold_witness {Kk e1 e2 s e : ℕ} (he1 : e1 ≤ 1) (he2 : e2 ≤ 1) (hs : 1 ≤ s)
    (hse : s < e) (heK : e ≤ Kk) (hn : K.n = 2 * Kk + e1 + e2) (P P' : Pairing K.n)
    (hP : ∀ j : Fin K.n, (P.π j : ℕ) = stripNat Kk e1 j)
    (hP' : ∀ j : Fin K.n, (P'.π j : ℕ) = stripFoldNat Kk e1 s e j)
    (F : Finset D) (hF : K.IsLinkage P F) (f : M.Face → ℤ) (hf : K.IsLip f) (c : ℤ)
    (hgap : ∀ j : Fin K.n, f (K.gap j) = c + stripVal Kk e1 j)
    (hFf : ∀ d, M.vert d ≠ K.ω → M.head d ≠ K.ω → (d ∈ F ↔ f (M.face d) ≠ f (M.face (M.α d))))
    (hdist : ∀ (i j : ℕ) (hi : i - 1 < K.n) (hj : 2 * Kk + e1 - 1 - j < K.n), s ≤ i → i ≤ j → j < e →
      (j : ℤ) - i + 2 ≤ K.faceDist (K.gap ⟨i - 1, hi⟩) (K.gap ⟨2 * Kk + e1 - 1 - j, hj⟩)) :
    ∃ F', K.IsLinkage P' F' ∧ ∀ j : Fin K.n, ¬ InBlock Kk e1 s e j → ∀ d,
      (d ∈ F ∧ M.FReach F (K.t j) (M.vert d)) ↔ (d ∈ F' ∧ M.FReach F' (K.t j) (M.vert d)) := by
  classical
  have hkn : ∀ k : Fin K.n, (k : ℕ) < 2 * Kk + e1 + e2 := fun k => by have := k.isLt; omega
  have hK1 : 1 ≤ Kk := by omega
  have hprev : ∀ k : Fin K.n, (K.prev k : ℕ) = fdPrev (2 * Kk + e1 + e2) k := by
    intro k; rw [K.fd_prev_val]; unfold fdPrev; split_ifs <;> omega
  /- `F` 是 `f` 的跳变集。 -/
  have hJ : ∀ d, d ∈ F ↔ ∃ t, d ∈ K.layer f t := by
    intro d
    constructor
    · intro hd
      have hv := hF.avoid d hd
      have hh : M.head d ≠ K.ω := hF.avoid _ (hF.α_mem d hd)
      have hne := (hFf d hv hh).1 hd
      have hle := hf.faces hv
      rw [abs_le] at hle
      refine ⟨max (f (M.face d)) (f (M.face (M.α d))), K.mem_layer.2 ⟨hv, hh, ?_⟩⟩
      unfold IsStep
      rcases le_total (f (M.face d)) (f (M.face (M.α d))) with h | h
      · rw [max_eq_right h]; omega
      · rw [max_eq_left h]; omega
    · rintro ⟨t, ht⟩
      obtain ⟨hv, hh, hst⟩ := K.mem_layer.1 ht
      refine (hFf d hv hh).2 ?_
      unfold IsStep at hst; omega
  have hlev : ∀ {d d' : D}, d ∈ F → d' ∈ F → M.vert d = M.vert d' → M.level f d = M.level f d' :=
    fun hd hd' hv => K.fd_level_eq hf hJ hd hd' hv
  have hrange : ∀ d0 ∈ F, ∀ X, M.IsCornerFace (M.vert d0) X →
      M.level f d0 - 1 ≤ f X ∧ f X ≤ M.level f d0 := by
    intro d0 hd0 X hX
    obtain ⟨t, ht⟩ := (hJ d0).1 hd0
    rw [K.level_of_mem_layer ht]
    obtain ⟨hv, -, hst⟩ := K.mem_layer.1 ht
    have a1 := hf.le hv hX (M.isCornerFace_face d0)
    have a2 := hf.le hv hX (M.isCornerFace_face_α d0)
    rw [abs_le] at a1 a2
    unfold IsStep at hst
    omega
  /- 折返后的段值与面高 `g`。 -/
  obtain ⟨val, hvaldef⟩ : ∃ val : Fin K.n → ℤ, ∀ j, val j = c + foldVal Kk e1 s e j :=
    ⟨_, fun _ => rfl⟩
  have hval : ∀ i j : Fin K.n, |val i - val j| ≤ (K.faceDist (K.gap i) (K.gap j) : ℤ) := by
    intro i j
    have hi := i.isLt
    have hj := j.isLt
    have h1 := hf.abs_sub_le_faceDist (K.gap i) (K.gap j)
    rw [hgap, hgap, show c + stripVal Kk e1 i - (c + stripVal Kk e1 j) =
      stripVal Kk e1 i - stripVal Kk e1 j by ring] at h1
    rw [hvaldef, hvaldef, show c + foldVal Kk e1 s e i - (c + foldVal Kk e1 s e j) =
      foldVal Kk e1 s e i - foldVal Kk e1 s e j by ring]
    refine fd_foldVal_dist hs hse heK h1 ?_ ?_
    · intro h1' h2' h3' h4' h5' h6'
      have := hdist ((i : ℕ) + 1) (2 * Kk + e1 - 1 - (j : ℕ)) (by omega) (by omega) h4' h5' h6'
      rw [K.fd_gap_congr _ (show (i : ℕ) + 1 - 1 = i by omega),
        K.fd_gap_congr _ (show 2 * Kk + e1 - 1 - (2 * Kk + e1 - 1 - (j : ℕ)) = j by omega)] at this
      exact this
    · intro h1' h2' h3' h4' h5' h6'
      have := hdist ((j : ℕ) + 1) (2 * Kk + e1 - 1 - (i : ℕ)) (by omega) (by omega) h4' h5' h6'
      rw [K.fd_gap_congr _ (show (j : ℕ) + 1 - 1 = j by omega),
        K.fd_gap_congr _ (show 2 * Kk + e1 - 1 - (2 * Kk + e1 - 1 - (i : ℕ)) = i by omega)] at this
      rw [show K.faceDist (K.gap i) (K.gap j) = K.faceDist (K.gap j) (K.gap i) from
        SimpleGraph.dist_comm]
      exact this
  obtain ⟨g, hgLip, hgdef⟩ : ∃ g : M.Face → ℤ, K.IsLip g ∧ ∀ X,
      g X = max (fdShift (c + s) (f X)) (min (fdShift (c + e) (f X)) (K.extend val X)) :=
    ⟨_, (hf.fd_shift _).max ((hf.fd_shift _).min (K.extend_isLip val)), fun _ => rfl⟩
  have hgform : ∀ X, (f X < c + s → g X = f X) ∧ (c + e ≤ f X → g X = f X - 2) := by
    intro X
    constructor
    · intro h
      rw [hgdef]; unfold fdShift
      rw [if_neg (show ¬ (c + (s : ℤ) ≤ f X) by omega),
        if_neg (show ¬ (c + (e : ℤ) ≤ f X) by omega)]
      exact max_eq_left (min_le_left _ _)
    · intro h
      rw [hgdef]; unfold fdShift
      rw [if_pos (show c + (s : ℤ) ≤ f X by omega), if_pos (show c + (e : ℤ) ≤ f X by omega)]
      exact max_eq_left (min_le_left _ _)
  have hgval : ∀ j : Fin K.n, g (K.gap j) = c + foldVal Kk e1 s e j := by
    intro j
    obtain ⟨h1, h2⟩ := fd_gap_bounds (Kk := Kk) (e1 := e1) hs hse heK (j : ℕ) c
    rw [hgdef, K.extend_gap val hval j, hgap, hvaldef, min_eq_right h2, max_eq_right h1]
  /- 端点处的跨层。 -/
  have hstF : ∀ k : Fin K.n, ¬ fdFixed Kk e1 k → K.Straddles f (c + fdLevF Kk e1 k) k := by
    intro k hk
    unfold Straddles
    rw [hgap, hgap, hprev]
    exact fd_levF_step he1 he2 hK1 (hkn k) hk c
  have hstG : ∀ (k : Fin K.n) (t : ℤ), K.Straddles g t k ↔
      IsStep t (c + foldVal Kk e1 s e (fdPrev (2 * Kk + e1 + e2) k)) (c + foldVal Kk e1 s e k) := by
    intro k t
    unfold Straddles
    rw [hgval, hgval, hprev]
  have hFat : ∀ k : Fin K.n, ¬ fdFixed Kk e1 k →
      (∃ d ∈ F, M.vert d = K.t k) ∧ ∀ d ∈ F, M.vert d = K.t k → M.level f d = c + fdLevF Kk e1 k := by
    intro k hk
    have hodd := (K.layer_deg_t_odd_iff hf _ k).2 (hstF k hk)
    have hne : M.degIn (K.layer f (c + fdLevF Kk e1 k)) (K.t k) ≠ 0 := (Odd.pos hodd).ne'
    constructor
    · rw [CMap.degIn_eq_card] at hne
      obtain ⟨d, hd⟩ := Finset.card_ne_zero.1 hne
      rw [Finset.mem_filter] at hd
      exact ⟨d, (hJ d).2 ⟨_, hd.1⟩, hd.2⟩
    · intro d hd hv
      obtain ⟨t', ht'⟩ := (hJ d).1 hd
      rw [K.level_of_mem_layer ht']
      exact K.layer_unique hf (M.fd_degIn_ne_zero ht') (by rw [hv]; exact hne)
  /- 外段 `O`。 -/
  obtain ⟨O, hOdef⟩ : ∃ O : Finset D, ∀ d, d ∈ O ↔
      d ∈ F ∧ (M.level f d < c + s ∨ c + e < M.level f d) :=
    ⟨F.filter fun d => M.level f d < c + s ∨ c + e < M.level f d, fun d => Finset.mem_filter⟩
  have hOF : ∀ d ∈ O, d ∈ F := fun d hd => ((hOdef d).1 hd).1
  have hOα : ∀ d ∈ O, M.α d ∈ O := by
    intro d hd
    obtain ⟨h1, h2⟩ := (hOdef d).1 hd
    exact (hOdef _).2 ⟨hF.α_mem d h1, by rw [M.level_α]; exact h2⟩
  have hOF' : ∀ d0 ∈ O, ∀ d ∈ F, M.vert d = M.vert d0 → d ∈ O := by
    intro d0 hd0 d hd hv
    have h0 := (hOdef d0).1 hd0
    exact (hOdef d).2 ⟨hd, by rw [hlev hd h0.1 hv]; exact h0.2⟩
  have hgO : ∀ d0 ∈ O, ∀ X, M.IsCornerFace (M.vert d0) X →
      (M.level f d0 < c + s → g X = f X) ∧ (c + e < M.level f d0 → g X = f X - 2) := by
    intro d0 hd0 X hX
    obtain ⟨r1, r2⟩ := hrange d0 (hOF d0 hd0) X hX
    exact ⟨fun h => (hgform X).1 (by omega), fun h => (hgform X).2 (by omega)⟩
  have hOlayer : ∀ d0 ∈ O, ∀ t, ∀ d ∈ K.layer g t, M.vert d = M.vert d0 → d ∈ O := by
    intro d0 hd0 t d hd hvd
    obtain ⟨hv, hh, hst⟩ := K.mem_layer.1 hd
    have h0 := (hOdef d0).1 hd0
    have c1 : M.IsCornerFace (M.vert d0) (M.face d) := by
      rw [← hvd]; exact M.isCornerFace_face d
    have c2 : M.IsCornerFace (M.vert d0) (M.face (M.α d)) := by
      rw [← hvd]; exact M.isCornerFace_face_α d
    have g1 := hgO d0 hd0 _ c1
    have g2 := hgO d0 hd0 _ c2
    have hne : f (M.face d) ≠ f (M.face (M.α d)) := by
      intro heq
      unfold IsStep at hst
      rcases h0.2 with h | h
      · rw [g1.1 h, g2.1 h, heq] at hst; omega
      · rw [g1.2 h, g2.2 h, heq] at hst; omega
    exact hOF' d0 hd0 d ((hFf d hv hh).2 hne) hvd
  have hreachO : ∀ d0 ∈ O, ∀ w, M.FReach F (M.vert d0) w →
      M.FReach O (M.vert d0) w ∧ ∀ d ∈ F, M.vert d = w → d ∈ O := by
    intro d0 hd0 w hw
    refine M.fd_fReach_restrict (fun x => ∀ d ∈ F, M.vert d = x → d ∈ O) ?_ ?_ hw
    · intro d hd hI
      refine ⟨hI d hd rfl, ?_⟩
      intro d' hd' hv'
      exact hOF' (M.α d) (hOα d (hI d hd rfl)) d' hd' hv'
    · intro d hd hv
      exact hOF' d0 hd0 d hd hv
  /- 端点的分类。 -/
  have hBlockU : ∀ k : Fin K.n, InBlock Kk e1 s e k → ∀ d0 ∈ O, M.vert d0 ≠ K.t k := by
    intro k hk d0 hd0 hv
    obtain ⟨hnf, h1, h2⟩ := fd_block_levF hs hse heK hk
    have hd0' := (hOdef d0).1 hd0
    have := (hFat k hnf).2 d0 hd0'.1 hv
    rw [this] at hd0'
    rcases hd0'.2 with h | h <;> omega
  have hOuterT : ∀ k : Fin K.n, fdOuter Kk e1 s e k → ∃ d0 ∈ O, M.vert d0 = K.t k := by
    intro k hk
    obtain ⟨hnf, -, hlv⟩ := fd_outer_facts hs hse heK hk
    obtain ⟨⟨d, hd, hv⟩, hl⟩ := hFat k hnf
    refine ⟨d, (hOdef d).2 ⟨hd, ?_⟩, hv⟩
    rw [hl d hd hv]
    rcases hlv with h | h <;> omega
  have hNonblockP' : ∀ k : Fin K.n, ¬ InBlock Kk e1 s e k → P'.π k = P.π k := by
    intro k hk
    exact Fin.ext (by rw [hP', hP, fd_nonblock_sfn hs hse heK hk])
  have hFixedP : ∀ k : Fin K.n, fdFixed Kk e1 k → P.π k = k ∧ P'.π k = k := by
    intro k hk
    obtain ⟨-, -, -, hsn, hnb⟩ := fd_fixed_facts he1 he2 hs hse heK (hkn k) hk
    have h1 : P.π k = k := Fin.ext (by rw [hP]; exact hsn)
    exact ⟨h1, by rw [hNonblockP' k hnb, h1]⟩
  have hFixedDeg : ∀ k : Fin K.n, fdFixed Kk e1 k → M.degIn F (K.t k) = 0 := by
    intro k hk
    rw [hF.deg_t k, if_pos (hFixedP k hk).1]
  have hFixedG : ∀ k : Fin K.n, fdFixed Kk e1 k → ∀ t, ∀ d ∈ K.layer g t, M.vert d ≠ K.t k := by
    intro k hk t d hd hvd
    obtain ⟨hsv, hrng, -, -, -⟩ := fd_fixed_facts he1 he2 hs hse heK (hkn k) hk
    have hflat := K.fd_flat hFf k (hFixedDeg k hk) (by rw [hgap, hgap, hprev, hsv])
    obtain ⟨-, -, hst⟩ := K.mem_layer.1 hd
    have e1' : f (M.face d) = c + stripVal Kk e1 k := by
      rw [show M.face d = M.cornerFace (M.σ.symm d) by
          rw [CMap.cornerFace, M.σ.apply_symm_apply],
        hflat _ (by rw [M.fd_vert_σ_symm]; exact hvd), hgap]
    have e2' : f (M.face (M.α d)) = c + stripVal Kk e1 k := by
      rw [← M.cornerFace_eq, hflat _ hvd, hgap]
    unfold IsStep at hst
    rcases hrng with h | h
    · rw [(hgform (M.face d)).1 (by rw [e1']; omega),
        (hgform (M.face (M.α d))).1 (by rw [e2']; omega), e1', e2'] at hst
      omega
    · rw [(hgform (M.face d)).2 (by rw [e1']; omega),
        (hgform (M.face (M.α d))).2 (by rw [e2']; omega), e1', e2'] at hst
      omega
  have hFixedNoSt : ∀ k : Fin K.n, fdFixed Kk e1 k → ∀ t, ¬ K.Straddles g t k := by
    intro k hk t h
    obtain ⟨-, -, hfv, -, -⟩ := fd_fixed_facts he1 he2 hs hse heK (hkn k) hk
    rw [hstG, hfv] at h
    unfold IsStep at h; omega
  have hBlockP' : ∀ k : Fin K.n, InBlock Kk e1 s e k →
      InBlock Kk e1 s e (P'.π k) ∧ P'.π k ≠ k ∧ fdLevG Kk e1 s e (P'.π k) = fdLevG Kk e1 s e k := by
    intro k hk
    obtain ⟨h1, h2, h3⟩ := fd_block_sfn hs hse heK (hkn k) hk
    rw [← hP' k] at h1 h2 h3
    exact ⟨h1, fun h => h2 (congrArg Fin.val h), h3⟩
  have hBlockSt : ∀ k : Fin K.n, InBlock Kk e1 s e k → ∀ t,
      K.Straddles g t k ↔ t = c + fdLevG Kk e1 s e k := by
    intro k hk t
    rw [hstG]
    exact fd_block_levG he1 he2 hs hse heK (hkn k) hk c t
  /- 各层去掉 `O` 以后的部分 `L' t`。 -/
  obtain ⟨L', hL'⟩ : ∃ L' : ℤ → Finset D, ∀ t d, d ∈ L' t ↔ d ∈ K.layer g t ∧ d ∉ O :=
    ⟨fun t => (K.layer g t).filter (· ∉ O), fun t d => Finset.mem_filter⟩
  have hL'α : ∀ t, ∀ d ∈ L' t, M.α d ∈ L' t := by
    intro t d hd
    obtain ⟨h1, h2⟩ := (hL' t d).1 hd
    refine (hL' t _).2 ⟨K.α_mem_layer h1, fun h => h2 ?_⟩
    have := hOα _ h
    rwa [CMap.α_α'] at this
  have hL'zero : ∀ t, ∀ d ∈ L' t, ∀ d0 ∈ O, M.vert d ≠ M.vert d0 := by
    intro t d hd d0 hd0 hv
    obtain ⟨h1, h2⟩ := (hL' t d).1 hd
    exact h2 (hOlayer d0 hd0 t d h1 hv)
  have hL'deg0 : ∀ t, ∀ d0 ∈ O, M.degIn (L' t) (M.vert d0) = 0 := fun t d0 hd0 =>
    M.fd_degIn_eq_zero_iff.2 fun d hd => hL'zero t d hd d0 hd0
  have hL'eq : ∀ t v, (∀ d0 ∈ O, M.vert d0 ≠ v) →
      M.degIn (L' t) v = M.degIn (K.layer g t) v := by
    intro t v hv
    rw [CMap.degIn_eq_card, CMap.degIn_eq_card]
    congr 1
    ext d
    simp only [Finset.mem_filter, hL']
    constructor
    · rintro ⟨⟨h1, -⟩, h3⟩; exact ⟨h1, h3⟩
    · rintro ⟨h1, h3⟩; exact ⟨⟨h1, fun hO => hv d hO h3⟩, h3⟩
  /- 逐层取路径。 -/
  have hQex : ∀ t, ∃ Qt : Finset D,
      (∀ d ∈ Qt, ∃ a b : Fin K.n, a ≠ b ∧ M.IsSimplePathIn (L' t) Qt (K.t a) (K.t b)) ∧
      (∀ a b : Fin K.n, a ≠ b → InBlock Kk e1 s e a → InBlock Kk e1 s e b →
        K.Straddles g t a → K.Straddles g t b → M.IsSimplePathIn (L' t) Qt (K.t a) (K.t b)) := by
    intro t
    by_cases hex : ∃ a : Fin K.n, InBlock Kk e1 s e a ∧ K.Straddles g t a
    · obtain ⟨a, ha, hsa⟩ := hex
      obtain ⟨hbB, hba, hlv⟩ := hBlockP' a ha
      have hta : t = c + fdLevG Kk e1 s e a := (hBlockSt a ha t).1 hsa
      have hsb : K.Straddles g t (P'.π a) := (hBlockSt _ hbB t).2 (by rw [hlv]; exact hta)
      have honly : ∀ k : Fin K.n, InBlock Kk e1 s e k → K.Straddles g t k → k = a ∨ k = P'.π a := by
        intro k hk hsk
        have htk := (hBlockSt k hk t).1 hsk
        rcases fd_block_pair hs hse heK ha hk (by omega) with h | h
        · exact Or.inl (Fin.ext h)
        · exact Or.inr (Fin.ext (by rw [h, hP']))
      have hab : K.t a ≠ K.t (P'.π a) := K.t_injective.ne hba.symm
      have hpar : ∀ v, ((M.degIn (L' t) v : ℕ) : ZMod 2) =
          (if v = K.t a then 1 else 0) + (if v = K.t (P'.π a) then 1 else 0) := by
        intro v
        by_cases hv : ∃ d0 ∈ O, M.vert d0 = v
        · obtain ⟨d0, hd0, rfl⟩ := hv
          rw [hL'deg0 t d0 hd0, if_neg (hBlockU a ha d0 hd0), if_neg (hBlockU _ hbB d0 hd0)]
          simp
        · push_neg at hv
          rw [hL'eq t v hv]
          by_cases hω : v = K.ω
          · subst hω
            rw [K.layer_deg_ω, if_neg (K.t_ne_ω a).symm, if_neg (K.t_ne_ω _).symm]
            simp
          by_cases ht : ∃ k, v = K.t k
          · obtain ⟨k, rfl⟩ := ht
            by_cases hsk : K.Straddles g t k
            · rw [(ZMod.natCast_eq_one_iff_odd).2 ((K.layer_deg_t_odd_iff hgLip t k).2 hsk)]
              have hkB : InBlock Kk e1 s e k := by
                rcases fd_classify (s := s) heK (hkn k) with h | h | h
                · exact h
                · obtain ⟨d0, hd0, hv0⟩ := hOuterT k h
                  exact absurd hv0 (hv d0 hd0)
                · exact absurd hsk (hFixedNoSt k h t)
              rcases honly k hkB hsk with h | h
              · rw [h, if_pos rfl, if_neg hab]; simp
              · rw [h, if_pos rfl, if_neg hab.symm]; simp
            · have hev := Nat.not_odd_iff_even.1 (mt (K.layer_deg_t_odd_iff hgLip t k).1 hsk)
              rw [(ZMod.natCast_eq_zero_iff_even).2 hev]
              have hka : k ≠ a := fun h => hsk (h ▸ hsa)
              have hkb : k ≠ P'.π a := fun h => hsk (h ▸ hsb)
              rw [if_neg (K.t_injective.ne hka), if_neg (K.t_injective.ne hkb)]
              simp
          · have ht' : ∀ k, v ≠ K.t k := fun k h => ht ⟨k, h⟩
            rw [(ZMod.natCast_eq_zero_iff_even).2 (K.layer_deg_even hgLip t hω ht'),
              if_neg (ht' a), if_neg (ht' _)]
            simp
      obtain ⟨Qt, hQt⟩ := K.exists_simplePath (hL'α t) hab (M.fReach_of_parity (hL'α t) hab hpar)
      refine ⟨Qt, fun _ _ => ⟨a, P'.π a, hba.symm, hQt⟩, ?_⟩
      intro a' b' hne ha' hb' hsa' hsb'
      rcases honly a' ha' hsa' with h1 | h1 <;> rcases honly b' hb' hsb' with h2 | h2
      · exact absurd (h1.trans h2.symm) hne
      · rw [h1, h2]; exact hQt
      · rw [h1, h2]; exact hQt.symm
      · exact absurd (h1.trans h2.symm) hne
    · refine ⟨∅, fun d hd => by simp at hd, ?_⟩
      intro a b _ ha _ hsa _
      exact absurd ⟨a, ha, hsa⟩ hex
  choose Q hQpath hQall using hQex
  have hQL' : ∀ t, ∀ d ∈ Q t, d ∈ L' t := by
    intro t d hd
    obtain ⟨a, b, -, hp⟩ := hQpath t d hd
    exact hp.sub hd
  have hsub : ∀ t, Q t ⊆ K.layer g t := fun t d hd => ((hL' t d).1 (hQL' t d hd)).1
  have hQO : ∀ t, ∀ d ∈ Q t, ∀ d0 ∈ O, M.vert d ≠ M.vert d0 :=
    fun t d hd => hL'zero t d (hQL' t d hd)
  obtain ⟨U, hUdef⟩ : ∃ U, U = M.layerUnion g Q := ⟨_, rfl⟩
  have hU : ∀ d, d ∈ U ↔ ∃ t, d ∈ Q t := by intro d; rw [hUdef]; exact K.mem_layerUnion hsub
  /- `F' := O ∪ U`。 -/
  have hmemF' : ∀ d, d ∈ O ∪ U ↔ d ∈ O ∨ ∃ t, d ∈ Q t := by
    intro d; rw [Finset.mem_union, hU]
  have hF'O : ∀ d0 ∈ O, ∀ d ∈ O ∪ U, M.vert d = M.vert d0 → d ∈ O := by
    intro d0 hd0 d hd hv
    rcases (hmemF' d).1 hd with h | ⟨t, ht⟩
    · exact h
    · exact absurd hv (hQO t d ht d0 hd0)
  have hdegT : ∀ d0 ∈ O, M.degIn (O ∪ U) (M.vert d0) = M.degIn F (M.vert d0) := by
    intro d0 hd0
    rw [CMap.degIn_eq_card, CMap.degIn_eq_card]
    congr 1
    ext d
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨hOF d (hF'O d0 hd0 d h1 h2), h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨Finset.mem_union_left _ (hOF' d0 hd0 d h1 h2), h2⟩
  have hdegU : ∀ v, (∀ d0 ∈ O, M.vert d0 ≠ v) → M.degIn (O ∪ U) v = M.degIn U v := by
    intro v hv
    rw [CMap.degIn_eq_card, CMap.degIn_eq_card]
    congr 1
    ext d
    simp only [Finset.mem_filter, Finset.mem_union]
    constructor
    · rintro ⟨h1 | h1, h2⟩
      · exact absurd h2 (hv d h1)
      · exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨Or.inr h1, h2⟩
  have hdegQ : ∀ t, ∀ d1 ∈ Q t, M.degIn (O ∪ U) (M.vert d1) = M.degIn (Q t) (M.vert d1) := by
    intro t d1 hd1
    rw [hdegU _ (fun d0 hd0 h => hQO t d1 hd1 d0 hd0 h.symm), hUdef]
    exact K.degIn_layerUnion_eq hgLip hsub hd1
  have hdeg0 : ∀ v, (∀ d0 ∈ O, M.vert d0 ≠ v) → (∀ t, ∀ d ∈ Q t, M.vert d ≠ v) →
      M.degIn (O ∪ U) v = 0 := by
    intro v h1 h2
    rw [hdegU v h1, hUdef]
    exact K.degIn_layerUnion_zero hsub h2
  have hFixedDeg' : ∀ k : Fin K.n, fdFixed Kk e1 k → M.degIn (O ∪ U) (K.t k) = 0 := by
    intro k hk
    apply hdeg0
    · intro d0 hd0 hv
      exact (M.fd_degIn_eq_zero_iff.1 (hFixedDeg k hk)) d0 (hOF d0 hd0) hv
    · intro t d hd hv
      exact hFixedG k hk t d (hsub t hd) hv
  have hBlockPath : ∀ k : Fin K.n, InBlock Kk e1 s e k →
      M.IsSimplePathIn (L' (c + fdLevG Kk e1 s e k)) (Q (c + fdLevG Kk e1 s e k)) (K.t k)
        (K.t (P'.π k)) := by
    intro k hk
    obtain ⟨hbB, hne, hlv⟩ := hBlockP' k hk
    exact hQall _ k (P'.π k) hne.symm hk hbB ((hBlockSt k hk _).2 rfl)
      ((hBlockSt _ hbB _).2 (by rw [hlv]))
  refine ⟨O ∪ U, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · -- α_mem
    intro d hd
    rcases (hmemF' d).1 hd with h | ⟨t, ht⟩
    · exact Finset.mem_union_left _ (hOα d h)
    · obtain ⟨a, b, -, hp⟩ := hQpath t d ht
      exact (hmemF' _).2 (Or.inr ⟨t, hp.α_mem d ht⟩)
  · -- avoid
    intro d hd
    rcases (hmemF' d).1 hd with h | ⟨t, ht⟩
    · exact hF.avoid d (hOF d h)
    · exact (K.mem_layer.1 (hsub t ht)).1
  · -- deg_le
    intro v
    by_cases h1 : ∃ d0 ∈ O, M.vert d0 = v
    · obtain ⟨d0, hd0, rfl⟩ := h1
      rw [hdegT d0 hd0]; exact hF.deg_le _
    by_cases h2 : ∃ t, ∃ d ∈ Q t, M.vert d = v
    · obtain ⟨t, d, hd, rfl⟩ := h2
      rw [hdegQ t d hd]
      obtain ⟨a, b, -, hp⟩ := hQpath t d hd
      exact M.fd_path_deg_le hp _
    · push_neg at h1 h2
      rw [hdeg0 v h1 h2]; omega
  · -- deg_t
    intro i
    rcases fd_classify (s := s) heK (hkn i) with hb | ho | hx
    · have hne := (hBlockP' i hb).2.1
      have hp := hBlockPath i hb
      have hpos : 0 < M.degIn (Q (c + fdLevG Kk e1 s e i)) (K.t i) := by rw [hp.deg_x]; omega
      rw [CMap.degIn_eq_card] at hpos
      obtain ⟨d, hd⟩ := Finset.card_pos.1 hpos
      rw [Finset.mem_filter] at hd
      rw [if_neg hne, ← hd.2, hdegQ _ d hd.1, hd.2, hp.deg_x]
    · obtain ⟨d0, hd0, hv⟩ := hOuterT i ho
      rw [hNonblockP' i (fd_outer_facts hs hse heK ho).2.1, ← hv, hdegT d0 hd0, hv]
      exact hF.deg_t i
    · rw [(hFixedP i hx).2, if_pos rfl]
      exact hFixedDeg' i hx
  · -- deg_ne_one
    intro v hv
    by_cases h1 : ∃ d0 ∈ O, M.vert d0 = v
    · obtain ⟨d0, hd0, rfl⟩ := h1
      rw [hdegT d0 hd0]; exact hF.deg_ne_one _ hv
    by_cases h2 : ∃ t, ∃ d ∈ Q t, M.vert d = v
    · obtain ⟨t, d, hd, rfl⟩ := h2
      rw [hdegQ t d hd]
      obtain ⟨a, b, -, hp⟩ := hQpath t d hd
      rcases hp.deg_mid _ (hv a) (hv b) with h | h <;> omega
    · push_neg at h1 h2
      rw [hdeg0 v h1 h2]; omega
  · -- conn
    intro i
    rcases fd_classify (s := s) heK (hkn i) with hb | ho | hx
    · exact M.fReach_mono (fun d hd => (hmemF' d).2 (Or.inr ⟨_, hd⟩)) (hBlockPath i hb).reach
    · obtain ⟨d0, hd0, hv⟩ := hOuterT i ho
      rw [hNonblockP' i (fd_outer_facts hs hse heK ho).2.1]
      have := hF.conn i
      rw [← hv] at this ⊢
      exact M.fReach_mono (fun x hx => Finset.mem_union_left _ hx) (hreachO d0 hd0 _ this).1
    · rw [(hFixedP i hx).2]; exact Relation.ReflTransGen.refl
  · -- noCycle
    intro d hd
    rcases (hmemF' d).1 hd with h | ⟨t, ht⟩
    · obtain ⟨i, hi⟩ := hF.noCycle d (hOF d h)
      exact ⟨i, M.fReach_mono (fun x hx => Finset.mem_union_left _ hx) (hreachO d h _ hi).1⟩
    · obtain ⟨a, b, -, hp⟩ := hQpath t d ht
      exact ⟨a, M.fReach_mono (fun x hx => (hmemF' x).2 (Or.inr ⟨t, hx⟩)) (hp.conn d ht)⟩
  · -- 段外端点处的路不变
    intro j hj d
    rcases fd_classify (s := s) heK (hkn j) with hb | ho | hx
    · exact absurd hb hj
    · obtain ⟨d0, hd0, hv⟩ := hOuterT j ho
      rw [← hv]
      constructor
      · rintro ⟨hdF, hr⟩
        obtain ⟨hr', hall⟩ := hreachO d0 hd0 _ hr
        exact ⟨Finset.mem_union_left _ (hall d hdF rfl),
          M.fReach_mono (fun x hx => Finset.mem_union_left _ hx) hr'⟩
      · rintro ⟨hdF', hr⟩
        have hstep : ∀ d' ∈ O ∪ U, (∀ x ∈ O ∪ U, M.vert x = M.vert d' → x ∈ O) →
            d' ∈ F ∧ (∀ x ∈ O ∪ U, M.vert x = M.head d' → x ∈ O) := by
          intro d' hd' hI
          exact ⟨hOF d' (hI d' hd' rfl),
            fun x hx hvx => hF'O (M.α d') (hOα d' (hI d' hd' rfl)) x hx hvx⟩
        obtain ⟨hr', hI⟩ := M.fd_fReach_restrict (fun w => ∀ x ∈ O ∪ U, M.vert x = w → x ∈ O)
          hstep (fun x hx hvx => hF'O d0 hd0 x hx hvx) hr
        exact ⟨hOF d (hI d hdF' rfl), hr'⟩
    · have h0F := hFixedDeg j hx
      have h0F' := hFixedDeg' j hx
      constructor
      · rintro ⟨hdF, hr⟩
        exact absurd (M.fd_eq_of_fReach h0F hr) ((M.fd_degIn_eq_zero_iff.1 h0F) d hdF)
      · rintro ⟨hdF', hr⟩
        exact absurd (M.fd_eq_of_fReach h0F' hr) ((M.fd_degIn_eq_zero_iff.1 h0F') d hdF')

end Disc

end GNW
