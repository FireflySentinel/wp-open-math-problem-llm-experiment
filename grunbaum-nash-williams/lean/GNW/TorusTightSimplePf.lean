module

public import GNW.TorusTightDefs

@[expose] public section

/-!
# 紧围线：顶点最少的曲线是简单的（证明）

`isSimple_of_min_pf` 与 `GNW/TorusTightSimple.lean` 的 `isSimple_of_min` 陈述相同。

曲线的类只依赖各顶点处的角对：取面势 `G`，类是 `∑ κ (inC i, outC i)`，
`κ (c, e) = G (σ c) - G (σ e)`。顶点重复或面重复时，把角对列表劈成两个闭的角对列表，
各自（删去退化角对后）要么类为零，要么给出一条顶点数不超过列表长度的曲线；
再用弱对偶与 `Y` 本原得矛盾。
-/

open Equiv Function

set_option linter.unusedSectionVars false

namespace GNW.CMap.TorusCoords

variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D}

/-! ## 角对列表的面链 -/

/-- 从面 `F` 出发依次经过各角对 `(a, b)`：进角 `a` 所在面是当前面，出去后当前面变成
`cornerFace b`；最后到达面 `F'`。 -/
def tspChain (M : CMap D) : M.Face → List (D × D) → M.Face → Prop
  | F, [], F' => F = F'
  | F, p :: L, F' => M.cornerFace p.1 = F ∧ tspChain M (M.cornerFace p.2) L F'

lemma tspChain_cons {F F' : M.Face} {p : D × D} {L : List (D × D)} :
    tspChain M F (p :: L) F' ↔ M.cornerFace p.1 = F ∧ tspChain M (M.cornerFace p.2) L F' :=
  Iff.rfl

lemma tspChain_head : ∀ {L : List (D × D)} {F F' : M.Face}, tspChain M F L F' →
    ∀ (hL : 0 < L.length), M.cornerFace (L[0]'hL).1 = F
  | [], _, _, _, hL => by simp at hL
  | _ :: _, _, _, h, _ => (tspChain_cons.1 h).1

lemma tspChain_succ : ∀ (L : List (D × D)) (F F' : M.Face), tspChain M F L F' →
    ∀ (k : ℕ) (hk : k + 1 < L.length),
      M.cornerFace (L[k]'(by omega)).2 = M.cornerFace (L[k + 1]'hk).1
  | [], _, _, _, k, hk => by simp at hk
  | p :: L, F, F', h, 0, hk => by
      have h2 := (tspChain_cons.1 h).2
      simp only [List.getElem_cons_zero, List.getElem_cons_succ]
      exact (tspChain_head h2 (by rw [List.length_cons] at hk; omega)).symm
  | p :: L, F, F', h, k + 1, hk => by
      simp only [List.getElem_cons_succ]
      exact tspChain_succ L _ _ (tspChain_cons.1 h).2 k (by rw [List.length_cons] at hk; omega)

lemma tspChain_last : ∀ (L : List (D × D)) (F F' : M.Face), tspChain M F L F' →
    ∀ (k : ℕ) (hk : k + 1 = L.length), M.cornerFace (L[k]'(by omega)).2 = F'
  | [], _, _, _, k, hk => by simp at hk
  | [p], F, F', h, 0, _ => (tspChain_cons.1 h).2
  | p :: q :: L, F, F', h, 0, hk => by simp at hk
  | [p], F, F', h, k + 1, hk => by simp at hk
  | p :: q :: L, F, F', h, k + 1, hk => by
      simp only [List.getElem_cons_succ]
      exact tspChain_last (q :: L) _ _ (tspChain_cons.1 h).2 k
        (by simp only [List.length_cons] at hk ⊢; omega)

lemma tsp_getElem_eq {α : Type*} (L : List α) {a b : ℕ} (h : a = b) (ha : a < L.length)
    (hb : b < L.length) : L[a] = L[b] := by
  subst h; rfl

/-! ## 角对的类与退化角对 -/

/-- 角对 `(c, e)` 对类的贡献 `G (σ c) - G (σ e)`。 -/
def tspK (M : CMap D) (G : D → ℤ × ℤ) (p : D × D) : ℤ × ℤ := G (M.σ p.1) - G (M.σ p.2)

/-- 删去退化角对（`c = e`）。 -/
def tspNd (L : List (D × D)) : List (D × D) := L.filter fun p => decide (p.1 ≠ p.2)

lemma tsp_sum_filter (G : D → ℤ × ℤ) (L : List (D × D)) :
    ((tspNd L).map (tspK M G)).sum = (L.map (tspK M G)).sum := by
  unfold tspNd
  induction L with
  | nil => rfl
  | cons p L ih =>
    by_cases hp : p.1 = p.2
    · rw [List.filter_cons_of_neg (by simpa using hp), ih, List.map_cons, List.sum_cons]
      simp [tspK, hp]
    · rw [List.filter_cons_of_pos (by simpa using hp), List.map_cons, List.map_cons,
        List.sum_cons, List.sum_cons, ih]

lemma tspChain_filter (L : List (D × D)) (F F' : M.Face) (h : tspChain M F L F') :
    tspChain M F (tspNd L) F' := by
  unfold tspNd
  induction L generalizing F with
  | nil => exact h
  | cons p L ih =>
    obtain ⟨h1, h2⟩ := tspChain_cons.1 h
    by_cases hp : p.1 = p.2
    · rw [List.filter_cons_of_neg (by simpa using hp)]
      have := ih _ h2
      rwa [← hp, h1] at this
    · rw [List.filter_cons_of_pos (by simpa using hp)]
      exact tspChain_cons.2 ⟨h1, ih _ h2⟩

/-! ## 由闭的角对列表造曲线 -/

/-- 非空、无退化角对的闭角对列表给出一条曲线，类为各角对贡献之和。 -/
theorem tsp_curve_of_chain (τ : M.TorusCoords) {G : D → ℤ × ℤ}
    (hG : ∀ d, G (M.φ d) = G d + τ.ω d) (L : List (D × D)) (m : ℕ) (hm : L.length = m + 1)
    (F : M.Face) (hL : tspChain M F L F) (hsc : ∀ p ∈ L, M.σ.SameCycle p.1 p.2)
    (hnd : ∀ p ∈ L, p.1 ≠ p.2) :
    ∃ S : M.VFCurve m, τ.curveCls S = (L.map (tspK M G)).sum := by
  have hlt : ∀ i : Fin (m + 1), i.val < L.length := fun i => by have := i.isLt; omega
  refine ⟨⟨fun i => (L[i.val]'(hlt i)).1, fun i => (L[i.val]'(hlt i)).2,
    fun i => hsc _ (List.getElem_mem _), fun i => hnd _ (List.getElem_mem _), fun i => ?_⟩, ?_⟩
  · show M.cornerFace (L[i.val]'(hlt i)).2 = M.cornerFace (L[(i + 1).val]'(hlt (i + 1))).1
    by_cases hi : i = Fin.last m
    · have h1 : ((i + 1 : Fin (m + 1)) : ℕ) = 0 := by rw [Fin.val_add_one, if_pos hi]
      have h2 : i.val + 1 = L.length := by rw [hi, Fin.val_last, hm]
      rw [tsp_getElem_eq L h1 (hlt _) (by omega), tspChain_last L F F hL i.val h2,
        tspChain_head hL (by omega)]
    · have h1 : ((i + 1 : Fin (m + 1)) : ℕ) = i.val + 1 := by rw [Fin.val_add_one, if_neg hi]
      have h2 : i.val + 1 < L.length := by
        have : i.val ≠ m := fun h => hi (Fin.ext (by rw [h, Fin.val_last]))
        have := i.isLt
        omega
      rw [tsp_getElem_eq L h1 (hlt _) h2]
      exact tspChain_succ L F F hL i.val h2
  · rw [τ.curveCls_eq_sumG' _ hG]
    exact (Fin.sum_congr' (fun j : Fin L.length => tspK M G L[j.1]) hm.symm).trans
      (Fin.sum_univ_fun_getElem L (tspK M G))

/-- 闭角对列表：要么各角对贡献之和为零，要么有一条曲线，顶点数不超过列表长度，类为该和。 -/
theorem tsp_curve_or_zero (τ : M.TorusCoords) {G : D → ℤ × ℤ}
    (hG : ∀ d, G (M.φ d) = G d + τ.ω d) (L : List (D × D)) (F : M.Face)
    (hL : tspChain M F L F) (hsc : ∀ p ∈ L, M.σ.SameCycle p.1 p.2) :
    (L.map (tspK M G)).sum = 0 ∨
      ∃ m, m + 1 ≤ L.length ∧ ∃ S : M.VFCurve m, τ.curveCls S = (L.map (tspK M G)).sum := by
  have hsum := tsp_sum_filter (M := M) G L
  have hlen : (tspNd L).length ≤ L.length := List.length_filter_le _ _
  have hch : tspChain M F (tspNd L) F := tspChain_filter L F F hL
  have hmem : ∀ p ∈ tspNd L, M.σ.SameCycle p.1 p.2 ∧ p.1 ≠ p.2 := by
    intro p hp
    simp only [tspNd, List.mem_filter] at hp
    exact ⟨hsc p hp.1, by simpa using hp.2⟩
  rcases hc : (tspNd L).length with _ | m
  · left
    rw [← hsum, List.eq_nil_of_length_eq_zero hc]
    rfl
  · right
    obtain ⟨S, hS⟩ := tsp_curve_of_chain τ hG (tspNd L) m hc F hch (fun p hp => (hmem p hp).1)
      (fun p hp => (hmem p hp).2)
    exact ⟨m, by omega, S, hS.trans hsum⟩

/-! ## 格的部分 -/

theorem tsp_lattice {Y XA XB Z₁ Z₂ : ℤ × ℤ} (hY : Lattice.Primitive Y) (hne : XB ≠ XA)
    (hBY : det XB Y = det XA Y) {c₁ c₂ : ℤ} (hc : c₁ + c₂ ≤ det XA Y) (hc₁ : 1 ≤ c₁)
    (hc₂ : 1 ≤ c₂) (hA₁ : det XA Z₁ ≤ c₁) (hA₂ : det XA Z₂ ≤ c₂) (hB₁ : det XB Z₁ ≤ c₁)
    (hB₂ : det XB Z₂ ≤ c₂) (hZ : Z₁ + Z₂ = Y) : False := by
  have eA : det XA Y = det XA Z₁ + det XA Z₂ := by rw [← hZ, det_add_right]
  have eB : det XB Y = det XB Z₁ + det XB Z₂ := by rw [← hZ, det_add_right]
  have a1 : det XA Z₁ = c₁ := by linarith
  have a2 : det XA Z₂ = c₂ := by linarith
  have b1 : det XB Z₁ = c₁ := by linarith
  have b2 : det XB Z₂ = c₂ := by linarith
  obtain ⟨s, hs⟩ := Lattice.eq_smul_of_det_eq_zero hY (V := XA - XB) (by
    simp only [Lattice.det, Prod.fst_sub, Prod.snd_sub]
    simp only [det] at hBY
    linear_combination (-1 : ℤ) * hBY)
  have hs1 : XA.1 - XB.1 = s * Y.1 := by
    have := congrArg Prod.fst hs
    simpa using this
  have hs2 : XA.2 - XB.2 = s * Y.2 := by
    have := congrArg Prod.snd hs
    simpa using this
  have hs0 : s ≠ 0 := by
    rintro rfl
    apply hne
    ext
    · linarith
    · linarith
  have key : ∀ Z : ℤ × ℤ, det XA Z = det XB Z → ∃ t : ℤ, Z = t • Y := by
    intro Z hZ'
    apply Lattice.eq_smul_of_det_eq_zero hY
    simp only [det] at hZ'
    simp only [Lattice.det]
    have h0 : s * (Z.1 * Y.2 - Z.2 * Y.1) = 0 := by
      linear_combination (-1 : ℤ) * hZ' + Z.2 * hs1 - Z.1 * hs2
    exact (mul_eq_zero.1 h0).resolve_left hs0
  obtain ⟨t₁, rfl⟩ := key Z₁ (by rw [a1, b1])
  obtain ⟨t₂, rfl⟩ := key Z₂ (by rw [a2, b2])
  have d1 : det XA (t₁ • Y) = t₁ * det XA Y := by
    simp only [det, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
  have d2 : det XA (t₂ • Y) = t₂ * det XA Y := by
    simp only [det, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
  rw [d1] at a1
  rw [d2] at a2
  have hN : 0 < det XA Y := by linarith
  have ht₁ : 0 < t₁ := by
    by_contra h
    nlinarith
  have ht₂ : 0 < t₂ := by
    by_contra h
    nlinarith
  have e1 : det XA Y ≤ t₁ * det XA Y := by nlinarith
  have e2 : det XA Y ≤ t₂ * det XA Y := by nlinarith
  linarith

/-- 劈成两个闭角对列表，长度和为 `n + 1`、类之和为 `Y`，与最小性矛盾。 -/
theorem tsp_split (τ : M.TorusCoords) {Y XA XB : ℤ × ℤ} (hY : Lattice.Primitive Y)
    (hwdA : ∀ m (S : M.VFCurve m), det XA (τ.curveCls S) ≤ (m : ℤ) + 1)
    (hwdB : ∀ m (S : M.VFCurve m), det XB (τ.curveCls S) ≤ (m : ℤ) + 1)
    (hBY : det XB Y = det XA Y) (hne : XB ≠ XA) {n : ℕ} (hn : ((n + 1 : ℕ) : ℤ) = det XA Y)
    (hmin : ∀ m (S' : M.VFCurve m), τ.curveCls S' = Y → n ≤ m)
    {G : D → ℤ × ℤ} (hG : ∀ d, G (M.φ d) = G d + τ.ω d)
    (l₁ l₂ : List (D × D)) (F₁ F₂ : M.Face) (h₁ : tspChain M F₁ l₁ F₁)
    (h₂ : tspChain M F₂ l₂ F₂)
    (hsc₁ : ∀ p ∈ l₁, M.σ.SameCycle p.1 p.2) (hsc₂ : ∀ p ∈ l₂, M.σ.SameCycle p.1 p.2)
    (hlen : l₁.length + l₂.length = n + 1) (hpos₁ : 1 ≤ l₁.length) (hpos₂ : 1 ≤ l₂.length)
    (hsum : (l₁.map (tspK M G)).sum + (l₂.map (tspK M G)).sum = Y) : False := by
  rcases tsp_curve_or_zero τ hG l₁ F₁ h₁ hsc₁ with z₁ | ⟨m₁, hm₁, S₁, hS₁⟩ <;>
    rcases tsp_curve_or_zero τ hG l₂ F₂ h₂ hsc₂ with z₂ | ⟨m₂, hm₂, S₂, hS₂⟩
  · exact hY.ne_zero (by rw [← hsum, z₁, z₂, add_zero])
  · have := hmin m₂ S₂ (by rw [hS₂, ← hsum, z₁, zero_add])
    omega
  · have := hmin m₁ S₁ (by rw [hS₁, ← hsum, z₂, add_zero])
    omega
  · refine tsp_lattice hY hne hBY (c₁ := (m₁ : ℤ) + 1) (c₂ := (m₂ : ℤ) + 1) ?_ (by omega)
      (by omega) (hwdA m₁ S₁) (hwdA m₂ S₂) (hwdB m₁ S₁) (hwdB m₂ S₂)
      (by rw [hS₁, hS₂, hsum])
    rw [← hn]
    push_cast
    omega

/-! ## 列表求和 -/

lemma tsp_sum_range'_add {A : Type*} [AddCommMonoid A] (h : ℕ → A) (a l₁ l₂ : ℕ) :
    ((List.range' a (l₁ + l₂)).map h).sum =
      ((List.range' a l₁).map h).sum + ((List.range' (a + l₁) l₂).map h).sum := by
  rw [← List.range'_append_1, List.map_append, List.sum_append]

lemma tsp_sum_split4 {A : Type*} [AddCommMonoid A] (h : ℕ → A) (i x y : ℕ) :
    ((List.range' i (x + 1 + (y + 1))).map h).sum =
      h i + ((List.range' (i + 1) x).map h).sum +
        (h (i + (x + 1)) + ((List.range' (i + (x + 1) + 1) y).map h).sum) := by
  rw [tsp_sum_range'_add h i (x + 1) (y + 1)]
  simp only [List.range'_succ, List.map_cons, List.sum_cons]

lemma tsp_sum_period {A : Type*} [AddCommMonoid A] (h : ℕ → A) (N : ℕ)
    (hper : ∀ k, h (k + N) = h k) :
    ∀ a, ((List.range' a N).map h).sum = ((List.range' 0 N).map h).sum
  | 0 => rfl
  | a + 1 => by
    rw [← tsp_sum_period h N hper a]
    cases N with
    | zero => rfl
    | succ N =>
      rw [tsp_sum_range'_add h (a + 1) N 1, List.range'_succ (s := a) (n := N), List.map_cons,
        List.sum_cons]
      have e : ((List.range' (a + 1 + N) 1).map h).sum = h a := by
        rw [List.range'_one, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
          show a + 1 + N = a + (N + 1) by omega, hper]
      rw [e]
      exact add_comm _ _

lemma tsp_sum_range'_zero {A : Type*} [AddCommMonoid A] (h : ℕ → A) :
    ∀ N : ℕ, ((List.range' 0 N).map h).sum = ∑ i : Fin N, h i
  | 0 => by simp
  | N + 1 => by
    rw [tsp_sum_range'_add h 0 N 1, tsp_sum_range'_zero h N, Fin.sum_univ_castSucc]
    simp

/-! ## 曲线的角对按自然数下标循环排开 -/

/-- 曲线的第 `k mod (n+1)` 个角对。 -/
def tspF {n : ℕ} (S : M.VFCurve n) (k : ℕ) : D × D :=
  (S.inC (Fin.ofNat (n + 1) k), S.outC (Fin.ofNat (n + 1) k))

lemma tspF_face {n : ℕ} (S : M.VFCurve n) (k : ℕ) :
    M.cornerFace (tspF S k).2 = M.cornerFace (tspF S (k + 1)).1 := by
  have e : Fin.ofNat (n + 1) (k + 1) = Fin.ofNat (n + 1) k + 1 := by
    apply Fin.ext
    rw [Fin.val_add]
    exact Nat.add_mod k 1 (n + 1)
  simp only [tspF, e]
  exact S.same_face _

lemma tspF_per {n : ℕ} (S : M.VFCurve n) (k : ℕ) : tspF S (k + (n + 1)) = tspF S k := by
  have e : Fin.ofNat (n + 1) (k + (n + 1)) = Fin.ofNat (n + 1) k :=
    Fin.ext (Nat.add_mod_right k (n + 1))
  simp only [tspF, e]

lemma tspF_val {n : ℕ} (S : M.VFCurve n) (i : Fin (n + 1)) :
    tspF S i.val = (S.inC i, S.outC i) := by
  have e : Fin.ofNat (n + 1) i.val = i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
  simp only [tspF, e]

lemma tspF_sc {n : ℕ} (S : M.VFCurve n) (k : ℕ) : M.σ.SameCycle (tspF S k).1 (tspF S k).2 :=
  S.same_vertex _

lemma tspF_chain {n : ℕ} (S : M.VFCurve n) (a len : ℕ) :
    tspChain M (M.cornerFace (tspF S a).1) ((List.range' a len).map (tspF S))
      (M.cornerFace (tspF S (a + len)).1) := by
  induction len generalizing a with
  | zero => exact rfl
  | succ len ih =>
    rw [List.range'_succ, List.map_cons, tspChain_cons]
    refine ⟨rfl, ?_⟩
    rw [tspF_face S a, show a + (len + 1) = a + 1 + len by omega]
    exact ih (a + 1)

lemma tspF_sum (τ : M.TorusCoords) {G : D → ℤ × ℤ} (hG : ∀ d, G (M.φ d) = G d + τ.ω d)
    {n : ℕ} (S : M.VFCurve n) (a : ℕ) :
    (((List.range' a (n + 1)).map (tspF S)).map (tspK M G)).sum = τ.curveCls S := by
  rw [List.map_map, tsp_sum_period (tspK M G ∘ tspF S) (n + 1)
      (fun k => by simp only [Function.comp_apply, tspF_per]) a,
    tsp_sum_range'_zero, τ.curveCls_eq_sumG' S hG]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Function.comp_apply, tspF_val, tspK]

/-! ## 主定理 -/

/-- 类为 `Y`（本原）的曲线中顶点最少者，若顶点数等于 `det XA Y`，而 `XA`、`XB` 两个不同的类
都满足弱对偶且在 `Y` 上取同一值，则它是简单的。 -/
theorem isSimple_of_min_pf (τ : M.TorusCoords) {Y XA XB : ℤ × ℤ} (hY : Lattice.Primitive Y)
    (hwdA : ∀ m (S : M.VFCurve m), det XA (τ.curveCls S) ≤ (m : ℤ) + 1)
    (hwdB : ∀ m (S : M.VFCurve m), det XB (τ.curveCls S) ≤ (m : ℤ) + 1)
    (hBY : det XB Y = det XA Y) (hne : XB ≠ XA)
    {n : ℕ} (S : M.VFCurve n) (hS : τ.curveCls S = Y) (hn : ((n + 1 : ℕ) : ℤ) = det XA Y)
    (hmin : ∀ m (S' : M.VFCurve m), τ.curveCls S' = Y → n ≤ m) : S.IsSimple := by
  obtain ⟨G, hG⟩ := τ.exists_facePotential
  have hsplit := tsp_split τ hY hwdA hwdB hBY hne hn hmin hG
  have hsum : ∀ a, (((List.range' a (n + 1)).map (tspF S)).map (tspK M G)).sum = Y :=
    fun a => (tspF_sum τ hG S a).trans hS
  have hmemsc : ∀ (a len : ℕ), ∀ p ∈ (List.range' a len).map (tspF S),
      M.σ.SameCycle p.1 p.2 := by
    intro a len p hp
    obtain ⟨k, -, rfl⟩ := List.mem_map.1 hp
    exact tspF_sc S k
  -- 顶点重复：在两处把角对交叉重接，劈成两个闭角对列表
  have vkey : ∀ a b : ℕ, a < b → b ≤ n →
      M.vert (tspF S a).1 = M.vert (tspF S b).1 → False := by
    intro a b hab hbn hv
    have hsc := (M.vert_eq_iff _ _).1 hv
    have c1 := tspF_chain S (a + 1) (b - a - 1)
    rw [show a + 1 + (b - a - 1) = b by omega, ← tspF_face S a] at c1
    have c2 := tspF_chain S (b + 1) (n + a - b)
    rw [show b + 1 + (n + a - b) = a + (n + 1) by omega, tspF_per, ← tspF_face S b] at c2
    have hs := hsum a
    rw [List.map_map, show n + 1 = b - a - 1 + 1 + (n + a - b + 1) by omega, tsp_sum_split4,
      show a + (b - a - 1 + 1) = b by omega] at hs
    refine hsplit (((tspF S b).1, (tspF S a).2) :: (List.range' (a + 1) (b - a - 1)).map (tspF S))
      (((tspF S a).1, (tspF S b).2) :: (List.range' (b + 1) (n + a - b)).map (tspF S))
      (M.cornerFace (tspF S b).1) (M.cornerFace (tspF S a).1)
      (tspChain_cons.2 ⟨rfl, c1⟩) (tspChain_cons.2 ⟨rfl, c2⟩) ?_ ?_ ?_ (by simp) (by simp) ?_
    · intro p hp
      rcases List.mem_cons.1 hp with rfl | hp
      · exact hsc.symm.trans (tspF_sc S a)
      · exact hmemsc _ _ p hp
    · intro p hp
      rcases List.mem_cons.1 hp with rfl | hp
      · exact hsc.trans (tspF_sc S b)
      · exact hmemsc _ _ p hp
    · simp only [List.length_cons, List.length_map, List.length_range']
      omega
    · rw [← hs]
      simp only [List.map_cons, List.sum_cons, List.map_map, Function.comp_apply, tspK]
      abel
  -- 面重复：在两处断开，劈成两段
  have fkey : ∀ a b : ℕ, a < b → b ≤ n →
      M.cornerFace (tspF S a).2 = M.cornerFace (tspF S b).2 → False := by
    intro a b hab hbn hf
    have c1 := tspF_chain S (a + 1) (b - a)
    rw [show a + 1 + (b - a) = b + 1 by omega, ← tspF_face S b, ← hf, tspF_face S a] at c1
    have c2 := tspF_chain S (b + 1) (n + 1 - (b - a))
    rw [show b + 1 + (n + 1 - (b - a)) = a + 1 + (n + 1) by omega, tspF_per, ← tspF_face S b,
      ← hf, tspF_face S a] at c2
    have hs := hsum (a + 1)
    rw [List.map_map, show n + 1 = (b - a) + (n + 1 - (b - a)) by omega, tsp_sum_range'_add,
      show a + 1 + (b - a) = b + 1 by omega] at hs
    refine hsplit ((List.range' (a + 1) (b - a)).map (tspF S))
      ((List.range' (b + 1) (n + 1 - (b - a))).map (tspF S))
      (M.cornerFace (tspF S (a + 1)).1) (M.cornerFace (tspF S (a + 1)).1) c1 c2
      (hmemsc _ _) (hmemsc _ _) ?_ ?_ ?_ ?_
    · simp only [List.length_map, List.length_range']
      omega
    · simp only [List.length_map, List.length_range']
      omega
    · simp only [List.length_map, List.length_range']
      omega
    · rw [List.map_map, List.map_map]
      exact hs
  show Injective S.vertex ∧ Injective S.face
  refine ⟨fun i j hij => ?_, fun i j hij => ?_⟩
  · by_contra hij'
    have hne' : i.val ≠ j.val := fun h => hij' (Fin.ext h)
    have hv : ∀ k : Fin (n + 1), S.vertex k = M.vert (tspF S k.val).1 := fun k => by
      simp only [tspF_val, VFCurve.vertex]
    rw [hv, hv] at hij
    rcases Nat.lt_or_gt_of_ne hne' with h | h
    · exact vkey _ _ h (Nat.le_of_lt_succ j.isLt) hij
    · exact vkey _ _ h (Nat.le_of_lt_succ i.isLt) hij.symm
  · by_contra hij'
    have hne' : i.val ≠ j.val := fun h => hij' (Fin.ext h)
    have hv : ∀ k : Fin (n + 1), S.face k = M.cornerFace (tspF S k.val).2 := fun k => by
      simp only [tspF_val, VFCurve.face]
    rw [hv, hv] at hij
    rcases Nat.lt_or_gt_of_ne hne' with h | h
    · exact fkey _ _ h (Nat.le_of_lt_succ j.isLt) hij
    · exact fkey _ _ h (Nat.le_of_lt_succ i.isLt) hij.symm

end GNW.CMap.TorusCoords
