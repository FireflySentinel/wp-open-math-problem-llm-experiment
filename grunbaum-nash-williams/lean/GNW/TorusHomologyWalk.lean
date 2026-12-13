module

public import GNW.TorusHomologyBasic

@[expose] public section

/-!
# 对偶闭途径给出的曲线

* `CMap.homDual`：对偶地图，`σ` 换成 `φ`，`α` 不变；它的顶点就是 `M` 的面
  （`homDual.vert d = face d`，`homDual.head d = face (α d)`）。
* `CMap.IsVWalk u L w`：沿半边列表 `L` 从顶点 `u` 走到 `w`。在对偶地图里，它就是依次穿过
  `L` 中各边、从面走到面的对偶途径。
* `VFCurve.ofDarts`：对偶闭途径 `w 0, …, w n` 给出一条只在顶点处碰图的闭曲线：在 `vert (w i)`
  处从角 `σ⁻¹ (w i)` 进、从角 `w i` 出，扇区恰为 `{w i}`。于是曲线与任意按半边给值的 `f` 的交数
  为 `∑ i, f (w i)`（`crossingN_ofDarts`）。
* `exists_curve_of_dualWalk`：非空的对偶闭途径 `L`（其中每个半边 `d` 都有 `σ d ≠ d`）给出
  曲线 `S`，`S.crossingN f = (L.map f).sum`。
-/

open Equiv Function

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace GNW

namespace CMap

variable {D : Type*} [Fintype D] [DecidableEq D] (M : CMap D)

/-! ## 对偶地图 -/

/-- 对偶地图：旋转换成面置换 `φ`，边对合不变。 -/
def homDual : CMap D where
  σ := M.φ
  α := M.α
  α_α := M.α_α
  α_ne := M.α_ne

@[simp] lemma homDual_σ : M.homDual.σ = M.φ := rfl
@[simp] lemma homDual_α : M.homDual.α = M.α := rfl

lemma homDual_vert (d : D) : M.homDual.vert d = M.face d := rfl
lemma homDual_head (d : D) : M.homDual.head d = M.face (M.α d) := rfl

/-! ## 途径 -/

/-- 沿顶点走的途径：依次走过半边 `L`，从 `u` 走到 `w`。 -/
def IsVWalk : M.Vertex → List D → M.Vertex → Prop
  | u, [], w => u = w
  | u, d :: L, w => M.vert d = u ∧ IsVWalk (M.head d) L w

variable {M}

@[simp] lemma isVWalk_nil {u w : M.Vertex} : M.IsVWalk u [] w ↔ u = w := Iff.rfl

@[simp] lemma isVWalk_cons {u w : M.Vertex} {d : D} {L : List D} :
    M.IsVWalk u (d :: L) w ↔ M.vert d = u ∧ M.IsVWalk (M.head d) L w := Iff.rfl

lemma IsVWalk.append : ∀ {u v w : M.Vertex} {L L' : List D},
    M.IsVWalk u L v → M.IsVWalk v L' w → M.IsVWalk u (L ++ L') w
  | u, v, w, [], L', h, h' => by
    simp only [isVWalk_nil] at h
    subst h
    simpa using h'
  | u, v, w, d :: L, L', h, h' => by
    simp only [isVWalk_cons] at h
    simp only [List.cons_append, isVWalk_cons]
    exact ⟨h.1, IsVWalk.append h.2 h'⟩

lemma IsVWalk.reverse : ∀ {u w : M.Vertex} {L : List D},
    M.IsVWalk u L w → M.IsVWalk w (L.reverse.map M.α) u
  | u, w, [], h => by
    simp only [isVWalk_nil] at h
    subst h
    simp
  | u, w, d :: L, h => by
    simp only [isVWalk_cons] at h
    simp only [List.reverse_cons, List.map_append, List.map_cons, List.map_nil]
    refine IsVWalk.append (IsVWalk.reverse h.2) ?_
    simp only [isVWalk_cons, isVWalk_nil]
    refine ⟨rfl, ?_⟩
    rw [← h.1]
    simp [head]

/-- `k` 次重复。 -/
def repList (L : List D) : ℕ → List D
  | 0 => []
  | k + 1 => L ++ repList L k

lemma IsVWalk.repList {u : M.Vertex} {L : List D} (h : M.IsVWalk u L u) :
    ∀ k, M.IsVWalk u (CMap.repList L k) u
  | 0 => by simp [CMap.repList]
  | k + 1 => by
    simp only [CMap.repList]
    exact h.append (IsVWalk.repList h k)

lemma mem_repList {L : List D} {d : D} : ∀ {k}, d ∈ CMap.repList L k → d ∈ L
  | 0, h => by simp [CMap.repList] at h
  | k + 1, h => by
    simp only [CMap.repList, List.mem_append] at h
    rcases h with h | h
    · exact h
    · exact mem_repList h

lemma sum_repList {A : Type*} [AddCommMonoid A] (L : List D) (f : D → A) :
    ∀ k, ((CMap.repList L k).map f).sum = k • (L.map f).sum
  | 0 => by simp [CMap.repList]
  | k + 1 => by
    simp only [CMap.repList, List.map_append, List.sum_append, sum_repList L f k]
    rw [succ_nsmul']

lemma repList_ne_nil {L : List D} (hL : L ≠ []) {k : ℕ} (hk : k ≠ 0) : CMap.repList L k ≠ [] := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
  simp [CMap.repList, hL]

lemma sum_reverse_map_α (L : List D) (g : D → ℤ) (hg : ∀ d, g (M.α d) = -g d) :
    ((L.reverse.map M.α).map g).sum = -(L.map g).sum := by
  rw [List.map_map, List.map_reverse, List.sum_reverse]
  induction L with
  | nil => simp
  | cons d L ih =>
    simp only [List.map_cons, List.sum_cons, Function.comp_apply, hg, ih]
    ring

variable (M) in
/-- `k` 倍的途径（`k < 0` 时用反向途径）。 -/
def powList (L : List D) (k : ℤ) : List D :=
  if 0 ≤ k then CMap.repList L k.toNat else CMap.repList (L.reverse.map M.α) (-k).toNat

lemma IsVWalk.powList {u : M.Vertex} {L : List D} (h : M.IsVWalk u L u) (k : ℤ) :
    M.IsVWalk u (M.powList L k) u := by
  unfold CMap.powList
  split_ifs
  · exact h.repList _
  · exact h.reverse.repList _

lemma sum_powList (L : List D) (g : D → ℤ) (hg : ∀ d, g (M.α d) = -g d) (k : ℤ) :
    ((M.powList L k).map g).sum = k * (L.map g).sum := by
  unfold CMap.powList
  split_ifs with hk
  · rw [sum_repList, nsmul_eq_mul, Int.toNat_of_nonneg hk]
  · rw [sum_repList, nsmul_eq_mul, sum_reverse_map_α L g hg, Int.toNat_of_nonneg (by omega)]
    ring

lemma mem_powList {L : List D} {k : ℤ} {d : D} (h : d ∈ M.powList L k) :
    d ∈ L ∨ ∃ e ∈ L, d = M.α e := by
  unfold CMap.powList at h
  split_ifs at h
  · exact Or.inl (mem_repList h)
  · have := mem_repList h
    simp only [List.mem_map, List.mem_reverse] at this
    obtain ⟨e, he, rfl⟩ := this
    exact Or.inr ⟨e, he, rfl⟩

lemma powList_ne_nil {L : List D} (hL : L ≠ []) {k : ℤ} (hk : k ≠ 0) : M.powList L k ≠ [] := by
  unfold CMap.powList
  split_ifs with h
  · exact repList_ne_nil hL (by omega)
  · exact repList_ne_nil (by simpa using hL) (by omega)

lemma IsVWalk.getElem_succ : ∀ {u w : M.Vertex} {L : List D}, M.IsVWalk u L w →
    ∀ (i : ℕ) (h : i + 1 < L.length), M.vert L[i + 1] = M.head L[i]
  | u, w, [], _, i, h => by simp at h
  | u, w, d :: L, hw, i, h => by
    simp only [isVWalk_cons] at hw
    cases i with
    | zero =>
      cases L with
      | nil => simp at h
      | cons e L =>
        simp only [isVWalk_cons] at hw
        simpa using hw.2.1
    | succ i =>
      simp only [List.getElem_cons_succ]
      exact IsVWalk.getElem_succ hw.2 i (by simp at h; omega)

lemma IsVWalk.vert_getElem_zero {u w : M.Vertex} {L : List D} (hw : M.IsVWalk u L w)
    (h : 0 < L.length) : M.vert L[0] = u := by
  cases L with
  | nil => simp at h
  | cons d L =>
    simp only [isVWalk_cons] at hw
    simpa using hw.1

lemma IsVWalk.head_getLast : ∀ {u w : M.Vertex} {L : List D} (hw : M.IsVWalk u L w)
    (h : L ≠ []), M.head (L.getLast h) = w
  | u, w, [], _, h => absurd rfl h
  | u, w, [d], hw, _ => by
    simp only [isVWalk_cons, isVWalk_nil] at hw
    simpa using hw.2
  | u, w, d :: e :: L, hw, _ => by
    simp only [isVWalk_cons] at hw
    rw [List.getLast_cons (List.cons_ne_nil e L)]
    exact IsVWalk.head_getLast (show M.IsVWalk (M.head d) (e :: L) w from hw.2) _

/-! ## 由半边序列给出的曲线 -/

namespace VFCurve

/-- 对偶闭途径 `w` 给出的曲线：在 `vert (w i)` 处从角 `σ⁻¹ (w i)` 进、从角 `w i` 出。 -/
def ofDarts {n : ℕ} (w : Fin (n + 1) → D) (hσ : ∀ i, M.σ (w i) ≠ w i)
    (hstep : ∀ i, M.face (M.α (w i)) = M.face (w (i + 1))) : M.VFCurve n where
  inC i := M.σ.symm (w i)
  outC := w
  same_vertex i := ⟨1, by simp⟩
  ne i h := by
    apply hσ i
    have := congrArg M.σ h
    rw [Equiv.apply_symm_apply] at this
    exact this.symm
  same_face i := by
    rw [M.cornerFace_eq]
    show _ = M.face (M.σ (M.σ.symm (w (i + 1))))
    rw [Equiv.apply_symm_apply]
    exact hstep i

lemma crossingN_ofDarts {n : ℕ} (w : Fin (n + 1) → D) (hσ : ∀ i, M.σ (w i) ≠ w i)
    (hstep : ∀ i, M.face (M.α (w i)) = M.face (w (i + 1))) (f : D → ℤ) :
    (ofDarts w hσ hstep).crossingN f = ∑ i, f (w i) := by
  unfold crossingN
  refine Finset.sum_congr rfl fun i _ => ?_
  set S := ofDarts w hσ hstep with hS
  have hlen : S.sectorLen i = 1 := by
    apply le_antisymm
    · exact Nat.find_min' _ ⟨one_pos, by simp [hS, ofDarts]⟩
    · exact S.sectorLen_pos i
  rw [S.sum_sector f i, hlen, Finset.sum_range_one, zero_add, pow_one]
  simp [hS, ofDarts]

end VFCurve

/-- 非空的对偶闭途径（每个半边 `d` 都有 `σ d ≠ d`）给出一条曲线，它与按半边给值的 `f` 的交数
为 `f` 沿途径之和。 -/
theorem exists_curve_of_dualWalk {F : M.homDual.Vertex} {L : List D} (hL : L ≠ [])
    (hw : M.homDual.IsVWalk F L F) (hσ : ∀ d ∈ L, M.σ d ≠ d) :
    ∃ n, ∃ S : M.VFCurve n, ∀ f : D → ℤ, S.crossingN f = (L.map f).sum := by
  obtain ⟨n, hn⟩ : ∃ n, L.length = n + 1 :=
    ⟨L.length - 1, by have := List.length_pos_of_ne_nil hL; omega⟩
  have key : ∀ (a b : ℕ) (ha : a < L.length) (hb : b < L.length), a = b → L[a] = L[b] := by
    intro a b ha hb h; subst h; rfl
  let w : Fin (n + 1) → D := fun i => L[i.val]'(by rw [hn]; exact i.isLt)
  have hwσ : ∀ i, M.σ (w i) ≠ w i := fun i => hσ _ (List.getElem_mem _)
  have hstep : ∀ i, M.face (M.α (w i)) = M.face (w (i + 1)) := by
    intro i
    show M.homDual.head (w i) = M.homDual.vert (w (i + 1))
    have hv : (i + 1 : Fin (n + 1)).val = if i = Fin.last n then 0 else i.val + 1 :=
      Fin.val_add_one i
    by_cases hi : i = Fin.last n
    · have h0 : (i + 1 : Fin (n + 1)).val = 0 := by rw [hv]; simp [hi]
      have e1 : w (i + 1) = L[0]'(by omega) := key _ _ _ _ h0
      have e2 : w i = L.getLast hL := by
        rw [List.getLast_eq_getElem]
        exact key _ _ _ _ (by rw [hi, Fin.val_last]; omega)
      rw [e1, e2, hw.head_getLast hL, hw.vert_getElem_zero (by omega)]
    · have h1 : (i + 1 : Fin (n + 1)).val = i.val + 1 := by rw [hv]; simp [hi]
      have hlt : i.val + 1 < L.length := by
        rw [hn]
        have : i.val ≠ n := fun h => hi (Fin.ext (by simpa using h))
        have := i.isLt
        omega
      have e1 : w (i + 1) = L[i.val + 1] := key _ _ _ _ h1
      rw [e1, hw.getElem_succ i.val hlt]
  refine ⟨n, VFCurve.ofDarts w hwσ hstep, fun f => ?_⟩
  rw [VFCurve.crossingN_ofDarts, ← List.ofFn_getElem_eq_map, List.sum_ofFn]
  exact Fintype.sum_equiv (finCongr hn.symm) _ _ (fun i => rfl)

end CMap

end GNW
