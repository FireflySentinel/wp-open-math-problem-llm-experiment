module

public import GNW.TorusFiveRowsCore
public import GNW.TorusHomology

@[expose] public section

/-!
# 短弧（PROOF.md 5.2）第一块：闭曲线的交数与分界右方的后继封闭

环面上只在顶点处碰图的闭曲线 `S`。半边 `d` 落在 `S` 的扇区里的次数记 `S.fsMu d`；沿 `d` 走一步的交数
`S.fsCpt d = S.fsMu d - S.fsMu (α d)`；途径（半边列表）的交数 `S.fsCr L` 是各步之和。

* `fsCr_eq_of_walks`：只要 `S` 与类为零的整系数闭链交数为零（由 `GNW/TorusStripWalk.lean` 的
  `crossingN_balancedN` 得到），同起点、同终点、同位移的两条途径交数相同。
* `fsFwalk k`：曲线第 `k` 段在面内沿 `φ` 走的半边；`S` 简单时它的交数为零（`fsCr_fwalk`）。
* `FsLift`：`S` 在普覆中逐行的一个提升（第 `r` 行的点是 `S` 的第 `idx r` 个顶点，位置 `pos r`，
  `A` 出半边 `o r`）。
* `FsLift.right_closed`：`S` 简单、在每个经过点处 `A` 出半边在扇区内且 `A` 入半边反向不在扇区内时，
  “每行在提升点的出间隙及其右方”这个间隙集合对行图的弧后继封闭。
-/

open Equiv Function

set_option linter.unusedSectionVars false

namespace GNW.CMap

variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D}

/-! ## 途径的计数链 -/

/-- 途径 `L` 走过半边 `x` 的次数。 -/
def fsWch (L : List D) (x : D) : ℤ := (L.map fun d => if x = d then (1 : ℤ) else 0).sum

lemma fsWch_cons (d : D) (L : List D) (x : D) :
    fsWch (d :: L) x = (if x = d then 1 else 0) + fsWch L x := by
  simp only [fsWch, List.map_cons, List.sum_cons]

lemma fs_ite_α_eq (x d : D) :
    (if M.α x = d then (1 : ℤ) else 0) = if x = M.α d then 1 else 0 := by
  by_cases h : x = M.α d
  · subst h; simp [M.α_α]
  · rw [if_neg h, if_neg]
    intro h'
    apply h
    rw [← h', M.α_α]

lemma fs_ite_eq_comm {β : Type*} [DecidableEq β] (a b : β) :
    (if a = b then (1 : ℤ) else 0) = if b = a then 1 else 0 := by
  by_cases h : a = b
  · subst h; rfl
  · rw [if_neg h, if_neg (Ne.symm h)]

/-- 反向途径的和。 -/
lemma fsSum_rev_α {β : Type*} [AddCommGroup β] (L : List D) (g : D → β)
    (hg : ∀ d, g (M.α d) = -g d) : ((L.reverse.map M.α).map g).sum = -(L.map g).sum := by
  rw [List.map_map, List.map_reverse, List.sum_reverse]
  induction L with
  | nil => simp
  | cons d L ih =>
    simp only [List.map_cons, List.sum_cons, Function.comp_apply, hg, ih]
    abel

lemma fsFlowN_wch_cons (d : D) (L : List D) (x : D) :
    M.flowN (fsWch (d :: L)) x =
      ((if x = d then 1 else 0) - (if x = M.α d then 1 else 0)) + M.flowN (fsWch L) x := by
  simp only [flowN, fsWch_cons, fs_ite_α_eq]
  ring

/-- 途径的计数链的边界：起点 `+1`、终点 `-1`。 -/
lemma fsWch_bd : ∀ {u w : M.Vertex} {L : List D}, M.IsVWalk u L w → ∀ v : M.Vertex,
    ∑ d ∈ Finset.univ.filter (fun d => M.vert d = v), M.flowN (fsWch L) d =
      (if v = u then 1 else 0) - (if v = w then 1 else 0)
  | u, w, [], h, v => by
    simp only [isVWalk_nil] at h
    subst h
    simp [flowN, fsWch]
  | u, w, d :: L, h, v => by
    simp only [isVWalk_cons] at h
    have ih := fsWch_bd h.2 v
    rw [Finset.sum_congr rfl fun x _ => fsFlowN_wch_cons d L x, Finset.sum_add_distrib, ih,
      Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have e : M.vert (M.α d) = M.head d := rfl
    rw [e, h.1, fs_ite_eq_comm u v, fs_ite_eq_comm (M.head d) v]
    ring

lemma fsPairN_wch (τ : M.TorusCoords) : ∀ L : List D, τ.pairN (fsWch L) = (L.map τ.ω).sum
  | [] => by simp [TorusCoords.pairN, fsWch]
  | d :: L => by
    have ih := fsPairN_wch τ L
    unfold TorusCoords.pairN at ih ⊢
    simp only [fsWch_cons, add_smul, Finset.sum_add_distrib, ite_smul, one_smul, zero_smul,
      Finset.sum_ite_eq', Finset.mem_univ, if_true, ih, List.map_cons, List.sum_cons]

/-- `∑_{j < m} f j` 写成列表的和。 -/
lemma fsLsum_range {β : Type*} [AddCommMonoid β] (f : ℕ → β) :
    ∀ m, ((List.range m).map f).sum = ∑ j ∈ Finset.range m, f j
  | 0 => by simp
  | m + 1 => by
    rw [List.range_succ, List.map_append, List.sum_append, fsLsum_range f m, Finset.sum_range_succ]
    simp

/-- 沿 `φ` 走的半边构成途径。 -/
lemma fsIsVWalk_phi (d : D) : ∀ m : ℕ,
    M.IsVWalk (M.vert d) ((List.range m).map fun t => (M.φ ^ t) d) (M.vert ((M.φ ^ m) d))
  | 0 => by simp
  | m + 1 => by
    rw [List.range_succ, List.map_append]
    refine (fsIsVWalk_phi d m).append ?_
    show M.IsVWalk _ [(M.φ ^ m) d] _
    refine ⟨rfl, ?_⟩
    show M.head ((M.φ ^ m) d) = M.vert ((M.φ ^ (m + 1)) d)
    rw [pow_succ', Perm.mul_apply, φ_apply, vert_σ]
    rfl

namespace VFCurve

variable {n : ℕ} (S : M.VFCurve n)

/-! ## 扇区计数与交数 -/

/-- 半边 `d` 落在几个扇区里。 -/
def fsMu (d : D) : ℤ := ∑ i, if d ∈ S.sector i then 1 else 0

/-- 沿半边 `d` 走一步的交数。 -/
def fsCpt (d : D) : ℤ := S.fsMu d - S.fsMu (M.α d)

/-- 途径（半边列表）的交数。 -/
def fsCr (L : List D) : ℤ := (L.map S.fsCpt).sum

lemma fsMu_nonneg (d : D) : 0 ≤ S.fsMu d :=
  Finset.sum_nonneg fun i _ => by split_ifs <;> norm_num

lemma fsCpt_α (d : D) : S.fsCpt (M.α d) = -S.fsCpt d := by
  simp only [fsCpt, M.α_α]; ring

@[simp] lemma fsCr_nil : S.fsCr [] = 0 := rfl

lemma fsCr_cons (d : D) (L : List D) : S.fsCr (d :: L) = S.fsCpt d + S.fsCr L := by
  simp [fsCr]

lemma fsCr_append (L L' : List D) : S.fsCr (L ++ L') = S.fsCr L + S.fsCr L' := by
  simp [fsCr, List.map_append, List.sum_append]

lemma fsCr_reverse (L : List D) : S.fsCr (L.reverse.map M.α) = -S.fsCr L := by
  unfold fsCr
  exact sum_reverse_map_α L S.fsCpt S.fsCpt_α

lemma fsCrossingN_eq (f : D → ℤ) : S.crossingN f = ∑ d, S.fsMu d * f d := by
  unfold crossingN fsMu
  simp only [Finset.sum_mul, boole_mul]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_ite_mem, Finset.univ_inter]

lemma fsCrossingN_wch : ∀ L : List D, S.crossingN (M.flowN (fsWch L)) = S.fsCr L
  | [] => by
    rw [fsCrossingN_eq]
    simp [flowN, fsWch, fsCr]
  | d :: L => by
    have ih := fsCrossingN_wch L
    rw [fsCrossingN_eq] at ih ⊢
    rw [fsCr_cons, ← ih]
    simp only [fsFlowN_wch_cons, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      mul_boole, Finset.sum_ite_eq', Finset.mem_univ, if_true, fsCpt]

/-- **同端点、同位移的两条途径交数相同**（只要类为零的闭链交数为零）。 -/
theorem fsCr_eq_of_walks (τ : M.TorusCoords)
    (hcross : ∀ m : D → ℤ, M.BalancedN m → τ.pairN m = 0 → S.crossingN (M.flowN m) = 0)
    {u w : M.Vertex} {L₁ L₂ : List D} (h₁ : M.IsVWalk u L₁ w) (h₂ : M.IsVWalk u L₂ w)
    (hc : (L₁.map τ.ω).sum = (L₂.map τ.ω).sum) : S.fsCr L₁ = S.fsCr L₂ := by
  have hlin : ∀ x, M.flowN (fsWch L₁ - fsWch L₂) x = M.flowN (fsWch L₁) x - M.flowN (fsWch L₂) x := by
    intro x; simp only [flowN, Pi.sub_apply]; ring
  have hbal : M.BalancedN (fsWch L₁ - fsWch L₂) := by
    intro v
    rw [Finset.sum_congr rfl fun x _ => hlin x, Finset.sum_sub_distrib, fsWch_bd h₁, fsWch_bd h₂,
      sub_self]
  have hp : τ.pairN (fsWch L₁ - fsWch L₂) = 0 := by
    have : τ.pairN (fsWch L₁ - fsWch L₂) = τ.pairN (fsWch L₁) - τ.pairN (fsWch L₂) := by
      unfold TorusCoords.pairN
      simp only [Pi.sub_apply, sub_smul, Finset.sum_sub_distrib]
    rw [this, fsPairN_wch, fsPairN_wch, hc, sub_self]
  have h0 := hcross _ hbal hp
  have e : S.crossingN (M.flowN (fsWch L₁ - fsWch L₂)) =
      S.crossingN (M.flowN (fsWch L₁)) - S.crossingN (M.flowN (fsWch L₂)) := by
    rw [fsCrossingN_eq, fsCrossingN_eq, fsCrossingN_eq, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [hlin]; ring
  rw [e, fsCrossingN_wch, fsCrossingN_wch] at h0
  linarith

/-! ## 扇区的结构 -/

lemma fsMem_sector_iff (i : Fin (n + 1)) (d : D) :
    d ∈ S.sector i ↔ ∃ s, 1 ≤ s ∧ s ≤ S.sectorLen i ∧ (M.σ ^ s) (S.inC i) = d := by
  unfold sector
  simp only [Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨j, hj, rfl⟩
    exact ⟨j + 1, by omega, by omega, rfl⟩
  · rintro ⟨s, h1, h2, rfl⟩
    exact ⟨s - 1, by omega, by rw [Nat.sub_add_cancel h1]⟩

lemma fsVert_of_mem_sector {i : Fin (n + 1)} {d : D} (h : d ∈ S.sector i) :
    M.vert d = S.vertex i := by
  obtain ⟨s, -, -, rfl⟩ := (S.fsMem_sector_iff i d).1 h
  show M.vert _ = M.vert (S.inC i)
  exact (M.vert_eq_iff _ _).2 (Equiv.Perm.sameCycle_pow_left.2 (Equiv.Perm.SameCycle.refl _ _))

lemma fsVert_outC (i : Fin (n + 1)) : M.vert (S.outC i) = S.vertex i :=
  ((M.vert_eq_iff _ _).2 (S.same_vertex i)).symm

lemma fsInC_not_mem (i : Fin (n + 1)) : S.inC i ∉ S.sector i := by
  intro h
  obtain ⟨s, hs1, hsL, hs⟩ := (S.fsMem_sector_iff i _).1 h
  have hL := S.pow_sectorLen i
  have e : (M.σ ^ S.sectorLen i) (S.inC i) = (M.σ ^ (S.sectorLen i - s)) (S.inC i) := by
    conv_lhs => rw [show S.sectorLen i = (S.sectorLen i - s) + s by omega, pow_add,
      Perm.mul_apply, hs]
  rw [hL] at e
  by_cases h0 : S.sectorLen i - s = 0
  · rw [h0, pow_zero, Perm.one_apply] at e
    exact S.ne i e.symm
  · exact S.sectorLen_min i (m := S.sectorLen i - s) (by omega) (Nat.pos_of_ne_zero h0) e.symm

lemma fsσ_outC_not_mem (i : Fin (n + 1)) : M.σ (S.outC i) ∉ S.sector i := by
  intro h
  obtain ⟨s, hs1, hsL, hs⟩ := (S.fsMem_sector_iff i _).1 h
  have e : (M.σ ^ (s - 1)) (S.inC i) = S.outC i := by
    apply M.σ.injective
    rw [← hs, ← Perm.mul_apply, ← pow_succ', Nat.sub_add_cancel hs1]
  by_cases h0 : s - 1 = 0
  · rw [h0, pow_zero, Perm.one_apply] at e
    exact S.ne i e
  · exact S.sectorLen_min i (m := s - 1) (by omega) (Nat.pos_of_ne_zero h0) e

/-- 不是进出角的角：转过它不改变是否在扇区里。 -/
lemma fsMem_sector_σ_iff {i : Fin (n + 1)} {c : D} (h1 : c ≠ S.inC i) (h2 : c ≠ S.outC i) :
    M.σ c ∈ S.sector i ↔ c ∈ S.sector i := by
  constructor
  · intro h
    obtain ⟨s, hs1, hsL, hs⟩ := (S.fsMem_sector_iff i _).1 h
    have e : (M.σ ^ (s - 1)) (S.inC i) = c := by
      apply M.σ.injective
      rw [← hs, ← Perm.mul_apply, ← pow_succ', Nat.sub_add_cancel hs1]
    have hs0 : s - 1 ≠ 0 := by
      intro h0
      rw [h0, pow_zero, Perm.one_apply] at e
      exact h1 e.symm
    exact (S.fsMem_sector_iff i _).2 ⟨s - 1, by omega, by omega, e⟩
  · intro h
    obtain ⟨s, hs1, hsL, hs⟩ := (S.fsMem_sector_iff i _).1 h
    have hsL' : s ≠ S.sectorLen i := by
      intro hh
      apply h2
      rw [← hs, hh, S.pow_sectorLen]
    refine (S.fsMem_sector_iff i _).2 ⟨s + 1, by omega, by omega, ?_⟩
    rw [pow_succ', Perm.mul_apply, hs]

/-- 简单曲线：顶点 `vertex i` 处的半边只可能落在第 `i` 个扇区。 -/
lemma fsMu_of_vert (hS : S.IsSimple) {i : Fin (n + 1)} {d : D} (hd : M.vert d = S.vertex i) :
    S.fsMu d = if d ∈ S.sector i then 1 else 0 := by
  unfold fsMu
  refine Finset.sum_eq_single i (fun j _ hji => ?_) (by simp)
  rw [if_neg]
  intro hj
  exact hji (hS.1 ((S.fsVert_of_mem_sector hj).symm.trans hd))

lemma fsMu_eq_zero_of_not_mem (hS : S.IsSimple) {i : Fin (n + 1)} {d : D}
    (hd : M.vert d = S.vertex i) (hn : d ∉ S.sector i) : S.fsMu d = 0 := by
  rw [S.fsMu_of_vert hS hd, if_neg hn]

/-! ## 一段面内的途径 -/

/-- 曲线第 `k` 段在面内沿 `φ` 走的半边（从 `σ (outC k)` 走到 `σ (inC (k+1))` 之前）。 -/
def fsFwalk (k : Fin (n + 1)) : List D :=
  (List.range (S.segLen k)).map fun t => (M.φ ^ t) (M.σ (S.outC k))

lemma fsFwalk_isVWalk (k : Fin (n + 1)) :
    M.IsVWalk (S.vertex k) (S.fsFwalk k) (S.vertex (k + 1)) := by
  have h := fsIsVWalk_phi (M := M) (M.σ (S.outC k)) (S.segLen k)
  rw [S.pow_segLen k, vert_σ, vert_σ, S.fsVert_outC] at h
  exact h

lemma fsFwalk_cls (τ : M.TorusCoords) (k : Fin (n + 1)) :
    ((S.fsFwalk k).map τ.ω).sum = τ.segDisp S k := by
  unfold fsFwalk TorusCoords.segDisp
  rw [List.map_map, fsLsum_range]
  rfl

lemma fsFace_phi_pow (d : D) : ∀ t : ℕ, M.face ((M.φ ^ t) d) = M.face d
  | 0 => rfl
  | t + 1 => by rw [pow_succ', Perm.mul_apply, face_φ, fsFace_phi_pow d t]

lemma fsFace_sub_one (i : Fin (n + 1)) : M.cornerFace (S.inC i) = S.face (i - 1) := by
  have h := S.same_face (i - 1)
  rw [sub_add_cancel] at h
  exact h.symm

/-- **简单曲线一段面内途径的交数为零。** -/
theorem fsCr_fwalk (hS : S.IsSimple) (k : Fin (n + 1)) : S.fsCr (S.fsFwalk k) = 0 := by
  set L := S.segLen k with hLdef
  set e : ℕ → D := fun t => (M.φ ^ t) (M.σ (S.outC k)) with hedef
  have heL : e L = M.σ (S.inC (k + 1)) := S.pow_segLen k
  have he0 : e 0 = M.σ (S.outC k) := by simp [hedef]
  have hsucc : ∀ t, e (t + 1) = M.σ (M.α (e t)) := by
    intro t
    show (M.φ ^ (t + 1)) (M.σ (S.outC k)) = M.σ (M.α ((M.φ ^ t) (M.σ (S.outC k))))
    rw [pow_succ', Perm.mul_apply, φ_apply]
  have hmin0 : ∀ t, t < L → e t ≠ M.σ (S.inC (k + 1)) := by
    intro t ht h
    exact Nat.find_min (S.exists_segLen k) ht h
  -- 回到起点就会在 `L` 之前到达终点
  have hnoret : ∀ t, 0 < t → t < L → e t ≠ e 0 := by
    intro t ht0 htL h
    have h' : (M.φ ^ t) (M.σ (S.outC k)) = M.σ (S.outC k) := by
      have := h; rw [he0] at this; exact this
    have : e (L - t) = M.σ (S.inC (k + 1)) := by
      rw [← heL]
      show (M.φ ^ (L - t)) (M.σ (S.outC k)) = (M.φ ^ L) (M.σ (S.outC k))
      conv_rhs => rw [show L = (L - t) + t by omega, pow_add, Perm.mul_apply, h']
    exact hmin0 (L - t) (by omega) this
  have hface : ∀ t, M.face (e t) = S.face k := by
    intro t
    show M.face ((M.φ ^ t) (M.σ (S.outC k))) = M.cornerFace (S.outC k)
    rw [fsFace_phi_pow]
    rfl
  -- 中间的角都不是曲线的进出角
  have hmid : ∀ t, t + 1 < L → S.fsMu (M.σ (M.α (e t))) = S.fsMu (M.α (e t)) := by
    intro t ht
    unfold fsMu
    refine Finset.sum_congr rfl fun i _ => ?_
    have hc1 : M.α (e t) ≠ S.inC i := by
      intro hc
      have hf : S.face (i - 1) = S.face k := by
        rw [← S.fsFace_sub_one i, ← hc]
        show M.face (M.σ (M.α (e t))) = S.face k
        rw [← hsucc, hface]
      have hi : i = k + 1 := by
        have := hS.2 hf
        rw [← this, sub_add_cancel]
      apply hmin0 (t + 1) ht
      rw [hsucc, hc, hi]
    have hc2 : M.α (e t) ≠ S.outC i := by
      intro hc
      have hf : S.face i = S.face k := by
        show M.cornerFace (S.outC i) = S.face k
        rw [← hc]
        show M.face (M.σ (M.α (e t))) = S.face k
        rw [← hsucc, hface]
      have hi : i = k := hS.2 hf
      apply hnoret (t + 1) (by omega) ht
      rw [hsucc, hc, hi, he0]
    by_cases hm : M.α (e t) ∈ S.sector i
    · rw [if_pos hm, if_pos ((S.fsMem_sector_σ_iff hc1 hc2).2 hm)]
    · rw [if_neg hm, if_neg (fun h' => hm ((S.fsMem_sector_σ_iff hc1 hc2).1 h'))]
  have hstart : S.fsMu (e 0) = 0 := by
    rw [he0]
    exact S.fsMu_eq_zero_of_not_mem hS (by rw [vert_σ, S.fsVert_outC]) (S.fsσ_outC_not_mem k)
  have hend : S.fsMu (S.inC (k + 1)) = 0 :=
    S.fsMu_eq_zero_of_not_mem hS rfl (S.fsInC_not_mem (k + 1))
  -- 交数分成伸缩和与各角上的差
  have htel : ∑ t ∈ Finset.range L, (S.fsMu (e t) - S.fsMu (e (t + 1))) =
      S.fsMu (e 0) - S.fsMu (e L) :=
    Finset.sum_range_sub' (fun t => S.fsMu (e t)) L
  have hsplit : S.fsCr (S.fsFwalk k) = (S.fsMu (e 0) - S.fsMu (e L)) +
      ∑ t ∈ Finset.range L, (S.fsMu (M.σ (M.α (e t))) - S.fsMu (M.α (e t))) := by
    rw [← htel, ← Finset.sum_add_distrib]
    unfold fsCr fsFwalk
    rw [List.map_map, fsLsum_range]
    refine Finset.sum_congr rfl fun t _ => ?_
    show S.fsMu (e t) - S.fsMu (M.α (e t)) = _
    rw [hsucc t]
    ring
  rw [hsplit]
  rcases Nat.eq_zero_or_pos L with hL0 | hLpos
  · rw [hL0]; simp
  · obtain ⟨L', hL'⟩ : ∃ L', L = L' + 1 := ⟨L - 1, by omega⟩
    have hz : ∑ t ∈ Finset.range L', (S.fsMu (M.σ (M.α (e t))) - S.fsMu (M.α (e t))) = 0 :=
      Finset.sum_eq_zero fun t ht => by
        rw [Finset.mem_range] at ht
        rw [hmid t (by omega), sub_self]
    have hlast : M.α (e L') = S.inC (k + 1) := by
      apply M.σ.injective
      rw [← hsucc, ← hL', heL]
    rw [hL', Finset.sum_range_succ, hz, hlast, hstart, ← hL', heL, hend]
    ring

end VFCurve

/-! ## 行上的途径与提升 -/

namespace TorusCoords.TightSetup

variable {τ : M.TorusCoords} (St : τ.TightSetup)

lemma fsNext_pow_succ_val (g : St.Gap) (j : ℕ) :
    ((St.gNext ^ (j + 1)) g).1 =
      (M.rowNext St.A ((St.gNext ^ j) g).1.1, ((St.gNext ^ j) g).1.2 + τ.ω ((St.gNext ^ j) g).1.1) := by
  rw [pow_succ', Perm.mul_apply]
  rfl

/-- 从 `gNext^m g` 的尾沿行向左走回 `g` 的尾。 -/
noncomputable def fsRowL (g : St.Gap) (m : ℕ) : List D :=
  ((List.range m).reverse).map fun j => M.α ((St.gNext ^ j) g).1.1

lemma fsRowL_succ (g : St.Gap) (m : ℕ) :
    St.fsRowL g (m + 1) = M.α ((St.gNext ^ m) g).1.1 :: St.fsRowL g m := by
  simp [fsRowL, List.range_succ]

lemma fsRowL_isVWalk (g : St.Gap) : ∀ m : ℕ,
    M.IsVWalk (M.vert ((St.gNext ^ m) g).1.1) (St.fsRowL g m) (M.vert g.1.1)
  | 0 => by simp [fsRowL]
  | m + 1 => by
    rw [fsRowL_succ]
    simp only [isVWalk_cons]
    refine ⟨?_, ?_⟩
    · rw [St.fsNext_pow_succ_val g m]
      exact (St.hA.vert_rowNext ((St.gNext ^ m) g).2).symm
    · have e : M.head (M.α ((St.gNext ^ m) g).1.1) = M.vert ((St.gNext ^ m) g).1.1 := by
        simp [head, M.α_α]
      rw [e]
      exact fsRowL_isVWalk g m

lemma fsRowL_cls (g : St.Gap) : ∀ m : ℕ,
    ((St.fsRowL g m).map τ.ω).sum = g.1.2 - ((St.gNext ^ m) g).1.2
  | 0 => by simp [fsRowL]
  | m + 1 => by
    rw [fsRowL_succ, List.map_cons, List.sum_cons, fsRowL_cls g m, τ.ω_α, St.fsNext_pow_succ_val g m]
    dsimp only
    abel

lemma fsRowL_cr {n : ℕ} (S : M.VFCurve n) (g : St.Gap) : ∀ m : ℕ,
    S.fsCr (St.fsRowL g m) = -∑ j ∈ Finset.range m, S.fsCpt ((St.gNext ^ j) g).1.1
  | 0 => by simp [fsRowL]
  | m + 1 => by
    rw [fsRowL_succ, VFCurve.fsCr_cons, fsRowL_cr S g m, S.fsCpt_α, Finset.sum_range_succ]
    ring

section Lift

variable {n : ℕ} (S : M.VFCurve n)

/-- `A` 在 `S` 的每个经过点处：出半边在扇区内，入半边反向不在扇区内（紧围线的 `tight_local`）。 -/
def FsTransverse : Prop :=
  ∀ i, (∀ d ∈ St.A, M.vert d = S.vertex i → d ∈ S.sector i) ∧
    (∀ e ∈ St.A, M.head e = S.vertex i → M.α e ∉ S.sector i)

variable {St S}

lemma FsTransverse.mu_α (htr : St.FsTransverse S) {o : D} (ho : o ∈ St.A) : S.fsMu (M.α o) = 0 := by
  unfold VFCurve.fsMu
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [if_neg]
  intro h
  exact (htr i).2 o ho ((S.fsVert_of_mem_sector h)) h

lemma FsTransverse.cpt_eq (htr : St.FsTransverse S) {o : D} (ho : o ∈ St.A) : S.fsCpt o = S.fsMu o := by
  rw [VFCurve.fsCpt, htr.mu_α ho, sub_zero]

lemma FsTransverse.cpt_nonneg (htr : St.FsTransverse S) {o : D} (ho : o ∈ St.A) : 0 ≤ S.fsCpt o := by
  rw [htr.cpt_eq ho]; exact S.fsMu_nonneg o

lemma FsTransverse.one_le_cpt (htr : St.FsTransverse S) {o : D} (ho : o ∈ St.A) {i : Fin (n + 1)}
    (hv : M.vert o = S.vertex i) : 1 ≤ S.fsCpt o := by
  rw [htr.cpt_eq ho]
  unfold VFCurve.fsMu
  have h1 : (if o ∈ S.sector i then (1 : ℤ) else 0) = 1 := if_pos ((htr i).1 o ho hv)
  calc (1 : ℤ) = if o ∈ S.sector i then 1 else 0 := h1.symm
    _ ≤ ∑ j, if o ∈ S.sector j then (1 : ℤ) else 0 :=
      Finset.single_le_sum (f := fun j => if o ∈ S.sector j then (1 : ℤ) else 0)
        (fun j _ => by split_ifs <;> norm_num) (Finset.mem_univ i)

lemma FsTransverse.mu_le (htr : St.FsTransverse S) {o d : D} (ho : o ∈ St.A)
    (hd : M.vert d = M.vert o) : S.fsMu d ≤ S.fsMu o := by
  unfold VFCurve.fsMu
  refine Finset.sum_le_sum fun i _ => ?_
  by_cases h : d ∈ S.sector i
  · have h' := (htr i).1 o ho ((hd.symm.trans (S.fsVert_of_mem_sector h)))
    simp [h, h']
  · rw [if_neg h]; split_ifs <;> norm_num

lemma FsTransverse.sum_cpt_nonneg (htr : St.FsTransverse S) (g : St.Gap) (m : ℕ) :
    0 ≤ ∑ j ∈ Finset.range m, S.fsCpt ((St.gNext ^ j) g).1.1 :=
  Finset.sum_nonneg fun j _ => htr.cpt_nonneg ((St.gNext ^ j) g).2

lemma FsTransverse.cpt_le_sum (htr : St.FsTransverse S) (g : St.Gap) {m : ℕ} (hm : 1 ≤ m) :
    S.fsCpt g.1.1 ≤ ∑ j ∈ Finset.range m, S.fsCpt ((St.gNext ^ j) g).1.1 := by
  have := Finset.single_le_sum (f := fun j => S.fsCpt ((St.gNext ^ j) g).1.1)
    (fun j _ => htr.cpt_nonneg ((St.gNext ^ j) g).2) (Finset.mem_range.2 (show 0 < m by omega))
  simpa using this

variable (St S)

/-- `S` 在普覆中逐行的一个提升：第 `r` 行的点是 `S` 的第 `idx r` 个顶点，在位置 `pos r`，
`A` 出半边为 `o r`。 -/
structure FsLift where
  idx : ℤ → Fin (n + 1)
  pos : ℤ → ℤ × ℤ
  o : ℤ → D
  o_mem : ∀ r, o r ∈ St.A
  o_vert : ∀ r, M.vert (o r) = S.vertex (idx r)
  idx_succ : ∀ r, idx (r + 1) = idx r + 1
  pos_succ : ∀ r, pos (r + 1) = pos r + τ.segDisp S (idx r)
  row : ∀ r, St.lev (o r) (pos r) = r

variable {St S}

namespace FsLift

variable (Λ : St.FsLift S)

/-- 第 `r` 行提升点的出间隙。 -/
def sep (r : ℤ) : St.Gap := ⟨(Λ.o r, Λ.pos r), Λ.o_mem r⟩

lemma sep_row (r : ℤ) : St.gRow (Λ.sep r) = r := Λ.row r

/-- 在提升点的出间隙或其右方。 -/
def Right (g : St.Gap) : Prop := ∃ m : ℕ, (St.gNext ^ m) (Λ.sep (St.gRow g)) = g

/-- 第 `r` 行提升点到第 `r'` 行（相邻或同行）提升点的途径，交数为零。 -/
lemma exists_link (hS : S.IsSimple) {r r' : ℤ} (h1 : r' ≤ r + 1) (h2 : r ≤ r' + 1) :
    ∃ Lw : List D, M.IsVWalk (S.vertex (Λ.idx r)) Lw (S.vertex (Λ.idx r')) ∧
      (Lw.map τ.ω).sum = Λ.pos r' - Λ.pos r ∧ S.fsCr Lw = 0 := by
  rcases (show r' = r + 1 ∨ r' = r ∨ r' = r - 1 by omega) with h | h | h
  · subst h
    refine ⟨S.fsFwalk (Λ.idx r), ?_, ?_, S.fsCr_fwalk hS _⟩
    · rw [Λ.idx_succ]; exact S.fsFwalk_isVWalk _
    · rw [S.fsFwalk_cls τ, Λ.pos_succ]; abel
  · subst h
    exact ⟨[], by simp, by simp, rfl⟩
  · subst h
    have hi : Λ.idx r = Λ.idx (r - 1) + 1 := by
      have := Λ.idx_succ (r - 1); rwa [sub_add_cancel] at this
    have hp : Λ.pos r = Λ.pos (r - 1) + τ.segDisp S (Λ.idx (r - 1)) := by
      have := Λ.pos_succ (r - 1); rwa [sub_add_cancel] at this
    refine ⟨(S.fsFwalk (Λ.idx (r - 1))).reverse.map M.α, ?_, ?_, ?_⟩
    · rw [hi]; exact (S.fsFwalk_isVWalk _).reverse
    · rw [fsSum_rev_α _ τ.ω τ.ω_α, S.fsFwalk_cls τ, hp]; abel
    · rw [S.fsCr_reverse, S.fsCr_fwalk hS]; simp

/-- **分界右方对弧后继封闭**：`S` 简单、与 `A` 横截时，提升点右方（含出间隙）的间隙集合对行图的弧
封闭。 -/
theorem right_closed (hS : S.IsSimple) (htr : St.FsTransverse S)
    (hcross : ∀ m : D → ℤ, M.BalancedN m → τ.pairN m = 0 → S.crossingN (M.flowN m) = 0)
    {g h : St.Gap} (hg : Λ.Right g) (hgh : St.gArc g h) : Λ.Right h := by
  obtain ⟨m, hm⟩ := hg
  set r := St.gRow g with hr
  have hrows := St.gArc_row hgh
  obtain ⟨x, hx, hsrc, htgt, hpos⟩ := hgh
  rcases hx with ⟨v, rfl⟩ | ⟨e, rfl⟩
  · -- 行上的弧：`h` 是 `g` 的下一个
    dsimp only at hsrc htgt hpos
    obtain ⟨hgA, h1⟩ := vIn_spec hsrc
    obtain ⟨hhA, h2⟩ := vOut_spec htgt
    have he : h.1.1 = M.rowNext St.A g.1.1 := St.hA.eq_rowNext hgA hhA (h2.trans h1.symm)
    have hz : h.1.2 = g.1.2 + τ.ω g.1.1 := by
      rw [hpos]; simp only [arcCls, hsrc, nodeVolt, labVolt, add_zero]
    have hh : h = St.gNext g := Subtype.ext (Prod.ext he hz)
    refine ⟨m + 1, ?_⟩
    rw [hh, St.gRow_next, ← hr, pow_succ', Perm.mul_apply, hm]
  · dsimp only at hsrc htgt hpos
    obtain ⟨hgA, h1⟩ := vIn_spec hsrc
    obtain ⟨hhA, h2⟩ := vOut_spec htgt
    have hz : h.1.2 = g.1.2 + τ.ω g.1.1 + τ.ω e := by
      rw [hpos]; simp only [arcCls, hsrc, nodeVolt, labVolt, add_assoc]
    by_contra hcon
    set r' := St.gRow h with hr'
    obtain ⟨k, hk⟩ := St.gSame_row (Λ.sep r') h (by rw [Λ.sep_row])
    have hkneg : k < 0 := by
      by_contra hk0
      apply hcon
      refine ⟨k.toNat, ?_⟩
      show (St.gNext ^ k.toNat) (Λ.sep r') = h
      rw [← hk, ← zpow_natCast, Int.toNat_of_nonneg (show (0 : ℤ) ≤ k by omega)]
    set m' := (-k).toNat with hm'def
    have hm'1 : 1 ≤ m' := by omega
    have hm' : (St.gNext ^ m') h = Λ.sep r' := by
      rw [← hk, ← Perm.mul_apply, ← zpow_natCast, ← zpow_add, hm'def,
        Int.toNat_of_nonneg (show (0 : ℤ) ≤ -k by omega), neg_add_cancel, zpow_zero, Perm.one_apply]
    -- 弧对应的途径
    have hP : M.IsVWalk (M.vert g.1.1) [g.1.1, e] (M.vert h.1.1) := ⟨rfl, h1.symm, h2.symm⟩
    -- 比较途径：沿行向左、沿提升、再沿行向左
    obtain ⟨Lw, hLw, hLwc, hLwcr⟩ := Λ.exists_link hS hrows.1 hrows.2
    have hA1 := St.fsRowL_isVWalk (Λ.sep r) m
    rw [hm] at hA1
    have hA2 := St.fsRowL_isVWalk h m'
    rw [hm'] at hA2
    have hv1 : M.vert (Λ.sep r).1.1 = S.vertex (Λ.idx r) := Λ.o_vert r
    have hv2 : M.vert (Λ.sep r').1.1 = S.vertex (Λ.idx r') := Λ.o_vert r'
    rw [hv1] at hA1
    rw [hv2] at hA2
    have hP' : M.IsVWalk (M.vert g.1.1) (St.fsRowL (Λ.sep r) m ++ Lw ++ St.fsRowL h m')
        (M.vert h.1.1) := (hA1.append hLw).append hA2
    have hcls : ([g.1.1, e].map τ.ω).sum =
        ((St.fsRowL (Λ.sep r) m ++ Lw ++ St.fsRowL h m').map τ.ω).sum := by
      rw [List.map_append, List.map_append, List.sum_append, List.sum_append, St.fsRowL_cls,
        St.fsRowL_cls, hm, hm', hLwc]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      have hs1 : (Λ.sep r).1.2 = Λ.pos r := rfl
      have hs2 : (Λ.sep r').1.2 = Λ.pos r' := rfl
      rw [hs1, hs2, hz]
      abel
    have heq := S.fsCr_eq_of_walks τ hcross hP hP' hcls
    rw [VFCurve.fsCr_cons, VFCurve.fsCr_cons, VFCurve.fsCr_nil, VFCurve.fsCr_append,
      VFCurve.fsCr_append, St.fsRowL_cr, St.fsRowL_cr, hLwcr] at heq
    have hge : 1 ≤ S.fsCpt g.1.1 +
        ∑ j ∈ Finset.range m, S.fsCpt ((St.gNext ^ j) (Λ.sep r)).1.1 := by
      have h4 : 1 ≤ S.fsCpt (Λ.sep r).1.1 := htr.one_le_cpt (Λ.o_mem r) (Λ.o_vert r)
      rcases Nat.eq_zero_or_pos m with h0 | h0
      · subst h0
        have hg0 : g = Λ.sep r := by rw [← hm, pow_zero, Perm.one_apply]
        rw [hg0]
        simp only [Finset.range_zero, Finset.sum_empty, add_zero]
        exact h4
      · have h3 := htr.cpt_le_sum (Λ.sep r) (m := m) h0
        have h5 := htr.cpt_nonneg hgA
        linarith
    have he1 : -S.fsCpt h.1.1 ≤ S.fsCpt e := by
      rw [htr.cpt_eq hhA, VFCurve.fsCpt]
      have h6 := htr.mu_le hhA (d := M.α e) (by rw [h2]; rfl)
      have h7 := S.fsMu_nonneg e
      linarith
    have he2 := htr.cpt_le_sum h (m := m') hm'1
    linarith

end FsLift

end Lift

end TorusCoords.TightSetup

end GNW.CMap
