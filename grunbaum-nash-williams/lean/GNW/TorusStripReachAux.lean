module

public import GNW.TorusStrip

@[expose] public section

/-!
# 条带中可达的辅助引理（GNW/TorusStripReach.lean 用）

* `sr_cylReach_symm`、`sr_cylReach_of_sameSV`、`sr_cylReach_shift`：可达对称、同一条带顶点可达、按平移不变。
* `sr_cover_face_eq_iff`：取面势 `G`（`G (φ d) = G d + ω d`），普覆面相同当且仅当原面相同且 `z - G d` 相同。
* `sr_cylReach_cover_φ_pow`：沿普覆面走，所经各半边处圆柱面置换与原面置换一致时，条带中可达。
* `sr_cylReach_of_sface_eq`：条带面相同的两个半边在条带中可达（不在洞里时沿原面走；在 `S` 经过的面里时
  两者都沿面走到同一个角 `α (outC i)` 或 `α (inC (i+1))` 的同一个提升）。
* `sr_reachable_of_cylReach`：条带中可达给出条带面图中可达。
* `sr_cylReach_lgap`、`sr_cylReach_base_shift`、`sr_cylReach_zsmul_of`：各 `L[k]` 的半边从 `L[0]` 的半边
  可达，`L[0]` 的半边可达它按 `curveCls S` 的平移，从而可达它按 `curveCls S` 的任意整数倍的平移。
-/

open Equiv Function

set_option linter.unusedSectionVars false

namespace GNW.CMap.TorusCoords

variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D} {τ : M.TorusCoords} {n : ℕ}
  {S : M.VFCurve n}

/-! ## 下标 -/

lemma sr_sIdx_add (k : ℤ) : sIdx n (k + (n + 1)) = sIdx n k := by
  apply Fin.ext
  have h1 := sIdx_val n (k + (n + 1))
  have h2 := sIdx_val n k
  have h3 : (k + ((n : ℤ) + 1)) % ((n : ℤ) + 1) = k % ((n : ℤ) + 1) := by
    have := Int.add_mul_emod_self_right k 1 ((n : ℤ) + 1)
    rwa [one_mul] at this
  rw [h3] at h1
  exact_mod_cast h1.trans h2.symm

lemma sr_sIdx_succ (k : ℤ) : sIdx n (k + 1) = sIdx n k + 1 := by
  apply Fin.ext
  rw [Fin.val_add, Fin.val_one']
  have h1 := sIdx_val n (k + 1)
  have h2 := sIdx_val n k
  have key : ((((sIdx n k : ℕ) + 1 % (n + 1)) % (n + 1) : ℕ) : ℤ) = (k + 1) % ((n : ℤ) + 1) := by
    push_cast
    rw [h2, ← Int.add_emod]
  exact_mod_cast h1.trans key.symm

/-! ## 置换下不变的函数 -/

lemma sr_sameCycle_inv {X Y : Type*} {π : Perm X} {v : X → Y} (hv : ∀ x, v (π x) = v x)
    {x y : X} (h : π.SameCycle x y) : v x = v y := by
  obtain ⟨i, rfl⟩ := h
  induction i using Int.induction_on with
  | zero => simp
  | succ i ih =>
    rw [add_comm, zpow_add, zpow_one, Perm.mul_apply, hv]
    exact ih
  | pred i ih =>
    have hinv : ∀ y, v (π⁻¹ y) = v y := fun y => by
      rw [← hv (π⁻¹ y)]; simp
    rw [show -(i : ℤ) - 1 = -1 + -(i : ℤ) by ring, zpow_add, zpow_neg_one, Perm.mul_apply, hinv]
    exact ih

/-! ## 普覆的面 -/

lemma sr_cover_φ_pow_fst (m : ℕ) (p : D × ℤ × ℤ) : ((τ.cover.φ ^ m) p).1 = (M.φ ^ m) p.1 := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ', Perm.mul_apply, cover_φ_apply, ih, pow_succ', Perm.mul_apply]

lemma sr_ι_cover_φ {G : D → ℤ × ℤ} (hG : ∀ d, G (M.φ d) = G d + τ.ω d) (r : D × ℤ × ℤ) :
    (τ.cover.φ r).2 - G (τ.cover.φ r).1 = r.2 - G r.1 := by
  simp only [cover_φ_apply]
  rw [hG]
  abel

lemma sr_ι_cover_φ_pow {G : D → ℤ × ℤ} (hG : ∀ d, G (M.φ d) = G d + τ.ω d) (m : ℕ)
    (p : D × ℤ × ℤ) : ((τ.cover.φ ^ m) p).2 - G ((τ.cover.φ ^ m) p).1 = p.2 - G p.1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', Perm.mul_apply, sr_ι_cover_φ hG]
    exact ih

lemma sr_cover_face_eq_iff {G : D → ℤ × ℤ} (hG : ∀ d, G (M.φ d) = G d + τ.ω d)
    {p q : D × ℤ × ℤ} :
    τ.cover.face p = τ.cover.face q ↔ M.face p.1 = M.face q.1 ∧ p.2 - G p.1 = q.2 - G q.1 := by
  constructor
  · intro h
    have hsc := (τ.cover.face_eq_iff p q).1 h
    refine ⟨sr_sameCycle_inv (v := fun r : D × ℤ × ℤ => M.face r.1) (fun r => ?_) hsc,
      sr_sameCycle_inv (v := fun r : D × ℤ × ℤ => r.2 - G r.1) (fun r => ?_) hsc⟩
    · simp only [cover_φ_apply, M.face_φ]
    · simp only [cover_φ_apply]
      rw [hG]
      abel
  · rintro ⟨h1, h2⟩
    obtain ⟨m, hm⟩ := ((M.face_eq_iff _ _).1 h1).exists_nat_pow_eq
    have a1 : ((τ.cover.φ ^ m) p).1 = q.1 := (sr_cover_φ_pow_fst m p).trans hm
    have a2 := (sr_ι_cover_φ_pow hG m p).trans h2
    rw [a1] at a2
    have e : (τ.cover.φ ^ m) p = q := Prod.ext a1 ((sub_left_inj).1 a2)
    rw [← e]
    exact (τ.cover.face_eq_iff _ _).2 (sameCycle_pow_apply _ _ m)

lemma sr_eq_of_cover_face_eq {p q : D × ℤ × ℤ} (h : τ.cover.face p = τ.cover.face q)
    (h1 : p.1 = q.1) : p = q := by
  obtain ⟨G, hG⟩ := τ.exists_facePotential
  have h2 := ((sr_cover_face_eq_iff hG).1 h).2
  rw [h1] at h2
  exact Prod.ext h1 ((sub_left_inj).1 h2)

lemma sr_cover_face_pow (m : ℕ) (p : D × ℤ × ℤ) :
    τ.cover.face ((τ.cover.φ ^ m) p) = τ.cover.face p :=
  ((τ.cover.face_eq_iff _ _).2 (sameCycle_pow_apply _ _ m)).symm

lemma sr_segDisp_eq {G : D → ℤ × ℤ} (hG : ∀ d, G (M.φ d) = G d + τ.ω d) (i : Fin (n + 1)) :
    τ.segDisp S i = G (M.σ (S.inC (i + 1))) - G (M.σ (S.outC i)) := by
  unfold segDisp
  rw [← S.pow_segLen i, potential_pow hG]
  abel

/-! ## 条带中可达的基本性质 -/

lemma sr_cylReach_σ_pow (x : D) (z : ℤ × ℤ) (k : ℕ) :
    τ.CylReach S (x, z) ((S.cut.σ ^ k) x, z) := by
  induction k with
  | zero =>
    rewrite [pow_zero, Perm.one_apply]
    exact Relation.ReflTransGen.refl
  | succ k ih =>
    refine ih.tail (Or.inl ?_)
    rw [pow_succ', Perm.mul_apply]

lemma sr_cylReach_of_sameSV {p q : D × ℤ × ℤ} (h : SameSV S p q) : τ.CylReach S p q := by
  obtain ⟨k, hk⟩ := h.2.exists_nat_pow_eq
  have hq : q = ((S.cut.σ ^ k) p.1, p.2) := Prod.ext hk.symm h.1.symm
  rw [hq]
  exact sr_cylReach_σ_pow p.1 p.2 k

lemma sr_cylReach_symm {p q : D × ℤ × ℤ} (h : τ.CylReach S p q) : τ.CylReach S q p := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hst ih =>
    refine Relation.ReflTransGen.trans ?_ ih
    rcases hst with rfl | rfl
    · exact sr_cylReach_of_sameSV ⟨rfl, ((Perm.SameCycle.refl _ _).apply_right).symm⟩
    · exact Relation.ReflTransGen.single (Or.inr (τ.cover.α_α _).symm)

lemma sr_cylStep_shift (w : ℤ × ℤ) {p q : D × ℤ × ℤ} (h : τ.CylStep S p q) :
    τ.CylStep S (p.1, p.2 + w) (q.1, q.2 + w) := by
  rcases h with rfl | rfl
  · exact Or.inl rfl
  · right
    simp only [cover_α_apply, Prod.mk.injEq, true_and]
    abel

lemma sr_cylReach_shift (w : ℤ × ℤ) {p q : D × ℤ × ℤ} (h : τ.CylReach S p q) :
    τ.CylReach S (p.1, p.2 + w) (q.1, q.2 + w) := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hst ih => exact ih.tail (sr_cylStep_shift w hst)

/-- 沿普覆面走：所经各半边处圆柱面置换与原面置换一致时，条带中可达。 -/
lemma sr_cylReach_cover_φ_pow {p : D × ℤ × ℤ} {m : ℕ}
    (h : ∀ j < m, S.cut.φ ((M.φ ^ j) p.1) = M.φ ((M.φ ^ j) p.1)) :
    τ.CylReach S p ((τ.cover.φ ^ m) p) := by
  induction m with
  | zero =>
    rewrite [pow_zero, Perm.one_apply]
    exact Relation.ReflTransGen.refl
  | succ m ih =>
    refine (ih fun j hj => h j (by omega)).trans ?_
    have hm := h m (by omega)
    rw [← sr_cover_φ_pow_fst (τ := τ) m p] at hm
    set r := (τ.cover.φ ^ m) p with hr
    have e : (τ.cover.φ ^ (m + 1)) p = (S.cut.σ (τ.cover.α r).1, (τ.cover.α r).2) := by
      rw [pow_succ', Perm.mul_apply, ← hr]
      exact Prod.ext hm.symm rfl
    rw [e]
    exact Relation.ReflTransGen.head (Or.inr rfl) (Relation.ReflTransGen.single (Or.inl rfl))

/-- `S` 没经过的面里，圆柱面置换与原面置换一致。 -/
lemma sr_cut_φ_of_not_mem {z : D} (hz : ∀ i, M.face z ≠ S.face i) : S.cut.φ z = M.φ z := by
  apply VFCurve.cut_φ_of_ne
  intro j
  constructor
  · intro h
    apply hz (j - 1)
    rw [← S.face_α_inC j, ← h, M.α_α']
  · intro h
    apply hz j
    rw [← S.face_α_outC j, ← h, M.α_α']

/-- `S` 经过的第 `i` 个面里，沿面走到角 `x`（途中不碰另一个角 `y`）时条带中可达。 -/
lemma sr_reach_anchor (hS : S.IsSimple) {p : D × ℤ × ℤ} {i : Fin (n + 1)} {x y : D}
    (hxy : (x = M.α (S.outC i) ∧ y = M.α (S.inC (i + 1))) ∨
      (x = M.α (S.inC (i + 1)) ∧ y = M.α (S.outC i)))
    (hp : M.face p.1 = S.face i)
    (hex : ∃ m : ℕ, (M.φ ^ m) p.1 = x ∧ ∀ k < m, (M.φ ^ k) p.1 ≠ y) :
    ∃ m : ℕ, (M.φ ^ m) p.1 = x ∧ τ.CylReach S p ((τ.cover.φ ^ m) p) := by
  classical
  have hex' : ∃ m : ℕ, (M.φ ^ m) p.1 = x := let ⟨m, hm, _⟩ := hex; ⟨m, hm⟩
  obtain ⟨m0, hm0, hy⟩ := hex
  refine ⟨Nat.find hex', Nat.find_spec hex', sr_cylReach_cover_φ_pow fun j hj => ?_⟩
  have hjx : (M.φ ^ j) p.1 ≠ x := Nat.find_min hex' hj
  have hjy : (M.φ ^ j) p.1 ≠ y := hy j (lt_of_lt_of_le hj (Nat.find_min' hex' hm0))
  have hw : M.φ.SameCycle (M.α (S.outC i)) ((M.φ ^ j) p.1) := by
    rw [← M.face_eq_iff, S.face_α_outC, ← hp]
    exact (M.face_eq_iff _ _).2 (sameCycle_pow_apply _ _ j)
  rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact VFCurve.cut_φ_agree_on_face hS i _ hw hjx hjy
  · exact VFCurve.cut_φ_agree_on_face hS i _ hw hjy hjx

/-- 条带面相同的两个半边在条带中可达。 -/
theorem sr_cylReach_of_sface_eq (hS : S.IsSimple) {p q : D × ℤ × ℤ}
    (h : τ.sface S p = τ.sface S q) : τ.CylReach S p q := by
  obtain ⟨G, hG⟩ := τ.exists_facePotential
  have h1 : τ.cover.face p = τ.cover.face q := congrArg Prod.fst h
  have h2 : S.cut.face p.1 = S.cut.face q.1 := congrArg Prod.snd h
  have hMf : M.face p.1 = M.face q.1 := ((sr_cover_face_eq_iff hG).1 h1).1
  by_cases hv : ∃ i, M.face p.1 = S.face i
  · obtain ⟨i, hi⟩ := hv
    have hqi : M.face q.1 = S.face i := hMf.symm.trans hi
    have key : ∀ x y, ((x = M.α (S.outC i) ∧ y = M.α (S.inC (i + 1))) ∨
        (x = M.α (S.inC (i + 1)) ∧ y = M.α (S.outC i))) →
        (∃ m : ℕ, (M.φ ^ m) p.1 = x ∧ ∀ k < m, (M.φ ^ k) p.1 ≠ y) →
        (∃ m : ℕ, (M.φ ^ m) q.1 = x ∧ ∀ k < m, (M.φ ^ k) q.1 ≠ y) → τ.CylReach S p q := by
      intro x y hxy hpx hqx
      obtain ⟨m, hm, hr⟩ := sr_reach_anchor (τ := τ) hS hxy hi hpx
      obtain ⟨m', hm', hr'⟩ := sr_reach_anchor (τ := τ) hS hxy hqi hqx
      have heq : (τ.cover.φ ^ m) p = (τ.cover.φ ^ m') q :=
        sr_eq_of_cover_face_eq (by rw [sr_cover_face_pow, sr_cover_face_pow, h1])
          (by rw [sr_cover_φ_pow_fst, sr_cover_φ_pow_fst, hm, hm'])
      rw [heq] at hr
      exact hr.trans (sr_cylReach_symm hr')
    rcases VFCurve.cut_face_of_mem hS hi with hc | hc
    · exact key _ _ (Or.inr ⟨rfl, rfl⟩) ((VFCurve.cut_face_eq_inC_iff hS hi).1 hc)
        ((VFCurve.cut_face_eq_inC_iff hS hqi).1 (h2.symm.trans hc))
    · exact key _ _ (Or.inl ⟨rfl, rfl⟩) ((VFCurve.cut_face_eq_outC_iff hS hi).1 hc)
        ((VFCurve.cut_face_eq_outC_iff hS hqi).1 (h2.symm.trans hc))
  · push Not at hv
    obtain ⟨m, hm⟩ := ((M.face_eq_iff _ _).1 hMf).exists_nat_pow_eq
    have hr : τ.CylReach S p ((τ.cover.φ ^ m) p) := sr_cylReach_cover_φ_pow fun j _ =>
      sr_cut_φ_of_not_mem fun i hi => hv i (by
        rw [← hi]; exact (M.face_eq_iff _ _).2 (sameCycle_pow_apply _ _ j))
    have heq : (τ.cover.φ ^ m) p = q :=
      sr_eq_of_cover_face_eq (by rw [sr_cover_face_pow, h1]) (by rw [sr_cover_φ_pow_fst, hm])
    rwa [heq] at hr

/-! ## 条带中可达给出条带面图中可达 -/

lemma sr_reachable_of_cylStep {p q : D × ℤ × ℤ} (h : τ.CylStep S p q) :
    (τ.stripGraph S).Reachable (τ.sface S p) (τ.sface S q) := by
  rcases eq_or_ne (τ.sface S p) (τ.sface S q) with he | he
  · rw [he]
  · apply SimpleGraph.Adj.reachable
    show τ.SAdj S _ _
    refine ⟨he, ?_⟩
    rcases h with rfl | rfl
    · exact ⟨p, (S.cut.σ p.1, p.2), ⟨rfl, (Perm.SameCycle.refl _ _).apply_right⟩,
        Or.inl rfl, Or.inl rfl⟩
    · exact ⟨p, p, ⟨rfl, Perm.SameCycle.refl _ _⟩, Or.inl rfl, Or.inr rfl⟩

lemma sr_reachable_of_cylReach {p q : D × ℤ × ℤ} (h : τ.CylReach S p q) :
    (τ.stripGraph S).Reachable (τ.sface S p) (τ.sface S q) := by
  induction h with
  | refl => exact SimpleGraph.Reachable.refl _
  | tail _ hst ih => exact ih.trans (sr_reachable_of_cylStep hst)

/-! ## `L` 侧的间隙与平移 -/

/-- 从 `L[k]` 的半边可达 `L[k+1]` 的半边。 -/
lemma sr_lstep (hS : S.IsSimple) (k : ℤ)
    (hsucc : τ.sPos S (k + 1) = τ.sPos S k + τ.segDisp S (sIdx n k)) :
    τ.CylReach S (τ.cover.α (S.outC (sIdx n k), τ.sPos S k))
      (τ.cover.α (S.outC (sIdx n (k + 1)), τ.sPos S (k + 1))) := by
  obtain ⟨G, hG⟩ := τ.exists_facePotential
  rw [sr_sIdx_succ k]
  generalize sIdx n k = i at hsucc ⊢
  have hface : τ.sface S (τ.cover.α (S.outC i, τ.sPos S k)) =
      τ.sface S (M.σ (S.inC (i + 1)), τ.sPos S (k + 1)) := by
    refine Prod.ext ?_ ?_
    · show τ.cover.face _ = τ.cover.face _
      rw [sr_cover_face_eq_iff hG]
      refine ⟨?_, ?_⟩
      · show M.face (M.α (S.outC i)) = M.cornerFace (S.inC (i + 1))
        rw [← S.same_face, M.cornerFace_eq]
      · show (τ.sPos S k + τ.ω (S.outC i)) - G (M.α (S.outC i)) =
          τ.sPos S (k + 1) - G (M.σ (S.inC (i + 1)))
        rw [hsucc, sr_segDisp_eq hG i]
        have := hG (M.α (S.outC i))
        rw [M.φ_apply, M.α_α', τ.ω_α] at this
        rw [this]
        abel
    · show S.cut.face (M.α (S.outC i)) = S.cut.face (M.σ (S.inC (i + 1)))
      rw [← VFCurve.cut_σ_outC hS (i + 1)]
      show S.cut.face (S.cut.α (S.outC i)) = S.cut.cornerFace (S.outC (i + 1))
      rw [← S.cut.cornerFace_eq, VFCurve.cut_cornerFace_outC hS i (i + 1)]
  refine (sr_cylReach_of_sface_eq hS hface).trans
    ((sr_cylReach_of_sameSV (p := (M.σ (S.inC (i + 1)), τ.sPos S (k + 1)))
      (q := (S.outC (i + 1), τ.sPos S (k + 1))) ⟨rfl, ?_⟩).tail
      (Or.inr rfl))
  show S.cut.σ.SameCycle (M.σ (S.inC (i + 1))) (S.outC (i + 1))
  rw [← VFCurve.cut_σ_outC hS (i + 1)]
  exact ((Perm.SameCycle.refl _ _).apply_right).symm

/-- 每个 `L[k]` 的半边都从 `L[0]` 的半边可达。 -/
lemma sr_cylReach_lgap (hS : S.IsSimple)
    (hsucc : ∀ k : ℤ, τ.sPos S (k + 1) = τ.sPos S k + τ.segDisp S (sIdx n k)) (k : ℤ) :
    τ.CylReach S (τ.cover.α (S.outC (sIdx n 0), τ.sPos S 0))
      (τ.cover.α (S.outC (sIdx n k), τ.sPos S k)) := by
  induction k using Int.induction_on with
  | zero => exact Relation.ReflTransGen.refl
  | succ i ih => exact ih.trans (sr_lstep hS i (hsucc i))
  | pred i ih =>
    have := sr_lstep (τ := τ) hS (-(i : ℤ) - 1) (hsucc _)
    rw [sub_add_cancel] at this
    exact ih.trans (sr_cylReach_symm this)

/-- `L[0]` 的半边可达它按 `curveCls S` 的平移。 -/
lemma sr_cylReach_base_shift (hS : S.IsSimple)
    (hsucc : ∀ k : ℤ, τ.sPos S (k + 1) = τ.sPos S k + τ.segDisp S (sIdx n k))
    (hadd : τ.sPos S (0 + (n + 1)) = τ.sPos S 0 + τ.curveCls S) :
    τ.CylReach S (τ.cover.α (S.outC (sIdx n 0), τ.sPos S 0))
      ((τ.cover.α (S.outC (sIdx n 0), τ.sPos S 0)).1,
        (τ.cover.α (S.outC (sIdx n 0), τ.sPos S 0)).2 + τ.curveCls S) := by
  have h := sr_cylReach_lgap (τ := τ) hS hsucc (0 + (n + 1))
  rw [sr_sIdx_add, hadd] at h
  have e : ((τ.cover.α (S.outC (sIdx n 0), τ.sPos S 0)).1,
      (τ.cover.α (S.outC (sIdx n 0), τ.sPos S 0)).2 + τ.curveCls S) =
      τ.cover.α (S.outC (sIdx n 0), τ.sPos S 0 + τ.curveCls S) := by
    simp only [cover_α_apply, Prod.mk.injEq, true_and]
    abel
  rw [e]
  exact h

/-- 可达平移 `w` 时，可达平移 `w` 的任意整数倍。 -/
lemma sr_cylReach_zsmul_of {b : D × ℤ × ℤ} {w : ℤ × ℤ} (hb : τ.CylReach S b (b.1, b.2 + w))
    (k : ℤ) : τ.CylReach S b (b.1, b.2 + k • w) := by
  have hstep : ∀ x : ℤ × ℤ, τ.CylReach S (b.1, x) (b.1, x + w) := by
    intro x
    have := sr_cylReach_shift (τ := τ) (S := S) (x - b.2) hb
    have e1 : (b.1, b.2 + (x - b.2)) = (b.1, x) := by
      simp only [Prod.mk.injEq, true_and]; abel
    have e2 : ((b.1, b.2 + w).1, (b.1, b.2 + w).2 + (x - b.2)) = (b.1, x + w) := by
      simp only [Prod.mk.injEq, true_and]; abel
    rwa [e1, e2] at this
  induction k using Int.induction_on with
  | zero =>
    rewrite [zero_smul, add_zero]
    exact Relation.ReflTransGen.refl
  | succ i ih =>
    refine ih.trans ?_
    rw [add_smul, one_smul, ← add_assoc]
    exact hstep _
  | pred i ih =>
    rw [sub_smul, one_smul]
    refine ih.trans (sr_cylReach_symm ?_)
    have e : b.2 + (-(i : ℤ) • w - w) + w = b.2 + -(i : ℤ) • w := by
      rw [add_assoc, sub_add_cancel]
    have := hstep (b.2 + (-(i : ℤ) • w - w))
    rwa [e] at this

/-- 行列式代数：`[a, Γ] = 1`、`[w, Γ] = 0` 时 `w = [a, w] Γ`。 -/
lemma sr_eq_smul_of_det {a Γ w : ℤ × ℤ} (ha : det a Γ = 1) (hw : det w Γ = 0) :
    w = det a w • Γ := by
  obtain ⟨a1, a2⟩ := a
  obtain ⟨g1, g2⟩ := Γ
  obtain ⟨w1, w2⟩ := w
  simp only [det] at ha hw ⊢
  refine Prod.ext ?_ ?_
  · show w1 = (a1 * w2 - a2 * w1) * g1
    linear_combination (-w1) * ha + a1 * hw
  · show w2 = (a1 * w2 - a2 * w1) * g2
    linear_combination (-w2) * ha + a2 * hw

end GNW.CMap.TorusCoords
