module

public import GNW.TorusSixData

@[expose] public section

/-!
# 第 6 节层圈的准备（GNW/TorusSixLevel.lean 用）

* 普覆面与条带可达：`sl_cylReach_of_sface_eq`（条带面相同的两个半边在条带中可达），
  `inStripD_of_inStrip`（条带面在条带 0 中，则半边在条带 0 中）。
* `S` 的第 `k` 个经过点：`L` 份在位置 `sPos k`（`inStripD_outC`），两侧间隙 `L[k-1]`、`L[k]`
  （`sface_σ_inC`）；`R` 份在位置 `sPos k + a`（`SixData.inStripD_inC`），两侧间隙 `R[k]`、`R[k-1]`
  （`sface_α_inC`）。
* `h = hR S a`（记 `E.ht`）：条带 0 上 1-Lipschitz，`h L[k] = k`，`h R[k] = k + 1`，按 `Γ` 平移加 `N`；
  同一条带顶点处各面的 `h` 相差至多一。
* 层：`E.Lay r` 是在条带 0 中的某个提升 `p` 处“上行”（后面的 `h` 比前面大一）且后面的 `h ≡ r (mod N)` 的半边。
  `mem_Lay_iff`：任一条带 0 中的提升都可用来判定。
-/

open Equiv Function

set_option linter.unusedSectionVars false

namespace GNW.CMap.TorusCoords

variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D} {τ : M.TorusCoords} {n : ℕ}
  {S : M.VFCurve n}

/-! ## 下标与置换下不变的函数 -/

lemma sl_sIdx_succ (k : ℤ) : sIdx n (k + 1) = sIdx n k + 1 := by
  apply Fin.ext
  rw [Fin.val_add, Fin.val_one']
  have h1 := sIdx_val n (k + 1)
  have h2 := sIdx_val n k
  have key : ((((sIdx n k : ℕ) + 1 % (n + 1)) % (n + 1) : ℕ) : ℤ) = (k + 1) % ((n : ℤ) + 1) := by
    push_cast
    rw [h2, ← Int.add_emod]
  exact_mod_cast h1.trans key.symm

lemma sl_sIdx_add (k : ℤ) : sIdx n (k + (n + 1)) = sIdx n k := by
  apply Fin.ext
  have h1 := sIdx_val n (k + (n + 1))
  have h2 := sIdx_val n k
  have h3 : (k + ((n : ℤ) + 1)) % ((n : ℤ) + 1) = k % ((n : ℤ) + 1) := by
    have := Int.add_mul_emod_self_right k 1 ((n : ℤ) + 1)
    rwa [one_mul] at this
  rw [h3] at h1
  exact_mod_cast h1.trans h2.symm

lemma sl_sameCycle_inv {X Y : Type*} {π : Perm X} {v : X → Y} (hv : ∀ x, v (π x) = v x)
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

lemma sl_cover_φ_pow_fst (m : ℕ) (p : D × ℤ × ℤ) : ((τ.cover.φ ^ m) p).1 = (M.φ ^ m) p.1 := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ', Perm.mul_apply, cover_φ_apply, ih, pow_succ', Perm.mul_apply]

lemma sl_ι_cover_φ_pow {G : D → ℤ × ℤ} (hG : ∀ d, G (M.φ d) = G d + τ.ω d) (m : ℕ)
    (p : D × ℤ × ℤ) : ((τ.cover.φ ^ m) p).2 - G ((τ.cover.φ ^ m) p).1 = p.2 - G p.1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', Perm.mul_apply, cover_φ_apply, hG, ← ih]
    exact add_sub_add_right_eq_sub _ _ _

/-- 取面势 `G`：普覆面相同当且仅当原面相同且 `z - G d` 相同。 -/
lemma sl_cover_face_eq_iff {G : D → ℤ × ℤ} (hG : ∀ d, G (M.φ d) = G d + τ.ω d)
    {p q : D × ℤ × ℤ} :
    τ.cover.face p = τ.cover.face q ↔ M.face p.1 = M.face q.1 ∧ p.2 - G p.1 = q.2 - G q.1 := by
  constructor
  · intro h
    have hsc := (τ.cover.face_eq_iff p q).1 h
    refine ⟨sl_sameCycle_inv (v := fun r : D × ℤ × ℤ => M.face r.1) (fun r => ?_) hsc,
      sl_sameCycle_inv (v := fun r : D × ℤ × ℤ => r.2 - G r.1) (fun r => ?_) hsc⟩
    · simp only [cover_φ_apply, M.face_φ]
    · simp only [cover_φ_apply]
      rw [hG]
      abel
  · rintro ⟨h1, h2⟩
    obtain ⟨m, hm⟩ := ((M.face_eq_iff _ _).1 h1).exists_nat_pow_eq
    have a1 : ((τ.cover.φ ^ m) p).1 = q.1 := (sl_cover_φ_pow_fst m p).trans hm
    have a2 := (sl_ι_cover_φ_pow hG m p).trans h2
    rw [a1] at a2
    have e : (τ.cover.φ ^ m) p = q := Prod.ext a1 ((sub_left_inj).1 a2)
    rw [← e]
    exact (τ.cover.face_eq_iff _ _).2 (sameCycle_pow_apply _ _ m)

lemma sl_eq_of_cover_face_eq {p q : D × ℤ × ℤ} (h : τ.cover.face p = τ.cover.face q)
    (h1 : p.1 = q.1) : p = q := by
  obtain ⟨G, hG⟩ := τ.exists_facePotential
  have h2 := ((sl_cover_face_eq_iff hG).1 h).2
  rw [h1] at h2
  exact Prod.ext h1 ((sub_left_inj).1 h2)

lemma sl_cover_face_pow (m : ℕ) (p : D × ℤ × ℤ) :
    τ.cover.face ((τ.cover.φ ^ m) p) = τ.cover.face p :=
  ((τ.cover.face_eq_iff _ _).2 (sameCycle_pow_apply _ _ m)).symm

lemma sl_segDisp_eq {G : D → ℤ × ℤ} (hG : ∀ d, G (M.φ d) = G d + τ.ω d) (i : Fin (n + 1)) :
    τ.segDisp S i = G (M.σ (S.inC (i + 1))) - G (M.σ (S.outC i)) := by
  unfold segDisp
  rw [← S.pow_segLen i, potential_pow hG]
  abel

/-! ## 条带面相同则可达 -/

/-- 沿普覆面走：所经各半边处圆柱面置换与原面置换一致时，条带中可达。 -/
lemma sl_cylReach_cover_φ_pow {p : D × ℤ × ℤ} {m : ℕ}
    (h : ∀ j < m, S.cut.φ ((M.φ ^ j) p.1) = M.φ ((M.φ ^ j) p.1)) :
    τ.CylReach S p ((τ.cover.φ ^ m) p) := by
  induction m with
  | zero =>
    simp only [pow_zero, Perm.one_apply]
    exact Relation.ReflTransGen.refl
  | succ m ih =>
    refine (ih fun j hj => h j (by omega)).trans ?_
    have hm := h m (by omega)
    rw [← sl_cover_φ_pow_fst (τ := τ) m p] at hm
    set r := (τ.cover.φ ^ m) p with hr
    have e : (τ.cover.φ ^ (m + 1)) p = (S.cut.σ (τ.cover.α r).1, (τ.cover.α r).2) := by
      rw [pow_succ', Perm.mul_apply, ← hr]
      exact Prod.ext hm.symm rfl
    rw [e]
    exact Relation.ReflTransGen.head (Or.inr rfl) (Relation.ReflTransGen.single (Or.inl rfl))

/-- `S` 没经过的面里，圆柱面置换与原面置换一致。 -/
lemma sl_cut_φ_of_not_mem {z : D} (hz : ∀ i, M.face z ≠ S.face i) : S.cut.φ z = M.φ z := by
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
lemma sl_reach_anchor (hS : S.IsSimple) {p : D × ℤ × ℤ} {i : Fin (n + 1)} {x y : D}
    (hxy : (x = M.α (S.outC i) ∧ y = M.α (S.inC (i + 1))) ∨
      (x = M.α (S.inC (i + 1)) ∧ y = M.α (S.outC i)))
    (hp : M.face p.1 = S.face i)
    (hex : ∃ m : ℕ, (M.φ ^ m) p.1 = x ∧ ∀ k < m, (M.φ ^ k) p.1 ≠ y) :
    ∃ m : ℕ, (M.φ ^ m) p.1 = x ∧ τ.CylReach S p ((τ.cover.φ ^ m) p) := by
  classical
  have hex' : ∃ m : ℕ, (M.φ ^ m) p.1 = x := let ⟨m, hm, _⟩ := hex; ⟨m, hm⟩
  obtain ⟨m0, hm0, hy⟩ := hex
  refine ⟨Nat.find hex', Nat.find_spec hex', sl_cylReach_cover_φ_pow fun j hj => ?_⟩
  have hjx : (M.φ ^ j) p.1 ≠ x := Nat.find_min hex' hj
  have hjy : (M.φ ^ j) p.1 ≠ y := hy j (lt_of_lt_of_le hj (Nat.find_min' hex' hm0))
  have hw : M.φ.SameCycle (M.α (S.outC i)) ((M.φ ^ j) p.1) := by
    rw [← M.face_eq_iff, S.face_α_outC, ← hp]
    exact (M.face_eq_iff _ _).2 (sameCycle_pow_apply _ _ j)
  rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact VFCurve.cut_φ_agree_on_face hS i _ hw hjx hjy
  · exact VFCurve.cut_φ_agree_on_face hS i _ hw hjy hjx

/-- 条带面相同的两个半边在条带中可达。 -/
theorem sl_cylReach_of_sface_eq (hS : S.IsSimple) {p q : D × ℤ × ℤ}
    (h : τ.sface S p = τ.sface S q) : τ.CylReach S p q := by
  obtain ⟨G, hG⟩ := τ.exists_facePotential
  have h1 : τ.cover.face p = τ.cover.face q := congrArg Prod.fst h
  have h2 : S.cut.face p.1 = S.cut.face q.1 := congrArg Prod.snd h
  have hMf : M.face p.1 = M.face q.1 := ((sl_cover_face_eq_iff hG).1 h1).1
  by_cases hv : ∃ i, M.face p.1 = S.face i
  · obtain ⟨i, hi⟩ := hv
    have hqi : M.face q.1 = S.face i := hMf.symm.trans hi
    have key : ∀ x y, ((x = M.α (S.outC i) ∧ y = M.α (S.inC (i + 1))) ∨
        (x = M.α (S.inC (i + 1)) ∧ y = M.α (S.outC i))) →
        (∃ m : ℕ, (M.φ ^ m) p.1 = x ∧ ∀ k < m, (M.φ ^ k) p.1 ≠ y) →
        (∃ m : ℕ, (M.φ ^ m) q.1 = x ∧ ∀ k < m, (M.φ ^ k) q.1 ≠ y) → τ.CylReach S p q := by
      intro x y hxy hpx hqx
      obtain ⟨m, hm, hr⟩ := sl_reach_anchor (τ := τ) hS hxy hi hpx
      obtain ⟨m', hm', hr'⟩ := sl_reach_anchor (τ := τ) hS hxy hqi hqx
      have heq : (τ.cover.φ ^ m) p = (τ.cover.φ ^ m') q :=
        sl_eq_of_cover_face_eq (by rw [sl_cover_face_pow, sl_cover_face_pow, h1])
          (by rw [sl_cover_φ_pow_fst, sl_cover_φ_pow_fst, hm, hm'])
      rw [heq] at hr
      exact hr.trans (cylReach_symm hr')
    rcases VFCurve.cut_face_of_mem hS hi with hc | hc
    · exact key _ _ (Or.inr ⟨rfl, rfl⟩) ((VFCurve.cut_face_eq_inC_iff hS hi).1 hc)
        ((VFCurve.cut_face_eq_inC_iff hS hqi).1 (h2.symm.trans hc))
    · exact key _ _ (Or.inl ⟨rfl, rfl⟩) ((VFCurve.cut_face_eq_outC_iff hS hi).1 hc)
        ((VFCurve.cut_face_eq_outC_iff hS hqi).1 (h2.symm.trans hc))
  · push_neg at hv
    obtain ⟨m, hm⟩ := ((M.face_eq_iff _ _).1 hMf).exists_nat_pow_eq
    have hr : τ.CylReach S p ((τ.cover.φ ^ m) p) := sl_cylReach_cover_φ_pow fun j _ =>
      sl_cut_φ_of_not_mem fun i hi => hv i (by
        rw [← hi]; exact (M.face_eq_iff _ _).2 (sameCycle_pow_apply _ _ j))
    have heq : (τ.cover.φ ^ m) p = q :=
      sl_eq_of_cover_face_eq (by rw [sl_cover_face_pow, h1]) (by rw [sl_cover_φ_pow_fst, hm])
    rwa [heq] at hr

/-- 条带面在条带 0 中，则半边在条带 0 中。 -/
theorem inStripD_of_inStrip (hS : S.IsSimple) {p : D × ℤ × ℤ}
    (h : τ.InStrip S (τ.sface S p)) : τ.InStripD S p := by
  obtain ⟨q, hq, hqe⟩ := (inStrip_iff hS _).1 h
  exact hq.cylReach (sl_cylReach_of_sface_eq hS hqe)

/-! ## 经过点两侧的间隙 -/

/-- `L[k]` 也是第 `k+1` 个经过点处扇区第一条半边 `σ (inC)` 前面的面。 -/
lemma sface_σ_inC (hS : S.IsSimple) (k : ℤ) :
    τ.sface S (M.σ (S.inC (sIdx n (k + 1))), τ.sPos S (k + 1)) = τ.lGap S k := by
  obtain ⟨G, hG⟩ := τ.exists_facePotential
  have hsucc := τ.sPos_succ S k
  rw [sl_sIdx_succ k]
  unfold lGap
  generalize sIdx n k = i at hsucc ⊢
  refine Prod.ext ?_ ?_
  · show τ.cover.face _ = τ.cover.face _
    rw [sl_cover_face_eq_iff hG]
    refine ⟨?_, ?_⟩
    · show M.cornerFace (S.inC (i + 1)) = M.face (M.α (S.outC i))
      rw [← S.same_face, M.cornerFace_eq]
    · show τ.sPos S (k + 1) - G (M.σ (S.inC (i + 1))) =
        (τ.sPos S k + τ.ω (S.outC i)) - G (M.α (S.outC i))
      rw [hsucc, sl_segDisp_eq hG i]
      have := hG (M.α (S.outC i))
      rw [M.φ_apply, M.α_α', τ.ω_α] at this
      rw [this]
      abel
  · show S.cut.face (M.σ (S.inC (i + 1))) = S.cut.face (M.α (S.outC i))
    rw [← VFCurve.cut_σ_outC hS (i + 1)]
    show S.cut.cornerFace (S.outC (i + 1)) = S.cut.face (S.cut.α (S.outC i))
    rw [← S.cut.cornerFace_eq, VFCurve.cut_cornerFace_outC hS (i + 1) i]

/-- `R_T[k]` 也是平移 `T` 后第 `k+1` 个经过点处 `R` 份最后一条半边 `inC` 后面的面。 -/
lemma sface_α_inC (hS : S.IsSimple) (T : ℤ × ℤ) (k : ℤ) :
    τ.sface S (τ.cover.α (S.inC (sIdx n (k + 1)), τ.sPos S (k + 1) + T)) = τ.rGap S T k := by
  obtain ⟨G, hG⟩ := τ.exists_facePotential
  have hsucc := τ.sPos_succ S k
  rw [sl_sIdx_succ k]
  unfold rGap
  generalize sIdx n k = i at hsucc ⊢
  refine Prod.ext ?_ ?_
  · show τ.cover.face _ = τ.cover.face _
    rw [sl_cover_face_eq_iff hG]
    refine ⟨?_, ?_⟩
    · show M.face (M.α (S.inC (i + 1))) = M.face (M.σ (S.outC i))
      rw [S.face_α_inC, add_sub_cancel_right]
      rfl
    · show (τ.sPos S (k + 1) + T + τ.ω (S.inC (i + 1))) - G (M.α (S.inC (i + 1))) =
        (τ.sPos S k + T) - G (M.σ (S.outC i))
      rw [hsucc, sl_segDisp_eq hG i]
      have := hG (M.α (S.inC (i + 1)))
      rw [M.φ_apply, M.α_α', τ.ω_α] at this
      rw [this]
      abel
  · show S.cut.face (M.α (S.inC (i + 1))) = S.cut.face (M.σ (S.outC i))
    rw [← VFCurve.cut_cornerFace_inC_eq_face hS i]
    show S.cut.face (S.cut.α (S.inC (i + 1))) = S.cut.cornerFace (S.inC i)
    rw [← S.cut.cornerFace_eq, VFCurve.cut_cornerFace_inC hS (i + 1) i]

/-- `L[k]` 的半边在条带 0 中。 -/
lemma inStripD_lGap (hS : S.IsSimple) (k : ℤ) :
    τ.InStripD S (τ.cover.α (S.outC (sIdx n k), τ.sPos S k)) := by
  have step : ∀ k : ℤ, τ.CylReach S (τ.cover.α (S.outC (sIdx n k), τ.sPos S k))
      (τ.cover.α (S.outC (sIdx n (k + 1)), τ.sPos S (k + 1))) := by
    intro k
    have h1 : τ.CylReach S (τ.cover.α (S.outC (sIdx n k), τ.sPos S k))
        (M.σ (S.inC (sIdx n (k + 1))), τ.sPos S (k + 1)) :=
      sl_cylReach_of_sface_eq hS (sface_σ_inC hS k).symm
    have h2 : τ.CylReach S (M.σ (S.inC (sIdx n (k + 1))), τ.sPos S (k + 1))
        (S.outC (sIdx n (k + 1)), τ.sPos S (k + 1)) := by
      apply cylReach_of_sameSV
      refine ⟨rfl, ?_⟩
      rw [← VFCurve.cut_σ_outC hS]
      exact ((Perm.SameCycle.refl _ _).apply_right).symm
    exact (h1.trans h2).tail (Or.inr rfl)
  induction k using Int.induction_on with
  | zero => exact Relation.ReflTransGen.refl
  | succ i ih => exact ih.cylReach (step i)
  | pred i ih =>
    have := step (-(i : ℤ) - 1)
    rw [sub_add_cancel] at this
    exact ih.cylReach (cylReach_symm this)

/-- 第 `k` 个经过点的 `L` 份在位置 `sPos k`，在条带 0 中。 -/
lemma inStripD_outC (hS : S.IsSimple) (k : ℤ) :
    τ.InStripD S (S.outC (sIdx n k), τ.sPos S k) := by
  have := (inStripD_lGap (τ := τ) hS k).α
  rwa [τ.cover.α_α] at this

namespace SixData

variable (E : SixData τ)

lemma N_two : (2 : ℤ) ≤ (E.n : ℤ) + 1 := by have := E.hn; omega

/-- 第 `k` 个经过点的 `R` 份在位置 `sPos k + a`，在条带 0 中。 -/
lemma inStripD_inC (hτ : τ.IsGood) (k : ℤ) :
    τ.InStripD E.S (E.S.inC (sIdx E.n k), τ.sPos E.S k + E.a) := by
  have h1 : τ.InStripD E.S (M.σ (E.S.outC (sIdx E.n k)), τ.sPos E.S k + E.a) :=
    inStripD_of_inStrip E.hS (E.inStrip_rGap hτ k)
  refine h1.cylReach (cylReach_of_sameSV ⟨rfl, ?_⟩)
  rw [← VFCurve.cut_σ_inC E.hS]
  exact ((Perm.SameCycle.refl _ _).apply_right).symm

/-! ## `h = hR S a` -/

/-- 第 6 节的 `h`。 -/
noncomputable abbrev ht : τ.SFace E.S → ℤ := τ.hR E.S E.a

lemma ht_lip (hτ : τ.IsGood) {X Y : τ.SFace E.S} (hX : τ.InStrip E.S X)
    (h : (τ.stripGraph E.S).Adj X Y) : |E.ht X - E.ht Y| ≤ 1 := by
  obtain ⟨ψ, hψ, hψL, hψR⟩ := E.exists_heightA hτ
  have hψs := hψ.sLip (S := E.S) E.hA
  have hf := fL_lip E.hS hψs hψL hX h
  have hg := gR_lip E.hS (E.inStrip_rGap hτ) hψs hψR hX h
  exact (abs_min_sub_min_le_max _ _ _ _).trans (max_le hf hg)

lemma ht_lGap (hτ : τ.IsGood) (k : ℤ) : E.ht (τ.lGap E.S k) = k := by
  obtain ⟨ψ, hψ, hψL, hψR⟩ := E.exists_heightA hτ
  have hψs := hψ.sLip (S := E.S) E.hA
  obtain ⟨h1, h2⟩ := fL_lt_gR_lGap E.hS (E.inStrip_rGap hτ) hψs hψL hψR k
  show min _ _ = k
  rw [h1]
  exact min_eq_left (by omega)

lemma ht_rGap (hτ : τ.IsGood) (k : ℤ) : E.ht (τ.rGap E.S E.a k) = k + 1 := by
  obtain ⟨ψ, hψ, hψL, hψR⟩ := E.exists_heightA hτ
  obtain ⟨χ, hχ, hχL, hχR⟩ := E.exists_heightB hτ
  have hψs := hψ.sLip (S := E.S) E.hA
  have hχs := hχ.sLip (S := E.S) E.hB
  have hNe : (2 : ℤ) ≤ ((E.n + 1 : ℕ) : ℤ) * E.e := by
    have := E.he; have := E.N_two; push_cast; nlinarith
  obtain ⟨h1, h2⟩ := gR_lt_fL_rGap E.hS (E.inStrip_rGap hτ) hψs hψR hχs hχL
    (fun k => by rw [hχR k]; omega) k
  show min _ _ = k + 1
  rw [h1]
  exact min_eq_right (by omega)

lemma ht_sshift (hτ : τ.IsGood) {X : τ.SFace E.S} (hX : τ.InStrip E.S X) :
    E.ht (τ.sshift E.S (τ.curveCls E.S) X) = E.ht X + ((E.n : ℤ) + 1) := by
  obtain ⟨ψ, hψ, hψL, hψR⟩ := E.exists_heightA hτ
  have hψs := hψ.sLip (S := E.S) E.hA
  show min _ _ = min _ _ + _
  rw [fL_shift E.hS hψs hψL hX, gR_shift E.hS (E.inStrip_rGap hτ) hψs hψR E.ha hX,
    min_add_add_right]

/-- 条带 0 中的半边按 `Γ` 的整数倍平移：`h` 加 `j N`。 -/
lemma ht_shift_dart (hτ : τ.IsGood) {p : D × ℤ × ℤ} (hp : τ.InStripD E.S p) (j : ℤ) :
    E.ht (τ.sface E.S (p.1, p.2 + j • τ.curveCls E.S)) = E.ht (τ.sface E.S p) + j * ((E.n : ℤ) + 1) := by
  have key : ∀ j : ℤ, E.ht (τ.sface E.S (p.1, p.2 + (j + 1) • τ.curveCls E.S)) =
      E.ht (τ.sface E.S (p.1, p.2 + j • τ.curveCls E.S)) + ((E.n : ℤ) + 1) := by
    intro j
    have hin : τ.InStrip E.S (τ.sface E.S (p.1, p.2 + j • τ.curveCls E.S)) :=
      (hp.shift E.hS j).inStrip E.hS
    have e : τ.sface E.S (p.1, p.2 + (j + 1) • τ.curveCls E.S) =
        τ.sshift E.S (τ.curveCls E.S) (τ.sface E.S (p.1, p.2 + j • τ.curveCls E.S)) := by
      rw [show p.2 + (j + 1) • τ.curveCls E.S = p.2 + j • τ.curveCls E.S + τ.curveCls E.S by
        rw [add_smul, one_smul, add_assoc]]
      rfl
    rw [e, E.ht_sshift hτ hin]
  induction j using Int.induction_on with
  | zero => simp
  | succ i ih => rw [key, ih]; ring
  | pred i ih =>
    have := key (-(i : ℤ) - 1)
    rw [sub_add_cancel] at this
    rw [this] at ih
    linarith

/-- 同一条带顶点处，各面的 `h` 相差至多一。 -/
lemma ht_near (hτ : τ.IsGood) {p q : D × ℤ × ℤ} (hp : τ.InStripD E.S p) (hpq : SameSV E.S p q)
    {X Y : τ.SFace E.S} (hX : τ.SAt E.S X p) (hY : τ.SAt E.S Y q) : |E.ht X - E.ht Y| ≤ 1 := by
  by_cases hXY : X = Y
  · rw [hXY, sub_self, abs_zero]; exact zero_le_one
  · have hXin : τ.InStrip E.S X := by
      rcases hX with rfl | rfl
      · exact hp.inStrip E.hS
      · exact hp.α.inStrip E.hS
    exact E.ht_lip hτ hXin ⟨hXY, p, q, hpq, hX, hY⟩

/-! ## 层 -/

/-- 第 `r` 层（模 `N`）的上行半边：在条带 0 中的某个提升 `p` 处，后面的面（`sface (α p)`）的 `h` 比前面的面
（`sface p`）大一，且后面的 `h ≡ r (mod N)`。 -/
noncomputable def Lay (r : ℤ) : Finset D := by
  classical
  exact Finset.univ.filter fun d => ∃ z : ℤ × ℤ, τ.InStripD E.S (d, z) ∧
    E.ht (τ.sface E.S (τ.cover.α (d, z))) = E.ht (τ.sface E.S (d, z)) + 1 ∧
    ((E.n : ℤ) + 1) ∣ E.ht (τ.sface E.S (τ.cover.α (d, z))) - r

/-- `α p` 按 `Γ` 的整数倍平移：`h` 加 `j N`。 -/
lemma ht_shift_dart_α (hτ : τ.IsGood) {p : D × ℤ × ℤ} (hp : τ.InStripD E.S p) (j : ℤ) :
    E.ht (τ.sface E.S (τ.cover.α (p.1, p.2 + j • τ.curveCls E.S))) =
      E.ht (τ.sface E.S (τ.cover.α p)) + j * ((E.n : ℤ) + 1) := by
  have e : τ.cover.α (p.1, p.2 + j • τ.curveCls E.S) =
      ((τ.cover.α p).1, (τ.cover.α p).2 + j • τ.curveCls E.S) := by
    simp only [cover_α_apply, Prod.mk.injEq, true_and]
    exact add_right_comm _ _ _
  rw [e]
  exact E.ht_shift_dart hτ hp.α j

/-- 条带 0 中同一原半边的两个提升相差 `Γ` 的整数倍。 -/
lemma eq_shift_dart (hτ : τ.IsGood) (hZ : τ.ZeroClassBd) {d : D} {z z' : ℤ × ℤ}
    (hp : τ.InStripD E.S (d, z)) (hp' : τ.InStripD E.S (d, z')) :
    ∃ k : ℤ, z' = z + k • τ.curveCls E.S :=
  InStripD.eq_shift hτ hZ E.hS E.hA.balanced E.hB.balanced E.det_cls_A_B E.ha hp hp' rfl

/-- 任一条带 0 中的提升都可用来判定是否在第 `r` 层。 -/
lemma mem_Lay_iff (hτ : τ.IsGood) (hZ : τ.ZeroClassBd) {d : D} {z : ℤ × ℤ}
    (hp : τ.InStripD E.S (d, z)) (r : ℤ) :
    d ∈ E.Lay r ↔ E.ht (τ.sface E.S (τ.cover.α (d, z))) = E.ht (τ.sface E.S (d, z)) + 1 ∧
      ((E.n : ℤ) + 1) ∣ E.ht (τ.sface E.S (τ.cover.α (d, z))) - r := by
  classical
  unfold Lay
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨z', hp', h1, h2⟩
    obtain ⟨k, rfl⟩ := E.eq_shift_dart hτ hZ hp hp'
    have a1 := E.ht_shift_dart hτ hp k
    have a2 := E.ht_shift_dart_α hτ hp k
    simp only at a1 a2
    rw [a1, a2] at h1
    rw [a2] at h2
    refine ⟨by linarith, ?_⟩
    have h3 : ((E.n : ℤ) + 1) ∣ k * ((E.n : ℤ) + 1) := dvd_mul_left _ _
    have := dvd_sub h2 h3
    rwa [show E.ht (τ.sface E.S (τ.cover.α (d, z))) + k * ((E.n : ℤ) + 1) - r -
      k * ((E.n : ℤ) + 1) = E.ht (τ.sface E.S (τ.cover.α (d, z))) - r by ring] at this
  · rintro ⟨h1, h2⟩
    exact ⟨z, hp, h1, h2⟩

/-- `α d` 在第 `r` 层：用 `d` 的提升判定（前面的面比后面的面大一）。 -/
lemma α_mem_Lay_iff (hτ : τ.IsGood) (hZ : τ.ZeroClassBd) {d : D} {z : ℤ × ℤ}
    (hp : τ.InStripD E.S (d, z)) (r : ℤ) :
    M.α d ∈ E.Lay r ↔ E.ht (τ.sface E.S (d, z)) = E.ht (τ.sface E.S (τ.cover.α (d, z))) + 1 ∧
      ((E.n : ℤ) + 1) ∣ E.ht (τ.sface E.S (d, z)) - r := by
  have hq : τ.InStripD E.S (M.α d, z + τ.ω d) := hp.α
  rw [E.mem_Lay_iff hτ hZ hq r]
  have e1 : τ.cover.α (M.α d, z + τ.ω d) = (d, z) := τ.cover.α_α (d, z)
  rw [e1]
  rfl

end SixData

end GNW.CMap.TorusCoords
