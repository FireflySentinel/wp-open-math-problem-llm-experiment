module

public import GNW.TorusFiveShortCurve

@[expose] public section

/-!
# 短弧（PROOF.md 5.2）第七块：两道蓝弧紧邻时的接头

PROOF.md 5.2 末段：`i − j − 1 ≥ 2(ℓ − 1)` 时用两道蓝弧（`S → S+T` 与 `S+T → S+2T`），紧邻时两弧在同一个
切口面里接上。这里用三条简单、与 `A` 横截的闭曲线的提升 `Λa`（第 `t` 行与 `Λc` 同点同角）、`Λb`（第 `t+1`
行与 `Λc` 同点同角）、`Λc` 证明（`FsLift.junction`）：从 `Λa` 右方第 `t+1` 行的间隙沿弧走到第 `t` 行，落在
`Λb` 右方。证明逐一比较同端点同位移途径与三条曲线的交数。

另有提升的平移 `FsLift.shift`。
-/

open Equiv Function

set_option linter.unusedSectionVars false

namespace GNW.CMap

variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D}

namespace VFCurve

variable {n : ℕ} (S : M.VFCurve n)

/-- 扇区成员的另一种刻画（只依赖进出角）。 -/
lemma fsMem_sector_iff' (i : Fin (n + 1)) (d : D) :
    d ∈ S.sector i ↔ ∃ s, 1 ≤ s ∧ (M.σ ^ s) (S.inC i) = d ∧
      ∀ s', 1 ≤ s' → s' < s → (M.σ ^ s') (S.inC i) ≠ S.outC i := by
  rw [S.fsMem_sector_iff]
  constructor
  · rintro ⟨s, h1, h2, h3⟩
    exact ⟨s, h1, h3, fun s' h1' h2' => S.sectorLen_min i (by omega) (by omega)⟩
  · rintro ⟨s, h1, h3, hmin⟩
    refine ⟨s, h1, ?_, h3⟩
    by_contra h
    push_neg at h
    exact hmin _ (S.sectorLen_pos i) h (S.pow_sectorLen i)

end VFCurve

lemma fs_sector_eq {n₁ n₂ : ℕ} {S₁ : M.VFCurve n₁} {S₂ : M.VFCurve n₂} {i₁ : Fin (n₁ + 1)}
    {i₂ : Fin (n₂ + 1)} (hin : S₁.inC i₁ = S₂.inC i₂) (hout : S₁.outC i₁ = S₂.outC i₂) :
    S₁.sector i₁ = S₂.sector i₂ := by
  ext d
  rw [S₁.fsMem_sector_iff', S₂.fsMem_sector_iff', hin, hout]

lemma fs_mu_eq {n₁ n₂ : ℕ} {S₁ : M.VFCurve n₁} {S₂ : M.VFCurve n₂} (h₁ : S₁.IsSimple)
    (h₂ : S₂.IsSimple) {i₁ : Fin (n₁ + 1)} {i₂ : Fin (n₂ + 1)} (hin : S₁.inC i₁ = S₂.inC i₂)
    (hout : S₁.outC i₁ = S₂.outC i₂) {d : D} (hd : M.vert d = S₁.vertex i₁) :
    S₁.fsMu d = S₂.fsMu d := by
  have hd' : M.vert d = S₂.vertex i₂ := by
    rw [hd]; show M.vert (S₁.inC i₁) = M.vert (S₂.inC i₂); rw [hin]
  rw [S₁.fsMu_of_vert h₁ hd, S₂.fsMu_of_vert h₂ hd', fs_sector_eq hin hout]

namespace TorusCoords.TightSetup

variable {τ : M.TorusCoords} {St : τ.TightSetup}

/-! ## 沿行向右的途径 -/

/-- 从 `g` 的尾沿行向右走到 `gNext^m g` 的尾。 -/
noncomputable def fsRowR (St : τ.TightSetup) (g : St.Gap) (m : ℕ) : List D :=
  (St.fsRowL g m).reverse.map M.α

lemma fsRowR_isVWalk (g : St.Gap) (m : ℕ) :
    M.IsVWalk (M.vert g.1.1) (St.fsRowR g m) (M.vert ((St.gNext ^ m) g).1.1) :=
  (St.fsRowL_isVWalk g m).reverse

lemma fsRowR_cls (g : St.Gap) (m : ℕ) :
    ((St.fsRowR g m).map τ.ω).sum = ((St.gNext ^ m) g).1.2 - g.1.2 := by
  unfold fsRowR
  rw [fsSum_rev_α _ τ.ω τ.ω_α, St.fsRowL_cls]
  abel

lemma fsRowR_cr {n : ℕ} (S : M.VFCurve n) (g : St.Gap) (m : ℕ) :
    S.fsCr (St.fsRowR g m) = ∑ j ∈ Finset.range m, S.fsCpt ((St.gNext ^ j) g).1.1 := by
  unfold fsRowR
  rw [S.fsCr_reverse, St.fsRowL_cr, neg_neg]

/-! ## 提升的平移 -/

namespace FsLift

variable {n : ℕ} {S : M.VFCurve n}

/-- 提升平移 `w`（行号加 `[cls A, w]`）。 -/
def shift (Λ : St.FsLift S) (w : ℤ × ℤ) : St.FsLift S where
  idx r := Λ.idx (r - det (τ.cls St.A) w)
  pos r := Λ.pos (r - det (τ.cls St.A) w) + w
  o r := Λ.o (r - det (τ.cls St.A) w)
  o_mem r := Λ.o_mem _
  o_vert r := Λ.o_vert _
  idx_succ r := by
    show Λ.idx (r + 1 - det (τ.cls St.A) w) = Λ.idx (r - det (τ.cls St.A) w) + 1
    rw [show r + 1 - det (τ.cls St.A) w = (r - det (τ.cls St.A) w) + 1 by ring, Λ.idx_succ]
  pos_succ r := by
    show Λ.pos (r + 1 - det (τ.cls St.A) w) + w =
      Λ.pos (r - det (τ.cls St.A) w) + w + τ.segDisp S (Λ.idx (r - det (τ.cls St.A) w))
    rw [show r + 1 - det (τ.cls St.A) w = (r - det (τ.cls St.A) w) + 1 by ring, Λ.pos_succ]
    abel
  row r := by
    show St.lev (Λ.o (r - det (τ.cls St.A) w)) (Λ.pos (r - det (τ.cls St.A) w) + w) = r
    rw [St.lev_shift, Λ.row]
    ring

lemma gNext_pow_gAdd (x : St.Gap) (w : ℤ × ℤ) (j : ℕ) :
    (St.gNext ^ j) (St.gAdd x w) = St.gAdd ((St.gNext ^ j) x) w := by
  induction j with
  | zero => rfl
  | succ j ih => rw [pow_succ', Perm.mul_apply, Perm.mul_apply, ih, St.gNext_add]

lemma shift_sep (Λ : St.FsLift S) (w : ℤ × ℤ) (r : ℤ) :
    (Λ.shift w).sep r = St.gAdd (Λ.sep (r - det (τ.cls St.A) w)) w := rfl

lemma right_shift (Λ : St.FsLift S) (w : ℤ × ℤ) (x : St.Gap) :
    (Λ.shift w).Right x ↔ Λ.Right (St.gAdd x (-w)) := by
  have hrow : St.gRow (St.gAdd x (-w)) = St.gRow x - det (τ.cls St.A) w := by
    rw [St.gRow_add, det_neg_right]; ring
  constructor
  · rintro ⟨m, hm⟩
    refine ⟨m, ?_⟩
    rw [hrow]
    conv_rhs => rw [← hm]
    rw [shift_sep, gNext_pow_gAdd, St.gAdd_add, add_neg_cancel, St.gAdd_zero]
  · rintro ⟨m, hm⟩
    refine ⟨m, ?_⟩
    rw [hrow] at hm
    rw [shift_sep, gNext_pow_gAdd, hm, St.gAdd_add, neg_add_cancel, St.gAdd_zero]

end FsLift

/-! ## 接头 -/

section Junction

variable {na nb nc : ℕ} {Sa : M.VFCurve na} {Sb : M.VFCurve nb} {Sc : M.VFCurve nc}

private lemma fs_pow_eq_ne {g : St.Gap} {a b : ℤ} (h : (St.gNext ^ a) g = (St.gNext ^ b) g)
    (hab : a ≠ b) : False := by
  have : (St.gNext ^ (a - b)) g = g := by
    rw [show a - b = -b + a by ring, zpow_add, Perm.mul_apply, h, ← Perm.mul_apply, ← zpow_add,
      neg_add_cancel, zpow_zero, Perm.one_apply]
  exact St.gNext_pow_ne g (a - b) (sub_ne_zero.2 hab) this

/-- **接头**：`Λa` 与 `Λc` 在第 `t` 行同点同角，`Λb` 与 `Λc` 在第 `t + 1` 行同点同角。则从 `Λa` 右方
第 `t + 1` 行的间隙沿弧走到第 `t` 行，必在 `Λb` 右方。 -/
theorem FsLift.junction (Λa : St.FsLift Sa) (Λb : St.FsLift Sb) (Λc : St.FsLift Sc)
    (hSa : Sa.IsSimple) (hSb : Sb.IsSimple) (hSc : Sc.IsSimple)
    (hta : St.FsTransverse Sa) (htb : St.FsTransverse Sb) (htc : St.FsTransverse Sc)
    (hcross : ∀ (m : ℕ) (S' : M.VFCurve m) (c : D → ℤ), M.BalancedN c → τ.pairN c = 0 →
      S'.crossingN (M.flowN c) = 0)
    (t : ℤ)
    (hac : Λa.sep t = Λc.sep t) (hac1 : Sa.inC (Λa.idx t) = Sc.inC (Λc.idx t))
    (hac2 : Sa.outC (Λa.idx t) = Sc.outC (Λc.idx t))
    (hbc : Λb.sep (t + 1) = Λc.sep (t + 1)) (hbc1 : Sb.inC (Λb.idx (t + 1)) = Sc.inC (Λc.idx (t + 1)))
    (hbc2 : Sb.outC (Λb.idx (t + 1)) = Sc.outC (Λc.idx (t + 1)))
    {g h : St.Gap} (hg : Λa.Right g) (hgr : St.gRow g = t + 1) (hhr : St.gRow h = t)
    (hgh : St.gArc g h) : Λb.Right h := by
  by_contra hcon
  -- `h` 在 `Λa` 右方
  have hha : Λa.Right h := Λa.right_closed hSa hta (hcross _ _) hg hgh
  -- `g` 不在 `Λb` 右方
  have hgb : ¬ Λb.Right g := fun h' => hcon (Λb.right_closed hSb htb (hcross _ _) h' hgh)
  obtain ⟨m, hm⟩ := hg
  rw [hgr] at hm
  obtain ⟨m₂, hm₂⟩ := hha
  rw [hhr, hac] at hm₂
  -- 弧的结构
  obtain ⟨x, hx, hsrc, htgt, hpos⟩ := hgh
  rcases hx with ⟨v, rfl⟩ | ⟨e, rfl⟩
  · -- 无标号的弧在同一行
    dsimp only at hsrc htgt hpos
    obtain ⟨hgA, h1⟩ := vIn_spec hsrc
    obtain ⟨hhA, h2⟩ := vOut_spec htgt
    have he : h.1.1 = M.rowNext St.A g.1.1 := St.hA.eq_rowNext hgA hhA (h2.trans h1.symm)
    have hz : h.1.2 = g.1.2 + τ.ω g.1.1 := by
      rw [hpos]; simp only [arcCls, hsrc, nodeVolt, labVolt, add_zero]
    have hh : h = St.gNext g := Subtype.ext (Prod.ext he hz)
    rw [hh, St.gRow_next] at hhr
    omega
  dsimp only at hsrc htgt hpos
  obtain ⟨hgA, h1⟩ := vIn_spec hsrc
  obtain ⟨hhA, h2⟩ := vOut_spec htgt
  have hz : h.1.2 = g.1.2 + τ.ω g.1.1 + τ.ω e := by
    rw [hpos]; simp only [arcCls, hsrc, nodeVolt, labVolt, add_assoc]
  -- `h` 在 `Λb` 点的严格左方
  obtain ⟨k', hk'⟩ := St.gSame_row (Λb.sep t) h (by rw [Λb.sep_row, hhr])
  have hk'neg : k' < 0 := by
    by_contra h0
    apply hcon
    refine ⟨k'.toNat, ?_⟩
    rw [hhr, ← zpow_natCast, Int.toNat_of_nonneg (show (0 : ℤ) ≤ k' by omega)]
    exact hk'
  set m' := (-k').toNat with hm'def
  have hm'1 : 1 ≤ m' := by omega
  have hm' : (St.gNext ^ m') h = Λb.sep t := by
    rw [← hk', ← Perm.mul_apply, ← zpow_natCast, ← zpow_add, hm'def,
      Int.toNat_of_nonneg (show (0 : ℤ) ≤ -k' by omega), neg_add_cancel, zpow_zero, Perm.one_apply]
  -- `g` 在 `Λc` 第 `t+1` 行点的严格左方
  obtain ⟨k₃, hk₃⟩ := St.gSame_row g (Λc.sep (t + 1)) (by rw [Λc.sep_row, hgr])
  have hk₃pos : 1 ≤ k₃ := by
    by_contra h0
    apply hgb
    refine ⟨(-k₃).toNat, ?_⟩
    rw [hgr, hbc, ← hk₃, ← Perm.mul_apply, ← zpow_natCast,
      Int.toNat_of_nonneg (show (0 : ℤ) ≤ -k₃ by omega), ← zpow_add, neg_add_cancel, zpow_zero,
      Perm.one_apply]
  set m₃ := k₃.toNat with hm₃def
  have hm₃ : (St.gNext ^ m₃) g = Λc.sep (t + 1) := by
    rw [← hk₃, hm₃def, ← zpow_natCast, Int.toNat_of_nonneg (show (0 : ℤ) ≤ k₃ by omega)]
  have hm₃1 : 1 ≤ m₃ := by omega
  -- 弧的途径
  have hP : M.IsVWalk (M.vert g.1.1) [g.1.1, e] (M.vert h.1.1) := ⟨rfl, h1.symm, h2.symm⟩
  have hPc : ([g.1.1, e].map τ.ω).sum = h.1.2 - g.1.2 := by
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, hz]
    abel
  have hgN : (St.gNext g).1.1 = M.rowNext St.A g.1.1 := rfl
  have hvgN : M.vert (St.gNext g).1.1 = M.vert e := by
    rw [hgN, St.hA.vert_rowNext hgA, h1]
  have hve : M.vert (M.α e) = M.vert h.1.1 := h2.symm
  have hcrP : ∀ {k : ℕ} (S : M.VFCurve k), S.fsCr [g.1.1, e] = S.fsCpt g.1.1 + S.fsCpt e := by
    intro k S
    rw [VFCurve.fsCr_cons, VFCurve.fsCr_cons, VFCurve.fsCr_nil, add_zero]
  -- `Λ` 第 `t + 1` 行到第 `t` 行的连接
  obtain ⟨La, hLa, hLac, hLacr⟩ := Λa.exists_link hSa (r := t + 1) (r' := t) (by omega) (by omega)
  obtain ⟨Lb, hLb, hLbc, hLbcr⟩ := Λb.exists_link hSb (r := t + 1) (r' := t) (by omega) (by omega)
  obtain ⟨Lc, hLc, hLcc, hLccr⟩ := Λc.exists_link hSc (r := t + 1) (r' := t) (by omega) (by omega)
  have hva : ∀ r, M.vert (Λa.sep r).1.1 = Sa.vertex (Λa.idx r) := fun r => Λa.o_vert r
  have hvb : ∀ r, M.vert (Λb.sep r).1.1 = Sb.vertex (Λb.idx r) := fun r => Λb.o_vert r
  have hvc : ∀ r, M.vert (Λc.sep r).1.1 = Sc.vertex (Λc.idx r) := fun r => Λc.o_vert r
  have hsep_pos : ∀ {k : ℕ} {S : M.VFCurve k} (Λ : St.FsLift S) (r : ℤ), (Λ.sep r).1.2 = Λ.pos r :=
    fun _ _ => rfl
  have hgNpos : (St.gNext g).1.2 = g.1.2 + τ.ω g.1.1 := rfl
  have hsum2 : ∀ (L₁ L₂ L₃ : List D), ((L₁ ++ L₂ ++ L₃).map τ.ω).sum =
      (L₁.map τ.ω).sum + (L₂.map τ.ω).sum + (L₃.map τ.ω).sum := by
    intro L₁ L₂ L₃; simp only [List.map_append, List.sum_append]
  have hcr3 : ∀ {k : ℕ} (S : M.VFCurve k) (L₁ L₂ L₃ : List D),
      S.fsCr (L₁ ++ L₂ ++ L₃) = S.fsCr L₁ + S.fsCr L₂ + S.fsCr L₃ := by
    intro k S L₁ L₂ L₃; simp only [VFCurve.fsCr_append]
  have hcr1 : ∀ {k : ℕ} (S : M.VFCurve k) (d : D), S.fsCr [d] = S.fsCpt d := by
    intro k S d; rw [VFCurve.fsCr_cons, VFCurve.fsCr_nil, add_zero]
  -- 与 `Λa` 比较（`h` 就是 `Λa` 第 `t` 行的点时）
  have compA : h = Λa.sep t → Sa.fsCpt g.1.1 + Sa.fsCpt e =
      -∑ j ∈ Finset.range m, Sa.fsCpt ((St.gNext ^ j) (Λa.sep (t + 1))).1.1 := by
    intro hht
    have hw := St.fsRowL_isVWalk (Λa.sep (t + 1)) m
    rw [hm, hva] at hw
    have hw2 : M.IsVWalk (M.vert g.1.1) (St.fsRowL (Λa.sep (t + 1)) m ++ La) (M.vert h.1.1) := by
      have := hw.append hLa
      rw [hht, hva]; exact this
    have hcl : ([g.1.1, e].map τ.ω).sum = ((St.fsRowL (Λa.sep (t + 1)) m ++ La).map τ.ω).sum := by
      rw [hPc, List.map_append, List.sum_append, St.fsRowL_cls, hm, hLac, hht, hsep_pos,
        hsep_pos]
      abel
    have := Sa.fsCr_eq_of_walks τ (hcross _ Sa) hP hw2 hcl
    rw [hcrP, VFCurve.fsCr_append, St.fsRowL_cr, hLacr, add_zero] at this
    exact this
  have hce : ∀ {k : ℕ} (S : M.VFCurve k) (d : D), S.fsCpt d = S.fsMu d - S.fsMu (M.α d) :=
    fun _ _ => rfl
  rcases (show m₃ = 1 ∨ 2 ≤ m₃ by omega) with h3 | h3
  · -- 情形一：`g` 是 `Λc` 第 `t+1` 行点的入间隙
    have hgN1 : St.gNext g = Λc.sep (t + 1) := by rw [← hm₃, h3, pow_one]
    have hpb : Λb.pos (t + 1) = g.1.2 + τ.ω g.1.1 := by
      rw [← hsep_pos, hbc, ← hgN1]; rfl
    have hpc : Λc.pos (t + 1) = g.1.2 + τ.ω g.1.1 := by
      rw [← hsep_pos, ← hgN1]; rfl
    have hve2 : M.vert e = Sb.vertex (Λb.idx (t + 1)) := by
      rw [← hvgN, hgN1, ← hbc, hvb]
    -- 与 `Λb` 比较
    have hw1 : M.IsVWalk (M.vert g.1.1) [g.1.1] (Sb.vertex (Λb.idx (t + 1))) :=
      ⟨rfl, by show M.head g.1.1 = _; rw [h1, hve2]⟩
    have hwb := St.fsRowL_isVWalk h m'
    rw [hm', hvb] at hwb
    have hPb : M.IsVWalk (M.vert g.1.1) ([g.1.1] ++ Lb ++ St.fsRowL h m') (M.vert h.1.1) :=
      (hw1.append hLb).append hwb
    have hclb : ([g.1.1, e].map τ.ω).sum = (([g.1.1] ++ Lb ++ St.fsRowL h m').map τ.ω).sum := by
      rw [hPc, hsum2, hLbc, St.fsRowL_cls, hm', hsep_pos, hpb]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      abel
    have eb := Sb.fsCr_eq_of_walks τ (hcross _ Sb) hP hPb hclb
    rw [hcrP, hcr3, hcr1, hLbcr, St.fsRowL_cr] at eb
    have hb1 := htb.cpt_le_sum h hm'1
    have hb2 := htb.mu_le hhA hve
    have hb3 := htb.cpt_eq hhA
    have hb4 := Sb.fsMu_nonneg e
    have hb5 := hce Sb e
    have hmub : Sb.fsMu e = 0 := by linarith
    have hmuc : Sc.fsMu e = 0 := by
      rw [← fs_mu_eq hSb hSc hbc1 hbc2 hve2]; exact hmub
    -- 与 `Λc` 比较
    have hve3 : M.vert e = Sc.vertex (Λc.idx (t + 1)) := by rw [← hvgN, hgN1, hvc]
    have hw1c : M.IsVWalk (M.vert g.1.1) [g.1.1] (Sc.vertex (Λc.idx (t + 1))) :=
      ⟨rfl, by show M.head g.1.1 = _; rw [h1, hve3]⟩
    have hwc := fsRowR_isVWalk (Λc.sep t) m₂
    rw [hm₂, hvc] at hwc
    have hPc' : M.IsVWalk (M.vert g.1.1) ([g.1.1] ++ Lc ++ St.fsRowR (Λc.sep t) m₂)
        (M.vert h.1.1) := (hw1c.append hLc).append hwc
    have hclc : ([g.1.1, e].map τ.ω).sum =
        (([g.1.1] ++ Lc ++ St.fsRowR (Λc.sep t) m₂).map τ.ω).sum := by
      rw [hPc, hsum2, hLcc, fsRowR_cls, hm₂, hsep_pos, hpc]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      abel
    have ec := Sc.fsCr_eq_of_walks τ (hcross _ Sc) hP hPc' hclc
    rw [hcrP, hcr3, hcr1, hLccr, fsRowR_cr] at ec
    have hc1 := htc.sum_cpt_nonneg (Λc.sep t) m₂
    have hc2 := Sc.fsMu_nonneg (M.α e)
    have hc5 := hce Sc e
    have hmuαc : Sc.fsMu (M.α e) = 0 := by linarith
    have hm₂0 : m₂ = 0 := by
      by_contra h0
      have h6 := htc.cpt_le_sum (Λc.sep t) (m := m₂) (by omega)
      have h7 := htc.one_le_cpt (Λc.o_mem t) (Λc.o_vert t)
      have h8 : Sc.fsCpt (Λc.sep t).1.1 = Sc.fsCpt (Λc.o t) := rfl
      linarith
    have hht : h = Λc.sep t := by rw [← hm₂, hm₂0, pow_zero, Perm.one_apply]
    -- 与 `Λa` 比较
    have hvα : M.vert (M.α e) = Sa.vertex (Λa.idx t) := by rw [hve, hht, ← hac, hva]
    have hmuαa : Sa.fsMu (M.α e) = 0 := by
      rw [fs_mu_eq hSa hSc hac1 hac2 hvα]; exact hmuαc
    have ea := compA (hht.trans hac.symm)
    have ha1 := hta.cpt_nonneg hgA
    have ha2 := Sa.fsMu_nonneg e
    have ha3 := hta.sum_cpt_nonneg (Λa.sep (t + 1)) m
    have ha4 := hce Sa e
    have ha5 := hta.one_le_cpt (Λa.o_mem (t + 1)) (Λa.o_vert (t + 1))
    have ha6 : Sa.fsCpt (Λa.sep (t + 1)).1.1 = Sa.fsCpt (Λa.o (t + 1)) := rfl
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · have hg0 : g = Λa.sep (t + 1) := by rw [← hm, h0, pow_zero, Perm.one_apply]
      have e1 : Sa.fsCpt g.1.1 = Sa.fsCpt (Λa.o (t + 1)) := by rw [hg0]; rfl
      rw [h0] at ea
      simp only [Finset.range_zero, Finset.sum_empty, neg_zero] at ea
      linarith
    · have := hta.cpt_le_sum (Λa.sep (t + 1)) (m := m) h0
      linarith
  · rcases Nat.eq_zero_or_pos m₂ with h20 | h20
    · -- 情形二：`h` 就是 `Λc` 第 `t` 行的点
      have hht : h = Λc.sep t := by rw [← hm₂, h20, pow_zero, Perm.one_apply]
      have ea := compA (hht.trans hac.symm)
      have hvα : M.vert (M.α e) = Sa.vertex (Λa.idx t) := by rw [hve, hht, ← hac, hva]
      have hmuα : Sa.fsMu (M.α e) = Sc.fsMu (M.α e) := fs_mu_eq hSa hSc hac1 hac2 hvα
      have ha2 := Sa.fsMu_nonneg e
      have ha3 := hta.sum_cpt_nonneg (Λa.sep (t + 1)) m
      have ha4 := hce Sa e
      have ha5 := hta.one_le_cpt (Λa.o_mem (t + 1)) (Λa.o_vert (t + 1))
      have ha6 : Sa.fsCpt (Λa.sep (t + 1)).1.1 = Sa.fsCpt (Λa.o (t + 1)) := rfl
      have ha7 := hta.cpt_nonneg hgA
      have hge : 1 ≤ Sa.fsMu (M.α e) := by
        rcases Nat.eq_zero_or_pos m with h0 | h0
        · have hg0 : g = Λa.sep (t + 1) := by rw [← hm, h0, pow_zero, Perm.one_apply]
          have e1 : Sa.fsCpt g.1.1 = Sa.fsCpt (Λa.o (t + 1)) := by rw [hg0]; rfl
          rw [h0] at ea
          simp only [Finset.range_zero, Finset.sum_empty, neg_zero] at ea
          linarith
        · have h4 := hta.cpt_le_sum (Λa.sep (t + 1)) (m := m) h0
          linarith
      -- 与 `Λc` 比较：沿行向右到 `Λc` 第 `t+1` 行的点，再连到第 `t` 行
      have hw := fsRowR_isVWalk g m₃
      rw [hm₃, hvc] at hw
      have hw2 : M.IsVWalk (M.vert g.1.1) (St.fsRowR g m₃ ++ Lc) (M.vert h.1.1) := by
        have := hw.append hLc
        rw [hht, hvc]; exact this
      have hcl : ([g.1.1, e].map τ.ω).sum = ((St.fsRowR g m₃ ++ Lc).map τ.ω).sum := by
        rw [hPc, List.map_append, List.sum_append, fsRowR_cls, hm₃, hLcc, hht, hsep_pos,
          hsep_pos]
        abel
      have ec := Sc.fsCr_eq_of_walks τ (hcross _ Sc) hP hw2 hcl
      rw [hcrP, VFCurve.fsCr_append, fsRowR_cr, hLccr, add_zero] at ec
      -- 和式里至少有前两项
      have hsub : ({0, 1} : Finset ℕ) ⊆ Finset.range m₃ := by
        intro j hj; simp only [Finset.mem_insert, Finset.mem_singleton] at hj
        rw [Finset.mem_range]; omega
      have h01 := Finset.sum_le_sum_of_subset_of_nonneg hsub
        (f := fun j => Sc.fsCpt ((St.gNext ^ j) g).1.1)
        (fun j _ _ => htc.cpt_nonneg ((St.gNext ^ j) g).2)
      rw [Finset.sum_pair (by norm_num)] at h01
      simp only [pow_zero, Perm.one_apply, pow_one] at h01
      have hc3 := htc.cpt_eq (St.gNext g).2
      have hc4 := htc.mu_le (St.gNext g).2 (d := e) hvgN.symm
      have hc5 := hce Sc e
      linarith
    · -- 情形三：反向的弧
      have hsymrow : St.gRow (St.gNext.symm h) = St.gRow h := by
        have := St.gRow_next (St.gNext.symm h)
        rw [Equiv.apply_symm_apply] at this
        exact this.symm
      have hRs : Λc.Right (St.gNext.symm h) := by
        refine ⟨m₂ - 1, ?_⟩
        rw [hsymrow, hhr]
        apply St.gNext.injective
        rw [Equiv.apply_symm_apply, ← Perm.mul_apply, ← pow_succ', Nat.sub_add_cancel h20, hm₂]
      have hsrc' : M.vIn St.A (M.vert (M.α e)) = Sum.inl (M.rowPrev St.A h.1.1) := by
        rw [hve, St.hA.vIn_vert hhA]
      have harc' : St.gArc (St.gNext.symm h) (St.gNext g) := by
        refine ⟨⟨M.vIn St.A (M.vert (M.α e)), some (M.α e), M.vOut St.A (M.head (M.α e))⟩,
          Or.inr ⟨M.α e, rfl⟩, hsrc', ?_, ?_⟩
        · show M.vOut St.A (M.head (M.α e)) = Sum.inl (M.rowNext St.A g.1.1)
          have e1 : M.head (M.α e) = M.vert (M.rowNext St.A g.1.1) := by
            rw [St.hA.vert_rowNext hgA, h1]; simp [head]
          rw [e1, St.hA.vOut_vert (St.hA.rowNext_mem hgA)]
        · show g.1.2 + τ.ω g.1.1 = (h.1.2 - τ.ω (M.rowPrev St.A h.1.1)) +
            M.arcCls τ.ω ⟨M.vIn St.A (M.vert (M.α e)), some (M.α e), M.vOut St.A (M.head (M.α e))⟩
          simp only [arcCls, hsrc', nodeVolt, labVolt, τ.ω_α]
          rw [hz]
          abel
      obtain ⟨m₄, hm₄⟩ := Λc.right_closed hSc htc (hcross _ _) hRs harc'
      rw [St.gRow_next, hgr, ← zpow_natCast] at hm₄
      have e2 : (St.gNext ^ ((1 : ℤ) - m₃)) (Λc.sep (t + 1)) = St.gNext g := by
        rw [← hm₃, ← Perm.mul_apply, ← zpow_natCast, ← zpow_add, sub_add_cancel, zpow_one]
      exact fs_pow_eq_ne (hm₄.trans e2.symm) (by omega)

end Junction

end TorusCoords.TightSetup

end GNW.CMap
