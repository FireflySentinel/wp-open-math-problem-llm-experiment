module

public import GNW.DiscTools

@[expose] public section

/-!
# 端点劈开

盘 `D : PDisc V n` 的端点 `t j`，按 `t j` 处的旋转从 `ω` 起数：`spoke 0 = ω`，`spoke (i+1) = rot (t j) (spoke i)`。
取 `p ≥ 1`，使 `spoke 1, …, spoke (p+1)` 都不是 `ω`（`SplitOK`）。把 `t j` 劈成相邻的两个端点：

* 第一份 `some (t j)` 接 `ω` 与扇区 `spoke 1, …, spoke p`（`InA`）；
* 第二份 `none` 接 `ω` 与其余的盘内邻点（`InB`）。

新盘 `D.splitEnd j p hp : PDisc (Option V) (n + 1)`，中心点 `some ω`，端点次序为
`t 0, …, t (j-1), some (t j), none, t (j+1), …`（`splitIdx` 给出原下标）；投影 `splitProj` 把 `none` 送到 `t j`。
`ω` 处在原来 `t j` 的位置依次放两份；`t j` 的其余邻点处，`t j` 换成它所在扇区的那一份。

Jordan 性质：新图的偶度边集 `E'` 投影成原图的边集 `E`（`ω t j` 取两条 `ω` 边的异或），它各点度为偶；
用原图的两侧函数 `s`，只在新增的半边 `(some (t j), ω)`、`(ω, none)` 上取 `s (spoke p) (t j)`；
`(some (t j), ω)` 两侧的翻转由绕 `t j` 走过第一份扇区时 `s` 的变化次数（第一份的度为偶）给出。

面：除 `(some (t j), ω)`、`(ω, none)` 两个新增半边外，新面置换在投影下就是旧面置换，只是旧的角
`spoke p → t j → spoke (p+1)` 变成 `spoke p → some (t j) → ω → none → spoke (p+1)`。故新盘中两份之外的各段
与原盘各段一一对应，两份之间的新段露出旧图中这个角所在的面。

对外结论：
* `exists_splitOK`：`t j` 的两个不同盘内邻点可分在两份；
* 相邻：`splitAdj_proj`、`splitAdj_some_some`、`splitAdj_A_iff`、`splitAdj_B_iff`；
* 端点：`splitT_castSucc`、`splitT_succ`、`splitT_of_ne`、`splitT_proj`、`splitIdx_val`；
* 段：`splitEnd_seg_proj`、`splitEnd_seg_lift`（两份以外），`splitEnd_segMid_proj`、`splitEnd_segMid_lift`（两份之间）；
* 两份都选中时：`splitEnd_mem_comp`、`splitEnd_att`、`splitEnd_isTutte`、`splitEnd_controls`；
  接线总选中两份：`splitEnd_A_mem_S`、`splitEnd_B_mem_S`；
* 路：`splitEnd_isPathFT_proj`（不同时经过两份）、`splitEnd_isPathFT_some`（不经过 `t j`）、
  `splitEnd_isPathFT_cons`（从 `t j` 出发，按第一条边抬到对应的一份）。
-/

open Classical

namespace GNW

namespace PDisc

variable {V : Type*} {n : ℕ} (D : PDisc V n) (j : Fin n)

/-! ## 定义 -/

/-- 绕端点 `t j` 从 `ω` 起按旋转走 `i` 步得到的邻点（`spoke 0 = ω`）。 -/
def spoke (i : ℕ) : V := (D.Γ.rot (D.t j))^[i] D.ω

/-- 劈开位置 `p` 合法：`1 ≤ p`，且 `spoke 1, …, spoke (p+1)` 都不是 `ω`。 -/
def SplitOK (p : ℕ) : Prop := 1 ≤ p ∧ ∀ i, 1 ≤ i → i ≤ p + 1 → D.spoke j i ≠ D.ω

/-- 第一份（`some (t j)`）的扇区：`spoke 1, …, spoke p`。 -/
def InA (p : ℕ) (x : V) : Prop := ∃ i, 1 ≤ i ∧ i ≤ p ∧ D.spoke j i = x

/-- 第二份（`none`）的扇区：`t j` 的其余盘内邻点。 -/
def InB (p : ℕ) (x : V) : Prop := D.Γ.adj (D.t j) x ∧ x ≠ D.ω ∧ ¬ D.InA j p x

/-- 投影：`none ↦ t j`。 -/
def splitProj : Option V → V
  | none => D.t j
  | some v => v

/-- 从邻点 `z` 看到的那一份 `t j`。 -/
noncomputable def splitSide (p : ℕ) (z : V) : Option V :=
  if D.InB j p z then none else some (D.t j)

/-- 新图的相邻关系。 -/
def splitAdj (p : ℕ) (x y : Option V) : Prop :=
  D.Γ.adj (D.splitProj j x) (D.splitProj j y) ∧
    (D.splitProj j x = D.t j → D.splitProj j y ≠ D.ω → x = D.splitSide j p (D.splitProj j y)) ∧
    (D.splitProj j y = D.t j → D.splitProj j x ≠ D.ω → y = D.splitSide j p (D.splitProj j x))

/-- 新图的旋转。 -/
noncomputable def splitRot (p : ℕ) : Option V → Option V → Option V
  | none, y => if D.splitProj j y = D.ω then some (D.spoke j (p + 1))
      else some (D.Γ.rot (D.t j) (D.splitProj j y))
  | some w, y =>
    if w = D.ω then (if y = some (D.t j) then none else some (D.Γ.rot D.ω (D.splitProj j y)))
    else if w = D.t j then
      (if D.splitProj j y = D.spoke j p then some D.ω else some (D.Γ.rot (D.t j) (D.splitProj j y)))
    else if D.Γ.rot w (D.splitProj j y) = D.t j then D.splitSide j p w
    else some (D.Γ.rot w (D.splitProj j y))

/-- 新端点 `i` 在原盘中的下标：`i ≤ j` 时为 `i`，否则为 `i - 1`。 -/
def splitIdx (i : Fin (n + 1)) : Fin n :=
  ⟨if i.val ≤ j.val then i.val else i.val - 1, by
    have := i.isLt; have := j.isLt; split_ifs <;> omega⟩

/-- 新端点。 -/
noncomputable def splitT (i : Fin (n + 1)) : Option V :=
  if i.val = j.val + 1 then none else some (D.t (splitIdx j i))

/-- 从 `w` 看到的 `z`：`z = t j` 时是 `w` 所在扇区的那一份，否则是 `some z`。 -/
noncomputable def splitLift (p : ℕ) (w z : V) : Option V :=
  if z = D.t j then D.splitSide j p w else some z

/-- 新图边集 `E'` 在原图上的投影：`ω t j` 取两条 `ω` 边的异或，其余取对应的那条边。 -/
def splitE (p : ℕ) (E' : Option V → Option V → Prop) (u v : V) : Prop :=
  if (u = D.t j ∧ v = D.ω) ∨ (u = D.ω ∧ v = D.t j) then
    ¬ (E' (some (D.t j)) (some D.ω) ↔ E' none (some D.ω))
  else E' (D.splitLift j p v u) (D.splitLift j p u v)

/-- 新图的两侧函数：新增的两个半边取 `s (spoke p) (t j)`，其余取投影上的值。 -/
noncomputable def splitS (p : ℕ) (s : V → V → Bool) (x y : Option V) : Bool :=
  if (x = some (D.t j) ∧ y = some D.ω) ∨ (x = some D.ω ∧ y = none) then s (D.spoke j p) (D.t j)
  else s (D.splitProj j x) (D.splitProj j y)

/-! ## 绕 `t j` 的邻点 -/

section spokes

variable {D j}

lemma sp_t_ne_ω : D.t j ≠ D.ω := by
  intro h
  have := D.t_adj j
  rw [h] at this
  exact D.Γ.adj_irrefl _ this

lemma sp_tk_ne_ω (k : Fin n) : D.t k ≠ D.ω := by
  intro h
  have := D.t_adj k
  rw [h] at this
  exact D.Γ.adj_irrefl _ this

lemma sp_adj_tω : D.Γ.adj (D.t j) D.ω := D.Γ.adj_symm (D.t_adj j)

lemma sp_ne_t_of_adj {v : V} (h : D.Γ.adj (D.t j) v) : v ≠ D.t j := (D.Γ.adj_ne h).symm

lemma spoke_zero : D.spoke j 0 = D.ω := rfl

lemma spoke_succ (i : ℕ) : D.spoke j (i + 1) = D.Γ.rot (D.t j) (D.spoke j i) :=
  Function.iterate_succ_apply' _ _ _

lemma spoke_adj (i : ℕ) : D.Γ.adj (D.t j) (D.spoke j i) := D.Γ.rot_iterate_adj sp_adj_tω i

lemma spoke_ne_t (i : ℕ) : D.spoke j i ≠ D.t j := sp_ne_t_of_adj (spoke_adj i)

lemma spoke_add (i k : ℕ) : (D.Γ.rot (D.t j))^[k] (D.spoke j i) = D.spoke j (i + k) := by
  unfold spoke; rw [← Function.iterate_add_apply, Nat.add_comm k i]

lemma spoke_period_ex : ∃ d, 0 < d ∧ D.spoke j d = D.ω := D.Γ.rot_period sp_adj_tω

end spokes

/-- `t j` 的度：绕 `t j` 的旋转回到 `ω` 的最小步数。 -/
noncomputable def spokeN : ℕ := Nat.find (spoke_period_ex (D := D) (j := j))

section spokes2

variable {D j}

lemma spokeN_pos : 0 < D.spokeN j := (Nat.find_spec (spoke_period_ex (D := D) (j := j))).1

lemma spoke_spokeN : D.spoke j (D.spokeN j) = D.ω :=
  (Nat.find_spec (spoke_period_ex (D := D) (j := j))).2

lemma spoke_ne_ω {i : ℕ} (h0 : 0 < i) (hi : i < D.spokeN j) : D.spoke j i ≠ D.ω :=
  fun h => Nat.find_min (spoke_period_ex (D := D) (j := j)) hi ⟨h0, h⟩

lemma spoke_mul_add (q r : ℕ) : D.spoke j (D.spokeN j * q + r) = D.spoke j r := by
  have hN : (D.Γ.rot (D.t j))^[D.spokeN j] D.ω = D.ω := spoke_spokeN
  show (D.Γ.rot (D.t j))^[D.spokeN j * q + r] D.ω = (D.Γ.rot (D.t j))^[r] D.ω
  rw [Nat.add_comm, Function.iterate_add_apply, Function.iterate_mul, Function.iterate_fixed hN]

lemma spoke_mod (i : ℕ) : D.spoke j (i % D.spokeN j) = D.spoke j i := by
  conv_rhs => rw [← Nat.div_add_mod i (D.spokeN j)]
  rw [spoke_mul_add]

lemma spoke_inj_lt {i k : ℕ} (hi : i < D.spokeN j) (hk : k < D.spokeN j)
    (h : D.spoke j i = D.spoke j k) : i = k := by
  wlog hik : i ≤ k generalizing i k
  · exact (this hk hi h.symm (by omega)).symm
  have h2 : (D.Γ.rot (D.t j))^[i] D.ω = (D.Γ.rot (D.t j))^[i] (D.spoke j (k - i)) := by
    rw [spoke_add, Nat.sub_add_cancel hik]; exact h
  have h3 := D.Γ.rot_iterate_inj sp_adj_tω (spoke_adj (k - i)) i h2
  by_contra hne
  exact spoke_ne_ω (D := D) (j := j) (i := k - i) (by omega) (by omega) h3.symm

lemma exists_spoke_lt {x : V} (hx : D.Γ.adj (D.t j) x) :
    ∃ i, i < D.spokeN j ∧ D.spoke j i = x := by
  obtain ⟨m, hm⟩ := D.Γ.rot_orbit sp_adj_tω hx
  exact ⟨m % D.spokeN j, Nat.mod_lt _ spokeN_pos, by rw [spoke_mod]; exact hm⟩

end spokes2

/-- 轨道覆盖：`f` 从 `o` 出发能到 `u`、`w`，且 `o` 有正周期，则 `u` 能到 `w`。 -/
lemma sp_orbit_cover {α : Type*} (f : α → α) (o : α) {N : ℕ} (hN0 : 0 < N) (hN : f^[N] o = o)
    {u w : α} (hu : ∃ i, f^[i] o = u) (hw : ∃ i, f^[i] o = w) : ∃ k, f^[k] u = w := by
  obtain ⟨i, rfl⟩ := hu
  obtain ⟨i', rfl⟩ := hw
  have hfix : f^[N * i] o = o := by rw [Function.iterate_mul, Function.iterate_fixed hN]
  have hle : i ≤ N * i := Nat.le_mul_of_pos_left i hN0
  refine ⟨N * i - i + i', ?_⟩
  rw [← Function.iterate_add_apply]
  generalize N * i = M at hfix hle ⊢
  rw [show M - i + i' + i = i' + M by omega, Function.iterate_add_apply, hfix]

/-! ## 两个扇区 -/

section sectors

variable {D j} {p : ℕ}

lemma inA_adj {x : V} (h : D.InA j p x) : D.Γ.adj (D.t j) x := by
  obtain ⟨i, -, -, rfl⟩ := h; exact spoke_adj i

lemma SplitOK.lt_N (hp : D.SplitOK j p) : p + 1 < D.spokeN j := by
  by_contra hc
  exact hp.2 (D.spokeN j) spokeN_pos (by omega) spoke_spokeN

lemma inA_ne_ω (hp : D.SplitOK j p) {x : V} (h : D.InA j p x) : x ≠ D.ω := by
  obtain ⟨i, hi1, hip, rfl⟩ := h; exact hp.2 i hi1 (by omega)

lemma spoke_inA {i : ℕ} (h1 : 1 ≤ i) (hi : i ≤ p) : D.InA j p (D.spoke j i) := ⟨i, h1, hi, rfl⟩

lemma not_inA_spoke (hp : D.SplitOK j p) {i : ℕ} (hi : p < i) (hiN : i < D.spokeN j) :
    ¬ D.InA j p (D.spoke j i) := by
  rintro ⟨k, hk1, hkp, hk⟩
  have := spoke_inj_lt (D := D) (j := j) (by have := hp.lt_N; omega) hiN hk
  omega

lemma spoke_inB (hp : D.SplitOK j p) {i : ℕ} (hi : p < i) (hiN : i < D.spokeN j) :
    D.InB j p (D.spoke j i) :=
  ⟨spoke_adj i, spoke_ne_ω (by omega) hiN, not_inA_spoke hp hi hiN⟩

lemma spoke_succ_inB (hp : D.SplitOK j p) : D.InB j p (D.spoke j (p + 1)) :=
  spoke_inB hp (by omega) hp.lt_N

lemma inB_spoke (hp : D.SplitOK j p) {x : V} (h : D.InB j p x) :
    ∃ i, p < i ∧ i < D.spokeN j ∧ D.spoke j i = x := by
  obtain ⟨hadj, hω, hA⟩ := h
  obtain ⟨i, hiN, rfl⟩ := exists_spoke_lt hadj
  refine ⟨i, ?_, hiN, rfl⟩
  by_contra hle
  rcases Nat.eq_zero_or_pos i with h0 | h0
  · exact hω (by rw [h0]; rfl)
  · exact hA ⟨i, h0, by omega, rfl⟩

lemma inA_or_inB {x : V} (hx : D.Γ.adj (D.t j) x) (hxω : x ≠ D.ω) :
    D.InA j p x ∨ D.InB j p x := by
  by_cases h : D.InA j p x
  · exact Or.inl h
  · exact Or.inr ⟨hx, hxω, h⟩

lemma not_inB_of_inA {x : V} (h : D.InA j p x) : ¬ D.InB j p x := fun hB => hB.2.2 h

/-- 在 `t j` 处，`ω` 与第一份扇区中 `spoke p` 以外的点，旋转后都不是 `ω`。 -/
lemma rot_t_ne_ω_of_A (hp : D.SplitOK j p) {v : V} (hv : v = D.ω ∨ D.InA j p v)
    (hvp : v ≠ D.spoke j p) : D.Γ.rot (D.t j) v ≠ D.ω := by
  intro hr
  rcases hv with rfl | ⟨i, hi1, hip, rfl⟩
  · exact hp.2 1 le_rfl (by omega) hr
  · have hip' : i < p := lt_of_le_of_ne hip (fun e => hvp (by rw [e]))
    rw [← spoke_succ] at hr
    exact hp.2 (i + 1) (by omega) (by omega) hr

/-- **劈开位置的存在**：`t j` 的两个不同的盘内邻点 `a`、`b`，可取 `p` 使二者分在两份。 -/
theorem exists_splitOK {a b : V} (ha : D.Γ.adj (D.t j) a) (hb : D.Γ.adj (D.t j) b)
    (haω : a ≠ D.ω) (hbω : b ≠ D.ω) (hab : a ≠ b) :
    ∃ p, D.SplitOK j p ∧ ((D.InA j p a ∧ D.InB j p b) ∨ (D.InA j p b ∧ D.InB j p a)) := by
  obtain ⟨ia, hia, rfl⟩ := exists_spoke_lt ha
  obtain ⟨ib, hib, rfl⟩ := exists_spoke_lt hb
  have hia0 : 0 < ia := Nat.pos_of_ne_zero (fun h => haω (by rw [h]; rfl))
  have hib0 : 0 < ib := Nat.pos_of_ne_zero (fun h => hbω (by rw [h]; rfl))
  have hne : ia ≠ ib := fun h => hab (by rw [h])
  have key : ∀ x y, 0 < x → x < y → y < D.spokeN j →
      D.SplitOK j x ∧ D.InA j x (D.spoke j x) ∧ D.InB j x (D.spoke j y) := by
    intro x y hx hxy hy
    have hok : D.SplitOK j x := ⟨hx, fun i hi1 hi2 => spoke_ne_ω (by omega) (by omega)⟩
    exact ⟨hok, ⟨x, hx, le_rfl, rfl⟩, spoke_inB hok hxy hy⟩
  rcases lt_or_gt_of_ne hne with h | h
  · obtain ⟨h1, h2, h3⟩ := key ia ib hia0 h hib
    exact ⟨ia, h1, Or.inl ⟨h2, h3⟩⟩
  · obtain ⟨h1, h2, h3⟩ := key ib ia hib0 h hia
    exact ⟨ib, h1, Or.inr ⟨h2, h3⟩⟩

end sectors

/-! ## 投影、相邻 -/

section adj

variable {D j} {p : ℕ}

@[simp] lemma splitProj_none : D.splitProj j none = D.t j := rfl
@[simp] lemma splitProj_some (v : V) : D.splitProj j (some v) = v := rfl

lemma splitProj_eq_t_iff {x : Option V} :
    D.splitProj j x = D.t j ↔ x = none ∨ x = some (D.t j) := by
  cases x with
  | none => simp
  | some v => simp

lemma splitProj_eq_some {x : Option V} {v : V} (h : D.splitProj j x = v) (hv : v ≠ D.t j) :
    x = some v := by
  cases x with
  | none => exact absurd h.symm hv
  | some w => exact congrArg some h

lemma splitProj_eq_ω {x : Option V} (h : D.splitProj j x = D.ω) : x = some D.ω :=
  splitProj_eq_some h sp_t_ne_ω.symm

lemma splitProj_side (z : V) : D.splitProj j (D.splitSide j p z) = D.t j := by
  unfold splitSide; split_ifs <;> rfl

lemma splitSide_of_inB {z : V} (h : D.InB j p z) : D.splitSide j p z = none := if_pos h

lemma splitSide_of_not_inB {z : V} (h : ¬ D.InB j p z) : D.splitSide j p z = some (D.t j) :=
  if_neg h

lemma splitProj_lift (w z : V) : D.splitProj j (D.splitLift j p w z) = z := by
  unfold splitLift; split_ifs with h
  · rw [splitProj_side, h]
  · rfl

lemma splitLift_of_ne {w z : V} (h : z ≠ D.t j) : D.splitLift j p w z = some z := if_neg h

lemma splitLift_t (w : V) : D.splitLift j p w (D.t j) = D.splitSide j p w := if_pos rfl

lemma splitAdj_symm {x y : Option V} (h : D.splitAdj j p x y) : D.splitAdj j p y x :=
  ⟨D.Γ.adj_symm h.1, h.2.2, h.2.1⟩

lemma splitAdj_proj {x y : Option V} (h : D.splitAdj j p x y) :
    D.Γ.adj (D.splitProj j x) (D.splitProj j y) := h.1

lemma splitAdj_irrefl (x : Option V) : ¬ D.splitAdj j p x x := fun h => D.Γ.adj_irrefl _ h.1

lemma splitAdj_some_some {u v : V} (hu : u ≠ D.t j) (hv : v ≠ D.t j) :
    D.splitAdj j p (some u) (some v) ↔ D.Γ.adj u v :=
  ⟨fun h => h.1, fun h => ⟨h, fun e => absurd e hu, fun e => absurd e hv⟩⟩

lemma splitAdj_A_iff (hp : D.SplitOK j p) (v : V) :
    D.splitAdj j p (some (D.t j)) (some v) ↔ v = D.ω ∨ D.InA j p v := by
  constructor
  · rintro ⟨h1, h2, -⟩
    by_cases hv : v = D.ω
    · exact Or.inl hv
    · right
      have h2' : some (D.t j) = D.splitSide j p v := h2 rfl hv
      by_contra hA
      have hB : D.InB j p v := ⟨h1, hv, hA⟩
      rw [splitSide_of_inB hB] at h2'
      cases h2'
  · rintro (rfl | hA)
    · exact ⟨sp_adj_tω, fun _ h => absurd rfl h, fun e => absurd e.symm sp_t_ne_ω⟩
    · exact ⟨inA_adj hA, fun _ _ => (splitSide_of_not_inB (not_inB_of_inA hA)).symm,
        fun e => absurd e (sp_ne_t_of_adj (inA_adj hA))⟩

lemma splitAdj_B_iff (v : V) :
    D.splitAdj j p none (some v) ↔ v = D.ω ∨ D.InB j p v := by
  constructor
  · rintro ⟨h1, h2, -⟩
    by_cases hv : v = D.ω
    · exact Or.inl hv
    · right
      have h2' : none = D.splitSide j p v := h2 rfl hv
      by_contra hB
      rw [splitSide_of_not_inB hB] at h2'
      cases h2'
  · rintro (rfl | hB)
    · exact ⟨sp_adj_tω, fun _ h => absurd rfl h, fun e => absurd e.symm sp_t_ne_ω⟩
    · exact ⟨hB.1, fun _ _ => (splitSide_of_inB hB).symm,
        fun e => absurd e (sp_ne_t_of_adj hB.1)⟩

lemma splitAdj_A_none : ¬ D.splitAdj j p (some (D.t j)) none := fun h => D.Γ.adj_irrefl _ h.1

lemma splitAdj_none_A : ¬ D.splitAdj j p none (some (D.t j)) := fun h => D.Γ.adj_irrefl _ h.1

lemma splitAdj_none_none : ¬ D.splitAdj j p none none := fun h => D.Γ.adj_irrefl _ h.1

lemma splitAdj_ω_iff (y : Option V) :
    D.splitAdj j p (some D.ω) y ↔ D.Γ.adj D.ω (D.splitProj j y) :=
  ⟨fun h => h.1, fun h => ⟨h, fun e => absurd e.symm sp_t_ne_ω, fun _ h' => absurd rfl h'⟩⟩

lemma splitAdj_gen_iff {w : V} (hw : w ≠ D.ω) (hwt : w ≠ D.t j) (y : Option V) :
    D.splitAdj j p (some w) y ↔
      D.Γ.adj w (D.splitProj j y) ∧ y = D.splitLift j p w (D.splitProj j y) := by
  constructor
  · rintro ⟨h1, -, h3⟩
    refine ⟨h1, ?_⟩
    unfold splitLift
    split_ifs with hy
    · exact h3 hy hw
    · exact splitProj_eq_some rfl hy
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun e => absurd e hwt, fun e _ => h2.trans ?_⟩
    unfold splitLift
    rw [if_pos e]
    rfl

/-- 相邻时（不是 `t j`–`ω` 的边），`x` 就是从 `y` 的投影看到的 `x` 的投影。 -/
lemma splitLift_proj {x y : Option V} (h : D.splitAdj j p x y)
    (hω : D.splitProj j x = D.t j → D.splitProj j y ≠ D.ω) :
    D.splitLift j p (D.splitProj j y) (D.splitProj j x) = x := by
  unfold splitLift
  split_ifs with hx
  · exact (h.2.1 hx (hω hx)).symm
  · exact (splitProj_eq_some rfl hx).symm

end adj

/-! ## 旋转 -/

section rot

variable {D j} {p : ℕ}

lemma splitRot_none (y : Option V) : D.splitRot j p none y =
    if D.splitProj j y = D.ω then some (D.spoke j (p + 1))
    else some (D.Γ.rot (D.t j) (D.splitProj j y)) := rfl

lemma splitRot_ω (y : Option V) : D.splitRot j p (some D.ω) y =
    if y = some (D.t j) then none else some (D.Γ.rot D.ω (D.splitProj j y)) := by
  show (if D.ω = D.ω then _ else _) = _
  rw [if_pos rfl]

lemma splitRot_A (y : Option V) : D.splitRot j p (some (D.t j)) y =
    if D.splitProj j y = D.spoke j p then some D.ω
    else some (D.Γ.rot (D.t j) (D.splitProj j y)) := by
  show (if D.t j = D.ω then _ else if D.t j = D.t j then _ else _) = _
  rw [if_neg sp_t_ne_ω, if_pos rfl]

lemma splitRot_gen {w : V} (hw : w ≠ D.ω) (hwt : w ≠ D.t j) (y : Option V) :
    D.splitRot j p (some w) y = D.splitLift j p w (D.Γ.rot w (D.splitProj j y)) := by
  show (if w = D.ω then _ else if w = D.t j then _ else _) = _
  rw [if_neg hw, if_neg hwt]
  rfl

lemma splitRot_gen_iter {w : V} (hw : w ≠ D.ω) (hwt : w ≠ D.t j) (z : V) (k : ℕ) :
    (D.splitRot j p (some w))^[k] (D.splitLift j p w z) =
      D.splitLift j p w ((D.Γ.rot w)^[k] z) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, splitRot_gen hw hwt, splitProj_lift,
      Function.iterate_succ_apply']

lemma splitRot_A_eq_ω (hp : D.SplitOK j p) {x : Option V}
    (h : D.splitAdj j p (some (D.t j)) x)
    (e : D.splitRot j p (some (D.t j)) x = some D.ω) : D.splitProj j x = D.spoke j p := by
  rw [splitRot_A] at e
  split_ifs at e with hx
  · exact hx
  · exfalso
    rcases x with _ | v
    · exact splitAdj_A_none h
    · exact rot_t_ne_ω_of_A hp ((splitAdj_A_iff hp v).1 h) hx (Option.some_injective _ e)

lemma splitRot_ω_eq_none {x : Option V} (e : D.splitRot j p (some D.ω) x = none) :
    x = some (D.t j) := by
  rw [splitRot_ω] at e
  split_ifs at e with hx
  exact hx

lemma splitRot_adj (hp : D.SplitOK j p) {x y : Option V} (h : D.splitAdj j p x y) :
    D.splitAdj j p x (D.splitRot j p x y) := by
  rcases x with _ | w
  · rcases y with _ | v
    · exact absurd h splitAdj_none_none
    · rw [splitAdj_B_iff] at h
      rw [splitRot_none, splitProj_some]
      split_ifs with hv
      · exact (splitAdj_B_iff _).2 (Or.inr (spoke_succ_inB hp))
      · rcases h with h | hB
        · exact absurd h hv
        · obtain ⟨i, hpi, hiN, rfl⟩ := inB_spoke hp hB
          rw [← spoke_succ, splitAdj_B_iff]
          by_cases hN : i + 1 = D.spokeN j
          · left; rw [hN]; exact spoke_spokeN
          · right; exact spoke_inB hp (by omega) (by omega)
  · by_cases hw : w = D.ω
    · subst hw
      rw [splitAdj_ω_iff] at h ⊢
      rw [splitRot_ω]
      split_ifs with hy
      · exact D.t_adj j
      · exact D.Γ.rot_adj h
    · by_cases hwt : w = D.t j
      · subst hwt
        rcases y with _ | v
        · exact absurd h splitAdj_A_none
        · rw [splitAdj_A_iff hp] at h
          rw [splitRot_A, splitProj_some]
          split_ifs with hvp
          · exact (splitAdj_A_iff hp _).2 (Or.inl rfl)
          · rw [splitAdj_A_iff hp]
            right
            rcases h with rfl | ⟨i, hi1, hip, rfl⟩
            · exact ⟨1, le_rfl, hp.1, rfl⟩
            · have hip' : i < p := lt_of_le_of_ne hip (fun e => hvp (by rw [e]))
              exact ⟨i + 1, by omega, by omega, spoke_succ i⟩
      · rw [splitAdj_gen_iff hw hwt] at h ⊢
        rw [splitRot_gen hw hwt, splitProj_lift]
        exact ⟨D.Γ.rot_adj h.1, rfl⟩

lemma splitRot_inj (hp : D.SplitOK j p) {x y y' : Option V} (h : D.splitAdj j p x y)
    (h' : D.splitAdj j p x y') (e : D.splitRot j p x y = D.splitRot j p x y') : y = y' := by
  rcases x with _ | w
  · rcases y with _ | v
    · exact absurd h splitAdj_none_none
    rcases y' with _ | v'
    · exact absurd h' splitAdj_none_none
    rw [splitAdj_B_iff] at h h'
    rw [splitRot_none, splitRot_none, splitProj_some, splitProj_some] at e
    have key : ∀ {v' : V}, D.InB j p v' →
        some (D.spoke j (p + 1)) = some (D.Γ.rot (D.t j) v') → False := by
      intro v' hB' e
      have e' := Option.some_injective _ e
      rw [spoke_succ] at e'
      have := D.Γ.rot_inj (spoke_adj p) hB'.1 e'
      exact not_inB_of_inA (spoke_inA hp.1 le_rfl) (by rw [this]; exact hB')
    by_cases hv : v = D.ω <;> by_cases hv' : v' = D.ω
    · rw [hv, hv']
    · rw [if_pos hv, if_neg hv'] at e
      exact (key (h'.resolve_left hv') e).elim
    · rw [if_neg hv, if_pos hv'] at e
      exact (key (h.resolve_left hv) e.symm).elim
    · rw [if_neg hv, if_neg hv'] at e
      rw [D.Γ.rot_inj (h.resolve_left hv).1 (h'.resolve_left hv').1 (Option.some_injective _ e)]
  · by_cases hw : w = D.ω
    · subst hw
      rw [splitAdj_ω_iff] at h h'
      rw [splitRot_ω, splitRot_ω] at e
      by_cases hy : y = some (D.t j) <;> by_cases hy' : y' = some (D.t j)
      · rw [hy, hy']
      · rw [if_pos hy, if_neg hy'] at e; cases e
      · rw [if_neg hy, if_pos hy'] at e; cases e
      · rw [if_neg hy, if_neg hy'] at e
        have h2 := D.Γ.rot_inj h h' (Option.some_injective _ e)
        rcases y with _ | v <;> rcases y' with _ | v'
        · rfl
        · simp only [splitProj_none, splitProj_some] at h2
          subst h2
          exact absurd rfl hy'
        · simp only [splitProj_none, splitProj_some] at h2
          subst h2
          exact absurd rfl hy
        · simp only [splitProj_some] at h2
          rw [h2]
    · by_cases hwt : w = D.t j
      · subst hwt
        rcases y with _ | v
        · exact absurd h splitAdj_A_none
        rcases y' with _ | v'
        · exact absurd h' splitAdj_A_none
        have ha : D.Γ.adj (D.t j) v := h.1
        have ha' : D.Γ.adj (D.t j) v' := h'.1
        rw [splitAdj_A_iff hp] at h h'
        rw [splitRot_A, splitRot_A, splitProj_some, splitProj_some] at e
        by_cases hv : v = D.spoke j p <;> by_cases hv' : v' = D.spoke j p
        · rw [hv, hv']
        · rw [if_pos hv, if_neg hv'] at e
          exact (rot_t_ne_ω_of_A hp h' hv' (Option.some_injective _ e).symm).elim
        · rw [if_neg hv, if_pos hv'] at e
          exact (rot_t_ne_ω_of_A hp h hv (Option.some_injective _ e)).elim
        · rw [if_neg hv, if_neg hv'] at e
          rw [D.Γ.rot_inj ha ha' (Option.some_injective _ e)]
      · rw [splitAdj_gen_iff hw hwt] at h h'
        rw [splitRot_gen hw hwt, splitRot_gen hw hwt] at e
        have e2 := congrArg (D.splitProj j) e
        rw [splitProj_lift, splitProj_lift] at e2
        have e3 := D.Γ.rot_inj h.1 h'.1 e2
        rw [h.2, h'.2, e3]

/-- 除三个例外的角外，新旋转在投影下就是旧旋转。 -/
lemma splitRot_proj {x y : Option V}
    (h1 : ¬ (y = some (D.t j) ∧ D.splitProj j x = D.spoke j p))
    (h2 : ¬ (y = some D.ω ∧ x = some (D.t j))) (h3 : ¬ (y = none ∧ x = some D.ω)) :
    D.splitProj j (D.splitRot j p y x) = D.Γ.rot (D.splitProj j y) (D.splitProj j x) := by
  rcases y with _ | w
  · rw [splitRot_none]
    split_ifs with hx
    · exact absurd ⟨rfl, splitProj_eq_ω hx⟩ h3
    · rfl
  · by_cases hw : w = D.ω
    · subst hw
      rw [splitRot_ω]
      split_ifs with hx
      · exact absurd ⟨rfl, hx⟩ h2
      · rfl
    · by_cases hwt : w = D.t j
      · subst hwt
        rw [splitRot_A]
        split_ifs with hx
        · exact absurd ⟨rfl, hx⟩ h1
        · rfl
      · rw [splitRot_gen hw hwt, splitProj_lift]
        rfl

end rot

/-! ## 新端点 -/

section ends

variable {D j} {p : ℕ}

lemma sp_val_finRotate {m : ℕ} (x : Fin m) :
    (finRotate m x).val = if x.val + 1 = m then 0 else x.val + 1 := by
  rcases m with _ | m
  · exact x.elim0
  · rw [coe_finRotate]
    by_cases h : x = Fin.last m
    · subst h; simp
    · have h1 : x.val ≠ m := fun e => h (Fin.ext (by simpa using e))
      rw [if_neg h, if_neg (by omega)]

lemma splitIdx_val (i : Fin (n + 1)) :
    (splitIdx j i).val = if i.val ≤ j.val then i.val else i.val - 1 := rfl

lemma splitIdx_castSucc : splitIdx j (Fin.castSucc j) = j := Fin.ext (by simp [splitIdx_val])

lemma splitIdx_succ : splitIdx j j.succ = j := Fin.ext (by simp [splitIdx_val])

lemma castSucc_ne_succ_sp : Fin.castSucc j ≠ j.succ := fun e => by
  have := congrArg Fin.val e
  simp at this

lemma splitT_succ : D.splitT j j.succ = none := if_pos (Fin.val_succ j)

lemma splitT_of_ne {i : Fin (n + 1)} (h : i ≠ j.succ) :
    D.splitT j i = some (D.t (splitIdx j i)) :=
  if_neg (fun e => h (Fin.ext (by rw [Fin.val_succ]; exact e)))

lemma splitT_castSucc : D.splitT j (Fin.castSucc j) = some (D.t j) := by
  rw [splitT_of_ne castSucc_ne_succ_sp, splitIdx_castSucc]

lemma splitT_proj (i : Fin (n + 1)) : D.splitProj j (D.splitT j i) = D.t (splitIdx j i) := by
  by_cases h : i = j.succ
  · subst h; rw [splitT_succ, splitIdx_succ]; rfl
  · rw [splitT_of_ne h]; rfl

lemma splitT_ne_ω (i : Fin (n + 1)) : D.splitT j i ≠ some D.ω := fun e =>
  sp_tk_ne_ω (splitIdx j i) (by rw [← splitT_proj, e]; rfl)

lemma splitT_inj : Function.Injective (D.splitT j) := by
  intro i k h
  by_cases hi : i = j.succ <;> by_cases hk : k = j.succ
  · rw [hi, hk]
  · rw [hi, splitT_succ, splitT_of_ne hk] at h; cases h
  · rw [hk, splitT_succ, splitT_of_ne hi] at h; cases h
  · rw [splitT_of_ne hi, splitT_of_ne hk] at h
    have h2 := congrArg Fin.val (D.t_inj (Option.some_injective _ h))
    rw [splitIdx_val, splitIdx_val] at h2
    have hi' : i.val ≠ j.val + 1 := fun e => hi (Fin.ext (by rw [Fin.val_succ]; exact e))
    have hk' : k.val ≠ j.val + 1 := fun e => hk (Fin.ext (by rw [Fin.val_succ]; exact e))
    apply Fin.ext
    split_ifs at h2 <;> omega

lemma splitRot_ω_splitT (i : Fin (n + 1)) :
    D.splitRot j p (some D.ω) (D.splitT j i) = D.splitT j (finRotate (n + 1) i) := by
  rw [splitRot_ω]
  by_cases hi : i = Fin.castSucc j
  · subst hi
    rw [if_pos splitT_castSucc]
    have : finRotate (n + 1) (Fin.castSucc j) = j.succ := by
      apply Fin.ext
      rw [sp_val_finRotate, Fin.coe_castSucc, Fin.val_succ, if_neg (by have := j.isLt; omega)]
    rw [this, splitT_succ]
  · rw [if_neg (fun e => hi (splitT_inj (e.trans splitT_castSucc.symm)))]
    rw [splitT_proj, D.t_rot]
    have hi' : i.val ≠ j.val := fun e => hi (Fin.ext e)
    have := i.isLt
    have := j.isLt
    have hne : finRotate (n + 1) i ≠ j.succ := by
      intro e
      have := congrArg Fin.val e
      rw [sp_val_finRotate, Fin.val_succ] at this
      split_ifs at this <;> omega
    rw [splitT_of_ne hne]
    have hidx : splitIdx j (finRotate (n + 1) i) = finRotate n (splitIdx j i) := by
      apply Fin.ext
      have e1 := sp_val_finRotate i
      have e3 := sp_val_finRotate (splitIdx j i)
      have e2 := splitIdx_val (j := j) i
      have e4 := splitIdx_val (j := j) (finRotate (n + 1) i)
      rw [e4, e3]
      split_ifs at e1 e2 <;> split_ifs <;> omega
    rw [hidx]

lemma splitT_all {y : Option V} (h : D.Γ.adj D.ω (D.splitProj j y)) :
    ∃ i, D.splitT j i = y := by
  rcases y with _ | v
  · exact ⟨j.succ, splitT_succ⟩
  · obtain ⟨k, hk⟩ := D.t_all v h
    by_cases hkj : k = j
    · subst hkj; exact ⟨Fin.castSucc k, by rw [splitT_castSucc, hk]⟩
    · have hk' : k.val ≠ j.val := fun e => hkj (Fin.ext e)
      have := k.isLt
      by_cases hlt : k.val < j.val
      · have hne : (⟨k.val, by omega⟩ : Fin (n + 1)) ≠ j.succ := fun e => by
          have := congrArg Fin.val e; rw [Fin.val_succ] at this; simp at this; omega
        have hidx : splitIdx j ⟨k.val, by omega⟩ = k := by
          apply Fin.ext
          show (if k.val ≤ j.val then k.val else k.val - 1) = k.val
          rw [if_pos (by omega)]
        exact ⟨⟨k.val, by omega⟩, by rw [splitT_of_ne hne, hidx, hk]⟩
      · have hne : (⟨k.val + 1, by omega⟩ : Fin (n + 1)) ≠ j.succ := fun e => by
          have := congrArg Fin.val e; rw [Fin.val_succ] at this; simp at this; omega
        have hidx : splitIdx j ⟨k.val + 1, by omega⟩ = k := by
          apply Fin.ext
          show (if k.val + 1 ≤ j.val then k.val + 1 else k.val + 1 - 1) = k.val
          rw [if_neg (by omega)]
          omega
        exact ⟨⟨k.val + 1, by omega⟩, by rw [splitT_of_ne hne, hidx, hk]⟩

lemma splitT_adj (i : Fin (n + 1)) : D.splitAdj j p (some D.ω) (D.splitT j i) := by
  rw [splitAdj_ω_iff, splitT_proj]; exact D.t_adj _

end ends

/-! ## 轨道 -/

section orbit

variable {D j} {p : ℕ}

lemma splitRot_ω_iter (k : ℕ) (hk : k < n + 1) :
    (D.splitRot j p (some D.ω))^[k] (D.splitT j ⟨0, by omega⟩) = D.splitT j ⟨k, hk⟩ := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih (by omega), splitRot_ω_splitT]
    congr 1
    apply Fin.ext
    rw [sp_val_finRotate, if_neg (by simp; omega)]

lemma splitRot_A_iter (hp : D.SplitOK j p) (i : ℕ) (hi : i ≤ p) :
    (D.splitRot j p (some (D.t j)))^[i] (some D.ω) = some (D.spoke j i) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply', ih (by omega), splitRot_A, splitProj_some,
      if_neg (fun e => by
        have := spoke_inj_lt (D := D) (j := j) (by have := hp.lt_N; omega)
          (by have := hp.lt_N; omega) e
        omega), spoke_succ]

lemma splitRot_B_iter (hp : D.SplitOK j p) (k : ℕ) (hk : p + k + 1 ≤ D.spokeN j) :
    (D.splitRot j p none)^[k + 1] (some D.ω) = some (D.spoke j (p + k + 1)) := by
  induction k with
  | zero =>
    simp only [Nat.add_zero]
    show D.splitRot j p none (some D.ω) = _
    rw [splitRot_none, splitProj_some, if_pos rfl]
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih (by omega), splitRot_none, splitProj_some,
      if_neg (spoke_ne_ω (by omega) (by omega)), ← spoke_succ,
      show p + (k + 1) + 1 = p + k + 1 + 1 by omega]

lemma splitRot_orbit (hp : D.SplitOK j p) {x y y' : Option V} (h : D.splitAdj j p x y)
    (h' : D.splitAdj j p x y') : ∃ k, (D.splitRot j p x)^[k] y = y' := by
  have hN := hp.lt_N
  rcases x with _ | w
  · -- 第二份
    have hper : (D.splitRot j p none)^[D.spokeN j - p] (some D.ω) = some D.ω := by
      have := splitRot_B_iter (D := D) (j := j) hp (D.spokeN j - p - 1) (by omega)
      rw [show D.spokeN j - p - 1 + 1 = D.spokeN j - p by omega,
        show p + (D.spokeN j - p - 1) + 1 = D.spokeN j by omega, spoke_spokeN] at this
      exact this
    have cover : ∀ {y}, D.splitAdj j p none y →
        ∃ i, (D.splitRot j p none)^[i] (some D.ω) = y := by
      intro y hy
      rcases y with _ | v
      · exact absurd hy splitAdj_none_none
      rcases (splitAdj_B_iff v).1 hy with rfl | hB
      · exact ⟨0, rfl⟩
      · obtain ⟨i, hpi, hiN, rfl⟩ := inB_spoke hp hB
        refine ⟨i - p - 1 + 1, ?_⟩
        rw [splitRot_B_iter hp _ (by omega), show p + (i - p - 1) + 1 = i by omega]
    exact sp_orbit_cover _ _ (by omega) hper (cover h) (cover h')
  · by_cases hw : w = D.ω
    · subst hw
      have hper : (D.splitRot j p (some D.ω))^[n + 1] (D.splitT j ⟨0, by omega⟩) =
          D.splitT j ⟨0, by omega⟩ := by
        rw [Function.iterate_succ_apply', splitRot_ω_iter n (by omega), splitRot_ω_splitT]
        congr 1
        apply Fin.ext
        rw [sp_val_finRotate, if_pos rfl]
      have cover : ∀ {y}, D.splitAdj j p (some D.ω) y →
          ∃ i, (D.splitRot j p (some D.ω))^[i] (D.splitT j ⟨0, by omega⟩) = y := by
        intro y hy
        obtain ⟨i, rfl⟩ := splitT_all ((splitAdj_ω_iff y).1 hy)
        exact ⟨i.val, by rw [splitRot_ω_iter i.val i.isLt]⟩
      exact sp_orbit_cover _ _ (by omega) hper (cover h) (cover h')
    · by_cases hwt : w = D.t j
      · subst hwt
        have hper : (D.splitRot j p (some (D.t j)))^[p + 1] (some D.ω) = some D.ω := by
          rw [Function.iterate_succ_apply', splitRot_A_iter hp p le_rfl, splitRot_A,
            splitProj_some, if_pos rfl]
        have cover : ∀ {y}, D.splitAdj j p (some (D.t j)) y →
            ∃ i, (D.splitRot j p (some (D.t j)))^[i] (some D.ω) = y := by
          intro y hy
          rcases y with _ | v
          · exact absurd hy splitAdj_A_none
          rcases (splitAdj_A_iff hp v).1 hy with rfl | ⟨i, hi1, hip, rfl⟩
          · exact ⟨0, rfl⟩
          · exact ⟨i, splitRot_A_iter hp i hip⟩
        exact sp_orbit_cover _ _ (by omega) hper (cover h) (cover h')
      · rw [splitAdj_gen_iff hw hwt] at h h'
        obtain ⟨k, hk⟩ := D.Γ.rot_orbit h.1 h'.1
        refine ⟨k, ?_⟩
        rw [h.2, splitRot_gen_iter hw hwt, hk, ← h'.2]

end orbit

/-! ## Jordan 性质 -/

lemma sp_sum_corr {α : Type*} (s : Finset α) (c : α) (hc : c ∈ s) (f g : α → ℕ) (k l : ℕ)
    (hcfg : f c + k = g c + l) (h : ∀ x ∈ s, x ≠ c → f x = g x) :
    (∑ x ∈ s, f x) + k = (∑ x ∈ s, g x) + l := by
  have hs : ∑ x ∈ s.erase c, f x = ∑ x ∈ s.erase c, g x :=
    Finset.sum_congr rfl
      (fun x hx => h x (Finset.mem_of_mem_erase hx) (Finset.ne_of_mem_erase hx))
  rw [← Finset.add_sum_erase s f hc, ← Finset.add_sum_erase s g hc, hs]
  omega

lemma sp_card_insertNone {W : Type*} (s : Finset W) (F : Option W → Prop) :
    ((Finset.insertNone s).filter F).card =
      (if F none then 1 else 0) + ∑ v ∈ s, (if F (some v) then 1 else 0) := by
  rw [Finset.card_filter, Finset.sum_insertNone]

lemma sp_ite_iff {P Q : Prop} {iP : Decidable P} [iQ : Decidable Q] (h : P ↔ Q) :
    (@ite ℕ P iP 1 0) = (@ite ℕ Q iQ 1 0) := by
  by_cases hQ : Q
  · rw [if_pos (h.2 hQ), if_pos hQ]
  · rw [if_neg (fun hP => hQ (h.1 hP)), if_neg hQ]

lemma sp_bool_aux {x y z : Bool} {a b : Prop} (h1 : x ≠ y ↔ ¬ (a ↔ b)) (h2 : z ≠ y ↔ a) :
    x ≠ z ↔ b := by
  revert h1 h2
  cases x <;> cases y <;> cases z <;> simp <;> tauto

lemma sp_bool_flip {x y z : Bool} (h : x ≠ y) : (x = z ↔ ¬ (y = z)) := by
  revert h
  cases x <;> cases y <;> cases z <;> simp

section jordan

variable {D j} {p : ℕ}

lemma splitE_tω (E' : Option V → Option V → Prop) :
    D.splitE j p E' (D.t j) D.ω ↔ ¬ (E' (some (D.t j)) (some D.ω) ↔ E' none (some D.ω)) := by
  unfold splitE; rw [if_pos (Or.inl ⟨rfl, rfl⟩)]

lemma splitE_ωt (E' : Option V → Option V → Prop) :
    D.splitE j p E' D.ω (D.t j) ↔ ¬ (E' (some (D.t j)) (some D.ω) ↔ E' none (some D.ω)) := by
  unfold splitE; rw [if_pos (Or.inr ⟨rfl, rfl⟩)]

lemma splitE_of (E' : Option V → Option V → Prop) {u v : V}
    (h : ¬ ((u = D.t j ∧ v = D.ω) ∨ (u = D.ω ∧ v = D.t j))) :
    D.splitE j p E' u v ↔ E' (D.splitLift j p v u) (D.splitLift j p u v) := by
  unfold splitE; rw [if_neg h]

lemma splitE_symm (E' : Option V → Option V → Prop) (hEs : ∀ {u v}, E' u v → E' v u) {u v : V}
    (h : D.splitE j p E' u v) : D.splitE j p E' v u := by
  by_cases hc : (u = D.t j ∧ v = D.ω) ∨ (u = D.ω ∧ v = D.t j)
  · rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact (splitE_ωt E').2 ((splitE_tω E').1 h)
    · exact (splitE_tω E').2 ((splitE_ωt E').1 h)
  · have hc' : ¬ ((v = D.t j ∧ u = D.ω) ∨ (v = D.ω ∧ u = D.t j)) := by tauto
    exact (splitE_of E' hc').2 (hEs ((splitE_of E' hc).1 h))

lemma splitE_adj (E' : Option V → Option V → Prop)
    (hEa : ∀ {u v}, E' u v → D.splitAdj j p u v) {u v : V} (h : D.splitE j p E' u v) :
    D.Γ.adj u v := by
  by_cases hc : (u = D.t j ∧ v = D.ω) ∨ (u = D.ω ∧ v = D.t j)
  · rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact sp_adj_tω
    · exact D.t_adj j
  · have := (hEa ((splitE_of E' hc).1 h)).1
    rwa [splitProj_lift, splitProj_lift] at this

lemma splitE_proj (E' : Option V → Option V → Prop) {x y : Option V} (hxy : D.splitAdj j p x y)
    (hn : ¬ ((D.splitProj j x = D.t j ∧ D.splitProj j y = D.ω) ∨
      (D.splitProj j x = D.ω ∧ D.splitProj j y = D.t j))) :
    D.splitE j p E' (D.splitProj j x) (D.splitProj j y) ↔ E' x y := by
  rw [splitE_of E' hn, splitLift_proj hxy (fun hx hy => hn (Or.inl ⟨hx, hy⟩)),
    splitLift_proj (splitAdj_symm hxy) (fun hy hx => hn (Or.inr ⟨hx, hy⟩))]

lemma splitE_even (hp : D.SplitOK j p) (E' : Option V → Option V → Prop)
    (hEs : ∀ {u v}, E' u v → E' v u) (hEa : ∀ {u v}, E' u v → D.splitAdj j p u v)
    (hEv : ∀ v, Even ((Finset.insertNone D.Γ.verts).filter (fun u => E' v u)).card) (u : V) :
    Even (D.Γ.verts.filter (fun v => D.splitE j p E' u v)).card := by
  have htmem : D.t j ∈ D.Γ.verts := D.Γ.adj_mem sp_adj_tω
  rw [Finset.card_filter]
  by_cases hut : u = D.t j
  · subst hut
    have hA := hEv (some (D.t j))
    have hB := hEv none
    rw [sp_card_insertNone] at hA hB
    beta_reduce at hA hB
    rw [if_neg (fun h => splitAdj_A_none (hEa h)), zero_add] at hA
    rw [if_neg (fun h => splitAdj_none_none (hEa h)), zero_add] at hB
    have key := sp_sum_corr D.Γ.verts D.ω D.ω_mem
      (fun v => if D.splitE j p E' (D.t j) v then 1 else 0)
      (fun v => (if E' (some (D.t j)) (some v) then 1 else 0) + (if E' none (some v) then 1 else 0))
      (2 * (if E' (some (D.t j)) (some D.ω) ∧ E' none (some D.ω) then 1 else 0)) 0 ?_ ?_
    · beta_reduce at key
      rw [Finset.sum_add_distrib] at key
      rw [Nat.even_iff] at hA hB ⊢
      omega
    · beta_reduce
      rw [sp_ite_iff (splitE_tω E')]
      by_cases ha : E' (some (D.t j)) (some D.ω) <;> by_cases hb : E' none (some D.ω) <;>
        simp [ha, hb]
    · intro v _ hvω
      beta_reduce
      by_cases hvt : v = D.t j
      · subst hvt
        rw [sp_ite_iff (splitE_of E' (by
            rintro (⟨-, h⟩ | ⟨h, -⟩)
            · exact sp_t_ne_ω h
            · exact sp_t_ne_ω h))]
        rw [if_neg (fun h => splitAdj_irrefl _ (hEa h)), if_neg (fun h => splitAdj_irrefl _ (hEa h)),
          if_neg (fun h => splitAdj_none_A (hEa h))]
      · have hc : ¬ ((D.t j = D.t j ∧ v = D.ω) ∨ (D.t j = D.ω ∧ v = D.t j)) := by
          rintro (⟨-, h⟩ | ⟨h, -⟩)
          · exact hvω h
          · exact sp_t_ne_ω h
        by_cases hB : D.InB j p v
        · have hnA : ¬ E' (some (D.t j)) (some v) := fun h => by
            rcases (splitAdj_A_iff hp v).1 (hEa h) with h' | h'
            · exact hvω h'
            · exact not_inB_of_inA h' hB
          rw [sp_ite_iff (Q := E' none (some v)) (by
            rw [splitE_of E' hc, splitLift_t, splitLift_of_ne hvt, splitSide_of_inB hB]),
            if_neg hnA, zero_add]
        · have hnB : ¬ E' none (some v) := fun h => by
            rcases (splitAdj_B_iff v).1 (hEa h) with h' | h'
            · exact hvω h'
            · exact hB h'
          rw [sp_ite_iff (Q := E' (some (D.t j)) (some v)) (by
            rw [splitE_of E' hc, splitLift_t, splitLift_of_ne hvt, splitSide_of_not_inB hB]),
            if_neg hnB, add_zero]
  · by_cases huω : u = D.ω
    · subst huω
      have hΩ := hEv (some D.ω)
      rw [sp_card_insertNone] at hΩ
      beta_reduce at hΩ
      have key := sp_sum_corr D.Γ.verts (D.t j) htmem
        (fun v => if D.splitE j p E' D.ω v then 1 else 0)
        (fun v => if E' (some D.ω) (some v) then 1 else 0)
        (2 * (if E' (some (D.t j)) (some D.ω) ∧ E' none (some D.ω) then 1 else 0))
        (if E' (some D.ω) none then 1 else 0) ?_ ?_
      · beta_reduce at key
        rw [Nat.even_iff] at hΩ ⊢
        omega
      · beta_reduce
        rw [sp_ite_iff (splitE_ωt E'),
          sp_ite_iff (P := E' (some D.ω) (some (D.t j))) (Q := E' (some (D.t j)) (some D.ω))
            ⟨hEs, hEs⟩,
          sp_ite_iff (P := E' (some D.ω) none) (Q := E' none (some D.ω)) ⟨hEs, hEs⟩]
        by_cases ha : E' (some (D.t j)) (some D.ω) <;> by_cases hb : E' none (some D.ω) <;>
          simp [ha, hb]
      · intro v _ hvt
        beta_reduce
        have hc : ¬ ((D.ω = D.t j ∧ v = D.ω) ∨ (D.ω = D.ω ∧ v = D.t j)) := by
          rintro (⟨h, -⟩ | ⟨-, h⟩)
          · exact sp_t_ne_ω h.symm
          · exact hvt h
        rw [sp_ite_iff (Q := E' (some D.ω) (some v)) (by
          rw [splitE_of E' hc, splitLift_of_ne (sp_t_ne_ω (D := D) (j := j)).symm,
            splitLift_of_ne hvt])]
    · have hU := hEv (some u)
      rw [sp_card_insertNone] at hU
      beta_reduce at hU
      have key := sp_sum_corr D.Γ.verts (D.t j) htmem
        (fun v => if D.splitE j p E' u v then 1 else 0)
        (fun v => if E' (some u) (some v) then 1 else 0) 0
        (if E' (some u) none then 1 else 0) ?_ ?_
      · beta_reduce at key
        rw [Nat.even_iff] at hU ⊢
        omega
      · beta_reduce
        have hc : ¬ ((u = D.t j ∧ D.t j = D.ω) ∨ (u = D.ω ∧ D.t j = D.t j)) := by
          rintro (⟨h, -⟩ | ⟨h, -⟩)
          · exact hut h
          · exact huω h
        by_cases hB : D.InB j p u
        · have hnA : ¬ E' (some u) (some (D.t j)) := fun h => by
            rcases (splitAdj_A_iff hp u).1 (hEa (hEs h)) with h' | h'
            · exact huω h'
            · exact not_inB_of_inA h' hB
          rw [sp_ite_iff (Q := E' (some u) none) (by
            rw [splitE_of E' hc, splitLift_of_ne hut, splitLift_t, splitSide_of_inB hB]),
            add_zero, if_neg hnA, zero_add]
        · have hnB : ¬ E' (some u) none := fun h => by
            rcases (splitAdj_B_iff u).1 (hEa (hEs h)) with h' | h'
            · exact huω h'
            · exact hB h'
          rw [sp_ite_iff (Q := E' (some u) (some (D.t j))) (by
            rw [splitE_of E' hc, splitLift_of_ne hut, splitLift_t, splitSide_of_not_inB hB]),
            add_zero, if_neg hnB, add_zero]
      · intro v _ hvt
        beta_reduce
        have hc : ¬ ((u = D.t j ∧ v = D.ω) ∨ (u = D.ω ∧ v = D.t j)) := by
          rintro (⟨h, -⟩ | ⟨h, -⟩)
          · exact hut h
          · exact huω h
        rw [sp_ite_iff (Q := E' (some u) (some v)) (by
          rw [splitE_of E' hc, splitLift_of_ne hut, splitLift_of_ne hvt])]

lemma splitS_A (s : V → V → Bool) :
    D.splitS j p s (some (D.t j)) (some D.ω) = s (D.spoke j p) (D.t j) :=
  if_pos (Or.inl ⟨rfl, rfl⟩)

lemma splitS_ωB (s : V → V → Bool) :
    D.splitS j p s (some D.ω) none = s (D.spoke j p) (D.t j) :=
  if_pos (Or.inr ⟨rfl, rfl⟩)

lemma splitS_of (s : V → V → Bool) {x y : Option V}
    (h : ¬ ((x = some (D.t j) ∧ y = some D.ω) ∨ (x = some D.ω ∧ y = none))) :
    D.splitS j p s x y = s (D.splitProj j x) (D.splitProj j y) := if_neg h

theorem split_jordan (hp : D.SplitOK j p) (E' : Option V → Option V → Prop)
    (hEs : ∀ {u v}, E' u v → E' v u) (hEa : ∀ {u v}, E' u v → D.splitAdj j p u v)
    (hEv : ∀ v, Even ((Finset.insertNone D.Γ.verts).filter (fun u => E' v u)).card) :
    ∃ s : Option V → Option V → Bool,
      (∀ {u v}, D.splitAdj j p u v → s v (D.splitRot j p v u) = s u v) ∧
      (∀ {u v}, D.splitAdj j p u v → (s u v ≠ s v u ↔ E' u v)) := by
  obtain ⟨s, hface, hflip⟩ := D.Γ.jordan (D.splitE j p E') (fun h => splitE_symm E' hEs h)
    (fun h => splitE_adj E' hEa h) (splitE_even hp E' hEs hEa hEv)
  -- 绕第一份扇区走：`s` 每过一条 `E'` 边翻转一次
  have hstep : ∀ m, m ≤ p → ((s (D.spoke j m) (D.t j) = s D.ω (D.t j)) ↔
      Even ((Finset.range (m + 1)).filter
        (fun k => 1 ≤ k ∧ E' (some (D.t j)) (some (D.spoke j k)))).card) := by
    intro m
    induction m with
    | zero =>
      intro _
      have h0 : (Finset.range (0 + 1)).filter
          (fun k => 1 ≤ k ∧ E' (some (D.t j)) (some (D.spoke j k))) = ∅ :=
        Finset.filter_eq_empty_iff.2 (fun k hk h => by
          rw [Finset.mem_range] at hk
          have := h.1
          omega)
      rw [h0, Finset.card_empty]
      exact iff_of_true rfl ⟨0, rfl⟩
    | succ m ih =>
      intro hm
      have ih' := ih (by omega)
      have hsub : m + 1 ∉ (Finset.range (m + 1)).filter
          (fun k => 1 ≤ k ∧ E' (some (D.t j)) (some (D.spoke j k))) := by
        rw [Finset.mem_filter, Finset.mem_range]
        intro h
        exact absurd h.1 (by omega)
      rw [Finset.range_add_one, Finset.filter_insert]
      beta_reduce
      have hA : D.InA j p (D.spoke j (m + 1)) := spoke_inA (by omega) hm
      have hflipm : s (D.spoke j (m + 1)) (D.t j) ≠ s (D.t j) (D.spoke j (m + 1)) ↔
          E' (some (D.t j)) (some (D.spoke j (m + 1))) := by
        rw [hflip (D.Γ.adj_symm (spoke_adj (m + 1))), splitE_of E' (by
            rintro (⟨h, -⟩ | ⟨h, -⟩)
            · exact spoke_ne_t _ h
            · exact hp.2 (m + 1) (by omega) (by omega) h), splitLift_t,
          splitSide_of_not_inB (not_inB_of_inA hA), splitLift_of_ne (spoke_ne_t _)]
        exact ⟨hEs, hEs⟩
      have hface' : s (D.t j) (D.spoke j (m + 1)) = s (D.spoke j m) (D.t j) := by
        rw [spoke_succ]; exact hface (D.Γ.adj_symm (spoke_adj m))
      by_cases he : E' (some (D.t j)) (some (D.spoke j (m + 1)))
      · rw [if_pos (show 1 ≤ m + 1 ∧ E' (some (D.t j)) (some (D.spoke j (m + 1))) from
            ⟨by omega, he⟩), Finset.card_insert_of_notMem hsub, Nat.even_add_one, ← ih']
        have hne := hflipm.2 he
        rw [hface'] at hne
        exact sp_bool_flip hne
      · rw [if_neg (fun h => he h.2), ← ih']
        have heq : s (D.spoke j (m + 1)) (D.t j) = s (D.t j) (D.spoke j (m + 1)) := by
          by_contra hne; exact he (hflipm.1 hne)
        rw [heq, hface']
  -- 第一份的度为偶
  have hcnt : ((Finset.range (p + 1)).filter
        (fun k => 1 ≤ k ∧ E' (some (D.t j)) (some (D.spoke j k)))).card +
        (if E' (some (D.t j)) (some D.ω) then 1 else 0) =
      ((Finset.insertNone D.Γ.verts).filter (fun u => E' (some (D.t j)) u)).card := by
    rw [sp_card_insertNone]
    beta_reduce
    rw [if_neg (fun h => splitAdj_A_none (hEa h)), zero_add]
    have himg : D.Γ.verts.filter (fun v => v ≠ D.ω ∧ E' (some (D.t j)) (some v)) =
        ((Finset.range (p + 1)).filter
          (fun k => 1 ≤ k ∧ E' (some (D.t j)) (some (D.spoke j k)))).image (D.spoke j) := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_range]
      constructor
      · rintro ⟨-, hvω, he⟩
        rcases (splitAdj_A_iff hp v).1 (hEa he) with h | ⟨i, hi1, hip, rfl⟩
        · exact absurd h hvω
        · exact ⟨i, ⟨by omega, hi1, he⟩, rfl⟩
      · rintro ⟨i, ⟨hi, hi1, he⟩, rfl⟩
        exact ⟨D.Γ.adj_mem' (spoke_adj i), hp.2 i hi1 (by omega), he⟩
    have hinj : Set.InjOn (D.spoke j) ↑((Finset.range (p + 1)).filter
        (fun k => 1 ≤ k ∧ E' (some (D.t j)) (some (D.spoke j k)))) := by
      intro i hi k hk e
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hi hk
      have := hp.lt_N
      exact spoke_inj_lt (by omega) (by omega) e
    have hT := Finset.card_filter (fun v => v ≠ D.ω ∧ E' (some (D.t j)) (some v)) D.Γ.verts
    rw [himg, Finset.card_image_of_injOn hinj] at hT
    have key := sp_sum_corr D.Γ.verts D.ω D.ω_mem
      (fun v => if v ≠ D.ω ∧ E' (some (D.t j)) (some v) then 1 else 0)
      (fun v => if E' (some (D.t j)) (some v) then 1 else 0)
      (if E' (some (D.t j)) (some D.ω) then 1 else 0) 0 ?_ ?_
    · beta_reduce at key
      omega
    · beta_reduce
      rw [if_neg (fun h => h.1 rfl)]
      simp
    · intro v _ hvω
      beta_reduce
      exact sp_ite_iff (P := v ≠ D.ω ∧ E' (some (D.t j)) (some v))
        (Q := E' (some (D.t j)) (some v)) ⟨fun h => h.2, fun h => ⟨hvω, h⟩⟩
  have hpar : s (D.spoke j p) (D.t j) ≠ s D.ω (D.t j) ↔ E' (some (D.t j)) (some D.ω) := by
    have hEA := hEv (some (D.t j))
    rw [← hcnt, Nat.even_iff] at hEA
    have hs := hstep p le_rfl
    rw [Nat.even_iff] at hs
    by_cases ha : E' (some (D.t j)) (some D.ω)
    · rw [if_pos ha] at hEA
      exact ⟨fun _ => ha, fun _ heq => by have := hs.1 heq; omega⟩
    · rw [if_neg ha] at hEA
      exact ⟨fun hne => absurd (hs.2 (by omega)) hne, fun h => absurd h ha⟩
  have hparB : s (D.t j) D.ω ≠ s (D.spoke j p) (D.t j) ↔ E' none (some D.ω) := by
    have h1 := hflip (sp_adj_tω (D := D) (j := j))
    rw [splitE_tω] at h1
    exact sp_bool_aux h1 hpar
  refine ⟨D.splitS j p s, ?_, ?_⟩
  · intro x y hxy
    by_cases e1 : y = some (D.t j) ∧ D.splitProj j x = D.spoke j p
    · obtain ⟨rfl, hx⟩ := e1
      have hx' : x = some (D.spoke j p) := splitProj_eq_some hx (spoke_ne_t p)
      subst hx'
      rw [splitRot_A, splitProj_some, if_pos rfl, splitS_A,
        splitS_of s (by simp [spoke_ne_t, sp_t_ne_ω]), splitProj_some, splitProj_some]
    by_cases e2 : y = some D.ω ∧ x = some (D.t j)
    · obtain ⟨rfl, rfl⟩ := e2
      rw [splitRot_ω, if_pos rfl, splitS_ωB, splitS_A]
    by_cases e3 : y = none ∧ x = some D.ω
    · obtain ⟨rfl, rfl⟩ := e3
      rw [splitRot_none, splitProj_some, if_pos rfl, splitS_ωB, splitS_of s (by simp),
        splitProj_none, splitProj_some, spoke_succ]
      exact hface (D.Γ.adj_symm (spoke_adj p))
    have hrot := splitRot_proj (p := p) e1 e2 e3
    have hn1 : ¬ ((y = some (D.t j) ∧ D.splitRot j p y x = some D.ω) ∨
        (y = some D.ω ∧ D.splitRot j p y x = none)) := by
      rintro (⟨rfl, h⟩ | ⟨rfl, h⟩)
      · exact e1 ⟨rfl, splitRot_A_eq_ω hp (splitAdj_symm hxy) h⟩
      · exact e2 ⟨rfl, splitRot_ω_eq_none h⟩
    have hn2 : ¬ ((x = some (D.t j) ∧ y = some D.ω) ∨ (x = some D.ω ∧ y = none)) := by
      rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact e2 ⟨h2, h1⟩
      · exact e3 ⟨h2, h1⟩
    rw [splitS_of s hn1, splitS_of s hn2, hrot]
    exact hface hxy.1
  · have gen : ∀ {x y : Option V}, D.splitAdj j p x y →
        ¬ ((D.splitProj j x = D.t j ∧ D.splitProj j y = D.ω) ∨
          (D.splitProj j x = D.ω ∧ D.splitProj j y = D.t j)) →
        (D.splitS j p s x y ≠ D.splitS j p s y x ↔ E' x y) := by
      intro x y hxy hn
      have c1 : ¬ ((x = some (D.t j) ∧ y = some D.ω) ∨ (x = some D.ω ∧ y = none)) := by
        rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact hn (Or.inl ⟨rfl, rfl⟩)
        · exact hn (Or.inr ⟨rfl, rfl⟩)
      have c2 : ¬ ((y = some (D.t j) ∧ x = some D.ω) ∨ (y = some D.ω ∧ x = none)) := by
        rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact hn (Or.inr ⟨rfl, rfl⟩)
        · exact hn (Or.inl ⟨rfl, rfl⟩)
      rw [splitS_of s c1, splitS_of s c2, ← splitE_proj E' hxy hn]
      exact hflip hxy.1
    intro x y hxy
    by_cases hn : (D.splitProj j x = D.t j ∧ D.splitProj j y = D.ω) ∨
        (D.splitProj j x = D.ω ∧ D.splitProj j y = D.t j)
    · rcases hn with ⟨hx, hy⟩ | ⟨hx, hy⟩
      · have hy' := splitProj_eq_ω hy
        subst hy'
        rcases splitProj_eq_t_iff.1 hx with rfl | rfl
        · rw [splitS_of s (by simp), splitS_ωB]; exact hparB
        · rw [splitS_A, splitS_of s (by simp [sp_t_ne_ω, sp_t_ne_ω.symm])]; exact hpar
      · have hx' := splitProj_eq_ω hx
        subst hx'
        rcases splitProj_eq_t_iff.1 hy with rfl | rfl
        · rw [splitS_ωB, splitS_of s (by simp)]
          exact ne_comm.trans (hparB.trans ⟨hEs, hEs⟩)
        · rw [splitS_of s (by simp [sp_t_ne_ω, sp_t_ne_ω.symm]), splitS_A]
          exact ne_comm.trans (hpar.trans ⟨hEs, hEs⟩)
    · exact gen hxy hn

end jordan

/-- 劈开后的平面图。 -/
noncomputable def splitΓ (p : ℕ) (hp : D.SplitOK j p) : PGraph (Option V) where
  verts := Finset.insertNone D.Γ.verts
  adj := D.splitAdj j p
  adj_symm := fun h => splitAdj_symm h
  adj_irrefl := splitAdj_irrefl
  adj_mem := fun {x y} h => by
    rcases x with _ | v
    · exact Finset.none_mem_insertNone
    · exact Finset.some_mem_insertNone.2 (D.Γ.adj_mem h.1)
  rot := D.splitRot j p
  rot_adj := fun h => splitRot_adj hp h
  rot_inj := fun hu hw h => splitRot_inj hp hu hw h
  rot_orbit := fun hu hw => splitRot_orbit hp hu hw
  jordan := fun E hEs hEa hEv => split_jordan hp E hEs hEa hEv

/-- **端点劈开**：把 `t j` 劈成相邻的两个端点 `some (t j)`（接 `ω` 与 `spoke 1, …, spoke p`）与
`none`（接 `ω` 与 `t j` 的其余盘内邻点），得到 `n + 1` 个端点的盘。 -/
noncomputable def splitEnd (p : ℕ) (hp : D.SplitOK j p) : PDisc (Option V) (n + 1) where
  Γ := D.splitΓ j p hp
  ω := some D.ω
  t := D.splitT j
  ω_mem := Finset.some_mem_insertNone.2 D.ω_mem
  t_adj i := splitT_adj i
  t_all v h := splitT_all ((splitAdj_ω_iff v).1 h)
  t_inj := splitT_inj
  t_rot i := splitRot_ω_splitT i

section splitEnd

variable {D j} {p : ℕ} (hp : D.SplitOK j p)

@[simp] lemma splitEnd_verts : (D.splitEnd j p hp).Γ.verts = Finset.insertNone D.Γ.verts := rfl
@[simp] lemma splitEnd_adj : (D.splitEnd j p hp).Γ.adj = D.splitAdj j p := rfl
@[simp] lemma splitEnd_rot : (D.splitEnd j p hp).Γ.rot = D.splitRot j p := rfl
@[simp] lemma splitEnd_ω : (D.splitEnd j p hp).ω = some D.ω := rfl
@[simp] lemma splitEnd_t : (D.splitEnd j p hp).t = D.splitT j := rfl

end splitEnd

/-! ## 面与段的对应 -/

/-- 半边的投影。 -/
def splitP2 (d : Option V × Option V) : V × V := (D.splitProj j d.1, D.splitProj j d.2)

/-- 新图中除两个新增半边 `(some (t j), ω)`、`(ω, none)` 外的半边。 -/
def SplitReg (p : ℕ) (d : Option V × Option V) : Prop :=
  D.splitAdj j p d.1 d.2 ∧ d ≠ (some (D.t j), some D.ω) ∧ d ≠ (some D.ω, none)

section faces

variable {D j} {p : ℕ} (hp : D.SplitOK j p)

lemma splitFace_exc1 : (D.splitΓ j p hp).faceStep (some (D.spoke j p), some (D.t j)) =
    (some (D.t j), some D.ω) := by
  change (some (D.t j), D.splitRot j p (some (D.t j)) (some (D.spoke j p))) = _
  rw [splitRot_A, splitProj_some, if_pos rfl]

lemma splitFace_exc2 : (D.splitΓ j p hp).faceStep (some (D.t j), some D.ω) =
    (some D.ω, none) := by
  change (some D.ω, D.splitRot j p (some D.ω) (some (D.t j))) = _
  rw [splitRot_ω, if_pos rfl]

lemma splitFace_exc3 : (D.splitΓ j p hp).faceStep (some D.ω, none) =
    (none, some (D.spoke j (p + 1))) := by
  change (none, D.splitRot j p none (some D.ω)) = _
  rw [splitRot_none, splitProj_some, if_pos rfl]

include hp in
lemma splitReg_exc3 : D.SplitReg j p (none, some (D.spoke j (p + 1))) :=
  ⟨(splitAdj_B_iff _).2 (Or.inr (spoke_succ_inB hp)), by simp, by simp⟩

lemma sp_faceStep_spoke : D.Γ.faceStep (D.spoke j p, D.t j) = (D.t j, D.spoke j (p + 1)) := by
  change (D.t j, D.Γ.rot (D.t j) (D.spoke j p)) = _
  rw [spoke_succ]

lemma splitFace_step {d : Option V × Option V} (hd : D.SplitReg j p d)
    (hne : d ≠ (some (D.spoke j p), some (D.t j))) :
    D.SplitReg j p ((D.splitΓ j p hp).faceStep d) ∧
      D.splitP2 j ((D.splitΓ j p hp).faceStep d) = D.Γ.faceStep (D.splitP2 j d) := by
  obtain ⟨x, y⟩ := d
  obtain ⟨hxy, h1, h2⟩ := hd
  have e1 : ¬ (y = some (D.t j) ∧ D.splitProj j x = D.spoke j p) := by
    rintro ⟨rfl, hx⟩
    exact hne (by rw [splitProj_eq_some hx (spoke_ne_t p)])
  have e2 : ¬ (y = some D.ω ∧ x = some (D.t j)) := by
    rintro ⟨rfl, rfl⟩; exact h1 rfl
  have e3 : ¬ (y = none ∧ x = some D.ω) := by
    rintro ⟨rfl, rfl⟩; exact h2 rfl
  refine ⟨⟨splitRot_adj hp (splitAdj_symm hxy), ?_, ?_⟩, ?_⟩
  · intro e
    change (y, D.splitRot j p y x) = (some (D.t j), some D.ω) at e
    obtain ⟨rfl, e'⟩ := Prod.mk.inj e
    exact e1 ⟨rfl, splitRot_A_eq_ω hp (splitAdj_symm hxy) e'⟩
  · intro e
    change (y, D.splitRot j p y x) = (some D.ω, none) at e
    obtain ⟨rfl, e'⟩ := Prod.mk.inj e
    exact e2 ⟨rfl, splitRot_ω_eq_none e'⟩
  · change (D.splitProj j y, D.splitProj j (D.splitRot j p y x)) =
      (D.splitProj j y, D.Γ.rot (D.splitProj j y) (D.splitProj j x))
    rw [splitRot_proj e1 e2 e3]

lemma splitFace_three : (D.splitΓ j p hp).faceStep^[3] (some (D.spoke j p), some (D.t j)) =
    (none, some (D.spoke j (p + 1))) := by
  change (D.splitΓ j p hp).faceStep ((D.splitΓ j p hp).faceStep
    ((D.splitΓ j p hp).faceStep (some (D.spoke j p), some (D.t j)))) = _
  rw [splitFace_exc1, splitFace_exc2, splitFace_exc3]

/-- 旧面上的每个半边都由新面上的某个（非新增的）半边投影而来。 -/
lemma splitFace_bwd {d : Option V × Option V} (hd : D.SplitReg j p d) (m : ℕ) :
    ∃ m', D.SplitReg j p ((D.splitΓ j p hp).faceStep^[m'] d) ∧
      D.splitP2 j ((D.splitΓ j p hp).faceStep^[m'] d) = D.Γ.faceStep^[m] (D.splitP2 j d) := by
  induction m with
  | zero => exact ⟨0, hd, rfl⟩
  | succ m ih =>
    obtain ⟨m', hr, he⟩ := ih
    by_cases hx : (D.splitΓ j p hp).faceStep^[m'] d = (some (D.spoke j p), some (D.t j))
    · refine ⟨3 + m', ?_, ?_⟩
      · rw [Function.iterate_add_apply, hx, splitFace_three]; exact splitReg_exc3 hp
      · rw [Function.iterate_add_apply, hx, splitFace_three, Function.iterate_succ_apply', ← he, hx]
        exact sp_faceStep_spoke.symm
    · obtain ⟨hr', he'⟩ := splitFace_step hp hr hx
      refine ⟨m' + 1, ?_, ?_⟩
      · rw [Function.iterate_succ_apply']; exact hr'
      · rw [Function.iterate_succ_apply', he', he, Function.iterate_succ_apply']

/-- 新面上的每个半边或投影到旧面上，或是两个新增半边之一（此时旧面经过角 `spoke p → t j`）。 -/
lemma splitFace_fwd {d : Option V × Option V} (hd : D.SplitReg j p d) (m : ℕ) :
    (D.SplitReg j p ((D.splitΓ j p hp).faceStep^[m] d) ∧
        ∃ m'', D.splitP2 j ((D.splitΓ j p hp).faceStep^[m] d) = D.Γ.faceStep^[m''] (D.splitP2 j d)) ∨
      (((D.splitΓ j p hp).faceStep^[m] d = (some (D.t j), some D.ω) ∨
          (D.splitΓ j p hp).faceStep^[m] d = (some D.ω, none)) ∧
        ∃ m'', D.Γ.faceStep^[m''] (D.splitP2 j d) = (D.spoke j p, D.t j)) := by
  induction m with
  | zero => exact Or.inl ⟨hd, 0, rfl⟩
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    rcases ih with ⟨hr, m'', he⟩ | ⟨hx | hx, m'', he⟩
    · by_cases hx : (D.splitΓ j p hp).faceStep^[m] d = (some (D.spoke j p), some (D.t j))
      · right
        rw [hx, splitFace_exc1]
        exact ⟨Or.inl rfl, m'', by rw [← he, hx]; rfl⟩
      · left
        obtain ⟨hr', he'⟩ := splitFace_step hp hr hx
        exact ⟨hr', m'' + 1, by rw [he', he, Function.iterate_succ_apply']⟩
    · right
      rw [hx, splitFace_exc2]
      exact ⟨Or.inr rfl, m'', he⟩
    · left
      rw [hx, splitFace_exc3]
      exact ⟨splitReg_exc3 hp, m'' + 1, by
        rw [Function.iterate_succ_apply', he, sp_faceStep_spoke]; rfl⟩

lemma splitOnFace_fwd {u v : Option V} (hd : D.SplitReg j p (u, v)) {x : Option V}
    (hx : (D.splitΓ j p hp).OnFace u v x) (hxω : x ≠ some D.ω) :
    D.Γ.OnFace (D.splitProj j u) (D.splitProj j v) (D.splitProj j x) := by
  obtain ⟨m, rfl⟩ := hx
  have hP : (D.splitProj j u, D.splitProj j v) = D.splitP2 j (u, v) := rfl
  rcases splitFace_fwd hp hd m with ⟨-, m'', he⟩ | ⟨hx | hx, m'', he⟩
  · refine ⟨m'', ?_⟩
    show (D.Γ.dartSeq (D.splitProj j u) (D.splitProj j v) m'').1 =
      D.splitProj j ((D.splitΓ j p hp).dartSeq u v m).1
    rw [PGraph.dartSeq_eq_iterate, PGraph.dartSeq_eq_iterate, hP, ← he]
    rfl
  · refine ⟨m'' + 1, ?_⟩
    show (D.Γ.dartSeq (D.splitProj j u) (D.splitProj j v) (m'' + 1)).1 =
      D.splitProj j ((D.splitΓ j p hp).dartSeq u v m).1
    rw [PGraph.dartSeq_eq_iterate, PGraph.dartSeq_eq_iterate, hP, hx,
      Function.iterate_succ_apply', he, sp_faceStep_spoke]
    rfl
  · exfalso
    apply hxω
    show ((D.splitΓ j p hp).dartSeq u v m).1 = some D.ω
    rw [PGraph.dartSeq_eq_iterate, hx]

lemma splitOnFace_bwd {u v : Option V} (hd : D.SplitReg j p (u, v)) {x : V}
    (hx : D.Γ.OnFace (D.splitProj j u) (D.splitProj j v) x) (hxt : x ≠ D.t j) :
    (D.splitΓ j p hp).OnFace u v (some x) := by
  obtain ⟨m, hm⟩ := hx
  obtain ⟨m', -, he⟩ := splitFace_bwd hp hd m
  refine ⟨m', ?_⟩
  show ((D.splitΓ j p hp).dartSeq u v m').1 = some x
  rw [PGraph.dartSeq_eq_iterate]
  refine splitProj_eq_some ?_ hxt
  have h1 := congrArg Prod.fst he
  rw [← hm]
  show _ = (D.Γ.dartSeq (D.splitProj j u) (D.splitProj j v) m).1
  rw [PGraph.dartSeq_eq_iterate]
  exact h1

lemma splitReg_t {i : Fin (n + 1)} (hi : i ≠ Fin.castSucc j) :
    D.SplitReg j p (D.splitT j i, some D.ω) :=
  ⟨splitAdj_symm (splitT_adj i),
    fun e => hi (splitT_inj ((Prod.mk.inj e).1.trans splitT_castSucc.symm)),
    fun e => splitT_ne_ω i (Prod.mk.inj e).1⟩

/-- 两份以外的新段：新盘第 `i` 段露出的点投影到原盘第 `splitIdx j i` 段。 -/
theorem splitEnd_seg_proj {i : Fin (n + 1)} (hi : i ≠ Fin.castSucc j) {x : Option V}
    (hx : x ∈ (D.splitEnd j p hp).seg i) : D.splitProj j x ∈ D.seg (splitIdx j i) := by
  obtain ⟨hxω, hxf⟩ := hx
  refine ⟨fun e => hxω (splitProj_eq_ω e), ?_⟩
  have := splitOnFace_fwd hp (splitReg_t (p := p) hi) hxf hxω
  rw [splitT_proj] at this
  exact this

/-- 原盘第 `splitIdx j i` 段露出的点（`t j` 以外）在新盘第 `i` 段露出。 -/
theorem splitEnd_seg_lift {i : Fin (n + 1)} (hi : i ≠ Fin.castSucc j) {x : V}
    (hx : x ∈ D.seg (splitIdx j i)) (hxt : x ≠ D.t j) : some x ∈ (D.splitEnd j p hp).seg i := by
  obtain ⟨hxω, hxf⟩ := hx
  refine ⟨fun e => hxω (Option.some_injective _ e), ?_⟩
  have hf : D.Γ.OnFace (D.splitProj j (D.splitT j i)) (D.splitProj j (some D.ω)) x := by
    rw [splitT_proj]; exact hxf
  exact splitOnFace_bwd hp (splitReg_t hi) hf hxt

lemma splitDart_two : (D.splitΓ j p hp).dartSeq (some (D.t j)) (some D.ω) 2 =
    (none, some (D.spoke j (p + 1))) := by
  rw [PGraph.dartSeq_eq_iterate]
  change (D.splitΓ j p hp).faceStep ((D.splitΓ j p hp).faceStep (some (D.t j), some D.ω)) = _
  rw [splitFace_exc2, splitFace_exc3]

/-- 两份之间的新段（第 `castSucc j` 段）露出的点，投影后在原图中角 `spoke p → t j → spoke (p+1)`
所在的面上。 -/
theorem splitEnd_segMid_proj {x : Option V} (hx : x ∈ (D.splitEnd j p hp).seg (Fin.castSucc j)) :
    D.splitProj j x ≠ D.ω ∧ D.Γ.OnFace (D.t j) (D.spoke j (p + 1)) (D.splitProj j x) := by
  obtain ⟨hxω, hxf⟩ := hx
  have hxω' : x ≠ some D.ω := hxω
  have hxf' : (D.splitΓ j p hp).OnFace (some (D.t j)) (some D.ω) x := by
    have := hxf
    rw [splitEnd_t, splitT_castSucc] at this
    exact this
  refine ⟨fun e => hxω' (splitProj_eq_ω e), ?_⟩
  obtain ⟨m, rfl⟩ := hxf'
  rcases m with _ | _ | k
  · exact ⟨0, rfl⟩
  · exact (hxω' rfl).elim
  · have hk : (D.splitΓ j p hp).faceSeq (some (D.t j)) (some D.ω) (k + 2) =
        (D.splitΓ j p hp).faceSeq none (some (D.spoke j (p + 1))) k := by
      show ((D.splitΓ j p hp).dartSeq (some (D.t j)) (some D.ω) (k + 2)).1 =
        ((D.splitΓ j p hp).dartSeq none (some (D.spoke j (p + 1))) k).1
      rw [show k + 2 = 2 + k by omega, PGraph.dartSeq_shift, splitDart_two hp]
    rw [hk] at hxω' ⊢
    exact splitOnFace_fwd hp (splitReg_exc3 hp) ⟨k, rfl⟩ hxω'

/-- 原图中角 `spoke p → t j → spoke (p+1)` 所在面上的点（`ω`、`t j` 以外）在两份之间的新段露出。 -/
theorem splitEnd_segMid_lift {x : V} (hxω : x ≠ D.ω) (hxt : x ≠ D.t j)
    (hx : D.Γ.OnFace (D.t j) (D.spoke j (p + 1)) x) :
    some x ∈ (D.splitEnd j p hp).seg (Fin.castSucc j) := by
  refine ⟨fun e => hxω (Option.some_injective _ e), ?_⟩
  obtain ⟨k, hk⟩ := splitOnFace_bwd hp (splitReg_exc3 hp) hx hxt
  refine ⟨2 + k, ?_⟩
  show ((D.splitΓ j p hp).dartSeq (D.splitT j (Fin.castSucc j)) (some D.ω) (2 + k)).1 = some x
  rw [splitT_castSucc, PGraph.dartSeq_shift, splitDart_two hp]
  exact hk

end faces

/-! ## 遗漏分支、Tutte、控制在投影下的对应 -/

section tutte

attribute [local instance 2000] Classical.propDecidable

variable {D j} {p : ℕ} (hp : D.SplitOK j p) {S' : Finset (Option V)}

lemma splitS_mem_image {v : V} (hv : v ≠ D.t j) :
    v ∈ S'.image (D.splitProj j) ↔ some v ∈ S' := by
  constructor
  · intro h
    obtain ⟨x, hx, hxv⟩ := Finset.mem_image.1 h
    rw [← splitProj_eq_some hxv hv]; exact hx
  · intro h; exact Finset.mem_image.2 ⟨some v, h, rfl⟩

lemma splitT_mem_image (hA : some (D.t j) ∈ S') : D.t j ∈ S'.image (D.splitProj j) :=
  Finset.mem_image.2 ⟨_, hA, rfl⟩

lemma split_reach_fwd (hA : some (D.t j) ∈ S') {u w : V}
    (h : D.Γ.ReachIn ↑(D.Γ.verts \ S'.image (D.splitProj j)) u w) :
    (D.splitΓ j p hp).ReachIn ↑((D.splitΓ j p hp).verts \ S') (some u) (some w) := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | @tail b c _ hbc ih =>
    obtain ⟨hab, hb, hc⟩ := hbc
    rw [Finset.mem_coe, Finset.mem_sdiff] at hb hc
    have hbt : b ≠ D.t j := fun e => hb.2 (by rw [e]; exact splitT_mem_image hA)
    have hct : c ≠ D.t j := fun e => hc.2 (by rw [e]; exact splitT_mem_image hA)
    refine Relation.ReflTransGen.tail ih ⟨(splitAdj_some_some hbt hct).2 hab, ?_, ?_⟩
    · rw [Finset.mem_coe, Finset.mem_sdiff]
      exact ⟨Finset.some_mem_insertNone.2 hb.1, fun h => hb.2 ((splitS_mem_image hbt).2 h)⟩
    · rw [Finset.mem_coe, Finset.mem_sdiff]
      exact ⟨Finset.some_mem_insertNone.2 hc.1, fun h => hc.2 ((splitS_mem_image hct).2 h)⟩

lemma split_reach_bwd (hA : some (D.t j) ∈ S') (hB : none ∈ S') {u : V} {y : Option V}
    (h : (D.splitΓ j p hp).ReachIn ↑((D.splitΓ j p hp).verts \ S') (some u) y) :
    ∃ w, y = some w ∧ D.Γ.ReachIn ↑(D.Γ.verts \ S'.image (D.splitProj j)) u w := by
  induction h with
  | refl => exact ⟨u, rfl, Relation.ReflTransGen.refl⟩
  | @tail b c _ hbc ih =>
    obtain ⟨w, rfl, hw⟩ := ih
    obtain ⟨hbc', hb, hc⟩ := hbc
    rw [Finset.mem_coe, Finset.mem_sdiff] at hb hc
    have hwt : w ≠ D.t j := fun e => hb.2 (by rw [e]; exact hA)
    rcases c with _ | c
    · exact absurd hB hc.2
    have hct : c ≠ D.t j := fun e => hc.2 (by rw [e]; exact hA)
    refine ⟨c, rfl, Relation.ReflTransGen.tail hw ⟨(splitAdj_some_some hwt hct).1 hbc', ?_, ?_⟩⟩
    · rw [Finset.mem_coe, Finset.mem_sdiff]
      exact ⟨Finset.some_mem_insertNone.1 hb.1, fun h => hb.2 ((splitS_mem_image hwt).1 h)⟩
    · rw [Finset.mem_coe, Finset.mem_sdiff]
      exact ⟨Finset.some_mem_insertNone.1 hc.1, fun h => hc.2 ((splitS_mem_image hct).1 h)⟩

/-- 两份都选中时，遗漏分支一一对应（`some`）。 -/
theorem splitEnd_mem_comp (hA : some (D.t j) ∈ S') (hB : none ∈ S') {u w : V} :
    w ∈ D.Γ.comp (S'.image (D.splitProj j)) u ↔
      some w ∈ (D.splitEnd j p hp).Γ.comp S' (some u) := by
  rw [PGraph.mem_comp, PGraph.mem_comp]
  constructor
  · rintro ⟨hw, hr⟩
    rw [Finset.mem_sdiff] at hw
    have hwt : w ≠ D.t j := fun e => hw.2 (by rw [e]; exact splitT_mem_image hA)
    exact ⟨Finset.mem_sdiff.2 ⟨Finset.some_mem_insertNone.2 hw.1,
      fun h => hw.2 ((splitS_mem_image hwt).2 h)⟩, split_reach_fwd hp hA hr⟩
  · rintro ⟨hw, hr⟩
    obtain ⟨w', e, hr'⟩ := split_reach_bwd hp hA hB hr
    obtain rfl := Option.some_injective _ e
    rw [Finset.mem_sdiff] at hw
    have hwt : w ≠ D.t j := fun e => hw.2 (by rw [e]; exact hA)
    exact ⟨Finset.mem_sdiff.2 ⟨Finset.some_mem_insertNone.1 hw.1,
      fun h => hw.2 ((splitS_mem_image hwt).1 h)⟩, hr'⟩

lemma splitEnd_comp_some (hB : none ∈ S') {u : V} {y : Option V}
    (hy : y ∈ (D.splitEnd j p hp).Γ.comp S' (some u)) : ∃ w, y = some w := by
  rcases y with _ | w
  · exact absurd hB (Finset.mem_sdiff.1 (((D.splitEnd j p hp).Γ.mem_comp).1 hy).1).2
  · exact ⟨w, rfl⟩

/-- 两份都选中时，附着点是新图附着点的投影。 -/
theorem splitEnd_att (hA : some (D.t j) ∈ S') (hB : none ∈ S') (u : V) :
    D.Γ.att (S'.image (D.splitProj j)) u =
      ((D.splitEnd j p hp).Γ.att S' (some u)).image (D.splitProj j) := by
  ext q
  constructor
  · intro hq'
    obtain ⟨hq, w, hw, hwq⟩ := (D.Γ.mem_att).1 hq'
    rw [Finset.mem_image]
    have hwc := (splitEnd_mem_comp hp hA hB).1 hw
    have hwS : w ∉ S'.image (D.splitProj j) := (Finset.mem_sdiff.1 ((D.Γ.mem_comp).1 hw).1).2
    have hwt : w ≠ D.t j := fun e => hwS (by rw [e]; exact splitT_mem_image hA)
    by_cases hqt : q = D.t j
    · subst hqt
      by_cases hwω : w = D.ω
      · subst hwω
        exact ⟨some (D.t j), ((D.splitEnd j p hp).Γ.mem_att).2 ⟨hA, some D.ω, hwc,
          (splitAdj_ω_iff (p := p) _).2 (D.t_adj j)⟩, rfl⟩
      · refine ⟨D.splitSide j p w, ((D.splitEnd j p hp).Γ.mem_att).2 ⟨?_, some w, hwc, ?_⟩,
          splitProj_side w⟩
        · unfold splitSide
          split_ifs
          · exact hB
          · exact hA
        · rw [← splitLift_t]
          exact (splitAdj_gen_iff hwω hwt _).2
            ⟨by rw [splitProj_lift]; exact hwq, by rw [splitProj_lift]⟩
    · exact ⟨some q, ((D.splitEnd j p hp).Γ.mem_att).2 ⟨(splitS_mem_image hqt).1 hq, some w, hwc,
        (splitAdj_some_some hwt hqt).2 hwq⟩, rfl⟩
  · intro hq'
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hq'
    obtain ⟨hxS, y, hy, hyx⟩ := ((D.splitEnd j p hp).Γ.mem_att).1 hx
    obtain ⟨w, rfl⟩ := splitEnd_comp_some hp hB hy
    exact (D.Γ.mem_att).2 ⟨Finset.mem_image.2 ⟨x, hxS, rfl⟩, w, (splitEnd_mem_comp hp hA hB).2 hy,
      splitAdj_proj hyx⟩

lemma split_mem_verts_sdiff (hA : some (D.t j) ∈ S') {u : V}
    (hu : u ∈ D.Γ.verts \ S'.image (D.splitProj j)) :
    some u ∈ (D.splitEnd j p hp).Γ.verts \ S' := by
  rw [Finset.mem_sdiff] at hu ⊢
  have hut : u ≠ D.t j := fun e => hu.2 (by rw [e]; exact splitT_mem_image hA)
  exact ⟨Finset.some_mem_insertNone.2 hu.1, fun h => hu.2 ((splitS_mem_image hut).2 h)⟩

/-- 两份都选中时，新图中的 Tutte 集投影后仍是 Tutte 集。 -/
theorem splitEnd_isTutte (hA : some (D.t j) ∈ S') (hB : none ∈ S')
    (h : (D.splitEnd j p hp).Γ.IsTutte S') : D.Γ.IsTutte (S'.image (D.splitProj j)) := by
  intro u hu
  rw [splitEnd_att hp hA hB]
  exact Finset.card_image_le.trans (h _ (split_mem_verts_sdiff hp hA hu))

/-- 两份都选中时，控制在投影下保持。 -/
theorem splitEnd_controls (hA : some (D.t j) ∈ S') (hB : none ∈ S') {X' : Set (Option V)}
    {X : Set V} (hX : ∀ x ∈ X, x ≠ D.t j → some x ∈ X')
    (h : (D.splitEnd j p hp).Γ.Controls S' X') : D.Γ.Controls (S'.image (D.splitProj j)) X := by
  rintro u hu ⟨w, hw, hwX⟩
  rw [splitEnd_att hp hA hB]
  have hwS : w ∉ S'.image (D.splitProj j) := (Finset.mem_sdiff.1 ((D.Γ.mem_comp).1 hw).1).2
  have hwt : w ≠ D.t j := fun e => hwS (by rw [e]; exact splitT_mem_image hA)
  exact Finset.card_image_le.trans (h _ (split_mem_verts_sdiff hp hA hu)
    ⟨some w, (splitEnd_mem_comp hp hA hB).1 hw, hX w hwX hwt⟩)

lemma sp_t_mem_S {W : Type*} {m : ℕ} {E : PDisc W m} {P : Pairing m} (L : E.Linkage P)
    (i : Fin m) : E.t i ∈ L.S :=
  Finset.mem_insert_of_mem (Finset.mem_biUnion.2
    ⟨i, Finset.mem_univ _, List.mem_toFinset.2 (List.mem_of_mem_head? (L.isPath i).2.1)⟩)

lemma splitEnd_A_mem_S {P' : Pairing (n + 1)} (L : (D.splitEnd j p hp).Linkage P') :
    some (D.t j) ∈ L.S := by
  have := sp_t_mem_S L (Fin.castSucc j)
  rwa [splitEnd_t, splitT_castSucc] at this

lemma splitEnd_B_mem_S {P' : Pairing (n + 1)} (L : (D.splitEnd j p hp).Linkage P') :
    none ∈ L.S := by
  have := sp_t_mem_S L j.succ
  rwa [splitEnd_t, splitT_succ] at this

end tutte

/-! ## 路的投影与抬起 -/

section paths

variable {D j} {p : ℕ} (hp : D.SplitOK j p)

/-- 不同时经过两份的路，投影后仍是路。 -/
theorem splitEnd_isPath_proj {l : List (Option V)} (hl : (D.splitEnd j p hp).Γ.IsPath l)
    (hAB : ¬ (some (D.t j) ∈ l ∧ none ∈ l)) : D.Γ.IsPath (l.map (D.splitProj j)) := by
  obtain ⟨hne, hch, hnd, hv⟩ := hl
  refine ⟨fun h => hne (List.map_eq_nil_iff.1 h), ?_, ?_, ?_⟩
  · exact List.isChain_map_of_isChain _ (fun a b h => splitAdj_proj h) hch
  · refine hnd.map_on (fun x hx y hy e => ?_)
    by_cases hxt : D.splitProj j x = D.t j
    · have hyt : D.splitProj j y = D.t j := e.symm.trans hxt
      rcases splitProj_eq_t_iff.1 hxt with rfl | rfl <;>
        rcases splitProj_eq_t_iff.1 hyt with rfl | rfl
      · rfl
      · exact absurd ⟨hy, hx⟩ hAB
      · exact absurd ⟨hx, hy⟩ hAB
      · rfl
    · rw [splitProj_eq_some rfl hxt, splitProj_eq_some e.symm hxt]
  · intro z hz
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hz
    have := hv x hx
    rcases x with _ | v
    · exact D.Γ.adj_mem sp_adj_tω
    · exact Finset.some_mem_insertNone.1 this

theorem splitEnd_isPathFT_proj {l : List (Option V)} {x y : Option V}
    (hl : (D.splitEnd j p hp).Γ.IsPathFT l x y) (hAB : ¬ (some (D.t j) ∈ l ∧ none ∈ l)) :
    D.Γ.IsPathFT (l.map (D.splitProj j)) (D.splitProj j x) (D.splitProj j y) :=
  ⟨splitEnd_isPath_proj hp hl.1 hAB, by rw [List.head?_map, hl.2.1]; rfl,
    by rw [List.getLast?_map, hl.2.2]; rfl⟩

/-- 不经过 `t j` 的路抬到新图（`some`）。 -/
theorem splitEnd_isPath_some {l : List V} (hl : D.Γ.IsPath l) (ht : D.t j ∉ l) :
    (D.splitEnd j p hp).Γ.IsPath (l.map some) := by
  obtain ⟨hne, hch, hnd, hv⟩ := hl
  refine ⟨fun h => hne (List.map_eq_nil_iff.1 h), ?_, hnd.map (Option.some_injective _), ?_⟩
  · rw [List.isChain_map]
    refine (List.isChain_isInfix l).imp fun a b h => ?_
    have ha : a ∈ l := h.subset (by simp)
    have hb : b ∈ l := h.subset (by simp)
    exact (splitAdj_some_some (fun e => ht (e ▸ ha)) (fun e => ht (e ▸ hb))).2
      (List.isChain_pair.1 (hch.infix h))
  · intro z hz
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hz
    exact Finset.some_mem_insertNone.2 (hv x hx)

theorem splitEnd_isPathFT_some {l : List V} {x y : V} (hl : D.Γ.IsPathFT l x y)
    (ht : D.t j ∉ l) : (D.splitEnd j p hp).Γ.IsPathFT (l.map some) (some x) (some y) :=
  ⟨splitEnd_isPath_some hp hl.1 ht, by rw [List.head?_map, hl.2.1]; rfl,
    by rw [List.getLast?_map, hl.2.2]; rfl⟩

/-- 从 `t j` 出发的路，按第一条边所在的扇区抬到对应的那一份。 -/
theorem splitEnd_isPathFT_cons {l : List V} {a y : V} {c : Option V}
    (hl : D.Γ.IsPathFT (D.t j :: l) (D.t j) y) (ha : l.head? = some a)
    (hc : (D.splitEnd j p hp).Γ.adj c (some a)) (hct : D.splitProj j c = D.t j) :
    (D.splitEnd j p hp).Γ.IsPathFT (c :: l.map some) c (some y) := by
  obtain ⟨⟨-, hch, hnd, hv⟩, -, hlast⟩ := hl
  have hlne : l ≠ [] := fun h => by rw [h] at ha; cases ha
  have ht : D.t j ∉ l := (List.nodup_cons.1 hnd).1
  have hl' : D.Γ.IsPath l :=
    ⟨hlne, (List.isChain_cons.1 hch).2, (List.nodup_cons.1 hnd).2,
      fun z hz => hv z (List.mem_cons_of_mem _ hz)⟩
  obtain ⟨hne', hch', hnd', hv'⟩ := splitEnd_isPath_some hp hl' ht
  obtain ⟨b, l', rfl⟩ := List.exists_cons_of_ne_nil hlne
  simp only [List.head?_cons, Option.some.injEq] at ha
  subst ha
  refine ⟨⟨List.cons_ne_nil _ _, ?_, ?_, ?_⟩, rfl, ?_⟩
  · rw [List.map_cons, List.isChain_cons_cons]
    rw [List.map_cons] at hch'
    exact ⟨hc, hch'⟩
  · refine List.nodup_cons.2 ⟨fun hcm => ?_, hnd'⟩
    obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hcm
    exact ht (by rw [← hct]; exact hz)
  · intro z hz
    rcases List.mem_cons.1 hz with rfl | hz
    · exact (D.splitEnd j p hp).Γ.adj_mem hc
    · exact hv' z hz
  · rw [List.getLast?_cons_cons] at hlast
    rw [List.map_cons, List.getLast?_cons_cons, ← List.map_cons, List.getLast?_map, hlast]
    rfl

end paths

end PDisc

end GNW
