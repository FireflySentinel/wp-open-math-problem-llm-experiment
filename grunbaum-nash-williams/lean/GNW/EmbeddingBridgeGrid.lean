module

public import GNW.EmbeddingBridgeDelete

@[expose] public section

/-!
# 环面网格地图

格点 `GPt N = Fin 2 → ZMod N`（`N × N` 环面网格）。半边是格点加方向 `GDart N = GPt N × Fin 4`，
方向 `0, 1, 2, 3` 依次是东、北、西、南。

* `gσ`：绕格点转一格 `(p, k) ↦ (p, k + 1)`；
* `gα`：沿方向 `k` 走到邻点并掉头 `(p, k) ↦ (p + dir k, k + 2)`；
* `gridMap`：这两个置换给出的组合地图。它的面是单位方格：`φ (p, k) = (p + dir k, k + 3)`，
  每个面恰含一个方向为 `0` 的半边。

计数：`numCycles gσ = numCycles gridMap.φ = |GPt N|`，半边数 `4 |GPt N|`，所以 Euler 示性数为 `0`。

另外给出置换上的“依次摘下一串元素” `remL` 的基本性质（收缩时用）。
-/

open Equiv Function

namespace GNW.Bridge

set_option linter.unusedSectionVars false

/-! ## 由分类函数数圈 -/

section Classify

variable {α β : Type*} [Fintype α] [DecidableEq α]

/-- 若 `f` 的同圈关系恰是 `g` 的同值关系且 `g` 满射，则圈数 = `β` 的元素个数。 -/
lemma numCycles_eq_natCard_of {f : Perm α} (g : α → β) (hg : Surjective g)
    (h : ∀ x y, f.SameCycle x y ↔ g x = g y) : numCycles f = Nat.card β := by
  unfold numCycles
  let F : Quotient (Perm.SameCycle.setoid f) → β :=
    Quotient.lift g (fun a b hab => (h a b).1 hab)
  have hF : Bijective F := by
    constructor
    · intro a b hab
      induction a using Quotient.inductionOn
      induction b using Quotient.inductionOn
      exact Quotient.sound ((h _ _).2 hab)
    · intro b
      obtain ⟨a, rfl⟩ := hg b
      exact ⟨Quotient.mk _ a, rfl⟩
  exact Nat.card_congr (Equiv.ofBijective F hF)

/-- 若 `f` 的同圈关系恰是 `g` 的同值关系，则圈数 ≤ `β` 的元素个数。 -/
lemma numCycles_le_natCard_of [Finite β] {f : Perm α} (g : α → β)
    (h : ∀ x y, f.SameCycle x y ↔ g x = g y) : numCycles f ≤ Nat.card β := by
  unfold numCycles
  let F : Quotient (Perm.SameCycle.setoid f) → β :=
    Quotient.lift g (fun a b hab => (h a b).1 hab)
  have hF : Injective F := by
    intro a b hab
    induction a using Quotient.inductionOn
    induction b using Quotient.inductionOn
    exact Quotient.sound ((h _ _).2 hab)
  exact Nat.card_le_card_of_injective F hF

end Classify

/-! ## 依次摘下一串元素 -/

section RemL

variable {α : Type*} [Fintype α] [DecidableEq α]

open Equiv.Perm

/-- 依次把 `l` 里的元素从置换的圈里摘下（摘下的元素成为不动点）。 -/
def remL (f : Perm α) : List α → Perm α
  | [] => f
  | d :: l => remL (removeFrom f d) l

@[simp] lemma remL_nil (f : Perm α) : remL f [] = f := rfl
@[simp] lemma remL_cons (f : Perm α) (d : α) (l : List α) :
    remL f (d :: l) = remL (removeFrom f d) l := rfl

lemma remL_mul (f g : Perm α) (l : List α) (hg : ∀ d ∈ l, g d = d) :
    remL f l * g = remL (f * g) l := by
  induction l generalizing f with
  | nil => rfl
  | cons d l ih =>
    rw [remL_cons, remL_cons, ih _ (fun e he => hg e (List.mem_cons_of_mem _ he)),
      removeFrom_mul (hg d List.mem_cons_self)]

lemma remL_apply_of_fixed (f : Perm α) (l : List α) {x : α} (hx : f x = x) :
    remL f l x = x := by
  induction l generalizing f with
  | nil => exact hx
  | cons d l ih => exact ih _ (removeFrom_apply_of_fixed hx)

lemma remL_apply_mem (f : Perm α) (l : List α) {x : α} (hx : x ∈ l) : remL f l x = x := by
  induction l generalizing f with
  | nil => simp at hx
  | cons d l ih =>
    rw [remL_cons]
    rcases List.mem_cons.1 hx with rfl | hx
    · exact remL_apply_of_fixed _ _ (removeFrom_apply_self f x)
    · exact ih _ hx

lemma remL_apply_not_mem (f : Perm α) (l : List α) {x : α} (hx : x ∉ l) : remL f l x ∉ l := by
  intro h
  have h1 := remL_apply_mem f l h
  have : remL f l x = x := (remL f l).injective (by rw [h1])
  rw [this] at h
  exact hx h

lemma sameCycle_remL_iff (f : Perm α) (l : List α) {x y : α} (hx : x ∉ l) (hy : y ∉ l) :
    (remL f l).SameCycle x y ↔ f.SameCycle x y := by
  induction l generalizing f with
  | nil => rfl
  | cons d l ih =>
    rw [remL_cons, ih _ (fun h => hx (List.mem_cons_of_mem _ h))
      (fun h => hy (List.mem_cons_of_mem _ h))]
    exact sameCycle_removeFrom_iff (fun h => hx (h ▸ List.mem_cons_self))
      (fun h => hy (h ▸ List.mem_cons_self))

lemma numCycles_remL (f : Perm α) (l : List α) (hl : l.Nodup)
    (h : ∀ d ∈ l, ∃ y, y ∉ l ∧ f.SameCycle d y) :
    numCycles (remL f l) = numCycles f + l.length := by
  induction l generalizing f with
  | nil => simp
  | cons d l ih =>
    rw [List.nodup_cons] at hl
    obtain ⟨y, hy, hdy⟩ := h d List.mem_cons_self
    have hyd : y ≠ d := fun e => hy (e ▸ List.mem_cons_self)
    have hfd : f d ≠ d := by
      intro e
      exact hyd (sameCycle_of_fixed e hdy)
    have h1 : numCycles (removeFrom f d) = numCycles f + 1 := numCycles_removeFrom_of_ne hfd
    have h2 : ∀ e ∈ l, ∃ y, y ∉ l ∧ (removeFrom f d).SameCycle e y := by
      intro e he
      obtain ⟨z, hz, hez⟩ := h e (List.mem_cons_of_mem _ he)
      have hed : e ≠ d := fun h' => hl.1 (h' ▸ he)
      have hzd : z ≠ d := fun h' => hz (h' ▸ List.mem_cons_self)
      exact ⟨z, fun h' => hz (List.mem_cons_of_mem _ h'),
        (sameCycle_removeFrom_iff hed hzd).2 hez⟩
    rw [remL_cons, ih _ hl.2 h2, h1, List.length_cons]
    ring

end RemL

/-! ## 网格 -/

section Grid

variable (N : ℕ) [NeZero N]

/-- 环面网格的格点。 -/
abbrev GPt := Fin 2 → ZMod N

/-- 四个方向：东、北、西、南。 -/
def dir : Fin 4 → GPt N := ![![1, 0], ![0, 1], ![-1, 0], ![0, -1]]

/-- 网格的半边：格点与方向。 -/
abbrev GDart := GPt N × Fin 4

/-- 格点相邻。 -/
def gstep (p q : GPt N) : Prop := ∃ k, q = p + dir N k

lemma fin4_add_two_add_two : ∀ k : Fin 4, k + 2 + 2 = k := by decide

lemma fin4_add_two_ne : ∀ k : Fin 4, k + 2 ≠ k := by decide

lemma dir_add_two (k : Fin 4) : dir N (k + 2) = - dir N k := by
  fin_cases k <;> ext i <;> fin_cases i <;> simp [dir]

lemma gstep_symm {p q : GPt N} (h : gstep N p q) : gstep N q p := by
  obtain ⟨k, rfl⟩ := h
  exact ⟨k + 2, by rw [dir_add_two]; abel⟩

/-- 旋转。 -/
def gσ : Perm (GDart N) := Equiv.prodCongr (Equiv.refl _) (Equiv.addRight 1)

@[simp] lemma gσ_apply (x : GDart N) : gσ N x = (x.1, x.2 + 1) := rfl

/-- 边对合（作为函数）。 -/
def gαFun (x : GDart N) : GDart N := (x.1 + dir N x.2, x.2 + 2)

lemma gαFun_involutive : Involutive (gαFun N) := by
  intro x
  simp only [gαFun, dir_add_two, fin4_add_two_add_two]
  ext <;> simp

/-- 边对合。 -/
def gα : Perm (GDart N) := Function.Involutive.toPerm (gαFun N) (gαFun_involutive N)

@[simp] lemma gα_apply (x : GDart N) : gα N x = (x.1 + dir N x.2, x.2 + 2) := rfl

lemma gα_gα (x : GDart N) : gα N (gα N x) = x := gαFun_involutive N x

/-- 环面网格的组合地图。 -/
def gridMap : CMap (GDart N) where
  σ := gσ N
  α := gα N
  α_α := gα_gα N
  α_ne := fun x h => fin4_add_two_ne x.2 (congrArg Prod.snd h)

@[simp] lemma gridMap_σ : (gridMap N).σ = gσ N := rfl
@[simp] lemma gridMap_α : (gridMap N).α = gα N := rfl

lemma gridMap_φ_apply (x : GDart N) : (gridMap N).φ x = (x.1 + dir N x.2, x.2 + 2 + 1) := rfl

/-! ### 顶点 -/

lemma fin4_val_nsmul_one : ∀ k : Fin 4, k.val • (1 : Fin 4) = k := by decide

lemma gσ_pow_apply (n : ℕ) (x : GDart N) : (gσ N ^ n) x = (x.1, x.2 + n • (1 : Fin 4)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', Perm.mul_apply, ih, gσ_apply, succ_nsmul, add_assoc]

lemma gσ_sameCycle_iff (x y : GDart N) : (gσ N).SameCycle x y ↔ x.1 = y.1 := by
  constructor
  · intro h
    obtain ⟨n, hn⟩ := sameCycle_iff_nat.1 h
    rw [gσ_pow_apply] at hn
    rw [← hn]
  · intro h
    refine sameCycle_iff_nat.2 ⟨(y.2 - x.2).val, ?_⟩
    rw [gσ_pow_apply, fin4_val_nsmul_one, add_sub_cancel]
    exact Prod.ext h rfl

lemma numCycles_gσ : numCycles (gσ N) = Nat.card (GPt N) :=
  numCycles_eq_natCard_of Prod.fst (fun p => ⟨(p, 0), rfl⟩) (gσ_sameCycle_iff N)

/-! ### 面 -/

/-- 面的代表格点：半边 `(p, k)` 所在方格的一个固定角。 -/
def fcorner : Fin 4 → GPt N := ![0, dir N 1, dir N 2 + dir N 1, dir N 2]

/-- 面的分类函数。 -/
def fface (x : GDart N) : GPt N := x.1 + fcorner N x.2

lemma dir_add_fcorner (k : Fin 4) : dir N k + fcorner N (k + 2 + 1) = fcorner N k := by
  fin_cases k <;> ext i <;> fin_cases i <;> simp [dir, fcorner]

lemma fface_φ (x : GDart N) : fface N ((gridMap N).φ x) = fface N x := by
  rw [gridMap_φ_apply]
  simp only [fface]
  rw [add_assoc, dir_add_fcorner]

lemma fface_φ_pow (n : ℕ) (x : GDart N) : fface N (((gridMap N).φ ^ n) x) = fface N x := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', Perm.mul_apply, fface_φ, ih]

lemma fin4_two_add_one : (2 : Fin 4) + 1 = 3 := by decide

lemma φ_pow_snd (n : ℕ) (x : GDart N) :
    (((gridMap N).φ ^ n) x).2 = x.2 + n • (3 : Fin 4) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', Perm.mul_apply, gridMap_φ_apply, ih, succ_nsmul, ← add_assoc,
      add_assoc _ 2 1, fin4_two_add_one]

lemma fin4_add_val_nsmul_three : ∀ k : Fin 4, k + k.val • (3 : Fin 4) = 0 := by decide

lemma φ_sameCycle_base (x : GDart N) : (gridMap N).φ.SameCycle x (fface N x, 0) := by
  refine sameCycle_iff_nat.2 ⟨x.2.val, ?_⟩
  have h2 := φ_pow_snd N x.2.val x
  rw [fin4_add_val_nsmul_three] at h2
  have h1 := fface_φ_pow N x.2.val x
  apply Prod.ext
  · rw [← h1]
    simp only [fface, h2]
    simp [fcorner]
  · exact h2

lemma φ_sameCycle_iff (x y : GDart N) : (gridMap N).φ.SameCycle x y ↔ fface N x = fface N y := by
  constructor
  · intro h
    obtain ⟨n, hn⟩ := sameCycle_iff_nat.1 h
    rw [← hn, fface_φ_pow]
  · intro h
    have h1 := φ_sameCycle_base N x
    have h2 := φ_sameCycle_base N y
    rw [h] at h1
    exact h1.trans h2.symm

lemma fface_zero (p : GPt N) : fface N (p, 0) = p := by simp [fface, fcorner]

lemma numCycles_gridMap_φ : numCycles (gridMap N).φ = Nat.card (GPt N) :=
  numCycles_eq_natCard_of (fface N) (fun p => ⟨(p, 0), fface_zero N p⟩) (φ_sameCycle_iff N)

lemma natCard_gDart : Nat.card (GDart N) = 4 * Nat.card (GPt N) := by
  rw [Nat.card_prod, Nat.card_eq_fintype_card (α := Fin 4), Fintype.card_fin, mul_comm]

/-- `N ≥ 2` 时同一格点处方向 `0`、`1` 的两个半边不在同一个面上。 -/
lemma not_φ_sameCycle_zero_one (hN : 2 ≤ N) (p : GPt N) :
    ¬ (gridMap N).φ.SameCycle (p, 0) (p, 1) := by
  intro h
  rw [φ_sameCycle_iff] at h
  have hnt : Nontrivial (ZMod N) := ZMod.nontrivial_iff.2 (by omega)
  have h1 := congrFun h 1
  simp [fface, fcorner, dir] at h1

/-! ### 网格连通 -/

lemma gstep_reach_nsmul (p : GPt N) (k : Fin 4) (n : ℕ) :
    Relation.ReflTransGen (gstep N) p (p + n • dir N k) := by
  induction n with
  | zero => simp only [zero_nsmul, add_zero]; exact Relation.ReflTransGen.refl
  | succ n ih =>
    refine ih.tail ⟨k, ?_⟩
    rw [succ_nsmul, add_assoc]

lemma gstep_reach (p q : GPt N) : Relation.ReflTransGen (gstep N) p q := by
  have h1 := gstep_reach_nsmul N p 0 (q 0 - p 0).val
  have h2 := gstep_reach_nsmul N (p + (q 0 - p 0).val • dir N 0) 1 (q 1 - p 1).val
  have heq : p + (q 0 - p 0).val • dir N 0 + (q 1 - p 1).val • dir N 1 = q := by
    ext i
    fin_cases i <;> simp [dir, Matrix.vecHead, Matrix.vecTail] <;> abel
  rw [heq] at h2
  exact h1.trans h2

end Grid

end GNW.Bridge
