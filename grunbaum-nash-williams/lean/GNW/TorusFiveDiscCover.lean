module

public import GNW.TorusFiveDiscQuot
public import GNW.EmbeddingPGraph
public import GNW.DiscFourMap

@[expose] public section

/-!
# 普覆的有限连通子图是平面图

普覆的半边是 `D × ℤ²`（见 `TorusCoords.cover`），顶点记作 `(M.vert d, z)`。对普覆中一组有限的、对 `α`
封闭、连通的半边 `K`，存在顶点集为 `K` 的顶点、相邻关系恰为 `K` 中的边的平面图（`PGraph`，带 Jordan 性质）。

证明：取大素数 `L` 与远处的平移 `w`，`K`、`K + w` 都单射地落到商环面 `quotMap τ L`（`ψ = −2`）中，且没有
公共顶点；删去其余的边（`exists_sphere`），两份中有一份作为子地图是球面，它是简单地图，`toPGraph` 给出
Jordan 性质，再沿单射搬回普覆的顶点。
-/

open Equiv Function

namespace GNW

namespace FiveDisc

open Equiv.Perm CMap

set_option linter.unusedSectionVars false
set_option linter.deprecated false

variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D} (τ : M.TorusCoords)

/-- 普覆半边的尾。 -/
def cvert (M : CMap D) (q : D × ℤ × ℤ) : M.Vertex × ℤ × ℤ := (M.vert q.1, q.2)

/-- 普覆的边对合。 -/
def cα (q : D × ℤ × ℤ) : D × ℤ × ℤ := (M.α q.1, q.2 + τ.ω q.1)

lemma cα_cα (q : D × ℤ × ℤ) : cα τ (cα τ q) = q := by
  rcases q with ⟨d, z⟩
  simp [cα, τ.ω_α]

/-- 普覆的一步（`σ` 或 `α`）。 -/
def cstep (p q : D × ℤ × ℤ) : Prop := q = (M.σ p.1, p.2) ∨ q = cα τ p

/-- 平移。 -/
def cshift (w : ℤ × ℤ) (q : D × ℤ × ℤ) : D × ℤ × ℤ := (q.1, q.2 + w)

/-- 模 `L`。 -/
def red (L : ℕ) (q : D × ℤ × ℤ) : D × QA L := (q.1, castZ L q.2)

lemma red_cα (L : ℕ) [NeZero L] (q : D × ℤ × ℤ) :
    red L (cα τ q) = (quotMap τ L).α (red L q) := by
  simp [red, cα]

lemma red_cstep (L : ℕ) [NeZero L] {p q : D × ℤ × ℤ} (h : cstep τ p q) :
    (quotMap τ L).step (red L p) (red L q) := by
  rcases h with rfl | rfl
  · left; rfl
  · right; exact red_cα τ L p

lemma red_reach (L : ℕ) [NeZero L] {p q : D × ℤ × ℤ} (h : Relation.ReflTransGen (cstep τ) p q) :
    Relation.ReflTransGen (quotMap τ L).step (red L p) (red L q) := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hst ih => exact ih.tail (red_cstep τ L hst)

lemma rtg_mono {α : Type*} {r p : α → α → Prop} (h : ∀ a b, r a b → p a b) {a b : α}
    (hab : Relation.ReflTransGen r a b) : Relation.ReflTransGen p a b := by
  induction hab with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ h' ih => exact ih.tail (h _ _ h')

/-! ## 模 `L` 的单射 -/

lemma int_eq_of_cast_eq {L : ℕ} {a b : ℤ} (h : (a : ZMod L) = (b : ZMod L))
    (hab : |a - b| < L) : a = b := by
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at h
  have h' : (L : ℤ) ∣ a - b := by
    have := dvd_neg.2 h; simpa using this
  have : a - b = 0 := by
    by_contra hne
    have := Int.le_of_dvd (abs_pos.2 hne) ((dvd_abs _ _).2 h')
    linarith
  linarith

lemma castZ_inj {L : ℕ} {z z' : ℤ × ℤ} (h : castZ L z = castZ L z') (h1 : |z.1 - z'.1| < L)
    (h2 : |z.2 - z'.2| < L) : z = z' := by
  have e1 := congrArg Prod.fst h
  have e2 := congrArg Prod.snd h
  simp only [castZ] at e1 e2
  exact Prod.ext (int_eq_of_cast_eq e1 h1) (int_eq_of_cast_eq e2 h2)

/-! ## 主定理 -/

lemma quotMap_sameCycle_iff (L : ℕ) [NeZero L] (p q : D × QA L) :
    (quotMap τ L).σ.SameCycle p q ↔ M.σ.SameCycle p.1 q.1 ∧ p.2 = q.2 :=
  sameCycle_prodCongr_iff M.σ p q

set_option maxHeartbeats 1600000 in
/-- **普覆的有限连通子图是平面图**。 -/
theorem exists_coverPGraph (hM : M.IsTorus) (hS : M.IsSimple) {d₁ d₂ : D} {v₁ v₂ : ℤ × ℤ}
    (hdet : det v₁ v₂ ≠ 0)
    (h₁ : Relation.ReflTransGen (cstep τ) (d₁, 0) (d₁, v₁))
    (h₂ : Relation.ReflTransGen (cstep τ) (d₂, 0) (d₂, v₂))
    (K : Finset (D × ℤ × ℤ)) (hKne : K.Nonempty) (hKα : ∀ q ∈ K, cα τ q ∈ K)
    (hKconn : ∀ q ∈ K, ∀ q' ∈ K,
      Relation.ReflTransGen (fun a b => b ∈ K ∧ (cvert M a = cvert M b ∨ b = cα τ a)) q q') :
    ∃ P : PGraph (M.Vertex × ℤ × ℤ), P.verts = K.image (cvert M) ∧
      ∀ x y, P.adj x y ↔ ∃ q ∈ K, cvert M q = x ∧ cvert M (cα τ q) = y := by
  classical
  -- 界与参数
  obtain ⟨B, hB⟩ : ∃ B : ℕ, ∀ q ∈ K, |q.2.1| ≤ B ∧ |q.2.2| ≤ B := by
    refine ⟨∑ q ∈ K, (q.2.1.natAbs + q.2.2.natAbs), fun q hq => ?_⟩
    have hle := Finset.single_le_sum (f := fun q : D × ℤ × ℤ => q.2.1.natAbs + q.2.2.natAbs)
      (fun _ _ => Nat.zero_le _) hq
    constructor
    · rw [Int.abs_eq_natAbs]; exact_mod_cast (Nat.le_add_right _ _).trans hle
    · rw [Int.abs_eq_natAbs]; exact_mod_cast (Nat.le_add_left _ _).trans hle
  set W : ℤ := 2 * B + 1 with hW
  set w : ℤ × ℤ := (W, 0) with hw
  obtain ⟨L, hLge, hLp⟩ := Nat.exists_infinite_primes (4 * B + 3 + (det v₁ v₂).natAbs)
  haveI : Fact L.Prime := ⟨hLp⟩
  haveI : NeZero L := ⟨hLp.ne_zero⟩
  have hLB : (4 * B + 3 : ℤ) ≤ L := by exact_mod_cast (Nat.le_add_right _ _).trans hLge
  have hLdet : |det v₁ v₂| < L := by
    have : ((det v₁ v₂).natAbs : ℤ) < L := by
      exact_mod_cast (lt_of_lt_of_le (by omega) hLge)
    rwa [Int.abs_eq_natAbs]
  -- 两份
  set S : Fin 2 → ℤ × ℤ := fun i => if i = 0 then 0 else w with hSdef
  set U : Fin 2 → Finset (D × QA L) := fun i => K.image (fun q => red L (cshift (S i) q)) with hU
  have hmemU : ∀ i p, p ∈ U i ↔ ∃ q ∈ K, red L (cshift (S i) q) = p := by
    intro i p; simp [hU]
  set κ : D × QA L → Fin 3 := fun p => if p ∈ U 0 then 0 else if p ∈ U 1 then 1 else 2 with hκ
  -- 位置的界
  have hpos : ∀ i (q : D × ℤ × ℤ), q ∈ K →
      |(q.2 + S i).1 - (S i).1| ≤ B ∧ |(q.2 + S i).2| ≤ B := by
    intro i q hq
    have := hB q hq
    constructor
    · simp only [Prod.fst_add, add_sub_cancel_right]; exact this.1
    · fin_cases i <;> simp [hSdef, hw, this.2]
  -- 同一份中，模 `L` 相同的位置相同
  have hinj : ∀ i (q q' : D × ℤ × ℤ), q ∈ K → q' ∈ K →
      castZ L (q.2 + S i) = castZ L (q'.2 + S i) → q.2 = q'.2 := by
    intro i q q' hq hq' h
    have hb := hB q hq
    have hb' := hB q' hq'
    have := castZ_inj h (by
        simp only [Prod.fst_add]
        rw [show q.2.1 + (S i).1 - (q'.2.1 + (S i).1) = q.2.1 - q'.2.1 by ring]
        have := abs_sub (q.2.1) (q'.2.1)
        linarith [hb.1, hb'.1])
      (by
        simp only [Prod.snd_add]
        rw [show q.2.2 + (S i).2 - (q'.2.2 + (S i).2) = q.2.2 - q'.2.2 by ring]
        have := abs_sub (q.2.2) (q'.2.2)
        linarith [hb.2, hb'.2])
    simpa using this
  -- 两份没有公共的位置
  have hdisj : ∀ (q q' : D × ℤ × ℤ), q ∈ K → q' ∈ K → castZ L q.2 ≠ castZ L (q'.2 + w) := by
    intro q q' hq hq' h
    have e1 := congrArg Prod.fst h
    simp only [castZ, Prod.fst_add, hw] at e1
    rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at e1
    have hb := hB q hq
    have hb' := hB q' hq'
    have hlo : (0 : ℤ) < q'.2.1 + W - q.2.1 := by
      have := neg_abs_le q'.2.1; have := le_abs_self q.2.1; linarith
    have hhi : q'.2.1 + W - q.2.1 < L := by
      have := le_abs_self q'.2.1; have := neg_abs_le q.2.1; linarith
    have := Int.le_of_dvd hlo e1
    linarith
  -- 两份不交
  have hS0 : S 0 = 0 := by simp [hSdef]
  have hS1 : S 1 = w := by simp [hSdef]
  have hU01 : ∀ p, p ∈ U 0 → p ∉ U 1 := by
    intro p h0 h1
    obtain ⟨q, hq, rfl⟩ := (hmemU 0 p).1 h0
    obtain ⟨q', hq', hq'e⟩ := (hmemU 1 _).1 h1
    have e2 := congrArg Prod.snd hq'e
    simp only [red, cshift, hS0, hS1, add_zero] at e2
    exact hdisj q q' hq hq' e2.symm
  have hκval : ∀ p, κ p = if p ∈ U 0 then 0 else if p ∈ U 1 then 1 else 2 := fun p => rfl
  have hκ0 : ∀ p, κ p = 0 ↔ p ∈ U 0 := by
    intro p
    rw [hκval]
    by_cases h0 : p ∈ U 0
    · rw [if_pos h0]; exact ⟨fun _ => h0, fun _ => rfl⟩
    · rw [if_neg h0]
      refine ⟨fun h => ?_, fun h => absurd h h0⟩
      by_cases h1 : p ∈ U 1
      · rw [if_pos h1] at h; exact absurd h (by decide)
      · rw [if_neg h1] at h; exact absurd h (by decide)
  have hκ1 : ∀ p, κ p = 1 ↔ p ∈ U 1 := by
    intro p
    rw [hκval]
    by_cases h0 : p ∈ U 0
    · rw [if_pos h0]; exact ⟨fun h => absurd h (by decide), fun h => absurd h (hU01 p h0)⟩
    · rw [if_neg h0]
      by_cases h1 : p ∈ U 1
      · rw [if_pos h1]; exact ⟨fun _ => h1, fun _ => rfl⟩
      · rw [if_neg h1]; exact ⟨fun h => absurd h (by decide), fun h => absurd h h1⟩
  have hκ2 : ∀ p, κ p ≠ 2 ↔ p ∈ U 0 ∨ p ∈ U 1 := by
    intro p
    rw [hκval]
    by_cases h0 : p ∈ U 0
    · rw [if_pos h0]; exact ⟨fun _ => Or.inl h0, fun _ => by decide⟩
    · rw [if_neg h0]
      by_cases h1 : p ∈ U 1
      · rw [if_pos h1]; exact ⟨fun _ => Or.inr h1, fun _ => by decide⟩
      · rw [if_neg h1]
        exact ⟨fun h => absurd rfl h, fun h => (h.elim (fun h => absurd h h0) (fun h => absurd h h1))⟩
  -- `red ∘ cshift` 在每一份上单射
  have hred_inj : ∀ i (q q' : D × ℤ × ℤ), q ∈ K → q' ∈ K →
      red L (cshift (S i) q) = red L (cshift (S i) q') → q = q' := by
    intro i q q' hq hq' h
    have e1 := congrArg Prod.fst h
    have e2 := congrArg Prod.snd h
    simp only [red, cshift] at e1 e2
    exact Prod.ext e1 (hinj i q q' hq hq' e2)
  -- `U` 对 `α` 封闭
  have hcα_shift : ∀ s (q : D × ℤ × ℤ), cα τ (cshift s q) = cshift s (cα τ q) := by
    intro s q; simp [cα, cshift]; abel
  have hUα : ∀ i p, p ∈ U i → (quotMap τ L).α p ∈ U i := by
    intro i p hp
    obtain ⟨q, hq, rfl⟩ := (hmemU i p).1 hp
    rw [hmemU]
    exact ⟨cα τ q, hKα q hq, by rw [← hcα_shift, red_cα]⟩
  have hUα' : ∀ i p, (quotMap τ L).α p ∈ U i ↔ p ∈ U i := by
    intro i p
    refine ⟨fun h => ?_, hUα i p⟩
    have := hUα i _ h
    rwa [(quotMap τ L).α_α] at this
  have hκα : ∀ p, κ ((quotMap τ L).α p) = κ p := by
    intro p; rw [hκval, hκval]; simp only [hUα']
  -- 同一顶点不跨两份
  have hκσ : ∀ a b, (quotMap τ L).σ.SameCycle a b → κ a ≠ 2 → κ b ≠ 2 → κ a = κ b := by
    intro a b hab ha hb
    have hab' := (quotMap_sameCycle_iff τ L a b).1 hab
    rw [hκ2] at ha hb
    have cross : ∀ a b, (quotMap τ L).σ.SameCycle a b → a ∈ U 0 → b ∈ U 1 → False := by
      intro a b hab h0 h1
      have hab'' := (quotMap_sameCycle_iff τ L a b).1 hab
      obtain ⟨q, hq, rfl⟩ := (hmemU 0 a).1 h0
      obtain ⟨q', hq', rfl⟩ := (hmemU 1 b).1 h1
      have e2 := hab''.2
      simp only [red, cshift, hS0, hS1, add_zero] at e2
      exact hdisj q q' hq hq' e2
    rcases ha with ha | ha <;> rcases hb with hb | hb
    · rw [(hκ0 a).2 ha, (hκ0 b).2 hb]
    · exact (cross a b hab ha hb).elim
    · exact (cross b a hab.symm hb ha).elim
    · rw [(hκ1 a).2 ha, (hκ1 b).2 hb]
  -- 每一份连通
  have hstep_red : ∀ i (a b : D × ℤ × ℤ), b ∈ K → (cvert M a = cvert M b ∨ b = cα τ a) →
      ((quotMap τ L).σ.SameCycle (red L (cshift (S i) a)) (red L (cshift (S i) b)) ∨
        red L (cshift (S i) b) = (quotMap τ L).α (red L (cshift (S i) a))) := by
    intro i a b _ h
    rcases h with h | rfl
    · left
      rw [quotMap_sameCycle_iff]
      simp only [cvert, Prod.mk.injEq] at h
      refine ⟨(M.vert_eq_iff _ _).1 h.1, ?_⟩
      simp [red, cshift, h.2]
    · right; rw [← red_cα, hcα_shift]
  have hconnU : ∀ i (q q' : D × ℤ × ℤ), q ∈ K → q' ∈ K →
      Relation.ReflTransGen (fun x y => y ∈ U i ∧ ((quotMap τ L).σ.SameCycle x y ∨
        y = (quotMap τ L).α x)) (red L (cshift (S i) q)) (red L (cshift (S i) q')) := by
    intro i q q' hq hq'
    have := hKconn q hq q' hq'
    clear hq'
    induction this with
    | refl => exact Relation.ReflTransGen.refl
    | @tail a b _ hst ih =>
      refine ih.tail ⟨(hmemU i _).2 ⟨b, hst.1, rfl⟩, hstep_red i a b hst.1 hst.2⟩
  have hconn : ∀ i : Fin 3, i ≠ 2 → ∀ a b, κ a = i → κ b = i →
      Relation.ReflTransGen (fun x y => κ y = i ∧ ((quotMap τ L).σ.SameCycle x y ∨
        y = (quotMap τ L).α x)) a b := by
    intro i hi a b ha hb
    have hcases : (i = 0 ∧ ∀ p, κ p = i ↔ p ∈ U 0) ∨ (i = 1 ∧ ∀ p, κ p = i ↔ p ∈ U 1) := by
      fin_cases i
      · exact Or.inl ⟨rfl, hκ0⟩
      · exact Or.inr ⟨rfl, hκ1⟩
      · exact absurd rfl hi
    rcases hcases with ⟨-, hiU⟩ | ⟨-, hiU⟩
    · obtain ⟨q, hq, rfl⟩ := (hmemU 0 a).1 ((hiU a).1 ha)
      obtain ⟨q', hq', rfl⟩ := (hmemU 0 b).1 ((hiU b).1 hb)
      refine rtg_mono ?_ (hconnU 0 q q' hq hq')
      intro x y h; exact ⟨(hiU y).2 h.1, h.2⟩
    · obtain ⟨q, hq, rfl⟩ := (hmemU 1 a).1 ((hiU a).1 ha)
      obtain ⟨q', hq', rfl⟩ := (hmemU 1 b).1 ((hiU b).1 hb)
      refine rtg_mono ?_ (hconnU 1 q q' hq hq')
      intro x y h; exact ⟨(hiU y).2 h.1, h.2⟩
  have hne : ∀ i : Fin 3, i ≠ 2 → ∃ a, κ a = i := by
    intro i hi
    obtain ⟨q, hq⟩ := hKne
    fin_cases i
    · exact ⟨_, (hκ0 _).2 ((hmemU 0 _).2 ⟨q, hq, rfl⟩)⟩
    · exact ⟨_, (hκ1 _).2 ((hmemU 1 _).2 ⟨q, hq, rfl⟩)⟩
    · exact absurd rfl hi
  -- 商环面的 `ψ`
  have hloopM : ∀ d, ¬ M.σ.SameCycle d (M.α d) := by
    intro d h
    exact hS.head_ne d ((M.vert_eq_iff _ _).2 h).symm
  have hdetL : IsUnit (((det v₁ v₂ : ℤ) : ZMod L)) := by
    rw [isUnit_iff_ne_zero]
    intro h0
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h0
    have := Int.le_of_dvd (abs_pos.2 hdet) ((dvd_abs _ _).2 h0)
    linarith
  have hr₁ := red_reach τ L h₁
  have hr₂ := red_reach τ L h₂
  simp only [red, castZ_zero] at hr₁ hr₂
  have hψ := quotMap_psi τ L hM hdetL hr₁ hr₂
  obtain ⟨i, hi2, N, hNs, hNα, hNsc⟩ := exists_sphere (quotMap τ L).σ (quotMap τ L).α
    (quotMap τ L).α_α (quotMap τ L).α_ne (quotMap_noLoop τ L hloopM) (by rw [hψ])
    κ hκα hκσ hconn hne
  -- 选出对应的那一份
  obtain ⟨j, hj⟩ : ∃ j : Fin 2, ∀ p, κ p = i ↔ p ∈ U j := by
    fin_cases i
    · exact ⟨0, hκ0⟩
    · exact ⟨1, hκ1⟩
    · exact absurd rfl hi2
  -- 子地图是简单地图
  have hNvert : ∀ a b, N.vert a = N.vert b ↔ (quotMap τ L).σ.SameCycle a.1 b.1 := by
    intro a b; rw [N.vert_eq_iff]; exact hNsc a b
  have hNS : N.IsSimple := by
    refine ⟨fun a h => ?_, fun a b h1 h2 => ?_⟩
    · rw [head, hNvert, hNα] at h
      exact quotMap_noLoop τ L hloopM a.1 h.symm
    · rw [hNvert] at h1
      rw [head, head, hNvert, hNα, hNα] at h2
      have e1 := (quotMap_sameCycle_iff τ L _ _).1 h1
      have e2 := (quotMap_sameCycle_iff τ L _ _).1 h2
      have hd : a.1.1 = b.1.1 := hS.eq_of_vert_head _ _ ((M.vert_eq_iff _ _).2 e1.1)
        ((M.vert_eq_iff _ _).2 e2.1)
      exact Subtype.ext (Prod.ext hd e1.2)
  -- 取回普覆中的半边
  have hpick : ∀ a : {p // κ p = i}, ∃ q ∈ K, red L (cshift (S j) q) = a.1 :=
    fun a => (hmemU j a.1).1 ((hj a.1).1 a.2)
  choose qa hqaK hqa using hpick
  have hqa_eq : ∀ a (q : D × ℤ × ℤ), q ∈ K → red L (cshift (S j) q) = a.1 → qa a = q :=
    fun a q hq h => hred_inj j _ _ (hqaK a) hq ((hqa a).trans h.symm)
  have hcv_iff : ∀ a b : {p // κ p = i}, cvert M (qa a) = cvert M (qa b) ↔ N.vert a = N.vert b := by
    intro a b
    rw [hNvert, ← hqa a, ← hqa b, quotMap_sameCycle_iff]
    simp only [cvert, red, cshift, Prod.mk.injEq, M.vert_eq_iff]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h1, by rw [h2]⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1, hinj j _ _ (hqaK a) (hqaK b) h2⟩
  let lv : N.Vertex → M.Vertex × ℤ × ℤ :=
    Quotient.lift (fun a => cvert M (qa a)) (fun a b h => (hcv_iff a b).2 (Quotient.sound h))
  have hlv : ∀ a, lv (N.vert a) = cvert M (qa a) := fun a => rfl
  have hlv_inj : Set.InjOn lv ↑(N.toPGraph hNS hNs).verts := by
    intro u _ v _ h
    obtain ⟨a, rfl⟩ := N.vert_surjective u
    obtain ⟨b, rfl⟩ := N.vert_surjective v
    rw [hlv, hlv] at h
    exact (hcv_iff a b).1 h
  -- `α` 对应
  have hqa_α : ∀ a, qa (N.α a) = cα τ (qa a) := by
    intro a
    refine hqa_eq _ _ (hKα _ (hqaK a)) ?_
    rw [← hcα_shift, red_cα, hqa a, hNα]
  refine ⟨(N.toPGraph hNS hNs).mapOn lv hlv_inj, ?_, ?_⟩
  · ext x
    rw [PGraph.mapOn_mem_verts_iff, Finset.mem_image]
    constructor
    · rintro ⟨u, -, rfl⟩
      obtain ⟨a, rfl⟩ := N.vert_surjective u
      exact ⟨qa a, hqaK a, (hlv a).symm⟩
    · rintro ⟨q, hq, rfl⟩
      have hp : κ (red L (cshift (S j) q)) = i := (hj _).2 ((hmemU j _).2 ⟨q, hq, rfl⟩)
      refine ⟨N.vert ⟨_, hp⟩, Finset.mem_univ _, ?_⟩
      rw [hlv, hqa_eq ⟨_, hp⟩ q hq rfl]
  · intro x y
    rw [PGraph.mapOn_adj]
    simp only [toPGraph_adj]
    constructor
    · rintro ⟨u, v, rfl, rfl, d, rfl, rfl⟩
      refine ⟨qa d, hqaK d, (hlv d).symm, ?_⟩
      rw [head, hlv, hqa_α]
    · rintro ⟨q, hq, rfl, rfl⟩
      have hp : κ (red L (cshift (S j) q)) = i := (hj _).2 ((hmemU j _).2 ⟨q, hq, rfl⟩)
      set a : {p // κ p = i} := ⟨_, hp⟩
      have ha : qa a = q := hqa_eq a q hq rfl
      refine ⟨N.vert a, N.head a, by rw [hlv, ha], ?_, a, rfl, rfl⟩
      rw [head, hlv, hqa_α, ha]

end FiveDisc

end GNW
