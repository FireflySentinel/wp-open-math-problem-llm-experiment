module

public import GNW.TorusFiveDiscSub
public import GNW.TorusHomology

@[expose] public section

/-!
# 有限商环面：普覆模 `Lℤ²`

`quotMap τ L`：半边 `D × (ZMod L)²`，`σ (d, a) = (σ d, a)`，`α (d, a) = (α d, a + ω d)`。

* `quotMap_euler`：顶点、边、面都恰是原来的 `L²` 倍（面经面势共轭成 `φ × id`），故 `χ = 0`。
* `quotMap_connected`：原地图连通，且有两个闭途径，其类 `v₁, v₂` 的行列式模 `L` 可逆，则连通。
* `quotMap_psi`：于是 `ψ = −2`。
-/

open Equiv Function

namespace GNW

namespace FiveDisc

open Equiv.Perm CMap

set_option linter.unusedSectionVars false
set_option linter.deprecated false

/-! ## 积置换的圈数 -/

section Prod

variable {X A : Type*} [Fintype X] [DecidableEq X] [Fintype A] [DecidableEq A]

/-- `f × id`。 -/
abbrev prodPerm (A : Type*) (f : Perm X) : Perm (X × A) := Equiv.prodCongr f (Equiv.refl A)

lemma prodCongr_refl_pow (f : Perm X) (n : ℕ) (p : X × A) :
    ((prodPerm A f) ^ n) p = ((f ^ n) p.1, p.2) := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', Perm.mul_apply, ih, pow_succ', Perm.mul_apply]; rfl

lemma sameCycle_prodCongr_iff (f : Perm X) (p q : X × A) :
    (prodPerm A f).SameCycle p q ↔ f.SameCycle p.1 q.1 ∧ p.2 = q.2 := by
  rw [sameCycle_iff_nat, sameCycle_iff_nat]
  constructor
  · rintro ⟨n, hn⟩
    rw [prodCongr_refl_pow] at hn
    have e1 := congrArg Prod.fst hn
    have e2 := congrArg Prod.snd hn
    exact ⟨⟨n, e1⟩, e2⟩
  · rintro ⟨⟨n, hn⟩, h2⟩
    exact ⟨n, by rw [prodCongr_refl_pow, hn, h2]⟩

theorem numCycles_prodCongr_refl (f : Perm X) :
    numCycles (prodPerm A f) = numCycles f * Fintype.card A := by
  classical
  unfold numCycles
  rw [← Nat.card_eq_fintype_card (α := A), ← Nat.card_prod]
  let Φ : Quotient (SameCycle.setoid (prodPerm A f)) →
      Quotient (SameCycle.setoid f) × A :=
    Quotient.lift (fun p : X × A => (Quotient.mk (SameCycle.setoid f) p.1, p.2))
      (fun p q h => by
        have h' := (sameCycle_prodCongr_iff f p q).1 h
        exact Prod.ext (Quotient.sound h'.1) h'.2)
  apply Nat.card_eq_of_bijective Φ
  constructor
  · intro q q' h
    induction q using Quotient.inductionOn with
    | h p =>
      induction q' using Quotient.inductionOn with
      | h p' =>
        have h' : ((Quotient.mk (SameCycle.setoid f) p.1, p.2) : Quotient (SameCycle.setoid f) × A) =
            (Quotient.mk (SameCycle.setoid f) p'.1, p'.2) := h
        have e1 := congrArg Prod.fst h'
        have e2 := congrArg Prod.snd h'
        have h1 : f.SameCycle p.1 p'.1 := Quotient.exact e1
        have h2 : p.2 = p'.2 := e2
        exact Quotient.sound ((sameCycle_prodCongr_iff f p p').2 ⟨h1, h2⟩)
  · rintro ⟨q, a⟩
    induction q using Quotient.inductionOn with
    | h x => exact ⟨Quotient.mk _ (x, a), rfl⟩

end Prod

/-! ## 商环面 -/

/-- 坐标群。 -/
abbrev QA (L : ℕ) := ZMod L × ZMod L

/-- 整坐标模 `L`。 -/
def castZ (L : ℕ) (z : ℤ × ℤ) : QA L := ((z.1 : ZMod L), (z.2 : ZMod L))

@[simp] lemma castZ_add (L : ℕ) (z w : ℤ × ℤ) : castZ L (z + w) = castZ L z + castZ L w := by
  simp [castZ]

@[simp] lemma castZ_neg (L : ℕ) (z : ℤ × ℤ) : castZ L (-z) = -castZ L z := by
  simp [castZ]

@[simp] lemma castZ_sub (L : ℕ) (z w : ℤ × ℤ) : castZ L (z - w) = castZ L z - castZ L w := by
  simp [castZ]

@[simp] lemma castZ_zero (L : ℕ) : castZ L 0 = 0 := by simp [castZ]

variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D} (τ : M.TorusCoords) (L : ℕ)
  [NeZero L]

/-- 商环面的边对合。 -/
def quotα : Perm (D × QA L) where
  toFun p := (M.α p.1, p.2 + castZ L (τ.ω p.1))
  invFun p := (M.α p.1, p.2 + castZ L (τ.ω p.1))
  left_inv p := by
    rcases p with ⟨d, a⟩
    simp [τ.ω_α]
  right_inv p := by
    rcases p with ⟨d, a⟩
    simp [τ.ω_α]

@[simp] lemma quotα_apply (p : D × QA L) :
    quotα τ L p = (M.α p.1, p.2 + castZ L (τ.ω p.1)) := rfl

/-- 普覆模 `Lℤ²`。 -/
def quotMap : CMap (D × QA L) where
  σ := prodPerm (QA L) M.σ
  α := quotα τ L
  α_α p := by
    rcases p with ⟨d, a⟩
    simp [τ.ω_α]
  α_ne p h := M.α_ne p.1 (congrArg Prod.fst h)

@[simp] lemma quotMap_σ_apply (p : D × QA L) : (quotMap τ L).σ p = (M.σ p.1, p.2) := rfl

@[simp] lemma quotMap_α_apply (p : D × QA L) :
    (quotMap τ L).α p = (M.α p.1, p.2 + castZ L (τ.ω p.1)) := rfl

lemma quotMap_φ_apply (p : D × QA L) :
    (quotMap τ L).φ p = (M.φ p.1, p.2 + castZ L (τ.ω p.1)) := rfl

/-! ### Euler 示性数 -/

theorem quotMap_numV : (quotMap τ L).numV = M.numV * Fintype.card (QA L) := by
  rw [numV_eq, numV_eq]
  exact numCycles_prodCongr_refl M.σ

theorem quotMap_numE : (quotMap τ L).numE = M.numE * Fintype.card (QA L) := by
  have h1 := (quotMap τ L).two_mul_numE
  have h2 := M.two_mul_numE
  rw [Fintype.card_prod] at h1
  rw [← h2] at h1
  have : 2 * (quotMap τ L).numE = 2 * (M.numE * Fintype.card (QA L)) := by
    rw [h1]; ring
  omega

theorem quotMap_numF : (quotMap τ L).numF = M.numF * Fintype.card (QA L) := by
  obtain ⟨G, hG⟩ := τ.exists_facePotential
  let Θ : Perm (D × QA L) :=
    { toFun := fun p => (p.1, p.2 - castZ L (G p.1))
      invFun := fun p => (p.1, p.2 + castZ L (G p.1))
      left_inv := fun p => by simp
      right_inv := fun p => by simp }
  have hcomm : ∀ p, Θ ((quotMap τ L).φ p) = (prodPerm (QA L) M.φ) (Θ p) := by
    rintro ⟨d, a⟩
    simp only [Θ, quotMap_φ_apply, Equiv.coe_fn_mk, Equiv.prodCongr_apply, Prod.map,
      Equiv.coe_refl, id_eq, hG, castZ_add]
    congr 1
    abel
  have := numCycles_semiconj (f := prodPerm (QA L) M.φ)
    (g := (quotMap τ L).φ) (ι := Θ) Θ.injective hcomm (fun _ => True)
    (fun x => ⟨fun _ => Θ.surjective x, fun _ => trivial⟩) (fun x h => absurd trivial h)
  rw [numF_eq, numF_eq, ← numCycles_prodCongr_refl M.φ, this]
  simp

theorem quotMap_euler (hM : M.euler = 0) : (quotMap τ L).euler = 0 := by
  unfold euler at hM ⊢
  rw [quotMap_numV, quotMap_numE, quotMap_numF]
  push_cast
  have : ((M.numV : ℤ) - M.numE + M.numF) * Fintype.card (QA L) = 0 := by rw [hM]; ring
  linarith

/-! ### 连通 -/

lemma quotMap_step_shift {p q : D × QA L} (h : (quotMap τ L).step p q) (c : QA L) :
    (quotMap τ L).step (p.1, p.2 + c) (q.1, q.2 + c) := by
  rcases h with rfl | rfl
  · left; rfl
  · right
    simp only [quotMap_α_apply]
    ext <;> simp [add_right_comm]

lemma quotMap_reach_shift {p q : D × QA L}
    (h : Relation.ReflTransGen (quotMap τ L).step p q) (c : QA L) :
    Relation.ReflTransGen (quotMap τ L).step (p.1, p.2 + c) (q.1, q.2 + c) := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hst ih => exact ih.tail (quotMap_step_shift τ L hst c)

lemma quotMap_lift_reach {d e : D} (h : Relation.ReflTransGen M.step d e) (a : QA L) :
    ∃ b, Relation.ReflTransGen (quotMap τ L).step (d, a) (e, b) := by
  induction h with
  | refl => exact ⟨a, Relation.ReflTransGen.refl⟩
  | @tail u v _ hst ih =>
    obtain ⟨b, hb⟩ := ih
    rcases hst with rfl | rfl
    · exact ⟨b, hb.tail (Or.inl rfl)⟩
    · exact ⟨b + castZ L (τ.ω u), hb.tail (Or.inr rfl)⟩

/-- 坐标的行列式（模 `L`）。 -/
def detQ (u w : QA L) : ZMod L := u.1 * w.2 - u.2 * w.1

lemma detQ_castZ (v w : ℤ × ℤ) : detQ L (castZ L v) (castZ L w) = ((det v w : ℤ) : ZMod L) := by
  simp [detQ, castZ, det]

lemma cramer (u w c : QA L) : detQ L c w • u + detQ L u c • w = detQ L u w • c := by
  ext <;> simp [detQ] <;> ring

theorem quotMap_connected (hM : M.Connected) {d₁ d₂ : D} {v₁ v₂ : ℤ × ℤ}
    (hdet : IsUnit (((det v₁ v₂ : ℤ) : ZMod L)))
    (h₁ : Relation.ReflTransGen (quotMap τ L).step (d₁, 0) (d₁, castZ L v₁))
    (h₂ : Relation.ReflTransGen (quotMap τ L).step (d₂, 0) (d₂, castZ L v₂)) :
    (quotMap τ L).Connected := by
  set R := Relation.ReflTransGen (quotMap τ L).step with hR
  -- 每个半边都能在原位加 `v₁`、`v₂`
  have hgen : ∀ (d₀ : D) (v : ℤ × ℤ), R (d₀, 0) (d₀, castZ L v) →
      ∀ (e : D) (a : QA L), R (e, a) (e, a + castZ L v) := by
    intro d₀ v hv e a
    obtain ⟨δ, hδ⟩ := quotMap_lift_reach τ L (hM e d₀) a
    have h1 := quotMap_reach_shift τ L hv δ
    simp only [zero_add] at h1
    have h2 := quotMap_reach_shift τ L ((quotMap τ L).reflTransGen_symm hδ) (castZ L v)
    simp only at h2
    rw [add_comm (castZ L v) δ] at h1
    exact (hδ.trans h1).trans h2
  have hmul : ∀ (e : D) (a : QA L) (n m : ℕ),
      R (e, a) (e, a + n • castZ L v₁ + m • castZ L v₂) := by
    intro e a n m
    induction n with
    | zero =>
      induction m with
      | zero => simpa using Relation.ReflTransGen.refl
      | succ m ih =>
        refine ih.trans ?_
        have := hgen d₂ v₂ h₂ e (a + 0 • castZ L v₁ + m • castZ L v₂)
        rwa [succ_nsmul, ← add_assoc] at *
    | succ n ih =>
      refine ih.trans ?_
      have := hgen d₁ v₁ h₁ e (a + n • castZ L v₁ + m • castZ L v₂)
      have e1 : a + n • castZ L v₁ + m • castZ L v₂ + castZ L v₁ =
          a + (n + 1) • castZ L v₁ + m • castZ L v₂ := by rw [succ_nsmul]; abel
      rwa [e1] at this
  have hall : ∀ (e : D) (a b : QA L), R (e, a) (e, b) := by
    intro e a b
    have hu := hdet
    rw [← detQ_castZ] at hu
    set u := castZ L v₁
    set w := castZ L v₂
    set D₀ := detQ L u w
    set c := b - a
    set s := detQ L c w * hu.unit⁻¹
    set t := detQ L u c * hu.unit⁻¹
    have hc : s.val • u + t.val • w = c := by
      have h1 : (s.val : ZMod L) = s := ZMod.natCast_zmod_val s
      have h2 : (t.val : ZMod L) = t := ZMod.natCast_zmod_val t
      have e1 : s.val • u = s • u := by
        ext <;> simp [nsmul_eq_mul, h1]
      have e2 : t.val • w = t • w := by
        ext <;> simp [nsmul_eq_mul, h2]
      rw [e1, e2]
      have hcr := cramer L u w c
      have hD : (hu.unit⁻¹ : (ZMod L)ˣ).val * D₀ = 1 := hu.val_inv_mul
      calc s • u + t • w = (hu.unit⁻¹ : (ZMod L)ˣ).val • (detQ L c w • u + detQ L u c • w) := by
            simp only [s, t, smul_add, smul_smul, mul_comm]
        _ = c := by rw [hcr, smul_smul, hD, one_smul]
    have := hmul e a s.val t.val
    rwa [add_assoc, hc, add_sub_cancel] at this
  intro p q
  obtain ⟨b, hb⟩ := quotMap_lift_reach τ L (hM p.1 q.1) p.2
  exact hb.trans (hall q.1 b q.2)

theorem quotMap_psi (hM : M.IsTorus) {d₁ d₂ : D} {v₁ v₂ : ℤ × ℤ}
    (hdet : IsUnit (((det v₁ v₂ : ℤ) : ZMod L)))
    (h₁ : Relation.ReflTransGen (quotMap τ L).step (d₁, 0) (d₁, castZ L v₁))
    (h₂ : Relation.ReflTransGen (quotMap τ L).step (d₂, 0) (d₂, castZ L v₂)) :
    psi (quotMap τ L).σ (quotMap τ L).α = -2 := by
  have hc := quotMap_connected τ L hM.1 hdet h₁ h₂
  have : Nonempty (D × QA L) := ⟨(d₁, 0)⟩
  have h1 := ((quotMap τ L).connected_iff_numComponents_eq_one).1 hc
  rw [psi_cmap, quotMap_euler τ L hM.2, h1]
  norm_num

/-- 没有自环。 -/
lemma quotMap_noLoop (hloop : ∀ d, ¬ M.σ.SameCycle d (M.α d)) (p : D × QA L) :
    ¬ (quotMap τ L).σ.SameCycle p ((quotMap τ L).α p) := by
  intro h
  exact hloop p.1 ((sameCycle_prodCongr_iff M.σ p ((quotMap τ L).α p)).1 h).1

end FiveDisc

end GNW
