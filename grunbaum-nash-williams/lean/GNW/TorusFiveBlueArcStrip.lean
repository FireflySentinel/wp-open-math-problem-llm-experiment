module

public import GNW.TorusFiveBlueArcBase

@[expose] public section

/-!
# PROOF.md 4.2 的蓝弧：条带中的截取

`Cand lo hi m`：条带中从 `hIn` 面到 `hOut` 面、每过一个顶点 `ψ` 升一的面序列（面 `Z 0..m+1`，顶点 `V 0..m`，
`ψ (Z k) = c + k`），`ψ` 取值在 `[lo, hi]` 内。蓝区间的步行（`L[u]` 到 `R_T[v − σ]`、长至多 `u − v`）倒过来就是一个
候选（`cand_of_walk`）。

`BStrip`：取 `m` 最小的候选（`exists_bStrip`）。最小性给出：内部的面不在洞里（否则截去一段更短），`S` 的 `R` 份只能
是第 `0` 个顶点、`L` 份只能是最后一个顶点（否则从该处换用切口角 `inC`、`outC` 一侧的洞面重新起止，更短）。这就是
PROOF.md 4.2 的“若步行中途又触边界，就在首次到达右侧之前从最后一次离开左侧处截取”。
-/

open Equiv Function

set_option linter.unusedSectionVars false

namespace GNW.CMap.TorusCoords

variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D}

namespace BlueCtx

variable {τ : M.TorusCoords} (C : BlueCtx τ)

/-- 候选：条带中从 `hIn` 面到 `hOut` 面、每过一个顶点 `ψ` 升一的面序列，`ψ` 取值在 `[lo, hi]` 内。 -/
def Cand (lo hi : ℤ) (m : ℕ) : Prop :=
  ∃ (Z : ℕ → τ.SFace C.S) (V : ℕ → D × ℤ × ℤ) (c : ℤ), τ.InStrip C.S (Z 0) ∧
    (∀ k ≤ m, τ.AtV C.S (Z k) (V k) ∧ τ.AtV C.S (Z (k + 1)) (V k)) ∧
    (∀ k ≤ m + 1, C.ψ (Z k).1 = c + k) ∧ (Z 0).2 = C.S.hIn ∧ (Z (m + 1)).2 = C.S.hOut ∧
    lo ≤ c ∧ c + m + 1 ≤ hi

/-- 截取后的蓝弧（条带中）：面 `Z 0..m+1`、顶点 `V 0..m`，`ψ (Z k) = c + k`。 -/
structure BStrip where
  m : ℕ
  Z : ℕ → τ.SFace C.S
  V : ℕ → D × ℤ × ℤ
  c : ℤ
  inStrip0 : τ.InStrip C.S (Z 0)
  atL : ∀ k ≤ m, τ.AtV C.S (Z k) (V k)
  atR : ∀ k ≤ m, τ.AtV C.S (Z (k + 1)) (V k)
  up : ∀ k ≤ m + 1, C.ψ (Z k).1 = c + k
  hm : m + 1 ≤ C.n
  start : (Z 0).2 = C.S.hIn
  stop : (Z (m + 1)).2 = C.S.hOut
  hole : ∀ k, 1 ≤ k → k ≤ m → (Z k).2 ≠ C.S.hIn ∧ (Z k).2 ≠ C.S.hOut
  rcopy0 : ∀ k ≤ m, ∀ i, M.vert (V k).1 = C.S.vertex i → (V k).1 ∉ C.S.sector i → k = 0
  lcopym : ∀ k ≤ m, ∀ i, (V k).1 ∈ C.S.sector i → k = m

/-- 序列各面都在条带 0 中。 -/
lemma inStrip_chain {m : ℕ} {Z : ℕ → τ.SFace C.S} {V : ℕ → D × ℤ × ℤ}
    (h0 : τ.InStrip C.S (Z 0))
    (hat : ∀ k ≤ m, τ.AtV C.S (Z k) (V k) ∧ τ.AtV C.S (Z (k + 1)) (V k)) :
    ∀ k ≤ m + 1, τ.InStrip C.S (Z k) := by
  intro k hk
  induction k with
  | zero => exact h0
  | succ k ih =>
    obtain ⟨h1, h2⟩ := hat k (by omega)
    exact AtV.inStrip C.hS (AtV.inStripD C.hS (ih (by omega)) h1) h2

/-- **取最短的候选**。 -/
theorem exists_bStrip {lo hi : ℤ} (hlh : hi - lo ≤ C.n) {m0 : ℕ} (h0 : C.Cand lo hi m0) :
    ∃ B : C.BStrip, lo ≤ B.c ∧ B.c + B.m + 1 ≤ hi := by
  classical
  have hex : ∃ m, C.Cand lo hi m := ⟨m0, h0⟩
  obtain ⟨Z, V, c, hZ0, hat, hψ, hst, hsp, hlo, hhi⟩ := Nat.find_spec hex
  have hmin : ∀ m', m' < Nat.find hex → ¬ C.Cand lo hi m' := fun m' h => Nat.find_min hex h
  generalize Nat.find hex = m at hat hψ hsp hhi hmin
  have hstrip := C.inStrip_chain hZ0 hat
  -- 内部的面不在洞里
  have hhole : ∀ k, 1 ≤ k → k ≤ m → (Z k).2 ≠ C.S.hIn ∧ (Z k).2 ≠ C.S.hOut := by
    intro k hk1 hkm
    constructor
    · intro hin
      refine hmin (m - k) (by omega) ⟨fun j => Z (j + k), fun j => V (j + k), c + k, ?_, ?_, ?_,
        ?_, ?_, ?_, ?_⟩
      · show τ.InStrip C.S (Z (0 + k))
        rw [zero_add]; exact hstrip k (by omega)
      · intro j hj
        have h := hat (j + k) (by omega)
        show τ.AtV C.S (Z (j + k)) (V (j + k)) ∧ τ.AtV C.S (Z (j + 1 + k)) (V (j + k))
        rw [show j + 1 + k = j + k + 1 by omega]
        exact h
      · intro j hj
        show C.ψ (Z (j + k)).1 = c + k + j
        rw [hψ (j + k) (by omega)]
        push_cast; ring
      · show (Z (0 + k)).2 = C.S.hIn
        rw [zero_add]; exact hin
      · show (Z (m - k + 1 + k)).2 = C.S.hOut
        rw [show m - k + 1 + k = m + 1 by omega]; exact hsp
      · omega
      · have : ((m - k : ℕ) : ℤ) = m - k := Nat.cast_sub hkm
        rw [this]; linarith
    · intro hout
      refine hmin (k - 1) (by omega) ⟨Z, V, c, hZ0, fun j hj => hat j (by omega),
        fun j hj => hψ j (by omega), hst, ?_, hlo, ?_⟩
      · rw [show k - 1 + 1 = k by omega]; exact hout
      · have : ((k - 1 : ℕ) : ℤ) = k - 1 := by
          rw [Nat.cast_sub (by omega)]; rfl
        rw [this]
        have : (k : ℤ) ≤ m := by exact_mod_cast hkm
        linarith
  -- `R` 份只能是第 `0` 个顶点
  have hR0 : ∀ k ≤ m, ∀ i, M.vert (V k).1 = C.S.vertex i → (V k).1 ∉ C.S.sector i → k = 0 := by
    intro k hkm i hv hs
    by_contra hk0
    have hDk : τ.InStripD C.S (V k) := AtV.inStripD C.hS (hstrip k (by omega)) (hat k hkm).1
    have hsv := C.sameSV_inC hv hs
    have hat0 : τ.AtV C.S (τ.ccf C.S (C.S.inC i, (V k).2)) (V k) := (atV_ccf _).congr hsv.symm
    have hval := (C.rcopy_vals hv hs (hat k hkm).1 (hat k hkm).2
      (by rw [hψ k (by omega), hψ (k + 1) (by omega)]; push_cast; ring)).2
    refine hmin (m - k) (by omega) ⟨fun j => if j = 0 then τ.ccf C.S (C.S.inC i, (V k).2)
      else Z (j + k), fun j => V (j + k), c + k, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · dsimp only
      rw [if_pos rfl]
      exact AtV.inStrip C.hS hDk hat0
    · intro j hj
      dsimp only
      rcases Nat.eq_zero_or_pos j with rfl | hjp
      · rw [if_pos rfl, zero_add, if_neg (show (1 : ℕ) ≠ 0 by omega)]
        refine ⟨hat0, ?_⟩
        rw [add_comm]; exact (hat k hkm).2
      · rw [if_neg (show j ≠ 0 by omega), if_neg (show j + 1 ≠ 0 by omega)]
        have h := hat (j + k) (by omega)
        rw [show j + 1 + k = j + k + 1 by omega]
        exact h
    · intro j hj
      dsimp only
      rcases Nat.eq_zero_or_pos j with rfl | hjp
      · rw [if_pos rfl, hval, hψ k (by omega)]; push_cast; ring
      · rw [if_neg (show j ≠ 0 by omega), hψ (j + k) (by omega)]; push_cast; ring
    · dsimp only
      rw [if_pos rfl]
      exact C.ccf_inC_snd _ i
    · dsimp only
      rw [if_neg (show m - k + 1 ≠ 0 by omega), show m - k + 1 + k = m + 1 by omega]
      exact hsp
    · omega
    · have : ((m - k : ℕ) : ℤ) = m - k := Nat.cast_sub hkm
      rw [this]; linarith
  -- `L` 份只能是最后一个顶点
  have hLm : ∀ k ≤ m, ∀ i, (V k).1 ∈ C.S.sector i → k = m := by
    intro k hkm i hs
    by_contra hkm'
    have hDk : τ.InStripD C.S (V k) := AtV.inStripD C.hS (hstrip k (by omega)) (hat k hkm).1
    have hsv := C.sameSV_outC hs
    have hat1 : τ.AtV C.S (τ.ccf C.S (C.S.outC i, (V k).2)) (V k) := (atV_ccf _).congr hsv.symm
    have hval := (C.lcopy_vals hs (hat k hkm).1 (hat k hkm).2
      (by rw [hψ k (by omega), hψ (k + 1) (by omega)]; push_cast; ring)).2
    refine hmin k (by omega) ⟨fun j => if j = k + 1 then τ.ccf C.S (C.S.outC i, (V k).2)
      else Z j, V, c, ?_, ?_, ?_, ?_, ?_, hlo, ?_⟩
    · dsimp only
      rw [if_neg (show (0 : ℕ) ≠ k + 1 by omega)]
      exact hZ0
    · intro j hj
      dsimp only
      rw [if_neg (show j ≠ k + 1 by omega)]
      rcases Nat.lt_or_ge j k with hjk | hjk
      · rw [if_neg (show j + 1 ≠ k + 1 by omega)]
        exact hat j (by omega)
      · obtain rfl : j = k := by omega
        rw [if_pos rfl]
        exact ⟨(hat j hkm).1, hat1⟩
    · intro j hj
      dsimp only
      by_cases hjk : j = k + 1
      · subst hjk
        rw [if_pos rfl, hval, hψ (k + 1) (by omega)]
      · rw [if_neg hjk]
        exact hψ j (by omega)
    · dsimp only
      rw [if_neg (show (0 : ℕ) ≠ k + 1 by omega)]
      exact hst
    · dsimp only
      rw [if_pos rfl]
      exact C.ccf_outC_snd _ i
    · have : (k : ℤ) < m := by exact_mod_cast (show k < m by omega)
      linarith
  have hmn : m + 1 ≤ C.n := by
    have : ((m + 1 : ℕ) : ℤ) ≤ C.n := by push_cast; linarith
    exact_mod_cast this
  exact ⟨⟨m, Z, V, c, hZ0, fun k hk => (hat k hk).1, fun k hk => (hat k hk).2, hψ, hmn, hst, hsp,
    hhole, hR0, hLm⟩, hlo, hhi⟩

/-- 步行上 `ψ` 每步至多变一。 -/
lemma walk_ψ_lip {X Y : τ.SFace C.S} (p : (τ.stripGraph C.S).Walk X Y) :
    ∀ d i, i + d ≤ p.length → |C.ψ (p.getVert (i + d)).1 - C.ψ (p.getVert i).1| ≤ d := by
  intro d
  induction d with
  | zero => intro i _; simp
  | succ d ih =>
    intro i hi
    have h1 := ih i (by omega)
    have h2 := C.ψ_adj (p.adj_getVert_succ (i := i + d) (by omega))
    rw [show i + (d + 1) = i + d + 1 by omega]
    rw [abs_le] at h1 h2 ⊢
    push_cast
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

/-- **蓝区间的步行倒过来是候选**：`L[u]` 到 `R_T[v − σ]`（`σ = [cls A, T]`）、长至多 `u − v` 的步行。 -/
theorem cand_of_walk {u v : ℤ} (huv : v < u)
    (p : (τ.stripGraph C.S).Walk (τ.lGap C.S u) (τ.rGap C.S C.T (v - det (τ.cls C.A) C.T)))
    (hp : (p.length : ℤ) ≤ u - v) : C.Cand v u (p.length - 1) := by
  classical
  set ℓ := p.length with hℓ
  have hlip := C.walk_ψ_lip p
  have hψ0 : C.ψ (p.getVert 0).1 = u := by rw [p.getVert_zero, C.hψL]
  have hψℓ : C.ψ (p.getVert ℓ).1 = v := by
    rw [hℓ, p.getVert_length, C.ψ_rGap]; ring
  have hℓpos : 1 ≤ ℓ := by
    by_contra h0
    have h0' : ℓ = 0 := by omega
    rw [h0'] at hψℓ
    rw [hψ0] at hψℓ
    omega
  -- `ψ` 沿步行逐步降一
  have hval : ∀ k ≤ ℓ, C.ψ (p.getVert (ℓ - k)).1 = v + k := by
    intro k hk
    have h1 := hlip (ℓ - k) 0 (by omega)
    have h2 := hlip k (ℓ - k) (by omega)
    rw [zero_add, hψ0] at h1
    rw [show ℓ - k + k = ℓ by omega, hψℓ] at h2
    rw [abs_le] at h1 h2
    have hc : ((ℓ - k : ℕ) : ℤ) = ℓ - k := Nat.cast_sub hk
    rw [hc] at h1
    apply le_antisymm <;> linarith [h1.1, h1.2, h2.1, h2.2]
  have hV : ∀ k, ∃ w : D × ℤ × ℤ, k < ℓ →
      τ.AtV C.S (p.getVert (ℓ - k)) w ∧ τ.AtV C.S (p.getVert (ℓ - (k + 1))) w := by
    intro k
    by_cases hk : k < ℓ
    · have hadj := p.adj_getVert_succ (i := ℓ - (k + 1)) (by omega)
      rw [show ℓ - (k + 1) + 1 = ℓ - k by omega] at hadj
      obtain ⟨w, h1, h2⟩ := exists_atV_of_adj hadj
      exact ⟨w, fun _ => ⟨h2, h1⟩⟩
    · exact ⟨τ.sBase C.S, fun h => absurd h hk⟩
  choose V hV using hV
  refine ⟨fun k => p.getVert (ℓ - k), V, v, ?_, fun k hk => hV k (by omega), ?_, ?_, ?_, le_rfl, ?_⟩
  · show τ.InStrip C.S (p.getVert (ℓ - 0))
    rw [Nat.sub_zero, hℓ, p.getVert_length]
    exact C.hR _
  · intro k hk
    exact hval k (by omega)
  · show (p.getVert (ℓ - 0)).2 = C.S.hIn
    rw [Nat.sub_zero, hℓ, p.getVert_length]
    exact rGap_snd C.hS _ _
  · show (p.getVert (ℓ - (ℓ - 1 + 1))).2 = C.S.hOut
    rw [show ℓ - (ℓ - 1 + 1) = 0 by omega, p.getVert_zero]
    exact lGap_snd C.hS _
  · have : ((ℓ - 1 : ℕ) : ℤ) = ℓ - 1 := by rw [Nat.cast_sub hℓpos]; rfl
    rw [this]; linarith

end BlueCtx

end GNW.CMap.TorusCoords
