module

public import GNW.TorusFoldOrder
public import GNW.TorusFoldCyc
public import GNW.TorusFoldGlue
public import GNW.TorusLevel
public import GNW.TorusCylLinkVert
public import GNW.TorusFoldConnComb

@[expose] public section

/-!
# 折返后端点连通（PROOF.md 4.1 末段：「槽号模 k 就是原圈号」）

段 `[s, e]`（`e + 1 = s + k`）落在真区 `Kk − N < i ≤ N` 里。由 `CylDisc.order` (E3)，段内的 `p_i` 的原顶点是
`S` 的第 `r₀ + i` 个顶点，`k` 个下标两两模 `k` 不同余，由 GNW/TorusFoldCyc.lean 落在 `k` 个不同的 `A`
圈上，恰好每个圈一个。`A` 的像是平行配对的接线：沿 `A` 的圈走，每段路从 `p_i` 走到 `q_i`，在 `q_i` 的原顶点处
接上同一原顶点的高份 `p_{τ i}`；`famNext` 把各段的半边映到本段或下一段，所以一个 `τ` 轨道上各段的半边对 `famNext`
封闭，含整个圈。于是段内每对 `q_i`、`p_i` 只经段外配对与同一原顶点相连，每个端点都连到某个段内 `p_i`，
由 `stripFold_conn`（GNW/TorusFoldGlue.lean）得连通。
-/

open Equiv Function

set_option linter.unusedSectionVars false

namespace GNW.CMap

variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D} {n : ℕ} {S : M.VFCurve n}

namespace CylDisc

variable {CA : CylArc S} (CD : CylDisc CA)

/-! ## 盘中端点处 `A` 的半边 -/

include CD in
/-- `A` 的半边与 `A` 的入边的反向不在被切开的原顶点的同一份上。 -/
lemma fc_not_out_in {τ : M.TorusCoords} (hτ : τ.IsGood) {A : Finset D} (hA : M.IsFamily A)
    (hSN : ((n + 1 : ℕ) : ℤ) = det (τ.cls A) (τ.curveCls S)) (hpos : CA.APos A)
    {x x' : D} (hx : x ∈ A) (hxs : CA.Split x) (hx' : M.α x' ∈ A)
    (hv : CA.disc.vert x = CA.disc.vert x') : False := by
  have hH := CylArc.lk_high_of_mem hτ hA hSN hpos hx
  have hL : CA.Low x' := by
    have := CylArc.lk_low_of_mem hτ hA hSN hpos hx'
    rwa [M.α_α'] at this
  have hx's : CA.Split x' := CylArc.lk_split_of_disc_vert hv hxs
  obtain ⟨j, hj⟩ := CD.split x hxs
  rcases Nat.lt_or_ge j.val CD.Kk with h1 | h1
  · exact CylArc.lk_not_high_low hx's (CD.high j h1 x' (hv.symm.trans hj)) hL
  rcases Nat.lt_or_ge j.val (CD.Kk + CD.e1) with h2 | h2
  · exact (CD.mixed j (Or.inl ⟨h1, h2⟩) x hj).1 hH
  rcases Nat.lt_or_ge j.val (2 * CD.Kk + CD.e1) with h3 | h3
  · exact CylArc.lk_not_high_low hxs hH (CD.low j h2 h3 x hj)
  · exact (CD.mixed j (Or.inr h3) x hj).1 hH

/-- 被切开的原顶点有高端点，其中有 `A` 的出边。 -/
lemma fc_exists_hi {τ : M.TorusCoords} (hτ : τ.IsGood) {A : Finset D} (hA : M.IsFamily A)
    (hSN : ((n + 1 : ℕ) : ℤ) = det (τ.cls A) (τ.curveCls S)) (hpos : CA.APos A)
    {d : D} (hd : CA.Split d) :
    ∃ j : Fin (CD.m' + 1), j.val < CD.Kk ∧ ∃ d1 ∈ A,
      CA.disc.vert d1 = CA.disc.vert (CD.c (-j)) ∧ M.vert d1 = M.vert d := by
  obtain ⟨d1, hd1A, hd1v⟩ := CylArc.lk_exists_out hτ hA hSN hpos hd
  have hd1s : CA.Split d1 := (CA.split_iff_of_vert_eq hd1v).2 hd
  obtain ⟨j, hj⟩ := CD.split d1 hd1s
  have hH := CylArc.lk_high_of_mem hτ hA hSN hpos hd1A
  refine ⟨j, ?_, d1, hd1A, hj, hd1v⟩
  by_contra hjK
  have hjK' : CD.Kk ≤ j.val := not_lt.1 hjK
  rcases Nat.lt_or_ge j.val (CD.Kk + CD.e1) with h2 | h2
  · exact (CD.mixed j (Or.inl ⟨hjK', h2⟩) d1 hj).1 hH
  rcases Nat.lt_or_ge j.val (2 * CD.Kk + CD.e1) with h3 | h3
  · exact CylArc.lk_not_high_low hd1s hH (CD.low j h2 h3 d1 hj)
  · exact (CD.mixed j (Or.inr h3) d1 hj).1 hH

/-- 高端点那一份上有 `A` 的出边。 -/
lemma fc_exists_out {τ : M.TorusCoords} (hτ : τ.IsGood) {A : Finset D} (hA : M.IsFamily A)
    (hSN : ((n + 1 : ℕ) : ℤ) = det (τ.cls A) (τ.curveCls S)) (hpos : CA.APos A)
    (j : Fin (CD.m' + 1)) (hj : j.val < CD.Kk) :
    ∃ d ∈ A, CA.disc.vert d = CA.disc.vert (CD.c (-j)) := by
  obtain ⟨d1, hd1A, hd1v⟩ := CylArc.lk_exists_out hτ hA hSN hpos (CD.term_split (-j))
  exact ⟨d1, hd1A, CD.high_all j hj d1 hd1v (CylArc.lk_high_of_mem hτ hA hSN hpos hd1A)⟩

/-- 低端点那一份上有 `A` 的入边的反向。 -/
lemma fc_exists_in {τ : M.TorusCoords} (hτ : τ.IsGood) {A : Finset D} (hA : M.IsFamily A)
    (hSN : ((n + 1 : ℕ) : ℤ) = det (τ.cls A) (τ.curveCls S)) (hpos : CA.APos A)
    (j : Fin (CD.m' + 1)) (h1 : CD.Kk + CD.e1 ≤ j.val) (h2 : j.val < 2 * CD.Kk + CD.e1) :
    ∃ e ∈ A, CA.disc.vert (M.α e) = CA.disc.vert (CD.c (-j)) := by
  obtain ⟨d1, hd1A, hd1v⟩ := CylArc.lk_exists_out hτ hA hSN hpos (CD.term_split (-j))
  obtain ⟨e1, he1A, he1v⟩ := (hA.exists_head_iff (M.vert (CD.c (-j)))).2 ⟨d1, hd1A, hd1v⟩
  exact ⟨e1, he1A, CD.low_all j h1 h2 (M.α e1) he1v (CylArc.lk_low_of_mem hτ hA hSN hpos he1A)⟩

lemma fc_K_t (hMs : M.IsSimple) (hZ : S.cut.IsSphere) (i : Fin (CD.m' + 1)) :
    (CD.K hMs hZ).t i = (CA.disc.addApex CD.m' CD.c).vert (Sum.inl (CD.c (-i))) := by
  rw [CA.disc.addApex_vert_inl CD.lk_hc]
  exact CA.disc.apexDisc_t (CA.disc_isSimple hMs) (CA.disc_isSphere hZ) CD.hcv CD.hB CD.hseg i

lemma fc_mem_AK {A : Finset D} {x : D ⊕ (Fin (CD.m' + 1) × Bool)} :
    x ∈ CD.AK A ↔ ∃ y, x = Sum.inl y ∧ (y ∈ A ∨ M.α y ∈ A) := by
  unfold AK
  simp only [Finset.mem_map, Finset.mem_union, Finset.mem_image, Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨y, hy, rfl⟩
    refine ⟨y, rfl, ?_⟩
    rcases hy with hy | ⟨z, hz, rfl⟩
    · exact Or.inl hy
    · right
      rwa [M.α_α']
  · rintro ⟨y, rfl, hy⟩
    refine ⟨y, ?_, rfl⟩
    rcases hy with hy | hy
    · exact Or.inl hy
    · exact Or.inr ⟨M.α y, hy, M.α_α' y⟩

/-- **沿接线走的一段**：从高端点 `j` 处 `A` 的出边 `o` 起沿 `A` 走，到第一个头被切开的半边
`famNext^[R] o` 为止，这个头就是 `j` 配到的低端点所在的原顶点。 -/
lemma fc_seg {τ : M.TorusCoords} (hτ : τ.IsGood) {A : Finset D} (hA : M.IsFamily A)
    (hSN : ((n + 1 : ℕ) : ℤ) = det (τ.cls A) (τ.curveCls S)) (hpos : CA.APos A)
    (hMs : M.IsSimple) (hZ : S.cut.IsSphere)
    (hFlink : (CD.K hMs hZ).IsLinkage CD.pairing (CD.AK A))
    (j : Fin (CD.m' + 1)) (hj : j.val < CD.Kk) {o : D} (ho : o ∈ A)
    (hov : CA.disc.vert o = CA.disc.vert (CD.c (-j))) {R : ℕ}
    (hR : CA.Split (M.α ((M.famNext A)^[R] o)))
    (hRmin : ∀ r < R, ¬ CA.Split (M.α ((M.famNext A)^[r] o))) :
    M.head ((M.famNext A)^[R] o) = M.vert (CD.c (-(CD.pairing.π j))) := by
  have hos : CA.Split o := CylArc.lk_split_of_disc_vert hov.symm (CD.term_split (-j))
  have hfr : ∀ r, (M.famNext A)^[r] o ∈ A := hA.famNext_iterate_mem ho
  -- 局部一步
  have hstep : ∀ y y', (∃ r, r ≤ R ∧ (y = (M.famNext A)^[r] o ∨ M.α y = (M.famNext A)^[r] o)) →
      (y' ∈ A ∨ M.α y' ∈ A) → CA.disc.vert y' = CA.disc.vert (M.α y) →
      ∃ r, r ≤ R ∧ (y' = (M.famNext A)^[r] o ∨ M.α y' = (M.famNext A)^[r] o) := by
    rintro y y' ⟨r, hrR, hy | hy⟩ hy' hv
    · subst hy
      have hMv : M.vert y' = M.head ((M.famNext A)^[r] o) := CA.vert_eq_of_disc_vert_eq hv
      rcases hy' with hy' | hy'
      · rcases Nat.lt_or_ge r R with hr | hr
        · refine ⟨r + 1, by omega, Or.inl ?_⟩
          rw [Function.iterate_succ_apply']
          exact (hA.famNext_eq_of (hfr r) hy' hMv).symm
        · have hrR' : r = R := by omega
          subst hrR'
          exact (CD.fc_not_out_in hτ hA hSN hpos hy' ((CA.split_iff_of_vert_eq hMv).2 hR)
            (by rw [M.α_α']; exact hfr r) hv).elim
      · refine ⟨r, hrR, Or.inr ?_⟩
        exact hA.in_unique hy' (hfr r) (by rw [CMap.head_α]; exact hMv)
    · have hMv : M.vert y' = M.vert ((M.famNext A)^[r] o) := by
        rw [← hy]; exact CA.vert_eq_of_disc_vert_eq hv
      rcases hy' with hy' | hy'
      · exact ⟨r, hrR, Or.inl (hA.out_unique hy' (hfr r) hMv)⟩
      · rcases Nat.eq_zero_or_pos r with hr0 | hr0
        · subst hr0
          exact (CD.fc_not_out_in hτ hA hSN hpos ho hos hy'
            (by rw [hv, hy]; rfl)).elim
        · obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
          refine ⟨r', by omega, Or.inr ?_⟩
          apply hA.in_unique hy' (hfr r')
          rw [CMap.head_α, hMv, Function.iterate_succ_apply']
          exact hA.vert_famNext (hfr r')
  -- 沿接线的不变量
  have hall : ∀ z, (CA.disc.addApex CD.m' CD.c).FReach (CD.AK A) ((CD.K hMs hZ).t j) z →
      ∀ y, (y ∈ A ∨ M.α y ∈ A) → (CA.disc.addApex CD.m' CD.c).vert (Sum.inl y) = z →
        ∃ r, r ≤ R ∧ (y = (M.famNext A)^[r] o ∨ M.α y = (M.famNext A)^[r] o) := by
    intro z hz
    induction hz with
    | refl =>
      intro y hy hyz
      rw [CD.fc_K_t hMs hZ j, CD.lk_vert_inl] at hyz
      rcases hy with hy | hy
      · exact ⟨0, Nat.zero_le _, Or.inl
          (hA.out_unique hy ho (CA.vert_eq_of_disc_vert_eq (hyz.trans hov.symm)))⟩
      · exact (CD.fc_not_out_in hτ hA hSN hpos ho hos hy (hov.trans hyz.symm)).elim
    | tail _ hst ih =>
      obtain ⟨d, hd, hdv, hdh⟩ := hst
      obtain ⟨y, rfl, hy⟩ := CD.fc_mem_AK.1 hd
      have hSy := ih y hy hdv
      intro y' hy' hy'w
      have hv : CA.disc.vert y' = CA.disc.vert (M.α y) := by
        have h := hdh.trans hy'w.symm
        rw [CD.lk_head_inl] at h
        exact h.symm
      exact hstep y y' hSy hy' hv
  have hreach := hFlink.conn j
  have hπj : (CD.pairing.π j).val = 2 * CD.Kk + CD.e1 - 1 - j.val := by
    show stripNat CD.Kk CD.e1 j = _
    unfold stripNat
    simp [hj]
  obtain ⟨e', he'A, he'v⟩ := CD.fc_exists_in hτ hA hSN hpos (CD.pairing.π j) (by omega) (by omega)
  obtain ⟨r, hrR, h | h⟩ := hall _ hreach (M.α e') (Or.inr (by rw [M.α_α']; exact he'A))
    (by rw [CD.fc_K_t hMs hZ, CD.lk_vert_inl]; exact he'v)
  · exact (hA.α_not_mem _ he'A (by rw [h]; exact hfr r)).elim
  · rw [M.α_α'] at h
    have hhead : M.head ((M.famNext A)^[r] o) = M.vert (CD.c (-(CD.pairing.π j))) := by
      rw [← h]
      exact CA.vert_eq_of_disc_vert_eq he'v
    have hrR' : r = R := by
      by_contra hne
      exact hRmin r (lt_of_le_of_ne hrR hne)
        ((CA.split_iff_of_vert_eq hhead).2 (CD.term_split _))
    rw [← hrR']
    exact hhead

/-- **折返后端点连通**。 -/
theorem fold_conn_core {τ : M.TorusCoords} (hM : M.IsTorus) (hMs : M.IsSimple)
    (hZ : S.cut.IsSphere) (hτ : τ.IsGood) (hS : S.IsSimple) {A : Finset D} (hA : M.IsFamily A)
    {a : ℤ × ℤ} (hcyc : ∀ C ∈ M.famCycles A, τ.cls C = a) {k : ℕ}
    (hk : (M.famCycles A).card = k)
    (hSN : ((n + 1 : ℕ) : ℤ) = det (τ.cls A) (τ.curveCls S)) (hpos : CA.APos A)
    (hFlink : (CD.K hMs hZ).IsLinkage CD.pairing (CD.AK A))
    {s e : ℕ} (hs : 1 ≤ s) (hse : s < e) (heK : e ≤ CD.Kk) (hek : e + 1 = s + k)
    (hs0 : CD.Kk < n + 1 + s) (heN : e ≤ n + 1) :
    ∀ a b : Fin (CD.m' + 1), Relation.ReflTransGen
      (fun a b => (CD.foldPairing s e hs hse heK).π a = b ∨
        M.vert (CD.c (-a)) = M.vert (CD.c (-b))) a b := by
  classical
  have hn := CD.hn
  -- 槽 `t` 的高端点 `p t`（第 `t` 个端点）与低端点 `q t`（第 `2 Kk + e1 - 1 - t` 个端点）
  obtain ⟨pF, hpF⟩ : ∃ pF : Fin CD.Kk → Fin (CD.m' + 1), ∀ t, (pF t : ℕ) = t :=
    ⟨fun t => ⟨t, by have := t.isLt; omega⟩, fun t => rfl⟩
  obtain ⟨qF, hqF⟩ : ∃ qF : Fin CD.Kk → Fin (CD.m' + 1),
      ∀ t, (qF t : ℕ) = 2 * CD.Kk + CD.e1 - 1 - t :=
    ⟨fun t => ⟨2 * CD.Kk + CD.e1 - 1 - t, by have := t.isLt; omega⟩, fun t => rfl⟩
  have hpq : ∀ t, CD.pairing.π (pF t) = qF t := by
    intro t
    apply Fin.ext
    show stripNat CD.Kk CD.e1 (pF t) = _
    rw [hpF, hqF]
    unfold stripNat
    simp [t.isLt]
  -- 高端点处 `A` 的出边 `o t`
  have hhi : ∀ t, ∃ d ∈ A, CA.disc.vert d = CA.disc.vert (CD.c (-(pF t))) :=
    fun t => CD.fc_exists_out hτ hA hSN hpos (pF t) (by rw [hpF]; exact t.isLt)
  choose o hoA hov using hhi
  have hos : ∀ t, CA.Split (o t) := fun t =>
    CylArc.lk_split_of_disc_vert (hov t).symm (CD.term_split _)
  have hoinj : ∀ t t', o t = o t' → t = t' := by
    intro t t' h
    have h1 : CA.disc.vert (CD.c (-(pF t))) = CA.disc.vert (CD.c (-(pF t'))) := by
      rw [← hov t, ← hov t', h]
    have h2 := neg_injective (CD.hcv h1)
    apply Fin.ext
    rw [← hpF t, ← hpF t', h2]
  have hfr : ∀ t r, (M.famNext A)^[r] (o t) ∈ A := fun t => hA.famNext_iterate_mem (hoA t)
  -- 从 `o t` 沿 `A` 走，第一个头被切开的位置 `R t`
  have hRex : ∀ t, ∃ R, CA.Split (M.α ((M.famNext A)^[R] (o t))) ∧
      ∀ r < R, ¬ CA.Split (M.α ((M.famNext A)^[r] (o t))) := by
    intro t
    obtain ⟨N, hN0, hN⟩ := hA.famNext_exists_period
    have hex : ∃ r, CA.Split (M.α ((M.famNext A)^[r] (o t))) := by
      have h := hN (o t) (hoA t)
      rw [show N = N - 1 + 1 by omega, Function.iterate_succ_apply'] at h
      have hv : M.vert (o t) = M.head ((M.famNext A)^[N - 1] (o t)) := by
        rw [← hA.vert_famNext (hfr t (N - 1)), h]
      exact ⟨N - 1, (CA.split_iff_of_vert_eq hv).1 (hos t)⟩
    exact ⟨Nat.find hex, Nat.find_spec hex, fun r hr => Nat.find_min hex hr⟩
  choose R hR hRmin using hRex
  -- 头处的高端点：槽 `tn t`
  have htnex : ∀ t, ∃ t' : Fin CD.Kk,
      M.vert (CD.c (-(pF t'))) = M.head ((M.famNext A)^[R t] (o t)) := by
    intro t
    obtain ⟨j, hj, d1, -, hd1, hd1v⟩ := CD.fc_exists_hi hτ hA hSN hpos (hR t)
    refine ⟨⟨j, hj⟩, ?_⟩
    have hj' : pF ⟨j, hj⟩ = j := Fin.ext (hpF _)
    rw [hj']
    exact (CA.vert_eq_of_disc_vert_eq hd1).symm.trans hd1v
  choose tn htn using htnex
  have hseg : ∀ t, M.head ((M.famNext A)^[R t] (o t)) = M.vert (CD.c (-(qF t))) := by
    intro t
    rw [← hpq t]
    exact CD.fc_seg hτ hA hSN hpos hMs hZ hFlink (pF t) (by rw [hpF]; exact t.isLt) (hoA t)
      (hov t) (hR t) (hRmin t)
  have hnext : ∀ t, M.famNext A ((M.famNext A)^[R t] (o t)) = o (tn t) := by
    intro t
    apply hA.famNext_eq_of (hfr t (R t)) (hoA (tn t))
    rw [CA.vert_eq_of_disc_vert_eq (hov (tn t)), htn t]
  -- (h1) `q t` 与 `p (tn t)` 在同一原顶点
  have h1 : ∀ t, M.vert (CD.c (-(qF t))) = M.vert (CD.c (-(pF (tn t)))) := by
    intro t
    rw [htn t, hseg t]
  -- (h2) 槽 `t` 与 `tn t` 在同一个圈上
  have h2 : ∀ t, M.famCycle A (o (tn t)) = M.famCycle A (o t) := by
    intro t
    apply hA.famCycle_eq_of_mem (hoA t)
    refine IsFamily.mem_famCycle.2 ⟨hoA _, R t + 1, ?_⟩
    rw [Function.iterate_succ_apply', hnext]
  -- 段内的高端点在 `S` 上（真区）
  obtain ⟨-, -, -, ⟨r₀, r₁, hE3⟩, -⟩ := CD.order hS
  have hblk : ∀ t : Fin CD.Kk, s ≤ t.val + 1 → t.val + 1 ≤ e →
      M.vert (o t) = S.vertex ⟨(r₀ + (t.val + 1)) % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩ := by
    intro t h1 h2
    have hi : t.val + 1 - 1 < CD.m' + 1 := by have := t.isLt; omega
    have hi' : 2 * CD.Kk + CD.e1 - (t.val + 1) < CD.m' + 1 := by omega
    have hE := (hE3 (t.val + 1) hi hi' (by omega) (by omega)).1
    have hpe : (⟨t.val + 1 - 1, hi⟩ : Fin (CD.m' + 1)) = pF t := Fin.ext (by rw [hpF]; simp)
    rw [hpe] at hE
    rw [CA.vert_eq_of_disc_vert_eq (hov t), hE]
  have hkN : (k : ℤ) ∣ ((n + 1 : ℕ) : ℤ) := by
    have hclsA : τ.cls A = k • a := by
      rw [TorusCoords.cls_eq_sum_famCycles hA, Finset.sum_congr rfl hcyc, Finset.sum_const, hk]
    rw [hSN, hclsA]
    refine ⟨det a (τ.curveCls S), ?_⟩
    unfold det
    rw [Prod.smul_fst, Prod.smul_snd, nsmul_eq_mul, nsmul_eq_mul]
    ring
  -- (h3) 段内不同的槽在不同的圈上
  have h3 : ∀ t t' : Fin CD.Kk, s ≤ t.val + 1 → t.val + 1 ≤ e → s ≤ t'.val + 1 →
      t'.val + 1 ≤ e → M.famCycle A (o t) = M.famCycle A (o t') → t = t' := by
    intro t t' h1 h2 h1' h2' hcc
    have hC : M.famCycle A (o t) ∈ M.famCycles A :=
      IsFamily.mem_famCycles_iff.2 ⟨o t, hoA t, rfl⟩
    have hd := TorusCoords.dvd_sub_of_mem_cyc hτ hA hcyc hk S hSN hC
      ⟨o t, IsFamily.self_mem_famCycle (hoA t), hblk t h1 h2⟩
      ⟨o t', by rw [hcc]; exact IsFamily.self_mem_famCycle (hoA t'), hblk t' h1' h2'⟩
    obtain ⟨c1, hc1⟩ := hd
    obtain ⟨c2, hc2⟩ := hkN
    have e1 := Nat.mod_add_div (r₀ + (t.val + 1)) (n + 1)
    have e2 := Nat.mod_add_div (r₀ + (t'.val + 1)) (n + 1)
    have e1' : (((r₀ + (t.val + 1)) % (n + 1) : ℕ) : ℤ) +
        ((n + 1 : ℕ) : ℤ) * (((r₀ + (t.val + 1)) / (n + 1) : ℕ) : ℤ) =
        (r₀ : ℤ) + ((t.val : ℤ) + 1) := by exact_mod_cast e1
    have e2' : (((r₀ + (t'.val + 1)) % (n + 1) : ℕ) : ℤ) +
        ((n + 1 : ℕ) : ℤ) * (((r₀ + (t'.val + 1)) / (n + 1) : ℕ) : ℤ) =
        (r₀ : ℤ) + ((t'.val : ℤ) + 1) := by exact_mod_cast e2
    have hdiff : (k : ℤ) ∣ (t.val : ℤ) - t'.val := by
      refine ⟨c1 + c2 * ((((r₀ + (t.val + 1)) / (n + 1) : ℕ) : ℤ) -
        (((r₀ + (t'.val + 1)) / (n + 1) : ℕ) : ℤ)), ?_⟩
      simp only at hc1
      linear_combination e2' - e1' + hc1 + ((((r₀ + (t.val + 1)) / (n + 1) : ℕ) : ℤ) -
        (((r₀ + (t'.val + 1)) / (n + 1) : ℕ) : ℤ)) * hc2
    have h0 := Int.eq_zero_of_abs_lt_dvd hdiff (by rw [abs_lt]; constructor <;> omega)
    apply Fin.ext
    omega
  -- (h4) 每个圈上都有段内的槽
  have h4 : ∀ t : Fin CD.Kk, ∃ t' : Fin CD.Kk, (s ≤ t'.val + 1 ∧ t'.val + 1 ≤ e) ∧
      M.famCycle A (o t') = M.famCycle A (o t) := by
    obtain ⟨g, hg⟩ : ∃ g : ℕ → Finset D, ∀ x (hx : x < CD.Kk), g x = M.famCycle A (o ⟨x, hx⟩) :=
      ⟨fun x => if hx : x < CD.Kk then M.famCycle A (o ⟨x, hx⟩) else ∅,
        fun x hx => by simp [hx]⟩
    have hsub : (Finset.Ico (s - 1) e).image g ⊆ M.famCycles A := by
      intro C hC
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hC
      rw [Finset.mem_Ico] at hx
      rw [hg x (by omega)]
      exact IsFamily.mem_famCycles_iff.2 ⟨_, hoA _, rfl⟩
    have hinj : Set.InjOn g (Finset.Ico (s - 1) e : Set ℕ) := by
      intro x hx y hy hxy
      rw [Finset.mem_coe, Finset.mem_Ico] at hx hy
      have hxK : x < CD.Kk := by omega
      have hyK : y < CD.Kk := by omega
      rw [hg x hxK, hg y hyK] at hxy
      have := h3 ⟨x, hxK⟩ ⟨y, hyK⟩ (by show s ≤ x + 1; omega) (by show x + 1 ≤ e; omega)
        (by show s ≤ y + 1; omega) (by show y + 1 ≤ e; omega) hxy
      exact congrArg Fin.val this
    have hcard : ((Finset.Ico (s - 1) e).image g).card = k := by
      rw [Finset.card_image_of_injOn hinj, Nat.card_Ico]
      omega
    have heq : (Finset.Ico (s - 1) e).image g = M.famCycles A :=
      Finset.eq_of_subset_of_card_le hsub (by rw [hcard, hk])
    intro t
    have hC : M.famCycle A (o t) ∈ (Finset.Ico (s - 1) e).image g := by
      rw [heq]
      exact IsFamily.mem_famCycles_iff.2 ⟨_, hoA t, rfl⟩
    obtain ⟨x, hx, hgx⟩ := Finset.mem_image.1 hC
    rw [Finset.mem_Ico] at hx
    have hxK : x < CD.Kk := by omega
    refine ⟨⟨x, hxK⟩, ⟨by show s ≤ x + 1; omega, by show x + 1 ≤ e; omega⟩, ?_⟩
    rw [← hg x hxK]
    exact hgx
  -- (h5) 同一个圈上的槽都在 `tn` 轨道上
  have h5 : ∀ t t' : Fin CD.Kk, M.famCycle A (o t') = M.famCycle A (o t) →
      ∃ a : ℕ, tn^[a] t = t' := by
    intro t t' hcc
    have hmem : o t' ∈ M.famCycle A (o t) := by
      rw [← hcc]
      exact IsFamily.self_mem_famCycle (hoA t')
    obtain ⟨-, m, hm⟩ := IsFamily.mem_famCycle.1 hmem
    have hclaim : ∀ m, ∃ a r, r ≤ R (tn^[a] t) ∧
        (M.famNext A)^[m] (o t) = (M.famNext A)^[r] (o (tn^[a] t)) := by
      intro m
      induction m with
      | zero => exact ⟨0, 0, Nat.zero_le _, rfl⟩
      | succ m ih =>
        obtain ⟨a, r, hr, h⟩ := ih
        rcases Nat.lt_or_ge r (R (tn^[a] t)) with hlt | hge
        · refine ⟨a, r + 1, hlt, ?_⟩
          rw [Function.iterate_succ_apply' (M.famNext A) m, h,
            Function.iterate_succ_apply' (M.famNext A) r]
        · have hrR : r = R (tn^[a] t) := by omega
          refine ⟨a + 1, 0, Nat.zero_le _, ?_⟩
          rw [Function.iterate_succ_apply' (M.famNext A) m, h, hrR, hnext,
            Function.iterate_zero_apply, Function.iterate_succ_apply' tn]
    obtain ⟨a, r, hr, h⟩ := hclaim m
    rw [hm] at h
    refine ⟨a, ?_⟩
    rcases Nat.eq_zero_or_pos r with hr0 | hr0
    · subst hr0
      exact (hoinj _ _ h).symm
    · obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
      exfalso
      have hv : M.vert (o t') = M.head ((M.famNext A)^[r'] (o (tn^[a] t))) := by
        rw [h, Function.iterate_succ_apply', hA.vert_famNext (hfr _ r')]
      exact hRmin (tn^[a] t) r' (by omega) ((CA.split_iff_of_vert_eq hv).1 (hos t'))
  -- (h6) 每个端点与某个高端点在同一原顶点
  have h6 : ∀ x : Fin (CD.m' + 1), ∃ t, M.vert (CD.c (-x)) = M.vert (CD.c (-(pF t))) := by
    intro x
    obtain ⟨j, hj, d1, -, hd1, hd1v⟩ := CD.fc_exists_hi hτ hA hSN hpos (CD.term_split (-x))
    refine ⟨⟨j, hj⟩, ?_⟩
    have hj' : pF ⟨j, hj⟩ = j := Fin.ext (hpF _)
    rw [hj', ← hd1v]
    exact CA.vert_eq_of_disc_vert_eq hd1
  exact foldConn_of_tau hs hse heK CD.hn (CD.foldPairing s e hs hse heK) (fun j => rfl)
    (fun x => M.vert (CD.c (-x))) pF qF hpF hqF tn (fun t => M.famCycle A (o t))
    h1 h2 h3 h4 h5 h6

end CylDisc

end GNW.CMap
