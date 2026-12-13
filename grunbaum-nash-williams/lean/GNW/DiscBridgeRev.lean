module

public import GNW.DiscLemma2
public import GNW.DiscBridgeA
public import GNW.DiscBridgeB
public import GNW.DiscBridgePDisc

@[expose] public section

/-!
# 推论 3 的另一方向折返（`cor3_rev`）

端点编号同 GNW/DiscLemma2.lean：`p_i = t (i-1)`、`s_B = t K`、`q_i = t (2K+e1-i)`、`s_T = t (2K+e1)`，
记 `N = 2K+e1`。`Pairing.stripFoldRev … s e` 把第 `s` 到第 `e` 对改成另一方向的折返：
`q_s q_{s+1}`、`p_i q_{i+2}`（`s ≤ i ≤ e-2`）、`p_{e-1} p_e`，其余不变（公式 `stripFoldRevNat`）。

证明：把盘的定向反过来（PGraph 的旋转换成 `rotInv`，`DiscRev.mirrorG`），并把端点按
`j ↦ N-1-j`（`j < N`）、`s_T` 不动重新编号（`DiscRev.reflFin`），得到盘 `D.reflect`。
在这个盘上平行列仍是平行列，另一方向的折返变成 `stripFold`，段也不变；套 `PDisc.cor3` 再换回来。
路、分支、附着点只用顶点集与相邻关系，镜像不改变它们。
-/

open Classical

namespace GNW

/-- 另一方向的折返（`ℕ` 上的公式，`N = 2K+e1`）：`N-s ↔ N-s-1`、`j ↦ N-j-3`（`s-1 ≤ j ≤ e-3` 或
`N-e ≤ j ≤ N-s-2`）、`e-2 ↔ e-1`，其余同平行列。 -/
def stripFoldRevNat (K e1 s e j : ℕ) : ℕ :=
  if j = 2 * K + e1 - s then 2 * K + e1 - s - 1
  else if j = 2 * K + e1 - s - 1 then 2 * K + e1 - s
  else if s ≤ j + 1 ∧ j + 3 ≤ e then 2 * K + e1 - j - 3
  else if j + s + 2 ≤ 2 * K + e1 ∧ 2 * K + e1 ≤ j + e then 2 * K + e1 - j - 3
  else if j = e - 2 then e - 1
  else if j = e - 1 then e - 2
  else stripNat K e1 j

lemma stripFoldRevNat_lt {K e1 e2 s e j : ℕ} (hs : 1 ≤ s) (hse : s < e) (heK : e ≤ K)
    (hj : j < 2 * K + e1 + e2) : stripFoldRevNat K e1 s e j < 2 * K + e1 + e2 := by
  unfold stripFoldRevNat stripNat; split_ifs <;> omega

set_option maxHeartbeats 4000000 in
lemma stripFoldRevNat_stripFoldRevNat {K e1 e2 s e j : ℕ} (hs : 1 ≤ s) (hse : s < e)
    (heK : e ≤ K) (hj : j < 2 * K + e1 + e2) :
    stripFoldRevNat K e1 s e (stripFoldRevNat K e1 s e j) = j := by
  generalize hy : stripFoldRevNat K e1 s e j = y
  unfold stripFoldRevNat stripNat at hy ⊢
  split_ifs at hy <;> split_ifs <;> omega

/-- 平行列中一段改成另一方向的折返。 -/
def Pairing.stripFoldRev (K e1 e2 : ℕ) (he1 : e1 ≤ 1) (he2 : e2 ≤ 1) (s e : ℕ) (hs : 1 ≤ s)
    (hse : s < e) (heK : e ≤ K) : Pairing (2 * K + e1 + e2) where
  π j := ⟨stripFoldRevNat K e1 s e j, stripFoldRevNat_lt hs hse heK j.isLt⟩
  invol j := Fin.ext (stripFoldRevNat_stripFoldRevNat hs hse heK j.isLt)

namespace DiscRev

/-- 端点编号的反射：`j ↦ N-1-j`（`j < N`），其余不动。 -/
def reflNat (N j : ℕ) : ℕ := if j < N then N - 1 - j else j

lemma succ_mod {x n : ℕ} (h : x < n) : (x + 1) % n = if x + 1 < n then x + 1 else 0 := by
  split_ifs with h'
  · exact Nat.mod_eq_of_lt h'
  · have : x + 1 = n := by omega
    rw [this, Nat.mod_self]

lemma reflNat_rot {N e2 x : ℕ} (he2 : e2 ≤ 1) (hx : x < N + e2) :
    (reflNat N ((x + 1) % (N + e2)) + 1) % (N + e2) = reflNat N x := by
  rw [succ_mod hx]
  set y := (if x + 1 < N + e2 then x + 1 else 0) with hy
  have hyl : reflNat N y < N + e2 := by rw [hy]; unfold reflNat; split_ifs <;> omega
  rw [succ_mod hyl, hy]
  unfold reflNat
  split_ifs <;> omega

lemma strip_refl {K e1 e2 j : ℕ} (he1 : e1 ≤ 1) (he2 : e2 ≤ 1) (hj : j < 2 * K + e1 + e2) :
    stripNat K e1 j = reflNat (2 * K + e1) (stripNat K e1 (reflNat (2 * K + e1) j)) := by
  generalize ha : reflNat (2 * K + e1) j = a
  generalize hb : stripNat K e1 a = b
  unfold reflNat at ha ⊢
  unfold stripNat at hb ⊢
  split_ifs at ha <;> split_ifs at hb <;> split_ifs <;> omega

set_option maxHeartbeats 8000000 in
lemma stripFold_refl {K e1 e2 s e j : ℕ} (he1 : e1 ≤ 1) (he2 : e2 ≤ 1) (hs : 1 ≤ s) (hse : s < e)
    (heK : e ≤ K) (hj : j < 2 * K + e1 + e2) :
    stripFoldNat K e1 s e j =
      reflNat (2 * K + e1) (stripFoldRevNat K e1 s e (reflNat (2 * K + e1) j)) := by
  generalize ha : reflNat (2 * K + e1) j = a
  generalize hb : stripFoldRevNat K e1 s e a = b
  unfold reflNat at ha ⊢
  unfold stripFoldRevNat stripNat at hb
  unfold stripFoldNat stripNat
  split_ifs at ha <;> split_ifs at hb <;> split_ifs <;> omega

set_option maxHeartbeats 8000000 in
lemma stripFoldRev_refl {K e1 e2 s e j : ℕ} (he1 : e1 ≤ 1) (he2 : e2 ≤ 1) (hs : 1 ≤ s)
    (hse : s < e) (heK : e ≤ K) (hj : j < 2 * K + e1 + e2) :
    stripFoldRevNat K e1 s e j =
      reflNat (2 * K + e1) (stripFoldNat K e1 s e (reflNat (2 * K + e1) j)) := by
  generalize ha : reflNat (2 * K + e1) j = a
  generalize hb : stripFoldNat K e1 s e a = b
  unfold reflNat at ha ⊢
  unfold stripFoldNat stripNat at hb
  unfold stripFoldRevNat stripNat
  split_ifs at ha <;> split_ifs at hb <;> split_ifs <;> omega

lemma inBlock_refl {K e1 e2 s e j : ℕ} (he2 : e2 ≤ 1) (hse : s < e) (heK : e ≤ K)
    (hj : j < 2 * K + e1 + e2) :
    InBlock K e1 s e (reflNat (2 * K + e1) j) ↔ InBlock K e1 s e j := by
  unfold InBlock reflNat
  split_ifs <;> constructor <;> intro h <;> omega

/-- 反射作为 `Fin` 上的对合。 -/
def reflFin (K e1 e2 : ℕ) (he2 : e2 ≤ 1) (j : Fin (2 * K + e1 + e2)) : Fin (2 * K + e1 + e2) :=
  ⟨reflNat (2 * K + e1) j, by have := j.isLt; unfold reflNat; split_ifs <;> omega⟩

lemma reflFin_val {K e1 e2 : ℕ} (he2 : e2 ≤ 1) (j : Fin (2 * K + e1 + e2)) :
    (reflFin K e1 e2 he2 j : ℕ) = reflNat (2 * K + e1) j := rfl

lemma reflFin_invol {K e1 e2 : ℕ} (he2 : e2 ≤ 1) (j : Fin (2 * K + e1 + e2)) :
    reflFin K e1 e2 he2 (reflFin K e1 e2 he2 j) = j := by
  apply Fin.ext
  rw [reflFin_val, reflFin_val]
  have := j.isLt
  unfold reflNat
  split_ifs <;> omega

lemma reflFin_rot {K e1 e2 : ℕ} (he2 : e2 ≤ 1) (i : Fin (2 * K + e1 + e2)) :
    finRotate _ (reflFin K e1 e2 he2 (finRotate _ i)) = reflFin K e1 e2 he2 i := by
  apply Fin.ext
  rw [Pairing.val_finRotate, reflFin_val, reflFin_val, Pairing.val_finRotate]
  exact reflNat_rot he2 i.isLt

/-! ## 反转定向 -/

variable {V : Type*}

/-- 反转定向：旋转换成 `rotInv`，顶点与相邻不变。 -/
noncomputable def mirrorG (P : PGraph V) : PGraph V where
  verts := P.verts
  adj := P.adj
  adj_symm := P.adj_symm
  adj_irrefl := P.adj_irrefl
  adj_mem := P.adj_mem
  rot := P.rotInv
  rot_adj := fun h => P.rotInv_adj h
  rot_inj := fun {v u w} hu hw h => by
    have := congrArg (P.rot v) h
    rwa [P.rot_rotInv hu, P.rot_rotInv hw] at this
  rot_orbit := fun {v u w} hu hw => by
    obtain ⟨m, hm⟩ := P.rot_orbit hw hu
    refine ⟨m, ?_⟩
    rw [← hm]
    clear hm
    induction m generalizing w with
    | zero => rfl
    | succ m ih =>
      rw [Function.iterate_succ_apply (f := P.rotInv v), Function.iterate_succ_apply' (f := P.rot v),
        P.rotInv_rot (P.rot_iterate_adj hw m)]
      exact ih hw
  jordan := by
    intro E hEs hEadj hEv
    obtain ⟨s, hface, hflip⟩ := P.jordan E hEs hEadj hEv
    refine ⟨fun u v => s v u, ?_, ?_⟩
    · intro u v huv
      have hvu := P.adj_symm huv
      have h := hface (P.adj_symm (P.rotInv_adj hvu))
      rw [P.rot_rotInv hvu] at h
      exact h.symm
    · intro u v huv
      rw [ne_comm]
      exact hflip huv

namespace PDiscR

variable {n : ℕ}

/-- 反转定向、端点按 `r` 重新编号的盘。 -/
noncomputable def reflect (D : PDisc V n) (r : Fin n → Fin n) (hr : ∀ j, r (r j) = j)
    (hrot : ∀ i, finRotate n (r (finRotate n i)) = r i) : PDisc V n where
  Γ := mirrorG D.Γ
  ω := D.ω
  t i := D.t (r i)
  ω_mem := D.ω_mem
  t_adj i := D.t_adj (r i)
  t_all v h := by
    obtain ⟨i, hi⟩ := D.t_all v h
    exact ⟨r i, by rw [hr]; exact hi⟩
  t_inj a b h := by
    have h' : r a = r b := D.t_inj h
    rw [← hr a, h', hr]
  t_rot i := by
    show D.Γ.rotInv D.ω (D.t (r i)) = D.t (r (finRotate n i))
    rw [← hrot i, ← D.t_rot, D.Γ.rotInv_rot (D.t_adj _)]

variable {D : PDisc V n} {r : Fin n → Fin n} {hr : ∀ j, r (r j) = j}
  {hrot : ∀ i, finRotate n (r (finRotate n i)) = r i}

/-- 接线搬到反射盘上。 -/
noncomputable def toReflect {P : Pairing n} (L : D.Linkage P) (Q : Pairing n)
    (hQ : ∀ j, Q.π j = r (P.π (r j))) : (reflect D r hr hrot).Linkage Q where
  path j := L.path (r j)
  isPath j := by
    show D.Γ.IsPathFT (L.path (r j)) (D.t (r j)) (D.t (r (Q.π j)))
    rw [hQ, hr]
    exact L.isPath (r j)
  symm j := by
    show L.path (r (Q.π j)) = (L.path (r j)).reverse
    rw [hQ, hr]
    exact L.symm (r j)
  avoid j := L.avoid (r j)
  disj i j h1 h2 := L.disj (r i) (r j) (fun h => h1 (by rw [← hr j, h, hr]))
    (fun h => h2 (by rw [hQ, ← h, hr]))

/-- 反射盘上的接线搬回原盘。 -/
noncomputable def ofReflect {Q : Pairing n} (L : (reflect D r hr hrot).Linkage Q) (P : Pairing n)
    (hP : ∀ j, P.π j = r (Q.π (r j))) : D.Linkage P where
  path j := L.path (r j)
  isPath j := by
    have h := L.isPath (r j)
    change D.Γ.IsPathFT (L.path (r j)) (D.t (r (r j))) (D.t (r (Q.π (r j)))) at h
    rw [hr, ← hP] at h
    exact h
  symm j := by
    show L.path (r (P.π j)) = (L.path (r j)).reverse
    rw [hP, hr]
    exact L.symm (r j)
  avoid j := L.avoid (r j)
  disj i j h1 h2 := L.disj (r i) (r j) (fun h => h1 (by rw [← hr j, h, hr]))
    (fun h => h2 (by rw [hP, ← h, hr]))

lemma toReflect_path {P : Pairing n} (L : D.Linkage P) (Q : Pairing n)
    (hQ : ∀ j, Q.π j = r (P.π (r j))) (j : Fin n) :
    (toReflect (hr := hr) (hrot := hrot) L Q hQ).path j = L.path (r j) := rfl

lemma sel_ofReflect {Q : Pairing n} (L : (reflect D r hr hrot).Linkage Q) (P : Pairing n)
    (hP : ∀ j, P.π j = r (Q.π (r j))) : (ofReflect L P hP).sel = L.sel := by
  ext x
  simp only [PDisc.Linkage.sel, Finset.mem_biUnion, Finset.mem_univ, true_and, List.mem_toFinset]
  constructor
  · rintro ⟨j, hj⟩
    exact ⟨r j, hj⟩
  · rintro ⟨j, hj⟩
    refine ⟨r j, ?_⟩
    show x ∈ L.path (r (r j))
    rw [hr]
    exact hj

lemma isTutte_ofReflect {Q : Pairing n} (L : (reflect D r hr hrot).Linkage Q) (P : Pairing n)
    (hP : ∀ j, P.π j = r (Q.π (r j))) (hT : L.IsTutte) : (ofReflect L P hP).IsTutte := by
  show D.Γ.IsTutte (insert D.ω (ofReflect L P hP).sel)
  rw [sel_ofReflect]
  exact hT

end PDiscR

end DiscRev

namespace PDisc

open DiscRev

variable {V : Type*}

/-- **推论 3（另一方向）**：平行列与把其中连续一段改成另一方向折返的配对都有见证，
且段外的路在两套见证中相同，则新配对有 Tutte 接线。 -/
theorem cor3_rev {K e1 e2 s e : ℕ} (he1 : e1 ≤ 1) (he2 : e2 ≤ 1) (hs : 1 ≤ s) (hse : s < e)
    (heK : e ≤ K) (D : PDisc V (2 * K + e1 + e2))
    (Lp : D.Linkage (Pairing.strip K e1 e2 he1 he2))
    (Lf : D.Linkage (Pairing.stripFoldRev K e1 e2 he1 he2 s e hs hse heK))
    (hsame : ∀ j : Fin (2 * K + e1 + e2), ¬ InBlock K e1 s e j → Lp.path j = Lf.path j) :
    ∃ L : D.Linkage (Pairing.stripFoldRev K e1 e2 he1 he2 s e hs hse heK), L.IsTutte := by
  have hr := reflFin_invol (K := K) (e1 := e1) he2
  have hrot := reflFin_rot (K := K) (e1 := e1) he2
  let r := reflFin K e1 e2 he2
  let Lp' := PDiscR.toReflect (hr := hr) (hrot := hrot) Lp (Pairing.strip K e1 e2 he1 he2)
    (fun j => Fin.ext (strip_refl he1 he2 j.isLt))
  let Lf' := PDiscR.toReflect (hr := hr) (hrot := hrot) Lf
    (Pairing.stripFold K e1 e2 he1 he2 s e hs hse heK)
    (fun j => Fin.ext (stripFold_refl he1 he2 hs hse heK j.isLt))
  have hsame' : ∀ j : Fin (2 * K + e1 + e2), ¬ InBlock K e1 s e j → Lp'.path j = Lf'.path j := by
    intro j hj
    exact hsame (r j) (by rw [reflFin_val, inBlock_refl he2 hse heK j.isLt]; exact hj)
  obtain ⟨L', hT⟩ := cor3 he1 he2 hs hse heK _ Lp' Lf' hsame'
  exact ⟨PDiscR.ofReflect L' _ (fun j => Fin.ext (stripFoldRev_refl he1 he2 hs hse heK j.isLt)),
    PDiscR.isTutte_ofReflect L' _ _ hT⟩

end PDisc

namespace Disc

variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D} (K : Disc M)

/-- **推论 3（另一方向，对外）**。条件与 `Disc.cor3` 相同，只是新配对由 `stripFoldRevNat` 给出：
`q_s q_{s+1}`、`p_i q_{i+2}`（`s ≤ i ≤ e-2`）、`p_{e-1} p_e`，其余不变。 -/
theorem cor3_rev {Kk e1 e2 s e : ℕ} (he1 : e1 ≤ 1) (he2 : e2 ≤ 1) (hs : 1 ≤ s) (hse : s < e)
    (heK : e ≤ Kk) (hn : K.n = 2 * Kk + e1 + e2) (P P' : Pairing K.n)
    (hP : ∀ j : Fin K.n, (P.π j : ℕ) = stripNat Kk e1 j)
    (hP' : ∀ j : Fin K.n, (P'.π j : ℕ) = stripFoldRevNat Kk e1 s e j)
    (F F' : Finset D) (hF : K.IsLinkage P F) (hF' : K.IsLinkage P' F')
    (hsame : ∀ j : Fin K.n, ¬ InBlock Kk e1 s e j → ∀ d,
      (d ∈ F ∧ M.FReach F (K.t j) (M.vert d)) ↔ (d ∈ F' ∧ M.FReach F' (K.t j) (M.vert d))) :
    ∃ F'', K.IsLinkage P' F'' ∧ K.IsTutte F'' := by
  have hc := K.compat_toPDisc
  have hπ : ∀ j : Fin K.n, ¬ InBlock Kk e1 s e j → P.π j = P'.π j := by
    intro j hj
    apply Fin.ext
    rw [hP, hP']
    unfold InBlock at hj
    unfold stripFoldRevNat
    split_ifs <;> omega
  have hsame' : ∀ j : Fin K.n, ¬ InBlock Kk e1 s e j →
      (linkageOf hc hF).path j = (linkageOf hc hF').path j :=
    fun j hj => Bridge.lpath_congr (hπ j hj) (hsame j hj)
  obtain ⟨x0, n, hsph, hdeg, hhead, hterm, hloop, hmulti⟩ := K
  change n = 2 * Kk + e1 + e2 at hn
  subst hn
  obtain rfl : P = Pairing.strip Kk e1 e2 he1 he2 := Bridge.pairing_eq fun j => hP j
  obtain rfl : P' = Pairing.stripFoldRev Kk e1 e2 he1 he2 s e hs hse heK :=
    Bridge.pairing_eq fun j => hP' j
  obtain ⟨L, hT⟩ :=
    PDisc.cor3_rev he1 he2 hs hse heK _ (linkageOf hc hF) (linkageOf hc hF') hsame'
  exact ⟨edgesOf L, isLinkage_edgesOf hc L, isTutte_edgesOf hc L hT⟩

end Disc

end GNW
