module

public import GNW.DiscPG
public import GNW.PlanarGlue

@[expose] public section

/-!
# 盘图中的有向子图给出接线

有向子图用关系 `R u v`（弧 `u → v`）表示。设每点入度、出度至多 1，端点不同时有入弧和出弧，
非端点有入弧当且仅当有出弧，没有弧进入 `ω`。从每个有出弧的端点沿出弧走，走到一个有入弧的端点停下。

* `PDisc.exists_linkage_of_digraph`：这些路给出一个配对 `Q` 的接线 `D.Linkage Q`：
  有出弧的端点配到有入弧的端点，路沿弧走；无弧的端点自配。有向圈不影响结论。
* `PDisc.linkage_of_digraph`：配对 `P` 给定，每个有出弧的端点 `t i` 沿弧可达 `t (P.π i)`，
  无弧的端点自配，则得到 `D.Linkage P`，每条路沿弧走（正向或反向）。
-/

open Classical

namespace GNW

namespace DLinkDg

variable {V : Type*}

/-- 沿出弧的下一点（没有出弧时停在原地）。 -/
noncomputable def nx (R : V → V → Prop) (v : V) : V :=
  if h : ∃ w, R v w then h.choose else v

lemma nx_spec {R : V → V → Prop} {v : V} (h : ∃ w, R v w) : R v (nx R v) := by
  unfold nx; rw [dif_pos h]; exact h.choose_spec

/-- 从 `a` 沿出弧走 `k` 步。 -/
noncomputable def it (R : V → V → Prop) (a : V) (k : ℕ) : V := (nx R)^[k] a

lemma it_zero (R : V → V → Prop) (a : V) : it R a 0 = a := rfl

lemma it_succ (R : V → V → Prop) (a : V) (k : ℕ) : it R a (k + 1) = nx R (it R a k) :=
  Function.iterate_succ_apply' _ _ _

/-- 两条从无入弧的点出发的行走（走的每一步都沿弧）若在某处相遇，则起点相同且步数相同。 -/
lemma it_eq {R : V → V → Prop} (hin : ∀ {u v w}, R u w → R v w → u = v)
    {a b : V} (ha : ∀ u, ¬ R u a) (hb : ∀ u, ¬ R u b) {ma mb : ℕ}
    (hla : ∀ j < ma, ∃ w, R (it R a j) w) (hlb : ∀ j < mb, ∃ w, R (it R b j) w) :
    ∀ j k, j ≤ ma → k ≤ mb → it R a j = it R b k → a = b ∧ j = k := by
  intro j
  induction j with
  | zero =>
    intro k _ hk h
    cases k with
    | zero => exact ⟨h, rfl⟩
    | succ k =>
      have hr := nx_spec (hlb k (by omega))
      rw [← it_succ, ← h, it_zero] at hr
      exact absurd hr (ha _)
  | succ j ih =>
    intro k hj hk h
    cases k with
    | zero =>
      have hr := nx_spec (hla j (by omega))
      rw [← it_succ, h, it_zero] at hr
      exact absurd hr (hb _)
    | succ k =>
      have hra := nx_spec (hla j (by omega))
      have hrb := nx_spec (hlb k (by omega))
      rw [← it_succ] at hra hrb
      rw [h] at hra
      obtain ⟨hab, hjk⟩ := ih k (by omega) (by omega) (hin hra hrb)
      exact ⟨hab, by omega⟩

lemma it_mem {G : PGraph V} {R : V → V → Prop} (hadj : ∀ {u v}, R u v → G.adj u v) {a : V}
    (ha : a ∈ G.verts) : ∀ k, (∀ j < k, ∃ w, R (it R a j) w) → it R a k ∈ G.verts
  | 0, _ => ha
  | k + 1, h => by
    rw [it_succ]; exact G.adj_mem' (hadj (nx_spec (h k (by omega))))

/-- 从无入弧的点出发沿出弧走，有限步内走到没有出弧的点。 -/
lemma it_stop {G : PGraph V} {R : V → V → Prop} (hadj : ∀ {u v}, R u v → G.adj u v)
    (hin : ∀ {u v w}, R u w → R v w → u = v) {a : V} (ha : a ∈ G.verts) (ha0 : ∀ u, ¬ R u a) :
    ∃ m, ¬ ∃ w, R (it R a m) w := by
  by_contra hcon
  push_neg at hcon
  have hinj : Set.InjOn (it R a) ((Finset.range (G.verts.card + 1) : Finset ℕ) : Set ℕ) := by
    intro j _ k _ h
    exact (it_eq (R := R) hin ha0 ha0 (ma := max j k) (mb := max j k) (fun i _ => hcon i)
      (fun i _ => hcon i) j k (le_max_left _ _) (le_max_right _ _) h).2
  have hmaps : Set.MapsTo (it R a) ((Finset.range (G.verts.card + 1) : Finset ℕ) : Set ℕ)
      (G.verts : Set V) := fun k _ => it_mem hadj ha k (fun i _ => hcon i)
  have := Finset.card_le_card_of_injOn (it R a) hmaps hinj
  rw [Finset.card_range] at this
  omega

/-- 从 `a` 走 `m` 步经过的点表。 -/
noncomputable def walk (R : V → V → Prop) (a : V) (m : ℕ) : List V :=
  (List.range (m + 1)).map (it R a)

lemma walk_head? (R : V → V → Prop) (a : V) (m : ℕ) : (walk R a m).head? = some a := by
  rw [walk, List.range_succ_eq_map, List.map_cons, List.head?_cons, it_zero]

lemma walk_getLast? (R : V → V → Prop) (a : V) (m : ℕ) :
    (walk R a m).getLast? = some (it R a m) := by
  simp [walk, List.range_succ]

lemma walk_chain {R : V → V → Prop} {a : V} {m : ℕ} (hl : ∀ j < m, ∃ w, R (it R a j) w) :
    (walk R a m).IsChain R := by
  rw [walk, List.isChain_map]
  refine (List.isChain_range_succ _ _).2 fun j hj => ?_
  show R (it R a j) (it R a (j + 1))
  rw [it_succ]
  exact nx_spec (hl j hj)

lemma walk_nodup {R : V → V → Prop} {a : V} {m : ℕ}
    (hinj : ∀ j k, j ≤ m → k ≤ m → it R a j = it R a k → j = k) : (walk R a m).Nodup := by
  rw [walk]
  refine List.Nodup.map_on ?_ List.nodup_range
  intro j hj k hk h
  rw [List.mem_range] at hj hk
  exact hinj j k (by omega) (by omega) h

lemma mem_walk {R : V → V → Prop} {a : V} {m : ℕ} {x : V} :
    x ∈ walk R a m ↔ ∃ k ≤ m, it R a k = x := by
  rw [walk, List.mem_map]
  constructor
  · rintro ⟨k, hk, rfl⟩
    rw [List.mem_range] at hk
    exact ⟨k, by omega, rfl⟩
  · rintro ⟨k, hk, rfl⟩
    exact ⟨k, by rw [List.mem_range]; omega, rfl⟩

/-- 沿弧的点表中没有出弧的点是末点。 -/
lemma getLast?_of_noOut {R : V → V → Prop} {x : V} (hno : ∀ w, ¬ R x w) :
    ∀ l : List V, l.IsChain R → x ∈ l → l.getLast? = some x := by
  intro l
  induction l with
  | nil => intro _ hx; simp at hx
  | cons a r ih =>
    intro hc hx
    cases r with
    | nil => rw [List.mem_singleton.1 hx]; simp
    | cons b r =>
      rw [List.isChain_cons_cons] at hc
      rw [List.getLast?_cons_cons]
      rcases List.mem_cons.1 hx with rfl | hx'
      · exact absurd hc.1 (hno b)
      · exact ih hc.2 hx'

/-- 出度至多 1 时，从沿弧点表的首点沿弧可达的点都在表的其余部分（末点没有出弧）。 -/
lemma mem_of_transGen {R : V → V → Prop} (hout : ∀ {u v w}, R u v → R u w → v = w) :
    ∀ (l : List V) (a : V), (a :: l).IsChain R → (∀ e ∈ (a :: l).getLast?, ∀ w, ¬ R e w) →
      ∀ y, Relation.TransGen R a y → y ∈ l := by
  intro l
  induction l with
  | nil =>
    intro a _ hlast y hy
    obtain ⟨z, haz, -⟩ := Relation.TransGen.head'_iff.1 hy
    exact absurd haz (hlast a (by simp) z)
  | cons b r ih =>
    intro a hc hlast y hy
    rw [List.isChain_cons_cons] at hc
    obtain ⟨z, haz, hzy⟩ := Relation.TransGen.head'_iff.1 hy
    have hzb : z = b := hout haz hc.1
    subst hzb
    rcases Relation.reflTransGen_iff_eq_or_transGen.1 hzy with rfl | h
    · exact List.mem_cons.2 (Or.inl rfl)
    · refine List.mem_cons.2 (Or.inr (ih z hc.2 ?_ y h))
      intro e he
      exact hlast e (by rwa [List.getLast?_cons_cons])

end DLinkDg

namespace PDisc

variable {V : Type*} {n : ℕ}

open DLinkDg

/-- 盘图中的有向子图（`R u v` 为弧 `u → v`）给出接线：有出弧的端点沿弧走到有入弧的端点，
无弧的端点自配。 -/
theorem exists_linkage_of_digraph (D : PDisc V n) (R : V → V → Prop)
    (hadj : ∀ {u v}, R u v → D.Γ.adj u v)
    (hω : ∀ u, ¬ R u D.ω)
    (hout : ∀ {u v w}, R u v → R u w → v = w)
    (hin : ∀ {u v w}, R u w → R v w → u = v)
    (hbal : ∀ v, (∀ i, D.t i ≠ v) → ((∃ u, R u v) ↔ ∃ w, R v w))
    (hend : ∀ i, (∃ u, R u (D.t i)) → ∀ w, ¬ R (D.t i) w) :
    ∃ (Q : Pairing n) (L : D.Linkage Q),
      (∀ i, (∃ w, R (D.t i) w) → (L.path i).IsChain R ∧ ∃ u, R u (D.t (Q.π i))) ∧
      (∀ i, (∃ u, R u (D.t i)) → (L.path i).reverse.IsChain R ∧ ∃ w, R (D.t (Q.π i)) w) ∧
      (∀ i, (∀ w, ¬ R (D.t i) w) → (∀ u, ¬ R u (D.t i)) → Q.π i = i) := by
  have tmem : ∀ i, D.t i ∈ D.Γ.verts := fun i => D.Γ.adj_mem' (D.t_adj i)
  have tne : ∀ i, D.t i ≠ D.ω := fun i => (D.Γ.adj_ne (D.t_adj i)).symm
  have src_in : ∀ i, (∃ w, R (D.t i) w) → ∀ u, ¬ R u (D.t i) :=
    fun i h u hu => hend i ⟨u, hu⟩ _ h.choose_spec
  have snk_out : ∀ i, (∃ u, R u (D.t i)) → ¬ ∃ w, R (D.t i) w :=
    fun i h ⟨w, hw⟩ => hend i h w hw
  have endpt : ∀ v, (∃ u, R u v) → (¬ ∃ w, R v w) → ∃ j, D.t j = v := by
    intro v h1 h2
    by_contra h
    push_neg at h
    exact h2 ((hbal v h).1 h1)
  have startpt : ∀ v, (∃ w, R v w) → (¬ ∃ u, R u v) → ∃ j, D.t j = v := by
    intro v h1 h2
    by_contra h
    push_neg at h
    exact h2 ((hbal v h).2 h1)
  /- 正向：从有出弧的端点沿出弧走到停下。 -/
  have hM : ∀ i, ∃ m, (∃ w, R (D.t i) w) →
      (∀ j < m, ∃ w, R (it R (D.t i) j) w) ∧ ¬ ∃ w, R (it R (D.t i) m) w := by
    intro i
    by_cases h : ∃ w, R (D.t i) w
    · have hs := it_stop (R := R) hadj hin (tmem i) (src_in i h)
      exact ⟨Nat.find hs, fun _ => ⟨fun j hj => not_not.1 (Nat.find_min hs hj), Nat.find_spec hs⟩⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose M hM using hM
  have hMpos : ∀ i, (∃ w, R (D.t i) w) → 0 < M i := by
    intro i h
    rcases Nat.eq_zero_or_pos (M i) with h0 | h0
    · exfalso
      have := (hM i h).2
      rw [h0, it_zero] at this
      exact this h
    · exact h0
  have hMin : ∀ i, (∃ w, R (D.t i) w) → ∃ u, R u (it R (D.t i) (M i)) := by
    intro i h
    refine ⟨it R (D.t i) (M i - 1), ?_⟩
    have hpos := hMpos i h
    have := nx_spec ((hM i h).1 (M i - 1) (by omega))
    rwa [← it_succ, Nat.sub_add_cancel hpos] at this
  have hE : ∀ i, ∃ j, (∃ w, R (D.t i) w) → D.t j = it R (D.t i) (M i) := by
    intro i
    by_cases h : ∃ w, R (D.t i) w
    · obtain ⟨j, hj⟩ := endpt _ (hMin i h) (hM i h).2
      exact ⟨j, fun _ => hj⟩
    · exact ⟨i, fun h' => absurd h' h⟩
  choose E hE using hE
  have E_snk : ∀ i, (∃ w, R (D.t i) w) → ∃ u, R u (D.t (E i)) := by
    intro i h; rw [hE i h]; exact hMin i h
  have E_inj : ∀ i i', (∃ w, R (D.t i) w) → (∃ w, R (D.t i') w) → E i = E i' → i = i' := by
    intro i i' h h' he
    have heq : it R (D.t i) (M i) = it R (D.t i') (M i') := by rw [← hE i h, ← hE i' h', he]
    exact D.t_inj (it_eq (R := R) hin (src_in i h) (src_in i' h') (hM i h).1 (hM i' h').1 _ _
      le_rfl le_rfl
      heq).1
  /- 反向：从有入弧的端点逆着弧走到停下。 -/
  have hadj' : ∀ {u v}, flip R u v → D.Γ.adj u v := fun h => D.Γ.adj_symm (hadj h)
  have hin' : ∀ {u v w}, flip R u w → flip R v w → u = v := fun h1 h2 => hout h1 h2
  have hM' : ∀ i, ∃ m, (∃ u, R u (D.t i)) →
      (∀ j < m, ∃ w, flip R (it (flip R) (D.t i) j) w) ∧
        ¬ ∃ w, flip R (it (flip R) (D.t i) m) w := by
    intro i
    by_cases h : ∃ u, R u (D.t i)
    · have hs := it_stop (R := flip R) hadj' hin' (tmem i) (fun u hu => hend i h u hu)
      exact ⟨Nat.find hs, fun _ => ⟨fun j hj => not_not.1 (Nat.find_min hs hj), Nat.find_spec hs⟩⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose M' hM' using hM'
  have hM'pos : ∀ i, (∃ u, R u (D.t i)) → 0 < M' i := by
    intro i h
    rcases Nat.eq_zero_or_pos (M' i) with h0 | h0
    · exfalso
      have := (hM' i h).2
      rw [h0, it_zero] at this
      exact this h
    · exact h0
  have hM'out : ∀ i, (∃ u, R u (D.t i)) → ∃ w, R (it (flip R) (D.t i) (M' i)) w := by
    intro i h
    have hpos := hM'pos i h
    refine ⟨it (flip R) (D.t i) (M' i - 1), ?_⟩
    have := nx_spec ((hM' i h).1 (M' i - 1) (by omega))
    rw [← it_succ, Nat.sub_add_cancel hpos] at this
    exact this
  have hS : ∀ i, ∃ s, (∃ u, R u (D.t i)) → D.t s = it (flip R) (D.t i) (M' i) := by
    intro i
    by_cases h : ∃ u, R u (D.t i)
    · have hno : ¬ ∃ u, R u (it (flip R) (D.t i) (M' i)) := (hM' i h).2
      obtain ⟨s, hs⟩ := startpt _ (hM'out i h) hno
      exact ⟨s, fun _ => hs⟩
    · exact ⟨i, fun h' => absurd h' h⟩
  choose S hS using hS
  have S_src : ∀ j, (∃ u, R u (D.t j)) → ∃ w, R (D.t (S j)) w := by
    intro j h; rw [hS j h]; exact hM'out j h
  have hback : ∀ j, (∃ u, R u (D.t j)) → ∀ k, k ≤ M' j →
      it R (D.t (S j)) k = it (flip R) (D.t j) (M' j - k) := by
    intro j h k
    induction k with
    | zero => intro _; rw [it_zero, Nat.sub_zero]; exact hS j h
    | succ k ih =>
      intro hk
      rw [it_succ, ih (by omega)]
      have hr := nx_spec ((hM' j h).1 (M' j - (k + 1)) (by omega))
      rw [← it_succ, show M' j - (k + 1) + 1 = M' j - k by omega] at hr
      have hr' : R (it (flip R) (D.t j) (M' j - k)) (it (flip R) (D.t j) (M' j - (k + 1))) := hr
      exact hout (nx_spec ⟨_, hr'⟩) hr'
  have S_E : ∀ j, (∃ u, R u (D.t j)) → E (S j) = j := by
    intro j h
    have hsrc := S_src j h
    have hlive : ∀ k < M' j, ∃ w, R (it R (D.t (S j)) k) w := by
      intro k hk
      rw [hback j h k hk.le]
      have := nx_spec ((hM' j h).1 (M' j - (k + 1)) (by omega))
      rw [← it_succ, show M' j - (k + 1) + 1 = M' j - k by omega] at this
      exact ⟨it (flip R) (D.t j) (M' j - (k + 1)), this⟩
    have hstopj : ¬ ∃ w, R (it R (D.t (S j)) (M' j)) w := by
      rw [hback j h _ le_rfl, Nat.sub_self, it_zero]; exact snk_out j h
    have hMeq : M (S j) = M' j := by
      rcases lt_trichotomy (M (S j)) (M' j) with hlt | heq | hgt
      · exact absurd (hlive _ hlt) (hM (S j) hsrc).2
      · exact heq
      · exact absurd ((hM (S j) hsrc).1 _ hgt) hstopj
    apply D.t_inj
    rw [hE (S j) hsrc, hMeq, hback j h _ le_rfl, Nat.sub_self, it_zero]
  have ES : ∀ i, (∃ w, R (D.t i) w) → S (E i) = i := by
    intro i h
    have hs := E_snk i h
    exact E_inj _ _ (S_src _ hs) h (S_E _ hs)
  /- 配对。 -/
  obtain ⟨πQ, hπs, hπk, hπo⟩ : ∃ f : Fin n → Fin n, (∀ i, (∃ w, R (D.t i) w) → f i = E i) ∧
      (∀ i, (¬ ∃ w, R (D.t i) w) → (∃ u, R u (D.t i)) → f i = S i) ∧
      (∀ i, (¬ ∃ w, R (D.t i) w) → (¬ ∃ u, R u (D.t i)) → f i = i) := by
    refine ⟨fun i => if (∃ w, R (D.t i) w) then E i else if (∃ u, R u (D.t i)) then S i else i,
      ?_, ?_, ?_⟩
    · intro i h; simp [h]
    · intro i h1 h2; simp [h1, h2]
    · intro i h1 h2; simp [h1, h2]
  have hinv : ∀ i, πQ (πQ i) = i := by
    intro i
    by_cases h1 : ∃ w, R (D.t i) w
    · rw [hπs i h1]
      have hs := E_snk i h1
      rw [hπk _ (snk_out _ hs) hs, ES i h1]
    · by_cases h2 : ∃ u, R u (D.t i)
      · rw [hπk i h1 h2, hπs _ (S_src i h2), S_E i h2]
      · rw [hπo i h1 h2, hπo i h1 h2]
  obtain ⟨Q, hQ⟩ : ∃ Q : Pairing n, ∀ i, Q.π i = πQ i := ⟨⟨πQ, hinv⟩, fun _ => rfl⟩
  /- 路。 -/
  obtain ⟨path, hps, hpk, hpo⟩ : ∃ p : Fin n → List V,
      (∀ i, (∃ w, R (D.t i) w) → p i = walk R (D.t i) (M i)) ∧
      (∀ i, (¬ ∃ w, R (D.t i) w) → (∃ u, R u (D.t i)) →
        p i = (walk R (D.t (S i)) (M (S i))).reverse) ∧
      (∀ i, (¬ ∃ w, R (D.t i) w) → (¬ ∃ u, R u (D.t i)) → p i = [D.t i]) := by
    refine ⟨fun i => if (∃ w, R (D.t i) w) then walk R (D.t i) (M i) else
      if (∃ u, R u (D.t i)) then (walk R (D.t (S i)) (M (S i))).reverse else [D.t i], ?_, ?_, ?_⟩
    · intro i h; simp [h]
    · intro i h1 h2; simp [h1, h2]
    · intro i h1 h2; simp [h1, h2]
  have W_path : ∀ s, (∃ w, R (D.t s) w) →
      D.Γ.IsPathFT (walk R (D.t s) (M s)) (D.t s) (D.t (E s)) := by
    intro s h
    have hl := (hM s h).1
    refine ⟨⟨?_, ?_, ?_, ?_⟩, walk_head? _ _ _, ?_⟩
    · intro he
      have := walk_head? R (D.t s) (M s)
      rw [he] at this
      simp at this
    · exact (walk_chain hl).imp fun _ _ h => hadj h
    · exact walk_nodup fun j k hj hk he =>
        (it_eq (R := R) hin (src_in s h) (src_in s h) hl hl j k hj hk he).2
    · intro x hx
      obtain ⟨k, hk, rfl⟩ := mem_walk.1 hx
      exact it_mem (R := R) hadj (tmem s) k (fun j hj => hl j (by omega))
    · rw [walk_getLast?, hE s h]
  have W_avoid : ∀ s, (∃ w, R (D.t s) w) → D.ω ∉ walk R (D.t s) (M s) := by
    intro s h hω'
    obtain ⟨k, hk, hkx⟩ := mem_walk.1 hω'
    cases k with
    | zero => rw [it_zero] at hkx; exact tne s hkx
    | succ k =>
      have := nx_spec ((hM s h).1 k (by omega))
      rw [← it_succ, hkx] at this
      exact hω _ this
  have W_meet : ∀ s s', (∃ w, R (D.t s) w) → (∃ w, R (D.t s') w) → ∀ k k', k ≤ M s → k' ≤ M s' →
      it R (D.t s) k = it R (D.t s') k' → s = s' := fun s s' h h' k k' hk hk' he =>
    D.t_inj (it_eq (R := R) hin (src_in s h) (src_in s' h') (hM s h).1 (hM s' h').1 k k' hk hk' he).1
  have W_iso : ∀ s j, (∃ w, R (D.t s) w) → (¬ ∃ w, R (D.t j) w) → (¬ ∃ u, R u (D.t j)) →
      ∀ k ≤ M s, it R (D.t s) k ≠ D.t j := by
    intro s j h hj1 hj2 k hk he
    cases k with
    | zero =>
      rw [it_zero] at he
      obtain rfl := D.t_inj he
      exact hj1 h
    | succ k =>
      have := nx_spec ((hM s h).1 k (by omega))
      rw [← it_succ, he] at this
      exact hj2 ⟨_, this⟩
  have hmem : ∀ i x, x ∈ path i →
      (∃ s, (∃ w, R (D.t s) w) ∧ (s = i ∨ s = πQ i) ∧ ∃ k ≤ M s, it R (D.t s) k = x) ∨
      ((¬ ∃ w, R (D.t i) w) ∧ (¬ ∃ u, R u (D.t i)) ∧ x = D.t i) := by
    intro i x hx
    by_cases h1 : ∃ w, R (D.t i) w
    · rw [hps i h1] at hx
      exact Or.inl ⟨i, h1, Or.inl rfl, mem_walk.1 hx⟩
    · by_cases h2 : ∃ u, R u (D.t i)
      · rw [hpk i h1 h2, List.mem_reverse] at hx
        exact Or.inl ⟨S i, S_src i h2, Or.inr (hπk i h1 h2).symm, mem_walk.1 hx⟩
      · rw [hpo i h1 h2, List.mem_singleton] at hx
        exact Or.inr ⟨h1, h2, hx⟩
  /- 接线的四条。 -/
  have f1 : ∀ i, D.Γ.IsPathFT (path i) (D.t i) (D.t (Q.π i)) := by
    intro i
    rw [hQ]
    by_cases h1 : ∃ w, R (D.t i) w
    · rw [hps i h1, hπs i h1]; exact W_path i h1
    · by_cases h2 : ∃ u, R u (D.t i)
      · rw [hpk i h1 h2, hπk i h1 h2]
        have := (W_path (S i) (S_src i h2)).reverse
        rwa [S_E i h2] at this
      · rw [hpo i h1 h2, hπo i h1 h2]
        exact PGraph.isPathFT_singleton (tmem i)
  have f2 : ∀ i, path (Q.π i) = (path i).reverse := by
    intro i
    rw [hQ]
    by_cases h1 : ∃ w, R (D.t i) w
    · have hs := E_snk i h1
      rw [hπs i h1, hpk _ (snk_out _ hs) hs, ES i h1, hps i h1]
    · by_cases h2 : ∃ u, R u (D.t i)
      · rw [hπk i h1 h2, hps _ (S_src i h2), hpk i h1 h2, List.reverse_reverse]
      · rw [hπo i h1 h2, hpo i h1 h2, List.reverse_singleton]
  have f3 : ∀ i, D.ω ∉ path i := by
    intro i
    by_cases h1 : ∃ w, R (D.t i) w
    · rw [hps i h1]; exact W_avoid i h1
    · by_cases h2 : ∃ u, R u (D.t i)
      · rw [hpk i h1 h2, List.mem_reverse]; exact W_avoid _ (S_src i h2)
      · rw [hpo i h1 h2, List.mem_singleton]; exact (tne i).symm
  have f4 : ∀ i j, j ≠ i → j ≠ Q.π i → List.Disjoint (path i) (path j) := by
    intro i j hji hjπ
    rw [hQ] at hjπ
    intro x hxi hxj
    rcases hmem i x hxi with ⟨s, hs, hsi, k, hk, hkx⟩ | ⟨hi1, hi2, hxi'⟩ <;>
      rcases hmem j x hxj with ⟨s', hs', hsj, k', hk', hkx'⟩ | ⟨hj1, hj2, hxj'⟩
    · have hss := W_meet s s' hs hs' k k' hk hk' (hkx.trans hkx'.symm)
      rcases hsi with hsi | hsi <;> rcases hsj with hsj | hsj
      · exact hji (hsj.symm.trans (hss.symm.trans hsi))
      · have e : πQ j = i := hsj.symm.trans (hss.symm.trans hsi)
        apply hjπ
        rw [← e, hinv]
      · exact hjπ (hsj.symm.trans (hss.symm.trans hsi))
      · have e : πQ j = πQ i := hsj.symm.trans (hss.symm.trans hsi)
        apply hji
        have e2 := congrArg πQ e
        rwa [hinv, hinv] at e2
    · exact W_iso s j hs hj1 hj2 k hk (hkx.trans hxj')
    · exact W_iso s' i hs' hi1 hi2 k' hk' (hkx'.trans hxi')
    · exact hji (D.t_inj (hxj'.symm.trans hxi'))
  /- 附加结论。 -/
  have c1 : ∀ i, (∃ w, R (D.t i) w) → (path i).IsChain R ∧ ∃ u, R u (D.t (Q.π i)) := by
    intro i h1
    rw [hQ, hps i h1, hπs i h1]
    exact ⟨walk_chain (hM i h1).1, E_snk i h1⟩
  have c2 : ∀ i, (∃ u, R u (D.t i)) → (path i).reverse.IsChain R ∧ ∃ w, R (D.t (Q.π i)) w := by
    intro i h2
    have h1 : ¬ ∃ w, R (D.t i) w := snk_out i h2
    rw [hQ, hpk i h1 h2, hπk i h1 h2, List.reverse_reverse]
    exact ⟨walk_chain (hM _ (S_src i h2)).1, S_src i h2⟩
  have c3 : ∀ i, (∀ w, ¬ R (D.t i) w) → (∀ u, ¬ R u (D.t i)) → Q.π i = i := by
    intro i h1 h2
    rw [hQ]
    exact hπo i (fun ⟨w, hw⟩ => h1 w hw) (fun ⟨u, hu⟩ => h2 u hu)
  exact ⟨Q, ⟨path, f1, f2, f3, f4⟩, c1, c2, c3⟩

/-- 配对 `P` 给定：每个有出弧的端点 `t i` 沿弧可达 `t (P.π i)`、无弧的端点自配时，
有向子图给出 `D.Linkage P`，每条路正向或反向沿弧走。 -/
theorem linkage_of_digraph (D : PDisc V n) (P : Pairing n) (R : V → V → Prop)
    (hadj : ∀ {u v}, R u v → D.Γ.adj u v)
    (hω : ∀ u, ¬ R u D.ω)
    (hout : ∀ {u v w}, R u v → R u w → v = w)
    (hin : ∀ {u v w}, R u w → R v w → u = v)
    (hbal : ∀ v, (∀ i, D.t i ≠ v) → ((∃ u, R u v) ↔ ∃ w, R v w))
    (hend : ∀ i, (∃ u, R u (D.t i)) → ∀ w, ¬ R (D.t i) w)
    (hpair : ∀ i, (∃ w, R (D.t i) w) → Relation.TransGen R (D.t i) (D.t (P.π i)))
    (hfix : ∀ i, (∀ w, ¬ R (D.t i) w) → (∀ u, ¬ R u (D.t i)) → P.π i = i) :
    ∃ L : D.Linkage P, ∀ i, (L.path i).IsChain R ∨ (L.path i).reverse.IsChain R := by
  obtain ⟨Q, L, h1, h2, h3⟩ := D.exists_linkage_of_digraph R hadj hω hout hin hbal hend
  have hsrc : ∀ i, (∃ w, R (D.t i) w) → Q.π i = P.π i := by
    intro i hi
    obtain ⟨hc, hlast⟩ := h1 i hi
    have hp := L.isPath i
    obtain ⟨r, hr⟩ := List.head?_eq_some_iff.1 hp.2.1
    have hno : ∀ w, ¬ R (D.t (Q.π i)) w := hend _ hlast
    have hmemP : D.t (P.π i) ∈ r := by
      refine mem_of_transGen (R := R) hout r (D.t i) (by rw [← hr]; exact hc) ?_ _ (hpair i hi)
      rw [← hr, hp.2.2]
      intro e he
      obtain rfl : D.t (Q.π i) = e := Option.some_inj.1 (Option.mem_def.1 he)
      exact hno
    have hinP : ∃ u, R u (D.t (P.π i)) := by
      obtain ⟨b, -, hb⟩ := Relation.TransGen.tail'_iff.1 (hpair i hi)
      exact ⟨b, hb⟩
    have hl := getLast?_of_noOut (hend _ hinP) (L.path i) hc
      (by rw [hr]; exact List.mem_cons_of_mem _ hmemP)
    rw [hp.2.2, Option.some_inj] at hl
    exact D.t_inj hl
  have hQP : ∀ i, Q.π i = P.π i := by
    intro i
    by_cases hi : ∃ w, R (D.t i) w
    · exact hsrc i hi
    · by_cases hj : ∃ u, R u (D.t i)
      · have hs : ∃ w, R (D.t (Q.π i)) w := (h2 i hj).2
        have := hsrc _ hs
        rw [Q.invol] at this
        calc Q.π i = P.π (P.π (Q.π i)) := (P.invol _).symm
          _ = P.π i := by rw [← this]
      · have hfi : ∀ w, ¬ R (D.t i) w := fun w hw => hi ⟨w, hw⟩
        have hfu : ∀ u, ¬ R u (D.t i) := fun u hu => hj ⟨u, hu⟩
        rw [h3 i hfi hfu, hfix i hfi hfu]
  have hQeq : Q = P := by
    obtain ⟨πq, iq⟩ := Q
    obtain ⟨πp, ip⟩ := P
    congr 1
    funext i
    exact hQP i
  subst hQeq
  refine ⟨L, fun i => ?_⟩
  by_cases hi : ∃ w, R (D.t i) w
  · exact Or.inl (h1 i hi).1
  · by_cases hj : ∃ u, R u (D.t i)
    · exact Or.inr (h2 i hj).1
    · left
      have hfi : ∀ w, ¬ R (D.t i) w := fun w hw => hi ⟨w, hw⟩
      have hfu : ∀ u, ¬ R u (D.t i) := fun u hu => hj ⟨u, hu⟩
      have hp := L.isPath i
      rw [h3 i hfi hfu] at hp
      rw [hp.eq_singleton]
      exact List.isChain_singleton _

end PDisc

end GNW
