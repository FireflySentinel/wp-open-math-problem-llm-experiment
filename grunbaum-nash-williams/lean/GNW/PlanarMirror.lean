module

public import GNW.PlanarInsert
public import GNW.PlanarFaceDelete

@[expose] public section

/-!
# 镜像图的面

\`PGraph.mirror\`（GNW/PlanarInsert.lean，旋转换成 \`rotInv\`）的面是原图的面反向走：
镜像中半边 \`(u, v)\` 的面上有半边 \`(a, b)\`，当且仅当原图中半边 \`(b, a)\` 的面上有 \`(v, u)\`；
顶点集合不变。所有者：b 主会话。
-/

open Classical

namespace GNW

namespace PGraph

variable {V : Type*} (P : PGraph V)

lemma mirror_dartSeq_succ (u v : V) (k : ℕ) :
    P.mirror.dartSeq u v (k + 1) =
      ((P.mirror.dartSeq u v k).2, P.rotInv (P.mirror.dartSeq u v k).2 (P.mirror.dartSeq u v k).1) :=
  rfl

lemma dartSeq_succ' (u v : V) (k : ℕ) :
    P.dartSeq u v (k + 1) = ((P.dartSeq u v k).2, P.rot (P.dartSeq u v k).2 (P.dartSeq u v k).1) :=
  rfl

/-- 镜像中从 \`(v, u)\` 的反向出发走 \`k\` 步，等于原图中从 \`(b, a)\` 走 \`n - k\` 步再反向。 -/
lemma mirror_dartSeq_rev {a b : V} (hba : P.adj b a) (n : ℕ) :
    ∀ k, k ≤ n → P.mirror.dartSeq (P.dartSeq b a n).2 (P.dartSeq b a n).1 k =
      ((P.dartSeq b a (n - k)).2, (P.dartSeq b a (n - k)).1) := by
  intro k
  induction k with
  | zero => intro _; rfl
  | succ k ih =>
    intro hk
    rw [P.mirror_dartSeq_succ, ih (by omega)]
    obtain ⟨m, hm⟩ : ∃ m, n - k = m + 1 := ⟨n - k - 1, by omega⟩
    rw [hm, P.dartSeq_succ' b a m, show n - (k + 1) = m by omega]
    have hadj := P.dartSeq_adj hba m
    simp only
    rw [P.rotInv_rot (P.adj_symm hadj)]

/-- 镜像的面是原图的面反向走（半边版本）。 -/
theorem mirror_dartOnFace {u v a b : V} (huv : P.adj u v) (hab : P.adj a b) :
    P.mirror.DartOnFace u v a b ↔ P.DartOnFace b a v u := by
  constructor
  · rintro ⟨n, hn⟩
    have key : ∀ k, P.DartOnFace (P.mirror.dartSeq u v k).2 (P.mirror.dartSeq u v k).1 v u := by
      intro k
      induction k with
      | zero => exact P.dartOnFace_refl v u
      | succ k ih =>
        rw [P.mirror_dartSeq_succ]
        have hpq : P.adj (P.mirror.dartSeq u v k).1 (P.mirror.dartSeq u v k).2 :=
          P.mirror.dartSeq_adj huv k
        have hw := P.rotInv_spec (P.adj_symm hpq)
        refine P.dartOnFace_trans ?_ ih
        refine ⟨1, ?_⟩
        simp only [dartSeq]
        rw [hw.2]
    have := key n
    rw [hn] at this
    exact this
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    have := P.mirror_dartSeq_rev (P.adj_symm hab) n n le_rfl
    rw [hn, Nat.sub_self] at this
    exact this

/-- 镜像的面与原图反向的面顶点相同。 -/
theorem mirror_onFace {u v x : V} (huv : P.adj u v) :
    P.mirror.OnFace u v x ↔ P.OnFace v u x := by
  constructor
  · rintro ⟨n, rfl⟩
    have hxy : P.adj (P.mirror.dartSeq u v n).1 (P.mirror.dartSeq u v n).2 :=
      P.mirror.dartSeq_adj huv n
    have h1 : P.mirror.DartOnFace u v (P.mirror.dartSeq u v n).1 (P.mirror.dartSeq u v n).2 := ⟨n, rfl⟩
    have h2 := (P.mirror_dartOnFace huv hxy).1 h1
    obtain ⟨m, hm⟩ := P.dartOnFace_symm (P.adj_symm hxy) h2
    refine ⟨m + 1, ?_⟩
    show (P.dartSeq v u (m + 1)).1 = _
    rw [P.dartSeq_succ', hm]
    rfl
  · rintro ⟨m, rfl⟩
    rcases m with _ | m
    · exact ⟨1, rfl⟩
    · have hd : P.adj (P.dartSeq v u m).1 (P.dartSeq v u m).2 := P.dartSeq_adj (P.adj_symm huv) m
      have h1 : P.DartOnFace v u (P.dartSeq v u m).1 (P.dartSeq v u m).2 := ⟨m, rfl⟩
      have h2 := P.dartOnFace_symm (P.adj_symm huv) h1
      have h3 := (P.mirror_dartOnFace huv (P.adj_symm hd)).2 h2
      obtain ⟨k, hk⟩ := h3
      refine ⟨k, ?_⟩
      show (P.mirror.dartSeq u v k).1 = (P.dartSeq v u (m + 1)).1
      rw [hk, P.dartSeq_succ']

end PGraph

end GNW
