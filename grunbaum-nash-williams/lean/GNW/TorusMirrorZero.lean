module

public import GNW.TorusMirror
public import GNW.TorusHomologyTree

@[expose] public section

/-!
# 镜像保持 `ZeroClassBd`
-/

set_option linter.unusedSectionVars false

namespace GNW.CMap

variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D}

namespace TorusCoords

/-- 镜像坐标下，类为零的整系数闭链仍是面上函数的边界。 -/
theorem ZeroClassBd.mirror {τ : M.TorusCoords} (hZ : τ.ZeroClassBd) : τ.mirror.ZeroClassBd := by
  intro m hm hp
  have hm' : M.BalancedN m := by
    intro v
    have h := hm (M.vertEquiv v)
    have hfil : (Finset.univ.filter fun d => M.reverse.vert d = M.vertEquiv v) =
        Finset.univ.filter fun d => M.vert d = v := by
      apply Finset.filter_congr
      intro d _
      rw [CMap.reverse_vert]
      exact M.vertEquiv.injective.eq_iff
    rw [hfil] at h
    exact h
  have hp' : τ.pairN m = 0 := by
    have h1 := τ.mirror_pairN m
    exact Lattice.mirror.injective ((h1.symm.trans hp).trans (map_zero _).symm)
  obtain ⟨b, hb⟩ := hZ m hm' hp'
  refine ⟨fun f => -b (M.faceEquiv f), fun d => ?_⟩
  show M.flowN m d = -b (M.faceEquiv (M.reverse.face d)) - -b (M.faceEquiv (M.reverse.face (M.α d)))
  rw [CMap.faceEquiv_face, CMap.faceEquiv_face, M.α_α', hb d]
  ring

end TorusCoords

end GNW.CMap
