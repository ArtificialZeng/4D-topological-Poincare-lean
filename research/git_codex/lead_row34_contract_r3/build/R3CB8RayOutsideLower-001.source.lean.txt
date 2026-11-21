import R3CB8ActualCut
import R3CB8TopStage

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 400000
open Set Topology
open scoped ContinuousMap

namespace Poincare4D.Row34R31
open FiniteBranchingPlumbingTower (LevelTree PortIndex Vertex)
open PlacementContractR3 Thm51Rows34
open Thm51Rows34.R2 (AnnulusCircle)
open Row34R3 (nodeBlock_distant_ne nodeBlock_adjacent_boundary nodeBlock_adjacent_parent)
open CassonDesignRealization.ArbitraryTree (nodeBlock)
open CassonDesignRealization.ArbitraryTree.InfiniteCorrected (adjacent_block_equal_iff)

private theorem shadowBlockRay_off_incoming (Q : LevelTree) (a : PortIndex Q 3)
    (z : AnnulusCircle Q a) (t : unitInterval) :
    shadowBlockRay Q a (z,t) ∉ range (FiniteCorrectedOuterMark.correctedMark (Q.sign 3 a.1)) := by
  intro h
  obtain ⟨u,hu⟩ := h
  change FiniteCorrectedOuterMark.correctedMark (Q.sign 3 a.1) u =
    FiniteKinkRetraction.homotopyFun (Q.sign 3 a.1)
      (unitInterval.symm t,generatorCircle Q 3 a z) at hu
  have hm : FiniteCorrectedOuterMark.correctedMark (Q.sign 3 a.1) u =
      FiniteKinkPlumbing.outerMark (Q.sign 3 a.1)
        (FiniteCorrectedOuterMark.markingTwist (Q.sign 3 a.1) u) := rfl
  by_cases he : t = 1
  · subst t
    rw [unitInterval.symm_one,FiniteKinkRetraction.homotopyFun_zero] at hu
    exact shadowCenter_not_outer a z _ (hu.symm.trans hm)
  · have ht : 0 < (unitInterval.symm t : ℝ) := by
      change 0 < 1 - (t : ℝ)
      have hlt : (t : ℝ) < 1 :=
        lt_of_le_of_ne t.property.2 (fun hx => he (Subtype.ext hx))
      linarith
    have hbd : FiniteCorrectedOuterMark.correctedMark (Q.sign 3 a.1) u ∈
        FiniteKinkBoundary.boundarySet (Q.sign 3 a.1) := by
      rw [hm]
      apply (FiniteKinkBoundary.outsideInclusion_mem_iff _ _).mpr
      intro hn
      exact (not_lt_of_ge (le_of_eq (mem_sphere_zero_iff_norm.mp
        (FiniteCorrectedOuterMark.markingTwist (Q.sign 3 a.1) u).1.property).symm)) hn.1
    exact (ThreeStageMeridian.track_props _ _ (shadowCenter_on_block_boundary a z)
      (shadowCenter_not_outer a z) (unitInterval.symm t)).2 ht (hu ▸ hbd)

theorem shadowRay_outside_precedingStage (Q : LevelTree) (a : PortIndex Q 3)
    (z : AnnulusCircle Q a) (t : unitInterval) :
    shadowRay Q a (z,t) ∉ range (stageMap Q (show 2 ≤ 3 by decide)) := by
  rintro ⟨y,hy⟩
  have hy' : y.val ∈ stageSet Q 2 := y.property
  obtain ⟨d,hd⟩ := mem_iUnion.mp hy'
  obtain ⟨v,p,hp⟩ := mem_iUnion.mp hd
  have hh : nodeBlock Q d.val v p = nodeBlock Q 3 a.1 (shadowBlockRay Q a (z,t)) :=
    hp.trans (congrArg (fun x : Stage Q 3 => x.val) hy)
  have hle : d.val ≤ 2 := by omega
  by_cases h2 : d.val = 2
  · rcases d with ⟨d,hd⟩
    dsimp only at h2
    subst d
    have hv := nodeBlock_adjacent_parent (d := 2) hh
    subst v
    obtain ⟨u,_,hu⟩ := (adjacent_block_equal_iff Q 2 a.1 p _).mp hh
    exact shadowBlockRay_off_incoming Q a z t ⟨u,hu.symm⟩
  · exact nodeBlock_distant_ne (Q := Q) (by omega : d.val+2 ≤ 3) v p a.1 _ hh

/-- This is a check on the actual pin: protected depth-two agreement never
supplies a point on a terminal ray, including its collapsed endpoint. -/
theorem shadowRay_outside_protectedSpine (Q : LevelTree) (D : Spines Q 3) (a : PortIndex Q 3)
    (z : AnnulusCircle Q a) (t : unitInterval) :
    shadowRay Q a (z,t) ∉ lowerSpine D (2 : Fin 4) := by
  intro h
  apply shadowRay_outside_precedingStage Q a z t
  have hh := stageMap_lowerSpine (T := Q) (show 2 ≤ 3 by decide) D (2 : Fin 3)
  have he : (⟨(2 : Fin 3).val,by decide⟩ : Fin 4) = 2 := rfl
  rw [he] at hh
  rw [← hh] at h
  exact image_subset_range _ _ h

end Poincare4D.Row34R31
