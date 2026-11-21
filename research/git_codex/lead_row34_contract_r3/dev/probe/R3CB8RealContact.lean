import R3CB8ContactInStage
import R3CB8ActualPushRead
import R3CB8TopStage

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4096
open Set Topology
open scoped ContinuousMap

namespace Poincare4D.Row34R31
open PlacementContractR3 Thm51Rows34
open Thm51Rows34.R2 (AnnulusCircle)
open FiniteBranchingPlumbingTower (LevelTree PortIndex)
open Row34R3 (actualCollarTorusPush radialTorusTrack)

/-- This is incidence on the actual selected topological inward track.
A corrected annulus must retain it above its inner cut. -/
theorem shadowRay_meets_actual_push {Q T : LevelTree} (S : SmoothStage Q 3)
    (I : InternalTower Q 3 T 3) (a : PortIndex Q 3) :
    ∃ (z : AnnulusCircle Q a) (u : unitInterval) (p : S1 × S1),
      (0 : ℝ) < u.val ∧ u.val < 1 ∧
      shadowRay Q a (z,u) = (actualCollarTorusPush S I a).inward p := by
  obtain ⟨t,ht,he⟩ := actualPush_has_positive_time S I a
  obtain ⟨z,u,p,_,hu,hlt,hm⟩ := shadowRay_meets_pushedTorus Q a
    (by norm_num : 0 < (1 / 2 : ℝ)) (by norm_num) t ht
  exact ⟨z,u,p,hu,hlt,hm.trans (he p).symm⟩

/-- Positive-port witness for the actual radial geometry, before choosing
the internal carrier. -/
theorem unary_pushed_torus_contact :
    ∃ (z : AnnulusCircle unary unaryTerminalPort) (u : unitInterval) (p : S1 × S1),
      u.val = 3/4 ∧ shadowRay unary unaryTerminalPort (z,u) =
        radialTorusTrack unary 3 3 le_rfl unaryTerminalPort
          (by norm_num : 0 < (1 / 4 : ℝ)) (by norm_num) (1,p) := by
  obtain ⟨z,u,p,he,_,_,hm⟩ := shadowRay_meets_pushedTorus unary unaryTerminalPort
    (by norm_num : 0 < (1 / 4 : ℝ)) (by norm_num) 1 (by norm_num)
  exact ⟨z,u,p,he.trans (by norm_num),hm⟩

end Poincare4D.Row34R31
