import TwoBlockSeamMain
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualTwoBlockSeamNeighborhood
open Set Topology Function ContinuousMap unitInterval
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Manifold.Attachment
open ActualTwoBlockRelativeCollapse ActualCorrectedChildCollar ActualParentPortCollar
open ActualKinkyBlockMappingCylinder ActualAttachingCoreNDR CoreFramedTubeBridge GlobalSelfPlumbing
/-- Literal two-block, full original torus parameters and both time halves.
The openness statement excludes the normal-edge face. -/
theorem actual_two_block_seam_neighborhood :
  ∀ (n m : ℕ) (sign : Fin n → Bool) (childSign : Fin m → Bool) (k : Fin n),
    ∃ F : C(SeamDomain m,TwoBlock sign childSign k),
      IsClosedEmbedding F ∧
      (∀ a t,F (a,positiveTime t)=
        adjunctionCell (FiniteCorrectedOuterMark.correctedMark childSign)
          (explicitAttachMap sign (fun _=>m) k) (correctedCollar childSign (a,t))) ∧
      (∀ a t,F (a,negativeTime t)=
        adjunctionLower (i:=FiniteCorrectedOuterMark.correctedMark childSign)
          (explicitAttachMap sign (fun _=>m) k)
          (blockRay sign (originalPositiveTube sign k
            (FiniteOuterCoordinates.torusCoordinates m (ExplicitFiniteGeneratorTubes.radius sign k)
              (ExplicitFiniteGeneratorTubes.radius_pos sign k) a),inwardHeight t))) ∧
      (∀ a,F (a,positiveTime 0)=
        adjunctionCell (FiniteCorrectedOuterMark.correctedMark childSign)
          (explicitAttachMap sign (fun _=>m) k)
          (FiniteCorrectedOuterMark.correctedMark childSign a)) ∧
      IsOpen (F '' strictMiddle m) ∧
      (∀ a : FiniteKinkPorts.OuterTorus m,‖(a.2:Plane)‖<normalRadius →
        adjunctionCell (FiniteCorrectedOuterMark.correctedMark childSign)
          (explicitAttachMap sign (fun _=>m) k)
          (FiniteCorrectedOuterMark.correctedMark childSign a)∈F '' strictMiddle m)
 := by
  exact actualTwoBlockSeamNeighborhoodTarget_holds
end Poincare4D.ActualTwoBlockSeamNeighborhood
