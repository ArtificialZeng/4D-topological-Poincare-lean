import OuterZeroGeometryCore

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualSupportedOuterClipZeroFamily
open Set Function Filter Metric Topology unitInterval
open scoped ContDiff Manifold
open ManifoldRelativeImmersion ActualOriginalJointPlumbing ActualOriginalJointWholeSource
open ActualOriginalJointResidual ActualOriginalResidualBoundary ActualOriginalResidualNormalTubes
open ActualOriginalFiniteCollars ActualOriginalTubeWindows ActualOriginalAttachingCollar
open ActualOriginalOpenWindows ActualFootProductIsotopy ActualOriginalFiniteSupportedKAggregate
open ActualResidualFamilyPhysicalRoom ActualOriginalSupportedEndpointCollars
open ActualSupportedEndpointMatchingWindows ActualOriginalSupportedOverlap
open ActualSupportedCrossOverlapScaling ActualNativeCellCollapse ActualOriginalOpenNeighborhood
open ActualSupportedSourceCoreControl ActualSupportedOpenUnionHomotopy ActualOuterOnlySourceClip
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]

theorem supportedOuterClipZeroFamilyTarget_holds : supportedOuterClipZeroFamilyTarget := by
  intro X _ _ _ _ rc rg hc hg cap g J D B H Lold Cx Q P RC RO E Cs hResidual hWhole
  obtain ⟨Cc,⟨Cg⟩⟩ := produce_outer_caller_rooms rc rg D B H Lold Cx Q P RC RO E Cs hc hg hResidual
  obtain ⟨SC⟩ := supportedSourceCoreControlTarget_holds X cap g (closedBall 0 rc) (closedBall 0 rg)
    J D B H Lold Cx Q P RC RO E Cs hWhole
  let rho := overlapCommonRadius D B H Q P RC RO E (crossEpsBound D B H Lold Cx)
    (crossEtaBound D B H Lold Cx) Cs.matching Cs.localization.refinements / 2
  have hRho : 0 < rho := half_pos Cs.localization.common_pos
  have hRhoLe : rho ≤ overlapCommonRadius D B H Q P RC RO E (crossEpsBound D B H Lold Cx)
      (crossEtaBound D B H Lold Cx) Cs.matching Cs.localization.refinements :=
    half_le_self Cs.localization.common_pos.le
  have hTube := local_zero_clip_in_tube rc rg D B H Lold Cx Q P RC RO E Cs Cc Cg rho hRho
  exact ⟨{
    capRoom := Cc
    opposingRoom := Cg
    rho := rho
    rho_pos := hRho
    rho_le_common := hRhoLe
    caller_in_new_domain := outer_caller_domain rc rg D B H Lold Cx Q P RC RO E Cs Cc Cg rho hRhoLe
    caller_clip := outer_caller_clip rc rg D B H Lold Cx Q P RC RO E Cs Cc Cg rho hRho
    joint_continuous := local_zero_clip_continuous rc rg D B H Lold Cx Q P RC RO E Cs Cc Cg rho hRho hRhoLe hc hg
    in_tube := hTube
    in_union := fun tag s p hp => by
      have ht := hTube tag s p hp
      cases tag
      · exact Or.inl (Or.inr ht)
      · exact Or.inl (Or.inl ht)
    start := local_zero_clip_start rc rg D B H Q P
    finish := local_zero_clip_finish rc rg D B H Lold Cx Q P RC RO E Cs Cc Cg rho
    fixed_disk_zero := local_zero_clip_fixed_disk rc rg D B H Lold Cx Q P RC RO E Cs SC hc hg
    cell_agreement := local_zero_clip_cell_agreement rc rg D B H Lold Cx Q P RC RO E Cs Cc Cg rho hRhoLe SC hc hg
  }⟩

end Poincare4D.ActualSupportedOuterClipZeroFamily
#print axioms Poincare4D.ActualSupportedOuterClipZeroFamily.supportedOuterClipZeroFamilyTarget_holds
