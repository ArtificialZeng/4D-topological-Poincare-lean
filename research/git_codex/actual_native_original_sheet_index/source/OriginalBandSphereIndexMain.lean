import TwoSheetGermIndexCore

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualNativeOriginalSheetIndex
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.ManifoldCellAttachment
open ProperMorseHandleAttachment ProperMorseHandleCharts ActualMorseLevelSpheres
open ActualSmoothMorseNormalProducts ActualMorseSphereNormalFraming
open ActualRegularMiddleLevelSmooth ActualRegularMiddleLevelBoundary
open ProperCobordism NativeComparisonTransport RegularLevelSmoothTransport
open FramedSphereTransport TransverseSphereIntersections NormalTubeParallelTransversality
open ManifoldRelativeImmersion
open CleanSphereArcs ActualWhitneyCircle WholeWhitneyCollar ActualMatchedWhitneyCollar
open OpenEqOnWhitneyCollar ActualEndpointIntersectionCoefficients
open ActualSphereCoorientationIndex CanonicalSphereArcNormal ActualEndpointWhitneyDeterminants
open ActualNativeOrientationNextSpec ActualOriginalSphereIdentification
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

open ActualNativeSheetIndexSpec
open ActualNativeEndpointOrientation

/-- The original SAME flow, target level and selected parallel parameter supply
both full sheet germs and metric-source smoothness internally. No slice is reselected. -/
theorem originalBandSphereIndexTarget_holds : originalBandSphereIndexTarget := by
  intro P _ _ _ _ U g hg a b R c₂ c₃ D₂ h₂ D₃ h₃ B t ht
  let _ := bandLevelChartedSpace R hg (c₂+(handleRadius D₂)^2/2) h₂
  let _ := bandLevelChartedSpace R hg (c₃-handleHeight D₃) h₃
  let _ := bandLevelChartedSpace R hg t ht
  let _ : IsManifold JFour ∞ (FullLevel U g t) := actualFullLevel_isManifold U g hg t
    (bandInteriorRegular R t ht) (bandBottomRegular R t ht) (bandTopRegular R t ht)
  let O := transportedTubeOpen (B.maps _ h₂ t ht) (beltTubeOpen U g D₂)
  let T := bandBeltTube D₂ h₂ B t ht
  let Q := transportedTubeOpen (B.maps _ h₃ t ht) (attachingTubeOpen U g D₃)
  let S := bandAttachingTube D₃ h₃ B t ht
  let z₃ : NormalBall (handleRadius D₃) := ⟨0,by simpa using beltNormalRadius_pos D₃⟩
  dsimp only
  intro oX v A γL γR E j hj ηL ηR sL sR hηL hηR hrL hrR hpL hpR
  have hsmooth := original_selected_family_smooth D₂ h₂ D₃ h₃ B t ht v
  have hmaps := original_selected_native_maps D₂ h₂ D₃ h₃ B t ht v
  have hgL : originalFirstSheetGerms E (originalParallelBeltFamily D₂ h₂ B t ht v) := by
    intro u hu
    exact Filter.Eventually.of_forall (fun z => congrFun hmaps.1 z)
  have hgR : originalSecondSheetGerms E (originalAttachingFamily D₃ h₃ B t ht) := by
    intro u hu
    exact Filter.Eventually.of_forall (fun z => congrFun hmaps.2 z)
  have h := twoSheetGermIndexTarget_holds (FullLevel U g t) oX
    (handleRadius D₂) (handleRadius D₃) O T Q S v z₃ A γL γR E
    (originalParallelBeltFamily D₂ h₂ B t ht v) (originalAttachingFamily D₃ h₃ B t ht)
    hsmooth.1 hsmooth.2 hgL hgR j hj ηL ηR sL sR hηL hηR hrL hrR hpL hpR
  exact ⟨h.2.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2.2⟩

end Poincare4D.ActualNativeOriginalSheetIndex
#print axioms Poincare4D.ActualNativeOriginalSheetIndex.originalBandSphereIndexTarget_holds
