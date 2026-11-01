import MetricGlobalMain
import NativeSheetIndexCancellation

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualWhitneyMetricGlobalOrientation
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

open ActualWhitneyMeetingEndpointSignComparison ActualNativeOriginalSheetIndex

/-- Actual original Morse-band maps, SAME original source curves and SAME W.
The maps/complete germs are original producers, never supplied as successful comparison inputs.
The final iff still proves no actual incidence vanishing. -/
theorem original_band_metric_global_coefficient_consumer :
  ∀ (P : Type) [TopologicalSpace P] [ChartedSpace Euclidean4 P]
    [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
    (U : Opens P) (g : CappedCylinder (U:Set P) → ℝ)
    (hg : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ g) (a b : ℝ)
    (R : RegularBand U g a b) (c₂ c₃ : ℝ)
    (D₂ : MorseChart 5 2 two_le_five c₂ fiveModel g)
    (h₂ : c₂+(handleRadius D₂)^2/2 ∈ Icc a b)
    (D₃ : MorseChart 5 3 three_le_five c₃ fiveModel g)
    (h₃ : c₃-handleHeight D₃ ∈ Icc a b)
    (B : SmoothTransportFamily U g hg a b R) (t : ℝ) (ht : t∈Icc a b),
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
    ∀ (oX : DifferentialGeometry.ManifoldOrientation JFour (FullLevel U g t) 4)
      (v : NormalBall (handleRadius D₂))
      (A : TubeArcData O T Q S v z₃) (γL γR : ℝ → CellBoundary 3)
      (E : OpenTwoMatchedEdges O T Q S v z₃ A γL γR),
    let f := originalParallelBeltFamily D₂ h₂ B t ht v
    let k := originalAttachingFamily D₃ h₃ B t ht
    ∀ (_W : OpenWholeCollar O T Q S v z₃ E),
    (∀ (j : ℝ) (hj : j=0 ∨ j=1),
      globalMetricCoefficient oX E j hj=orientedSphereIndex oX f k γL γR j j) ∧
    (ActualWholeWhitneyBoundarySection.EndpointCompatibility E ↔
      orientedSphereIndex oX f k γL γR 0 0+orientedSphereIndex oX f k γL γR 1 1=0) := by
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
  intro oX v A γL γR E W
  have H := originalBandSphereIndexTarget_holds P U g hg a b R c₂ c₃ D₂ h₂ D₃ h₃ B t ht
    oX v A γL γR E
  have hidx : ∀ (j : ℝ) (hj : j=0 ∨ j=1),
      globalMetricCoefficient oX E j hj=
        orientedSphereIndex oX (originalParallelBeltFamily D₂ h₂ B t ht v)
          (originalAttachingFamily D₃ h₃ B t ht) γL γR j j := by
    intro j hj
    have htime : j∈Icc (0:ℝ) 1 := by rcases hj with rfl|rfl <;> constructor <;> norm_num
    have hi := H j hj γL γR j j
      (local_ribbon_curve_smooth E.edges.F.P) (local_ribbon_curve_smooth E.edges.F.V)
      (local_left_gamma_regular E j htime) (same_original_right_gamma_regular E j htime) rfl rfl
    exact (global_metric_coefficient_eq_native oX E j hj).trans hi.2.1.symm
  refine ⟨hidx,?_⟩
  rw [←hidx 0 (Or.inl rfl),←hidx 1 (Or.inr rfl)]
  exact compatibility_iff_global_metric_sum_zero oX E W

end Poincare4D.ActualWhitneyMetricGlobalOrientation
#print axioms Poincare4D.ActualWhitneyMetricGlobalOrientation.original_band_metric_global_coefficient_consumer
