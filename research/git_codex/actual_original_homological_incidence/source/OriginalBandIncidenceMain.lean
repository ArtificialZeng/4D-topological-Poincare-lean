import HomologicalIncidenceMain
import OriginalBandIncidenceCore
import OriginalSphereIdentificationConsumer

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualOriginalHomologicalIncidence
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


open ActualWhitneyMeetingEndpointSignComparison ActualTransverseSphereCornerChart


open ActualOriginalNormalTubeCollapse

open ActualOriginalParallelCollapseHomotopy

theorem actual_original_band_homological_incidence : originalBandHomologicalIncidenceTarget :=
  originalBandHomologicalIncidenceTarget_holds

theorem actual_original_band_homological_incidence_literal :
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
    let _O := transportedTubeOpen (B.maps _ h₂ t ht) (beltTubeOpen U g D₂)
    let _T := bandBeltTube D₂ h₂ B t ht
    let Q := transportedTubeOpen (B.maps _ h₃ t ht) (attachingTubeOpen U g D₃)
    let S := bandAttachingTube D₃ h₃ B t ht
    let _z₃ : NormalBall (handleRadius D₃) := ⟨0,by simpa using beltNormalRadius_pos D₃⟩
    let f := originalParallelBeltFamily D₂ h₂ B t ht
    let k := originalAttachingFamily D₃ h₃ B t ht
    ∃ (e : OnePoint (NormalBall (handleRadius D₃)) ≃ₜ CleanSphereArcs.SphereTwo)
      (D : NormalBall (handleRadius D₂) → ℤ),
      (∀ v,D v=tubeIncidenceDegree Q S e (f v)) ∧
      (∀ v₀ v₁,D v₀=D v₁) ∧
      (∀ v,Disjoint (range (f v)) (range k) → D v=0) ∧
      (∀ v,D v≠0 → ∃ z,f v z∈range k) ∧
      ∀ e' : OnePoint (NormalBall (handleRadius D₃)) ≃ₜ CleanSphereArcs.SphereTwo,
        ∃ u : ℤ,(u=1 ∨ u = -1) ∧ ∀ v,tubeIncidenceDegree Q S e' (f v)=u*D v
 := actual_original_band_homological_incidence

end Poincare4D.ActualOriginalHomologicalIncidence
#print axioms Poincare4D.ActualOriginalHomologicalIncidence.actual_original_band_homological_incidence
