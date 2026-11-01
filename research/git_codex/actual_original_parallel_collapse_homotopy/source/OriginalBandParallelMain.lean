import ParallelCollapseMain
import OriginalBandParallelCore
import OriginalSphereIdentificationConsumer

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualOriginalParallelCollapseHomotopy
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

theorem actual_original_band_parallel_homotopy : originalBandParallelHomotopyTarget :=
  originalBandParallelHomotopyTarget_holds

theorem actual_original_band_parallel_homotopy_literal :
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
    let _T := bandBeltTube D₂ h₂ B t ht
    let Q := transportedTubeOpen (B.maps _ h₃ t ht) (attachingTubeOpen U g D₃)
    let S := bandAttachingTube D₃ h₃ B t ht
    let z₃ : NormalBall (handleRadius D₃) := ⟨0,by simpa using beltNormalRadius_pos D₃⟩
    ∃ e : OnePoint (NormalBall (handleRadius D₃)) ≃ₜ CleanSphereArcs.SphereTwo,
      ∀ (v₀ v₁ : NormalBall (handleRadius D₂)),
      let f₀ := originalParallelBeltFamily D₂ h₂ B t ht v₀
      let f₁ := originalParallelBeltFamily D₂ h₂ B t ht v₁
      let k := originalAttachingFamily D₃ h₃ B t ht
      ∃ H : f₀.Homotopy f₁,
        (∀ p,H p=originalParallelBeltFamily D₂ h₂ B t ht (normalInterpolate v₀ v₁ p.1) p.2) ∧
        (∀ p,H p∈O) ∧
        ∃ K : (collapsedSphereMap Q S e f₀).Homotopy (collapsedSphereMap Q S e f₁),
          (∀ p,K p=e (normalTubeCollapse Q S (H p))) ∧
          ∀ u : unitInterval,
            {z | K (u,z)=e (z₃ : OnePoint (NormalBall (handleRadius D₃)))}=
              {z | originalParallelBeltFamily D₂ h₂ B t ht (normalInterpolate v₀ v₁ u) z∈range k} ∧
            range (originalParallelBeltFamily D₂ h₂ B t ht (normalInterpolate v₀ v₁ u)) ∩ range k=
              originalParallelBeltFamily D₂ h₂ B t ht (normalInterpolate v₀ v₁ u) ''
                {z | K (u,z)=e (z₃ : OnePoint (NormalBall (handleRadius D₃)))}
 := actual_original_band_parallel_homotopy

end Poincare4D.ActualOriginalParallelCollapseHomotopy
#print axioms Poincare4D.ActualOriginalParallelCollapseHomotopy.actual_original_band_parallel_homotopy
