import OriginalBandFiniteCore

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.ActualOriginalSphereIdentification
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.ManifoldCellAttachment
open ProperMorseHandleAttachment ProperMorseHandleCharts ActualMorseLevelSpheres
open ActualSmoothMorseNormalProducts ActualMorseSphereNormalFraming
open ActualRegularMiddleLevelSmooth ActualRegularMiddleLevelBoundary
open ProperCobordism NativeComparisonTransport RegularLevelSmoothTransport
open FramedSphereTransport TransverseSphereIntersections NormalTubeParallelTransversality
open CleanSphereArcs ActualSphereCoorientationIndex CanonicalSphereArcNormal
open ActualEndpointIntersectionCoefficients ActualTransverseSphereCornerChart
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace


theorem actual_original_band_finite_local_count : originalSphereFiniteCountTarget :=
  originalSphereFiniteCountTarget_holds

theorem actual_original_band_finite_local_count_literal :
  ∀ (P : Type) [TopologicalSpace P] [ChartedSpace Euclidean4 P]
    [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
    (U : Opens P) (g : CappedCylinder (U:Set P) → ℝ)
    (hg : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ g) (a b : ℝ)
    (R : RegularBand U g a b) (c₂ c₃ : ℝ)
    (D₂ : MorseChart 5 2 two_le_five c₂ fiveModel g)
    (h₂ : c₂+(handleRadius D₂)^2/2 ∈ Icc a b)
    (D₃ : MorseChart 5 3 three_le_five c₃ fiveModel g)
    (h₃ : c₃-handleHeight D₃ ∈ Icc a b)
    (B : SmoothTransportFamily U g hg a b R) (t : ℝ) (ht : t∈Icc a b)
    (ε : ℝ), 0<ε →
    let _ := bandLevelChartedSpace R hg (c₂+(handleRadius D₂)^2/2) h₂
    let _ := bandLevelChartedSpace R hg (c₃-handleHeight D₃) h₃
    let _ := bandLevelChartedSpace R hg t ht
    let O := transportedTubeOpen (B.maps _ h₂ t ht) (beltTubeOpen U g D₂)
    let T := bandBeltTube D₂ h₂ B t ht
    let Q := transportedTubeOpen (B.maps _ h₃ t ht) (attachingTubeOpen U g D₃)
    let S := bandAttachingTube D₃ h₃ B t ht
    let z₃ : NormalBall (handleRadius D₃) := ⟨0,by simpa using beltNormalRadius_pos D₃⟩
    ∃ e : OnePoint (NormalBall (handleRadius D₃)) ≃ₜ CleanSphereArcs.SphereTwo,
    ∃ v : NormalBall (handleRadius D₂), ‖v.val‖<ε ∧
      let f := originalParallelBeltFamily D₂ h₂ B t ht v
      let k := originalAttachingFamily D₃ h₃ B t ht
      (∀u, f u=normalSlice O T v (cellBoundary3Sphere.symm u)) ∧
      (∀u, k u=normalSlice Q S z₃ (cellBoundary3Sphere.symm u)) ∧
      (∀u, mfderiv 𝓘(ℝ,E2) (𝓡∂ 4) (fun w => f (cellBoundary3Sphere w)) u =
        mfderiv 𝓘(ℝ,E2) (𝓡∂ 4) (normalSlice O T v) u) ∧
      (∀u, mfderiv 𝓘(ℝ,E2) (𝓡∂ 4) (fun w => k (cellBoundary3Sphere w)) u =
        mfderiv 𝓘(ℝ,E2) (𝓡∂ 4) (normalSlice Q S z₃) u) ∧
      (∀(γ : ℝ → CellBoundary 3) (s : ℝ),
        integerSign (arcReadingDet
          ((mfderiv (𝓡∂ 4) 𝓘(ℝ,E2) (ambientNormal Q S)
              (f (cellBoundary3Sphere (γ s)))).comp
            (mfderiv 𝓘(ℝ,E2) (𝓡∂ 4) (fun w => f (cellBoundary3Sphere w)) (γ s))) γ s) =
          actualCoorientedArcIndex O T Q S v γ s) ∧
      (∀u w (h : actualBandParallelBeltSphere D₂ h₂ B t ht v u =
          bandAttachingSphere D₃ h₃ B t ht w),
        MeetTransverseAt (actualBandParallelBeltSphere D₂ h₂ B t ht v)
          (bandAttachingSphere D₃ h₃ B t ht) u w h) ∧
      {q : CellBoundary 3×CellBoundary 3 |
        actualBandParallelBeltSphere D₂ h₂ B t ht v q.1 =
          bandAttachingSphere D₃ h₃ B t ht q.2}.Finite ∧
      ∃ hf : {z : CleanSphereArcs.SphereTwo | f z∈Set.range
          (ActualWhitneyMeetingEndpointSignComparison.sliceMap Q S z₃)}.Finite,
        ActualOriginalHomologicalIncidence.tubeIncidenceDegree Q S e f =
          ∑ᶠ p : {z : CleanSphereArcs.SphereTwo | f z∈Set.range
              (ActualWhitneyMeetingEndpointSignComparison.sliceMap Q S z₃)},
            ActualSphereFiniteLocalDegree.actualTubeSourceIndex Q S e f z₃ hf p
 := originalSphereFiniteCountTarget_holds

/-- The entire earlier original-data specification is still supplied, with no field dropped. -/
theorem actual_original_band_finite_identification_preserved : originalSphereIdentificationTarget :=
  originalSphereFiniteCount_forget actual_original_band_finite_local_count

end Poincare4D.ActualOriginalSphereIdentification
#print axioms Poincare4D.ActualOriginalSphereIdentification.actual_original_band_finite_local_count
