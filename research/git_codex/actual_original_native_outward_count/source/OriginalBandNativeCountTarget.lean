import NativeOutwardTarget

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



open ActualOriginalFiniteSphereChart ActualSphereChartLocalIndex ActualSphereFiniteLocalDegree
open ActualWhitneyMeetingEndpointSignComparison
open DifferentialGeometry.LocalDegree
local instance : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3))=2+1) := ⟨by simp⟩


open ActualSphereHomologyOutwardComparison
/-- ENTIRE same-original outward-count contract, plus native signed readings for
actual marked regular arcs and their full source presentation. No successful sign,
zero, normalization or matching-disk hypothesis is added to the original inputs. -/
def originalBandNativeCountTarget : Prop :=
  ∃ κ : ℤ,(κ=1 ∨ κ= -1) ∧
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
    let d := actualFiniteSphereChart e z₃
    let μ := κ * sphereChartFactor d (e (z₃ : OnePoint (NormalBall (handleRadius D₃))))
      (by rw [actualFiniteSphereChart_source]; exact ⟨z₃,rfl⟩)
    (μ=1 ∨ μ= -1) ∧
    ∃ v : NormalBall (handleRadius D₂), ‖v.val‖<ε ∧
      let f := originalParallelBeltFamily D₂ h₂ B t ht v
      let k := originalAttachingFamily D₃ h₃ B t ht
      (∀u, f u=normalSlice O T v (cellBoundary3Sphere.symm u)) ∧
      (∀u, k u=normalSlice Q S z₃ (cellBoundary3Sphere.symm u)) ∧
      (∀u, mfderiv 𝓘(ℝ,ActualSmoothMorseNormalProducts.E2) (𝓡∂ 4) (fun w => f (cellBoundary3Sphere w)) u =
        mfderiv 𝓘(ℝ,ActualSmoothMorseNormalProducts.E2) (𝓡∂ 4) (normalSlice O T v) u) ∧
      (∀u, mfderiv 𝓘(ℝ,ActualSmoothMorseNormalProducts.E2) (𝓡∂ 4) (fun w => k (cellBoundary3Sphere w)) u =
        mfderiv 𝓘(ℝ,ActualSmoothMorseNormalProducts.E2) (𝓡∂ 4) (normalSlice Q S z₃) u) ∧
      (∀(γ : ℝ → CellBoundary 3) (s : ℝ),
        ActualEndpointIntersectionCoefficients.integerSign (arcReadingDet
          ((mfderiv (𝓡∂ 4) 𝓘(ℝ,ActualSmoothMorseNormalProducts.E2) (ambientNormal Q S)
              (f (cellBoundary3Sphere (γ s)))).comp
            (mfderiv 𝓘(ℝ,ActualSmoothMorseNormalProducts.E2) (𝓡∂ 4) (fun w => f (cellBoundary3Sphere w)) (γ s))) γ s) =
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
        (ActualOriginalHomologicalIncidence.tubeIncidenceDegree Q S e f =
          ∑ᶠ p : {z : CleanSphereArcs.SphereTwo | f z∈Set.range
              (ActualWhitneyMeetingEndpointSignComparison.sliceMap Q S z₃)},
            ActualSphereFiniteLocalDegree.actualTubeSourceIndex Q S e f z₃ hf p) ∧
        (ActualOriginalHomologicalIncidence.tubeIncidenceDegree Q S e f=
          μ * ∑ᶠ p : {z : CleanSphereArcs.SphereTwo | f z∈Set.range (sliceMap Q S z₃)},
            outwardNormalIndex Q S f z₃ p.val) ∧
        (∀ (Γ : {z : CleanSphereArcs.SphereTwo | f z∈Set.range (sliceMap Q S z₃)} → ℝ → CellBoundary 3)
            (τ : {z : CleanSphereArcs.SphereTwo | f z∈Set.range (sliceMap Q S z₃)} → ℝ),
          (∀ p,ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,ActualSmoothMorseNormalProducts.E2) ∞ (Γ p)) →
          (∀ p,Injective (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ActualSmoothMorseNormalProducts.E2) (Γ p) (τ p))) →
          (∀ p,sourceSphere (Γ p (τ p))=p.val) →
          ActualOriginalHomologicalIncidence.tubeIncidenceDegree Q S e f=
            μ * ∑ᶠ p : {z : CleanSphereArcs.SphereTwo | f z∈Set.range (sliceMap Q S z₃)},
              actualCoorientedArcIndex O T Q S v (Γ p) (τ p)) ∧
        ∀ p : {z : CleanSphereArcs.SphereTwo | f z∈Set.range (sliceMap Q S z₃)},
          let c := chartAt ActualSphereChartLocalIndex.E p.val
          let n := fun z=>ambientNormal Q S (f (c.symm z))-z₃.val
          ∃ hi : isolatedZero n (c p.val),
            DifferentiableAt ℝ n (c p.val) ∧ (fderiv ℝ n (c p.val)).IsInvertible ∧
            LinearMap.det (fderiv ℝ n (c p.val)).toLinearMap≠0 ∧
            actualTubeSourceIndex Q S e f z₃ hf p=
              sphereChartFactor c p.val (mem_chart_source ActualSphereChartLocalIndex.E p.val) *
                sphereChartFactor d (e (z₃ : OnePoint (NormalBall (handleRadius D₃))))
                  (by rw [actualFiniteSphereChart_source]; exact ⟨z₃,rfl⟩) *
                euclideanLocalDegree n (c p.val) hi ∧
            actualTubeSourceIndex Q S e f z₃ hf p=
              sphereChartFactor c p.val (mem_chart_source ActualSphereChartLocalIndex.E p.val) *
                sphereChartFactor d (e (z₃ : OnePoint (NormalBall (handleRadius D₃))))
                  (by rw [actualFiniteSphereChart_source]; exact ⟨z₃,rfl⟩) *
                (SignType.sign (LinearMap.det (fderiv ℝ n (c p.val)).toLinearMap) : ℤ) ∧
            actualTubeSourceIndex Q S e f z₃ hf p=μ * outwardNormalIndex Q S f z₃ p.val ∧
            ∀ (γ : ℝ → CellBoundary 3) (s : ℝ),
              ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,ActualSmoothMorseNormalProducts.E2) ∞ γ →
              Injective (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ActualSmoothMorseNormalProducts.E2) γ s) →
              sourceSphere (γ s)=p.val →
              actualTubeSourceIndex Q S e f z₃ hf p=μ * actualCoorientedArcIndex O T Q S v γ s

end Poincare4D.ActualOriginalSphereIdentification
#print axioms Poincare4D.ActualOriginalSphereIdentification.originalBandNativeCountTarget
