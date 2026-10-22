import OriginalSphereIdentificationCore
import OriginalSphereSource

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


/-- The literal expanded original-data target, with no sheet identity input. -/
theorem exact_original_sphere_identification_raw :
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
          bandAttachingSphere D₃ h₃ B t ht q.2}.Finite
 := originalSphereIdentificationTarget_holds

/-- Full raw producer with no supplied flow or desired sphere identities. -/
theorem exact_original_sphere_producer_raw :
  ∀ (P : Type) [TopologicalSpace P] [ChartedSpace Euclidean4 P]
    [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
    (U : Opens P) (g : CappedCylinder (U:Set P) → ℝ)
    (hg : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ g) (a b : ℝ)
    (R : RegularBand U g a b),
    (∀c : ℝ, IsCompact {x : CappedCylinder (U:Set P) | g x≤c}) →
    ∃ B : SmoothTransportFamily U g hg a b R,
    ∀ (c₂ c₃ : ℝ)
    (D₂ : MorseChart 5 2 two_le_five c₂ fiveModel g)
    (h₂ : c₂+(handleRadius D₂)^2/2 ∈ Icc a b)
    (D₃ : MorseChart 5 3 three_le_five c₃ fiveModel g)
    (h₃ : c₃-handleHeight D₃ ∈ Icc a b)
    (t : ℝ) (ht : t∈Icc a b)
    (ε : ℝ), 0<ε →
    let _ := bandLevelChartedSpace R hg (c₂+(handleRadius D₂)^2/2) h₂
    let _ := bandLevelChartedSpace R hg (c₃-handleHeight D₃) h₃
    let _ := bandLevelChartedSpace R hg t ht
    let O := transportedTubeOpen (B.maps _ h₂ t ht) (beltTubeOpen U g D₂)
    let T := bandBeltTube D₂ h₂ B t ht
    let Q := transportedTubeOpen (B.maps _ h₃ t ht) (attachingTubeOpen U g D₃)
    let S := bandAttachingTube D₃ h₃ B t ht
    let z₃ : NormalBall (handleRadius D₃) := ⟨0,by simpa using beltNormalRadius_pos D₃⟩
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
          bandAttachingSphere D₃ h₃ B t ht q.2}.Finite
 := originalSphereProducerTarget_holds

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P]
  {U : Opens P} {g : CappedCylinder (U:Set P) → ℝ}
  {hg : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ g} {a b : ℝ}
  {R : RegularBand U g a b} {c₂ c₃ : ℝ}
  (D₂ : MorseChart 5 2 two_le_five c₂ fiveModel g)
  (h₂ : c₂+(handleRadius D₂)^2/2 ∈ Icc a b)
  (D₃ : MorseChart 5 3 three_le_five c₃ fiveModel g)
  (h₃ : c₃-handleHeight D₃ ∈ Icc a b)
  (B : SmoothTransportFamily U g hg a b R) (t : ℝ) (ht : t∈Icc a b)


/-- For ANY already selected normal parameter, both original family maps have
the required exact global identities. This lemma never rechooses the slice. -/
theorem original_selected_family_sheet_identities (v : NormalBall (handleRadius D₂)) :
    let _ := bandLevelChartedSpace R hg (c₂+(handleRadius D₂)^2/2) h₂
    let _ := bandLevelChartedSpace R hg (c₃-handleHeight D₃) h₃
    let _ := bandLevelChartedSpace R hg t ht
    let O := transportedTubeOpen (B.maps _ h₂ t ht) (beltTubeOpen U g D₂)
    let T := bandBeltTube D₂ h₂ B t ht
    let Q := transportedTubeOpen (B.maps _ h₃ t ht) (attachingTubeOpen U g D₃)
    let S := bandAttachingTube D₃ h₃ B t ht
    let z₃ : NormalBall (handleRadius D₃) := ⟨0,by simpa using beltNormalRadius_pos D₃⟩
    (∀u, originalParallelBeltFamily D₂ h₂ B t ht v u =
      normalSlice O T v (cellBoundary3Sphere.symm u)) ∧
    (∀u, originalAttachingFamily D₃ h₃ B t ht u =
      normalSlice Q S z₃ (cellBoundary3Sphere.symm u)) := by
  let _ := bandLevelChartedSpace R hg (c₂+(handleRadius D₂)^2/2) h₂
  let _ := bandLevelChartedSpace R hg (c₃-handleHeight D₃) h₃
  let _ := bandLevelChartedSpace R hg t ht
  constructor
  · intro u; rfl
  · intro u
    exact congrFun (bandAttachingTube_zero_section D₃ h₃ B t ht).symm
      (cellBoundary3Sphere.symm u)

/-- Both full native source maps for an already selected slice; rewriting by
these identities transports every derivative vector in the same actual fiber. -/
theorem original_selected_native_maps (v : NormalBall (handleRadius D₂)) :
    let _ := bandLevelChartedSpace R hg (c₂+(handleRadius D₂)^2/2) h₂
    let _ := bandLevelChartedSpace R hg (c₃-handleHeight D₃) h₃
    let _ := bandLevelChartedSpace R hg t ht
    let O := transportedTubeOpen (B.maps _ h₂ t ht) (beltTubeOpen U g D₂)
    let T := bandBeltTube D₂ h₂ B t ht
    let Q := transportedTubeOpen (B.maps _ h₃ t ht) (attachingTubeOpen U g D₃)
    let S := bandAttachingTube D₃ h₃ B t ht
    let z₃ : NormalBall (handleRadius D₃) := ⟨0,by simpa using beltNormalRadius_pos D₃⟩
    (fun u => originalParallelBeltFamily D₂ h₂ B t ht v (cellBoundary3Sphere u)) =
      normalSlice O T v ∧
    (fun u => originalAttachingFamily D₃ h₃ B t ht (cellBoundary3Sphere u)) =
      normalSlice Q S z₃ := by
  let _ := bandLevelChartedSpace R hg (c₂+(handleRadius D₂)^2/2) h₂
  let _ := bandLevelChartedSpace R hg (c₃-handleHeight D₃) h₃
  let _ := bandLevelChartedSpace R hg t ht
  obtain ⟨hf,hk⟩ := original_selected_family_sheet_identities D₂ h₂ D₃ h₃ B t ht v
  constructor
  · funext u
    simpa only [cellBoundary3Sphere.symm_apply_apply] using hf (cellBoundary3Sphere u)
  · funext u
    simpa only [cellBoundary3Sphere.symm_apply_apply] using hk (cellBoundary3Sphere u)

/-- Both maps have the actual metric-sphere smooth source expected by the
signed-family construction, using the genuine source diffeomorphism. -/
theorem original_selected_family_smooth (v : NormalBall (handleRadius D₂)) :
    let _ := bandLevelChartedSpace R hg t ht
    ContMDiff (𝓡 2) (𝓡∂ 4) ∞ (originalParallelBeltFamily D₂ h₂ B t ht v) ∧
    ContMDiff (𝓡 2) (𝓡∂ 4) ∞ (originalAttachingFamily D₃ h₃ B t ht) := by
  let _ := bandLevelChartedSpace R hg (c₂+(handleRadius D₂)^2/2) h₂
  let _ := bandLevelChartedSpace R hg t ht
  constructor
  · exact (normalSlice_smooth _ (bandBeltTube D₂ h₂ B t ht) v).comp
      originalSphereSourceDiffeomorph.symm.contMDiff
  · exact (bandAttachingSphere_smooth D₃ h₃ B t ht).comp
      originalSphereSourceDiffeomorph.symm.contMDiff

/-- Exact original unperturbed belt sphere at normal zero. No nonzero selected
parallel sphere is identified with this old zero sphere. -/
theorem original_belt_family_at_zero (u : CleanSphereArcs.SphereTwo) :
    originalParallelBeltFamily D₂ h₂ B t ht
      ⟨0,by simpa using beltNormalRadius_pos D₂⟩ u =
      bandBeltSphere D₂ h₂ B t ht (cellBoundary3Sphere.symm u) :=
  congrFun (actualBandParallelBeltSphere_zero D₂ h₂ B t ht) (cellBoundary3Sphere.symm u)

#print axioms exact_original_sphere_identification_raw
#print axioms original_selected_family_sheet_identities
#print axioms original_selected_family_smooth
end Poincare4D.ActualOriginalSphereIdentification
