import EndpointSignedMeetingTarget

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff Classical unitInterval
namespace Poincare4D.ActualWhitneyEndpointSignedMeeting
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
open WholeWhitneyCollar ActualMatchedWhitneyCollar OpenEqOnWhitneyCollar
open NormalTubeParallelTransversality ActualOpenEdgeWhitney ActualCornerCollarGerms
open ActualLowerWhitneyRepresentative ActualZeroCornerLowerDeterminant
open ActualZeroCornerSignConstancy ActualOneCornerLowerCoefficient
open ManifoldRelativeImmersion ActualImmersionNormalFrame ActualNormalQuotientBundle
open SameRichCollarGenericDisk ActualCollarImmersionBridge ActualTransverseSphereCornerChart
open PrescribedCornerNormalFrame PrescribedLocalCornerPatch ActualWholeWhitneyBoundarySection
attribute [local instance] TopologicalSpace.Opens.instChartedSpace

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
variable {r s : ℝ} {O : Opens X}
  {T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,JFour⟯ O}
  {Q : Opens X} {S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,JFour⟯ Q}
  {a : NormalBall r} {b : NormalBall s}
  {A : TubeArcData O T Q S a b} {γL γR : ℝ → CellBoundary 3}

/-- Actual native normal reading is continuous at every original arc point in the second tube,
including endpoints; no near-endpoint interval or desired determinant sign is required. -/
theorem canonical_second_reading_continuousAt_in_tube
    (E : OpenTwoMatchedEdges O T Q S a b A γL γR) (t : ℝ)
    (hpoint : A.arcs.leftExtension t ∈ Q) :
    ContinuousAt (canonicalSecondNormalReading E) t := by
  have hQ : normalSlice O T a (γL t) ∈ Q := by
    rw [E.edges.F.left_arc]
    exact hpoint
  let u : ℝ → TangentBundle (𝓡∂ 4) X := fun q =>
    ⟨normalSlice O T a (γL q),
      lowerNativeLift O T a γL (CanonicalSphereArcNormal.canonicalNativeNormal γL) q⟩
  have hu : Continuous u := actual_lower_native_lift_continuous O T a γL _
    (CanonicalSphereArcNormal.canonicalNativeNormal_continuous γL (actual_ribbon_curve_smooth E.edges.F.P))
  have hN : ContMDiffAt (𝓡∂ 4) 𝓘(ℝ,E2) ∞ (ambientNormal Q S) (u t).1 :=
    ambientNormal_smoothAt Q S hQ
  have hsnd : Continuous (fun p : TangentBundle 𝓘(ℝ,E2) E2 => p.2) :=
    (contMDiff_snd_tangentBundle_modelSpace E2 𝓘(ℝ,E2) (n:=∞)).continuous
  have hh := hsnd.continuousAt.comp
    ((hN.continuousAt_tangentMap (x₀:=u t) (by simp)).comp hu.continuousAt)
  convert hh using 1
  funext q
  change mfderiv (𝓡∂ 4) 𝓘(ℝ,E2) (ambientNormal Q S) (A.arcs.leftExtension q)
    (lowerNativeLift O T a γL (CanonicalSphereArcNormal.canonicalNativeNormal γL) q) =
      mfderiv (𝓡∂ 4) 𝓘(ℝ,E2) (ambientNormal Q S) (normalSlice O T a (γL q))
        (lowerNativeLift O T a γL (CanonicalSphereArcNormal.canonicalNativeNormal γL) q)
  rw [E.edges.F.left_arc]

end Poincare4D.ActualWhitneyEndpointSignedMeeting
#print axioms Poincare4D.ActualWhitneyEndpointSignedMeeting.canonical_second_reading_continuousAt_in_tube
