import TwistedWholeTarget
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualTwistedWholePrescribedSection
open ActualWholeWhitneyBoundarySection ActualImmersionNormalFrame ActualNormalQuotientBundle
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
open WholeWhitneyCollar ActualMatchedWhitneyCollar OpenEqOnWhitneyCollar
open NormalTubeParallelTransversality ActualOpenEdgeWhitney
open ManifoldRelativeImmersion ActualCollarImmersionBridge
open SameRichCollarGenericDisk ActualLowerWhitneyRepresentative CanonicalSphereArcNormal
open ActualBoundaryTwistStrip EndpointFlatTwistStrip ClosedBoundaryTwistPatch ActualNativeTwistRoom
attribute [local instance] TopologicalSpace.Opens.instChartedSpace
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
variable {r s : ℝ} {O : Opens X}
  {T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,JFour⟯ O}
  {Q : Opens X} {S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,JFour⟯ Q}
  {a : NormalBall r} {b : NormalBall s}
variable {A : TubeArcData O T Q S a b} {γL γR : ℝ→CellBoundary 3}
  {E : OpenTwoMatchedEdges O T Q S a b A γL γR}
  {W : OpenWholeCollar O T Q S a b E} {F : C(Lens,X)} {N : Set (ℝ×ℝ)}
  {B : ProtectedGenericDisk W.collar F N}


open ActualTwistedPrescribedLowerSection

theorem canonical_normal_equal (room : NativeRoom A E W F N B) (t : ℝ) :
    room.sphere.normal t=canonicalNativeNormal γL t := by
  apply cell_sphere_inclusion_injective (γL t)
  rw [room.sphere.canonical t,canonicalNativeNormal_inclusion γL (actual_ribbon_curve_smooth E.edges.F.P) t]
  rfl

theorem literal_lower_middle (theta : WholeBoundarySection B) (hlit : LiteralTheta theta)
    (t : unitInterval) (h0 : endpointRoom E≤(t:ℝ)) (h1 : (t:ℝ)≤1-endpointRoom E) :
    theta.lift (lowerFrontier t)=tangentSpaceCast JFour
      (normalSlice O T a (γL t)) (B.beta (frontierBase (lowerFrontier t)))
      (theta.sign • lowerNativeLift O T a γL (canonicalNativeNormal γL) t) := by
  rw [hlit,actualFrontierLift,frontierNativeCurve_lower,edgeCurve_middle E theta.sign false t h0 h1]
  rfl

theorem theta_sign_ne_zero (theta : WholeBoundarySection B) : theta.sign≠0 := by
  rcases theta.sign_unit with h|h <;> rw [h] <;> norm_num

end Poincare4D.ActualTwistedWholePrescribedSection
