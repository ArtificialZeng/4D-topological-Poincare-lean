import WholeChanged
import WholeAPI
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

theorem transported_native_continuous (room : NativeRoom A E W F N B) (ε τ : ℝ)
    (theta : WholeBoundarySection B) (sg : Bool) (beta : ℂ→X)
    (G : TwistGeometry room ε τ sg beta) :
    Continuous (fun p : Frontier =>
      (⟨beta (frontierBase p),transportedLift theta beta p⟩ : TangentBundle JFour X)) := by
  exact native_cast_continuous _ _ (fun p => (G.boundary_value p).symm) _ theta.native_continuous

theorem twistedWholePrescribedSectionTarget_holds :
    twistedWholePrescribedSectionTarget (B:=B) := by
  intro room ε τ _hε theta hlit sg beta G
  constructor
  · intro p
    rcases G.cover p with hp|⟨hp,hb⟩
    · exact unchanged_nonzero room ε τ theta sg beta G p hp
    · exact changed_nonzero room ε τ theta hlit sg beta G p hp hb
  · exact native_frontier_quotient_continuous beta _
      (transported_native_continuous room ε τ theta sg beta G)

/-- The actual old canonical constructor admits a literal-lift witness.
Only its original geometric endpoint compatibility is needed. -/
theorem canonical_literal_theta (hcompat : EndpointCompatibility E) :
    ∃ theta : WholeBoundarySection B,LiteralTheta theta := by
  obtain ⟨s,hs,hne⟩ := actual_edge_curves_nonzero B hcompat
  refine ⟨{
    sign := s
    sign_unit := hs
    lift := actualFrontierLift B s
    native_continuous := actualFrontierLift_continuous B s
    quotient_continuous := native_frontier_quotient_continuous B.beta _ (actualFrontierLift_continuous B s)
    nonzero := actualFrontierLift_nonzero B s hne
    lower_middle := ?_
    upper_middle := ?_
  },fun _ => rfl⟩
  · intro t ht0 ht1
    unfold actualFrontierLift
    rw [frontierNativeCurve_lower,edgeCurve_middle E s false t ht0 ht1]
    rfl
  · intro t ht0 ht1
    unfold actualFrontierLift
    rw [frontierNativeCurve_upper,edgeCurve_middle E s true t ht0 ht1]
    rfl

end Poincare4D.ActualTwistedWholePrescribedSection
