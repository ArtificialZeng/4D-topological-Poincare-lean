import TwistedWholeConsumer
import InsertionFinal
import WholeBoundaryParameter
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualInsertedPrescribedInteger
open ActualTwistedWholePrescribedSection ActualNativeTwistFitting
open ActualWholeBoundaryInteger ActualIntegerFramingObstruction ActualWhitneyBoundaryFraming ActualWhitneyCircle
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


structure InsertedPrescribedData (theta : WholeBoundarySection B)
    (room : NativeRoom A E W F N B) (τ ε : ℝ) (sg : Bool) (beta : ℂ→X)
    (e : Lens ≃ₜ ClosedDisk) (he : BoundaryComparison e) where
  geometry : TwistGeometry room ε τ sg beta
  whole_nonzero : ∀ p : Frontier,(Submodule.Quotient.mk (transportedLift theta beta p) :
    DiskNormalQuotient beta (frontierBase p))≠0
  whole_continuous : Continuous (fun p : Frontier =>
    (⟨frontierBase p,Submodule.Quotient.mk (transportedLift theta beta p)⟩ : NormalTotal beta complexLens))
  sigma : ActualBoundarySection beta complexLens (sameSourceDiskHomeo e)
  sigma_value : ∀ u : Circle,sigma.value u=Submodule.Quotient.mk
    (transportedLift theta beta (circleFrontier e he u))
  integer : ActualIntegerFramingData beta geometry.smooth complexLens (sameSourceDiskHomeo e) sigma

/-- ORIGINAL data only: theta, the single fitting, both actual global C4
replacement maps, genuine open germs, whole prescribed section and integer
records are ALL outputs. No desired map/section/frame/integer premise. -/
def actualInsertedPrescribedIntegerTarget : Prop :=
  ∀ (e : Lens ≃ₜ ClosedDisk) (he : BoundaryComparison e),EndpointCompatibility E →
  ∀ U : Set X,IsOpen U → A.arcs.leftExtension (1/2)∈U →
    ∃ (theta : WholeBoundarySection B) (room : NativeRoom A E W F N B)
      (τ ε η : ℝ) (χ : ℝ→ℝ) (V D : Set ActualBoundaryTwistStrip.Plane)
      (beta : Bool→ℂ→X),
      LiteralTheta theta ∧ 1/4<τ ∧ τ<3/4 ∧ flatTime τ=1/4 ∧ 0<deriv flatTime τ ∧
      fittingData room U τ ε V ∧ nativeLaws room τ ε V ∧ originalGermLaws room τ ε V ∧
      (∀ sg,beta sg=ActualGlobalBoundaryTwistInsertion.replacement room τ ε η D sg) ∧
      ActualGlobalBoundaryTwistInsertion.insertionLaws room τ ε η χ V D beta ∧
      ∀ sg,Nonempty (InsertedPrescribedData theta room τ ε sg (beta sg) e he)

end Poincare4D.ActualInsertedPrescribedInteger
