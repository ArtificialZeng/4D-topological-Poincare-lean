import WholeBoundarySectionConsumers
import IntegerFramingConsumers

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace Metric Bundle
open scoped Manifold ContDiff Classical unitInterval
namespace Poincare4D.ActualWholeBoundaryInteger
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
open WholeWhitneyCollar ActualMatchedWhitneyCollar OpenEqOnWhitneyCollar
open NormalTubeParallelTransversality ActualOpenEdgeWhitney ActualCornerCollarGerms
open ActualLowerWhitneyRepresentative ActualZeroCornerLowerDeterminant
open ActualZeroCornerSignConstancy ActualOneCornerLowerCoefficient
open ManifoldRelativeImmersion ActualImmersionNormalFrame ActualNormalQuotientBundle
open SameRichCollarGenericDisk ActualCollarImmersionBridge ActualTransverseSphereCornerChart
open PrescribedCornerNormalFrame PrescribedLocalCornerPatch
open ActualWholeWhitneyBoundarySection ActualIntegerFramingObstruction
open ActualWhitneyBoundaryFraming ActualWhitneyBoundaryExtension ActualWhitneyCircle
attribute [local instance] TopologicalSpace.Opens.instChartedSpace

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
variable {r s : ℝ} {O : Opens X}
  {T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,JFour⟯ O}
  {Q : Opens X} {S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,JFour⟯ Q}
  {a : NormalBall r} {b : NormalBall s}
variable {A : TubeArcData O T Q S a b} {γL γR : ℝ → CellBoundary 3}
  {E : OpenTwoMatchedEdges O T Q S a b A γL γR}


variable {W : OpenWholeCollar O T Q S a b E} {F : C(Lens,X)} {N : Set WholeWhitneyCollar.Plane}

/-- Extension on EVERY physical frontier point, not just an unspecified loop. -/
def HasWholeFrontierExtension (B : ProtectedGenericDisk W.collar F N)
    (theta : WholeBoundarySection B) : Prop :=
  ∃ tau : ∀ z : complexLens,DiskNormalQuotient B.beta z,
    Continuous (fun z : complexLens => (⟨z,tau z⟩ : NormalTotal B.beta complexLens)) ∧
    (∀ z,tau z≠0) ∧ ∀ p : Frontier,
      tau (frontierBase p) = (Submodule.Quotient.mk (theta.lift p) :
        DiskNormalQuotient B.beta (frontierBase p))

structure WholeBoundaryIntegerData (B : ProtectedGenericDisk W.collar F N)
    (e : Lens ≃ₜ ClosedDisk) (he : BoundaryComparison e)
    (theta : WholeBoundarySection B) where
  sigma : ActualBoundarySection B.beta complexLens (sameSourceDiskHomeo e)
  sigma_value : ∀ u : Circle,sigma.value u =
    (Submodule.Quotient.mk (theta.lift (circleFrontier e he u)) :
      DiskNormalQuotient B.beta (boundaryBase (sameSourceDiskHomeo e) u))
  integer : ActualIntegerFramingData B.beta B.smooth complexLens (sameSourceDiskHomeo e) sigma
  whole_extension_iff : HasWholeFrontierExtension B theta ↔ integer.winding.value=0

/-- Honest conditional bridge: the actual whole prescribed frontier section
is the upstream geometric input. No successful sigma/coordinates/winding0 or
extension is supplied; the full-frontier integer criterion is produced. -/
def wholeBoundaryIntegerTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (r s : ℝ) (O : Opens X)
    (T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,JFour⟯ O)
    (Q : Opens X) (S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,JFour⟯ Q)
    (a : NormalBall r) (b : NormalBall s)
    (A : TubeArcData O T Q S a b) (γL γR : ℝ → CellBoundary 3)
    (E : OpenTwoMatchedEdges O T Q S a b A γL γR)
    (W : OpenWholeCollar O T Q S a b E)
    (F : C(Lens,X)) (N : Set WholeWhitneyCollar.Plane)
    (B : ProtectedGenericDisk W.collar F N)
    (e : Lens ≃ₜ ClosedDisk) (he : BoundaryComparison e),
    ∀ theta : WholeBoundarySection B,Nonempty (WholeBoundaryIntegerData B e he theta)

end Poincare4D.ActualWholeBoundaryInteger
#print axioms Poincare4D.ActualWholeBoundaryInteger.wholeBoundaryIntegerTarget
