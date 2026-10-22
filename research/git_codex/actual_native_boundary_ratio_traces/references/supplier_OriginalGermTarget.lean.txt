import FittingTarget
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualNativeTwistFitting
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
open WholeWhitneyCollar ActualMatchedWhitneyCollar OpenEqOnWhitneyCollar
open NormalTubeParallelTransversality ActualOpenEdgeWhitney
open ManifoldRelativeImmersion ActualCollarImmersionBridge SameRichCollarGenericDisk
open ActualLowerWhitneyRepresentative ActualNativeTwistRoom
open ActualBoundaryTwistStrip EndpointFlatTwistStrip ClosedBoundaryTwistPatch ActualPositiveBoundaryTwist
attribute [local instance] TopologicalSpace.Opens.instChartedSpace

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
variable {r s : ℝ} {O : Opens X}
  {T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,JFour⟯ O}
  {Q : Opens X} {S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,JFour⟯ Q}
  {a : NormalBall r} {b : NormalBall s}
variable {A : TubeArcData O T Q S a b} {γL γR : ℝ → CellBoundary 3}
  {E : OpenTwoMatchedEdges O T Q S a b A γL γR}
  {W : OpenWholeCollar O T Q S a b E} {F : C(Lens,X)} {N : Set ActualBoundaryTwistStrip.Plane}
  {B : ProtectedGenericDisk W.collar F N}


/-- Strengthening: the ORIGINAL beta formula holds on the entire open V. -/
def originalGermLaws (room : NativeRoom A E W F N B) (τ ε : ℝ)
    (V : Set ActualBoundaryTwistStrip.Plane) : Prop :=
  (∀ q∈V, |time τ ε q-1/2|<room.delta ∧ |ε*q.2|<room.delta) ∧
  EqOn (nativeBaseline room τ ε) (fun q=>B.beta (planeCoordinates.symm (oldSource τ ε q))) V ∧
  ∀ sg, EqOn (nativePatch room τ ε sg) (fun q=>B.beta (planeCoordinates.symm (oldSource τ ε q)))
    (V ∩ {q | q.1<1/4 ∨ 3/4<q.1 ∨ 1<q.2})

def fullNativeTwistFittingTarget (room : NativeRoom A E W F N B) : Prop :=
  ∀ U : Set X, IsOpen U → room.chart ActualNativeTwistRoom.center∈U →
  ∃ τ : ℝ, 1/4<τ ∧ τ<3/4 ∧ flatTime τ=1/4 ∧ 0<deriv flatTime τ ∧
    positiveGeometryAt τ ∧ positiveNormalAt τ ∧ positiveCircleAt τ ∧
    ∃ ε : ℝ, ∃ V : Set ActualBoundaryTwistStrip.Plane,
      fittingData room U τ ε V ∧ nativeLaws room τ ε V ∧ originalGermLaws room τ ε V
end Poincare4D.ActualNativeTwistFitting
