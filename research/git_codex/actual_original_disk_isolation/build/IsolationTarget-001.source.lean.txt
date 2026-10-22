import FullRoomConsumer
import RawNativeFittingConsumer
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualOriginalDiskIsolation
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
open WholeWhitneyCollar ActualMatchedWhitneyCollar OpenEqOnWhitneyCollar
open NormalTubeParallelTransversality ActualOpenEdgeWhitney
open ManifoldRelativeImmersion ActualCollarImmersionBridge SameRichCollarGenericDisk
open ActualLowerWhitneyRepresentative ActualNativeTwistRoom
open ActualBoundaryTwistStrip EndpointFlatTwistStrip ClosedBoundaryTwistPatch ActualPositiveBoundaryTwist
open ActualNativeTwistFitting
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


def p0 : ℂ := planeCoordinates.symm (diam (1/2))
def complexLens : Set ℂ := planeCoordinates ⁻¹' lens
def sourceReadout (z : ℂ) : ActualBoundaryTwistStrip.Plane := lowerRibbonSource.symm (planeCoordinates z)
def sourcePatch (d : ℝ) : Set ℂ :=
  {z | |(sourceReadout z).2-1/2|<d ∧ |(sourceReadout z).1|<d}
def baselineCoordinate (z : ℂ) : ActualBoundaryTwistStrip.Four :=
  ![(sourceReadout z).2,0,(sourceReadout z).1,0]

def collarReadout (room : NativeRoom A E W F N B) : Prop :=
  IsOpen (sourcePatch room.delta) ∧ p0∈sourcePatch room.delta ∧
  ∀ z∈sourcePatch room.delta,
    planeCoordinates z∈interior B.K ∧
    planeCoordinates z∈lowerRibbonSource '' edgeMiddleOpen E.edges.width E.edges.F.width ∧
    baselineCoordinate z∈room.chart.source ∧
    B.beta z=room.chart (baselineCoordinate z) ∧
    B.beta z∈room.chart.target ∧
    room.chart.symm (B.beta z)=baselineCoordinate z

def exteriorIsolationTarget : Prop :=
  ∀ (A : TubeArcData O T Q S a b) (γL γR : ℝ → CellBoundary 3)
    (E : OpenTwoMatchedEdges O T Q S a b A γL γR)
    (W : OpenWholeCollar O T Q S a b E) (F : C(Lens,X)) (N : Set ActualBoundaryTwistStrip.Plane)
    (B : ProtectedGenericDisk W.collar F N),
    ∀ P : Set ℂ, IsOpen P → p0∈P →
    ∃ U : Set X, IsOpen U ∧ B.beta p0∈U ∧ Disjoint U (B.beta '' (complexLens \ P))

def isolatedFittingTarget : Prop :=
  ∀ (A : TubeArcData O T Q S a b) (γL γR : ℝ → CellBoundary 3)
    (E : OpenTwoMatchedEdges O T Q S a b A γL γR)
    (W : OpenWholeCollar O T Q S a b E) (F : C(Lens,X)) (N : Set ActualBoundaryTwistStrip.Plane)
    (B : ProtectedGenericDisk W.collar F N),
    ∃ room : NativeRoom A E W F N B,
      room.chart ActualNativeTwistRoom.center=B.beta p0 ∧ collarReadout room ∧
      ∃ U : Set X, IsOpen U ∧ B.beta p0∈U ∧
      Disjoint U (B.beta '' (complexLens \ sourcePatch room.delta)) ∧
      ∃ τ : ℝ, 1/4<τ ∧ τ<3/4 ∧ flatTime τ=1/4 ∧ 0<deriv flatTime τ ∧
      positiveGeometryAt τ ∧ positiveNormalAt τ ∧ positiveCircleAt τ ∧
      ∃ ε : ℝ, ∃ V : Set ActualBoundaryTwistStrip.Plane,
        fittingData room U τ ε V ∧ nativeLaws room τ ε V ∧ originalGermLaws room τ ε V ∧
        (∀ q∈V, planeCoordinates.symm (oldSource τ ε q)∈sourcePatch room.delta ∧
          sourceReadout (planeCoordinates.symm (oldSource τ ε q))=(ε*q.2,time τ ε q)) ∧
        (∀ sg q, q∈rectangle → ∀ y∈complexLens \ sourcePatch room.delta,
          nativePatch room τ ε sg q≠B.beta y)
end Poincare4D.ActualOriginalDiskIsolation
