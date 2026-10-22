import IsolatedFitting
import CollarCollisionReadout
import RetainedFamilyMidpoint
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualTwistIncidenceNextSpec
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
open WholeWhitneyCollar ActualMatchedWhitneyCollar OpenEqOnWhitneyCollar
open NormalTubeParallelTransversality ActualOpenEdgeWhitney
open ManifoldRelativeImmersion ActualCollarImmersionBridge SameRichCollarGenericDisk
open ActualLowerWhitneyRepresentative ActualNativeTwistRoom
open ActualBoundaryTwistStrip EndpointFlatTwistStrip ClosedBoundaryTwistPatch ActualPositiveBoundaryTwist
open ActualNativeTwistFitting ActualOriginalDiskIsolation ActualTwistInsertionDispatch
open CleanSphereArcs ActualWhitneyCircle SmoothDisjointSphereArcs
open SmoothSignedWhitneyBoundaries SignedWhitneyFillings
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


/-- Genuine smallest model leaf, for the ACTUAL explicit two signed maps.
No arbitrary successful map, no sheet-incidence certificate, and no index input. -/
def modelBaselineIntersectionTarget : Prop :=
  ∀ (sg : Bool) (q : ActualBoundaryTwistStrip.Plane),
    ((patch sg q) 1=0 ∧ (patch sg q) 3=0) ↔ patch sg q=straightBaseline q

/-- Exact remaining INSIDE-P collision classification. It is stronger than
repeating native coordinate readout: it identifies the original source parameter. -/
def insidePCollisionTarget : Prop :=
  ∀ (room : NativeRoom A E W F N B) (U : Set X) (τ ε : ℝ)
    (V : Set ActualBoundaryTwistStrip.Plane),fittingData room U τ ε V →
    ∀ (sg : Bool) (q : ActualBoundaryTwistStrip.Plane),q∈rectangle →
    ∀ z : ℂ,z∈sourcePatch room.delta →
      (nativePatch room τ ε sg q=B.beta z ↔
        z=planeCoordinates.symm (oldSource τ ε q) ∧ patch sg q=straightBaseline q)

/-- Ready actual final C2 consumer. It internally chooses room, P, U, and
both signed fittings, using the TRUE SAME signed sphere family matches.
In particular whole-other-sheet midpoint nonmembership is NOT a raw premise. -/
def retainedSignedIsolationLedgerTarget : Prop :=
  ∀ (A : TubeArcData O T Q S a b) (γL γR : ℝ→CellBoundary 3)
    (E : OpenTwoMatchedEdges O T Q S a b A γL γR)
    (W : OpenWholeCollar O T Q S a b E) (F : C(Lens,X))
    (N : Set ActualBoundaryTwistStrip.Plane) (B : ProtectedGenericDisk W.collar F N)
    (f g : C(CleanSphereArcs.SphereTwo,X))
    (mate : ActualIntersection f g ≃ ActualIntersection f g)
    (sign : ActualIntersection f g→ℤ)
    (P : PositiveIndex sign→LiftedSmoothPair JFour f g)
    (D : PositiveIndex sign→C(ClosedDisk,X)),
    SignedFamilyGeometry f g mate sign (fun p=>(P p).smooth.pair) D →
    ∀ p : PositiveIndex sign,
    A.arcs.leftExtension=(P p).smooth.leftExtension →
    A.arcs.rightExtension=(P p).smooth.rightExtension →
    (∀ u,g u=normalSlice Q S b (cellBoundary3Sphere.symm u)) →
    ∃ room : NativeRoom A E W F N B,
      room.chart ActualNativeTwistRoom.center=B.beta ActualOriginalDiskIsolation.p0 ∧
      collarReadout room ∧
      ∃ U : Set X,IsOpen U ∧ B.beta ActualOriginalDiskIsolation.p0∈U ∧
      Disjoint U (B.beta '' (ActualOriginalDiskIsolation.complexLens \ sourcePatch room.delta)) ∧
      Disjoint U (range (normalSlice Q S b)) ∧
      ∃ τ : ℝ,1/4<τ ∧ τ<3/4 ∧ flatTime τ=1/4 ∧ 0<deriv flatTime τ ∧
      positiveGeometryAt τ ∧ positiveNormalAt τ ∧ positiveCircleAt τ ∧
      ∃ ε : ℝ,∃ V : Set ActualBoundaryTwistStrip.Plane,
      fittingData room U τ ε V ∧ nativeLaws room τ ε V ∧ originalGermLaws room τ ε V ∧
      (∀ q∈V,planeCoordinates.symm (oldSource τ ε q)∈sourcePatch room.delta ∧
        sourceReadout (planeCoordinates.symm (oldSource τ ε q))=(ε*q.2,time τ ε q)) ∧
      ∀ (sg : Bool) (q : ActualBoundaryTwistStrip.Plane),q∈rectangle →
        nativePatch room τ ε sg q∉range (normalSlice Q S b) ∧
        ∀ z : ℂ,z∈ActualOriginalDiskIsolation.complexLens →
          (nativePatch room τ ε sg q=B.beta z ↔
            z=planeCoordinates.symm (oldSource τ ε q) ∧ patch sg q=straightBaseline q)

#print axioms modelBaselineIntersectionTarget
#print axioms insidePCollisionTarget
#print axioms retainedSignedIsolationLedgerTarget
end Poincare4D.ActualTwistIncidenceNextSpec
