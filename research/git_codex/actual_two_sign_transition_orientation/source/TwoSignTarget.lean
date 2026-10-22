import RectangleTransitionHomotopy
import NativeContinuity
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace Metric Bundle
open scoped Manifold ContDiff Classical unitInterval
namespace Poincare4D.ActualTwoSignTransitionOrientation
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
open WholeWhitneyCollar ActualMatchedWhitneyCollar OpenEqOnWhitneyCollar
open NormalTubeParallelTransversality ActualOpenEdgeWhitney
open ManifoldRelativeImmersion ActualCollarImmersionBridge SameRichCollarGenericDisk
open ActualLowerWhitneyRepresentative ActualNativeTwistRoom ActualNativeTwistFitting
open ActualBoundaryTwistStrip EndpointFlatTwistStrip ClosedBoundaryTwistPatch
open ActualWholeBoundaryInteger ActualNormalQuotientBundle ActualImmersionNormalFrame
open ActualPrescribedFramingConsumerSpec ActualFramingCoordinateNaturality
open ActualNativeQuotientTransition ActualNativePatchBoundaryIndex
open ActualWholeWhitneyBoundarySection ActualIntegerFramingObstruction ActualWhitneyCircle
attribute [local instance] TopologicalSpace.Opens.instChartedSpace

/-- An unchanged left-bottom corner of the MODEL rectangle, not a corner of the lens. -/
def anchor : rectangle := ⟨(0,0),by constructor <;> constructor <;> norm_num⟩

/-- The shared native all-vector reading at a genuine unchanged point forces
both actual transition orientations. No orientation equality is assumed. -/
def twoSignFactorOrientationTarget : Prop :=
  ∀ L0 L1 : rectangle→(ℂ ≃L[ℝ]ℂ),
    Continuous (fun p : rectangle × ℂ => L0 p.1 p.2) →
    Continuous (fun p : rectangle × ℂ => L1 p.1 p.2) →
    (∀ w : ActualBoundaryTwistStrip.Four,L0 anchor (modelReading false anchor.val w)=
      L1 anchor (modelReading true anchor.val w)) →
    ∀ q0 q1 : rectangle,orientationSign (L0 q0)=orientationSign (L1 q1)

/-- SAME original disk and old coordinates, genuine full-vector relative
matching, both actual native PatchDisk/transitions. Neither an orientation
premise nor a successful Euler change/iteration is supplied. -/
def twoSignNativeOrientationTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (r s : ℝ) (O : Opens X)
    (T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,JFour⟯ O)
    (Q : Opens X) (S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,JFour⟯ Q)
    (a : NormalBall r) (b : NormalBall s)
    (A : TubeArcData O T Q S a b) (γL γR : ℝ→CellBoundary 3)
    (E : OpenTwoMatchedEdges O T Q S a b A γL γR)
    (W : OpenWholeCollar O T Q S a b E) (F : C(Lens,X)) (N : Set (ℝ×ℝ))
    (B : ProtectedGenericDisk W.collar F N) (Bn : Bool→InsertedDisk (X:=X))
    (theta : WholeBoundarySection B) (room : NativeRoom A E W F N B)
    (τ ε : ℝ) (U : Set X) (V : Set ActualBoundaryTwistStrip.Plane)
    (G : ∀ sg,RelativeTwistGeometry B (Bn sg) theta room τ ε sg U V)
    (e : Lens ≃ₜ ClosedDisk) (he : BoundaryComparison e)
    (D : WholeBoundaryIntegerData B e he theta)
    (Dn : ∀ sg,ActualIntegerFramingData (Bn sg).beta (Bn sg).smooth
      ActualWholeWhitneyBoundarySection.complexLens (sameSourceDiskHomeo e)
      (insertedSigma (G sg) e he)),
    (∀ sg,RelativeCoordinateAgreement (G sg) e he D (Dn sg)) →
    ∀ P : ∀ sg,PatchDisk room τ ε sg (Bn sg).beta,
    ∀ q0 q1 : rectangle,
      orientationSign (actualTransition (P false) (Dn false).diskCoordinates
        (Dn false).disk_baseSet (Dn false).disk_linear q0)=
      orientationSign (actualTransition (P true) (Dn true).diskCoordinates
        (Dn true).disk_baseSet (Dn true).disk_linear q1)

#print axioms twoSignFactorOrientationTarget
#print axioms twoSignNativeOrientationTarget
end Poincare4D.ActualTwoSignTransitionOrientation
