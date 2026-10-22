import NativeTwistRoomTarget
import SmoothSignedBoundaryTarget

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff unitInterval
namespace Poincare4D.ActualTwistInsertionDispatch
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
open ManifoldRelativeImmersion ActualCollarImmersionBridge
open NormalTubeParallelTransversality WholeWhitneyCollar
open CleanSphereArcs ActualWhitneyCircle SmoothDisjointSphereArcs
open SmoothSignedWhitneyBoundaries SignedWhitneyFillings

/-- Retained whole-sheet avoidance, on the SAME selected original A. This is
an intermediate consumer of actual upstream output, not a claim that arbitrary
TubeArcData carries whole-sheet avoidance. -/
def retainedSphereMidpointTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (r s : ℝ) (O : Opens X)
    (T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,JFour⟯ O)
    (Q : Opens X) (S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,JFour⟯ Q)
    (a : NormalBall r) (b : NormalBall s) (A : TubeArcData O T Q S a b)
    (f g : C(CleanSphereArcs.SphereTwo,X)) (x y : X),
    SphereSheetArcConclusion f g x y A.arcs.pair →
    (∀ u, g u=normalSlice Q S b (cellBoundary3Sphere.symm u)) →
    A.arcs.leftExtension (1/2) ∉ range (normalSlice Q S b)

/-- Both actual extension matches are visible. The first is used for the
left midpoint; neither a different selected arc nor a midpoint-avoidance
success premise may be substituted. -/
def retainedSignedMidpointTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (r s : ℝ) (O : Opens X)
    (T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,JFour⟯ O)
    (Q : Opens X) (S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,JFour⟯ Q)
    (a : NormalBall r) (b : NormalBall s) (A : TubeArcData O T Q S a b)
    (f g : C(CleanSphereArcs.SphereTwo,X))
    (mate : ActualIntersection f g ≃ ActualIntersection f g)
    (sign : ActualIntersection f g → ℤ)
    (P : PositiveIndex sign → LiftedSmoothPair JFour f g)
    (D : PositiveIndex sign → C(ClosedDisk,X)),
    SignedFamilyGeometry f g mate sign (fun p => (P p).smooth.pair) D →
    ∀ p : PositiveIndex sign,
    A.arcs.leftExtension=(P p).smooth.leftExtension →
    A.arcs.rightExtension=(P p).smooth.rightExtension →
    (∀ u, g u=normalSlice Q S b (cellBoundary3Sphere.symm u)) →
    A.arcs.leftExtension (1/2) ∉ range (normalSlice Q S b)
end Poincare4D.ActualTwistInsertionDispatch
