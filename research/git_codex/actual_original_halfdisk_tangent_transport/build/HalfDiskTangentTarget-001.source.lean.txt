import OriginalOpenHalfDiskPackageMain
import HalfDiskOriginalRegularity

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff unitInterval
namespace Poincare4D.ActualOriginalHalfDiskTangentTransport
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
open WholeWhitneyCollar ActualMatchedWhitneyCollar OpenEqOnWhitneyCollar
open ManifoldRelativeImmersion ActualCollarImmersionBridge SameRichCollarGenericDisk
open NormalTubeParallelTransversality ActualWhitneyCircle
open ActualHalfDiskLensCoordinates ActualHalfDiskSmoothDomainExtension
attribute [local instance] TopologicalSpace.Opens.instChartedSpace

variable {X : Type} [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    {r s : ℝ} {O Q : Opens X}
    {T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,JFour⟯ O}
    {S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,JFour⟯ Q}
    {a : NormalBall r} {b : NormalBall s} {A : TubeArcData O T Q S a b}
    {C : WholeCollar O T Q S a b A} {F : C(Lens,X)} {N : Set WholeWhitneyCollar.Plane}

def actualHalfDiskTangentTarget (B : ProtectedGenericDisk C F N) : Prop :=
  ∀ t ∈ Icc (-1:ℝ) 1,
    (mfderiv IPlane JFour
      (globalHalfDiskMap B.beta ∘ WhitneyBoundaryRealization.UpperArc.radial) (t:ℂ)).range =
      (mfderiv planeModel JFour C.map (diam ((t+1)/2))).range ∧
    Injective (mfderiv IPlane JFour
      (globalHalfDiskMap B.beta ∘ WhitneyBoundaryRealization.UpperArc.radial) (t:ℂ))

end Poincare4D.ActualOriginalHalfDiskTangentTransport
