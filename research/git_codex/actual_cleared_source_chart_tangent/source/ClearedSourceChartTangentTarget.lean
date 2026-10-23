import OriginalOpenHalfDiskPackageMain
import OpenEdgeWhitneyTarget

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff
namespace Poincare4D.ActualClearedSourceChartTangent
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
open WholeWhitneyCollar NormalTubeParallelTransversality
open ManifoldRelativeImmersion ActualNativeStartData ActualNativeRoundPositionProducer
open ActualOpenEdgeWhitney
attribute [local instance] TopologicalSpace.Opens.instChartedSpace

/-- Same original source chart and cleared sphere, using only the actual
source germ. No global smoothness of cleared or successful rank is assumed. -/
def clearedSourceChartTangentTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (r : ℝ) (O : Opens X)
    (T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,JFour⟯ O) (a : NormalBall r)
    (c : PartialDiffeomorph sphereComplexModel IPlane (CellBoundary 3) ℂ ∞)
    (cleared : C(CellBoundary 3,X)) (z : ℂ),
    z ∈ c.target →
    cleared =ᶠ[𝓝 (c.symm z)] originalSphereMap O T a →
    ContMDiffAt IPlane JFour ∞ (cleared ∘ c.symm) z ∧
    Injective (mfderiv IPlane JFour (cleared ∘ c.symm) z) ∧
    (mfderiv IPlane JFour (cleared ∘ c.symm) z).range =
      originalSheetTangent O T a (c.symm z)

end Poincare4D.ActualClearedSourceChartTangent
