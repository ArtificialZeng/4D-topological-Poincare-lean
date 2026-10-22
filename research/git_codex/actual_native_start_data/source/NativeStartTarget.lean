import OriginalMixedPositionMain
import ManifoldOrdinaryEndpoint

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff
namespace Poincare4D.ActualNativeStartData
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
open ManifoldRelativeImmersion ActualImmersionSelfPairs
open NormalTubeParallelTransversality ActualNativeDualClearingNext
open ManifoldArcRealization.FiniteFamilyDiskClearing
attribute [local instance] TopologicalSpace.Opens.instChartedSpace

/-- The real linear identification used to express the original E2 sphere atlas
in the complex model required by the unchanged clearing consumer. -/
def sphereComplexCoordinates : E2 ≃L[ℝ] ℂ :=
  (EuclideanSpace.equiv (Fin 2) ℝ).trans
    ((LinearEquiv.finTwoArrow ℝ ℝ).toContinuousLinearEquiv.trans
      Complex.equivRealProdCLM.symm)

/-- Same original CellBoundary3 charted space; only its model vector coordinates change. -/
def sphereComplexModel : ModelWithCorners ℝ ℂ E2 :=
  𝓘(ℝ,E2).transContinuousLinearEquiv sphereComplexCoordinates

/-- Actual original mixed-position hits provide the unchanged StartData type.
The disk's actual reparametrization remains explicit in its value and derivative
range relations; no chart, successful parametrization, or transverse output is input. -/
def actualNativeStartDataTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (r : ℝ) (O : Opens X)
    (T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,JFour⟯ O)
    (a : NormalBall r) (beta δ : ℂ → X),
    originalInteriorSheetPosition beta (normalSlice O T a) →
    ∀ (q : ℂ × CellBoundary 3), q ∈ originalInteriorSheetPairs beta (normalSlice O T a) →
    ∀ (p : ℂ), δ p = beta q.1 →
    (mfderiv 𝓘(ℝ,ℂ) JFour δ p).range = (mfderiv IPlane JFour beta q.1).range →
    ∃ d : StartData (I:=sphereComplexModel) (J:=JFour) (normalSlice O T a) δ p,
      d.chart.symm 0 = q.2

end Poincare4D.ActualNativeStartData
