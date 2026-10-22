import OriginalMixedPositionMain
import RoundLensSourceTarget

noncomputable section
set_option autoImplicit false
open Set Function Metric
open scoped Manifold ContDiff
namespace Poincare4D.ActualRoundMixedTransport
open ManifoldRelativeImmersion WholeWhitneyCollar ActualCollarImmersionBridge
open ActualImmersionSelfPairs ActualNativeDualClearingNext ActualRoundLensSource

def roundDiskMap {X : Type} (β : ℂ → X) (α : ℂ → WholeWhitneyCollar.Plane) : ℂ → X :=
  fun z => β (planeCoordinates.symm (α z))

/-- Exactly the source corners and actual self-double-point parameters. -/
def roundExceptionSet {X : Type} [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (δ : ℂ → X) : Set ℂ :=
  roundCorners ∪ Prod.fst '' selfPairs δ (closedBall (0:ℂ) 1)

/-- Raw source transport into the actual existing clearing hypotheses.
The source homeomorphism and global smooth source are separate explicit inputs
until the original source producers have been consumed. No cleared disk or
successful StartData/ExitData is assumed or concluded. -/
def roundMixedTransportTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (β : ℂ → X) (f : DifferentialGeometry.Topology.CellBoundary 3 → X),
    ContMDiff IPlane JFour ∞ β →
    (∀ z ∈ planeCoordinates ⁻¹' lens, Injective (mfderiv IPlane JFour β z)) →
    (selfPairs β (planeCoordinates ⁻¹' lens)).Finite →
    originalInteriorSheetPosition β f →
    roundLensHomeomorphTarget →
    ∀ (α : ℂ → WholeWhitneyCollar.Plane), Continuous α →
    ContDiffOn ℝ ∞ α roundCornersᶜ →
    EqOn α roundLensFormula (closedBall (0:ℂ) 1) →
    (∀ z ∈ closedBall (0:ℂ) 1, z ∉ roundCorners → Injective (fderiv ℝ α z)) →
    let δ := roundDiskMap β α
    let E := roundExceptionSet δ
    Continuous δ ∧ E.Finite ∧ ContMDiffOn IPlane JFour ∞ δ Eᶜ ∧
    (∀ z ∈ closedBall (0:ℂ) 1, z ∉ E →
      Injective (mfderiv IPlane JFour δ z) ∧
      ∀ w ∈ closedBall (0:ℂ) 1, δ w = δ z → w = z) ∧
    {z : ℂ | ‖z‖ < 1 ∧ δ z ∈ range f}.Finite ∧
    ∀ z : ℂ, ‖z‖ < 1 → δ z ∈ range f → z ∉ E
end Poincare4D.ActualRoundMixedTransport
