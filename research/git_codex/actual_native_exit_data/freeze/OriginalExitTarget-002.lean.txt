import NativeExitTarget
import SameOriginalGamma

noncomputable section
set_option autoImplicit false
set_option linter.unusedVariables false
open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff
namespace Poincare4D.ActualNativeExitData
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
open WholeWhitneyCollar ActualMatchedWhitneyCollar OpenEqOnWhitneyCollar
open ManifoldRelativeImmersion ActualCollarImmersionBridge ActualImmersionSelfPairs
open NormalTubeParallelTransversality SameRichCollarGenericDisk
open ActualRoundLensSource ActualRoundExitGerm ActualRoundMixedTransport ActualNativeStartData
open ManifoldArcRealization.FiniteFamilyDiskClearing
attribute [local instance] TopologicalSpace.Opens.instChartedSpace
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
variable {r s : ℝ} {O : Opens X}
  {T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,JFour⟯ O}
  {Q : Opens X} {S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,JFour⟯ Q}
  {a : NormalBall r} {b : NormalBall s}
variable {A : TubeArcData O T Q S a b} {γL γR : ℝ → CellBoundary 3}
  {E : OpenTwoMatchedEdges O T Q S a b A γL γR}
  {W : OpenWholeCollar O T Q S a b E} {F : C(Lens,X)} {N : Set WholeWhitneyCollar.Plane}

/-- Original fixed first sphere, same protected beta, same lower boundary
parameter, literal round source formula; no successful endpoint fields supplied. -/
def originalRoundExitDataTarget : Prop :=
  ∀ (B : ProtectedGenericDisk W.collar F N) (hG : RichBoundaryGeometry W)
    (α : ℂ → WholeWhitneyCollar.Plane) (hs : ContDiffOn ℝ ∞ α roundCornersᶜ)
    (hα : EqOn α roundLensFormula (closedBall (0 : ℂ) 1))
    (hr : Injective (fderiv ℝ α (-Complex.I)))
    (U : Set (CellBoundary 3)) (hU : IsOpen U) (hxU : γL (1/2) ∈ U),
    ∃ d : ExitData (I := sphereComplexModel) (J := JFour)
      (normalSlice O T a) (roundDiskMap B.beta α) (-Complex.I),
      d.chart.source ⊆ U ∧ d.chart.symm 0 = γL (1/2) ∧
      Function.Injective (mfderiv 𝓘(ℝ, ℂ) JFour d.param 0)

end Poincare4D.ActualNativeExitData
