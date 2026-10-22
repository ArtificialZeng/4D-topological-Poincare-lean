import OriginalExitMain

noncomputable section
set_option autoImplicit false
set_option linter.unusedVariables false
namespace Poincare4D.ActualNativeExitData
open Set Filter Metric Topology
open Poincare4D.ManifoldArcRealization.FiniteFamilyDiskClearing
open Poincare4D.CoreReembedding.CleanDiskExitArc
open scoped ContDiff Manifold

/-- An actual local ExitData producer.  The target model may have boundary.
No output chart, parametrization, or ExitData field is supplied as input. -/
theorem native_exit_raw :
  ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H' M : Type} [TopologicalSpace H'] [TopologicalSpace M] [ChartedSpace H' M]
    (J : ModelWithCorners ℝ E H')
    {H N : Type} [TopologicalSpace H] [TopologicalSpace N] [ChartedSpace H N]
    (I : ModelWithCorners ℝ ℂ H) [IsManifold I ∞ N]
    (f : N → M) (hf : ContMDiff I J ∞ f)
    (himm : ∀ y, IsDiffImmersionAt I J f y)
    (δ : ℂ → M) (q : ℂ) (hδ : MDifferentiableAt 𝓘(ℝ, ℂ) J δ q)
    (γ : ℝ → N) (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ)
    (hγimm : IsDiffImmersionAt 𝓘(ℝ, ℝ) I γ 0)
    (hinterior : I.IsInteriorPoint (γ 0))
    (hboundary : (fun u => f (γ u)) =ᶠ[𝓝 0] (fun u => δ (boundaryCurve q u)))
    (hunique : ∀ y, f y = δ q → y = γ 0)
    (htrans : ¬ (mfderiv I J f (γ 0)).range ≤ (mfderiv 𝓘(ℝ, ℂ) J δ q).range)
    (U : Set N) (hU : IsOpen U) (hγU : γ 0 ∈ U),
    ∃ b : ExitData (I := I) (J := J) f δ q,
      b.chart.source ⊆ U ∧ b.chart.symm 0 = γ 0 ∧
      Function.Injective (mfderiv 𝓘(ℝ, ℂ) J b.param 0)
 := nativeExitDataTarget_holds

end Poincare4D.ActualNativeExitData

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
theorem original_round_exit_raw :
  ∀ (B : ProtectedGenericDisk W.collar F N) (hG : RichBoundaryGeometry W)
    (α : ℂ → WholeWhitneyCollar.Plane) (hs : ContDiffOn ℝ ∞ α roundCornersᶜ)
    (hα : EqOn α roundLensFormula (closedBall (0 : ℂ) 1))
    (hr : Injective (fderiv ℝ α (-Complex.I)))
    (U : Set (CellBoundary 3)) (hU : IsOpen U) (hxU : γL (1/2) ∈ U),
    ∃ d : ExitData (I := sphereComplexModel) (J := JFour)
      (normalSlice O T a) (roundDiskMap B.beta α) (-Complex.I),
      d.chart.source ⊆ U ∧ d.chart.symm 0 = γL (1/2) ∧
      Function.Injective (mfderiv 𝓘(ℝ, ℂ) JFour d.param 0)
 := originalRoundExitDataTarget_holds

end Poincare4D.ActualNativeExitData

#print axioms Poincare4D.ActualNativeExitData.native_exit_raw
#print axioms Poincare4D.ActualNativeExitData.original_round_exit_raw
