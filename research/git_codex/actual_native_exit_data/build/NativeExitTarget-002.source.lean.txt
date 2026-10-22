import NativeStartCore
import BoundaryEndpointSource
import RoundExitGermMain
import RoundTransportDifferential
import SameRichGeometry

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualNativeExitData
open Set Filter Metric Topology
open Poincare4D.ManifoldArcRealization.FiniteFamilyDiskClearing
open Poincare4D.CoreReembedding.CleanDiskExitArc
open scoped ContDiff Manifold

/-- An actual local ExitData producer.  The target model may have boundary.
No output chart, parametrization, or ExitData field is supplied as input. -/
def nativeExitDataTarget : Prop :=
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

end Poincare4D.ActualNativeExitData
