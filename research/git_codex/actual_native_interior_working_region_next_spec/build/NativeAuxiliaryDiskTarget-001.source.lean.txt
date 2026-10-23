import NativeInteriorLiftTarget
import SourceSaturationTarget

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace Filter Metric
open scoped Manifold ContDiff Classical
namespace Poincare4D.NativeInteriorWorkingRegion
abbrev IPlane := 𝓘(ℝ, ℂ)

/-- The original unit disk maps into native interior, not necessarily the whole
old complex source. The output extends its exact values and open germs by an
internally constructed source saturation; no successful extension is input. -/
def nativeAuxiliaryDiskLiftTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
    [IsManifold JFour ∞ X]
    (δ : ℂ → X) (_hδ : Continuous δ) (E : Set ℂ) (_hE : E.Finite)
    (_hEsub : E ⊆ closedBall (0 : ℂ) 1)
    (_hs : ContMDiffOn IPlane JFour ∞ δ Eᶜ)
    (_hint : ∀ z ∈ closedBall (0 : ℂ) 1, JFour.IsInteriorPoint (δ z)),
    letI := nativeInteriorAtlas X
    ∃ δI : C(ℂ, nativeInteriorOpen X),
      ContMDiffOn IPlane IFour ∞ δI Eᶜ ∧
      EqOn (Subtype.val ∘ δI) δ (closedBall (0 : ℂ) 1) ∧
      (∀ z ∈ closedBall (0 : ℂ) 1, (Subtype.val ∘ δI) =ᶠ[𝓝 z] δ) ∧
      (∀ z ∈ closedBall (0 : ℂ) 1, z ∉ E →
        (Injective (mfderiv IPlane IFour δI z) ↔
          Injective (mfderiv IPlane JFour δ z))) ∧
      (∀ z ∈ closedBall (0 : ℂ) 1, ∀ w ∈ closedBall (0 : ℂ) 1,
        δI w = δI z ↔ δ w = δ z)

end Poincare4D.NativeInteriorWorkingRegion
