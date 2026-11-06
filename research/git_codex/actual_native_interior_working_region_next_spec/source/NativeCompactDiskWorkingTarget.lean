import NativeFiniteWorkingTarget
import NativeAuxiliaryDiskTarget

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace Filter Metric
open scoped Manifold ContDiff Classical
namespace Poincare4D.NativeInteriorWorkingRegion

/-- Actual finite-chart work region for the original compact auxiliary disk
and a whole compact original source. The whole old complex-source map need
not be interior-valued. No SC, metric, region, or successful lift is input. -/
def nativeCompactDiskWorkingTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (N : Type) [TopologicalSpace N] [CompactSpace N]
    (f : C(N, X)) (_hf : ∀ u, JFour.IsInteriorPoint (f u))
    (δ : ℂ → X) (_hδ : Continuous δ) (E : Set ℂ) (_hE : E.Finite)
    (_hEsub : E ⊆ closedBall (0 : ℂ) 1)
    (_hs : ContMDiffOn IPlane JFour ∞ δ Eᶜ)
    (_hint : ∀ z ∈ closedBall (0 : ℂ) 1, JFour.IsInteriorPoint (δ z)),
    letI := nativeInteriorAtlas X
    letI := nativeInteriorIsManifold X
    ∃ V : Opens (nativeInteriorOpen X),
      SecondCountableTopology V ∧
      Nonempty (DifferentialGeometry.SmoothRiemannianMetric IFour V) ∧
      CompactlyCoherentSpace V ∧
      IsLocalDiffeomorph IFour JFour ∞ (fun v : V => v.val.val) ∧
      ∃ (δV : C(ℂ, V)) (fV : C(N, V)),
        ContMDiffOn IPlane IFour ∞ δV Eᶜ ∧
        (∀ u, (fV u).val.val = f u) ∧
        EqOn (fun z => (δV z).val.val) δ (closedBall (0 : ℂ) 1) ∧
        (∀ z ∈ closedBall (0 : ℂ) 1,
          (fun w => (δV w).val.val) =ᶠ[𝓝 z] δ) ∧
        (∀ z ∈ closedBall (0 : ℂ) 1, z ∉ E →
          (Injective (mfderiv IPlane IFour δV z) ↔
            Injective (mfderiv IPlane JFour δ z))) ∧
        (∀ z ∈ closedBall (0 : ℂ) 1, ∀ w ∈ closedBall (0 : ℂ) 1,
          δV w = δV z ↔ δ w = δ z)

end Poincare4D.NativeInteriorWorkingRegion
