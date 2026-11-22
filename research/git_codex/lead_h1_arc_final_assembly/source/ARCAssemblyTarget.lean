import ARCTransportGlue
import ARCEndpointPreparation
set_option linter.unusedSectionVars false
open Set Topology TopologicalSpace
open scoped Manifold ContDiff
namespace Poincare4D.H1.Handle.H1I2.ARCTransport
open Section10Skeleton OriginalCountableMorseDecomposition
open NativeComparisonTransport
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}

theorem assemblyTarget_type :
    AssemblyTarget U =
      (∀ {X : Set (W U)} (N : NeatFrontier U X) (A : ArcRequest X)
        (C : TargetCollar N A) (D : Prepared N A C), Connector D →
        ∃ f : Disk 1 → W U,
          ContMDiff 𝓘(ℝ,Disk 1) nativeModel ∞ f ∧
          InjOn f (coreDom A.placement 1) ∧
          (∀ x ∈ coreDom A.placement 1,
            Function.Injective (mfderiv 𝓘(ℝ,Disk 1) nativeModel f x)) ∧
          CoreStratum A.placement f ∧ f '' attachArc A.placement 1 = {A.source,A.target} ∧
          f '' (coreDom A.placement 1 \ attachArc A.placement 1) ⊆ Xᶜ ∧
          (∀ x ∈ attachArc A.placement 1, Transverse .attach (N.ρ ∘ f) x) ∧
          f '' coreDom A.placement 1 ⊆ A.support) := rfl
end Poincare4D.H1.Handle.H1I2.ARCTransport
