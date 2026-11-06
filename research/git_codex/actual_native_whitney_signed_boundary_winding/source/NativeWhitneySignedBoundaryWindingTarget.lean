import NativeWhitneySignedFrontierLoopTarget
import PuncturedWinding
import BoundaryExtension

noncomputable section
set_option autoImplicit false
open Set Function Bundle Topology
open scoped Manifold ContDiff

namespace Poincare4D.ActualNativeWhitneySignedBoundaryWinding
open WholeWhitneyCollar (Lens BoundaryComparison)
open ManifoldRelativeImmersion (IPlane JFour)
open ActualImmersionNormalFrame (DiskNormalQuotient)
open ActualNormalQuotientBundle (NormalTotal)
open ActualSmoothNormalTrivialization (SmoothNormalCoordinateData)
open ActualWhitneyCircle (ClosedDisk)
open ActualWholeWhitneyBoundarySection (Frontier complexLens frontierBase circleFrontier sameSourceDiskHomeo)
open ActualIntegerFramingObstruction (Punctured diskTrivialization phase IntegerLoopData integerWinding)
open ActualWhitneyBoundaryFraming (ActualBoundarySection boundaryBase HasNonzeroExtension)

/-- The literal signed-frontier output has its actual integer winding and
fixed-boundary nonzero quotient-extension criterion in the very same coordinates. -/
def nativeWhitneySignedBoundaryWindingTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (β : ℂ → X) (hβ : ContMDiff IPlane JFour ∞ β)
    (B : SmoothNormalCoordinateData β hβ complexLens)
    (e : Lens ≃ₜ ClosedDisk) (he : BoundaryComparison e)
    (v : ∀ p : Frontier, TangentSpace JFour (β (frontierBase p)))
    (c : C(Frontier,Punctured)) (loop : C(Circle,Punctured)) (unitLoop : C(Circle,Circle)),
    let E := sameSourceDiskHomeo e
    let p := circleFrontier e he
    let Q : Frontier → NormalTotal β complexLens :=
      fun z => ⟨frontierBase z,Submodule.Quotient.mk (v z)⟩
    let τ := diskTrivialization B
    Continuous Q →
    (∀ z : Frontier, (Submodule.Quotient.mk (v z) : DiskNormalQuotient β (frontierBase z)) ≠ 0) →
    (∀ z, (c z).val = (τ (Q z)).2) →
    (∀ u, loop u = c (p u) ∧ unitLoop u = phase (loop u)) →
    ∃ (σ : ActualBoundarySection β complexLens E) (W : IntegerLoopData loop),
      (∀ u, (⟨boundaryBase E u,σ.value u⟩ : NormalTotal β complexLens) = Q (p u) ∧
        (loop u).val = (τ ⟨boundaryBase E u,σ.value u⟩).2 ∧
        unitLoop u = phase (loop u)) ∧
      W.value = integerWinding loop ∧
      (HasNonzeroExtension σ ↔ W.value = 0)

end Poincare4D.ActualNativeWhitneySignedBoundaryWinding
#print axioms Poincare4D.ActualNativeWhitneySignedBoundaryWinding.nativeWhitneySignedBoundaryWindingTarget
