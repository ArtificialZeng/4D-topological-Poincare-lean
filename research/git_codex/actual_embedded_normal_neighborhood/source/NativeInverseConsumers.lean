import LocalDiffeomorphRoom
import CompactInjectionConsumers

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Metric Topology
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualEmbeddedNormalNeighborhood
open CoreReembedding.WhitneyGeneralPosition ManifoldRelativeImmersion
open ActualImmersionNormalFrame ManifoldRelativeCompletion ActualDoublePointNormalForm

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]

theorem rawNativeLocalInverseConsumer
    (H : ℂ × ℂ → X) (T : Set (ℂ × ℂ)) (hT : IsOpen T)
    (hH : ContMDiffOn (IPlane.prod IPlane) JFour ∞ H T) (p : ℂ × ℂ) (hp : p ∈ T)
    (hint : JFour.IsInteriorPoint (H p))
    (L : (ℂ × ℂ) ≃L[ℝ] EuclideanSpace ℝ (Fin 4))
    (hL : mfderiv (IPlane.prod IPlane) JFour H p = L.toContinuousLinearMap) :
    ∃ C : PartialDiffeomorph (IPlane.prod IPlane) JFour (ℂ × ℂ) X ∞,
      p ∈ C.source ∧ EqOn H C C.source ∧ C.source ⊆ T :=
  native_local_inverse H T hT hH p hp hint L hL

end Poincare4D.ActualEmbeddedNormalNeighborhood

#print axioms Poincare4D.ActualEmbeddedNormalNeighborhood.rawNativeLocalInverseConsumer
