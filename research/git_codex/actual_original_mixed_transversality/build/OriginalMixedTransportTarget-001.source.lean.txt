import OriginalImmersionCapPairMain
import MixedDerivativeAlgebra

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualOriginalMixedTransversality
open Set Function
open scoped Manifold ContDiff
open ManifoldRelativeImmersion (IPlane JFour)
open ActualImmersionSelfPairs (tangentTransport)
open ActualFixedSheetTransverseStep
open DifferentialGeometry.Topology (CellBoundary)

/-- The mixed derivative at the two ORIGINAL complex source coordinates.
No sphere-cover source is substituted for either original source. -/
def PlaneMixedSurjectiveOn {X : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace 4) X] (d g : ℂ → X) (V : Set (ℂ × ℂ)) : Prop :=
  ∀ p∈V, d p.1=g p.2 → Surjective
    ((show (ℂ × ℂ) →L[ℝ] EuclideanSpace ℝ (Fin 4) from
      mfderiv (IPlane.prod IPlane) JFour (d ∘ Prod.fst) p) -
     (show (ℂ × ℂ) →L[ℝ] EuclideanSpace ℝ (Fin 4) from
      mfderiv (IPlane.prod IPlane) JFour (g ∘ Prod.snd) p))

/-- Retain native transverse information that was previously discarded by
the finite-hit interface. The existing fixed-sphere producer supplies hreg;
the existing compact sphere-cover producer supplies q and hcover. -/
def originalMixedTransportTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (d g : ℂ → X) (q : CellBoundary 3 → ℂ),
    ContMDiff IPlane JFour ∞ d → ContMDiff IPlane JFour ∞ g →
    ContMDiff SphereModel IPlane ∞ q →
    ∀ (C K : Set ℂ), K⊆range q →
    NativeMixedSurjectiveOn d (g ∘ q) (C ×ˢ univ) →
    PlaneMixedSurjectiveOn d g (C ×ˢ K) ∧
    (∀ x∈C, ∀ y∈K, ∀ h : g y=d x,
      IsCompl (mfderiv IPlane JFour d x).range
        (((tangentTransport h).toContinuousLinearMap.comp
          (mfderiv IPlane JFour g y)).range))

end Poincare4D.ActualOriginalMixedTransversality
#print axioms Poincare4D.ActualOriginalMixedTransversality.originalMixedTransportTarget
