import NativeSpherePunctureTarget

noncomputable section
set_option autoImplicit false

namespace Poincare4D.ActualSelectedSphereRelativeSelfCleaning
open Set Function
open scoped Manifold ContDiff
open DifferentialGeometry.Topology (CellBoundary)
open ManifoldRelativeImmersion (IPlane JFour)
open ActualFixedSheetTransverseStep (SphereModel)

/-- Pull back the supplied sphere along the inverse of its own native
puncture chart, retaining the source and round trips for the paste step. -/
def spherePlanePullbackTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (S : CellBoundary 3 → X), ContMDiff SphereModel JFour ∞ S →
    (∀ p, Injective (mfderiv SphereModel JFour S p)) →
    (∀ p, JFour.IsInteriorPoint (S p)) →
    ∀ (pole : CellBoundary 3) (e : PartialDiffeomorph SphereModel IPlane (CellBoundary 3) ℂ ∞),
    e.source = {pole}ᶜ → e.target = univ →
    ContMDiff IPlane SphereModel ∞ e.symm →
    (∀ z : ℂ, Injective (mfderiv IPlane SphereModel e.symm z)) →
    let f : ℂ → X := S ∘ e.symm
    ContMDiff IPlane JFour ∞ f ∧
    (∀ z : ℂ, Injective (mfderiv IPlane JFour f z)) ∧
    (∀ z : ℂ, JFour.IsInteriorPoint (f z)) ∧
    (∀ z : ℂ, z ∈ e.symm.source ∧ e.symm z ∈ e.source ∧ e.symm z ≠ pole ∧
      e (e.symm z) = z ∧ f z = S (e.symm z)) ∧
    (∀ p : CellBoundary 3, p ≠ pole → p ∈ e.source ∧ e p ∈ e.target ∧
      e.symm (e p) = p ∧ f (e p) = S p)

end Poincare4D.ActualSelectedSphereRelativeSelfCleaning
#print axioms Poincare4D.ActualSelectedSphereRelativeSelfCleaning.spherePlanePullbackTarget
