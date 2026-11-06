import SelectedSphereSelfTarget

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualSelectedSphereRelativeSelfCleaning

open Set Function Filter Topology
open scoped Manifold ContDiff
open DifferentialGeometry.Topology (CellBoundary)
open ManifoldRelativeImmersion (IPlane JFour)
open ActualFixedSheetTransverseStep (SphereModel)

/-- Paste a genuine compactly supported planar perturbation and its homotopy
onto the same native punctured sphere, fixing a neighborhood of the pole. -/
def sphereSupportedPasteTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (S : CellBoundary 3 → X), ContMDiff SphereModel JFour ∞ S →
    ∀ (pole : CellBoundary 3) (e : PartialDiffeomorph SphereModel IPlane (CellBoundary 3) ℂ ∞),
      e.source = {pole}ᶜ → e.target = univ →
      ∀ (C : Set ℂ), IsCompact C →
      ∀ (β : ℂ → X), ContMDiff IPlane JFour ∞ β →
      ∀ (Hplane : ContinuousMap (unitInterval × ℂ) X),
        (∀ z, Hplane (0,z) = S (e.symm z) ∧ Hplane (1,z) = β z) →
        (∀ t z, z ∉ C → Hplane (t,z) = S (e.symm z)) →
        let K : Set (CellBoundary 3) := e.symm '' C
        IsCompact K ∧ K ⊆ e.source ∧ pole ∉ K ∧
        ∃ S' : CellBoundary 3 → X,
          ContMDiff SphereModel JFour ∞ S' ∧
          (∀ z : ℂ, S' (e.symm z) = β z) ∧
          (∀ p ∈ e.source, S' p = β (e p)) ∧
          (∀ p, p ∉ K → S' =ᶠ[𝓝 p] S) ∧
          ((∀ p, Injective (mfderiv SphereModel JFour S p)) →
            (∀ z, Injective (mfderiv IPlane JFour β z)) →
            ∀ p, Injective (mfderiv SphereModel JFour S' p)) ∧
          ((∀ p, JFour.IsInteriorPoint (S p)) →
            (∀ z, JFour.IsInteriorPoint (β z)) →
            ∀ p, JFour.IsInteriorPoint (S' p)) ∧
          ∃ H : ContinuousMap (unitInterval × CellBoundary 3) X,
            (∀ t z, H (t,e.symm z) = Hplane (t,z)) ∧
            (∀ p, H (0,p) = S p ∧ H (1,p) = S' p) ∧
            (∀ t p, p ∉ K → H (t,p) = S p) ∧
            (∀ t p, p ∉ K → (fun q => H (t,q)) =ᶠ[𝓝 p] S) ∧
            ((∀ p, JFour.IsInteriorPoint (S p)) →
              (∀ t z, z ∈ C → JFour.IsInteriorPoint (Hplane (t,z))) →
              ∀ t p, JFour.IsInteriorPoint (H (t,p)))

end Poincare4D.ActualSelectedSphereRelativeSelfCleaning

#print axioms Poincare4D.ActualSelectedSphereRelativeSelfCleaning.sphereSupportedPasteTarget
