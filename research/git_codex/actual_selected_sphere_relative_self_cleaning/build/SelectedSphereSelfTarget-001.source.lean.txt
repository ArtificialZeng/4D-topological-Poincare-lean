import SphereMixedProtectedCore
import NativeSpherePunctureCore
import SelectedSphereInteriorMain
import ControlledSelfMain

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualSelectedSphereRelativeSelfCleaning
open Set Function Metric
open scoped Manifold ContDiff
open DifferentialGeometry.Topology (CellBoundary)
open ManifoldRelativeImmersion (IPlane JFour)
open ActualFixedSheetTransverseStep (SphereModel)
open ActualExpandedSphereResidualLedger (expandedSphereHits)

/-- Native self-transversality on the actual spherical source, not its labels. -/
def NativeSphereSelfTransverse {X : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace 4) X] (S : CellBoundary 3 → X) : Prop :=
  ∀ p q : CellBoundary 3, p ≠ q → S p = S q → Surjective
    ((show (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) →L[ℝ]
        EuclideanSpace ℝ (Fin 4) from
      mfderiv (SphereModel.prod SphereModel) JFour (S ∘ Prod.fst) (p,q)) -
     (show (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) →L[ℝ]
        EuclideanSpace ℝ (Fin 4) from
      mfderiv (SphereModel.prod SphereModel) JFour (S ∘ Prod.snd) (p,q)))

/-- Relative replacement of the SAME supplied sphere. The original full
incidence values are fixed at every time, including the prescribed unit pole.
No self-genericity, successful perturbation or clean-arc premise is an input. -/
def selectedSphereRelativeSelfCleaningTarget : Prop :=
  ∀ (X ι : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X] [Finite ι]
    (S : CellBoundary 3 → X), ContMDiff SphereModel JFour ∞ S →
    (∀ p, Injective (mfderiv SphereModel JFour S p)) →
    (∀ p, JFour.IsInteriorPoint (S p)) →
    ∀ (g : ℂ → X), ContMDiff IPlane JFour ∞ g →
    ∀ (R : ℝ),
    (∀ y ∈ closedBall (0:ℂ) R, Injective (mfderiv IPlane JFour g y)) →
    (∀ y ∈ closedBall (0:ℂ) R, JFour.IsInteriorPoint (g y)) →
    ∀ (E : ι ≃ expandedSphereHits S g R),
    Injective (fun i => S (E i).val.1) → ∀ iUnit : ι,
    ∃ S' : CellBoundary 3 → X, ContMDiff SphereModel JFour ∞ S' ∧
      (∀ p, Injective (mfderiv SphereModel JFour S' p)) ∧
      (∀ p, JFour.IsInteriorPoint (S' p)) ∧ NativeSphereSelfTransverse S' ∧
      ({pq : CellBoundary 3 × CellBoundary 3 | pq.1 ≠ pq.2 ∧ S' pq.1 = S' pq.2}).Finite ∧
      ∃ H : ContinuousMap (unitInterval × CellBoundary 3) X,
        (∀ p, H (0,p) = S p ∧ H (1,p) = S' p) ∧
        ∃ V : Set (CellBoundary 3), IsOpen V ∧
          (∀ i, (E i).val.1 ∈ V) ∧ (E iUnit).val.1 ∈ V ∧
          (∀ t p, p ∈ V → H (t,p) = S p) ∧
          (∀ t p, JFour.IsInteriorPoint (H (t,p))) ∧
          ∀ t p (y : closedBall (0:ℂ) R),
            H (t,p) = g (y:ℂ) ↔ ∃ i, (p,y) = (E i).val

end Poincare4D.ActualSelectedSphereRelativeSelfCleaning
#print axioms Poincare4D.ActualSelectedSphereRelativeSelfCleaning.selectedSphereRelativeSelfCleaningTarget
