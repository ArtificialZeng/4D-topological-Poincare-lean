import RepairedSphereAtTarget

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualOriginalRepairedSphereLedger

open Set Function Filter Metric Topology
open scoped Manifold ContDiff
open DifferentialGeometry.Topology (CellBoundary)
open ManifoldRelativeImmersion (IPlane JFour)
open ActualFixedSheetTransverseStep (SphereModel NativeMixedSurjectiveOn)
open ActualExpandedSphereResidualLedger (expandedSphereHits)
open ActualSelectedSphereRelativeSelfCleaning (NativeSphereSelfTransverse)
open ActualNativeChartGlobalSignBridge (orientedSpherePlaneCoefficient)
open ActualOriginalResidualGroupLabels (retainedUnitWhiskers selectedResidualWhiskerClause)
open WhiskeredWhitney

/-- Apply actual relative self-cleaning at the retained unit foot and carry the
original full incidence and labels to its endpoint. -/
def repairedSphereSupplierTarget : Prop :=
  ∀ (X J : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X] [Fintype J]
    (S : C(CellBoundary 3,X)), ContMDiff SphereModel JFour ∞ S →
    (∀ p, Injective (mfderiv SphereModel JFour S p)) →
    (∀ p, JFour.IsInteriorPoint (S p)) →
    ∀ (g : ℂ → X), ContMDiff IPlane JFour ∞ g →
    ∀ (R : ℝ), 0 < R →
    (∀ y ∈ closedBall (0:ℂ) R, Injective (mfderiv IPlane JFour g y)) →
    (∀ y ∈ closedBall (0:ℂ) R, JFour.IsInteriorPoint (g y)) →
    ∀ (hg : Continuous (fun y : closedBall (0:ℂ) R => g y.val))
      (E : Option (Sum J J) ≃ expandedSphereHits S g R)
      (qUnit : CellBoundary 3) (y0 : closedBall (0:ℂ) R) (hu : S qUnit = g (y0:ℂ)),
      (E none).val = (qUnit,y0) → Injective (fun i => S (E i).val.1) →
      ∀ (oX : DifferentialGeometry.ManifoldOrientation JFour X 4)
        (mu : J → ℤ) (sigmaUnit : ℤ),
        let f : C(closedBall (0:ℂ) R,X) := ⟨fun y => g y.val,hg⟩
        NativeMixedSurjectiveOn g S {((y0:ℂ),qUnit)} →
        selectedResidualWhiskerClause S f E qUnit y0 hu mu sigmaUnit →
        repairedSphereAtProperty S g R hg E qUnit y0 hu oX mu sigmaUnit

end Poincare4D.ActualOriginalRepairedSphereLedger

#print axioms Poincare4D.ActualOriginalRepairedSphereLedger.repairedSphereSupplierTarget
