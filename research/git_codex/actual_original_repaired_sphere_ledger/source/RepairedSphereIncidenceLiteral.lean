import RepairedSphereIncidenceTarget

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualOriginalRepairedSphereLedger
open Set Function Filter Topology Metric
open scoped Manifold ContDiff
open DifferentialGeometry.Topology (CellBoundary)
open ManifoldRelativeImmersion (IPlane JFour)
open ActualFixedSheetTransverseStep (SphereModel)
open ActualExpandedSphereResidualLedger (expandedSphereHits)
open ActualNativeChartGlobalSignBridge (orientedSpherePlaneCoefficient)

/-- Reindex the actual endpoint incidence by IDENTICAL source values, then
transport full native germs and every oriented coefficient. This is a leaf
of the same-original ledger application, not a new existence premise. -/
def repairedSphereIncidenceLiteralTarget : Prop :=
  ∀ (X ι : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (S S' : CellBoundary 3 → X) (g : ℂ → X) (R : ℝ)
    (E : ι ≃ expandedSphereHits S g R),
    Injective (fun i => S (E i).val.1) →
    ∀ H : ContinuousMap (unitInterval × CellBoundary 3) X,
    (∀ p, H (0,p) = S p ∧ H (1,p) = S' p) →
    (∀ t p (y : closedBall (0:ℂ) R), H (t,p) = g (y:ℂ) ↔
      ∃ i, (p,y) = (E i).val) →
    ∀ V : Set (CellBoundary 3), IsOpen V → (∀ i, (E i).val.1 ∈ V) →
    (∀ t p, p ∈ V → H (t,p) = S p) →
    ∃ E' : ι ≃ expandedSphereHits S' g R,
      (∀ i, (E' i).val = (E i).val) ∧
      (∀ i, S' (E' i).val.1 = S (E i).val.1) ∧
      Injective (fun i => S' (E' i).val.1) ∧
      (∀ p ∈ V, S' =ᶠ[𝓝 p] S) ∧
      (∀ p ∈ V, mfderiv SphereModel JFour S' p = mfderiv SphereModel JFour S p) ∧
      ∀ (oX : DifferentialGeometry.ManifoldOrientation JFour X 4)
        (i : ι) (u w : EuclideanSpace ℝ (Fin 2)),
        orientedSpherePlaneCoefficient oX S' g (E' i).val.1
          (E' i).val.2 (E' i).property u w =
        orientedSpherePlaneCoefficient oX S g (E i).val.1
          (E i).val.2 (E i).property u w


theorem repairedSphereIncidence_exact : repairedSphereIncidenceTarget ↔ repairedSphereIncidenceLiteralTarget := Iff.rfl

end Poincare4D.ActualOriginalRepairedSphereLedger
#print axioms Poincare4D.ActualOriginalRepairedSphereLedger.repairedSphereIncidence_exact
