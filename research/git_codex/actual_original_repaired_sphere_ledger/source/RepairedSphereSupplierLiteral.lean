import RepairedSphereSupplierTarget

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

def repairedSphereSupplierLiteralTarget : Prop :=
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
        ∃ S' : C(CellBoundary 3,X), ContMDiff SphereModel JFour ∞ S' ∧
          (∀ p, Injective (mfderiv SphereModel JFour S' p)) ∧
          (∀ p, JFour.IsInteriorPoint (S' p)) ∧ NativeSphereSelfTransverse S' ∧
          ({pq : CellBoundary 3 × CellBoundary 3 | pq.1 ≠ pq.2 ∧ S' pq.1 = S' pq.2}).Finite ∧
          ∃ H : C(unitInterval × CellBoundary 3,X),
            (∀ p, H (0,p) = S p ∧ H (1,p) = S' p) ∧
            ∃ V : Set (CellBoundary 3), IsOpen V ∧
              (∀ i, (E i).val.1 ∈ V) ∧ qUnit ∈ V ∧
              (∀ t p, p ∈ V → H (t,p) = S p) ∧
              (∀ t p, JFour.IsInteriorPoint (H (t,p))) ∧
              (∀ t p (y : closedBall (0:ℂ) R), H (t,p) = g (y:ℂ) ↔
                ∃ i, (p,y) = (E i).val) ∧
              ∃ E' : Option (Sum J J) ≃ expandedSphereHits S' g R,
                (∀ i, (E' i).val = (E i).val) ∧
                (E' none).val = (qUnit,y0) ∧
                (∀ i, S' (E' i).val.1 = S (E i).val.1) ∧
                Injective (fun i => S' (E' i).val.1) ∧
                (∀ p ∈ V, S' =ᶠ[𝓝 p] S) ∧
                (∀ p ∈ V, mfderiv SphereModel JFour S' p = mfderiv SphereModel JFour S p) ∧
                (∀ (i : Option (Sum J J)) (u wFrame : EuclideanSpace ℝ (Fin 2)),
                  orientedSpherePlaneCoefficient oX S' g (E' i).val.1
                    (E' i).val.2 (E' i).property u wFrame =
                  orientedSpherePlaneCoefficient oX S g (E i).val.1
                    (E i).val.2 (E i).property u wFrame) ∧
                ∃ hu' : S' qUnit = g (y0:ℂ),
                  NativeMixedSurjectiveOn g S' {((y0:ℂ),qUnit)} ∧
                  selectedResidualWhiskerClause S' f E' qUnit y0 hu' mu sigmaUnit ∧
                  ∀ L : Option (Sum J J) → FundamentalGroup X (f y0),
                    (∀ i (p : Path qUnit (E i).val.1) (q : Path y0 (E i).val.2),
                      L i = whiskeredIntersectionLabel (retainedUnitWhiskers S f qUnit y0 hu)
                        (E i).property p q) →
                    ∀ i (p : Path qUnit (E' i).val.1) (q : Path y0 (E' i).val.2),
                      L i = whiskeredIntersectionLabel (retainedUnitWhiskers S' f qUnit y0 hu')
                        (E' i).property p q

theorem repairedSphereSupplier_exact :
    repairedSphereSupplierTarget ↔ repairedSphereSupplierLiteralTarget := Iff.rfl

end Poincare4D.ActualOriginalRepairedSphereLedger

#print axioms Poincare4D.ActualOriginalRepairedSphereLedger.repairedSphereSupplier_exact
