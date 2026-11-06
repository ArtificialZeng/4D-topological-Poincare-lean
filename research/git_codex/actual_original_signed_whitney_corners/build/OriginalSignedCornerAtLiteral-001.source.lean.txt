import OriginalSignedCornerAtTarget

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualOriginalSignedWhitneyCorners
open Set Function Filter Metric Topology
open scoped Manifold ContDiff
open DifferentialGeometry.Topology (CellBoundary loopCircle)
open Poincare4D.WhitneyBoundaryCircle
open ActualOriginalCleanBoundaryArcs (repairedSphereAtWithCleanArcsProperty cleanArcPairProperty)
open ManifoldRelativeImmersion (IPlane JFour)
open ActualFixedSheetTransverseStep (SphereModel NativeMixedSurjectiveOn)
open ActualExpandedSphereResidualLedger (expandedSphereHits)
open ActualSelectedSphereRelativeSelfCleaning (NativeSphereSelfTransverse)
open ActualNativeChartGlobalSignBridge (orientedSpherePlaneCoefficient)
open ActualOriginalResidualGroupLabels (retainedUnitWhiskers selectedResidualWhiskerClause)
open WhiskeredWhitney
open ActualOriginalRepairedSphereLedger (repairedSphereAtProperty)
open ActualOriginalMatchedWhitneyCircle (repairedSphereAtWithMatchedCirclesProperty matchedCircleForPairProperty)
open ActualRetainedWhitneyCorners (matchedCircleWithCornersForPairProperty)
open ActualCompressionCapSign (positiveFrame)

theorem originalSignedCornerAt_exact : originalSignedCornerAtTarget ↔
(
  ∀ (X J : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X] [Fintype J]
    (S : C(CellBoundary 3,X)) (g : ℂ → X) (R : ℝ)
    (hg : Continuous (fun y : closedBall (0:ℂ) R => g y.val))
    (E : Option (Sum J J) ≃ expandedSphereHits S g R)
    (qUnit : CellBoundary 3) (y0 : closedBall (0:ℂ) R) (hu : S qUnit = g (y0:ℂ))
    (oX : DifferentialGeometry.ManifoldOrientation JFour X 4)
    (mu : J → ℤ) (sigmaUnit : ℤ),
    ContMDiff IPlane JFour ∞ g →
    (∀ k, mu k = 1 ∨ mu k = -1) →
    (∀ k : J, ∀ u w : EuclideanSpace ℝ (Fin 2),
      let i : Option (Sum J J) := some (Sum.inl k)
      positiveFrame (E i).val.1 u w →
      orientedSpherePlaneCoefficient oX S g (E i).val.1 (E i).val.2
        (E i).property u w = -mu k) →
    (∀ k : J, ∀ u w : EuclideanSpace ℝ (Fin 2),
      let i : Option (Sum J J) := some (Sum.inr k)
      positiveFrame (E i).val.1 u w →
      orientedSpherePlaneCoefficient oX S g (E i).val.1 (E i).val.2
        (E i).property u w = mu k) →
    repairedSphereAtWithMatchedCirclesProperty S g R hg E qUnit y0 hu oX mu sigmaUnit →
    repairedSphereAtWithSignedCornersProperty S g R hg E qUnit y0 hu oX mu sigmaUnit) := Iff.rfl

end Poincare4D.ActualOriginalSignedWhitneyCorners
#print axioms Poincare4D.ActualOriginalSignedWhitneyCorners.originalSignedCornerAt_exact
