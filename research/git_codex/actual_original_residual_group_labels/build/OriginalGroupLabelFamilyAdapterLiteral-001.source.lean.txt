import OriginalGroupLabelFamilyAdapterTarget

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
open Set Metric Topology
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualOriginalResidualGroupLabels
open ManifoldRelativeImmersion (JFour ICoord)
open OriginalRawGenericWhitneyFilling ActualGlobalPlumbingCompatibility
open ActualOriginalSameCapBoundaryFrame (disk)
open ActualOriginalFiniteMixedPlumbing
open ActualOriginalCommonUnitLedger (protectedCommonUnitSphereFamilyProperty)

theorem originalGroupLabelFamilyAdapterTarget_iff_literal :
    originalGroupLabelFamilyAdapterTarget ↔
      (∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (cap g : ℂ → X) (r R : ℝ) (P : IsolatedDoublePointPacket cap disk)
    (G : CompatiblePlumbingData cap disk P)
    (Q : FiniteMixedPlumbingFamily cap g disk (closedBall (0:ℂ) r))
    (aOriginal : ℝ) (U : Set X) (y0 : closedBall (0:ℂ) R)
    (c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞) (betaMark : ℂ)
    (oX : DifferentialGeometry.ManifoldOrientation JFour X 4),
    0 < R → Continuous g →
    (∀ z : ℂ, |‖z‖-1|<aOriginal/2 → cap z=c (z,betaMark)) →
    centralResidualLabelProperty cap c →
    protectedCommonUnitSphereFamilyProperty cap g r R P G Q aOriginal U y0 c betaMark oX →
    protectedGroupLabelSphereFamilyProperty cap g r R P G Q aOriginal U y0 c betaMark oX) := Iff.rfl

#print axioms originalGroupLabelFamilyAdapterTarget_iff_literal
end Poincare4D.ActualOriginalResidualGroupLabels
