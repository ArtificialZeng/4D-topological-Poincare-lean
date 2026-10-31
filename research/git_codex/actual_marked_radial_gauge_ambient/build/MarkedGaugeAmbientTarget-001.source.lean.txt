import SameGMarkedCoordinateGaugeTarget
import CompactChartTopMain

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualMarkedRadialGaugeAmbient
open Set Function Metric Topology
open scoped Manifold ContDiff
open ManifoldRelativeImmersion ActualImmersionSelfPairs
open ActualGlobalPlumbingCompatibility OriginalRawGenericWhitneyFilling
open ActualOriginalSameCapBoundaryFrame ActualMarkedComparisonPhysicalRoom
open ActualOriginalMarkedBoundaryIsolation ActualOriginalMarkedBoundaryPlacement
open ActualOriginalMarkedBoundaryNonlinearOverlap ActualSameGProtectedAmbientCollar
open ActualSameGMarkedRadialGauge

/-- Conditional physical bridge on the SAME Dov. Root's actual final producer
supplies the coordinate data; this factory is not a full original-only theorem. -/
def markedGaugeAmbientTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (cap g : ℂ → X) (C : Set ℂ)
    (P : IsolatedDoublePointPacket cap disk) (G : CompatiblePlumbingData cap disk P)
    (c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞) (β : ℂ) (a : ℝ)
    (S : MarkedBoundarySolidTorus cap c β a)
    (R : MarkedBoundaryRefinement cap g C c β a S) (U : Set X)
    (Dov : SameGMarkedOverlap cap g C P G c β a S R U)
    (_D : MarkedCoordinateRadialGauge Dov), Nonempty (SameGMarkedRadialGauge Dov)

end Poincare4D.ActualMarkedRadialGaugeAmbient
#print axioms Poincare4D.ActualMarkedRadialGaugeAmbient.markedGaugeAmbientTarget
