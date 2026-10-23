import HalfDiskClosedSheetTarget

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualOriginalHalfDiskTangentTransport
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
open WholeWhitneyCollar ActualMatchedWhitneyCollar NormalTubeParallelTransversality
open OpenEqOnWhitneyCollar SameRichCollarGenericDisk ActualOpenEdgeWhitney
open ActualOriginalCollarSheetIsolation ActualTransverseSphereCornerChart
open ActualHalfDiskSmoothDomainExtension
open ManifoldRelativeImmersion ActualCollarImmersionBridge
attribute [local instance] TopologicalSpace.Opens.instChartedSpace


theorem actualHalfDiskClosedSheetTarget_holds : actualHalfDiskClosedSheetTarget := by
  intro X _ _ _ _ r s O T Q S a b A gammaL gammaR E W F N B hRich t ht
  rw [(actualHalfDiskTangentTarget_holds B t ht).1]
  exact ActualClosedStationarySheetLine.closedStationarySheetLineTarget_holds
    X r s O T Q S a b A gammaL gammaR E W hRich ((t+1)/2)
      (by constructor <;> linarith [ht.1,ht.2])

end Poincare4D.ActualOriginalHalfDiskTangentTransport
