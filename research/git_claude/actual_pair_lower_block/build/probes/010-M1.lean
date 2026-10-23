import LowerAttachingConfiguration
import DifferentialGeometry.Topology.InvarianceOfDomainManifold
open Lean in
#eval show CoreM Unit from do
  let env ← getEnv
  for n in [``Poincare4D.RegularLevelSmoothTransport.SmoothRegularFlow,
            ``Poincare4D.RegularLevelSmoothTransport.SmoothTransportFamily,
            ``Poincare4D.RegularLevelSmoothTransport.exists_original_morse_smooth_level_transport,
            ``Poincare4D.RegularLevelSmoothTransport.RegularBand,
            ``Poincare4D.Geometric23Cancellation.StandardPair.H2,
            ``Poincare4D.Geometric23Cancellation.slab,
            ``Poincare4D.CappedBoundary.boundary_eq_ends,
            ``Poincare4D.CappedBoundary.cappedChartedSpace,
            ``Poincare4D.AllStrataCommonCut.CutFamily.interior_cell_avoids_ends,
            ``Poincare4D.AllStrataCommonCut.CutFamily.cellMap_lower_iff,
            ``Poincare4D.ActualCommonLevelPair.AdjacentGap,
            ``Poincare4D.NativeComparisonTransport.nativeModel,
            ``Poincare4D.ProperCobordism.CappedCylinder,
            ``DifferentialGeometry.Topology.isOpen_range_of_isOpen_of_continuous_injective,
            ``DifferentialGeometry.Topology.Manifold.Attachment.adjunctionLower_injective,
            ``Poincare4D.AllStrataCommonCut.CutFamily.unionHomeomorph] do
    match env.getModuleIdxFor? n with
    | some i => IO.println s!"{n} : {env.header.moduleNames[i.toNat]!}"
    | none => IO.println s!"{n} : (current/none)"
