import PositiveCenterGeometry
import OtherCoordinateMaximum
import RadialCoordinates
import AllIndexFactors
import AllIndexDerivedPair
import UnboundedFactorMap
import UnboundedFactorInjective
import UnboundedFactorSurjective
import ActualOpenProduct
import OpenProductHomeomorph
import FactorRoundParametrizations
import ZeroFactorParametrizations
import AllFactorParametrizations
import EuclideanProductChart
import ExpandedCarrierSeparation
import ActualOpenChart
import RadialTubeCompression
import CompactProductTubes
import CompressedProtectedChart
import PhysicalCoordinateSplit
import ProtectedFaceComparison
import PhysicalProtectedChart
import NonemptyOpenChartExample
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  liftIO do
    for m in env.header.moduleNames do IO.println s!"LOAD	{m}	{← findOLean m}"
open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  for (n, ci) in env.constants.toList do
    if let some i := env.getModuleIdxFor? n then
      if #[`DifferentialGeometry.Topology.PiecewiseLinear.DerivedNeighborhoodCells, `DifferentialGeometry.Topology.PiecewiseLinear.BallInterior, `DifferentialGeometry.Topology.PiecewiseLinear.BallRegularClosed, `DifferentialGeometry.Topology.PiecewiseLinear.ConePairExtension, `DifferentialGeometry.Topology.PiecewiseLinear.BallStarring, `DifferentialGeometry.Topology.PiecewiseLinear.ConeSphereBoundary, `DerivedHandlePair, `DerivedHandleLink, `BarycentricCoordinates, `DualCellCoordinates, `IndexTwoFactors, `ConeSplitGeometry, `DualCellRecombination, `DualCellProjection, `ActualDualProduct, `DualProductInverses, `ActualProductHomeomorph, `PositiveCenterGeometry, `OtherCoordinateMaximum, `RadialCoordinates, `ActualProductTrace, `AllIndexFactors, `AllIndexDerivedPair, `UnboundedFactorMap, `UnboundedFactorInjective, `UnboundedFactorSurjective, `ActualOpenProduct, `OpenProductHomeomorph, `FactorRoundParametrizations, `ZeroFactorParametrizations, `AllFactorParametrizations, `EuclideanProductChart, `ExpandedCarrierSeparation, `ActualOpenChart, `RadialTubeCompression, `CompactProductTubes, `CompressedProtectedChart, `RectangularHandleGeometry, `PhysicalCoordinateSplit, `ProtectedFaceComparison, `PhysicalProtectedChart, `IndexTwoDerivedPair, `NonemptyIndexTwoExample, `NonemptyOpenChartExample].contains env.header.moduleNames[i.toNat]! then
        if ci.isAxiom then throwError "Own axiom {n}"
        if ci.isUnsafe || ci.isPartial then throwError "Unsafe/partial {n}"
        if (Lean.Compiler.getImplementedBy? env n).isSome then throwError "implemented_by {n}"
        let axs ← collectAxioms n
        unless axs.all (allowed.contains ·) do throwError "Disallowed axioms {n}: {axs}"
        liftIO <| IO.println s!"DECL	{env.header.moduleNames[i.toNat]!}	{n}	{n.isInternalDetail}	{isPrivateName n}	{axs.toList}"

#check EdwardsKirbyExpandedDerivedChart.exists_all_index_derived_pair
#check EdwardsKirbyExpandedDerivedChart.openProductHomeomorph
#check EdwardsKirbyExpandedDerivedChart.bijective_extendedFactor
#check EdwardsKirbyExpandedDerivedChart.exists_all_index_open_chart
#check EdwardsKirbyExpandedDerivedChart.expanded_carrier_fixed_faces_iff_trace
#check EdwardsKirbyExpandedDerivedChart.old_subcomplex_and_preceding_no_coface
#check EdwardsKirbyExpandedDerivedChart.exists_physical_protected_chart
#check EdwardsKirbyExpandedDerivedChart.exists_nonempty_actual_open_chart
