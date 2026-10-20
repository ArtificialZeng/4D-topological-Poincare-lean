import ReferenceBallThinAvoidance
import FourDimensionalArcAvoidance
import FiniteObstacleAvoidance
import FiniteDisjointRegularArcFamily
import OriginalModelDisjointRegularArcs
import ActualOriginalDisjointEndArcs
import FiniteCompactNeighborhoods
import ActualOriginalSeparatedEndArcs
import DifferentialGeometry.Geometry.Metric.Comparison.CompactLowerBound
import ArcTangentComplement
import WholeRegularArcTube
import ActualRegularArcTube
import SameArcDisjointTubes
import ActualOriginalDisjointEndTubes
import Lean

set_option pp.deepTerms true
set_option pp.maxSteps 100000
open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[ `ReferenceBallThinAvoidance, `FourDimensionalArcAvoidance, `FiniteObstacleAvoidance, `FiniteDisjointRegularArcFamily, `OriginalModelDisjointRegularArcs, `ActualOriginalDisjointEndArcs, `FiniteCompactNeighborhoods, `ActualOriginalSeparatedEndArcs, `DifferentialGeometry.Geometry.Metric.Comparison.CompactLowerBound, `ArcTangentComplement, `WholeRegularArcTube, `ActualRegularArcTube, `SameArcDisjointTubes, `ActualOriginalDisjointEndTubes ]
  let expected : Array Nat := #[ 5, 10, 20, 12, 15, 1, 1, 2, 15, 3, 7, 32, 2, 1 ]
  let moduleNames := env.header.moduleNames
  let mut counts : Std.HashMap Name Nat := {}
  let mut count : Nat := 0
  for (n, ci) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? n then
      let moduleName := moduleNames[idx.toNat]!
      if owned.contains moduleName then
        let axs ← collectAxioms n
        unless axs.all allowed.contains do throwError "Nonstandard dependency set for {n}: {axs}"
        if ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
          throwError "Unsafe/partial/implementedBy: {n}"
        if ci.isAxiom then throwError "Owned axiom declaration: {n}"
        count := count + 1
        counts := counts.insert moduleName (counts.getD moduleName 0 + 1)
        liftIO <| IO.println s!"AUDIT\t{n}\t{isPrivateName n}\t{n.isInternalDetail}\t{axs}"
  for i in [:owned.size] do
    let moduleName := owned[i]!
    let moduleCount := counts.getD moduleName 0
    unless moduleCount == expected[i]! do
      throwError "Wrong module coverage {moduleName}: {moduleCount} expected {expected[i]!}"
    liftIO <| IO.println s!"MODULE\t{moduleName}\t{moduleCount}"
  unless count == 126 do throwError "Wrong total coverage: {count}"
  liftIO <| IO.println s!"COUNT\t{count}"
  liftIO <| IO.println s!"STD3\t{allowed}"

#print axioms Poincare4D.FourDimensionalArcAvoidance.joinedIn_complement
#print axioms Poincare4D.FiniteDisjointRegularArcFamily.exists_finite_disjoint_regular_arcs
#print axioms Poincare4D.ActualOriginalDisjointEndArcs.exists_original_controlled_separated_end_arcs
#print axioms Poincare4D.RegularEmbeddedArcTube.exists_arc_tangent_complement
#print axioms Poincare4D.RegularEmbeddedArcTube.exists_closed_tube_around_regular_arc
#print axioms Poincare4D.ActualOriginalDisjointEndTubes.exists_disjoint_tubes_for_same_arc_family
#print axioms Poincare4D.ActualOriginalDisjointEndTubes.exists_original_controlled_disjoint_end_tubes
#check @Poincare4D.ActualOriginalDisjointEndTubes.exists_original_controlled_disjoint_end_tubes
