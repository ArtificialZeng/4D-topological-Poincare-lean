import DifferentialGeometry.Topology.Manifold.SmoothOrientation
import DifferentialGeometry.Topology.Manifold.OrientationLinearVariation
import DifferentialGeometry.Topology.Manifold.OrientationChartTransition
import DifferentialGeometry.Topology.Manifold.SmoothOrientationLocal
import DifferentialGeometry.Topology.Manifold.SmoothOrientationOpen
import DifferentialGeometry.Topology.Manifold.SmoothOrientationCompatible
import DifferentialGeometry.Tensor.LinearAlgebra.Orientation
import DifferentialGeometry.Topology.Manifold.OrientationTransport
import DifferentialGeometry.Topology.Manifold.OrientationTransportVariation
import DifferentialGeometry.Topology.Manifold.SmoothMapDifferentialCoordinates
import DifferentialGeometry.Topology.Manifold.SmoothOrientationPullback
import DifferentialGeometry.Topology.Manifold.SmoothOrientationComparison
import DifferentialGeometry.Topology.Manifold.SmoothOrientationComposition
import ActualJetSigns
import FreePullbackOrientation
import FreeRelativeSign
import OrientedPlumbingTarget
import OrientedSupported
import OrientedSupportedTarget
import RawOrientedConsumers
import SameSignedSwap
import TriangularDeterminant
import AuditActualSigns
import AuditOrientationInputs
import Lean
open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`DifferentialGeometry.Topology.Manifold.SmoothOrientation, `DifferentialGeometry.Topology.Manifold.OrientationLinearVariation, `DifferentialGeometry.Topology.Manifold.OrientationChartTransition, `DifferentialGeometry.Topology.Manifold.SmoothOrientationLocal, `DifferentialGeometry.Topology.Manifold.SmoothOrientationOpen, `DifferentialGeometry.Topology.Manifold.SmoothOrientationCompatible, `DifferentialGeometry.Tensor.LinearAlgebra.Orientation, `DifferentialGeometry.Topology.Manifold.OrientationTransport, `DifferentialGeometry.Topology.Manifold.OrientationTransportVariation, `DifferentialGeometry.Topology.Manifold.SmoothMapDifferentialCoordinates, `DifferentialGeometry.Topology.Manifold.SmoothOrientationPullback, `DifferentialGeometry.Topology.Manifold.SmoothOrientationComparison, `DifferentialGeometry.Topology.Manifold.SmoothOrientationComposition, `ActualJetSigns, `FreePullbackOrientation, `FreeRelativeSign, `OrientedPlumbingTarget, `OrientedSupported, `OrientedSupportedTarget, `RawOrientedConsumers, `SameSignedSwap, `TriangularDeterminant]
  let gates : Array Name := #[`AuditActualSigns, `AuditOrientationInputs]
  let moduleNames := env.header.moduleNames
  let mut counts : Std.HashMap Name Nat := {}
  let mut count := 0
  for (n, ci) in env.constants.toList do
    let m := match env.getModuleIdxFor? n with
      | some idx => moduleNames[idx.toNat]!
      | none => env.mainModule
    if owned.contains m || gates.contains m || m == env.mainModule then
      let axs ← collectAxioms n
      unless axs.all allowed.contains do
        throwError "Nonstandard transitive axioms {n}: {axs}"
      if ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
        throwError "Unsafe/partial/implementedBy {n}"
      if ci.isAxiom then throwError "Owned axiom {n}"
      count := count + 1
      counts := counts.insert m (counts.getD m 0 + 1)
      liftIO <| IO.println s!"AUDIT\t{m}\t{n}\t{isPrivateName n}\t{n.isInternalDetail}\t{axs}"
  for m in owned do
    let k := counts.getD m 0
    if k == 0 then throwError "No owned declarations {m}"
    liftIO <| IO.println s!"MODULE\t{m}\t{k}"
  for m in gates do
    let k := counts.getD m 0
    if k != 0 then throwError "Gate introduced declarations {m}"
    liftIO <| IO.println s!"GATE_IMPORTED\t{m}\t{k}"
  liftIO <| IO.println s!"COUNT\t{count}"
  liftIO <| IO.println s!"GATE_CURRENT\t{env.mainModule}\t{counts.getD env.mainModule 0}"
  liftIO <| IO.println s!"STD3\t{allowed}"
