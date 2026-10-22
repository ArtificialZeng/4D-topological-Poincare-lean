import OriginalLensRoomsTarget
import ExplicitLensStrip
import LensStripDerivative
import LensStripDeterminant
import LensBoundaryUniqueness
import OriginalSquareStrip
import ScaledStripCharts
import LensEuclideanOrientation
import ScaledOriginalComparison
import LensInteriorImages
import OriginalFiniteCenters
import RawLensAnalyticConsumer
import ReflectedEuclideanChart
import FiniteChartNeighborhoods
import FiniteSupportedCorrections
import PreparedOriginalCharts
import PortExpansionCharts
import EuclideanSupportTransport
import StandardPortNeighborhoods
import ActualReflectedIsotopyInputs
import CorrectionBoundaryConsumer
import OriginalRoomSeparation
import RawReflectedChartInputs
import AuditExpansionAndSupportCP5
import AuditIndependentReflectedCP4
import AuditLensPartialConsumers
import AuditOriginalSquareCP2
import AuditStripCP1
import Lean
open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`OriginalLensRoomsTarget, `ExplicitLensStrip, `LensStripDerivative, `LensStripDeterminant, `LensBoundaryUniqueness, `OriginalSquareStrip, `ScaledStripCharts, `LensEuclideanOrientation, `ScaledOriginalComparison, `LensInteriorImages, `OriginalFiniteCenters, `RawLensAnalyticConsumer, `ReflectedEuclideanChart, `FiniteChartNeighborhoods, `FiniteSupportedCorrections, `PreparedOriginalCharts, `PortExpansionCharts, `EuclideanSupportTransport, `StandardPortNeighborhoods, `ActualReflectedIsotopyInputs, `CorrectionBoundaryConsumer, `OriginalRoomSeparation, `RawReflectedChartInputs]
  let gates : Array Name := #[`AuditExpansionAndSupportCP5, `AuditIndependentReflectedCP4, `AuditLensPartialConsumers, `AuditOriginalSquareCP2, `AuditStripCP1]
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
