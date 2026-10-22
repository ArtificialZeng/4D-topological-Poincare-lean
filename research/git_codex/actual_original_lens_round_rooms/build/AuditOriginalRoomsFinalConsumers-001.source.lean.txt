import ActualFirstReflectedCorrections
import ActualOriginalLensRooms
import ActualPortExpansionEndpoints
import ActualReflectedIsotopyInputs
import ActualTransportedReflectedGerms
import CorrectionBoundaryConsumer
import EuclideanSupportTransport
import ExplicitLensStrip
import FiniteChartNeighborhoods
import FiniteSupportedCorrections
import LensBoundaryUniqueness
import LensEuclideanOrientation
import LensInteriorImages
import LensStripDerivative
import LensStripDeterminant
import OriginalFiniteCenters
import OriginalLensRoomsTarget
import OriginalRoomSeparation
import OriginalSquareStrip
import PortExpansionCharts
import PreparedOriginalCharts
import RawLensAnalyticConsumer
import RawOriginalLensRoomsConsumer
import RawReflectedChartInputs
import RawSameGLensRoomsConsumer
import ReflectedEuclideanChart
import SameGOriginalLensRooms
import ScaledOriginalComparison
import ScaledStripCharts
import StandardPortNeighborhoods
import AuditActualEndpointTargetCP7
import AuditExpansionAndSupportCP5
import AuditIndependentReflectedCP4
import AuditLensPartialConsumers
import AuditOriginalSquareCP2
import AuditReflectedContinuationConsumers
import AuditSameGFullRoomsCP8
import AuditStripCP1
import Lean
open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`ActualFirstReflectedCorrections, `ActualOriginalLensRooms, `ActualPortExpansionEndpoints, `ActualReflectedIsotopyInputs, `ActualTransportedReflectedGerms, `CorrectionBoundaryConsumer, `EuclideanSupportTransport, `ExplicitLensStrip, `FiniteChartNeighborhoods, `FiniteSupportedCorrections, `LensBoundaryUniqueness, `LensEuclideanOrientation, `LensInteriorImages, `LensStripDerivative, `LensStripDeterminant, `OriginalFiniteCenters, `OriginalLensRoomsTarget, `OriginalRoomSeparation, `OriginalSquareStrip, `PortExpansionCharts, `PreparedOriginalCharts, `RawLensAnalyticConsumer, `RawOriginalLensRoomsConsumer, `RawReflectedChartInputs, `RawSameGLensRoomsConsumer, `ReflectedEuclideanChart, `SameGOriginalLensRooms, `ScaledOriginalComparison, `ScaledStripCharts, `StandardPortNeighborhoods]
  let gates : Array Name := #[`AuditActualEndpointTargetCP7, `AuditExpansionAndSupportCP5, `AuditIndependentReflectedCP4, `AuditLensPartialConsumers, `AuditOriginalSquareCP2, `AuditReflectedContinuationConsumers, `AuditSameGFullRoomsCP8, `AuditStripCP1]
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
