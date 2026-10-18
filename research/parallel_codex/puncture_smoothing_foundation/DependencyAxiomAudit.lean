import ActualSmoothingConsumer
import Lean.Util.CollectAxioms
open Lean Elab Command

/- Audit all declarations, including generated ones, from every locally
rebuilt research dependency, in addition to the new namespace audit. -/
run_cmd do
  let selected : Array Name := #[`ProperCoreExtension, `CoreBoundaryMaps, `TailInversion, `CrossSpaceMaps, `CrossCompositions, `EuclideanHomotopyExtension, `ProperEquivalence, `MappingCylinderRelative, `CoreCollarAbsorption, `ActualCoreRelative, `ActualProperEquivalence, `StandardCappedCylinder, `StandardCapEnds, `CappedMaps, `ActualCapControl, `ProperHomotopyControl, `CappedEndTransfer, `ActualProperCobordism, `ProperEndTransport, `CappedBoundary, `ActualWPackage, `ActualProductConsumer, `BoundaryEndAdapter, `ActualBareProductConsumer]
  let env ← getEnv
  let mut count : Nat := 0
  for (name, _) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? name then
      let mod := env.header.moduleNames[idx]!
      if selected.contains mod then
        let axioms ← collectAxioms name
        let unexpected := axioms.filter fun a =>
          a != `propext && a != `Classical.choice && a != `Quot.sound
        if !unexpected.isEmpty then
          throwError "Unexpected axioms in {name}: {unexpected}"
        logInfo m!"DEPENDENCY_AUDIT|{mod}|{name}|{axioms}"
        count := count + 1
  logInfo m!"DEPENDENCY_AUDIT_COUNT|{count}"
