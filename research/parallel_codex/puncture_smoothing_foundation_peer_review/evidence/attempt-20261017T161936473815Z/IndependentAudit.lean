import ActualSmoothingConsumer
import Lean.Util.CollectAxioms
import Lean.Compiler.ImplementedByAttr
open Lean Elab Command
run_cmd do
  let env ← getEnv
  let selected : Array Name := #[`ProperCoreExtension, `CoreBoundaryMaps, `TailInversion, `CrossSpaceMaps, `CrossCompositions, `EuclideanHomotopyExtension, `ProperEquivalence, `MappingCylinderRelative, `CoreCollarAbsorption, `ActualCoreRelative, `ActualProperEquivalence, `StandardCappedCylinder, `StandardCapEnds, `CappedMaps, `ActualCapControl, `ProperHomotopyControl, `CappedEndTransfer, `ActualProperCobordism, `ProperEndTransport, `CappedBoundary, `ActualWPackage, `ActualProductConsumer, `BoundaryEndAdapter, `ActualBareProductConsumer, `TangentMicrobundle, `MicrobundleGerms, `ActualPunctureTangent, `SmoothingDependency, `ActualSmoothingConsumer]
  liftIO <| IO.println ("MODULESJSON\t" ++ (toJson (env.header.moduleNames.map Name.toString)).compress)
  let mut count := 0
  for (name, ci) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? name then
      let mod := env.header.moduleNames[idx.toNat]!
      if selected.contains mod then
        let axioms ← collectAxioms name
        let bad := axioms.filter fun a => a != `propext && a != `Classical.choice && a != `Quot.sound
        unless bad.isEmpty do throwError "disallowed axioms: {name}: {bad}"
        if ci.isUnsafe || ci.isPartial then throwError "unsafe/partial declaration: {name}"
        if (Compiler.getImplementedBy? env name).isSome then throwError "implemented_by: {name}"
        let kind := match ci with
          | .axiomInfo _ => "axiom"
          | .defnInfo _ => "definition"
          | .thmInfo _ => "theorem"
          | .opaqueInfo _ => "opaque"
          | .quotInfo _ => "quotient"
          | .inductInfo _ => "inductive"
          | .ctorInfo _ => "constructor"
          | .recInfo _ => "recursor"
        if kind == "axiom" then throwError "new axiom: {name}"
        let ty ← liftTermElabM <| Meta.ppExpr ci.type
        let row := Json.mkObj [("module", toJson mod.toString), ("name", toJson name.toString),
          ("kind", toJson kind), ("internal", toJson name.isInternalDetail),
          ("private", toJson (isPrivateName name)), ("unsafe", toJson ci.isUnsafe),
          ("partial", toJson ci.isPartial), ("implemented_by", Json.null),
          ("axioms", toJson (axioms.map Name.toString)), ("type", toJson ty.pretty)]
        liftIO <| IO.println ("AUDITJSON\t" ++ row.compress)
        count := count + 1
  liftIO <| IO.println s!"COUNT\t{count}"
