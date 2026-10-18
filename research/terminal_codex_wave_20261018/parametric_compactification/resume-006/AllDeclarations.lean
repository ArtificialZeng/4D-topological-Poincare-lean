import DifferentialGeometry.Topology.Manifold.InteriorCoordinates
import DifferentialGeometry.Topology.Morse.RegularLevel.DirectionalField
import RegularSlabFields
import ActualRegularSlabField
import InteriorRegularSlabField
import CompactRegularSlabField
import ActualRegularSlabConsumer
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  liftIO do
    for m in env.header.moduleNames do IO.println s!"LOAD	{m}	{← findOLean m}"
open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut count := 0
  for (n, ci) in env.constants.toList do
    if let some i := env.getModuleIdxFor? n then
      if #[`DifferentialGeometry.Topology.Manifold.InteriorCoordinates, `DifferentialGeometry.Topology.Morse.RegularLevel.DirectionalField, `RegularSlabFields, `ActualRegularSlabField, `InteriorRegularSlabField, `CompactRegularSlabField, `ActualRegularSlabConsumer].contains env.header.moduleNames[i.toNat]! then
        if ci.isUnsafe || ci.isPartial then throwError "Unsafe or partial declaration {n}"
        if (Lean.Compiler.getImplementedBy? env n).isSome then throwError "implemented_by declaration {n}"
        if ci matches .axiomInfo _ then throwError "New axiomatic declaration {n}"
        let axs ← collectAxioms n
        unless axs.all (allowed.contains ·) do throwError "Disallowed axioms {n}: {axs}"
        count := count + 1
        liftIO <| IO.println s!"DECL	{env.header.moduleNames[i.toNat]!}	{n}	{n.isInternalDetail}	{isPrivateName n}	{axs.toList}"
  if count == 0 then throwError "Empty declaration census"
