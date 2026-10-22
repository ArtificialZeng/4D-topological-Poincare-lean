import EmbeddedGenericDiskConsumers
import AuditOriginalGeneric
import Lean

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`EmbeddedGenericDiskTarget, `OriginalFrontierInjection, `LocalCollarInjection,
    `CompactEmbeddingBuffer, `ActualEmbeddedCollar, `RawEmbeddedCollarConsumer,
    `InteriorImmersionBridge, `OriginalInteriorImmersion, `RawInteriorImmersionConsumer, `ActualGenericDisk,
    `RawGenericDiskConsumer, `EmbeddedGenericDiskConsumers]
  let priorGates : Array Name := #[`AuditEmbeddedCollar, `AuditOriginalGeneric]
  let moduleNames := env.header.moduleNames
  let mut counts : Std.HashMap Name Nat := {}
  let mut count := 0
  for (n, ci) in env.constants.toList do
    let moduleName := match env.getModuleIdxFor? n with
      | some idx => moduleNames[idx.toNat]!
      | none => env.mainModule
    if owned.contains moduleName || priorGates.contains moduleName || moduleName == env.mainModule then
      let axs ← collectAxioms n
      unless axs.all allowed.contains do
        throwError "Nonstandard transitive dependencies for {n}: {axs}"
      if ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
        throwError "Unsafe/partial/implementedBy: {n}"
      if ci.isAxiom then throwError "Owned axiom declaration: {n}"
      count := count + 1
      counts := counts.insert moduleName (counts.getD moduleName 0 + 1)
      liftIO <| IO.println s!"AUDIT\t{moduleName}\t{n}\t{isPrivateName n}\t{n.isInternalDetail}\t{axs}"
  for moduleName in owned do
    let moduleCount := counts.getD moduleName 0
    if moduleCount == 0 then throwError "No audited declarations in {moduleName}"
    liftIO <| IO.println s!"MODULE\t{moduleName}\t{moduleCount}"
  for moduleName in priorGates do
    let n := counts.getD moduleName 0
    if n != 0 then throwError "Gate introduced declarations: {moduleName}"
    liftIO <| IO.println s!"GATE_IMPORTED\t{moduleName}\t{n}"
  liftIO <| IO.println s!"COUNT\t{count}"
  liftIO <| IO.println s!"GATE_CURRENT\t{env.mainModule}\t{counts.getD env.mainModule 0}"
  liftIO <| IO.println s!"STD3\t{allowed}"

set_option pp.deepTerms true
#print Poincare4D.ActualEmbeddedCollarGenericDisk.embeddedCollarTarget
#print Poincare4D.ActualEmbeddedCollarGenericDisk.interiorImmersionTarget
#print Poincare4D.ActualEmbeddedCollarGenericDisk.actualGenericDiskTarget
#check @Poincare4D.ActualEmbeddedCollarGenericDisk.actualGenericDiskConsumer
