import OriginalPrescribedFramedConsumers
import FreeFrameCorollaries
import EmptyCoreConsumer
import PrescribedImageInverseConsumer
import AuditPrescribedEmbedded
import Lean

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`PrescribedFramedTarget, `PrescribedBlock, `PrescribedProductJet, `PrescribedFramedImmersiveCore, `RawPrescribedFramedImmersiveConsumer, `PrescribedImmersiveConsumers, `PrescribedFramedEmbeddedCore, `RawPrescribedFramedEmbeddedConsumer, `PrescribedEmbeddedConsumers, `OriginalPrescribedFramedTarget, `OriginalPrescribedFramedCore, `RawOriginalPrescribedFramedConsumer, `OriginalPrescribedFramedConsumers, `FreeFrameCorollaries, `EmptyCoreConsumer, `PrescribedImageInverseConsumer]
  let priorGates : Array Name := #[]
  let priorGates : Array Name := #[`AuditPrescribedJet, `AuditPrescribedImmersive, `AuditPrescribedEmbedded]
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
  for moduleName in priorGates do
    let n := counts.getD moduleName 0
    if n != 0 then throwError "Gate introduced declarations: {moduleName}"
    liftIO <| IO.println s!"GATE_IMPORTED\t{moduleName}\t{n}"
  liftIO <| IO.println s!"COUNT\t{count}"
  liftIO <| IO.println s!"GATE_CURRENT\t{env.mainModule}\t{counts.getD env.mainModule 0}"
  liftIO <| IO.println s!"STD3\t{allowed}"

set_option pp.deepTerms true
#check @Poincare4D.ActualPrescribedFramedNeighborhood.prescribed_block_injective
#check @Poincare4D.ActualPrescribedFramedNeighborhood.native_product_first_jet

#check @Poincare4D.ActualPrescribedFramedNeighborhood.rawPrescribedFramedImmersiveConsumer

#check @Poincare4D.ActualPrescribedFramedNeighborhood.rawPrescribedFramedEmbeddedConsumer

#check @Poincare4D.ActualPrescribedFramedNeighborhood.rawOriginalPrescribedFramedConditionalConsumer
#check @Poincare4D.ActualPrescribedFramedNeighborhood.emptyCorePrescribedEmbeddedConsumer
#check @Poincare4D.ActualPrescribedFramedNeighborhood.rawPrescribedFramedWithImageInverseConsumer
