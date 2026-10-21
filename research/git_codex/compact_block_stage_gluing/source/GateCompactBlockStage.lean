import CompactBlockStageConsumer
import Lean

/-! All declarations of every owned mathematical module, including private
and generated constants, are checked transitively. The current gate defines
no mathematical constant. Any nonstandard dependency or unsafe declaration
throws an error; the log lists every checked name and its axiom set. -/
open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`CompactBlockStageTarget, `CompactBlockStageCore,
    `CompactBlockStageConsumer]
  let moduleNames := env.header.moduleNames
  let mut counts : Std.HashMap Name Nat := {}
  let mut count := 0
  for (n, ci) in env.constants.toList do
    let moduleName := match env.getModuleIdxFor? n with
      | some idx => moduleNames[idx.toNat]!
      | none => env.mainModule
    if owned.contains moduleName || moduleName == env.mainModule then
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
  liftIO <| IO.println s!"COUNT\t{count}"
  liftIO <| IO.println s!"GATE_CURRENT\t{env.mainModule}\t{counts.getD env.mainModule 0}"
  liftIO <| IO.println s!"STD3\t{allowed}"

#check @Poincare4D.CompactBlockStage.compactBlockStageTarget_holds
#check @Poincare4D.CompactBlockStage.CompactBlockCharts.exhaustion
#print Poincare4D.CompactBlockStage.compactBlockStageTarget
#print Poincare4D.CompactBlockStage.ActualCompactBlockCharts
#print axioms Poincare4D.CompactBlockStage.exactRawConsumer
#print axioms Poincare4D.CompactBlockStage.poincare_of_actual_compact_block_charts_core
