import IntegerTraceConsumer
import Lean
open Lean Elab Command in
run_cmd do
  liftTermElabM do
    let a ← getConstInfo `Poincare4D.ActualIntegerNativeRatioTraces.integerNativeRatioTraceTarget_holds
    let b ← getConstInfo `Poincare4D.ActualIntegerNativeRatioTraces.integerNativeRatioTrace_raw_consumer
    unless ← Meta.isDefEq a.type b.type do
      throwError "Original exact raw expanded consumer differs from frozen target theorem"
  liftIO <| IO.println "EXACT_FROZEN_MAIN_AND_EXPANDED_TYPES_PASS"
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`IntegerTraceTarget, `IntegerTraceZeroFit, `IntegerTracePhysical, `IntegerTraceReading, `IntegerTraceRatios, `IntegerTraceWhole, `IntegerTraceFinal, `IntegerTraceConsumer]
  let mut counts : Std.HashMap Name Nat := {}
  let mut count := 0
  let mut pc := 0
  let mut ic := 0
  for (n,ci) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? n then
      let m := env.header.moduleNames[idx.toNat]!
      if owned.contains m then
        let axs ← collectAxioms n
        unless axs.all allowed.contains do throwError "Nonstandard axioms: {n}: {axs}"
        if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
          throwError "Owned axiom/unsafe/partial/implementedBy: {n}"
        count := count + 1
        if isPrivateName n then pc := pc + 1
        if n.isInternalDetail then ic := ic + 1
        counts := counts.insert m (counts.getD m 0 + 1)
        liftIO <| IO.println s!"AUDIT\t{n}\tprivate={isPrivateName n}\tinternal={n.isInternalDetail}\t{axs}"
  for m in owned do
    if counts.getD m 0 == 0 then throwError "No owned declarations: {m}"
    liftIO <| IO.println s!"MODULE\t{m}\t{counts.getD m 0}"
  liftIO <| IO.println s!"COUNT\t{count}\tPRIVATE\t{pc}\tINTERNAL\t{ic}"
  liftIO <| IO.println "UNIQUE_ALL_OWNED_PRIVATE_GENERATED_STD3_SAFETY_PASS"
