import IntegerWholeBoundaryConsumer
import Lean

open Lean Elab Command in
run_cmd do
  -- The raw consumer's proof uses the unchanged named target directly.
  -- The remaining gate enumerates every owned definition and theorem.
  liftTermElabM do
    let expected := mkConst `Poincare4D.ActualIntegerWholeBoundaryIndex.integerWholeBoundaryIndexTarget
    for n in #[`Poincare4D.ActualIntegerWholeBoundaryIndex.integerWholeBoundaryIndexTarget_holds, `Poincare4D.ActualIntegerWholeBoundaryIndex.original_integer_whole_boundary_consumer] do
      let ci ← getConstInfo n
      unless ← Meta.isDefEq ci.type expected do throwError "Frozen target mismatch: {n}"
  liftIO <| IO.println "EXACT_FROZEN_MAIN_AND_RAW_CONSUMER_PASS"
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`IntegerWholeBoundaryTarget, `IntegerWholeBoundaryCore, `IntegerWholeBoundaryConsumer]
  let mut counts : Std.HashMap Name Nat := {}
  let mut count := 0
  let mut privateCount := 0
  let mut internalCount := 0
  for (n,ci) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? n then
      let m := env.header.moduleNames[idx.toNat]!
      if owned.contains m then
        let axs ← collectAxioms n
        unless axs.all allowed.contains do throwError "Nonstandard axioms: {n}: {axs}"
        if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
          throwError "Owned axiom/unsafe/partial/implementedBy: {n}"
        count := count + 1
        if isPrivateName n then privateCount := privateCount + 1
        if n.isInternalDetail then internalCount := internalCount + 1
        counts := counts.insert m (counts.getD m 0 + 1)
        liftIO <| IO.println s!"AUDIT\t{n}\tprivate={isPrivateName n}\tinternal={n.isInternalDetail}\t{axs}"
  for m in owned do
    if counts.getD m 0 == 0 then throwError "No owned declarations: {m}"
    liftIO <| IO.println s!"MODULE\t{m}\t{counts.getD m 0}"
  liftIO <| IO.println s!"COUNT\t{count}\tPRIVATE\t{privateCount}\tINTERNAL\t{internalCount}"
  liftIO <| IO.println "UNIQUE_ALL_OWNED_PRIVATE_GENERATED_STD3_SAFETY_PASS"
